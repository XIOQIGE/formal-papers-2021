module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Stegehuis, Lotte Weedage, "Degree
   distributions in AB random geometric graphs", arXiv:2104.03711,
   https://arxiv.org/abs/2104.03711, DOI: https://doi.org/10.1016/j.physa.2021.126460. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Papers.arxiv_2104_03711.VoronoiOrder
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Planar Poisson–Voronoi Areas, Gamma Fits, Compound Poisson–Gamma Degrees, and Shadowing

Exact Slivnyak–Mecke Palm expectation of $k$-th and $\le k$-th order Euclidean Poisson–Voronoi
areas ($\mathbb{E}[X_k] = 1 / \lambda_B$ and $\mathbb{E}[X_{\le k}] = k / \lambda_B$ on
$\mathbb{R}^d$ and $\mathbb{R}^2$), Weaire / Járai-Szabó and one-parameter Gamma area fits,
compound Poisson–Gamma degree laws and concentration comparisons, and higher-order Voronoi cells
under mean-$1$ log-normal shadowing.

## Main declarations

- `mem_voronoiCellOrder_pts_iff_toMeasure`,
  `measurableSet_mem_voronoiCellOrder_pts`,
  `ae_existsUnique_mem_voronoiCellOrder_poissonConfigMeasure`,
  `lintegral_voronoiAreaOrder_palm_poissonConfigMeasure`,
  `integral_voronoiAreaOrder_palm_poissonConfigMeasure`,
  `integral_voronoiAreaLe_palm_poissonConfigMeasure`,
  `integral_voronoiAreaOrder_palm_poissonConfigMeasure_finTwo`,
  `integral_voronoiAreaLe_palm_poissonConfigMeasure_finTwo`.
- `gammaPDFReal_three_point_five`,
  `integral_id_gammaMeasure_three_point_five`,
  `cdf_gammaMeasure_eq_lowerIncompleteGamma_div`,
  `integral_id_gammaMeasure_eq_natCast_iff`,
  `fittedVoronoiAreaMeasure`, `gammaPDFReal_fittedVoronoiArea`,
  `cdf_fittedVoronoiAreaMeasure`.
- `compoundPoissonGammaMeasure`,
  `compoundPoissonGammaMeasure_real_singleton`,
  `integral_poisson_fittedVoronoiArea_eq`,
  `mixedPoissonMeasure_fittedVoronoiArea_eq_compoundPoissonGamma`,
  `hasLaw_abPointCount_prod_of_fittedVoronoiArea`,
  `compoundPoissonGammaMeasure_two_mul_eq`,
  `integral_id_compoundPoissonGammaMeasure`,
  `integral_sq_compoundPoissonGammaMeasure`,
  `variance_id_compoundPoissonGammaMeasure`,
  `coeffOfVariation_compoundPoissonGammaMeasure`,
  `coeffOfVariation_compoundPoissonGammaMeasure_lt_of_lt`,
  `coeffOfVariation_poissonMeasure_lt_compoundPoissonGammaMeasure`,
  `coeffOfVariation_compoundPoissonGammaMeasure_lt_poissonErlang`.
- `shadowedDist`, `meanOneLogNormalMeasure`,
  `shadowedVoronoiCellOrder`, `shadowedVoronoiCellLe`,
  `hasLaw_abPointCount_shadowedVoronoiCellLe`.

## Source correspondence

- `main.tex` (`arXiv:2104.03711v1`):
  - `\label{sec:2d-case}` (`main.tex:430–522, 555, 654`): `\label{eq:size_distribution}`,
    `\label{eq:cv3}`.
  - Section 3.3 (`main.tex:591–595`): `shadowedDist`, `meanOneLogNormalMeasure`,
    `shadowedVoronoiCellOrder`, `shadowedVoronoiCellLe`,
    `hasLaw_abPointCount_shadowedVoronoiCellLe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03711

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Nat Pointwise ProbabilityTheory Topology

/-! ### 1. Exact Euclidean Palm Mean Higher-Order Voronoi Area Theorem -/


/-- Counting-measure ball characterization of `voronoiCellOrder ω.pts k x` on `PointConfig S`. -/
theorem mem_voronoiCellOrder_pts_iff_toMeasure {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ω : PointConfig S) (k : ℕ) (x y : S) :
    y ∈ voronoiCellOrder ω.pts k x ↔ 1 ≤ k ∧ x ∈ ω.pts ∧
      ω.toMeasure (closedBall y (dist y x)) = (k : ℝ≥0∞) ∧
      ω.toMeasure (ball y (dist y x)) = ((k - 1 : ℕ) : ℝ≥0∞) := by
  rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred, ω.toMeasure_apply measurableSet_closedBall,
    ω.toMeasure_apply measurableSet_ball]
  refine and_congr_right fun hk ↦ and_congr_right fun hx ↦ ?_
  have hfin_cb : (ω.pts ∩ closedBall y (dist y x)).Finite := ω.finite_inter isBounded_closedBall
  have hfin_b : (ω.pts ∩ ball y (dist y x)).Finite := ω.finite_inter isBounded_ball
  have hset_b : {x' : S | x' ∈ ω.pts ∧ dist y x' < dist y x} = ω.pts ∩ ball y (dist y x) := by
    ext x'; simp [mem_ball, dist_comm]
  have hx_not_b : x ∉ ω.pts ∩ ball y (dist y x) := fun h ↦ (mem_ball'.1 h.2).false
  have hins_sub : insert x (ω.pts ∩ ball y (dist y x)) ⊆ ω.pts ∩ closedBall y (dist y x) := by
    intro z hz; rcases Set.mem_insert_iff.1 hz with rfl | hz'
    · exact ⟨hx, mem_closedBall'.2 le_rfl⟩
    · exact ⟨hz'.1, ball_subset_closedBall hz'.2⟩
  rw [hset_b, ← hfin_cb.cast_ncard_eq, ← hfin_b.cast_ncard_eq]
  simp only [ENat.toENNReal_coe, Nat.cast_inj]; constructor
  · rintro ⟨htie, hcard⟩; refine ⟨?_, hcard⟩
    have heq : ω.pts ∩ closedBall y (dist y x) = insert x (ω.pts ∩ ball y (dist y x)) := by
      refine Subset.antisymm (fun z ⟨hzω, hzcb⟩ ↦ ?_) hins_sub
      rcases eq_or_ne z x with rfl | hzx
      · exact mem_insert z _
      · exact mem_insert_of_mem x ⟨hzω, mem_ball'.2
          (lt_of_le_of_ne (mem_closedBall'.1 hzcb) (htie z hzω hzx))⟩
    rw [heq, ncard_insert_of_notMem hx_not_b hfin_b, hcard]; omega
  · rintro ⟨hcb_card, hb_card⟩; refine ⟨fun z hzω hzx hdist ↦ ?_, hb_card⟩
    have hins_eq : insert x (ω.pts ∩ ball y (dist y x)) = ω.pts ∩ closedBall y (dist y x) :=
      Set.eq_of_subset_of_ncard_le hins_sub
        (by rw [ncard_insert_of_notMem hx_not_b hfin_b, hcb_card, hb_card]; omega) hfin_cb
    have hz_mem : z ∈ insert x (ω.pts ∩ ball y (dist y x)) :=
      hins_eq.symm ▸ ⟨hzω, mem_closedBall'.2 hdist.le⟩
    exact (Set.mem_insert_iff.1 hz_mem).elim hzx fun hzb ↦ (mem_ball'.1 hzb.2).ne hdist



section PalmVoronoiArea

private lemma countable_pts {S : Type*} [MetricSpace S] (ω : PointConfig S) : ω.pts.Countable := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨x₀⟩⟩
  · exact Set.to_countable _
  · have hcov : ω.pts = ⋃ n : ℕ, ω.pts ∩ Metric.closedBall x₀ n := by
      ext x; simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (dist x x₀); ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    exact hcov ▸ countable_iUnion fun _ ↦ (ω.finite_inter Metric.isBounded_closedBall).countable

private lemma measurable_tsum_pts_dep {X S : Type*} [MeasurableSpace X]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    {g : X × S × PointConfig S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' z : p.2.pts, g (p.1, z.1, p.2) := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨x₀⟩⟩
  · convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨a, ω⟩; exact tsum_empty
  · let A : ℕ → Set S := disjointed fun k ↦ Metric.closedBall x₀ k
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k
    have hg' : Measurable fun q : (X × PointConfig S) × S × Measure S ↦ g (q.1.1, q.2.1, q.1.2) :=
      hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
    have heq : (fun p : X × PointConfig S ↦ ∑' z : p.2.pts, g (p.1, z.1, p.2)) =
        fun p ↦ ∑' k : ℕ, ∫⁻ z in A k, g (p.1, z, p.2) ∂p.2.toMeasure := funext fun ⟨a, ω⟩ ↦ by
      dsimp only
      have hga : Measurable fun z : S ↦ g (a, z, ω) :=
        hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      rw [← ω.lintegral_toMeasure hga, ← lintegral_iUnion hAm (disjoint_disjointed _),
        iUnion_disjointed, show (⋃ k : ℕ, Metric.closedBall x₀ k) = univ by ext x; simp,
        Measure.restrict_univ]
    rw [heq]; refine Measurable.tsum fun k ↦ ?_
    convert (Measure.measurable_indicator_lt_top_setLIntegral_param (hAm k) hg').comp
      (measurable_id.prodMk (PointConfig.measurable_toMeasure.comp measurable_snd)) using 1
    ext ⟨a, ω⟩; dsimp only
    have hlt : ω.toMeasure (A k) < ∞ :=
      (measure_mono (disjointed_subset _ k)).trans_lt (isCompact_closedBall x₀ k).measure_lt_top
    simp [hlt]

private lemma measurable_toMeasure_distSet {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {R : ℝ → ℝ → Prop}
    (hR : MeasurableSet {q : ℝ × ℝ | R q.1 q.2}) (B : S → ℝ → Set S)
    (hB : ∀ y r, MeasurableSet (B y r) ∧ ∀ z, z ∈ B y r ↔ R (dist z y) r) :
    Measurable fun p : (S × ℝ) × PointConfig S ↦ p.2.toMeasure (B p.1.1 p.1.2) := by
  let g : (S × ℝ) × S × PointConfig S → ℝ≥0∞ :=
    {q | R (dist q.2.1 q.1.1) q.1.2}.indicator fun _ ↦ 1
  have hg : Measurable g := measurable_const.indicator (hR.preimage
    ((continuous_dist.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_fst)))
  convert measurable_tsum_pts_dep hg using 1; ext ⟨⟨y, r⟩, ω⟩
  rw [← lintegral_indicator_one (hB y r).1,
    ω.lintegral_toMeasure (measurable_one.indicator (hB y r).1)]
  exact tsum_congr fun z ↦ by by_cases hz : R (dist z.1 y) r <;> simp [g, (hB y r).2, hz]

/-- Joint Borel measurability of `{(x, y, ω) | y ∈ voronoiCellOrder ω.pts k x}`. -/
theorem measurableSet_mem_voronoiCellOrder_pts {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (k : ℕ) :
    MeasurableSet
      {q : S × S × PointConfig S | q.2.1 ∈ voronoiCellOrder q.2.2.pts k q.1} := by
  have heq : {q : S × S × PointConfig S | q.2.1 ∈ voronoiCellOrder q.2.2.pts k q.1} =
      {q | 1 ≤ k} ∩ ({q | q.1 ∈ q.2.2.pts} ∩
        ({q | q.2.2.toMeasure (Metric.closedBall q.2.1 (dist q.2.1 q.1)) = (k : ℝ≥0∞)} ∩
          {q | q.2.2.toMeasure (Metric.ball q.2.1 (dist q.2.1 q.1)) = ((k - 1 : ℕ) : ℝ≥0∞)})) := by
    ext ⟨x, y, ω⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_voronoiCellOrder_pts_iff_toMeasure]
  rw [heq]
  have hrad : Measurable fun q : S × S × PointConfig S ↦ ((q.2.1, dist q.2.1 q.1), q.2.2) :=
    ((measurable_fst.comp measurable_snd).prodMk (continuous_dist.measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))).prodMk
      (measurable_snd.comp measurable_snd)
  have hm_cb := measurable_toMeasure_distSet (measurableSet_le measurable_fst measurable_snd)
    (Metric.closedBall (α := S)) fun _ _ ↦ ⟨measurableSet_closedBall, fun _ ↦ Metric.mem_closedBall⟩
  have hm_b := measurable_toMeasure_distSet (measurableSet_lt measurable_fst measurable_snd)
    (Metric.ball (α := S)) fun _ _ ↦ ⟨measurableSet_ball, fun _ ↦ Metric.mem_ball⟩
  exact (MeasurableSet.const (1 ≤ k)).inter ((measurableSet_mem_pts.preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
    (((measurableSet_singleton (k : ℝ≥0∞)).preimage (hm_cb.comp hrad)).inter
      ((measurableSet_singleton ((k - 1 : ℕ) : ℝ≥0∞)).preimage (hm_b.comp hrad))))

/-- Joint measurability of `{(y, ω) | y ∈ voronoiCellOrder (insert x₀ ω.pts) k x₀}`. -/
theorem measurableSet_mem_voronoiCellOrder_insert_pts {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (k : ℕ) (x₀ : S) :
    MeasurableSet
      {p : S × PointConfig S | p.1 ∈ voronoiCellOrder (insert x₀ p.2.pts) k x₀} := by
  have hmap : Measurable fun p : S × PointConfig S ↦ (x₀, p.1, p.2.insertPt x₀) :=
    measurable_const.prodMk (measurable_fst.prodMk
      (measurable_insertPt_pair.comp (measurable_const.prodMk measurable_snd)))
  convert (measurableSet_mem_voronoiCellOrder_pts k).preimage hmap using 1; ext ⟨y, ω⟩; simp

/-- Joint measurability of `{(y, ω) | y ∈ voronoiCellLe (insert x₀ ω.pts) k x₀}`. -/
theorem measurableSet_mem_voronoiCellLe_insert_pts {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (k : ℕ) (x₀ : S) :
    MeasurableSet
      {p : S × PointConfig S | p.1 ∈ voronoiCellLe (insert x₀ p.2.pts) k x₀} := by
  have heq : {p : S × PointConfig S | p.1 ∈ voronoiCellLe (insert x₀ p.2.pts) k x₀} =
      ⋃ j ∈ Finset.Icc 1 k,
        {p : S × PointConfig S | p.1 ∈ voronoiCellOrder (insert x₀ p.2.pts) j x₀} := by
    ext ⟨y, ω⟩; simp [voronoiCellLe_eq_biUnion_voronoiCellOrder]
  exact heq ▸ Finset.measurableSet_biUnion _
    fun j _ ↦ measurableSet_mem_voronoiCellOrder_insert_pts j x₀

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ by
    have h0 := congrArg
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) h
    simp at h0⟩⟩

private lemma volume_univ_euclideanSpace_eq_top (d : ℕ) [NeZero d] :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) univ = ∞ := by
  by_contra hne
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin d))) univ < ∞ := lt_top_iff_ne_top.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((volume : Measure (EuclideanSpace ℝ (Fin d))) univ).toReal
  have hn1 : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; simp at hn
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have h2n : (n : ℝ) ≤ (2 * n : ℝ) ^ d := (by linarith : (n : ℝ) ≤ 2 * (n : ℝ)).trans
    ((le_self_pow₀ (by linarith) (NeZero.ne d)).trans_eq (by ring))
  have hle : ENNReal.ofReal (n : ℝ) ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))) univ :=
    (ENNReal.ofReal_le_ofReal h2n).trans <| by
      rw [← Subadditive.cubeVol_apply, ← volume_halfOpenCube]; exact measure_mono (subset_univ _)
  have hn_le : (n : ℝ) ≤ ((volume : Measure (EuclideanSpace ℝ (Fin d))) univ).toReal := by
    simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hlt.ne).mpr hle
  linarith

/-- Under `poissonConfigMeasure z volume` on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`, `0 < z`),
almost every configuration has infinitely many points. -/
theorem ae_pts_infinite_poissonConfigMeasure {d : ℕ} [NeZero d] {z : ℝ≥0} (hz : 0 < z) :
    ∀ᵐ ω ∂poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ω.pts.Infinite := by
  let E := EuclideanSpace ℝ (Fin d)
  have hnull (n : ℕ) : poissonConfigMeasure z (volume : Measure E)
      {ω : PointConfig E | ω.pts ∩ (Metric.closedBall (0 : E) n)ᶜ = ∅} = 0 := by
    rw [poissonConfigMeasure_inter_eq_empty z (volume : Measure E) measurableSet_closedBall.compl]
    have hvol_top : (volume : Measure E) (Metric.closedBall (0 : E) n)ᶜ = ∞ := by
      by_contra hlt_ne
      have htot : (volume : Measure E) univ < ∞ := by
        rw [← union_compl_self (Metric.closedBall (0 : E) n)]
        exact (measure_union_le _ _).trans_lt
          (ENNReal.add_lt_top.2 ⟨measure_closedBall_lt_top, lt_top_iff_ne_top.2 hlt_ne⟩)
      exact htot.ne (volume_univ_euclideanSpace_eq_top d)
    rw [hvol_top, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hz.ne'), ENNReal.expNeg_top,
      ENNReal.coe_zero]
  have hae : ∀ᵐ ω ∂poissonConfigMeasure z (volume : Measure E),
      ∀ n : ℕ, ω.pts ∩ (Metric.closedBall (0 : E) n)ᶜ ≠ ∅ :=
    ae_all_iff.2 fun n ↦ mem_ae_iff.2 (by convert hnull n using 2; ext ω; simp)
  filter_upwards [hae] with ω hω hfin
  obtain ⟨r, hr⟩ := hfin.isBounded.subset_closedBall (0 : E); obtain ⟨n, hn⟩ := exists_nat_ge r
  exact hω n (eq_empty_iff_forall_notMem.2 fun x ⟨hxω, hxc⟩ ↦
    hxc (Metric.closedBall_subset_closedBall hn (hr hxω)))

/-- Under `poissonConfigMeasure z volume` on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), for any
fixed `y`, almost surely all points of `ω.pts` lie at pairwise distinct distances from `y`. -/
theorem ae_forall_dist_ne_poissonConfigMeasure {d : ℕ} [NeZero d] (z : ℝ≥0)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ x₁ ∈ ω.pts, ∀ x₂ ∈ ω.pts, x₁ ≠ x₂ → dist y x₁ ≠ dist y x₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Nontrivial E := nontrivial_euclideanSpace_of_neZero d
  let T : Set (Fin 2 → E) := {u | dist y (u 0) = dist y (u 1)}
  have hTm : MeasurableSet T := measurableSet_eq_fun
    (continuous_const.dist (continuous_apply 0)).measurable
    (continuous_const.dist (continuous_apply 1)).measurable
  let F : (Fin 2 → E) × PointConfig E → ℝ≥0∞ := fun p ↦ T.indicator (fun _ ↦ 1) p.1
  have hF : Measurable F := (measurable_const.indicator hTm).comp measurable_fst
  have hsm := lintegral_tsum_distinctTuples_poissonConfigMeasure z (volume : Measure E) 2 hF
  have hrhs : ∫⁻ u : Fin 2 → E, (∫⁻ _ : PointConfig E, F (u, ‹_›)
      ∂poissonConfigMeasure z (volume : Measure E)) ∂Measure.pi (fun _ ↦ volume) = 0 := by
    have hconst (u : Fin 2 → E) :
        (∫⁻ _ : PointConfig E, F (u, ‹_›) ∂poissonConfigMeasure z (volume : Measure E)) =
          T.indicator 1 u := by dsimp [F]; by_cases hu : u ∈ T <;> simp [hu]
    simp_rw [hconst]
    have hmp := (measurePreserving_piFinTwo (fun _ ↦ (volume : Measure E))).symm
    rw [← hmp.lintegral_comp (measurable_one.indicator hTm),
      lintegral_prod (fun a : E × E ↦ T.indicator 1 ((MeasurableEquiv.piFinTwo fun _ ↦ E).symm a))
        ((measurable_one.indicator hTm).comp
          (MeasurableEquiv.piFinTwo (fun _ ↦ E)).symm.measurable).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x₀ ↦ ?_); dsimp only
    have hsec : (fun x₁ : E ↦ T.indicator (1 : (Fin 2 → E) → ℝ≥0∞)
        ((MeasurableEquiv.piFinTwo fun _ ↦ E).symm (x₀, x₁))) =
        (Metric.sphere y (dist y x₀)).indicator 1 := by
      ext x₁; by_cases h : dist y x₀ = dist y x₁
      · rw [indicator_of_mem (by simpa [T] using h),
          indicator_of_mem (by rw [Metric.mem_sphere, dist_comm, h])]; rfl
      · rw [indicator_of_notMem (by simpa [T] using h),
          indicator_of_notMem (by rw [Metric.mem_sphere, dist_comm]; exact Ne.symm h)]
    rw [hsec, lintegral_indicator_one Metric.isClosed_sphere.measurableSet]
    exact Measure.addHaar_sphere volume y (dist y x₀)
  rw [hrhs, mul_zero] at hsm
  let g : E × PointConfig E → ℝ≥0∞ := fun p ↦ ∑' x₂ : p.2.pts,
    ({q : E × E | dist y q.1 = dist y q.2}).indicator (fun _ ↦ 1) (x₂.1, p.1)
  have hg : Measurable g := measurable_tsum_pts_dep ((measurable_const.indicator
    (measurableSet_eq_fun (continuous_const.dist continuous_fst).measurable
      (continuous_const.dist continuous_snd).measurable)).comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  have hmeas_sum : Measurable fun ω : PointConfig E ↦
      ∑' u : distinctTuples 2 ω.pts, F (u.1, ω.eraseSet (range u.1)) := by
    have heq : (fun ω : PointConfig E ↦
        ∑' u : distinctTuples 2 ω.pts, F (u.1, ω.eraseSet (range u.1))) =
        fun ω ↦ ∑' x₁ : ω.pts, g (x₁.1, ω.erasePt x₁.1) := by
      ext ω; rw [tsum_distinctTuples_succ_eq ω (fun u η ↦ F (u, η))]; refine tsum_congr fun x₁ ↦ ?_
      rw [← Equiv.tsum_eq (distinctTuplesOneEquiv (ω.erasePt x₁.1).pts).symm]
      refine tsum_congr fun x₂ ↦ ?_
      have h0 : Fin.snoc (α := fun _ ↦ E)
          ((distinctTuplesOneEquiv (ω.erasePt x₁.1).pts).symm x₂).1 x₁.1 0 = x₂.1 := by
        change Fin.snoc (α := fun _ ↦ E) _ x₁.1 (0 : Fin 1).castSucc = x₂.1
        rw [Fin.snoc_castSucc, coe_distinctTuplesOneEquiv_symm_apply]
      have h1 : Fin.snoc (α := fun _ ↦ E)
          ((distinctTuplesOneEquiv (ω.erasePt x₁.1).pts).symm x₂).1 x₁.1 1 = x₁.1 :=
        Fin.snoc_last _ _
      by_cases hd : dist y x₂.1 = dist y x₁.1 <;> simp [F, T, h0, h1, hd]
    rw [heq]
    convert (measurable_tsum_pts_dep (hg.comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_erasePt_pair.comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))))).comp
      ((measurable_const (a := ())).prodMk measurable_id) using 1
    ext ω; rfl
  filter_upwards [(lintegral_eq_zero_iff hmeas_sum).1 hsm] with ω hω x₁ hx₁ x₂ hx₂ hne hdist
  let u : Fin 2 → E := ![x₁, x₂]
  have hu_mem : u ∈ distinctTuples 2 ω.pts := by
    rw [mem_distinctTuples_iff]; refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact False.elim (hne hij) | exact False.elim (hne hij.symm)
    · rintro z ⟨i, rfl⟩; fin_cases i <;> assumption
  have hle := le_tsum (fun v : distinctTuples 2 ω.pts ↦ F (v.1, ω.eraseSet (range v.1))) ⟨u, hu_mem⟩
  have hFu : F (u, ω.eraseSet (range u)) = 1 := by have huT : u ∈ T := hdist; simp [F, huT]
  rw [hFu, hω] at hle; exact zero_lt_one.not_ge hle

/-- Under `poissonConfigMeasure z volume` on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`, `0 < z`),
for every `1 ≤ k` and fixed `y`, almost surely `y` belongs to `voronoiCellOrder ω.pts k x`
for a unique `x ∈ ω.pts`. -/
theorem ae_existsUnique_mem_voronoiCellOrder_poissonConfigMeasure {d : ℕ} [NeZero d]
    {z : ℝ≥0} (hz : 0 < z) {k : ℕ} (hk : 1 ≤ k) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∃! x, x ∈ ω.pts ∧ y ∈ voronoiCellOrder ω.pts k x := by
  filter_upwards [ae_pts_infinite_poissonConfigMeasure hz,
    ae_forall_dist_ne_poissonConfigMeasure z y] with ω hinf hdist
  classical
  obtain ⟨F, hFsub, hFfin, hFcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf k
  let R : ℝ := (insert y hFfin.toFinset).sup' (Finset.insert_nonempty y _) (dist y)
  let B_R := ω.pts ∩ Metric.closedBall y R
  have hBR_fin : B_R.Finite := ω.finite_inter Metric.isBounded_closedBall
  have hF_sub_BR : F ⊆ B_R := fun b hb ↦ ⟨hFsub hb, Metric.mem_closedBall.2 <| by
    rw [dist_comm]
    exact Finset.le_sup' (f := dist y) (Finset.mem_insert_of_mem (hFfin.mem_toFinset.2 hb))⟩
  obtain ⟨x, ⟨hxBR, hyx_BR⟩, _⟩ := existsUnique_mem_voronoiCellOrder_of_finite hBR_fin hk
    (hFcard ▸ Set.ncard_le_ncard hF_sub_BR hBR_fin) (fun b₁ hb₁ b₂ hb₂ ↦ hdist b₁ hb₁.1 b₂ hb₂.1)
  have hyx : y ∈ voronoiCellOrder ω.pts k x := by
    rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred] at hyx_BR ⊢
    refine ⟨hk, hxBR.1, fun b' hb' hne ↦ hdist b' hb' x hxBR.1 hne, ?_⟩
    have hset : {b' | b' ∈ ω.pts ∧ dist y b' < dist y x} =
        {b' | b' ∈ B_R ∧ dist y b' < dist y x} := by
      ext b'; simp only [Set.mem_ofPred_eq, B_R, mem_inter_iff, Metric.mem_closedBall]
      refine ⟨fun ⟨hb', hlt⟩ ↦ ⟨⟨hb', ?_⟩, hlt⟩, fun ⟨⟨hb', _⟩, hlt⟩ ↦ ⟨hb', hlt⟩⟩
      rw [dist_comm]; exact hlt.le.trans (dist_comm x y ▸ Metric.mem_closedBall.1 hxBR.2)
    rw [hset]; exact hyx_BR.2.2.2
  refine ⟨x, ⟨hxBR.1, hyx⟩, fun x' ⟨_, hyx'⟩ ↦ by_contra fun hne ↦ ?_⟩
  exact Set.disjoint_left.1 (disjoint_voronoiCellOrder_of_ne_site ω.pts k hne) hyx' hyx

private lemma measurable_volume_voronoiCellOrder_insert_pts {d : ℕ} (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      volume (voronoiCellOrder (insert x₀ ω.pts) k x₀) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ voronoiCellOrder (insert x₀ p.2.pts) k x₀}
  have hS : MeasurableSet S := measurableSet_mem_voronoiCellOrder_insert_pts k x₀
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      volume (voronoiCellOrder (insert x₀ ω.pts) k x₀)) =
      fun ω ↦ ∫⁻ y, S.indicator (fun _ ↦ 1) (y, ω) ∂volume := funext fun ω ↦ by
    have hsec : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, ω)) =
        (voronoiCellOrder (insert x₀ ω.pts) k x₀).indicator 1 := by
      ext y; by_cases hy : y ∈ voronoiCellOrder (insert x₀ ω.pts) k x₀
      · have hm : (y, ω) ∈ S := hy; rw [indicator_of_mem hm, indicator_of_mem hy, Pi.one_apply]
      · have hm : (y, ω) ∉ S := hy; rw [indicator_of_notMem hm, indicator_of_notMem hy]
    rw [hsec, lintegral_indicator_one
      (measurableSet_voronoiCellOrder_of_countable ((countable_pts ω).insert x₀) k x₀)]
  rw [heq]
  exact ((measurable_const.indicator hS).comp
    (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'

private lemma mem_voronoiCellOrder_insert_iff_sub {d : ℕ} (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ voronoiCellOrder (insert x ω.pts) k x ↔
      y - x ∈ voronoiCellOrder (insert 0 (ω.shift x).pts) k 0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) := IsometryEquiv.vaddConst (-x)
  have he_apply (u : EuclideanSpace ℝ (Fin d)) : e u = u - x := (sub_eq_add_neg u x).symm
  have himg : e '' insert x ω.pts = insert 0 (ω.shift x).pts := by
    ext z; simp only [mem_image, mem_insert_iff, PointConfig.pts_shift, he_apply]; constructor
    · rintro ⟨u, hux | hu, rfl⟩
      · rw [hux, sub_self]; exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨x, Or.inl rfl, sub_self x⟩
      · exact ⟨u, Or.inr hu, rfl⟩
  have hcell := voronoiCellOrder_image_isometryEquiv e (insert x ω.pts) k x
  rw [himg, he_apply x, sub_self] at hcell; rw [← hcell, ← he_apply y, e.injective.mem_set_image]

/-- **Slivnyak–Mecke Palm expected higher-order Voronoi volume (`ℝ≥0∞` form).** -/
theorem lintegral_voronoiAreaOrder_palm_poissonConfigMeasure {d : ℕ} [NeZero d]
    {lam_B : ℝ} (hlam : 0 < lam_B) {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, volume (voronoiCellOrder (insert x₀ ω.pts) k x₀)
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = ENNReal.ofReal (1 / lam_B) := by
  let E := EuclideanSpace ℝ (Fin d); let z : ℝ≥0 := Real.toNNReal lam_B
  have hz : 0 < z := Real.toNNReal_pos.2 hlam
  let P : Measure (PointConfig E) := poissonConfigMeasure z (volume : Measure E)
  have hstat := isStationaryConfigLaw_poissonConfigMeasure_volume d z
  have hshift_vol (x : E) (ω : PointConfig E) :
      volume (voronoiCellOrder (insert x ω.pts) k x) =
        volume (voronoiCellOrder (insert 0 (ω.shift x).pts) k 0) := by
    have hset : voronoiCellOrder (insert x ω.pts) k x =
        x +ᵥ voronoiCellOrder (insert 0 (ω.shift x).pts) k 0 := by
      ext y; rw [mem_voronoiCellOrder_insert_iff_sub]; simp_rw [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun hy ↦ ⟨y - x, hy, add_sub_cancel x y⟩,
        fun ⟨u, hu, hux⟩ ↦ by rwa [← hux, add_sub_cancel_left]⟩
    rw [hset, measure_vadd]
  simp_rw [hshift_vol x₀]
  rw [← lintegral_map (measurable_volume_voronoiCellOrder_insert_pts k 0)
    (PointConfig.measurable_shift x₀), isStationaryConfigLaw_iff.1 hstat x₀]
  let W : Set E := halfOpenUnitCube d
  let S_ord : Set (E × E × PointConfig E) := {q | q.2.1 ∈ voronoiCellOrder q.2.2.pts k q.1}
  have hS_ord : MeasurableSet S_ord := measurableSet_mem_voronoiCellOrder_pts k
  let F : E × PointConfig E → ℝ≥0∞ :=
    fun p ↦ ∫⁻ y in W, S_ord.indicator (fun _ ↦ 1) (p.1, y, p.2) ∂volume
  have hF_meas : Measurable F := ((measurable_const.indicator hS_ord).comp
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
  have hwayA : ∫⁻ ω, (∑' x : ω.pts, F (x.1, ω)) ∂P = 1 := by
    have hswap1 (ω : PointConfig E) : (∑' x : ω.pts, F (x.1, ω)) =
        ∫⁻ y in W, (∑' x : ω.pts, S_ord.indicator (fun _ ↦ 1) (x.1, y, ω)) ∂volume := by
      have : Countable ω.pts := (countable_pts ω).to_subtype
      exact (lintegral_tsum fun x : ω.pts ↦ ((measurable_const.indicator hS_ord).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable).symm
    simp_rw [hswap1]
    have hsum_meas : Measurable fun p : E × PointConfig E ↦
        ∑' x : p.2.pts, S_ord.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, p.1, p.2) := by
      convert measurable_tsum_pts_dep (((measurable_const (a := (1 : ℝ≥0∞))).indicator hS_ord).comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) using 1
      ext p; rfl
    have hswapA_m : Measurable (Function.uncurry fun (ω : PointConfig E) (y : E) ↦
        ∑' x : ω.pts, S_ord.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y, ω)) := by
      convert hsum_meas.comp (measurable_snd.prodMk measurable_fst) using 1; ext ⟨ω, y⟩; rfl
    rw [lintegral_lintegral_swap hswapA_m.aemeasurable]
    have hy_one (y : E) :
        (∫⁻ ω, (∑' x : ω.pts, S_ord.indicator (fun _ ↦ 1) (x.1, y, ω)) ∂P) = 1 := by
      have hae : (fun ω : PointConfig E ↦
          ∑' x : ω.pts, S_ord.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y, ω)) =ᵐ[P] fun _ ↦ 1 := by
        filter_upwards [ae_existsUnique_mem_voronoiCellOrder_poissonConfigMeasure hz hk y]
          with ω ⟨x, ⟨hxω, hyx⟩, huniq⟩
        rw [tsum_eq_single ⟨x, hxω⟩]
        · have hm : (x, y, ω) ∈ S_ord := hyx; simp [hm]
        · intro z hz
          have hnot : (z.1, y, ω) ∉ S_ord := fun hyz ↦ hz (Subtype.ext (huniq z.1 ⟨z.2, hyz⟩))
          simp [hnot]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    simp_rw [hy_one]
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
    exact volume_halfOpenUnitCube d
  have hwayB : ∫⁻ ω, (∑' x : ω.pts, F (x.1, ω)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ η, volume (voronoiCellOrder (insert 0 η.pts) k 0) ∂P := by
    rw [lintegral_tsum_poissonConfigMeasure z (volume : Measure E) hF_meas]; congr 1
    let S₀ : Set (E × PointConfig E) := {p | p.1 ∈ voronoiCellOrder (insert 0 p.2.pts) k 0}
    have hS₀ : MeasurableSet S₀ := measurableSet_mem_voronoiCellOrder_insert_pts k 0
    have hx_eq (x : E) : (∫⁻ ω, F (x, ω.insertPt x) ∂P) =
        ∫⁻ η, ∫⁻ y in W, S₀.indicator (fun _ ↦ 1) (y - x, η) ∂volume ∂P := by
      let h_x : PointConfig E → ℝ≥0∞ :=
        fun η ↦ ∫⁻ y in W, S₀.indicator (fun _ ↦ 1) (y - x, η) ∂volume
      have hh_x : Measurable h_x := ((measurable_const.indicator hS₀).comp
        ((measurable_snd.sub measurable_const).prodMk measurable_fst)).lintegral_prod_right'
      have hcongr (ω : PointConfig E) : F (x, ω.insertPt x) = h_x (ω.shift x) := by
        dsimp [F, h_x]; refine lintegral_congr fun y ↦ ?_
        have hiff : ((x, y, ω.insertPt x) ∈ S_ord) ↔ ((y - x, ω.shift x) ∈ S₀) := by
          dsimp only [S_ord, S₀, mem_ofPred_eq]; rw [PointConfig.pts_insertPt]
          exact mem_voronoiCellOrder_insert_iff_sub k x ω y
        by_cases h : (x, y, ω.insertPt x) ∈ S_ord
        · rw [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (hiff.not.1 h)]
      simp_rw [hcongr]
      rw [← lintegral_map hh_x (PointConfig.measurable_shift x),
        isStationaryConfigLaw_iff.1 hstat x]
    rw [show (∫⁻ x : E, ∫⁻ ω, F (x, ω.insertPt x) ∂P ∂volume) =
      ∫⁻ x : E, ∫⁻ η, ∫⁻ y in W, S₀.indicator (fun _ ↦ 1) (y - x, η) ∂volume ∂P ∂volume from
        lintegral_congr hx_eq]
    have hjoint1 : AEMeasurable (Function.uncurry fun (x : E) (η : PointConfig E) ↦
        ∫⁻ y in W, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y - x, η) ∂volume)
        ((volume : Measure E).prod P) :=
      (((measurable_const.indicator hS₀).comp ((measurable_snd.sub
        (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))).lintegral_prod_right').aemeasurable
    rw [lintegral_lintegral_swap hjoint1]; refine lintegral_congr fun η ↦ ?_
    have hjoint2 : AEMeasurable (Function.uncurry fun (x : E) (y : E) ↦
        S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y - x, η))
        ((volume : Measure E).prod (volume.restrict W)) :=
      ((measurable_const.indicator hS₀).comp
        ((measurable_snd.sub measurable_fst).prodMk measurable_const)).aemeasurable
    rw [lintegral_lintegral_swap hjoint2]
    have hy_const (y : E) : (∫⁻ x : E, S₀.indicator (fun _ ↦ 1) (y - x, η) ∂volume) =
        volume (voronoiCellOrder (insert 0 η.pts) k 0) := by
      rw [lintegral_sub_left_eq_self (fun u ↦ S₀.indicator (fun _ ↦ 1) (u, η)) y]
      have hsec : (fun u : E ↦ S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, η)) =
          (voronoiCellOrder (insert 0 η.pts) k 0).indicator 1 := by
        ext u; by_cases hu : u ∈ voronoiCellOrder (insert 0 η.pts) k 0
        · have hm : (u, η) ∈ S₀ := hu; rw [indicator_of_mem hm, indicator_of_mem hu, Pi.one_apply]
        · have hm : (u, η) ∉ S₀ := hu; rw [indicator_of_notMem hm, indicator_of_notMem hu]
      rw [hsec, lintegral_indicator_one
        (measurableSet_voronoiCellOrder_of_countable ((countable_pts η).insert 0) k 0)]
    simp_rw [hy_const]
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      show (volume : Measure E) W = 1 from volume_halfOpenUnitCube d, mul_one]
  have hmul_eq := hwayB.symm.trans hwayA
  have hinv : (∫⁻ η, volume (voronoiCellOrder (insert 0 η.pts) k 0) ∂P) = (z : ℝ≥0∞)⁻¹ := by
    rw [← one_mul (∫⁻ η, _ ∂P),
      ← ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hz.ne') ENNReal.coe_ne_top,
      mul_assoc, hmul_eq, mul_one]
  rw [hinv, show (z : ℝ≥0∞) = ENNReal.ofReal lam_B by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlam.le],
    ← ENNReal.ofReal_inv_of_pos hlam, one_div]

/-- Bochner integrability of the $k$-th order Voronoi area under the Euclidean Poisson Palm law. -/
theorem integrable_voronoiAreaOrder_palm_poissonConfigMeasure {d : ℕ} [NeZero d]
    {lam_B : ℝ} (hlam : 0 < lam_B) {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ voronoiAreaOrder volume (insert x₀ ω.pts) k x₀)
      (poissonConfigMeasure (Real.toNNReal lam_B) volume) := by
  simp_rw [voronoiAreaOrder_def, measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    (measurable_volume_voronoiCellOrder_insert_pts k x₀).aemeasurable
    (lintegral_voronoiAreaOrder_palm_poissonConfigMeasure hlam hk x₀ ▸ ENNReal.ofReal_ne_top)

/-- **Exact Euclidean Palm mean $k$-th order Voronoi area:** $\mathbb{E}[X_k] = 1 / \lambda_B$. -/
theorem integral_voronoiAreaOrder_palm_poissonConfigMeasure {d : ℕ} [NeZero d]
    {lam_B : ℝ} (hlam : 0 < lam_B) {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, voronoiAreaOrder volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = 1 / lam_B := by
  have hmeas := measurable_volume_voronoiCellOrder_insert_pts k x₀
  have hlint := lintegral_voronoiAreaOrder_palm_poissonConfigMeasure hlam hk x₀
  simp_rw [voronoiAreaOrder_def, measureReal_def]
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas (hlint ▸ ENNReal.ofReal_ne_top)),
    hlint, ENNReal.toReal_ofReal (by positivity)]

private lemma voronoiAreaLe_palm_ae_eq_sum {d : ℕ} [NeZero d] {lam_B : ℝ} (hlam : 0 < lam_B)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      voronoiAreaLe volume (insert x₀ ω.pts) k x₀) =ᵐ[
        poissonConfigMeasure (Real.toNNReal lam_B) volume]
      fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
        voronoiAreaOrder volume (insert x₀ ω.pts) j x₀ := by
  have hae_fin : ∀ᵐ ω ∂poissonConfigMeasure (Real.toNNReal lam_B)
      (volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ j : Finset.Icc 1 k,
        volume (voronoiCellOrder (insert x₀ ω.pts) j.1 x₀) ≠ ∞ :=
    ae_all_iff.2 fun j ↦ (ae_lt_top (measurable_volume_voronoiCellOrder_insert_pts j.1 x₀)
      (lintegral_voronoiAreaOrder_palm_poissonConfigMeasure hlam (Finset.mem_Icc.1 j.2).1 x₀ ▸
        ENNReal.ofReal_ne_top)).mono fun _ h ↦ h.ne
  exact hae_fin.mono fun ω hfin ↦ voronoiAreaLe_eq_sum_voronoiAreaOrder volume
    ((countable_pts ω).insert x₀) k x₀ fun j hj ↦ hfin ⟨j, hj⟩

/-- Bochner integrability of the cumulative $\le k$-th order Voronoi area under the Palm law. -/
theorem integrable_voronoiAreaLe_palm_poissonConfigMeasure {d : ℕ} [NeZero d]
    {lam_B : ℝ} (hlam : 0 < lam_B) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ voronoiAreaLe volume (insert x₀ ω.pts) k x₀)
      (poissonConfigMeasure (Real.toNNReal lam_B) volume) :=
  (integrable_finsetSum (Finset.Icc 1 k) fun _ hj ↦
    integrable_voronoiAreaOrder_palm_poissonConfigMeasure hlam (Finset.mem_Icc.1 hj).1 x₀).congr
    (voronoiAreaLe_palm_ae_eq_sum hlam k x₀).symm

/-- **Exact Euclidean Palm mean cumulative Voronoi area** ($k / \lambda_B$). -/
theorem integral_voronoiAreaLe_palm_poissonConfigMeasure {d : ℕ} [NeZero d]
    {lam_B : ℝ} (hlam : 0 < lam_B) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, voronoiAreaLe volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = (k : ℝ) / lam_B := by
  rw [integral_congr_ae (voronoiAreaLe_palm_ae_eq_sum hlam k x₀),
    integral_finsetSum (Finset.Icc 1 k) fun _ hj ↦
      integrable_voronoiAreaOrder_palm_poissonConfigMeasure hlam (Finset.mem_Icc.1 hj).1 x₀]
  have hsum : ∑ j ∈ Finset.Icc 1 k,
      (∫ ω, voronoiAreaOrder volume (insert x₀ ω.pts) j x₀
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume) = ∑ _ ∈ Finset.Icc 1 k, (1 / lam_B) :=
    Finset.sum_congr rfl fun _ hj ↦
      integral_voronoiAreaOrder_palm_poissonConfigMeasure hlam (Finset.mem_Icc.1 hj).1 x₀
  rw [hsum, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one_div]

/-- At unit intensity $\lambda_B = 1$, $\mathbb{E}[X_{\le k}] = k$. -/
theorem integral_voronoiAreaLe_palm_poissonConfigMeasure_one {d : ℕ} [NeZero d]
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, voronoiAreaLe volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure 1 volume = (k : ℝ) := by
  simpa using integral_voronoiAreaLe_palm_poissonConfigMeasure (d := d) zero_lt_one k x₀

/-- Planar (`Fin 2`) Slivnyak–Mecke Palm expected $k$-th order Voronoi area in `ℝ≥0∞`. -/
theorem lintegral_voronoiAreaOrder_palm_poissonConfigMeasure_finTwo {lam_B : ℝ} (hlam : 0 < lam_B)
    {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ ω, volume (voronoiCellOrder (insert x₀ ω.pts) k x₀)
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = ENNReal.ofReal (1 / lam_B) :=
  lintegral_voronoiAreaOrder_palm_poissonConfigMeasure hlam hk x₀

/-- Planar (`Fin 2`) exact Palm expected $k$-th order Voronoi area ($1 / \lambda_B$). -/
theorem integral_voronoiAreaOrder_palm_poissonConfigMeasure_finTwo {lam_B : ℝ} (hlam : 0 < lam_B)
    {k : ℕ} (hk : 1 ≤ k) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, voronoiAreaOrder volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = 1 / lam_B :=
  integral_voronoiAreaOrder_palm_poissonConfigMeasure hlam hk x₀

/-- Planar (`Fin 2`) exact Palm expected cumulative Voronoi area ($k / \lambda_B$). -/
theorem integral_voronoiAreaLe_palm_poissonConfigMeasure_finTwo {lam_B : ℝ} (hlam : 0 < lam_B)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, voronoiAreaLe volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure (Real.toNNReal lam_B) volume = (k : ℝ) / lam_B :=
  integral_voronoiAreaLe_palm_poissonConfigMeasure hlam k x₀

/-- Planar (`Fin 2`) unit-intensity Palm expected cumulative Voronoi area ($k$). -/
theorem integral_voronoiAreaLe_palm_poissonConfigMeasure_finTwo_one (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, voronoiAreaLe volume (insert x₀ ω.pts) k x₀
        ∂poissonConfigMeasure 1 volume = (k : ℝ) :=
  integral_voronoiAreaLe_palm_poissonConfigMeasure_one k x₀

end PalmVoronoiArea

/-! ### 2. Gamma Area Fits and Compound Poisson–Gamma Degree Distribution -/

section GammaAreaFit

/-- Weaire / Járai-Szabó first-order planar Poisson–Voronoi Gamma density ($a = b = 3.5$). -/
theorem gammaPDFReal_three_point_five {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal (3.5 : ℝ) (3.5 : ℝ) x =
      (3.5 : ℝ) ^ (3.5 : ℝ) / Real.Gamma (3.5 : ℝ) * x ^ (2.5 : ℝ) * Real.exp (-(3.5 * x)) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]; norm_num

/-- The Weaire / Járai-Szabó $\mathrm{Gamma}(3.5, 3.5)$ area distribution has unit mean. -/
theorem integral_id_gammaMeasure_three_point_five :
    (∫ x, x ∂gammaMeasure (3.5 : ℝ) (3.5 : ℝ)) = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Two-parameter Gamma CDF $F(x) = \gamma(a, b x) / \Gamma(a)$ ($a, b > 0$). -/
theorem cdf_gammaMeasure_eq_lowerIncompleteGamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cdf (gammaMeasure a b) x = TauCeti.lowerIncompleteGamma a (b * x) / Real.Gamma a := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq ha hb x, TauCeti.regularizedGamma_eq_div]

/-- Mean-matching for `gammaMeasure a b` ($a, b > 0$): expectation equals $k$ iff $a = k b$. -/
theorem integral_id_gammaMeasure_eq_natCast_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ x, x ∂gammaMeasure a b) = (k : ℝ) ↔ a = (k : ℝ) * b := by
  rw [TauCeti.Probability.integral_id_gammaMeasure ha hb, div_eq_iff hb.ne']

/-- Rate-form mean-matching for `gammaMeasure a b` ($a, b > 0$, $k \ge 1$): iff $b = a / k$. -/
theorem integral_id_gammaMeasure_eq_natCast_iff_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) : (∫ x, x ∂gammaMeasure a b) = (k : ℝ) ↔ b = a / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [integral_id_gammaMeasure_eq_natCast_iff ha hb k, eq_div_iff hk0, mul_comm, eq_comm]

/-- One-parameter Gamma law $\mathrm{Gamma}(a, a / k)$ fitted to cumulative area $X_{\le k}$. -/
noncomputable def fittedVoronoiAreaMeasure (k : ℕ) (a : ℝ) : Measure ℝ :=
  gammaMeasure a (a / (k : ℝ))
lemma fittedVoronoiAreaMeasure_def (k : ℕ) (a : ℝ) :
    fittedVoronoiAreaMeasure k a = gammaMeasure a (a / (k : ℝ)) := by rfl

/-- For $k \ge 1$ and $a > 0$, `fittedVoronoiAreaMeasure k a` is a probability measure. -/
theorem isProbabilityMeasure_fittedVoronoiAreaMeasure {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (fittedVoronoiAreaMeasure k a) := by
  rw [fittedVoronoiAreaMeasure_def]
  exact isProbabilityMeasure_gammaMeasure ha (div_pos ha (Nat.cast_pos.2 (by omega)))

/-- For $k \ge 1$ and $a > 0$, `fittedVoronoiAreaMeasure k a` has exact mean $k$. -/
theorem integral_id_fittedVoronoiAreaMeasure {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    (∫ x, x ∂fittedVoronoiAreaMeasure k a) = (k : ℝ) := by
  rw [fittedVoronoiAreaMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure ha (div_pos ha (Nat.cast_pos.2 (by omega)))]
  field_simp [ha.ne']

/-- Closed-form density of the one-parameter Gamma Voronoi area fit ($k \ge 1$, $a > 0$). -/
theorem gammaPDFReal_fittedVoronoiArea {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) : gammaPDFReal a (a / (k : ℝ)) x =
      a ^ a / ((k : ℝ) ^ a * Real.Gamma a) * x ^ (a - 1) * Real.exp (-(a / (k : ℝ) * x)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.div_rpow ha.le hk_pos.le, div_div]

/-- CDF of `fittedVoronoiAreaMeasure k a`: $\gamma(a, \frac{a}{k} x) / \Gamma(a)$. -/
theorem cdf_fittedVoronoiAreaMeasure {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    cdf (fittedVoronoiAreaMeasure k a) x =
      TauCeti.lowerIncompleteGamma a (a / (k : ℝ) * x) / Real.Gamma a := by
  rw [fittedVoronoiAreaMeasure_def,
    cdf_gammaMeasure_eq_lowerIncompleteGamma_div ha (div_pos ha (Nat.cast_pos.2 (by omega)))]

/-- Rescaling `fittedVoronoiAreaMeasure k a` by $(x \mapsto x / \lambda_B)$ yields
$\mathrm{Gamma}(a, \lambda_B a / k)$. -/
theorem fittedVoronoiAreaMeasure_map_div (k : ℕ) (a : ℝ) {lam_B : ℝ} (hlamB : 0 < lam_B) :
    (fittedVoronoiAreaMeasure k a).map (· / lam_B) = gammaMeasure a (lam_B * a / (k : ℝ)) := by
  have hdiv : (fun x : ℝ ↦ x / lam_B) = (lam_B⁻¹ * ·) := funext fun x ↦ div_eq_inv_mul x lam_B
  rw [fittedVoronoiAreaMeasure_def, hdiv,
    TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.2 hlamB), div_inv_eq_mul]
  congr 1; ring

/-- `(fittedVoronoiAreaMeasure k a).map (· / lam_B)` has mean $k / \lambda_B$. -/
theorem integral_id_map_div_fittedVoronoiAreaMeasure {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    {lam_B : ℝ} (hlamB : 0 < lam_B) :
    (∫ x, x ∂(fittedVoronoiAreaMeasure k a).map (· / lam_B)) = (k : ℝ) / lam_B := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [fittedVoronoiAreaMeasure_map_div k a hlamB,
    TauCeti.Probability.integral_id_gammaMeasure ha (div_pos (mul_pos hlamB ha) hk_pos)]
  field_simp [ha.ne', hlamB.ne', hk_pos.ne']

end GammaAreaFit

section CompoundPoissonGamma

/-- Compound Poisson–Gamma degree distribution on $\mathbb{N}$ with order $k$, shape $a$, and
intensity ratio $\lambda = \lambda_A / \lambda_B$. -/
noncomputable def compoundPoissonGammaMeasure (k : ℕ) (a lam : ℝ) : Measure ℕ :=
  TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a))
lemma compoundPoissonGammaMeasure_def (k : ℕ) (a lam : ℝ) :
    compoundPoissonGammaMeasure k a lam =
      TauCeti.Probability.negativeBinomialMeasure a (a / ((k : ℝ) * lam + a)) := by rfl

private lemma compoundPoissonGamma_param (k : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    0 < (k : ℝ) * lam + a ∧ 0 < a / ((k : ℝ) * lam + a) ∧ a / ((k : ℝ) * lam + a) ≤ 1 := by
  have hden : 0 < (k : ℝ) * lam + a := by positivity
  exact ⟨hden, div_pos ha hden, (div_le_one hden).2 (le_add_of_nonneg_left (by positivity))⟩

/-- For $a > 0$ and $\lambda \ge 0$, `compoundPoissonGammaMeasure k a lam` is a probability law. -/
theorem isProbabilityMeasure_compoundPoissonGammaMeasure (k : ℕ) {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 ≤ lam) : IsProbabilityMeasure (compoundPoissonGammaMeasure k a lam) := by
  obtain ⟨_, hp, hp1⟩ := compoundPoissonGamma_param k ha hlam
  rw [compoundPoissonGammaMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le hp hp1

/-- PMF formula for `compoundPoissonGammaMeasure k a lam` ($a > 0$, $\lambda \ge 0$). -/
theorem compoundPoissonGammaMeasure_real_singleton (k : ℕ) {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 ≤ lam) (n : ℕ) :
    (compoundPoissonGammaMeasure k a lam).real {n} =
      Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma a) *
        (a ^ a * ((k : ℝ) * lam) ^ n / ((k : ℝ) * lam + a) ^ (a + (n : ℝ))) := by
  obtain ⟨hden, hp, hp1⟩ := compoundPoissonGamma_param k ha hlam
  have h1mp : 1 - a / ((k : ℝ) * lam + a) = ((k : ℝ) * lam) / ((k : ℝ) * lam + a) := by
    field_simp [hden.ne']; ring
  rw [compoundPoissonGammaMeasure_def,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton ha.le hp hp1 n,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma ha.ne' n,
    ← Real.Gamma_nat_eq_factorial n, Real.rpow_eq_pow, Real.div_rpow ha.le hden.le,
    h1mp, div_pow, Real.rpow_add hden, Real.rpow_natCast]
  field_simp [hden.ne', (Real.rpow_pos_of_pos hden a).ne', (Real.Gamma_pos_of_pos ha).ne',
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne']

/-- Pushing `fittedVoronoiAreaMeasure k a` into `mixedPoissonMeasure` produces
`compoundPoissonGammaMeasure k a (lam_A / lam_B)`. -/
theorem mixedPoissonMeasure_fittedVoronoiArea_eq_compoundPoissonGamma {k : ℕ} (hk : 1 ≤ k)
    {a lam_A lam_B : ℝ} (ha : 0 < a) (hlamA : 0 ≤ lam_A) (hlamB : 0 < lam_B) :
    TauCeti.Probability.mixedPoissonMeasure
        ((fittedVoronoiAreaMeasure k a).map fun x ↦ Real.toNNReal (lam_A * (x / lam_B))) =
      compoundPoissonGammaMeasure k a (lam_A / lam_B) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hc : 0 < a / (k : ℝ) := div_pos ha hk_pos
  let w : ℝ≥0 := Real.toNNReal (lam_A / lam_B)
  have hw_coe : (w : ℝ) = lam_A / lam_B := Real.coe_toNNReal _ (div_nonneg hlamA hlamB.le)
  rw [TauCeti.Probability.mixedPoissonMeasure_def, fittedVoronoiAreaMeasure_def,
    Measure.bind_map (by fun_prop) (by fun_prop)]
  have hkern : (fun x : ℝ ↦ poissonMeasure (Real.toNNReal (lam_A * (x / lam_B)))) =
      fun x : ℝ ↦ poissonMeasure (w * Real.toNNReal x) := by
    ext x; rw [show lam_A * (x / lam_B) = (lam_A / lam_B) * x by ring,
      Real.toNNReal_mul (div_nonneg hlamA hlamB.le)]
  rw [hkern, TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal ha hc w,
    compoundPoissonGammaMeasure_def, hw_coe]; congr 1
  have hden1 : a / (k : ℝ) + lam_A / lam_B ≠ 0 :=
    (add_pos_of_pos_of_nonneg hc (div_nonneg hlamA hlamB.le)).ne'
  have hden2 : (k : ℝ) * (lam_A / lam_B) + a ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hk_pos.le (div_nonneg hlamA hlamB.le)) ha).ne'
  field_simp [hk_pos.ne', hden1, hden2]; ring

/-- Exact mixed-Poisson integral over $(0, \infty)$ against the fitted Gamma Voronoi density. -/
theorem integral_poisson_fittedVoronoiArea_eq {k : ℕ} (hk : 1 ≤ k)
    {a lam_A lam_B : ℝ} (ha : 0 < a) (hlamA : 0 ≤ lam_A) (hlamB : 0 < lam_B) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        ((lam_A * (x / lam_B)) ^ n / (n.factorial : ℝ) * Real.exp (-(lam_A * (x / lam_B)))) *
          gammaPDFReal a (a / (k : ℝ)) x =
      Real.Gamma ((n : ℝ) + a) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma a) *
        (a ^ a * ((k : ℝ) * (lam_A / lam_B)) ^ n /
          ((k : ℝ) * (lam_A / lam_B) + a) ^ (a + (n : ℝ))) := by
  have hc : 0 < a / (k : ℝ) := div_pos ha (Nat.cast_pos.2 (by omega))
  have hlam : 0 ≤ lam_A / lam_B := div_nonneg hlamA hlamB.le
  have hsupp : ∀ᵐ x ∂fittedVoronoiAreaMeasure k a, 0 ≤ x := by
    rw [fittedVoronoiAreaMeasure_def]
    exact (TauCeti.Probability.ae_pos_gammaMeasure a (a / (k : ℝ))).mono fun _ hx ↦ hx.le
  have hmix := mixedPoissonMeasure_map_mul_real_singleton hsupp hlam n
  have hmap_eq : ((fittedVoronoiAreaMeasure k a).map fun x ↦ Real.toNNReal ((lam_A / lam_B) * x)) =
      (fittedVoronoiAreaMeasure k a).map fun x ↦ Real.toNNReal (lam_A * (x / lam_B)) := by
    congr 1; funext x; congr 1; ring
  rw [hmap_eq, mixedPoissonMeasure_fittedVoronoiArea_eq_compoundPoissonGamma hk ha hlamA hlamB,
    compoundPoissonGammaMeasure_real_singleton k ha hlam n] at hmix
  rw [hmix, fittedVoronoiAreaMeasure_def,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, smul_eq_mul,
    show (lam_A / lam_B) * x = lam_A * (x / lam_B) by ring]; ring

/-- Product-space $AB$-graph degree theorem for a random measurable region $V$ whose area has law
`(fittedVoronoiAreaMeasure k a).map (· / lam_B)`. -/
theorem hasLaw_abPointCount_prod_of_fittedVoronoiArea {Ω_A Ω_B E : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_B] [MeasurableSpace E]
    {P_A : Measure Ω_A} {P_B : Measure Ω_B} {N_A : Ω_A → Measure E} {μ : Measure E}
    {k : ℕ} (hk : 1 ≤ k) {a lam_A lam_B : ℝ} (ha : 0 < a) (hlamA : 0 ≤ lam_A) (hlamB : 0 < lam_B)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    {V : Ω_B → Set E} (hV : ∀ ω_B, MeasurableSet (V ω_B) ∧ μ (V ω_B) ≠ ⊤)
    (hArea : HasLaw (fun ω_B ↦ μ.real (V ω_B))
      ((fittedVoronoiAreaMeasure k a).map (· / lam_B)) P_B)
    {D : Ω_A × Ω_B → ℕ} (hD_meas : Measurable D)
    (hD_ae : D =ᵐ[P_A.prod P_B] fun p ↦ abPointCount N_A (V p.2) p.1) :
    HasLaw D (compoundPoissonGammaMeasure k a (lam_A / lam_B)) (P_A.prod P_B) := by
  let _ : IsProbabilityMeasure (fittedVoronoiAreaMeasure k a) :=
    isProbabilityMeasure_fittedVoronoiAreaMeasure hk ha
  let _ : IsProbabilityMeasure P_B := ⟨by
    have hu := Measure.map_apply_of_aemeasurable hArea.aemeasurable MeasurableSet.univ
    rw [preimage_univ] at hu
    rw [← hu, hArea.map_eq, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hprod := hasLaw_abPointCount_prod hN hlamA hV hArea.aemeasurable hD_meas hD_ae
  rwa [hArea.map_eq, Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def,
    mixedPoissonMeasure_fittedVoronoiArea_eq_compoundPoissonGamma hk ha hlamA hlamB] at hprod

/-- At $a = 2k$, `compoundPoissonGammaMeasure` coincides with the 1D compound Poisson–Erlang law. -/
theorem compoundPoissonGammaMeasure_two_mul_eq {k : ℕ} (hk : 1 ≤ k)
    {lam_A lam_B : ℝ} (hlamA : 0 ≤ lam_A) (hlamB : 0 < lam_B) :
    compoundPoissonGammaMeasure k (2 * (k : ℝ)) (lam_A / lam_B) =
      TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
        (2 * lam_B / (2 * lam_B + lam_A)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hden1 : 0 < 2 * lam_B + lam_A := by positivity
  have hden2 : 0 < (k : ℝ) * (lam_A / lam_B) + 2 * (k : ℝ) := by positivity
  rw [compoundPoissonGammaMeasure_def]; congr 1
  field_simp [hk_pos.ne', hlamB.ne', hden1.ne', hden2.ne']; ring

end CompoundPoissonGamma

section CompoundPoissonGammaMoments

/-- Mean of `compoundPoissonGammaMeasure k a lam` ($a > 0$, $\lambda \ge 0$): $k \lambda$. -/
theorem integral_id_compoundPoissonGammaMeasure (k : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    (∫ x, x ∂(compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) = (k : ℝ) * lam := by
  obtain ⟨hden, hp, hp1⟩ := compoundPoissonGamma_param k ha hlam
  rw [compoundPoissonGammaMeasure_def,
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure ha.le hp hp1]
  field_simp [ha.ne', hden.ne']; ring

/-- Second raw moment of `compoundPoissonGammaMeasure k a lam` ($a > 0$, $\lambda \ge 0$). -/
theorem integral_sq_compoundPoissonGammaMeasure (k : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    (∫ x, x ^ 2 ∂(compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) =
      (k : ℝ) * lam * (1 + (k : ℝ) * lam + (k : ℝ) * lam / a) := by
  obtain ⟨hden, hp, hp1⟩ := compoundPoissonGamma_param k ha hlam
  rw [compoundPoissonGammaMeasure_def,
    TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure ha.le hp hp1]
  field_simp [ha.ne', hden.ne']; ring

/-- Variance of `compoundPoissonGammaMeasure k a lam` ($a > 0$, $\lambda \ge 0$). -/
theorem variance_id_compoundPoissonGammaMeasure (k : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    variance id ((compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) =
      (k : ℝ) * lam + ((k : ℝ) * lam) ^ 2 / a := by
  obtain ⟨hden, hp, hp1⟩ := compoundPoissonGamma_param k ha hlam
  rw [compoundPoissonGammaMeasure_def,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure ha.le hp hp1]
  field_simp [ha.ne', hden.ne']; ring

/-- Coefficient of variation of `compoundPoissonGammaMeasure k a lam`. -/
theorem coeffOfVariation_compoundPoissonGammaMeasure {k : ℕ} (hk : 1 ≤ k) {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) :
    coeffOfVariation id ((compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) =
      Real.sqrt (1 / ((k : ℝ) * lam) + 1 / a) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  obtain ⟨hden, hp, _⟩ := compoundPoissonGamma_param k ha hlam.le
  have hp1 : a / ((k : ℝ) * lam + a) < 1 := (div_lt_one hden).2 (by linarith [mul_pos hk_pos hlam])
  rw [compoundPoissonGammaMeasure_def,
    coeffOfVariation_id_map_cast_negativeBinomialMeasure ha hp hp1]
  congr 2; field_simp [ha.ne', hden.ne', hk_pos.ne', hlam.ne']; ring

/-- Strict decrease of the compound Poisson–Gamma coefficient of variation when $k_1 < k_2$ and
$0 < a_1 \le a_2$. -/
theorem coeffOfVariation_compoundPoissonGammaMeasure_lt_of_lt {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) {a₁ a₂ lam : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hlam : 0 < lam) :
    coeffOfVariation id ((compoundPoissonGammaMeasure k₂ a₂ lam).map (Nat.cast : ℕ → ℝ)) <
      coeffOfVariation id ((compoundPoissonGammaMeasure k₁ a₁ lam).map (Nat.cast : ℕ → ℝ)) := by
  have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.2 (by omega)
  have ha₂ : 0 < a₂ := ha₁.trans_le ha
  rw [coeffOfVariation_compoundPoissonGammaMeasure (by omega) ha₂ hlam,
    coeffOfVariation_compoundPoissonGammaMeasure hk₁ ha₁ hlam]
  exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_of_lt_of_le
    (one_div_lt_one_div_of_lt (mul_pos hk₁_pos hlam)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hk) hlam)) (one_div_le_one_div_of_le ha₁ ha))

/-- Comparison against the hexagonal-grid Poisson degree law: for $k \ge 1$, $a > 0$, and
$\lambda > 0$, the Poisson$(k \lambda)$ coefficient of variation is strictly smaller than that of
`compoundPoissonGammaMeasure k a lam`. -/
theorem coeffOfVariation_poissonMeasure_lt_compoundPoissonGammaMeasure {k : ℕ} (hk : 1 ≤ k)
    {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    coeffOfVariation id
        ((poissonMeasure (Real.toNNReal ((k : ℝ) * lam))).map (Nat.cast : ℕ → ℝ)) <
      coeffOfVariation id ((compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) := by
  have hkl : 0 < (k : ℝ) * lam := mul_pos (Nat.cast_pos.2 (by omega)) hlam
  rw [coeffOfVariation_id_map_cast_poissonMeasure (Real.toNNReal_pos.2 hkl),
    Real.coe_toNNReal _ hkl.le, coeffOfVariation_compoundPoissonGammaMeasure hk ha hlam,
    Real.rpow_neg hkl.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, one_div]
  exact Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ (one_div_pos.2 ha))

/-- Comparison against the 1D compound Poisson–Erlang law (`compoundPoissonGammaMeasure k (2 * k)
lam`): when $a > 2k$, `compoundPoissonGammaMeasure k a lam` has strictly smaller coefficient of
variation than the 1D compound Poisson–Erlang degree law. -/
theorem coeffOfVariation_compoundPoissonGammaMeasure_lt_poissonErlang {k : ℕ} (hk : 1 ≤ k)
    {a lam : ℝ} (ha : 2 * (k : ℝ) < a) (hlam : 0 < lam) :
    coeffOfVariation id ((compoundPoissonGammaMeasure k a lam).map (Nat.cast : ℕ → ℝ)) <
      coeffOfVariation id
        ((compoundPoissonGammaMeasure k (2 * (k : ℝ)) lam).map (Nat.cast : ℕ → ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h2k : 0 < 2 * (k : ℝ) := by positivity
  have ha0 : 0 < a := h2k.trans ha
  rw [coeffOfVariation_compoundPoissonGammaMeasure hk ha0 hlam,
    coeffOfVariation_compoundPoissonGammaMeasure hk h2k hlam]
  exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right (one_div_lt_one_div_of_lt h2k ha) _)

end CompoundPoissonGammaMoments


/-! ### 3. Mean-1 Log-Normal Shadowing Model and Shadowed Higher-Order Voronoi Cells -/


section ShadowedCells

variable {E : Type*} [PseudoMetricSpace E]

/-- Shadowed distance $d^*(x, y) := d(y, x) / s$ from base station $x$ to user $y$. -/
noncomputable def shadowedDist (x y : E) (s : ℝ) : ℝ := dist y x / s
lemma shadowedDist_def (x y : E) (s : ℝ) : shadowedDist x y s = dist y x / s := by rfl
@[simp, grind =] lemma shadowedDist_one (x y : E) : shadowedDist x y 1 = dist y x := by
  simp [shadowedDist_def]
@[simp] lemma shadowedDist_self (x : E) (s : ℝ) : shadowedDist x x s = 0 := by
  simp [shadowedDist_def]
/-- Nonnegativity of `shadowedDist` under nonnegative shadowing marks $s \ge 0$. -/
lemma shadowedDist_nonneg (x y : E) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shadowedDist x y s :=
  div_nonneg dist_nonneg hs

/-- The shadowed $k$-th order Voronoi cell of $b \in E$ relative to $B \subseteq E$ under $s$. -/
def shadowedVoronoiCellOrder (B : Set E) (s : E → E → ℝ) (k : ℕ) (b : E) : Set E :=
  {y | 1 ≤ k ∧ b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
    ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} =
      ((k - 1 : ℕ) : ℕ∞)}
lemma shadowedVoronoiCellOrder_def (B : Set E) (s : E → E → ℝ) (k : ℕ) (b : E) :
    shadowedVoronoiCellOrder B s k b = {y | 1 ≤ k ∧ b ∈ B ∧
      (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} =
        ((k - 1 : ℕ) : ℕ∞)} := by rfl
@[simp, grind =] lemma mem_shadowedVoronoiCellOrder_iff {B : Set E} {s : E → E → ℝ} {k : ℕ}
    {b y : E} : y ∈ shadowedVoronoiCellOrder B s k b ↔ 1 ≤ k ∧ b ∈ B ∧
      (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} =
        ((k - 1 : ℕ) : ℕ∞) := by rfl

/-- The cumulative ($\le k$-th order) shadowed Voronoi cell of $b \in E$ relative to $B$. -/
def shadowedVoronoiCellLe (B : Set E) (s : E → E → ℝ) (k : ℕ) (b : E) : Set E :=
  {y | b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
    ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} < (k : ℕ∞)}
lemma shadowedVoronoiCellLe_def (B : Set E) (s : E → E → ℝ) (k : ℕ) (b : E) :
    shadowedVoronoiCellLe B s k b = {y | b ∈ B ∧
      (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} <
        (k : ℕ∞)} := by rfl
@[simp, grind =] lemma mem_shadowedVoronoiCellLe_iff {B : Set E} {s : E → E → ℝ} {k : ℕ} {b y : E} :
    y ∈ shadowedVoronoiCellLe B s k b ↔ b ∈ B ∧
      (∀ b' ∈ B, b' ≠ b → shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)) ∧
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} <
        (k : ℕ∞) := by rfl

@[simp] lemma shadowedVoronoiCellOrder_zero (B : Set E) (s : E → E → ℝ) (b : E) :
    shadowedVoronoiCellOrder B s 0 b = ∅ := by ext y; simp
/-- If $b \notin B$, `shadowedVoronoiCellOrder B s k b` is empty. -/
lemma shadowedVoronoiCellOrder_of_notMem {B : Set E} (s : E → E → ℝ) {b : E} (hb : b ∉ B)
    (k : ℕ) : shadowedVoronoiCellOrder B s k b = ∅ := by ext y; simp [hb]
@[simp] lemma shadowedVoronoiCellLe_zero (B : Set E) (s : E → E → ℝ) (b : E) :
    shadowedVoronoiCellLe B s 0 b = ∅ := by ext y; simp
/-- If $b \notin B$, `shadowedVoronoiCellLe B s k b` is empty. -/
lemma shadowedVoronoiCellLe_of_notMem {B : Set E} (s : E → E → ℝ) {b : E} (hb : b ∉ B) (k : ℕ) :
    shadowedVoronoiCellLe B s k b = ∅ := by ext y; simp [hb]

/-- Unit-shadowing reduction: under $s \equiv 1$, `shadowedVoronoiCellOrder` is
`voronoiCellOrder`. -/
@[simp] theorem shadowedVoronoiCellOrder_const_one (B : Set E) (k : ℕ) (b : E) :
    shadowedVoronoiCellOrder B (fun _ _ ↦ 1) k b = voronoiCellOrder B k b := by ext y; simp

/-- Unit-shadowing reduction: under $s \equiv 1$, `shadowedVoronoiCellLe` is `voronoiCellLe`. -/
@[simp] theorem shadowedVoronoiCellLe_const_one (B : Set E) (k : ℕ) (b : E) :
    shadowedVoronoiCellLe B (fun _ _ ↦ 1) k b = voronoiCellLe B k b := by ext y; simp

/-- Cumulative shadowed Voronoi cell decomposition over $1 \le j \le k$. -/
theorem shadowedVoronoiCellLe_eq_biUnion_shadowedVoronoiCellOrder (B : Set E) (s : E → E → ℝ)
    (k : ℕ) (b : E) :
    shadowedVoronoiCellLe B s k b = ⋃ j ∈ Finset.Icc 1 k, shadowedVoronoiCellOrder B s j b := by
  ext y; simp only [mem_shadowedVoronoiCellLe_iff, Set.mem_iUnion, Finset.mem_Icc,
    mem_shadowedVoronoiCellOrder_iff]
  refine ⟨fun ⟨hb, hne, hlt⟩ ↦ ?_, fun ⟨j, ⟨_, hjk⟩, _, hb, hne, hcard⟩ ↦
    ⟨hb, hne, hcard.trans_lt (Nat.cast_lt.2 (by omega))⟩⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
  rw [← hm] at hlt ⊢; have hmk : m < k := Nat.cast_lt.1 hlt
  exact ⟨m + 1, ⟨by omega, by omega⟩, by omega, hb, hne, by simp⟩

@[simp] lemma shadowedVoronoiCellLe_one (B : Set E) (s : E → E → ℝ) (b : E) :
    shadowedVoronoiCellLe B s 1 b = shadowedVoronoiCellOrder B s 1 b := by
  simp [shadowedVoronoiCellLe_eq_biUnion_shadowedVoronoiCellOrder]

/-- Distinct orders $j \ne j'$ yield disjoint shadowed Voronoi cells for the same site $b$. -/
theorem disjoint_shadowedVoronoiCellOrder_of_ne_order (B : Set E) (s : E → E → ℝ) (b : E)
    {j j' : ℕ} (h : j ≠ j') :
    Disjoint (shadowedVoronoiCellOrder B s j b) (shadowedVoronoiCellOrder B s j' b) := by
  refine Set.disjoint_left.2 fun y hy hy' ↦ h ?_
  have := hy.1; have := hy'.1; have := Nat.cast_injective (hy.2.2.2.symm.trans hy'.2.2.2); omega

private lemma not_mem_shadowedVoronoiCellOrder_both_of_lt {B : Set E} {s : E → E → ℝ} {k : ℕ}
    {b₁ b₂ y : E} (hy₁ : y ∈ shadowedVoronoiCellOrder B s k b₁)
    (hy₂ : y ∈ shadowedVoronoiCellOrder B s k b₂)
    (hlt : shadowedDist b₁ y (s b₁ y) < shadowedDist b₂ y (s b₂ y)) : False := by
  rw [mem_shadowedVoronoiCellOrder_iff, ← Set.encard_ofPred] at hy₁ hy₂
  have hb₁_not : b₁ ∉ {b' : E | b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b₁ y (s b₁ y)} :=
    fun h ↦ lt_irrefl _ h.2
  have hsub : insert b₁
      {b' : E | b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b₁ y (s b₁ y)} ⊆
      {b' : E | b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b₂ y (s b₂ y)} := fun x hx ↦
    (Set.mem_insert_iff.1 hx).elim (fun h ↦ h ▸ ⟨hy₁.2.1, hlt⟩) (fun h ↦ ⟨h.1, h.2.trans hlt⟩)
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_insert_of_notMem hb₁_not, hy₁.2.2.2, hy₂.2.2.2] at hle; norm_cast at hle; omega

/-- Distinct sites $b_1 \ne b_2$ have disjoint $k$-th order shadowed Voronoi cells. -/
theorem disjoint_shadowedVoronoiCellOrder_of_ne_site (B : Set E) (s : E → E → ℝ) (k : ℕ)
    {b₁ b₂ : E} (h : b₁ ≠ b₂) :
    Disjoint (shadowedVoronoiCellOrder B s k b₁) (shadowedVoronoiCellOrder B s k b₂) := by
  refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  rcases (hy₁.2.2.1 b₂ hy₂.2.1 h.symm).lt_or_gt with hlt | hgt
  · exact not_mem_shadowedVoronoiCellOrder_both_of_lt hy₂ hy₁ hlt
  · exact not_mem_shadowedVoronoiCellOrder_both_of_lt hy₁ hy₂ hgt

private lemma measurable_shadowedDist_eval [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : E → E → ℝ} {b : E} (hs : Measurable (s b)) :
    Measurable fun y : E ↦ shadowedDist b y (s b y) := by
  simp only [shadowedDist_def]; exact (continuous_id.dist continuous_const).measurable.div hs

private lemma measurableSet_le_card_shadowedCloser [MeasurableSpace E] [OpensMeasurableSpace E]
    {B : Set E} (hB : B.Countable) {s : E → E → ℝ} (hs : ∀ b ∈ B, Measurable (s b))
    {b : E} (hb : b ∈ B) (m : ℕ) :
    MeasurableSet {y : E | (m : ℕ∞) ≤
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)}} := by
  have : Countable B := hB.to_subtype
  have heq : {y : E | (m : ℕ∞) ≤
      ENat.card {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)}} =
      ⋃ (f : {f : Fin m → B // Function.Injective f}), ⋂ i : Fin m,
        {y : E | shadowedDist (f.1 i).1 y (s (f.1 i).1 y) < shadowedDist b y (s b y)} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← Set.encard_ofPred, Set.le_encard_iff_exists_fin_injective,
      Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    exact ⟨fun ⟨f, hf, hfi⟩ ↦ ⟨fun i ↦ ⟨f i, (hf i).1⟩,
        fun i j hij ↦ hfi (congrArg Subtype.val hij), fun i ↦ (hf i).2⟩,
      fun ⟨f, hfi, hd⟩ ↦ ⟨fun i ↦ (f i).1, fun i ↦ ⟨(f i).2, hd i⟩,
        fun i j hij ↦ hfi (Subtype.ext hij)⟩⟩
  rw [heq]; exact MeasurableSet.iUnion fun f ↦ MeasurableSet.iInter fun i ↦ measurableSet_lt
    (measurable_shadowedDist_eval (hs (f.1 i).1 (f.1 i).2))
    (measurable_shadowedDist_eval (hs b hb))

/-- Borel measurability of `shadowedVoronoiCellOrder B s k b` for countable $B$ and measurable
marks $\forall b \in B,\, \mathrm{Measurable}(s(b))$. -/
theorem measurableSet_shadowedVoronoiCellOrder_of_countable [MeasurableSpace E]
    [OpensMeasurableSpace E] {B : Set E} (hB : B.Countable) {s : E → E → ℝ}
    (hs : ∀ b ∈ B, Measurable (s b)) (k : ℕ) (b : E) :
    MeasurableSet (shadowedVoronoiCellOrder B s k b) := by
  by_cases hk : 1 ≤ k
  · by_cases hb : b ∈ B
    · let m : ℕ := k - 1
      have heq : shadowedVoronoiCellOrder B s k b =
          (⋂ b' ∈ B \ {b}, {y : E | shadowedDist b' y (s b' y) ≠ shadowedDist b y (s b y)}) ∩
            ({y : E | (m : ℕ∞) ≤ ENat.card
                {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)}} \
              {y : E | ((m + 1 : ℕ) : ℕ∞) ≤ ENat.card
                {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)}}) := by
        ext y; rw [mem_shadowedVoronoiCellOrder_iff]
        simp only [hk, hb, true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq, and_imp]
        refine and_congr_right fun _ ↦ ?_; change ENat.card _ = (m : ℕ∞) ↔ _
        generalize ENat.card
          {b' : E // b' ∈ B ∧ shadowedDist b' y (s b' y) < shadowedDist b y (s b y)} = c
        cases c with
        | top => simp [ENat.top_ne_natCast]
        | coe n => norm_cast; omega
      rw [heq]; refine MeasurableSet.inter ?_
        ((measurableSet_le_card_shadowedCloser hB hs hb m).diff
          (measurableSet_le_card_shadowedCloser hB hs hb (m + 1)))
      exact MeasurableSet.biInter (hB.mono Set.sdiff_subset) fun b' hb' ↦
        (measurableSet_eq_fun (measurable_shadowedDist_eval (hs b' hb'.1))
          (measurable_shadowedDist_eval (hs b hb))).compl
    · rw [shadowedVoronoiCellOrder_of_notMem s hb]; exact MeasurableSet.empty
  · rw [show k = 0 by omega, shadowedVoronoiCellOrder_zero]; exact MeasurableSet.empty

/-- Borel measurability of `shadowedVoronoiCellLe B s k b` for countable $B$ and measurable $s$. -/
theorem measurableSet_shadowedVoronoiCellLe_of_countable [MeasurableSpace E]
    [OpensMeasurableSpace E] {B : Set E} (hB : B.Countable) {s : E → E → ℝ}
    (hs : ∀ b ∈ B, Measurable (s b)) (k : ℕ) (b : E) :
    MeasurableSet (shadowedVoronoiCellLe B s k b) := by
  rw [shadowedVoronoiCellLe_eq_biUnion_shadowedVoronoiCellOrder]
  exact Finset.measurableSet_biUnion _ fun j _ ↦
    measurableSet_shadowedVoronoiCellOrder_of_countable hB hs j b

end ShadowedCells

/-- In a metric space, $b \in B$ belongs to `shadowedVoronoiCellOrder B s 1 b` under positive
marks at $b$. -/
theorem self_mem_shadowedVoronoiCellOrder_one {E : Type*} [MetricSpace E] {B : Set E}
    {s : E → E → ℝ} {b : E} (hb : b ∈ B) (hs_pos : ∀ b' ∈ B, 0 < s b' b) :
    b ∈ shadowedVoronoiCellOrder B s 1 b := by
  rw [mem_shadowedVoronoiCellOrder_iff, ← Set.encard_ofPred]
  simp only [le_refl, hb, shadowedDist_self, tsub_self, Nat.cast_zero, Set.encard_eq_zero,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and, not_lt, true_and]
  refine ⟨fun b' hb' hne ↦ ?_, fun b' hb' ↦ shadowedDist_nonneg b' b (hs_pos b' hb').le⟩
  rw [shadowedDist_def]; exact (div_pos (dist_pos.2 hne.symm) (hs_pos b' hb')).ne'



section MeanOneLogNormalShadowing

/-- Mean-$1$ log-normal shadowing distribution $\mathrm{LogNormal}(-\sigma^2 / 2, \sigma^2)$. -/
noncomputable def meanOneLogNormalMeasure (σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (-(σ ^ 2) / 2) (Real.toNNReal (σ ^ 2))
lemma meanOneLogNormalMeasure_def (σ : ℝ) :
    meanOneLogNormalMeasure σ =
      TauCeti.Probability.logNormalMeasure (-(σ ^ 2) / 2) (Real.toNNReal (σ ^ 2)) := by rfl

/-- `meanOneLogNormalMeasure σ` is a probability measure for every $\sigma \in \mathbb{R}$. -/
instance isProbabilityMeasure_meanOneLogNormalMeasure (σ : ℝ) :
    IsProbabilityMeasure (meanOneLogNormalMeasure σ) := by
  rw [meanOneLogNormalMeasure_def]; infer_instance

/-- Almost every realization of `meanOneLogNormalMeasure σ` is strictly positive. -/
theorem ae_pos_meanOneLogNormalMeasure (σ : ℝ) : ∀ᵐ s ∂meanOneLogNormalMeasure σ, 0 < s := by
  rw [meanOneLogNormalMeasure_def]; exact TauCeti.Probability.ae_pos_logNormalMeasure _ _

/-- Exact unit expectation of `meanOneLogNormalMeasure σ` ($\mathbb{E}[S_X(y)] = 1$). -/
theorem integral_id_meanOneLogNormalMeasure (σ : ℝ) : (∫ s, s ∂meanOneLogNormalMeasure σ) = 1 := by
  rw [meanOneLogNormalMeasure_def, TauCeti.Probability.integral_id_logNormalMeasure,
    Real.coe_toNNReal _ (sq_nonneg σ), show -(σ ^ 2) / 2 + σ ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- Variance of `meanOneLogNormalMeasure σ` ($\mathrm{Var}(S_X(y)) = e^{\sigma^2} - 1$). -/
theorem variance_id_meanOneLogNormalMeasure (σ : ℝ) :
    variance id (meanOneLogNormalMeasure σ) = Real.exp (σ ^ 2) - 1 := by
  rw [meanOneLogNormalMeasure_def, TauCeti.Probability.variance_id_logNormalMeasure,
    Real.coe_toNNReal _ (sq_nonneg σ), show 2 * (-(σ ^ 2) / 2) + σ ^ 2 = 0 by ring,
    Real.exp_zero, mul_one]

/-- Zero-shadowing limit ($\sigma = 0$): `meanOneLogNormalMeasure 0` equals `Measure.dirac 1`. -/
@[simp, grind =]
theorem meanOneLogNormalMeasure_zero : meanOneLogNormalMeasure 0 = Measure.dirac 1 := by
  rw [meanOneLogNormalMeasure_def]; simp

/-- Measurability of the $AB$-graph user count on a shadowed cumulative Voronoi cell. -/
theorem measurable_abPointCount_shadowedVoronoiCellLe {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {N_A : Ω → Measure E} (hN : Measurable N_A) {B : Set E} (hB : B.Countable)
    {s : E → E → ℝ} (hs : ∀ b ∈ B, Measurable (s b)) (k : ℕ) (b : E) :
    Measurable (abPointCount N_A (shadowedVoronoiCellLe B s k b)) :=
  measurable_abPointCount hN (measurableSet_shadowedVoronoiCellLe_of_countable hB hs k b)

/-- Conditional Poisson user-count law on `shadowedVoronoiCellLe B s k b`. -/
theorem hasLaw_abPointCount_shadowedVoronoiCellLe {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {N_A : Ω → Measure E} {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB : B.Countable) {s : E → E → ℝ}
    (hs : ∀ b ∈ B, Measurable (s b)) (k : ℕ) (b : E)
    (hfin : μ (shadowedVoronoiCellLe B s k b) ≠ ⊤) :
    HasLaw (abPointCount N_A (shadowedVoronoiCellLe B s k b))
      (poissonMeasure
        (Real.toNNReal (lam_A * μ.real (shadowedVoronoiCellLe B s k b)))) P :=
  hasLaw_abPointCount hN hlam
    (measurableSet_shadowedVoronoiCellLe_of_countable hB hs k b) hfin

/-- Conditional Poisson user-count PMF on a shadowed cumulative Voronoi cell. -/
theorem prob_abPointCount_shadowedVoronoiCellLe_eq {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {N_A : Ω → Measure E} {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB : B.Countable) {s : E → E → ℝ}
    (hs : ∀ b ∈ B, Measurable (s b)) (k : ℕ) (b : E)
    (hfin : μ (shadowedVoronoiCellLe B s k b) ≠ ⊤) (n : ℕ) :
    P.real {ω | abPointCount N_A (shadowedVoronoiCellLe B s k b) ω = n} =
      (lam_A * μ.real (shadowedVoronoiCellLe B s k b)) ^ n / n.factorial *
        Real.exp (-(lam_A * μ.real (shadowedVoronoiCellLe B s k b))) :=
  prob_abPointCount_eq hN hlam
    (measurableSet_shadowedVoronoiCellLe_of_countable hB hs k b) hfin n

end MeanOneLogNormalShadowing


end Papers.arxiv_2104_03711

end
