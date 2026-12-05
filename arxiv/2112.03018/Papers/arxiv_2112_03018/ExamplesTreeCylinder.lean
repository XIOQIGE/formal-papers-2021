module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.MetricTree
public import Papers.arxiv_2112_03018.ExamplesCylinder

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2112_03018.Minimax

/-!
# Section 3 Example 3 (Tree Extension): Products $B \times_p T$ with Metric Trees

Formalization of the tree-product extension in Section 3, Example 3 of Bojan Mohar,
*Min-max theorem for the game of Cops and Robber on geodesic spaces* (`arXiv:2112.03018`,
`CR_geodesic_spaces_minmaxthm.tex`, line 207):
for any compact nonempty geodesic space `B`, any `1 < p < ∞`, and any compact nonempty
$\mathbb{R}$-tree `T` (`Metric.IsRealTree T`) — in particular, any finite metric tree
`G : MetricGraph V BEdge Ray` with `G.IsMetricTree` (equivalently connected, rayless, with finite
edges and `G.cycleSpace = ⊥` or `G.bettiNumber = 0`) — the game values and cop number of the
$\ell_p$-product `WithLp p (B × T)` coincide with those of `B`.

## Main declarations

- **Geometry and non-vacuity for $\mathbb{R}$-tree products**:
  - `Papers.arxiv_2112_03018.treeCylinder_geodesic_compact_nonempty`: `WithLp p (B × T)`
    (`1 ≤ p`) is nonempty, compact, and geodesic.
- **Game-value and cop-number equality for arbitrary compact $\mathbb{R}$-trees**:
  - `Papers.arxiv_2112_03018.valRAt_withLpTree_le_iSup_infVal`,
    `Papers.arxiv_2112_03018.valRAt_withLpTree_le_iSup_stdVal`,
    `Papers.arxiv_2112_03018.valC_withLpTree_le_iSup_stdVal`,
    `Papers.arxiv_2112_03018.valRAt_withLpTree_le_valR_of_decreasing`: decreasing-agility
    and `stdVal` upper bounds via a two-phase Young-inequality Lyapunov strategy on `B ×_p T`.
  - `Papers.arxiv_2112_03018.valC_withLpTree_eq`,
    `Papers.arxiv_2112_03018.valR_withLpTree_eq`,
    `Papers.arxiv_2112_03018.valC_treeCylinder_eq`,
    `Papers.arxiv_2112_03018.valR_treeCylinder_eq`,
    `Papers.arxiv_2112_03018.copsWin_withLpTree_iff`,
    `Papers.arxiv_2112_03018.copsWin_treeCylinder_iff`,
    `Papers.arxiv_2112_03018.robberWins_withLpTree_iff`,
    `Papers.arxiv_2112_03018.robberWins_treeCylinder_iff`,
    `Papers.arxiv_2112_03018.copNumber_withLpTree`,
    `Papers.arxiv_2112_03018.copNumber_treeCylinder`.
- **Specialization to finite metric trees `MetricGraph.IsMetricTree`**:
  - `Papers.arxiv_2112_03018.valC_withLpMetricTree_eq`,
    `Papers.arxiv_2112_03018.valR_withLpMetricTree_eq`,
    `Papers.arxiv_2112_03018.valC_metricGraphTree_eq`,
    `Papers.arxiv_2112_03018.valR_metricGraphTree_eq`,
    `Papers.arxiv_2112_03018.copsWin_metricGraphTree_iff`,
    `Papers.arxiv_2112_03018.robberWins_metricGraphTree_iff`,
    `Papers.arxiv_2112_03018.copNumber_withLpMetricTree`,
    `Papers.arxiv_2112_03018.copNumber_metricGraphTree`,
    `Papers.arxiv_2112_03018.factIsMetricTree_of_cycleSpace_eq_bot`,
    `Papers.arxiv_2112_03018.copNumber_unitInterval_prod_twoEdgeTree`.

## Source correspondence

- `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 3, Example 3 (`3. The cylinder`, line 207): extension from `B × I` to `B × T` for
    any metric graph `T` homeomorphic to a tree.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03018

section TreeCylinderInstances

local instance instCompactSpaceWithLpProdTree {p : ENNReal} {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace α] [CompactSpace β] :
    CompactSpace (WithLp p (α × β)) :=
  instCompactSpaceWithLpProd

local instance instIsGeodesicSpaceWithLpProdTree {p : ENNReal} [Fact (1 ≤ p)] {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [TauCeti.IsGeodesicSpace α]
    [TauCeti.IsGeodesicSpace β] : TauCeti.IsGeodesicSpace (WithLp p (α × β)) :=
  instIsGeodesicSpaceWithLpProd

local instance instNonemptyWithLpProdTree {p : ENNReal} {α β : Type*} [Nonempty α] [Nonempty β] :
    Nonempty (WithLp p (α × β)) :=
  ⟨WithLp.toLp p (Classical.arbitrary α, Classical.arbitrary β)⟩

/-- Non-vacuity check for Example 3's tree extension: for `1 ≤ p` and any compact nonempty
$\mathbb{R}$-tree `T`, `WithLp p (B × T)` is nonempty, compact, and geodesic. -/
theorem treeCylinder_geodesic_compact_nonempty {B T : Type*} [PseudoMetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (p : ENNReal) [Fact (1 ≤ p)] :
    Nonempty (WithLp p (B × T)) ∧ CompactSpace (WithLp p (B × T)) ∧
      TauCeti.IsGeodesicSpace (WithLp p (B × T)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end TreeCylinderInstances

section RealTreeGeometryHelpers

private lemma realTree_mem_metricSegment_of_inter_eq_singleton {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {x y z : T}
    (hinter : Metric.metricSegment T x y ∩ Metric.metricSegment T y z ⊆ {y}) :
    y ∈ Metric.metricSegment T x z := by
  let a : ℝ := (dist y x + dist y z - dist x z) / 2
  have ha_def : a = (dist y x + dist y z - dist x z) / 2 := rfl
  have ha0 : 0 ≤ a := by
    have htri := dist_triangle x y z
    rw [dist_comm x y] at htri
    linarith [ha_def]
  have hax : a ≤ dist y x := by
    have htri := dist_triangle y x z
    linarith [ha_def]
  obtain ⟨w, hwyx, hdw_y, -⟩ :=
    Metric.IsRealTree.exists_mem_metricSegment_dist_eq y x ⟨ha0, hax⟩
  have hmem_union : w ∈ Metric.metricSegment T y z ∪ Metric.metricSegment T z x :=
    Metric.IsRealTree.metricSegment_subset_union y z x hwyx
  have hwyz : w ∈ Metric.metricSegment T y z := by
    rcases hmem_union with hw1 | hw2
    · exact hw1
    · have h1 := Metric.mem_metricSegment_iff.mp hwyx
      have h2 := Metric.mem_metricSegment_iff.mp hw2
      rw [Metric.mem_metricSegment_iff]
      rw [dist_comm z x, dist_comm z w] at h2
      linarith [ha_def, hdw_y]
  have hwxy : w ∈ Metric.metricSegment T x y := by
    rwa [Metric.metricSegment_comm] at hwyx
  have hwy : w = y := Set.mem_singleton_iff.mp (hinter ⟨hwxy, hwyz⟩)
  have ha_zero : a = 0 := by
    simpa [hwy] using hdw_y.symm
  rw [Metric.mem_metricSegment_iff, dist_comm x y]
  linarith [ha_def, ha_zero]

private lemma realTree_geodesic_chain {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (x : ℕ → T) (hne : ∀ u, x u ≠ x (u + 1))
    (hinter : ∀ u, Metric.metricSegment T (x u) (x (u + 1)) ∩
      Metric.metricSegment T (x (u + 1)) (x (u + 2)) ⊆ {x (u + 1)}) :
    ∀ u : ℕ,
      dist (x 0) (x u) = ∑ m ∈ Finset.range u, dist (x m) (x (m + 1)) ∧
        (1 ≤ u → x (u - 1) ∈ Metric.metricSegment T (x 0) (x u)) := by
  intro u
  induction u with
  | zero =>
    simp only [dist_self, Finset.range_zero, Finset.sum_empty, true_and]
    intro h
    omega
  | succ u ih =>
    rcases u with _ | k
    · refine ⟨by simp, fun _ ↦ ?_⟩
      simp
    · have hk1 : 1 ≤ k + 1 := by omega
      have ih_dist := ih.1
      have hb_mem : x k ∈ Metric.metricSegment T (x 0) (x (k + 1)) := ih.2 hk1
      let a := x 0
      let b := x k
      let y := x (k + 1)
      let z := x (k + 2)
      have hinter_ayz : Metric.metricSegment T a y ∩ Metric.metricSegment T y z ⊆ {y} := by
        intro w ⟨hwa, hwz⟩
        by_contra hwy_ne
        have hba : b ∈ Metric.metricSegment T y a := by
          rwa [Metric.metricSegment_comm]
        have hwa' : w ∈ Metric.metricSegment T y a := by
          rwa [Metric.metricSegment_comm]
        have hby_pos : 0 < dist y b := dist_pos.mpr (hne k).symm
        have hwy_pos : 0 < dist y w := dist_pos.mpr (Ne.symm hwy_ne)
        let δ : ℝ := min (dist y b) (dist y w)
        have hδ_pos : 0 < δ := lt_min hby_pos hwy_pos
        have hby_le : dist y b ≤ dist y a := by
          have hb_sum := Metric.mem_metricSegment_iff.mp hba
          have hda : 0 ≤ dist b a := dist_nonneg
          linarith
        have hδ_le_a : δ ≤ dist y a := (min_le_left _ _).trans hby_le
        obtain ⟨p, hpa, hdp_y, -⟩ :=
          Metric.IsRealTree.exists_mem_metricSegment_dist_eq y a ⟨hδ_pos.le, hδ_le_a⟩
        have hpb : p ∈ Metric.metricSegment T b y := by
          have hdist := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hpa hba
          rw [hdp_y, abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _)), neg_sub] at hdist
          rw [Metric.mem_metricSegment_iff, dist_comm b p, dist_comm p y, dist_comm b y]
          linarith
        have hpw : dist p w = dist y w - δ := by
          have hdist := Metric.IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hpa hwa'
          rwa [hdp_y, abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)), neg_sub] at hdist
        have hpz : p ∈ Metric.metricSegment T y z := by
          have hwz_sum := Metric.mem_metricSegment_iff.mp hwz
          have htri1 := dist_triangle p w z
          have htri2 := dist_triangle y p z
          rw [Metric.mem_metricSegment_iff]
          linarith
        have hp_eq : p = y := Set.mem_singleton_iff.mp (hinter k ⟨hpb, hpz⟩)
        rw [hp_eq, dist_self] at hdp_y
        linarith
      have hy_mem : y ∈ Metric.metricSegment T a z :=
        realTree_mem_metricSegment_of_inter_eq_singleton hinter_ayz
      refine ⟨?_, fun _ ↦ hy_mem⟩
      have hy_sum := Metric.mem_metricSegment_iff.mp hy_mem
      calc
        dist a z = dist a y + dist y z := hy_sum.symm
        _ = (∑ m ∈ Finset.range (k + 1), dist (x m) (x (m + 1))) + dist y z := by rw [ih_dist]
        _ = ∑ m ∈ Finset.range (k + 2), dist (x m) (x (m + 1)) := by
            dsimp only [y, z]
            symm
            exact Finset.sum_range_succ (fun m ↦ dist (x m) (x (m + 1))) (k + 1)

private lemma realTree_backtrack_ineq {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {c₀ c₁ c₂ r₁ r₂ z : T}
    (hc₁ : c₁ ∈ Metric.metricSegment T c₀ r₁)
    (hc₂ : c₂ ∈ Metric.metricSegment T c₁ r₂)
    (hz₁ : z ∈ Metric.metricSegment T c₀ c₁)
    (hz₂ : z ∈ Metric.metricSegment T c₁ c₂)
    (hz_ne : z ≠ c₁) :
    2 * dist c₁ r₁ ≤ dist c₁ r₁ + dist r₁ r₂ - dist c₁ r₂ := by
  let δ : ℝ := dist z c₁
  have hδ_pos : 0 < δ := dist_pos.mpr hz_ne
  have hc₁_sum := Metric.mem_metricSegment_iff.mp hc₁
  have hc₂_sum := Metric.mem_metricSegment_iff.mp hc₂
  have hz₁_sum := Metric.mem_metricSegment_iff.mp hz₁
  have hz₂_sum := Metric.mem_metricSegment_iff.mp hz₂
  have hdzr₁ : dist z r₁ = δ + dist c₁ r₁ := by
    have htri1 := dist_triangle c₀ z r₁
    have htri2 := dist_triangle z c₁ r₁
    linarith
  have hdc₁r₂ : dist c₁ r₂ = δ + dist z r₂ := by
    have htri1 := dist_triangle z c₂ r₂
    have htri2 := dist_triangle c₁ z r₂
    have hcomm : dist c₁ z = δ := by rw [dist_comm]
    linarith
  have hfour := Metric.IsRealTree.four_point_ineq z r₁ c₁ r₂
  rw [hdzr₁, hdc₁r₂] at hfour
  have hδ_eq : dist z c₁ = δ := rfl
  rcases le_max_iff.mp hfour with h | h
  · linarith
  · exfalso
    rw [dist_comm r₁ c₁] at h
    linarith

end RealTreeGeometryHelpers

section TreePhaseTwoStep

private noncomputable def treePhaseTwoStep {B T : Type*} [MetricSpace B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [TauCeti.IsGeodesicSpace T]
    (p : ENNReal) (s φ : ℝ) (c r' : WithLp p (B × T)) (t : ℝ) : WithLp p (B × T) :=
  let := Classical.propDecidable
  if t ≤ 0 then c
  else
    let pr := p.toReal
    let dB' := dist c.fst r'.fst
    if dB' ≤ φ * t then
      let remT := (t ^ pr - dB' ^ pr) ^ (1 / pr)
      WithLp.toLp p (r'.fst, geodesicStep c.snd r'.snd remT)
    else
      let dT := min (dist c.snd r'.snd) (s * t)
      let dB := (t ^ pr - dT ^ pr) ^ (1 / pr)
      WithLp.toLp p (geodesicStep c.fst r'.fst dB, geodesicStep c.snd r'.snd dT)

private lemma dist_treePhaseTwoStep_le {B T : Type*} [MetricSpace B] [TauCeti.IsGeodesicSpace B]
    [MetricSpace T] [TauCeti.IsGeodesicSpace T] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {s φ t : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (ht : 0 ≤ t) (c r' : WithLp p (B × T)) :
    dist c (treePhaseTwoStep p s φ c r' t) ≤ t := by
  by_cases ht0 : t ≤ 0
  · have hteq : t = 0 := le_antisymm ht0 ht
    subst hteq
    simp [treePhaseTwoStep]
  have ht_pos : 0 < t := lt_of_not_ge ht0
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  dsimp only [treePhaseTwoStep]
  rw [ite_eq_right ht0]
  set pr := p.toReal
  set dB' := dist c.fst r'.fst
  split_ifs with hB
  · set remT := (t ^ pr - dB' ^ pr) ^ (1 / pr)
    have hφ1 : φ ^ pr ≤ 1 := by
      have hs_pos : 0 ≤ s ^ pr := Real.rpow_nonneg hs0.le pr
      linarith
    have hsub_nn : 0 ≤ t ^ pr - dB' ^ pr := by
      have h1 : dB' ^ pr ≤ (φ * t) ^ pr := Real.rpow_le_rpow dist_nonneg hB hpr0.le
      have h2 : (φ * t) ^ pr = φ ^ pr * t ^ pr := Real.mul_rpow hφ0.le ht_pos.le
      have h3 : φ ^ pr * t ^ pr ≤ 1 * t ^ pr :=
        mul_le_mul_of_nonneg_right hφ1 (Real.rpow_nonneg ht_pos.le pr)
      linarith
    have hrem_nn : 0 ≤ remT := Real.rpow_nonneg hsub_nn _
    have hrem_pow : remT ^ pr = t ^ pr - dB' ^ pr := by
      dsimp only [remT]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
    rw [WithLp.prod_dist_eq_add hpr0, WithLp.toLp_fst, WithLp.toLp_snd]
    have hT : dist c.snd (geodesicStep c.snd r'.snd remT) ^ pr ≤ remT ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_geodesicStep_left hrem_nn) hpr0.le
    have hsum : dist c.fst r'.fst ^ pr + dist c.snd (geodesicStep c.snd r'.snd remT) ^ pr ≤
        t ^ pr := by
      change dB' ^ pr + dist c.snd (geodesicStep c.snd r'.snd remT) ^ pr ≤ t ^ pr
      linarith
    calc
      (dist c.fst r'.fst ^ pr + dist c.snd (geodesicStep c.snd r'.snd remT) ^ pr) ^ (1 / pr)
          ≤ (t ^ pr) ^ (1 / pr) := Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
            hsum (by positivity)
      _ = t := by
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]
  · set dT := min (dist c.snd r'.snd) (s * t)
    set dB := (t ^ pr - dT ^ pr) ^ (1 / pr)
    have hdT_nn : 0 ≤ dT := le_min dist_nonneg (mul_nonneg hs0.le ht_pos.le)
    have hdT_le : dT ≤ s * t := min_le_right _ _
    have hs_pow_le : s ^ pr ≤ 1 := by
      have h1 : 0 ≤ φ ^ pr := Real.rpow_nonneg hφ0.le pr
      linarith
    have hsub_nn : 0 ≤ t ^ pr - dT ^ pr := by
      have h1 : dT ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdT_nn hdT_le hpr0.le
      have h2 : (s * t) ^ pr = s ^ pr * t ^ pr := Real.mul_rpow hs0.le ht_pos.le
      have h3 : s ^ pr * t ^ pr ≤ 1 * t ^ pr :=
        mul_le_mul_of_nonneg_right hs_pow_le (Real.rpow_nonneg ht_pos.le pr)
      linarith
    have hdB_nn : 0 ≤ dB := Real.rpow_nonneg hsub_nn _
    have hdB_pow : dB ^ pr = t ^ pr - dT ^ pr := by
      dsimp only [dB]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
    rw [WithLp.prod_dist_eq_add hpr0, WithLp.toLp_fst, WithLp.toLp_snd]
    have hB_pow : dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr ≤ dB ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_geodesicStep_left hdB_nn) hpr0.le
    have hT_pow : dist c.snd (geodesicStep c.snd r'.snd dT) ^ pr ≤ dT ^ pr :=
      Real.rpow_le_rpow dist_nonneg (dist_geodesicStep_left hdT_nn) hpr0.le
    have hsum : dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr +
        dist c.snd (geodesicStep c.snd r'.snd dT) ^ pr ≤ t ^ pr := by linarith
    calc
      (dist c.fst (geodesicStep c.fst r'.fst dB) ^ pr +
          dist c.snd (geodesicStep c.snd r'.snd dT) ^ pr) ^ (1 / pr)
          ≤ (t ^ pr) ^ (1 / pr) := Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))
            hsum (by positivity)
      _ = t := by
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hpr0.ne', Real.rpow_one]

private lemma treePhaseTwoStep_descent {B T : Type*} [MetricSpace B] [TauCeti.IsGeodesicSpace B]
    [MetricSpace T] [TauCeti.IsGeodesicSpace T] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {s φ L t : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (hL : L = (s / φ) ^ (p.toReal - 1))
    (ht : 0 < t) {r r' c : WithLp p (B × T)} (hrr' : dist r r' ≤ t) :
    let c' := treePhaseTwoStep p s φ c r' t
    let D := dist r.fst c.fst
    let D' := dist r'.fst c'.fst
    let gap := dist c.snd r.snd
    let gap' := dist c'.snd r'.snd
    (D' + L * gap' ≤ D + L * gap) ∧
      (0 < gap' →
        c'.snd ∈ Metric.metricSegment T c.snd r'.snd ∧
        s * t ≤ dist c.snd c'.snd ∧
        D' + L * gap' ≤ D + L * gap - L * (dist c.snd r.snd + dist r.snd r'.snd -
          dist c.snd r'.snd)) := by
  intro c' D D' gap gap'
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hL0 : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos (div_pos hs0 hφ0) _
  let pr := p.toReal
  let d_rB := dist r.fst r'.fst
  let d_rT := dist r.snd r'.snd
  have hdr_pow : d_rB ^ pr + d_rT ^ pr ≤ t ^ pr := by
    have hpow := Real.rpow_le_rpow dist_nonneg hrr' hpr0.le
    rw [WithLp.prod_dist_eq_add hpr0, ← Real.rpow_mul
      (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)),
      one_div_mul_cancel hpr0.ne', Real.rpow_one] at hpow
    exact hpow
  let Dmid := dist c.fst r'.fst
  let gapMid := dist c.snd r'.snd
  have hDmid_tri : Dmid ≤ D + d_rB := by
    calc Dmid = dist c.fst r'.fst := rfl
      _ ≤ dist c.fst r.fst + dist r.fst r'.fst := dist_triangle _ _ _
      _ = D + d_rB := by rw [dist_comm c.fst r.fst]
  have hgapMid_tri : gapMid ≤ gap + d_rT := dist_triangle c.snd r.snd r'.snd
  have hcommon : ∀ d_cT : ℝ,
      0 < d_cT → s * t ≤ d_cT →
      (c'.snd = geodesicStep c.snd r'.snd d_cT) →
      (gapMid ≤ d_cT → D' ≤ D + L * gap) →
      (d_cT < gapMid → D' + L * (gap + d_rT - d_cT) ≤ D + L * gap) →
      (D' + L * gap' ≤ D + L * gap) ∧
        (0 < gap' →
          c'.snd ∈ Metric.metricSegment T c.snd r'.snd ∧
          s * t ≤ dist c.snd c'.snd ∧
          D' + L * gap' ≤ D + L * gap - L * (gap + d_rT - gapMid)) := by
    intro d_cT hdcT_pos hst_le hc'snd hzero_case hpos_case
    have hgap'_eq : gap' = max 0 (gapMid - d_cT) := by
      change dist c'.snd r'.snd = max 0 (dist c.snd r'.snd - d_cT)
      rw [hc'snd]
      exact geodesicStep_dist_right hdcT_pos.le
    have hle_main : D' + L * gap' ≤ D + L * gap := by
      rw [hgap'_eq]
      by_cases hzero : gapMid ≤ d_cT
      · rw [max_eq_left (sub_nonpos.mpr hzero), mul_zero, add_zero]
        exact hzero_case hzero
      · have hdcT_lt : d_cT < gapMid := lt_of_not_ge hzero
        rw [max_eq_right (sub_nonneg.mpr hdcT_lt.le)]
        have hcore := hpos_case hdcT_lt
        have hmul : L * (gapMid - d_cT) ≤ L * (gap + d_rT - d_cT) :=
          mul_le_mul_of_nonneg_left (by linarith) hL0.le
        linarith
    refine ⟨hle_main, fun hgap'_pos ↦ ?_⟩
    have hdcT_lt : d_cT < gapMid := by
      by_contra h
      have h0 : gapMid - d_cT ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
      rw [hgap'_eq, max_eq_left h0] at hgap'_pos
      linarith
    have hgap'_exact : gap' = gapMid - d_cT := by
      rw [hgap'_eq, max_eq_right (sub_nonneg.mpr hdcT_lt.le)]
    have hdist_c_c' : dist c.snd c'.snd = d_cT := by
      have hle1 : dist c.snd c'.snd ≤ d_cT := by
        rw [hc'snd]
        exact dist_geodesicStep_left hdcT_pos.le
      have htri : gapMid ≤ dist c.snd c'.snd + gap' := dist_triangle c.snd c'.snd r'.snd
      linarith
    have hmem_seg : c'.snd ∈ Metric.metricSegment T c.snd r'.snd := by
      rw [Metric.mem_metricSegment_iff]
      change dist c.snd c'.snd + gap' = gapMid
      linarith
    have hcore := hpos_case hdcT_lt
    refine ⟨hmem_seg, by linarith, ?_⟩
    have hrew : L * (gap + d_rT - d_cT) = L * gap' + L * (gap + d_rT - gapMid) := by
      rw [hgap'_exact]
      ring
    linarith
  by_cases hB : Dmid ≤ φ * t
  · set remT := (t ^ pr - Dmid ^ pr) ^ (1 / pr)
    have hD'_zero : D' = 0 := by
      dsimp only [D', c', treePhaseTwoStep]
      split_ifs with ht0
      · linarith
      · change dist r'.fst r'.fst = 0
        exact dist_self _
    have hc'snd : c'.snd = geodesicStep c.snd r'.snd remT := by
      dsimp only [c', treePhaseTwoStep]
      split_ifs with ht0
      · linarith
      · rfl
    have hrem_pow_ge : (s * t) ^ pr ≤ t ^ pr - Dmid ^ pr := by
      have h1 : Dmid ^ pr ≤ (φ * t) ^ pr := Real.rpow_le_rpow dist_nonneg hB hpr0.le
      have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
        rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
      linarith
    have hst_nn : 0 ≤ s * t := mul_nonneg hs0.le ht.le
    have hrem_nn : 0 ≤ t ^ pr - Dmid ^ pr :=
      (Real.rpow_nonneg hst_nn pr).trans hrem_pow_ge
    have hrem_ge_st : s * t ≤ remT := by
      have hpow : ((s * t) ^ pr) ^ (1 / pr) ≤ remT :=
        Real.rpow_le_rpow (Real.rpow_nonneg hst_nn pr) hrem_pow_ge (by positivity)
      rwa [← Real.rpow_mul hst_nn, mul_one_div_cancel hpr0.ne', Real.rpow_one] at hpow
    have hrem_pos : 0 < remT := (mul_pos hs0 ht).trans_le hrem_ge_st
    have hrem_pow : Dmid ^ pr + remT ^ pr = t ^ pr := by
      dsimp only [remT]
      rw [← Real.rpow_mul hrem_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
      ring
    refine hcommon remT hrem_pos hrem_ge_st hc'snd ?_ ?_
    · intro _
      rw [hD'_zero]
      exact add_nonneg dist_nonneg (mul_nonneg hL0.le dist_nonneg)
    · intro _
      rw [hD'_zero, zero_add]
      by_cases hdr_le : Dmid ≤ d_rB
      · have hrem_ge_dr : d_rT ≤ remT := by
          have hpow : d_rT ^ pr ≤ remT ^ pr := by
            have h1 : Dmid ^ pr ≤ d_rB ^ pr := Real.rpow_le_rpow dist_nonneg hdr_le hpr0.le
            linarith
          exact (Real.rpow_le_rpow_iff dist_nonneg hrem_pos.le hpr0).mp hpow
        have h1 : L * (d_rT - remT) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL0.le (by linarith)
        have h2 : 0 ≤ D := dist_nonneg
        linarith
      · have hdr_lt : d_rB ≤ Dmid := (lt_of_not_ge hdr_le).le
        have hy := young_case1_le hpr hs0 hφ0 hφs hL ht dist_nonneg hB hrem_pos hrem_pow
          dist_nonneg hdr_lt dist_nonneg hdr_pow
        have h1 : L * (gap + d_rT - remT) = L * gap + L * (d_rT - remT) := by ring
        linarith
  · have hB_gt : φ * t < Dmid := lt_of_not_ge hB
    set dT := min gapMid (s * t)
    set dB := (t ^ pr - dT ^ pr) ^ (1 / pr)
    have hD'_eq : D' = max 0 (Dmid - dB) := by
      dsimp only [D', c', treePhaseTwoStep]
      rw [ite_eq_right (not_le.mpr ht), ite_eq_right hB]
      have hdT_nn : 0 ≤ dT := le_min dist_nonneg (mul_nonneg hs0.le ht.le)
      have hdT_le : dT ≤ s * t := min_le_right _ _
      have hs_pow_le : s ^ pr ≤ 1 := by
        have h1 : 0 ≤ φ ^ pr := Real.rpow_nonneg hφ0.le pr
        linarith
      have hsub_nn : 0 ≤ t ^ pr - dT ^ pr := by
        have h1 : dT ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdT_nn hdT_le hpr0.le
        have h2 : (s * t) ^ pr = s ^ pr * t ^ pr := Real.mul_rpow hs0.le ht.le
        have h3 : s ^ pr * t ^ pr ≤ 1 * t ^ pr :=
          mul_le_mul_of_nonneg_right hs_pow_le (Real.rpow_nonneg ht.le pr)
        linarith
      have hdB_nn : 0 ≤ dB := Real.rpow_nonneg hsub_nn _
      change dist r'.fst (geodesicStep c.fst r'.fst dB) = max 0 (Dmid - dB)
      rw [dist_comm, geodesicStep_dist_right hdB_nn]
    have hc'snd : c'.snd = geodesicStep c.snd r'.snd dT := by
      dsimp only [c', treePhaseTwoStep]
      rw [ite_eq_right (not_le.mpr ht), ite_eq_right hB]
      rfl
    have hφ_pow_ge : (φ * t) ^ pr ≤ t ^ pr - dT ^ pr := by
      have hdT_nn : 0 ≤ dT := le_min dist_nonneg (mul_nonneg hs0.le ht.le)
      have h1 : dT ^ pr ≤ (s * t) ^ pr := Real.rpow_le_rpow hdT_nn (min_le_right _ _) hpr0.le
      have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
        rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
      linarith
    have hdB_ge_φt : φ * t ≤ dB := by
      have hφt_nn : 0 ≤ φ * t := mul_nonneg hφ0.le ht.le
      have hpow : ((φ * t) ^ pr) ^ (1 / pr) ≤ dB :=
        Real.rpow_le_rpow (Real.rpow_nonneg hφt_nn pr) hφ_pow_ge (by positivity)
      rwa [← Real.rpow_mul hφt_nn, mul_one_div_cancel hpr0.ne', Real.rpow_one] at hpow
    have hdB_pos : 0 < dB := (mul_pos hφ0 ht).trans_le hdB_ge_φt
    have hdB_pow : dB ^ pr + dT ^ pr = t ^ pr := by
      have hsub_nn : 0 ≤ t ^ pr - dT ^ pr :=
        (Real.rpow_nonneg (mul_nonneg hφ0.le ht.le) pr).trans hφ_pow_ge
      dsimp only [dB]
      rw [← Real.rpow_mul hsub_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
      ring
    by_cases hgapMid_le : gapMid ≤ s * t
    · have hdT_eq : dT = gapMid := min_eq_left hgapMid_le
      have hgap'_zero : gap' = 0 := by
        have h := geodesicStep_dist_right (x := c.snd) (y := r'.snd) (by positivity : 0 ≤ dT)
        rw [← hc'snd] at h
        have h1 : dist c.snd r'.snd - dT ≤ 0 := by
          change gapMid - dT ≤ 0
          linarith
        rw [max_eq_left h1] at h
        exact h
      have hD'_le : D' ≤ D + L * gap := by
        rw [hD'_eq]
        refine max_le (add_nonneg dist_nonneg (mul_nonneg hL0.le dist_nonneg)) ?_
        have hy := young_case2_sub2a_le hpr hs0 hφ0 hL hdB_pos hdB_ge_φt
          (le_min dist_nonneg (mul_nonneg hs0.le ht.le)) (min_le_right _ _) hdB_pow
          dist_nonneg dist_nonneg hdr_pow
        have hmax : max 0 (L * (dT - d_rT)) ≤ L * gap := by
          refine max_le (mul_nonneg hL0.le dist_nonneg) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
        linarith
      refine ⟨by rw [hgap'_zero, mul_zero, add_zero]; exact hD'_le, fun hgap'_pos ↦ ?_⟩
      linarith
    · have hst_lt : s * t < gapMid := lt_of_not_ge hgapMid_le
      have hdT_eq : dT = s * t := min_eq_right hst_lt.le
      have hst_pos : 0 < s * t := mul_pos hs0 ht
      have hc'snd' : c'.snd = geodesicStep c.snd r'.snd (s * t) := by rwa [hdT_eq] at hc'snd
      refine hcommon (s * t) hst_pos le_rfl hc'snd' (fun h ↦ absurd h (not_le.mpr hst_lt)) ?_
      intro _
      have hdB_eq : dB = φ * t := by
        have hpow : dB ^ pr = (φ * t) ^ pr := by
          have hsum : (φ * t) ^ pr + (s * t) ^ pr = t ^ pr := by
            rw [Real.mul_rpow hφ0.le ht.le, Real.mul_rpow hs0.le ht.le, ← add_mul, hφs, one_mul]
          rw [hdT_eq] at hdB_pow
          linarith
        exact (Real.rpow_left_inj hdB_pos.le (mul_nonneg hφ0.le ht.le) hpr0.ne').mp hpow
      rw [hD'_eq, hdB_eq, max_eq_right (sub_nonneg.mpr hB_gt.le)]
      have hy := young_case2_le hpr hs0 hφ0 hφs hL ht dist_nonneg dist_nonneg hdr_pow
      linarith

end TreePhaseTwoStep

section TreeCylinderUpperBound

private noncomputable def treeTwoPhaseCopStrategy {B T : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [TauCeti.IsGeodesicSpace T]
    {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (N₀ : ℕ) (τ : ℕ → ℝ) {s φ : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) : CopStrategy (WithLp p (B × T)) k where
  move r' c σ :=
    let := Classical.propDecidable
    if ∃ m < N₀, σ 0 = τ m then
      let m := sInf {a : ℕ | a < N₀ ∧ σ 0 = τ a}
      let cB' := optCopStep (N₀ - (m + 1)) r'.fst (fun j ↦ (c j).fst) σ
      fun i ↦ WithLp.toLp p (cB' i, (c i).snd)
    else
      fun i ↦ treePhaseTwoStep p s φ (c i) r' (σ 0)
  dist_move_le r' c σ hσ i := by
    dsimp only
    split_ifs with h
    · rw [dist_toLp_snd_eq]
      exact dist_optCopStep_apply_le r'.fst (fun j ↦ (c j).fst) hσ i
    · exact dist_treePhaseTwoStep_le hp1 hp_top hs0 hφ0 hφs hσ (c i) r'

private lemma treeTwoPhaseCopStrategy_phase1 {B T : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [TauCeti.IsGeodesicSpace T]
    {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (N₀ : ℕ) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) {s φ : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (sRob : RobberStrategy (WithLp p (B × T)) k) :
    let q := treeTwoPhaseCopStrategy hp1 hp_top N₀ τ hs0 hφ0 hφs
    let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
    ∀ m ≤ N₀,
      finiteVal (N₀ - m) (traj m).1.fst (fun i ↦ ((traj m).2 i).fst) (shift^[m] τ) ≤
        finiteVal N₀ sRob.initR.fst (fun i ↦ (sRob.initC i).fst) τ := by
  intro q traj m hm
  induction m with
  | zero => simp [traj]
  | succ m ih =>
    have hm_lt : m < N₀ := Nat.lt_of_succ_le hm
    have hprev := ih hm_lt.le
    have hrob : dist (traj m).1.fst (traj (m + 1)).1.fst ≤ (shift^[m] τ) 0 := by
      have h1 := trajectory_robber_dist_le sRob.initR sRob.initC sRob.moveStrat q
        (hτ.isAgility.nonneg m) (n := m)
      have h2 := WithLp.dist_fst_le (traj m).1 (traj (m + 1)).1
      simpa [shift_iterate] using h2.trans h1
    have hc_eq : (fun i ↦ ((traj (m + 1)).2 i).fst) =
        optCopStep (N₀ - (m + 1)) (traj (m + 1)).1.fst (fun i ↦ ((traj m).2 i).fst)
          (shift^[m] τ) := by
      funext i
      change (q.move (traj (m + 1)).1 (traj m).2 (shift^[m] τ) i).fst = _
      have hex : ∃ m' < N₀, (shift^[m] τ) 0 = τ m' :=
        ⟨m, hm_lt, by simp [shift_iterate]⟩
      have hmem := Nat.sInf_mem (s := {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a}) hex
      have hsInf_eq : sInf {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a} = m := by
        have hspec : τ m = τ (sInf {a : ℕ | a < N₀ ∧ (shift^[m] τ) 0 = τ a}) := by
          simpa [shift_iterate] using hmem.2
        exact hτ.injective hspec.symm
      dsimp only [q, treeTwoPhaseCopStrategy]
      split_ifs
      change (WithLp.toLp p _).fst = _
      rw [hsInf_eq]
      rfl
    have hτm : 0 ≤ (shift^[m] τ) 0 := by
      simpa [shift_iterate] using hτ.isAgility.nonneg m
    have hstep := finiteVal_optCopStep_le_succ (N := N₀ - (m + 1)) hτm hrob
      (c := fun i ↦ ((traj m).2 i).fst)
    rw [← hc_eq, show shift (shift^[m] τ) = shift^[m + 1] τ by
      rw [← Function.iterate_succ_apply' shift m τ]] at hstep
    rw [show N₀ - (m + 1) + 1 = N₀ - m by omega] at hstep
    exact hstep.trans hprev

private lemma treeTwoPhaseCopStrategy_phase2 {B T : Type*} [MetricSpace B] [CompactSpace B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [TauCeti.IsGeodesicSpace T]
    {k : ℕ} [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (N₀ : ℕ) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) {s φ : ℝ} (hs0 : 0 < s) (hφ0 : 0 < φ)
    (hφs : φ ^ p.toReal + s ^ p.toReal = 1) (sRob : RobberStrategy (WithLp p (B × T)) k)
    (j : ℕ) (i : Fin k) :
    let q := treeTwoPhaseCopStrategy hp1 hp_top N₀ τ hs0 hφ0 hφs
    let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
    (traj (N₀ + j + 1)).2 i =
      treePhaseTwoStep p s φ ((traj (N₀ + j)).2 i) (traj (N₀ + j + 1)).1 (τ (N₀ + j)) := by
  intro q traj
  change q.move (traj (N₀ + j + 1)).1 (traj (N₀ + j)).2 (shift^[N₀ + j] τ) i = _
  have hno : ¬ ∃ m < N₀, (shift^[N₀ + j] τ) 0 = τ m := by
    rintro ⟨m, hm, heq⟩
    simp only [shift_iterate, zero_add] at heq
    have hlt : m < N₀ + j := by omega
    exact (hτ.strictAnti hlt).ne heq
  dsimp only [q, treeTwoPhaseCopStrategy]
  rw [ite_eq_right hno]
  simp [shift_iterate]

/-- **Example 3 (tree upper bound, decreasing agility, `infVal` supremum)**: for `1 < p < ∞`,
any compact nonempty $\mathbb{R}$-tree `T`, and any strictly decreasing agility `τ`,
`\overline{\mathrm{Val}}_R(B \times_p T, k, \tau) \le \sup_{(r, c)} \Val(r, c, \tau)`. -/
theorem valRAt_withLpTree_le_iSup_infVal {B T : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × T)) k τ ≤ ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  have hpr : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using h1
  let V : ℝ := ⨆ x : B × (Fin k → B), infVal x.1 x.2 τ
  have hbddV : BddAbove (Set.range fun x : B × (Fin k → B) ↦ infVal x.1 x.2 τ) :=
    ⟨Metric.diam (Set.univ : Set B), by
      rintro _ ⟨x, rfl⟩
      exact (infVal_le_copDist x.1 x.2 τ).trans (copDist_le_diam x.1 x.2)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let diamT : ℝ := Metric.diam (Set.univ : Set T)
  have hdiamT_nn : 0 ≤ diamT := Metric.diam_nonneg
  have hε_scaled : 0 < ε / (diamT + 1) := by positivity
  obtain ⟨s, φ, L, hs0, hs1, hφ0, hφ1, hφs, hL, hL0, hL_lt⟩ :=
    exists_slope_params hpr hε_scaled
  obtain ⟨N₀, hN₀⟩ :=
    exists_forall_isEpsApprox (X := B) (k := k) (show 0 < ε / 4 by positivity) τ
  let q := treeTwoPhaseCopStrategy (B := B) (T := T) (k := k) hp1 hp_top N₀ τ hs0 hφ0 hφs
  refine (valRAt_le_of_strategy q fun sRob ↦ ?_).trans (le_refl _)
  let traj := trajectory sRob.initR sRob.initC τ sRob.moveStrat q
  have hfin_N₀ := treeTwoPhaseCopStrategy_phase1 hp1 hp_top N₀ hτ hs0 hφ0 hφs sRob N₀ (le_refl N₀)
  rw [Nat.sub_self, finiteVal_zero] at hfin_N₀
  have happrox := hN₀ N₀ (le_refl N₀) sRob.initR.fst (fun i ↦ (sRob.initC i).fst)
  have hinf_le_V : infVal sRob.initR.fst (fun i ↦ (sRob.initC i).fst) τ ≤ V :=
    le_ciSup hbddV (sRob.initR.fst, fun i ↦ (sRob.initC i).fst)
  have hcop_lt : copDist (traj N₀).1.fst (fun i ↦ ((traj N₀).2 i).fst) < V + ε / 4 := by
    linarith
  obtain ⟨i₀, hi₀⟩ := exists_copDist_eq (traj N₀).1.fst (fun i ↦ ((traj N₀).2 i).fst)
  let D : ℕ → ℝ := fun m ↦ dist (traj m).1.fst ((traj m).2 i₀).fst
  let gap : ℕ → ℝ := fun m ↦ dist ((traj m).2 i₀).snd (traj m).1.snd
  let Φ : ℕ → ℝ := fun m ↦ D m + L * gap m
  have hD_N₀ : D N₀ < V + ε / 4 := by
    change dist (traj N₀).1.fst ((traj N₀).2 i₀).fst < V + ε / 4
    linarith [hi₀]
  have hgap_N₀ : gap N₀ ≤ diamT :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hL_diam_lt : L * diamT < ε / 4 := by
    have h1 : L * diamT ≤ L * (diamT + 1) := mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have h2 : L * (diamT + 1) < (ε / (diamT + 1) / 4) * (diamT + 1) :=
      mul_lt_mul_of_pos_right hL_lt (by positivity)
    have hsim : (ε / (diamT + 1) / 4) * (diamT + 1) = ε / 4 := by
      rw [div_right_comm, div_mul_cancel₀ _ (by positivity)]
    linarith
  have hΦ_N₀ : Φ N₀ < V + ε / 2 := by
    have hLgap : L * gap N₀ ≤ L * diamT := mul_le_mul_of_nonneg_left hgap_N₀ hL0.le
    linarith
  have hstep_all : ∀ j : ℕ,
      (Φ (N₀ + j + 1) ≤ Φ (N₀ + j)) ∧
      (0 < gap (N₀ + j + 1) →
        ((traj (N₀ + j + 1)).2 i₀).snd ∈
          Metric.metricSegment T ((traj (N₀ + j)).2 i₀).snd (traj (N₀ + j + 1)).1.snd ∧
        s * τ (N₀ + j) ≤ dist ((traj (N₀ + j)).2 i₀).snd ((traj (N₀ + j + 1)).2 i₀).snd ∧
        Φ (N₀ + j + 1) ≤ Φ (N₀ + j) - L * (dist ((traj (N₀ + j)).2 i₀).snd (traj (N₀ + j)).1.snd +
          dist (traj (N₀ + j)).1.snd (traj (N₀ + j + 1)).1.snd -
          dist ((traj (N₀ + j)).2 i₀).snd (traj (N₀ + j + 1)).1.snd)) := by
    intro j
    have hrr' : dist (traj (N₀ + j)).1 (traj (N₀ + j + 1)).1 ≤ τ (N₀ + j) :=
      trajectory_robber_dist_le sRob.initR sRob.initC sRob.moveStrat q
        (hτ.isAgility.nonneg (N₀ + j))
    have hc' : (traj (N₀ + j + 1)).2 i₀ =
        treePhaseTwoStep p s φ ((traj (N₀ + j)).2 i₀) (traj (N₀ + j + 1)).1 (τ (N₀ + j)) :=
      treeTwoPhaseCopStrategy_phase2 hp1 hp_top N₀ hτ hs0 hφ0 hφs sRob j i₀
    have hdes := treePhaseTwoStep_descent hp1 hp_top hs0 hφ0 hφs hL
      (hτ.isAgility.pos (N₀ + j)) (c := (traj (N₀ + j)).2 i₀) hrr'
    dsimp only [Φ, D, gap]
    rwa [hc']
  have hΦ_le_N₀ : ∀ j : ℕ, Φ (N₀ + j) ≤ Φ N₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (hstep_all j).1.trans ih
  by_contra hnot
  push Not at hnot
  have hfar : ∀ j : ℕ, V + ε < dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) := by
    intro j
    have h1 := gameOutcomeFrom_le_step sRob.initR sRob.initC τ sRob.moveStrat q (N₀ + j)
    have h2 : copDist (traj (N₀ + j)).1 (traj (N₀ + j)).2 ≤
        dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) :=
      copDist_le _ _ i₀
    change gameOutcome τ sRob q ≤ _ at h1
    linarith
  have hgap_lb : ∀ j : ℕ, ε / 2 < gap (N₀ + j) := by
    intro j
    have htri : dist (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀) ≤
        D (N₀ + j) + gap (N₀ + j) := by
      have h := dist_withLp_prod_le_add p (traj (N₀ + j)).1 ((traj (N₀ + j)).2 i₀)
      simpa [D, gap, dist_comm] using h
    have h1 := hfar j
    have h2 : D (N₀ + j) + L * gap (N₀ + j) < V + ε / 2 := (hΦ_le_N₀ j).trans_lt hΦ_N₀
    have h3 : 0 ≤ L * gap (N₀ + j) := mul_nonneg hL0.le dist_nonneg
    linarith
  have hΦ_nonneg : ∀ m, 0 ≤ Φ m := fun m ↦
    add_nonneg dist_nonneg (mul_nonneg hL0.le dist_nonneg)
  have hcross_fin : ∃ J₀ : ℕ, ∀ j ≥ J₀, ¬ (Φ (N₀ + j + 1) ≤ Φ (N₀ + j) - L * ε) := by
    by_contra hinf
    push Not at hinf
    have hchain : ∀ K : ℕ, ∃ j : ℕ, Φ (N₀ + j) ≤ Φ N₀ - K * (L * ε) := by
      intro K
      induction K with
      | zero => exact ⟨0, by simp⟩
      | succ K ih =>
        obtain ⟨j₁, hj₁⟩ := ih
        obtain ⟨j₂, hj₂_ge, hj₂_drop⟩ := hinf j₁
        have hmono : Φ (N₀ + j₂) ≤ Φ (N₀ + j₁) := by
          have hdiff : ∀ d : ℕ, Φ (N₀ + (j₁ + d)) ≤ Φ (N₀ + j₁) := by
            intro d
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [show N₀ + (j₁ + (d + 1)) = N₀ + (j₁ + d) + 1 by omega]
              exact (hstep_all (j₁ + d)).1.trans ihd
          rw [show j₂ = j₁ + (j₂ - j₁) by omega]
          exact hdiff (j₂ - j₁)
        refine ⟨j₂ + 1, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, show N₀ + (j₂ + 1) = N₀ + j₂ + 1 by omega]
        nlinarith [hj₂_drop, hmono, hj₁]
    obtain ⟨K, hK⟩ := exists_nat_gt (Φ N₀ / (L * ε))
    obtain ⟨j, hj⟩ := hchain K
    have hle_pos : 0 < L * ε := mul_pos hL0 hε
    have hK_mul : Φ N₀ < K * (L * ε) := (div_lt_iff₀ hle_pos).mp hK
    linarith [hΦ_nonneg (N₀ + j)]
  obtain ⟨J₀, hJ₀⟩ := hcross_fin
  let cT : ℕ → T := fun u ↦ ((traj (N₀ + (J₀ + u))).2 i₀).snd
  let rT : ℕ → T := fun u ↦ (traj (N₀ + (J₀ + u))).1.snd
  have hstep_pos : ∀ u : ℕ,
      cT (u + 1) ∈ Metric.metricSegment T (cT u) (rT (u + 1)) ∧
      s * τ (N₀ + (J₀ + u)) ≤ dist (cT u) (cT (u + 1)) ∧
      Φ (N₀ + (J₀ + u) + 1) ≤ Φ (N₀ + (J₀ + u)) -
        L * (dist (cT u) (rT u) + dist (rT u) (rT (u + 1)) - dist (cT u) (rT (u + 1))) := by
    intro u
    have hg : 0 < gap (N₀ + (J₀ + u) + 1) := by
      have hg' := hgap_lb (J₀ + u + 1)
      rw [← Nat.add_assoc] at hg'
      linarith
    have hst := (hstep_all (J₀ + u)).2 hg
    simpa [cT, rT, Nat.add_assoc] using hst
  have hcT_ne : ∀ u : ℕ, cT u ≠ cT (u + 1) := by
    intro u heq
    have hdist := (hstep_pos u).2.1
    rw [heq, dist_self] at hdist
    have hpos : 0 < s * τ (N₀ + (J₀ + u)) := mul_pos hs0 (hτ.isAgility.pos _)
    linarith
  have hinter : ∀ u : ℕ, Metric.metricSegment T (cT u) (cT (u + 1)) ∩
      Metric.metricSegment T (cT (u + 1)) (cT (u + 2)) ⊆ {cT (u + 1)} := by
    intro u z ⟨hz1, hz2⟩
    by_contra hz_ne
    have hback := realTree_backtrack_ineq (hstep_pos u).1 (hstep_pos (u + 1)).1 hz1 hz2 hz_ne
    have hdrop := (hstep_pos (u + 1)).2.2
    have hgap_u1 : ε / 2 < dist (cT (u + 1)) (rT (u + 1)) := by
      have hg := hgap_lb (J₀ + u + 1)
      simpa [gap, cT, rT, Nat.add_assoc] using hg
    have hL_drop : Φ (N₀ + (J₀ + u + 1) + 1) ≤ Φ (N₀ + (J₀ + u + 1)) - L * ε := by
      have hmul : L * ε ≤
          L * (dist (cT (u + 1)) (rT (u + 1)) + dist (rT (u + 1)) (rT (u + 2)) -
            dist (cT (u + 1)) (rT (u + 2))) := by
        calc
          L * ε = L * (2 * (ε / 2)) := by ring
          _ ≤ L * (2 * dist (cT (u + 1)) (rT (u + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) hL0.le
          _ ≤ L * (dist (cT (u + 1)) (rT (u + 1)) + dist (rT (u + 1)) (rT (u + 2)) -
              dist (cT (u + 1)) (rT (u + 2))) :=
            mul_le_mul_of_nonneg_left hback hL0.le
      rw [show J₀ + (u + 1) = J₀ + u + 1 by omega] at hdrop
      linarith
    exact hJ₀ (J₀ + u + 1) (by omega) (by simpa [Nat.add_assoc] using hL_drop)
  have hchain := realTree_geodesic_chain cT hcT_ne hinter
  obtain ⟨u, hu⟩ :=
    (hτ.isAgility.shift_iterate (N₀ + J₀)).exists_partialSum_ge ((diamT + 1) / s)
  have hdist_chain := (hchain u).1
  have hsum_ge : s * partialSum (shift^[N₀ + J₀] τ) u ≤
      ∑ m ∈ Finset.range u, dist (cT m) (cT (m + 1)) := by
    rw [partialSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simpa [shift_iterate, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (hstep_pos m).2.1
  have hmul : diamT + 1 ≤ s * partialSum (shift^[N₀ + J₀] τ) u := by
    have := mul_le_mul_of_nonneg_left hu hs0.le
    rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hdiam_le : dist (cT 0) (cT u) ≤ diamT :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  linarith

/-- **Example 3 (tree upper bound, decreasing agility, `stdVal` supremum)**: for `1 < p < ∞`,
any compact nonempty $\mathbb{R}$-tree `T`, and any strictly decreasing agility `τ`,
`\overline{\mathrm{Val}}_R(B \times_p T, k, \tau) \le \sup_{(r, c)} \Val(r, c)`. -/
theorem valRAt_withLpTree_le_iSup_stdVal {B T : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × T)) k τ ≤ ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  have hbdd : BddAbove (Set.range fun x : B × (Fin k → B) ↦ stdVal x.1 x.2) :=
    ⟨Metric.diam (Set.univ : Set B), by
      rintro _ ⟨x, rfl⟩
      exact (stdVal_le_copDist x.1 x.2).trans (copDist_le_diam x.1 x.2)⟩
  refine (valRAt_withLpTree_le_iSup_infVal k hp1 hp_top hτ).trans ?_
  exact ciSup_le fun x ↦ (infVal_le_stdVal x.1 x.2 hτ.isAgility).trans (le_ciSup hbdd x)

/-- **Example 3 (tree `valC` upper bound, `stdVal` supremum)**: for `1 < p < ∞` and any compact
nonempty $\mathbb{R}$-tree `T`,
`\underline{\mathrm{Val}}_C(B \times_p T, k) \le \sup_{(r, c)} \Val(r, c)`. -/
theorem valC_withLpTree_le_iSup_stdVal {B T : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) :
    valC (WithLp p (B × T)) k ≤ ⨆ x : B × (Fin k → B), stdVal x.1 x.2 := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  let : TauCeti.IsGeodesicSpace (WithLp p (B × T)) := instIsGeodesicSpaceWithLpProdTree
  rw [valC_eq_sSup_decreasing]
  refine csSup_le ?_ ?_
  · refine ⟨valCAt (WithLp p (B × T)) k (harmonicAgility 1), harmonicAgility 1,
      isDecreasingAgility_harmonicAgility one_pos, rfl⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (valCAt_le_valRAt τ).trans (valRAt_withLpTree_le_iSup_stdVal k hp1 hp_top hτ)

end TreeCylinderUpperBound

section TreeCylinderEquality

/-- **Example 3 (tree decreasing-agility upper bound in terms of `valR B k`)**: for `1 < p < ∞`,
any compact nonempty $\mathbb{R}$-tree `T`, and any strictly decreasing agility `τ`,
`\overline{\mathrm{Val}}_R(B \times_p T, k, \tau) \le \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valRAt_withLpTree_le_valR_of_decreasing {B T : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {τ : ℕ → ℝ} (hτ : IsDecreasingAgility τ) :
    valRAt (WithLp p (B × T)) k τ ≤ valR B k :=
  (valRAt_withLpTree_le_iSup_stdVal k hp1 hp_top hτ).trans (valR_eq_iSup_stdVal (X := B)).symm.le

/-- **Example 3 (tree lower game value equality)**: for `1 < p < ∞`, any compact nonempty
$\mathbb{R}$-tree `T`, and any `k ≥ 1`,
`\underline{\mathrm{Val}}_C(B \times_p T, k) = \underline{\mathrm{Val}}_C(B, k)`. -/
theorem valC_withLpTree_eq {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) :
    valC (WithLp p (B × T)) k = valC B k := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  exact le_antisymm
    ((valC_withLpTree_le_iSup_stdVal k hp1 hp_top).trans (valC_eq_iSup_stdVal (X := B)).symm.le)
    (valC_le_valC_withLpProd_of_nonempty k p)

/-- **Example 3 (tree upper game value equality)**: for `1 < p < ∞`, any compact nonempty
$\mathbb{R}$-tree `T`, and any `k ≥ 1`,
`\overline{\mathrm{Val}}_R(B \times_p T, k) = \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valR_withLpTree_eq {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) :
    valR (WithLp p (B × T)) k = valR B k := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : TauCeti.IsGeodesicSpace (WithLp p (B × T)) := instIsGeodesicSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  calc
    valR (WithLp p (B × T)) k
        = valC (WithLp p (B × T)) k := (valC_eq_valR).symm
    _ = valC B k := valC_withLpTree_eq k hp1 hp_top
    _ = valR B k := valC_eq_valR

/-- Real-exponent specialization of `valC_withLpTree_eq` for `1 < p`. -/
theorem valC_treeCylinder_eq {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    valC (WithLp (ENNReal.ofReal p) (B × T)) k = valC B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valC_withLpTree_eq k hp1 ENNReal.ofReal_ne_top

/-- **Example 3 (real-exponent tree-cylinder theorem)**: for any `1 < p`, `k ≥ 1`, and compact
nonempty $\mathbb{R}$-tree `T`,
`\overline{\mathrm{Val}}_R(B \times_p T, k) = \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valR_treeCylinder_eq {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    valR (WithLp (ENNReal.ofReal p) (B × T)) k = valR B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact valR_withLpTree_eq k hp1 ENNReal.ofReal_ne_top

/-- Cops win on `B \times_p T` (`1 < p < ∞`) if and only if they win on `B`. -/
theorem copsWin_withLpTree_iff {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) :
    CopsWin (WithLp p (B × T)) k ↔ CopsWin B k := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  rw [copsWin_def, copsWin_def, valC_withLpTree_eq k hp1 hp_top]

/-- Real-exponent specialization of `copsWin_withLpTree_iff` for `1 < p`. -/
theorem copsWin_treeCylinder_iff {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    CopsWin (WithLp (ENNReal.ofReal p) (B × T)) k ↔ CopsWin B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact copsWin_withLpTree_iff k hp1 ENNReal.ofReal_ne_top

/-- The robber wins on `B \times_p T` (`1 < p < ∞`) if and only if they win on `B`. -/
theorem robberWins_withLpTree_iff {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) :
    RobberWins (WithLp p (B × T)) k ↔ RobberWins B k := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  rw [robberWins_def, robberWins_def, valR_withLpTree_eq k hp1 hp_top]

/-- Real-exponent specialization of `robberWins_withLpTree_iff` for `1 < p`. -/
theorem robberWins_treeCylinder_iff {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    RobberWins (WithLp (ENNReal.ofReal p) (B × T)) k ↔ RobberWins B k := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact robberWins_withLpTree_iff k hp1 ENNReal.ofReal_ne_top

/-- The cop number of `B \times_p T` (`1 < p < ∞`) equals the cop number of `B` for every
compact nonempty $\mathbb{R}$-tree `T`. -/
theorem copNumber_withLpTree {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    copNumber (WithLp p (B × T)) = copNumber B := by
  let : CompactSpace (WithLp p (B × T)) := instCompactSpaceWithLpProdTree
  let : Nonempty (WithLp p (B × T)) := instNonemptyWithLpProdTree
  rw [copNumber_def, copNumber_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hwin ↦ ?_
    have hwin' : CopsWin (WithLp p (B × T)) k := (copsWin_withLpTree_iff k hp1 hp_top).2 hwin
    exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le hwin' le_rfl))
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hwin ↦ ?_
    have hwin' : CopsWin B k := (copsWin_withLpTree_iff k hp1 hp_top).1 hwin
    exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le hwin' le_rfl))

/-- Real-exponent specialization of `copNumber_withLpTree` for `1 < p`. -/
theorem copNumber_treeCylinder {B T : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B]
    [TauCeti.IsGeodesicSpace B] [MetricSpace T] [CompactSpace T] [Nonempty T]
    [Metric.IsRealTree T] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    copNumber (WithLp (ENNReal.ofReal p) (B × T)) = copNumber B := by
  have hp1 : (1 : ENNReal) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  exact copNumber_withLpTree hp1 ENNReal.ofReal_ne_top

end TreeCylinderEquality

section MetricGraphTreeSpecialization

/-! ### Specialization to Finite Metric Trees (`MetricGraph.IsMetricTree`) -/

/-- Scoped combinatorial compactness witness on `G` induced by `Fact G.IsMetricTree`. -/
scoped instance instFactIsCompactGraphOfIsMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] : Fact G.IsCompactGraph :=
  ⟨MetricGraph.IsMetricTree.isCompactGraph Fact.out⟩

/-- Scoped compactness instance on `G.Point` induced by `Fact G.IsMetricTree`. -/
scoped instance instCompactSpacePointOfIsMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] : CompactSpace G.Point :=
  G.compactSpace_of_isCompactGraph

/-- Scoped nonemptiness instance on `G.Point` induced by `Fact G.IsMetricTree`. -/
scoped instance instNonemptyPointOfIsMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] : Nonempty G.Point :=
  ⟨.vertex (Classical.choice (Fact.out : G.IsMetricTree).isConnected.nonempty)⟩

/-- Cycle-space bridge: a connected rayless finite-edge metric multigraph with trivial binary
cycle space `G.cycleSpace = ⊥` satisfies `Fact G.IsMetricTree`. -/
theorem factIsMetricTree_of_cycleSpace_eq_bot {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fintype BEdge] (hconn : G.IsConnected) (hray : IsEmpty Ray)
    (hcyc : G.cycleSpace = ⊥) : Fact G.IsMetricTree :=
  ⟨(G.isMetricTree_iff_cycleSpace_eq_bot).mpr ⟨hconn, hray, hcyc⟩⟩

/-- **Example 3 (`MetricGraph` tree, lower game value equality)**: for any finite metric tree
`G` (`[Fact G.IsMetricTree]`) and `1 < p < ∞`,
`\underline{\mathrm{Val}}_C(B \times_p G, k) = \underline{\mathrm{Val}}_C(B, k)`. -/
theorem valC_withLpMetricTree_eq {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    valC (WithLp p (B × G.Point)) k = valC B k :=
  valC_withLpTree_eq k hp1 hp_top

/-- **Example 3 (`MetricGraph` tree, upper game value equality)**: for any finite metric tree
`G` (`[Fact G.IsMetricTree]`) and `1 < p < ∞`,
`\overline{\mathrm{Val}}_R(B \times_p G, k) = \overline{\mathrm{Val}}_R(B, k)`. -/
theorem valR_withLpMetricTree_eq {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    valR (WithLp p (B × G.Point)) k = valR B k :=
  valR_withLpTree_eq k hp1 hp_top

/-- Real-exponent `MetricGraph` tree lower game value equality for `1 < p`. -/
theorem valC_metricGraphTree_eq {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    valC (WithLp (ENNReal.ofReal p) (B × G.Point)) k = valC B k :=
  valC_treeCylinder_eq k p hp

/-- Real-exponent `MetricGraph` tree upper game value equality for `1 < p`. -/
theorem valR_metricGraphTree_eq {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    valR (WithLp (ENNReal.ofReal p) (B × G.Point)) k = valR B k :=
  valR_treeCylinder_eq k p hp

/-- Cops win on `B \times_p G` (`1 < p`, `G` a finite metric tree) iff they win on `B`. -/
theorem copsWin_metricGraphTree_iff {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    CopsWin (WithLp (ENNReal.ofReal p) (B × G.Point)) k ↔ CopsWin B k :=
  copsWin_treeCylinder_iff k p hp

/-- Robber wins on `B \times_p G` (`1 < p`, `G` a finite metric tree) iff they win on `B`. -/
theorem robberWins_metricGraphTree_iff {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (k : ℕ) [NeZero k] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    RobberWins (WithLp (ENNReal.ofReal p) (B × G.Point)) k ↔ RobberWins B k :=
  robberWins_treeCylinder_iff k p hp

/-- Cop number equality `c(B \times_p G) = c(B)` for any finite metric tree `G` and `1 < p < ∞`.
-/
theorem copNumber_withLpMetricTree {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    copNumber (WithLp p (B × G.Point)) = copNumber B :=
  copNumber_withLpTree hp1 hp_top

/-- Cop number equality `c(B \times_p G) = c(B)` for any finite metric tree `G` and `1 < p`. -/
theorem copNumber_metricGraphTree {B V BEdge Ray : Type*} [MetricSpace B] [CompactSpace B]
    [Nonempty B] [TauCeti.IsGeodesicSpace B] (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    copNumber (WithLp (ENNReal.ofReal p) (B × G.Point)) = copNumber B :=
  copNumber_treeCylinder p hp

private lemma isMetricTree_twoEdgeTree :
    ((MetricGraph.segmentGraph 1 zero_lt_one).attachLeafSegment true 1 zero_lt_one).IsMetricTree :=
  MetricGraph.isMetricTree_attachLeafSegment
    (MetricGraph.isMetricTree_segmentGraph 1 zero_lt_one) true 1 zero_lt_one

/-- Local `IsMetricTree` witness on the concrete 2-edge tree used in
`copNumber_unitInterval_prod_twoEdgeTree`. -/
local instance instFactIsMetricTreeTwoEdgeTree :
    Fact ((MetricGraph.segmentGraph 1 zero_lt_one).attachLeafSegment true 1
      zero_lt_one).IsMetricTree :=
  ⟨isMetricTree_twoEdgeTree⟩

/-- Concrete non-vacuity witness for `MetricGraph.IsMetricTree`: taking `B = unitInterval` and
`T` to be the 2-edge metric tree `(segmentGraph 1 zero_lt_one).attachLeafSegment true 1
zero_lt_one`, `copNumber (WithLp (2 : ENNReal) (unitInterval × T.Point)) = 1`. -/
theorem copNumber_unitInterval_prod_twoEdgeTree :
    copNumber (WithLp (2 : ENNReal) (unitInterval ×
      ((MetricGraph.segmentGraph 1 zero_lt_one).attachLeafSegment true 1
        zero_lt_one).Point)) = 1 := by
  have : TauCeti.IsGeodesicSpace unitInterval := instIsGeodesicSpaceUnitInterval
  rw [copNumber_withLpMetricTree
    ((MetricGraph.segmentGraph 1 zero_lt_one).attachLeafSegment true 1 zero_lt_one)
    (by norm_num : (1 : ENNReal) < 2) (by norm_num : (2 : ENNReal) ≠ ⊤), copNumber_unitInterval]

end MetricGraphTreeSpecialization

end Papers.arxiv_2112_03018

end
