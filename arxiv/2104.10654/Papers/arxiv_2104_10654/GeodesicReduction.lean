module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_10654.CoarseHyperballean
public import PaperLib.Topology.GeodesicQuasiIsometry
public import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Geodesic Metric Spaces and Coarse Reduction to Connected Simple Graphs

This module establishes the metric-to-graph coarse reduction used in Igor Protasov,
*Coarse selectors of graphs* (`arXiv:2104.10654`), formalized in Lean with standard Lean axioms.
We prove the arc-length isometric-embedding characterization of geodesic metric spaces, bridge
unboundedness between `CoarseSpace.ofPseudoMetricSpace` and `BoundedSpace`, construct the metric
proximity graph `proximityGraph V R` on a net `V ⊆ X`, relate it to overlapping open unit balls
(`exists_ball_inter_nonempty_iff_dist_lt_four`), and show via Zorn's maximal `2`-separated net
theorem that every nonempty geodesic metric space contains a `2`-separated coarsely dense subset `V`
asymorphic to a connected simple graph `Γ` on `V`, hence is coarsely equivalent to
`Γ.WithGraphDist`.

## Main declarations

- `Papers.arxiv_2104_10654.isGeodesicSpace_of_exists_isometry_Icc`,
  `Papers.arxiv_2104_10654.isGeodesicSpace_iff_exists_isometry_Icc`,
  `Papers.arxiv_2104_10654.pairwise_disjoint_ball_iff_isSeparatedBy`: arc-length
  isometric-embedding characterization of geodesic metric spaces and equivalence between pairwise
  disjoint open `r`-balls and `(2 * r)`-separation on geodesic spaces.
- `Papers.arxiv_2104_10654.isBounded_univ_ofPseudoMetricSpace_iff`,
  `Papers.arxiv_2104_10654.infinite_of_not_boundedSpace`,
  `Papers.arxiv_2104_10654.nonempty_of_not_boundedSpace`,
  `Papers.arxiv_2104_10654.isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding`:
  coarse/metric unboundedness, infinitude, nonemptiness, and quasi-isometric asymorphism bridges.
- `Papers.arxiv_2104_10654.equivWithGraphDist`, `Papers.arxiv_2104_10654.proximityGraph`,
  `Papers.arxiv_2104_10654.exists_ball_inter_nonempty_iff_dist_lt_four`,
  `Papers.arxiv_2104_10654.dist_le_mul_walk_length_proximityGraph`,
  `Papers.arxiv_2104_10654.dist_le_mul_realDist_proximityGraph`,
  `Papers.arxiv_2104_10654.nonempty_of_forall_exists_dist_le`,
  `Papers.arxiv_2104_10654.isCoarselyDense_of_forall_exists_dist_le`,
  `Papers.arxiv_2104_10654.exists_walk_proximityGraph_of_chain`,
  `Papers.arxiv_2104_10654.connected_proximityGraph_of_isRoughlyGeodesicWith`,
  `Papers.arxiv_2104_10654.realDist_proximityGraph_le_of_isRoughlyGeodesicWith`,
  `Papers.arxiv_2104_10654.proximityGraph_five_connected`,
  `Papers.arxiv_2104_10654.realDist_proximityGraph_five_le`,
  `Papers.arxiv_2104_10654.isQuasiIsometry_proximityGraph_five`,
  `Papers.arxiv_2104_10654.isAsymorphism_proximityGraph_five`: metric proximity simple graphs,
  overlapping unit-ball characterization, walk lower bounds, rough-geodesic and geodesic net upper
  bounds, and `(5, 1)`-quasi-isometry / asymorphism with `Γ.WithGraphDist`.
- `Papers.arxiv_2104_10654.exists_isCoarselyDense_asymorphism_simpleGraph`,
  `Papers.arxiv_2104_10654.exists_connected_simpleGraph_isCoarselyEquivalent`: Zorn maximal
  `2`-separated net reduction of any nonempty geodesic metric space to a coarsely equivalent
  connected simple graph.

## Source correspondence

- `arXiv:2104.10654` (Igor Protasov, *Coarse selectors of graphs*,
  https://arxiv.org/abs/2104.10654):
  - Section 1 (`main.tex:125-148`, `177-183`, `241-253`; metric coarse boundedness, large
    asymorphic subspaces, and unboundedness setup for Theorem 2):
    `isBounded_univ_ofPseudoMetricSpace_iff`, `infinite_of_not_boundedSpace`,
    `nonempty_of_not_boundedSpace`, `equivWithGraphDist`,
    `isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding`.
  - Section 3 (`main.tex:462-465`; arc-length isometric-embedding definition of geodesic metric
    spaces): `isGeodesicSpace_of_exists_isometry_Icc`, `isGeodesicSpace_iff_exists_isometry_Icc`.
  - Section 3 (`main.tex:469-480`; Proof of Theorem 2(i), Zorn maximal disjoint-unit-ball net and
    graph asymorphism): `pairwise_disjoint_ball_iff_isSeparatedBy`, `proximityGraph`,
    `proximityGraph_def`, `proximityGraph_adj`, `exists_ball_inter_nonempty_iff_dist_lt_four`,
    `dist_le_mul_walk_length_proximityGraph`, `dist_le_mul_realDist_proximityGraph`,
    `nonempty_of_forall_exists_dist_le`, `isCoarselyDense_of_forall_exists_dist_le`,
    `exists_walk_proximityGraph_of_chain`,
    `connected_proximityGraph_of_isRoughlyGeodesicWith`,
    `realDist_proximityGraph_le_of_isRoughlyGeodesicWith`, `proximityGraph_five_connected`,
    `realDist_proximityGraph_five_le`, `isQuasiIsometry_proximityGraph_five`,
    `isAsymorphism_proximityGraph_five`, `exists_isCoarselyDense_asymorphism_simpleGraph`,
    `exists_connected_simpleGraph_isCoarselyEquivalent`.
-/

public section

namespace Papers.arxiv_2104_10654

open Set CoarseSpace Metric TauCeti

section ArcLengthGeodesic

/-- Any pseudometric space in which every pair of points `x, y` is joined by an isometric embedding
`f : Set.Icc (0 : ℝ) (dist x y) → X` with `f 0 = x` and `f (dist x y) = y` is geodesic. -/
theorem isGeodesicSpace_of_exists_isometry_Icc {X : Type*} [PseudoMetricSpace X]
    (h : ∀ x y : X, ∃ f : Set.Icc (0 : ℝ) (dist x y) → X,
      Isometry f ∧
        f ⟨0, Set.left_mem_Icc.mpr dist_nonneg⟩ = x ∧
        f ⟨dist x y, Set.right_mem_Icc.mpr dist_nonneg⟩ = y) :
    IsGeodesicSpace X where
  exists_isGeodesicSegment x y := by
    obtain ⟨f, hf, hf0, hfd⟩ := h x y
    let d : ℝ := dist x y
    let clamp : ℝ → Set.Icc (0 : ℝ) d := fun t ↦
      ⟨max 0 (min 1 t) * d, mul_nonneg (le_max_left _ _) dist_nonneg,
        (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left 1 t)) dist_nonneg).trans_eq
          (one_mul d)⟩
    have hclamp_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (clamp t : ℝ) = t * d := fun ht ↦ by
      change max 0 (min 1 _) * d = _; rw [min_eq_right ht.2, max_eq_right ht.1]
    refine ⟨fun t ↦ f (clamp t),
      { source := by
          rw [show clamp 0 = ⟨0, left_mem_Icc.mpr dist_nonneg⟩ from Subtype.ext (by simp [clamp]),
            hf0]
        target := by
          rw [show clamp 1 = ⟨d, right_mem_Icc.mpr dist_nonneg⟩ from Subtype.ext (by simp [clamp]),
            hfd]
        dist_eq := fun s hs t ht ↦ by
          rw [hf.dist_eq, Subtype.dist_eq, Real.dist_eq, hclamp_mem hs, hclamp_mem ht, ← sub_mul,
            abs_mul, abs_of_nonneg dist_nonneg] }⟩

/-- A metric space `X` is geodesic if and only if every pair of points `x, y : X` is joined by an
isometric embedding `f : Set.Icc (0 : ℝ) (dist x y) → X` satisfying `f 0 = x` and
`f (dist x y) = y`. -/
theorem isGeodesicSpace_iff_exists_isometry_Icc {X : Type*} [MetricSpace X] :
    IsGeodesicSpace X ↔
      ∀ x y : X, ∃ f : Set.Icc (0 : ℝ) (dist x y) → X,
        Isometry f ∧
          f ⟨0, Set.left_mem_Icc.mpr dist_nonneg⟩ = x ∧
          f ⟨dist x y, Set.right_mem_Icc.mpr dist_nonneg⟩ = y := by
  refine ⟨fun h x y ↦ ?_, isGeodesicSpace_of_exists_isometry_Icc⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · refine ⟨fun _ ↦ x, Isometry.of_dist_eq fun a b ↦ ?_, rfl, dist_eq_zero.mp hd0.symm⟩
    have ha : (a : ℝ) = 0 := le_antisymm (a.2.2.trans_eq hd0.symm) a.2.1
    have hb : (b : ℝ) = 0 := le_antisymm (b.2.2.trans_eq hd0.symm) b.2.1
    simp [Subtype.dist_eq, ha, hb]
  · obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment x y
    refine ⟨fun u ↦ γ ((u : ℝ) / dist x y), Isometry.of_dist_eq fun a b ↦ ?_, by simp [hγ.source],
      by dsimp only; rw [div_self hdpos.ne', hγ.target]⟩
    have ha : (a : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg a.2.1 hdpos.le, (div_le_one hdpos).mpr a.2.2⟩
    have hb : (b : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg b.2.1 hdpos.le, (div_le_one hdpos).mpr b.2.2⟩
    rw [hγ.dist_eq _ ha _ hb, ← sub_div, abs_div, abs_of_pos hdpos,
      div_mul_cancel₀ _ hdpos.ne', Subtype.dist_eq, Real.dist_eq]

/-- In a geodesic pseudometric space, open balls of radius `r` centered at distinct elements of
`V ⊆ X` are pairwise disjoint if and only if `V` is `(2 * r)`-separated. -/
theorem pairwise_disjoint_ball_iff_isSeparatedBy {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] {V : Set X} {r : ℝ} :
    V.Pairwise (fun u v ↦ Disjoint (Metric.ball u r) (Metric.ball v r)) ↔
      Metric.IsSeparatedBy (2 * r) V := by
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h u hu v hv hne ↦ h.disjoint_ball hu hv hne le_rfl⟩
  by_contra! hlt
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment u v
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmu : γ (1 / 2) ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_comm, hγ.dist_source_apply hhalf]; linarith
  have hmv : γ (1 / 2) ∈ Metric.ball v r := by
    rw [Metric.mem_ball, hγ.dist_apply_target hhalf]; linarith
  exact Set.disjoint_left.mp (h hu hv hne) hmu hmv

end ArcLengthGeodesic

section UnboundedBridges

/-- Under `CoarseSpace.ofPseudoMetricSpace`, the ambient universe `Set.univ` is coarsely bounded if
and only if `BoundedSpace X` holds. -/
theorem isBounded_univ_ofPseudoMetricSpace_iff {X : Type*} [PseudoMetricSpace X] :
    @IsBounded X (ofPseudoMetricSpace X) Set.univ ↔ BoundedSpace X :=
  isBounded_ofPseudoMetricSpace_iff.trans Bornology.isBounded_univ

/-- Every unbounded pseudometric space is infinite. -/
theorem infinite_of_not_boundedSpace {X : Type*} [PseudoMetricSpace X]
    (h : ¬ BoundedSpace X) : Infinite X := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact h (Bornology.isBounded_univ.mp Set.finite_univ.isBounded)

/-- Every unbounded pseudometric space is nonempty. -/
theorem nonempty_of_not_boundedSpace {X : Type*} [PseudoMetricSpace X]
    (h : ¬ BoundedSpace X) : Nonempty X := by
  have : Infinite X := infinite_of_not_boundedSpace h
  infer_instance

/-- Any equivalence `e : X ≃ Y` between pseudometric spaces that is an `(L, C)`-quasi-isometric
embedding is a coarse asymorphism with respect to `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {e : X ≃ Y}
    (he : IsQuasiIsometricEmbedding L C e) :
    @IsAsymorphism X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) e := by
  have hL : 0 < L := he.pos; have hC : 0 ≤ C := he.nonneg
  refine isAsymorphism_ofPseudoMetricSpace_equiv_iff.mpr ⟨?_, ?_⟩
  · exact fun R hR ↦
      ⟨L * R + C, by positivity, fun x x' hxx' ↦ (he.dist_le x x').trans (by nlinarith)⟩
  · intro R hR
    refine ⟨L * (R + C), by positivity, fun y y' hyy' ↦ ?_⟩
    have hlo := he.le_dist (e.symm y) (e.symm y')
    rw [e.apply_symm_apply, e.apply_symm_apply] at hlo
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hlo.trans hyy'] :
      L⁻¹ * dist (e.symm y) (e.symm y') ≤ R + C) hL.le
    rwa [mul_inv_cancel_left₀ hL.ne'] at hmul

end UnboundedBridges

section ProximityGraph

variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical bijection `V ≃ Γ.WithGraphDist` wrapping and unwrapping vertices of a simple graph
`Γ`. -/
@[expose] def equivWithGraphDist {V : Type*} (Γ : SimpleGraph V) : V ≃ Γ.WithGraphDist where
  toFun := SimpleGraph.WithGraphDist.ofVert
  invFun := SimpleGraph.WithGraphDist.toVert
  left_inv := SimpleGraph.WithGraphDist.toVert_ofVert
  right_inv := SimpleGraph.WithGraphDist.ofVert_toVert

/-- Definitional unfolding of `equivWithGraphDist`. -/
theorem equivWithGraphDist_def {V : Type*} (Γ : SimpleGraph V) :
    equivWithGraphDist Γ =
      ⟨SimpleGraph.WithGraphDist.ofVert, SimpleGraph.WithGraphDist.toVert,
        SimpleGraph.WithGraphDist.toVert_ofVert, SimpleGraph.WithGraphDist.ofVert_toVert⟩ := rfl

@[simp, grind =] theorem equivWithGraphDist_apply {V : Type*} (Γ : SimpleGraph V) (v : V) :
    equivWithGraphDist Γ v = .ofVert v := rfl

@[simp, grind =] theorem equivWithGraphDist_symm_apply {V : Type*} (Γ : SimpleGraph V)
    (x : Γ.WithGraphDist) : (equivWithGraphDist Γ).symm x = x.toVert := rfl

/-- The metric proximity simple graph on a subset `V : Set X` at distance threshold `R : ℝ`, where
two vertices `u, v : V` are adjacent if and only if `u ≠ v` and `dist (u : X) (v : X) ≤ R`. -/
@[expose] def proximityGraph (V : Set X) (R : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ dist (u : X) (v : X) ≤ R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `proximityGraph`. -/
theorem proximityGraph_def (V : Set X) (R : ℝ) :
    proximityGraph V R =
      { Adj := fun u v ↦ u ≠ v ∧ dist (u : X) (v : X) ≤ R
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem proximityGraph_adj {V : Set X} {R : ℝ} {u v : V} :
    (proximityGraph V R).Adj u v ↔ u ≠ v ∧ dist (u : X) (v : X) ≤ R := Iff.rfl

/-- In a geodesic pseudometric space, open unit balls `B(x, 1)` meet both `B(u, 1)` and `B(v, 1)`
for some `x : X` if and only if `dist u v < 4`, which implies adjacency in `proximityGraph V 5`
whenever `u ≠ v`. -/
theorem exists_ball_inter_nonempty_iff_dist_lt_four [IsGeodesicSpace X] (u v : X) :
    (∃ x : X, (Metric.ball x 1 ∩ Metric.ball u 1).Nonempty ∧
      (Metric.ball x 1 ∩ Metric.ball v 1).Nonempty) ↔ dist u v < 4 := by
  refine ⟨fun ⟨x, ⟨y₁, hy₁x, hy₁u⟩, ⟨y₂, hy₂x, hy₂v⟩⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [Metric.mem_ball] at hy₁x hy₁u hy₂x hy₂v
    rw [dist_comm] at hy₁u hy₂x
    linarith [dist_triangle4 u y₁ x y₂, dist_triangle u y₂ v]
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment u v
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hq1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hq3 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨γ (1 / 2), ⟨γ (1 / 4), ?_, ?_⟩, ⟨γ (3 / 4), ?_, ?_⟩⟩
    · rw [Metric.mem_ball, hγ.dist_eq _ hq1 _ hhalf]; norm_num; linarith
    · rw [Metric.mem_ball, dist_comm, hγ.dist_source_apply hq1]; linarith
    · rw [Metric.mem_ball, hγ.dist_eq _ hq3 _ hhalf]; norm_num; linarith
    · rw [Metric.mem_ball, hγ.dist_apply_target hq3]; linarith

/-- Walk-length lower bound for `proximityGraph`: the ambient metric distance between the
endpoints of any walk `p` in `proximityGraph V R` is at most `R * p.length`. -/
theorem dist_le_mul_walk_length_proximityGraph {V : Set X} {R : ℝ} {u v : V}
    (p : (proximityGraph V R).Walk u v) :
    dist (u : X) (v : X) ≤ R * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      dist (a : X) (c : X) ≤ dist (a : X) (b : X) + dist (b : X) (c : X) := dist_triangle _ _ _
      _ ≤ R + R * (q.length : ℝ) := add_le_add hadj.2 ih
      _ = R * ((q.length : ℝ) + 1) := by ring

/-- Graph-distance lower bound for a connected `proximityGraph V R`: for all `u, v : V`,
`dist (u : X) (v : X) ≤ R * (proximityGraph V R).realDist u v`. -/
theorem dist_le_mul_realDist_proximityGraph {V : Set X} {R : ℝ}
    (hconn : (proximityGraph V R).Connected) (u v : V) :
    dist (u : X) (v : X) ≤ R * (proximityGraph V R).realDist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  calc
    dist (u : X) (v : X) ≤ R * (p.length : ℝ) := dist_le_mul_walk_length_proximityGraph p
    _ = R * (proximityGraph V R).realDist u v := by rw [SimpleGraph.realDist_def, hp]

/-- Any subset `V : Set X` of a nonempty pseudometric space `X` that `r`-covers `X` is nonempty. -/
theorem nonempty_of_forall_exists_dist_le [Nonempty X] {V : Set X} {r : ℝ}
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ r) : V.Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty X›; let ⟨v₀, hv₀, _⟩ := hV x₀; ⟨v₀, hv₀⟩

/-- Any subset `V : Set X` satisfying `∀ x : X, ∃ v ∈ V, dist x v ≤ r` (with `0 ≤ r`) is coarsely
dense in `(X, CoarseSpace.ofPseudoMetricSpace X)`. -/
theorem isCoarselyDense_of_forall_exists_dist_le {V : Set X} {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ r) :
    @CoarseSpace.IsCoarselyDense X (CoarseSpace.ofPseudoMetricSpace X) V :=
  CoarseSpace.isCoarselyDense_ofPseudoMetricSpace_iff.mpr ⟨r, hr, fun x ↦
    let ⟨v, hv, hxv⟩ := hV x; ⟨v, hv, by rwa [dist_comm]⟩⟩

/-- Discrete chain-projection lemma: if every point of `X` lies within distance `r` of `V`,
`2 * r + s ≤ R`, and `x : ℕ → X` is a chain of `N` steps of size at most `s` from `u` to `v`,
then `u` and `v` are joined by a walk of length at most `N` in `proximityGraph V R`. -/
theorem exists_walk_proximityGraph_of_chain {V : Set X} {r s R : ℝ}
    (hV : ∀ z : X, ∃ w ∈ V, dist z w ≤ r) (hR : 2 * r + s ≤ R)
    {u v : V} {N : ℕ} {x : ℕ → X} (hx0 : x 0 = u) (hxN : x N = v)
    (hstep : ∀ i < N, dist (x i) (x (i + 1)) ≤ s) :
    ∃ p : (proximityGraph V R).Walk u v, p.length ≤ N := by
  classical
  by_cases hN0 : N = 0
  · subst hN0
    obtain rfl : u = v := Subtype.ext (hx0.symm.trans hxN)
    exact ⟨.nil, le_rfl⟩
  · obtain ⟨_, -, hr0⟩ := hV (x 0)
    have hr : 0 ≤ r := dist_nonneg.trans hr0
    let w : ℕ → V := fun i ↦
      if i = 0 then u
      else if i = N then v
      else ⟨Classical.choose (hV (x i)), (Classical.choose_spec (hV (x i))).1⟩
    have hw0 : w 0 = u := by simp [w]
    have hwN : w N = v := by simp [w, hN0]
    have hdist_w : ∀ i : ℕ, dist (x i) (w i : X) ≤ r := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simpa only [w, ↓reduceIte, hx0, dist_self] using hr
      · by_cases hiN : i = N
        · subst hiN; simpa only [w, hi0, ↓reduceIte, hxN, dist_self] using hr
        · simp only [w, hi0, hiN, ↓reduceIte]; exact (Classical.choose_spec (hV (x i))).2
    have hind : ∀ k ≤ N, ∃ p : (proximityGraph V R).Walk u (w k), p.length ≤ k := by
      intro k hk
      induction k with
      | zero => rw [hw0]; exact ⟨.nil, le_rfl⟩
      | succ k ih =>
        obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hk)
        by_cases hwk : w k = w (k + 1)
        · rw [← hwk]; exact ⟨p, hp.trans (Nat.le_succ k)⟩
        · have hadj : (proximityGraph V R).Adj (w k) (w (k + 1)) := by
            refine ⟨hwk, ?_⟩
            have h1 : dist (w k : X) (x k) ≤ r := by rw [dist_comm]; exact hdist_w k
            linarith [hstep k (Nat.lt_of_succ_le hk), hdist_w (k + 1),
              dist_triangle4 (w k : X) (x k) (x (k + 1)) (w (k + 1) : X)]
          exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
    obtain ⟨p, hp⟩ := hind N le_rfl
    exact ⟨p.copy rfl hwN, by simpa using hp⟩

/-- Connectedness of `proximityGraph V R` on a nonempty `c`-roughly geodesic pseudometric
space whenever `V` `r`-covers `X` and `2 * r + c + 1 ≤ R`. -/
theorem connected_proximityGraph_of_isRoughlyGeodesicWith {c : ℝ} (hc : IsRoughlyGeodesicWith c X)
    [Nonempty X] {V : Set X} {r R : ℝ} (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ r)
    (hR : 2 * r + c + 1 ≤ R) :
    (proximityGraph V R).Connected where
  preconnected u v := by
    obtain ⟨N, γ, h0, hN, hγ⟩ := hc.2 (u : X) (v : X)
    obtain ⟨p, -⟩ := exists_walk_proximityGraph_of_chain hV (s := c + 1) (by linarith) h0 hN
      fun i hi ↦ by
        have h := (abs_sub_le_iff.mp (hγ (Nat.le_add_right i 1) (Nat.succ_le_of_lt hi))).2
        push_cast at h; linarith
    exact ⟨p⟩
  nonempty := (nonempty_of_forall_exists_dist_le hV).to_subtype

/-- Graph-distance upper bound on `proximityGraph V R` in a `c`-roughly geodesic space:
when `V` `r`-covers `X` and `2 * r + c + 1 ≤ R`, every `u, v : V` satisfies
`(proximityGraph V R).realDist u v ≤ dist (u : X) (v : X) + c`. -/
theorem realDist_proximityGraph_le_of_isRoughlyGeodesicWith {c : ℝ}
    (hc : IsRoughlyGeodesicWith c X) {V : Set X} {r R : ℝ}
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ r) (hR : 2 * r + c + 1 ≤ R) (u v : V) :
    (proximityGraph V R).realDist u v ≤ dist (u : X) (v : X) + c := by
  obtain ⟨N, γ, h0, hN, hγ⟩ := hc.2 (u : X) (v : X)
  obtain ⟨p, hp⟩ := exists_walk_proximityGraph_of_chain hV (s := c + 1) (by linarith) h0 hN
    fun i hi ↦ by
      have h := (abs_sub_le_iff.mp (hγ (Nat.le_add_right i 1) (Nat.succ_le_of_lt hi))).2
      push_cast at h; linarith
  have hN_le : (N : ℝ) ≤ dist (u : X) (v : X) + c := by
    have h := (abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)).1
    rw [Nat.cast_zero, sub_zero, h0, hN] at h; linarith
  have hd : ((proximityGraph V R).dist u v : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (SimpleGraph.dist_le p).trans hp
  exact (SimpleGraph.realDist_def _ u v).trans_le (hd.trans hN_le)

private lemma exists_walk_proximityGraph_five_geodesic [IsGeodesicSpace X] {V : Set X}
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2) (u v : V) :
    ∃ p : (proximityGraph V 5).Walk u v, (p.length : ℝ) ≤ dist (u : X) (v : X) + 1 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (u : X) (v : X)
  let d : ℝ := dist (u : X) (v : X)
  let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ (N : ℝ) :=
    (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    by_cases h0 : ⌈d⌉₊ = 0
    · rw [show N = 1 by simp [N, h0]]; push_cast
      linarith [dist_nonneg (x := (u : X)) (y := (v : X))]
    · rw [show N = ⌈d⌉₊ from max_eq_right (Nat.pos_of_ne_zero h0)]
      exact (Nat.ceil_lt_add_one dist_nonneg).le
  have hx0 : γ (((0 : ℕ) : ℝ) / (N : ℝ)) = (u : X) := by rw [Nat.cast_zero, zero_div, hγ.source]
  have hxN : γ ((N : ℝ) / (N : ℝ)) = (v : X) := by rw [div_self hN_pos.ne', hγ.target]
  obtain ⟨p, hp⟩ := exists_walk_proximityGraph_of_chain hV (s := 1) (R := 5) (by norm_num)
    (u := u) (v := v) (N := N) (x := fun i ↦ γ ((i : ℝ) / (N : ℝ))) hx0 hxN fun i hi ↦ by
      have hi_mem : (i : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)⟩
      have hi1_mem : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hi)⟩
      rw [hγ.dist_eq _ hi_mem _ hi1_mem,
        show (i : ℝ) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by push_cast; ring,
        abs_neg, abs_of_pos (one_div_pos.mpr hN_pos), one_div_mul_eq_div]
      exact (div_le_one hN_pos).mpr hd_le_N
  exact ⟨p, (Nat.cast_le.mpr hp).trans hN_le⟩

/-- In any nonempty geodesic pseudometric space `X`, if `V : Set X` `2`-covers `X`, then
`proximityGraph V 5` is connected. -/
theorem proximityGraph_five_connected [IsGeodesicSpace X] [Nonempty X] {V : Set X}
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2) :
    (proximityGraph V 5).Connected where
  preconnected u v := let ⟨p, _⟩ := exists_walk_proximityGraph_five_geodesic hV u v; ⟨p⟩
  nonempty := (nonempty_of_forall_exists_dist_le hV).to_subtype

/-- In any geodesic pseudometric space `X`, if `V : Set X` `2`-covers `X`, then for all `u, v : V`,
`(proximityGraph V 5).realDist u v ≤ dist (u : X) (v : X) + 1`. -/
theorem realDist_proximityGraph_five_le [IsGeodesicSpace X] {V : Set X}
    (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2) (u v : V) :
    (proximityGraph V 5).realDist u v ≤ dist (u : X) (v : X) + 1 := by
  obtain ⟨p, hp⟩ := exists_walk_proximityGraph_five_geodesic hV u v
  exact (SimpleGraph.realDist_def _ u v).trans_le
    ((Nat.cast_le.mpr (SimpleGraph.dist_le p)).trans hp)

/-- For any `2`-covering subset `V : Set X` of a geodesic pseudometric space `X` with connected
proximity graph `Γ = proximityGraph V 5`, `equivWithGraphDist Γ : V ≃ Γ.WithGraphDist` is a
`(5, 1)`-quasi-isometry. -/
theorem isQuasiIsometry_proximityGraph_five [IsGeodesicSpace X] {V : Set X}
    [hconn : Fact (proximityGraph V 5).Connected] (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2) :
    IsQuasiIsometry 5 1 (equivWithGraphDist (proximityGraph V 5)) := by
  refine ⟨⟨by norm_num, zero_le_one, fun u v ↦ ?_⟩, fun y ↦ ⟨y.toVert, by simp⟩⟩
  simp only [equivWithGraphDist_apply, SimpleGraph.dist_withGraphDist, Subtype.dist_eq]
  have hlo := dist_le_mul_realDist_proximityGraph hconn.out u v
  have hhi := realDist_proximityGraph_five_le hV u v
  have hd : 0 ≤ dist (u : X) (v : X) := dist_nonneg
  exact ⟨by linarith, by linarith⟩

/-- For any `2`-covering subset `V : Set X` of a geodesic pseudometric space `X` with connected
proximity graph `Γ = proximityGraph V 5`, `equivWithGraphDist Γ : V ≃ Γ.WithGraphDist` is a
coarse asymorphism between the metric subspace `V ⊆ X` and `Γ.WithGraphDist`. -/
theorem isAsymorphism_proximityGraph_five [IsGeodesicSpace X] {V : Set X}
    [Fact (proximityGraph V 5).Connected] (hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2) :
    @IsAsymorphism V (proximityGraph V 5).WithGraphDist
      (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoMetricSpace X) _)
      (CoarseSpace.ofPseudoMetricSpace (proximityGraph V 5).WithGraphDist)
      (equivWithGraphDist (proximityGraph V 5)) := by
  have hqi := (isQuasiIsometry_proximityGraph_five hV).isQuasiIsometricEmbedding
  change @IsAsymorphism V (proximityGraph V 5).WithGraphDist
    (CoarseSpace.comap (Subtype.val : V → X) (CoarseSpace.ofPseudoMetricSpace X))
    (CoarseSpace.ofPseudoMetricSpace (proximityGraph V 5).WithGraphDist)
    (equivWithGraphDist (proximityGraph V 5))
  rw [CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq]
  exact isAsymorphism_ofPseudoMetricSpace_of_isQuasiIsometricEmbedding hqi

end ProximityGraph

section GeodesicGraphReduction

/-- Every nonempty geodesic metric space `X` contains a `2`-separated (pairwise disjoint open
unit balls) coarsely dense subset `V ⊆ X` together with a connected simple graph `Γ` on `V` and an
asymorphism `e : V ≃ Γ.WithGraphDist`, so that `X` and `Γ.WithGraphDist` are coarsely equivalent. -/
theorem exists_isCoarselyDense_asymorphism_simpleGraph {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] [Nonempty X] :
    ∃ (V : Set X) (Γ : SimpleGraph V) (_ : Fact Γ.Connected) (e : V ≃ Γ.WithGraphDist),
      Metric.IsSeparatedBy 2 V ∧
      @CoarseSpace.IsCoarselyDense X (CoarseSpace.ofPseudoMetricSpace X) V ∧
      @IsAsymorphism V Γ.WithGraphDist
        (@Subtype.instCoarseSpace X (CoarseSpace.ofPseudoMetricSpace X) _)
        (CoarseSpace.ofPseudoMetricSpace Γ.WithGraphDist) e ∧
      @CoarseSpace.IsCoarselyEquivalent X Γ.WithGraphDist
        (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Γ.WithGraphDist) := by
  obtain ⟨V, -, hsep, hcov, -⟩ :=
    Metric.exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) (s := 2) zero_lt_two
  have hV : ∀ x : X, ∃ v ∈ V, dist x v ≤ 2 := fun x ↦ by
    rcases Set.mem_iUnion₂.mp (hcov (Set.mem_univ x)) with ⟨v, hv, hxv⟩
    exact ⟨v, hv, (Metric.mem_ball.mp hxv).le⟩
  let Γ : SimpleGraph V := proximityGraph V 5
  have hconn : Fact Γ.Connected := ⟨proximityGraph_five_connected hV⟩
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  let _ : CoarseSpace Γ.WithGraphDist := CoarseSpace.ofPseudoMetricSpace Γ.WithGraphDist
  have hdense : CoarseSpace.IsCoarselyDense V :=
    isCoarselyDense_of_forall_exists_dist_le zero_le_two hV
  have hasym : IsAsymorphism (equivWithGraphDist Γ) :=
    isAsymorphism_proximityGraph_five hV
  have hce_sub : CoarseSpace.IsCoarselyEquivalent V X :=
    (CoarseSpace.isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hdense).isCoarselyEquivalent
  exact ⟨V, Γ, hconn, equivWithGraphDist Γ, hsep, hdense, hasym,
    hce_sub.symm.trans hasym.isCoarseEquiv.isCoarselyEquivalent⟩

/-- Every nonempty geodesic metric space `X` is coarsely equivalent to the edge-path metric space
`Γ.WithGraphDist` of a connected simple graph `Γ`. -/
theorem exists_connected_simpleGraph_isCoarselyEquivalent {X : Type*}
    [MetricSpace X] [IsGeodesicSpace X] [Nonempty X] :
    ∃ (V : Set X) (Γ : SimpleGraph V) (_ : Fact Γ.Connected),
      @CoarseSpace.IsCoarselyEquivalent X Γ.WithGraphDist
        (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Γ.WithGraphDist) := by
  obtain ⟨V, Γ, hconn, -, -, -, -, hce⟩ :=
    exists_isCoarselyDense_asymorphism_simpleGraph (X := X)
  exact ⟨V, Γ, hconn, hce⟩

end GeodesicGraphReduction

end Papers.arxiv_2104_10654
