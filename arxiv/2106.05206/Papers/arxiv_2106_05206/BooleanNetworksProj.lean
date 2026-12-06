module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2106_05206.BooleanNetworks
public import Papers.arxiv_2106_05206.DouglasRachford

/-!
# Boolean Generative Networks: Local `P_A`, Orthogonal `P_B`, and Douglas–Rachford Extraction

Formalization of the local discrete projection `P_A`, exact orthogonal projection `P_B`,
feasibility equivalence, output-string cardinality bound, and Douglas–Rachford fixed-point
circuit extraction in Section 4.2 of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex
Problems* (`arXiv:2106.05206v2`, lines 328, 339–354).

## Main declarations

- **Per-`(copy, node)` local projection `P_A`**: `Papers.arxiv_2106_05206.BGNNodeBlockIdx`,
  `Papers.arxiv_2106_05206.BGNNodeBlock`, `Papers.arxiv_2106_05206.bgnNodeBlock`,
  `Papers.arxiv_2106_05206.bgnOfNodeBlocks`,
  `Papers.arxiv_2106_05206.dist_bgnStateSpace_sq_eq_sum_nodeBlock`,
  `Papers.arxiv_2106_05206.bgnLocalSet`, `Papers.arxiv_2106_05206.IsValidBGNLocalBlock`,
  `Papers.arxiv_2106_05206.mem_bgnSetA_iff_forall_local`,
  `Papers.arxiv_2106_05206.bgnProjA`, `Papers.arxiv_2106_05206.bgnProjA_local_eq`,
  `Papers.arxiv_2106_05206.bgnProjA_mem`,
  `Papers.arxiv_2106_05206.isMetricProj_bgnProjA`,
  `Papers.arxiv_2106_05206.exists_isMetricProj_bgnSetA`.
- **Exact orthogonal projection `P_B`**:
  `Papers.arxiv_2106_05206.bgnNodeWeightedAvg`,
  `Papers.arxiv_2106_05206.bgnNodeWeightedAvg_eq_of_theta_eq_one`,
  `Papers.arxiv_2106_05206.bgnProjB`,
  `Papers.arxiv_2106_05206.bgnProjB_wire_eq_avg_of_copyInvariant`,
  `Papers.arxiv_2106_05206.isMetricProj_bgnProjB`,
  `Papers.arxiv_2106_05206.nearestPts_bgnSetB_eq_singleton`.
- **Feasibility & Douglas–Rachford fixed-point theory**:
  `Papers.arxiv_2106_05206.exists_circuit_of_mem_bgnSetA_inter_bgnSetB`,
  `Papers.arxiv_2106_05206.nonempty_bgnSetA_inter_bgnSetB_iff`,
  `Papers.arxiv_2106_05206.ncard_range_data_le_of_nonempty_bgnSetA_inter_bgnSetB`,
  `Papers.arxiv_2106_05206.exists_circuit_of_isFixedPt_genDouglasRachford_bgn`,
  `Papers.arxiv_2106_05206.isFixedPt_genDouglasRachford_bgn_of_mem_inter`,
  `Papers.arxiv_2106_05206.isFixedPt_genDouglasRachford_bgn_iff_mem_inter`,
  `Papers.arxiv_2106_05206.exists_isFixedPt_genDouglasRachford_bgn_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`, lines 328, 339–354):
per-`(copy, node)` local constraint decomposition and nearest-point projection `P_A`
(`bgnNodeBlock`, `mem_bgnSetA_iff_forall_local`, `bgnProjA`, `isMetricProj_bgnProjA`,
`bgnProjA_local_eq`); weighted-average and copy-mean projection `P_B` (`bgnProjB`,
`isMetricProj_bgnProjB`, `nearestPts_bgnSetB_eq_singleton`); feasibility equivalence
(`nonempty_bgnSetA_inter_bgnSetB_iff`, `ncard_range_data_le_of_nonempty_bgnSetA_inter_bgnSetB`);
and Douglas–Rachford fixed-point characterization (`β = 4 / 5`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Metric Set
open scoped RealInnerProductSpace

/-! ### Section 1: Explicit Per-`(copy, node)` Local Projection `bgnProjA` -/

section NodeCopyProjectionA

/-- Coordinate index for the local fiber at node `v : BGNNode A`, consisting of the 2D wire
coordinates `(w₁, w₂)_{k, e}` and edge truth copy `x_{k, e}` for each incoming edge
`e ∈ A.inEdges v`, together with the node truth value `y_{k, v}`. -/
abbrev BGNNodeBlockIdx (A : LayeredBGNArch) (v : BGNNode A) : Type :=
  (A.inEdges v × Fin 2) ⊕ A.inEdges v ⊕ Unit

/-- Local Euclidean fiber `BGNNodeBlock A v` associated with a single copy `k` and node `v`. -/
abbrev BGNNodeBlock (A : LayeredBGNArch) (v : BGNNode A) : Type :=
  EuclideanSpace ℝ (BGNNodeBlockIdx A v)

/-- Restrict a global `D`-copy state `z : BGNStateSpace A D` to the local `(k, v)` fiber
comprising `y_{k, v}` and `(w_{k, e}, x_{k, e})` for all incoming edges `e ∈ A.inEdges v`. -/
@[expose] def bgnNodeBlock {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (v : BGNNode A) : BGNNodeBlock A v :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (e, c) => bgnWire z k e.1 c
    | Sum.inr (Sum.inl e) => bgnEdge z k e.1
    | Sum.inr (Sum.inr ()) => bgnNode z k v

theorem bgnNodeBlock_def {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (v : BGNNode A) :
    bgnNodeBlock z k v = WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl (e, c) => bgnWire z k e.1 c
      | Sum.inr (Sum.inl e) => bgnEdge z k e.1
      | Sum.inr (Sum.inr ()) => bgnNode z k v := rfl

@[simp, grind =] theorem bgnNodeBlock_apply_wire {A : LayeredBGNArch} {D : ℕ}
    (z : BGNStateSpace A D) (k : Fin D) (v : BGNNode A) (e : A.inEdges v) (c : Fin 2) :
    bgnNodeBlock z k v (Sum.inl (e, c)) = bgnWire z k e.1 c := rfl
@[simp, grind =] theorem bgnNodeBlock_apply_edge {A : LayeredBGNArch} {D : ℕ}
    (z : BGNStateSpace A D) (k : Fin D) (v : BGNNode A) (e : A.inEdges v) :
    bgnNodeBlock z k v (Sum.inr (Sum.inl e)) = bgnEdge z k e.1 := rfl
@[simp, grind =] theorem bgnNodeBlock_apply_node {A : LayeredBGNArch} {D : ℕ}
    (z : BGNStateSpace A D) (k : Fin D) (v : BGNNode A) :
    bgnNodeBlock z k v (Sum.inr (Sum.inr ())) = bgnNode z k v := rfl

/-- Assemble a global state in `BGNStateSpace A D` from per-`(k, v)` local fibers
`BGNNodeBlock A v`, routing each edge `e` to its unique target node `e.1.2`. -/
@[expose] def bgnOfNodeBlocks {A : LayeredBGNArch} {D : ℕ}
    (b : ∀ (_k : Fin D) (v : BGNNode A), BGNNodeBlock A v) : BGNStateSpace A D :=
  bgnStateMk
    (fun k e ↦ !₂[b k e.1.2 (Sum.inl (⟨e, A.mem_inEdges_iff.mpr rfl⟩, 0)),
                  b k e.1.2 (Sum.inl (⟨e, A.mem_inEdges_iff.mpr rfl⟩, 1))])
    (fun k e ↦ b k e.1.2 (Sum.inr (Sum.inl ⟨e, A.mem_inEdges_iff.mpr rfl⟩)))
    (fun k v ↦ b k v (Sum.inr (Sum.inr ())))

@[simp, grind =]
theorem bgnNodeBlock_bgnOfNodeBlocks {A : LayeredBGNArch} {D : ℕ}
    (b : ∀ (_k : Fin D) (v : BGNNode A), BGNNodeBlock A v) (k : Fin D) (v : BGNNode A) :
    bgnNodeBlock (bgnOfNodeBlocks b) k v = b k v := by
  ext idx
  rcases idx with ⟨⟨e, he⟩, c⟩ | ⟨⟨e, he⟩⟩ | ⟨⟩
  · have hv : e.1.2 = v := A.mem_inEdges_iff.mp he; subst hv; fin_cases c <;> rfl
  · have hv : e.1.2 = v := A.mem_inEdges_iff.mp he; subst hv; rfl
  · rfl

@[simp, grind =]
theorem bgnOfNodeBlocks_bgnNodeBlock {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) :
    bgnOfNodeBlocks (bgnNodeBlock z) = z := by
  refine bgnStateSpace_ext (fun k e ↦ ?_) (fun k e ↦ rfl) (fun k v ↦ rfl)
  ext c; fin_cases c <;> rfl

private lemma sum_inEdges_eq_sum_edges (A : LayeredBGNArch) (g : A.edges → ℝ) :
    (∑ v : BGNNode A, ∑ e ∈ A.inEdges v, g e) = ∑ e : A.edges, g e := by
  simp_rw [A.inEdges_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

private lemma bgnNodeBlock_sub {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D)
    (k : Fin D) (v : BGNNode A) :
    bgnNodeBlock (z₁ - z₂) k v = bgnNodeBlock z₁ k v - bgnNodeBlock z₂ k v := by
  ext idx
  rcases idx with ⟨e, c⟩ | ⟨e⟩ | ⟨⟩
  · fin_cases c <;> rfl
  · rfl
  · rfl

private lemma norm_bgnNodeBlock_sq {A : LayeredBGNArch} {v : BGNNode A}
    (b : BGNNodeBlock A v) :
    ‖b‖ ^ 2 = (∑ e : A.inEdges v, (b (Sum.inl (e, 0)) ^ 2 + b (Sum.inl (e, 1)) ^ 2 +
      b (Sum.inr (Sum.inl e)) ^ 2)) + b (Sum.inr (Sum.inr ())) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.sum_univ_two, PUnit.default_eq_unit, Finset.sum_add_distrib,
    add_assoc]

/-- Orthogonal partition of squared Euclidean distance across disjoint `(k, v)` local fibers:
`dist z₁ z₂ ^ 2 = ∑ k, ∑ v, dist (bgnNodeBlock z₁ k v) (bgnNodeBlock z₂ k v) ^ 2`. -/
theorem dist_bgnStateSpace_sq_eq_sum_nodeBlock {A : LayeredBGNArch} {D : ℕ}
    (z₁ z₂ : BGNStateSpace A D) :
    dist z₁ z₂ ^ 2 =
      ∑ k : Fin D, ∑ v : BGNNode A, dist (bgnNodeBlock z₁ k v) (bgnNodeBlock z₂ k v) ^ 2 := by
  rw [dist_eq_norm, norm_bgnStateSpace_sq]
  have hwire : (∑ k : Fin D, ∑ e : A.edges, ‖bgnWire (z₁ - z₂) k e‖ ^ 2) =
      ∑ k : Fin D, ∑ v : BGNNode A, ∑ e : A.inEdges v,
        ((bgnWire z₁ k e.1 0 - bgnWire z₂ k e.1 0) ^ 2 +
         (bgnWire z₁ k e.1 1 - bgnWire z₂ k e.1 1) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_inEdges_eq_sum_edges A]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_coe_sort (A.inEdges v)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [bgnWire_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hedge : (∑ k : Fin D, ∑ e : A.edges, (bgnEdge (z₁ - z₂) k e) ^ 2) =
      ∑ k : Fin D, ∑ v : BGNNode A, ∑ e : A.inEdges v,
        (bgnEdge z₁ k e.1 - bgnEdge z₂ k e.1) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_inEdges_eq_sum_edges A]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_coe_sort (A.inEdges v) _).symm
  rw [hwire, hedge]
  simp_rw [dist_eq_norm, ← bgnNodeBlock_sub, norm_bgnNodeBlock_sq]
  rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_add_distrib (s := Finset.univ)]
  rfl

/-- Local discrete constraint set `bgnLocalSet A D P data k v` on the `(k, v)` fiber, enforcing
the discrete wire states and edge truth values on `A.inEdges v` together with the `OR`-gate and
boundary truth conditions on `y_{k, v}`. -/
@[expose] def bgnLocalSet (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (k : Fin D) (v : BGNNode A) : Set (BGNNodeBlock A v) :=
  {b | ∃ (ws : A.inEdges v → WireState) (xb : A.inEdges v → Bool) (yb₀ : Bool),
    (∀ e : A.inEdges v,
      !₂[b (Sum.inl (e, 0)), b (Sum.inl (e, 1))] =
        wireStateVec (P.sigma k e.1) (P.omega k e.1) (ws e)) ∧
    (∀ e : A.inEdges v,
      b (Sum.inr (Sum.inl e)) = if xb e then P.theta k e.1 else 0) ∧
    (∀ _h0 : v.1 = 0,
      b (Sum.inr (Sum.inr ())) = if yb₀ then P.eta k v else 0) ∧
    (v.1 ≠ 0 →
      b (Sum.inr (Sum.inr ())) =
        if (∃ e : A.inEdges v, (ws e).passesTrue (xb e) = true) then P.eta k v else 0) ∧
    (∀ hlast : v.1 = Fin.last A.numLayers,
      b (Sum.inr (Sum.inr ())) =
        if data k (Fin.cast (congrArg A.layerSize hlast) v.2) then P.eta k v else 0)}

/-- Predicate stating that the `(k, v)` fiber of `z` satisfies `bgnLocalSet A D P data k v`. -/
@[expose] def IsValidBGNLocalBlock (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (k : Fin D) (v : BGNNode A) (z : BGNStateSpace A D) : Prop :=
  bgnNodeBlock z k v ∈ bgnLocalSet A D P data k v

/-- Exact Cartesian product decomposition of `bgnSetA`: `z ∈ bgnSetA A D P data` if and only if
every per-`(k, v)` local fiber satisfies `IsValidBGNLocalBlock A D P data k v z`. -/
theorem mem_bgnSetA_iff_forall_local {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} {z : BGNStateSpace A D} :
    z ∈ bgnSetA A D P data ↔ ∀ k v, IsValidBGNLocalBlock A D P data k v z := by
  rw [mem_bgnSetA_iff]
  constructor
  · rintro ⟨ws, xb, yb₀, hw, hx, hy0, hynz, hyout⟩ k v
    refine ⟨fun e ↦ ws k e.1, fun e ↦ xb k e.1,
      if h0 : v.1 = 0 then yb₀ k (Fin.cast (congrArg A.layerSize h0) v.2) else false,
      fun e ↦ ?_, fun e ↦ hx k e.1, fun h0 ↦ ?_, fun hnz ↦ ?_, fun hlast ↦ ?_⟩
    · ext c; fin_cases c <;> exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u _) (hw k e.1)
    · rcases v with ⟨l, m⟩; dsimp only at h0; subst h0; simpa using hy0 k m
    · simpa [Subtype.exists] using hynz k v hnz
    · rcases v with ⟨l, m⟩; dsimp only at hlast; subst hlast; simpa using hyout k m
  · intro hloc
    let ws : Fin D → A.edges → WireState :=
      fun k e ↦ (hloc k e.1.2).choose ⟨e, A.mem_inEdges_iff.mpr rfl⟩
    let xb : Fin D → A.edges → Bool :=
      fun k e ↦ (hloc k e.1.2).choose_spec.choose ⟨e, A.mem_inEdges_iff.mpr rfl⟩
    refine ⟨ws, xb, fun k m ↦ (hloc k ⟨0, m⟩).choose_spec.choose_spec.choose,
      fun k e ↦ ?_,
      fun k e ↦ (hloc k e.1.2).choose_spec.choose_spec.choose_spec.2.1
        ⟨e, A.mem_inEdges_iff.mpr rfl⟩,
      fun k m ↦ (hloc k ⟨0, m⟩).choose_spec.choose_spec.choose_spec.2.2.1 rfl,
      fun k v hnz ↦ ?_,
      fun k j ↦ (hloc k ⟨Fin.last A.numLayers, j⟩).choose_spec.choose_spec.choose_spec.2.2.2.2 rfl⟩
    · have hw := (hloc k e.1.2).choose_spec.choose_spec.choose_spec.1
        ⟨e, A.mem_inEdges_iff.mpr rfl⟩
      ext c; fin_cases c <;> exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u _) hw
    · have hynz := (hloc k v).choose_spec.choose_spec.choose_spec.2.2.2.1 hnz
      have hiff : (∃ e : A.inEdges v,
          ((hloc k v).choose e).passesTrue ((hloc k v).choose_spec.choose e) = true) ↔
          (∃ e ∈ A.inEdges v, (ws k e).passesTrue (xb k e) = true) := by
        constructor
        · rintro ⟨⟨e, he⟩, hp⟩
          have hv : e.1.2 = v := A.mem_inEdges_iff.mp he
          refine ⟨e, he, ?_⟩; dsimp only [ws, xb]; subst hv; exact hp
        · rintro ⟨e, he, hp⟩
          have hv : e.1.2 = v := A.mem_inEdges_iff.mp he
          refine ⟨⟨e, he⟩, ?_⟩; dsimp only [ws, xb] at hp; subst hv; exact hp
      exact hynz.trans (if_congr hiff rfl rfl)

private def bgnLocalBlockOfCfg (A : LayeredBGNArch) {D : ℕ} (P : BGNMetricParams A D)
    (k : Fin D) (v : BGNNode A)
    (cfg : (A.inEdges v → WireState) × (A.inEdges v → Bool) × Bool) :
    BGNNodeBlock A v :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (e, c) => wireStateVec (P.sigma k e.1) (P.omega k e.1) (cfg.1 e) c
    | Sum.inr (Sum.inl e) => if cfg.2.1 e then P.theta k e.1 else 0
    | Sum.inr (Sum.inr ()) =>
      if v.1 = 0 then (if cfg.2.2 then P.eta k v else 0)
      else if (∃ e : A.inEdges v, (cfg.1 e).passesTrue (cfg.2.1 e) = true) then P.eta k v else 0

/-- Every local constraint set `bgnLocalSet A D P data k v` is finite. -/
theorem finite_bgnLocalSet (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (k : Fin D) (v : BGNNode A) : (bgnLocalSet A D P data k v).Finite := by
  refine (Set.finite_range (bgnLocalBlockOfCfg A P k v)).subset fun b hb ↦ ?_
  obtain ⟨ws, xb, yb₀, hw, hx, hy0, hynz, _⟩ := hb
  refine ⟨(ws, xb, yb₀), ?_⟩
  ext idx
  rcases idx with ⟨e, c⟩ | ⟨e⟩ | ⟨⟩
  · have hwc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u c) (hw e)
    fin_cases c <;> exact hwc.symm
  · exact (hx e).symm
  · by_cases hv : v.1 = 0
    · simp [bgnLocalBlockOfCfg, hv, hy0 hv]
    · simp [bgnLocalBlockOfCfg, hv, hynz hv]

/-- Nonemptiness of `bgnSetA A D P data` is equivalent to nonemptiness of every per-`(k, v)` local
constraint set `bgnLocalSet A D P data k v`. -/
theorem nonempty_bgnSetA_iff_forall_local {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} :
    (bgnSetA A D P data).Nonempty ↔ ∀ k v, (bgnLocalSet A D P data k v).Nonempty := by
  constructor
  · rintro ⟨z, hz⟩ k v; exact ⟨bgnNodeBlock z k v, mem_bgnSetA_iff_forall_local.mp hz k v⟩
  · intro hloc
    refine ⟨bgnOfNodeBlocks fun k v ↦ (hloc k v).choose, mem_bgnSetA_iff_forall_local.mpr
      fun k v ↦ ?_⟩
    rw [IsValidBGNLocalBlock, bgnNodeBlock_bgnOfNodeBlocks]
    exact (hloc k v).choose_spec

private def bgnLocalFinset (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (k : Fin D) (v : BGNNode A) : Finset (BGNNodeBlock A v) := by
  classical
  exact (finite_bgnLocalSet A D P data k v).toFinset

private lemma mem_bgnLocalFinset {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    {k : Fin D} {v : BGNNode A} {b : BGNNodeBlock A v} :
    b ∈ bgnLocalFinset A D P data k v ↔ b ∈ bgnLocalSet A D P data k v := by
  classical
  exact (finite_bgnLocalSet A D P data k v).mem_toFinset

/-- Local nearest-point minimizer on the `(k, v)` fiber `BGNNodeBlock A v`. -/
def bgnLocalProj (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (k : Fin D) (v : BGNNode A) (b₀ : BGNNodeBlock A v) : BGNNodeBlock A v := by
  classical
  exact if hne : (bgnLocalSet A D P data k v).Nonempty then
    have hF : (bgnLocalFinset A D P data k v).Nonempty :=
      ⟨hne.some, mem_bgnLocalFinset.mpr hne.some_mem⟩
    (Finset.exists_min_image (bgnLocalFinset A D P data k v) (fun b ↦ dist b₀ b ^ 2) hF).choose
  else b₀

/-- Explicit per-`(copy, node)` local nearest-point projection `bgnProjA` onto `bgnSetA A D P data`,
minimizing Euclidean distance independently on each `(k, v)` node-and-incoming-edge fiber. -/
def bgnProjA (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (z : BGNStateSpace A D) : BGNStateSpace A D :=
  bgnOfNodeBlocks fun k v ↦ bgnLocalProj A D P data k v (bgnNodeBlock z k v)

@[simp, grind =]
theorem bgnNodeBlock_bgnProjA (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    (z : BGNStateSpace A D) (k : Fin D) (v : BGNNode A) :
    bgnNodeBlock (bgnProjA A D P data z) k v =
      bgnLocalProj A D P data k v (bgnNodeBlock z k v) :=
  bgnNodeBlock_bgnOfNodeBlocks _ k v

/-- Exact constraint locality of `bgnProjA`: the `(k, v)` fiber of `bgnProjA A D P data z` depends
only on the `(k, v)` fiber of `z`. -/
theorem bgnProjA_local_eq (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool)
    {z₁ z₂ : BGNStateSpace A D} (k : Fin D) (v : BGNNode A)
    (hloc : bgnNodeBlock z₁ k v = bgnNodeBlock z₂ k v) :
    bgnNodeBlock (bgnProjA A D P data z₁) k v = bgnNodeBlock (bgnProjA A D P data z₂) k v := by
  rw [bgnNodeBlock_bgnProjA, bgnNodeBlock_bgnProjA, hloc]

private lemma bgnLocalProj_spec {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (k : Fin D) (v : BGNNode A) (hloc : (bgnLocalSet A D P data k v).Nonempty)
    (b₀ : BGNNodeBlock A v) :
    bgnLocalProj A D P data k v b₀ ∈ bgnLocalSet A D P data k v ∧
      ∀ b ∈ bgnLocalSet A D P data k v,
        dist b₀ (bgnLocalProj A D P data k v b₀) ^ 2 ≤ dist b₀ b ^ 2 := by
  classical
  dsimp only [bgnLocalProj]
  split_ifs
  have hF : (bgnLocalFinset A D P data k v).Nonempty :=
    ⟨hloc.some, mem_bgnLocalFinset.mpr hloc.some_mem⟩
  have hmin := (Finset.exists_min_image (bgnLocalFinset A D P data k v)
    (fun b ↦ dist b₀ b ^ 2) hF).choose_spec
  exact ⟨mem_bgnLocalFinset.mp hmin.1, fun b hb ↦ hmin.2 b (mem_bgnLocalFinset.mpr hb)⟩

/-- Whenever `bgnSetA A D P data` is nonempty, `bgnProjA A D P data z` belongs to
`bgnSetA A D P data`. -/
theorem bgnProjA_mem {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (hne : (bgnSetA A D P data).Nonempty) (z : BGNStateSpace A D) :
    bgnProjA A D P data z ∈ bgnSetA A D P data := by
  refine mem_bgnSetA_iff_forall_local.mpr fun k v ↦ ?_
  rw [IsValidBGNLocalBlock, bgnNodeBlock_bgnProjA]
  exact (bgnLocalProj_spec k v (nonempty_bgnSetA_iff_forall_local.mp hne k v) _).1

/-- Whenever `bgnSetA A D P data` is nonempty, the explicit per-`(k, v)` local projection
`bgnProjA A D P data` is an exact metric projection selector onto `bgnSetA A D P data`. -/
theorem isMetricProj_bgnProjA {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (hne : (bgnSetA A D P data).Nonempty) :
    VariationalAnalysis.IsMetricProj (bgnSetA A D P data) (bgnProjA A D P data) := by
  rw [VariationalAnalysis.isMetricProj_iff]
  intro z
  rw [VariationalAnalysis.mem_nearestPts_iff]
  refine ⟨bgnProjA_mem hne z, fun z' hz' ↦ (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  rw [dist_bgnStateSpace_sq_eq_sum_nodeBlock, dist_bgnStateSpace_sq_eq_sum_nodeBlock]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  rw [bgnNodeBlock_bgnProjA]
  exact (bgnLocalProj_spec k v (nonempty_bgnSetA_iff_forall_local.mp hne k v) _).2 _
    (mem_bgnSetA_iff_forall_local.mp hz' k v)

/-- Every nonempty `bgnSetA A D P data` admits a single-valued metric projection selector. -/
theorem exists_isMetricProj_bgnSetA {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (hne : (bgnSetA A D P data).Nonempty) :
    ∃ P_A : BGNStateSpace A D → BGNStateSpace A D,
      VariationalAnalysis.IsMetricProj (bgnSetA A D P data) P_A :=
  ⟨bgnProjA A D P data, isMetricProj_bgnProjA hne⟩

end NodeCopyProjectionA

/-! ### Section 2: Exact Orthogonal Projection `bgnProjB` onto `bgnSetB` -/

section OrthogonalProjectionB

/-- Weighted average scalar `u_{k, i}` for the `(x, y)` block of `bgnProjB` at copy `k` and node
`i`: `(η y + ∑_{e ∈ outEdges i} θ x) / (η² + ∑_{e ∈ outEdges i} θ²)`. -/
@[expose] def bgnNodeWeightedAvg (A : LayeredBGNArch) {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (k : Fin D) (i : BGNNode A) : ℝ :=
  (P.eta k i * bgnNode z k i + ∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e) /
    ((P.eta k i) ^ 2 + ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2)

theorem bgnNodeWeightedAvg_def (A : LayeredBGNArch) {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (k : Fin D) (i : BGNNode A) :
    bgnNodeWeightedAvg A P z k i =
      (P.eta k i * bgnNode z k i + ∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e) /
        ((P.eta k i) ^ 2 + ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2) := rfl

/-- When `θ = 1` on all outgoing edges of node `i`, `bgnNodeWeightedAvg` reduces to the
out-degree weighted average `(η y + ∑ x) / (η² + outdeg(i))` matching the dominating-sets
`B`-projection formula. -/
theorem bgnNodeWeightedAvg_eq_of_theta_eq_one {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (z : BGNStateSpace A D) (k : Fin D) (i : BGNNode A)
    (hθ : ∀ e ∈ A.outEdges i, P.theta k e = 1) :
    bgnNodeWeightedAvg A P z k i =
      (P.eta k i * bgnNode z k i + ∑ e ∈ A.outEdges i, bgnEdge z k e) /
        ((P.eta k i) ^ 2 + ((A.outEdges i).card : ℝ)) := by
  rw [bgnNodeWeightedAvg_def]
  have hnum : ∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e =
      ∑ e ∈ A.outEdges i, bgnEdge z k e :=
    Finset.sum_congr rfl fun e he ↦ by rw [hθ e he, one_mul]
  have hden : ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2 = ((A.outEdges i).card : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hθ e he, one_pow]]; simp
  rw [hnum, hden]

/-- Weighted average across copies for the first wire coordinate `w₁` at edge `e`. -/
@[expose] def bgnWireAvgZero (A : LayeredBGNArch) {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (e : A.edges) : ℝ :=
  (∑ k : Fin D, P.sigma k e * bgnWire z k e 0) / (∑ k : Fin D, (P.sigma k e) ^ 2)

/-- Weighted average across copies for the second wire coordinate `w₂` at edge `e`. -/
@[expose] def bgnWireAvgOne (A : LayeredBGNArch) {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (e : A.edges) : ℝ :=
  (∑ k : Fin D, P.omega k e * bgnWire z k e 1) / (∑ k : Fin D, (P.omega k e) ^ 2)

/-- Exact orthogonal projection operator `bgnProjB A D P` onto `bgnSetB A D P`. -/
@[expose] def bgnProjB (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) : BGNStateSpace A D :=
  bgnStateMk
    (fun k e ↦ !₂[P.sigma k e * bgnWireAvgZero A P z e, P.omega k e * bgnWireAvgOne A P z e])
    (fun k e ↦ P.theta k e * bgnNodeWeightedAvg A P z k e.1.1)
    (fun k i ↦ P.eta k i * bgnNodeWeightedAvg A P z k i)

@[simp, grind =] theorem bgnWire_bgnProjB {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (k : Fin D) (e : A.edges) :
    bgnWire (bgnProjB A D P z) k e =
      !₂[P.sigma k e * bgnWireAvgZero A P z e, P.omega k e * bgnWireAvgOne A P z e] :=
  bgnWire_mk _ _ _ k e
@[simp, grind =] theorem bgnEdge_bgnProjB {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (k : Fin D) (e : A.edges) :
    bgnEdge (bgnProjB A D P z) k e = P.theta k e * bgnNodeWeightedAvg A P z k e.1.1 := rfl
@[simp, grind =] theorem bgnNode_bgnProjB {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D)
    (z : BGNStateSpace A D) (k : Fin D) (i : BGNNode A) :
    bgnNode (bgnProjB A D P z) k i = P.eta k i * bgnNodeWeightedAvg A P z k i := rfl

private lemma euclideanSpace_sum_apply {ι n : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ n) (i : n) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_outEdges_eq_sum_edges (A : LayeredBGNArch) (g : A.edges → ℝ) :
    (∑ i : BGNNode A, ∑ e ∈ A.outEdges i, g e) = ∑ e : A.edges, g e := by
  simp_rw [A.outEdges_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- When `P` has positive copy-invariant wire parameters `σ, ω` and `0 < D`, the wire block of
`bgnProjB A D P` reduces verbatim to the arithmetic average `(1 / D) • ∑ k', bgnWire z k' e`
across all `D` copies of the network. -/
theorem bgnProjB_wire_eq_avg_of_copyInvariant {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    (hinv : ∀ k₁ k₂ : Fin D, ∀ e : A.edges,
      P.sigma k₁ e = P.sigma k₂ e ∧ P.omega k₁ e = P.omega k₂ e)
    (z : BGNStateSpace A D) (k : Fin D) (e : A.edges) :
    bgnWire (bgnProjB A D P z) k e = (1 / (D : ℝ)) • ∑ k' : Fin D, bgnWire z k' e := by
  obtain ⟨hω, hσ, _, _⟩ := hP
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hnum0 : ∑ k' : Fin D, P.sigma k' e * bgnWire z k' e 0 =
      P.sigma k e * ∑ k' : Fin D, bgnWire z k' e 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by rw [(hinv k' k e).1]
  have hden0 : ∑ k' : Fin D, (P.sigma k' e) ^ 2 = (D : ℝ) * (P.sigma k e) ^ 2 := by
    rw [Finset.sum_congr rfl fun k' _ ↦ by rw [(hinv k' k e).1]]; simp
  have hnum1 : ∑ k' : Fin D, P.omega k' e * bgnWire z k' e 1 =
      P.omega k e * ∑ k' : Fin D, bgnWire z k' e 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by rw [(hinv k' k e).2]
  have hden1 : ∑ k' : Fin D, (P.omega k' e) ^ 2 = (D : ℝ) * (P.omega k e) ^ 2 := by
    rw [Finset.sum_congr rfl fun k' _ ↦ by rw [(hinv k' k e).2]]; simp
  ext i
  fin_cases i
  · rw [bgnWire_bgnProjB, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
    dsimp [bgnWireAvgZero]; rw [hnum0, hden0]; field_simp [hDne, (hσ k e).ne']
  · rw [bgnWire_bgnProjB, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
    dsimp [bgnWireAvgOne]; rw [hnum1, hden1]; field_simp [hDne, (hω k e).ne']

/-- For positive metric weights `P`, `bgnProjB A D P z` always belongs to `bgnSetB A D P`. -/
theorem bgnProjB_mem {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    (hP : P.IsPositive) (z : BGNStateSpace A D) :
    bgnProjB A D P z ∈ bgnSetB A D P := by
  obtain ⟨hω, hσ, hθ, hη⟩ := hP
  rw [mem_bgnSetB_iff]
  refine ⟨fun k e ↦ ?_, fun k₁ k₂ e ↦ ⟨?_, ?_⟩⟩
  · simp only [bgnEdge_bgnProjB, bgnNode_bgnProjB]
    rw [mul_div_cancel_left₀ _ (hθ k e).ne', mul_div_cancel_left₀ _ (hη k e.1.1).ne']
  · rw [bgnWire_bgnProjB, bgnWire_bgnProjB]; dsimp
    rw [mul_div_cancel_left₀ _ (hσ k₁ e).ne', mul_div_cancel_left₀ _ (hσ k₂ e).ne']
  · rw [bgnWire_bgnProjB, bgnWire_bgnProjB]; dsimp
    rw [mul_div_cancel_left₀ _ (hω k₁ e).ne', mul_div_cancel_left₀ _ (hω k₂ e).ne']

private lemma weighted_sum_orth {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c : ℝ)
    (hden : ∑ i ∈ s, (a i) ^ 2 ≠ 0) :
    ∑ i ∈ s, (b i - a i * ((∑ j ∈ s, a j * b j) / (∑ j ∈ s, (a j) ^ 2))) * (a i * c) = 0 := by
  set u := (∑ j ∈ s, a j * b j) / (∑ j ∈ s, (a j) ^ 2)
  have h1 : ∑ i ∈ s, (b i - a i * u) * (a i * c) =
      c * ((∑ i ∈ s, a i * b i) - u * ∑ i ∈ s, (a i) ^ 2) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, div_mul_cancel₀ _ hden, sub_self, mul_zero]

/-- Orthogonal residual theorem: for `P.IsPositive` and `0 < D`, `z - bgnProjB A D P z` is
orthogonal to every vector `q ∈ bgnSetB A D P`. -/
theorem inner_sub_bgnProjB_eq_zero {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    (hP : P.IsPositive) (hD : 0 < D) (z : BGNStateSpace A D) {q : BGNStateSpace A D}
    (hq : q ∈ bgnSetB A D P) :
    ⟪z - bgnProjB A D P z, q⟫ = 0 := by
  obtain ⟨hω, hσ, hθ, hη⟩ := hP
  rw [mem_bgnSetB_iff] at hq
  let k₀ : Fin D := ⟨0, hD⟩
  rw [inner_bgnStateSpace]
  have hw_zero : ∑ k : Fin D, ∑ e : A.edges, ⟪bgnWire (z - bgnProjB A D P z) k e, bgnWire q k e⟫ =
      0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hdenσ : ∑ k : Fin D, (P.sigma k e) ^ 2 ≠ 0 :=
      (Finset.sum_pos' (fun k _ ↦ sq_nonneg (P.sigma k e))
        ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (hσ k₀ e)⟩).ne'
    have hdenω : ∑ k : Fin D, (P.omega k e) ^ 2 ≠ 0 :=
      (Finset.sum_pos' (fun k _ ↦ sq_nonneg (P.omega k e))
        ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (hω k₀ e)⟩).ne'
    let c₀ : ℝ := bgnWire q k₀ e 0 / P.sigma k₀ e
    let c₁ : ℝ := bgnWire q k₀ e 1 / P.omega k₀ e
    have hq0 : ∀ k, bgnWire q k e 0 = P.sigma k e * c₀ := fun k ↦ by
      dsimp only [c₀]; rw [← (hq.2 k k₀ e).1, mul_div_cancel₀ _ (hσ k e).ne']
    have hq1 : ∀ k, bgnWire q k e 1 = P.omega k e * c₁ := fun k ↦ by
      dsimp only [c₁]; rw [← (hq.2 k k₀ e).2, mul_div_cancel₀ _ (hω k e).ne']
    have hsplit : ∑ k : Fin D, ⟪bgnWire (z - bgnProjB A D P z) k e, bgnWire q k e⟫ =
        (∑ k : Fin D, (bgnWire z k e 0 - P.sigma k e * bgnWireAvgZero A P z e) *
          (P.sigma k e * c₀)) +
        (∑ k : Fin D, (bgnWire z k e 1 - P.omega k e * bgnWireAvgOne A P z e) *
          (P.omega k e * c₁)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply, Fin.sum_univ_two, hq0 k, hq1 k]
      simp only [bgnWire_sub, bgnWire_bgnProjB, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      dsimp; ring
    rw [hsplit, bgnWireAvgZero, weighted_sum_orth _ _ _ c₀ hdenσ, bgnWireAvgOne,
      weighted_sum_orth _ _ _ c₁ hdenω, add_zero]
  have hxy_zero : (∑ k : Fin D, ∑ e : A.edges, bgnEdge (z - bgnProjB A D P z) k e * bgnEdge q k e) +
      (∑ k : Fin D, ∑ v : BGNNode A, bgnNode (z - bgnProjB A D P z) k v * bgnNode q k v) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← sum_outEdges_eq_sum_edges A (fun e ↦ bgnEdge (z - bgnProjB A D P z) k e * bgnEdge q k e),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let c : ℝ := bgnNode q k i / P.eta k i
    have hqi : bgnNode q k i = P.eta k i * c := mul_div_cancel₀ _ (hη k i).ne' |>.symm
    have hqe : ∀ e ∈ A.outEdges i, bgnEdge q k e = P.theta k e * c := fun e he ↦ by
      dsimp only [c]; rw [← A.mem_outEdges_iff.mp he, ← hq.1 k e, mul_div_cancel₀ _ (hθ k e).ne']
    have hden : 0 < (P.eta k i) ^ 2 + ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (hη k i)) (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)
    have hsum_e : ∑ e ∈ A.outEdges i, bgnEdge (z - bgnProjB A D P z) k e * bgnEdge q k e =
        c * ((∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e) -
          bgnNodeWeightedAvg A P z k i * ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      change (bgnEdge z k e - bgnEdge (bgnProjB A D P z) k e) * bgnEdge q k e = _
      rw [bgnEdge_bgnProjB, A.mem_outEdges_iff.mp he, hqe e he]; ring
    rw [hsum_e]; change _ + (bgnNode z k i - bgnNode (bgnProjB A D P z) k i) * bgnNode q k i = 0
    rw [bgnNode_bgnProjB, hqi]
    have hcomb : c * ((∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e) -
          bgnNodeWeightedAvg A P z k i * ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2) +
        (bgnNode z k i - P.eta k i * bgnNodeWeightedAvg A P z k i) * (P.eta k i * c) =
        c * ((P.eta k i * bgnNode z k i + ∑ e ∈ A.outEdges i, P.theta k e * bgnEdge z k e) -
          bgnNodeWeightedAvg A P z k i *
            ((P.eta k i) ^ 2 + ∑ e ∈ A.outEdges i, (P.theta k e) ^ 2)) := by ring
    rw [hcomb, bgnNodeWeightedAvg_def, div_mul_cancel₀ _ hden.ne', sub_self, mul_zero]
  linarith

/-- For `P.IsPositive` and `0 < D`, `bgnProjB A D P` is an exact metric projection selector onto
`bgnSetB A D P`. -/
theorem isMetricProj_bgnProjB {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    (hP : P.IsPositive) (hD : 0 < D) :
    VariationalAnalysis.IsMetricProj (bgnSetB A D P) (bgnProjB A D P) := by
  rw [VariationalAnalysis.isMetricProj_iff]
  intro z
  rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex (convex_bgnSetB A D P)]
  exact ⟨bgnProjB_mem hP z, fun q hq ↦
    (inner_sub_bgnProjB_eq_zero hP hD z (sub_mem_bgnSetB hq (bgnProjB_mem hP z))).le⟩

/-- For `P.IsPositive` and `0 < D`, `bgnProjB A D P z` is the unique nearest point in
`bgnSetB A D P` to every `z : BGNStateSpace A D`. -/
theorem nearestPts_bgnSetB_eq_singleton {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    (hP : P.IsPositive) (hD : 0 < D) (z : BGNStateSpace A D) :
    VariationalAnalysis.nearestPts (bgnSetB A D P) z = {bgnProjB A D P z} := by
  have hp : bgnProjB A D P z ∈ VariationalAnalysis.nearestPts (bgnSetB A D P) z :=
    isMetricProj_bgnProjB hP hD z
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ VariationalAnalysis.subsingleton_nearestPts_of_convex (convex_bgnSetB A D P) z
    hy hp, fun hy ↦ hy ▸ hp⟩

end OrthogonalProjectionB

/-! ### Section 3: Exact Feasibility Equivalence and Douglas–Rachford Fixed-Point Theory -/

section FeasibilityAndDouglasRachford

private lemma eq_of_wireStateVec_div_eq {σ₁ ω₁ σ₂ ω₂ : ℝ} (hσ₁ : 0 < σ₁) (hω₁ : 0 < ω₁)
    (hσ₂ : 0 < σ₂) (hω₂ : 0 < ω₂) {w₁ w₂ : WireState}
    (h0 : wireStateVec σ₁ ω₁ w₁ 0 / σ₁ = wireStateVec σ₂ ω₂ w₂ 0 / σ₂)
    (h1 : wireStateVec σ₁ ω₁ w₁ 1 / ω₁ = wireStateVec σ₂ ω₂ w₂ 1 / ω₂) : w₁ = w₂ := by
  have hunit : wireStateVec 1 1 w₁ = wireStateVec 1 1 w₂ := by
    rw [← wireStateVec_div_eq_unit hσ₁.ne' hω₁.ne' w₁,
      ← wireStateVec_div_eq_unit hσ₂.ne' hω₂.ne' w₂, h0, h1]
  exact wireStateVec_injective zero_lt_one zero_lt_one hunit

private lemma bool_eq_of_ite_div_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {p q : Bool}
    (h : (if p then a else 0) / a = (if q then b else 0) / b) : p = q := by
  cases p <;> cases q <;> simp [ha, hb] at h ⊢

/-- Forward feasibility extraction: given positive weights `P`, `0 < D`, and any feasible point
`z ∈ bgnSetA A D P data ∩ bgnSetB A D P`, there exists a wire assignment `wires : A.edges →
WireState` such that every data string `data k` is generated by `evalBGNOutput A wires` for some
latent input assignment. -/
theorem exists_circuit_of_mem_bgnSetA_inter_bgnSetB {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} {z : BGNStateSpace A D}
    (hz : z ∈ bgnSetA A D P data ∩ bgnSetB A D P) :
    ∃ wires : A.edges → WireState, ∀ k : Fin D,
      ∃ latent : Fin (A.layerSize 0) → Bool, evalBGNOutput A wires latent = data k := by
  obtain ⟨hω, hσ, hθ, hη⟩ := hP
  obtain ⟨ws, xb, yb₀, hw, hx, hy0, hynz, hyout⟩ := mem_bgnSetA_iff.mp hz.1
  obtain ⟨hBxy, hBw⟩ := mem_bgnSetB_iff.mp hz.2
  let k₀ : Fin D := ⟨0, hD⟩
  let wires : A.edges → WireState := ws k₀
  have hws_eq : ∀ k e, ws k e = wires e := fun k e ↦ by
    obtain ⟨h0, h1⟩ := hBw k k₀ e
    rw [hw k e, hw k₀ e] at h0 h1
    exact eq_of_wireStateVec_div_eq (hσ k e) (hω k e) (hσ k₀ e) (hω k₀ e) h0 h1
  have hnode : ∀ k : Fin D, ∀ v : BGNNode A,
      bgnNode z k v = if evalBGNCircuit A wires (yb₀ k) v then P.eta k v else 0 := by
    intro k v
    induction hlay : v.1.val using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases hv : v.1 = 0
      · rcases v with ⟨l, m⟩; dsimp only at hv; subst hv; rw [evalBGNCircuit_zero]; exact hy0 k m
      · rw [hynz k v hv, evalBGNCircuit_of_ne_zero A wires (yb₀ k) hv]
        have hxb_eq : ∀ e ∈ A.inEdges v, xb k e = evalBGNCircuit A wires (yb₀ k) e.1.1 := by
          intro e he
          have hff : e.1.1.1 < v.1 := (A.mem_inEdges_iff.mp he) ▸ A.isFeedForward e.1 e.2
          have hsrc := ih e.1.1.1.val (hlay ▸ hff) e.1.1 rfl
          have hxy := hBxy k e
          rw [hx k e, hsrc] at hxy
          exact bool_eq_of_ite_div_eq (hθ k e).ne' (hη k e.1.1).ne' hxy
        have hiff : (∃ e ∈ A.inEdges v, (ws k e).passesTrue (xb k e) = true) ↔
            (∃ e ∈ A.inEdges v,
              (wires e).passesTrue (evalBGNCircuit A wires (yb₀ k) e.1.1) = true) :=
          exists_congr fun e ↦ and_congr_right fun he ↦ by rw [hws_eq k e, hxb_eq e he]
        simp only [decide_eq_true_eq]
        exact if_congr hiff rfl rfl
  refine ⟨wires, fun k ↦ ⟨yb₀ k, ?_⟩⟩
  ext j
  exact bool_eq_of_ite_div_eq (hη k _).ne' (hη k _).ne'
    (congrArg (· / P.eta k _) ((hnode k ⟨Fin.last A.numLayers, j⟩).symm.trans (hyout k j)))

/-- Exact feasibility equivalence: for positive metric weights `P` and `0 < D`, the intersection
`bgnSetA A D P data ∩ bgnSetB A D P` is nonempty if and only if there exists a `{NOT, OR}` wire
assignment `wires` on `A` that generates every target data string `data k` from some latent
Boolean input. -/
theorem nonempty_bgnSetA_inter_bgnSetB_iff {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool) :
    (bgnSetA A D P data ∩ bgnSetB A D P).Nonempty ↔
      ∃ wires : A.edges → WireState, ∀ k : Fin D,
        ∃ latent : Fin (A.layerSize 0) → Bool, evalBGNOutput A wires latent = data k := by
  constructor
  · rintro ⟨z, hz⟩; exact exists_circuit_of_mem_bgnSetA_inter_bgnSetB hP hD hz
  · rintro ⟨wires, hgen⟩
    classical
    let lat : Fin D → Fin (A.layerSize 0) → Bool := fun k ↦ (hgen k).choose
    have hlat : ∀ k, evalBGNOutput A wires (lat k) = data k := fun k ↦ (hgen k).choose_spec
    let z : BGNStateSpace A D := bgnStateMk
      (fun k e ↦ wireStateVec (P.sigma k e) (P.omega k e) (wires e))
      (fun k e ↦ if evalBGNCircuit A wires (lat k) e.1.1 then P.theta k e else 0)
      (fun k v ↦ if evalBGNCircuit A wires (lat k) v then P.eta k v else 0)
    obtain ⟨hω, hσ, hθ, hη⟩ := hP
    refine ⟨z, mem_bgnSetA_iff.mpr ?_, mem_bgnSetB_iff.mpr ?_⟩
    · refine ⟨fun _ e ↦ wires e, fun k e ↦ evalBGNCircuit A wires (lat k) e.1.1, lat,
        fun k e ↦ bgnWire_mk _ _ _ k e, fun _ _ ↦ rfl, fun k m ↦ by simp [z],
        fun k v hv ↦ by simp only [z, bgnNode_mk, evalBGNCircuit_of_ne_zero A wires (lat k) hv,
          decide_eq_true_eq],
        fun k j ↦ by simp only [z, bgnNode_mk, ← evalBGNOutput_apply, hlat k]⟩
    · refine ⟨fun k e ↦ ?_, fun k₁ k₂ e ↦ ⟨?_, ?_⟩⟩
      · simp only [z, bgnEdge_mk, bgnNode_mk]
        cases evalBGNCircuit A wires (lat k) e.1.1 <;> simp [(hθ k e).ne', (hη k e.1.1).ne']
      · simp only [z, bgnWire_mk]
        cases wires e
        · simp
        · simp only [wireStateVec_apply_zero]; field_simp [(hσ k₁ e).ne', (hσ k₂ e).ne']
        · simp only [wireStateVec_apply_zero]; field_simp [(hσ k₁ e).ne', (hσ k₂ e).ne']
      · simp only [z, bgnWire_mk]
        cases wires e <;> simp [wireStateVec_apply_one, (hω k₁ e).ne', (hω k₂ e).ne']

/-- Whenever `bgnSetA A D P data ∩ bgnSetB A D P` is nonempty (for `P.IsPositive` and `0 < D`),
the number of distinct target data strings is at most `2 ^ A.layerSize 0`. -/
theorem ncard_range_data_le_of_nonempty_bgnSetA_inter_bgnSetB {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (hne : (bgnSetA A D P data ∩ bgnSetB A D P).Nonempty) :
    (Set.range data).ncard ≤ 2 ^ A.layerSize 0 := by
  obtain ⟨wires, hgen⟩ := (nonempty_bgnSetA_inter_bgnSetB_iff hP hD data).mp hne
  have hsub : Set.range data ⊆ Set.range (evalBGNOutput A wires) := by
    rintro s ⟨k, rfl⟩
    exact hgen k
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_range_evalBGNOutput_le A wires)

/-- Douglas–Rachford fixed-point circuit extraction at relaxation parameter `β = 4 / 5` (`0.8`):
for any metric projection selector `P_A` onto `bgnSetA A D P data` and any fixed point `z` of
`genDouglasRachford (4 / 5) P_A (bgnProjB A D P)`, `P_A z` lies in
`bgnSetA A D P data ∩ bgnSetB A D P` and yields a `{NOT, OR}` circuit generating all `D` target
data strings. -/
theorem exists_circuit_of_isFixedPt_genDouglasRachford_bgn {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    {P_A : BGNStateSpace A D → BGNStateSpace A D}
    (hPA : VariationalAnalysis.IsMetricProj (bgnSetA A D P data) P_A)
    {z : BGNStateSpace A D}
    (hfix : Function.IsFixedPt (genDouglasRachford (4 / 5 : ℝ) P_A (bgnProjB A D P)) z) :
    P_A z ∈ bgnSetA A D P data ∩ bgnSetB A D P ∧
      ∃ wires : A.edges → WireState, ∀ k : Fin D,
        ∃ latent : Fin (A.layerSize 0) → Bool, evalBGNOutput A wires latent = data k := by
  have hmem : P_A z ∈ bgnSetA A D P data ∩ bgnSetB A D P :=
    mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj (by norm_num) hPA
      (isMetricProj_bgnProjB hP hD) hfix
  exact ⟨hmem, exists_circuit_of_mem_bgnSetA_inter_bgnSetB hP hD hmem⟩

/-- Converse Douglas–Rachford fixed-point theorem: every feasible point
`z ∈ bgnSetA A D P data ∩ bgnSetB A D P` is a fixed point of
`genDouglasRachford β (bgnProjA A D P data) (bgnProjB A D P)` for every `β : ℝ`. -/
theorem isFixedPt_genDouglasRachford_bgn_of_mem_inter {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D) (β : ℝ)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} {z : BGNStateSpace A D}
    (hz : z ∈ bgnSetA A D P data ∩ bgnSetB A D P) :
    Function.IsFixedPt (genDouglasRachford β (bgnProjA A D P data) (bgnProjB A D P)) z :=
  genDouglasRachford_eq_self_of_mem_inter β (isMetricProj_bgnProjA ⟨z, hz.1⟩)
    (isMetricProj_bgnProjB hP hD) hz

/-- Fixed-point characterization on `bgnSetA`: for `z ∈ bgnSetA A D P data` and `β ≠ 0`, `z` is
a fixed point of `genDouglasRachford β (bgnProjA A D P data) (bgnProjB A D P)` if and only if
`z ∈ bgnSetA A D P data ∩ bgnSetB A D P`. -/
theorem isFixedPt_genDouglasRachford_bgn_iff_mem_inter {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D) {β : ℝ} (hβ : β ≠ 0)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} {z : BGNStateSpace A D}
    (hzA : z ∈ bgnSetA A D P data) :
    Function.IsFixedPt (genDouglasRachford β (bgnProjA A D P data) (bgnProjB A D P)) z ↔
      z ∈ bgnSetA A D P data ∩ bgnSetB A D P := by
  have hPA := isMetricProj_bgnProjA ⟨z, hzA⟩
  have hPB := isMetricProj_bgnProjB hP hD
  refine ⟨fun hfix ↦ ?_, fun hz ↦ genDouglasRachford_eq_self_of_mem_inter β hPA hPB hz⟩
  have hmem := mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj hβ hPA hPB hfix
  rwa [hPA.apply_eq_self_of_mem hzA] at hmem

/-- Global fixed-point existence equivalence at `β = 4 / 5` when `bgnSetA A D P data` is
nonempty: `genDouglasRachford (4 / 5) (bgnProjA A D P data) (bgnProjB A D P)` admits a fixed
point if and only if `bgnSetA A D P data ∩ bgnSetB A D P` is nonempty. -/
theorem exists_isFixedPt_genDouglasRachford_bgn_iff {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D)
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool}
    (hne : (bgnSetA A D P data).Nonempty) :
    (∃ z : BGNStateSpace A D,
      Function.IsFixedPt (genDouglasRachford (4 / 5 : ℝ) (bgnProjA A D P data)
        (bgnProjB A D P)) z) ↔
      (bgnSetA A D P data ∩ bgnSetB A D P).Nonempty := by
  constructor
  · rintro ⟨z, hfix⟩
    exact ⟨bgnProjA A D P data z,
      mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj (by norm_num)
        (isMetricProj_bgnProjA hne) (isMetricProj_bgnProjB hP hD) hfix⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, isFixedPt_genDouglasRachford_bgn_of_mem_inter hP hD (4 / 5 : ℝ) hz⟩

end FeasibilityAndDouglasRachford

end Papers.arxiv_2106_05206

end
