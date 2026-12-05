module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marbarisha M. Kharkongor and
   Joseph Varghese Kureethara, "Maximum Number of Non-Intersecting Diagonals in Square Arrays",
   arXiv:2102.00547, https://arxiv.org/abs/2102.00547 (International Journal of Mathematical
   Archive, Vol. 11, no. 2, pp. 13-21, 2020). Original paper copyright (c) 2020-2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Independent Subpath Packing on Path Graphs

Formalization of subpaths of fixed length, vertex-disjointness via graph distance at least one,
independent subpath collections, contiguous interval subpaths on `SimpleGraph.pathGraph k`, and the
exact maximum independent subpath packing formula `maxIndependentSubpaths l k = k / (l + 1)`
(strictly generalizing the `2 ≤ k` hypothesis in the source paper to all `k l : ℕ`).

## Main declarations

* `Papers.arxiv_2102_00547.SubpathOfLength`,
  `Papers.arxiv_2102_00547.subpathOfLength_def`,
  `Papers.arxiv_2102_00547.SubpathOfLength.verts_nonempty`,
  `Papers.arxiv_2102_00547.SubpathOfLength.verts_finite`,
  `Papers.arxiv_2102_00547.SubpathOfLength.ncard_verts`: subpaths of length `l` as subgraphs
  induced by simple path walks of length `l` (having `l + 1` vertices).
* `Papers.arxiv_2102_00547.SubgraphDistAtLeastOne`,
  `Papers.arxiv_2102_00547.subgraphDistAtLeastOne_def`,
  `Papers.arxiv_2102_00547.subgraphDistAtLeastOne_iff_disjoint`,
  `Papers.arxiv_2102_00547.subgraphDistAtLeastOne_iff_dist_of_preconnected`: distance-at-least-one
  separation between subgraphs via `SimpleGraph.edist` (and `SimpleGraph.dist` on preconnected
  graphs), equivalent to vertex-disjointness.
* `Papers.arxiv_2102_00547.IsIndependentSubpathSet`,
  `Papers.arxiv_2102_00547.isIndependentSubpathSet_def`,
  `Papers.arxiv_2102_00547.isIndependentSubpathSet_empty`,
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet.mono`,
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet.card_mul_le`,
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet.card_le`: finite collections of pairwise
  separated length-`l` subpaths in `pathGraph k` and the packing upper bound
  `ℱ.card * (l + 1) ≤ k`.
* `Papers.arxiv_2102_00547.maxIndependentSubpaths`,
  `Papers.arxiv_2102_00547.maxIndependentSubpaths_def`,
  `Papers.arxiv_2102_00547.nonempty_independentSubpath_cards`,
  `Papers.arxiv_2102_00547.bddAbove_independentSubpath_cards`,
  `Papers.arxiv_2102_00547.card_le_maxIndependentSubpaths`,
  `Papers.arxiv_2102_00547.exists_isIndependentSubpathSet_card_eq`,
  `Papers.arxiv_2102_00547.maxIndependentSubpaths_le_iff`: maximum size $m_l(P_k)$ of an
  independent subpath set and its extremal API.
* `Papers.arxiv_2102_00547.pathIntervalWalk`,
  `Papers.arxiv_2102_00547.length_pathIntervalWalk`,
  `Papers.arxiv_2102_00547.mem_support_pathIntervalWalk_iff`,
  `Papers.arxiv_2102_00547.isPath_pathIntervalWalk`,
  `Papers.arxiv_2102_00547.pathIntervalSubgraph`,
  `Papers.arxiv_2102_00547.pathIntervalSubgraph_def`,
  `Papers.arxiv_2102_00547.subpathOfLength_pathIntervalSubgraph`,
  `Papers.arxiv_2102_00547.mem_verts_pathIntervalSubgraph_iff`,
  `Papers.arxiv_2102_00547.subgraphDistAtLeastOne_pathIntervalSubgraph`,
  `Papers.arxiv_2102_00547.pathIntervalSubgraph_ne`,
  `Papers.arxiv_2102_00547.pathIntervalSubgraph_eq_iff`: contiguous interval walks and subgraphs
  on `pathGraph k`.
* `Papers.arxiv_2102_00547.maxIndependentSubpaths_eq`,
  `Papers.arxiv_2102_00547.maxIndependentSubpaths_eq_of_two_le`: exact formula
  `maxIndependentSubpaths l k = k / (l + 1)` for all `k l : ℕ` (and specialized to `2 ≤ k`).
* `Papers.arxiv_2102_00547.maxIndependentSubpaths_one_four`,
  `Papers.arxiv_2102_00547.not_subgraphDistAtLeastOne_pathIntervalSubgraph_zero_one`,
  `Papers.arxiv_2102_00547.subgraphDistAtLeastOne_pathIntervalSubgraph_zero_two`: concrete
  positive and negative sanity checks on `pathGraph 4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00547`):
* Section 1, Definition 3 and $m_l(P_k)$ notation (lines 433-439):
  `Papers.arxiv_2102_00547.SubpathOfLength`,
  `Papers.arxiv_2102_00547.SubgraphDistAtLeastOne`,
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet`, and
  `Papers.arxiv_2102_00547.maxIndependentSubpaths`.
* Section 2, `` (lines 677-759):
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet.card_mul_le`,
  `Papers.arxiv_2102_00547.IsIndependentSubpathSet.card_le`,
  `Papers.arxiv_2102_00547.maxIndependentSubpaths_eq_of_two_le` (`2 ≤ k`), and
  `Papers.arxiv_2102_00547.maxIndependentSubpaths_eq` (generalizing `2 ≤ k` to all `k l : ℕ`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00547

open SimpleGraph

/-! ### Subpaths of Fixed Length -/

section SubpathOfLength

/-- A subgraph `H` of `G` is a subpath of length `l` if it is the subgraph induced by some simple
path walk of length `l` in `G` (hence containing `l + 1` vertices). -/
@[expose]
def SubpathOfLength {V : Type*} (G : SimpleGraph V) (l : ℕ) (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = l ∧ H = p.toSubgraph

/-- Definitional characterization of `Papers.arxiv_2102_00547.SubpathOfLength`. -/
theorem subpathOfLength_def {V : Type*} (G : SimpleGraph V) (l : ℕ) (H : G.Subgraph) :
    SubpathOfLength G l H ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = l ∧ H = p.toSubgraph :=
  Iff.rfl

/-- Every subpath of length `l` has a nonempty vertex set. -/
theorem SubpathOfLength.verts_nonempty {V : Type*} {G : SimpleGraph V} {l : ℕ} {H : G.Subgraph}
    (hH : SubpathOfLength G l H) : H.verts.Nonempty := by
  obtain ⟨u, _, p, _, _, rfl⟩ := hH
  exact ⟨u, p.start_mem_verts_toSubgraph⟩

/-- Every subpath of length `l` has a finite vertex set. -/
theorem SubpathOfLength.verts_finite {V : Type*} {G : SimpleGraph V} {l : ℕ} {H : G.Subgraph}
    (hH : SubpathOfLength G l H) : H.verts.Finite := by
  obtain ⟨_, _, p, _, _, rfl⟩ := hH
  rw [Walk.verts_toSubgraph]
  exact List.finite_toSet p.support

/-- Every subpath of length `l` has exactly `l + 1` vertices. -/
theorem SubpathOfLength.ncard_verts {V : Type*} {G : SimpleGraph V} {l : ℕ} {H : G.Subgraph}
    (hH : SubpathOfLength G l H) : H.verts.ncard = l + 1 := by
  classical
  obtain ⟨_, _, p, hp, hlen, rfl⟩ := hH
  have hverts : p.toSubgraph.verts = (p.support.toFinset : Set V) := by
    ext w
    simp
  rw [hverts, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support, hlen]

end SubpathOfLength

/-! ### Subgraph Separation at Distance at Least One -/

section SubgraphDistAtLeastOne

/-- Two subgraphs `H₁` and `H₂` of `G` are at distance at least one in `G` if every vertex of `H₁`
lies at extended graph distance at least `1` from every vertex of `H₂`. -/
@[expose]
def SubgraphDistAtLeastOne {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) : Prop :=
  ∀ u ∈ H₁.verts, ∀ v ∈ H₂.verts, (1 : ℕ∞) ≤ G.edist u v

/-- Definitional characterization of `Papers.arxiv_2102_00547.SubgraphDistAtLeastOne`. -/
theorem subgraphDistAtLeastOne_def {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    SubgraphDistAtLeastOne G H₁ H₂ ↔
      ∀ u ∈ H₁.verts, ∀ v ∈ H₂.verts, (1 : ℕ∞) ≤ G.edist u v :=
  Iff.rfl

/-- Subgraphs `H₁` and `H₂` are at distance at least one in `G` if and only if their vertex sets
are disjoint. -/
theorem subgraphDistAtLeastOne_iff_disjoint {V : Type*} (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    SubgraphDistAtLeastOne G H₁ H₂ ↔ Disjoint H₁.verts H₂.verts := by
  rw [subgraphDistAtLeastOne_def, Set.disjoint_iff_forall_ne]
  refine ⟨fun h u hu v hv heq ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · have hle := h u hu v hv
    rw [heq, edist_self] at hle
    exact absurd hle (by decide)
  · exact Order.one_le_iff_pos.mpr (G.edist_pos_of_ne (h hu hv))

/-- On a preconnected graph `G`, `SubgraphDistAtLeastOne` is equivalently expressed in terms of
the natural-number graph distance `G.dist`. -/
theorem subgraphDistAtLeastOne_iff_dist_of_preconnected {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) (H₁ H₂ : G.Subgraph) :
    SubgraphDistAtLeastOne G H₁ H₂ ↔ ∀ u ∈ H₁.verts, ∀ v ∈ H₂.verts, 1 ≤ G.dist u v := by
  rw [subgraphDistAtLeastOne_def]
  refine forall₄_congr fun u _ v _ ↦ ?_
  rw [← (hG u v).coe_dist_eq_edist, Nat.one_le_cast]

end SubgraphDistAtLeastOne

/-! ### Independent Subpath Sets and Maximum Packing Number -/

section IndependentSubpathSet

/-- A finite collection `ℱ` of subgraphs of `pathGraph k` is an independent subpath set of length
`l` if every member is a subpath of length `l` and distinct members are at distance at least `1`. -/
@[expose]
def IsIndependentSubpathSet (k l : ℕ) (ℱ : Finset ((pathGraph k).Subgraph)) : Prop :=
  (∀ H ∈ ℱ, SubpathOfLength (pathGraph k) l H) ∧
    (ℱ : Set ((pathGraph k).Subgraph)).Pairwise (SubgraphDistAtLeastOne (pathGraph k))

/-- Definitional characterization of `Papers.arxiv_2102_00547.IsIndependentSubpathSet`. -/
theorem isIndependentSubpathSet_def (k l : ℕ) (ℱ : Finset ((pathGraph k).Subgraph)) :
    IsIndependentSubpathSet k l ℱ ↔
      (∀ H ∈ ℱ, SubpathOfLength (pathGraph k) l H) ∧
        (ℱ : Set ((pathGraph k).Subgraph)).Pairwise (SubgraphDistAtLeastOne (pathGraph k)) :=
  Iff.rfl

/-- The empty collection is an independent subpath set for all `k` and `l`. -/
@[simp]
theorem isIndependentSubpathSet_empty (k l : ℕ) : IsIndependentSubpathSet k l ∅ :=
  ⟨fun _ hH ↦ absurd hH (Finset.notMem_empty _), by simp⟩

/-- Any subset of an independent subpath set is again an independent subpath set. -/
theorem IsIndependentSubpathSet.mono {k l : ℕ} {ℱ₁ ℱ₂ : Finset ((pathGraph k).Subgraph)}
    (hsub : ℱ₁ ⊆ ℱ₂) (hℱ₂ : IsIndependentSubpathSet k l ℱ₂) :
    IsIndependentSubpathSet k l ℱ₁ :=
  ⟨fun H hH ↦ hℱ₂.1 H (hsub hH), hℱ₂.2.mono (Finset.coe_subset.mpr hsub)⟩

/-- Every independent set `ℱ` of length-`l` subpaths in `pathGraph k` satisfies
`ℱ.card * (l + 1) ≤ k`. -/
theorem IsIndependentSubpathSet.card_mul_le {k l : ℕ} {ℱ : Finset ((pathGraph k).Subgraph)}
    (hℱ : IsIndependentSubpathSet k l ℱ) : ℱ.card * (l + 1) ≤ k := by
  classical
  have hdisj : (ℱ : Set ((pathGraph k).Subgraph)).PairwiseDisjoint
      fun H ↦ H.verts.toFinset := by
    intro H₁ hH₁ H₂ hH₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Set.mem_toFinset] at hv₁ hv₂
    have hd : Disjoint H₁.verts H₂.verts :=
      (subgraphDistAtLeastOne_iff_disjoint (pathGraph k) H₁ H₂).mp (hℱ.2 hH₁ hH₂ hne)
    exact Set.disjoint_left.mp hd hv₁ hv₂
  have hsum : (ℱ.biUnion fun H ↦ H.verts.toFinset).card = ℱ.card * (l + 1) := by
    rw [Finset.card_biUnion hdisj]
    have hcard : ∀ H ∈ ℱ, H.verts.toFinset.card = l + 1 := by
      intro H hH
      rw [← Set.ncard_eq_toFinset_card']
      exact (hℱ.1 H hH).ncard_verts
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  calc
    ℱ.card * (l + 1) = (ℱ.biUnion fun H ↦ H.verts.toFinset).card := hsum.symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Finset.card_fin k

/-- Every independent set `ℱ` of length-`l` subpaths in `pathGraph k` has cardinality at most
`k / (l + 1)`. -/
theorem IsIndependentSubpathSet.card_le {k l : ℕ} {ℱ : Finset ((pathGraph k).Subgraph)}
    (hℱ : IsIndependentSubpathSet k l ℱ) : ℱ.card ≤ k / (l + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos l)).mpr hℱ.card_mul_le

/-- The maximum number `m_l(P_k)` of subpaths of length `l` in `pathGraph k` pairwise at
distance at least one. -/
@[expose]
noncomputable def maxIndependentSubpaths (l k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℱ : Finset ((pathGraph k).Subgraph),
    IsIndependentSubpathSet k l ℱ ∧ ℱ.card = m}

/-- Definitional characterization of `Papers.arxiv_2102_00547.maxIndependentSubpaths`. -/
theorem maxIndependentSubpaths_def (l k : ℕ) :
    maxIndependentSubpaths l k =
      sSup {m : ℕ | ∃ ℱ : Finset ((pathGraph k).Subgraph),
        IsIndependentSubpathSet k l ℱ ∧ ℱ.card = m} :=
  rfl

/-- The set of cardinalities of independent length-`l` subpath sets in `pathGraph k` is always
nonempty (witnessed by `∅` of cardinality `0`). -/
theorem nonempty_independentSubpath_cards (k l : ℕ) :
    {m : ℕ | ∃ ℱ : Finset ((pathGraph k).Subgraph),
      IsIndependentSubpathSet k l ℱ ∧ ℱ.card = m}.Nonempty :=
  ⟨0, ∅, isIndependentSubpathSet_empty k l, Finset.card_empty⟩

/-- The set of cardinalities of independent length-`l` subpath sets in `pathGraph k` is bounded
above (by `k / (l + 1)`). -/
theorem bddAbove_independentSubpath_cards (k l : ℕ) :
    BddAbove {m : ℕ | ∃ ℱ : Finset ((pathGraph k).Subgraph),
      IsIndependentSubpathSet k l ℱ ∧ ℱ.card = m} :=
  ⟨k / (l + 1), by
    rintro m ⟨ℱ, hℱ, rfl⟩
    exact hℱ.card_le⟩

/-- The cardinality of any independent subpath set `ℱ` is at most `maxIndependentSubpaths l k`. -/
theorem card_le_maxIndependentSubpaths {k l : ℕ} {ℱ : Finset ((pathGraph k).Subgraph)}
    (hℱ : IsIndependentSubpathSet k l ℱ) : ℱ.card ≤ maxIndependentSubpaths l k :=
  le_csSup (bddAbove_independentSubpath_cards k l) ⟨ℱ, hℱ, rfl⟩

/-- There exists an independent length-`l` subpath set in `pathGraph k` attaining
`maxIndependentSubpaths l k`. -/
theorem exists_isIndependentSubpathSet_card_eq (k l : ℕ) :
    ∃ ℱ : Finset ((pathGraph k).Subgraph),
      IsIndependentSubpathSet k l ℱ ∧ ℱ.card = maxIndependentSubpaths l k :=
  Nat.sSup_mem (nonempty_independentSubpath_cards k l) (bddAbove_independentSubpath_cards k l)

/-- `maxIndependentSubpaths l k ≤ m` if and only if every independent length-`l` subpath set in
`pathGraph k` has cardinality at most `m`. -/
theorem maxIndependentSubpaths_le_iff {k l m : ℕ} :
    maxIndependentSubpaths l k ≤ m ↔
      ∀ ℱ : Finset ((pathGraph k).Subgraph), IsIndependentSubpathSet k l ℱ → ℱ.card ≤ m := by
  refine ⟨fun hle ℱ hℱ ↦ (card_le_maxIndependentSubpaths hℱ).trans hle, fun hbound ↦ ?_⟩
  rw [maxIndependentSubpaths_def]
  exact csSup_le (nonempty_independentSubpath_cards k l) (by
    rintro n ⟨ℱ, hℱ, rfl⟩
    exact hbound ℱ hℱ)

end IndependentSubpathSet

/-! ### Contiguous Interval Walks and Subgraphs in `pathGraph k` -/

section PathInterval

/-- The canonical contiguous walk in `pathGraph k` starting at `⟨a, _⟩` and taking `l` forward
steps to `⟨a + l, h⟩`. -/
@[expose]
def pathIntervalWalk {k : ℕ} (a l : ℕ) (h : a + l < k) :
    (pathGraph k).Walk ⟨a, by omega⟩ ⟨a + l, h⟩ :=
  match l with
  | 0 => .nil
  | l' + 1 =>
    (pathIntervalWalk a l' (by omega)).concat (pathGraph_adj.mpr (.inl rfl))

/-- The length of `Papers.arxiv_2102_00547.pathIntervalWalk a l h` equals `l`. -/
@[simp]
theorem length_pathIntervalWalk {k : ℕ} (a l : ℕ) (h : a + l < k) :
    (pathIntervalWalk a l h).length = l := by
  induction l with
  | zero => rfl
  | succ l' ih =>
    change ((pathIntervalWalk a l' (by omega)).concat _).length = l' + 1
    rw [Walk.length_concat, ih (by omega)]

/-- A vertex `w : Fin k` lies in the support of `Papers.arxiv_2102_00547.pathIntervalWalk a l h`
if and only if `a ≤ w.1` and `w.1 ≤ a + l`. -/
@[simp, grind =]
theorem mem_support_pathIntervalWalk_iff {k : ℕ} (a l : ℕ) (h : a + l < k) {w : Fin k} :
    w ∈ (pathIntervalWalk a l h).support ↔ a ≤ w.1 ∧ w.1 ≤ a + l := by
  induction l with
  | zero =>
    change w ∈ (Walk.nil : (pathGraph k).Walk ⟨a, by omega⟩ ⟨a, by omega⟩).support ↔ _
    simp only [Walk.support_nil, List.mem_singleton, Fin.ext_iff]
    dsimp
    omega
  | succ l' ih =>
    have hp : pathIntervalWalk a (l' + 1) h =
        (pathIntervalWalk a l' (by omega)).concat (pathGraph_adj.mpr (.inl rfl)) := rfl
    rw [hp, Walk.support_concat, List.mem_append, List.mem_singleton, ih (by omega), Fin.ext_iff]
    dsimp
    omega

/-- Every `Papers.arxiv_2102_00547.pathIntervalWalk a l h` is a simple path (its support has no
repeated vertices). -/
theorem isPath_pathIntervalWalk {k : ℕ} (a l : ℕ) (h : a + l < k) :
    (pathIntervalWalk a l h).IsPath := by
  induction l with
  | zero => exact .nil
  | succ l' ih =>
    change ((pathIntervalWalk a l' (by omega)).concat _).IsPath
    refine (ih (by omega)).concat ?_ (pathGraph_adj.mpr (.inl rfl))
    rw [mem_support_pathIntervalWalk_iff]
    dsimp
    omega

/-- The subgraph of `pathGraph k` induced by `Papers.arxiv_2102_00547.pathIntervalWalk a l h`,
covering the contiguous vertex interval `[a, a + l]`. -/
@[expose]
def pathIntervalSubgraph {k : ℕ} (a l : ℕ) (h : a + l < k) : (pathGraph k).Subgraph :=
  (pathIntervalWalk a l h).toSubgraph

/-- Definitional characterization of `Papers.arxiv_2102_00547.pathIntervalSubgraph`. -/
theorem pathIntervalSubgraph_def {k : ℕ} (a l : ℕ) (h : a + l < k) :
    pathIntervalSubgraph a l h = (pathIntervalWalk a l h).toSubgraph :=
  rfl

/-- Every `Papers.arxiv_2102_00547.pathIntervalSubgraph a l h` is a subpath of length `l` in
`pathGraph k`. -/
theorem subpathOfLength_pathIntervalSubgraph {k : ℕ} (a l : ℕ) (h : a + l < k) :
    SubpathOfLength (pathGraph k) l (pathIntervalSubgraph a l h) :=
  ⟨⟨a, by omega⟩, ⟨a + l, h⟩, pathIntervalWalk a l h, isPath_pathIntervalWalk a l h,
    length_pathIntervalWalk a l h, pathIntervalSubgraph_def a l h⟩

/-- A vertex `w : Fin k` belongs to `Papers.arxiv_2102_00547.pathIntervalSubgraph a l h` if and
only if `a ≤ w.1` and `w.1 ≤ a + l`. -/
@[simp, grind =]
theorem mem_verts_pathIntervalSubgraph_iff {k : ℕ} (a l : ℕ) (h : a + l < k) {w : Fin k} :
    w ∈ (pathIntervalSubgraph a l h).verts ↔ a ≤ w.1 ∧ w.1 ≤ a + l := by
  rw [pathIntervalSubgraph_def, Walk.mem_verts_toSubgraph, mem_support_pathIntervalWalk_iff]

/-- Two interval subgraphs of length `l` in `pathGraph k` whose index intervals `[a₁, a₁ + l]`
and `[a₂, a₂ + l]` are disjoint (`a₁ + l < a₂` or `a₂ + l < a₁`) are at distance at least one. -/
theorem subgraphDistAtLeastOne_pathIntervalSubgraph {k a₁ a₂ l : ℕ} {h₁ : a₁ + l < k}
    {h₂ : a₂ + l < k} (hsep : a₁ + l < a₂ ∨ a₂ + l < a₁) :
    SubgraphDistAtLeastOne (pathGraph k) (pathIntervalSubgraph a₁ l h₁)
      (pathIntervalSubgraph a₂ l h₂) := by
  rw [subgraphDistAtLeastOne_iff_disjoint, Set.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_verts_pathIntervalSubgraph_iff] at hw₁ hw₂
  omega

/-- Two interval subgraphs of length `l` in `pathGraph k` are equal if and only if they have the
same starting index. -/
theorem pathIntervalSubgraph_eq_iff {k a₁ a₂ l : ℕ} {h₁ : a₁ + l < k} {h₂ : a₂ + l < k} :
    pathIntervalSubgraph a₁ l h₁ = pathIntervalSubgraph a₂ l h₂ ↔ a₁ = a₂ := by
  refine ⟨fun heq ↦ ?_, fun ha ↦ by subst ha; rfl⟩
  have ha₁ : (⟨a₁, by omega⟩ : Fin k) ∈ (pathIntervalSubgraph a₁ l h₁).verts := by
    rw [mem_verts_pathIntervalSubgraph_iff]
    exact ⟨le_rfl, Nat.le_add_right a₁ l⟩
  have ha₂ : (⟨a₂, by omega⟩ : Fin k) ∈ (pathIntervalSubgraph a₂ l h₂).verts := by
    rw [mem_verts_pathIntervalSubgraph_iff]
    exact ⟨le_rfl, Nat.le_add_right a₂ l⟩
  rw [heq, mem_verts_pathIntervalSubgraph_iff] at ha₁
  rw [← heq, mem_verts_pathIntervalSubgraph_iff] at ha₂
  dsimp at ha₁ ha₂
  omega

/-- Two interval subgraphs of length `l` in `pathGraph k` with disjoint index intervals
(`a₁ + l < a₂` or `a₂ + l < a₁`) are distinct. -/
theorem pathIntervalSubgraph_ne {k a₁ a₂ l : ℕ} {h₁ : a₁ + l < k} {h₂ : a₂ + l < k}
    (hsep : a₁ + l < a₂ ∨ a₂ + l < a₁) :
    pathIntervalSubgraph a₁ l h₁ ≠ pathIntervalSubgraph a₂ l h₂ := by
  rw [ne_eq, pathIntervalSubgraph_eq_iff]
  omega

end PathInterval

/-! ### Exact Maximum Independent Subpath Formula and Witnesses -/

section ExactFormula

/-- For all `k l : ℕ`, the maximum number of pairwise distance-at-least-one subpaths of length `l`
in `pathGraph k` equals `k / (l + 1)`. -/
theorem maxIndependentSubpaths_eq (k l : ℕ) : maxIndependentSubpaths l k = k / (l + 1) := by
  classical
  refine le_antisymm ?_ ?_
  · exact maxIndependentSubpaths_le_iff.mpr fun _ hℱ ↦ hℱ.card_le
  · let q := k / (l + 1)
    let f : Fin q → (pathGraph k).Subgraph := fun i ↦
      pathIntervalSubgraph (i.1 * (l + 1)) l (by
        have hi : i.1 + 1 ≤ q := i.isLt
        have hmul : (i.1 + 1) * (l + 1) ≤ q * (l + 1) := Nat.mul_le_mul_right (l + 1) hi
        have hdiv : q * (l + 1) ≤ k := Nat.div_mul_le_self k (l + 1)
        rw [Nat.add_one_mul] at hmul
        omega)
    let ℱ : Finset ((pathGraph k).Subgraph) := Finset.univ.image f
    have hf_inj : Function.Injective f := by
      intro i j hij
      have heq : i.1 * (l + 1) = j.1 * (l + 1) := pathIntervalSubgraph_eq_iff.mp hij
      exact Fin.ext (Nat.mul_right_cancel (Nat.succ_pos l) heq)
    have hℱ : IsIndependentSubpathSet k l ℱ := by
      refine ⟨?_, ?_⟩
      · intro H hH
        rw [Finset.mem_image] at hH
        obtain ⟨i, _, rfl⟩ := hH
        exact subpathOfLength_pathIntervalSubgraph _ _ _
      · intro H₁ hH₁ H₂ hH₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hH₁ hH₂
        obtain ⟨i, _, rfl⟩ := hH₁
        obtain ⟨j, _, rfl⟩ := hH₂
        have hij : i ≠ j := fun h ↦ hne (congrArg f h)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · have hsep : i.1 * (l + 1) + l < j.1 * (l + 1) := by
            have hmul : (i.1 + 1) * (l + 1) ≤ j.1 * (l + 1) := Nat.mul_le_mul_right (l + 1) hlt
            rw [Nat.add_one_mul] at hmul
            omega
          exact subgraphDistAtLeastOne_pathIntervalSubgraph (.inl hsep)
        · have hsep : j.1 * (l + 1) + l < i.1 * (l + 1) := by
            have hmul : (j.1 + 1) * (l + 1) ≤ i.1 * (l + 1) := Nat.mul_le_mul_right (l + 1) hlt
            rw [Nat.add_one_mul] at hmul
            omega
          exact subgraphDistAtLeastOne_pathIntervalSubgraph (.inr hsep)
    have hcard : ℱ.card = q := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    exact hcard.symm.le.trans (card_le_maxIndependentSubpaths hℱ)

/-- For `2 ≤ k` and any `l : ℕ`, the maximum number of pairwise distance-at-least-one subpaths of
length `l` in `pathGraph k` equals `k / (l + 1)`. -/
theorem maxIndependentSubpaths_eq_of_two_le (k l : ℕ) (hk : 2 ≤ k) :
    maxIndependentSubpaths l k = k / (l + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact maxIndependentSubpaths_eq (2 + m) l

/-- Concrete positive evaluation: at most `2` pairwise separated length-`1` subpaths fit in
`pathGraph 4`. -/
theorem maxIndependentSubpaths_one_four : maxIndependentSubpaths 1 4 = 2 := by
  rw [maxIndependentSubpaths_eq]

/-- Concrete negative separation check: overlapping interval subgraphs `[0, 1]` and `[1, 2]` in
`pathGraph 4` are not at distance at least one. -/
theorem not_subgraphDistAtLeastOne_pathIntervalSubgraph_zero_one :
    ¬ SubgraphDistAtLeastOne (pathGraph 4)
      (pathIntervalSubgraph 0 1 (by omega)) (pathIntervalSubgraph 1 1 (by omega)) := by
  intro hdist
  have hv₁ : (⟨1, by omega⟩ : Fin 4) ∈ (pathIntervalSubgraph 0 1 (by omega)).verts := by
    rw [mem_verts_pathIntervalSubgraph_iff]
    decide
  have hv₂ : (⟨1, by omega⟩ : Fin 4) ∈ (pathIntervalSubgraph 1 1 (by omega)).verts := by
    rw [mem_verts_pathIntervalSubgraph_iff]
    decide
  have hle := hdist ⟨1, by omega⟩ hv₁ ⟨1, by omega⟩ hv₂
  rw [edist_self] at hle
  exact absurd hle (by decide)

/-- Concrete positive separation check: disjoint interval subgraphs `[0, 1]` and `[2, 3]` in
`pathGraph 4` are at distance at least one. -/
theorem subgraphDistAtLeastOne_pathIntervalSubgraph_zero_two :
    SubgraphDistAtLeastOne (pathGraph 4)
      (pathIntervalSubgraph 0 1 (by omega)) (pathIntervalSubgraph 2 1 (by omega)) :=
  subgraphDistAtLeastOne_pathIntervalSubgraph (Or.inl (by omega))

end ExactFormula

end Papers.arxiv_2102_00547
