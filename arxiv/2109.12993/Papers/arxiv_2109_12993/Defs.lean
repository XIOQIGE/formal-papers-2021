module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Preliminaries: Multigraphs, `(D, F)` Realizations, Stub-Stars, and IP Gates

Formalization of Section 2 (Preliminaries) and the multichromatic degree construction from
Section 3 of Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and Varun Srikanth,
*Constructing bounded degree graphs with prescribed degree and neighbor degree sequences*
(`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Multigraph multiplicity construction & neighbor degrees**: `multigraphOfSymmMatrix`,
  `degree_eq_two_mul_edgeMultiplicity_add_sum`, `multigraphStubLabels`, `multigraphNeighborDegSum`,
  `simpleDeg`, `simpleStubLabels`, `simpleNeighborDegSum`, `isCaterpillar_iff_spine_path`,
  `isCaterpillar_iff_two_le_simpleDeg_path`.
- **`(D, F)` realizations**: `IsMultigraphDFRealization`, `IsMultigraphDFRealizable`,
  `IsLooplessDFRealizable`, `IsSimpleDFRealization`, `IsSimpleDFRealizable`,
  `IsConnectedSimpleDFRealizable`, `IsForestDFRealizable`, `IsTreeDFRealizable`,
  `IsCaterpillarDFRealizable`, `isSimpleDFRealizable_iff_graphSimple`.
- **Partitions, labeled stub-stars, ensembles, chromatic & multichromatic degrees**:
  `partitionHeight`, `partitionSize`, `partitionCount`, `StubStar`, `stubStarEquivSigmaPartition`,
  `BoundedPartition`, `ensembleCount`, `IsMultigraphEnsembleRealization`,
  `IsMultigraphEnsembleRealizable`, `IsLooplessEnsembleRealizable`, `IsSimpleEnsembleRealization`,
  `IsSimpleEnsembleRealizable`, `IsConnectedSimpleEnsembleRealizable`,
  `IsForestEnsembleRealizable`, `IsTreeEnsembleRealizable`, `IsCaterpillarEnsembleRealizable`,
  `chromaticDeg`, `monoDegSeq`, `bipartiteDegLeft`, `bipartiteDegRight`, `monoSimpleSubgraph`,
  `colorSet`, `orderedColorPairs`, `multiChromaticDeg`, `multiChromaticDegSeq`,
  `colorInducedSubgraph`.
- **Integer programming feasibility & min/max gates**: `LinearInequality`, `IPFeasibilityProblem`,
  `AffineExpr`, `IsMinGateSolution`, `IsMaxGateSolution`, `minGateConstraints`,
  `maxGateConstraints`, `isMinGateSolution_characterization`, `isMaxGateSolution_characterization`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`):
- Section 2, Definition 1 (`main.tex:168-172`): `multigraphOfSymmMatrix`,
  `loopless_multigraphOfSymmMatrix_iff`, `simple_multigraphOfSymmMatrix_iff`,
  `isCaterpillar_iff_spine_path`, `isCaterpillar_iff_two_le_simpleDeg_path`.
- Section 2, Definition 3 (`main.tex:182-184`): `IsMultigraphDFRealization`,
  `IsMultigraphDFRealizable`, `IsLooplessDFRealizable`, `IsSimpleDFRealization`,
  `IsSimpleDFRealizable`, `IsConnectedSimpleDFRealizable`, `IsForestDFRealizable`,
  `IsTreeDFRealizable`, `IsCaterpillarDFRealizable`, `isSimpleDFRealizable_iff_graphSimple`.
- Section 2, Definition 4 (`main.tex:189-191`): `StubStar`, `ensembleCount`,
  `IsMultigraphEnsembleRealization`, `IsMultigraphEnsembleRealizable`,
  `IsLooplessEnsembleRealizable`, `IsSimpleEnsembleRealization`, `IsSimpleEnsembleRealizable`,
  `IsConnectedSimpleEnsembleRealizable`, `IsForestEnsembleRealizable`, `IsTreeEnsembleRealizable`,
  `IsCaterpillarEnsembleRealizable`.
- Section 2, Definition 5 (`main.tex:193-203`): `chromaticDeg`, `monoDegSeq`, `bipartiteDegLeft`,
  `bipartiteDegRight`, `monoSimpleSubgraph`, `simpleDeg_monoSimpleSubgraph_of_realization`.
- Section 2, Definition 6 (`main.tex:206-216`): `partitionHeight`, `partitionSize`,
  `partitionCount`, `stubStarEquivSigmaPartition`, `BoundedPartition`.
- Section 2, Definition 7 (`main.tex:221-224`): `LinearInequality`, `IPFeasibilityProblem`.
- Section 2, Lemma 8 (`\label{lem:express-min-max}`, `main.tex:228-261`): `IsMinGateSolution`,
  `IsMaxGateSolution`, `isMinGateSolution_characterization`, `isMaxGateSolution_characterization`,
  `minGateConstraints`, `maxGateConstraints`.
- Section 3, Multichromatic degree (`main.tex:405-407`): `colorSet`, `orderedColorPairs`,
  `multiChromaticDeg`, `multiChromaticDegSeq`, `colorInducedSubgraph`,
  `simpleDeg_colorInducedSubgraph_of_realization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2 Matrix

universe u v

/-! ### 1. Multigraph Multiplicity Matrix, Half-Edge Stub Labels, and Caterpillars -/

section MultigraphAndStubs

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- Canonical multigraph on `Set.univ : Set V` constructed from a symmetric multiplicity matrix
`A : Matrix V V ℕ`, placing `A u v` parallel edges (loops when `u = v`) on `s(u, v)`. -/
def multigraphOfSymmMatrix {V : Type u} (A : Matrix V V ℕ) (hA : A.IsSymm) :
    Graph V (Sym2 V × ULift.{u} ℕ) where
  vertexSet := Set.univ
  IsLink e u v := e.1 = s(u, v) ∧ e.2.down < A u v
  isLink_symm _ _ := ⟨fun u v ⟨he, hk⟩ ↦ ⟨he.trans Sym2.eq_swap, hA.apply u v ▸ hk⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.1.symm.trans h₂.1)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

@[simp, grind =] theorem vertexSet_multigraphOfSymmMatrix {V : Type u} (A : Matrix V V ℕ)
    (hA : A.IsSymm) : V(multigraphOfSymmMatrix A hA) = Set.univ := (rfl)

@[simp, grind =] theorem isLink_multigraphOfSymmMatrix_iff {V : Type u} (A : Matrix V V ℕ)
    (hA : A.IsSymm) (e : Sym2 V × ULift.{u} ℕ) (u v : V) :
    (multigraphOfSymmMatrix A hA).IsLink e u v ↔ e.1 = s(u, v) ∧ e.2.down < A u v := Iff.rfl

/-- When `V` is finite, `multigraphOfSymmMatrix A hA` has a finite edge set. -/
theorem finite_edgeSet_multigraphOfSymmMatrix {V : Type u} [Finite V] (A : Matrix V V ℕ)
    (hA : A.IsSymm) : E(multigraphOfSymmMatrix A hA).Finite := by
  refine (Set.finite_iUnion fun u : V ↦ Set.finite_iUnion fun v : V ↦
    (Set.finite_Iio (A u v)).image (fun k ↦ (s(u, v), ULift.up k))).subset ?_
  rintro ⟨p, ⟨k⟩⟩ he
  obtain ⟨u, v, rfl, hk⟩ := ((multigraphOfSymmMatrix A hA).edge_mem_iff_exists_isLink _).mp he
  exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, ⟨k, hk, rfl⟩⟩⟩

/-- Edge multiplicity in `multigraphOfSymmMatrix A hA` equals `A u v` for all `u, v`. -/
@[simp, grind =] theorem edgeMultiplicity_multigraphOfSymmMatrix {V : Type u} (A : Matrix V V ℕ)
    (hA : A.IsSymm) (u v : V) :
    (multigraphOfSymmMatrix A hA).edgeMultiplicity u v = A u v := by
  have hset : (multigraphOfSymmMatrix A hA).linkEdgeSet u v =
      (fun k : ℕ ↦ (s(u, v), ULift.up.{u} k)) '' (Finset.range (A u v) : Set ℕ) := by
    ext ⟨p, ⟨k⟩⟩
    simp only [Graph.mem_linkEdgeSet_iff, isLink_multigraphOfSymmMatrix_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_range, Prod.mk.injEq, ULift.up.injEq]
    exact ⟨fun ⟨hp, hk⟩ ↦ ⟨k, hk, hp.symm, rfl⟩, fun ⟨k', hk', hp, hk⟩ ↦ ⟨hp.symm, hk ▸ hk'⟩⟩
  rw [Graph.edgeMultiplicity_def, hset,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ ULift.up.inj (Prod.mk.inj h).2),
    Set.ncard_coe_finset, Finset.card_range]

/-- `multigraphOfSymmMatrix A hA` is loopless if and only if the diagonal of `A` vanishes. -/
@[simp] theorem loopless_multigraphOfSymmMatrix_iff {V : Type u} (A : Matrix V V ℕ)
    (hA : A.IsSymm) : (multigraphOfSymmMatrix A hA).Loopless ↔ ∀ v : V, A v v = 0 := by
  refine ⟨fun hL v ↦ by_contra fun hne ↦ hL.not_isLoopAt (s(v, v), ULift.up 0) v
    (Graph.isLink_self_iff.mp ⟨rfl, Nat.pos_of_ne_zero hne⟩), fun h0 ↦ ⟨fun e v hv ↦ ?_⟩⟩
  have hl := Graph.isLink_self_iff.mpr hv
  rw [isLink_multigraphOfSymmMatrix_iff, h0 v] at hl
  exact Nat.not_lt_zero _ hl.2

/-- `multigraphOfSymmMatrix A hA` is simple iff `A` has zero diagonal and `{0, 1}` entries. -/
@[simp] theorem simple_multigraphOfSymmMatrix_iff {V : Type u} (A : Matrix V V ℕ)
    (hA : A.IsSymm) :
    (multigraphOfSymmMatrix A hA).Simple ↔ (∀ v : V, A v v = 0) ∧ ∀ u v : V, A u v ≤ 1 := by
  rw [Graph.simple_iff, loopless_multigraphOfSymmMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun heq u v ↦ ?_, fun hle e f u v he hf ↦ ?_⟩
  · by_contra hgt
    have h01 := heq (e := (s(u, v), ULift.up 0)) (f := (s(u, v), ULift.up 1))
      ⟨rfl, by dsimp only; omega⟩ ⟨rfl, by dsimp only; omega⟩
    exact absurd (ULift.up.inj (Prod.mk.inj h01).2) (by decide)
  · rcases e with ⟨pe, ⟨ke⟩⟩; rcases f with ⟨pf, ⟨kf⟩⟩
    rw [isLink_multigraphOfSymmMatrix_iff] at he hf
    dsimp only at he hf
    exact Prod.ext (he.1.trans hf.1.symm) (ULift.ext (by dsimp only; have := hle u v; omega))

/-- For any finite-edge multigraph `G` on a finite vertex type `V`, the degree of `v` equals twice
the loop multiplicity at `v` plus the sum of nonloop edge multiplicities incident to `v`. -/
theorem degree_eq_two_mul_edgeMultiplicity_add_sum {V : Type*} {β : Type*} [Fintype V]
    [DecidableEq V] {G : Graph V β} (hE : E(G).Finite) (v : V) :
    G.degree v =
      2 * G.edgeMultiplicity v v + ∑ w ∈ Finset.univ.erase v, G.edgeMultiplicity v w := by
  have hfin : (G.incidenceSet v).Finite := hE.subset (G.incidenceSet_subset_edgeSet v)
  rw [G.degree_eq_nonloopIncidenceCount_add_two_mul hfin, add_comm]
  have hloop : (G.loopSet v).ncard = G.edgeMultiplicity v v := by
    rw [Graph.edgeMultiplicity_def]
    exact congrArg Set.ncard (Set.ext fun e ↦ by
      simp [Graph.mem_loopSet, Graph.mem_linkEdgeSet_iff, Graph.isLink_self_iff])
  have hsdiff : G.incidenceSet v \ G.loopSet v =
      ⋃ w ∈ Finset.univ.erase v, G.linkEdgeSet v w := by
    ext e
    simp only [Set.mem_sdiff, Graph.mem_incidenceSet, Graph.mem_loopSet, Set.mem_iUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, Graph.mem_linkEdgeSet_iff]
    exact ⟨fun ⟨⟨w, hvw⟩, hnl⟩ ↦ ⟨w, fun h ↦ hnl (Graph.isLink_self_iff.mp (h ▸ hvw)), hvw⟩,
      fun ⟨w, hwne, hvw⟩ ↦ ⟨⟨w, hvw⟩, fun hl ↦ hwne
        ((Graph.isLink_self_iff.mpr hl).right_unique hvw).symm⟩⟩
  have hnl : G.nonloopIncidenceCount v = (G.incidenceSet v \ G.loopSet v).ncard := by
    have h1 := G.nonloopIncidenceCount_add_ncard_loopSet v hfin
    rw [G.incidenceCount_def] at h1
    have h2 := Set.ncard_sdiff_add_ncard_of_subset (G.loopSet_subset_incidenceSet v) hfin
    omega
  rw [hloop, hnl, hsdiff, ncard_biUnion_finset _ _
    (fun _ _ _ _ hne ↦ G.disjoint_linkEdgeSet_of_ne_right v hne)
    (fun w _ ↦ G.finite_linkEdgeSet hE v w)]
  simp_rw [← Graph.edgeMultiplicity_def]

/-- Vertex degree in `multigraphOfSymmMatrix A hA` equals `2 * A v v + ∑ w ≠ v, A v w`. -/
theorem degree_multigraphOfSymmMatrix {V : Type u} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ)
    (hA : A.IsSymm) (v : V) :
    (multigraphOfSymmMatrix A hA).degree v =
      2 * A v v + ∑ w ∈ Finset.univ.erase v, A v w := by
  rw [degree_eq_two_mul_edgeMultiplicity_add_sum (finite_edgeSet_multigraphOfSymmMatrix A hA) v]
  simp

/-- Multiset of neighbor-degree labels on the half-edges (stubs) incident to `v` in a multigraph
`G`, counting each loop at `v` as two stubs labeled `G.degree v`. -/
noncomputable def multigraphStubLabels {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (v : V) : Multiset ℕ := by
  classical
  exact Multiset.replicate (2 * G.edgeMultiplicity v v) (G.degree v) +
    (Finset.univ.erase v).val.bind
      (fun w ↦ Multiset.replicate (G.edgeMultiplicity v w) (G.degree w))

theorem multigraphStubLabels_def {V : Type*} {β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) (v : V) :
    multigraphStubLabels G v =
      Multiset.replicate (2 * G.edgeMultiplicity v v) (G.degree v) +
        (Finset.univ.erase v).val.bind
          (fun w ↦ Multiset.replicate (G.edgeMultiplicity v w) (G.degree w)) := by
  classical
  simp only [multigraphStubLabels]
  exact congrArg (Multiset.replicate (2 * G.edgeMultiplicity v v) (G.degree v) +
    Multiset.bind · _) (Finset.val_inj.mpr (by ext w; simp))

/-- The cardinality of `multigraphStubLabels G v` equals `G.degree v`. -/
@[simp] theorem card_multigraphStubLabels {V : Type*} {β : Type*} [Fintype V] {G : Graph V β}
    (hE : E(G).Finite) (v : V) : (multigraphStubLabels G v).card = G.degree v := by
  classical
  rw [multigraphStubLabels_def, Multiset.card_add, Multiset.card_replicate, Multiset.card_bind,
    degree_eq_two_mul_edgeMultiplicity_add_sum hE v]
  simp only [Function.comp_def, Multiset.card_replicate, ← Finset.sum_eq_multiset_sum]

/-- Every stub label in `multigraphStubLabels G v` is strictly positive. -/
theorem pos_of_mem_multigraphStubLabels {V : Type*} {β : Type*} [Fintype V] {G : Graph V β}
    (hE : E(G).Finite) (v : V) {x : ℕ} (hx : x ∈ multigraphStubLabels G v) : 0 < x := by
  classical
  rw [multigraphStubLabels_def, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_bind] at hx
  rcases hx with ⟨hpos, rfl⟩ | ⟨w, hw, hx'⟩
  · rw [degree_eq_two_mul_edgeMultiplicity_add_sum hE v]; omega
  · obtain ⟨hm, rfl⟩ := Multiset.mem_replicate.mp hx'
    have hwv : v ∈ Finset.univ.erase w :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1.symm, Finset.mem_univ v⟩
    have hle : G.edgeMultiplicity w v ≤ ∑ u ∈ Finset.univ.erase w, G.edgeMultiplicity w u :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hwv
    rw [G.edgeMultiplicity_symm] at hle
    rw [degree_eq_two_mul_edgeMultiplicity_add_sum hE w]; omega

/-- Multiplicity of label `j` in `multigraphStubLabels G v`. -/
theorem count_multigraphStubLabels {V : Type*} {β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) (v : V) (j : ℕ) :
    (multigraphStubLabels G v).count j =
      ∑ w ∈ Finset.univ.filter (fun w ↦ G.degree w = j),
        (if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) := by
  rw [multigraphStubLabels_def, Multiset.count_add, Multiset.count_replicate, Multiset.count_bind,
    Finset.sum_filter, ← Finset.sum_eq_multiset_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [Multiset.count_replicate, ↓reduceIte]
  refine congrArg₂ (· + ·) (by split_ifs <;> omega) (Finset.sum_congr rfl fun w hw ↦ ?_)
  have hne : w ≠ v := (Finset.mem_erase.mp hw).1
  simp only [hne, ↓reduceIte]

/-- Sum of neighbor degrees at `v` in a multigraph `G`, counting half-edges with multiplicity. -/
noncomputable def multigraphNeighborDegSum {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (v : V) : ℕ := (multigraphStubLabels G v).sum

theorem multigraphNeighborDegSum_def {V : Type*} {β : Type*} [Fintype V] (G : Graph V β) (v : V) :
    multigraphNeighborDegSum G v = (multigraphStubLabels G v).sum := (rfl)

/-- Evaluation of `multigraphNeighborDegSum` as a weighted sum of degrees. -/
theorem multigraphNeighborDegSum_eq_sum {V : Type*} {β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) (v : V) :
    multigraphNeighborDegSum G v =
      2 * G.edgeMultiplicity v v * G.degree v +
        ∑ w ∈ Finset.univ.erase v, G.edgeMultiplicity v w * G.degree w := by
  rw [multigraphNeighborDegSum_def, multigraphStubLabels_def, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum]
  simp only [Multiset.sum_replicate, smul_eq_mul]

/-- Simple-graph vertex degree `(G.neighborSet v).ncard`, defined without `[DecidableRel G.Adj]`. -/
noncomputable def simpleDeg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

theorem simpleDeg_def {V : Type*} (G : SimpleGraph V) (v : V) :
    simpleDeg G v = (G.neighborSet v).ncard := (rfl)

@[simp] theorem simpleDeg_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : simpleDeg G v = G.degree v := G.ncard_neighborSet v

/-- Multiset of neighbor degrees around `v` in a finite simple graph `G`. -/
noncomputable def simpleStubLabels {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Multiset ℕ :=
  (Set.toFinite (G.neighborSet v)).toFinset.val.map (fun w ↦ (G.neighborSet w).ncard)

theorem simpleStubLabels_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    simpleStubLabels G v =
      (Set.toFinite (G.neighborSet v)).toFinset.val.map (fun w ↦ (G.neighborSet w).ncard) := (rfl)

@[simp] theorem card_simpleStubLabels {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (simpleStubLabels G v).card = (G.neighborSet v).ncard := by
  rw [simpleStubLabels_def, Multiset.card_map]
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

/-- Every label in `simpleStubLabels G v` is strictly positive. -/
theorem pos_of_mem_simpleStubLabels {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {x : ℕ}
    (hx : x ∈ simpleStubLabels G v) : 0 < x := by
  rw [simpleStubLabels_def, Multiset.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [Finset.mem_val, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hw
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hw.symm⟩

@[simp] theorem simpleStubLabels_eq_map_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    simpleStubLabels G v = (G.neighborFinset v).val.map (fun w ↦ G.degree w) := by
  rw [simpleStubLabels_def, show (Set.toFinite (G.neighborSet v)).toFinset = G.neighborFinset v
    by ext; simp]
  exact Multiset.map_congr rfl fun w _ ↦ G.ncard_neighborSet w

/-- Sum of neighbor degrees `∑_{w ∈ N(v)} d(w)` in a finite simple graph `G`. -/
noncomputable def simpleNeighborDegSum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w ∈ (Set.toFinite (G.neighborSet v)).toFinset, (G.neighborSet w).ncard

theorem simpleNeighborDegSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    simpleNeighborDegSum G v =
      ∑ w ∈ (Set.toFinite (G.neighborSet v)).toFinset, (G.neighborSet w).ncard := (rfl)

@[simp] theorem sum_simpleStubLabels {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (simpleStubLabels G v).sum = simpleNeighborDegSum G v := by
  rw [simpleStubLabels_def, simpleNeighborDegSum_def, Finset.sum_eq_multiset_sum]

@[simp] theorem simpleNeighborDegSum_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    simpleNeighborDegSum G v = ∑ w ∈ G.neighborFinset v, G.degree w := by
  rw [← sum_simpleStubLabels, simpleStubLabels_eq_map_degree, ← Finset.sum_eq_multiset_sum]

private theorem edgeMultiplicity_of_simple_of_adj {V : Type*} {β : Type*} {H : Graph V β}
    [H.Simple] {u v : V} (hadj : H.Adj u v) : H.edgeMultiplicity u v = 1 := by
  obtain ⟨e, he⟩ := hadj
  have hset : H.linkEdgeSet u v = {e} := Set.ext fun f ↦ by
    simp only [Graph.mem_linkEdgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hf ↦ hf.eq he, fun hf ↦ hf.symm ▸ he⟩
  rw [Graph.edgeMultiplicity_def, hset, Set.ncard_singleton]

private theorem edgeMultiplicity_of_simple_of_not_adj {V : Type*} {β : Type*} {H : Graph V β}
    {u v : V} (hnadj : ¬ H.Adj u v) : H.edgeMultiplicity u v = 0 := by
  have hset : H.linkEdgeSet u v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ hnadj ((H.mem_linkEdgeSet_iff u v e).mp he).adj
  rw [Graph.edgeMultiplicity_def, hset, Set.ncard_empty]

private theorem simple_ofSimpleGraph {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Simple where
  not_isLoopAt e v hv := by
    have hl := Graph.isLink_self_iff.mpr hv
    exact G.loopless.irrefl v (G.mem_edgeSet.mp (hl.1 ▸ hl.2))
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

private theorem multigraphStubLabels_eq_simpleStubLabels_of_simple {V : Type*} {β : Type*}
    [Fintype V] {H : Graph V β} [H.Simple] (hE : E(H).Finite) {G : SimpleGraph V}
    (hadj : ∀ u v, H.Adj u v ↔ G.Adj u v) (v : V) :
    multigraphStubLabels H v = simpleStubLabels G v := by
  classical
  have hdeg : ∀ u : V, H.degree u = (G.neighborSet u).ncard := fun u ↦ by
    rw [degree_eq_two_mul_edgeMultiplicity_add_sum hE u,
      edgeMultiplicity_of_simple_of_not_adj (H.not_adj_self u), mul_zero, zero_add]
    have hsum : ∑ w ∈ Finset.univ.erase u, H.edgeMultiplicity u w =
        ∑ w ∈ Finset.univ.erase u, if G.Adj u w then 1 else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by
        by_cases h : G.Adj u w
        · simp [h, edgeMultiplicity_of_simple_of_adj ((hadj u w).mpr h)]
        · simp [h, edgeMultiplicity_of_simple_of_not_adj (mt (hadj u w).mp h)]
    rw [hsum, Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
    exact ⟨And.right, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [multigraphStubLabels_def, edgeMultiplicity_of_simple_of_not_adj (H.not_adj_self v),
    mul_zero, Multiset.replicate_zero, zero_add, simpleStubLabels_def]
  have hfin : (Set.toFinite (G.neighborSet v)).toFinset =
      (Finset.univ.erase v).filter (fun w ↦ G.Adj v w) := by
    ext w
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩, And.right⟩
  rw [hfin]
  have hbind : ∀ s : Finset V,
      s.val.bind (fun w ↦ Multiset.replicate (H.edgeMultiplicity v w) (H.degree w)) =
        (s.filter (G.Adj v)).val.map (fun w ↦ (G.neighborSet w).ncard) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, ih]
      by_cases h : G.Adj v a
      · rw [edgeMultiplicity_of_simple_of_adj ((hadj v a).mpr h), Multiset.replicate_one, hdeg a,
          Finset.filter_insert]
        simp only [h, ↓reduceIte]
        rw [Finset.insert_val_of_notMem (by simp [ha]), Multiset.map_cons, Multiset.singleton_add]
      · rw [edgeMultiplicity_of_simple_of_not_adj (mt (hadj v a).mp h), Multiset.replicate_zero,
          zero_add, Finset.filter_insert]
        simp [h]
  exact hbind (Finset.univ.erase v)

@[simp] theorem multigraphStubLabels_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : multigraphStubLabels (Graph.ofSimpleGraph G) v = simpleStubLabels G v := by
  have : (Graph.ofSimpleGraph G).Simple := simple_ofSimpleGraph G
  exact multigraphStubLabels_eq_simpleStubLabels_of_simple (Set.toFinite _)
    (fun u w ↦ Graph.ofSimpleGraph_adj_iff u w) v

@[simp] theorem multigraphNeighborDegSum_ofSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    multigraphNeighborDegSum (Graph.ofSimpleGraph G) v = simpleNeighborDegSum G v := by
  rw [multigraphNeighborDegSum_def, multigraphStubLabels_ofSimpleGraph, sum_simpleStubLabels]

/-- Spine characterization of caterpillars for `simpleDeg G v ≠ 1`. -/
theorem isCaterpillar_iff_spine_path {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsCaterpillar ↔ G.IsTree ∧ Nonempty (G.induce {v | simpleDeg G v ≠ 1} ≃g
      SimpleGraph.pathGraph {v | simpleDeg G v ≠ 1}.ncard) := by
  have hset : {v : V | simpleDeg G v ≠ 1} = G.leafSetᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, SimpleGraph.mem_leafSet_iff, simpleDeg_def,
      SimpleGraph.isLeaf_iff_ncard_neighborSet_eq_one, ne_eq]
  rw [hset, SimpleGraph.isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet]

/-- Spine characterization of caterpillars in terms of internal vertices (`2 ≤ simpleDeg G v`). -/
theorem isCaterpillar_iff_two_le_simpleDeg_path {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsCaterpillar ↔ G.IsTree ∧ Nonempty (G.induce {v | 2 ≤ simpleDeg G v} ≃g
      SimpleGraph.pathGraph {v | 2 ≤ simpleDeg G v}.ncard) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnl : {v : V | 2 ≤ simpleDeg G v} = {v : V | G.IsNonLeaf v} := by
    ext v
    simp only [Set.mem_ofPred_eq, simpleDeg_eq_degree, SimpleGraph.isNonLeaf_iff_two_le_degree]
  rw [hnl]
  by_cases h3 : 3 ≤ Nat.card V
  · have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨fun hcat ↦ ?_, fun ⟨htree, hpath⟩ ↦ ?_⟩
    · have heq : {v : V | G.IsNonLeaf v} = G.leafSetᶜ :=
        Set.ext fun _ ↦ SimpleGraph.isNonLeaf_iff_not_isLeaf hcat.isTree.connected
      rw [heq]
      exact (SimpleGraph.isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mp
        hcat
    · have heq : {v : V | G.IsNonLeaf v} = G.leafSetᶜ :=
        Set.ext fun _ ↦ SimpleGraph.isNonLeaf_iff_not_isLeaf htree.connected
      rw [heq] at hpath
      exact (SimpleGraph.isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet G).mpr
        ⟨htree, hpath⟩
  · have hempty : {v : V | G.IsNonLeaf v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hv ↦ h3 (SimpleGraph.three_le_card_of_isNonLeaf hv)
    refine ⟨fun hcat ↦ ⟨hcat.isTree, ?_⟩, fun ⟨htree, _⟩ ↦ ⟨htree, htree.isAcyclic, ?_⟩⟩
    · rw [show {v : V | G.IsNonLeaf v}.ncard = 0 by rw [hempty, Set.ncard_empty]]
      have : IsEmpty ({v : V | G.IsNonLeaf v}) := Set.isEmpty_coe_sort.mpr hempty
      exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} ↦ IsEmpty.elim' inferInstance a⟩⟩
    · intro _ u₁ _ _ _ _ _ hn1 _ _
      exact absurd hn1 (Set.eq_empty_iff_forall_notMem.mp hempty u₁)

end MultigraphAndStubs

/-! ### 2. `(D, F)` Degree and Neighbor-Degree Sum Realizations -/

section DFRealizations

/-- `G` is a multigraph realization of `(D, F)` on `Set.univ` with finite edge set. -/
def IsMultigraphDFRealization {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (D F : V → ℕ) : Prop :=
  V(G) = Set.univ ∧ E(G).Finite ∧ (∀ v, G.degree v = D v) ∧
    (∀ v, multigraphNeighborDegSum G v = F v)
theorem isMultigraphDFRealization_def {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (D F : V → ℕ) : IsMultigraphDFRealization G D F = (V(G) = Set.univ ∧ E(G).Finite ∧
      (∀ v, G.degree v = D v) ∧ (∀ v, multigraphNeighborDegSum G v = F v)) := (rfl)
@[simp, grind =] theorem isMultigraphDFRealization_iff {V : Type*} {β : Type*} [Fintype V]
    {G : Graph V β} {D F : V → ℕ} : IsMultigraphDFRealization G D F ↔
      V(G) = Set.univ ∧ E(G).Finite ∧ (∀ v, G.degree v = D v) ∧
        (∀ v, multigraphNeighborDegSum G v = F v) := Iff.rfl

/-- `(D, F)` is multigraph realizable on `V`. -/
def IsMultigraphDFRealizable {V : Type u} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ (β : Type u) (G : Graph V β), IsMultigraphDFRealization G D F
theorem isMultigraphDFRealizable_def {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsMultigraphDFRealizable D F =
      (∃ (β : Type u) (G : Graph V β), IsMultigraphDFRealization G D F) := (rfl)
@[simp, grind =] theorem isMultigraphDFRealizable_iff {V : Type u} [Fintype V] {D F : V → ℕ} :
    IsMultigraphDFRealizable D F ↔
      ∃ (β : Type u) (G : Graph V β), IsMultigraphDFRealization G D F := Iff.rfl

/-- `(D, F)` is loopless-multigraph realizable on `V`. -/
def IsLooplessDFRealizable {V : Type u} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphDFRealization G D F
theorem isLooplessDFRealizable_def {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsLooplessDFRealizable D F =
      (∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphDFRealization G D F) := (rfl)
@[simp, grind =] theorem isLooplessDFRealizable_iff {V : Type u} [Fintype V] {D F : V → ℕ} :
    IsLooplessDFRealizable D F ↔
      ∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphDFRealization G D F := Iff.rfl

/-- `G : SimpleGraph V` is a simple-graph realization of `(D, F)`. -/
def IsSimpleDFRealization {V : Type*} [Fintype V] (G : SimpleGraph V) (D F : V → ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard = D v) ∧ (∀ v, simpleNeighborDegSum G v = F v)
theorem isSimpleDFRealization_def {V : Type*} [Fintype V] (G : SimpleGraph V) (D F : V → ℕ) :
    IsSimpleDFRealization G D F =
      ((∀ v, (G.neighborSet v).ncard = D v) ∧ (∀ v, simpleNeighborDegSum G v = F v)) := (rfl)
@[simp, grind =] theorem isSimpleDFRealization_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D F : V → ℕ} : IsSimpleDFRealization G D F ↔
      (∀ v, (G.neighborSet v).ncard = D v) ∧ (∀ v, simpleNeighborDegSum G v = F v) := Iff.rfl

/-- `(D, F)` is simple-graph realizable on `V`. -/
def IsSimpleDFRealizable {V : Type*} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, IsSimpleDFRealization G D F
theorem isSimpleDFRealizable_def {V : Type*} [Fintype V] (D F : V → ℕ) :
    IsSimpleDFRealizable D F = ∃ G : SimpleGraph V, IsSimpleDFRealization G D F := (rfl)
@[simp, grind =] theorem isSimpleDFRealizable_iff {V : Type*} [Fintype V] {D F : V → ℕ} :
    IsSimpleDFRealizable D F ↔ ∃ G : SimpleGraph V, IsSimpleDFRealization G D F := Iff.rfl

/-- `(D, F)` is realizable by a connected simple graph on `V`. -/
def IsConnectedSimpleDFRealizable {V : Type*} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleDFRealization G D F
theorem isConnectedSimpleDFRealizable_def {V : Type*} [Fintype V] (D F : V → ℕ) :
    IsConnectedSimpleDFRealizable D F =
      ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleDFRealization G D F := (rfl)
@[simp, grind =] theorem isConnectedSimpleDFRealizable_iff {V : Type*} [Fintype V] {D F : V → ℕ} :
    IsConnectedSimpleDFRealizable D F ↔
      ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleDFRealization G D F := Iff.rfl

/-- `(D, F)` is realizable by a forest (acyclic simple graph) on `V`. -/
def IsForestDFRealizable {V : Type*} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleDFRealization G D F
theorem isForestDFRealizable_def {V : Type*} [Fintype V] (D F : V → ℕ) :
    IsForestDFRealizable D F =
      ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleDFRealization G D F := (rfl)
@[simp, grind =] theorem isForestDFRealizable_iff {V : Type*} [Fintype V] {D F : V → ℕ} :
    IsForestDFRealizable D F ↔
      ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleDFRealization G D F := Iff.rfl

/-- `(D, F)` is realizable by a tree on `V`. -/
def IsTreeDFRealizable {V : Type*} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleDFRealization G D F
theorem isTreeDFRealizable_def {V : Type*} [Fintype V] (D F : V → ℕ) :
    IsTreeDFRealizable D F = ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleDFRealization G D F := (rfl)
@[simp, grind =] theorem isTreeDFRealizable_iff {V : Type*} [Fintype V] {D F : V → ℕ} :
    IsTreeDFRealizable D F ↔ ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleDFRealization G D F := Iff.rfl

/-- `(D, F)` is realizable by a caterpillar on `V`. -/
def IsCaterpillarDFRealizable {V : Type*} [Fintype V] (D F : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleDFRealization G D F
theorem isCaterpillarDFRealizable_def {V : Type*} [Fintype V] (D F : V → ℕ) :
    IsCaterpillarDFRealizable D F =
      ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleDFRealization G D F := (rfl)
@[simp, grind =] theorem isCaterpillarDFRealizable_iff {V : Type*} [Fintype V] {D F : V → ℕ} :
    IsCaterpillarDFRealizable D F ↔
      ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleDFRealization G D F := Iff.rfl

/-- `IsSimpleDFRealizable D F` holds iff `(D, F)` admits a `Graph.Simple` realization. -/
theorem isSimpleDFRealizable_iff_graphSimple {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsSimpleDFRealizable D F ↔
      ∃ (β : Type u) (G : Graph V β), G.Simple ∧ IsMultigraphDFRealization G D F := by
  classical
  constructor
  · rintro ⟨G, hD, hF⟩
    refine ⟨Sym2 V, Graph.ofSimpleGraph G, simple_ofSimpleGraph G, rfl, Set.toFinite _,
      fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [Graph.degree_ofSimpleGraph, ← G.ncard_neighborSet, hD v]
    · rw [multigraphNeighborDegSum_ofSimpleGraph, hF v]
  · rintro ⟨β, H, hS, _, hE, hD, hF⟩
    have : H.Simple := hS
    let G : SimpleGraph V :=
      { Adj := H.Adj
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun v hv ↦ H.not_adj_self v hv⟩ }
    have hstub : ∀ v, multigraphStubLabels H v = simpleStubLabels G v :=
      multigraphStubLabels_eq_simpleStubLabels_of_simple hE (fun _ _ ↦ Iff.rfl)
    refine ⟨G, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [← card_simpleStubLabels, ← hstub v, card_multigraphStubLabels hE v, hD v]
    · rw [← sum_simpleStubLabels, ← hstub v, ← multigraphNeighborDegSum_def, hF v]

end DFRealizations

/-! ### 3. Partitions, Labeled Stub-Stars, Ensembles, and Chromatic Degrees -/

section PartitionsAndStubStars

/-- Height $h(\lambda)$ of an integer partition $\lambda \vdash m$: the number of parts. -/
def partitionHeight {m : ℕ} (p : Nat.Partition m) : ℕ := p.parts.card
theorem partitionHeight_def {m : ℕ} (p : Nat.Partition m) :
    partitionHeight p = p.parts.card := (rfl)

/-- Size $|\lambda|$ of an integer partition $\lambda \vdash m$, equal to `m`. -/
def partitionSize {m : ℕ} (_ : Nat.Partition m) : ℕ := m
@[simp, grind =] theorem partitionSize_eq {m : ℕ} (p : Nat.Partition m) :
    partitionSize p = m := (rfl)

/-- Multiplicity $N(\lambda, j)$ of the part `j` in $\lambda \vdash m$. -/
def partitionCount {m : ℕ} (p : Nat.Partition m) (j : ℕ) : ℕ := p.parts.count j
theorem partitionCount_def {m : ℕ} (p : Nat.Partition m) (j : ℕ) :
    partitionCount p j = p.parts.count j := (rfl)

@[simp] theorem partitionCount_zero {m : ℕ} (p : Nat.Partition m) : partitionCount p 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h0 ↦ Nat.lt_irrefl 0 (p.parts_pos h0)

/-- Summing `partitionCount p j` over `1 ≤ j ≤ n` recovers `partitionHeight p` when parts `≤ n`. -/
theorem sum_partitionCount_eq_height_of_le {m n : ℕ} (p : Nat.Partition m)
    (hle : ∀ x ∈ p.parts, x ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, partitionCount p j = partitionHeight p := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun x hx ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hx),
      hle x (Multiset.mem_toFinset.mp hx)⟩
  rw [partitionHeight_def, ← Multiset.toFinset_sum_count_eq p.parts]
  exact (Finset.sum_subset hsub fun j _ hj ↦
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj)).symm

@[simp] theorem sum_partitionCount_eq_height {m : ℕ} (p : Nat.Partition m) :
    ∑ j ∈ Finset.Icc 1 m, partitionCount p j = partitionHeight p :=
  sum_partitionCount_eq_height_of_le p fun _ hx ↦ p.le_of_mem_parts hx

/-- Summing `j * partitionCount p j` over `1 ≤ j ≤ n` recovers `m` when all parts are `≤ n`. -/
theorem sum_mul_partitionCount_eq_size_of_le {m n : ℕ} (p : Nat.Partition m)
    (hle : ∀ x ∈ p.parts, x ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, j * partitionCount p j = m := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun x hx ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hx),
      hle x (Multiset.mem_toFinset.mp hx)⟩
  calc ∑ j ∈ Finset.Icc 1 n, j * partitionCount p j
      = ∑ j ∈ p.parts.toFinset, j * partitionCount p j :=
        (Finset.sum_subset hsub fun j _ hj ↦ by
          rw [partitionCount_def, Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hj),
            mul_zero]).symm
    _ = ∑ j ∈ p.parts.toFinset, (p.parts.count j • ({j} : Multiset ℕ)).sum :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [partitionCount_def, Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul, mul_comm]
    _ = (∑ j ∈ p.parts.toFinset, p.parts.count j • ({j} : Multiset ℕ)).sum := by
        refine Finset.induction_on p.parts.toFinset (by simp) fun a s ha ih ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]
    _ = p.parts.sum := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq p.parts)
    _ = m := p.parts_sum

@[simp] theorem sum_mul_partitionCount_eq_size {m : ℕ} (p : Nat.Partition m) :
    ∑ j ∈ Finset.Icc 1 m, j * partitionCount p j = m :=
  sum_mul_partitionCount_eq_size_of_le p fun _ hx ↦ p.le_of_mem_parts hx

/-- A **labeled stub-star**: a vertex with a multiset of positive integer stub labels. -/
@[ext] structure StubStar where
  /-- Multiset of positive integer stub labels. -/
  labels : Multiset ℕ
  /-- Every stub label is strictly positive. -/
  labels_pos : ∀ x ∈ labels, 0 < x

/-- Decidable equality on `StubStar` induced by `Multiset ℕ`. -/
instance instDecidableEqStubStar : DecidableEq StubStar :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.labels = s₂.labels) StubStar.ext_iff.symm

namespace StubStar

/-- The isolated (degree-zero) labeled stub-star with no stubs. -/
def empty : StubStar := ⟨0, fun _ hx ↦ absurd hx (Multiset.notMem_zero _)⟩
@[simp, grind =] theorem empty_labels : empty.labels = 0 := (rfl)

/-- `StubStar` is inhabited by `StubStar.empty`. -/
instance instInhabited : Inhabited StubStar := ⟨empty⟩

/-- Degree (number of half-edges) of a labeled stub-star `s`. -/
def degree (s : StubStar) : ℕ := s.labels.card
theorem degree_def (s : StubStar) : s.degree = s.labels.card := (rfl)

/-- Sum of all stub labels of `s`. -/
def labelSum (s : StubStar) : ℕ := s.labels.sum
theorem labelSum_def (s : StubStar) : s.labelSum = s.labels.sum := (rfl)

/-- Multiplicity of label `j` in `s`. -/
def count (s : StubStar) (j : ℕ) : ℕ := s.labels.count j
theorem count_def (s : StubStar) (j : ℕ) : s.count j = s.labels.count j := (rfl)

@[simp] theorem degree_empty : empty.degree = 0 := (rfl)
@[simp] theorem labelSum_empty : empty.labelSum = 0 := (rfl)
@[simp] theorem count_empty (j : ℕ) : empty.count j = 0 := (rfl)
@[simp] theorem count_zero (s : StubStar) : s.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h0 ↦ Nat.lt_irrefl 0 (s.labels_pos 0 h0)

@[simp] theorem degree_eq_zero_iff {s : StubStar} : s.degree = 0 ↔ s = empty := by
  rw [degree_def, Multiset.card_eq_zero, StubStar.ext_iff, empty_labels]

/-- Every stub-star satisfies `s.degree ≤ s.labelSum`. -/
theorem degree_le_labelSum (s : StubStar) : s.degree ≤ s.labelSum := by
  simpa [degree_def, labelSum_def] using
    Multiset.card_nsmul_le_sum (s := s.labels) (a := 1) (fun x hx ↦ s.labels_pos x hx)

@[simp] theorem labelSum_eq_zero_iff {s : StubStar} : s.labelSum = 0 ↔ s = empty := by
  refine ⟨fun h ↦ degree_eq_zero_iff.mp ?_, fun h ↦ h ▸ labelSum_empty⟩
  have := s.degree_le_labelSum; omega

/-- Convert a `StubStar` to `Nat.Partition s.labelSum`. -/
def toPartition (s : StubStar) : Nat.Partition s.labelSum :=
  ⟨s.labels, fun hx ↦ s.labels_pos _ hx, rfl⟩
@[simp] theorem toPartition_parts (s : StubStar) : s.toPartition.parts = s.labels := (rfl)
@[simp] theorem partitionHeight_toPartition (s : StubStar) :
    partitionHeight s.toPartition = s.degree := (rfl)
@[simp] theorem partitionCount_toPartition (s : StubStar) (j : ℕ) :
    partitionCount s.toPartition j = s.count j := (rfl)

/-- Construct a `StubStar` from an integer partition `p : Nat.Partition m`. -/
def ofPartition {m : ℕ} (p : Nat.Partition m) : StubStar :=
  ⟨p.parts, fun _ hx ↦ p.parts_pos hx⟩
@[simp] theorem ofPartition_labels {m : ℕ} (p : Nat.Partition m) :
    (ofPartition p).labels = p.parts := (rfl)
@[simp] theorem degree_ofPartition {m : ℕ} (p : Nat.Partition m) :
    (ofPartition p).degree = partitionHeight p := (rfl)
@[simp] theorem labelSum_ofPartition {m : ℕ} (p : Nat.Partition m) :
    (ofPartition p).labelSum = m := p.parts_sum
@[simp] theorem count_ofPartition {m : ℕ} (p : Nat.Partition m) (j : ℕ) :
    (ofPartition p).count j = partitionCount p j := (rfl)

/-- Summing `s.count j` over `1 ≤ j ≤ Δ` recovers `s.degree` when all labels are `≤ Δ`. -/
theorem sum_count_eq_degree {s : StubStar} {Δ : ℕ} (hle : ∀ x ∈ s.labels, x ≤ Δ) :
    ∑ j ∈ Finset.Icc 1 Δ, s.count j = s.degree := by
  simpa using sum_partitionCount_eq_height_of_le s.toPartition hle

/-- Summing `j * s.count j` over `1 ≤ j ≤ Δ` recovers `s.labelSum` when all labels are `≤ Δ`. -/
theorem sum_mul_count_eq_labelSum {s : StubStar} {Δ : ℕ} (hle : ∀ x ∈ s.labels, x ≤ Δ) :
    ∑ j ∈ Finset.Icc 1 Δ, j * s.count j = s.labelSum := by
  simpa using sum_mul_partitionCount_eq_size_of_le s.toPartition hle

end StubStar

/-- Canonical bijection between `StubStar` and `Σ m : ℕ, Nat.Partition m`. -/
def stubStarEquivSigmaPartition : StubStar ≃ Σ m : ℕ, Nat.Partition m where
  toFun s := ⟨s.labelSum, s.toPartition⟩
  invFun x := StubStar.ofPartition x.2
  left_inv _ := StubStar.ext rfl
  right_inv := fun ⟨_, ⟨_, _, rfl⟩⟩ ↦ rfl

@[simp] theorem stubStarEquivSigmaPartition_apply (s : StubStar) :
    stubStarEquivSigmaPartition s = ⟨s.labelSum, s.toPartition⟩ := (rfl)
@[simp] theorem stubStarEquivSigmaPartition_symm_apply (x : Σ m : ℕ, Nat.Partition m) :
    stubStarEquivSigmaPartition.symm x = StubStar.ofPartition x.2 := (rfl)

/-- Subtype of positive-degree stub-stars with degree and labels bounded by `Δ`. -/
abbrev BoundedPartition (Δ : ℕ) : Type :=
  { s : StubStar // 1 ≤ s.degree ∧ s.degree ≤ Δ ∧ ∀ x ∈ s.labels, x ≤ Δ }

/-- Explicit `Finset StubStar` enumerating all stub-stars in `BoundedPartition Δ`. -/
def boundedPartitionFinset (Δ : ℕ) : Finset StubStar :=
  (((Finset.Icc 1 (Δ * Δ)).sigma fun m ↦ (Finset.univ : Finset (Nat.Partition m))).map
    ⟨stubStarEquivSigmaPartition.symm, stubStarEquivSigmaPartition.symm.injective⟩).filter
    fun s ↦ 1 ≤ s.degree ∧ s.degree ≤ Δ ∧ ∀ x ∈ s.labels, x ≤ Δ

@[simp, grind =] theorem mem_boundedPartitionFinset_iff {Δ : ℕ} {s : StubStar} :
    s ∈ boundedPartitionFinset Δ ↔ 1 ≤ s.degree ∧ s.degree ≤ Δ ∧ ∀ x ∈ s.labels, x ≤ Δ := by
  simp only [boundedPartitionFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma,
    Finset.mem_Icc, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, and_iff_right_iff_imp]
  rintro ⟨hd1, hdle, hlab⟩
  refine ⟨stubStarEquivSigmaPartition s, ⟨hd1.trans s.degree_le_labelSum, ?_⟩,
    stubStarEquivSigmaPartition.symm_apply_apply s⟩
  have hsum : s.labelSum ≤ s.degree * Δ := by
    simpa [StubStar.labelSum_def, StubStar.degree_def] using
      Multiset.sum_le_card_nsmul s.labels Δ hlab
  exact hsum.trans (Nat.mul_le_mul_right Δ hdle)

/-- Explicit `Fintype` instance on `BoundedPartition Δ`. -/
instance instFintypeBoundedPartition (Δ : ℕ) : Fintype (BoundedPartition Δ) :=
  Fintype.subtype (boundedPartitionFinset Δ) fun _ ↦ mem_boundedPartitionFinset_iff

/-- Number of vertices $x_\lambda = |\{v \mid S(v) = p\}|$ in `S` carrying stub-star `p`. -/
def ensembleCount {V : Type*} [Fintype V] (S : V → StubStar) (p : StubStar) : ℕ :=
  (Finset.univ.filter fun v ↦ S v = p).card
theorem ensembleCount_def {V : Type*} [Fintype V] (S : V → StubStar) (p : StubStar) :
    ensembleCount S p = (Finset.univ.filter fun v ↦ S v = p).card := (rfl)

/-- Fiberwise sum identity converting `∑ v, f (S v)` to `∑ p ∈ P, ensembleCount S p * f p`. -/
theorem sum_comp_ensemble_eq_sum_ensembleCount {V : Type*} [Fintype V] (S : V → StubStar)
    {P : Finset StubStar} (hS : ∀ v, S v ∈ P) (f : StubStar → ℕ) :
    ∑ v : V, f (S v) = ∑ p ∈ P, ensembleCount S p * f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun v _ ↦ hS v)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_congr rfl (fun v hv ↦ congrArg f (Finset.mem_filter.mp hv).2),
    Finset.sum_const, smul_eq_mul, ensembleCount_def]

/-- Canonical stub-star ensemble cut from a finite-edge multigraph `G`. -/
noncomputable def multigraphToEnsemble {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (hE : E(G).Finite) (v : V) : StubStar :=
  ⟨multigraphStubLabels G v, fun _ hx ↦ pos_of_mem_multigraphStubLabels hE v hx⟩
@[simp] theorem multigraphToEnsemble_labels {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (hE : E(G).Finite) (v : V) :
    (multigraphToEnsemble G hE v).labels = multigraphStubLabels G v := (rfl)

/-- Canonical stub-star ensemble cut from a finite simple graph `G`. -/
noncomputable def simpleGraphToEnsemble {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    StubStar :=
  ⟨simpleStubLabels G v, fun _ hx ↦ pos_of_mem_simpleStubLabels G v hx⟩
@[simp] theorem simpleGraphToEnsemble_labels {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : (simpleGraphToEnsemble G v).labels = simpleStubLabels G v := (rfl)

/-- `G` is a multigraph realization of an ensemble `S : V → StubStar`. -/
def IsMultigraphEnsembleRealization {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (S : V → StubStar) : Prop :=
  V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, multigraphStubLabels G v = (S v).labels
theorem isMultigraphEnsembleRealization_def {V : Type*} {β : Type*} [Fintype V] (G : Graph V β)
    (S : V → StubStar) : IsMultigraphEnsembleRealization G S =
      (V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, multigraphStubLabels G v = (S v).labels) := (rfl)
@[simp, grind =] theorem isMultigraphEnsembleRealization_iff {V : Type*} {β : Type*} [Fintype V]
    {G : Graph V β} {S : V → StubStar} : IsMultigraphEnsembleRealization G S ↔
      V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, multigraphStubLabels G v = (S v).labels := Iff.rfl

/-- Ensemble `S` is multigraph realizable. -/
def IsMultigraphEnsembleRealizable {V : Type u} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ (β : Type u) (G : Graph V β), IsMultigraphEnsembleRealization G S
theorem isMultigraphEnsembleRealizable_def {V : Type u} [Fintype V] (S : V → StubStar) :
    IsMultigraphEnsembleRealizable S =
      ∃ (β : Type u) (G : Graph V β), IsMultigraphEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isMultigraphEnsembleRealizable_iff {V : Type u} [Fintype V]
    {S : V → StubStar} : IsMultigraphEnsembleRealizable S ↔
      ∃ (β : Type u) (G : Graph V β), IsMultigraphEnsembleRealization G S := Iff.rfl

/-- Ensemble `S` is loopless-multigraph realizable. -/
def IsLooplessEnsembleRealizable {V : Type u} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphEnsembleRealization G S
theorem isLooplessEnsembleRealizable_def {V : Type u} [Fintype V] (S : V → StubStar) :
    IsLooplessEnsembleRealizable S =
      ∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isLooplessEnsembleRealizable_iff {V : Type u} [Fintype V]
    {S : V → StubStar} : IsLooplessEnsembleRealizable S ↔
      ∃ (β : Type u) (G : Graph V β), G.Loopless ∧ IsMultigraphEnsembleRealization G S := Iff.rfl

/-- `G : SimpleGraph V` is a simple-graph realization of ensemble `S : V → StubStar`. -/
def IsSimpleEnsembleRealization {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : V → StubStar) : Prop := ∀ v, simpleStubLabels G v = (S v).labels
theorem isSimpleEnsembleRealization_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : V → StubStar) :
    IsSimpleEnsembleRealization G S = ∀ v, simpleStubLabels G v = (S v).labels := (rfl)
@[simp, grind =] theorem isSimpleEnsembleRealization_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar} :
    IsSimpleEnsembleRealization G S ↔ ∀ v, simpleStubLabels G v = (S v).labels := Iff.rfl

/-- Ensemble `S` is simple-graph realizable. -/
def IsSimpleEnsembleRealizable {V : Type*} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ G : SimpleGraph V, IsSimpleEnsembleRealization G S
theorem isSimpleEnsembleRealizable_def {V : Type*} [Fintype V] (S : V → StubStar) :
    IsSimpleEnsembleRealizable S = ∃ G : SimpleGraph V, IsSimpleEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isSimpleEnsembleRealizable_iff {V : Type*} [Fintype V]
    {S : V → StubStar} :
    IsSimpleEnsembleRealizable S ↔ ∃ G : SimpleGraph V, IsSimpleEnsembleRealization G S := Iff.rfl

/-- Ensemble `S` is realizable by a connected simple graph. -/
def IsConnectedSimpleEnsembleRealizable {V : Type*} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleEnsembleRealization G S
theorem isConnectedSimpleEnsembleRealizable_def {V : Type*} [Fintype V] (S : V → StubStar) :
    IsConnectedSimpleEnsembleRealizable S =
      ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isConnectedSimpleEnsembleRealizable_iff {V : Type*} [Fintype V]
    {S : V → StubStar} : IsConnectedSimpleEnsembleRealizable S ↔
      ∃ G : SimpleGraph V, G.Connected ∧ IsSimpleEnsembleRealization G S := Iff.rfl

/-- Ensemble `S` is realizable by a forest (acyclic simple graph). -/
def IsForestEnsembleRealizable {V : Type*} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleEnsembleRealization G S
theorem isForestEnsembleRealizable_def {V : Type*} [Fintype V] (S : V → StubStar) :
    IsForestEnsembleRealizable S =
      ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isForestEnsembleRealizable_iff {V : Type*} [Fintype V]
    {S : V → StubStar} : IsForestEnsembleRealizable S ↔
      ∃ G : SimpleGraph V, G.IsAcyclic ∧ IsSimpleEnsembleRealization G S := Iff.rfl

/-- Ensemble `S` is realizable by a tree. -/
def IsTreeEnsembleRealizable {V : Type*} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleEnsembleRealization G S
theorem isTreeEnsembleRealizable_def {V : Type*} [Fintype V] (S : V → StubStar) :
    IsTreeEnsembleRealizable S =
      ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isTreeEnsembleRealizable_iff {V : Type*} [Fintype V]
    {S : V → StubStar} : IsTreeEnsembleRealizable S ↔
      ∃ G : SimpleGraph V, G.IsTree ∧ IsSimpleEnsembleRealization G S := Iff.rfl

/-- Ensemble `S` is realizable by a caterpillar. -/
def IsCaterpillarEnsembleRealizable {V : Type*} [Fintype V] (S : V → StubStar) : Prop :=
  ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleEnsembleRealization G S
theorem isCaterpillarEnsembleRealizable_def {V : Type*} [Fintype V] (S : V → StubStar) :
    IsCaterpillarEnsembleRealizable S =
      ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleEnsembleRealization G S := (rfl)
@[simp, grind =] theorem isCaterpillarEnsembleRealizable_iff {V : Type*} [Fintype V]
    {S : V → StubStar} : IsCaterpillarEnsembleRealizable S ↔
      ∃ G : SimpleGraph V, G.IsCaterpillar ∧ IsSimpleEnsembleRealization G S := Iff.rfl

/-- `IsSimpleEnsembleRealizable S` holds iff `S` admits a `Graph.Simple` realization. -/
theorem isSimpleEnsembleRealizable_iff_graphSimple {V : Type u} [Fintype V] (S : V → StubStar) :
    IsSimpleEnsembleRealizable S ↔
      ∃ (β : Type u) (G : Graph V β), G.Simple ∧ IsMultigraphEnsembleRealization G S := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨Sym2 V, Graph.ofSimpleGraph G, simple_ofSimpleGraph G, rfl, Set.toFinite _, fun v ↦ ?_⟩
    rw [multigraphStubLabels_ofSimpleGraph, hG v]
  · rintro ⟨β, H, hS, _, hE, hH⟩
    have : H.Simple := hS
    let G : SimpleGraph V :=
      { Adj := H.Adj
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun v hv ↦ H.not_adj_self v hv⟩ }
    exact ⟨G, fun v ↦ (multigraphStubLabels_eq_simpleStubLabels_of_simple hE
      (fun _ _ ↦ Iff.rfl) v).symm.trans (hH v)⟩

/-- Every multigraph realization of `S` is a `(D, F)` realization for `S`. -/
theorem IsMultigraphEnsembleRealization.isMultigraphDFRealization {V : Type*} {β : Type*}
    [Fintype V] {G : Graph V β} {S : V → StubStar} (hG : IsMultigraphEnsembleRealization G S) :
    IsMultigraphDFRealization G (fun v ↦ (S v).degree) (fun v ↦ (S v).labelSum) := by
  rcases hG with ⟨hV, hE, hS⟩
  refine ⟨hV, hE, fun v ↦ ?_, fun v ↦ ?_⟩
  · dsimp only; rw [← card_multigraphStubLabels hE v, hS v, StubStar.degree_def]
  · dsimp only; rw [multigraphNeighborDegSum_def, hS v, StubStar.labelSum_def]

/-- In a simple-graph realization of `S`, vertex degrees match `(S v).degree`. -/
theorem IsSimpleEnsembleRealization.ncard_neighborSet_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) (v : V) :
    (G.neighborSet v).ncard = (S v).degree := by
  rw [← card_simpleStubLabels, hG v, StubStar.degree_def]

/-- In a simple-graph realization of `S`, neighbor-degree sums match `(S v).labelSum`. -/
theorem IsSimpleEnsembleRealization.simpleNeighborDegSum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) (v : V) :
    simpleNeighborDegSum G v = (S v).labelSum := by
  rw [← sum_simpleStubLabels, hG v, StubStar.labelSum_def]

/-- Every simple-graph realization of `S` is a `(D, F)` realization for `S`. -/
theorem IsSimpleEnsembleRealization.isSimpleDFRealization {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) :
    IsSimpleDFRealization G (fun v ↦ (S v).degree) (fun v ↦ (S v).labelSum) :=
  ⟨hG.ncard_neighborSet_eq, hG.simpleNeighborDegSum_eq⟩

/-! ### 4. Chromatic Degrees, Monochromatic Subgraphs, and Multichromatic Degrees -/

/-- Chromatic degree $d_{(i, j)}(s)$ of a labeled stub-star `s`. -/
def chromaticDeg (i j : ℕ) (s : StubStar) : ℕ :=
  if s.degree = i then s.count j else if s.degree = j then s.count i else 0

theorem chromaticDeg_def (i j : ℕ) (s : StubStar) :
    chromaticDeg i j s =
      if s.degree = i then s.count j else if s.degree = j then s.count i else 0 := (rfl)

/-- `chromaticDeg` is symmetric in the color pair `(i, j)`. -/
theorem chromaticDeg_comm (i j : ℕ) : chromaticDeg i j = chromaticDeg j i := by
  ext s; simp only [chromaticDeg_def]; split_ifs <;> subst_vars <;> rfl

theorem chromaticDeg_comm_apply (i j : ℕ) (s : StubStar) :
    chromaticDeg i j s = chromaticDeg j i s := congrFun (chromaticDeg_comm i j) s

@[simp] theorem chromaticDeg_self (i : ℕ) (s : StubStar) :
    chromaticDeg i i s = if s.degree = i then s.count i else 0 := by
  rw [chromaticDeg_def]; split_ifs <;> rfl

theorem chromaticDeg_of_degree_eq_left {i j : ℕ} {s : StubStar} (h : s.degree = i) :
    chromaticDeg i j s = s.count j := by simp [chromaticDeg_def, h]

theorem chromaticDeg_of_degree_eq_right {i j : ℕ} {s : StubStar} (h : s.degree = j) :
    chromaticDeg i j s = s.count i := by
  rw [chromaticDeg_comm_apply, chromaticDeg_of_degree_eq_left h]

theorem chromaticDeg_of_ne_of_ne {i j : ℕ} {s : StubStar} (hi : s.degree ≠ i)
    (hj : s.degree ≠ j) : chromaticDeg i j s = 0 := by simp [chromaticDeg_def, hi, hj]

/-- Monochromatic degree sequence $D_{i, i}(\mathcal{S})$ of an ensemble `S`. -/
def monoDegSeq {V : Type*} (i : ℕ) (S : V → StubStar) (v : V) : ℕ := chromaticDeg i i (S v)
@[simp, grind =] theorem monoDegSeq_apply {V : Type*} (i : ℕ) (S : V → StubStar) (v : V) :
    monoDegSeq i S v = chromaticDeg i i (S v) := (rfl)

/-- Left bipartite degree function of $D_{i, j}(\mathcal{S})$ on `V` (zero outside degree `i`). -/
def bipartiteDegLeft {V : Type*} (i j : ℕ) (S : V → StubStar) (v : V) : ℕ :=
  if (S v).degree = i then (S v).count j else 0
@[simp, grind =] theorem bipartiteDegLeft_apply {V : Type*} (i j : ℕ) (S : V → StubStar) (v : V) :
    bipartiteDegLeft i j S v = if (S v).degree = i then (S v).count j else 0 := (rfl)

/-- Right bipartite degree function of $D_{i, j}(\mathcal{S})$ on `V` (zero outside degree `j`). -/
def bipartiteDegRight {V : Type*} (i j : ℕ) (S : V → StubStar) (v : V) : ℕ :=
  if (S v).degree = j then (S v).count i else 0
@[simp, grind =] theorem bipartiteDegRight_apply {V : Type*} (i j : ℕ) (S : V → StubStar) (v : V) :
    bipartiteDegRight i j S v = if (S v).degree = j then (S v).count i else 0 := (rfl)

/-- Subtype-restricted left bipartite degree sequence on `{v : V // (S v).degree = i}`. -/
def bipartiteDegLeftSub {V : Type*} (i j : ℕ) (S : V → StubStar)
    (v : {v : V // (S v).degree = i}) : ℕ := (S v.1).count j
@[simp, grind =] theorem bipartiteDegLeftSub_apply {V : Type*} (i j : ℕ) (S : V → StubStar)
    (v : {v : V // (S v).degree = i}) : bipartiteDegLeftSub i j S v = (S v.1).count j := (rfl)

/-- Subtype-restricted right bipartite degree sequence on `{v : V // (S v).degree = j}`. -/
def bipartiteDegRightSub {V : Type*} (i j : ℕ) (S : V → StubStar)
    (v : {v : V // (S v).degree = j}) : ℕ := (S v.1).count i
@[simp, grind =] theorem bipartiteDegRightSub_apply {V : Type*} (i j : ℕ) (S : V → StubStar)
    (v : {v : V // (S v).degree = j}) : bipartiteDegRightSub i j S v = (S v.1).count i := (rfl)

/-- Monochromatic subgraph of `G` with color `(i, j)`, keeping edges whose endpoints have degrees
`i` and `j` in `G`. -/
def monoSimpleSubgraph {V : Type*} (G : SimpleGraph V) (i j : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧
    (((G.neighborSet u).ncard = i ∧ (G.neighborSet v).ncard = j) ∨
      ((G.neighborSet u).ncard = j ∧ (G.neighborSet v).ncard = i))
  symm := ⟨fun _ _ ⟨hadj, hdeg⟩ ↦
    ⟨hadj.symm, hdeg.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl h.symm)⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩

@[simp, grind =] theorem monoSimpleSubgraph_adj {V : Type*} (G : SimpleGraph V) (i j : ℕ)
    (u v : V) : (monoSimpleSubgraph G i j).Adj u v ↔ G.Adj u v ∧
      (((G.neighborSet u).ncard = i ∧ (G.neighborSet v).ncard = j) ∨
        ((G.neighborSet u).ncard = j ∧ (G.neighborSet v).ncard = i)) := Iff.rfl

theorem monoSimpleSubgraph_le {V : Type*} (G : SimpleGraph V) (i j : ℕ) :
    monoSimpleSubgraph G i j ≤ G := fun _ _ h ↦ h.1

theorem monoSimpleSubgraph_comm {V : Type*} (G : SimpleGraph V) (i j : ℕ) :
    monoSimpleSubgraph G i j = monoSimpleSubgraph G j i := by ext u v; simp [or_comm]

/-- Set of unordered edge colors `s(i, j)` with `1 ≤ i, j ≤ Δ`. -/
def colorSet (Δ : ℕ) : Finset (Sym2 ℕ) := (Finset.Icc 1 Δ).sym2
theorem colorSet_def (Δ : ℕ) : colorSet Δ = (Finset.Icc 1 Δ).sym2 := (rfl)

@[simp, grind =] theorem mk_mem_colorSet_iff {Δ i j : ℕ} :
    s(i, j) ∈ colorSet Δ ↔ (1 ≤ i ∧ i ≤ Δ) ∧ (1 ≤ j ∧ j ≤ Δ) := by
  rw [colorSet_def, Finset.mk_mem_sym2_iff, Finset.mem_Icc, Finset.mem_Icc]

/-- Ordered color pairs `{(i, j) | 1 ≤ i ≤ j ≤ Δ}` in `ℕ × ℕ`. -/
def orderedColorPairs (Δ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Δ ×ˢ Finset.Icc 1 Δ).filter fun p ↦ p.1 ≤ p.2

@[simp, grind =] theorem mem_orderedColorPairs_iff {Δ : ℕ} {p : ℕ × ℕ} :
    p ∈ orderedColorPairs Δ ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Δ := by
  simp only [orderedColorPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- The quotient map `p ↦ s(p.1, p.2)` is injective on `orderedColorPairs Δ`. -/
theorem injOn_orderedColorPairs (Δ : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ s(p.1, p.2)) (orderedColorPairs Δ : Set (ℕ × ℕ)) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  rw [Finset.mem_coe, mem_orderedColorPairs_iff] at h₁ h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Prod.ext (by omega) (by omega)

@[simp] theorem image_orderedColorPairs_eq_colorSet (Δ : ℕ) :
    (orderedColorPairs Δ).image (fun p ↦ s(p.1, p.2)) = colorSet Δ := by
  ext c; induction c using Sym2.ind with | _ i j =>
  simp only [Finset.mem_image, mem_orderedColorPairs_iff, Sym2.eq_iff, mk_mem_colorSet_iff,
    Prod.exists]
  refine ⟨?_, fun ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ ↦ ?_⟩
  · rintro ⟨a, b, ⟨ha, hab, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
  · exact if hij : i ≤ j then ⟨i, j, ⟨hi1, hij, hj2⟩, Or.inl ⟨rfl, rfl⟩⟩
      else ⟨j, i, ⟨hj1, by omega, hi2⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Multichromatic degree $d_I(s) = \sum_{c \in I} d_c(s)$ for a color subset `I`. -/
def multiChromaticDeg (I : Finset (Sym2 ℕ)) (s : StubStar) : ℕ :=
  ∑ c ∈ I, Sym2.lift ⟨chromaticDeg, chromaticDeg_comm⟩ c s
theorem multiChromaticDeg_def (I : Finset (Sym2 ℕ)) (s : StubStar) :
    multiChromaticDeg I s = ∑ c ∈ I, Sym2.lift ⟨chromaticDeg, chromaticDeg_comm⟩ c s := (rfl)
@[simp] theorem multiChromaticDeg_empty (s : StubStar) : multiChromaticDeg ∅ s = 0 := (rfl)
@[simp] theorem multiChromaticDeg_singleton (i j : ℕ) (s : StubStar) :
    multiChromaticDeg {s(i, j)} s = chromaticDeg i j s := by simp [multiChromaticDeg_def]

/-- Summing `chromaticDeg` over `colorSet Δ` recovers `s.degree` when `s.degree ≤ Δ` and labels
are `≤ Δ`. -/
theorem sum_chromaticDeg_eq_degree {Δ : ℕ} {s : StubStar} (hdeg : s.degree ≤ Δ)
    (hlab : ∀ x ∈ s.labels, x ≤ Δ) : multiChromaticDeg (colorSet Δ) s = s.degree := by
  by_cases hd0 : s.degree = 0
  · rw [multiChromaticDeg_def, hd0]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    induction c using Sym2.ind with | _ i j =>
    rw [mk_mem_colorSet_iff] at hc
    exact chromaticDeg_of_ne_of_ne (by omega) (by omega)
  · have himg : (Finset.Icc 1 Δ).image (fun j ↦ s(s.degree, j)) ⊆ colorSet Δ := fun c hc ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact mk_mem_colorSet_iff.mpr ⟨⟨by omega, hdeg⟩, Finset.mem_Icc.mp hj⟩
    rw [multiChromaticDeg_def, ← Finset.sum_subset himg]
    · rw [Finset.sum_image]
      · simp_rw [Sym2.lift_mk, chromaticDeg_of_degree_eq_left rfl]
        exact s.sum_count_eq_degree hlab
      · intro j₁ _ j₂ _ heq
        exact (Sym2.eq_iff.mp heq).elim And.right fun h ↦ h.2.trans h.1
    · intro c hc hnot
      induction c using Sym2.ind with | _ i j =>
      rw [mk_mem_colorSet_iff] at hc
      rw [Sym2.lift_mk]
      refine chromaticDeg_of_ne_of_ne (fun hi ↦ hnot ?_) (fun hj ↦ hnot ?_)
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hc.2, by rw [hi]⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr hc.1, by rw [hj, Sym2.eq_swap]⟩

/-- Ordered-pair version of `sum_chromaticDeg_eq_degree`. -/
theorem sum_orderedColorPairs_chromaticDeg_eq_degree {Δ : ℕ} {s : StubStar}
    (hdeg : s.degree ≤ Δ) (hlab : ∀ x ∈ s.labels, x ≤ Δ) :
    ∑ p ∈ orderedColorPairs Δ, chromaticDeg p.1 p.2 s = s.degree := by
  rw [← sum_chromaticDeg_eq_degree hdeg hlab, multiChromaticDeg_def,
    ← image_orderedColorPairs_eq_colorSet, Finset.sum_image (injOn_orderedColorPairs Δ)]
  simp

/-- Multichromatic degree sequence $D_I(\mathcal{S})$ of an ensemble `S`. -/
def multiChromaticDegSeq {V : Type*} (I : Finset (Sym2 ℕ)) (S : V → StubStar) (v : V) : ℕ :=
  multiChromaticDeg I (S v)
@[simp, grind =] theorem multiChromaticDegSeq_apply {V : Type*} (I : Finset (Sym2 ℕ))
    (S : V → StubStar) (v : V) : multiChromaticDegSeq I S v = multiChromaticDeg I (S v) := (rfl)

/-- Color-induced subgraph `G[I]` keeping edges of `G` with endpoint-degree color in `I`. -/
def colorInducedSubgraph {V : Type*} (G : SimpleGraph V) (I : Finset (Sym2 ℕ)) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ s((G.neighborSet u).ncard, (G.neighborSet v).ncard) ∈ I
  symm := ⟨fun _ _ ⟨hadj, hmem⟩ ↦ ⟨hadj.symm, Sym2.eq_swap ▸ hmem⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩

@[simp, grind =] theorem colorInducedSubgraph_adj {V : Type*} (G : SimpleGraph V)
    (I : Finset (Sym2 ℕ)) (u v : V) : (colorInducedSubgraph G I).Adj u v ↔
      G.Adj u v ∧ s((G.neighborSet u).ncard, (G.neighborSet v).ncard) ∈ I := Iff.rfl

theorem colorInducedSubgraph_le {V : Type*} (G : SimpleGraph V) (I : Finset (Sym2 ℕ)) :
    colorInducedSubgraph G I ≤ G := fun _ _ h ↦ h.1

@[simp] theorem colorInducedSubgraph_singleton {V : Type*} (G : SimpleGraph V) (i j : ℕ) :
    colorInducedSubgraph G {s(i, j)} = monoSimpleSubgraph G i j := by ext u v; simp

/-- In any simple-graph realization `G` of `S`, vertex degrees in `monoSimpleSubgraph G i j` equal
`chromaticDeg i j (S v)`. -/
theorem simpleDeg_monoSimpleSubgraph_of_realization {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) (i j : ℕ) (v : V) :
    ((monoSimpleSubgraph G i j).neighborSet v).ncard = chromaticDeg i j (S v) := by
  have hcount : ∀ k : ℕ, {w : V | G.Adj v w ∧ (S w).degree = k}.ncard = (S v).count k := fun k ↦ by
    have hc := congrArg (Multiset.count k) (hG v)
    rw [← StubStar.count_def, simpleStubLabels_def, Multiset.count_map] at hc
    rw [← hc, ← Finset.filter_val, ← Finset.card_def,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext w
    simp [SimpleGraph.mem_neighborSet, hG.ncard_neighborSet_eq, eq_comm]
  have hset : (monoSimpleSubgraph G i j).neighborSet v =
      {w : V | G.Adj v w ∧ (((S v).degree = i ∧ (S w).degree = j) ∨
        ((S v).degree = j ∧ (S w).degree = i))} := by
    ext w; simp [SimpleGraph.mem_neighborSet, hG.ncard_neighborSet_eq]
  rw [hset, chromaticDeg_def]
  by_cases hi : (S v).degree = i
  · simp only [hi, ↓reduceIte, ← hcount j]
    exact congrArg Set.ncard (Set.ext fun w ↦ by grind)
  · simp only [hi, ↓reduceIte]
    by_cases hj : (S v).degree = j
    · simp only [hj, ↓reduceIte, ← hcount i]
      exact congrArg Set.ncard (Set.ext fun w ↦ by grind)
    · simp [hj]

/-- In any simple-graph realization `G` of `S`, vertex degrees in `colorInducedSubgraph G I` equal
`multiChromaticDegSeq I S v`. -/
theorem simpleDeg_colorInducedSubgraph_of_realization {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) (I : Finset (Sym2 ℕ)) (v : V) :
    ((colorInducedSubgraph G I).neighborSet v).ncard = multiChromaticDegSeq I S v := by
  have hdecomp : (colorInducedSubgraph G I).neighborSet v =
      ⋃ c ∈ I, (colorInducedSubgraph G {c}).neighborSet v := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  rw [hdecomp, ncard_biUnion_finset _ _
    (fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun w hw1 hw2 ↦ hne <| by
      simp only [SimpleGraph.mem_neighborSet, colorInducedSubgraph_adj,
        Finset.mem_singleton] at hw1 hw2
      exact hw1.2.symm.trans hw2.2)
    (fun _ _ ↦ Set.toFinite _), multiChromaticDegSeq_apply, multiChromaticDeg_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  induction c using Sym2.ind with | _ i j =>
  rw [colorInducedSubgraph_singleton, Sym2.lift_mk,
    simpleDeg_monoSimpleSubgraph_of_realization hG i j v]

end PartitionsAndStubStars

/-! ### 5. Integer Programming Feasibility Problems and Min/Max Gate Linearizations -/

section IntegerProgramming

/-- A formal linear inequality $\sum_v a_v x_v \le b$ over integer variables indexed by `Var`. -/
@[ext] structure LinearInequality (Var : Type*) where
  /-- Integer coefficient vector. -/
  coeff : Var → ℤ
  /-- Right-hand side integer bound. -/
  rhs : ℤ

/-- Satisfaction of a `LinearInequality Var` by an integer assignment `x : Var → ℤ`. -/
def LinearInequality.SatisfiedBy {Var : Type*} [Fintype Var] (c : LinearInequality Var)
    (x : Var → ℤ) : Prop := ∑ v : Var, c.coeff v * x v ≤ c.rhs
theorem LinearInequality.satisfiedBy_def {Var : Type*} [Fintype Var] (c : LinearInequality Var)
    (x : Var → ℤ) : c.SatisfiedBy x = (∑ v : Var, c.coeff v * x v ≤ c.rhs) := (rfl)
@[grind =] theorem LinearInequality.satisfiedBy_iff {Var : Type*} [Fintype Var]
    {c : LinearInequality Var} {x : Var → ℤ} :
    c.SatisfiedBy x ↔ ∑ v : Var, c.coeff v * x v ≤ c.rhs := Iff.rfl
@[simp, grind =] theorem LinearInequality.mk_satisfiedBy_iff {Var : Type*} [Fintype Var]
    (coeff : Var → ℤ) (rhs : ℤ) (x : Var → ℤ) :
    (LinearInequality.mk coeff rhs).SatisfiedBy x ↔ ∑ v : Var, coeff v * x v ≤ rhs := Iff.rfl

/-- An integer programming feasibility problem $(\mathcal{X}, \mathcal{L})$ over `Var`. -/
structure IPFeasibilityProblem (Var : Type*) where
  /-- Finite system of linear inequalities. -/
  constraints : List (LinearInequality Var)

/-- `x : Var → ℤ` satisfies every inequality in `P`. -/
def IPFeasibilityProblem.SatisfiedBy {Var : Type*} [Fintype Var] (P : IPFeasibilityProblem Var)
    (x : Var → ℤ) : Prop := ∀ c ∈ P.constraints, c.SatisfiedBy x
@[simp, grind =] theorem IPFeasibilityProblem.satisfiedBy_iff {Var : Type*} [Fintype Var]
    {P : IPFeasibilityProblem Var} {x : Var → ℤ} :
    P.SatisfiedBy x ↔ ∀ c ∈ P.constraints, c.SatisfiedBy x := Iff.rfl

/-- Feasibility of `P`: existence of an integer assignment `x : Var → ℤ` satisfying `P`. -/
def IPFeasibilityProblem.IsFeasible {Var : Type*} [Fintype Var]
    (P : IPFeasibilityProblem Var) : Prop := ∃ x : Var → ℤ, ∀ c ∈ P.constraints, c.SatisfiedBy x
theorem IPFeasibilityProblem.isFeasible_def {Var : Type*} [Fintype Var]
    (P : IPFeasibilityProblem Var) :
    P.IsFeasible = ∃ x : Var → ℤ, ∀ c ∈ P.constraints, c.SatisfiedBy x := (rfl)
@[simp, grind =] theorem IPFeasibilityProblem.isFeasible_iff {Var : Type*} [Fintype Var]
    {P : IPFeasibilityProblem Var} :
    P.IsFeasible ↔ ∃ x : Var → ℤ, ∀ c ∈ P.constraints, c.SatisfiedBy x := Iff.rfl

/-- Pair of linear inequalities encoding the linear equation $\sum_v a_v x_v = b$. -/
def linearEqConstraints {Var : Type*} (coeff : Var → ℤ) (rhs : ℤ) :
    List (LinearInequality Var) := [⟨coeff, rhs⟩, ⟨fun v ↦ -coeff v, -rhs⟩]

@[simp] theorem forall_mem_linearEqConstraints_iff {Var : Type*} [Fintype Var] (coeff : Var → ℤ)
    (rhs : ℤ) (x : Var → ℤ) :
    (∀ c ∈ linearEqConstraints coeff rhs, c.SatisfiedBy x) ↔ ∑ v : Var, coeff v * x v = rhs := by
  simp only [linearEqConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, LinearInequality.satisfiedBy_iff, neg_mul, Finset.sum_neg_distrib]; omega

/-- An affine integer expression $\sum_v a_v x_v + c$ over `Var` for modular IP construction. -/
@[ext] structure AffineExpr (Var : Type*) where
  /-- Linear coefficients. -/
  coeff : Var → ℤ
  /-- Constant offset. -/
  const : ℤ

namespace AffineExpr

/-- Evaluate an `AffineExpr Var` at `x : Var → ℤ`. -/
def eval {Var : Type*} [Fintype Var] (e : AffineExpr Var) (x : Var → ℤ) : ℤ :=
  ∑ v : Var, e.coeff v * x v + e.const
@[simp, grind =] theorem eval_mk {Var : Type*} [Fintype Var] (coeff : Var → ℤ) (const : ℤ)
    (x : Var → ℤ) : (AffineExpr.mk coeff const).eval x = ∑ v : Var, coeff v * x v + const := (rfl)

/-- Constant affine expression. -/
def ofConst (Var : Type*) (c : ℤ) : AffineExpr Var := ⟨0, c⟩
@[simp] theorem eval_ofConst {Var : Type*} [Fintype Var] (c : ℤ) (x : Var → ℤ) :
    (ofConst Var c).eval x = c := by simp [ofConst, eval]

/-- Coordinate variable `u : Var` as an `AffineExpr Var`. -/
def ofVar {Var : Type*} [DecidableEq Var] (u : Var) : AffineExpr Var :=
  ⟨fun v ↦ if v = u then 1 else 0, 0⟩
@[simp] theorem eval_ofVar {Var : Type*} [Fintype Var] [DecidableEq Var] (u : Var) (x : Var → ℤ) :
    (ofVar u).eval x = x u := by simp [ofVar, eval]

/-- Linear inequality encoding `e₁.eval x ≤ e₂.eval x`. -/
def leConstraint {Var : Type*} (e₁ e₂ : AffineExpr Var) : LinearInequality Var :=
  ⟨fun v ↦ e₁.coeff v - e₂.coeff v, e₂.const - e₁.const⟩
@[simp] theorem satisfiedBy_leConstraint {Var : Type*} [Fintype Var] (e₁ e₂ : AffineExpr Var)
    (x : Var → ℤ) : (e₁.leConstraint e₂).SatisfiedBy x ↔ e₁.eval x ≤ e₂.eval x := by
  simp only [leConstraint, LinearInequality.satisfiedBy_iff, eval, sub_mul, Finset.sum_sub_distrib]
  omega

/-- Two-inequality list encoding `e₁.eval x = e₂.eval x`. -/
def eqConstraints {Var : Type*} (e₁ e₂ : AffineExpr Var) : List (LinearInequality Var) :=
  [e₁.leConstraint e₂, e₂.leConstraint e₁]
@[simp] theorem forall_mem_eqConstraints_iff {Var : Type*} [Fintype Var] (e₁ e₂ : AffineExpr Var)
    (x : Var → ℤ) :
    (∀ c ∈ e₁.eqConstraints e₂, c.SatisfiedBy x) ↔ e₁.eval x = e₂.eval x := by
  simp only [eqConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, satisfiedBy_leConstraint]; omega

end AffineExpr

/-- The 6-inequality integer system for `z = min x y` with binary selector `b`. -/
def IsMinGateSolution (x y M z b : ℤ) : Prop :=
  z ≤ x ∧ z ≤ y ∧ x - M * b ≤ z ∧ y - M * (1 - b) ≤ z ∧ 0 ≤ b ∧ b ≤ 1
theorem isMinGateSolution_def (x y M z b : ℤ) : IsMinGateSolution x y M z b =
    (z ≤ x ∧ z ≤ y ∧ x - M * b ≤ z ∧ y - M * (1 - b) ≤ z ∧ 0 ≤ b ∧ b ≤ 1) := (rfl)
@[simp, grind =] theorem isMinGateSolution_iff {x y M z b : ℤ} : IsMinGateSolution x y M z b ↔
    z ≤ x ∧ z ≤ y ∧ x - M * b ≤ z ∧ y - M * (1 - b) ≤ z ∧ 0 ≤ b ∧ b ≤ 1 := Iff.rfl

/-- Every integer solution `(z, b)` of `IsMinGateSolution x y M z b` has `b = 0 ∨ b = 1`. -/
theorem IsMinGateSolution.b_eq_zero_or_one {x y M z b : ℤ}
    (h : IsMinGateSolution x y M z b) : b = 0 ∨ b = 1 := by
  rcases h with ⟨_, _, _, _, hb0, hb1⟩; omega

/-- Every integer solution `(z, b)` of `IsMinGateSolution x y M z b` forces `z = min x y`. -/
theorem IsMinGateSolution.eq_min {x y M z b : ℤ} (h : IsMinGateSolution x y M z b) :
    z = min x y := by
  rcases h.b_eq_zero_or_one with rfl | rfl <;>
    (rcases h with ⟨h1, h2, h3, h4, _, _⟩; simp at h3 h4; omega)

/-- The integer solution set of `IsMinGateSolution x y M` is finite. -/
theorem finite_isMinGateSolution (x y M : ℤ) :
    {p : ℤ × ℤ | IsMinGateSolution x y M p.1 p.2}.Finite := by
  refine (({(min x y, (0 : ℤ)), (min x y, 1)} : Finset (ℤ × ℤ)).finite_toSet).subset ?_
  rintro ⟨z, b⟩ (h : IsMinGateSolution x y M z b)
  exact h.b_eq_zero_or_one.elim (fun hb ↦ by simp [h.eq_min, hb])
    (fun hb ↦ by simp [h.eq_min, hb])

/-- `IsMinGateSolution x y M` has at most two integer solutions `(z, b)`. -/
theorem ncard_isMinGateSolution_le_two (x y M : ℤ) :
    {p : ℤ × ℤ | IsMinGateSolution x y M p.1 p.2}.ncard ≤ 2 := by
  have hsub : {p : ℤ × ℤ | IsMinGateSolution x y M p.1 p.2} ⊆
      ({(min x y, (0 : ℤ)), (min x y, 1)} : Set (ℤ × ℤ)) := fun ⟨_, _⟩ h ↦
    h.b_eq_zero_or_one.elim (fun hb ↦ Or.inl (Prod.ext h.eq_min hb))
      (fun hb ↦ Or.inr (Prod.ext h.eq_min hb))
  exact (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
    ((Set.ncard_insert_le _ _).trans (by simp))

/-- When `|x - y| ≤ M`, `IsMinGateSolution x y M (min x y) b` admits an integer witness `b`. -/
theorem exists_isMinGateSolution {x y M : ℤ} (hM : |x - y| ≤ M) :
    ∃ b : ℤ, IsMinGateSolution x y M (min x y) b := by
  obtain ⟨_, _⟩ := abs_le.mp hM
  by_cases hxy : x ≤ y
  · exact ⟨0, by simp [IsMinGateSolution, min_eq_left hxy]; omega⟩
  · exact ⟨1, by simp [IsMinGateSolution, min_eq_right (le_of_not_ge hxy)]; omega⟩

/-- Complete characterization of the `min`-gate linear inequality system under `|x - y| ≤ M`. -/
theorem isMinGateSolution_characterization {x y M : ℤ} (hM : |x - y| ≤ M) :
    (∃ b : ℤ, IsMinGateSolution x y M (min x y) b) ∧
      {p : ℤ × ℤ | IsMinGateSolution x y M p.1 p.2}.Finite ∧
      {p : ℤ × ℤ | IsMinGateSolution x y M p.1 p.2}.ncard ≤ 2 ∧
      ∀ z b : ℤ, IsMinGateSolution x y M z b → z = min x y ∧ (b = 0 ∨ b = 1) :=
  ⟨exists_isMinGateSolution hM, finite_isMinGateSolution x y M,
    ncard_isMinGateSolution_le_two x y M, fun _ _ h ↦ ⟨h.eq_min, h.b_eq_zero_or_one⟩⟩

/-- The 6-inequality integer system for `z = max x y` with binary selector `b`. -/
def IsMaxGateSolution (x y M z b : ℤ) : Prop :=
  x ≤ z ∧ y ≤ z ∧ z ≤ x + M * b ∧ z ≤ y + M * (1 - b) ∧ 0 ≤ b ∧ b ≤ 1
theorem isMaxGateSolution_def (x y M z b : ℤ) : IsMaxGateSolution x y M z b =
    (x ≤ z ∧ y ≤ z ∧ z ≤ x + M * b ∧ z ≤ y + M * (1 - b) ∧ 0 ≤ b ∧ b ≤ 1) := (rfl)
@[simp, grind =] theorem isMaxGateSolution_iff {x y M z b : ℤ} : IsMaxGateSolution x y M z b ↔
    x ≤ z ∧ y ≤ z ∧ z ≤ x + M * b ∧ z ≤ y + M * (1 - b) ∧ 0 ≤ b ∧ b ≤ 1 := Iff.rfl

/-- Every integer solution `(z, b)` of `IsMaxGateSolution x y M z b` has `b = 0 ∨ b = 1`. -/
theorem IsMaxGateSolution.b_eq_zero_or_one {x y M z b : ℤ}
    (h : IsMaxGateSolution x y M z b) : b = 0 ∨ b = 1 := by
  rcases h with ⟨_, _, _, _, hb0, hb1⟩; omega

/-- Every integer solution `(z, b)` of `IsMaxGateSolution x y M z b` forces `z = max x y`. -/
theorem IsMaxGateSolution.eq_max {x y M z b : ℤ} (h : IsMaxGateSolution x y M z b) :
    z = max x y := by
  rcases h.b_eq_zero_or_one with rfl | rfl <;>
    (rcases h with ⟨h1, h2, h3, h4, _, _⟩; simp at h3 h4; omega)

/-- The integer solution set of `IsMaxGateSolution x y M` is finite. -/
theorem finite_isMaxGateSolution (x y M : ℤ) :
    {p : ℤ × ℤ | IsMaxGateSolution x y M p.1 p.2}.Finite := by
  refine (({(max x y, (0 : ℤ)), (max x y, 1)} : Finset (ℤ × ℤ)).finite_toSet).subset ?_
  rintro ⟨z, b⟩ (h : IsMaxGateSolution x y M z b)
  exact h.b_eq_zero_or_one.elim (fun hb ↦ by simp [h.eq_max, hb])
    (fun hb ↦ by simp [h.eq_max, hb])

/-- `IsMaxGateSolution x y M` has at most two integer solutions `(z, b)`. -/
theorem ncard_isMaxGateSolution_le_two (x y M : ℤ) :
    {p : ℤ × ℤ | IsMaxGateSolution x y M p.1 p.2}.ncard ≤ 2 := by
  have hsub : {p : ℤ × ℤ | IsMaxGateSolution x y M p.1 p.2} ⊆
      ({(max x y, (0 : ℤ)), (max x y, 1)} : Set (ℤ × ℤ)) := fun ⟨_, _⟩ h ↦
    h.b_eq_zero_or_one.elim (fun hb ↦ Or.inl (Prod.ext h.eq_max hb))
      (fun hb ↦ Or.inr (Prod.ext h.eq_max hb))
  exact (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
    ((Set.ncard_insert_le _ _).trans (by simp))

/-- When `|x - y| ≤ M`, `IsMaxGateSolution x y M (max x y) b` admits an integer witness `b`. -/
theorem exists_isMaxGateSolution {x y M : ℤ} (hM : |x - y| ≤ M) :
    ∃ b : ℤ, IsMaxGateSolution x y M (max x y) b := by
  obtain ⟨_, _⟩ := abs_le.mp hM
  by_cases hxy : x ≤ y
  · exact ⟨1, by simp [IsMaxGateSolution, max_eq_right hxy]; omega⟩
  · exact ⟨0, by simp [IsMaxGateSolution, max_eq_left (le_of_not_ge hxy)]; omega⟩

/-- Complete characterization of the `max`-gate linear inequality system under `|x - y| ≤ M`. -/
theorem isMaxGateSolution_characterization {x y M : ℤ} (hM : |x - y| ≤ M) :
    (∃ b : ℤ, IsMaxGateSolution x y M (max x y) b) ∧
      {p : ℤ × ℤ | IsMaxGateSolution x y M p.1 p.2}.Finite ∧
      {p : ℤ × ℤ | IsMaxGateSolution x y M p.1 p.2}.ncard ≤ 2 ∧
      ∀ z b : ℤ, IsMaxGateSolution x y M z b → z = max x y ∧ (b = 0 ∨ b = 1) :=
  ⟨exists_isMaxGateSolution hM, finite_isMaxGateSolution x y M,
    ncard_isMaxGateSolution_le_two x y M, fun _ _ h ↦ ⟨h.eq_max, h.b_eq_zero_or_one⟩⟩

/-- Six `LinearInequality Var` constraints encoding `IsMinGateSolution` inside an IP. -/
def minGateConstraints {Var : Type*} [DecidableEq Var] (eX eY : AffineExpr Var) (M : ℤ)
    (zVar bVar : Var) : List (LinearInequality Var) :=
  [ (AffineExpr.ofVar zVar).leConstraint eX,
    (AffineExpr.ofVar zVar).leConstraint eY,
    (AffineExpr.mk (fun v ↦ eX.coeff v - if v = bVar then M else 0) eX.const).leConstraint
      (AffineExpr.ofVar zVar),
    (AffineExpr.mk (fun v ↦ eY.coeff v + if v = bVar then M else 0) (eY.const - M)).leConstraint
      (AffineExpr.ofVar zVar),
    (AffineExpr.ofConst Var 0).leConstraint (AffineExpr.ofVar bVar),
    (AffineExpr.ofVar bVar).leConstraint (AffineExpr.ofConst Var 1) ]

@[simp] theorem length_minGateConstraints {Var : Type*} [DecidableEq Var] (eX eY : AffineExpr Var)
    (M : ℤ) (zVar bVar : Var) : (minGateConstraints eX eY M zVar bVar).length = 6 := (rfl)

@[simp] theorem forall_mem_minGateConstraints_iff {Var : Type*} [Fintype Var] [DecidableEq Var]
    (eX eY : AffineExpr Var) (M : ℤ) (zVar bVar : Var) (x : Var → ℤ) :
    (∀ c ∈ minGateConstraints eX eY M zVar bVar, c.SatisfiedBy x) ↔
      IsMinGateSolution (eX.eval x) (eY.eval x) M (x zVar) (x bVar) := by
  simp only [minGateConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineExpr.satisfiedBy_leConstraint, AffineExpr.eval_ofVar, AffineExpr.eval_ofConst,
    AffineExpr.eval_mk, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, IsMinGateSolution]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show eX.eval x = ∑ v, eX.coeff v * x v + eX.const from rfl,
    show eY.eval x = ∑ v, eY.coeff v * x v + eY.const from rfl,
    show M * (1 - x bVar) = M - M * x bVar by ring]
  omega

/-- Six `LinearInequality Var` constraints encoding `IsMaxGateSolution` inside an IP. -/
def maxGateConstraints {Var : Type*} [DecidableEq Var] (eX eY : AffineExpr Var) (M : ℤ)
    (zVar bVar : Var) : List (LinearInequality Var) :=
  [ eX.leConstraint (AffineExpr.ofVar zVar),
    eY.leConstraint (AffineExpr.ofVar zVar),
    (AffineExpr.ofVar zVar).leConstraint
      (AffineExpr.mk (fun v ↦ eX.coeff v + if v = bVar then M else 0) eX.const),
    (AffineExpr.ofVar zVar).leConstraint
      (AffineExpr.mk (fun v ↦ eY.coeff v - if v = bVar then M else 0) (eY.const + M)),
    (AffineExpr.ofConst Var 0).leConstraint (AffineExpr.ofVar bVar),
    (AffineExpr.ofVar bVar).leConstraint (AffineExpr.ofConst Var 1) ]

@[simp] theorem length_maxGateConstraints {Var : Type*} [DecidableEq Var] (eX eY : AffineExpr Var)
    (M : ℤ) (zVar bVar : Var) : (maxGateConstraints eX eY M zVar bVar).length = 6 := (rfl)

@[simp] theorem forall_mem_maxGateConstraints_iff {Var : Type*} [Fintype Var] [DecidableEq Var]
    (eX eY : AffineExpr Var) (M : ℤ) (zVar bVar : Var) (x : Var → ℤ) :
    (∀ c ∈ maxGateConstraints eX eY M zVar bVar, c.SatisfiedBy x) ↔
      IsMaxGateSolution (eX.eval x) (eY.eval x) M (x zVar) (x bVar) := by
  simp only [maxGateConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineExpr.satisfiedBy_leConstraint, AffineExpr.eval_ofVar, AffineExpr.eval_ofConst,
    AffineExpr.eval_mk, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, IsMaxGateSolution]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show eX.eval x = ∑ v, eX.coeff v * x v + eX.const from rfl,
    show eY.eval x = ∑ v, eY.coeff v * x v + eY.const from rfl,
    show M * (1 - x bVar) = M - M * x bVar by ring]
  omega

end IntegerProgramming

end Papers.arxiv_2109_12993
