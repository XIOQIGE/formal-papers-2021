module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Tactic.FinCases

/-!
# Edge Partitions of Simple and Complete Graphs

Ordered `k`-edge partitions of simple graphs, equivalence with `Fin k`-valued edge labelings,
homogeneity and cycle-freeness predicates, vertex and color permutation group actions, the
distinguished `d`-partition of $K_{2d}$, acyclicity-cardinality tree criteria, and explicit
$K_4$ examples, proved under standard Lean axioms.

## Main declarations

- `EdgePartition`, `EdgePartition.toEdgeLabeling`, `EdgePartition.ofEdgeLabeling`,
  `edgePartitionEquivEdgeLabeling`, `EdgePartition.sum_card_edgeFinset_comp`.
- `EdgePartition.IsHomogeneous`, `EdgePartition.IsCycleFree`, `HomCycleFreePartition`.
- `EdgePartition.permVertex`, `EdgePartition.permVertexTop`, `EdgePartition.permColor`, scoped
  `MulAction`s in `VertexAction` and `ColorAction`, and product `MulAction` instances.
- `distinguishedColor`, `distinguishedPartitionBase`, `distinguishedPartition`.
- `connected_of_isAcyclic_ncard_edgeSet`, `isTree_of_isAcyclic_ncard_edgeSet`,
  `not_isAcyclic_of_ncard_edgeSet_ge`, `exists_isCycle_of_ncard_edgeSet_eq`,
  `HomCycleFreePartition.comp_ncard_edgeSet`, `HomCycleFreePartition.comp_isTree`.
- `exampleK4Part1`, `exampleK4Part2`, `exampleK4Part3`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`):
- Section 1.2, Definition 1.9 (`main.tex` lines 392–397): `EdgePartition`,
  `EdgePartition.IsHomogeneous`, `EdgePartition.IsCycleFree`, `HomCycleFreePartition`.
- Section 1.2, Example 1.10 (`expar`, `main.tex` lines 399–403, Figures 1–3): `exampleK4Part1`,
  `exampleK4Part2`, `exampleK4Part3`.
- Section 1.2, Lemma 1.11 (`lemmagraph`, `main.tex` lines 498–501):
  `connected_of_isAcyclic_ncard_edgeSet`, `isTree_of_isAcyclic_ncard_edgeSet`,
  `not_isAcyclic_of_ncard_edgeSet_ge`, `exists_isCycle_of_ncard_edgeSet_eq`.
- Section 2 (`main.tex` lines 615–687): `distinguishedColor`, `distinguishedPartitionBase`,
  `distinguishedPartition`.
- Section 3.1 (`main.tex` lines 989–1004): `edgePartitionEquivEdgeLabeling`.
- Section 3.2, Remark 3.6 (`main.tex` lines 1285–1287):
  `HomCycleFreePartition.comp_ncard_edgeSet`, `HomCycleFreePartition.comp_connected`,
  `HomCycleFreePartition.comp_isTree`.
- Section 5.1 (`main.tex` lines 2003–2010): `EdgePartition.permVertexTop`,
  `EdgePartition.permColor`, and product `MulAction` instances.
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset

section CarrierAndLabeling

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- An ordered `k`-edge partition of a simple graph `G`: a `k`-tuple of pairwise edge-disjoint
spanning subgraphs of `G` whose supremum is `G`. -/
@[ext]
structure EdgePartition {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- The `i`-th subgraph component of the partition. -/
  comp : Fin k → SimpleGraph V
  /-- Each component is a subgraph of `G`. -/
  comp_le : ∀ i, comp i ≤ G
  /-- Distinct components are edge-disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (comp i) (comp j)
  /-- The union (supremum) of all components is `G`. -/
  iSup_comp : ⨆ i, comp i = G

namespace EdgePartition

theorem ext_adj {P Q : EdgePartition G k}
    (h : ∀ i u v, (P.comp i).Adj u v ↔ (Q.comp i).Adj u v) : P = Q := by
  ext i u v; exact h i u v

theorem exists_comp_adj (P : EdgePartition G k) {u v : V} (h : G.Adj u v) :
    ∃ i, (P.comp i).Adj u v :=
  iSup_adj.mp (P.iSup_comp.symm ▸ h)

theorem comp_adj_eq_of_adj (P : EdgePartition G k) {u v : V} {i j : Fin k}
    (hi : (P.comp i).Adj u v) (hj : (P.comp j).Adj u v) : i = j := by
  by_contra hne
  exact SimpleGraph.disjoint_left.mp (P.pairwise_disjoint hne) u v hi hj

theorem exists_mem_comp_edgeSet (P : EdgePartition G k) (e : G.edgeSet) :
    ∃ i, e.1 ∈ (P.comp i).edgeSet := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf u v => exact P.exists_comp_adj he

private lemma unique_mem_comp_edgeSet (P : EdgePartition G k) {e : Sym2 V} {i j : Fin k}
    (hi : e ∈ (P.comp i).edgeSet) (hj : e ∈ (P.comp j).edgeSet) : i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (P.pairwise_disjoint hne)) hi hj

/-- The `Fin k`-valued edge labeling associated to a `k`-edge partition `P` of `G`. -/
noncomputable def toEdgeLabeling (P : EdgePartition G k) : G.EdgeLabeling (Fin k) :=
  fun e ↦ Classical.choose (exists_mem_comp_edgeSet P e)

theorem toEdgeLabeling_def (P : EdgePartition G k) (e : G.edgeSet) :
    P.toEdgeLabeling e = Classical.choose (exists_mem_comp_edgeSet P e) := by rfl

theorem comp_toEdgeLabeling_mem (P : EdgePartition G k) (e : G.edgeSet) :
    e.1 ∈ (P.comp (P.toEdgeLabeling e)).edgeSet := by
  exact Classical.choose_spec (exists_mem_comp_edgeSet P e)

@[simp] theorem toEdgeLabeling_eq_iff (P : EdgePartition G k) (e : G.edgeSet) (i : Fin k) :
    P.toEdgeLabeling e = i ↔ e.1 ∈ (P.comp i).edgeSet :=
  ⟨fun h ↦ h ▸ P.comp_toEdgeLabeling_mem e,
   fun hi ↦ unique_mem_comp_edgeSet P (P.comp_toEdgeLabeling_mem e) hi⟩

@[simp] theorem toEdgeLabeling_get (P : EdgePartition G k) {u v : V} (h : G.Adj u v) (i : Fin k) :
    P.toEdgeLabeling.get u v h = i ↔ (P.comp i).Adj u v := by
  rw [EdgeLabeling.get_eq, toEdgeLabeling_eq_iff, mem_edgeSet]

theorem comp_toEdgeLabeling_get (P : EdgePartition G k) {u v : V} (h : G.Adj u v) :
    (P.comp (P.toEdgeLabeling.get u v h)).Adj u v :=
  (P.toEdgeLabeling_get h _).mp rfl

/-- The `k`-edge partition of `G` induced by a `Fin k`-valued edge labeling `C`. -/
def ofEdgeLabeling (C : G.EdgeLabeling (Fin k)) : EdgePartition G k where
  comp := C.labelGraph
  comp_le _ := C.labelGraph_le
  pairwise_disjoint := EdgeLabeling.pairwise_disjoint_labelGraph
  iSup_comp := C.iSup_labelGraph

theorem ofEdgeLabeling_def (C : G.EdgeLabeling (Fin k)) :
    ofEdgeLabeling C = ⟨C.labelGraph, fun _ ↦ C.labelGraph_le,
      EdgeLabeling.pairwise_disjoint_labelGraph, C.iSup_labelGraph⟩ := by rfl

@[simp] theorem comp_ofEdgeLabeling (C : G.EdgeLabeling (Fin k)) (i : Fin k) :
    (ofEdgeLabeling C).comp i = C.labelGraph i := by rfl

@[simp] theorem toEdgeLabeling_ofEdgeLabeling (C : G.EdgeLabeling (Fin k)) :
    (ofEdgeLabeling C).toEdgeLabeling = C := by
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  rw [toEdgeLabeling_get, comp_ofEdgeLabeling, EdgeLabeling.labelGraph_adj]
  exact ⟨h, rfl⟩

@[simp] theorem labelGraph_toEdgeLabeling (P : EdgePartition G k) (i : Fin k) :
    P.toEdgeLabeling.labelGraph i = P.comp i := by
  ext x y
  rw [EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨h, hi⟩ ↦ (P.toEdgeLabeling_get h i).mp hi,
    fun h ↦ ⟨P.comp_le i h, (P.toEdgeLabeling_get (P.comp_le i h) i).mpr h⟩⟩

@[simp] theorem ofEdgeLabeling_toEdgeLabeling (P : EdgePartition G k) :
    ofEdgeLabeling P.toEdgeLabeling = P :=
  EdgePartition.ext (funext fun i ↦ P.labelGraph_toEdgeLabeling i)

theorem sum_card_edgeFinset_comp [Fintype G.edgeSet] (P : EdgePartition G k)
    [∀ i, Fintype (P.comp i).edgeSet] :
    ∑ i : Fin k, #(P.comp i).edgeFinset = #G.edgeFinset := by
  classical
  have hbi : Finset.univ.biUnion (fun i ↦ (P.comp i).edgeFinset) = G.edgeFinset := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_edgeFinset]
    exact ⟨fun ⟨i, hi⟩ ↦ edgeSet_mono (P.comp_le i) hi,
      fun he ↦ P.exists_mem_comp_edgeSet ⟨e, he⟩⟩
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (P.comp i).edgeFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, ← Finset.disjoint_coe, coe_edgeFinset, coe_edgeFinset, disjoint_edgeSet]
    exact P.pairwise_disjoint hij
  rw [← hbi, Finset.card_biUnion hdisj]

theorem sum_ncard_edgeSet_comp [Finite V] (P : EdgePartition G k) :
    ∑ i : Fin k, (P.comp i).edgeSet.ncard = G.edgeSet.ncard := by
  have := Fintype.ofFinite V
  classical
  simp_rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact P.sum_card_edgeFinset_comp

end EdgePartition

/-- Equivalence between `k`-edge partitions of `G` and `Fin k`-valued edge labelings of `G`. -/
noncomputable def edgePartitionEquivEdgeLabeling :
    EdgePartition G k ≃ G.EdgeLabeling (Fin k) where
  toFun := EdgePartition.toEdgeLabeling
  invFun := EdgePartition.ofEdgeLabeling
  left_inv := EdgePartition.ofEdgeLabeling_toEdgeLabeling
  right_inv := EdgePartition.toEdgeLabeling_ofEdgeLabeling

@[simp] theorem edgePartitionEquivEdgeLabeling_apply (P : EdgePartition G k) :
    edgePartitionEquivEdgeLabeling P = P.toEdgeLabeling := by rfl

@[simp] theorem edgePartitionEquivEdgeLabeling_symm_apply (C : G.EdgeLabeling (Fin k)) :
    edgePartitionEquivEdgeLabeling.symm C = EdgePartition.ofEdgeLabeling C := by rfl

noncomputable instance [Fintype G.edgeSet] : Fintype (EdgePartition G k) := by
  classical exact Fintype.ofEquiv _ edgePartitionEquivEdgeLabeling.symm

noncomputable instance [Fintype G.edgeSet] : DecidableEq (EdgePartition G k) :=
  let _ : DecidableEq (G.EdgeLabeling (Fin k)) :=
    inferInstanceAs (DecidableEq (G.edgeSet → Fin k))
  fun P Q ↦ decidable_of_iff (P.toEdgeLabeling = Q.toEdgeLabeling)
    (by
      rw [← edgePartitionEquivEdgeLabeling_apply, ← edgePartitionEquivEdgeLabeling_apply]
      exact edgePartitionEquivEdgeLabeling.injective.eq_iff)

namespace EdgePartition

/-- A `k`-edge partition is homogeneous if all components have the same number of edges. -/
def IsHomogeneous (P : EdgePartition G k) : Prop :=
  ∀ i j, (P.comp i).edgeSet.ncard = (P.comp j).edgeSet.ncard

theorem isHomogeneous_def (P : EdgePartition G k) :
    P.IsHomogeneous ↔ ∀ i j, (P.comp i).edgeSet.ncard = (P.comp j).edgeSet.ncard := by rfl

theorem isHomogeneous_iff_edgeFinset_card {P : EdgePartition G k}
    [∀ i, Fintype (P.comp i).edgeSet] :
    P.IsHomogeneous ↔ ∀ i j, #(P.comp i).edgeFinset = #(P.comp j).edgeFinset := by
  simp_rw [IsHomogeneous, ← coe_edgeFinset, Set.ncard_coe_finset]

theorem isHomogeneous_iff_labelGraph_edgeFinset_card [Fintype V] [DecidableRel G.Adj]
    (P : EdgePartition G k) :
    P.IsHomogeneous ↔
      ∀ i j, #(P.toEdgeLabeling.labelGraph i).edgeFinset =
        #(P.toEdgeLabeling.labelGraph j).edgeFinset := by
  simp_rw [IsHomogeneous, ← labelGraph_toEdgeLabeling, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- A `k`-edge partition is cycle-free if every component is acyclic. -/
def IsCycleFree (P : EdgePartition G k) : Prop := ∀ i, (P.comp i).IsAcyclic

theorem isCycleFree_def (P : EdgePartition G k) :
    P.IsCycleFree ↔ ∀ i, (P.comp i).IsAcyclic := by rfl

theorem isCycleFree_iff (P : EdgePartition G k) :
    P.IsCycleFree ↔ ∀ i, (P.comp i).IsAcyclic := by rfl

end EdgePartition

/-- Homogeneous, cycle-free `k`-edge partitions of `G`. -/
abbrev HomCycleFreePartition {V : Type*} (G : SimpleGraph V) (k : ℕ) :=
  {P : EdgePartition G k // P.IsHomogeneous ∧ P.IsCycleFree}

noncomputable instance [Fintype G.edgeSet] : Fintype (HomCycleFreePartition G k) := by
  classical exact Subtype.fintype _

end CarrierAndLabeling

section GroupActions

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

namespace EdgePartition

/-- Push a `k`-edge partition of `G` forward along a vertex permutation `σ : Equiv.Perm V`. -/
def permVertex (σ : Equiv.Perm V) (P : EdgePartition G k) :
    EdgePartition (G.map σ.toEmbedding) k where
  comp i := (P.comp i).map σ.toEmbedding
  comp_le i := map_monotone σ (P.comp_le i)
  pairwise_disjoint i j hij := by
    dsimp only
    rw [SimpleGraph.disjoint_left]
    rintro a b ⟨_, u₁, v₁, h₁, rfl, rfl⟩ ⟨_, u₂, v₂, h₂, ha, hb⟩
    have hu : u₂ = u₁ := σ.injective (by simpa using ha)
    have hv : v₂ = v₁ := σ.injective (by simpa using hb)
    subst hu hv
    exact SimpleGraph.disjoint_left.mp (P.pairwise_disjoint hij) _ _ h₁ h₂
  iSup_comp := by
    ext a b
    simp only [iSup_adj, map_adj]
    exact ⟨fun ⟨i, u, v, hadj, ha, hb⟩ ↦
      ⟨u, v, P.iSup_comp ▸ iSup_adj.mpr ⟨i, hadj⟩, ha, hb⟩,
      fun ⟨u, v, hadj, ha, hb⟩ ↦
        let ⟨i, hi⟩ := P.exists_comp_adj hadj; ⟨i, u, v, hi, ha, hb⟩⟩

@[simp] theorem comp_permVertex (σ : Equiv.Perm V) (P : EdgePartition G k) (i : Fin k) :
    (P.permVertex σ).comp i = (P.comp i).map σ.toEmbedding := by rfl

@[simp] theorem permVertex_isHomogeneous (σ : Equiv.Perm V) (P : EdgePartition G k) :
    (P.permVertex σ).IsHomogeneous ↔ P.IsHomogeneous := by
  have hncard : ∀ i, ((P.comp i).map σ.toEmbedding).edgeSet.ncard = (P.comp i).edgeSet.ncard :=
    fun i ↦ by rw [edgeSet_map, Set.ncard_image_of_injective _ (EmbeddingLike.injective _)]
  simp only [IsHomogeneous, comp_permVertex, hncard]

@[simp] theorem permVertex_isCycleFree (σ : Equiv.Perm V) (P : EdgePartition G k) :
    (P.permVertex σ).IsCycleFree ↔ P.IsCycleFree := by
  have hcyc : ∀ i, ((P.comp i).map σ.toEmbedding).IsAcyclic ↔ (P.comp i).IsAcyclic :=
    fun i ↦ (Iso.map σ (P.comp i)).isAcyclic_iff.symm
  simp only [IsCycleFree, comp_permVertex, hcyc]

/-- Vertex permutation action on `k`-edge partitions of the complete graph `⊤`. -/
def permVertexTop (σ : Equiv.Perm V) (P : EdgePartition (⊤ : SimpleGraph V) k) :
    EdgePartition (⊤ : SimpleGraph V) k where
  comp i := (P.comp i).map σ.toEmbedding
  comp_le _ := le_top
  pairwise_disjoint := (P.permVertex σ).pairwise_disjoint
  iSup_comp := by
    have hmap : (⊤ : SimpleGraph V).map σ.toEmbedding = ⊤ := by
      ext a b
      simp only [map_adj, top_adj, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨u, v, huv, ha, hb⟩ ↦ by subst ha hb; exact σ.injective.ne huv,
        fun hab ↦ ⟨σ.symm a, σ.symm b, σ.symm.injective.ne hab, by simp, by simp⟩⟩
    exact (P.permVertex σ).iSup_comp.trans hmap

@[simp] theorem comp_permVertexTop (σ : Equiv.Perm V) (P : EdgePartition (⊤ : SimpleGraph V) k)
    (i : Fin k) :
    (P.permVertexTop σ).comp i = (P.comp i).map σ.toEmbedding := by rfl

@[simp] theorem permVertexTop_one (P : EdgePartition (⊤ : SimpleGraph V) k) :
    P.permVertexTop 1 = P := by ext i; simp [comp_permVertexTop]

@[simp] theorem permVertexTop_mul (σ₁ σ₂ : Equiv.Perm V)
    (P : EdgePartition (⊤ : SimpleGraph V) k) :
    P.permVertexTop (σ₁ * σ₂) = (P.permVertexTop σ₂).permVertexTop σ₁ := by
  ext i; simp [comp_permVertexTop, SimpleGraph.map_map, Equiv.Perm.coe_mul]

@[simp] theorem permVertexTop_isHomogeneous (σ : Equiv.Perm V)
    (P : EdgePartition (⊤ : SimpleGraph V) k) :
    (P.permVertexTop σ).IsHomogeneous ↔ P.IsHomogeneous := by
  simpa [IsHomogeneous] using permVertex_isHomogeneous σ P

@[simp] theorem permVertexTop_isCycleFree (σ : Equiv.Perm V)
    (P : EdgePartition (⊤ : SimpleGraph V) k) :
    (P.permVertexTop σ).IsCycleFree ↔ P.IsCycleFree := by
  simpa [IsCycleFree] using permVertex_isCycleFree σ P

@[simp] theorem permVertexTop_toEdgeLabeling (σ : Equiv.Perm V)
    (P : EdgePartition (⊤ : SimpleGraph V) k) (e : (⊤ : SimpleGraph V).edgeSet) :
    (P.permVertexTop σ).toEdgeLabeling e =
      P.toEdgeLabeling ((Iso.completeGraph σ).mapEdgeSet.symm e) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf a b =>
    rw [toEdgeLabeling_eq_iff, mem_edgeSet, comp_permVertexTop, map_adj]
    have hmem : s(σ⁻¹ a, σ⁻¹ b) ∈
        (P.comp (P.toEdgeLabeling ((Iso.completeGraph σ).mapEdgeSet.symm ⟨s(a, b), he⟩))).edgeSet :=
      P.comp_toEdgeLabeling_mem ((Iso.completeGraph σ).mapEdgeSet.symm ⟨s(a, b), he⟩)
    rw [mem_edgeSet] at hmem
    exact ⟨σ⁻¹ a, σ⁻¹ b, by simpa [Iso.completeGraph] using hmem, by simp, by simp⟩

/-- Left action of `Equiv.Perm V` on `EdgePartition (⊤ : SimpleGraph V) k` by vertex permutation,
scoped to `VertexAction` to avoid overlap with color permutation when `V = Fin k`. -/
@[instance_reducible]
def vertexMulAction : MulAction (Equiv.Perm V) (EdgePartition (⊤ : SimpleGraph V) k) where
  smul σ P := P.permVertexTop σ
  one_smul P := permVertexTop_one P
  mul_smul σ₁ σ₂ P := permVertexTop_mul σ₁ σ₂ P

/-- Permute the `k` colors of an edge partition of `G` via
`(P.permColor τ).comp i = P.comp (τ⁻¹ i)`. -/
def permColor (τ : Equiv.Perm (Fin k)) (P : EdgePartition G k) : EdgePartition G k where
  comp i := P.comp (τ⁻¹ i)
  comp_le i := P.comp_le (τ⁻¹ i)
  pairwise_disjoint i j hij := P.pairwise_disjoint (τ.symm.injective.ne hij)
  iSup_comp := by
    ext a b
    rw [iSup_adj]
    exact ⟨fun ⟨i, hi⟩ ↦ P.comp_le (τ⁻¹ i) hi,
      fun hab ↦ let ⟨i, hi⟩ := P.exists_comp_adj hab; ⟨τ i, by simpa using hi⟩⟩

@[simp] theorem comp_permColor (τ : Equiv.Perm (Fin k)) (P : EdgePartition G k) (i : Fin k) :
    (P.permColor τ).comp i = P.comp (τ⁻¹ i) := by rfl

@[simp] theorem permColor_one (P : EdgePartition G k) : P.permColor 1 = P := by
  ext i; simp [comp_permColor]

@[simp] theorem permColor_mul (τ₁ τ₂ : Equiv.Perm (Fin k)) (P : EdgePartition G k) :
    P.permColor (τ₁ * τ₂) = (P.permColor τ₂).permColor τ₁ := by
  ext i; simp [comp_permColor, mul_inv_rev]

@[simp] theorem permColor_isHomogeneous (τ : Equiv.Perm (Fin k)) (P : EdgePartition G k) :
    (P.permColor τ).IsHomogeneous ↔ P.IsHomogeneous := by
  simp only [IsHomogeneous, comp_permColor]
  exact ⟨fun h i j ↦ by simpa using h (τ i) (τ j), fun h i j ↦ h (τ⁻¹ i) (τ⁻¹ j)⟩

@[simp] theorem permColor_isCycleFree (τ : Equiv.Perm (Fin k)) (P : EdgePartition G k) :
    (P.permColor τ).IsCycleFree ↔ P.IsCycleFree := by
  simp only [IsCycleFree, comp_permColor]
  exact ⟨fun h i ↦ by simpa using h (τ i), fun h i ↦ h (τ⁻¹ i)⟩

@[simp] theorem permColor_toEdgeLabeling (τ : Equiv.Perm (Fin k)) (P : EdgePartition G k)
    (e : G.edgeSet) :
    (P.permColor τ).toEdgeLabeling e = τ (P.toEdgeLabeling e) := by
  rw [toEdgeLabeling_eq_iff, comp_permColor]
  simpa using P.comp_toEdgeLabeling_mem e

theorem permVertex_permColor (σ : Equiv.Perm V) (τ : Equiv.Perm (Fin k))
    (P : EdgePartition G k) :
    (P.permColor τ).permVertex σ = (P.permVertex σ).permColor τ := by ext i; rfl

theorem permVertexTop_permColor (σ : Equiv.Perm V) (τ : Equiv.Perm (Fin k))
    (P : EdgePartition (⊤ : SimpleGraph V) k) :
    (P.permColor τ).permVertexTop σ = (P.permVertexTop σ).permColor τ := by ext i; rfl

/-- Left action of `Equiv.Perm (Fin k)` on `EdgePartition G k` by color permutation, scoped to
`ColorAction` to avoid overlap with vertex permutation when `V = Fin k`. -/
@[instance_reducible]
def colorMulAction : MulAction (Equiv.Perm (Fin k)) (EdgePartition G k) where
  smul τ P := P.permColor τ
  one_smul P := permColor_one P
  mul_smul τ₁ τ₂ P := permColor_mul τ₁ τ₂ P

end EdgePartition

scoped[Papers.arxiv_2102_09422.VertexAction]
  attribute [instance] Papers.arxiv_2102_09422.EdgePartition.vertexMulAction

scoped[Papers.arxiv_2102_09422.ColorAction]
  attribute [instance] Papers.arxiv_2102_09422.EdgePartition.colorMulAction

instance : MulAction (Equiv.Perm V × Equiv.Perm (Fin k))
    (EdgePartition (⊤ : SimpleGraph V) k) where
  smul g P := (P.permVertexTop g.1).permColor g.2
  one_smul P := by change (P.permVertexTop 1).permColor 1 = P; simp
  mul_smul g₁ g₂ P := by
    change (P.permVertexTop (g₁.1 * g₂.1)).permColor (g₁.2 * g₂.2) =
      (((P.permVertexTop g₂.1).permColor g₂.2).permVertexTop g₁.1).permColor g₁.2
    rw [EdgePartition.permVertexTop_mul, EdgePartition.permColor_mul,
      EdgePartition.permVertexTop_permColor]

@[simp] theorem prod_smul_def (g : Equiv.Perm V × Equiv.Perm (Fin k))
    (P : EdgePartition (⊤ : SimpleGraph V) k) :
    g • P = (P.permVertexTop g.1).permColor g.2 := by rfl

instance : MulAction (Equiv.Perm V × Equiv.Perm (Fin k))
    (HomCycleFreePartition (⊤ : SimpleGraph V) k) where
  smul g P := ⟨g • P.1,
    ⟨(EdgePartition.permColor_isHomogeneous _ _).mpr
        ((EdgePartition.permVertexTop_isHomogeneous _ _).mpr P.2.1),
      (EdgePartition.permColor_isCycleFree _ _).mpr
        ((EdgePartition.permVertexTop_isCycleFree _ _).mpr P.2.2)⟩⟩
  one_smul P := Subtype.ext (MulAction.one_smul P.1)
  mul_smul g₁ g₂ P := Subtype.ext (mul_smul g₁ g₂ P.1)

@[simp] theorem homCycleFree_prod_smul_val (g : Equiv.Perm V × Equiv.Perm (Fin k))
    (P : HomCycleFreePartition (⊤ : SimpleGraph V) k) :
    (g • P).1 = g • P.1 := by rfl

end GroupActions

section DistinguishedPartition

/-- Color index in `Fin d` assigned to `(u, v)` by the distinguished `d`-partition of $K_{2d}$. -/
def distinguishedColor {d : ℕ} (u v : Fin (2 * d)) : Fin d :=
  ⟨if u.val % 2 = v.val % 2 then max (u.val / 2) (v.val / 2) else min (u.val / 2) (v.val / 2),
    by split_ifs <;> omega⟩

theorem distinguishedColor_def {d : ℕ} (u v : Fin (2 * d)) :
    distinguishedColor u v =
      ⟨if u.val % 2 = v.val % 2 then max (u.val / 2) (v.val / 2) else min (u.val / 2) (v.val / 2),
        by split_ifs <;> omega⟩ := by rfl

theorem distinguishedColor_comm {d : ℕ} (u v : Fin (2 * d)) :
    distinguishedColor u v = distinguishedColor v u := by
  ext
  simp only [distinguishedColor]
  split_ifs with h₁ h₂ h₂
  · simp [max_comm]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp [min_comm]

/-- Underlying `d`-edge partition of $K_{2d}$ associated to the distinguished element. -/
noncomputable def distinguishedPartitionBase (d : ℕ) :
    EdgePartition (⊤ : SimpleGraph (Fin (2 * d))) d :=
  EdgePartition.ofEdgeLabeling
    (EdgeLabeling.mk (fun u v _ ↦ distinguishedColor u v)
      (fun u v _ ↦ distinguishedColor_comm v u))

theorem distinguishedPartitionBase_def (d : ℕ) :
    distinguishedPartitionBase d =
      EdgePartition.ofEdgeLabeling
        (EdgeLabeling.mk (fun u v _ ↦ distinguishedColor u v)
          (fun u v _ ↦ distinguishedColor_comm v u)) := by rfl

@[simp] theorem distinguishedPartitionBase_adj {d : ℕ} (c : Fin d) (u v : Fin (2 * d)) :
    ((distinguishedPartitionBase d).comp c).Adj u v ↔ u ≠ v ∧ distinguishedColor u v = c := by
  simp [distinguishedPartitionBase, EdgeLabeling.get_mk]

private lemma distinguished_adj_unique_of_div_ne {d : ℕ} {c : Fin d} {w u₁ u₂ : Fin (2 * d)}
    (hw : w.val / 2 ≠ c.val)
    (h₁ : ((distinguishedPartitionBase d).comp c).Adj w u₁)
    (h₂ : ((distinguishedPartitionBase d).comp c).Adj w u₂) : u₁ = u₂ := by
  rw [distinguishedPartitionBase_adj] at h₁ h₂
  have hc₁ : (distinguishedColor w u₁).val = c.val := congrArg Fin.val h₁.2
  have hc₂ : (distinguishedColor w u₂).val = c.val := congrArg Fin.val h₂.2
  simp only [distinguishedColor] at hc₁ hc₂
  ext; split_ifs at hc₁ hc₂ <;> omega

private lemma distinguishedPartitionBase_isCycleFree (d : ℕ) :
    (distinguishedPartitionBase d).IsCycleFree := by
  intro c v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have htail_len : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support, Nat.add_sub_cancel]
  have hw : ∃ w ∈ p.support.tail, w.val / 2 ≠ c.val := by
    by_contra hnone
    push Not at hnone
    let S : Finset (Fin (2 * d)) := {⟨2 * c.val, by omega⟩, ⟨2 * c.val + 1, by omega⟩}
    have hsub : p.support.tail.toFinset ⊆ S := by
      intro x hx
      have hdiv : x.val / 2 = c.val := hnone x (List.mem_toFinset.mp hx)
      simp only [S, mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hcard : p.support.tail.toFinset.card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [List.toFinset_card_of_nodup hnodup, htail_len] at hcard; omega
  obtain ⟨w, hwtail, hwc⟩ := hw
  have hwsupp : w ∈ p.support := List.mem_of_mem_tail hwtail
  let q := p.rotate w hwsupp
  have hq : q.IsCycle := hp.rotate hwsupp
  exact hq.snd_ne_penultimate <|
    distinguished_adj_unique_of_div_ne hwc (q.adj_snd hq.not_nil)
      (q.adj_penultimate hq.not_nil).symm

private lemma distinguishedPartitionBase_connected {d : ℕ} (c : Fin d) :
    ((distinguishedPartitionBase d).comp c).Connected := by
  let v₀ : Fin (2 * d) := ⟨2 * c.val, by omega⟩
  let v₁ : Fin (2 * d) := ⟨2 * c.val + 1, by omega⟩
  have hadj01 : ((distinguishedPartitionBase d).comp c).Adj v₀ v₁ := by
    rw [distinguishedPartitionBase_adj]
    refine ⟨fun h ↦ by have h' := congrArg Fin.val h; simp [v₀, v₁] at h', ?_⟩
    ext; simp [distinguishedColor, v₀, v₁]; omega
  have hr : ∀ w : Fin (2 * d), ((distinguishedPartitionBase d).comp c).Reachable v₀ w := by
    intro w
    by_cases hw0 : w.val = 2 * c.val
    · have hw : v₀ = w := Fin.ext hw0.symm
      exact hw ▸ Reachable.refl v₀
    · by_cases hw1 : w.val = 2 * c.val + 1
      · have hw : v₁ = w := Fin.ext hw1.symm
        exact hw ▸ hadj01.reachable
      · by_cases h0 : (w.val / 2 < c.val ∧ w.val % 2 = 0) ∨ (c.val < w.val / 2 ∧ w.val % 2 = 1)
        · refine Adj.reachable ?_
          rw [distinguishedPartitionBase_adj]
          refine ⟨fun h ↦ hw0 (congrArg Fin.val h).symm, ?_⟩
          ext; simp [distinguishedColor, v₀]; split_ifs <;> omega
        · refine hadj01.reachable.trans (Adj.reachable ?_)
          rw [distinguishedPartitionBase_adj]
          refine ⟨fun h ↦ hw1 (congrArg Fin.val h).symm, ?_⟩
          ext; simp [distinguishedColor, v₁]; split_ifs <;> omega
  exact { preconnected := fun x y ↦ (hr x).symm.trans (hr y), nonempty := ⟨v₀⟩ }

private lemma distinguishedPartitionBase_isHomogeneous (d : ℕ) :
    (distinguishedPartitionBase d).IsHomogeneous := by
  intro i j
  have hi : IsTree ((distinguishedPartitionBase d).comp i) :=
    ⟨distinguishedPartitionBase_connected i, distinguishedPartitionBase_isCycleFree d i⟩
  have hj : IsTree ((distinguishedPartitionBase d).comp j) :=
    ⟨distinguishedPartitionBase_connected j, distinguishedPartitionBase_isCycleFree d j⟩
  have hci := hi.ncard_edgeSet_add_one
  have hcj := hj.ncard_edgeSet_add_one
  omega

/-- The distinguished homogeneous cycle-free `d`-partition of $K_{2d}$. -/
noncomputable def distinguishedPartition (d : ℕ) :
    HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d :=
  ⟨distinguishedPartitionBase d,
    by exact ⟨distinguishedPartitionBase_isHomogeneous d,
      distinguishedPartitionBase_isCycleFree d⟩⟩

theorem distinguishedPartition_val (d : ℕ) :
    (distinguishedPartition d).1 = distinguishedPartitionBase d := by rfl

@[simp] theorem distinguishedPartition_adj {d : ℕ} (c : Fin d) (u v : Fin (2 * d)) :
    ((distinguishedPartition d).1.comp c).Adj u v ↔ u ≠ v ∧ distinguishedColor u v = c := by
  exact distinguishedPartitionBase_adj c u v

@[simp] theorem distinguishedPartition_toEdgeLabeling_get {d : ℕ} {i j : Fin (2 * d)}
    (h : (⊤ : SimpleGraph (Fin (2 * d))).Adj i j) :
    (distinguishedPartition d).1.toEdgeLabeling.get i j h = distinguishedColor i j := by
  rw [EdgePartition.toEdgeLabeling_get, distinguishedPartition_adj]; exact ⟨h, rfl⟩

@[simp] theorem distinguishedPartition_toEdgeLabeling {d : ℕ} {i j : Fin (2 * d)} (h : i ≠ j) :
    (distinguishedPartition d).1.toEdgeLabeling ⟨s(i, j), h⟩ = distinguishedColor i j :=
  distinguishedPartition_toEdgeLabeling_get h

theorem distinguishedPartition_isHomogeneous (d : ℕ) :
    (distinguishedPartition d).1.IsHomogeneous := (distinguishedPartition d).2.1

theorem distinguishedPartition_isCycleFree (d : ℕ) :
    (distinguishedPartition d).1.IsCycleFree := (distinguishedPartition d).2.2

end DistinguishedPartition

section TreeAndCycleLemmas

theorem isTree_of_isAcyclic_ncard_edgeSet {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (hedges : G.edgeSet.ncard = Nat.card V - 1) :
    G.IsTree := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  have hpos : 0 < Nat.card V := Nat.card_pos
  exact ⟨hacyc, by omega⟩

theorem connected_of_isAcyclic_ncard_edgeSet {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (hedges : G.edgeSet.ncard = Nat.card V - 1) :
    G.Connected :=
  (isTree_of_isAcyclic_ncard_edgeSet hacyc hedges).connected

theorem isTree_of_isAcyclic_card_edgeFinset {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hacyc : G.IsAcyclic)
    (hedges : #G.edgeFinset = Fintype.card V - 1) : G.IsTree := by
  apply isTree_of_isAcyclic_ncard_edgeSet hacyc
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, hedges]

theorem connected_of_isAcyclic_card_edgeFinset {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hacyc : G.IsAcyclic)
    (hedges : #G.edgeFinset = Fintype.card V - 1) : G.Connected :=
  (isTree_of_isAcyclic_card_edgeFinset hacyc hedges).connected

theorem not_isAcyclic_of_ncard_edgeSet_ge {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hedges : Nat.card V ≤ G.edgeSet.ncard) : ¬ G.IsAcyclic := by
  intro hacyc
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  omega

theorem exists_isCycle_of_ncard_edgeSet_ge {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hedges : Nat.card V ≤ G.edgeSet.ncard) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
  by_contra hno
  exact not_isAcyclic_of_ncard_edgeSet_ge hedges fun v p hp ↦ hno ⟨v, p, hp⟩

theorem exists_isCycle_of_ncard_edgeSet_eq {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hedges : G.edgeSet.ncard = Nat.card V) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle :=
  exists_isCycle_of_ncard_edgeSet_ge hedges.symm.le

theorem exists_isCycle_of_card_edgeFinset_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hedges : #G.edgeFinset = Fintype.card V) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
  apply exists_isCycle_of_ncard_edgeSet_eq
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, hedges]

namespace HomCycleFreePartition

theorem comp_ncard_edgeSet {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) (i : Fin d) :
    (P.1.comp i).edgeSet.ncard = 2 * d - 1 := by
  have hd : 0 < d := i.pos
  have hsum : ∑ j : Fin d, (P.1.comp j).edgeSet.ncard =
      (⊤ : SimpleGraph (Fin (2 * d))).edgeSet.ncard := P.1.sum_ncard_edgeSet_comp
  have hhom : ∀ j : Fin d, (P.1.comp j).edgeSet.ncard = (P.1.comp i).edgeSet.ncard :=
    fun j ↦ P.2.1 j i
  simp_rw [hhom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have htop : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet.ncard = d * (2 * d - 1) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  exact Nat.eq_of_mul_eq_mul_left hd (hsum.trans htop)

theorem comp_card_edgeFinset {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) (i : Fin d)
    [Fintype (P.1.comp i).edgeSet] :
    #(P.1.comp i).edgeFinset = 2 * d - 1 := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]; exact P.comp_ncard_edgeSet i

theorem comp_isTree {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) (i : Fin d) :
    (P.1.comp i).IsTree := by
  have hd : 0 < d := i.pos
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  apply isTree_of_isAcyclic_ncard_edgeSet (P.2.2 i)
  rw [P.comp_ncard_edgeSet i, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem comp_connected {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) (i : Fin d) :
    (P.1.comp i).Connected :=
  (P.comp_isTree i).connected

end HomCycleFreePartition

end TreeAndCycleLemmas

section ExamplesK4

/-- Symmetric edge coloring on `Fin 4` determined by its six upper-triangular values
`(c01, c02, c03, c12, c13, c23)`. -/
def fin4EdgeColor (c01 c02 c03 c12 c13 c23 : Fin 2) (u v : Fin 4) : Fin 2 :=
  match (min u v).val, (max u v).val with
  | 0, 1 => c01 | 0, 2 => c02 | 0, 3 => c03 | 1, 2 => c12 | 1, 3 => c13 | _, _ => c23

theorem fin4EdgeColor_def (c01 c02 c03 c12 c13 c23 : Fin 2) (u v : Fin 4) :
    fin4EdgeColor c01 c02 c03 c12 c13 c23 u v =
      match (min u v).val, (max u v).val with
      | 0, 1 => c01 | 0, 2 => c02 | 0, 3 => c03 | 1, 2 => c12 | 1, 3 => c13 | _, _ => c23 := by
  rfl

theorem fin4EdgeColor_comm (c01 c02 c03 c12 c13 c23 : Fin 2) (u v : Fin 4) :
    fin4EdgeColor c01 c02 c03 c12 c13 c23 u v = fin4EdgeColor c01 c02 c03 c12 c13 c23 v u := by
  simp only [fin4EdgeColor, min_comm u v, max_comm u v]

/-- Construct a `2`-edge partition of $K_4$ from its six upper-triangular edge colors. -/
def mkFin4EdgePartition (c01 c02 c03 c12 c13 c23 : Fin 2) :
    EdgePartition (⊤ : SimpleGraph (Fin 4)) 2 :=
  EdgePartition.ofEdgeLabeling
    (EdgeLabeling.mk (fun u v _ ↦ fin4EdgeColor c01 c02 c03 c12 c13 c23 u v)
      (fun u v _ ↦ fin4EdgeColor_comm c01 c02 c03 c12 c13 c23 v u))

@[simp] theorem mkFin4EdgePartition_adj (c01 c02 c03 c12 c13 c23 c : Fin 2) (u v : Fin 4) :
    ((mkFin4EdgePartition c01 c02 c03 c12 c13 c23).comp c).Adj u v ↔
      u ≠ v ∧ fin4EdgeColor c01 c02 c03 c12 c13 c23 u v = c := by
  simp [mkFin4EdgePartition, EdgeLabeling.get_mk]

@[simp] theorem mkFin4EdgePartition_toEdgeLabeling (c01 c02 c03 c12 c13 c23 : Fin 2)
    {u v : Fin 4} (h : u ≠ v) :
    (mkFin4EdgePartition c01 c02 c03 c12 c13 c23).toEdgeLabeling ⟨s(u, v), h⟩ =
      fin4EdgeColor c01 c02 c03 c12 c13 c23 u v := by
  have hget : (mkFin4EdgePartition c01 c02 c03 c12 c13 c23).toEdgeLabeling ⟨s(u, v), h⟩ =
      (mkFin4EdgePartition c01 c02 c03 c12 c13 c23).toEdgeLabeling.get u v h := rfl
  rw [hget, EdgePartition.toEdgeLabeling_get, mkFin4EdgePartition_adj]; exact ⟨h, rfl⟩

/-- First concrete `2`-edge partition of $K_4$, with components
`{(0, 1), (0, 3), (1, 2)}` and `{(0, 2), (1, 3), (2, 3)}`. -/
def exampleK4Part1 : EdgePartition (⊤ : SimpleGraph (Fin 4)) 2 := mkFin4EdgePartition 0 1 0 0 1 1

theorem exampleK4Part1_def : exampleK4Part1 = mkFin4EdgePartition 0 1 0 0 1 1 := by rfl

/-- Second concrete `2`-edge partition of $K_4$, with components
`{(0, 1), (0, 2), (0, 3)}` and `{(1, 2), (1, 3), (2, 3)}`. -/
def exampleK4Part2 : EdgePartition (⊤ : SimpleGraph (Fin 4)) 2 := mkFin4EdgePartition 0 0 0 1 1 1

theorem exampleK4Part2_def : exampleK4Part2 = mkFin4EdgePartition 0 0 0 1 1 1 := by rfl

/-- Third concrete `2`-edge partition of $K_4$, with components
`{(0, 1), (0, 2)}` and `{(1, 2), (0, 3), (1, 3), (2, 3)}`. -/
def exampleK4Part3 : EdgePartition (⊤ : SimpleGraph (Fin 4)) 2 := mkFin4EdgePartition 0 0 1 1 1 1

theorem exampleK4Part3_def : exampleK4Part3 = mkFin4EdgePartition 0 0 1 1 1 1 := by rfl

theorem exampleK4Part1_eq_distinguishedPartition :
    exampleK4Part1 = (distinguishedPartition 2).1 := by
  apply EdgePartition.ext_adj; intro i u v
  rw [exampleK4Part1_def, mkFin4EdgePartition_adj, distinguishedPartition_adj,
    fin4EdgeColor_def, distinguishedColor_def]
  fin_cases i <;> fin_cases u <;> fin_cases v <;> decide

theorem exampleK4Part1_isHomogeneous_and_isCycleFree :
    exampleK4Part1.IsHomogeneous ∧ exampleK4Part1.IsCycleFree := by
  rw [exampleK4Part1_eq_distinguishedPartition]; exact (distinguishedPartition 2).2

private lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsAcyclic := by
  intro hacyc
  let p : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
  have htr : p.IsTrail := ⟨by
    simp [p, Walk.edges, huv.ne, huv.ne.symm, hvw.ne, hwu.ne, hwu.ne.symm]⟩
  have hnd : p.support.tail.Nodup := by
    simp [p, Walk.support, huv.ne.symm, hvw.ne, hwu.ne]
  exact hacyc p ⟨⟨htr, by simp [p]⟩, hnd⟩

theorem exampleK4Part2_isHomogeneous_and_not_isCycleFree :
    exampleK4Part2.IsHomogeneous ∧ ¬ exampleK4Part2.IsCycleFree := by
  refine ⟨?_, fun hcf ↦ not_isAcyclic_of_triangle (u := (1 : Fin 4)) (v := 2) (w := 3) ?_ ?_ ?_
    (hcf 1)⟩
  · rw [exampleK4Part2_def, mkFin4EdgePartition,
      EdgePartition.isHomogeneous_iff_labelGraph_edgeFinset_card,
      EdgePartition.toEdgeLabeling_ofEdgeLabeling]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  all_goals rw [exampleK4Part2_def, mkFin4EdgePartition_adj, fin4EdgeColor_def]; decide

theorem exampleK4Part3_not_isHomogeneous_and_not_isCycleFree :
    ¬ exampleK4Part3.IsHomogeneous ∧ ¬ exampleK4Part3.IsCycleFree := by
  refine ⟨?_, fun hcf ↦ not_isAcyclic_of_triangle (u := (1 : Fin 4)) (v := 2) (w := 3) ?_ ?_ ?_
    (hcf 1)⟩
  · rw [exampleK4Part3_def, mkFin4EdgePartition,
      EdgePartition.isHomogeneous_iff_labelGraph_edgeFinset_card,
      EdgePartition.toEdgeLabeling_ofEdgeLabeling]
    intro h; have h01 := h 0 1; revert h01; decide
  all_goals rw [exampleK4Part3_def, mkFin4EdgePartition_adj, fin4EdgeColor_def]; decide

end ExamplesK4

end Papers.arxiv_2102_09422
