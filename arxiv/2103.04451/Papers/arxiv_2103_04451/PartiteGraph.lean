module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

/-!
# Ordered Multipartite Graphs, Isomorphisms, and Vertex-Clique Incidence

Formalizes ordered $k$-partite graphs, part-preserving isomorphisms, bicliques, and the
vertex-clique-incidence bipartite graph $B(G)$.

## Main declarations

- `OrderedPartiteGraph`, `PartiteIso`, `IsBiclique`,
  `OrderedPartiteGraph.IsNonSimpleUpperBiclique`.
- `bipartiteOrderedPartite`, `vertexCliqueIncidence`, `vertexCliqueIncidenceIsoBipartite`,
  `OrderedPartiteGraph.isoBipartite`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  Definition 1 ($k$-partite graph, lines 282–283) and $B(G)$ (line 287).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

/-! ### 1. Ordered $k$-partite graphs -/

/-- An ordered `k`-partite simple graph on `V` with nonempty pairwise disjoint parts covering `V`
and no edges inside any part. -/
@[ext] structure OrderedPartiteGraph (V : Type u) (k : ℕ) where
  /-- Underlying simple graph on `V`. -/ graph : SimpleGraph V
  /-- Ordered family of `k` vertex parts. -/ part : Fin k → Set V
  /-- Every part is nonempty. -/ part_nonempty : ∀ i, (part i).Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  part_disjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- The parts cover all vertices of `V`. -/ iUnion_part : ⋃ i, part i = Set.univ
  /-- No edge connects two vertices in the same part. -/
  not_adj_of_mem_part : ∀ ⦃i u v⦄, u ∈ part i → v ∈ part i → ¬ graph.Adj u v

namespace OrderedPartiteGraph

variable {V : Type u} {k : ℕ} (G : OrderedPartiteGraph V k)

/-- Every vertex of an ordered `k`-partite graph belongs to some part. -/
theorem exists_mem_part (v : V) : ∃ i : Fin k, v ∈ G.part i :=
  Set.mem_iUnion.mp (G.iUnion_part.symm ▸ Set.mem_univ v)

/-- A vertex belongs to at most one part of an ordered `k`-partite graph. -/
theorem eq_of_mem_part {G : OrderedPartiteGraph V k} {i j : Fin k} {v : V}
    (hi : v ∈ G.part i) (hj : v ∈ G.part j) : i = j := by
  by_contra hne; exact (Set.disjoint_left.mp (G.part_disjoint hne) hi) hj

/-- Adjacent vertices in an ordered `k`-partite graph lie in distinct parts. -/
theorem mem_part_ne_of_adj {G : OrderedPartiteGraph V k} {i j : Fin k} {u v : V}
    (hadj : G.graph.Adj u v) (hu : u ∈ G.part i) (hv : v ∈ G.part j) : i ≠ j := by
  rintro rfl; exact G.not_adj_of_mem_part hu hv hadj

/-- The set of neighbors of `x` in part `i` of `G`. -/
def levelNbr (i : Fin k) (x : V) : Set V := G.graph.neighborSet x ∩ G.part i

lemma levelNbr_def (i : Fin k) (x : V) : G.levelNbr i x = G.graph.neighborSet x ∩ G.part i := rfl

@[simp, grind =] theorem mem_levelNbr_iff {i : Fin k} {x y : V} :
    y ∈ G.levelNbr i x ↔ G.graph.Adj x y ∧ y ∈ G.part i := Iff.rfl

/-- `G.levelNbr i x` is contained in `G.part i`. -/
theorem levelNbr_subset_part (i : Fin k) (x : V) : G.levelNbr i x ⊆ G.part i :=
  Set.inter_subset_right

/-- If `x ∈ G.part i`, then `x` has no neighbors in part `i`. -/
theorem levelNbr_eq_empty_of_mem_part {G : OrderedPartiteGraph V k} {i : Fin k} {x : V}
    (hx : x ∈ G.part i) : G.levelNbr i x = ∅ := by
  ext y; exact ⟨fun ⟨hadj, hy⟩ ↦ G.not_adj_of_mem_part hx hy hadj, False.elim⟩

section Finite
variable [Fintype V]

/-- The finite set of vertices in part `i` of `G`. -/
noncomputable def partFinset (i : Fin k) : Finset V := by
  classical exact Finset.univ.filter (· ∈ G.part i)

lemma partFinset_def (i : Fin k) [DecidablePred (· ∈ G.part i)] :
    G.partFinset i = Finset.univ.filter (· ∈ G.part i) := by ext; classical simp [partFinset]

@[simp, grind =] theorem mem_partFinset {i : Fin k} {v : V} :
    v ∈ G.partFinset i ↔ v ∈ G.part i := by classical simp [partFinset]

@[simp, grind =] theorem coe_partFinset (i : Fin k) :
    (G.partFinset i : Set V) = G.part i := by ext; simp

/-- Every part finset of a finite ordered `k`-partite graph is nonempty. -/
theorem partFinset_nonempty (i : Fin k) : (G.partFinset i).Nonempty :=
  let ⟨v, hv⟩ := G.part_nonempty i; ⟨v, G.mem_partFinset.mpr hv⟩

/-- The finite set of neighbors of `x` in part `i` of `G`. -/
noncomputable def levelNbrFinset (i : Fin k) (x : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ G.levelNbr i x)

lemma levelNbrFinset_def (i : Fin k) (x : V) [DecidablePred (· ∈ G.levelNbr i x)] :
    G.levelNbrFinset i x = Finset.univ.filter (· ∈ G.levelNbr i x) := by
  ext; classical simp [levelNbrFinset]

@[simp, grind =] theorem mem_levelNbrFinset {i : Fin k} {x y : V} :
    y ∈ G.levelNbrFinset i x ↔ G.graph.Adj x y ∧ y ∈ G.part i := by classical simp [levelNbrFinset]

@[simp, grind =] theorem coe_levelNbrFinset (i : Fin k) (x : V) :
    (G.levelNbrFinset i x : Set V) = G.levelNbr i x := by ext; simp

/-- The finite set of common neighbors of all vertices in `S` in `G.graph`. -/
noncomputable def commonNbrFinset (S : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ ∀ x ∈ S, G.graph.Adj x w

lemma commonNbrFinset_def (S : Finset V) [DecidablePred fun w ↦ ∀ x ∈ S, G.graph.Adj x w] :
    G.commonNbrFinset S = Finset.univ.filter fun w ↦ ∀ x ∈ S, G.graph.Adj x w := by
  ext; classical simp [commonNbrFinset]

@[simp, grind =] theorem mem_commonNbrFinset {S : Finset V} {w : V} :
    w ∈ G.commonNbrFinset S ↔ ∀ x ∈ S, G.graph.Adj x w := by classical simp [commonNbrFinset]

/-- `commonNbrFinset` is antitone with respect to inclusion on `S`. -/
theorem commonNbrFinset_anti {S T : Finset V} (hST : S ⊆ T) :
    G.commonNbrFinset T ⊆ G.commonNbrFinset S :=
  fun _ hw ↦ G.mem_commonNbrFinset.mpr fun x hx ↦ (G.mem_commonNbrFinset.mp hw) x (hST hx)

/-- The finite set of common neighbors of `S` lying in part `i` of `G`. -/
noncomputable def commonLevelNbrFinset (S : Finset V) (i : Fin k) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ w ∈ G.part i ∧ ∀ x ∈ S, G.graph.Adj x w

lemma commonLevelNbrFinset_def (S : Finset V) (i : Fin k)
    [DecidablePred fun w ↦ w ∈ G.part i ∧ ∀ x ∈ S, G.graph.Adj x w] :
    G.commonLevelNbrFinset S i = Finset.univ.filter fun w ↦ w ∈ G.part i ∧
      ∀ x ∈ S, G.graph.Adj x w := by ext; classical simp [commonLevelNbrFinset]

@[simp, grind =] theorem mem_commonLevelNbrFinset {S : Finset V} {i : Fin k} {w : V} :
    w ∈ G.commonLevelNbrFinset S i ↔ w ∈ G.part i ∧ ∀ x ∈ S, G.graph.Adj x w := by
  classical simp [commonLevelNbrFinset]

/-- `commonLevelNbrFinset` is antitone with respect to inclusion on `S`. -/
theorem commonLevelNbrFinset_anti {S T : Finset V} (hST : S ⊆ T) (i : Fin k) :
    G.commonLevelNbrFinset T i ⊆ G.commonLevelNbrFinset S i := fun _ hw ↦ by
  rw [G.mem_commonLevelNbrFinset] at hw ⊢; exact ⟨hw.1, fun x hx ↦ hw.2 x (hST hx)⟩

/-- For nonempty `S`, `commonLevelNbrFinset S i` equals `⋂ x ∈ S, G.levelNbr i x`. -/
theorem commonLevelNbrFinset_eq_iInter {S : Finset V} (hS : S.Nonempty) (i : Fin k) :
    (G.commonLevelNbrFinset S i : Set V) = ⋂ x ∈ S, G.levelNbr i x := by
  ext w; simp only [Finset.mem_coe, mem_commonLevelNbrFinset, Set.mem_iInter, mem_levelNbr_iff]
  exact ⟨fun ⟨hw, h⟩ x hx ↦ ⟨h x hx, hw⟩,
    fun h ↦ let ⟨x₀, hx₀⟩ := hS; ⟨(h x₀ hx₀).2, (h · · |>.1)⟩⟩
end Finite
end OrderedPartiteGraph

/-! ### 2. Part-preserving graph isomorphisms -/

/-- A part-preserving isomorphism between two ordered `k`-partite graphs `G₁` and `G₂`. -/
structure PartiteIso {V₁ V₂ : Type*} {k : ℕ}
    (G₁ : OrderedPartiteGraph V₁ k) (G₂ : OrderedPartiteGraph V₂ k) extends
    G₁.graph ≃g G₂.graph where
  /-- Part-membership preservation for every level `i`. -/
  map_part : ∀ (i : Fin k) (v : V₁), toEquiv v ∈ G₂.part i ↔ v ∈ G₁.part i

/-- `EquivLike` instance on `PartiteIso`. -/
instance instEquivLikePartiteIso {V₁ V₂ : Type*} {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k} :
    EquivLike (PartiteIso G₁ G₂) V₁ V₂ where
  coe e := e.toRelIso; inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv; right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr 1; exact RelIso.coe_fn_injective (by ext x; exact congrFun h x)

namespace PartiteIso

variable {V₁ V₂ V₃ : Type*} {k : ℕ} {G₁ : OrderedPartiteGraph V₁ k}
  {G₂ : OrderedPartiteGraph V₂ k} {G₃ : OrderedPartiteGraph V₃ k}

/-- Extensionality for `PartiteIso` via underlying vertex maps. -/
@[ext] theorem ext {e₁ e₂ : PartiteIso G₁ G₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity part-preserving isomorphism. -/
def refl (G : OrderedPartiteGraph V₁ k) : PartiteIso G G where
  toRelIso := Iso.refl; map_part _ _ := Iff.rfl

/-- Inverse of a part-preserving isomorphism. -/
def symm (e : PartiteIso G₁ G₂) : PartiteIso G₂ G₁ where
  toRelIso := e.toRelIso.symm
  map_part i w := by simpa using (e.map_part i (e.toRelIso.symm w)).symm

/-- Composition of two part-preserving isomorphisms. -/
def trans (e₁ : PartiteIso G₁ G₂) (e₂ : PartiteIso G₂ G₃) : PartiteIso G₁ G₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_part i v := (e₂.map_part i (e₁.toRelIso v)).trans (e₁.map_part i v)

section Simp

@[simp] theorem refl_apply (v : V₁) : refl G₁ v = v := rfl

@[simp] theorem trans_apply (e₁ : PartiteIso G₁ G₂) (e₂ : PartiteIso G₂ G₃) (v : V₁) :
    (e₁.trans e₂) v = e₂ (e₁ v) := rfl

variable (e : PartiteIso G₁ G₂)

@[simp] theorem symm_apply_apply (v : V₁) : e.symm (e v) = v := e.toRelIso.symm_apply_apply v

@[simp] theorem apply_symm_apply (w : V₂) : e (e.symm w) = w := e.toRelIso.apply_symm_apply w

@[simp] theorem map_adj_iff {u v : V₁} :
    G₂.graph.Adj (e u) (e v) ↔ G₁.graph.Adj u v := e.toRelIso.map_rel_iff

@[simp] theorem map_part_iff {i : Fin k} {v : V₁} :
    e v ∈ G₂.part i ↔ v ∈ G₁.part i := e.map_part i v

@[simp] theorem coe_toRelIso : (e.toRelIso : V₁ → V₂) = e := rfl

@[simp] theorem coe_toRelIso_symm : (e.toRelIso.symm : V₂ → V₁) = e.symm := rfl

@[simp] theorem coe_toEquiv : (e.toEquiv : V₁ → V₂) = e := rfl

@[simp] theorem coe_toEquiv_symm : (e.toEquiv.symm : V₂ → V₁) = e.symm := rfl

/-- A `PartiteIso` maps `levelNbr i x` onto `levelNbr i (e x)`. -/
theorem map_levelNbr (i : Fin k) (x : V₁) : G₂.levelNbr i (e x) = e '' G₁.levelNbr i x := by
  ext w; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using h1),
    e.map_part_iff.mp (by simpa using h2)⟩, e.apply_symm_apply w⟩,
    fun ⟨_, ⟨h1, h2⟩, h⟩ ↦ h ▸ ⟨e.map_adj_iff.mpr h1, e.map_part_iff.mpr h2⟩⟩

variable [Fintype V₁] [Fintype V₂]

/-- A `PartiteIso` commutes with `levelNbrFinset`. -/
theorem map_levelNbrFinset (i : Fin k) (x : V₁) :
    G₂.levelNbrFinset i (e x) = (G₁.levelNbrFinset i x).map e.toEquiv.toEmbedding := by
  ext w; simp [Finset.mem_map_equiv, ← e.map_adj_iff (v := e.symm w)]

/-- A `PartiteIso` commutes with `commonNbrFinset`. -/
theorem map_commonNbrFinset (S : Finset V₁) :
    G₂.commonNbrFinset (S.map e.toEquiv.toEmbedding) =
      (G₁.commonNbrFinset S).map e.toEquiv.toEmbedding := by
  ext w; simp [Finset.mem_map_equiv, ← e.map_adj_iff (v := e.symm w), e.toEquiv.forall_congr_left]

/-- A `PartiteIso` commutes with `commonLevelNbrFinset`. -/
theorem map_commonLevelNbrFinset (S : Finset V₁) (i : Fin k) :
    G₂.commonLevelNbrFinset (S.map e.toEquiv.toEmbedding) i =
      (G₁.commonLevelNbrFinset S i).map e.toEquiv.toEmbedding := by
  ext w; simp [Finset.mem_map_equiv, ← e.map_adj_iff (v := e.symm w), e.toEquiv.forall_congr_left]
end Simp
end PartiteIso

/-! ### 3. Bicliques and the vertex-clique-incidence bipartite graph $B(G)$ -/

/-- Two vertex sets `A` and `B` form a biclique in `G`. -/
def IsBiclique {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

lemma isBiclique_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsBiclique G A B = (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) := rfl

@[simp, grind =] theorem isBiclique_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    IsBiclique G A B ↔ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := Iff.rfl

/-- Symmetry of the biclique predicate. -/
theorem IsBiclique.symm {V : Type*} {G : SimpleGraph V} {A B : Set V} (h : IsBiclique G A B) :
    IsBiclique G B A := ⟨h.1.symm, fun b hb a ha ↦ (h.2 a ha b hb).symm⟩

/-- Commutativity of the biclique predicate. -/
theorem isBiclique_comm {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    IsBiclique G A B ↔ IsBiclique G B A := ⟨IsBiclique.symm, IsBiclique.symm⟩

/-- A pair `(A, B)` is a non-simple upper biclique of `G` if `A ⊆ part (k - 1)`, `B` avoids
`part (k - 1)`, `A` and `B` form a biclique, and `2 ≤ A.card`, `2 ≤ B.card`. -/
def OrderedPartiteGraph.IsNonSimpleUpperBiclique {V : Type u} {k : ℕ}
    (G : OrderedPartiteGraph V k) (hk : 2 ≤ k) (A B : Finset V) : Prop :=
  IsBiclique G.graph (A : Set V) (B : Set V) ∧ (A : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧
    (∀ b ∈ B, b ∉ G.part ⟨k - 1, by omega⟩) ∧ 2 ≤ A.card ∧ 2 ≤ B.card

lemma OrderedPartiteGraph.isNonSimpleUpperBiclique_def {V : Type u} {k : ℕ}
    (G : OrderedPartiteGraph V k) (hk : 2 ≤ k) (A B : Finset V) :
    G.IsNonSimpleUpperBiclique hk A B = (IsBiclique G.graph (A : Set V) (B : Set V) ∧
      (A : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ (∀ b ∈ B, b ∉ G.part ⟨k - 1, by omega⟩) ∧
      2 ≤ A.card ∧ 2 ≤ B.card) := rfl

@[simp, grind =] theorem OrderedPartiteGraph.isNonSimpleUpperBiclique_iff {V : Type u}
    {k : ℕ} {G : OrderedPartiteGraph V k} {hk : 2 ≤ k} {A B : Finset V} :
    G.IsNonSimpleUpperBiclique hk A B ↔ IsBiclique G.graph (A : Set V) (B : Set V) ∧
      (A : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ (∀ b ∈ B, b ∉ G.part ⟨k - 1, by omega⟩) ∧
      2 ≤ A.card ∧ 2 ≤ B.card := Iff.rfl

/-- Every nonempty finite simple graph possesses at least one inclusion-maximal clique. -/
theorem maximalCliquesFinset_nonempty_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.maximalCliquesFinset.Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›; let ⟨C, hC, _⟩ :=
    G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp); ⟨C, hC⟩

/-- Every maximal clique of a nonempty finite simple graph is nonempty. -/
theorem nonempty_of_mem_maximalCliquesFinset {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : Finset V} (hC : C ∈ G.maximalCliquesFinset) : C.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›; by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE; subst hE
  rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj] at hC
  exact Finset.notMem_empty _ (hC.2 v (by simp)).choose_spec.1

/-- Nonempty subtype of maximal cliques of a nonempty finite simple graph. -/
local instance instNonemptyMaximalCliquesSubtype {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : Nonempty { C : Finset V // C ∈ G.maximalCliquesFinset } :=
  let ⟨C, hC⟩ := maximalCliquesFinset_nonempty_of_nonempty G; ⟨⟨C, hC⟩⟩

/-- Any relation `r : V₀ → V₁ → Prop` between nonempty types defines an ordered `2`-partite graph
on `V₀ ⊕ V₁`. -/
def bipartiteOrderedPartite {V₀ V₁ : Type u} [Nonempty V₀] [Nonempty V₁] (r : V₀ → V₁ → Prop) :
    OrderedPartiteGraph (V₀ ⊕ V₁) 2 where
  graph := { Adj := fun | .inl u, .inr v => r u v | .inr v, .inl u => r u v | _, _ => False
             symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
             loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  part i := if i = 0 then Set.range Sum.inl else Set.range Sum.inr
  part_nonempty i := by
    fin_cases i <;> [exact let ⟨u⟩ := ‹Nonempty V₀›; ⟨.inl u, by simp⟩;
      exact let ⟨v⟩ := ‹Nonempty V₁›; ⟨.inr v, by simp⟩]
  part_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left]
  iUnion_part := by ext x; cases x <;> simp [Set.mem_iUnion]
  not_adj_of_mem_part {i u v} hu hv := by
    fin_cases i <;> rcases hu with ⟨_, rfl⟩ <;> rcases hv with ⟨_, rfl⟩ <;> simp

section BipartiteSimp
variable {V₀ V₁ : Type u} [Nonempty V₀] [Nonempty V₁] (r : V₀ → V₁ → Prop)

@[simp] theorem bipartiteOrderedPartite_adj_inl_inr (u : V₀) (v : V₁) :
    (bipartiteOrderedPartite r).graph.Adj (Sum.inl u) (Sum.inr v) ↔ r u v := Iff.rfl

@[simp] theorem bipartiteOrderedPartite_adj_inr_inl (v : V₁) (u : V₀) :
    (bipartiteOrderedPartite r).graph.Adj (Sum.inr v) (Sum.inl u) ↔ r u v := Iff.rfl

@[simp] theorem bipartiteOrderedPartite_adj_inl_inl (u₁ u₂ : V₀) :
    ¬ (bipartiteOrderedPartite r).graph.Adj (Sum.inl u₁) (Sum.inl u₂) := not_false

@[simp] theorem bipartiteOrderedPartite_adj_inr_inr (v₁ v₂ : V₁) :
    ¬ (bipartiteOrderedPartite r).graph.Adj (Sum.inr v₁) (Sum.inr v₂) := not_false

@[simp] theorem bipartiteOrderedPartite_part_zero :
    (bipartiteOrderedPartite r).part 0 = Set.range Sum.inl := rfl

@[simp] theorem bipartiteOrderedPartite_part_one :
    (bipartiteOrderedPartite r).part 1 = Set.range Sum.inr := rfl
end BipartiteSimp

/-- The vertex-clique-incidence bipartite graph `B(G)` of a nonempty finite simple graph `G`. -/
def vertexCliqueIncidence {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    OrderedPartiteGraph (V ⊕ { C : Finset V // C ∈ G.maximalCliquesFinset }) 2 :=
  bipartiteOrderedPartite fun v C ↦ v ∈ C.1

lemma vertexCliqueIncidence_def {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (vertexCliqueIncidence G) = bipartiteOrderedPartite fun v C ↦ v ∈ C.1 := rfl

@[simp] theorem vertexCliqueIncidence_adj_inl_inr {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (v : V) (C : { C : Finset V // C ∈ G.maximalCliquesFinset }) :
    (vertexCliqueIncidence G).graph.Adj (Sum.inl v) (Sum.inr C) ↔ v ∈ C.1 := Iff.rfl

@[simp] theorem vertexCliqueIncidence_adj_inr_inl {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (C : { C : Finset V // C ∈ G.maximalCliquesFinset }) (v : V) :
    (vertexCliqueIncidence G).graph.Adj (Sum.inr C) (Sum.inl v) ↔ v ∈ C.1 := Iff.rfl

@[simp] theorem vertexCliqueIncidence_part_zero {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : (vertexCliqueIncidence G).part 0 = Set.range Sum.inl := rfl

@[simp] theorem vertexCliqueIncidence_part_one {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : (vertexCliqueIncidence G).part 1 = Set.range Sum.inr := rfl

/-- Canonical isomorphism between `(vertexCliqueIncidence G)` and `bipartiteOrderedPartite`. -/
def vertexCliqueIncidenceIsoBipartite {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    PartiteIso (vertexCliqueIncidence G) (bipartiteOrderedPartite
      (fun (v : V) (C : { C : Finset V // C ∈ G.maximalCliquesFinset }) ↦ v ∈ C.1)) :=
  PartiteIso.refl _

/-- Every ordered `2`-partite graph `H` is part-preservingly isomorphic to
`bipartiteOrderedPartite` on its two parts. -/
noncomputable def OrderedPartiteGraph.isoBipartite {W : Type u} (H : OrderedPartiteGraph W 2) :
    let _ : Nonempty (H.part 0) := (H.part_nonempty 0).to_subtype
    let _ : Nonempty (H.part 1) := (H.part_nonempty 1).to_subtype
    PartiteIso H
      (bipartiteOrderedPartite (fun (u : H.part 0) (v : H.part 1) ↦ H.graph.Adj u.1 v.1)) := by
  classical
  let _ := (H.part_nonempty 0).to_subtype; let _ := (H.part_nonempty 1).to_subtype
  have hpart : ∀ w : W, w ∈ H.part 0 ∨ w ∈ H.part 1 := fun w ↦ by
    obtain ⟨i, hi⟩ := H.exists_mem_part w; fin_cases i; exacts [.inl hi, .inr hi]
  have hdisj : Disjoint (H.part 0) (H.part 1) := H.part_disjoint (by decide)
  let f : W → (H.part 0 ⊕ H.part 1) := fun w ↦
    if hw : w ∈ H.part 0 then Sum.inl ⟨w, hw⟩ else Sum.inr ⟨w, (hpart w).resolve_left hw⟩
  refine { toFun := f, invFun := fun | .inl u => u.1 | .inr v => v.1
           left_inv := fun w ↦ by by_cases hw : w ∈ H.part 0 <;> simp [f, hw]
           right_inv := fun | .inl u => by simp [f, u.2]
                            | .inr v => by simp [f, Set.disjoint_right.mp hdisj v.2]
           map_rel_iff' := fun {a b} ↦ by
             by_cases ha : a ∈ H.part 0 <;> by_cases hb : b ∈ H.part 0
             · simp [f, ha, hb, H.not_adj_of_mem_part ha hb]
             · simp [f, ha, hb]
             · simp [f, ha, hb, H.graph.adj_comm]
             · simp [f, ha, hb,
                 H.not_adj_of_mem_part ((hpart a).resolve_left ha) ((hpart b).resolve_left hb)]
           map_part := fun i w ↦ by fin_cases i <;> by_cases hw : w ∈ H.part 0 <;>
             simp [f, hw, Set.disjoint_left.mp hdisj, (hpart w).resolve_left] }

end Papers.arxiv_2103_04451
