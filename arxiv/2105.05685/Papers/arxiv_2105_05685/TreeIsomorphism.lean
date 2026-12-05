module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.Defs
import Mathlib.Tactic

/-!
# Unordered Rooted Trees, Tree Isomorphisms, AHU Equivalence Classes, and Cardinality Formula

This module formalizes Section 1 (Introduction) and Section 2.1 (Tree isomorphisms) of
Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution
ciphering"* (`arXiv:2105.05685v1`), building on `Papers.arxiv_2105_05685.Defs` under standard
Lean axioms:

1. **Simple substitution ciphers on linear messages (`fig:sequence_cipher`)**:
   - Position-wise equality characterization `seqCipherIsom_iff_getElem`, equivalence-relation
     structure `seqCipherIsomSetoid`, and the concrete isomorphic (`[B, C, A, A]` vs `[β, γ, α, α]`)
     and non-isomorphic (`[B, C, C, A]` vs `[β, γ, α, α]`) sequence pairs from Figure 1.
2. **Degree, leaf, depth, and reusable AHU / signature lemmas on `RootedTree`**:
   - Extremal characterizations for `RootedTree.nodeDeg`, `RootedTree.treeDeg`,
     `RootedTree.leaves`, `RootedTree.nodeDepth`, and `RootedTree.treeDepth`.
   - Shared `RootedTree` AHU and signature helpers
     (`RootedTree.ahuClass_eq_node_nil_of_children_eq_empty`,
     `RootedTree.ahuClass_eq_node_two_leaves`, `RootedTree.childrenSig_pair_of_ahuClass`) and local
     factorial helpers for reuse across concrete tree constructions.
3. **Tree isomorphisms, topological isomorphism $\equiv$, and AHU classes**:
   - Bridges between `TreeIsom` and `SimpleGraph.TreeRootedIso` / `SimpleGraph.RootedTreeIso`,
     groupoid operations (`refl`, `symm`, `trans`), preservation of children, parents, depth,
     degree, leaves, and tree depth, equivalence-relation structure `topoIsoSetoid`, AHU root and
     subtree characterizations (`topoIso_iff_ahuClass_root_eq`, `subtree_topoIso_iff_ahuClass_eq`,
     `mem_nodeEquivClass_iff_subtree_topoIso`), and AHU/signature preservation under `TreeIsom`.
4. **Isomorphism cardinality formula (`eq:nb_isom`) and 8-node benchmark (`fig:isomtree`,
   `fig:cardequiv`)**:
   - Invariance `nbIsom_eq_of_topoIso`, exact isomorphism counts `card_treeIsom_self_eq_nbIsom`
     and `card_treeIsom_eq_nbIsom` (plus `Fintype.card` variants), and the concrete 8-node tree
     `fig4Tree` constructed via `RootedTree.ofParentMap` with explicit non-identity isomorphism
     `fig3Isom` and exact count `fig4Tree.nbIsom = 8`.

## Main declarations

- `Papers.arxiv_2105_05685.seqCipherIsom_iff_getElem`,
  `Papers.arxiv_2105_05685.seqCipherIsomSetoid`,
  `Papers.arxiv_2105_05685.fig1_left_seqCipherIsom`,
  `Papers.arxiv_2105_05685.fig1_right_not_seqCipherIsom`
- `Papers.arxiv_2105_05685.RootedTree.ahuClass_eq_node_nil_of_children_eq_empty`,
  `Papers.arxiv_2105_05685.RootedTree.ahuClass_eq_node_two_leaves`,
  `Papers.arxiv_2105_05685.RootedTree.childrenSig_pair_of_ahuClass`
- `Papers.arxiv_2105_05685.TreeIsom.refl`, `Papers.arxiv_2105_05685.TreeIsom.symm`,
  `Papers.arxiv_2105_05685.TreeIsom.trans`, `Papers.arxiv_2105_05685.topoIsoSetoid`,
  `Papers.arxiv_2105_05685.topoIso_iff_ahuClass_root_eq`,
  `Papers.arxiv_2105_05685.subtree_topoIso_iff_ahuClass_eq`,
  `Papers.arxiv_2105_05685.ahuClass_map_treeIsom`,
  `Papers.arxiv_2105_05685.childrenSig_map_treeIsom`
- `Papers.arxiv_2105_05685.card_treeIsom_self_eq_nbIsom`,
  `Papers.arxiv_2105_05685.card_treeIsom_eq_nbIsom`, `Papers.arxiv_2105_05685.fig4Tree`,
  `Papers.arxiv_2105_05685.fig3Isom`, `Papers.arxiv_2105_05685.nbIsom_fig4Tree`

## Source correspondence

Corresponds to `article.tex`:
- Section 1 & `fig:sequence_cipher` (lines 119–212): `seqCipherIsom_iff_getElem`,
  `seqCipherIsom_refl`, `seqCipherIsom_symm`, `seqCipherIsom_trans`, `seqCipherIsomSetoid`,
  `fig1Msg1Left`, `fig1Msg2Left`, `fig1Msg1Right`, `fig1Msg2Right`, `fig1_left_seqCipherIsom`,
  `fig1_right_not_seqCipherIsom`.
- Section 2.1 (`ss:background`, lines 379–383): `RootedTree.nodeDeg_le_treeDeg`,
  `RootedTree.exists_nodeDeg_eq_treeDeg`, `RootedTree.mem_leaves_iff_isLeaf`,
  `RootedTree.mem_leaves_iff_nodeDeg_eq_zero`, `RootedTree.treeDepth_eq_sup_nodeDepth`,
  `RootedTree.nodeDepth_le_treeDepth`, `RootedTree.exists_nodeDepth_eq_treeDepth`.
- Definition 1 (`def:isomtree`, lines 385–461): `TreeIsom.toTreeRootedIso`,
  `TreeIsom.ofTreeRootedIso`, `TreeIsom.refl`, `TreeIsom.symm`, `TreeIsom.trans`,
  `topoIsoSetoid`, `topoIso_iff_ahuClass_root_eq`, `subtree_topoIso_iff_ahuClass_eq`,
  `mem_nodeEquivClass_iff_subtree_topoIso`, `ahuClass_map_treeIsom`, `childrenSig_map_treeIsom`.
- Equation (1) (`eq:nb_isom`), `fig:isomtree`, and `fig:cardequiv` (lines 390–516):
  `nbIsom_eq_of_topoIso`, `card_treeIsom_self_eq_nbIsom`, `fintypeCard_treeIsom_self_eq_nbIsom`,
  `card_treeIsom_eq_nbIsom`, `fintypeCard_treeIsom_eq_nbIsom`, `fig4Parent`, `fig4Tree`,
  `fig3Equiv`, `fig3Isom`, `nbIsom_fig4Tree`, `card_treeIsom_fig4Tree`,
  `fintypeCard_treeIsom_fig4Tree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Simple Substitution Ciphers on Linear Messages and Figure 1 -/

/-- Position-wise characterization of simple substitution cipher isomorphism between linear
messages over nonempty target alphabet `β`: `SeqCipherIsom w₁ w₂` holds if and only if `w₁` and
`w₂` have equal length and agree on letter equality at all pairs of indices. -/
theorem seqCipherIsom_iff_getElem {α β : Type*} [Nonempty β] (w₁ : List α) (w₂ : List β) :
    SeqCipherIsom w₁ w₂ ↔
      ∃ h : w₁.length = w₂.length,
        ∀ i j : Fin w₁.length, w₁[i] = w₁[j] ↔ w₂[i.cast h] = w₂[j.cast h] := by
  classical
  rw [seqCipherIsom_def]
  constructor
  · rintro ⟨h, f, hinj, hmap⟩
    refine ⟨h, fun i j ↦ ?_⟩
    have hi : w₂[i.cast h] = f (w₁[i]) := by subst hmap; simp
    have hj : w₂[j.cast h] = f (w₁[j]) := by subst hmap; simp
    rw [hi, hj]
    exact ⟨congrArg f, fun hfeq ↦ hinj (List.getElem_mem _) (List.getElem_mem _) hfeq⟩
  · rintro ⟨h, hiff⟩
    obtain ⟨b₀⟩ := ‹Nonempty β›
    let f : α → β := fun a ↦
      if ha : ∃ i : Fin w₁.length, w₁[i] = a then w₂[(Classical.choose ha).cast h] else b₀
    have hf_get : ∀ i : Fin w₁.length, f (w₁[i]) = w₂[i.cast h] := fun i ↦ by
      have ha : ∃ j : Fin w₁.length, w₁[j] = w₁[i] := ⟨i, rfl⟩
      simp only [f, ha, ↓reduceDIte]
      exact (hiff (Classical.choose ha) i).mp (Classical.choose_spec ha)
    refine ⟨h, f, fun a₁ ha₁ a₂ ha₂ hfeq ↦ ?_, ?_⟩
    · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ha₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ha₂
      exact (hiff ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩).mpr
        (((hf_get ⟨i₁, hi₁⟩).symm.trans hfeq).trans (hf_get ⟨i₂, hi₂⟩))
    · refine List.ext_getElem (by simp [h]) fun k hk₁ hk₂ ↦ ?_
      rw [List.getElem_map]; exact hf_get ⟨k, by simpa using hk₁⟩

/-- Reflexivity of `SeqCipherIsom`. -/
theorem seqCipherIsom_refl {α : Type*} (w : List α) : SeqCipherIsom w w :=
  (seqCipherIsom_def w w).mpr ⟨rfl, id, Set.injOn_id _, List.map_id w⟩

/-- Symmetry of `SeqCipherIsom` across alphabets when the source alphabet is nonempty. -/
theorem seqCipherIsom_symm {α β : Type*} [Nonempty α] {w₁ : List α} {w₂ : List β}
    (h : SeqCipherIsom w₁ w₂) : SeqCipherIsom w₂ w₁ := by
  have hβ : Nonempty β := by
    obtain ⟨_, f, _, _⟩ := (seqCipherIsom_def _ _).mp h
    exact ⟨f (Classical.arbitrary α)⟩
  obtain ⟨hlen, hiff⟩ := (seqCipherIsom_iff_getElem w₁ w₂).mp h
  refine (seqCipherIsom_iff_getElem w₂ w₁).mpr ⟨hlen.symm, fun i j ↦ ?_⟩
  exact (hiff (i.cast hlen.symm) (j.cast hlen.symm)).symm

/-- Symmetry of `SeqCipherIsom` on messages over the same alphabet `α`. -/
theorem seqCipherIsom_symm_same {α : Type*} {w₁ w₂ : List α}
    (h : SeqCipherIsom w₁ w₂) : SeqCipherIsom w₂ w₁ := by
  rcases w₁ with _ | ⟨a, _⟩
  · obtain ⟨hlen, _, _, _⟩ := (seqCipherIsom_def _ _).mp h
    rw [List.eq_nil_of_length_eq_zero hlen.symm]; exact seqCipherIsom_refl []
  · have : Nonempty α := ⟨a⟩; exact seqCipherIsom_symm h

/-- Transitivity of `SeqCipherIsom`. -/
theorem seqCipherIsom_trans {α β γ : Type*} {w₁ : List α} {w₂ : List β} {w₃ : List γ}
    (h₁₂ : SeqCipherIsom w₁ w₂) (h₂₃ : SeqCipherIsom w₂ w₃) : SeqCipherIsom w₁ w₃ := by
  obtain ⟨hl₁₂, f, hfinj, hfmap⟩ := (seqCipherIsom_def _ _).mp h₁₂
  obtain ⟨hl₂₃, g, hginj, hgmap⟩ := (seqCipherIsom_def _ _).mp h₂₃
  refine (seqCipherIsom_def _ _).mpr
    ⟨hl₁₂.trans hl₂₃, g ∘ f, fun a₁ ha₁ a₂ ha₂ hgfeq ↦ hfinj ha₁ ha₂ (hginj ?_ ?_ hgfeq), ?_⟩
  · rw [← hfmap]; exact List.mem_map_of_mem ha₁
  · rw [← hfmap]; exact List.mem_map_of_mem ha₂
  · rw [← List.map_map, hfmap, hgmap]

/-- Setoid structure on `List α` induced by simple substitution cipher equivalence. -/
def seqCipherIsomSetoid (α : Type*) : Setoid (List α) :=
  ⟨SeqCipherIsom, ⟨seqCipherIsom_refl, seqCipherIsom_symm_same, seqCipherIsom_trans⟩⟩

/-- First message `[B, C, A, A]` in the left panel of Figure 1. -/
def fig1Msg1Left : List Latin3 := [.B, .C, .A, .A]

@[simp]
theorem fig1Msg1Left_eq : fig1Msg1Left = [.B, .C, .A, .A] := by rw [fig1Msg1Left]

/-- Second message `[β, γ, α, α]` in the left panel of Figure 1. -/
def fig1Msg2Left : List Greek3 := [.β, .γ, .α, .α]

@[simp]
theorem fig1Msg2Left_eq : fig1Msg2Left = [.β, .γ, .α, .α] := by rw [fig1Msg2Left]

/-- First message `[B, C, C, A]` in the right panel of Figure 1. -/
def fig1Msg1Right : List Latin3 := [.B, .C, .C, .A]

@[simp]
theorem fig1Msg1Right_eq : fig1Msg1Right = [.B, .C, .C, .A] := by rw [fig1Msg1Right]

/-- Second message `[β, γ, α, α]` in the right panel of Figure 1. -/
def fig1Msg2Right : List Greek3 := [.β, .γ, .α, .α]

@[simp]
theorem fig1Msg2Right_eq : fig1Msg2Right = [.β, .γ, .α, .α] := by rw [fig1Msg2Right]

/-- **Figure 1 (left panel)**: the messages `[B, C, A, A]` and `[β, γ, α, α]` are isomorphic under
the simple substitution cipher `A ↦ α, B ↦ β, C ↦ γ`. -/
theorem fig1_left_seqCipherIsom :
    SeqCipherIsom [Latin3.B, .C, .A, .A] [Greek3.β, .γ, .α, .α] := by
  let f : Latin3 → Greek3 | .A => .α | .B => .β | .C => .γ
  have hfinj : Function.Injective f := by rintro (_ | _ | _) (_ | _ | _) <;> simp [f]
  exact (seqCipherIsom_def _ _).mpr ⟨rfl, f, hfinj.injOn, rfl⟩

/-- **Figure 1 (right panel)**: the messages `[B, C, C, A]` and `[β, γ, α, α]` are not isomorphic
under any simple substitution cipher because `C` cannot simultaneously map to `γ` and `α`. -/
theorem fig1_right_not_seqCipherIsom :
    ¬SeqCipherIsom [Latin3.B, .C, .C, .A] [Greek3.β, .γ, .α, .α] := by
  intro h
  obtain ⟨_, f, _, hmap⟩ := (seqCipherIsom_def _ _).mp h
  simp only [List.map_cons, List.cons.injEq] at hmap
  exact Greek3.noConfusion (hmap.2.1.symm.trans hmap.2.2.1)

/-! ### 2. Degree, Leaf, Depth, and AHU Helpers on `RootedTree` -/

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nodeDeg_le_treeDeg (T : RootedTree V) (u : V) : T.nodeDeg u ≤ T.treeDeg := by
  rw [treeDeg_def]; exact Finset.le_sup (Finset.mem_univ u)

theorem exists_nodeDeg_eq_treeDeg (T : RootedTree V) : ∃ u : V, T.nodeDeg u = T.treeDeg := by
  rw [treeDeg_def]
  obtain ⟨u, -, hu⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨T.root, Finset.mem_univ T.root⟩ T.nodeDeg
  exact ⟨u, hu.symm⟩

theorem mem_leaves_iff_isLeaf (T : RootedTree V) {u : V} :
    u ∈ T.leaves ↔ T.isTree.IsLeaf T.root u := by
  rw [T.mem_leaves_iff, T.isTree.isLeaf_iff, Finset.eq_empty_iff_forall_notMem]; simp

theorem mem_leaves_iff_nodeDeg_eq_zero (T : RootedTree V) {u : V} :
    u ∈ T.leaves ↔ T.nodeDeg u = 0 := by
  rw [T.mem_leaves_iff, nodeDeg_def, Finset.card_eq_zero]

theorem treeDepth_eq_sup_nodeDepth (T : RootedTree V) :
    T.treeDepth = Finset.univ.sup T.nodeDepth := by
  rw [treeDepth_def, T.isTree.height_def T.root]
  congr 1; funext u; rw [nodeDepth_def]

theorem nodeDepth_le_treeDepth (T : RootedTree V) (u : V) : T.nodeDepth u ≤ T.treeDepth := by
  rw [nodeDepth_def, treeDepth_def]; exact T.isTree.vertexLength_le_height T.root u

theorem exists_nodeDepth_eq_treeDepth (T : RootedTree V) :
    ∃ u : V, T.nodeDepth u = T.treeDepth := by
  simp only [nodeDepth_def, treeDepth_def]
  exact T.isTree.exists_vertexLength_eq_height T.root

/-- Any leaf node `u` (having `T.children u = ∅`) has trivial AHU class `.node []`. -/
theorem ahuClass_eq_node_nil_of_children_eq_empty (T : RootedTree V) {u : V}
    (hu : T.children u = ∅) : T.ahuClass u = .node [] := by
  classical
  rw [ahuClass_def, SimpleGraph.canonLabel_eq_node_sort]
  have hfin : (T.isTree.children T.root u).toFinset = ∅ := by
    ext x; simp [← T.mem_children_iff, hu]
  rw [hfin]; simp

/-- An internal node `u` whose children are two distinct leaves `{c₁, c₂}` has AHU class
`.node [.node [], .node []]`. -/
theorem ahuClass_eq_node_two_leaves (T : RootedTree V) {u c₁ c₂ : V} (hne : c₁ ≠ c₂)
    (hch : T.children u = {c₁, c₂})
    (hc₁ : T.ahuClass c₁ = .node []) (hc₂ : T.ahuClass c₂ = .node []) :
    T.ahuClass u = .node [.node [], .node []] := by
  classical
  rw [ahuClass_def, SimpleGraph.canonLabel_eq_node_sort]
  have hfin : (T.isTree.children T.root u).toFinset = {c₁, c₂} := by
    ext x; simp [← T.mem_children_iff, hch]
  rw [hfin]
  simp_rw [← T.ahuClass_def]
  change SimpleGraph.CanonTree.node
    (Multiset.sort (({c₁, c₂} : Finset V).val.map T.ahuClass) (· ≤ ·)) =
    .node [.node [], .node []]
  congr 1
  have hval : ({c₁, c₂} : Finset V).val = c₁ ::ₘ {c₂} :=
    Finset.insert_val_of_notMem (by simpa using hne)
  rw [hval, Multiset.map_cons, Multiset.map_singleton, hc₁, hc₂]
  have hperm : List.Perm
      (Multiset.sort (SimpleGraph.CanonTree.node [] ::ₘ {SimpleGraph.CanonTree.node []}) (· ≤ ·))
      [.node [], .node []] := by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp)

/-- A node `u` with two distinct children `c₁ ≠ c₂` sharing the same AHU class `q` has multiset
signature `T.childrenSig u = {q, q}`. -/
theorem childrenSig_pair_of_ahuClass (T : RootedTree V) {u c₁ c₂ : V} (hne : c₁ ≠ c₂)
    (hch : T.children u = {c₁, c₂}) {q : SimpleGraph.CanonTree}
    (hc₁ : T.ahuClass c₁ = q) (hc₂ : T.ahuClass c₂ = q) :
    T.childrenSig u = {q, q} := by
  rw [childrenSig_def, hch]
  have hval : ({c₁, c₂} : Finset V).val = c₁ ::ₘ {c₂} :=
    Finset.insert_val_of_notMem (by simpa using hne)
  rw [hval, Multiset.map_cons, Multiset.map_singleton, hc₁, hc₂]
  rfl

end RootedTree

/-! ### 3. Tree Isomorphisms, Topological Isomorphism $\equiv$, and AHU Equivalence Classes -/

namespace TreeIsom

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂} {T₃ : RootedTree V₃}

/-- Underlying `SimpleGraph.RootedTreeHom` of a `TreeIsom`. -/
def toRootedTreeHom (φ : TreeIsom T₁ T₂) :
    SimpleGraph.RootedTreeHom T₁.isTree T₁.root T₂.isTree T₂.root :=
  ⟨φ, φ.map_root,
    fun h ↦ (T₂.mem_children_iff).mp (φ.map_mem_children ((T₁.mem_children_iff).mpr h))⟩

@[simp]
theorem coe_toRootedTreeHom (φ : TreeIsom T₁ T₂) : ⇑φ.toRootedTreeHom = ⇑φ := by
  rw [toRootedTreeHom]; rfl

@[simp]
theorem map_adj_iff (φ : TreeIsom T₁ T₂) {u v : V₁} :
    T₂.graph.Adj (φ u) (φ v) ↔ T₁.graph.Adj u v :=
  φ.toRootedTreeHom.map_adj_iff_of_injective φ.toEquiv.injective

/-- Conversion from `TreeIsom T₁ T₂` to `SimpleGraph.TreeRootedIso`. -/
def toTreeRootedIso (φ : TreeIsom T₁ T₂) :
    SimpleGraph.TreeRootedIso T₁.isTree T₁.root T₂.isTree T₂.root :=
  ⟨⟨φ.toEquiv, φ.map_adj_iff⟩, φ.map_root⟩

@[simp]
theorem coe_toTreeRootedIso (φ : TreeIsom T₁ T₂) : ⇑φ.toTreeRootedIso = ⇑φ := by
  rw [toTreeRootedIso]; rfl

/-- Conversion from `SimpleGraph.TreeRootedIso` to `TreeIsom T₁ T₂`. -/
def ofTreeRootedIso (ψ : SimpleGraph.TreeRootedIso T₁.isTree T₁.root T₂.isTree T₂.root) :
    TreeIsom T₁ T₂ :=
  ⟨ψ.toEquiv,
    fun h ↦ (T₂.mem_children_iff).mpr (ψ.map_isChild_iff.mpr ((T₁.mem_children_iff).mp h)),
    ψ.map_root⟩

@[simp]
theorem coe_ofTreeRootedIso (ψ : SimpleGraph.TreeRootedIso T₁.isTree T₁.root T₂.isTree T₂.root) :
    ⇑(ofTreeRootedIso ψ) = ⇑ψ := by
  rw [ofTreeRootedIso]; rfl

/-- The identity tree isomorphism on `T`. -/
def refl (T : RootedTree V₁) : TreeIsom T T := ⟨Equiv.refl V₁, fun h ↦ h, rfl⟩

@[simp, grind =]
theorem refl_apply (T : RootedTree V₁) (u : V₁) : TreeIsom.refl T u = u := by
  rw [refl]; rfl

/-- The inverse of a tree isomorphism. -/
def symm (φ : TreeIsom T₁ T₂) : TreeIsom T₂ T₁ := ofTreeRootedIso φ.toTreeRootedIso.symm

@[simp]
theorem symm_toEquiv (φ : TreeIsom T₁ T₂) : φ.symm.toEquiv = φ.toEquiv.symm := by
  rw [symm, ofTreeRootedIso, toTreeRootedIso]; rfl

@[simp, grind =]
theorem symm_apply_apply (φ : TreeIsom T₁ T₂) (u : V₁) : φ.symm (φ u) = u := by
  rw [← TreeIsom.toEquiv_apply, symm_toEquiv]
  exact φ.toEquiv.symm_apply_apply u

@[simp, grind =]
theorem apply_symm_apply (φ : TreeIsom T₁ T₂) (w : V₂) : φ (φ.symm w) = w := by
  rw [← φ.toEquiv_apply, ← φ.symm.toEquiv_apply, symm_toEquiv]
  exact φ.toEquiv.apply_symm_apply w

@[simp]
theorem symm_symm (φ : TreeIsom T₁ T₂) : φ.symm.symm = φ := by
  ext u
  rw [← TreeIsom.toEquiv_apply, symm_toEquiv, symm_toEquiv, Equiv.symm_symm, TreeIsom.toEquiv_apply]

/-- Composition `(φ.trans ψ) u = ψ (φ u)` of tree isomorphisms. -/
def trans (φ : TreeIsom T₁ T₂) (ψ : TreeIsom T₂ T₃) : TreeIsom T₁ T₃ :=
  ⟨φ.toEquiv.trans ψ.toEquiv, fun h ↦ ψ.map_mem_children (φ.map_mem_children h),
    by simp [φ.map_root, ψ.map_root]⟩

@[simp, grind =]
theorem trans_apply (φ : TreeIsom T₁ T₂) (ψ : TreeIsom T₂ T₃) (u : V₁) :
    (φ.trans ψ) u = ψ (φ u) := by
  rw [trans]; rfl

@[simp]
theorem refl_trans (φ : TreeIsom T₁ T₂) : (TreeIsom.refl T₁).trans φ = φ :=
  ext fun u ↦ by rw [trans_apply, refl_apply]

@[simp]
theorem trans_refl (φ : TreeIsom T₁ T₂) : φ.trans (TreeIsom.refl T₂) = φ :=
  ext fun u ↦ by rw [trans_apply, refl_apply]

@[simp]
theorem symm_trans_self (φ : TreeIsom T₁ T₂) : φ.symm.trans φ = TreeIsom.refl T₂ :=
  ext fun u ↦ by rw [trans_apply, apply_symm_apply, refl_apply]

@[simp]
theorem self_trans_symm (φ : TreeIsom T₁ T₂) : φ.trans φ.symm = TreeIsom.refl T₁ :=
  ext fun u ↦ by rw [trans_apply, symm_apply_apply, refl_apply]

instance : Finite (TreeIsom T₁ T₂) := Finite.of_injective toEquiv toEquiv_injective
noncomputable instance : Fintype (TreeIsom T₁ T₂) := Fintype.ofFinite _

@[grind =]
theorem map_mem_children_iff (φ : TreeIsom T₁ T₂) {u v : V₁} :
    φ u ∈ T₂.children (φ v) ↔ u ∈ T₁.children v := by
  rw [T₂.mem_children_iff, T₁.mem_children_iff]; exact φ.toTreeRootedIso.map_isChild_iff

theorem map_children (φ : TreeIsom T₁ T₂) (v : V₁) :
    (T₁.children v).map φ.toEquiv.toEmbedding = T₂.children (φ v) := by
  ext w; simp only [Finset.mem_map_equiv]
  have hw : w = φ (φ.toEquiv.symm w) := (φ.apply_symm_apply w).symm
  conv_rhs => rw [hw]
  exact (φ.map_mem_children_iff (u := φ.toEquiv.symm w) (v := v)).symm

theorem map_parent (φ : TreeIsom T₁ T₂) (u : V₁) : φ (T₁.parent u) = T₂.parent (φ u) := by
  rw [RootedTree.parent_def, RootedTree.parent_def]
  exact φ.toRootedTreeHom.map_treeParent u

@[simp, grind =]
theorem map_nodeDepth (φ : TreeIsom T₁ T₂) (u : V₁) : T₂.nodeDepth (φ u) = T₁.nodeDepth u := by
  rw [RootedTree.nodeDepth_def, RootedTree.nodeDepth_def]
  exact φ.toTreeRootedIso.map_vertexLength u

@[simp, grind =]
theorem map_nodeDeg (φ : TreeIsom T₁ T₂) (u : V₁) : T₂.nodeDeg (φ u) = T₁.nodeDeg u := by
  rw [RootedTree.nodeDeg_def, RootedTree.nodeDeg_def, ← φ.map_children u, Finset.card_map]

@[grind =]
theorem map_mem_leaves_iff (φ : TreeIsom T₁ T₂) (u : V₁) :
    φ u ∈ T₂.leaves ↔ u ∈ T₁.leaves := by
  rw [T₂.mem_leaves_iff_nodeDeg_eq_zero, T₁.mem_leaves_iff_nodeDeg_eq_zero, φ.map_nodeDeg]

theorem map_treeDeg (φ : TreeIsom T₁ T₂) : T₁.treeDeg = T₂.treeDeg := by
  rw [RootedTree.treeDeg_def, RootedTree.treeDeg_def]
  refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) (Finset.sup_le fun w _ ↦ ?_)
  · rw [← φ.map_nodeDeg u, ← RootedTree.treeDeg_def]; exact T₂.nodeDeg_le_treeDeg (φ u)
  · rw [← φ.symm.map_nodeDeg w, ← RootedTree.treeDeg_def]; exact T₁.nodeDeg_le_treeDeg (φ.symm w)

theorem map_treeDepth (φ : TreeIsom T₁ T₂) : T₁.treeDepth = T₂.treeDepth := by
  rw [RootedTree.treeDepth_def, RootedTree.treeDepth_def]
  exact φ.toTreeRootedIso.height_eq

end TreeIsom

/-- Canonical equivalence between `TreeIsom T₁ T₂` and `SimpleGraph.TreeRootedIso`. -/
def treeIsomEquivTreeRootedIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    TreeIsom T₁ T₂ ≃ SimpleGraph.TreeRootedIso T₁.isTree T₁.root T₂.isTree T₂.root :=
  ⟨TreeIsom.toTreeRootedIso, TreeIsom.ofTreeRootedIso,
    fun _ ↦ TreeIsom.ext fun _ ↦ by
      rw [TreeIsom.coe_ofTreeRootedIso, TreeIsom.coe_toTreeRootedIso],
    fun _ ↦ SimpleGraph.TreeRootedIso.ext fun _ ↦ by
      rw [TreeIsom.coe_toTreeRootedIso, TreeIsom.coe_ofTreeRootedIso]⟩

@[simp]
theorem treeIsomEquivTreeRootedIso_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (T₁ : RootedTree V₁) (T₂ : RootedTree V₂)
    (φ : TreeIsom T₁ T₂) (u : V₁) :
    treeIsomEquivTreeRootedIso T₁ T₂ φ u = φ u := by
  rw [treeIsomEquivTreeRootedIso]; simp

/-- Canonical equivalence between `TreeIsom T₁ T₂` and `SimpleGraph.RootedTreeIso`. -/
def treeIsomEquivRootedTreeIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    TreeIsom T₁ T₂ ≃ SimpleGraph.RootedTreeIso T₁.graph T₁.root T₂.graph T₂.root :=
  ⟨fun φ ↦ ⟨⟨φ.toEquiv, φ.map_adj_iff⟩, φ.map_root⟩, fun ψ ↦ TreeIsom.ofTreeRootedIso ⟨ψ.1, ψ.2⟩,
    fun _ ↦ TreeIsom.ext fun _ ↦ by rw [TreeIsom.coe_ofTreeRootedIso]; rfl,
    fun ψ ↦ SimpleGraph.RootedTreeIso.ext fun u ↦ by
      change TreeIsom.ofTreeRootedIso ⟨ψ.1, ψ.2⟩ u = ψ u
      rw [TreeIsom.coe_ofTreeRootedIso]; rfl⟩

@[simp]
theorem treeIsomEquivRootedTreeIso_apply {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (T₁ : RootedTree V₁) (T₂ : RootedTree V₂)
    (φ : TreeIsom T₁ T₂) (u : V₁) :
    treeIsomEquivRootedTreeIso T₁ T₂ φ u = φ u := by
  rw [treeIsomEquivRootedTreeIso]; rfl

section TreeIsomPreservation

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

theorem map_mem_children_iff (φ : TreeIsom T₁ T₂) {u v : V₁} :
    φ u ∈ T₂.children (φ v) ↔ u ∈ T₁.children v := φ.map_mem_children_iff

theorem map_children (φ : TreeIsom T₁ T₂) (v : V₁) :
    (T₁.children v).map φ.toEquiv.toEmbedding = T₂.children (φ v) := φ.map_children v

theorem map_parent (φ : TreeIsom T₁ T₂) (u : V₁) : φ (T₁.parent u) = T₂.parent (φ u) :=
  φ.map_parent u

theorem map_nodeDepth (φ : TreeIsom T₁ T₂) (u : V₁) : T₂.nodeDepth (φ u) = T₁.nodeDepth u :=
  φ.map_nodeDepth u

theorem map_nodeDeg (φ : TreeIsom T₁ T₂) (u : V₁) : T₂.nodeDeg (φ u) = T₁.nodeDeg u :=
  φ.map_nodeDeg u

theorem map_mem_leaves_iff (φ : TreeIsom T₁ T₂) (u : V₁) :
    φ u ∈ T₂.leaves ↔ u ∈ T₁.leaves := φ.map_mem_leaves_iff u

end TreeIsomPreservation

theorem topoIso_refl {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    TopoIso T T :=
  (topoIso_def T T).mpr ⟨TreeIsom.refl T⟩

theorem topoIso_symm {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {T₁ : RootedTree V₁} {T₂ : RootedTree V₂} (h : TopoIso T₁ T₂) : TopoIso T₂ T₁ :=
  let ⟨φ⟩ := (topoIso_def T₁ T₂).mp h; (topoIso_def T₂ T₁).mpr ⟨φ.symm⟩

theorem topoIso_trans {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    {T₁ : RootedTree V₁} {T₂ : RootedTree V₂} {T₃ : RootedTree V₃}
    (h₁₂ : TopoIso T₁ T₂) (h₂₃ : TopoIso T₂ T₃) : TopoIso T₁ T₃ :=
  let ⟨φ⟩ := (topoIso_def T₁ T₂).mp h₁₂
  let ⟨ψ⟩ := (topoIso_def T₂ T₃).mp h₂₃
  (topoIso_def T₁ T₃).mpr ⟨φ.trans ψ⟩

/-- Setoid structure of topological tree isomorphism $\equiv$ on `RootedTree V`. -/
def topoIsoSetoid (V : Type*) [Fintype V] [DecidableEq V] : Setoid (RootedTree V) :=
  ⟨TopoIso, ⟨topoIso_refl, topoIso_symm, topoIso_trans⟩⟩

section AHUProperties

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T : RootedTree V} {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

theorem ahuClass_subtree (T : RootedTree V) (u : V) (w : T.SubtreeVert u) :
    (T.subtree u).ahuClass w = T.ahuClass w.1 := T.ahuClass_subtree u w

/-- **AHU Root-Color Characterization**: two rooted trees `T₁` and `T₂` are topologically
isomorphic ($T_1 \equiv T_2$) if and only if their roots have the same AHU class. -/
theorem topoIso_iff_ahuClass_root_eq :
    TopoIso T₁ T₂ ↔ T₁.ahuClass T₁.root = T₂.ahuClass T₂.root := by
  rw [topoIso_def, (treeIsomEquivRootedTreeIso T₁ T₂).nonempty_congr,
    ← SimpleGraph.canonLabel_eq_iff_nonempty_rootedTreeIso T₁.isTree T₂.isTree,
    RootedTree.ahuClass_def, RootedTree.ahuClass_def]

/-- Two subtrees $T_1[u]$ and $T_2[v]$ are topologically isomorphic if and only if $[u] = [v]$. -/
theorem subtree_topoIso_iff_ahuClass_eq (u : V₁) (v : V₂) :
    TopoIso (T₁.subtree u) (T₂.subtree v) ↔ T₁.ahuClass u = T₂.ahuClass v := by
  rw [topoIso_iff_ahuClass_root_eq, T₁.ahuClass_subtree, T₂.ahuClass_subtree,
    T₁.subtree_root_val, T₂.subtree_root_val]

/-- Membership in the within-tree equivalence class `T.nodeEquivClass u` is equivalent to
topological isomorphism of subtrees $T[u] \equiv T[v]$. -/
theorem mem_nodeEquivClass_iff_subtree_topoIso {u v : V} :
    v ∈ T.nodeEquivClass u ↔ TopoIso (T.subtree u) (T.subtree v) := by
  rw [T.mem_nodeEquivClass_iff, subtree_topoIso_iff_ahuClass_eq, eq_comm]

/-- Any tree isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$ preserves AHU equivalence classes:
$[\varphi(u)] = [u]$. -/
@[simp, grind =]
theorem ahuClass_map_treeIsom (φ : TreeIsom T₁ T₂) (u : V₁) :
    T₂.ahuClass (φ u) = T₁.ahuClass u := by
  rw [RootedTree.ahuClass_def, RootedTree.ahuClass_def]
  exact SimpleGraph.canonLabel_map_rootedTreeIso T₁.isTree T₂.isTree
    (treeIsomEquivRootedTreeIso T₁ T₂ φ) u

/-- Any tree isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$ preserves children multiset
signatures: $\sigma(\varphi(v)) = \sigma(v)$. -/
@[simp, grind =]
theorem childrenSig_map_treeIsom (φ : TreeIsom T₁ T₂) (v : V₁) :
    T₂.childrenSig (φ v) = T₁.childrenSig v := by
  rw [RootedTree.childrenSig_def, RootedTree.childrenSig_def, ← φ.map_children v, Finset.map_val,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun u _ ↦ ahuClass_map_treeIsom φ u

end AHUProperties

/-! ### 4. Equation (1): Cardinality $N_\equiv(T)$ of $\mathrm{Isom}(T_1, T_2)$ -/

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nodeNbIsomFactor_pos (T : RootedTree V) (u : V) : 0 < T.nodeNbIsomFactor u := by
  rw [nodeNbIsomFactor_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- The isomorphism count $N_\equiv(T)$ of any rooted tree is strictly positive. -/
theorem nbIsom_pos (T : RootedTree V) : 0 < T.nbIsom := by
  rw [nbIsom_eq_prod_nodeNbIsomFactor]
  exact Finset.prod_pos fun u _ ↦ T.nodeNbIsomFactor_pos u

/-- At any leaf `u` (`T.children u = ∅`), the local factorial factor equals `1`. -/
theorem nodeNbIsomFactor_eq_one_of_children_eq_empty (T : RootedTree V) {u : V}
    (hu : T.children u = ∅) : T.nodeNbIsomFactor u = 1 := by
  simp [nodeNbIsomFactor_def, hu]

/-- At a node `u` having two distinct children `c₁ ≠ c₂` with identical AHU class `q`, the local
factorial factor equals `2`. -/
theorem nodeNbIsomFactor_eq_two_of_children_pair (T : RootedTree V) {u c₁ c₂ : V} (hne : c₁ ≠ c₂)
    (hch : T.children u = {c₁, c₂}) {q : SimpleGraph.CanonTree}
    (hc₁ : T.ahuClass c₁ = q) (hc₂ : T.ahuClass c₂ = q) :
    T.nodeNbIsomFactor u = 2 := by
  rw [nodeNbIsomFactor_def, hch]
  have himg : ({c₁, c₂} : Finset V).image T.ahuClass = {q} := by
    ext r; simp [hc₁, hc₂]
  rw [himg, Finset.prod_singleton]
  have hfilt : (({c₁, c₂} : Finset V).filter fun v ↦ T.ahuClass v = q) = {c₁, c₂} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne v c₁ with rfl | hv1; · simp [hc₁]
    rcases eq_or_ne v c₂ with rfl | hv2; · simp [hc₂]
    · simp [hv1, hv2]
  rw [hfilt, Finset.card_pair hne]; decide

/-- On any subtree $T[c]$, the local factorial factor at `x` agrees with that at `x.1` in `T`. -/
@[simp]
theorem nodeNbIsomFactor_subtree (T : RootedTree V) (c : V) (x : T.SubtreeVert c) :
    (T.subtree c).nodeNbIsomFactor x = T.nodeNbIsomFactor x.1 := by
  rw [nodeNbIsomFactor_def, nodeNbIsomFactor_def]
  have hmap := T.map_subtree_children c x
  have himg : ((T.subtree c).children x).image (T.subtree c).ahuClass =
      (T.children x.1).image T.ahuClass := by
    ext q
    simp only [Finset.mem_image, ← hmap, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hq⟩ ↦ ⟨y.1, ⟨y, hy, rfl⟩, (T.ahuClass_subtree c y).symm.trans hq⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hq⟩ ↦ ⟨y, hy, (T.ahuClass_subtree c y).trans hq⟩⟩
  rw [himg]
  refine Finset.prod_congr rfl fun q _ ↦ congrArg Nat.factorial ?_
  have hfilt :
      (((T.subtree c).children x).filter fun y ↦ (T.subtree c).ahuClass y = q).map
        (Function.Embedding.subtype _) =
      (T.children x.1).filter fun v ↦ T.ahuClass v = q := by
    ext v; simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
    refine ⟨fun ⟨y, ⟨hy, hq⟩, hval⟩ ↦
      hval ▸ ⟨(T.mem_subtree_children_iff c x y).mp hy, by simpa using hq⟩, fun ⟨hv, hq⟩ ↦ ?_⟩
    have hmem := T.isTree.mem_subtreeVerts_of_isChild x.2 ((T.mem_children_iff).mp hv)
    exact ⟨⟨v, hmem⟩, ⟨(T.mem_subtree_children_iff c x ⟨v, hmem⟩).mpr hv, by simpa using hq⟩, rfl⟩
  rw [← hfilt, Finset.card_map]

end RootedTree

theorem nbIsom_pos {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    0 < T.nbIsom := T.nbIsom_pos

private lemma nodeNbIsomFactor_map_treeIsom {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}
    (φ : TreeIsom T₁ T₂) (u : V₁) :
    T₂.nodeNbIsomFactor (φ u) = T₁.nodeNbIsomFactor u := by
  rw [RootedTree.nodeNbIsomFactor_def, RootedTree.nodeNbIsomFactor_def]
  have himg : (T₂.children (φ u)).image T₂.ahuClass = (T₁.children u).image T₁.ahuClass := by
    ext q; simp only [Finset.mem_image]
    refine ⟨fun ⟨w, hw, hq⟩ ↦ ⟨φ.symm w, ?_, (ahuClass_map_treeIsom φ.symm w).trans hq⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨φ v, φ.map_mem_children hv, (ahuClass_map_treeIsom φ v).trans hq⟩⟩
    rwa [← φ.map_mem_children_iff, φ.apply_symm_apply]
  rw [himg]
  refine Finset.prod_congr rfl fun q _ ↦ congrArg Nat.factorial ?_
  have hfilt :
      ((T₁.children u).filter fun v ↦ T₁.ahuClass v = q).map φ.toEquiv.toEmbedding =
      (T₂.children (φ u)).filter fun w ↦ T₂.ahuClass w = q := by
    ext w; simp only [Finset.mem_map_equiv, Finset.mem_filter]
    have hw : w = φ (φ.toEquiv.symm w) := (φ.apply_symm_apply w).symm
    conv_rhs => rw [hw, φ.map_mem_children_iff, ahuClass_map_treeIsom]
  rw [← hfilt, Finset.card_map]

/-- Topologically isomorphic trees have the same isomorphism count
$N_\equiv(T_1) = N_\equiv(T_2)$. -/
theorem nbIsom_eq_of_topoIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}
    (h : TopoIso T₁ T₂) : T₁.nbIsom = T₂.nbIsom := by
  obtain ⟨φ⟩ := (topoIso_def T₁ T₂).mp h
  rw [T₁.nbIsom_eq_prod_nodeNbIsomFactor, T₂.nbIsom_eq_prod_nodeNbIsomFactor,
    ← Fintype.prod_equiv φ.toEquiv (fun u ↦ T₁.nodeNbIsomFactor u)
      (fun w ↦ T₂.nodeNbIsomFactor w) (fun u ↦ (nodeNbIsomFactor_map_treeIsom φ u).symm)]

private lemma nbIsom_decomp_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) [DecidableRel T.graph.Adj] :
    T.nbIsom =
      (∏ c : T.graph.neighborSet T.root, (T.subtree c.1).nbIsom) *
        T.nodeNbIsomFactor T.root := by
  rw [T.nbIsom_eq_prod_nodeNbIsomFactor, mul_comm]
  have hsplit : (∏ u : V, T.nodeNbIsomFactor u) =
      T.nodeNbIsomFactor T.root * ∏ w : {w : V // w ≠ T.root}, T.nodeNbIsomFactor w.1 := by
    rw [← Finset.mul_prod_erase Finset.univ T.nodeNbIsomFactor (Finset.mem_univ T.root)]
    congr 1
    let eErase : {w : V // w ≠ T.root} ≃ (Finset.univ.erase T.root : Set V) :=
      ⟨fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩⟩,
        fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Finset.prod_coe_sort (Finset.univ.erase T.root)]
    exact (Fintype.prod_equiv eErase _ _ fun _ ↦ rfl).symm
  rw [hsplit]; congr 1
  rw [← Fintype.prod_equiv (T.isTree.rootChildrenSubtreeSigmaEquiv T.root)
    (fun p ↦ T.nodeNbIsomFactor p.2.1) (fun w ↦ T.nodeNbIsomFactor w.1) (fun _ ↦ rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [(T.subtree c.1).nbIsom_eq_prod_nodeNbIsomFactor]
  exact Finset.prod_congr rfl fun x _ ↦ (T.nodeNbIsomFactor_subtree c.1 x).symm

private lemma card_treeIsom_self_eq_nbIsom_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V),
      Fintype.card V ≤ n → Nat.card (TreeIsom T T) = T.nbIsom := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ T hle
    let _ : DecidableRel T.graph.Adj := Classical.decRel T.graph.Adj
    have hequiv : TreeIsom T T ≃ SimpleGraph.rootedAutSubgroup T.graph T.root :=
      (treeIsomEquivRootedTreeIso T T).trans
        (SimpleGraph.rootedAutSubgroupEquivRootedTreeIso T.graph T.root).symm
    rw [Nat.card_congr hequiv, SimpleGraph.natCard_rootedAutSubgroup_eq T.isTree T.root,
      nbIsom_decomp_root T]
    congr 1
    · refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hc_ne : c.1 ≠ T.root := ((SimpleGraph.mem_neighborSet T.graph T.root c.1).mp c.2).ne'
      have hcard_lt : Fintype.card (T.SubtreeVert c.1) < Fintype.card V :=
        @SimpleGraph.IsTree.sectorGraph_card_lt V T.graph _ T.isTree T.root c.1
          (T.instFintypeSubtreeVert c.1) hc_ne
      have heq_sub : TreeIsom (T.subtree c.1) (T.subtree c.1) ≃
          SimpleGraph.rootedAutSubgroup (T.subtree c.1).graph (T.subtree c.1).root :=
        (treeIsomEquivRootedTreeIso (T.subtree c.1) (T.subtree c.1)).trans
          (SimpleGraph.rootedAutSubgroupEquivRootedTreeIso
            (T.subtree c.1).graph (T.subtree c.1).root).symm
      rw [← T.subtree_graph c.1, ← T.subtree_root c.1, ← Nat.card_congr heq_sub]
      exact ih (Fintype.card (T.SubtreeVert c.1)) (lt_of_lt_of_le hcard_lt hle)
        (T.subtree c.1) le_rfl
    · have hahu : T.ahuClass = SimpleGraph.canonLabel T.graph T.isTree T.root :=
        funext T.ahuClass_def
      rw [RootedTree.nodeNbIsomFactor_def, T.children_root_eq_neighborFinset, hahu]

/-- **Equation (1) (Automorphism Count)**: the number of tree automorphisms
$\#\mathrm{Isom}(T, T)$ of any finite unordered rooted tree `T` equals $N_\equiv(T)$. -/
theorem card_treeIsom_self_eq_nbIsom {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : Nat.card (TreeIsom T T) = T.nbIsom :=
  card_treeIsom_self_eq_nbIsom_aux (Fintype.card V) T le_rfl

/-- `Fintype.card` version of `card_treeIsom_self_eq_nbIsom`. -/
theorem fintypeCard_treeIsom_self_eq_nbIsom {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : Fintype.card (TreeIsom T T) = T.nbIsom := by
  rw [← Nat.card_eq_fintype_card, card_treeIsom_self_eq_nbIsom]

/-- **Equation (1) (General Isomorphism Count)**: for any topologically isomorphic unordered
rooted trees `T₁` and `T₂` ($T_1 \equiv T_2$), $\#\mathrm{Isom}(T_1, T_2) = N_\equiv(T_1)$. -/
theorem card_treeIsom_eq_nbIsom {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}
    (h : TopoIso T₁ T₂) : Nat.card (TreeIsom T₁ T₂) = T₁.nbIsom := by
  obtain ⟨φ₀⟩ := (topoIso_def T₁ T₂).mp h
  let e : TreeIsom T₁ T₂ ≃ TreeIsom T₁ T₁ :=
    ⟨fun φ ↦ φ.trans φ₀.symm, fun ψ ↦ ψ.trans φ₀,
      fun φ ↦ TreeIsom.ext fun u ↦ φ₀.apply_symm_apply (φ u),
      fun ψ ↦ TreeIsom.ext fun u ↦ φ₀.symm_apply_apply (ψ u)⟩
  rw [Nat.card_congr e, card_treeIsom_self_eq_nbIsom]

/-- `Fintype.card` version of `card_treeIsom_eq_nbIsom`. -/
theorem fintypeCard_treeIsom_eq_nbIsom {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}
    (h : TopoIso T₁ T₂) : Fintype.card (TreeIsom T₁ T₂) = T₁.nbIsom := by
  rw [← Nat.card_eq_fintype_card, card_treeIsom_eq_nbIsom h]

/-! ### 5. Concrete 8-Node Benchmark Tree from Figures 3 and 4 -/

/-- Parent map for the 8-node tree of Figures 3 and 4 on `Fin 8`:
root `0` (`a`), children of `0` are `{1, 2, 7}` (`{b, c, h}`), children of `1` are `{3, 4}`
(`{d, e}`), and children of `2` are `{5, 6}` (`{f, g}`). -/
def fig4Parent : Fin 8 → Fin 8
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 0

theorem fig4Parent_def :
    fig4Parent = fun v ↦
      if v = 3 ∨ v = 4 then 1 else if v = 5 ∨ v = 6 then 2 else 0 := by
  funext v; fin_cases v <;> rfl

@[simp]
theorem fig4Parent_apply (v : Fin 8) :
    fig4Parent v =
      if v = 3 ∨ v = 4 then 1 else if v = 5 ∨ v = 6 then 2 else 0 := by
  fin_cases v <;> rfl

private lemma fig4Parent_zero : fig4Parent 0 = 0 := rfl

private lemma fig4Parent_reaches_zero (v : Fin 8) : ∃ k, fig4Parent^[k] v = 0 := by
  fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The 8-node unordered rooted tree from Figures 3 and 4, rooted at `0`. -/
def fig4Tree : RootedTree (Fin 8) :=
  RootedTree.ofParentMap 0 fig4Parent fig4Parent_zero fig4Parent_reaches_zero

@[simp]
theorem fig4Tree_root : fig4Tree.root = 0 := by
  rw [fig4Tree, RootedTree.ofParentMap_root]

@[simp]
theorem fig4Tree_parent (v : Fin 8) : fig4Tree.parent v = fig4Parent v := by
  rw [fig4Tree, RootedTree.ofParentMap_parent]

theorem fig4Tree_children (u : Fin 8) :
    fig4Tree.children u = Finset.univ.filter fun v : Fin 8 ↦ v ≠ 0 ∧ fig4Parent v = u := by
  rw [fig4Tree, RootedTree.ofParentMap_children]

/-- Explicit permutation $\varphi$ on `Fin 8` from the table in Figure 3:
`0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`, `3 ↦ 5`, `4 ↦ 6`, `5 ↦ 4`, `6 ↦ 3`, `7 ↦ 7`. -/
def fig3Equiv : Fin 8 ≃ Fin 8 where
  toFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 6 | 5 => 4 | 6 => 3 | 7 => 7
  invFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 5 | 5 => 3 | 6 => 4 | 7 => 7
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

@[simp]
theorem fig3Equiv_apply (u : Fin 8) :
    fig3Equiv u =
      if u = 1 then 2 else if u = 2 then 1 else if u = 3 then 5
      else if u = 4 then 6 else if u = 5 then 4 else if u = 6 then 3 else u := by
  fin_cases u <;> rfl

@[simp]
theorem fig3Equiv_symm_apply (u : Fin 8) :
    fig3Equiv.symm u =
      if u = 1 then 2 else if u = 2 then 1 else if u = 3 then 6
      else if u = 4 then 5 else if u = 5 then 3 else if u = 6 then 4 else u := by
  fin_cases u <;> rfl

/-- The permutation `fig3Equiv` from Figure 3 satisfies Definition 1 (`IsTreeIsom`). -/
theorem isTreeIsom_fig3Equiv : IsTreeIsom fig4Tree fig4Tree fig3Equiv := by
  rw [isTreeIsom_def, fig4Tree_root]
  refine ⟨fun u v h ↦ ?_, by simp⟩
  rw [fig4Tree_children] at h ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fig4Parent_apply,
    fig3Equiv_apply] at h ⊢
  revert u v h
  decide

/-- The explicit non-identity tree isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$ depicted in
Figure 3 (`fig:isomtree`). -/
def fig3Isom : TreeIsom fig4Tree fig4Tree :=
  ⟨fig3Equiv, fun {u v} h ↦ ((isTreeIsom_def _ _ _).mp isTreeIsom_fig3Equiv).1 u v h,
    by rw [fig4Tree_root]; simp⟩

@[simp]
theorem fig3Isom_apply (u : Fin 8) : fig3Isom u = fig3Equiv u := by
  rw [fig3Isom]; rfl

private lemma fig4Tree_ahuClass_values :
    fig4Tree.ahuClass 3 = .node [] ∧ fig4Tree.ahuClass 4 = .node [] ∧
    fig4Tree.ahuClass 5 = .node [] ∧ fig4Tree.ahuClass 6 = .node [] ∧
    fig4Tree.ahuClass 7 = .node [] ∧ fig4Tree.ahuClass 1 = .node [.node [], .node []] ∧
    fig4Tree.ahuClass 2 = .node [.node [], .node []] := by
  have hch_empty : ∀ u ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), fig4Tree.children u = ∅ := by
    intro u hu; rw [fig4Tree_children]; simp only [fig4Parent_apply]
    fin_cases hu <;> decide
  have h3 := fig4Tree.ahuClass_eq_node_nil_of_children_eq_empty (hch_empty 3 (by decide))
  have h4 := fig4Tree.ahuClass_eq_node_nil_of_children_eq_empty (hch_empty 4 (by decide))
  have h5 := fig4Tree.ahuClass_eq_node_nil_of_children_eq_empty (hch_empty 5 (by decide))
  have h6 := fig4Tree.ahuClass_eq_node_nil_of_children_eq_empty (hch_empty 6 (by decide))
  have h7 := fig4Tree.ahuClass_eq_node_nil_of_children_eq_empty (hch_empty 7 (by decide))
  have hch1 : fig4Tree.children 1 = {3, 4} := by
    rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide
  have hch2 : fig4Tree.children 2 = {5, 6} := by
    rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide
  have h1 := fig4Tree.ahuClass_eq_node_two_leaves (by decide) hch1 h3 h4
  have h2 := fig4Tree.ahuClass_eq_node_two_leaves (by decide) hch2 h5 h6
  exact ⟨h3, h4, h5, h6, h7, h1, h2⟩

private lemma fig4Tree_nodeNbIsomFactor_zero : fig4Tree.nodeNbIsomFactor 0 = 2 := by
  obtain ⟨_, _, _, _, h7, h1, h2⟩ := fig4Tree_ahuClass_values
  rw [RootedTree.nodeNbIsomFactor_def]
  have hch : fig4Tree.children 0 = {1, 2, 7} := by
    rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide
  rw [hch]
  let q₁ : SimpleGraph.CanonTree := .node [.node [], .node []]
  let q₂ : SimpleGraph.CanonTree := .node []
  have hq_ne : q₁ ≠ q₂ := by decide
  have himg : ({1, 2, 7} : Finset (Fin 8)).image fig4Tree.ahuClass = {q₁, q₂} := by
    ext q; simp [h1, h2, h7, q₁, q₂, or_comm]
  rw [himg, Finset.prod_pair hq_ne]
  have hfilt1 :
      (({1, 2, 7} : Finset (Fin 8)).filter fun v ↦ fig4Tree.ahuClass v = q₁) = {1, 2} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne v 1 with rfl | hv1; · simp [h1, q₁]
    rcases eq_or_ne v 2 with rfl | hv2; · simp [h2, q₁]
    rcases eq_or_ne v 7 with rfl | hv7; · simp [h7, hv1, hv2, q₂, hq_ne.symm]
    · simp [hv1, hv2, hv7]
  have hfilt2 :
      (({1, 2, 7} : Finset (Fin 8)).filter fun v ↦ fig4Tree.ahuClass v = q₂) = {7} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne v 1 with rfl | hv1; · simp [h1, q₁, hq_ne]
    rcases eq_or_ne v 2 with rfl | hv2; · simp [h2, q₁, hq_ne]
    rcases eq_or_ne v 7 with rfl | hv7; · simp [h7, q₂]
    · simp [hv1, hv2, hv7]
  rw [hfilt1, hfilt2]; decide

private lemma fig4Tree_nodeNbIsomFactor_eq (u : Fin 8) :
    fig4Tree.nodeNbIsomFactor u = if u = 0 ∨ u = 1 ∨ u = 2 then 2 else 1 := by
  obtain ⟨h3, h4, h5, h6, _, _, _⟩ := fig4Tree_ahuClass_values
  fin_cases u
  · exact fig4Tree_nodeNbIsomFactor_zero
  · exact fig4Tree.nodeNbIsomFactor_eq_two_of_children_pair (by decide)
      (by rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide) h3 h4
  · exact fig4Tree.nodeNbIsomFactor_eq_two_of_children_pair (by decide)
      (by rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide) h5 h6
  all_goals
    exact fig4Tree.nodeNbIsomFactor_eq_one_of_children_eq_empty
      (by rw [fig4Tree_children]; simp only [fig4Parent_apply]; decide)

/-- **Figure 4 (`fig:cardequiv`)**: the 8-node tree `fig4Tree` has three pairs of swappable
children and therefore $N_\equiv(T) = (2!)^3 = 8$. -/
theorem nbIsom_fig4Tree : fig4Tree.nbIsom = 8 := by
  rw [fig4Tree.nbIsom_eq_prod_nodeNbIsomFactor]; simp_rw [fig4Tree_nodeNbIsomFactor_eq]; decide

/-- The automorphism group $\mathrm{Isom}(T, T)$ of the 8-node tree `fig4Tree` has cardinality
`8`. -/
theorem card_treeIsom_fig4Tree : Nat.card (TreeIsom fig4Tree fig4Tree) = 8 := by
  rw [card_treeIsom_self_eq_nbIsom, nbIsom_fig4Tree]

/-- `Fintype.card` version of `card_treeIsom_fig4Tree`. -/
theorem fintypeCard_treeIsom_fig4Tree : Fintype.card (TreeIsom fig4Tree fig4Tree) = 8 := by
  rw [fintypeCard_treeIsom_self_eq_nbIsom, nbIsom_fig4Tree]

end Papers.arxiv_2105_05685
