module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián Burella Pérez, Sydney Hauke, Umberto
   Lupo, Matteo Caorsi, Alberto Dassatti, "giotto-ph: A Python Library for High-Performance
   Computation of Persistent Homology of Vietoris-Rips Filtrations", arXiv:2107.05412,
   https://arxiv.org/abs/2107.05412. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2107_05412.EnclosingRadius
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.FaceCount
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Dominated Edge Collapse and the `giotto-ph` Preprocessing Pipeline (`arXiv:2107.05412`)

This module formalizes the Edge Collapser (Boissonnat–Pritam) homology-invariance property cited
in Section 1.1 (`main.tex:130`), Section 1.2 item 3 (`main.tex:144`), Section 2.1 (`main.tex:193`),
and Section 2.2 (`main.tex:224, 226`), together with the end-to-end correctness of `giotto-ph`'s
combined **enclosing-radius thresholding + Edge Collapser** preprocessing pipeline:

1. **Combinatorial Collapse of Coned Cofaces (`collapsesTo_deletion_of_coned_cofaces`):** In any
   finite pre-abstract simplicial complex `K`, if every face containing a nonempty simplex `e`
   can be coned off at a vertex `w ∉ e`, then `K` simplicially collapses (`CollapsesTo`) onto
   `deletion K e`.
2. **Dominated Edge Removal in Flag Complexes (`collapsesTo_deleteEdge_of_isDominatedEdge`):**
   If an edge `{u, v}` in a finite graph `G` is dominated by a vertex `w` (every common neighbor
   of `u` and `v` is adjacent to `w`), then the clique complex of `G` collapses onto the clique
   complex of `G.deleteEdges {s(u, v)}`.
3. **Homology Invariance of Simplicial Collapse (`collapsesTo_isIso_homology`):** Via `TauCeti`'s
   strong deformation retraction for elementary collapses, every simplicial collapse `K ↘ L`
   induces an isomorphism on singular homology in every degree `q : ℕ`.
4. **Filtered Edge Collapser (`EdgeCollapserStep`, `EdgeCollapserSeq`):** Both removing
   filtered-dominated edges (`w' = ⊤`) and increasing their filtration values (`main.tex:130`)
   induce natural levelwise singular homology isomorphisms across all scales `t : WithTop ℝ`.
5. **End-to-End `giotto-ph` Preprocessing Equivalence
   (`giottoPh_enclosingRadius_edgeCollapser_isIso_homology`, `main.tex:144, 226`):**
   Thresholding a finite metric space's distance graph at `enclosingRadius X` and then applying
   any sequence of filtered-dominated edge collapses produces a sparsified weighted graph whose
   flag filtration has naturally isomorphic singular homology to `vrComplex X` at every scale
   `t : ℝ` and every degree `q : ℕ`.

## Main definitions

* `Papers.arxiv_2107_05412.IsDominatedEdge`: vertex domination of an edge `{u, v}` in a
  `SimpleGraph`.
* `Papers.arxiv_2107_05412.WeightedGraph.raiseEdgeWeight`: raises the filtration weight of an
  undirected edge `{u, v}` to `w'` (with `w' = ⊤` corresponding to edge removal).
* `Papers.arxiv_2107_05412.WeightedGraph.removeEdge`: deletes an edge `{u, v}` (sets weight
  to `⊤`).
* `Papers.arxiv_2107_05412.WeightedGraph.IsFilteredDominatedEdge`: edge `{u, v}` is dominated
  at every filtration scale where its original and raised weights differ.
* `Papers.arxiv_2107_05412.EdgeCollapserStep`: one elementary Edge Collapser modification.
* `Papers.arxiv_2107_05412.EdgeCollapserSeq`: finite sequence of Edge Collapser steps.

## Main results

* `Papers.arxiv_2107_05412.collapsesTo_deletion_of_coned_cofaces`: finite coned-coface
  deletion is a sequence of elementary simplicial collapses.
* `Papers.arxiv_2107_05412.collapsesTo_deleteEdge_of_isDominatedEdge`: removing a dominated
  edge from a finite flag complex is a simplicial collapse.
* `Papers.arxiv_2107_05412.collapsesTo_isIso_homology`: simplicial collapse induces an
  isomorphism on singular homology in every degree.
* `Papers.arxiv_2107_05412.edgeCollapserSeq_isIso_homology`: any Edge Collapser sequence
  induces natural homology isomorphisms at every filtration scale.
* `Papers.arxiv_2107_05412.giottoPh_enclosingRadius_edgeCollapser_isIso_homology`: end-to-end
  persistence-homology invariance of `enclosingRadius` thresholding followed by Edge Collapser.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Papers.arxiv_2107_05412

universe u v w

/-- **Combinatorial Collapse of Coned Cofaces:** Let `K` be a finite pre-abstract simplicial
complex, `e` a nonempty simplex, and `w ∉ e` a vertex such that every face `σ ∈ K` containing
`e` can be coned off by `w` (`insert w σ ∈ K`). Then `K` collapses onto `deletion K e`. -/
theorem collapsesTo_deletion_of_coned_cofaces {V : Type u} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite)
    {e : Finset V} (he : e.Nonempty) {w : V} (hw : w ∉ e)
    (hcone : ∀ σ ∈ K, e ⊆ σ → insert w σ ∈ K) :
    PreAbstractSimplicialComplex.CollapsesTo K (PreAbstractSimplicialComplex.deletion K e) := by
  have key :
      ∀ n : ℕ, ∀ K : PreAbstractSimplicialComplex V, K.faces.Finite →
        Set.ncard K.faces = n → (∀ σ ∈ K, e ⊆ σ → insert w σ ∈ K) →
        PreAbstractSimplicialComplex.CollapsesTo K (PreAbstractSimplicialComplex.deletion K e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hfinK hn hconeK
      let S : Finset (Finset V) := hfinK.toFinset.filter fun σ => e ⊆ σ ∧ w ∉ σ
      by_cases hS : S.Nonempty
      · obtain ⟨σ₀, hσ₀S, hmax⟩ := Finset.exists_max_image S Finset.card hS
        have hσ₀_parts := Finset.mem_filter.mp hσ₀S
        have hσ₀K : σ₀ ∈ K := hfinK.mem_toFinset.mp hσ₀_parts.1
        have heσ₀ : e ⊆ σ₀ := hσ₀_parts.2.1
        have hwσ₀ : w ∉ σ₀ := hσ₀_parts.2.2
        let τ₀ : Finset V := insert w σ₀
        have hτ₀K : τ₀ ∈ K := hconeK σ₀ hσ₀K heσ₀
        have hfree : PreAbstractSimplicialComplex.IsFreePair K σ₀ τ₀ := by
          refine ⟨hσ₀K, hτ₀K, Finset.ssubset_insert hwσ₀, fun ω hωK hσ₀ω => ?_⟩
          let ω' : Finset V := ω.erase w
          have hσ₀ω' : σ₀ ⊆ ω' := Finset.subset_erase.mpr ⟨hσ₀ω, hwσ₀⟩
          have heω' : e ⊆ ω' := heσ₀.trans hσ₀ω'
          have hω'K : ω' ∈ K :=
            (K.isRelLowerSet_faces hωK).2 (Finset.erase_subset w ω) (he.mono heω')
          have hω'S : ω' ∈ S :=
            Finset.mem_filter.mpr
              ⟨hfinK.mem_toFinset.mpr hω'K, heω', Finset.notMem_erase w ω⟩
          have hω'eq : ω' = σ₀ := (Finset.eq_of_subset_of_card_le hσ₀ω' (hmax ω' hω'S)).symm
          by_cases hwω : w ∈ ω
          · right
            calc
              ω = insert w ω' := (Finset.insert_erase hwω).symm
              _ = τ₀ := by rw [hω'eq]
          · left
            calc
              ω = ω' := (Finset.erase_eq_of_notMem hwω).symm
              _ = σ₀ := hω'eq
        let K₁ : PreAbstractSimplicialComplex V := PreAbstractSimplicialComplex.deletion K σ₀
        have hel : PreAbstractSimplicialComplex.ElementaryCollapsesTo K K₁ :=
          PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hfree rfl
        have hfin₁ : K₁.faces.Finite := hfinK.subset PreAbstractSimplicialComplex.deletion_le
        have hlt : Set.ncard K₁.faces < n := by
          rw [← hn]
          exact hel.ncard_faces_lt hfinK
        have hmem₁ :
            ∀ ω : Finset V, ω ∈ K₁ ↔ ω ∈ K ∧ ω ≠ σ₀ ∧ ω ≠ τ₀ := by
          intro ω
          rw [PreAbstractSimplicialComplex.mem_deletion]
          exact PreAbstractSimplicialComplex.mem_deletion_of_isFreePair K hfree
        have hcone₁ : ∀ σ ∈ K₁, e ⊆ σ → insert w σ ∈ K₁ := by
          intro σ hσ₁ heσ
          obtain ⟨hσK, hneσ, hneτ⟩ := (hmem₁ σ).mp hσ₁
          refine (hmem₁ (insert w σ)).mpr ⟨hconeK σ hσK heσ, ?_, ?_⟩
          · intro heq
            exact hwσ₀ (heq ▸ Finset.mem_insert_self w σ)
          · intro heq
            by_cases hwσ : w ∈ σ
            · exact hneτ ((Finset.insert_eq_of_mem hwσ).symm.trans heq)
            · have hσeq : σ = σ₀ := by
                calc
                  σ = (insert w σ).erase w := (Finset.erase_insert hwσ).symm
                  _ = (insert w σ₀).erase w := by rw [heq]
                  _ = σ₀ := Finset.erase_insert hwσ₀
              exact hneσ hσeq
        have hdel :
            PreAbstractSimplicialComplex.deletion K₁ e =
              PreAbstractSimplicialComplex.deletion K e := by
          refine SetLike.ext fun ω => ?_
          simp only [K₁, PreAbstractSimplicialComplex.mem_deletion]
          constructor
          · rintro ⟨⟨hωK, _⟩, hne⟩
            exact ⟨hωK, hne⟩
          · rintro ⟨hωK, hne⟩
            exact ⟨⟨hωK, fun hσ₀ω => hne (heσ₀.trans hσ₀ω)⟩, hne⟩
        have hcol₁ :
            PreAbstractSimplicialComplex.CollapsesTo K₁
              (PreAbstractSimplicialComplex.deletion K e) := by
          rw [← hdel]
          exact ih (Set.ncard K₁.faces) hlt K₁ hfin₁ rfl hcone₁
        exact PreAbstractSimplicialComplex.CollapsesTo.head hel hcol₁
      · have hEq : PreAbstractSimplicialComplex.deletion K e = K := by
          refine SetLike.ext fun ω => ?_
          rw [PreAbstractSimplicialComplex.mem_deletion]
          refine ⟨fun h => h.1, fun hωK => ⟨hωK, fun heω => ?_⟩⟩
          let ω' : Finset V := ω.erase w
          have heω' : e ⊆ ω' := Finset.subset_erase.mpr ⟨heω, hw⟩
          have hω'K : ω' ∈ K :=
            (K.isRelLowerSet_faces hωK).2 (Finset.erase_subset w ω) (he.mono heω')
          exact hS ⟨ω', Finset.mem_filter.mpr
            ⟨hfinK.mem_toFinset.mpr hω'K, heω', Finset.notMem_erase w ω⟩⟩
        rw [hEq]
  exact key (Set.ncard K.faces) K hfin rfl hcone

/-- An edge `{u, v}` of a simple graph `G` is **dominated** if there exists a third vertex `w`
adjacent to `u`, `v`, and every common neighbor of `u` and `v` (Boissonnat–Pritam [2020],
cited at `main.tex:130, 144, 193`). -/
def IsDominatedEdge {V : Type u} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧
    ∃ w : V, w ≠ u ∧ w ≠ v ∧ G.Adj w u ∧ G.Adj w v ∧
      ∀ z : V, G.Adj z u → G.Adj z v → z ≠ w → G.Adj z w

/-- An edge `{u, v}` is dominated within an `active` vertex subset when a dominating vertex `w`
lies in `active`. -/
def IsDominatedEdgeIn {V : Type u} (G : SimpleGraph V) (active : Set V) (u v : V) : Prop :=
  G.Adj u v ∧
    ∃ w ∈ active, w ≠ u ∧ w ≠ v ∧ G.Adj w u ∧ G.Adj w v ∧
      ∀ z : V, G.Adj z u → G.Adj z v → z ≠ w → G.Adj z w

theorem cliqueComplex_deleteEdge_eq_deletion {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) (active : Set V) {u v : V} (huv : u ≠ v) :
    cliqueComplex (G.deleteEdges {s(u, v)}) active =
      PreAbstractSimplicialComplex.deletion (cliqueComplex G active) {u, v} := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_deletion, mem_cliqueComplex_iff, mem_cliqueComplex_iff]
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, hact, hadj⟩
    refine ⟨⟨hne, hact, fun a ha b hb hab => (hadj a ha b hb hab).1⟩, fun hsub => ?_⟩
    have hu : u ∈ σ := hsub (by simp)
    have hv : v ∈ σ := hsub (by simp)
    exact (hadj u hu v hv huv).2 (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨⟨hne, hact, hadj⟩, hnot⟩
    refine ⟨hne, hact, fun a ha b hb hab => ⟨hadj a ha b hb hab, fun hmem => ?_⟩⟩
    apply hnot
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact hb
    · rw [Finset.mem_singleton.mp hx']
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact ha

/-- **Dominated Edge Removal in a Finite Flag Complex (`main.tex:130, 193`):** Deleting an edge
`{u, v}` dominated by an active vertex `w` yields a simplicial collapse of the clique complex. -/
theorem collapsesTo_deleteEdge_of_isDominatedEdgeIn {V : Type u} [Finite V]
    {G : SimpleGraph V} {active : Set V} {u v : V}
    (hdom : IsDominatedEdgeIn G active u v) :
    PreAbstractSimplicialComplex.CollapsesTo (cliqueComplex G active)
      (cliqueComplex (G.deleteEdges {s(u, v)}) active) := by
  classical
  cases nonempty_fintype V
  obtain ⟨huv, w, hw_act, hwu, hwv, hadj_wu, hadj_wv, hcommon⟩ := hdom
  rw [cliqueComplex_deleteEdge_eq_deletion G active huv.ne]
  have hw_not_mem : w ∉ ({u, v} : Finset V) := by
    simp [hwu, hwv]
  refine collapsesTo_deletion_of_coned_cofaces (Set.toFinite _) (by simp) hw_not_mem ?_
  intro σ hσ hsub
  rw [mem_cliqueComplex_iff] at hσ ⊢
  refine ⟨Finset.insert_nonempty w σ, fun z hz => ?_, fun a ha b hb hab => ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hzσ
    · exact hw_act
    · exact hσ.2.1 z hzσ
  · have huσ : u ∈ σ := hsub (by simp)
    have hvσ : v ∈ σ := hsub (by simp)
    have adj_w : ∀ z ∈ σ, z ≠ w → G.Adj z w := by
      intro z hz hzw
      by_cases hzu : z = u
      · subst hzu
        exact hadj_wu.symm
      · by_cases hzv : z = v
        · subst hzv
          exact hadj_wv.symm
        · exact hcommon z (hσ.2.2 z hz u huσ hzu) (hσ.2.2 z hz v hvσ hzv) hzw
    rcases Finset.mem_insert.mp ha with rfl | haσ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbσ
    · exact absurd rfl hab
    · exact (adj_w b hbσ (Ne.symm hab)).symm
    · exact adj_w a haσ hab
    · exact hσ.2.2 a haσ b hbσ hab

/-- Every elementary simplicial collapse induces a homotopy equivalence on polyhedra whose forward
map is the polyhedron inclusion `polyhedronInclusion h.le`. -/
theorem elementaryCollapsesTo_isIso_homology {V : Type u}
    {K L : PreAbstractSimplicialComplex V}
    (h : PreAbstractSimplicialComplex.ElementaryCollapsesTo K L)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion h.le))) := by
  have hKtop : K ≤ (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
    fun _ hσ => (K.isRelLowerSet_faces hσ).1
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction hKtop
  let S : Set (ComplexPolyhedron K) := {x | x.1.1.support ∈ L}
  let r' : C(ComplexPolyhedron K, ComplexPolyhedron L) :=
    ⟨fun x => ⟨(r x).1.1, (r x).2⟩, (continuous_subtype_val.comp (continuous_subtype_val.comp
      r.continuous)).subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv (ComplexPolyhedron L) (ComplexPolyhedron K) :=
    { toFun := polyhedronInclusion h.le
      invFun := r'
      left_inv := by
        have hcomp : r'.comp (polyhedronInclusion h.le) = ContinuousMap.id (ComplexPolyhedron L) :=
          ContinuousMap.ext fun x => Subtype.ext <| by
            have hx : polyhedronInclusion h.le x = ⟨x.1, h.le x.2⟩ :=
              Subtype.ext (polyhedronInclusion_val h.le x)
            have hrx : r ⟨x.1, h.le x.2⟩ = ⟨⟨x.1, h.le x.2⟩, x.2⟩ :=
              hr ⟨⟨x.1, h.le x.2⟩, x.2⟩
            simpa [r', hx] using congrArg (fun y : S => y.1.1) hrx
        rw [hcomp]
      right_inv := by
        have hcomp : (polyhedronInclusion h.le).comp r' = (ContinuousMap.subtypeVal S).comp r :=
          ContinuousMap.ext fun x => Subtype.ext (polyhedronInclusion_val h.le (r' x))
        rw [hcomp]
        exact ⟨H.symm.toHomotopy⟩ }
  rw [← e.singularHomologyIso_hom R q]
  exact (e.singularHomologyIso R q).isIso_hom

/-- **Homology Invariance of Simplicial Collapse (`main.tex:130`):** Any finite sequence of
elementary simplicial collapses `CollapsesTo K L` induces an isomorphism on singular homology in
every degree `q : ℕ`. -/
theorem collapsesTo_isIso_homology {V : Type u}
    {K L : PreAbstractSimplicialComplex V}
    (h : PreAbstractSimplicialComplex.CollapsesTo K L)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion h.le))) := by
  refine PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on h ?_ ?_ ?_
  · intro P
    exact isIso_singularHomologyMap_polyhedronInclusion_of_eq rfl R q
  · intro A B hAB
    exact elementaryCollapsesTo_isIso_homology hAB R q
  · intro A B P hAB hBP ihAB ihBP
    have hcomp :=
      singularHomologyMap_polyhedronInclusion_comp hBP.le hAB.le R q
    rw [← hcomp]
    infer_instance

namespace WeightedGraph

variable {V : Type u}

/-- Raises the edge weight of the undirected pair `{u, v}` in `G` to `w' : WithTop ℝ`
(leaving all other weights unchanged). Setting `w' = ⊤` removes the edge (`main.tex:130`). -/
noncomputable def raiseEdgeWeight (G : WeightedGraph V) (u v : V) (w' : WithTop ℝ) :
    WeightedGraph V := by
  classical
  exact
    { vertexWeight := G.vertexWeight
      edgeWeight := fun a b =>
        if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then w' else G.edgeWeight a b
      edgeWeight_symm := fun a b => by
        by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · have h' : (b = u ∧ a = v) ∨ (b = v ∧ a = u) := by tauto
          simp [h, h']
        · have h' : ¬((b = u ∧ a = v) ∨ (b = v ∧ a = u)) := by tauto
          simp [h, h', G.edgeWeight_symm a b] }

@[simp]
theorem raiseEdgeWeight_vertexWeight (G : WeightedGraph V) (u v : V) (w' : WithTop ℝ) (x : V) :
    (G.raiseEdgeWeight u v w').vertexWeight x = G.vertexWeight x := by
  classical
  rfl

theorem raiseEdgeWeight_edgeWeight_self (G : WeightedGraph V) (u v : V) (w' : WithTop ℝ) :
    (G.raiseEdgeWeight u v w').edgeWeight u v = w' := by
  classical
  simp [raiseEdgeWeight]

theorem raiseEdgeWeight_edgeWeight_swap (G : WeightedGraph V) (u v : V) (w' : WithTop ℝ) :
    (G.raiseEdgeWeight u v w').edgeWeight v u = w' := by
  classical
  simp [raiseEdgeWeight]

theorem raiseEdgeWeight_edgeWeight_of_ne (G : WeightedGraph V) {u v a b : V} (w' : WithTop ℝ)
    (h : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    (G.raiseEdgeWeight u v w').edgeWeight a b = G.edgeWeight a b := by
  classical
  simp [raiseEdgeWeight, h]

/-- Removes the undirected edge `{u, v}` from a weighted graph `G` by assigning it weight `⊤`. -/
noncomputable def removeEdge (G : WeightedGraph V) (u v : V) : WeightedGraph V :=
  G.raiseEdgeWeight u v ⊤

@[simp]
theorem removeEdge_vertexWeight (G : WeightedGraph V) (u v x : V) :
    (G.removeEdge u v).vertexWeight x = G.vertexWeight x :=
  G.raiseEdgeWeight_vertexWeight u v ⊤ x

theorem removeEdge_edgeWeight_self (G : WeightedGraph V) (u v : V) :
    (G.removeEdge u v).edgeWeight u v = ⊤ :=
  G.raiseEdgeWeight_edgeWeight_self u v ⊤

theorem removeEdge_edgeWeight_swap (G : WeightedGraph V) (u v : V) :
    (G.removeEdge u v).edgeWeight v u = ⊤ :=
  G.raiseEdgeWeight_edgeWeight_swap u v ⊤

theorem removeEdge_edgeWeight_of_ne (G : WeightedGraph V) {u v a b : V}
    (h : ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    (G.removeEdge u v).edgeWeight a b = G.edgeWeight a b :=
  G.raiseEdgeWeight_edgeWeight_of_ne ⊤ h

theorem flagComplex_raiseEdgeWeight_le (G : WeightedGraph V) {u v : V} {w' : WithTop ℝ}
    (hw : G.edgeWeight u v ≤ w') (t : WithTop ℝ) :
    (G.raiseEdgeWeight u v w').flagComplex t ≤ G.flagComplex t := by
  classical
  intro σ hσ
  have hσ' := (WeightedGraph.mem_flagComplex_iff _ _).mp hσ
  change σ ∈ G.flagComplex t
  rw [WeightedGraph.mem_flagComplex_iff]
  refine ⟨hσ'.1, hσ'.2.1, fun a ha b hb hab => ?_⟩
  have h := hσ'.2.2 a ha b hb hab
  simp only [raiseEdgeWeight] at h
  split_ifs at h with hpair
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw.trans h
    · rw [G.edgeWeight_symm]
      exact hw.trans h
  · exact h

theorem flagComplex_raiseEdgeWeight_eq_of_not_in_window (G : WeightedGraph V) {u v : V}
    {w' t : WithTop ℝ} (hw : G.edgeWeight u v ≤ w')
    (ht : ¬(G.edgeWeight u v ≤ t ∧ t < w' ∧
      G.vertexWeight u ≤ t ∧ G.vertexWeight v ≤ t)) :
    (G.raiseEdgeWeight u v w').flagComplex t = G.flagComplex t := by
  classical
  refine le_antisymm (G.flagComplex_raiseEdgeWeight_le hw t) ?_
  intro σ hσ
  have hσ' := (WeightedGraph.mem_flagComplex_iff _ _).mp hσ
  change σ ∈ (G.raiseEdgeWeight u v w').flagComplex t
  rw [WeightedGraph.mem_flagComplex_iff]
  refine ⟨hσ'.1, hσ'.2.1, fun a ha b hb hab => ?_⟩
  simp only [raiseEdgeWeight]
  split_ifs with hpair
  · have hgu : G.vertexWeight u ≤ t := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσ'.2.1 a ha
      · exact hσ'.2.1 b hb
    have hgv : G.vertexWeight v ≤ t := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσ'.2.1 b hb
      · exact hσ'.2.1 a ha
    have hguv : G.edgeWeight u v ≤ t := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσ'.2.2 a ha b hb hab
      · rw [G.edgeWeight_symm]
        exact hσ'.2.2 a ha b hb hab
    exact not_lt.mp fun hlt => ht ⟨hguv, hlt, hgu, hgv⟩
  · exact hσ'.2.2 a ha b hb hab

theorem flagGraph_raiseEdgeWeight_eq_deleteEdges (G : WeightedGraph V) {u v : V}
    {w' t : WithTop ℝ} (htw : t < w') :
    (G.raiseEdgeWeight u v w').flagGraph t = (G.flagGraph t).deleteEdges {s(u, v)} := by
  classical
  ext a b
  simp only [flagGraph_adj_iff, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, raiseEdgeWeight]
  split_ifs with hpair
  · constructor
    · intro h
      exact absurd h.2.2.2 (not_le.mpr htw)
    · intro h
      exact absurd hpair h.2
  · tauto

/-- An undirected edge `{u, v}` of `G` is **filtered-dominated up to `w'`** (Boissonnat–Pritam
[2020], cited at `main.tex:130, 144, 193, 224`) if `G.edgeWeight u v ≤ w'` and at every
filtration scale `t` where `{u, v}` is active in `G` but not yet in `G.raiseEdgeWeight u v w'`,
`{u, v}` is dominated in `G.flagGraph t` by an active vertex. -/
def IsFilteredDominatedEdge (G : WeightedGraph V) (u v : V) (w' : WithTop ℝ) : Prop :=
  u ≠ v ∧ G.edgeWeight u v ≤ w' ∧
    ∀ t : WithTop ℝ,
      G.edgeWeight u v ≤ t → t < w' → G.vertexWeight u ≤ t → G.vertexWeight v ≤ t →
        IsDominatedEdgeIn (G.flagGraph t) (G.activeVertices t) u v

/-- A simple sufficient condition for `IsFilteredDominatedEdge G u v ⊤`: a single witness vertex
`w` whose vertex weight and edges to `u, v` are at most `G.edgeWeight u v`, and whose edge weight
to every vertex `z` is at most `max (G.edgeWeight z u) (G.edgeWeight z v)`. -/
theorem isFilteredDominatedEdge_top_of_uniform_witness (G : WeightedGraph V) {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw_vert : G.vertexWeight w ≤ G.edgeWeight u v)
    (hw_u : G.edgeWeight w u ≤ G.edgeWeight u v)
    (hw_v : G.edgeWeight w v ≤ G.edgeWeight u v)
    (hcommon : ∀ z : V, z ≠ w →
      G.edgeWeight z w ≤ G.edgeWeight z u ⊔ G.edgeWeight z v) :
    G.IsFilteredDominatedEdge u v ⊤ := by
  refine ⟨huv, le_top, fun t huv_t _ hu_t hv_t => ?_⟩
  refine ⟨(G.flagGraph_adj_iff t).mpr ⟨huv, hu_t, hv_t, huv_t⟩,
    w, (G.mem_activeVertices_iff t w).mpr (hw_vert.trans huv_t), hwu, hwv,
    (G.flagGraph_adj_iff t).mpr ⟨hwu, hw_vert.trans huv_t, hu_t, hw_u.trans huv_t⟩,
    (G.flagGraph_adj_iff t).mpr ⟨hwv, hw_vert.trans huv_t, hv_t, hw_v.trans huv_t⟩,
    fun z hzu hzv hzw => ?_⟩
  rw [G.flagGraph_adj_iff] at hzu hzv ⊢
  refine ⟨hzw, hzu.2.1, hw_vert.trans huv_t, ?_⟩
  exact (hcommon z hzw).trans (sup_le hzu.2.2.2 hzv.2.2.2)

/-- Raising (or deleting) a filtered-dominated edge produces a simplicial collapse of the flag
complex at every filtration scale `t : WithTop ℝ`. -/
theorem collapsesTo_flagComplex_raiseEdgeWeight [Finite V] (G : WeightedGraph V) {u v : V}
    {w' : WithTop ℝ} (hdom : G.IsFilteredDominatedEdge u v w') (t : WithTop ℝ) :
    PreAbstractSimplicialComplex.CollapsesTo (G.flagComplex t)
      ((G.raiseEdgeWeight u v w').flagComplex t) := by
  classical
  obtain ⟨_, hw, hstep⟩ := hdom
  by_cases hwin :
      G.edgeWeight u v ≤ t ∧ t < w' ∧ G.vertexWeight u ≤ t ∧ G.vertexWeight v ≤ t
  · obtain ⟨hguv, htw, hgu, hgv⟩ := hwin
    have hact : (G.raiseEdgeWeight u v w').activeVertices t = G.activeVertices t := by
      ext x
      rw [mem_activeVertices_iff, mem_activeVertices_iff, raiseEdgeWeight_vertexWeight]
    rw [flagComplex_eq_cliqueComplex, flagComplex_eq_cliqueComplex, hact,
      G.flagGraph_raiseEdgeWeight_eq_deleteEdges htw]
    exact collapsesTo_deleteEdge_of_isDominatedEdgeIn (hstep t hguv htw hgu hgv)
  · rw [G.flagComplex_raiseEdgeWeight_eq_of_not_in_window hw hwin]

end WeightedGraph

/-- One elementary Edge Collapser modification: replacing `G` with `G.raiseEdgeWeight u v w'`
for a filtered-dominated edge `{u, v}` (`main.tex:130, 193`). -/
def EdgeCollapserStep {V : Type u} (G G' : WeightedGraph V) : Prop :=
  ∃ u v : V, ∃ w' : WithTop ℝ,
    G.IsFilteredDominatedEdge u v w' ∧ G' = G.raiseEdgeWeight u v w'

theorem EdgeCollapserStep.of_raiseEdgeWeight {V : Type u} {G : WeightedGraph V} {u v : V}
    {w' : WithTop ℝ} (h : G.IsFilteredDominatedEdge u v w') :
    EdgeCollapserStep G (G.raiseEdgeWeight u v w') :=
  ⟨u, v, w', h, rfl⟩

theorem EdgeCollapserStep.of_removeEdge {V : Type u} {G : WeightedGraph V} {u v : V}
    (h : G.IsFilteredDominatedEdge u v ⊤) :
    EdgeCollapserStep G (G.removeEdge u v) :=
  ⟨u, v, ⊤, h, rfl⟩

/-- A finite sequence of Edge Collapser modifications (reflexive-transitive closure of
`EdgeCollapserStep`). -/
inductive EdgeCollapserSeq {V : Type u} : WeightedGraph V → WeightedGraph V → Prop
  | refl (G : WeightedGraph V) : EdgeCollapserSeq G G
  | step {G₁ G₂ G₃ : WeightedGraph V} :
      EdgeCollapserStep G₁ G₂ → EdgeCollapserSeq G₂ G₃ → EdgeCollapserSeq G₁ G₃

theorem EdgeCollapserSeq.single {V : Type u} {G₁ G₂ : WeightedGraph V}
    (h : EdgeCollapserStep G₁ G₂) : EdgeCollapserSeq G₁ G₂ :=
  EdgeCollapserSeq.step h (EdgeCollapserSeq.refl G₂)

theorem EdgeCollapserSeq.trans {V : Type u} {G₁ G₂ G₃ : WeightedGraph V}
    (h₁ : EdgeCollapserSeq G₁ G₂) (h₂ : EdgeCollapserSeq G₂ G₃) :
    EdgeCollapserSeq G₁ G₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact EdgeCollapserSeq.step hs (ih h₂)

/-- Every Edge Collapser sequence yields a levelwise simplicial collapse at every filtration scale
`t : WithTop ℝ`. -/
theorem edgeCollapserSeq_collapsesTo {V : Type u} [Finite V] {G G' : WeightedGraph V}
    (hseq : EdgeCollapserSeq G G') (t : WithTop ℝ) :
    PreAbstractSimplicialComplex.CollapsesTo (G.flagComplex t) (G'.flagComplex t) := by
  induction hseq with
  | refl => exact PreAbstractSimplicialComplex.CollapsesTo.refl _
  | @step G₁ _ _ hs _ ih =>
    obtain ⟨u, v, w', hdom, rfl⟩ := hs
    exact (G₁.collapsesTo_flagComplex_raiseEdgeWeight hdom t).trans ih

theorem edgeCollapserSeq_flagComplex_le {V : Type u} [Finite V] {G G' : WeightedGraph V}
    (hseq : EdgeCollapserSeq G G') (t : WithTop ℝ) :
    G'.flagComplex t ≤ G.flagComplex t :=
  (edgeCollapserSeq_collapsesTo hseq t).le

/-- **Edge Collapser Persistence-Homology Equivalence (`main.tex:130, 193, 224`):** Any valid
Edge Collapser sequence on a finite weighted graph induces an isomorphism on singular homology
at every filtration scale `t : WithTop ℝ` and every degree `q : ℕ`. -/
theorem edgeCollapserSeq_isIso_homology {V : Type u} [Finite V] {G G' : WeightedGraph V}
    (hseq : EdgeCollapserSeq G G') (t : WithTop ℝ)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (edgeCollapserSeq_flagComplex_le hseq t)))) :=
  collapsesTo_isIso_homology (edgeCollapserSeq_collapsesTo hseq t) R q

/-- **Naturality of Edge Collapser Homology Isomorphisms:** For `s ≤ t`, the levelwise homology
isomorphisms induced by `EdgeCollapserSeq` commute with filtration transition maps. -/
theorem edgeCollapserSeq_homology_naturality {V : Type u} [Finite V] {G G' : WeightedGraph V}
    (hseq : EdgeCollapserSeq G G') {s t : WithTop ℝ} (hst : s ≤ t)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (G'.flagComplex_mono hst))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (edgeCollapserSeq_flagComplex_le hseq t))) =
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (edgeCollapserSeq_flagComplex_le hseq s))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (G.flagComplex_mono hst))) := by
  rw [singularHomologyMap_polyhedronInclusion_comp, singularHomologyMap_polyhedronInclusion_comp]

/-- Levelwise inclusion of a graph obtained from `enclosingThresholdedGraph X` via Edge Collapser
into the full Vietoris–Rips complex `vrComplex X t`. -/
theorem giottoPh_pipeline_flagComplex_le {X : Type u} [Fintype X] [Nonempty X]
    [PseudoMetricSpace X] {G' : WeightedGraph X}
    (hseq : EdgeCollapserSeq (enclosingThresholdedGraph X) G') (t : ℝ) :
    G'.flagComplex (t : WithTop ℝ) ≤ vrComplex X t :=
  (edgeCollapserSeq_flagComplex_le hseq (t : WithTop ℝ)).trans
    (enclosingThreshold_flagComplex_le (X := X) t)

/-- **End-to-End `giotto-ph` Preprocessing Correctness Theorem (`main.tex:144, 226`):**
Thresholding the distance graph of a nonempty finite metric space `(X, d)` at `enclosingRadius X`
and then applying any valid Edge Collapser sequence yields a sparsified weighted graph `G'` whose
flag filtration includes into `vrComplex X` inducing an isomorphism on singular homology in every
degree `q : ℕ` at every filtration scale `t : ℝ`. -/
theorem giottoPh_enclosingRadius_edgeCollapser_isIso_homology {X : Type u} [Fintype X]
    [Nonempty X] [PseudoMetricSpace X] {G' : WeightedGraph X}
    (hseq : EdgeCollapserSeq (enclosingThresholdedGraph X) G') (t : ℝ)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (giottoPh_pipeline_flagComplex_le hseq t)))) := by
  have hcomp :=
    singularHomologyMap_polyhedronInclusion_comp
      (edgeCollapserSeq_flagComplex_le hseq (t : WithTop ℝ))
      (enclosingThreshold_flagComplex_le (X := X) t) R q
  have : IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion
        (edgeCollapserSeq_flagComplex_le hseq (t : WithTop ℝ))))) :=
    edgeCollapserSeq_isIso_homology hseq (t : WithTop ℝ) R q
  have : IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (enclosingThreshold_flagComplex_le (X := X) t)))) :=
    enclosingThreshold_isIso_homology (X := X) t R q
  rw [← hcomp]
  infer_instance

/-- **Naturality of the End-to-End `giotto-ph` Preprocessing Equivalence (`main.tex:144, 226`):**
For any filtration scales `s ≤ t`, the homology isomorphisms between the sparsified flag
filtration `G'` and the full Vietoris–Rips filtration commute with all persistence transition
maps `s ↪ t`. -/
theorem giottoPh_enclosingRadius_edgeCollapser_homology_naturality {X : Type u} [Fintype X]
    [Nonempty X] [PseudoMetricSpace X] {G' : WeightedGraph X}
    (hseq : EdgeCollapserSeq (enclosingThresholdedGraph X) G') {s t : ℝ} (hst : s ≤ t)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (G'.flagComplex_mono (WithTop.coe_le_coe.mpr hst)))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (giottoPh_pipeline_flagComplex_le hseq t))) =
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (giottoPh_pipeline_flagComplex_le hseq s))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (vrComplex_mono (X := X) hst))) := by
  rw [singularHomologyMap_polyhedronInclusion_comp, singularHomologyMap_polyhedronInclusion_comp]

end Papers.arxiv_2107_05412
