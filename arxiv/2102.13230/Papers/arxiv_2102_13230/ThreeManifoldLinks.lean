module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability
public import Papers.arxiv_2102_13230.Defs

import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Vertex-Link Properties and Edge-Star Cyclic Shells for 3-Manifold Triangulations

Formalizes the local vertex-link and shell-incidence properties of closed $3$-manifold
triangulations in Arocha and Fernández-Hidalgo (`arXiv:2102.13230`):

- **Section 1 (Triangle incidence and ridge chains)**:
  every $2$-simplex belongs to two distinct $3$-simplices (`exists_two_facets_of_triangle`,
  `exists_other_facet_of_triangle`), and any two $3$-simplices sharing a vertex $v$ are joined by
  a chain of $3$-simplices sharing $2$-simplices through $v$ (`exists_facet_chain_of_mem_vertex`,
  Observation 2.11; see `Extension.lean` for Observation 2.2).
- **Section 2 (Sphere-triangulation vertex links and non-orientable obstructions)**:
  the active vertex link of every vertex in a closed $3$-manifold triangulation is a combinatorial
  sphere triangulation (`isSphereTriangulation_activeComplex_link`), whereas $CE_5$ and $CE_6$ are
  not combinatorially orientable, excluding $3CE_5$ and $3CE_6$ (`not_spans_threeCE5`,
  `not_spans_threeCE6`, Observation 4.2).
- **Section 3 (Edge stars as $3CW_k$ cyclic shells)**:
  characterization of the $3$-simplices incident to an edge $\{t, b\}$ as a $3$-cyclic wheel
  $3CW_k$ (`exists_threeCW_of_edge`, `exists_edge_of_spans_threeCW`, Observation 3.2 and Lemma 4.9
  helper).

## Source correspondence

- `extend.tex` (Observation 2.11).
- `shells.tex` (Observation 3.2).
- `condition.tex` (Observation 4.2, Lemma 4.9).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex PaperLib.AbstractSimplicialComplex TauCeti

/-! ### 1. Triangle incidence, vertex intersections, and ridge-connected facet chains -/

section TriangleIncidence

variable {V : Type*} [DecidableEq V]

private lemma card_insert_of_notMem_eq {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    (hx : x ∉ s) (hs : s.card = 3) : (insert x s).card = 4 := by
  rw [Finset.card_insert_of_notMem hx, hs]

private lemma card_erase_of_mem_eq {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    (hx : x ∈ s) {n : ℕ} (hs : s.card = n + 1) : (s.erase x).card = n := by
  rw [Finset.card_erase_of_mem hx, hs, Nat.add_sub_cancel]

/-- In a closed $3$-manifold triangulation, every $2$-simplex $Y \in \Delta_2$ is contained in
two distinct $3$-simplices $X_1, X_2 \in \Delta_3$ with $X_1 \cap X_2 = Y$, and no other
$3$-simplex contains $Y$. -/
theorem exists_two_facets_of_triangle {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) {Y : Finset V} (hY : Y ∈ simplicesOfDim K 2) :
    ∃ X₁ ∈ simplicesOfDim K 3, ∃ X₂ ∈ simplicesOfDim K 3,
      X₁ ≠ X₂ ∧ X₁ ∩ X₂ = Y ∧ ∀ X ∈ simplicesOfDim K 3, Y ⊆ X → X = X₁ ∨ X = X₂ := by
  obtain ⟨hYK, hYcard⟩ := mem_simplicesOfDim_iff.mp hY
  obtain ⟨v, hvY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  have hLclosed : L.IsClosedWeakPseudomanifold 2 :=
    ((isThreeManifoldTriangulation_iff.mp hK).2 v).isClosedWeakPseudomanifold
  obtain ⟨hLw, hLbot⟩ := isClosedWeakPseudomanifold_iff.mp hLclosed
  let ρ := Y.erase v
  have hρcard : ρ.card = 2 := card_erase_of_mem_eq hvY hYcard
  have hρmem : ρ ∈ L := by
    rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton,
      Finset.insert_erase hvY]
    exact ⟨Finset.card_pos.mp (by omega), Finset.notMem_erase v Y, hYK⟩
  have hρridge : L.IsRidge 2 ρ := isRidge_iff.mpr ⟨hρmem, hρcard⟩
  obtain ⟨-, σ₁, σ₂, hσne, hinc⟩ := isInteriorRidge_iff_exists_pair.mp
    ((hLw.isBoundaryRidge_or_isInteriorRidge hρridge).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hLbot ρ))
  have hσ₁_mem : σ₁ ∈ L.incidentFacets 2 ρ := hinc.symm ▸ Set.mem_insert σ₁ {σ₂}
  have hσ₂_mem : σ₂ ∈ L.incidentFacets 2 ρ :=
    hinc.symm ▸ Set.mem_insert_of_mem σ₁ (Set.mem_singleton σ₂)
  obtain ⟨hσ₁L, hρσ₁, hσ₁c⟩ := mem_incidentFacets_iff.mp hσ₁_mem
  obtain ⟨hσ₂L, hρσ₂, hσ₂c⟩ := mem_incidentFacets_iff.mp hσ₂_mem
  obtain ⟨_, hvσ₁, hX₁K⟩ := mem_link_nonempty.mp hσ₁L
  obtain ⟨_, hvσ₂, hX₂K⟩ := mem_link_nonempty.mp hσ₂L
  rw [Finset.disjoint_singleton_right] at hvσ₁ hvσ₂
  rw [Finset.union_singleton] at hX₁K hX₂K
  let X₁ := insert v σ₁
  let X₂ := insert v σ₂
  have hX₁ : X₁ ∈ simplicesOfDim K 3 :=
    mem_simplicesOfDim_iff.mpr ⟨hX₁K, card_insert_of_notMem_eq hvσ₁ hσ₁c⟩
  have hX₂ : X₂ ∈ simplicesOfDim K 3 :=
    mem_simplicesOfDim_iff.mpr ⟨hX₂K, card_insert_of_notMem_eq hvσ₂ hσ₂c⟩
  have hYX₁ : Y ⊆ X₁ := by
    rw [← Finset.insert_erase hvY]; exact Finset.insert_subset_insert v hρσ₁
  have hYX₂ : Y ⊆ X₂ := by
    rw [← Finset.insert_erase hvY]; exact Finset.insert_subset_insert v hρσ₂
  have hXne : X₁ ≠ X₂ := fun heq ↦ hσne (by
    have h1 : X₁.erase v = σ₁ := Finset.erase_insert hvσ₁
    have h2 : X₂.erase v = σ₂ := Finset.erase_insert hvσ₂
    rw [← h1, ← h2, heq])
  have hinter : X₁ ∩ X₂ = Y := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hYX₁ hYX₂) ?_).symm
    have hlt4 : (X₁ ∩ X₂).card < 4 := by
      by_contra hge
      have e1 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left (s₁ := X₁) (s₂ := X₂))
        (by rw [(mem_simplicesOfDim_iff.mp hX₁).2]; omega)
      have e2 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right (s₁ := X₁) (s₂ := X₂))
        (by rw [(mem_simplicesOfDim_iff.mp hX₂).2]; omega)
      exact hXne (e1.symm.trans e2)
    omega
  refine ⟨X₁, hX₁, X₂, hX₂, hXne, hinter, fun X hX hYX ↦ ?_⟩
  obtain ⟨hXK, hXc⟩ := mem_simplicesOfDim_iff.mp hX
  have hvX : v ∈ X := hYX hvY
  let σ := X.erase v
  have hσinc : σ ∈ L.incidentFacets 2 ρ := by
    refine mem_incidentFacets_iff.mpr ⟨?_, ?_, card_erase_of_mem_eq hvX hXc⟩
    · rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton,
        Finset.insert_erase hvX]
      exact ⟨Finset.card_pos.mp (by rw [card_erase_of_mem_eq hvX hXc]; omega),
        Finset.notMem_erase v X, hXK⟩
    · exact Finset.erase_subset_erase v hYX
  rw [hinc] at hσinc
  rcases hσinc with h1 | h2
  · exact Or.inl (by rw [← Finset.insert_erase hvX]; exact congrArg (insert v) h1)
  · exact Or.inr (by
      rw [← Finset.insert_erase hvX]
      exact congrArg (insert v) (Set.mem_singleton_iff.mp h2))

/-- Given a $3$-simplex $X_1$ and a $2$-face $Y \subseteq X_1$, there is a unique other
$3$-simplex $X_2 \neq X_1$ containing $Y$, and $X_1 \cap X_2 = Y$. -/
theorem exists_other_facet_of_triangle {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (X₁ : SimplexOfDim K 3) {Y : Finset V}
    (hYX₁ : Y ⊆ X₁.1) (hYc : Y.card = 3) :
    ∃! X₂ : SimplexOfDim K 3, X₂ ≠ X₁ ∧ Y ⊆ X₂.1 := by
  have hY : Y ∈ simplicesOfDim K 2 := mem_simplicesOfDim_iff.mpr
    ⟨(K.isRelLowerSet_faces X₁.2.1).2 hYX₁ (Finset.card_pos.mp (by omega)), hYc⟩
  obtain ⟨A, hA, B, hB, hAB, hinter, hall⟩ := exists_two_facets_of_triangle hK hY
  rcases hall X₁.1 (mem_simplicesOfDim_iff.mpr X₁.2) hYX₁ with hX₁A | hX₁B
  · refine ⟨⟨B, mem_simplicesOfDim_iff.mp hB⟩,
      ⟨fun h ↦ hAB (hX₁A.symm.trans (congrArg Subtype.val h).symm),
        (Finset.subset_inter_iff.mp hinter.symm.subset).2⟩, fun Z ⟨hZX₁, hYZ⟩ ↦ ?_⟩
    rcases hall Z.1 (mem_simplicesOfDim_iff.mpr Z.2) hYZ with h1 | h2
    · exact absurd (Subtype.ext (h1.trans hX₁A.symm)) hZX₁
    · exact Subtype.ext h2
  · refine ⟨⟨A, mem_simplicesOfDim_iff.mp hA⟩,
      ⟨fun h ↦ hAB ((congrArg Subtype.val h).trans hX₁B),
        (Finset.subset_inter_iff.mp hinter.symm.subset).1⟩, fun Z ⟨hZX₁, hYZ⟩ ↦ ?_⟩
    rcases hall Z.1 (mem_simplicesOfDim_iff.mpr Z.2) hYZ with h1 | h2
    · exact Subtype.ext h1
    · exact absurd (Subtype.ext (h2.trans hX₁B.symm)) hZX₁

/-- **Observation 2.11**: In a closed $3$-manifold triangulation, any two $3$-simplices $X, Y$
containing a common vertex $v$ can be connected by a finite chain of $3$-simplices containing $v$
such that consecutive $3$-simplices share a $2$-simplex ($|Z_i \cap Z_{i+1}| = 3$). -/
theorem exists_facet_chain_of_mem_vertex {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) {v : V} {X Y : SimplexOfDim K 3}
    (hvX : v ∈ X.1) (hvY : v ∈ Y.1) :
    ∃ cs : List (SimplexOfDim K 3),
      cs.head? = some X ∧ cs.getLast? = some Y ∧ (∀ Z ∈ cs, v ∈ Z.1) ∧
        ∀ (i : ℕ) (hi : i + 1 < cs.length), ((cs[i]).1 ∩ (cs[i + 1]).1).card = 3 := by
  let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  have hLpm : L.IsPseudomanifold 2 :=
    ((isThreeManifoldTriangulation_iff.mp hK).2 v).isPseudomanifold
  let Tri := {σ : Finset V // σ ∈ L ∧ σ.card = 3}
  let mkTri : ∀ Z : SimplexOfDim K 3, v ∈ Z.1 → Tri := fun Z hvZ ↦
    ⟨Z.1.erase v, by
      rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton,
        Finset.insert_erase hvZ]
      exact ⟨Finset.card_pos.mp (by rw [card_erase_of_mem_eq hvZ Z.2.2]; omega),
        Finset.notMem_erase v Z.1, Z.2.1⟩,
      card_erase_of_mem_eq hvZ Z.2.2⟩
  let liftTri : Tri → SimplexOfDim K 3 := fun σ ↦
    ⟨insert v σ.1, by
      obtain ⟨_, hvσ, hins⟩ := mem_link_nonempty.mp σ.2.1
      rwa [Finset.union_singleton] at hins,
      by
        obtain ⟨_, hvσ, _⟩ := mem_link_nonempty.mp σ.2.1
        rw [Finset.disjoint_singleton_right] at hvσ
        exact card_insert_of_notMem_eq hvσ σ.2.2⟩
  have hlift_mem : ∀ σ : Tri, v ∈ (liftTri σ).1 := fun σ ↦ Finset.mem_insert_self v σ.1
  have hlift_mk : ∀ (Z : SimplexOfDim K 3) (hvZ : v ∈ Z.1), liftTri (mkTri Z hvZ) = Z :=
    fun Z hvZ ↦ Subtype.ext (by dsimp only [liftTri, mkTri]; exact Finset.insert_erase hvZ)
  have hrt := (isPseudomanifold_iff.mp hLpm).2 (mkTri X hvX) (mkTri Y hvY)
  suffices ∀ σ : Tri,
      Relation.ReflTransGen (fun τ₁ τ₂ : Tri ↦
        PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1) (mkTri X hvX) σ →
      ∃ cs : List (SimplexOfDim K 3),
        cs.head? = some X ∧ cs.getLast? = some (liftTri σ) ∧ (∀ Z ∈ cs, v ∈ Z.1) ∧
          ∀ (i : ℕ) (hi : i + 1 < cs.length), ((cs[i]).1 ∩ (cs[i + 1]).1).card = 3 by
    obtain ⟨cs, hh, hl, hvall, hstep⟩ := this (mkTri Y hvY) hrt
    rw [hlift_mk Y hvY] at hl
    exact ⟨cs, hh, hl, hvall, hstep⟩
  intro σ hwalk
  induction hwalk with
  | refl =>
    refine ⟨[X], rfl, ?_, fun Z hZ ↦ ?_, fun i hi ↦ by simp at hi⟩
    · simp [hlift_mk X hvX]
    · simp only [List.mem_singleton] at hZ; exact hZ ▸ hvX
  | @tail σ₁ σ₂ _ hadj ih =>
    obtain ⟨cs, hh, hl, hvall, hstep⟩ := ih
    have hcs_ne : cs ≠ [] := by intro h; rw [h] at hh; cases hh
    have hlast_eq : cs[cs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hcs_ne) (by omega)) =
        liftTri σ₁ := by
      rw [List.getLast?_eq_some_getLast hcs_ne, List.getLast_eq_getElem] at hl
      exact Option.some.inj hl
    obtain ⟨_, hcard2⟩ := ridgeAdjacent_iff_card_inter.mp hadj
    obtain ⟨_, hvσ₁, _⟩ := mem_link_nonempty.mp σ₁.2.1
    obtain ⟨_, hvσ₂, _⟩ := mem_link_nonempty.mp σ₂.2.1
    rw [Finset.disjoint_singleton_right] at hvσ₁ hvσ₂
    have hinter3 : ((liftTri σ₁).1 ∩ (liftTri σ₂).1).card = 3 := by
      have heq : (liftTri σ₁).1 ∩ (liftTri σ₂).1 = insert v (σ₁.1 ∩ σ₂.1) := by
        ext x; simp [liftTri]; tauto
      rw [heq, Finset.card_insert_of_notMem (fun h ↦ hvσ₁ (Finset.mem_inter.mp h).1), hcard2]
    refine ⟨cs ++ [liftTri σ₂], ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hcs_ne]; exact hh
    · simp
    · intro Z hZ
      rcases List.mem_append.mp hZ with h1 | h2
      · exact hvall Z h1
      · simp only [List.mem_singleton] at h2; exact h2 ▸ hlift_mem σ₂
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < cs.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
        exact hstep i hilt
      · have hieq : i = cs.length - 1 := by omega
        subst hieq
        rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hcs_ne) (by omega)),
          hlast_eq, List.getElem_append_right (by omega)]
        simp [hinter3]

end TriangleIncidence

/-! ### 2. Sphere-triangulation vertex links and non-orientable obstructions -/

section VertexLinkSurface

variable {V : Type*} [DecidableEq V]

private lemma oneSkeleton_reachable_of_isPseudomanifold {ι : Type*}
    {L : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hpure : L.IsPure d)
    (hpm : L.IsPseudomanifold d) {u v : ι} (hu : ({u} : Finset ι) ∈ L) (hv : ({v} : Finset ι) ∈ L) :
    L.oneSkeleton.Reachable u v := by
  classical
  obtain ⟨e₁, he₁L, hue₁, he₁c⟩ := hpure.exists_coface hu
  obtain ⟨e₂, he₂L, hve₂, he₂c⟩ := hpure.exists_coface hv
  have hrt := (isPseudomanifold_iff.mp hpm).2 ⟨e₁, he₁L, he₁c⟩ ⟨e₂, he₂L, he₂c⟩
  suffices ∀ τ : {σ : Finset ι // σ ∈ L ∧ σ.card = d + 1},
      Relation.ReflTransGen (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ L ∧ σ.card = d + 1} ↦
        PreAbstractSimplicialComplex.RidgeAdjacent d τ₁.1 τ₂.1) ⟨e₁, he₁L, he₁c⟩ τ →
      ∀ w ∈ τ.1, L.oneSkeleton.Reachable u w from
    this ⟨e₂, he₂L, he₂c⟩ hrt v (hve₂ (Finset.mem_singleton_self v))
  intro τ hwalk
  induction hwalk with
  | refl =>
    intro w hw; by_cases huw : u = w
    · exact huw ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj.mpr ⟨huw,
        (L.isRelLowerSet_faces he₁L).2 (Finset.insert_subset_iff.mpr
          ⟨hue₁ (Finset.mem_singleton_self u), Finset.singleton_subset_iff.mpr hw⟩)
          (Finset.insert_nonempty u {w})⟩)
  | @tail τ₁ τ₂ _ hadj ih =>
    intro w hw
    obtain ⟨_, hcard⟩ := ridgeAdjacent_iff_card_inter.mp hadj
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (τ₁.1 ∩ τ₂.1).card)
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    refine (ih z hz₁).trans ?_; by_cases hzw : z = w
    · exact hzw ▸ SimpleGraph.Reachable.refl z
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj.mpr ⟨hzw,
        (L.isRelLowerSet_faces τ₂.2.1).2 (Finset.insert_subset_iff.mpr
          ⟨hz₂, Finset.singleton_subset_iff.mpr hw⟩) (Finset.insert_nonempty z {w})⟩)

private lemma isLinkCycle_of_isCombinatorialSphere_one {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} (hL : L.IsCombinatorialSphere 1) : L.IsLinkCycle := by
  have hfin : L.IsFinite := by
    rw [isFinite_def]
    refine Set.Finite.of_finite_image (f := fun v : ι ↦ ({v} : Finset ι))
      (hL.finite_faces.subset ?_) fun _ _ _ _ h ↦ Finset.singleton_injective h
    rintro _ ⟨v, hv, rfl⟩; exact mem_vertices.mp hv
  have hpure : L.IsPure 1 := hL.isPure
  have hne : L ≠ ⊥ := by
    intro hbot; have hdim := hL.dimension_eq; rw [hbot, dimension_bot] at hdim; cases hdim
  refine isLinkCycle_iff.mpr ⟨hfin, hpure, hne,
    fun u hu v hv ↦ oneSkeleton_reachable_of_isPseudomanifold (by omega) hpure hL.isPseudomanifold
      (mem_vertices.mp hu) (mem_vertices.mp hv), fun u hu ↦ ?_⟩
  have hlink0 : (L.link {u}).IsCombinatorialSphere 0 :=
    hL.link_isCombinatorialSphere (mem_vertices.mp hu) (by simp)
  obtain ⟨a, b, hab, hlink_eq⟩ := PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff.mp
    hlink0
  have hset : {w : ι | L.oneSkeleton.Adj u w} = {a, b} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hmem : L.oneSkeleton.Adj u w ↔ ({w} : Finset ι) ∈ L.link {u} := by
      rw [PreAbstractSimplicialComplex.oneSkeleton_adj, mem_link_nonempty,
        Finset.disjoint_singleton_right, Finset.union_singleton, Finset.pair_comm]; simp
    rw [hmem, hlink_eq, mem_simplexBoundary]
    refine ⟨fun ⟨_, hss⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hlt := Finset.card_lt_card hss
      rw [Finset.card_singleton, Finset.card_pair hab] at hlt
      simpa using Finset.singleton_subset_iff.mp hss.subset
    · refine ⟨Finset.singleton_nonempty w, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · rcases h with rfl | rfl <;> simp
      · intro heq; have := congrArg Finset.card heq
        rw [Finset.card_singleton, Finset.card_pair hab] at this; omega
  rw [hset, Set.ncard_pair hab]

private lemma boundary_apply_single_sum {ι R : Type*} [LinearOrder ι] [Ring R]
    {K : AbstractSimplicialComplex ι} (c : TauCeti.OrderedSimplicialChain K R 2)
    (e : K.RealizationCell 1) :
    (TauCeti.OrderedSimplicialChain.boundary R 1 c) e =
      ∑ σ ∈ c.support, c σ * TauCeti.OrderedSimplicialChain.boundaryCell R σ e := by
  conv_lhs => rw [← c.sum_single]
  change (TauCeti.OrderedSimplicialChain.boundary R 1
    (∑ σ ∈ c.support, Finsupp.single σ (c σ))) e = _
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsingle : Finsupp.single σ (c σ) = c σ • Finsupp.single σ (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    Finsupp.smul_apply, smul_eq_mul]

/-- In a closed $3$-manifold triangulation, the active vertex link of every vertex is a
combinatorial sphere triangulation (`IsSphereTriangulation`). -/
theorem isSphereTriangulation_activeComplex_link {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (v : V) :
    (activeComplex (PreAbstractSimplicialComplex.link
      K.toPreAbstractSimplicialComplex {v})).IsSphereTriangulation := by
  let M := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  let A := activeComplex M
  have hAsph : A.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 := by
    rw [← isCombinatorialSphere_map_iff Subtype.val_injective, map_val_activeComplex]
    exact (isThreeManifoldTriangulation_iff.mp hK).2 v
  have hApure := hAsph.isPure
  have _ : Nonempty {w : V // ({w} : Finset V) ∈ M} := by
    obtain ⟨σ, hσM, hσc⟩ := exists_face_card_eq_of_dimension_eq
      (by rw [((isThreeManifoldTriangulation_iff.mp hK).2 v).dimension_eq]; rfl :
        dimension M = (2 : WithBot ℕ∞))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
    exact ⟨⟨w, (M.isRelLowerSet_faces hσM).2
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)⟩⟩
  have hfinA : Finite {w : V // ({w} : Finset V) ∈ M} := by
    have : Finite (A.toPreAbstractSimplicialComplex.faces :
        Set (Finset {w : V // ({w} : Finset V) ∈ M})) := hAsph.finite_faces.to_subtype
    exact Finite.of_injective
      (fun u : {w : V // ({w} : Finset V) ∈ M} ↦ (⟨{u}, A.singleton_mem u⟩ :
        A.toPreAbstractSimplicialComplex.faces))
      fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  let _ : Fintype {w : V // ({w} : Finset V) ∈ M} := Fintype.ofFinite _
  have hAconn : A.oneSkeleton.Connected :=
    ⟨fun u w ↦ oneSkeleton_reachable_of_isPseudomanifold (by omega) hApure hAsph.isPseudomanifold
      (A.singleton_mem u) (A.singleton_mem w)⟩
  have hAclosed : A.IsClosedSurfaceTriangulation := by
    refine isClosedSurfaceTriangulation_iff.mpr
      ⟨isSurfaceTriangulation_iff.mpr ⟨hfinA, hAconn, fun u ↦ Or.inl ?_⟩, fun u ↦ ?_⟩
    · rw [vertexLink_eq_link]
      exact isLinkCycle_of_isCombinatorialSphere_one
        (hAsph.link_isCombinatorialSphere (A.singleton_mem u) (by simp))
    · rw [isInteriorVertex_iff, vertexLink_eq_link]
      exact isLinkCycle_of_isCombinatorialSphere_one
        (hAsph.link_isCombinatorialSphere (A.singleton_mem u) (by simp))
  have ⟨heuler, horient⟩ : A.eulerChar = 2 ∧ A.IsCombinatoriallyOrientable := by
    let _ : LinearOrder {w : V // ({w} : Finset V) ∈ M} :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    have hAsph_lo : @PreAbstractSimplicialComplex.IsCombinatorialSphere
        {w : V // ({w} : Finset V) ∈ M} LinearOrder.toDecidableEq
        A.toPreAbstractSimplicialComplex 2 :=
      @Subsingleton.elim (DecidableEq {w : V // ({w} : Finset V) ∈ M})
        _ inferInstance LinearOrder.toDecidableEq ▸ hAsph
    have hAhom := isHomologySphere_of_isCombinatorialSphere ℚ hAsph_lo
    refine ⟨?_, ?_⟩
    · have hd : ∀ σ ∈ A, σ.card ≤ 3 := fun σ hσ ↦ by have := hApure.card_le hσ; omega
      have hsum := A.eulerChar_eq_sum_bettiNumber ℚ hd
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hAhom 0, hAhom 1, hAhom 2] at hsum
      norm_num at hsum; exact hsum
    · rw [isCombinatoriallyOrientable_iff_isOrientablePseudomanifold
        hAclosed.isSurfaceTriangulation]
      obtain ⟨z, hz_ker, hz_ne⟩ :
          ∃ z : TauCeti.OrderedSimplicialChain A ℚ 2,
            TauCeti.OrderedSimplicialChain.boundary ℚ 1 z = 0 ∧ z ≠ 0 := by
        have hbetti2 : A.bettiNumber ℚ 2 = 1 := by simpa using hAhom 2
        by_contra hall; push Not at hall
        have : Subsingleton (LinearMap.ker (A.orderedOutBoundary ℚ 2)) :=
          ⟨fun a b ↦ Subtype.ext (by
            rw [hall a.1 (LinearMap.mem_ker.mp a.2), hall b.1 (LinearMap.mem_ker.mp b.2)])⟩
        have : Subsingleton (A.SimplicialHomology ℚ 2) := inferInstance
        rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hbetti2
        exact absurd hbetti2 (by decide)
      obtain ⟨σ₀, hσ₀⟩ := Finsupp.ne_iff.mp hz_ne
      set q₀ : ℚ := z σ₀
      have hex_face : ∀ (e : A.RealizationCell 1) (σ : A.RealizationCell 2),
          e.1.1 ⊆ σ.1.1 → ∃ j : Fin 3, σ.face j = e := by
        intro e σ hsub
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hsub, σ.2, e.2] : (σ.1.1 \ e.1.1).card = 1)
        obtain ⟨hxσ, _⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
        have hdec : LinearOrder.toDecidableEq =
            (inferInstance : DecidableEq {w : V // ({w} : Finset V) ∈ M}) :=
          Subsingleton.elim _ _
        have himg := σ.image_vertexEmbedding; rw [hdec] at himg
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (himg.symm ▸ hxσ)
        refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
        have hfv := RealizationCell.face_val σ j; rw [hdec] at hfv
        rw [hfv, hj, ← Finset.sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self hsub]
      have hadj_pm : ∀ σ₁ σ₂ : A.RealizationCell 2,
          PreAbstractSimplicialComplex.RidgeAdjacent 2 σ₁.1.1 σ₂.1.1 →
          z σ₂ = z σ₁ ∨ z σ₂ = -z σ₁ := by
        intro σ₁ σ₂ hadj
        obtain ⟨hne1, hcard2⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hadj
        obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp hcard2
        have ha₁ : a ∈ σ₁.1.1 := (Finset.mem_inter.mp (he_eq ▸ Finset.mem_insert_self a {b})).1
        have ha₂ : a ∈ σ₂.1.1 := (Finset.mem_inter.mp (he_eq ▸ Finset.mem_insert_self a {b})).2
        have hb₁ : b ∈ σ₁.1.1 :=
          (Finset.mem_inter.mp (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
        have hb₂ : b ∈ σ₂.1.1 :=
          (Finset.mem_inter.mp (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        have hedgeA : ({a, b} : Finset _) ∈ A :=
          (A.isRelLowerSet_faces σ₁.1.2).2 (Finset.insert_subset_iff.mpr
            ⟨ha₁, Finset.singleton_subset_iff.mpr hb₁⟩) (Finset.insert_nonempty a {b})
        let e : A.RealizationCell 1 := ⟨⟨{a, b}, hedgeA⟩, Finset.card_pair hab⟩
        obtain ⟨j₁, hj₁⟩ := hex_face e σ₁ (Finset.insert_subset_iff.mpr
          ⟨ha₁, Finset.singleton_subset_iff.mpr hb₁⟩)
        obtain ⟨j₂, hj₂⟩ := hex_face e σ₂ (Finset.insert_subset_iff.mpr
          ⟨ha₂, Finset.singleton_subset_iff.mpr hb₂⟩)
        have hinc2 : (A.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).encard = 2 := by
          rw [← encard_neighbors_vertexLink_eq_incidentFacets hab]
          exact (isInteriorVertex_iff.mp (hAclosed.isInteriorVertex a)).encard_neighbors_eq_two
            (mem_vertices_vertexLink_iff.mpr
              (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hedgeA⟩))
        have honly : ∀ σ : A.RealizationCell 2, e.1.1 ⊆ σ.1.1 → σ = σ₁ ∨ σ = σ₂ := by
          intro σ hsub
          have hpair :
              A.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 = {σ₁.1.1, σ₂.1.1} := by
            have hsub_set : ({σ₁.1.1, σ₂.1.1} : Set (Finset _)) ⊆
                A.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1 :=
              fun _ h ↦ h.elim
                (· ▸ mem_incidentFacets_iff.mpr ⟨σ₁.1.2,
                  Finset.insert_subset_iff.mpr ⟨ha₁, Finset.singleton_subset_iff.mpr hb₁⟩, σ₁.2⟩)
                (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ mem_incidentFacets_iff.mpr ⟨σ₂.1.2,
                  Finset.insert_subset_iff.mpr ⟨ha₂, Finset.singleton_subset_iff.mpr hb₂⟩, σ₂.2⟩)
            refine (Set.eq_of_subset_of_ncard_le hsub_set ?_
              (finite_incidentFacets_of_finite_faces
                hAclosed.isSurfaceTriangulation.finite_faces 2 e.1.1)).symm
            have hn : (A.toPreAbstractSimplicialComplex.incidentFacets 2 e.1.1).ncard = 2 := by
              simpa [Set.ncard_def] using congrArg ENat.toNat hinc2
            rw [hn, Set.ncard_pair hne1]
          rcases (hpair ▸ mem_incidentFacets_iff.mpr ⟨σ.1.2, hsub, σ.2⟩ :
              σ.1.1 ∈ ({σ₁.1.1, σ₂.1.1} : Set (Finset _))) with h1 | h2
          · exact Or.inl (RealizationCell.ext h1)
          · exact Or.inr (RealizationCell.ext (Set.mem_singleton_iff.mp h2))
        have h0 := congrArg (fun f ↦ f e) hz_ker
        rw [boundary_apply_single_sum z e, Finsupp.zero_apply] at h0
        have hne_cell : σ₁ ≠ σ₂ := fun h ↦ hne1 (congrArg (fun x ↦ x.1.1) h)
        let S := z.support ∪ {σ₁, σ₂}
        have hsumS : ∑ σ ∈ S, z σ * TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ e = 0 := by
          rw [← h0]; refine (Finset.sum_subset Finset.subset_union_left fun σ _ hnot ↦ ?_).symm
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
        rw [Finset.sum_eq_add σ₁ σ₂ hne_cell
          (fun σ _ hnot ↦ by
            rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℚ σ e
              (fun hsub ↦ (honly σ hsub).elim hnot.1 hnot.2), mul_zero])
          (fun h ↦ (h (by simp [S])).elim) (fun h ↦ (h (by simp [S])).elim),
          ← hj₁, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hj₁,
          ← hj₂, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face] at hsumS
        rcases neg_one_pow_eq_or ℚ j₁.1 with hs1 | hs1 <;>
          rcases neg_one_pow_eq_or ℚ j₂.1 with hs2 | hs2 <;>
          rw [hs1, hs2] at hsumS <;> [right; left; left; right] <;> linarith
      have hall_pm : ∀ σ : A.RealizationCell 2, z σ = q₀ ∨ z σ = -q₀ := by
        intro σ
        have hrt := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
          hAsph.isPseudomanifold).2 ⟨σ₀.1.1, σ₀.1.2, σ₀.2⟩ ⟨σ.1.1, σ.1.2, σ.2⟩
        suffices ∀ τ : {s : Finset _ // s ∈ A.toPreAbstractSimplicialComplex ∧ s.card = 3},
            Relation.ReflTransGen (fun τ₁ τ₂ ↦
              PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
              ⟨σ₀.1.1, σ₀.1.2, σ₀.2⟩ τ →
            z ⟨⟨τ.1, τ.2.1⟩, τ.2.2⟩ = q₀ ∨ z ⟨⟨τ.1, τ.2.1⟩, τ.2.2⟩ = -q₀ from
          this ⟨σ.1.1, σ.1.2, σ.2⟩ hrt
        intro τ hwalk; induction hwalk with
        | refl => exact Or.inl rfl
        | @tail τ₁ τ₂ _ hadj ih =>
          rcases ih with ih1 | ih2
          · rcases hadj_pm ⟨⟨τ₁.1, τ₁.2.1⟩, τ₁.2.2⟩ ⟨⟨τ₂.1, τ₂.2.1⟩, τ₂.2.2⟩ hadj with h1 | h2
            · exact Or.inl (h1.trans ih1)
            · exact Or.inr (by rw [h2, ih1])
          · rcases hadj_pm ⟨⟨τ₁.1, τ₁.2.1⟩, τ₁.2.2⟩ ⟨⟨τ₂.1, τ₂.2.1⟩, τ₂.2.2⟩ hadj with h1 | h2
            · exact Or.inr (h1.trans ih2)
            · exact Or.inl (by rw [h2, ih2, neg_neg])
      let c : TauCeti.OrderedSimplicialChain A ℤ 2 :=
        Finsupp.equivFunOnFinite.symm fun σ ↦ if z σ = q₀ then 1 else -1
      have hc_val : ∀ σ : A.RealizationCell 2, (c σ : ℚ) * q₀ = z σ := by
        intro σ; change ((if z σ = q₀ then (1 : ℤ) else -1 : ℤ) : ℚ) * q₀ = z σ
        rcases hall_pm σ with h1 | h2
        · simp [h1]
        · by_cases heq : z σ = q₀
          · simp [heq]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), h2]; norm_num
      refine isOrientablePseudomanifold_iff.mpr
        ⟨hAclosed.isSurfaceTriangulation.isWeakPseudomanifold_two,
          hAclosed.isSurfaceTriangulation.finite_faces, c, ?_⟩
      rw [isFundamentalChain_iff_outBoundary_eq_zero (by omega)
        (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp hAclosed).2]
      refine ⟨fun σ ↦ ?_, ?_⟩
      · change (if z σ = q₀ then (1 : ℤ) else -1) = 1 ∨ (if z σ = q₀ then (1 : ℤ) else -1) = -1
        split_ifs <;> simp
      · rw [outBoundary_succ]; ext e
        have h0 := congrArg (fun f ↦ f e) hz_ker
        rw [boundary_apply_single_sum z e, Finsupp.zero_apply] at h0
        rw [boundary_apply_single_sum c e, Finsupp.zero_apply]
        let U : Finset (A.RealizationCell 2) := c.support ∪ z.support
        have hmul : ((∑ σ ∈ c.support,
            c σ * TauCeti.OrderedSimplicialChain.boundaryCell ℤ σ e : ℤ) : ℚ) * q₀ =
            ∑ σ ∈ U, z σ * TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ e := by
          rw [Finset.sum_subset (Finset.subset_union_left (s₁ := c.support) (s₂ := z.support))
            (fun σ _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
          rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Int.cast_mul]
          rw [mul_assoc, mul_comm _ q₀, ← mul_assoc, hc_val σ]; congr 1
          by_cases hsub : e.1.1 ⊆ σ.1.1
          · obtain ⟨j, hj⟩ := hex_face e σ hsub
            rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
              TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; push_cast; rfl
          · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ σ e hsub,
              TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℚ σ e hsub]
            simp
        have hsum0 : ∑ σ ∈ U, z σ * TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ e = 0 := by
          rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := c.support) (s₂ := z.support))
            (fun σ _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]; exact h0
        rw [hsum0] at hmul
        exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hσ₀)
  exact isSphereTriangulation_iff.mpr ⟨hAclosed, horient, heuler⟩

/-- The $2$-dimensional abstract simplicial complex on `Fin 5` spanned by `facetsCE5`. -/
def complexCE5 : AbstractSimplicialComplex (Fin 5) where
  faces := (PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE5)).faces
  isRelLowerSet_faces :=
    (PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE5)).isRelLowerSet_faces
  singleton_mem x := mem_ofFacetFinset_iff.mpr (by revert x; decide)

/-- The $2$-dimensional abstract simplicial complex on `Fin 6` spanned by `facetsCE6`. -/
def complexCE6 : AbstractSimplicialComplex (Fin 6) where
  faces := (PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE6)).faces
  isRelLowerSet_faces :=
    (PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE6)).isRelLowerSet_faces
  singleton_mem x := mem_ofFacetFinset_iff.mpr (by revert x; decide)

theorem complexCE5_toPreAbstractSimplicialComplex :
    complexCE5.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE5) := by
  ext σ; rfl

theorem complexCE6_toPreAbstractSimplicialComplex :
    complexCE6.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image facetsCE6) := by
  ext σ; rfl

private lemma mem_complexCE5_iff (σ : Finset (Fin 5)) :
    σ ∈ complexCE5 ↔ σ.Nonempty ∧ ∃ i : Fin 5, σ ⊆ facetsCE5 i := by
  rw [← mem_toPreAbstractSimplicialComplex]; exact mem_ofFacetFinset_iff.trans (by simp)

private lemma mem_complexCE6_iff (σ : Finset (Fin 6)) :
    σ ∈ complexCE6 ↔ σ.Nonempty ∧ ∃ i : Fin 6, σ ⊆ facetsCE6 i := by
  rw [← mem_toPreAbstractSimplicialComplex]; exact mem_ofFacetFinset_iff.trans (by simp)

/-- The exceptional $2$-cyclic shell $CE_5$ is not combinatorially orientable. -/
theorem not_isCombinatoriallyOrientable_complexCE5 : ¬ complexCE5.IsCombinatoriallyOrientable := by
  rw [isCombinatoriallyOrientable_iff_finset]; rintro ⟨o, halt, hcompat⟩
  have h5 : ∀ σ : Finset (Fin 5), (∃ i, σ ⊆ facetsCE5 i) → σ.Nonempty → σ ∈ complexCE5 :=
    fun _ h1 h2 ↦ (mem_complexCE5_iff _).mpr ⟨h2, h1⟩
  have ha0 := halt 0 1 2 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha0' := halt 1 0 2 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha1 := halt 1 2 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha1' := halt 2 1 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha2 := halt 4 2 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha2' := halt 2 4 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha3 := halt 0 4 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha3' := halt 4 0 3 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have ha4 := halt 0 1 4 (by decide) (by decide) (by decide) (h5 _ (by decide) (by decide))
  have hc12 := hcompat 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h5 _ (by decide) (by decide)) (h5 _ (by decide) (by decide))
  have hc23 := hcompat 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h5 _ (by decide) (by decide)) (h5 _ (by decide) (by decide))
  have hc43 := hcompat 4 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h5 _ (by decide) (by decide)) (h5 _ (by decide) (by decide))
  have hc04 := hcompat 0 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h5 _ (by decide) (by decide)) (h5 _ (by decide) (by decide))
  have hc01 := hcompat 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h5 _ (by decide) (by decide)) (h5 _ (by decide) (by decide))
  have e1 : o 1 2 0 = o 0 1 2 := by rw [ha0'.2, ha0.1, Bool.not_not]
  have e2 : o 2 3 1 = o 1 2 3 := by rw [ha1'.2, ha1.1, Bool.not_not]
  have e3 : o 2 3 4 = o 4 2 3 := by rw [ha2'.2, ha2.1, Bool.not_not]
  have e4 : o 4 3 0 = o 0 4 3 := by rw [ha3'.2, ha3.1, Bool.not_not]
  rw [e1] at hc12; rw [e2, e3] at hc23; rw [ha2.2, e4] at hc43; rw [ha4.2] at hc04
  cases h0 : o 0 1 2 <;> cases h1 : o 1 2 3 <;> cases h2 : o 4 2 3 <;>
    cases h3 : o 0 4 3 <;> cases h4 : o 0 1 4 <;>
    simp only [h0, h1, h2, h3, h4, Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
      at hc12 hc23 hc43 hc04 hc01

/-- The exceptional $2$-cyclic shell $CE_6$ is not combinatorially orientable. -/
theorem not_isCombinatoriallyOrientable_complexCE6 : ¬ complexCE6.IsCombinatoriallyOrientable := by
  rw [isCombinatoriallyOrientable_iff_finset]; rintro ⟨o, halt, hcompat⟩
  have h6 : ∀ σ : Finset (Fin 6), (∃ i, σ ⊆ facetsCE6 i) → σ.Nonempty → σ ∈ complexCE6 :=
    fun _ h1 h2 ↦ (mem_complexCE6_iff _).mpr ⟨h2, h1⟩
  have ha0 := halt 0 1 2 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha0' := halt 1 0 2 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha1 := halt 1 2 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha1' := halt 2 1 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha2 := halt 4 2 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha2' := halt 2 4 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha3 := halt 0 4 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha3' := halt 4 0 3 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha4 := halt 3 0 5 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha4' := halt 0 3 5 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have ha5 := halt 0 2 5 (by decide) (by decide) (by decide) (h6 _ (by decide) (by decide))
  have hc12 := hcompat 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have hc23 := hcompat 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have hc43 := hcompat 4 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have hc03 := hcompat 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have hc05 := hcompat 0 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have hc02 := hcompat 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (h6 _ (by decide) (by decide)) (h6 _ (by decide) (by decide))
  have e1 : o 1 2 0 = o 0 1 2 := by rw [ha0'.2, ha0.1, Bool.not_not]
  have e2 : o 2 3 1 = o 1 2 3 := by rw [ha1'.2, ha1.1, Bool.not_not]
  have e3 : o 2 3 4 = o 4 2 3 := by rw [ha2'.2, ha2.1, Bool.not_not]
  have e4 : o 4 3 0 = o 0 4 3 := by rw [ha3'.2, ha3.1, Bool.not_not]
  have e5 : o 0 5 3 = o 3 0 5 := by rw [ha4'.2, ha4.1, Bool.not_not]
  rw [e1] at hc12; rw [e2, e3] at hc23; rw [ha2.2, e4] at hc43
  rw [ha3.2, ha4.1] at hc03; rw [e5, ha5.2] at hc05; rw [ha0.2] at hc02
  cases h0 : o 0 1 2 <;> cases h1 : o 1 2 3 <;> cases h2 : o 4 2 3 <;>
    cases h3 : o 0 4 3 <;> cases h4 : o 3 0 5 <;> cases h5 : o 0 2 5 <;>
    simp only [h0, h1, h2, h3, h4, h5, Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
      at hc12 hc23 hc43 hc03 hc05 hc02

private lemma not_spans_lift_of_not_orientable {k m : ℕ} {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (H : Fin k → SimplexOfDim K 3)
    (M : Fin m → Finset (Fin m)) (hm0 : 0 < m) (hM_cov : ∀ x : Fin m, ∃ j : Fin m, x ∈ M j)
    (Lbase : AbstractSimplicialComplex (Fin m))
    (hLbase : Lbase.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image M))
    (hnon : ¬ Lbase.IsCombinatoriallyOrientable) :
    ¬ SpansShell (fun i ↦ (H i).1) (liftFacets M) := by
  rintro hspan
  obtain ⟨e⟩ := spansShell_iff.mp hspan
  let PH := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image fun i ↦ (H i).1)
  let PM := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image (liftFacets M))
  have hnone_PM : ({(none : Option (Fin m))} : Finset (Option (Fin m))) ∈ PM :=
    mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty _, liftFacets M ⟨0, hm0⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.singleton_subset_iff.mpr (by rw [liftFacets_apply]; exact Finset.mem_insert_self _ _)⟩
  have hsome_PM : ∀ x : Fin m, ({(some x : Option (Fin m))} : Finset (Option (Fin m))) ∈ PM :=
    fun x ↦
      let ⟨j, hj⟩ := hM_cov x
      mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty _, liftFacets M j,
        Finset.mem_image_of_mem _ (Finset.mem_univ j),
        Finset.singleton_subset_iff.mpr (by rw [liftFacets_apply]; simp [hj])⟩
  let v_act := e.symm ⟨none, hnone_PM⟩
  let v : V := v_act.1
  let Lk := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
  have horient := (isSphereTriangulation_iff.mp
    (isSphereTriangulation_activeComplex_link hK v)).2.1
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp horient
  have hv_not : ∀ x : Fin m, (e.symm ⟨some x, hsome_PM x⟩).1 ≠ v := fun x hx ↦ by
    have heq := EquivLike.injective e.symm (Subtype.ext hx)
    cases congrArg Subtype.val heq
  have hlift_Lk : ∀ s : Finset (Fin m), s.Nonempty → s ∈ Lbase →
      s.image (fun x ↦ (e.symm ⟨some x, hsome_PM x⟩).1) ∈ Lk := by
    intro s hsne hsL
    rw [← mem_toPreAbstractSimplicialComplex, hLbase, mem_ofFacetFinset_iff] at hsL
    obtain ⟨_, F, hF, hsubF⟩ := hsL
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    let S_opt : Finset {y : Option (Fin m) // ({y} : Finset (Option (Fin m))) ∈ PM} :=
      insert ⟨none, hnone_PM⟩ (s.attach.image fun x ↦ ⟨some x.1, hsome_PM x.1⟩)
    have hS_act : S_opt ∈ activeComplex PM := by
      rw [mem_activeComplex_iff, mem_ofFacetFinset_iff]
      refine ⟨Finset.map_nonempty.mpr (Finset.insert_nonempty _ _), liftFacets M j,
        Finset.mem_image_of_mem _ (Finset.mem_univ j), fun y hy ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      simp only [S_opt, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hz
      rcases hz with rfl | ⟨x, hx, rfl⟩
      · rw [liftFacets_apply]; exact Finset.mem_insert_self _ _
      · rw [liftFacets_apply]; exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (hsubF hx))
    have hpre := (e.symm.image_mem_iff S_opt).mpr (mem_toPreAbstractSimplicialComplex.mpr hS_act)
    rw [mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff, mem_ofFacetFinset_iff] at hpre
    obtain ⟨_, G, hG, hsubG⟩ := hpre
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
    rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton]
    refine ⟨hsne.image _, fun hv_in ↦ ?_, (K.isRelLowerSet_faces (H i).2.1).2
      (Finset.insert_subset_iff.mpr ⟨hsubG (Finset.mem_map_of_mem _
        (Finset.mem_image_of_mem e.symm (Finset.mem_insert_self _ _))), fun z hz ↦ ?_⟩)
      (Finset.insert_nonempty v _)⟩
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv_in; exact hv_not x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hsubG (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem e.symm
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))))
  let g : Fin m → {w : V // ({w} : Finset V) ∈ Lk} := fun x ↦
    ⟨(e.symm ⟨some x, hsome_PM x⟩).1,
      by simpa using hlift_Lk {x} (Finset.singleton_nonempty x) (Lbase.singleton_mem x)⟩
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    have h2 : e.symm ⟨some x, hsome_PM x⟩ = e.symm ⟨some y, hsome_PM y⟩ :=
      Subtype.ext (Subtype.mk.inj hxy)
    exact Option.some.inj (Subtype.mk.inj (EquivLike.injective e.symm h2))
  have htriple_mem : ∀ a b c : Fin m, ({a, b, c} : Finset (Fin m)) ∈ Lbase →
      ({g a, g b, g c} : Finset {w : V // ({w} : Finset V) ∈ Lk}) ∈ activeComplex Lk := by
    intro a b c habc
    rw [mem_activeComplex_iff, map_eq_image]
    convert hlift_Lk {a, b, c} (Finset.insert_nonempty a _) habc using 1
    ext z; simp [g]
  apply hnon; rw [isCombinatoriallyOrientable_iff_finset]
  exact ⟨fun a b c ↦ o (g a) (g b) (g c),
    fun a b c hab hbc hac hm ↦ halt _ _ _ (hg_inj.ne hab) (hg_inj.ne hbc) (hg_inj.ne hac)
      (htriple_mem a b c hm),
    fun a b c d hab hac hbc had hbd hcd hm1 hm2 ↦
      hcompat _ _ _ _ (hg_inj.ne hab) (hg_inj.ne hac) (hg_inj.ne hbc)
        (hg_inj.ne had) (hg_inj.ne hbd) (hg_inj.ne hcd)
        (htriple_mem a b c hm1) (htriple_mem a b d hm2)⟩

/-- **Observation 4.2 ($3CE_5$ case)**: In a closed $3$-manifold triangulation, no $5$-tuple of
$3$-simplices spans a shell isomorphic to $3CE_5$. -/
theorem not_spans_threeCE5 {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (H : Fin 5 → SimplexOfDim K 3) :
    ¬ SpansShell (fun i ↦ (H i).1) facets3CE5 :=
  not_spans_lift_of_not_orientable hK H facetsCE5 (by decide) (by decide) complexCE5 rfl
    not_isCombinatoriallyOrientable_complexCE5

/-- **Observation 4.2 ($3CE_6$ case)**: In a closed $3$-manifold triangulation, no $6$-tuple of
$3$-simplices spans a shell isomorphic to $3CE_6$. -/
theorem not_spans_threeCE6 {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) (H : Fin 6 → SimplexOfDim K 3) :
    ¬ SpansShell (fun i ↦ (H i).1) facets3CE6 :=
  not_spans_lift_of_not_orientable hK H facetsCE6 (by decide) (by decide) complexCE6 rfl
    not_isCombinatoriallyOrientable_complexCE6

end VertexLinkSurface

/-! ### 3. Edge stars as $3CW_k$ cyclic shells -/

section EdgeStars

variable {V : Type*} [DecidableEq V]

private lemma card_four_of_pair_union_pair {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma cycNext_inj {k : ℕ} (hk : 0 < k) : Function.Injective (cycNext hk) :=
  fun x y h ↦ by simpa [cycPrev_cycNext] using congrArg (cycPrev hk) h

private lemma cycNext_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycNext (by omega : 0 < k) i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [cycNext_val] at hv
  by_cases hlast : i.1 + 1 = k
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma facets3CW_eq_of_pos {k : ℕ} (hk : 0 < k) (i : Fin k) :
    facets3CW k i = {⟨i.1, by omega⟩, ⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk; omega⟩,
      ⟨k, by omega⟩, ⟨k + 1, by omega⟩} :=
  facets3CW_apply hk i

private lemma card_facets3CW {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : (facets3CW k i).card = 4 := by
  rw [facets3CW_eq_of_pos (by omega) i]
  refine card_four_of_pair_union_pair (fun h ↦ ?_) (fun h ↦ by simp at h)
    (fun h ↦ by simp at h; omega) (fun h ↦ by simp at h; omega)
    (fun h ↦ by simp at h; have := Nat.mod_lt (i.1 + 1) (by omega : 0 < k); omega)
    (fun h ↦ by simp at h; have := Nat.mod_lt (i.1 + 1) (by omega : 0 < k); omega)
  have hv := congrArg Fin.val h; dsimp only at hv
  by_cases hlast : i.1 + 1 = k
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma pair_cycNext_injective {α : Type*} [DecidableEq α] {k : ℕ} (hk : 3 ≤ k)
    {u : Fin k → α} (hu : Function.Injective u) {t b : α}
    (hut : ∀ i, u i ≠ t) (hub : ∀ i, u i ≠ b) :
    Function.Injective (fun i : Fin k ↦
      ({u i, u (cycNext (by omega) i), t, b} : Finset α)) := by
  have hk0 : 0 < k := by omega
  intro i j hset
  dsimp only at hset
  by_contra hne
  have h1 : u i ∈ ({u j, u (cycNext hk0 j), t, b} : Finset α) := by rw [← hset]; simp
  have h2 : u (cycNext hk0 i) ∈ ({u j, u (cycNext hk0 j), t, b} : Finset α) := by
    rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, hut, hub, or_false] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact cycNext_ne_self hk i (hu (h2.trans h1.symm))
  · exact hne (hu h1)
  · have hv1 := congrArg Fin.val (hu h1)
    have hv2 := congrArg Fin.val (hu h2)
    simp only [cycNext_val] at hv1 hv2
    by_cases hj : j.1 + 1 = k
    · rw [hj, Nat.mod_self] at hv1; rw [hv1, zero_add, Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1
      by_cases hi : i.1 + 1 = k
      · rw [hi, Nat.mod_self] at hv2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · exact cycNext_ne_self hk i (hu (h1.trans h2.symm)).symm

private lemma card_inter_fin_cycPair {k : ℕ} (hk : 3 ≤ k) {i j : Fin k} (hij : i.1 < j.1) :
    (({i, cycNext (by omega) i} : Finset (Fin k)) ∩
      {j, cycNext (by omega) j}).card =
      if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then 1 else 0 := by
  have hk0 : 0 < k := by omega
  have hni : (cycNext hk0 i).1 = i.1 + 1 := by
    rw [cycNext_val]; exact Nat.mod_eq_of_lt (by omega)
  split_ifs with hcond
  · have heq : ({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j} =
        {if j.1 = i.1 + 1 then j else i} := by
      rcases hcond with hj1 | ⟨hi0, hjlast⟩
      · have hnix : cycNext hk0 i = j := Fin.ext (hni.trans hj1.symm)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), hnix]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inl h⟩⟩
        rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by omega)
        · have hv := congrArg Fin.val (h1.symm.trans h2); simp only [cycNext_val] at hv
          by_cases hl : j.1 + 1 = k
          · rw [hl, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        · exact h1
        · exact h1
      · have hnjx : cycNext hk0 j = i :=
          Fin.ext (by simp [cycNext_val, hi0, show j.1 + 1 = k by omega])
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hnjx]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ ⟨Or.inl h, Or.inr h⟩⟩
        rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · have hv := congrArg Fin.val (h1.symm.trans h2); rw [hni] at hv; omega
        · exact absurd (h1.symm.trans h2) (cycNext_ne_self hk i)
    rw [heq, Finset.card_singleton]
  · push Not at hcond
    refine Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
    · have := congrArg Fin.val h2; omega
    · have hv := congrArg Fin.val h2; simp only [cycNext_val] at hv
      by_cases hl : j.1 + 1 = k
      · rw [hl, Nat.mod_self] at hv; exact hcond.2 hv (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hv := congrArg Fin.val h2; rw [hni] at hv; exact hcond.1 hv.symm
    · have hv := congrArg Fin.val (cycNext_inj hk0 h2); omega

private lemma singleton_mem_facets3CW {k : ℕ} (hk : 0 < k) (m : Fin (k + 2)) :
    ({m} : Finset (Fin (k + 2))) ∈
      PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image (facets3CW k)) :=
  mem_ofFacetFinset_iff.mpr (by
    by_cases h1 : m.1 < k
    · refine ⟨Finset.singleton_nonempty m, facets3CW k ⟨m.1, h1⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [facets3CW_eq_of_pos hk]; simp
    · refine ⟨Finset.singleton_nonempty m, facets3CW k ⟨0, hk⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [facets3CW_eq_of_pos hk]
      simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
      right; right; have hm := m.isLt; by_cases h2 : m.1 = k
      · left; exact Fin.ext h2
      · right; exact Fin.ext (by dsimp only; omega))

/-- **Observation 3.2**: In a closed $3$-manifold triangulation, for every edge
$\{t, b\} \in \Delta_1$ ($t \ne b$), there exist $k \ge 3$ and an injective enumeration
$H : \mathrm{Fin}\,k \to \Delta_3$ of all $3$-simplices containing $\{t, b\}$ such that
`IsCyclicShellFacets 3 k (fun i ↦ (H i).1)` and `SpansShell (fun i ↦ (H i).1) (facets3CW k)`
hold. -/
theorem exists_threeCW_of_edge {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) {t b : V} (htb : t ≠ b)
    (hedge : ({t, b} : Finset V) ∈ simplicesOfDim K 1) :
    ∃ (k : ℕ) (H : Fin k → SimplexOfDim K 3),
      3 ≤ k ∧ Function.Injective H ∧
      (∀ X : SimplexOfDim K 3, ({t, b} : Finset V) ⊆ X.1 ↔ ∃ i : Fin k, H i = X) ∧
      IsCyclicShellFacets 3 k (fun i ↦ (H i).1) ∧
      SpansShell (fun i ↦ (H i).1) (facets3CW k) := by
  let Lt := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t}
  have htbK : ({t, b} : Finset V) ∈ K := (mem_simplicesOfDim_iff.mp hedge).1
  have hbLt : ({b} : Finset V) ∈ Lt := by
    rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton]
    exact ⟨Finset.singleton_nonempty b, by simp [htb], htbK⟩
  let Ltb := Lt.link {b}
  have hLtb_cyc : Ltb.IsLinkCycle := isLinkCycle_of_isCombinatorialSphere_one
    (((isThreeManifoldTriangulation_iff.mp hK).2 t).link_isCombinatorialSphere hbLt (by simp))
  set k : ℕ := Ltb.vertices.ncard
  obtain ⟨c, hc_inj, hc_range, hc_adj⟩ :
      ∃ c : Fin k → V, Function.Injective c ∧ Ltb.vertices = Set.range c ∧
        ∀ i j, Ltb.oneSkeleton.Adj (c i) (c j) ↔ cycAdj k i j := hLtb_cyc.exists_cyclic_enum
  have hk3 : 3 ≤ k := hLtb_cyc.three_le_ncard_vertices
  have hk0 : 0 < k := by omega
  have hc_mem : ∀ i : Fin k, ({c i} : Finset V) ∈ Ltb := fun i ↦
    mem_vertices.mp (by rw [hc_range]; exact Set.mem_range_self i)
  have hc_ne_b : ∀ i : Fin k, c i ≠ b := fun i h ↦ by
    obtain ⟨_, hdisj, _⟩ := mem_link_nonempty.mp (hc_mem i)
    exact Finset.disjoint_singleton_right.mp hdisj (by simp [h])
  have hc_ne_t : ∀ i : Fin k, c i ≠ t := fun i h ↦ by
    obtain ⟨_, _, hmemLt⟩ := mem_link_nonempty.mp (hc_mem i)
    obtain ⟨_, hdisj, _⟩ := mem_link_nonempty.mp hmemLt
    exact Finset.disjoint_singleton_right.mp hdisj (by simp [h])
  have hnext_ne : ∀ i : Fin k, cycNext hk0 i ≠ i := cycNext_ne_self hk3
  have hface_K : ∀ i : Fin k, ({c i, c (cycNext hk0 i), t, b} : Finset V) ∈ K := by
    intro i
    obtain ⟨_, hpair⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp
      ((hc_adj i (cycNext hk0 i)).mpr (cycAdj_iff.mpr (Or.inl (cycNext_val hk0 i))))
    obtain ⟨_, _, hLt⟩ := mem_link_nonempty.mp hpair
    obtain ⟨_, _, hmem⟩ := mem_link_nonempty.mp hLt
    rw [← mem_toPreAbstractSimplicialComplex]; convert hmem using 1
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  have hcard_H : ∀ i : Fin k, ({c i, c (cycNext hk0 i), t, b} : Finset V).card = 4 := fun i ↦
    card_four_of_pair_union_pair (hc_inj.ne (hnext_ne i).symm) htb
      (hc_ne_t i) (hc_ne_b i) (hc_ne_t (cycNext hk0 i)) (hc_ne_b (cycNext hk0 i))
  let H : Fin k → SimplexOfDim K 3 :=
    fun i ↦ ⟨{c i, c (cycNext hk0 i), t, b}, hface_K i, hcard_H i⟩
  have hH_val_inj := pair_cycNext_injective hk3 hc_inj hc_ne_t hc_ne_b
  have hH_inj : Function.Injective H := fun i j hij ↦ hH_val_inj (congrArg Subtype.val hij)
  have hH_cyc : IsCyclicShellFacets 3 k (fun i ↦ (H i).1) :=
    isCyclicShellFacets_iff.mpr ⟨by omega, hk3, hH_val_inj, hcard_H, fun i j hij ↦ by
    have hinter_eq : (H i).1 ∩ (H j).1 =
        (({c i, c (cycNext hk0 i)} : Finset V) ∩ {c j, c (cycNext hk0 j)}) ∪ {t, b} := by
      ext x; simp only [H, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hx1, hx2⟩
        rcases hx1 with rfl | rfl | rfl | rfl
        · left; exact ⟨Or.inl rfl, by
            rcases hx2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h (hc_ne_t i)
            · exact absurd h (hc_ne_b i)⟩
        · left; exact ⟨Or.inr rfl, by
            rcases hx2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h (hc_ne_t (cycNext hk0 i))
            · exact absurd h (hc_ne_b (cycNext hk0 i))⟩
        · right; exact Or.inl rfl
        · right; exact Or.inr rfl
      · rintro (⟨h1, h2⟩ | h | h)
        · rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp [h2]
        · simp [h]
        · simp [h]
    have hdisj : Disjoint (({c i, c (cycNext hk0 i)} : Finset V) ∩
        {c j, c (cycNext hk0 j)}) {t, b} :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx1).1 with rfl | h
        · simp only [Finset.mem_insert, Finset.mem_singleton, hc_ne_t, hc_ne_b] at hx2
          exact hx2.elim id id
        · rw [Finset.mem_singleton.mp h] at hx2
          simp only [Finset.mem_insert, Finset.mem_singleton, hc_ne_t, hc_ne_b] at hx2
          exact hx2.elim id id
    have himg_inter : (({c i, c (cycNext hk0 i)} : Finset V) ∩ {c j, c (cycNext hk0 j)}) =
        (({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j}).image c := by
      ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · rcases h1 with rfl | rfl
        · exact ⟨i, ⟨Or.inl rfl, h2.elim (fun h ↦ Or.inl (hc_inj h))
            (fun h ↦ Or.inr (hc_inj h))⟩, rfl⟩
        · exact ⟨cycNext hk0 i, ⟨Or.inr rfl, h2.elim (fun h ↦ Or.inl (hc_inj h))
            (fun h ↦ Or.inr (hc_inj h))⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨hr1.elim (· ▸ Or.inl rfl) (· ▸ Or.inr rfl),
          hr2.elim (· ▸ Or.inl rfl) (· ▸ Or.inr rfl)⟩
    rw [hinter_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair htb, himg_inter,
      Finset.card_image_of_injective _ hc_inj, card_inter_fin_cycPair hk3 hij]
    split_ifs <;> omega⟩
  have hH_all : ∀ X : SimplexOfDim K 3, ({t, b} : Finset V) ⊆ X.1 ↔ ∃ i : Fin k, H i = X := by
    intro X; refine ⟨fun hsub ↦ ?_, fun ⟨i, hi⟩ ↦ by
      rw [← hi]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [H]⟩
    obtain ⟨x, y, hxy, hdiff⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_sdiff_of_subset hsub, X.2.2, Finset.card_pair htb] :
        (X.1 \ {t, b}).card = 2)
    have hmem_diff : ∀ z ∈ ({x, y} : Finset V), z ∈ X.1 ∧ z ∉ ({t, b} : Finset V) := fun z hz ↦
      Finset.mem_sdiff.mp (hdiff ▸ hz)
    have hpair_Ltb : ({x, y} : Finset V) ∈ Ltb := by
      have hx_tb := (hmem_diff x (by simp)).2; have hy_tb := (hmem_diff y (by simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_tb hy_tb
      rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton,
        mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton]
      refine ⟨Finset.insert_nonempty x {y}, by simp [Ne.symm hx_tb.2, Ne.symm hy_tb.2],
        Finset.insert_nonempty b _, by simp [htb, Ne.symm hx_tb.1, Ne.symm hy_tb.1],
        (K.isRelLowerSet_faces X.2.1).2 (fun z hz ↦ ?_) (Finset.insert_nonempty t _)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzt | hzb | hzx | hzy
      · exact hzt ▸ hsub (by simp)
      · exact hzb ▸ hsub (by simp)
      · exact hzx ▸ (hmem_diff x (by simp)).1
      · exact hzy ▸ (hmem_diff y (by simp)).1
    have hx_vert : x ∈ Ltb.vertices := mem_vertices.mpr ((Ltb.isRelLowerSet_faces hpair_Ltb).2
      (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty x))
    have hy_vert : y ∈ Ltb.vertices := mem_vertices.mpr ((Ltb.isRelLowerSet_faces hpair_Ltb).2
      (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty y))
    rw [hc_range] at hx_vert hy_vert
    obtain ⟨i, rfl⟩ := hx_vert; obtain ⟨j, rfl⟩ := hy_vert
    have hX_eq : X.1 = {c i, c j, t, b} := by
      rw [← Finset.sdiff_union_of_subset hsub, hdiff]
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases (cycAdj_iff_eq_next_or_prev hk0 i j).mp ((hc_adj i j).mp
        (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hxy, hpair_Ltb⟩)) with rfl | rfl
    · exact ⟨i, Subtype.ext hX_eq.symm⟩
    · refine ⟨cycPrev hk0 i, Subtype.ext ?_⟩
      dsimp only [H]; rw [cycNext_cycPrev, hX_eq]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let f : Fin (k + 2) → V := fun m ↦
    if h1 : m.1 < k then c ⟨m.1, h1⟩ else if m.1 = k then t else b
  have hf_lt : ∀ (r : ℕ) (hr : r < k), f ⟨r, by omega⟩ = c ⟨r, hr⟩ := fun r hr ↦ by
    dsimp only [f]; rw [dite_eq_left hr]
  have hf_k : f ⟨k, by omega⟩ = t := by simp [f]
  have hf_k1 : f ⟨k + 1, by omega⟩ = b := by simp [f]
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    by_cases h1 : m₁.1 < k <;> by_cases h2 : m₂.1 < k
    · have hfm1 : f m₁ = c ⟨m₁.1, h1⟩ := by dsimp only [f]; rw [dite_eq_left h1]
      have hfm2 : f m₂ = c ⟨m₂.1, h2⟩ := by dsimp only [f]; rw [dite_eq_left h2]
      rw [hfm1, hfm2] at heq
      have hcinj : (⟨m₁.1, h1⟩ : Fin k) = ⟨m₂.1, h2⟩ := hc_inj heq
      exact Fin.ext (congrArg (fun x : Fin k ↦ x.1) hcinj)
    · have hfm1 : f m₁ = c ⟨m₁.1, h1⟩ := by dsimp only [f]; rw [dite_eq_left h1]
      have hfm2 : f m₂ = if m₂.1 = k then t else b := by dsimp only [f]; rw [dite_eq_right h2]
      rw [hfm1, hfm2] at heq
      split_ifs at heq <;> [exact absurd heq (hc_ne_t _); exact absurd heq (hc_ne_b _)]
    · have hfm1 : f m₁ = if m₁.1 = k then t else b := by dsimp only [f]; rw [dite_eq_right h1]
      have hfm2 : f m₂ = c ⟨m₂.1, h2⟩ := by dsimp only [f]; rw [dite_eq_left h2]
      rw [hfm1, hfm2] at heq
      split_ifs at heq <;> [exact absurd heq.symm (hc_ne_t _); exact absurd heq.symm (hc_ne_b _)]
    · have hfm1 : f m₁ = if m₁.1 = k then t else b := by dsimp only [f]; rw [dite_eq_right h1]
      have hfm2 : f m₂ = if m₂.1 = k then t else b := by dsimp only [f]; rw [dite_eq_right h2]
      rw [hfm1, hfm2] at heq
      have hm1 : m₁.1 < k + 2 := m₁.isLt; have hm2 : m₂.1 < k + 2 := m₂.isLt
      split_ifs at heq with hk1 hk2 hk3
      · exact Fin.ext (hk1.trans hk2.symm)
      · exact absurd heq htb
      · exact absurd heq.symm htb
      · exact Fin.ext (by omega)
  have hf_img : ∀ i : Fin k, (facets3CW k i).image f = (H i).1 := by
    intro i
    have hni_eq : (⟨(i.1 + 1) % k, Nat.mod_lt _ hk0⟩ : Fin k) = cycNext hk0 i :=
      Fin.ext (cycNext_val hk0 i).symm
    rw [facets3CW_eq_of_pos hk0 i]; simp only [H]; ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, rfl | rfl | rfl | rfl, rfl⟩
      · rw [hf_lt i.1 i.isLt]; exact Or.inl rfl
      · rw [hf_lt ((i.1 + 1) % k) (Nat.mod_lt _ hk0), hni_eq]; exact Or.inr (Or.inl rfl)
      · rw [hf_k]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hf_k1]; exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨i.1, by omega⟩, Or.inl rfl, hf_lt i.1 i.isLt⟩
      · exact ⟨⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk0; omega⟩,
          Or.inr (Or.inl rfl), by rw [hf_lt _ (Nat.mod_lt _ hk0), hni_eq]⟩
      · exact ⟨⟨k, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), hf_k⟩
      · exact ⟨⟨k + 1, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), hf_k1⟩
  let PH := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image fun i ↦ (H i).1)
  let PM := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image (facets3CW k))
  have hm_PM := singleton_mem_facets3CW hk0
  have hact_equiv : SpansShell (fun i ↦ (H i).1) (facets3CW k) := by
    let g : Fin (k + 2) → {x : V // ({x} : Finset V) ∈ PH} := fun m ↦ ⟨f m, by
      obtain ⟨_, F, hF, hsub⟩ := mem_ofFacetFinset_iff.mp (hm_PM m)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      refine mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty _, (H i).1,
        Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [← hf_img i]; exact Finset.image_subset_image hsub⟩
    have hg_bij : Function.Bijective g :=
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨_, F, hF, hsub⟩ := mem_ofFacetFinset_iff.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        rw [← hf_img i] at hsub
        obtain ⟨m, -, hm⟩ := Finset.mem_image.mp (Finset.singleton_subset_iff.mp hsub)
        exact ⟨m, Subtype.ext hm⟩⟩
    let eg : {x : V // ({x} : Finset V) ∈ PH} ≃ {m : Fin (k + 2) // ({m} : Finset _) ∈ PM} :=
      (Equiv.ofBijective g hg_bij).symm.trans (Equiv.subtypeUnivEquiv hm_PM).symm
    refine spansShell_iff.mpr ⟨⟨eg, fun σ ↦ ?_⟩⟩
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
      mem_activeComplex_iff, mem_activeComplex_iff, mem_ofFacetFinset_iff, mem_ofFacetFinset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, F, hF, hsub⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      have hσne : σ.Nonempty := Finset.map_nonempty.mp (Finset.map_nonempty.mp hne)
      refine ⟨hσne.map, (H i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      have hmem := hsub (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hw))
      have hwg : f (eg w).1 = w.1 :=
        congrArg Subtype.val ((Equiv.ofBijective g hg_bij).apply_symm_apply w)
      change w.1 ∈ (H i).1
      rw [← hf_img i, ← hwg]; exact Finset.mem_image_of_mem f hmem
    · rintro ⟨hne, F, hF, hsub⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨(Finset.map_nonempty.mp hne).map.map, facets3CW k i,
        Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      have hmem := hsub (Finset.mem_map_of_mem _ hw)
      have hw_val : f (eg w).1 = w.1 :=
        congrArg Subtype.val ((Equiv.ofBijective g hg_bij).apply_symm_apply w)
      rw [← hf_img i] at hmem; obtain ⟨m, hm, hfm⟩ := Finset.mem_image.mp hmem
      have hegm : (eg w).1 = m := hf_inj (hw_val.trans hfm.symm)
      simpa [hegm] using hm
  exact ⟨k, H, hk3, hH_inj, hH_all, hH_cyc, hact_equiv⟩

/-- **Lemma 4.9 helper**: In a closed $3$-manifold triangulation, if
$H : \mathrm{Fin}\,k \to \Delta_3$ ($k \ge 3$) satisfies
`SpansShell (fun i ↦ (H i).1) (facets3CW k)`, then there exists a unique edge
$\{t, b\} \in \Delta_1$ ($t \ne b$) contained in $(H\,i).1$ for all $i : \mathrm{Fin}\,k$, and
`Set.range H` is the complete set of $3$-simplices of $K$ containing $\{t, b\}$. -/
theorem exists_edge_of_spans_threeCW {K : AbstractSimplicialComplex V}
    (hK : IsThreeManifoldTriangulation K) {k : ℕ} (hk : 3 ≤ k)
    (H : Fin k → SimplexOfDim K 3)
    (hspan : SpansShell (fun i ↦ (H i).1) (facets3CW k)) :
    ∃ (t b : V), t ≠ b ∧ ({t, b} : Finset V) ∈ simplicesOfDim K 1 ∧
      (∀ i : Fin k, ({t, b} : Finset V) ⊆ (H i).1) ∧
      (∀ X : SimplexOfDim K 3, ({t, b} : Finset V) ⊆ X.1 ↔ ∃ i : Fin k, H i = X) ∧
      ∀ (t' b' : V), t' ≠ b' → (∀ i : Fin k, ({t', b'} : Finset V) ⊆ (H i).1) →
        ({t', b'} : Finset V) = {t, b} := by
  obtain ⟨e⟩ := spansShell_iff.mp hspan
  have hk0 : 0 < k := by omega
  let PM := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image (facets3CW k))
  have hm_PM := singleton_mem_facets3CW hk0
  let mt : Fin (k + 2) := ⟨k, by omega⟩
  let mb : Fin (k + 2) := ⟨k + 1, by omega⟩
  let t : V := (e.symm ⟨mt, hm_PM mt⟩).1
  let b : V := (e.symm ⟨mb, hm_PM mb⟩).1
  have htb : t ≠ b := fun h ↦ by
    have h1 : e.symm ⟨mt, hm_PM mt⟩ = e.symm ⟨mb, hm_PM mb⟩ := Subtype.ext h
    have heq := congrArg Fin.val (Subtype.mk.inj (EquivLike.injective e.symm h1))
    dsimp [mt, mb] at heq; omega
  let v : Fin k → V := fun i ↦ (e.symm ⟨⟨i.1, by omega⟩, hm_PM ⟨i.1, by omega⟩⟩).1
  have hv_inj : Function.Injective v := fun i j h ↦
    Fin.ext (by
      have h1 : e.symm ⟨⟨i.1, by omega⟩, hm_PM ⟨i.1, by omega⟩⟩ =
          e.symm ⟨⟨j.1, by omega⟩, hm_PM ⟨j.1, by omega⟩⟩ := Subtype.ext h
      exact Fin.mk.inj (Subtype.mk.inj (EquivLike.injective e.symm h1)))
  have hv_ne_t : ∀ i : Fin k, v i ≠ t := fun i h ↦ by
    have h1 : e.symm ⟨⟨i.1, by omega⟩, hm_PM ⟨i.1, by omega⟩⟩ =
        e.symm ⟨mt, hm_PM mt⟩ := Subtype.ext h
    have hval := congrArg Fin.val (Subtype.mk.inj (EquivLike.injective e.symm h1))
    dsimp [mt] at hval; omega
  have hv_ne_b : ∀ i : Fin k, v i ≠ b := fun i h ↦ by
    have h1 : e.symm ⟨⟨i.1, by omega⟩, hm_PM ⟨i.1, by omega⟩⟩ =
        e.symm ⟨mb, hm_PM mb⟩ := Subtype.ext h
    have hval := congrArg Fin.val (Subtype.mk.inj (EquivLike.injective e.symm h1))
    dsimp [mb] at hval; omega
  have hnext_ne : ∀ i : Fin k, cycNext hk0 i ≠ i := cycNext_ne_self hk
  have hex_H_of_i : ∀ i : Fin k, ∃ j : Fin k, (H j).1 = {v i, v (cycNext hk0 i), t, b} := by
    intro i
    let S_M : Finset {m : Fin (k + 2) // ({m} : Finset (Fin (k + 2))) ∈ PM} :=
      (facets3CW k i).map ⟨fun m ↦ ⟨m, hm_PM m⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
    have hS_M_map : S_M.map (Function.Embedding.subtype _) = facets3CW k i := by
      ext m; simp only [S_M, Finset.mem_map]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ ha, fun hm ↦ ⟨_, ⟨m, hm, rfl⟩, rfl⟩⟩
    have hS_M_act : S_M ∈ activeComplex PM := by
      rw [mem_activeComplex_iff, hS_M_map, mem_ofFacetFinset_iff]
      exact ⟨Finset.card_pos.mp (by rw [card_facets3CW hk i]; omega), facets3CW k i,
        Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.Subset.rfl⟩
    have hpre := (e.symm.image_mem_iff S_M).mpr (mem_toPreAbstractSimplicialComplex.mpr hS_M_act)
    rw [mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff, mem_ofFacetFinset_iff] at hpre
    obtain ⟨_, F, hF, hsub⟩ := hpre
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    have hmem_S : ∀ m : Fin (k + 2), m ∈ facets3CW k i → (e.symm ⟨m, hm_PM m⟩).1 ∈ (H j).1 :=
      fun m hm ↦ hsub (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem e.symm
        (Finset.mem_map_of_mem _ hm)))
    have hsub' : ({v i, v (cycNext hk0 i), t, b} : Finset V) ⊆ (H j).1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hmem_S ⟨i.1, by omega⟩ (by rw [facets3CW_eq_of_pos hk0]; simp)
      · have hci : v (cycNext hk0 i) =
            (e.symm ⟨⟨(i.1 + 1) % k, by have := Nat.mod_lt (i.1 + 1) hk0; omega⟩,
              hm_PM _⟩).1 :=
          congrArg (fun x ↦ (e.symm x).1) (Subtype.ext (Fin.ext (cycNext_val hk0 i)))
        rw [hci]; exact hmem_S _ (by rw [facets3CW_eq_of_pos hk0]; simp)
      · exact hmem_S mt (by rw [facets3CW_eq_of_pos hk0]; simp [mt])
      · exact hmem_S mb (by rw [facets3CW_eq_of_pos hk0]; simp [mb])
    refine ⟨j, (Finset.eq_of_subset_of_card_le hsub' ?_).symm⟩
    rw [(H j).2.2, card_four_of_pair_union_pair (hv_inj.ne (hnext_ne i).symm) htb
      (hv_ne_t i) (hv_ne_b i) (hv_ne_t (cycNext hk0 i)) (hv_ne_b (cycNext hk0 i))]
  let S : Finset (SimplexOfDim K 3) := Finset.univ.image H
  let W : Fin k → SimplexOfDim K 3 := fun i ↦
    ⟨{v i, v (cycNext hk0 i), t, b}, by
      obtain ⟨j, hj⟩ := hex_H_of_i i; exact hj ▸ (H j).2.1,
      card_four_of_pair_union_pair (hv_inj.ne (hnext_ne i).symm) htb
        (hv_ne_t i) (hv_ne_b i) (hv_ne_t (cycNext hk0 i)) (hv_ne_b (cycNext hk0 i))⟩
  have hW_inj : Function.Injective W := fun i j hij ↦
    pair_cycNext_injective hk hv_inj hv_ne_t hv_ne_b (congrArg Subtype.val hij)
  have hW_eq_S : Finset.univ.image W = S :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj⟩ := hex_H_of_i i
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Subtype.ext hj⟩)
      (by
        rw [Finset.card_image_of_injective _ hW_inj, Finset.card_univ, Fintype.card_fin]
        exact le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]))
  have hH_inj : Function.Injective H := by
    have hcard_eq : S.card = Fintype.card (Fin k) :=
      le_antisymm Finset.card_image_le (by
        rw [← hW_eq_S, Finset.card_image_of_injective _ hW_inj, Finset.card_univ])
    exact fun i j hij ↦ Finset.card_image_iff.mp hcard_eq
      (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have htb_sub_H : ∀ r : Fin k, ({t, b} : Finset V) ⊆ (H r).1 := by
    intro r
    have hrS : H r ∈ Finset.univ.image W :=
      hW_eq_S.symm ▸ Finset.mem_image_of_mem H (Finset.mem_univ r)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hrS
    rw [← hi]; intro z hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  have hedge : ({t, b} : Finset V) ∈ simplicesOfDim K 1 :=
    mem_simplicesOfDim_iff.mpr ⟨(K.isRelLowerSet_faces (H ⟨0, hk0⟩).2.1).2 (htb_sub_H ⟨0, hk0⟩)
      (Finset.insert_nonempty t {b}), Finset.card_pair htb⟩
  obtain ⟨m, H', hm3, hH'_inj, hH'_all, hH'_cyc, -⟩ := exists_threeCW_of_edge hK htb hedge
  let φ : Fin k → Fin m := fun i ↦ ((hH'_all (H i)).mp (htb_sub_H i)).choose
  have hφ_spec : ∀ i : Fin k, H' (φ i) = H i := fun i ↦
    ((hH'_all (H i)).mp (htb_sub_H i)).choose_spec
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    hH_inj ((hφ_spec i).symm.trans ((congrArg H' hij).trans (hφ_spec j)))
  have hkm : k ≤ m := by have := Fintype.card_le_of_injective φ hφ_inj; simpa using this
  have hmk : m ≤ k := by
    by_contra hgt
    have hm0 : 0 < m := by omega
    obtain ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin m, j₀ ∉ Finset.univ.image φ := by
      by_contra hall; push Not at hall
      have h1 := Finset.card_le_card (fun j _ ↦ hall j : (Finset.univ : Finset (Fin m)) ⊆ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_image_le (f := φ) (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at h2; omega
    have hY_in_S : ∀ (a : Fin k) (X : SimplexOfDim K 3),
        ({v a, t, b} : Finset V) ⊆ X.1 → X ∈ S := by
      intro a X hsub
      let prev := cycPrev hk0 a
      have hprev_ne : prev ≠ a := fun h ↦ hnext_ne a (by rw [← h, cycNext_cycPrev]; exact h.symm)
      have hY_dim : ({v a, t, b} : Finset V) ∈ simplicesOfDim K 2 :=
        mem_simplicesOfDim_iff.mpr ⟨(K.isRelLowerSet_faces (W a).2.1).2
          (Finset.insert_subset_iff.mpr ⟨by simp [W], Finset.insert_subset_iff.mpr
            ⟨by simp [W], Finset.singleton_subset_iff.mpr (by simp [W])⟩⟩)
          (Finset.insert_nonempty _ _), by
          rw [Finset.card_insert_of_notMem (by simp [hv_ne_t a, hv_ne_b a]), Finset.card_pair htb]⟩
      obtain ⟨_, _, _, _, _, _, hall⟩ := exists_two_facets_of_triangle hK hY_dim
      have hWa_sub : ({v a, t, b} : Finset V) ⊆ (W a).1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp [W]
      have hWp_sub : ({v a, t, b} : Finset V) ⊆ (W prev).1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · have : v (cycNext hk0 prev) ∈ (W prev).1 := by simp [W]
          rwa [cycNext_cycPrev] at this
        · simp [W]
        · simp [W]
      have hWa_mem : W a ∈ S := hW_eq_S ▸ Finset.mem_image_of_mem W (Finset.mem_univ a)
      have hWp_mem : W prev ∈ S := hW_eq_S ▸ Finset.mem_image_of_mem W (Finset.mem_univ prev)
      rcases hall X.1 (mem_simplicesOfDim_iff.mpr X.2) hsub with hX | hX <;>
        rcases hall (W a).1 (mem_simplicesOfDim_iff.mpr (W a).2) hWa_sub with h1 | h1 <;>
        rcases hall (W prev).1 (mem_simplicesOfDim_iff.mpr (W prev).2) hWp_sub with h2 | h2 <;>
        first
        | exact absurd (Subtype.ext (h1.trans h2.symm)) (fun h ↦ hprev_ne (hW_inj h).symm)
        | exact (Subtype.ext (hX.trans h1.symm) : X = W a) ▸ hWa_mem
        | exact (Subtype.ext (hX.trans h2.symm) : X = W prev) ▸ hWp_mem
    have hstep_S : ∀ r : Fin m, H' r ∈ S → H' (cycNext hm0 r) ∈ S := by
      intro r hr
      let r' := cycNext hm0 r
      have hcard_inter : ((H' r).1 ∩ (H' r').1).card = 3 := by
        by_cases hlast : r.1 + 1 = m
        · have hr'0 : r' = ⟨0, hm0⟩ := Fin.ext (by simp [r', hlast])
          have h := (isCyclicShellFacets_iff.mp hH'_cyc).2.2.2.2 ⟨0, hm0⟩ r (by dsimp only; omega)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr ⟨rfl, by omega⟩) hn)] at h
          rw [hr'0, Finset.inter_comm]; exact h
        · have hrlt : r.1 < r'.1 := by
            simp only [r', cycNext_val, Nat.mod_eq_of_lt (by omega : r.1 + 1 < m)]; omega
          have h := (isCyclicShellFacets_iff.mp hH'_cyc).2.2.2.2 r r' hrlt
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl
            (by simp [r', cycNext_val, Nat.mod_eq_of_lt (by omega : r.1 + 1 < m)])) hn)] at h
          exact h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hW_eq_S.symm ▸ hr)
      have htb_inter : ({t, b} : Finset V) ⊆ (H' r).1 ∩ (H' r').1 :=
        Finset.subset_inter ((hH'_all (H' r)).mpr ⟨r, rfl⟩) ((hH'_all (H' r')).mpr ⟨r', rfl⟩)
      have hor_va : v a ∈ (H' r).1 ∩ (H' r').1 ∨ v (cycNext hk0 a) ∈ (H' r).1 ∩ (H' r').1 := by
        by_contra hneither; push Not at hneither
        have hsub2 : (H' r).1 ∩ (H' r').1 ⊆ {t, b} := fun z hz ↦ by
          have hzW := (ha ▸ Finset.inter_subset_left : (H' r).1 ∩ (H' r').1 ⊆ (W a).1) hz
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hzW
          rcases hzW with rfl | rfl | rfl | rfl
          · exact absurd hz hneither.1
          · exact absurd hz hneither.2
          · simp
          · simp
        have hle2 := Finset.card_le_card hsub2
        rw [Finset.card_pair htb, hcard_inter] at hle2; omega
      rcases hor_va with hva | hvna
      · refine hY_in_S a (H' r') (fun z hz ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (Finset.mem_inter.mp hva).2
        · exact (Finset.mem_inter.mp (htb_inter (by simp))).2
        · exact (Finset.mem_inter.mp (htb_inter (by simp))).2
      · refine hY_in_S (cycNext hk0 a) (H' r') (fun z hz ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (Finset.mem_inter.mp hvna).2
        · exact (Finset.mem_inter.mp (htb_inter (by simp))).2
        · exact (Finset.mem_inter.mp (htb_inter (by simp))).2
    let r₀ : Fin m := φ ⟨0, hk0⟩
    have hwalk : ∀ d : ℕ, H' ⟨(r₀.1 + d) % m, Nat.mod_lt _ hm0⟩ ∈ S := by
      intro d; induction d with
      | zero =>
        rw [(Fin.ext (by simp [Nat.mod_eq_of_lt r₀.isLt]) :
          (⟨(r₀.1 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r₀), hφ_spec ⟨0, hk0⟩]
        exact Finset.mem_image_of_mem H (Finset.mem_univ _)
      | succ d ih =>
        have hstep := hstep_S ⟨(r₀.1 + d) % m, Nat.mod_lt _ hm0⟩ ih
        rwa [(Fin.ext (by simp only [cycNext_val]; rw [Nat.mod_add_mod, Nat.add_assoc]) :
          cycNext hm0 ⟨(r₀.1 + d) % m, Nat.mod_lt _ hm0⟩ =
            ⟨(r₀.1 + (d + 1)) % m, Nat.mod_lt _ hm0⟩)] at hstep
    let d₀ : ℕ := (j₀.1 + m - r₀.1) % m
    have hd₀_eq : (⟨(r₀.1 + d₀) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₀ := by
      apply Fin.ext; dsimp only [d₀]; rw [Nat.add_mod_mod]
      have hsum : r₀.1 + (j₀.1 + m - r₀.1) = j₀.1 + m := by have := r₀.isLt; omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hd₀_eq ▸ hwalk d₀)
    exact hj₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hH'_inj ((hφ_spec i).trans hi)⟩)
  have hbij_φ : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [le_antisymm hmk hkm]⟩
  refine ⟨t, b, htb, hedge, htb_sub_H, fun X ↦ ?_, fun t' b' ht'b' hall' ↦ ?_⟩
  · rw [hH'_all]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨(Equiv.ofBijective φ hbij_φ).symm j, ?_⟩,
      fun ⟨i, hi⟩ ↦ ⟨φ i, (hφ_spec i).trans hi⟩⟩
    have hφ_inv : φ ((Equiv.ofBijective φ hbij_φ).symm j) = j :=
      (Equiv.ofBijective φ hbij_φ).apply_symm_apply j
    rw [← hφ_spec, hφ_inv, hj]
  · have hsub_pair : ({t', b'} : Finset V) ⊆ {t, b} := by
      intro z hz
      have hexW : ∀ r : Fin k, ∃ a : Fin k, z ∈ (W a).1 ∧ W a = H r := fun r ↦ by
        have hrS : H r ∈ Finset.univ.image W := by
          rw [hW_eq_S]; exact Finset.mem_image_of_mem H (Finset.mem_univ r)
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hrS
        exact ⟨a, ha ▸ hall' r hz, ha⟩
      obtain ⟨a0, hz0, ha0⟩ := hexW ⟨0, hk0⟩
      obtain ⟨a1, hz1, ha1⟩ := hexW ⟨1, by omega⟩
      obtain ⟨a2, hz2, ha2⟩ := hexW ⟨2, by omega⟩
      have ha01 : a0 ≠ a1 := fun h ↦ absurd (hH_inj (ha0.symm.trans ((congrArg W h).trans ha1)))
        (by simp)
      have ha02 : a0 ≠ a2 := fun h ↦ absurd (hH_inj (ha0.symm.trans ((congrArg W h).trans ha2)))
        (by simp)
      have ha12 : a1 ≠ a2 := fun h ↦ absurd (hH_inj (ha1.symm.trans ((congrArg W h).trans ha2)))
        (by simp)
      by_contra hnot_tb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_tb
      have hprev_of : ∀ a : Fin k, z ∈ (W a).1 →
          ∃ r : Fin k, z = v r ∧ a ∈ ({r, cycPrev hk0 r} : Finset (Fin k)) := by
        intro a hza; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hza
        rcases hza with rfl | rfl | rfl | rfl
        · exact ⟨a, rfl, by simp⟩
        · exact ⟨cycNext hk0 a, rfl, by simp [cycPrev_cycNext]⟩
        · exact absurd rfl hnot_tb.1
        · exact absurd rfl hnot_tb.2
      obtain ⟨r0, hr0, ha0_mem⟩ := hprev_of a0 hz0
      obtain ⟨r1, hr1, ha1_mem⟩ := hprev_of a1 hz1
      obtain ⟨r2, hr2, ha2_mem⟩ := hprev_of a2 hz2
      have heq1 : r1 = r0 := hv_inj (hr1.symm.trans hr0)
      have heq2 : r2 = r0 := hv_inj (hr2.symm.trans hr0)
      rw [heq1] at ha1_mem; rw [heq2] at ha2_mem
      have hcard3 : ({a0, a1, a2} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha01, ha02]), Finset.card_pair ha12]
      have hle2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨ha0_mem, Finset.insert_subset_iff.mpr ⟨ha1_mem, Finset.singleton_subset_iff.mpr ha2_mem⟩⟩)
      have hcard_pair_le : ({r0, cycPrev hk0 r0} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      omega
    exact Finset.eq_of_subset_of_card_le hsub_pair
      (by rw [Finset.card_pair ht'b', Finset.card_pair htb])

end EdgeStars

end Papers.arxiv_2102_13230
