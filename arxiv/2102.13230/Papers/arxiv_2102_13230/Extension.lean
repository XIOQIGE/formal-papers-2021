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

public import Papers.arxiv_2102_13230.Defs

import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# Extension Criteria for Intersection-Preserving Facet Maps

Formalizes Section 2 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`), establishing basic
properties of the canonical extension $F(X) = \bigcap_{Y \in \Delta_3 \mid X \subseteq Y} f(Y)$
of a map $f : \Delta_3 \to \Delta'_3$ between the $3$-simplices of closed $3$-manifold
triangulations, uniqueness of extensions, the two-sided singleton criterion for extending to a
simplicial isomorphism, and the dimensionwise bijection criterion guaranteeing that $F(\{v\})$ is a
singleton for every vertex $v \in V$.

## Main declarations

- `Papers.arxiv_2102_13230.facetExtension_facet_eq`,
  `Papers.arxiv_2102_13230.facetExtension_mono`,
  `Papers.arxiv_2102_13230.facetExtension_subset_of_mem`:
  basic monotonicity and facet-evaluation properties of the canonical extension $F$.
- `Papers.arxiv_2102_13230.iInter_facets_containing_eq_singleton`:
  in a closed $3$-manifold triangulation, the intersection of all $3$-simplices containing a vertex
  $v$ equals $\{v\}$.
- `Papers.arxiv_2102_13230.facetExtension_singleton_eq_of_extendsToIso`:
  uniqueness of the vertex map induced by a simplicial isomorphism extending $f$.
- `Papers.arxiv_2102_13230.exists_simplicialIso_of_singleton_facetExtension`,
  `Papers.arxiv_2102_13230.extendsToIso_of_singleton_facetExtension`:
  whenever $F(\{v\})$ and $F^{-1}(\{v'\})$ are singletons for all $v \in V$ and $v' \in V'$, they
  define mutually inverse simplicial isomorphisms extending $f$.
- `Papers.arxiv_2102_13230.MapsSimplicesBijectively`,
  `Papers.arxiv_2102_13230.facetExtension_singleton_eq_iInter_triangles`,
  `Papers.arxiv_2102_13230.card_iInter_triangles_in_facet_eq_one`,
  `Papers.arxiv_2102_13230.card_iInter_edges_in_triangle_eq_one`,
  `Papers.arxiv_2102_13230.iInter_triangles_in_facet_eq_iInter_edges_in_triangle`,
  `Papers.arxiv_2102_13230.iInter_triangles_in_facet_eq_of_inter_card_three`,
  `Papers.arxiv_2102_13230.exists_ridgeAdjacent_chain_facets_containing`,
  `Papers.arxiv_2102_13230.iInter_triangles_in_facet_eq_of_mem`,
  `Papers.arxiv_2102_13230.card_facetExtension_singleton_eq_one_of_bijective_faces`:
  reduction of $F(\{v\})$ to intersections over triangles and edges, ridge-connectedness of
  vertex stars in closed $3$-manifold triangulations, and proof that $F(\{v\})$ is a singleton
  when $F$ induces bijections $\Delta_i \to \Delta'_i$ for $1 \le i \le 3$.

## Source correspondence

- `extend.tex`:
  - Definition 2.1: `facetExtension_facet_eq`, `facetExtension_mono`,
    `facetExtension_subset_of_mem`.
  - Observation 2.2: `iInter_facets_containing_eq_singleton`.
  - Lemma 2.3: `facetExtension_singleton_eq_of_extendsToIso`.
  - Theorem 2.4: `exists_simplicialIso_of_singleton_facetExtension`,
    `extendsToIso_of_singleton_facetExtension`.
  - Lemma 2.5: `card_facetExtension_singleton_eq_one_of_bijective_faces`.
  - Lemma 2.6: `facetExtension_singleton_eq_iInter_triangles`.
  - Lemma 2.7: `card_iInter_triangles_in_facet_eq_one`.
  - Lemma 2.8: `card_iInter_edges_in_triangle_eq_one`.
  - Lemma 2.9 (Eq. (2.1)): `iInter_triangles_in_facet_eq_iInter_edges_in_triangle`.
  - Corollary 2.10: `iInter_triangles_in_facet_eq_of_inter_card_three`.
  - Observation 2.11: `exists_ridgeAdjacent_chain_facets_containing`.
  - Corollary 2.12: `iInter_triangles_in_facet_eq_of_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Basic API of the canonical extension -/

section BasicAPI

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}

/-- On a $3$-simplex $X \in \Delta_3$, the canonical extension $F(X)$ coincides with $f(X)$. -/
@[simp]
theorem facetExtension_facet_eq (f : SimplexOfDim K 3 → SimplexOfDim K' 3)
    (X : SimplexOfDim K 3) : facetExtension f X.1 = (f X).1 := by
  ext w
  rw [mem_facetExtension_iff]
  refine ⟨fun h ↦ h X Subset.rfl, fun hw Y hXY ↦ ?_⟩
  have hYX : X = Y := Subtype.ext (eq_of_subset_of_card_le hXY (by rw [X.2.2, Y.2.2]))
  exact hYX ▸ hw

/-- The canonical extension $F$ is antitone under inclusion: if $X \subseteq Y$, then
$F(X) \subseteq F(Y)$. -/
theorem facetExtension_mono (f : SimplexOfDim K 3 → SimplexOfDim K' 3) {X Y : Finset V}
    (hXY : X ⊆ Y) : facetExtension f X ⊆ facetExtension f Y := by
  intro w hw
  rw [mem_facetExtension_iff] at hw ⊢
  exact fun Z hYZ ↦ hw Z (hXY.trans hYZ)

/-- For any subset $X \subseteq Y$ of a $3$-simplex $Y \in \Delta_3$, $F(X) \subseteq f(Y)$. -/
theorem facetExtension_subset_of_mem (f : SimplexOfDim K 3 → SimplexOfDim K' 3) {X : Finset V}
    {Y : SimplexOfDim K 3} (hXY : X ⊆ Y.1) : facetExtension f X ⊆ (f Y).1 :=
  (facetExtension_mono f hXY).trans_eq (facetExtension_facet_eq f Y)

end BasicAPI

/-! ### 2. Local link properties in closed 3-manifold triangulations -/

section LocalLinks

variable {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}

/-- In a closed $3$-manifold triangulation, every vertex belongs to at least one $3$-simplex. -/
theorem exists_facet_mem_of_isThreeManifoldTriangulation (hK : IsThreeManifoldTriangulation K)
    (v : V) : ∃ X : SimplexOfDim K 3, v ∈ X.1 := by
  have hlink : (link K.toPreAbstractSimplicialComplex {v}).IsCombinatorialSphere 2 :=
    (isThreeManifoldTriangulation_iff.mp hK).2 v
  obtain ⟨σ, hσL, hσc⟩ := exists_face_card_eq_of_dimension_eq
    (by rw [hlink.dimension_eq]; rfl : dimension (link K.toPreAbstractSimplicialComplex {v}) =
      (2 : WithBot ℕ∞))
  obtain ⟨_, hdisj, hins⟩ := mem_link_nonempty.mp hσL
  have hvσ : v ∉ σ := disjoint_singleton_right.mp hdisj
  rw [union_singleton] at hins
  exact ⟨⟨insert v σ, hins, by rw [card_insert_of_notMem hvσ, hσc]⟩, mem_insert_self v σ⟩

/-- In a closed $3$-manifold triangulation, every $2$-simplex containing a vertex $v$ is the
intersection of two $3$-simplices containing $v$. -/
theorem exists_pair_facets_inter_eq_triangle (hK : IsThreeManifoldTriangulation K)
    {Y : SimplexOfDim K 2} {v : V} (hvY : v ∈ Y.1) :
    ∃ X₁ X₂ : SimplexOfDim K 3, v ∈ X₁.1 ∧ v ∈ X₂.1 ∧ X₁.1 ∩ X₂.1 = Y.1 := by
  let L := link K.toPreAbstractSimplicialComplex {v}
  have hL : L.IsCombinatorialSphere 2 := (isThreeManifoldTriangulation_iff.mp hK).2 v
  have hLcwp : L.IsClosedWeakPseudomanifold 2 := hL.isClosedWeakPseudomanifold
  let ρ := Y.1.erase v
  have hvρ : v ∉ ρ := notMem_erase v Y.1
  have hρY : insert v ρ = Y.1 := insert_erase hvY
  have hρc : ρ.card = 2 := by rw [card_erase_of_mem hvY, Y.2.2]
  have hρL : ρ ∈ L := mem_link_nonempty.mpr ⟨card_pos.mp (by omega),
    disjoint_singleton_right.mpr hvρ, by rw [union_singleton, hρY]; exact Y.2.1⟩
  obtain ⟨σ₁, hσ₁L, hρσ₁, hσ₁c⟩ :=
    (isClosedWeakPseudomanifold_iff.mp hLcwp).1.isPure.exists_coface hρL
  obtain ⟨a, ha⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hρσ₁, hσ₁c, hρc] : (σ₁ \ ρ).card = 1)
  have ha_mem : a ∈ σ₁ \ ρ := ha.symm ▸ mem_singleton_self a
  obtain ⟨haσ₁, haρ⟩ := mem_sdiff.mp ha_mem
  have hσ₁_eq : σ₁ = insert a ρ := by rw [← sdiff_union_of_subset hρσ₁, ha, singleton_union]
  obtain ⟨b, hbσ₁, hσ₂L⟩ :=
    IsClosedWeakPseudomanifold.exists_other_facet (by omega) hLcwp hσ₁L hσ₁c
      (hσ₁_eq ▸ mem_insert_self a ρ)
  have hσ₁_erase : σ₁.erase a = ρ := by rw [hσ₁_eq, erase_insert haρ]
  rw [hσ₁_erase] at hσ₂L
  obtain ⟨_, hdisj₁, hins₁⟩ := mem_link_nonempty.mp hσ₁L
  obtain ⟨_, hdisj₂, hins₂⟩ := mem_link_nonempty.mp hσ₂L
  have hvσ₁ : v ∉ σ₁ := disjoint_singleton_right.mp hdisj₁
  have hvσ₂ : v ∉ insert b ρ := disjoint_singleton_right.mp hdisj₂
  rw [union_singleton] at hins₁ hins₂
  have hσ₂c : (insert b ρ).card = 3 := by
    rw [card_insert_of_notMem fun hbρ ↦ hbσ₁ (hρσ₁ hbρ), hρc]
  refine ⟨⟨insert v σ₁, hins₁, by rw [card_insert_of_notMem hvσ₁, hσ₁c]⟩,
    ⟨insert v (insert b ρ), hins₂, by rw [card_insert_of_notMem hvσ₂, hσ₂c]⟩,
    mem_insert_self v _, mem_insert_self v _, ?_⟩
  have hab : a ≠ b := fun h ↦ hbσ₁ (h ▸ haσ₁)
  have haY : a ∉ Y.1 := by rw [← hρY, mem_insert]; exact not_or.mpr ⟨fun h ↦ hvσ₁ (h ▸ haσ₁), haρ⟩
  have hbY : b ∉ Y.1 := by
    rw [← hρY, mem_insert]
    exact not_or.mpr ⟨fun h ↦ hvσ₂ (h ▸ mem_insert_self b ρ), fun hbρ ↦ hbσ₁ (hρσ₁ hbρ)⟩
  dsimp only
  rw [hσ₁_eq, insert_comm v a ρ, hρY, insert_comm v b ρ, hρY]
  ext z
  simp only [mem_inter, mem_insert]
  refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hz ↦ ⟨Or.inr hz, Or.inr hz⟩⟩
  rcases hz1 with rfl | hz1
  · rcases hz2 with hab' | hz2
    · exact absurd hab' hab
    · exact hz2
  · exact hz1

/-- In a closed $3$-manifold triangulation, the intersection of all $3$-simplices containing a
vertex $v$ equals $\{v\}$. -/
theorem iInter_facets_containing_eq_singleton (hK : IsThreeManifoldTriangulation K) (v : V) :
    {w : V | ∀ X : SimplexOfDim K 3, v ∈ X.1 → w ∈ X.1} = ({v} : Set V) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h X hvX ↦ h ▸ hvX⟩
  have hwY : ∀ Y : SimplexOfDim K 2, v ∈ Y.1 → w ∈ Y.1 := by
    intro Y hvY
    obtain ⟨X₁, X₂, hvX₁, hvX₂, hinter⟩ := exists_pair_facets_inter_eq_triangle hK hvY
    rw [← hinter, mem_inter]
    exact ⟨hw X₁ hvX₁, hw X₂ hvX₂⟩
  obtain ⟨X, hvX⟩ := exists_facet_mem_of_isThreeManifoldTriangulation hK v
  have hwX : w ∈ X.1 := hw X hvX
  by_contra hwv
  have hw_erase : w ∈ X.1.erase v := mem_erase.mpr ⟨hwv, hwX⟩
  let Y : SimplexOfDim K 2 :=
    ⟨X.1.erase w, (K.isRelLowerSet_faces X.2.1).2 (erase_subset w X.1)
      (card_pos.mp (by rw [card_erase_of_mem hwX, X.2.2]; omega)),
      by rw [card_erase_of_mem hwX, X.2.2]⟩
  have hvY : v ∈ Y.1 := mem_erase.mpr ⟨Ne.symm hwv, hvX⟩
  exact notMem_erase w X.1 (hwY Y hvY)

end LocalLinks

/-! ### 3. Uniqueness and two-sided isomorphism extension criterion -/

section IsomorphismExtension

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}

/-- If a simplicial isomorphism $\varphi : K \simeq K'$ extends a facet bijection $f$, then
$F(\{v\}) = \{\varphi(v)\}$ for every $v \in V$. -/
theorem facetExtension_singleton_eq_of_extendsToIso (hK : IsThreeManifoldTriangulation K)
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (_hf : Function.Bijective f)
    (φ : SimplicialIso K K') (hφ : ∀ X : SimplexOfDim K 3, X.1.image φ = (f X).1) (v : V) :
    facetExtension f {v} = {φ v} := by
  ext w
  rw [mem_facetExtension_iff, mem_singleton]
  have hmem : ∀ X : SimplexOfDim K 3, w ∈ (f X).1 ↔ φ.symm w ∈ X.1 := by
    intro X
    rw [← hφ X, mem_image]
    refine ⟨fun ⟨u, huX, huw⟩ ↦ ?_, fun h ↦ ⟨φ.symm w, h, φ.apply_symm_apply w⟩⟩
    rw [← huw, φ.symm_apply_apply]
    exact huX
  simp_rw [singleton_subset_iff, hmem]
  have hobs := Set.ext_iff.mp (iInter_facets_containing_eq_singleton hK v) (φ.symm w)
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hobs
  rw [hobs]
  exact ⟨fun h ↦ (h ▸ φ.apply_symm_apply w).symm, fun h ↦ h ▸ φ.symm_apply_apply v⟩

/-- **Theorem 2.4**: If $F(\{v\})$ and $F^{-1}(\{v'\})$ are singletons for
all $v \in V$ and $v' \in V'$, then they define mutually inverse simplicial isomorphisms extending
$f$. -/
theorem exists_simplicialIso_of_singleton_facetExtension
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : Function.Bijective f)
    (hF : ∀ v : V, (facetExtension f {v}).card = 1)
    (hFinv : ∀ v' : V', (facetExtension (Function.surjInv hf.2) {v'}).card = 1) :
    ∃ φ : SimplicialIso K K',
      (∀ v : V, facetExtension f {v} = {φ v}) ∧
      (∀ v' : V', facetExtension (Function.surjInv hf.2) {v'} = {φ.symm v'}) ∧
      (∀ X : SimplexOfDim K 3, X.1.image φ = (f X).1) := by
  let g := Function.surjInv hf.2
  have hfg : Function.RightInverse g f := Function.rightInverse_surjInv hf.2
  have hgf : Function.LeftInverse g f := fun X ↦ hf.1 (hfg (f X))
  let φ₀ : V → V' := fun v ↦ (card_eq_one.mp (hF v)).choose
  have hφ₀_eq : ∀ v : V, facetExtension f {v} = {φ₀ v} := fun v ↦
    (card_eq_one.mp (hF v)).choose_spec
  let σ₀ : V' → V := fun v' ↦ (card_eq_one.mp (hFinv v')).choose
  have hσ₀_eq : ∀ v' : V', facetExtension g {v'} = {σ₀ v'} := fun v' ↦
    (card_eq_one.mp (hFinv v')).choose_spec
  have hφ_mem : ∀ (v : V) (X : SimplexOfDim K 3), v ∈ X.1 → φ₀ v ∈ (f X).1 := by
    intro v X hvX
    have hsub := facetExtension_subset_of_mem f (singleton_subset_iff.mpr hvX)
    rw [hφ₀_eq v, singleton_subset_iff] at hsub
    exact hsub
  have hσ_mem : ∀ (v' : V') (X' : SimplexOfDim K' 3), v' ∈ X'.1 → σ₀ v' ∈ (g X').1 := by
    intro v' X' hvX'
    have hsub := facetExtension_subset_of_mem g (singleton_subset_iff.mpr hvX')
    rw [hσ₀_eq v', singleton_subset_iff] at hsub
    exact hsub
  have hσφ : ∀ v : V, σ₀ (φ₀ v) = v := by
    intro v
    have hall : ∀ X : SimplexOfDim K 3, v ∈ X.1 → σ₀ (φ₀ v) ∈ X.1 := by
      intro X hvX
      have hmem := hσ_mem (φ₀ v) (f X) (hφ_mem v X hvX)
      rwa [hgf X] at hmem
    have hobs := Set.ext_iff.mp (iInter_facets_containing_eq_singleton hK v) (σ₀ (φ₀ v))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hobs
    exact hobs.mp hall
  have hφσ : ∀ v' : V', φ₀ (σ₀ v') = v' := by
    intro v'
    have hall : ∀ X' : SimplexOfDim K' 3, v' ∈ X'.1 → φ₀ (σ₀ v') ∈ X'.1 := by
      intro X' hvX'
      have hmem := hφ_mem (σ₀ v') (g X') (hσ_mem v' X' hvX')
      rwa [hfg X'] at hmem
    have hobs := Set.ext_iff.mp (iInter_facets_containing_eq_singleton hK' v') (φ₀ (σ₀ v'))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hobs
    exact hobs.mp hall
  let e : V ≃ V' := { toFun := φ₀, invFun := σ₀, left_inv := hσφ, right_inv := hφσ }
  have himg_facet : ∀ X : SimplexOfDim K 3, X.1.image e = (f X).1 := by
    intro X
    refine eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨v, hvX, rfl⟩ := mem_image.mp hw
      exact hφ_mem v X hvX
    · rw [card_image_of_injective X.1 e.injective, X.2.2, (f X).2.2]
  have hmap_iff : ∀ τ : Finset V, τ.image e ∈ K' ↔ τ ∈ K := by
    intro τ
    refine ⟨fun hτK' ↦ ?_, fun hτK ↦ ?_⟩
    · obtain ⟨Y', hY'K', hsubY', hY'c⟩ :=
        (isThreeManifoldTriangulation_iff.mp hK').1.exists_coface hτK'
      let Y : SimplexOfDim K' 3 := ⟨Y', hY'K', hY'c⟩
      have hsubX : τ ⊆ (g Y).1 := by
        rw [← image_subset_image_iff e.injective, himg_facet (g Y), hfg Y]
        exact hsubY'
      exact (K.isRelLowerSet_faces (g Y).2.1).2 hsubX
        (image_nonempty.mp (K'.isRelLowerSet_faces hτK').1)
    · obtain ⟨X, hXK, hsubX, hXc⟩ :=
        (isThreeManifoldTriangulation_iff.mp hK).1.exists_coface hτK
      let X₃ : SimplexOfDim K 3 := ⟨X, hXK, hXc⟩
      have hsubf : τ.image e ⊆ (f X₃).1 := by
        rw [← himg_facet X₃]
        exact image_subset_image hsubX
      exact (K'.isRelLowerSet_faces (f X₃).2.1).2 hsubf
        ((K.isRelLowerSet_faces hτK).1.image e)
  let φ : SimplicialIso K K' :=
    { toEquiv := e
      map_mem_iff' := fun τ ↦ by simpa [Finset.map_eq_image] using hmap_iff τ }
  exact ⟨φ, hφ₀_eq, hσ₀_eq, himg_facet⟩

/-- **Theorem 2.4**: A bijection $f : \Delta_3 \to \Delta'_3$ between closed
$3$-manifold triangulations extends to a simplicial isomorphism whenever $F(\{v\})$ and
$F^{-1}(\{v'\})$ are singletons for all $v \in V$ and $v' \in V'$. -/
theorem extendsToIso_of_singleton_facetExtension
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : Function.Bijective f)
    (hF : ∀ v : V, (facetExtension f {v}).card = 1)
    (hFinv : ∀ v' : V', (facetExtension (Function.surjInv hf.2) {v'}).card = 1) :
    ExtendsToIso f := by
  obtain ⟨φ, _, _, himg⟩ :=
    exists_simplicialIso_of_singleton_facetExtension hK hK' hf hF hFinv
  exact extendsToIso_iff.mpr ⟨φ, himg⟩

end IsomorphismExtension

/-! ### 4. Dimensionwise bijectivity and singleton vertex images -/

section DimensionwiseBijective

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}

/-- Condition that the canonical extension `facetExtension f` maps $i$-simplices of $K$ into
$i$-simplices of $K'$ and induces a bijection `SimplexOfDim K i → SimplexOfDim K' i`. -/
def MapsSimplicesBijectively (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (i : ℕ) : Prop :=
  ∃ h : ∀ X : SimplexOfDim K i, facetExtension f X.1 ∈ simplicesOfDim K' i,
    Function.Bijective fun X : SimplexOfDim K i ↦
      (⟨facetExtension f X.1, mem_simplicesOfDim_iff.mp (h X)⟩ : SimplexOfDim K' i)

theorem mapsSimplicesBijectively_iff (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (i : ℕ) :
    MapsSimplicesBijectively f i ↔
      ∃ h : ∀ X : SimplexOfDim K i, facetExtension f X.1 ∈ simplicesOfDim K' i,
        Function.Bijective fun X : SimplexOfDim K i ↦
          (⟨facetExtension f X.1, mem_simplicesOfDim_iff.mp (h X)⟩ : SimplexOfDim K' i) := by
  rfl

/-- Intersection of $F(Y)$ over all $2$-simplices $Y \in \Delta_2$ containing $v$. -/
noncomputable def triangleInter (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (v : V) : Finset V' := by
  classical
  let _ : Fintype (SimplexOfDim K 2) := Subtype.fintype _
  exact (Finset.univ.filter fun Y : SimplexOfDim K 2 ↦ v ∈ Y.1).inf fun Y ↦ facetExtension f Y.1

@[simp, grind =]
theorem mem_triangleInter_iff {f : SimplexOfDim K 3 → SimplexOfDim K' 3} {v : V} {w : V'} :
    w ∈ triangleInter f v ↔ ∀ Y : SimplexOfDim K 2, v ∈ Y.1 → w ∈ facetExtension f Y.1 := by
  classical
  change w ∈ (Finset.univ.filter fun Y : SimplexOfDim K 2 ↦ v ∈ Y.1).inf
    (fun Y ↦ facetExtension f Y.1) ↔ _
  convert Finset.mem_inf using 1
  simp only [mem_filter, mem_univ, true_and]

/-- Intersection of $F(Y)$ over all $2$-simplices $Y \in \Delta_2$ with $v \in Y \subseteq X$. -/
noncomputable def facetTriangleInter (f : SimplexOfDim K 3 → SimplexOfDim K' 3)
    (X : SimplexOfDim K 3) (v : V) : Finset V' := by
  classical
  let _ : Fintype (SimplexOfDim K 2) := Subtype.fintype _
  exact (Finset.univ.filter fun Y : SimplexOfDim K 2 ↦ v ∈ Y.1 ∧ Y.1 ⊆ X.1).inf
    fun Y ↦ facetExtension f Y.1

@[simp, grind =]
theorem mem_facetTriangleInter_iff {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    {X : SimplexOfDim K 3} {v : V} {w : V'} :
    w ∈ facetTriangleInter f X v ↔
      ∀ Y : SimplexOfDim K 2, v ∈ Y.1 → Y.1 ⊆ X.1 → w ∈ facetExtension f Y.1 := by
  classical
  change w ∈ (Finset.univ.filter fun Y : SimplexOfDim K 2 ↦ v ∈ Y.1 ∧ Y.1 ⊆ X.1).inf
    (fun Y ↦ facetExtension f Y.1) ↔ _
  convert Finset.mem_inf using 1
  simp only [mem_filter, mem_univ, true_and, and_imp]

/-- Intersection of $F(Z)$ over all $1$-simplices $Z \in \Delta_1$ with $v \in Z \subseteq Y$. -/
noncomputable def triangleEdgeInter (f : SimplexOfDim K 3 → SimplexOfDim K' 3)
    (Y : SimplexOfDim K 2) (v : V) : Finset V' := by
  classical
  let _ : Fintype (SimplexOfDim K 1) := Subtype.fintype _
  exact (Finset.univ.filter fun Z : SimplexOfDim K 1 ↦ v ∈ Z.1 ∧ Z.1 ⊆ Y.1).inf
    fun Z ↦ facetExtension f Z.1

@[simp, grind =]
theorem mem_triangleEdgeInter_iff {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    {Y : SimplexOfDim K 2} {v : V} {w : V'} :
    w ∈ triangleEdgeInter f Y v ↔
      ∀ Z : SimplexOfDim K 1, v ∈ Z.1 → Z.1 ⊆ Y.1 → w ∈ facetExtension f Z.1 := by
  classical
  change w ∈ (Finset.univ.filter fun Z : SimplexOfDim K 1 ↦ v ∈ Z.1 ∧ Z.1 ⊆ Y.1).inf
    (fun Z ↦ facetExtension f Z.1) ↔ _
  convert Finset.mem_inf using 1
  simp only [mem_filter, mem_univ, true_and, and_imp]

/-- **Lemma 2.6**: For every vertex $v \in V$, $F(\{v\})$ equals the
intersection of $F(Y)$ over all $2$-simplices $Y \in \Delta_2$ containing $v$. -/
theorem facetExtension_singleton_eq_iInter_triangles
    (f : SimplexOfDim K 3 → SimplexOfDim K' 3) (v : V) :
    facetExtension f {v} = triangleInter f v := by
  ext w
  rw [mem_facetExtension_iff, mem_triangleInter_iff]
  refine ⟨fun hw Y hvY ↦ ?_, fun hw X hvX ↦ ?_⟩
  · rw [mem_facetExtension_iff]
    exact fun X hYX ↦ hw X (singleton_subset_iff.mpr (hYX hvY))
  · have hvX' : v ∈ X.1 := singleton_subset_iff.mp hvX
    obtain ⟨a, ha⟩ := card_pos.mp
      (by rw [card_erase_of_mem hvX', X.2.2]; omega : 0 < (X.1.erase v).card)
    obtain ⟨hav, haX⟩ := mem_erase.mp ha
    let Y : SimplexOfDim K 2 :=
      ⟨X.1.erase a, (K.isRelLowerSet_faces X.2.1).2 (erase_subset a X.1)
        (card_pos.mp (by rw [card_erase_of_mem haX, X.2.2]; omega)),
        by rw [card_erase_of_mem haX, X.2.2]⟩
    have hvY : v ∈ Y.1 := mem_erase.mpr ⟨Ne.symm hav, hvX'⟩
    exact facetExtension_subset_of_mem f (erase_subset a X.1) (hw Y hvY)

private lemma card_inter_three_facets_in_four {α : Type*} [DecidableEq α] {S T₁ T₂ T₃ : Finset α}
    (hS : S.card = 4) (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S) (hT₃ : T₃ ⊆ S)
    (hc₁ : T₁.card = 3) (hc₂ : T₂.card = 3) (hc₃ : T₃.card = 3)
    (h₁₂ : T₁ ≠ T₂) (h₁₃ : T₁ ≠ T₃) (h₂₃ : T₂ ≠ T₃) :
    (T₁ ∩ T₂ ∩ T₃).card = 1 := by
  have hex : ∀ {T : Finset α}, T ⊆ S → T.card = 3 → ∃ x ∈ S, T = S.erase x := by
    intro T hTS hTc
    obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hTS, hS, hTc] : (S \ T).card = 1)
    have hx_mem : x ∈ S \ T := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx_mem
    refine ⟨x, hxS, eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hxS, hS, hTc])⟩
    exact fun y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxT (hyx ▸ hy), hTS hy⟩
  obtain ⟨x₁, hx₁S, rfl⟩ := hex hT₁ hc₁
  obtain ⟨x₂, hx₂S, rfl⟩ := hex hT₂ hc₂
  obtain ⟨x₃, hx₃S, rfl⟩ := hex hT₃ hc₃
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ h₁₂ (by rw [h])
  have hx₁₃ : x₁ ≠ x₃ := fun h ↦ h₁₃ (by rw [h])
  have hx₂₃ : x₂ ≠ x₃ := fun h ↦ h₂₃ (by rw [h])
  have heq : S.erase x₁ ∩ S.erase x₂ ∩ S.erase x₃ = S \ {x₁, x₂, x₃} := by
    ext y
    simp only [mem_inter, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [heq, card_sdiff_of_subset]
  · rw [hS, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hx₂₃]
    · simp [hx₁₂, hx₁₃]
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption

private lemma card_inter_two_facets_in_three {α : Type*} [DecidableEq α] {T E₁ E₂ : Finset α}
    (hT : T.card = 3) (hE₁ : E₁ ⊆ T) (hE₂ : E₂ ⊆ T)
    (hc₁ : E₁.card = 2) (hc₂ : E₂.card = 2) (h₁₂ : E₁ ≠ E₂) :
    (E₁ ∩ E₂).card = 1 := by
  have hex : ∀ {E : Finset α}, E ⊆ T → E.card = 2 → ∃ x ∈ T, E = T.erase x := by
    intro E hET hEc
    obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hET, hT, hEc] : (T \ E).card = 1)
    have hx_mem : x ∈ T \ E := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxT, hxE⟩ := mem_sdiff.mp hx_mem
    refine ⟨x, hxT, eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hxT, hT, hEc])⟩
    exact fun y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxE (hyx ▸ hy), hET hy⟩
  obtain ⟨x₁, hx₁T, rfl⟩ := hex hE₁ hc₁
  obtain ⟨x₂, hx₂T, rfl⟩ := hex hE₂ hc₂
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ h₁₂ (by rw [h])
  have heq : T.erase x₁ ∩ T.erase x₂ = T \ {x₁, x₂} := by
    ext y
    simp only [mem_inter, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [heq, card_sdiff_of_subset]
  · rw [hT, card_pair hx₁₂]
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact hx₁T
    · exact mem_singleton.mp hy' ▸ hx₂T

private lemma card_inter_two_triangles_in_four {α : Type*} [DecidableEq α] {S T₁ T₂ : Finset α}
    (hS : S.card = 4) (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S)
    (hc₁ : T₁.card = 3) (hc₂ : T₂.card = 3) (h₁₂ : T₁ ≠ T₂) :
    (T₁ ∩ T₂).card = 2 := by
  have hex : ∀ {T : Finset α}, T ⊆ S → T.card = 3 → ∃ x ∈ S, T = S.erase x := by
    intro T hTS hTc
    obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hTS, hS, hTc] : (S \ T).card = 1)
    have hx_mem : x ∈ S \ T := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx_mem
    refine ⟨x, hxS, eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem hxS, hS, hTc])⟩
    exact fun y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxT (hyx ▸ hy), hTS hy⟩
  obtain ⟨x₁, hx₁S, rfl⟩ := hex hT₁ hc₁
  obtain ⟨x₂, hx₂S, rfl⟩ := hex hT₂ hc₂
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ h₁₂ (by rw [h])
  have heq : S.erase x₁ ∩ S.erase x₂ = S \ {x₁, x₂} := by
    ext y
    simp only [mem_inter, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [heq, card_sdiff_of_subset]
  · rw [hS, card_pair hx₁₂]
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact hx₁S
    · exact mem_singleton.mp hy' ▸ hx₂S

/-- **Lemma 2.7**: When $F$ maps $\Delta_2$ bijectively onto $\Delta'_2$, for
any $X \in \Delta_3$ and $v \in X$, the intersection of $F(Y)$ over all triangles $Y \in \Delta_2$
with $v \in Y \subseteq X$ has cardinality $1$. -/
theorem card_iInter_triangles_in_facet_eq_one
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (h2 : MapsSimplicesBijectively f 2)
    (X : SimplexOfDim K 3) {v : V} (hvX : v ∈ X.1) :
    (facetTriangleInter f X v).card = 1 := by
  obtain ⟨h2_mem, h2_bij⟩ := h2
  obtain ⟨a, b, c, hab, hac, hbc, herase⟩ := card_eq_three.mp
    (by rw [card_erase_of_mem hvX, X.2.2] : (X.1.erase v).card = 3)
  have hmem_erase : ∀ x ∈ ({a, b, c} : Finset V), x ≠ v ∧ x ∈ X.1 := fun x hx ↦
    mem_erase.mp (herase ▸ hx)
  obtain ⟨hav, haX⟩ := hmem_erase a (by simp)
  obtain ⟨hbv, hbX⟩ := hmem_erase b (by simp)
  obtain ⟨hcv, hcX⟩ := hmem_erase c (by simp)
  let mkY : ∀ x ∈ X.1, SimplexOfDim K 2 := fun x hxX ↦
    ⟨X.1.erase x, (K.isRelLowerSet_faces X.2.1).2 (erase_subset x X.1)
      (card_pos.mp (by rw [card_erase_of_mem hxX, X.2.2]; omega)),
      by rw [card_erase_of_mem hxX, X.2.2]⟩
  let Y₁ := mkY a haX
  let Y₂ := mkY b hbX
  let Y₃ := mkY c hcX
  have hY₁₂ : Y₁ ≠ Y₂ := fun h ↦ hab ((erase_inj X.1 haX).mp (congrArg Subtype.val h))
  have hY₁₃ : Y₁ ≠ Y₃ := fun h ↦ hac ((erase_inj X.1 haX).mp (congrArg Subtype.val h))
  have hY₂₃ : Y₂ ≠ Y₃ := fun h ↦ hbc ((erase_inj X.1 hbX).mp (congrArg Subtype.val h))
  have heq : facetTriangleInter f X v =
      facetExtension f Y₁.1 ∩ facetExtension f Y₂.1 ∩ facetExtension f Y₃.1 := by
    ext w
    rw [mem_facetTriangleInter_iff, mem_inter, mem_inter]
    refine ⟨fun hw ↦ ⟨⟨hw Y₁ (mem_erase.mpr ⟨Ne.symm hav, hvX⟩) (erase_subset a X.1),
      hw Y₂ (mem_erase.mpr ⟨Ne.symm hbv, hvX⟩) (erase_subset b X.1)⟩,
      hw Y₃ (mem_erase.mpr ⟨Ne.symm hcv, hvX⟩) (erase_subset c X.1)⟩,
      fun ⟨⟨hw₁, hw₂⟩, hw₃⟩ Y hvY hYX ↦ ?_⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hYX, X.2.2, Y.2.2] : (X.1 \ Y.1).card = 1)
    have hx_mem : x ∈ X.1 \ Y.1 := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxX, hxY⟩ := mem_sdiff.mp hx_mem
    have hY_eq : Y.1 = X.1.erase x := eq_of_subset_of_card_le
      (fun z hz ↦ mem_erase.mpr ⟨fun hzx ↦ hxY (hzx ▸ hz), hYX hz⟩)
      (by rw [card_erase_of_mem hxX, X.2.2, Y.2.2])
    have hxv : x ≠ v := fun h ↦ hxY (h ▸ hvY)
    have hxabc : x ∈ ({a, b, c} : Finset V) := herase ▸ mem_erase.mpr ⟨hxv, hxX⟩
    simp only [mem_insert, mem_singleton] at hxabc
    rcases hxabc with rfl | rfl | rfl
    · exact (show Y = Y₁ from Subtype.ext hY_eq) ▸ hw₁
    · exact (show Y = Y₂ from Subtype.ext hY_eq) ▸ hw₂
    · exact (show Y = Y₃ from Subtype.ext hY_eq) ▸ hw₃
  rw [heq]
  exact card_inter_three_facets_in_four (f X).2.2
    (facetExtension_subset_of_mem f (erase_subset a X.1))
    (facetExtension_subset_of_mem f (erase_subset b X.1))
    (facetExtension_subset_of_mem f (erase_subset c X.1))
    (mem_simplicesOfDim_iff.mp (h2_mem Y₁)).2 (mem_simplicesOfDim_iff.mp (h2_mem Y₂)).2
    (mem_simplicesOfDim_iff.mp (h2_mem Y₃)).2
    (fun h ↦ hY₁₂ (h2_bij.1 (Subtype.ext h)))
    (fun h ↦ hY₁₃ (h2_bij.1 (Subtype.ext h)))
    (fun h ↦ hY₂₃ (h2_bij.1 (Subtype.ext h)))

/-- **Lemma 2.8**: When $F$ maps $\Delta_1$ and $\Delta_2$ bijectively onto
$\Delta'_1$ and $\Delta'_2$, for any $Y \in \Delta_2$ and $v \in Y$, the intersection of $F(Z)$
over all edges $Z \in \Delta_1$ with $v \in Z \subseteq Y$ has cardinality $1$. -/
theorem card_iInter_edges_in_triangle_eq_one
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    (h1 : MapsSimplicesBijectively f 1) (h2 : MapsSimplicesBijectively f 2)
    (Y : SimplexOfDim K 2) {v : V} (hvY : v ∈ Y.1) :
    (triangleEdgeInter f Y v).card = 1 := by
  obtain ⟨h1_mem, h1_bij⟩ := h1
  obtain ⟨h2_mem, _⟩ := h2
  obtain ⟨a, b, hab, herase⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem hvY, Y.2.2] : (Y.1.erase v).card = 2)
  have hmem_erase : ∀ x ∈ ({a, b} : Finset V), x ≠ v ∧ x ∈ Y.1 := fun x hx ↦
    mem_erase.mp (herase ▸ hx)
  obtain ⟨hav, haY⟩ := hmem_erase a (by simp)
  obtain ⟨hbv, hbY⟩ := hmem_erase b (by simp)
  let mkZ : ∀ x ∈ Y.1, SimplexOfDim K 1 := fun x hxY ↦
    ⟨Y.1.erase x, (K.isRelLowerSet_faces Y.2.1).2 (erase_subset x Y.1)
      (card_pos.mp (by rw [card_erase_of_mem hxY, Y.2.2]; omega)),
      by rw [card_erase_of_mem hxY, Y.2.2]⟩
  let Z₁ := mkZ a haY
  let Z₂ := mkZ b hbY
  have hZ₁₂ : Z₁ ≠ Z₂ := fun h ↦ hab ((erase_inj Y.1 haY).mp (congrArg Subtype.val h))
  have heq : triangleEdgeInter f Y v = facetExtension f Z₁.1 ∩ facetExtension f Z₂.1 := by
    ext w
    rw [mem_triangleEdgeInter_iff, mem_inter]
    refine ⟨fun hw ↦ ⟨hw Z₁ (mem_erase.mpr ⟨Ne.symm hav, hvY⟩) (erase_subset a Y.1),
      hw Z₂ (mem_erase.mpr ⟨Ne.symm hbv, hvY⟩) (erase_subset b Y.1)⟩, fun ⟨hw₁, hw₂⟩ Z hvZ hZY ↦ ?_⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hZY, Y.2.2, Z.2.2] : (Y.1 \ Z.1).card = 1)
    have hx_mem : x ∈ Y.1 \ Z.1 := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxY, hxZ⟩ := mem_sdiff.mp hx_mem
    have hZ_eq : Z.1 = Y.1.erase x := eq_of_subset_of_card_le
      (fun z hz ↦ mem_erase.mpr ⟨fun hzx ↦ hxZ (hzx ▸ hz), hZY hz⟩)
      (by rw [card_erase_of_mem hxY, Y.2.2, Z.2.2])
    have hxv : x ≠ v := fun h ↦ hxZ (h ▸ hvZ)
    have hxab : x ∈ ({a, b} : Finset V) := herase ▸ mem_erase.mpr ⟨hxv, hxY⟩
    rcases mem_insert.mp hxab with rfl | hx'
    · exact (show Z = Z₁ from Subtype.ext hZ_eq) ▸ hw₁
    · exact (show Z = Z₂ from Subtype.ext (by rw [hZ_eq, mem_singleton.mp hx'])) ▸ hw₂
  rw [heq]
  exact card_inter_two_facets_in_three (mem_simplicesOfDim_iff.mp (h2_mem Y)).2
    (facetExtension_mono f (erase_subset a Y.1))
    (facetExtension_mono f (erase_subset b Y.1))
    (mem_simplicesOfDim_iff.mp (h1_mem Z₁)).2 (mem_simplicesOfDim_iff.mp (h1_mem Z₂)).2
    (fun h ↦ hZ₁₂ (h1_bij.1 (Subtype.ext h)))

/-- **Lemma 2.9 (Eq. (2.1))**: For $v \in Y \subseteq X$ with
$Y \in \Delta_2$ and $X \in \Delta_3$, the intersection of $F(Z)$ over triangles $Z \in \Delta_2$
($v \in Z \subseteq X$) equals the intersection of $F(Z)$ over edges $Z \in \Delta_1$
($v \in Z \subseteq Y$). -/
theorem iInter_triangles_in_facet_eq_iInter_edges_in_triangle
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    (h1 : MapsSimplicesBijectively f 1) (h2 : MapsSimplicesBijectively f 2)
    (X : SimplexOfDim K 3) (Y : SimplexOfDim K 2) {v : V} (hvY : v ∈ Y.1) (hYX : Y.1 ⊆ X.1) :
    facetTriangleInter f X v = triangleEdgeInter f Y v := by
  obtain ⟨h1_mem, h1_bij⟩ := h1
  obtain ⟨h2_mem, h2_bij⟩ := h2
  have hsub : facetTriangleInter f X v ⊆ triangleEdgeInter f Y v := by
    intro w hw
    rw [mem_facetTriangleInter_iff] at hw
    rw [mem_triangleEdgeInter_iff]
    intro Z hvZ hZY
    have hZX : Z.1 ⊆ X.1 := hZY.trans hYX
    obtain ⟨p, q, hpq, hsdiff⟩ := card_eq_two.mp
      (by rw [card_sdiff_of_subset hZX, X.2.2, Z.2.2] : (X.1 \ Z.1).card = 2)
    have hmem_sdiff : ∀ x ∈ ({p, q} : Finset V), x ∈ X.1 ∧ x ∉ Z.1 := fun x hx ↦
      mem_sdiff.mp (hsdiff ▸ hx)
    obtain ⟨hpX, hpZ⟩ := hmem_sdiff p (by simp)
    obtain ⟨hqX, hqZ⟩ := hmem_sdiff q (by simp)
    let mkW : ∀ x ∈ X.1, SimplexOfDim K 2 := fun x hxX ↦
      ⟨X.1.erase x, (K.isRelLowerSet_faces X.2.1).2 (erase_subset x X.1)
        (card_pos.mp (by rw [card_erase_of_mem hxX, X.2.2]; omega)),
        by rw [card_erase_of_mem hxX, X.2.2]⟩
    let W₁ := mkW p hpX
    let W₂ := mkW q hqX
    have hW₁₂ : W₁ ≠ W₂ := fun h ↦ hpq ((erase_inj X.1 hpX).mp (congrArg Subtype.val h))
    have hZW₁ : Z.1 ⊆ W₁.1 := fun z hz ↦ mem_erase.mpr ⟨fun hzp ↦ hpZ (hzp ▸ hz), hZX hz⟩
    have hZW₂ : Z.1 ⊆ W₂.1 := fun z hz ↦ mem_erase.mpr ⟨fun hzq ↦ hqZ (hzq ▸ hz), hZX hz⟩
    have hFZ_eq : facetExtension f Z.1 = facetExtension f W₁.1 ∩ facetExtension f W₂.1 := by
      refine eq_of_subset_of_card_le
        (subset_inter (facetExtension_mono f hZW₁) (facetExtension_mono f hZW₂)) ?_
      rw [(mem_simplicesOfDim_iff.mp (h1_mem Z)).2, card_inter_two_triangles_in_four (f X).2.2
        (facetExtension_subset_of_mem f (erase_subset p X.1))
        (facetExtension_subset_of_mem f (erase_subset q X.1))
        (mem_simplicesOfDim_iff.mp (h2_mem W₁)).2
        (mem_simplicesOfDim_iff.mp (h2_mem W₂)).2
        (fun h ↦ hW₁₂ (h2_bij.1 (Subtype.ext h)))]
    rw [hFZ_eq, mem_inter]
    exact ⟨hw W₁ (hZW₁ hvZ) (erase_subset p X.1), hw W₂ (hZW₂ hvZ) (erase_subset q X.1)⟩
  exact eq_of_subset_of_card_le hsub
    (by rw [card_iInter_triangles_in_facet_eq_one ⟨h2_mem, h2_bij⟩ X (hYX hvY),
      card_iInter_edges_in_triangle_eq_one ⟨h1_mem, h1_bij⟩ ⟨h2_mem, h2_bij⟩ Y hvY])

/-- If two $3$-simplices $X, Y \in \Delta_3$ containing $v$ share a triangle ($|X \cap Y| = 3$),
then their triangle intersections at $v$ agree. -/
theorem iInter_triangles_in_facet_eq_of_inter_card_three
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    (h1 : MapsSimplicesBijectively f 1) (h2 : MapsSimplicesBijectively f 2)
    {X Y : SimplexOfDim K 3} {v : V} (hvX : v ∈ X.1) (hvY : v ∈ Y.1)
    (hcard : (X.1 ∩ Y.1).card = 3) :
    facetTriangleInter f X v = facetTriangleInter f Y v := by
  let T : SimplexOfDim K 2 :=
    ⟨X.1 ∩ Y.1, (K.isRelLowerSet_faces X.2.1).2 inter_subset_left
      (card_pos.mp (by omega)), hcard⟩
  have hvT : v ∈ T.1 := mem_inter.mpr ⟨hvX, hvY⟩
  rw [iInter_triangles_in_facet_eq_iInter_edges_in_triangle h1 h2 X T hvT inter_subset_left,
    iInter_triangles_in_facet_eq_iInter_edges_in_triangle h1 h2 Y T hvT inter_subset_right]

/-- In a closed $3$-manifold triangulation, any two $3$-simplices $X, Y \in \Delta_3$ containing a
vertex $v$ are connected by a chain of $3$-simplices containing $v$ whose consecutive
intersections have cardinality $3$. -/
theorem exists_ridgeAdjacent_chain_facets_containing {W : Type*} [DecidableEq W]
    {M : AbstractSimplicialComplex W} (hM : IsThreeManifoldTriangulation M)
    {v : W} {X Y : SimplexOfDim M 3} (hvX : v ∈ X.1) (hvY : v ∈ Y.1) :
    Relation.ReflTransGen
      (fun A B : SimplexOfDim M 3 ↦ v ∈ A.1 ∧ v ∈ B.1 ∧ (A.1 ∩ B.1).card = 3) X Y := by
  let L := link M.toPreAbstractSimplicialComplex {v}
  have hLp : L.IsPseudomanifold 2 := ((isThreeManifoldTriangulation_iff.mp hM).2 v).isPseudomanifold
  let toL : ∀ Z : SimplexOfDim M 3, v ∈ Z.1 → {σ : Finset W // σ ∈ L ∧ σ.card = 3} :=
    fun Z hvZ ↦
      ⟨Z.1.erase v, mem_link_nonempty.mpr
        ⟨card_pos.mp (by rw [card_erase_of_mem hvZ, Z.2.2]; omega),
          disjoint_singleton_right.mpr (notMem_erase v Z.1),
          by rw [union_singleton, insert_erase hvZ]; exact Z.2.1⟩,
        by rw [card_erase_of_mem hvZ, Z.2.2]⟩
  let fromL : {σ : Finset W // σ ∈ L ∧ σ.card = 3} → SimplexOfDim M 3 := fun τ ↦
    let h := mem_link_nonempty.mp τ.2.1
    ⟨insert v τ.1, by rw [← union_singleton]; exact h.2.2,
      by rw [card_insert_of_notMem (disjoint_singleton_right.mp h.2.1), τ.2.2]⟩
  have hfrom_mem : ∀ τ : {σ : Finset W // σ ∈ L ∧ σ.card = 3}, v ∈ (fromL τ).1 := fun _ ↦
    mem_insert_self v _
  have hfrom_to : ∀ (Z : SimplexOfDim M 3) (hvZ : v ∈ Z.1), fromL (toL Z hvZ) = Z :=
    fun Z hvZ ↦ Subtype.ext (insert_erase hvZ)
  have hchain : Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent 2 τ₁.1 τ₂.1)
      (toL X hvX) (toL Y hvY) := (isPseudomanifold_iff.mp hLp).2 (toL X hvX) (toL Y hvY)
  have hlift : ∀ τ₁ τ₂ : {σ : Finset W // σ ∈ L ∧ σ.card = 3},
      Relation.ReflTransGen (fun a b ↦ RidgeAdjacent 2 a.1 b.1) τ₁ τ₂ →
      Relation.ReflTransGen
        (fun A B : SimplexOfDim M 3 ↦ v ∈ A.1 ∧ v ∈ B.1 ∧ (A.1 ∩ B.1).card = 3)
        (fromL τ₁) (fromL τ₂) := by
    intro τ₁ τ₂ hr
    induction hr with
    | refl => exact .refl
    | @tail τ₂ τ₃ _ h23 ih =>
      refine ih.tail ⟨hfrom_mem τ₂, hfrom_mem τ₃, ?_⟩
      obtain ⟨_, hcard2⟩ := ridgeAdjacent_iff_card_inter.mp h23
      have hv₂ : v ∉ τ₂.1 := disjoint_singleton_right.mp (mem_link_nonempty.mp τ₂.2.1).2.1
      have hinter : (fromL τ₂).1 ∩ (fromL τ₃).1 = insert v (τ₂.1 ∩ τ₃.1) := by
        ext z
        simp only [fromL, mem_inter, mem_insert]
        tauto
      rw [hinter, card_insert_of_notMem (fun hv ↦ hv₂ (mem_inter.mp hv).1), hcard2]
  simpa only [hfrom_to X hvX, hfrom_to Y hvY] using hlift _ _ hchain

/-- **Corollary 2.12**: In a closed $3$-manifold triangulation, the triangle
intersection at $v$ is independent of the choice of $3$-simplex $X \in \Delta_3$ containing $v$. -/
theorem iInter_triangles_in_facet_eq_of_mem (hK : IsThreeManifoldTriangulation K)
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3}
    (h1 : MapsSimplicesBijectively f 1) (h2 : MapsSimplicesBijectively f 2)
    {X Y : SimplexOfDim K 3} {v : V} (hvX : v ∈ X.1) (hvY : v ∈ Y.1) :
    facetTriangleInter f X v = facetTriangleInter f Y v := by
  have hchain := exists_ridgeAdjacent_chain_facets_containing hK hvX hvY
  induction hchain with
  | refl => rfl
  | @tail A B _ hAB ih =>
    exact (ih hAB.1).trans
      (iInter_triangles_in_facet_eq_of_inter_card_three h1 h2 hAB.1 hAB.2.1 hAB.2.2)

/-- **Lemma 2.5**: If $f : \Delta_3 \to \Delta'_3$ is an intersection-preserving
map between closed $3$-manifold triangulations such that $F$ induces bijections
$\Delta_i \to \Delta'_i$ for $1 \le i \le 3$, then $F(\{v\})$ is a singleton for every $v \in V$. -/
theorem card_facetExtension_singleton_eq_one_of_bijective_faces
    (hK : IsThreeManifoldTriangulation K) (_hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (_hf : IsIntersectionPreserving K K' f)
    (h1 : MapsSimplicesBijectively f 1) (h2 : MapsSimplicesBijectively f 2)
    (_h3 : MapsSimplicesBijectively f 3) (v : V) :
    (facetExtension f {v}).card = 1 := by
  obtain ⟨X₀, hvX₀⟩ := exists_facet_mem_of_isThreeManifoldTriangulation hK v
  suffices h : facetExtension f {v} = facetTriangleInter f X₀ v by
    rw [h]
    exact card_iInter_triangles_in_facet_eq_one h2 X₀ hvX₀
  ext w
  rw [facetExtension_singleton_eq_iInter_triangles, mem_triangleInter_iff,
    mem_facetTriangleInter_iff]
  refine ⟨fun hw Y hvY _ ↦ hw Y hvY, fun hw Y hvY ↦ ?_⟩
  obtain ⟨X, hXK, hYX, hXc⟩ := (isThreeManifoldTriangulation_iff.mp hK).1.exists_coface Y.2.1
  let X' : SimplexOfDim K 3 := ⟨X, hXK, hXc⟩
  have hvX' : v ∈ X'.1 := hYX hvY
  have hwX' : w ∈ facetTriangleInter f X' v :=
    iInter_triangles_in_facet_eq_of_mem hK h1 h2 hvX₀ hvX' ▸ mem_facetTriangleInter_iff.mpr hw
  exact (mem_facetTriangleInter_iff.mp hwX') Y hvY hYX

end DimensionwiseBijective

end Papers.arxiv_2102_13230
