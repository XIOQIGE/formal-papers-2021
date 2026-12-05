module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Mattiolo, Giuseppe Mazzuoccolo,
   Vahan Mkrtchyan, "On sublinear approximations for the Petersen coloring conjecture",
   arXiv:2104.09241 (v1), https://arxiv.org/abs/2104.09241. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Regular
public import TauCeti.Combinatorics.Graph.LineGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

/-!
# Normal Edge-Colorings, Petersen Colorings, and Jaeger's Equivalence

This module formalizes the foundational definitions and Section 1 results of Mattiolo,
Mazzuoccolo, and Mkrtchyan, *On sublinear approximations for the Petersen coloring conjecture*
(`arXiv:2104.09241v1`), under standard Lean axioms on the canonical multigraph carrier
`Graph α β`:

1. **Multigraph incidence and finiteness helpers**:
   the typed incident-edge set `incidentEdgeSet G v : Set E(G)` ($\partial_G(v)$), its cardinality
   and finiteness under `G.IsRegularOfDegree k`, and equivalences between vertex-set finiteness and
   edge-set finiteness for regular multigraphs (`finite_edgeSet_of_isRegularOfDegree`,
   `finite_vertexSet_of_isRegularOfDegree`).
2. **$H$-colorings and the preorder $H \prec G$**:
   `IsGraphColoring G H φ` and `ColorableBy H G` ($H \prec G$), reflexivity, composition,
   transitivity, and invariance under multigraph isomorphisms (`Graph.Iso`).
3. **Poor, rich, and abnormal edges, normal edge-colorings, and $\chi'_N(G)$**:
   the incident color set `incidentColorSet G c v` ($S_{G,c}(v)$), the endpoint color union
   `edgeColorUnion G c e`, poor edges (`IsPoorEdge`, $|S_c(u) \cup S_c(v)| = 3$), rich edges
   (`IsRichEdge`, $|S_c(u) \cup S_c(v)| = 5$), abnormal edges (`IsAbnormalEdge`,
   `abnormalEdgeSet` $N_G(c)$), normal edge-colorings (`IsNormalEdgeColoring`,
   `AdmitsNormalEdgeColoring`), and the normal chromatic index `normalChromaticIndex`
   ($\chi'_N(G)$). Includes cardinality characterizations in cubic multigraphs, color-embedding
   invariance, the fact that every $3$-edge-coloring of a cubic multigraph has only poor edges and
   is normal, and the fact that every finite simple cubic graph admits a normal
   $|E(G)|$-edge-coloring in which every edge is rich.
4. **The Petersen multigraph $P$, the standard $5$-edge-coloring $\tilde{c}$, Jaeger's equivalence,
   and the Petersen Coloring Conjecture**:
   the Petersen multigraph `petersenMultigraph`, its explicit proper $5$-edge-coloring
   `petersenStdColoring` in which every edge is rich, the bijection between vertices of $P$ and
   $3$-element color subsets of `Fin 5`, the unique edge-lookup map `petersenEdgeOfColorSets`,
   Jaeger's equivalence between Petersen colorability $P \prec G$ and normal $5$-edge-colorability
   (`colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five`), and the equivalence
   between the two formulations of Jaeger's Petersen Coloring Conjecture
   (`petersenColoringConjecture_iff_normalChromaticIndexFiveConjecture`).

## Main declarations

* `Papers.arxiv_2104_09241.incidentEdgeSet`,
  `Papers.arxiv_2104_09241.finite_edgeSet_of_isRegularOfDegree`,
  `Papers.arxiv_2104_09241.finite_vertexSet_of_isRegularOfDegree`: typed incident edge sets and
  regular multigraph finiteness.
* `Papers.arxiv_2104_09241.IsGraphColoring`, `Papers.arxiv_2104_09241.ColorableBy`,
  `Papers.arxiv_2104_09241.ColorableBy.refl`, `Papers.arxiv_2104_09241.ColorableBy.trans`:
  $H$-colorings and the relation $H \prec G$.
* `Papers.arxiv_2104_09241.incidentColorSet`, `Papers.arxiv_2104_09241.edgeColorUnion`,
  `Papers.arxiv_2104_09241.IsPoorEdge`, `Papers.arxiv_2104_09241.IsRichEdge`,
  `Papers.arxiv_2104_09241.IsAbnormalEdge`, `Papers.arxiv_2104_09241.abnormalEdgeSet`,
  `Papers.arxiv_2104_09241.IsNormalEdgeColoring`,
  `Papers.arxiv_2104_09241.AdmitsNormalEdgeColoring`,
  `Papers.arxiv_2104_09241.normalChromaticIndex`: poor, rich, and abnormal edges, normal
  edge-colorings, and the normal chromatic index $\chi'_N(G)$.
* `Papers.arxiv_2104_09241.petersenMultigraph`, `Papers.arxiv_2104_09241.petersenStdColoring`,
  `Papers.arxiv_2104_09241.petersenVertexOfColorSet`,
  `Papers.arxiv_2104_09241.petersenEdgeOfColorSets`,
  `Papers.arxiv_2104_09241.colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five`:
  the Petersen multigraph, its standard rich $5$-edge-coloring, and Jaeger's normal coloring
  equivalence.
* `Papers.arxiv_2104_09241.IsBridgeless`,
  `Papers.arxiv_2104_09241.PetersenColoringConjecture`,
  `Papers.arxiv_2104_09241.NormalChromaticIndexFiveConjecture`,
  `Papers.arxiv_2104_09241.petersenColoringConjecture_iff_normalChromaticIndexFiveConjecture`:
  bridgeless multigraphs and the two equivalent formulations of the Petersen Coloring Conjecture.

## Source correspondence

Corresponds to Section 1 of `arXivversion.tex`:

* Section 1, lines 176--180 ($H$-colorings and $H \prec G$) — `incidentEdgeSet`,
  `IsGraphColoring`, `ColorableBy`, `ColorableBy.refl`, `ColorableBy.trans`.
* Conjecture 1 (``) — `PetersenColoringConjecture`.
* Definition 1 (``) — `incidentColorSet`, `edgeColorUnion`, `IsPoorEdge`,
  `IsRichEdge`, `IsAbnormalEdge`, `abnormalEdgeSet`.
* Definition 2 (``) — `IsNormalEdgeColoring`, `AdmitsNormalEdgeColoring`,
  `normalChromaticIndex`.
* Proposition 1 (``, Jaeger 1985) and Figure 2
  (``) — `petersenMultigraph`, `petersenStdColoring`,
  `isRichEdge_petersenStdColoring`, `existsUnique_vertex_incidentColorSet_petersenStdColoring`,
  `existsUnique_edge_petersenStdColoring_of_colorSets`,
  `colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five`.
* Conjecture 2 (``) — `NormalChromaticIndexFiveConjecture`,
  `petersenColoringConjecture_iff_normalChromaticIndexFiveConjecture`.

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2104_09241

universe u v u' v' u'' v'' w w'

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {α'' : Type u''} {β'' : Type v''}
variable {C : Type w} {C' : Type w'}

/-! ### Part 1: Multigraph incidence and finiteness helpers -/

/-- The set of actual edges $\partial_G(v) \subseteq E(G)$ incident to a vertex `v` in `G`. -/
def incidentEdgeSet (G : Graph α β) (v : α) : Set E(G) := {e : E(G) | G.Inc e.1 v}

/-- Definitional expansion of `incidentEdgeSet`. -/
theorem incidentEdgeSet_def (G : Graph α β) (v : α) :
    incidentEdgeSet G v = {e : E(G) | G.Inc e.1 v} := by rfl

/-- An actual edge `e : E(G)` belongs to `incidentEdgeSet G v` if and only if `G.Inc e.1 v`. -/
@[simp, grind =]
theorem mem_incidentEdgeSet {G : Graph α β} {v : α} {e : E(G)} :
    e ∈ incidentEdgeSet G v ↔ G.Inc e.1 v := Iff.rfl

/-- `incidentEdgeSet G v` is the preimage of `G.incidenceSet v` under `Subtype.val`. -/
theorem preimage_val_incidenceSet (G : Graph α β) (v : α) :
    Subtype.val ⁻¹' G.incidenceSet v = incidentEdgeSet G v := by rfl

/-- Mapping `incidentEdgeSet G v` under `Subtype.val` recovers `G.incidenceSet v`. -/
theorem image_val_incidentEdgeSet (G : Graph α β) (v : α) :
    Subtype.val '' incidentEdgeSet G v = G.incidenceSet v := by
  ext e
  simp only [Set.mem_image, mem_incidentEdgeSet, Subtype.exists, exists_and_left, exists_prop,
    Graph.mem_incidenceSet]
  exact ⟨fun ⟨_, h, _, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨e, h, h.edge_mem, rfl⟩⟩

/-- The extended cardinality of `incidentEdgeSet G v` equals that of `G.incidenceSet v`. -/
theorem encard_incidentEdgeSet (G : Graph α β) (v : α) :
    (incidentEdgeSet G v).encard = (G.incidenceSet v).encard := by
  rw [← image_val_incidentEdgeSet, Set.InjOn.encard_image Subtype.val_injective.injOn]

/-- The natural cardinality of `incidentEdgeSet G v` equals `G.incidenceCount v`. -/
theorem ncard_incidentEdgeSet (G : Graph α β) (v : α) :
    (incidentEdgeSet G v).ncard = G.incidenceCount v := by
  rw [Graph.incidenceCount_def, ← image_val_incidentEdgeSet,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- When `G` has finitely many edges, `incidentEdgeSet G v` is finite for every vertex `v`. -/
theorem finite_incidentEdgeSet {G : Graph α β} [Finite E(G)] (v : α) :
    (incidentEdgeSet G v).Finite := Set.toFinite (incidentEdgeSet G v)

/-- In a `k`-regular multigraph, `G.incidenceSet v` is finite for every vertex `v ∈ V(G)`. -/
theorem finite_incidenceSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) {v : α} (hv : v ∈ V(G)) : (G.incidenceSet v).Finite := by
  rw [← Set.encard_lt_top_iff, Graph.isRegularOfDegree_def.mp hG v hv]
  exact WithTop.coe_lt_top k

/-- In a `k`-regular multigraph, `incidentEdgeSet G v` is finite for every vertex `v ∈ V(G)`. -/
theorem finite_incidentEdgeSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) {v : α} (hv : v ∈ V(G)) : (incidentEdgeSet G v).Finite := by
  rw [← Set.encard_lt_top_iff, encard_incidentEdgeSet, Graph.isRegularOfDegree_def.mp hG v hv]
  exact WithTop.coe_lt_top k

/-- In a `k`-regular multigraph, `(incidentEdgeSet G v).ncard = k` for every vertex `v ∈ V(G)`. -/
theorem ncard_incidentEdgeSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) {v : α} (hv : v ∈ V(G)) : (incidentEdgeSet G v).ncard = k := by
  rw [ncard_incidentEdgeSet, hG.incidenceCount_eq hv]

/-- If a `k`-regular multigraph `G` has finitely many actual vertices, then it has finitely many
actual edges. -/
theorem finite_edgeSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) [Finite V(G)] : Finite E(G) := by
  rw [← Set.finite_univ_iff]
  have huniv : (Set.univ : Set E(G)) = ⋃ v : V(G), incidentEdgeSet G v.1 := by
    ext e
    simp only [Set.mem_univ, Set.mem_iUnion, mem_incidentEdgeSet, Subtype.exists, true_iff]
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    exact ⟨x, hxy.left_mem, hxy.inc_left⟩
  rw [huniv]
  exact Set.finite_iUnion fun v ↦ finite_incidentEdgeSet_of_isRegularOfDegree hG v.2

/-- If a `k`-regular multigraph `G` with `1 ≤ k` has finitely many actual edges, then it has
finitely many actual vertices. -/
theorem finite_vertexSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hk : 1 ≤ k) [Finite E(G)] : Finite V(G) := by
  have hsub : V(G) ⊆ ⋃ e : E(G), {v : α | G.Inc e.1 v} := by
    intro v hv
    have hncard : (incidentEdgeSet G v).ncard ≠ 0 := by
      rw [ncard_incidentEdgeSet_of_isRegularOfDegree hG hv]; omega
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hncard
    exact Set.mem_iUnion.mpr ⟨e, he⟩
  have hfin_each : ∀ e : E(G), {v : α | G.Inc e.1 v}.Finite := by
    intro e
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    refine (Set.toFinite ({x, y} : Set α)).subset fun v hv ↦ ?_
    rcases hv.eq_or_eq_of_isLink hxy with rfl | rfl <;> simp
  exact ((Set.finite_iUnion hfin_each).subset hsub).to_subtype

/-- If an edge `e` of `G` is incident to two distinct vertices `u ≠ v`, then `G.IsLink e u v`. -/
theorem isLink_of_inc_of_inc_of_ne {G : Graph α β} {e : β} {u v : α}
    (hu : G.Inc e u) (hv : G.Inc e v) (hne : u ≠ v) : G.IsLink e u v := by
  obtain ⟨w, hw⟩ := hu
  obtain rfl := hv.eq_of_isLink_of_ne_left hw hne.symm
  exact hw

/-- In a simple graph `G`, if `G.IsLink e.1 u v`, then `e` is the unique edge incident to both `u`
and `v`. -/
theorem incidentEdgeSet_inter_eq_singleton_of_simple {G : Graph α β} [G.Simple]
    {e : E(G)} {u v : α} (h : G.IsLink e.1 u v) :
    incidentEdgeSet G u ∩ incidentEdgeSet G v = {e} := by
  ext f
  simp only [Set.mem_inter_iff, mem_incidentEdgeSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨hfu, hfv⟩ ↦ ?_, fun hfe ↦ hfe ▸ ⟨h.inc_left, h.inc_right⟩⟩
  exact Subtype.ext ((isLink_of_inc_of_inc_of_ne hfu hfv h.ne).eq h)

/-! ### Part 2: $H$-colorings and the preorder $H \prec G$ -/

/-- A map $\phi : E(G) \to E(H)$ is an $H$-coloring of $G$ if for every vertex $v \in V(G)$ there
exists a vertex $w \in V(H)$ such that $\phi(\partial_G(v)) = \partial_H(w)$. -/
def IsGraphColoring (G : Graph α β) (H : Graph α' β') (φ : E(G) → E(H)) : Prop :=
  ∀ v ∈ V(G), ∃ w ∈ V(H), φ '' incidentEdgeSet G v = incidentEdgeSet H w

/-- Definitional expansion of `IsGraphColoring`. -/
theorem isGraphColoring_def (G : Graph α β) (H : Graph α' β') (φ : E(G) → E(H)) :
    IsGraphColoring G H φ =
      (∀ v ∈ V(G), ∃ w ∈ V(H), φ '' incidentEdgeSet G v = incidentEdgeSet H w) := by rfl

/-- Characterization of `IsGraphColoring G H φ`. -/
@[simp, grind =]
theorem isGraphColoring_iff {G : Graph α β} {H : Graph α' β'} {φ : E(G) → E(H)} :
    IsGraphColoring G H φ ↔
      ∀ v ∈ V(G), ∃ w ∈ V(H), φ '' incidentEdgeSet G v = incidentEdgeSet H w := Iff.rfl

/-- The relation $H \prec G$ (`ColorableBy H G`), stating that $G$ admits an $H$-coloring
$\phi : E(G) \to E(H)$. -/
def ColorableBy (H : Graph α' β') (G : Graph α β) : Prop :=
  ∃ φ : E(G) → E(H), IsGraphColoring G H φ

/-- Definitional expansion of `ColorableBy`. -/
theorem colorableBy_def (H : Graph α' β') (G : Graph α β) :
    ColorableBy H G = (∃ φ : E(G) → E(H), IsGraphColoring G H φ) := by rfl

/-- Characterization of `ColorableBy H G`. -/
@[simp, grind =]
theorem colorableBy_iff {H : Graph α' β'} {G : Graph α β} :
    ColorableBy H G ↔ ∃ φ : E(G) → E(H), IsGraphColoring G H φ := Iff.rfl

/-- The identity map on `E(G)` is a `G`-coloring of `G`. -/
theorem isGraphColoring_id (G : Graph α β) : IsGraphColoring G G id :=
  fun v hv ↦ ⟨v, hv, Set.image_id _⟩

/-- The relation `ColorableBy` ($H \prec G$) is reflexive. -/
theorem ColorableBy.refl (G : Graph α β) : ColorableBy G G := ⟨id, isGraphColoring_id G⟩

/-- The composition of an $H$-coloring of $G$ and a $K$-coloring of $H$ is a $K$-coloring of $G$. -/
theorem IsGraphColoring.comp {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}
    {ψ : E(H) → E(K)} {φ : E(G) → E(H)}
    (hψ : IsGraphColoring H K ψ) (hφ : IsGraphColoring G H φ) : IsGraphColoring G K (ψ ∘ φ) := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := hφ v hv
  obtain ⟨z, hz, hwz⟩ := hψ w hw
  exact ⟨z, hz, by rw [Set.image_comp, hvw, hwz]⟩

/-- The relation `ColorableBy` ($H \prec G$) is transitive: if $K \prec H$ and $H \prec G$, then
$K \prec G$. -/
theorem ColorableBy.trans {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}
    (hKH : ColorableBy K H) (hHG : ColorableBy H G) : ColorableBy K G := by
  rcases hKH with ⟨ψ, hψ⟩; rcases hHG with ⟨φ, hφ⟩; exact ⟨ψ ∘ φ, hψ.comp hφ⟩

/-- The edge equivalence of a multigraph isomorphism `f : G.Iso H` is an $H$-coloring of $G$. -/
theorem isGraphColoring_edgeEquiv {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) :
    IsGraphColoring G H f.edgeEquiv := by
  intro v hv
  refine ⟨(f.vertexEquiv ⟨v, hv⟩).1, (f.vertexEquiv ⟨v, hv⟩).2, ?_⟩
  ext e'
  simp only [Set.mem_image, mem_incidentEdgeSet]
  refine ⟨fun ⟨e, he, h⟩ ↦ h ▸ (f.map_inc_iff e ⟨v, hv⟩).2 he, fun he' ↦ ?_⟩
  refine ⟨f.edgeEquiv.symm e', ?_, f.edgeEquiv.apply_symm_apply e'⟩
  rwa [← f.map_inc_iff (f.edgeEquiv.symm e') ⟨v, hv⟩, f.edgeEquiv.apply_symm_apply]

/-- A multigraph isomorphism `f : G.Iso H` witnesses `ColorableBy H G`. -/
theorem Iso.colorableBy {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) : ColorableBy H G :=
  ⟨f.edgeEquiv, isGraphColoring_edgeEquiv f⟩

/-- Right invariance of `ColorableBy` under multigraph isomorphism (`G.Iso G'`). -/
theorem Iso.colorableBy_iff {G : Graph α β} {G' : Graph α' β'} {H : Graph α'' β''}
    (f : G.Iso G') : ColorableBy H G ↔ ColorableBy H G' :=
  ⟨fun h ↦ h.trans (Iso.colorableBy f.symm), fun h ↦ h.trans (Iso.colorableBy f)⟩

/-- Left invariance of `ColorableBy` under multigraph isomorphism (`H.Iso H'`). -/
theorem Iso.colorableBy_iff_left {H : Graph α β} {H' : Graph α' β'} {G : Graph α'' β''}
    (f : H.Iso H') : ColorableBy H G ↔ ColorableBy H' G :=
  ⟨fun h ↦ (Iso.colorableBy f).trans h, fun h ↦ (Iso.colorableBy f.symm).trans h⟩

/-! ### Part 3: Incident color sets, poor/rich/abnormal edges, and normal edge-colorings -/

/-- The set of colors $S_{G,c}(v)$ assigned by a proper edge-coloring `c` to the edges incident to
a vertex `v` in `G`. -/
def incidentColorSet (G : Graph α β) (c : G.EdgeColoring C) (v : α) : Set C :=
  c '' incidentEdgeSet G v

/-- Definitional expansion of `incidentColorSet`. -/
theorem incidentColorSet_def (G : Graph α β) (c : G.EdgeColoring C) (v : α) :
    incidentColorSet G c v = c '' incidentEdgeSet G v := by rfl

/-- A color `a` belongs to `incidentColorSet G c v` if and only if some actual edge incident to `v`
receives color `a`. -/
@[simp, grind =]
theorem mem_incidentColorSet {G : Graph α β} {c : G.EdgeColoring C} {v : α} {a : C} :
    a ∈ incidentColorSet G c v ↔ ∃ e : E(G), G.Inc e.1 v ∧ c e = a := by simp [incidentColorSet]

/-- If `e : E(G)` is incident to `v`, then `c e ∈ incidentColorSet G c v`. -/
theorem mem_incidentColorSet_of_inc {G : Graph α β} (c : G.EdgeColoring C)
    {e : E(G)} {v : α} (h : G.Inc e.1 v) : c e ∈ incidentColorSet G c v := ⟨e, h, rfl⟩

/-- A proper edge-coloring is injective on `incidentEdgeSet G v`. -/
theorem injOn_incidentEdgeSet {G : Graph α β} (c : G.EdgeColoring C) (v : α) :
    Set.InjOn c (incidentEdgeSet G v) := c.injOn_incidenceSet v

/-- The cardinality of `incidentColorSet G c v` equals `G.incidenceCount v`. -/
theorem ncard_incidentColorSet (G : Graph α β) (c : G.EdgeColoring C) (v : α) :
    (incidentColorSet G c v).ncard = G.incidenceCount v := by
  rw [incidentColorSet_def, (injOn_incidentEdgeSet c v).ncard_image, ncard_incidentEdgeSet]

/-- In a `k`-regular multigraph, `incidentColorSet G c v` is finite for every `v ∈ V(G)`. -/
theorem finite_incidentColorSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (c : G.EdgeColoring C) (hG : G.IsRegularOfDegree k) {v : α} (hv : v ∈ V(G)) :
    (incidentColorSet G c v).Finite :=
  (finite_incidentEdgeSet_of_isRegularOfDegree hG hv).image c

/-- In a `k`-regular multigraph, `(incidentColorSet G c v).ncard = k` for every `v ∈ V(G)`. -/
theorem ncard_incidentColorSet_of_isRegularOfDegree {G : Graph α β} {k : ℕ}
    (c : G.EdgeColoring C) (hG : G.IsRegularOfDegree k) {v : α} (hv : v ∈ V(G)) :
    (incidentColorSet G c v).ncard = k := by
  rw [ncard_incidentColorSet, hG.incidenceCount_eq hv]

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), `(incidentColorSet G c v).ncard = 3` for every
`v ∈ V(G)`. -/
theorem ncard_incidentColorSet_of_cubic {G : Graph α β} (c : G.EdgeColoring C)
    (hG : G.IsRegularOfDegree 3) {v : α} (hv : v ∈ V(G)) :
    (incidentColorSet G c v).ncard = 3 :=
  ncard_incidentColorSet_of_isRegularOfDegree c hG hv

/-- The set of colors incident to at least one endpoint of an actual edge `e : E(G)`, equal to
$S_{G,c}(u) \cup S_{G,c}(v)$ when `e` links `u` and `v`. -/
def edgeColorUnion (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) : Set C :=
  ⋃ (v : α) (_ : G.Inc e.1 v), incidentColorSet G c v

/-- Definitional expansion of `edgeColorUnion`. -/
theorem edgeColorUnion_def (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) :
    edgeColorUnion G c e = ⋃ (v : α) (_ : G.Inc e.1 v), incidentColorSet G c v := by rfl

/-- Membership characterization for `edgeColorUnion G c e`. -/
@[simp, grind =]
theorem mem_edgeColorUnion {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} {a : C} :
    a ∈ edgeColorUnion G c e ↔ ∃ v : α, G.Inc e.1 v ∧ a ∈ incidentColorSet G c v := by
  simp [edgeColorUnion]

/-- If `G.IsLink e.1 u v`, then `edgeColorUnion G c e` is the union of the incident color sets at
`u` and `v` ($S_{G,c}(u) \cup S_{G,c}(v)$). -/
theorem edgeColorUnion_eq_of_isLink {G : Graph α β} (c : G.EdgeColoring C)
    {e : E(G)} {u v : α} (h : G.IsLink e.1 u v) :
    edgeColorUnion G c e = incidentColorSet G c u ∪ incidentColorSet G c v := by
  ext a
  simp only [mem_edgeColorUnion, Set.mem_union]
  refine ⟨fun ⟨w, hw, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rcases hw.eq_or_eq_of_isLink h with rfl | rfl <;> [exact Or.inl ha; exact Or.inr ha]
  · rcases ha with ha | ha <;> [exact ⟨u, h.inc_left, ha⟩; exact ⟨v, h.inc_right, ha⟩]

/-- An edge `e : E(G)` is **poor** with respect to an edge-coloring `c` if the union of the
incident color sets of its endpoints has cardinality $3$ ($|S_c(u) \cup S_c(v)| = 3$). -/
def IsPoorEdge (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) : Prop :=
  (edgeColorUnion G c e).ncard = 3

/-- Definitional expansion of `IsPoorEdge`. -/
theorem isPoorEdge_def (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) :
    IsPoorEdge G c e = ((edgeColorUnion G c e).ncard = 3) := by rfl

/-- Characterization of `IsPoorEdge G c e`. -/
@[simp, grind =]
theorem isPoorEdge_iff {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} :
    IsPoorEdge G c e ↔ (edgeColorUnion G c e).ncard = 3 := Iff.rfl

/-- Characterization of `IsPoorEdge G c e` when `G.IsLink e.1 u v`. -/
theorem isPoorEdge_iff_of_isLink {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsPoorEdge G c e ↔ (incidentColorSet G c u ∪ incidentColorSet G c v).ncard = 3 := by
  rw [isPoorEdge_iff, edgeColorUnion_eq_of_isLink c h]

/-- An edge `e : E(G)` is **rich** with respect to an edge-coloring `c` if the union of the
incident color sets of its endpoints has cardinality $5$ ($|S_c(u) \cup S_c(v)| = 5$). -/
def IsRichEdge (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) : Prop :=
  (edgeColorUnion G c e).ncard = 5

/-- Definitional expansion of `IsRichEdge`. -/
theorem isRichEdge_def (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) :
    IsRichEdge G c e = ((edgeColorUnion G c e).ncard = 5) := by rfl

/-- Characterization of `IsRichEdge G c e`. -/
@[simp, grind =]
theorem isRichEdge_iff {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} :
    IsRichEdge G c e ↔ (edgeColorUnion G c e).ncard = 5 := Iff.rfl

/-- Characterization of `IsRichEdge G c e` when `G.IsLink e.1 u v`. -/
theorem isRichEdge_iff_of_isLink {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsRichEdge G c e ↔ (incidentColorSet G c u ∪ incidentColorSet G c v).ncard = 5 := by
  rw [isRichEdge_iff, edgeColorUnion_eq_of_isLink c h]

/-- An edge `e : E(G)` is **abnormal** with respect to an edge-coloring `c` if it is neither poor
nor rich. -/
def IsAbnormalEdge (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) : Prop :=
  ¬ IsPoorEdge G c e ∧ ¬ IsRichEdge G c e

/-- Definitional expansion of `IsAbnormalEdge`. -/
theorem isAbnormalEdge_def (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) :
    IsAbnormalEdge G c e = (¬ IsPoorEdge G c e ∧ ¬ IsRichEdge G c e) := by rfl

/-- Characterization of `IsAbnormalEdge G c e`. -/
@[simp, grind =]
theorem isAbnormalEdge_iff {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} :
    IsAbnormalEdge G c e ↔ ¬ IsPoorEdge G c e ∧ ¬ IsRichEdge G c e := Iff.rfl

/-- Characterization of `IsAbnormalEdge G c e` when `G.IsLink e.1 u v`. -/
theorem isAbnormalEdge_iff_of_isLink {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsAbnormalEdge G c e ↔
      (incidentColorSet G c u ∪ incidentColorSet G c v).ncard ≠ 3 ∧
        (incidentColorSet G c u ∪ incidentColorSet G c v).ncard ≠ 5 := by
  rw [isAbnormalEdge_iff, isPoorEdge_iff_of_isLink h, isRichEdge_iff_of_isLink h]

/-- The set $N_G(c)$ of abnormal edges of `G` with respect to an edge-coloring `c`. -/
def abnormalEdgeSet (G : Graph α β) (c : G.EdgeColoring C) : Set E(G) :=
  {e : E(G) | IsAbnormalEdge G c e}

/-- Definitional expansion of `abnormalEdgeSet`. -/
theorem abnormalEdgeSet_def (G : Graph α β) (c : G.EdgeColoring C) :
    abnormalEdgeSet G c = {e : E(G) | IsAbnormalEdge G c e} := by rfl

/-- An actual edge `e : E(G)` lies in `abnormalEdgeSet G c` if and only if
`IsAbnormalEdge G c e`. -/
@[simp, grind =]
theorem mem_abnormalEdgeSet {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} :
    e ∈ abnormalEdgeSet G c ↔ IsAbnormalEdge G c e := Iff.rfl

/-- Inclusion-exclusion bounds on endpoint incident color sets in a cubic multigraph. -/
private theorem ncard_union_add_ncard_inter_incidentColorSet_of_cubic {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    (incidentColorSet G c u ∪ incidentColorSet G c v).ncard +
        (incidentColorSet G c u ∩ incidentColorSet G c v).ncard = 6 ∧
      1 ≤ (incidentColorSet G c u ∩ incidentColorSet G c v).ncard ∧
      (incidentColorSet G c u ∩ incidentColorSet G c v).ncard ≤ 3 := by
  have hfin_u := finite_incidentColorSet_of_isRegularOfDegree c hG h.left_mem
  have hfin_v := finite_incidentColorSet_of_isRegularOfDegree c hG h.right_mem
  have hcard_u := ncard_incidentColorSet_of_cubic c hG h.left_mem
  have hcard_v := ncard_incidentColorSet_of_cubic c hG h.right_mem
  have hsum := Set.ncard_union_add_ncard_inter (incidentColorSet G c u)
    (incidentColorSet G c v) hfin_u hfin_v
  have hce : ({c e} : Set C) ⊆ incidentColorSet G c u ∩ incidentColorSet G c v :=
    Set.singleton_subset_iff.mpr
      ⟨mem_incidentColorSet_of_inc c h.inc_left, mem_incidentColorSet_of_inc c h.inc_right⟩
  have hsub_u : incidentColorSet G c u ∩ incidentColorSet G c v ⊆ incidentColorSet G c u :=
    Set.inter_subset_left
  have h1 : 1 ≤ (incidentColorSet G c u ∩ incidentColorSet G c v).ncard := by
    simpa using Set.ncard_le_ncard hce (hfin_u.subset hsub_u)
  have h3 : (incidentColorSet G c u ∩ incidentColorSet G c v).ncard ≤ 3 := by
    have hle := Set.ncard_le_ncard hsub_u hfin_u; omega
  exact ⟨by omega, h1, h3⟩

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), the endpoint color union of every edge has
cardinality between $3$ and $5$. -/
theorem three_le_ncard_edgeColorUnion_and_le_five {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) (e : E(G)) :
    3 ≤ (edgeColorUnion G c e).ncard ∧ (edgeColorUnion G c e).ncard ≤ 5 := by
  obtain ⟨u, v, h⟩ := G.exists_isLink_of_mem_edgeSet e.2
  obtain ⟨hsum, h1, h3⟩ := ncard_union_add_ncard_inter_incidentColorSet_of_cubic hG c h
  rw [edgeColorUnion_eq_of_isLink c h]; omega

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), an edge `e` is abnormal if and only if
`(edgeColorUnion G c e).ncard = 4`. -/
theorem isAbnormalEdge_iff_ncard_eq_four {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) (e : E(G)) :
    IsAbnormalEdge G c e ↔ (edgeColorUnion G c e).ncard = 4 := by
  obtain ⟨h3, h5⟩ := three_le_ncard_edgeColorUnion_and_le_five hG c e
  rw [isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff]; omega

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), an edge `e` linking `u` and `v` is poor if and
only if `incidentColorSet G c u = incidentColorSet G c v`. -/
theorem isPoorEdge_iff_incidentColorSet_eq {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsPoorEdge G c e ↔ incidentColorSet G c u = incidentColorSet G c v := by
  have hfin_u := finite_incidentColorSet_of_isRegularOfDegree c hG h.left_mem
  have hfin_v := finite_incidentColorSet_of_isRegularOfDegree c hG h.right_mem
  have hcard_u := ncard_incidentColorSet_of_cubic c hG h.left_mem
  have hcard_v := ncard_incidentColorSet_of_cubic c hG h.right_mem
  rw [isPoorEdge_iff_of_isLink h]
  refine ⟨fun h3 ↦ ?_, fun heq ↦ by rw [heq, Set.union_self, hcard_v]⟩
  have hu_eq := Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega) (hfin_u.union hfin_v)
  have hv_eq := Set.eq_of_subset_of_ncard_le Set.subset_union_right (by omega) (hfin_u.union hfin_v)
  exact hu_eq.trans hv_eq.symm

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), an edge `e` linking `u` and `v` is rich if and
only if `incidentColorSet G c u ∩ incidentColorSet G c v = {c e}`. -/
theorem isRichEdge_iff_inter_eq_singleton {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsRichEdge G c e ↔ incidentColorSet G c u ∩ incidentColorSet G c v = {c e} := by
  have hfin_u := finite_incidentColorSet_of_isRegularOfDegree c hG h.left_mem
  obtain ⟨hsum, _, _⟩ := ncard_union_add_ncard_inter_incidentColorSet_of_cubic hG c h
  have hce : ({c e} : Set C) ⊆ incidentColorSet G c u ∩ incidentColorSet G c v :=
    Set.singleton_subset_iff.mpr
      ⟨mem_incidentColorSet_of_inc c h.inc_left, mem_incidentColorSet_of_inc c h.inc_right⟩
  rw [isRichEdge_iff_of_isLink h]
  refine ⟨fun h5 ↦ ?_, fun hinter ↦ ?_⟩
  · have hle1 : (incidentColorSet G c u ∩ incidentColorSet G c v).ncard ≤ 1 := by omega
    exact (Set.eq_of_subset_of_ncard_le hce (by simpa using hle1)
      (hfin_u.subset Set.inter_subset_left)).symm
  · have h1 : (incidentColorSet G c u ∩ incidentColorSet G c v).ncard = 1 := by
      rw [hinter, Set.ncard_singleton]
    omega

/-- In a cubic multigraph (`G.IsRegularOfDegree 3`), an edge `e` linking `u` and `v` is abnormal if
and only if `(incidentColorSet G c u ∩ incidentColorSet G c v).ncard = 2`. -/
theorem isAbnormalEdge_iff_ncard_inter_eq_two {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring C) {e : E(G)} {u v : α}
    (h : G.IsLink e.1 u v) :
    IsAbnormalEdge G c e ↔ (incidentColorSet G c u ∩ incidentColorSet G c v).ncard = 2 := by
  obtain ⟨hsum, _, _⟩ := ncard_union_add_ncard_inter_incidentColorSet_of_cubic hG c h
  rw [isAbnormalEdge_iff_ncard_eq_four hG c e, edgeColorUnion_eq_of_isLink c h]; omega

/-- A proper edge-coloring `c` of `G` is **normal** if every edge of `G` is either poor or rich
with respect to `c`. -/
def IsNormalEdgeColoring (G : Graph α β) (c : G.EdgeColoring C) : Prop :=
  ∀ e : E(G), IsPoorEdge G c e ∨ IsRichEdge G c e

/-- Definitional expansion of `IsNormalEdgeColoring`. -/
theorem isNormalEdgeColoring_def (G : Graph α β) (c : G.EdgeColoring C) :
    IsNormalEdgeColoring G c = (∀ e : E(G), IsPoorEdge G c e ∨ IsRichEdge G c e) := by rfl

/-- Characterization of `IsNormalEdgeColoring G c`. -/
@[simp, grind =]
theorem isNormalEdgeColoring_iff {G : Graph α β} {c : G.EdgeColoring C} :
    IsNormalEdgeColoring G c ↔ ∀ e : E(G), IsPoorEdge G c e ∨ IsRichEdge G c e := Iff.rfl

/-- An edge-coloring `c` is normal if and only if its abnormal edge set $N_G(c)$ is empty. -/
theorem isNormalEdgeColoring_iff_abnormalEdgeSet_eq_empty {G : Graph α β}
    {c : G.EdgeColoring C} : IsNormalEdgeColoring G c ↔ abnormalEdgeSet G c = ∅ := by
  rw [isNormalEdgeColoring_iff, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun e ↦ ?_
  rw [mem_abnormalEdgeSet, isAbnormalEdge_iff]; tauto

/-- When `G` has finitely many edges, an edge-coloring `c` is normal if and only if
$|N_G(c)| = 0$. -/
theorem isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero {G : Graph α β} [Finite E(G)]
    {c : G.EdgeColoring C} : IsNormalEdgeColoring G c ↔ (abnormalEdgeSet G c).ncard = 0 := by
  rw [isNormalEdgeColoring_iff_abnormalEdgeSet_eq_empty,
    Set.ncard_eq_zero (Set.toFinite (abnormalEdgeSet G c))]

/-- Pointwise evaluation of `G.lineGraph.recolorOfEmbedding f c`. -/
theorem recolorOfEmbedding_apply {G : Graph α β} (f : C ↪ C') (c : G.EdgeColoring C) (e : E(G)) :
    G.lineGraph.recolorOfEmbedding f c e = f (c e) := by rfl

/-- Pointwise evaluation of `G.lineGraph.recolorOfEquiv f c`. -/
theorem recolorOfEquiv_apply {G : Graph α β} (f : C ≃ C') (c : G.EdgeColoring C) (e : E(G)) :
    G.lineGraph.recolorOfEquiv f c e = f (c e) := by rfl

/-- Recoloring along a color embedding `f : C ↪ C'` maps `incidentColorSet` by `f '' ·`. -/
theorem incidentColorSet_recolorOfEmbedding {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (v : α) :
    incidentColorSet G (G.lineGraph.recolorOfEmbedding f c) v = f '' incidentColorSet G c v := by
  ext a'; simp [incidentColorSet]

/-- Recoloring along a color equivalence `f : C ≃ C'` maps `incidentColorSet` by `f '' ·`. -/
theorem incidentColorSet_recolorOfEquiv {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) (v : α) :
    incidentColorSet G (G.lineGraph.recolorOfEquiv f c) v = f '' incidentColorSet G c v :=
  incidentColorSet_recolorOfEmbedding f.toEmbedding c v

/-- Recoloring along a color embedding `f : C ↪ C'` maps `edgeColorUnion` by `f '' ·`. -/
theorem edgeColorUnion_recolorOfEmbedding {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    edgeColorUnion G (G.lineGraph.recolorOfEmbedding f c) e = f '' edgeColorUnion G c e := by
  ext a'; simp only [mem_edgeColorUnion, incidentColorSet_recolorOfEmbedding, Set.mem_image]; aesop

/-- Recoloring along a color equivalence `f : C ≃ C'` maps `edgeColorUnion` by `f '' ·`. -/
theorem edgeColorUnion_recolorOfEquiv {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    edgeColorUnion G (G.lineGraph.recolorOfEquiv f c) e = f '' edgeColorUnion G c e :=
  edgeColorUnion_recolorOfEmbedding f.toEmbedding c e

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `(edgeColorUnion G c e).ncard`. -/
theorem ncard_edgeColorUnion_recolorOfEmbedding {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    (edgeColorUnion G (G.lineGraph.recolorOfEmbedding f c) e).ncard =
      (edgeColorUnion G c e).ncard := by
  rw [edgeColorUnion_recolorOfEmbedding, Set.ncard_image_of_injective _ f.injective]

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `IsPoorEdge`. -/
theorem isPoorEdge_recolorOfEmbedding_iff {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsPoorEdge G (G.lineGraph.recolorOfEmbedding f c) e ↔ IsPoorEdge G c e := by
  unfold IsPoorEdge; rw [ncard_edgeColorUnion_recolorOfEmbedding]

/-- Recoloring along a color equivalence `f : C ≃ C'` preserves `IsPoorEdge`. -/
theorem isPoorEdge_recolorOfEquiv_iff {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsPoorEdge G (G.lineGraph.recolorOfEquiv f c) e ↔ IsPoorEdge G c e :=
  isPoorEdge_recolorOfEmbedding_iff f.toEmbedding c e

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `IsRichEdge`. -/
theorem isRichEdge_recolorOfEmbedding_iff {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsRichEdge G (G.lineGraph.recolorOfEmbedding f c) e ↔ IsRichEdge G c e := by
  unfold IsRichEdge; rw [ncard_edgeColorUnion_recolorOfEmbedding]

/-- Recoloring along a color equivalence `f : C ≃ C'` preserves `IsRichEdge`. -/
theorem isRichEdge_recolorOfEquiv_iff {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsRichEdge G (G.lineGraph.recolorOfEquiv f c) e ↔ IsRichEdge G c e :=
  isRichEdge_recolorOfEmbedding_iff f.toEmbedding c e

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `IsAbnormalEdge`. -/
theorem isAbnormalEdge_recolorOfEmbedding_iff {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsAbnormalEdge G (G.lineGraph.recolorOfEmbedding f c) e ↔ IsAbnormalEdge G c e := by
  unfold IsAbnormalEdge; rw [isPoorEdge_recolorOfEmbedding_iff, isRichEdge_recolorOfEmbedding_iff]

/-- Recoloring along a color equivalence `f : C ≃ C'` preserves `IsAbnormalEdge`. -/
theorem isAbnormalEdge_recolorOfEquiv_iff {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) (e : E(G)) :
    IsAbnormalEdge G (G.lineGraph.recolorOfEquiv f c) e ↔ IsAbnormalEdge G c e :=
  isAbnormalEdge_recolorOfEmbedding_iff f.toEmbedding c e

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `abnormalEdgeSet`. -/
theorem abnormalEdgeSet_recolorOfEmbedding {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) :
    abnormalEdgeSet G (G.lineGraph.recolorOfEmbedding f c) = abnormalEdgeSet G c := by
  ext e
  change IsAbnormalEdge G (G.lineGraph.recolorOfEmbedding f c) e ↔ IsAbnormalEdge G c e
  exact isAbnormalEdge_recolorOfEmbedding_iff f c e

/-- Recoloring along a color equivalence `f : C ≃ C'` preserves `abnormalEdgeSet`. -/
theorem abnormalEdgeSet_recolorOfEquiv {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) :
    abnormalEdgeSet G (G.lineGraph.recolorOfEquiv f c) = abnormalEdgeSet G c :=
  abnormalEdgeSet_recolorOfEmbedding f.toEmbedding c

/-- Recoloring along a color embedding `f : C ↪ C'` preserves `IsNormalEdgeColoring`. -/
theorem isNormalEdgeColoring_recolorOfEmbedding_iff {G : Graph α β} (f : C ↪ C')
    (c : G.EdgeColoring C) :
    IsNormalEdgeColoring G (G.lineGraph.recolorOfEmbedding f c) ↔ IsNormalEdgeColoring G c := by
  unfold IsNormalEdgeColoring
  refine forall_congr' fun e ↦ ?_
  rw [isPoorEdge_recolorOfEmbedding_iff, isRichEdge_recolorOfEmbedding_iff]

/-- Recoloring along a color equivalence `f : C ≃ C'` preserves `IsNormalEdgeColoring`. -/
theorem isNormalEdgeColoring_recolorOfEquiv_iff {G : Graph α β} (f : C ≃ C')
    (c : G.EdgeColoring C) :
    IsNormalEdgeColoring G (G.lineGraph.recolorOfEquiv f c) ↔ IsNormalEdgeColoring G c :=
  isNormalEdgeColoring_recolorOfEmbedding_iff f.toEmbedding c

/-- A multigraph `G` admits a normal $k$-edge-coloring if there exists a proper edge-coloring
`c : G.EdgeColoring (Fin k)` that is normal. -/
def AdmitsNormalEdgeColoring (G : Graph α β) (k : ℕ) : Prop :=
  ∃ c : G.EdgeColoring (Fin k), IsNormalEdgeColoring G c

/-- Definitional expansion of `AdmitsNormalEdgeColoring`. -/
theorem admitsNormalEdgeColoring_def (G : Graph α β) (k : ℕ) :
    AdmitsNormalEdgeColoring G k = (∃ c : G.EdgeColoring (Fin k), IsNormalEdgeColoring G c) := by
  rfl

/-- Characterization of `AdmitsNormalEdgeColoring G k`. -/
@[simp, grind =]
theorem admitsNormalEdgeColoring_iff {G : Graph α β} {k : ℕ} :
    AdmitsNormalEdgeColoring G k ↔ ∃ c : G.EdgeColoring (Fin k), IsNormalEdgeColoring G c :=
  Iff.rfl

/-- Monotonicity of normal $k$-edge-colorability in the number of colors `k`. -/
theorem AdmitsNormalEdgeColoring.mono {G : Graph α β} {k₀ k : ℕ} (h : k₀ ≤ k)
    (hc : AdmitsNormalEdgeColoring G k₀) : AdmitsNormalEdgeColoring G k := by
  rcases hc with ⟨c, hc⟩
  exact ⟨G.lineGraph.recolorOfEmbedding (Fin.castLEEmb h) c,
    (isNormalEdgeColoring_recolorOfEmbedding_iff (Fin.castLEEmb h) c).2 hc⟩

/-- The **normal chromatic index** $\chi'_N(G) \in \mathbb{N}_\infty$, defined as the minimum
$k \in \mathbb{N}$ such that $G$ admits a normal $k$-edge-coloring (or $\top$ if none exists). -/
noncomputable def normalChromaticIndex (G : Graph α β) : ℕ∞ :=
  sInf {(k : ℕ∞) | ∃ k₀ : ℕ, k = k₀ ∧ AdmitsNormalEdgeColoring G k₀}

/-- Definitional expansion of `normalChromaticIndex`. -/
theorem normalChromaticIndex_def (G : Graph α β) :
    normalChromaticIndex G =
      sInf {(k : ℕ∞) | ∃ k₀ : ℕ, k = k₀ ∧ AdmitsNormalEdgeColoring G k₀} := by rfl

/-- For any $k \in \mathbb{N}$, $\chi'_N(G) \le k$ if and only if $G$ admits a normal
$k$-edge-coloring. -/
theorem normalChromaticIndex_le_iff {G : Graph α β} (k : ℕ) :
    normalChromaticIndex G ≤ k ↔ AdmitsNormalEdgeColoring G k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ sInf_le ⟨k, rfl, hk⟩⟩
  by_contra hnot
  have hlt : ((k + 1 : ℕ) : ℕ∞) ≤ normalChromaticIndex G := by
    refine le_sInf ?_
    rintro _ ⟨k₀, rfl, hk₀⟩
    have hnot_le : ¬ k₀ ≤ k := fun h ↦ hnot (hk₀.mono h)
    exact Nat.cast_le.mpr (by omega)
  have hcontra : k + 1 ≤ k := Nat.cast_le.mp (hlt.trans hle)
  omega

/-- In any proper $3$-edge-coloring `c : G.EdgeColoring (Fin 3)` of a cubic multigraph, every edge
is poor. -/
theorem isPoorEdge_of_fin_three {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    (c : G.EdgeColoring (Fin 3)) (e : E(G)) : IsPoorEdge G c e := by
  rw [isPoorEdge_iff]
  have hge := (three_le_ncard_edgeColorUnion_and_le_five hG c e).1
  have hle : (edgeColorUnion G c e).ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega

/-- Every proper $3$-edge-coloring `c : G.EdgeColoring (Fin 3)` of a cubic multigraph is normal. -/
theorem isNormalEdgeColoring_of_fin_three {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    (c : G.EdgeColoring (Fin 3)) : IsNormalEdgeColoring G c :=
  fun e ↦ Or.inl (isPoorEdge_of_fin_three hG c e)

/-- A $3$-edge-colorable cubic multigraph has normal chromatic index at most $3$. -/
theorem normalChromaticIndex_le_three_of_edgeColoring_three {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring (Fin 3)) : normalChromaticIndex G ≤ 3 :=
  (normalChromaticIndex_le_iff 3).mpr ⟨c, isNormalEdgeColoring_of_fin_three hG c⟩

/-- A $3$-edge-colorable cubic multigraph has normal chromatic index at most $5$. -/
theorem normalChromaticIndex_le_five_of_edgeColoring_three {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring (Fin 3)) : normalChromaticIndex G ≤ 5 :=
  (normalChromaticIndex_le_three_of_edgeColoring_three hG c).trans (by decide)

/-- Under the tautological edge-coloring `G.lineGraph.selfColoring : G.EdgeColoring E(G)` of a
simple cubic graph `G`, every edge is rich. -/
theorem isRichEdge_selfColoring_of_simple {G : Graph α β} [G.Simple]
    (hG : G.IsRegularOfDegree 3) (e : E(G)) : IsRichEdge G G.lineGraph.selfColoring e := by
  obtain ⟨u, v, h⟩ := G.exists_isLink_of_mem_edgeSet e.2
  rw [isRichEdge_iff_inter_eq_singleton hG G.lineGraph.selfColoring h]
  have hu : incidentColorSet G G.lineGraph.selfColoring u = incidentEdgeSet G u := Set.image_id _
  have hv : incidentColorSet G G.lineGraph.selfColoring v = incidentEdgeSet G v := Set.image_id _
  rw [hu, hv, incidentEdgeSet_inter_eq_singleton_of_simple h]; rfl

/-- Every finite simple cubic graph `G` admits a proper `E(G).ncard`-edge-coloring in which every
edge is rich (and which is therefore normal). -/
theorem exists_rich_edgeColoring_ncard_edgeSet {G : Graph α β} [G.Simple] [Finite E(G)]
    (hG : G.IsRegularOfDegree 3) :
    ∃ c : G.EdgeColoring (Fin E(G).ncard),
      (∀ e : E(G), IsRichEdge G c e) ∧ IsNormalEdgeColoring G c := by
  have hcard : Nat.card E(G) = E(G).ncard := Nat.card_coe_set_eq E(G)
  let eqv : E(G) ≃ Fin E(G).ncard := (Finite.equivFin E(G)).trans (finCongr hcard)
  let c : G.EdgeColoring (Fin E(G).ncard) :=
    G.lineGraph.recolorOfEquiv eqv G.lineGraph.selfColoring
  have hrich : ∀ e : E(G), IsRichEdge G c e := fun e ↦
    (isRichEdge_recolorOfEquiv_iff eqv G.lineGraph.selfColoring e).2
      (isRichEdge_selfColoring_of_simple hG e)
  exact ⟨c, hrich, fun e ↦ Or.inr (hrich e)⟩

/-- Every finite simple cubic graph `G` admits a normal `E(G).ncard`-edge-coloring. -/
theorem admitsNormalEdgeColoring_ncard_edgeSet {G : Graph α β} [G.Simple] [Finite E(G)]
    (hG : G.IsRegularOfDegree 3) : AdmitsNormalEdgeColoring G E(G).ncard := by
  obtain ⟨c, _, hnorm⟩ := exists_rich_edgeColoring_ncard_edgeSet hG; exact ⟨c, hnorm⟩

/-- Every finite simple cubic graph `G` satisfies $\chi'_N(G) \le |E(G)|$. -/
theorem normalChromaticIndex_le_ncard_edgeSet {G : Graph α β} [G.Simple] [Finite E(G)]
    (hG : G.IsRegularOfDegree 3) : normalChromaticIndex G ≤ E(G).ncard :=
  (normalChromaticIndex_le_iff E(G).ncard).mpr (admitsNormalEdgeColoring_ncard_edgeSet hG)

/-! ### Part 4: The Petersen multigraph $P$, standard $5$-edge-coloring $\tilde{c}$, and Jaeger's
equivalence -/

/-- The **Petersen multigraph** $P$ on `Fin 5 × Bool`, obtained from `SimpleGraph.petersenGraph` via
`Graph.ofSimpleGraph`. -/
def petersenMultigraph : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)) :=
  Graph.ofSimpleGraph SimpleGraph.petersenGraph

/-- Definitional expansion of `petersenMultigraph`. -/
theorem petersenMultigraph_def :
    petersenMultigraph = Graph.ofSimpleGraph SimpleGraph.petersenGraph := by rfl

/-- The Petersen multigraph is loopless. -/
instance instLooplessPetersenMultigraph : petersenMultigraph.Loopless := by
  rw [petersenMultigraph_def]; infer_instance

/-- The Petersen multigraph is simple. -/
instance instSimplePetersenMultigraph : petersenMultigraph.Simple where
  not_isLoopAt := petersenMultigraph.not_isLoopAt
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

/-- The vertex set of `petersenMultigraph` is `Set.univ`. -/
@[simp]
theorem vertexSet_petersenMultigraph : V(petersenMultigraph) = Set.univ := by rfl

/-- The edge set of `petersenMultigraph` is `SimpleGraph.petersenGraph.edgeSet`. -/
@[simp]
theorem edgeSet_petersenMultigraph :
    E(petersenMultigraph) = SimpleGraph.petersenGraph.edgeSet := by rfl

/-- `V(petersenMultigraph)` is finite. -/
instance instFiniteVertexSetPetersenMultigraph : Finite V(petersenMultigraph) :=
  Set.toFinite V(petersenMultigraph)

/-- `E(petersenMultigraph)` is finite. -/
instance instFiniteEdgeSetPetersenMultigraph : Finite E(petersenMultigraph) :=
  Set.toFinite E(petersenMultigraph)

/-- The Petersen multigraph is $3$-regular (`petersenMultigraph.IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_petersenMultigraph : petersenMultigraph.IsRegularOfDegree 3 :=
  Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr SimpleGraph.isRegularOfDegree_petersenGraph

/-- Characterization of `petersenMultigraph.IsLink e x y`. -/
theorem petersenMultigraph_isLink_iff {e : Sym2 (Fin 5 × Bool)} {x y : Fin 5 × Bool} :
    petersenMultigraph.IsLink e x y ↔
      e = s(x, y) ∧ SimpleGraph.petersenGraph.Adj x y := by
  change e = s(x, y) ∧ e ∈ SimpleGraph.petersenGraph.edgeSet ↔ _
  refine and_congr_right fun h ↦ ?_; rw [h, SimpleGraph.mem_edgeSet]

/-- Characterization of `petersenMultigraph.Inc e x`. -/
theorem petersenMultigraph_inc_iff {e : Sym2 (Fin 5 × Bool)} {x : Fin 5 × Bool} :
    petersenMultigraph.Inc e x ↔
      ∃ y : Fin 5 × Bool, e = s(x, y) ∧ SimpleGraph.petersenGraph.Adj x y := by
  simp only [Graph.Inc, petersenMultigraph_isLink_iff]

/-- Symmetric auxiliary color function on pairs of vertices of `petersenMultigraph`:
`3 * (x.1 + y.1) : Fin 5`. On the edges of the Petersen graph:
- spoke `(i, false) -- (i, true)` receives color `3 * (i + i) = i`,
- outer edge `(i, false) -- (i + 1, false)` receives color `3 * (i + (i + 1)) = i + 3`, and
- inner edge `(i, true) -- (i + 2, true)` receives color `3 * (i + (i + 2)) = i + 1`. -/
def petersenEdgeColorAux (x y : Fin 5 × Bool) : Fin 5 := 3 * (x.1 + y.1)

/-- `petersenEdgeColorAux` is symmetric. -/
theorem petersenEdgeColorAux_symm (x y : Fin 5 × Bool) :
    petersenEdgeColorAux x y = petersenEdgeColorAux y x := by simp [petersenEdgeColorAux, add_comm]

/-- On a spoke `(i, false) -- (i, true)`, `petersenEdgeColorAux` evaluates to `i`. -/
@[simp]
theorem petersenEdgeColorAux_spoke (i : Fin 5) :
    petersenEdgeColorAux (i, false) (i, true) = i := by fin_cases i <;> decide

/-- On an outer edge `(i, false) -- (i + 1, false)`, `petersenEdgeColorAux` evaluates to `i + 3`. -/
@[simp]
theorem petersenEdgeColorAux_outer (i : Fin 5) :
    petersenEdgeColorAux (i, false) (i + 1, false) = i + 3 := by fin_cases i <;> decide

/-- On an inner edge `(i, true) -- (i + 2, true)`, `petersenEdgeColorAux` evaluates to `i + 1`. -/
@[simp]
theorem petersenEdgeColorAux_inner (i : Fin 5) :
    petersenEdgeColorAux (i, true) (i + 2, true) = i + 1 := by fin_cases i <;> decide

/-- The color function on `Sym2 (Fin 5 × Bool)` induced by `petersenEdgeColorAux`. -/
def petersenEdgeColorSym2 : Sym2 (Fin 5 × Bool) → Fin 5 :=
  Sym2.lift ⟨petersenEdgeColorAux, petersenEdgeColorAux_symm⟩

/-- Evaluating `petersenEdgeColorSym2` on `s(x, y)` gives `petersenEdgeColorAux x y`. -/
@[simp]
theorem petersenEdgeColorSym2_mk (x y : Fin 5 × Bool) :
    petersenEdgeColorSym2 s(x, y) = petersenEdgeColorAux x y := by rfl

/-- Distinct neighbors `y ≠ z` of a vertex `x` in `SimpleGraph.petersenGraph` receive distinct
colors under `petersenEdgeColorAux`. -/
private theorem petersenEdgeColorAux_ne_of_adj :
    ∀ x y z : Fin 5 × Bool, y ≠ z →
      SimpleGraph.petersenGraph.Adj x y → SimpleGraph.petersenGraph.Adj x z →
      petersenEdgeColorAux x y ≠ petersenEdgeColorAux x z := by decide

/-- Distinct edges of `petersenMultigraph` incident to a common vertex receive distinct colors under
`petersenEdgeColorSym2`. -/
private theorem petersenEdgeColorSym2_valid :
    ∀ ⦃e f : E(petersenMultigraph)⦄ ⦃x : Fin 5 × Bool⦄,
      e ≠ f → petersenMultigraph.Inc e.1 x → petersenMultigraph.Inc f.1 x →
        petersenEdgeColorSym2 e.1 ≠ petersenEdgeColorSym2 f.1 := by
  intro e f x hef he hf
  obtain ⟨y, hey, hadjy⟩ := petersenMultigraph_inc_iff.mp he
  obtain ⟨z, hfz, hadjz⟩ := petersenMultigraph_inc_iff.mp hf
  have hyz : y ≠ z := fun h ↦ hef (Subtype.ext (by rw [hey, hfz, h]))
  rw [hey, hfz, petersenEdgeColorSym2_mk, petersenEdgeColorSym2_mk]
  exact petersenEdgeColorAux_ne_of_adj x y z hyz hadjy hadjz

/-- The explicit proper $5$-edge-coloring $\tilde{c}$ of the Petersen multigraph $P$
(`petersenMultigraph.EdgeColoring (Fin 5)`). -/
def petersenStdColoring : petersenMultigraph.EdgeColoring (Fin 5) :=
  Graph.EdgeColoring.mk (fun e ↦ petersenEdgeColorSym2 e.1) petersenEdgeColorSym2_valid

/-- Pointwise evaluation of `petersenStdColoring`. -/
@[simp]
theorem petersenStdColoring_apply (e : E(petersenMultigraph)) :
    petersenStdColoring e = petersenEdgeColorSym2 e.1 := by simp [petersenStdColoring]

/-- If `petersenMultigraph.IsLink e.1 x y`, then
`petersenStdColoring e = petersenEdgeColorAux x y`. -/
theorem petersenStdColoring_eq_of_isLink {e : E(petersenMultigraph)} {x y : Fin 5 × Bool}
    (h : petersenMultigraph.IsLink e.1 x y) :
    petersenStdColoring e = petersenEdgeColorAux x y := by
  rw [petersenStdColoring_apply, h.1, petersenEdgeColorSym2_mk]

/-- The explicit `Finset (Fin 5)` of the $3$ colors incident to a vertex `w : Fin 5 × Bool` of
`petersenMultigraph` under `petersenStdColoring`:
`{i, i + 2, i + 3}` at `(i, false)` and `{i, i + 1, i + 4}` at `(i, true)`. -/
def petersenColorFinset (w : Fin 5 × Bool) : Finset (Fin 5) :=
  match w.2 with
  | false => {w.1, w.1 + 2, w.1 + 3}
  | true => {w.1, w.1 + 1, w.1 + 4}

/-- For every vertex `w : Fin 5 × Bool`, `(petersenColorFinset w).card = 3`. -/
@[simp]
theorem card_petersenColorFinset (w : Fin 5 × Bool) : (petersenColorFinset w).card = 3 := by
  revert w; decide

/-- Membership in `petersenColorFinset w` agrees with the colors of neighbors of `w` in
`SimpleGraph.petersenGraph`. -/
private theorem mem_petersenColorFinset_iff_exists_adj :
    ∀ (w : Fin 5 × Bool) (a : Fin 5),
      a ∈ petersenColorFinset w ↔
        ∃ y : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj w y ∧ petersenEdgeColorAux w y = a := by
  decide

/-- The coercion of `petersenColorFinset w` to `Set (Fin 5)` equals
`incidentColorSet petersenMultigraph petersenStdColoring w`. -/
@[simp]
theorem coe_petersenColorFinset (w : Fin 5 × Bool) :
    (petersenColorFinset w : Set (Fin 5)) =
      incidentColorSet petersenMultigraph petersenStdColoring w := by
  ext a
  rw [Finset.mem_coe, mem_petersenColorFinset_iff_exists_adj, mem_incidentColorSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hadj, hcol⟩
    have hmem : s(w, y) ∈ E(petersenMultigraph) := by simpa using hadj
    exact ⟨⟨s(w, y), hmem⟩, petersenMultigraph_inc_iff.mpr ⟨y, rfl, hadj⟩, by simpa using hcol⟩
  · rintro ⟨e, hinc, hcol⟩
    obtain ⟨y, he, hadj⟩ := petersenMultigraph_inc_iff.mp hinc
    exact ⟨y, hadj, by rw [← hcol, petersenStdColoring_apply, he, petersenEdgeColorSym2_mk]⟩

/-- For every adjacent pair `u, v` in `SimpleGraph.petersenGraph`, the union of
`petersenColorFinset u` and `petersenColorFinset v` has cardinality $5$. -/
private theorem card_union_petersenColorFinset_of_adj :
    ∀ u v : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj u v →
      (petersenColorFinset u ∪ petersenColorFinset v).card = 5 := by decide

/-- Every edge of `petersenMultigraph` is rich under `petersenStdColoring`. -/
theorem isRichEdge_petersenStdColoring (e : E(petersenMultigraph)) :
    IsRichEdge petersenMultigraph petersenStdColoring e := by
  obtain ⟨u, v, h⟩ := petersenMultigraph.exists_isLink_of_mem_edgeSet e.2
  rw [isRichEdge_iff_of_isLink h, ← coe_petersenColorFinset u, ← coe_petersenColorFinset v,
    ← Finset.coe_union, Set.ncard_coe_finset]
  exact card_union_petersenColorFinset_of_adj u v (petersenMultigraph_isLink_iff.mp h).2

/-- The standard $5$-edge-coloring `petersenStdColoring` of `petersenMultigraph` is normal. -/
theorem isNormalEdgeColoring_petersenStdColoring :
    IsNormalEdgeColoring petersenMultigraph petersenStdColoring :=
  fun e ↦ Or.inr (isRichEdge_petersenStdColoring e)

/-- The Petersen multigraph admits a normal $5$-edge-coloring. -/
theorem admitsNormalEdgeColoring_five_petersenMultigraph :
    AdmitsNormalEdgeColoring petersenMultigraph 5 :=
  ⟨petersenStdColoring, isNormalEdgeColoring_petersenStdColoring⟩

/-- Kernel decision helper for `existsUnique_vertex_petersenColorFinset`. -/
private theorem exists_unique_vertex_petersenColorFinset_aux :
    ∀ S : Finset (Fin 5), S.card = 3 →
      ∃ w : Fin 5 × Bool, petersenColorFinset w = S ∧
        ∀ w' : Fin 5 × Bool, petersenColorFinset w' = S → w' = w := by decide

/-- Every $3$-element `Finset (Fin 5)` is `petersenColorFinset w` for a unique vertex
`w : Fin 5 × Bool` of `petersenMultigraph`. -/
theorem existsUnique_vertex_petersenColorFinset (S : Finset (Fin 5)) (hS : S.card = 3) :
    ∃! w : Fin 5 × Bool, petersenColorFinset w = S :=
  exists_unique_vertex_petersenColorFinset_aux S hS

/-- Every $3$-element subset `S : Set (Fin 5)` (`S.ncard = 3`) is the incident color set
`incidentColorSet petersenMultigraph petersenStdColoring w` of a unique vertex
`w : Fin 5 × Bool` of `petersenMultigraph`. -/
theorem existsUnique_vertex_incidentColorSet_petersenStdColoring {S : Set (Fin 5)}
    (hS : S.ncard = 3) :
    ∃! w : Fin 5 × Bool,
      incidentColorSet petersenMultigraph petersenStdColoring w = S := by
  classical
  have hcard : S.toFinset.card = 3 := by rw [← Set.ncard_eq_toFinset_card' S]; exact hS
  have heq : ∀ w : Fin 5 × Bool,
      (incidentColorSet petersenMultigraph petersenStdColoring w = S) ↔
        petersenColorFinset w = S.toFinset := fun w ↦ by
    rw [← coe_petersenColorFinset w, ← Finset.coe_inj, Set.coe_toFinset]
  simpa only [heq] using existsUnique_vertex_petersenColorFinset S.toFinset hcard

/-- The unique vertex `w : Fin 5 × Bool` of `petersenMultigraph` whose incident color set under
`petersenStdColoring` equals a $3$-element subset `S : Set (Fin 5)` (defaulting to `(0, false)`
when `S.ncard ≠ 3`). -/
noncomputable def petersenVertexOfColorSet (S : Set (Fin 5)) : Fin 5 × Bool := by
  classical
  exact if hS : S.ncard = 3 then
    (existsUnique_vertex_incidentColorSet_petersenStdColoring hS).choose
  else (0, false)

/-- When `S.ncard = 3`, the incident color set of `petersenVertexOfColorSet S` under
`petersenStdColoring` is `S`. -/
@[simp]
theorem incidentColorSet_petersenVertexOfColorSet {S : Set (Fin 5)} (hS : S.ncard = 3) :
    incidentColorSet petersenMultigraph petersenStdColoring (petersenVertexOfColorSet S) = S := by
  dsimp [petersenVertexOfColorSet]; rw [dite_eq_left hS]
  exact (existsUnique_vertex_incidentColorSet_petersenStdColoring hS).choose_spec.1

/-- Uniqueness characterization of `petersenVertexOfColorSet S` for `S.ncard = 3`. -/
theorem petersenVertexOfColorSet_eq_iff {S : Set (Fin 5)} (hS : S.ncard = 3) (w : Fin 5 × Bool) :
    petersenVertexOfColorSet S = w ↔
      incidentColorSet petersenMultigraph petersenStdColoring w = S := by
  refine ⟨fun h ↦ h ▸ incidentColorSet_petersenVertexOfColorSet hS, fun hw ↦ ?_⟩
  exact (existsUnique_vertex_incidentColorSet_petersenStdColoring hS).unique
    (incidentColorSet_petersenVertexOfColorSet hS) hw

/-- Finite kernel lemma on `petersenMultigraph` finding the neighbor `u` of `w₁` along the edge of
color `a` shared with `w₂`. -/
private theorem exists_neighbor_petersenStdColoring_of_vertices :
    ∀ (w₁ w₂ : Fin 5 × Bool) (a : Fin 5),
      a ∈ petersenColorFinset w₁ → a ∈ petersenColorFinset w₂ →
      ((petersenColorFinset w₁ ∪ petersenColorFinset w₂).card = 3 ∨
        (petersenColorFinset w₁ ∪ petersenColorFinset w₂).card = 5) →
      ∃ u : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj w₁ u ∧
        petersenEdgeColorAux w₁ u = a ∧ (w₂ = w₁ ∨ w₂ = u) := by decide

/-- For any two vertices `w₁ w₂ : Fin 5 × Bool` and color `a : Fin 5` such that
`a ∈ petersenColorFinset w₁`, `a ∈ petersenColorFinset w₂`, and
`(petersenColorFinset w₁ ∪ petersenColorFinset w₂).card ∈ {3, 5}`, there is a unique edge
`e : E(petersenMultigraph)` of color `a` incident to both `w₁` and `w₂`. -/
theorem existsUnique_edge_petersenStdColoring_of_vertices
    (w₁ w₂ : Fin 5 × Bool) (a : Fin 5)
    (ha₁ : a ∈ petersenColorFinset w₁) (ha₂ : a ∈ petersenColorFinset w₂)
    (hcard : (petersenColorFinset w₁ ∪ petersenColorFinset w₂).card = 3 ∨
      (petersenColorFinset w₁ ∪ petersenColorFinset w₂).card = 5) :
    ∃! e : E(petersenMultigraph),
      petersenStdColoring e = a ∧
        e ∈ incidentEdgeSet petersenMultigraph w₁ ∩
          incidentEdgeSet petersenMultigraph w₂ := by
  obtain ⟨u, hadj, hcol, hw₂⟩ :=
    exists_neighbor_petersenStdColoring_of_vertices w₁ w₂ a ha₁ ha₂ hcard
  have hmem : s(w₁, u) ∈ E(petersenMultigraph) := by simpa using hadj
  let e : E(petersenMultigraph) := ⟨s(w₁, u), hmem⟩
  have he_col : petersenStdColoring e = a := by simpa [e] using hcol
  have he₁ : e ∈ incidentEdgeSet petersenMultigraph w₁ :=
    petersenMultigraph_inc_iff.mpr ⟨u, rfl, hadj⟩
  have he₂ : e ∈ incidentEdgeSet petersenMultigraph w₂ := by
    rcases hw₂ with rfl | rfl
    · exact he₁
    · exact petersenMultigraph_inc_iff.mpr ⟨w₁, Sym2.eq_swap, hadj.symm⟩
  refine ⟨e, ⟨he_col, he₁, he₂⟩, fun e' ⟨hcol', he₁', _⟩ ↦ ?_⟩
  exact petersenStdColoring.injOn_incidenceSet w₁ he₁' he₁ (hcol'.trans he_col.symm)

/-- For any two $3$-element subsets `A B : Set (Fin 5)` and color `a ∈ A ∩ B` with
`(A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5`, there is a unique edge `e : E(petersenMultigraph)` with
`petersenStdColoring e = a` such that `e` is incident to both `petersenVertexOfColorSet A` and
`petersenVertexOfColorSet B`. -/
theorem existsUnique_edge_petersenStdColoring_of_colorSets {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    ∃! e : E(petersenMultigraph),
      petersenStdColoring e = a ∧
        e ∈ incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet A) ∩
          incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet B) := by
  let wA := petersenVertexOfColorSet A
  let wB := petersenVertexOfColorSet B
  have hwA : (petersenColorFinset wA : Set (Fin 5)) = A := by
    rw [coe_petersenColorFinset, incidentColorSet_petersenVertexOfColorSet hA]
  have hwB : (petersenColorFinset wB : Set (Fin 5)) = B := by
    rw [coe_petersenColorFinset, incidentColorSet_petersenVertexOfColorSet hB]
  have ha_wA : a ∈ petersenColorFinset wA := by rw [← Finset.mem_coe, hwA]; exact haA
  have ha_wB : a ∈ petersenColorFinset wB := by rw [← Finset.mem_coe, hwB]; exact haB
  have hcard_union : (petersenColorFinset wA ∪ petersenColorFinset wB).card = (A ∪ B).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_union, hwA, hwB]
  rw [← hcard_union] at hAB
  exact existsUnique_edge_petersenStdColoring_of_vertices wA wB a ha_wA ha_wB hAB

/-- For every vertex `w : Fin 5 × Bool` and color `a ∈ petersenColorFinset w`, there is a unique
edge `e ∈ incidentEdgeSet petersenMultigraph w` with `petersenStdColoring e = a`. -/
theorem existsUnique_edge_incidentEdgeSet_petersenStdColoring
    (w : Fin 5 × Bool) (a : Fin 5) (ha : a ∈ petersenColorFinset w) :
    ∃! e : E(petersenMultigraph),
      petersenStdColoring e = a ∧ e ∈ incidentEdgeSet petersenMultigraph w := by
  obtain ⟨u, hadj, hcol⟩ := (mem_petersenColorFinset_iff_exists_adj w a).mp ha
  have hmem : s(w, u) ∈ E(petersenMultigraph) := by simpa using hadj
  let e : E(petersenMultigraph) := ⟨s(w, u), hmem⟩
  have he_col : petersenStdColoring e = a := by simpa [e] using hcol
  have he : e ∈ incidentEdgeSet petersenMultigraph w :=
    petersenMultigraph_inc_iff.mpr ⟨u, rfl, hadj⟩
  refine ⟨e, ⟨he_col, he⟩, fun e' ⟨hcol', he'⟩ ↦ ?_⟩
  exact petersenStdColoring.injOn_incidenceSet w he' he (hcol'.trans he_col.symm)

/-- The top spoke `s((0, false), (0, true))` is an edge of `petersenMultigraph`. -/
private theorem petersen_spoke_zero_mem : s((0, false), (0, true)) ∈ E(petersenMultigraph) := by
  change SimpleGraph.petersenGraph.Adj (0, false) (0, true); decide

/-- The edge-lookup map on `petersenMultigraph` assigning to two $3$-element color sets
`A B : Set (Fin 5)` and a common color `a : Fin 5` the unique edge `e : E(petersenMultigraph)` with
`petersenStdColoring e = a` incident to both `petersenVertexOfColorSet A` and
`petersenVertexOfColorSet B`. -/
noncomputable def petersenEdgeOfColorSets (A B : Set (Fin 5)) (a : Fin 5) :
    E(petersenMultigraph) := by
  classical
  exact if h : A.ncard = 3 ∧ B.ncard = 3 ∧ a ∈ A ∧ a ∈ B ∧
      ((A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) then
    (existsUnique_edge_petersenStdColoring_of_colorSets h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).choose
  else
    ⟨s((0, false), (0, true)), petersen_spoke_zero_mem⟩

/-- Under the hypotheses of `existsUnique_edge_petersenStdColoring_of_colorSets`,
`petersenEdgeOfColorSets A B a` has color `a` and is incident to both `petersenVertexOfColorSet A`
and `petersenVertexOfColorSet B`. -/
theorem petersenEdgeOfColorSets_spec {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    petersenStdColoring (petersenEdgeOfColorSets A B a) = a ∧
      petersenEdgeOfColorSets A B a ∈
        incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet A) ∩
          incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet B) := by
  have h : A.ncard = 3 ∧ B.ncard = 3 ∧ a ∈ A ∧ a ∈ B ∧
      ((A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) := ⟨hA, hB, haA, haB, hAB⟩
  dsimp [petersenEdgeOfColorSets]; rw [dite_eq_left h]
  exact (existsUnique_edge_petersenStdColoring_of_colorSets hA hB haA haB hAB).choose_spec.1

/-- Color of `petersenEdgeOfColorSets A B a` under `petersenStdColoring`. -/
theorem petersenStdColoring_petersenEdgeOfColorSets {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    petersenStdColoring (petersenEdgeOfColorSets A B a) = a :=
  (petersenEdgeOfColorSets_spec hA hB haA haB hAB).1

/-- Left incidence of `petersenEdgeOfColorSets A B a`. -/
theorem petersenEdgeOfColorSets_mem_incidentEdgeSet_left {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    petersenEdgeOfColorSets A B a ∈
      incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet A) :=
  (petersenEdgeOfColorSets_spec hA hB haA haB hAB).2.1

/-- Right incidence of `petersenEdgeOfColorSets A B a`. -/
theorem petersenEdgeOfColorSets_mem_incidentEdgeSet_right {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    petersenEdgeOfColorSets A B a ∈
      incidentEdgeSet petersenMultigraph (petersenVertexOfColorSet B) :=
  (petersenEdgeOfColorSets_spec hA hB haA haB hAB).2.2

/-- `petersenEdgeOfColorSets A B a` is symmetric in `A` and `B`. -/
theorem petersenEdgeOfColorSets_comm {A B : Set (Fin 5)} {a : Fin 5}
    (hA : A.ncard = 3) (hB : B.ncard = 3) (haA : a ∈ A) (haB : a ∈ B)
    (hAB : (A ∪ B).ncard = 3 ∨ (A ∪ B).ncard = 5) :
    petersenEdgeOfColorSets A B a = petersenEdgeOfColorSets B A a := by
  have hBA : (B ∪ A).ncard = 3 ∨ (B ∪ A).ncard = 5 := by rwa [Set.union_comm]
  have hspec₁ := petersenEdgeOfColorSets_spec hA hB haA haB hAB
  have hspec₂ := petersenEdgeOfColorSets_spec hB hA haB haA hBA
  rw [Set.inter_comm] at hspec₂
  exact (existsUnique_edge_petersenStdColoring_of_colorSets hA hB haA haB hAB).unique hspec₁ hspec₂

/-- Given a proper $5$-edge-coloring `c` of a multigraph `G`, the canonical edge map
$\phi_c : E(G) \to E(P)$ sending each edge `e : E(G)` to the unique edge of `petersenMultigraph`
of color `c e` joining the vertices of `petersenMultigraph` associated with the endpoint incident
color sets of `e`. -/
noncomputable def petersenPullbackMap (G : Graph α β) (c : G.EdgeColoring (Fin 5))
    (e : E(G)) : E(petersenMultigraph) := by
  classical
  let u := (G.exists_isLink_of_mem_edgeSet e.2).choose
  let v := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose
  exact petersenEdgeOfColorSets (incidentColorSet G c u) (incidentColorSet G c v) (c e)

/-- For any poor or rich edge `e : E(G)` of a cubic multigraph `G` with `G.IsLink e.1 u v`,
`petersenPullbackMap G c e` agrees with
`petersenEdgeOfColorSets (incidentColorSet G c u) (incidentColorSet G c v) (c e)` and has
color `c e` and endpoints `petersenVertexOfColorSet (incidentColorSet G c u)` and
`petersenVertexOfColorSet (incidentColorSet G c v)`. -/
theorem petersenPullbackMap_spec_of_isLink {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    (c : G.EdgeColoring (Fin 5)) {e : E(G)} {u v : α} (h : G.IsLink e.1 u v)
    (hnorm : IsPoorEdge G c e ∨ IsRichEdge G c e) :
    petersenPullbackMap G c e =
        petersenEdgeOfColorSets (incidentColorSet G c u) (incidentColorSet G c v) (c e) ∧
      petersenStdColoring (petersenPullbackMap G c e) = c e ∧
      petersenPullbackMap G c e ∈
        incidentEdgeSet petersenMultigraph
            (petersenVertexOfColorSet (incidentColorSet G c u)) ∩
          incidentEdgeSet petersenMultigraph
            (petersenVertexOfColorSet (incidentColorSet G c v)) := by
  let u₀ := (G.exists_isLink_of_mem_edgeSet e.2).choose
  let v₀ := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose
  have h₀ : G.IsLink e.1 u₀ v₀ := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  have hA : (incidentColorSet G c u).ncard = 3 := ncard_incidentColorSet_of_cubic c hG h.left_mem
  have hB : (incidentColorSet G c v).ncard = 3 := ncard_incidentColorSet_of_cubic c hG h.right_mem
  have haA : c e ∈ incidentColorSet G c u := mem_incidentColorSet_of_inc c h.inc_left
  have haB : c e ∈ incidentColorSet G c v := mem_incidentColorSet_of_inc c h.inc_right
  have hAB : (incidentColorSet G c u ∪ incidentColorSet G c v).ncard = 3 ∨
      (incidentColorSet G c u ∪ incidentColorSet G c v).ncard = 5 := by
    rwa [isPoorEdge_iff_of_isLink h, isRichEdge_iff_of_isLink h] at hnorm
  have heq : petersenPullbackMap G c e =
      petersenEdgeOfColorSets (incidentColorSet G c u) (incidentColorSet G c v) (c e) := by
    change petersenEdgeOfColorSets (incidentColorSet G c u₀) (incidentColorSet G c v₀) (c e) = _
    rcases h₀.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (petersenEdgeOfColorSets_comm hA hB haA haB hAB).symm
  rw [heq]
  exact ⟨rfl, petersenEdgeOfColorSets_spec hA hB haA haB hAB⟩

/-- For any normal edge `e : E(G)` incident to a vertex `v` in a cubic multigraph `G`,
`petersenPullbackMap G c e` has color `c e` and is incident to
`petersenVertexOfColorSet (incidentColorSet G c v)`. -/
theorem petersenPullbackMap_inc_of_inc {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    (c : G.EdgeColoring (Fin 5)) {e : E(G)} {v : α} (hv : G.Inc e.1 v)
    (hnorm : IsPoorEdge G c e ∨ IsRichEdge G c e) :
    petersenStdColoring (petersenPullbackMap G c e) = c e ∧
      petersenPullbackMap G c e ∈
        incidentEdgeSet petersenMultigraph
          (petersenVertexOfColorSet (incidentColorSet G c v)) := by
  obtain ⟨u, hlink⟩ := hv
  obtain ⟨_, hcol, hmem⟩ := petersenPullbackMap_spec_of_isLink hG c hlink hnorm
  exact ⟨hcol, hmem.1⟩

/-- If `c` is a normal $5$-edge-coloring of a cubic multigraph `G`, then `petersenPullbackMap G c`
is a `petersenMultigraph`-coloring of `G`. -/
theorem isGraphColoring_petersenPullbackMap {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    {c : G.EdgeColoring (Fin 5)} (hc : IsNormalEdgeColoring G c) :
    IsGraphColoring G petersenMultigraph (petersenPullbackMap G c) := by
  intro v hv
  let w := petersenVertexOfColorSet (incidentColorSet G c v)
  have hcard : (incidentColorSet G c v).ncard = 3 := ncard_incidentColorSet_of_cubic c hG hv
  have hw_col : incidentColorSet petersenMultigraph petersenStdColoring w =
      incidentColorSet G c v := incidentColorSet_petersenVertexOfColorSet hcard
  refine ⟨w, Set.mem_univ w, ?_⟩
  ext e'
  simp only [Set.mem_image]
  refine ⟨fun ⟨e, he, h⟩ ↦ h ▸ (petersenPullbackMap_inc_of_inc hG c he (hc e)).2, fun he' ↦ ?_⟩
  have hcol_mem : petersenStdColoring e' ∈ incidentColorSet G c v := by
    rw [← hw_col]; exact mem_incidentColorSet_of_inc petersenStdColoring he'
  obtain ⟨e, he_inc, he_col⟩ := mem_incidentColorSet.mp hcol_mem
  obtain ⟨hpull_col, hpull_inc⟩ := petersenPullbackMap_inc_of_inc hG c he_inc (hc e)
  exact ⟨e, he_inc, petersenStdColoring.injOn_incidenceSet w hpull_inc he' (hpull_col.trans he_col)⟩

/-- If a finite set `S` satisfies `(φ '' S).ncard = S.ncard`, then `φ` is injective on `S`. -/
private theorem injOn_of_ncard_image_eq {α₁ α₂ : Type*} {S : Set α₁} {φ : α₁ → α₂}
    (hfin : S.Finite) (hcard : (φ '' S).ncard = S.ncard) : Set.InjOn φ S := by
  intro x hx y hy hxy
  by_contra hne
  have hsub : φ '' S ⊆ φ '' (S \ {x}) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx; exact ⟨y, ⟨hy, Ne.symm hne⟩, hxy.symm⟩
    · exact ⟨z, ⟨hz, hzx⟩, rfl⟩
  have hle₁ : (φ '' S).ncard ≤ (φ '' (S \ {x})).ncard :=
    Set.ncard_le_ncard hsub ((hfin.sdiff).image φ)
  have hle₂ : (φ '' (S \ {x})).ncard ≤ (S \ {x}).ncard := Set.ncard_image_le hfin.sdiff
  have hdiff := Set.ncard_sdiff_singleton_add_one hx hfin
  omega

/-- **Jaeger's Normal Coloring Equivalence**: a cubic multigraph `G` admits a
`petersenMultigraph`-coloring ($P \prec G$) if and only if `G` admits a normal $5$-edge-coloring. -/
theorem colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five
    {G : Graph α β} (hG : G.IsRegularOfDegree 3) :
    ColorableBy petersenMultigraph G ↔ AdmitsNormalEdgeColoring G 5 := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨petersenPullbackMap G c, isGraphColoring_petersenPullbackMap hG hc⟩⟩
  rintro ⟨φ, hφ⟩
  have hvalid : ∀ ⦃e f : E(G)⦄ ⦃v : α⦄, e ≠ f → G.Inc e.1 v → G.Inc f.1 v →
      petersenStdColoring (φ e) ≠ petersenStdColoring (φ f) := by
    intro e f v hef he hf
    have hv : v ∈ V(G) := he.vertex_mem
    obtain ⟨w, hw, hvw⟩ := hφ v hv
    have hinj : Set.InjOn φ (incidentEdgeSet G v) := by
      refine injOn_of_ncard_image_eq (finite_incidentEdgeSet_of_isRegularOfDegree hG hv) ?_
      rw [hvw, ncard_incidentEdgeSet_of_isRegularOfDegree isRegularOfDegree_petersenMultigraph hw,
        ncard_incidentEdgeSet_of_isRegularOfDegree hG hv]
    have hφe : φ e ∈ incidentEdgeSet petersenMultigraph w := hvw ▸ Set.mem_image_of_mem φ he
    have hφf : φ f ∈ incidentEdgeSet petersenMultigraph w := hvw ▸ Set.mem_image_of_mem φ hf
    exact petersenStdColoring.ne_of_inc (hinj.ne he hf hef) hφe hφf
  let c : G.EdgeColoring (Fin 5) :=
    Graph.EdgeColoring.mk (fun e ↦ petersenStdColoring (φ e)) hvalid
  have hc_apply : ∀ e : E(G), c e = petersenStdColoring (φ e) :=
    congrFun (Graph.EdgeColoring.coe_mk _ _)
  have hcol_set : ∀ v ∈ V(G), ∃ w ∈ V(petersenMultigraph),
      incidentColorSet G c v = incidentColorSet petersenMultigraph petersenStdColoring w ∧
        φ '' incidentEdgeSet G v = incidentEdgeSet petersenMultigraph w := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ := hφ v hv
    refine ⟨w, hw, ?_, hvw⟩
    ext a
    simp only [mem_incidentColorSet, hc_apply]
    refine ⟨fun ⟨e, he, h⟩ ↦ ⟨φ e, mem_incidentEdgeSet.mp (hvw ▸ Set.mem_image_of_mem φ he), h⟩,
      fun ⟨e', he', h⟩ ↦ ?_⟩
    have he'_img : e' ∈ φ '' incidentEdgeSet G v := by rw [hvw]; exact he'
    rcases he'_img with ⟨e, he, rfl⟩
    exact ⟨e, he, h⟩
  refine ⟨c, fun e ↦ ?_⟩
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
  obtain ⟨wu, _, hcu, hφu⟩ := hcol_set u hlink.left_mem
  obtain ⟨wv, _, hcv, hφv⟩ := hcol_set v hlink.right_mem
  have hinc_u : petersenMultigraph.Inc (φ e).1 wu :=
    mem_incidentEdgeSet.mp (hφu ▸ Set.mem_image_of_mem φ hlink.inc_left)
  have hinc_v : petersenMultigraph.Inc (φ e).1 wv :=
    mem_incidentEdgeSet.mp (hφv ▸ Set.mem_image_of_mem φ hlink.inc_right)
  by_cases hw : wu = wv
  · exact Or.inl ((isPoorEdge_iff_incidentColorSet_eq hG c hlink).mpr (by rw [hcu, hcv, hw]))
  · right
    have hlink_P : petersenMultigraph.IsLink (φ e).1 wu wv :=
      isLink_of_inc_of_inc_of_ne hinc_u hinc_v hw
    rw [isRichEdge_iff_of_isLink hlink, hcu, hcv, ← edgeColorUnion_eq_of_isLink _ hlink_P]
    exact isRichEdge_petersenStdColoring (φ e)

/-- **Jaeger's Normal Coloring Equivalence** in terms of the normal chromatic index: for any
cubic multigraph `G`, $P \prec G$ if and only if $\chi'_N(G) \le 5$. -/
theorem colorableBy_petersenMultigraph_iff_normalChromaticIndex_le_five
    {G : Graph α β} (hG : G.IsRegularOfDegree 3) :
    ColorableBy petersenMultigraph G ↔ normalChromaticIndex G ≤ 5 := by
  rw [colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five hG]
  exact (normalChromaticIndex_le_iff 5).symm

/-! ### Part 5: Bridgeless multigraphs and Jaeger's Petersen Coloring Conjecture -/

/-- A multigraph `G` is **bridgeless** if it has no bridge edges. -/
def IsBridgeless (G : Graph α β) : Prop := ∀ e : β, ¬ G.IsBridge e

/-- Definitional expansion of `IsBridgeless`. -/
theorem isBridgeless_def (G : Graph α β) : IsBridgeless G = (∀ e : β, ¬ G.IsBridge e) := by rfl

/-- Characterization of `IsBridgeless G`. -/
@[simp, grind =]
theorem isBridgeless_iff {G : Graph α β} : IsBridgeless G ↔ ∀ e : β, ¬ G.IsBridge e := Iff.rfl

/-- A multigraph `G` is bridgeless if and only if `G.bridgeSet = ∅`. -/
theorem isBridgeless_iff_bridgeSet_eq_empty {G : Graph α β} :
    IsBridgeless G ↔ G.bridgeSet = ∅ := by
  simp [isBridgeless_iff, Set.eq_empty_iff_forall_notMem]

/-- **Jaeger's Petersen Coloring Conjecture** (1988): every finite loopless bridgeless cubic
multigraph `G` satisfies $P \prec G$ (`ColorableBy petersenMultigraph G`). -/
def PetersenColoringConjecture : Prop :=
  ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
    G.IsRegularOfDegree 3 → IsBridgeless G → ColorableBy petersenMultigraph G

/-- Definitional expansion of `PetersenColoringConjecture`. -/
theorem petersenColoringConjecture_def :
    PetersenColoringConjecture =
      (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → IsBridgeless G → ColorableBy petersenMultigraph G) := by rfl

/-- **Normal Chromatic Index Formulation of the Petersen Coloring Conjecture**: every finite
loopless bridgeless cubic multigraph `G` has normal chromatic index $\chi'_N(G) \le 5$. -/
def NormalChromaticIndexFiveConjecture : Prop :=
  ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
    G.IsRegularOfDegree 3 → IsBridgeless G → normalChromaticIndex G ≤ 5

/-- Definitional expansion of `NormalChromaticIndexFiveConjecture`. -/
theorem normalChromaticIndexFiveConjecture_def :
    NormalChromaticIndexFiveConjecture =
      (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → IsBridgeless G → normalChromaticIndex G ≤ 5) := by rfl

/-- Jaeger's Petersen Coloring Conjecture ($P \prec G$) is equivalent to the conjecture that every
finite loopless bridgeless cubic multigraph satisfies $\chi'_N(G) \le 5$. -/
theorem petersenColoringConjecture_iff_normalChromaticIndexFiveConjecture :
    PetersenColoringConjecture ↔ NormalChromaticIndexFiveConjecture := by
  unfold PetersenColoringConjecture NormalChromaticIndexFiveConjecture
  refine forall_congr' fun α ↦ forall_congr' fun β ↦ forall_congr' fun G ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun hG ↦
      imp_congr_right fun _ ↦ colorableBy_petersenMultigraph_iff_normalChromaticIndex_le_five hG

end Papers.arxiv_2104_09241
