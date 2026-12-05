module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Combinatorics.Graph.Connectivity.Component
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Cosmological Polytopes: Vertices, Facets, Dual Cones, and Scattering Facets

This module establishes the polyhedral geometry of cosmological polytopes associated to finite
loopless multigraphs `G : Graph V E`, following Section 2 of Benincasa and Torres Bobadilla
(`arXiv:2112.09028v2`, `CP_CR.tex`).

## Main declarations

- `siteVec`, `edgeVec`, `edgeMidVertex`, `edgeEndVertex`: canonical basis and triangle vertices
  in `V ⊕ E → ℝ`.
- `polytopeVertices`, `cosmologicalPolytope`: vertex set and convex hull $\mathcal{P}_{\mathcal{G}}$
  in the unit-sum hyperplane.
- `facetVec`, `facetCovector`, `subgraphEnergy`: subgraph dual covectors
  $\mathcal{W}^{(\mathfrak{g})}$ and total subgraph energy linear forms $E_{\mathfrak{g}}$.
- `subgraphEnergy_edgeMidVertex`, `subgraphEnergy_edgeEndVertex`: exact graphical marking rules.
- `dualCone`, `mem_dualCone_iff`, `dualCone_eq_cone_facetVec`: dual polyhedral cone via
  `TauCeti.polyhedron` and its constructive level-set generation by connected subgraph facets.
- `cosmologicalPolytope_eq_hPolytope`, `finrank_span_polytopeVertices`,
  `finrank_span_facetVertices`, `facetVec_injective`: H-representation and facet correspondence.
- `scatteringVertices`, `scatteringFacet`, `scatteringFacet_eq_convexHull`: the scattering facet
  $\mathcal{S}_{\mathcal{G}} = \mathcal{P}_{\mathcal{G}} \cap \mathcal{W}^{(\mathcal{G})}$.
- Concrete reduced graphs (`lineGraph2`, `lineGraph3`, `bananaGraph`, `triangleGraph`, `boxGraph`,
  `twoLoopBridgeGraph`).

## Source correspondence

- `CP_CR.tex:397-440` (two-site triangle vertices and cosmological polytope convex hull)
- `CP_CR.tex:610-675`, `eq:Facets`, `eq:Eg` (facet covectors, markings, and dual polytope)
- `CP_CR.tex:315, 972, 1960` (scattering facet $\mathcal{S}_{\mathcal{G}}$)

## Formalization notes

None in this foundational module; statement discrepancies are documented in `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2112_09028

open Graph

section BasisAndVertices

variable {V E : Type*}

/-- Canonical basis vector $\mathbf{x}_s$ in `V ⊕ E → ℝ` for a graph site `s : V`. -/
noncomputable def siteVec (s : V) : V ⊕ E → ℝ :=
  Set.indicator {Sum.inl s} 1

/-- Canonical basis vector $\mathbf{y}_e$ in `V ⊕ E → ℝ` for a graph edge `e : E`. -/
noncomputable def edgeVec (e : E) : V ⊕ E → ℝ :=
  Set.indicator {Sum.inr e} 1

@[simp]
theorem siteVec_apply_inl (s t : V) [Decidable (t = s)] :
    (siteVec (E := E) s) (Sum.inl t) = if t = s then 1 else 0 := by
  unfold siteVec
  split_ifs with h <;> simp [Set.indicator, h]

@[simp]
theorem siteVec_apply_inr (s : V) (e : E) :
    (siteVec (E := E) s) (Sum.inr e) = 0 := by
  simp [siteVec]

@[simp]
theorem edgeVec_apply_inl (e : E) (s : V) :
    (edgeVec (V := V) e) (Sum.inl s) = 0 := by
  simp [edgeVec]

@[simp]
theorem edgeVec_apply_inr (e f : E) [Decidable (f = e)] :
    (edgeVec (V := V) e) (Sum.inr f) = if f = e then 1 else 0 := by
  unfold edgeVec
  split_ifs with h <;> simp [Set.indicator, h]

/-- The middle-marked vertex $\mathbf{x}_u - \mathbf{y}_e + \mathbf{x}_v$ of the triangle
associated to an edge `e` linking `u` and `v`. -/
noncomputable def edgeMidVertex (e : E) (u v : V) : V ⊕ E → ℝ :=
  siteVec u - edgeVec e + siteVec v

/-- The endpoint-marked vertex $\mathbf{x}_u + \mathbf{y}_e - \mathbf{x}_v$ (near `u`, opposite `v`)
of the triangle associated to an edge `e` linking `u` and `v`. -/
noncomputable def edgeEndVertex (e : E) (u v : V) : V ⊕ E → ℝ :=
  siteVec u + edgeVec e - siteVec v

theorem edgeMidVertex_def (e : E) (u v : V) :
    edgeMidVertex e u v = siteVec u - edgeVec e + siteVec v := by
  unfold edgeMidVertex
  rfl

theorem edgeEndVertex_def (e : E) (u v : V) :
    edgeEndVertex e u v = siteVec u + edgeVec e - siteVec v := by
  unfold edgeEndVertex
  rfl

@[simp]
theorem edgeMidVertex_inl (e : E) (u v s : V) [Decidable (s = u)] [Decidable (s = v)] :
    edgeMidVertex e u v (Sum.inl s) = (if s = u then 1 else 0) + (if s = v then 1 else 0) := by
  simp [edgeMidVertex]

@[simp]
theorem edgeMidVertex_inr (e f : E) (u v : V) [Decidable (f = e)] :
    edgeMidVertex e u v (Sum.inr f) = -(if f = e then (1 : ℝ) else 0) := by
  simp [edgeMidVertex]

@[simp]
theorem edgeEndVertex_inl (e : E) (u v s : V) [Decidable (s = u)] [Decidable (s = v)] :
    edgeEndVertex e u v (Sum.inl s) = (if s = u then 1 else 0) - (if s = v then 1 else 0) := by
  simp [edgeEndVertex]

@[simp]
theorem edgeEndVertex_inr (e f : E) (u v : V) [Decidable (f = e)] :
    edgeEndVertex e u v (Sum.inr f) = if f = e then 1 else 0 := by
  simp [edgeEndVertex]

theorem edgeMidVertex_comm (e : E) (u v : V) :
    edgeMidVertex e u v = edgeMidVertex e v u := by
  ext i
  simp [edgeMidVertex]
  ring

theorem midpoint_edgeMid_edgeEnd (e : E) (u v : V) :
    ((1 / 2 : ℝ) • edgeMidVertex e u v + (1 / 2 : ℝ) • edgeEndVertex e u v) = siteVec u := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeMidVertex, edgeEndVertex,
    Pi.sub_apply]
  ring

theorem midpoint_edgeEnd_edgeEnd (e : E) (u v : V) :
    ((1 / 2 : ℝ) • edgeEndVertex e u v + (1 / 2 : ℝ) • edgeEndVertex e v u) = edgeVec e := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeEndVertex, Pi.sub_apply]
  ring

/-- The standard pairing linear functional `Y ↦ ∑ i, W i * Y i` on `V ⊕ E → ℝ`. -/
def dotLinear [Fintype V] [Fintype E] (W : V ⊕ E → ℝ) : Module.Dual ℝ (V ⊕ E → ℝ) where
  toFun Y := ∑ i, W i * Y i
  map_add' Y₁ Y₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

theorem dotLinear_apply [Fintype V] [Fintype E] (W Y : V ⊕ E → ℝ) :
    dotLinear W Y = ∑ i, W i * Y i := by
  unfold dotLinear
  rfl

theorem dotLinear_comm [Fintype V] [Fintype E] (W Y : V ⊕ E → ℝ) :
    dotLinear W Y = dotLinear Y W := by
  simp only [dotLinear_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp]
theorem dotLinear_siteVec [Fintype V] [Fintype E] (W : V ⊕ E → ℝ) (s : V) :
    dotLinear W (siteVec s) = W (Sum.inl s) := by
  classical
  simp [dotLinear_apply, Fintype.sum_sum_type]

@[simp]
theorem dotLinear_edgeVec [Fintype V] [Fintype E] (W : V ⊕ E → ℝ) (e : E) :
    dotLinear W (edgeVec e) = W (Sum.inr e) := by
  classical
  simp [dotLinear_apply, Fintype.sum_sum_type]

@[simp]
theorem dotLinear_edgeMidVertex [Fintype V] [Fintype E] (W : V ⊕ E → ℝ) (e : E) (u v : V) :
    dotLinear W (edgeMidVertex e u v) = W (Sum.inl u) - W (Sum.inr e) + W (Sum.inl v) := by
  simp only [edgeMidVertex, map_add, map_sub, dotLinear_siteVec, dotLinear_edgeVec]

@[simp]
theorem dotLinear_edgeEndVertex [Fintype V] [Fintype E] (W : V ⊕ E → ℝ) (e : E) (u v : V) :
    dotLinear W (edgeEndVertex e u v) = W (Sum.inl u) + W (Sum.inr e) - W (Sum.inl v) := by
  simp only [edgeEndVertex, map_add, map_sub, dotLinear_siteVec, dotLinear_edgeVec]

theorem sum_edgeMidVertex [Fintype V] [Fintype E] (e : E) (u v : V) :
    ∑ i, edgeMidVertex e u v i = 1 := by
  have h := dotLinear_edgeMidVertex (fun _ : V ⊕ E ↦ (1 : ℝ)) e u v
  simpa [dotLinear_apply] using h

theorem sum_edgeEndVertex [Fintype V] [Fintype E] (e : E) (u v : V) :
    ∑ i, edgeEndVertex e u v i = 1 := by
  have h := dotLinear_edgeEndVertex (fun _ : V ⊕ E ↦ (1 : ℝ)) e u v
  simpa [dotLinear_apply] using h

/-- The affine unit-sum hyperplane `{z : V ⊕ E → ℝ | ∑ i, z i = 1}`. -/
def unitSumHyperplane [Fintype V] [Fintype E] : Set (V ⊕ E → ℝ) :=
  {z | ∑ i, z i = 1}

@[simp]
theorem mem_unitSumHyperplane_iff [Fintype V] [Fintype E] {z : V ⊕ E → ℝ} :
    z ∈ unitSumHyperplane ↔ ∑ i, z i = 1 :=
  Iff.rfl

theorem convex_unitSumHyperplane [Fintype V] [Fintype E] :
    Convex ℝ (unitSumHyperplane (V := V) (E := E)) := by
  intro x hx y hy a b _ _ hab
  simp only [unitSumHyperplane, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
  rw [hx, hy, mul_one, mul_one, hab]

end BasisAndVertices

section PolytopeAndFacets

variable {V E : Type*}

/-- The set of vertices of the cosmological polytope $\mathcal{P}_G$ associated to `G`. -/
def polytopeVertices (G : Graph V E) : Set (V ⊕ E → ℝ) :=
  {z | ∃ e u v, G.IsLink e u v ∧ (z = edgeMidVertex e u v ∨ z = edgeEndVertex e u v)}

theorem mem_polytopeVertices_iff {G : Graph V E} {z : V ⊕ E → ℝ} :
    z ∈ polytopeVertices G ↔
      ∃ e u v, G.IsLink e u v ∧ (z = edgeMidVertex e u v ∨ z = edgeEndVertex e u v) :=
  Iff.rfl

/-- The cosmological polytope $\mathcal{P}_G = \mathrm{conv}(V(\mathcal{P}_G))$ in
`V ⊕ E → ℝ`. -/
def cosmologicalPolytope (G : Graph V E) : Set (V ⊕ E → ℝ) :=
  convexHull ℝ (polytopeVertices G)

theorem cosmologicalPolytope_def (G : Graph V E) :
    cosmologicalPolytope G = convexHull ℝ (polytopeVertices G) := by
  unfold cosmologicalPolytope
  rfl

theorem edgeMidVertex_mem_polytopeVertices {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) : edgeMidVertex e u v ∈ polytopeVertices G :=
  ⟨e, u, v, h, Or.inl rfl⟩

theorem edgeEndVertex_mem_polytopeVertices {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) : edgeEndVertex e u v ∈ polytopeVertices G :=
  ⟨e, u, v, h, Or.inr rfl⟩

theorem siteVec_mem_cosmologicalPolytope {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) : siteVec u ∈ cosmologicalPolytope G := by
  rw [← midpoint_edgeMid_edgeEnd e u v]
  exact convex_convexHull ℝ _
    (subset_convexHull ℝ _ (edgeMidVertex_mem_polytopeVertices h))
    (subset_convexHull ℝ _ (edgeEndVertex_mem_polytopeVertices h))
    (by norm_num) (by norm_num) (by norm_num)

theorem edgeVec_mem_cosmologicalPolytope {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) : edgeVec e ∈ cosmologicalPolytope G := by
  rw [← midpoint_edgeEnd_edgeEnd e u v]
  exact convex_convexHull ℝ _
    (subset_convexHull ℝ _ (edgeEndVertex_mem_polytopeVertices h))
    (subset_convexHull ℝ _ (edgeEndVertex_mem_polytopeVertices h.symm))
    (by norm_num) (by norm_num) (by norm_num)

theorem polytopeVertices_subset_unitSumHyperplane [Fintype V] [Fintype E] (G : Graph V E) :
    polytopeVertices G ⊆ unitSumHyperplane := by
  rintro z ⟨e, u, v, _, rfl | rfl⟩
  · exact sum_edgeMidVertex e u v
  · exact sum_edgeEndVertex e u v

theorem cosmologicalPolytope_subset_unitSumHyperplane [Fintype V] [Fintype E] (G : Graph V E) :
    cosmologicalPolytope G ⊆ unitSumHyperplane :=
  convexHull_min (polytopeVertices_subset_unitSumHyperplane G) convex_unitSumHyperplane

theorem finite_polytopeVertices [Finite V] [Finite E] (G : Graph V E) :
    (polytopeVertices G).Finite := by
  have hsub : polytopeVertices G ⊆
      (Set.range fun p : E × V × V ↦ edgeMidVertex p.1 p.2.1 p.2.2) ∪
      (Set.range fun p : E × V × V ↦ edgeEndVertex p.1 p.2.1 p.2.2) := by
    rintro z ⟨e, u, v, _, rfl | rfl⟩
    · exact Or.inl ⟨(e, u, v), rfl⟩
    · exact Or.inr ⟨(e, u, v), rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub

/-- The dual facet vector $\mathcal{W}^{(H)}$ in `V ⊕ E → ℝ` associated to a subgraph `H` of `G`:
site entries are `1` on `V(H)` and `0` outside; edge entries are `0` on `E(H)` and equal the number
of endpoints of `e` lying in `V(H)` (in `{0, 1, 2}`) for edges outside `E(H)`. -/
noncomputable def facetVec (G H : Graph V E) : V ⊕ E → ℝ := by
  classical
  exact fun i ↦ match i with
    | Sum.inl s => if s ∈ V(H) then 1 else 0
    | Sum.inr e =>
      if e ∈ E(H) then 0
      else if ∃ u v, G.IsLink e u v ∧ u ∈ V(H) ∧ v ∈ V(H) then 2
      else if ∃ u, G.Inc e u ∧ u ∈ V(H) then 1
      else 0

@[simp]
theorem facetVec_inl (G H : Graph V E) (s : V) [Decidable (s ∈ V(H))] :
    facetVec G H (Sum.inl s) = if s ∈ V(H) then 1 else 0 := by
  by_cases h : s ∈ V(H) <;> simp [facetVec, h]

theorem facetVec_inr_of_mem (G H : Graph V E) {e : E} (he : e ∈ E(H)) :
    facetVec G H (Sum.inr e) = 0 := by
  classical
  simp [facetVec, he]

theorem facetVec_inr_of_isLink {G H : Graph V E} {e : E} {u v : V}
    (hlink : G.IsLink e u v) (he : e ∉ E(H))
    [Decidable (u ∈ V(H))] [Decidable (v ∈ V(H))] :
    facetVec G H (Sum.inr e) = (if u ∈ V(H) then 1 else 0) + (if v ∈ V(H) then 1 else 0) := by
  have h1 : (∃ x y, G.IsLink e x y ∧ x ∈ V(H) ∧ y ∈ V(H)) ↔ (u ∈ V(H) ∧ v ∈ V(H)) := by
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      rcases hlink.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    · rintro ⟨hu, hv⟩
      exact ⟨u, v, hlink, hu, hv⟩
  have h2 : (∃ x, G.Inc e x ∧ x ∈ V(H)) ↔ (u ∈ V(H) ∨ v ∈ V(H)) := by
    constructor
    · rintro ⟨x, hx, hxH⟩
      rcases hx.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact Or.inl hxH
      · exact Or.inr hxH
    · rintro (hu | hv)
      · exact ⟨u, hlink.inc_left, hu⟩
      · exact ⟨v, hlink.inc_right, hv⟩
  unfold facetVec
  dsimp only
  rw [ite_eq_right he]
  by_cases hu : u ∈ V(H) <;> by_cases hv : v ∈ V(H)
  · rw [ite_eq_left (h1.2 ⟨hu, hv⟩), ite_eq_left hu, ite_eq_left hv]; norm_num
  · rw [ite_eq_right (fun h ↦ hv (h1.1 h).2), ite_eq_left (h2.2 (Or.inl hu)),
      ite_eq_left hu, ite_eq_right hv]; norm_num
  · rw [ite_eq_right (fun h ↦ hu (h1.1 h).1), ite_eq_left (h2.2 (Or.inr hv)),
      ite_eq_right hu, ite_eq_left hv]; norm_num
  · rw [ite_eq_right (fun h ↦ hu (h1.1 h).1), ite_eq_right (fun h ↦ (h2.1 h).elim hu hv),
      ite_eq_right hu, ite_eq_right hv]; norm_num

/-- The dual covector $\mathcal{W}^{(H)} \in (\mathbb{R}^{V \oplus E})^*$ associated to `H ≤ G`. -/
noncomputable def facetCovector [Fintype V] [Fintype E] (G H : Graph V E) :
    Module.Dual ℝ (V ⊕ E → ℝ) :=
  dotLinear (facetVec G H)

theorem facetCovector_apply [Fintype V] [Fintype E] (G H : Graph V E) (Y : V ⊕ E → ℝ) :
    facetCovector G H Y = dotLinear (facetVec G H) Y := by
  unfold facetCovector
  rfl

/-- The subgraph total-energy linear form $E_H(\mathcal{Y}) = \mathcal{Y} \cdot \mathcal{W}^{(H)}$
associated to `H ≤ G`. -/
noncomputable def subgraphEnergy [Fintype V] [Fintype E] (G H : Graph V E) (Y : V ⊕ E → ℝ) : ℝ :=
  facetCovector G H Y

theorem subgraphEnergy_eq_facetCovector [Fintype V] [Fintype E]
    (G H : Graph V E) (Y : V ⊕ E → ℝ) :
    subgraphEnergy G H Y = facetCovector G H Y := by
  unfold subgraphEnergy
  rfl

theorem subgraphEnergy_def [Fintype V] [Fintype E] (G H : Graph V E) (Y : V ⊕ E → ℝ) :
    subgraphEnergy G H Y = ∑ i, facetVec G H i * Y i := by
  unfold subgraphEnergy facetCovector
  exact dotLinear_apply (facetVec G H) Y

@[simp]
theorem subgraphEnergy_zero [Fintype V] [Fintype E] (G H : Graph V E) :
    subgraphEnergy G H 0 = 0 :=
  map_zero (facetCovector G H)

theorem subgraphEnergy_add [Fintype V] [Fintype E] (G H : Graph V E) (Y₁ Y₂ : V ⊕ E → ℝ) :
    subgraphEnergy G H (Y₁ + Y₂) = subgraphEnergy G H Y₁ + subgraphEnergy G H Y₂ :=
  map_add (facetCovector G H) Y₁ Y₂

theorem subgraphEnergy_smul [Fintype V] [Fintype E] (G H : Graph V E) (c : ℝ) (Y : V ⊕ E → ℝ) :
    subgraphEnergy G H (c • Y) = c * subgraphEnergy G H Y :=
  map_smul (facetCovector G H) c Y

theorem subgraphEnergy_edgeMidVertex [Fintype V] [Fintype E] {G H : Graph V E}
    {e : E} (hHG : H ≤ G) {u v : V} (hlink : G.IsLink e u v) [Decidable (e ∈ E(H))] :
    subgraphEnergy G H (edgeMidVertex e u v) = if e ∈ E(H) then 2 else 0 := by
  classical
  simp only [subgraphEnergy, facetCovector, dotLinear_edgeMidVertex, facetVec_inl]
  by_cases he : e ∈ E(H)
  · have hH : H.IsLink e u v := (hHG.isLink_iff he).2 hlink
    simp [he, hH.left_mem, hH.right_mem, facetVec_inr_of_mem G H he]
    norm_num
  · rw [facetVec_inr_of_isLink hlink he]
    by_cases hu : u ∈ V(H) <;> by_cases hv : v ∈ V(H) <;> simp [he, hu, hv]

theorem subgraphEnergy_edgeEndVertex [Fintype V] [Fintype E] {G H : Graph V E}
    {e : E} {u v : V} (hHG : H ≤ G) (hlink : G.IsLink e u v)
    [Decidable (e ∉ E(H) ∧ u ∈ V(H))] :
    subgraphEnergy G H (edgeEndVertex e u v) = if e ∉ E(H) ∧ u ∈ V(H) then 2 else 0 := by
  classical
  simp only [subgraphEnergy, facetCovector, dotLinear_edgeEndVertex, facetVec_inl]
  by_cases he : e ∈ E(H)
  · have hH : H.IsLink e u v := (hHG.isLink_iff he).2 hlink
    simp [he, hH.left_mem, hH.right_mem, facetVec_inr_of_mem G H he]
  · rw [facetVec_inr_of_isLink hlink he]
    by_cases hu : u ∈ V(H) <;> by_cases hv : v ∈ V(H)
    · simp [he, hu, hv]; norm_num
    · simp [he, hu, hv]; norm_num
    · simp [he, hu, hv]
    · simp [he, hu, hv]

theorem subgraphEnergy_nonneg_of_mem_polytopeVertices [Fintype V] [Fintype E]
    {G H : Graph V E} (hHG : H ≤ G) {z : V ⊕ E → ℝ}
    (hz : z ∈ polytopeVertices G) : 0 ≤ subgraphEnergy G H z := by
  classical
  rcases hz with ⟨e, u, v, hlink, rfl | rfl⟩
  · rw [subgraphEnergy_edgeMidVertex hHG hlink]
    split_ifs <;> norm_num
  · rw [subgraphEnergy_edgeEndVertex hHG hlink]
    split_ifs <;> norm_num

theorem subgraphEnergy_nonneg_of_mem_cosmologicalPolytope [Fintype V] [Fintype E]
    {G H : Graph V E} (hHG : H ≤ G) {z : V ⊕ E → ℝ}
    (hz : z ∈ cosmologicalPolytope G) : 0 ≤ subgraphEnergy G H z := by
  have hconv : Convex ℝ {y : V ⊕ E → ℝ | 0 ≤ subgraphEnergy G H y} := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, subgraphEnergy, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    positivity
  exact convexHull_min (fun _ hv ↦ subgraphEnergy_nonneg_of_mem_polytopeVertices hHG hv) hconv hz

theorem subgraphEnergy_eq_zero_or_two_of_mem_polytopeVertices [Fintype V] [Fintype E]
    {G H : Graph V E} (hHG : H ≤ G) {z : V ⊕ E → ℝ}
    (hz : z ∈ polytopeVertices G) :
    subgraphEnergy G H z = 0 ∨ subgraphEnergy G H z = 2 := by
  classical
  rcases hz with ⟨e, u, v, hlink, rfl | rfl⟩
  · rw [subgraphEnergy_edgeMidVertex hHG hlink]
    split_ifs <;> simp
  · rw [subgraphEnergy_edgeEndVertex hHG hlink]
    split_ifs <;> simp

/-- The graphical marking predicate: a vertex `z ∈ polytopeVertices G` is marked by `H` iff
`subgraphEnergy G H z > 0` (equivalently `= 2`), i.e., `z` does not lie on the facet hyperplane
$\mathcal{W}^{(H)}$. -/
def IsMarked [Fintype V] [Fintype E] (G H : Graph V E) (z : V ⊕ E → ℝ) : Prop :=
  0 < subgraphEnergy G H z

@[simp]
theorem isMarked_iff [Fintype V] [Fintype E] {G H : Graph V E} {z : V ⊕ E → ℝ} :
    IsMarked G H z ↔ 0 < subgraphEnergy G H z :=
  Iff.rfl

theorem isMarked_edgeMidVertex_iff [Fintype V] [Fintype E] {G H : Graph V E}
    (hHG : H ≤ G) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    IsMarked G H (edgeMidVertex e u v) ↔ e ∈ E(H) := by
  classical
  rw [IsMarked, subgraphEnergy_edgeMidVertex hHG hlink]
  split_ifs with h <;> simp [h]

theorem isMarked_edgeEndVertex_iff [Fintype V] [Fintype E] {G H : Graph V E}
    (hHG : H ≤ G) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    IsMarked G H (edgeEndVertex e u v) ↔ e ∉ E(H) ∧ u ∈ V(H) := by
  classical
  rw [IsMarked, subgraphEnergy_edgeEndVertex hHG hlink]
  split_ifs with h <;> simp [h]

theorem subgraphEnergy_eq_two_of_isMarked [Fintype V] [Fintype E] {G H : Graph V E}
    (hHG : H ≤ G) {z : V ⊕ E → ℝ} (hz : z ∈ polytopeVertices G) (hm : IsMarked G H z) :
    subgraphEnergy G H z = 2 := by
  rcases subgraphEnergy_eq_zero_or_two_of_mem_polytopeVertices hHG hz with h0 | h2
  · rw [IsMarked, h0] at hm
    exact absurd hm (lt_irrefl 0)
  · exact h2

theorem subgraphEnergy_eq_zero_of_not_isMarked [Fintype V] [Fintype E] {G H : Graph V E}
    (hHG : H ≤ G) {z : V ⊕ E → ℝ} (hz : z ∈ polytopeVertices G)
    (hm : ¬ IsMarked G H z) : subgraphEnergy G H z = 0 := by
  rcases subgraphEnergy_eq_zero_or_two_of_mem_polytopeVertices hHG hz with h0 | h2
  · exact h0
  · exfalso
    apply hm
    rw [IsMarked, h2]
    norm_num

/-- The dual cone $\mathcal{P}_G^\vee = \{W \mid \forall v \in V(\mathcal{P}_G), W \cdot v \ge 0\}$
realized as a canonical `TauCeti.polyhedron`. -/
noncomputable def dualCone [Fintype V] [Fintype E] (G : Graph V E) :
    Set (V ⊕ E → ℝ) :=
  TauCeti.polyhedron (fun v : polytopeVertices G ↦ dotLinear (v : V ⊕ E → ℝ)) 0

theorem dualCone_def [Fintype V] [Fintype E] (G : Graph V E) :
    dualCone G = TauCeti.polyhedron (fun v : polytopeVertices G ↦ dotLinear (v : V ⊕ E → ℝ)) 0 := by
  unfold dualCone
  rfl

theorem mem_dualCone_iff_vertices [Fintype V] [Fintype E] (G : Graph V E) (W : V ⊕ E → ℝ) :
    W ∈ dualCone G ↔ ∀ z ∈ polytopeVertices G, 0 ≤ dotLinear W z := by
  simp only [dualCone, TauCeti.mem_polyhedron, Pi.zero_apply, Subtype.forall]
  constructor
  · intro h z hz
    rw [dotLinear_comm]
    exact h z hz
  · intro h z hz
    rw [dotLinear_comm]
    exact h z hz

theorem facetVec_mem_dualCone [Fintype V] [Fintype E] {G H : Graph V E}
    (hHG : H ≤ G) : facetVec G H ∈ dualCone G := by
  rw [mem_dualCone_iff_vertices]
  intro z hz
  exact subgraphEnergy_nonneg_of_mem_polytopeVertices hHG hz

theorem mem_dualCone_iff [Fintype V] [Fintype E] (G : Graph V E)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (W : V ⊕ E → ℝ) :
    W ∈ dualCone G ↔
      (∀ s : V, 0 ≤ W (Sum.inl s)) ∧
      (∀ e u v, G.IsLink e u v →
        |W (Sum.inl u) - W (Sum.inl v)| ≤ W (Sum.inr e) ∧
        W (Sum.inr e) ≤ W (Sum.inl u) + W (Sum.inl v)) := by
  rw [mem_dualCone_iff_vertices]
  constructor
  · intro hW
    have hlink_ineq : ∀ e u v, G.IsLink e u v →
        |W (Sum.inl u) - W (Sum.inl v)| ≤ W (Sum.inr e) ∧
        W (Sum.inr e) ≤ W (Sum.inl u) + W (Sum.inl v) := by
      intro e u v hlink
      have h0 := hW _ (edgeMidVertex_mem_polytopeVertices hlink)
      have h1 := hW _ (edgeEndVertex_mem_polytopeVertices hlink)
      have h2 := hW _ (edgeEndVertex_mem_polytopeVertices hlink.symm)
      simp only [dotLinear_edgeMidVertex, dotLinear_edgeEndVertex] at h0 h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    refine ⟨fun s ↦ ?_, hlink_ineq⟩
    obtain ⟨e, he⟩ := hnoIso s
    have hlink : G.IsLink e s he.other := he.isLink_other
    have h0 := hW _ (edgeMidVertex_mem_polytopeVertices hlink)
    have h1 := hW _ (edgeEndVertex_mem_polytopeVertices hlink)
    simp only [dotLinear_edgeMidVertex, dotLinear_edgeEndVertex] at h0 h1
    linarith
  · rintro ⟨_, hlink_ineq⟩ z ⟨e, u, v, hlink, rfl | rfl⟩
    · have ⟨_, hle⟩ := hlink_ineq e u v hlink
      simp only [dotLinear_edgeMidVertex]
      linarith
    · have ⟨habs, _⟩ := hlink_ineq e u v hlink
      have ⟨h1, h2⟩ := abs_le.1 habs
      simp only [dotLinear_edgeEndVertex]
      linarith

theorem dualCone_nonneg_edge [Fintype V] [Fintype E] {G : Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) {W : V ⊕ E → ℝ}
    (hW : W ∈ dualCone G) (e : E) : 0 ≤ W (Sum.inr e) := by
  have he : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
  have ⟨habs, _⟩ := ((mem_dualCone_iff G hnoIso W).1 hW).2 e u v hlink
  exact le_trans (abs_nonneg _) habs

end PolytopeAndFacets

section DimensionAndHRepresentation

variable {V E : Type*}

theorem span_polytopeVertices_eq_top [Finite V] [Finite E] (G : Graph V E)
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) :
    Submodule.span ℝ (polytopeVertices G) = ⊤ := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  rw [eq_top_iff]
  intro x _
  have hsite : ∀ s : V, siteVec (E := E) s ∈ Submodule.span ℝ (polytopeVertices G) := by
    intro s
    obtain ⟨e, he⟩ := hnoIso s
    have hlink : G.IsLink e s he.other := he.isLink_other
    rw [← midpoint_edgeMid_edgeEnd e s he.other]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (edgeMidVertex_mem_polytopeVertices hlink)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (edgeEndVertex_mem_polytopeVertices hlink)))
  have hedge : ∀ e : E, edgeVec (V := V) e ∈ Submodule.span ℝ (polytopeVertices G) := by
    intro e
    have he : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [← midpoint_edgeEnd_edgeEnd e u v]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (edgeEndVertex_mem_polytopeVertices hlink)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (edgeEndVertex_mem_polytopeVertices hlink.symm)))
  have hx : x = ∑ s : V, x (Sum.inl s) • siteVec s + ∑ e : E, x (Sum.inr e) • edgeVec e := by
    classical
    ext i
    cases i with
    | inl s => simp [Finset.sum_apply]
    | inr e => simp [Finset.sum_apply]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hsite s))
    (Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hedge e))

/-- The linear span of the cosmological polytope vertices has dimension `|V| + |E|`
(so the affine/projective dimension of $\mathcal{P}_G$ is `|V| + |E| - 1`). -/
theorem finrank_span_polytopeVertices [Fintype V] [Fintype E] (G : Graph V E)
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) :
    Module.finrank ℝ (Submodule.span ℝ (polytopeVertices G)) =
      Fintype.card V + Fintype.card E := by
  rw [span_polytopeVertices_eq_top G hE hnoIso, finrank_top, Module.finrank_pi, Fintype.card_sum]

/-- Every connected graph with at least one edge has no isolated sites. -/
theorem exists_inc_of_connected_of_nonempty_edge {G : Graph V E}
    (hconn : G.Connected) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hne : Nonempty E) :
    ∀ s : V, ∃ e : E, G.Inc e s := by
  intro s
  obtain ⟨e₀⟩ := hne
  have he₀ : e₀ ∈ E(G) := hE.symm ▸ Set.mem_univ e₀
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he₀
  by_cases hsu : s = u
  · exact ⟨e₀, hsu ▸ hlink.inc_left⟩
  · have hreach : G.Reachable s u :=
      hconn.reachable (hV.symm ▸ Set.mem_univ s) (hV.symm ▸ Set.mem_univ u)
    exact hreach.elim fun w ↦ by
      cases w with
      | nil => exact absurd rfl hsu
      | cons e hstep _ => exact ⟨e, hstep.inc_left⟩

/-- The dual vector of any subgraph `H ≤ G` equals the sum of the dual vectors of its connected
components. -/
theorem facetVec_sum_components {G H : Graph V E}
    (hHG : H ≤ G) (hE : E(G) = Set.univ) [Fintype H.ConnectedComponent] :
    facetVec G H = ∑ C : H.ConnectedComponent, facetVec G C.1 := by
  classical
  have hcomp_le : ∀ C : H.ConnectedComponent, C.1 ≤ H := fun C ↦ C.property.le
  have hpartV : ∀ s : V, s ∈ V(H) → ∃! C : H.ConnectedComponent, s ∈ V(C.1) := by
    intro s hs
    refine ⟨H.connectedComponentOf s hs, H.mem_vertexSet_connectedComponentOf_self hs, ?_⟩
    intro C hC
    exact C.eq_connectedComponentOf hC
  have hpartE : ∀ e : E, e ∈ E(H) → ∃! C : H.ConnectedComponent, e ∈ E(C.1) := by
    intro e he
    obtain ⟨u, v, hlink⟩ := H.exists_isLink_of_mem_edgeSet he
    refine ⟨H.connectedComponentOf u hlink.left_mem, ?_, ?_⟩
    · have hc : (H.connectedComponentOf u hlink.left_mem).1 ≤c H :=
        (H.connectedComponentOf u hlink.left_mem).property.isClosedSubgraph
      exact hc.closed hlink.inc_left (H.mem_vertexSet_connectedComponentOf_self hlink.left_mem)
    · intro C hCe
      have hlinkC : C.1.IsLink e u v := (C.property.le.isLink_iff hCe).2 hlink
      exact C.eq_connectedComponentOf hlinkC.left_mem
  ext i
  rw [Finset.sum_apply]
  cases i with
  | inl s =>
    simp only [facetVec_inl]
    by_cases hs : s ∈ V(H)
    · obtain ⟨C₀, hC₀, huniq⟩ := hpartV s hs
      rw [ite_eq_left hs, Finset.sum_eq_single C₀]
      · simp [hC₀]
      · intro C _ hne
        have hnot : s ∉ V(C.1) := fun h ↦ hne (huniq C h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ C₀) h
    · rw [ite_eq_right hs]
      symm
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      have hnot : s ∉ V(C.1) := fun h ↦ hs ((hcomp_le C).vertexSet_mono h)
      simp [hnot]
  | inr e =>
    have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
    by_cases heH : e ∈ E(H)
    · obtain ⟨C₀, hC₀, huniq⟩ := hpartE e heH
      have hlinkH : H.IsLink e u v := (hHG.isLink_iff heH).2 hlink
      have hlinkC₀ : C₀.1.IsLink e u v := (C₀.property.le.isLink_iff hC₀).2 hlinkH
      rw [facetVec_inr_of_mem G H heH]
      symm
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      by_cases hCC₀ : C = C₀
      · subst hCC₀; exact facetVec_inr_of_mem G C.1 hC₀
      · have heC : e ∉ E(C.1) := fun h ↦ hCC₀ (huniq C h)
        have huC : u ∉ V(C.1) := fun h ↦
          hCC₀ (C.eq_of_mem_of_mem h hlinkC₀.left_mem)
        have hvC : v ∉ V(C.1) := fun h ↦
          hCC₀ (C.eq_of_mem_of_mem h hlinkC₀.right_mem)
        rw [facetVec_inr_of_isLink hlink heC]
        simp [huC, hvC]
    · rw [facetVec_inr_of_isLink hlink heH]
      have hsum_ind : ∀ w : V,
          (if w ∈ V(H) then (1 : ℝ) else 0) =
            ∑ C : H.ConnectedComponent, if w ∈ V(C.1) then 1 else 0 := by
        intro w
        by_cases hw : w ∈ V(H)
        · obtain ⟨C₀, hC₀, huniq⟩ := hpartV w hw
          rw [ite_eq_left hw, Finset.sum_eq_single C₀]
          · simp [hC₀]
          · intro C _ hne
            have hnot : w ∉ V(C.1) := fun h ↦ hne (huniq C h)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ C₀) h
        · rw [ite_eq_right hw]
          symm
          refine Finset.sum_eq_zero fun C _ ↦ ?_
          have hnot : w ∉ V(C.1) := fun h ↦ hw ((hcomp_le C).vertexSet_mono h)
          simp [hnot]
      rw [hsum_ind u, hsum_ind v, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      have heC : e ∉ E(C.1) := fun h ↦ heH ((hcomp_le C).edgeSet_mono h)
      rw [facetVec_inr_of_isLink hlink heC]

/-- Constructive level-set cone generation: every dual vector `W ∈ dualCone G` is a finite
nonnegative linear combination of `facetVec G H` over connected subgraphs `H ≤ G`. -/
theorem dualCone_eq_cone_facetVec [Fintype V] [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {W : V ⊕ E → ℝ} (hW : W ∈ dualCone G) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (H : Fin n → Graph V E),
      (∀ k, 0 ≤ c k) ∧ (∀ k, H k ≤ G ∧ (H k).Connected) ∧
      W = ∑ k, c k • facetVec G (H k) := by
  classical
  have ⟨hWpos, hWedge⟩ := (mem_dualCone_iff G hnoIso W).1 hW
  let γ : E → ℝ := fun e ↦
    let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    (W (Sum.inr e) - |W (Sum.inl h.choose) - W (Sum.inl h.choose_spec.choose)|) / 2
  have hγ_eq : ∀ {e u v}, G.IsLink e u v →
      γ e = (W (Sum.inr e) - |W (Sum.inl u) - W (Sum.inl v)|) / 2 := by
    intro e u v hlink
    dsimp only [γ]
    have hspec :=
      (G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)).choose_spec.choose_spec
    rcases hlink.eq_and_eq_or_eq_and_eq hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, abs_sub_comm]
  have hγ_nonneg : ∀ e : E, 0 ≤ γ e := by
    intro e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    rw [hγ_eq hlink]
    linarith [(hWedge e u v hlink).1]
  have hγ_le_min : ∀ {e u v}, G.IsLink e u v → γ e ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := by
    intro e u v hlink
    rw [hγ_eq hlink, le_min_iff]
    have hle := (hWedge e u v hlink).2
    have h1 := le_abs_self (W (Sum.inl u) - W (Sum.inl v))
    have h2 := neg_le_abs (W (Sum.inl u) - W (Sum.inl v))
    constructor <;> linarith
  -- Collect all distinct threshold levels including 0
  let S : Finset ℝ :=
    insert 0 ((Finset.univ.image (fun s : V ↦ W (Sum.inl s))) ∪ (Finset.univ.image γ))
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : 0 < L.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.2 ⟨0, Finset.mem_insert_self 0 _⟩
  have hL_sorted : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hL_zero : L.get ⟨0, hL_len⟩ = 0 := by
    have hmem0 : (0 : ℝ) ∈ L := (Finset.mem_sort _).2 (Finset.mem_insert_self 0 _)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hmem0
    by_cases h0 : idx.1 = 0
    · have : idx = ⟨0, hL_len⟩ := Fin.ext h0
      exact this ▸ hidx
    · have hlt : L.get ⟨0, hL_len⟩ < L.get idx :=
        List.pairwise_iff_get.1 hL_sorted ⟨0, hL_len⟩ idx (Nat.pos_of_ne_zero h0)
      rw [hidx] at hlt
      have hmem_first : L.get ⟨0, hL_len⟩ ∈ S := (Finset.mem_sort _).1 (List.get_mem L _)
      have hge : 0 ≤ L.get ⟨0, hL_len⟩ := by
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hmem_first
        rcases hmem_first with h | ⟨s, hs⟩ | ⟨e, he⟩
        · linarith
        · linarith [hWpos s]
        · linarith [hγ_nonneg e]
      linarith
  have hstep_sum : ∀ x ∈ S,
      x = ∑ k : Fin (L.length - 1),
        (if L.get ⟨k.1 + 1, by omega⟩ ≤ x then
          L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) := by
    intro x hx
    have hmemL : x ∈ L := (Finset.mem_sort _).2 hx
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 hmemL
    have hcond : ∀ k : Fin (L.length - 1),
        (L.get ⟨k.1 + 1, by omega⟩ ≤ x) ↔ k.1 < m.1 := by
      intro k
      rw [← hm]
      constructor
      · intro hle
        by_contra hge
        push Not at hge
        have hlt : L.get m < L.get ⟨k.1 + 1, by omega⟩ :=
          List.pairwise_iff_get.1 hL_sorted m ⟨k.1 + 1, by omega⟩
            (Fin.lt_def.2 (by dsimp; omega))
        linarith
      · intro hlt
        by_cases heq : k.1 + 1 = m.1
        · have : (⟨k.1 + 1, by omega⟩ : Fin L.length) = m := Fin.ext heq
          rw [this]
        · exact le_of_lt (List.pairwise_iff_get.1 hL_sorted ⟨k.1 + 1, by omega⟩ m
            (Fin.lt_def.2 (by dsimp; omega)))
    have htele : ∀ n : ℕ, (hn : n < L.length) →
        ∑ k : Fin (L.length - 1),
          (if k.1 < n then L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) =
        L.get ⟨n, hn⟩ - L.get ⟨0, hL_len⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn; simp
      | succ n ih =>
        intro hn
        have hn' : n < L.length := by omega
        have hsplit : ∀ k : Fin (L.length - 1),
            (if k.1 < n + 1 then L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) =
            (if k.1 < n then L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) +
            (if k.1 = n then L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) := by
          intro k
          by_cases h1 : k.1 < n
          · have h2 : k.1 < n + 1 := by omega
            have h3 : k.1 ≠ n := by omega
            simp [h1, h2, h3]
          · by_cases h3 : k.1 = n
            · simp [h3]
            · have h2 : ¬ k.1 < n + 1 := by omega
              simp [h1, h2, h3]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ih hn']
        have hsingle :
            ∑ k : Fin (L.length - 1),
              (if k.1 = n then L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩ else 0) =
            L.get ⟨n + 1, hn⟩ - L.get ⟨n, hn'⟩ := by
          rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (L.length - 1))]
          · simp
          · intro b _ hne
            have : b.1 ≠ n := fun h ↦ hne (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
        ring
    simp_rw [hcond]
    rw [htele m.1 m.2, hL_zero, sub_zero, hm]
  -- Define level subgraph H_k for each step k : Fin (L.length - 1)
  let t : Fin (L.length - 1) → ℝ := fun k ↦ L.get ⟨k.1 + 1, by omega⟩
  let Δ : Fin (L.length - 1) → ℝ := fun k ↦ L.get ⟨k.1 + 1, by omega⟩ - L.get ⟨k.1, by omega⟩
  have hΔ_pos : ∀ k, 0 ≤ Δ k := fun k ↦
    le_of_lt (sub_pos.2 (List.pairwise_iff_get.1 hL_sorted ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      (by simp)))
  let Hk : Fin (L.length - 1) → Graph V E := fun k ↦
    (G.induce {s : V | t k ≤ W (Sum.inl s)}).deleteEdges {e : E | t k ≤ γ e}
  have hHk_le : ∀ k, Hk k ≤ G := fun k ↦
    (Graph.deleteEdges_le).trans (Graph.induce_le (by rw [hV]; exact Set.subset_univ _))
  have hHk_V : ∀ k s, s ∈ V(Hk k) ↔ t k ≤ W (Sum.inl s) := by
    intro k s
    simp [Hk]
  have hHk_E : ∀ k {e u v}, G.IsLink e u v →
      (e ∈ E(Hk k) ↔ t k ≤ W (Sum.inl u) ∧ t k ≤ W (Sum.inl v) ∧ ¬ t k ≤ γ e) := by
    intro k e u v hlink
    have hmem : e ∈ E(Hk k) ↔ e ∈ E(G.induce {s : V | t k ≤ W (Sum.inl s)}) ∧ ¬ t k ≤ γ e := by
      simp [Hk]
    rw [hmem, Graph.edgeSet_induce, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, y, hxy, hx, hy⟩, hγ⟩
      rcases hlink.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy, hγ⟩
      · exact ⟨hy, hx, hγ⟩
    · rintro ⟨hu, hv, hγ⟩
      exact ⟨⟨u, v, hlink, hu, hv⟩, hγ⟩
  have hW_eq_Hk : W = ∑ k : Fin (L.length - 1), Δ k • facetVec G (Hk k) := by
    ext i
    rw [Finset.sum_apply]
    cases i with
    | inl s =>
      have hsS : W (Sum.inl s) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      rw [hstep_sum (W (Sum.inl s)) hsS]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, facetVec_inl, hHk_V, t, Δ]
    | inr e =>
      have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
      have hβ : W (Sum.inr e) = |W (Sum.inl u) - W (Sum.inl v)| + 2 * γ e := by
        rw [hγ_eq hlink]; ring
      have hmax : max (W (Sum.inl u)) (W (Sum.inl v)) - min (W (Sum.inl u)) (W (Sum.inl v)) =
          |W (Sum.inl u) - W (Sum.inl v)| := by
        rcases le_total (W (Sum.inl u)) (W (Sum.inl v)) with huv | hvu
        · rw [max_eq_right huv, min_eq_left huv, abs_of_nonpos (sub_nonpos.2 huv)]; ring
        · rw [max_eq_left hvu, min_eq_right hvu, abs_of_nonneg (sub_nonneg.2 hvu)]
      have huS : W (Sum.inl u) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      have hvS : W (Sum.inl v) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      have hγS : γ e ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
      have h_eq_term : ∀ k : Fin (L.length - 1),
          (if t k ≤ W (Sum.inl u) then Δ k else 0) +
          (if t k ≤ W (Sum.inl v) then Δ k else 0) -
          2 * (if t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) then Δ k else 0) +
          2 * (if t k ≤ γ e then Δ k else 0) =
          Δ k * facetVec G (Hk k) (Sum.inr e) := by
        intro k
        have hγm := hγ_le_min hlink
        by_cases hek : e ∈ E(Hk k)
        · rw [facetVec_inr_of_mem G (Hk k) hek, mul_zero]
          obtain ⟨hu, hv, hng⟩ := (hHk_E k hlink).1 hek
          have hmin : t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := le_min hu hv
          simp [hu, hv, hmin, hng]
          ring
        · rw [facetVec_inr_of_isLink hlink hek, hHk_V, hHk_V]
          have hnot := (not_iff_not.2 (hHk_E k hlink)).1 hek
          by_cases hu : t k ≤ W (Sum.inl u) <;> by_cases hv : t k ≤ W (Sum.inl v)
          · have hγk : t k ≤ γ e := by tauto
            have hmin : t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := le_min hu hv
            simp [hu, hv, hmin, hγk]; ring
          · have hmin : ¬ t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := by
              rw [le_min_iff]; tauto
            have hγk : ¬ t k ≤ γ e := fun h ↦ hmin (le_trans h hγm)
            simp [hu, hv, hmin, hγk]
          · have hmin : ¬ t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := by
              rw [le_min_iff]; tauto
            have hγk : ¬ t k ≤ γ e := fun h ↦ hmin (le_trans h hγm)
            simp [hu, hv, hmin, hγk]
          · have hmin : ¬ t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) := by
              rw [le_min_iff]; tauto
            have hγk : ¬ t k ≤ γ e := fun h ↦ hmin (le_trans h hγm)
            simp [hu, hv, hmin, hγk]
      have hW_id : W (Sum.inr e) =
          W (Sum.inl u) + W (Sum.inl v) - 2 * min (W (Sum.inl u)) (W (Sum.inl v)) + 2 * γ e := by
        have hsum_mm : W (Sum.inl u) + W (Sum.inl v) =
            max (W (Sum.inl u)) (W (Sum.inl v)) + min (W (Sum.inl u)) (W (Sum.inl v)) :=
          (max_add_min _ _).symm
        linarith
      have hminS : min (W (Sum.inl u)) (W (Sum.inl v)) ∈ S := by
        rcases min_choice (W (Sum.inl u)) (W (Sum.inl v)) with h | h <;> rw [h]
        · exact huS
        · exact hvS
      have hW_step : W (Sum.inr e) =
          (∑ k : Fin (L.length - 1), if t k ≤ W (Sum.inl u) then Δ k else 0) +
          (∑ k : Fin (L.length - 1), if t k ≤ W (Sum.inl v) then Δ k else 0) -
          2 * (∑ k : Fin (L.length - 1),
            if t k ≤ min (W (Sum.inl u)) (W (Sum.inl v)) then Δ k else 0) +
          2 * (∑ k : Fin (L.length - 1), if t k ≤ γ e then Δ k else 0) := by
        linarith [hW_id, hstep_sum _ huS, hstep_sum _ hvS, hstep_sum _ hminS, hstep_sum _ hγS]
      rw [hW_step]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ h_eq_term k
  -- Expand each Hk into its connected components via `facetVec_sum_components`
  have : ∀ k : Fin (L.length - 1), Fintype (Hk k).ConnectedComponent := fun _ ↦
    Fintype.ofFinite _
  let ι := Σ k : Fin (L.length - 1), (Hk k).ConnectedComponent
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j ↦ Δ (eι j).1, fun j ↦ (eι j).2.1, fun j ↦ hΔ_pos (eι j).1,
    fun j ↦ ⟨(eι j).2.property.le.trans (hHk_le (eι j).1), (eι j).2.property.connected⟩, ?_⟩
  rw [hW_eq_Hk, Equiv.sum_comp eι (fun p : ι ↦ Δ p.1 • facetVec G p.2.1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [facetVec_sum_components (hHk_le k) hE, Finset.smul_sum]

/-- H-representation of the cosmological polytope: $\mathcal{P}_G$ equals the set of points in the
unit-sum hyperplane satisfying $E_H(z) \ge 0$ for all connected subgraphs $H \le G$. -/
theorem cosmologicalPolytope_eq_hPolytope [Fintype V] [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) :
    cosmologicalPolytope G =
      {z | (∑ i, z i = 1) ∧ ∀ H : Graph V E, H ≤ G → H.Connected → 0 ≤ subgraphEnergy G H z} := by
  ext z
  constructor
  · intro hz
    refine ⟨cosmologicalPolytope_subset_unitSumHyperplane G hz, fun H hHG _ ↦ ?_⟩
    exact subgraphEnergy_nonneg_of_mem_cosmologicalPolytope hHG hz
  · rintro ⟨hsum, hineq⟩
    by_contra hnot
    classical
    have hcomp : IsCompact (cosmologicalPolytope G) :=
      (finite_polytopeVertices G).isCompact_convexHull (𝕜 := ℝ)
    have hconv : Convex ℝ (cosmologicalPolytope G) := convex_convexHull ℝ _
    obtain ⟨f, c, hfc, hfz⟩ :=
      geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
    let W : V ⊕ E → ℝ := fun i ↦ c - f (Pi.single i 1)
    have hf_eq : ∀ x : V ⊕ E → ℝ, dotLinear W x = c * (∑ i, x i) - f x := by
      intro x
      have hx : x = ∑ i : V ⊕ E, x i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Pi.single_eq_of_ne (Ne.symm hbj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hfx : f x = ∑ i : V ⊕ E, x i * f (Pi.single i 1) := by
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hfx]
      simp only [dotLinear_apply, W, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hW_mem : W ∈ dualCone G := by
      rw [mem_dualCone_iff_vertices]
      intro v hv
      rw [hf_eq v, polytopeVertices_subset_unitSumHyperplane G hv, mul_one]
      linarith [hfc v (subset_convexHull ℝ _ hv)]
    obtain ⟨n, coeff, H, hcoeff, hH, hW_sum⟩ :=
      dualCone_eq_cone_facetVec hV hE hnoIso hW_mem
    have hWz_nonneg : 0 ≤ dotLinear W z := by
      rw [hW_sum]
      simp only [dotLinear_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have : ∑ x : V ⊕ E, coeff k * facetVec G (H k) x * z x =
          coeff k * subgraphEnergy G (H k) z := by
        rw [subgraphEnergy_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [this]
      exact mul_nonneg (hcoeff k) (hineq (H k) (hH k).1 (hH k).2)
    rw [hf_eq z, hsum, mul_one] at hWz_nonneg
    linarith

/-- The vertices of $\mathcal{P}_G$ lying on the facet hyperplane $\mathcal{W}^{(H)} = 0$. -/
def facetVertices [Fintype V] [Fintype E] (G H : Graph V E) : Set (V ⊕ E → ℝ) :=
  {z ∈ polytopeVertices G | subgraphEnergy G H z = 0}

@[simp]
theorem mem_facetVertices_iff [Fintype V] [Fintype E] {G H : Graph V E} {z : V ⊕ E → ℝ} :
    z ∈ facetVertices G H ↔ z ∈ polytopeVertices G ∧ subgraphEnergy G H z = 0 :=
  Iff.rfl

/-- Every dual vector vanishing on all vertices of the facet associated to a connected subgraph
`H ≤ G` is a scalar multiple of `facetVec G H`. -/
theorem eq_smul_facetVec_of_vanish_on_facetVertices [Fintype V] [Fintype E]
    {G H : Graph V E} (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hHG : H ≤ G) (hHconn : H.Connected)
    {W : V ⊕ E → ℝ} (hvan : ∀ z ∈ facetVertices G H, dotLinear W z = 0) :
    ∃ c : ℝ, W = c • facetVec G H := by
  classical
  obtain ⟨s₀, hs₀⟩ := hHconn.nonempty
  refine ⟨W (Sum.inl s₀), ?_⟩
  have hsite_in : ∀ s ∈ V(H), W (Sum.inl s) = W (Sum.inl s₀) := by
    intro s hs
    exact (hHconn.reachable hs hs₀).elim fun p ↦ by
      induction p with
      | nil => rfl
      | @cons u v w e heH _ ih =>
        have hlinkG : G.IsLink e u v := heH.mono hHG
        have h1 : dotLinear W (edgeEndVertex e u v) = 0 := by
          apply hvan
          refine ⟨edgeEndVertex_mem_polytopeVertices hlinkG, ?_⟩
          rw [subgraphEnergy_edgeEndVertex hHG hlinkG]
          simp [heH.edge_mem]
        have h2 : dotLinear W (edgeEndVertex e v u) = 0 := by
          apply hvan
          refine ⟨edgeEndVertex_mem_polytopeVertices hlinkG.symm, ?_⟩
          rw [subgraphEnergy_edgeEndVertex hHG hlinkG.symm]
          simp [heH.edge_mem]
        simp only [dotLinear_edgeEndVertex] at h1 h2
        linarith [ih hs₀ heH.right_mem]
  have hsite_out : ∀ s : V, s ∉ V(H) → W (Sum.inl s) = 0 := by
    intro s hs
    obtain ⟨e, he⟩ := hnoIso s
    have hlink : G.IsLink e s he.other := he.isLink_other
    have heH : e ∉ E(H) := fun h ↦ hs ((hHG.isLink_iff h).2 hlink).left_mem
    have h0 : dotLinear W (edgeMidVertex e s he.other) = 0 := by
      apply hvan
      refine ⟨edgeMidVertex_mem_polytopeVertices hlink, ?_⟩
      rw [subgraphEnergy_edgeMidVertex hHG hlink, ite_eq_right heH]
    have h1 : dotLinear W (edgeEndVertex e s he.other) = 0 := by
      apply hvan
      refine ⟨edgeEndVertex_mem_polytopeVertices hlink, ?_⟩
      rw [subgraphEnergy_edgeEndVertex hHG hlink]
      simp [heH, hs]
    simp only [dotLinear_edgeMidVertex, dotLinear_edgeEndVertex] at h0 h1
    linarith
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  cases i with
  | inl s =>
    rw [facetVec_inl]
    by_cases hs : s ∈ V(H)
    · rw [ite_eq_left hs, mul_one]; exact hsite_in s hs
    · rw [ite_eq_right hs, mul_zero]; exact hsite_out s hs
  | inr e =>
    have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
    by_cases heH : e ∈ E(H)
    · rw [facetVec_inr_of_mem G H heH, mul_zero]
      have h1 : dotLinear W (edgeEndVertex e u v) = 0 := by
        apply hvan
        refine ⟨edgeEndVertex_mem_polytopeVertices hlink, ?_⟩
        rw [subgraphEnergy_edgeEndVertex hHG hlink]; simp [heH]
      have h2 : dotLinear W (edgeEndVertex e v u) = 0 := by
        apply hvan
        refine ⟨edgeEndVertex_mem_polytopeVertices hlink.symm, ?_⟩
        rw [subgraphEnergy_edgeEndVertex hHG hlink.symm]; simp [heH]
      simp only [dotLinear_edgeEndVertex] at h1 h2
      linarith
    · rw [facetVec_inr_of_isLink hlink heH]
      have h0 : dotLinear W (edgeMidVertex e u v) = 0 := by
        apply hvan
        refine ⟨edgeMidVertex_mem_polytopeVertices hlink, ?_⟩
        rw [subgraphEnergy_edgeMidVertex hHG hlink, ite_eq_right heH]
      simp only [dotLinear_edgeMidVertex] at h0
      have hu : W (Sum.inl u) = W (Sum.inl s₀) * (if u ∈ V(H) then 1 else 0) := by
        by_cases h : u ∈ V(H)
        · simp [h, hsite_in u h]
        · simp [h, hsite_out u h]
      have hv : W (Sum.inl v) = W (Sum.inl s₀) * (if v ∈ V(H) then 1 else 0) := by
        by_cases h : v ∈ V(H)
        · simp [h, hsite_in v h]
        · simp [h, hsite_out v h]
      linarith

/-- Every connected subgraph `H ≤ G` defines a codimension-1 facet of $\mathcal{P}_G$:
the linear span of `facetVertices G H` has dimension `|V| + |E| - 1`. -/
theorem finrank_span_facetVertices [Fintype V] [Fintype E] {G H : Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hHG : H ≤ G) (hHconn : H.Connected) :
    Module.finrank ℝ (Submodule.span ℝ (facetVertices G H)) + 1 =
      Fintype.card V + Fintype.card E := by
  classical
  have hsub : Submodule.span ℝ (facetVertices G H) = LinearMap.ker (facetCovector G H) := by
    apply Subspace.dualAnnihilator_inj.1
    refine le_antisymm ?_ ?_
    · intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ ⊢
      let W : V ⊕ E → ℝ := fun i ↦ φ (Pi.single i 1)
      have hφ_eq : ∀ y : V ⊕ E → ℝ, φ y = dotLinear W y := by
        intro y
        have hy : y = ∑ i : V ⊕ E, y i • Pi.single i (1 : ℝ) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [Pi.single_eq_of_ne (Ne.symm hbj)]
          · intro h; exact absurd (Finset.mem_univ j) h
        conv_lhs => rw [hy, map_sum]
        simp only [dotLinear_apply, W, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      obtain ⟨c, hc⟩ := eq_smul_facetVec_of_vanish_on_facetVertices hE hnoIso hHG hHconn
        (fun z hz ↦ by rw [← hφ_eq]; exact hφ z (Submodule.subset_span hz))
      intro x hx
      rw [hφ_eq x, hc]
      have hcx : dotLinear (c • facetVec G H) x = c * facetCovector G H x := by
        simp only [dotLinear_apply, facetCovector, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      rw [hcx, hx, mul_zero]
    · exact Submodule.dualAnnihilator_anti (Submodule.span_le.2 fun z hz ↦ hz.2)
  rw [hsub]
  have hrange : LinearMap.range (facetCovector G H) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨s₀, hs₀⟩ := hHconn.nonempty
    refine ⟨r • siteVec s₀, ?_⟩
    rw [map_smul, smul_eq_mul, facetCovector, dotLinear_siteVec, facetVec_inl,
      ite_eq_left hs₀, mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker (facetCovector G H)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_sum] at hrn
  omega

/-- Distinct subgraphs `H₁, H₂ ≤ G` have distinct facet vectors. -/
theorem facetVec_injective {G H₁ H₂ : Graph V E}
    (h1 : H₁ ≤ G) (h2 : H₂ ≤ G) (heq : facetVec G H₁ = facetVec G H₂) : H₁ = H₂ := by
  classical
  have hV : V(H₁) = V(H₂) := by
    ext s
    have hs := congrFun heq (Sum.inl s)
    simp only [facetVec_inl] at hs
    by_cases h1s : s ∈ V(H₁) <;> by_cases h2s : s ∈ V(H₂) <;> simp_all
  have hE : E(H₁) = E(H₂) := by
    ext e
    have he := congrFun heq (Sum.inr e)
    by_cases h1e : e ∈ E(H₁) <;> by_cases h2e : e ∈ E(H₂)
    · simp [h1e, h2e]
    · exfalso
      obtain ⟨u, v, hlinkH₁⟩ := H₁.exists_isLink_of_mem_edgeSet h1e
      have hlinkG : G.IsLink e u v := hlinkH₁.mono h1
      have hu2 : u ∈ V(H₂) := hV ▸ hlinkH₁.left_mem
      have hv2 : v ∈ V(H₂) := hV ▸ hlinkH₁.right_mem
      rw [facetVec_inr_of_mem G H₁ h1e, facetVec_inr_of_isLink hlinkG h2e] at he
      simp [hu2, hv2] at he
      norm_num at he
    · exfalso
      obtain ⟨u, v, hlinkH₂⟩ := H₂.exists_isLink_of_mem_edgeSet h2e
      have hlinkG : G.IsLink e u v := hlinkH₂.mono h2
      have hu1 : u ∈ V(H₁) := hV.symm ▸ hlinkH₂.left_mem
      have hv1 : v ∈ V(H₁) := hV.symm ▸ hlinkH₂.right_mem
      rw [facetVec_inr_of_mem G H₂ h2e, facetVec_inr_of_isLink hlinkG h1e] at he
      simp [hu1, hv1] at he
    · simp [h1e, h2e]
  exact (Graph.Compatible.of_le_le h1 h2).ext hV hE

end DimensionAndHRepresentation

section ScatteringFacet

variable {V E : Type*}

/-- The $2|E|$ vertices of the scattering facet
$\mathcal{S}_G = \mathcal{P}_G \cap \mathcal{W}^{(G)}$. -/
def scatteringVertices (G : Graph V E) : Set (V ⊕ E → ℝ) :=
  {z | ∃ e u v, G.IsLink e u v ∧ z = edgeEndVertex e u v}

theorem mem_scatteringVertices_iff {G : Graph V E} {z : V ⊕ E → ℝ} :
    z ∈ scatteringVertices G ↔ ∃ e u v, G.IsLink e u v ∧ z = edgeEndVertex e u v :=
  Iff.rfl

/-- The scattering facet $\mathcal{S}_G = \mathcal{P}_G \cap \{z \mid E_G(z) = 0\}$. -/
def scatteringFacet [Fintype V] [Fintype E] (G : Graph V E) : Set (V ⊕ E → ℝ) :=
  cosmologicalPolytope G ∩ {z | subgraphEnergy G G z = 0}

theorem scatteringFacet_def [Fintype V] [Fintype E] (G : Graph V E) :
    scatteringFacet G = cosmologicalPolytope G ∩ {z | subgraphEnergy G G z = 0} := by
  unfold scatteringFacet
  rfl

@[simp]
theorem mem_scatteringFacet_iff [Fintype V] [Fintype E] {G : Graph V E} {z : V ⊕ E → ℝ} :
    z ∈ scatteringFacet G ↔ z ∈ cosmologicalPolytope G ∧ subgraphEnergy G G z = 0 :=
  Iff.rfl

theorem scatteringVertices_eq_facetVertices [Fintype V] [Fintype E] (G : Graph V E) :
    scatteringVertices G = facetVertices G G := by
  classical
  ext z
  constructor
  · rintro ⟨e, u, v, hlink, rfl⟩
    refine ⟨edgeEndVertex_mem_polytopeVertices hlink, ?_⟩
    rw [subgraphEnergy_edgeEndVertex le_rfl hlink]
    simp [hlink.edge_mem]
  · rintro ⟨⟨e, u, v, hlink, rfl | rfl⟩, h0⟩
    · rw [subgraphEnergy_edgeMidVertex le_rfl hlink, ite_eq_left hlink.edge_mem] at h0
      norm_num at h0
    · exact ⟨e, u, v, hlink, rfl⟩

theorem scatteringFacet_eq_convexHull [Fintype V] [Fintype E] (G : Graph V E) :
    scatteringFacet G = convexHull ℝ (scatteringVertices G) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzP, hz0⟩
    rw [cosmologicalPolytope, convexHull_eq] at hzP
    rcases hzP with ⟨ι, t, w, p, hw0, hw1, hp, rfl⟩
    have hzero : ∀ i ∈ t, w i ≠ 0 → p i ∈ scatteringVertices G := by
      intro i hi hwi
      have hterm_nonneg : ∀ j ∈ t, 0 ≤ w j * subgraphEnergy G G (p j) := fun j hj ↦
        mul_nonneg (hw0 j hj) (subgraphEnergy_nonneg_of_mem_polytopeVertices le_rfl (hp j hj))
      have hsum : ∑ j ∈ t, w j * subgraphEnergy G G (p j) = 0 := by
        have hcm : t.centerMass w p = ∑ j ∈ t, w j • p j := by
          simp [Finset.centerMass, hw1]
        rw [Set.mem_ofPred_eq, hcm, subgraphEnergy, map_sum] at hz0
        simpa [subgraphEnergy, map_smul, smul_eq_mul] using hz0
      have hmul0 : w i * subgraphEnergy G G (p i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum i hi
      have hE0 : subgraphEnergy G G (p i) = 0 := (mul_eq_zero.1 hmul0).resolve_left hwi
      rw [scatteringVertices_eq_facetVertices G]
      exact ⟨hp i hi, hE0⟩
    classical
    let t' := t.filter (fun i ↦ w i ≠ 0)
    have ht'_sum : ∑ i ∈ t', w i = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun i hi hni ↦ ?_
      simp only [t', Finset.mem_filter, hi, true_and, not_not] at hni
      exact hni
    have ht'_comb : t'.centerMass w p = t.centerMass w p := by
      simp only [Finset.centerMass, hw1, ht'_sum, inv_one, one_smul]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun i hi hni ↦ ?_
      simp only [t', Finset.mem_filter, hi, true_and, not_not] at hni
      simp [hni]
    rw [convexHull_eq]
    refine ⟨ι, t', w, p, fun i hi ↦ hw0 i (Finset.mem_of_mem_filter i hi), ht'_sum,
      fun i hi ↦ hzero i (Finset.mem_of_mem_filter i hi) (Finset.mem_filter.1 hi).2, ht'_comb⟩
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter ?_)
    · intro z hz
      rw [scatteringVertices_eq_facetVertices G] at hz
      exact ⟨subset_convexHull ℝ _ hz.1, hz.2⟩
    · intro x hx y hy a b _ _ _
      simp only [Set.mem_ofPred_eq, subgraphEnergy, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; ring

end ScatteringFacet

section ConcreteGraphs

/-- Helper to build a finite loopless multigraph on `V` and `E` from endpoint functions
`src dst : E → V` with `∀ e, src e ≠ dst e`. -/
def mkGraph {V E : Type*} (src dst : E → V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = src e ∧ v = dst e) ∨ (u = dst e ∧ v = src e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨src e, dst e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp]
theorem mkGraph_vertexSet {V E : Type*} (src dst : E → V) :
    V(mkGraph src dst) = Set.univ := by
  unfold mkGraph
  rfl

@[simp]
theorem mkGraph_edgeSet {V E : Type*} (src dst : E → V) :
    E(mkGraph src dst) = Set.univ := by
  unfold mkGraph
  rfl

@[simp]
theorem mkGraph_isLink {V E : Type*} (src dst : E → V) (e : E) (u v : V) :
    (mkGraph src dst).IsLink e u v ↔
      (u = src e ∧ v = dst e) ∨ (u = dst e ∧ v = src e) :=
  Iff.rfl

theorem mkGraph_loopless {V E : Type*} {src dst : E → V} (hne : ∀ e, src e ≠ dst e) :
    (mkGraph src dst).Loopless where
  not_isLoopAt e x h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne e (h1.symm.trans h2)
    · exact hne e (h2.symm.trans h1)

/-- The 2-site 1-edge line graph (`0 — 1`). -/
def lineGraph2 : Graph (Fin 2) (Fin 1) :=
  mkGraph (fun _ ↦ 0) (fun _ ↦ 1)

theorem lineGraph2_def : lineGraph2 = mkGraph (fun _ ↦ 0) (fun _ ↦ 1) := by
  unfold lineGraph2
  rfl

/-- The 3-site 2-edge line graph (`0 — 1 — 2`), featured in Appendix A (`app:InvCF`). -/
def lineGraph3 : Graph (Fin 3) (Fin 2) :=
  mkGraph ![0, 1] ![1, 2]

theorem lineGraph3_def : lineGraph3 = mkGraph ![0, 1] ![1, 2] := by
  unfold lineGraph3
  rfl

/-- The $L$-loop 2-site banana graph (`L + 1` parallel edges between `0` and `1`), featured in
Appendices B and C. -/
def bananaGraph (L : ℕ) : Graph (Fin 2) (Fin (L + 1)) :=
  mkGraph (fun _ ↦ 0) (fun _ ↦ 1)

theorem bananaGraph_def (L : ℕ) : bananaGraph L = mkGraph (fun _ ↦ 0) (fun _ ↦ 1) := by
  unfold bananaGraph
  rfl

/-- The 1-loop 3-site triangle graph ($C_3$, edges `0=(0,1)`, `1=(1,2)`, `2=(2,0)`), featured in
Appendices B and C. -/
def triangleGraph : Graph (Fin 3) (Fin 3) :=
  mkGraph ![0, 1, 2] ![1, 2, 0]

theorem triangleGraph_def : triangleGraph = mkGraph ![0, 1, 2] ![1, 2, 0] := by
  unfold triangleGraph
  rfl

/-- The 1-loop 4-site box graph ($C_4$, edges `0=(0,1)`, `1=(1,2)`, `2=(2,3)`, `3=(3,0)`). -/
def boxGraph : Graph (Fin 4) (Fin 4) :=
  mkGraph ![0, 1, 2, 3] ![1, 2, 3, 0]

theorem boxGraph_def : boxGraph = mkGraph ![0, 1, 2, 3] ![1, 2, 3, 0] := by
  unfold boxGraph
  rfl

/-- The 2-loop 4-site 5-edge graph (triangle `0-1-2` with double edge `(0,2)` and pendant `(1,3)`),
used to test nested-subgraph edge-count criteria. -/
def twoLoopBridgeGraph : Graph (Fin 4) (Fin 5) :=
  mkGraph ![0, 1, 2, 2, 1] ![1, 2, 0, 0, 3]

theorem twoLoopBridgeGraph_def :
    twoLoopBridgeGraph = mkGraph ![0, 1, 2, 2, 1] ![1, 2, 0, 0, 3] := by
  unfold twoLoopBridgeGraph
  rfl

theorem lineGraph2_loopless : lineGraph2.Loopless :=
  mkGraph_loopless (fun _ ↦ by decide)

theorem lineGraph3_loopless : lineGraph3.Loopless :=
  mkGraph_loopless (fun e ↦ by fin_cases e <;> decide)

theorem bananaGraph_loopless (L : ℕ) : (bananaGraph L).Loopless :=
  mkGraph_loopless (fun _ ↦ by decide)

theorem triangleGraph_loopless : triangleGraph.Loopless :=
  mkGraph_loopless (fun e ↦ by fin_cases e <;> decide)

theorem boxGraph_loopless : boxGraph.Loopless :=
  mkGraph_loopless (fun e ↦ by fin_cases e <;> decide)

theorem twoLoopBridgeGraph_loopless : twoLoopBridgeGraph.Loopless :=
  mkGraph_loopless (fun e ↦ by fin_cases e <;> decide)

end ConcreteGraphs

end Papers.arxiv_2112_09028
