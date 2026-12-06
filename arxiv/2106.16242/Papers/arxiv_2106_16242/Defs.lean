module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Armbruster, Jieqi Di,
   Nicholas Hanson, Nathan Shank, "On proportional network connectivity", arXiv:2106.16242 (v2),
   https://arxiv.org/abs/2106.16242. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/-!
# Proportional Network Connectivity: Definitions and Basic API

Formalizes the core definitions and foundational properties of component order proportion vertex
and edge connectivity from Section 2 and the opening of Section 4 of Ashley Armbruster, Jieqi Di,
Nicholas Hanson, and Nathan Shank, *On proportional network connectivity* (`arXiv:2106.16242v2`).

## Main declarations

- **Component order bounds**: `Papers.arxiv_2106_16242.HasComponentOrderBound`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_def`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_iff`,
  `Papers.arxiv_2106_16242.HasComponentOrderBound.of_hom_injective`,
  `Papers.arxiv_2106_16242.HasComponentOrderBound.mono_graph`,
  `Papers.arxiv_2106_16242.HasComponentOrderBound.mono_bound`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_nat_iff`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_floor_iff`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_iso_iff`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_bot`,
  `Papers.arxiv_2106_16242.hasComponentOrderBound_bot_iff`.
- **Operating and failure states**: `Papers.arxiv_2106_16242.IsOperatingState`,
  `Papers.arxiv_2106_16242.isOperatingState_def`,
  `Papers.arxiv_2106_16242.isOperatingState_iff`,
  `Papers.arxiv_2106_16242.IsFailureState`,
  `Papers.arxiv_2106_16242.isFailureState_def`,
  `Papers.arxiv_2106_16242.isFailureState_iff`,
  `Papers.arxiv_2106_16242.isFailureState_iff_not_isOperatingState`,
  `Papers.arxiv_2106_16242.isOperatingState_iff_not_isFailureState`,
  `Papers.arxiv_2106_16242.isFailureState_iso_iff`.
- **Vertex disconnecting sets and `cov`**:
  `Papers.arxiv_2106_16242.IsVertexDisconnectingSet`,
  `Papers.arxiv_2106_16242.isVertexDisconnectingSet_def`,
  `Papers.arxiv_2106_16242.isVertexDisconnectingSet_iff`,
  `Papers.arxiv_2106_16242.copvd`, `Papers.arxiv_2106_16242.copvd_def`,
  `Papers.arxiv_2106_16242.mem_copvd_iff`, `Papers.arxiv_2106_16242.cov`,
  `Papers.arxiv_2106_16242.cov_def`,
  `Papers.arxiv_2106_16242.univ_isVertexDisconnectingSet`,
  `Papers.arxiv_2106_16242.cov_le_card`,
  `Papers.arxiv_2106_16242.exists_isVertexDisconnectingSet_card_eq_cov`,
  `Papers.arxiv_2106_16242.le_cov_iff`, `Papers.arxiv_2106_16242.cov_eq_iff`,
  `Papers.arxiv_2106_16242.cov_le_card_verts`,
  `Papers.arxiv_2106_16242.IsVertexDisconnectingSet.mono_set`,
  `Papers.arxiv_2106_16242.IsVertexDisconnectingSet.mono_graph`,
  `Papers.arxiv_2106_16242.cov_mono_graph`, `Papers.arxiv_2106_16242.cov_iso_eq`,
  `Papers.arxiv_2106_16242.cov_deleteEdge_le`,
  `Papers.arxiv_2106_16242.cov_eq_zero_iff_isFailureState`.
- **Edge disconnecting sets and `coe`**:
  `Papers.arxiv_2106_16242.IsEdgeDisconnectingSet`,
  `Papers.arxiv_2106_16242.isEdgeDisconnectingSet_def`,
  `Papers.arxiv_2106_16242.isEdgeDisconnectingSet_iff`,
  `Papers.arxiv_2106_16242.coeds`, `Papers.arxiv_2106_16242.coeds_def`,
  `Papers.arxiv_2106_16242.mem_coeds_iff`, `Papers.arxiv_2106_16242.coe`,
  `Papers.arxiv_2106_16242.coe_def`,
  `Papers.arxiv_2106_16242.edgeFinset_isEdgeDisconnectingSet`,
  `Papers.arxiv_2106_16242.coe_le_card`,
  `Papers.arxiv_2106_16242.exists_isEdgeDisconnectingSet_card_eq_coe`,
  `Papers.arxiv_2106_16242.le_coe_iff`, `Papers.arxiv_2106_16242.coe_eq_iff`,
  `Papers.arxiv_2106_16242.coe_mono_graph`, `Papers.arxiv_2106_16242.coe_iso_eq`,
  `Papers.arxiv_2106_16242.coe_deleteEdge_le`,
  `Papers.arxiv_2106_16242.coe_eq_zero_iff_isFailureState`.
- **Graph classes $G(n, m)$ and extremal connectivity parameters**:
  `Papers.arxiv_2106_16242.GraphClass`, `Papers.arxiv_2106_16242.graphClass_def`,
  `Papers.arxiv_2106_16242.mem_graphClass_iff`,
  `Papers.arxiv_2106_16242.mem_graphClass_iff_ncard`,
  `Papers.arxiv_2106_16242.covMax`, `Papers.arxiv_2106_16242.covMax_def`,
  `Papers.arxiv_2106_16242.covMin`, `Papers.arxiv_2106_16242.covMin_def`,
  `Papers.arxiv_2106_16242.coeMax`, `Papers.arxiv_2106_16242.coeMax_def`,
  `Papers.arxiv_2106_16242.coeMin`, `Papers.arxiv_2106_16242.coeMin_def`,
  `Papers.arxiv_2106_16242.covMax_le_iff`, `Papers.arxiv_2106_16242.coeMax_le_iff`,
  `Papers.arxiv_2106_16242.le_covMin_iff`, `Papers.arxiv_2106_16242.le_coeMin_iff`,
  `Papers.arxiv_2106_16242.graphClass_nonempty_iff`,
  `Papers.arxiv_2106_16242.covMin_le`, `Papers.arxiv_2106_16242.exists_cov_eq_covMin`,
  `Papers.arxiv_2106_16242.le_covMax`, `Papers.arxiv_2106_16242.exists_cov_eq_covMax`,
  `Papers.arxiv_2106_16242.coeMin_le`, `Papers.arxiv_2106_16242.exists_coe_eq_coeMin`,
  `Papers.arxiv_2106_16242.le_coeMax`, `Papers.arxiv_2106_16242.exists_coe_eq_coeMax`.

## Source correspondence

- `NetworkConnectivity.tex` (`arXiv:2106.16242v2`):
  - Section 2 (lines 94–135): operating state, failure state, vertex disconnecting sets
    $\mathrm{COPVD}(G)$, component order proportion vertex connectivity $CO_v^r(G)$, edge
    disconnecting sets $\mathrm{COPED}(G)$, and component order proportion edge connectivity
    $CO_e^r(G)$.
  - Section 4 (lines 269–290): the graph family $G(n, m)$ and extremal parameters
    $CO_v^{r^+}(G(n, m))$, $CO_v^{r^-}(G(n, m))$, $CO_e^{r^+}(G(n, m))$, and
    $CO_e^{r^-}(G(n, m))$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_16242

open SimpleGraph

/-! ### 1. Component Order Bounds -/

/-- A simple graph `H` satisfies `HasComponentOrderBound H bound` if every connected component of
`H` has cardinality at most `bound`. -/
@[expose] def HasComponentOrderBound {W : Type*} (H : SimpleGraph W) (bound : ℝ) : Prop :=
  ∀ C : H.ConnectedComponent, (Nat.card C.supp : ℝ) ≤ bound

/-- Definitional expansion of `HasComponentOrderBound`. -/
lemma hasComponentOrderBound_def {W : Type*} (H : SimpleGraph W) (bound : ℝ) :
    HasComponentOrderBound H bound =
      (∀ C : H.ConnectedComponent, (Nat.card C.supp : ℝ) ≤ bound) :=
  rfl

/-- Logical characterization of `HasComponentOrderBound`. -/
@[simp, grind =]
theorem hasComponentOrderBound_iff {W : Type*} (H : SimpleGraph W) (bound : ℝ) :
    HasComponentOrderBound H bound ↔
      ∀ C : H.ConnectedComponent, (Nat.card C.supp : ℝ) ≤ bound :=
  Iff.rfl

/-- Component order bounds pull back along injective graph homomorphisms into finite graphs. -/
theorem HasComponentOrderBound.of_hom_injective {W₁ W₂ : Type*} [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {bound : ℝ}
    (h : HasComponentOrderBound H₂ bound) (φ : H₁ →g H₂) (hφ : Function.Injective φ) :
    HasComponentOrderBound H₁ bound := by
  intro C
  have hle : Nat.card C.supp ≤ Nat.card (C.map φ).supp := by
    refine Nat.card_le_card_of_injective
      (fun x ↦ ⟨φ x.1, by
        have hx : H₁.connectedComponentMk x.1 = C := x.2
        simp [← hx]⟩)
      (fun x y hxy ↦ Subtype.ext (hφ (Subtype.ext_iff.mp hxy)))
  exact (Nat.cast_le.mpr hle).trans (h (C.map φ))

/-- Component order bounds are monotone downward under subgraph inclusion on finite vertex types. -/
theorem HasComponentOrderBound.mono_graph {W : Type*} [Finite W] {H₁ H₂ : SimpleGraph W}
    {bound : ℝ} (h : HasComponentOrderBound H₂ bound) (hle : H₁ ≤ H₂) :
    HasComponentOrderBound H₁ bound :=
  h.of_hom_injective (SimpleGraph.Hom.ofLE hle) Function.injective_id

/-- Component order bounds are monotone upward in the numerical bound. -/
theorem HasComponentOrderBound.mono_bound {W : Type*} {H : SimpleGraph W} {b₁ b₂ : ℝ}
    (h : HasComponentOrderBound H b₁) (hle : b₁ ≤ b₂) :
    HasComponentOrderBound H b₂ :=
  fun C ↦ (h C).trans hle

/-- Specialization of `HasComponentOrderBound` to natural-number bounds. -/
theorem hasComponentOrderBound_nat_iff {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    HasComponentOrderBound H (k : ℝ) ↔ ∀ C : H.ConnectedComponent, Nat.card C.supp ≤ k := by
  simp only [hasComponentOrderBound_iff, Nat.cast_le]

/-- For nonnegative bounds, `HasComponentOrderBound H bound` is equivalent to bounding component
orders by `Nat.floor bound`. -/
theorem hasComponentOrderBound_floor_iff {W : Type*} (H : SimpleGraph W) {bound : ℝ}
    (hb : 0 ≤ bound) :
    HasComponentOrderBound H bound ↔ HasComponentOrderBound H (Nat.floor bound) := by
  simp only [hasComponentOrderBound_iff, Nat.cast_le, Nat.le_floor_iff hb]

/-- Graph isomorphisms preserve `HasComponentOrderBound`. -/
theorem hasComponentOrderBound_iso_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) (b : ℝ) :
    HasComponentOrderBound H₁ b ↔ HasComponentOrderBound H₂ b := by
  simp only [hasComponentOrderBound_iff]
  refine φ.connectedComponentEquiv.forall_congr fun C ↦ ?_
  rw [Nat.card_congr (C.isoEquivSupp φ)]

private lemma natCard_supp_bot {W : Type*} (v : W) :
    Nat.card ((⊥ : SimpleGraph W).connectedComponentMk v).supp = 1 := by
  have hsupp : ((⊥ : SimpleGraph W).connectedComponentMk v).supp = {v} := by
    ext u
    simp
  change ((⊥ : SimpleGraph W).connectedComponentMk v).supp.ncard = 1
  rw [hsupp, Set.ncard_singleton]

/-- The edgeless graph `⊥` satisfies `HasComponentOrderBound (⊥ : SimpleGraph W) bound` whenever
`1 ≤ bound`. -/
theorem hasComponentOrderBound_bot {W : Type*} {bound : ℝ} (hb : 1 ≤ bound) :
    HasComponentOrderBound (⊥ : SimpleGraph W) bound := by
  intro C
  refine C.ind fun v ↦ ?_
  rw [natCard_supp_bot v, Nat.cast_one]
  exact hb

/-- On a nonempty vertex type, `HasComponentOrderBound (⊥ : SimpleGraph W) bound` holds if and
only if `1 ≤ bound`. -/
theorem hasComponentOrderBound_bot_iff {W : Type*} [Nonempty W] (bound : ℝ) :
    HasComponentOrderBound (⊥ : SimpleGraph W) bound ↔ 1 ≤ bound := by
  refine ⟨fun h ↦ ?_, hasComponentOrderBound_bot⟩
  obtain ⟨v⟩ := ‹Nonempty W›
  have hv := h ((⊥ : SimpleGraph W).connectedComponentMk v)
  rwa [natCard_supp_bot v, Nat.cast_one] at hv

/-! ### 2. Operating and Failure States -/

/-- A finite graph `G` is in an *operating state* at proportion `r` if at least one connected
component of `G` has order strictly greater than `r * Fintype.card V`. -/
@[expose] def IsOperatingState {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.ConnectedComponent, r * Fintype.card V < Nat.card C.supp

/-- Definitional expansion of `IsOperatingState`. -/
lemma isOperatingState_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsOperatingState r G = (∃ C : G.ConnectedComponent, r * Fintype.card V < Nat.card C.supp) :=
  rfl

/-- Logical characterization of `IsOperatingState`. -/
@[simp, grind =]
theorem isOperatingState_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsOperatingState r G ↔ ∃ C : G.ConnectedComponent, r * Fintype.card V < Nat.card C.supp :=
  Iff.rfl

/-- A finite graph `G` is in a *failure state* at proportion `r` if every connected component of
`G` has order at most `r * Fintype.card V`. -/
@[expose] def IsFailureState {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : Prop :=
  HasComponentOrderBound G (r * Fintype.card V)

/-- Definitional expansion of `IsFailureState`. -/
lemma isFailureState_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsFailureState r G = HasComponentOrderBound G (r * Fintype.card V) :=
  rfl

/-- Logical characterization of `IsFailureState`. -/
@[simp, grind =]
theorem isFailureState_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsFailureState r G ↔ HasComponentOrderBound G (r * Fintype.card V) :=
  Iff.rfl

/-- A graph is in a failure state if and only if it is not in an operating state. -/
theorem isFailureState_iff_not_isOperatingState {V : Type*} [Fintype V] (r : ℝ)
    (G : SimpleGraph V) :
    IsFailureState r G ↔ ¬IsOperatingState r G := by
  simp only [isFailureState_iff, hasComponentOrderBound_iff, isOperatingState_iff, not_exists,
    not_lt]

/-- A graph is in an operating state if and only if it is not in a failure state. -/
theorem isOperatingState_iff_not_isFailureState {V : Type*} [Fintype V] (r : ℝ)
    (G : SimpleGraph V) :
    IsOperatingState r G ↔ ¬IsFailureState r G := by
  simp only [isOperatingState_iff, isFailureState_iff, hasComponentOrderBound_iff, not_forall,
    not_le]

/-- Graph isomorphisms preserve `IsFailureState`. -/
theorem isFailureState_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (r : ℝ) :
    IsFailureState r G₁ ↔ IsFailureState r G₂ := by
  rw [isFailureState_iff, isFailureState_iff, Fintype.card_congr φ.toEquiv]
  exact hasComponentOrderBound_iso_iff φ _

/-! ### 3. Vertex Disconnecting Sets and `cov` -/

/-- A subset `S : Finset V` of vertices is a *vertex disconnecting set* of `G` at proportion `r`
if deleting `S` leaves every connected component of order at most `r * Fintype.card V`. -/
@[expose] def IsVertexDisconnectingSet {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  HasComponentOrderBound (G.induce (Sᶜ : Set V)) (r * Fintype.card V)

/-- Definitional expansion of `IsVertexDisconnectingSet`. -/
lemma isVertexDisconnectingSet_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (S : Finset V) :
    IsVertexDisconnectingSet r G S =
      HasComponentOrderBound (G.induce (Sᶜ : Set V)) (r * Fintype.card V) :=
  rfl

/-- Logical characterization of `IsVertexDisconnectingSet`. -/
@[simp, grind =]
theorem isVertexDisconnectingSet_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (S : Finset V) :
    IsVertexDisconnectingSet r G S ↔
      HasComponentOrderBound (G.induce (Sᶜ : Set V)) (r * Fintype.card V) :=
  Iff.rfl

/-- The set `copvd r G` of all vertex disconnecting sets of `G` at proportion `r`. -/
@[expose] def copvd {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : Set (Finset V) :=
  {S | IsVertexDisconnectingSet r G S}

/-- Definitional expansion of `copvd`. -/
lemma copvd_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    copvd r G = {S | IsVertexDisconnectingSet r G S} :=
  rfl

/-- Membership characterization for `copvd`. -/
@[simp, grind =]
theorem mem_copvd_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) (S : Finset V) :
    S ∈ copvd r G ↔ IsVertexDisconnectingSet r G S :=
  Iff.rfl

/-- The component order proportion vertex connectivity `cov r G` is the minimum cardinality of a
vertex disconnecting set of `G` at proportion `r`. -/
@[expose] noncomputable def cov {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsVertexDisconnectingSet r G S ∧ S.card = k}

/-- Definitional expansion of `cov`. -/
lemma cov_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    cov r G = sInf {k : ℕ | ∃ S : Finset V, IsVertexDisconnectingSet r G S ∧ S.card = k} :=
  rfl

/-- Deleting all vertices always yields a vertex disconnecting set. -/
theorem univ_isVertexDisconnectingSet {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsVertexDisconnectingSet r G Finset.univ := by
  intro C
  obtain ⟨⟨v, hv⟩⟩ := C.exists_rep
  simp at hv

/-- Every vertex disconnecting set has cardinality at least `cov r G`. -/
theorem cov_le_card {V : Type*} [Fintype V] {r : ℝ} {G : SimpleGraph V} {S : Finset V}
    (hS : IsVertexDisconnectingSet r G S) :
    cov r G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- There always exists a vertex disconnecting set achieving `cov r G`. -/
theorem exists_isVertexDisconnectingSet_card_eq_cov {V : Type*} [Fintype V] (r : ℝ)
    (G : SimpleGraph V) :
    ∃ S : Finset V, IsVertexDisconnectingSet r G S ∧ S.card = cov r G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, IsVertexDisconnectingSet r G S ∧ S.card = k})
    ⟨Finset.univ.card, Finset.univ, univ_isVertexDisconnectingSet r G, rfl⟩

/-- Lower-bound characterization of `cov r G`. -/
theorem le_cov_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) (k : ℕ) :
    k ≤ cov r G ↔ ∀ S : Finset V, IsVertexDisconnectingSet r G S → k ≤ S.card := by
  refine ⟨fun hk S hS ↦ hk.trans (cov_le_card hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isVertexDisconnectingSet_card_eq_cov r G
  exact hcard ▸ h S hS

/-- Exact value characterization of `cov r G`. -/
theorem cov_eq_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) (k : ℕ) :
    cov r G = k ↔
      (∃ S : Finset V, IsVertexDisconnectingSet r G S ∧ S.card = k) ∧
        ∀ S : Finset V, IsVertexDisconnectingSet r G S → k ≤ S.card := by
  refine ⟨?_, fun ⟨⟨S, hS, hcard⟩, hmin⟩ ↦ le_antisymm ?_ ((le_cov_iff r G k).mpr hmin)⟩
  · rintro rfl
    exact ⟨exists_isVertexDisconnectingSet_card_eq_cov r G, fun S hS ↦ cov_le_card hS⟩
  · exact hcard ▸ cov_le_card hS

/-- The component order proportion vertex connectivity never exceeds the number of vertices. -/
theorem cov_le_card_verts {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    cov r G ≤ Fintype.card V :=
  (cov_le_card (univ_isVertexDisconnectingSet r G)).trans_eq Finset.card_univ

/-- Supersets of vertex disconnecting sets are vertex disconnecting sets. -/
theorem IsVertexDisconnectingSet.mono_set {V : Type*} [Fintype V] {r : ℝ} {G : SimpleGraph V}
    {S₁ S₂ : Finset V} (hS : IsVertexDisconnectingSet r G S₁) (hsub : S₁ ⊆ S₂) :
    IsVertexDisconnectingSet r G S₂ := by
  have hcompl : ((S₂ : Set V)ᶜ) ⊆ ((S₁ : Set V)ᶜ) := Set.compl_subset_compl.mpr hsub
  let φ : G.induce ((S₂ : Set V)ᶜ) →g G.induce ((S₁ : Set V)ᶜ) :=
    { toFun := fun x ↦ ⟨x.1, hcompl x.2⟩
      map_rel' := id }
  exact hS.of_hom_injective φ fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)

/-- Vertex disconnecting sets are preserved under passing to spanning subgraphs. -/
theorem IsVertexDisconnectingSet.mono_graph {V : Type*} [Fintype V] {r : ℝ}
    {G₁ G₂ : SimpleGraph V} {S : Finset V}
    (hS : IsVertexDisconnectingSet r G₂ S) (hle : G₁ ≤ G₂) :
    IsVertexDisconnectingSet r G₁ S :=
  HasComponentOrderBound.mono_graph hS (SimpleGraph.comap_monotone _ hle)

/-- Component order proportion vertex connectivity is monotone with respect to spanning
subgraphs. -/
theorem cov_mono_graph {V : Type*} [Fintype V] (r : ℝ) {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    cov r G₁ ≤ cov r G₂ := by
  obtain ⟨S, hS, hcard⟩ := exists_isVertexDisconnectingSet_card_eq_cov r G₂
  exact hcard ▸ cov_le_card (hS.mono_graph hle)

private lemma cov_le_cov_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (r : ℝ) :
    cov r G₁ ≤ cov r G₂ := by
  obtain ⟨S, hS, hcard⟩ := exists_isVertexDisconnectingSet_card_eq_cov r G₂
  let S' : Finset V₁ := S.map φ.symm.toEquiv.toEmbedding
  have hmem : ∀ x : V₁, x ∈ ((S' : Set V₁)ᶜ) ↔ φ x ∈ ((S : Set V₂)ᶜ) := by
    intro x
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk, S']
    constructor
    · intro hx hy
      exact hx ⟨φ x, hy, φ.left_inv x⟩
    · rintro hx ⟨y, hy, rfl⟩
      exact hx (by simp [hy])
  let ψ : G₁.induce ((S' : Set V₁)ᶜ) ≃g G₂.induce ((S : Set V₂)ᶜ) :=
    { toFun := fun x ↦ ⟨φ x.1, (hmem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, (hmem (φ.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (φ.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.right_inv y.1)
      map_rel_iff' := fun {x₁ x₂} ↦ φ.map_rel_iff }
  have hS' : IsVertexDisconnectingSet r G₁ S' := by
    rw [isVertexDisconnectingSet_iff, Fintype.card_congr φ.toEquiv,
      hasComponentOrderBound_iso_iff ψ]
    exact hS
  exact (cov_le_card hS').trans_eq ((Finset.card_map _).trans hcard)

/-- Graph isomorphisms preserve `cov`. -/
theorem cov_iso_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (r : ℝ) :
    cov r G₁ = cov r G₂ :=
  le_antisymm (cov_le_cov_of_iso φ r) (cov_le_cov_of_iso φ.symm r)

/-- Deleting a single pair `e` decreases `cov` by at most `1`. -/
theorem cov_deleteEdge_le {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) (e : Sym2 V) :
    cov r G ≤ cov r (G.deleteEdges {e}) + 1 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨S, hS, hcard⟩ :=
      exists_isVertexDisconnectingSet_card_eq_cov r (G.deleteEdges {s(u, v)})
    let S' : Finset V := insert u S
    have hsub : ((S' : Set V)ᶜ) ⊆ ((S : Set V)ᶜ) :=
      Set.compl_subset_compl.mpr (Finset.subset_insert u S)
    let φ : G.induce ((S' : Set V)ᶜ) →g (G.deleteEdges {s(u, v)}).induce ((S : Set V)ᶜ) :=
      { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
        map_rel' := by
          intro x y hadj
          rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
          refine ⟨hadj, fun heq ↦ ?_⟩
          have hu : u ∈ s(x.1, y.1) := by
            rw [Set.mem_singleton_iff.mp heq]
            simp
          rcases Sym2.mem_iff.mp hu with hux | huy
          · exact x.2 (hux ▸ Finset.mem_insert_self u S)
          · exact y.2 (huy ▸ Finset.mem_insert_self u S) }
    have hS' : IsVertexDisconnectingSet r G S' :=
      hS.of_hom_injective φ fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
    calc cov r G ≤ S'.card := cov_le_card hS'
      _ ≤ S.card + 1 := Finset.card_insert_le u S
      _ = cov r (G.deleteEdges {s(u, v)}) + 1 := by rw [hcard]

/-- Deleting the empty set of vertices is a vertex disconnecting set if and only if the graph is
in a failure state. -/
theorem isVertexDisconnectingSet_empty_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsVertexDisconnectingSet r G ∅ ↔ IsFailureState r G := by
  let ψ : G.induce (((∅ : Finset V) : Set V)ᶜ) ≃g G :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [isVertexDisconnectingSet_iff, isFailureState_iff, hasComponentOrderBound_iso_iff ψ]

/-- For `0 ≤ r * Fintype.card V`, `cov r G = 0` if and only if `G` is in a failure state. -/
theorem cov_eq_zero_iff_isFailureState {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (hr : 0 ≤ r * Fintype.card V) :
    cov r G = 0 ↔ IsFailureState r G := by
  rw [isFailureState_iff, hasComponentOrderBound_floor_iff G hr]
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨S, hS, hcard⟩ := exists_isVertexDisconnectingSet_card_eq_cov r G
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    rw [hS0, isVertexDisconnectingSet_empty_iff, isFailureState_iff,
      hasComponentOrderBound_floor_iff G hr] at hS
    exact hS
  · rw [← hasComponentOrderBound_floor_iff G hr, ← isFailureState_iff,
      ← isVertexDisconnectingSet_empty_iff] at hf
    exact Nat.eq_zero_of_le_zero ((cov_le_card hf).trans_eq Finset.card_empty)

/-! ### 4. Edge Disconnecting Sets and `coe` -/

/-- A subset `E' : Finset (Sym2 V)` of edges of `G` is an *edge disconnecting set* of `G` at
proportion `r` if deleting `E'` leaves every connected component of order at most
`r * Fintype.card V`. -/
@[expose] def IsEdgeDisconnectingSet {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (E' : Finset (Sym2 V)) : Prop :=
  (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
    HasComponentOrderBound (G.deleteEdges (E' : Set (Sym2 V))) (r * Fintype.card V)

/-- Definitional expansion of `IsEdgeDisconnectingSet`. -/
lemma isEdgeDisconnectingSet_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (E' : Finset (Sym2 V)) :
    IsEdgeDisconnectingSet r G E' =
      ((E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        HasComponentOrderBound (G.deleteEdges (E' : Set (Sym2 V))) (r * Fintype.card V)) :=
  rfl

/-- Logical characterization of `IsEdgeDisconnectingSet`. -/
@[simp, grind =]
theorem isEdgeDisconnectingSet_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (E' : Finset (Sym2 V)) :
    IsEdgeDisconnectingSet r G E' ↔
      (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        HasComponentOrderBound (G.deleteEdges (E' : Set (Sym2 V))) (r * Fintype.card V) :=
  Iff.rfl

/-- The set `coeds r G` of all edge disconnecting sets of `G` at proportion `r`. -/
@[expose] def coeds {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E' | IsEdgeDisconnectingSet r G E'}

/-- Definitional expansion of `coeds`. -/
lemma coeds_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    coeds r G = {E' | IsEdgeDisconnectingSet r G E'} :=
  rfl

/-- Membership characterization for `coeds`. -/
@[simp, grind =]
theorem mem_coeds_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (E' : Finset (Sym2 V)) :
    E' ∈ coeds r G ↔ IsEdgeDisconnectingSet r G E' :=
  Iff.rfl

/-- The component order proportion edge connectivity `coe r G` is the minimum cardinality of an
edge disconnecting set of `G` at proportion `r`. -/
@[expose] noncomputable def coe {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' ∧ E'.card = k}

/-- Definitional expansion of `coe`. -/
lemma coe_def {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    coe r G = sInf {k : ℕ | ∃ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' ∧ E'.card = k} :=
  rfl

/-- When `1 ≤ r * Fintype.card V`, deleting all edges of `G` yields an edge disconnecting set. -/
theorem edgeFinset_isEdgeDisconnectingSet {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    [Fintype G.edgeSet] (hr : 1 ≤ r * Fintype.card V) :
    IsEdgeDisconnectingSet r G G.edgeFinset := by
  rw [isEdgeDisconnectingSet_iff, SimpleGraph.coe_edgeFinset]
  refine ⟨Set.Subset.rfl, ?_⟩
  have hbot : G.deleteEdges G.edgeSet = ⊥ := SimpleGraph.deleteEdges_eq_bot.mpr Set.Subset.rfl
  rw [hbot]
  exact hasComponentOrderBound_bot hr

/-- Every edge disconnecting set has cardinality at least `coe r G`. -/
theorem coe_le_card {V : Type*} [Fintype V] {r : ℝ} {G : SimpleGraph V} {E' : Finset (Sym2 V)}
    (hE' : IsEdgeDisconnectingSet r G E') :
    coe r G ≤ E'.card :=
  Nat.sInf_le ⟨E', hE', rfl⟩

/-- When `1 ≤ r * Fintype.card V`, there exists an edge disconnecting set achieving `coe r G`. -/
theorem exists_isEdgeDisconnectingSet_card_eq_coe {V : Type*} [Fintype V] (r : ℝ)
    (G : SimpleGraph V) (hr : 1 ≤ r * Fintype.card V) :
    ∃ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' ∧ E'.card = coe r G := by
  classical
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' ∧ E'.card = k})
    ⟨G.edgeFinset.card, G.edgeFinset, edgeFinset_isEdgeDisconnectingSet r G hr, rfl⟩

/-- Lower-bound characterization of `coe r G` when `1 ≤ r * Fintype.card V`. -/
theorem le_coe_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (hr : 1 ≤ r * Fintype.card V) (k : ℕ) :
    k ≤ coe r G ↔ ∀ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' → k ≤ E'.card := by
  refine ⟨fun hk E' hE' ↦ hk.trans (coe_le_card hE'), fun h ↦ ?_⟩
  obtain ⟨E', hE', hcard⟩ := exists_isEdgeDisconnectingSet_card_eq_coe r G hr
  exact hcard ▸ h E' hE'

/-- Exact value characterization of `coe r G` when `1 ≤ r * Fintype.card V`. -/
theorem coe_eq_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (hr : 1 ≤ r * Fintype.card V) (k : ℕ) :
    coe r G = k ↔
      (∃ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' ∧ E'.card = k) ∧
        ∀ E' : Finset (Sym2 V), IsEdgeDisconnectingSet r G E' → k ≤ E'.card := by
  refine ⟨?_, fun ⟨⟨E', hE', hcard⟩, hmin⟩ ↦ le_antisymm ?_ ((le_coe_iff r G hr k).mpr hmin)⟩
  · rintro rfl
    exact ⟨exists_isEdgeDisconnectingSet_card_eq_coe r G hr, fun E' hE' ↦ coe_le_card hE'⟩
  · exact hcard ▸ coe_le_card hE'

/-- When `1 ≤ r * Fintype.card V`, `coe r` is monotone with respect to spanning subgraphs. -/
theorem coe_mono_graph {V : Type*} [Fintype V] (r : ℝ) {G₁ G₂ : SimpleGraph V}
    (hr : 1 ≤ r * Fintype.card V) (hle : G₁ ≤ G₂) :
    coe r G₁ ≤ coe r G₂ := by
  classical
  obtain ⟨E₂, ⟨_, hbound⟩, hcard⟩ := exists_isEdgeDisconnectingSet_card_eq_coe r G₂ hr
  let E₁ : Finset (Sym2 V) := E₂.filter (· ∈ G₁.edgeSet)
  have hsub : (E₁ : Set (Sym2 V)) ⊆ G₁.edgeSet := by
    intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, E₁] at he
    exact he.2
  have hdel : G₁.deleteEdges (E₁ : Set (Sym2 V)) ≤ G₂.deleteEdges (E₂ : Set (Sym2 V)) := by
    intro u v hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
    refine ⟨hle hadj.1, fun he₂ ↦ hadj.2 ?_⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, E₁]
    exact ⟨he₂, hadj.1⟩
  have hE₁ : IsEdgeDisconnectingSet r G₁ E₁ := ⟨hsub, hbound.mono_graph hdel⟩
  exact (coe_le_card hE₁).trans ((Finset.card_filter_le E₂ _).trans_eq hcard)

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y hxy
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, hf.eq_iff] at hxy ⊢
      exact hxy

private lemma exists_edgeDisconnectingSet_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (r : ℝ) (k : ℕ) :
    (∃ E₂ : Finset (Sym2 V₂), IsEdgeDisconnectingSet r G₂ E₂ ∧ E₂.card = k) →
      (∃ E₁ : Finset (Sym2 V₁), IsEdgeDisconnectingSet r G₁ E₁ ∧ E₁.card = k) := by
  rintro ⟨E₂, hE₂, hcard⟩
  let f : Sym2 V₂ ↪ Sym2 V₁ := ⟨Sym2.map φ.symm, sym2_map_injective φ.symm.injective⟩
  let E₁ : Finset (Sym2 V₁) := E₂.map f
  have hsub : (E₁ : Set (Sym2 V₁)) ⊆ G₁.edgeSet := by
    intro e he
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk,
      E₁, f] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ u v =>
      simpa [Sym2.map_mk] using φ.symm.map_rel_iff.mpr (hE₂.1 he')
  let ψ : G₁.deleteEdges (E₁ : Set (Sym2 V₁)) ≃g G₂.deleteEdges (E₂ : Set (Sym2 V₂)) :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.deleteEdges_adj]
        change G₂.Adj (φ u) (φ v) ∧ s(φ u, φ v) ∉ (E₂ : Set (Sym2 V₂)) ↔
          G₁.Adj u v ∧ s(u, v) ∉ (E₁ : Set (Sym2 V₁))
        rw [φ.map_rel_iff, Finset.mem_coe, Finset.mem_coe, Finset.mem_map]
        refine and_congr_right fun _ ↦ not_congr ?_
        constructor
        · intro huv
          exact ⟨s(φ u, φ v), huv, by simp [f, Sym2.map_mk]⟩
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hmap : Sym2.map φ (f s(a, b)) = Sym2.map φ s(u, v) :=
              congrArg (Sym2.map φ) heq
            simp only [f, Function.Embedding.coeFn_mk, Sym2.map_mk,
              RelIso.apply_symm_apply] at hmap
            exact hmap ▸ he' }
  refine ⟨E₁, ⟨hsub, ?_⟩, (Finset.card_map f).trans hcard⟩
  rw [Fintype.card_congr φ.toEquiv, hasComponentOrderBound_iso_iff ψ]
  exact hE₂.2

/-- Graph isomorphisms preserve `coe`. -/
theorem coe_iso_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (r : ℝ) :
    coe r G₁ = coe r G₂ := by
  rw [coe_def, coe_def]
  congr 1
  ext k
  exact ⟨exists_edgeDisconnectingSet_of_iso φ.symm r k, exists_edgeDisconnectingSet_of_iso φ r k⟩

/-- When `1 ≤ r * Fintype.card V`, deleting an edge `e ∈ G.edgeSet` decreases `coe` by at most
`1`. -/
theorem coe_deleteEdge_le {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) (e : Sym2 V)
    (hr : 1 ≤ r * Fintype.card V) (he : e ∈ G.edgeSet) :
    coe r G ≤ coe r (G.deleteEdges {e}) + 1 := by
  classical
  obtain ⟨E', ⟨hsub, hbound⟩, hcard⟩ :=
    exists_isEdgeDisconnectingSet_card_eq_coe r (G.deleteEdges {e}) hr
  let E'' : Finset (Sym2 V) := insert e E'
  have hsub'' : (E'' : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, E''] at hx
    rcases hx with rfl | hx'
    · exact he
    · exact (SimpleGraph.edgeSet_deleteEdges {e} ▸ hsub hx').1
  have hdel : G.deleteEdges (E'' : Set (Sym2 V)) = (G.deleteEdges {e}).deleteEdges E' := by
    rw [SimpleGraph.deleteEdges_deleteEdges]
    simp [E'']
  have hE'' : IsEdgeDisconnectingSet r G E'' := ⟨hsub'', hdel ▸ hbound⟩
  calc coe r G ≤ E''.card := coe_le_card hE''
    _ ≤ E'.card + 1 := Finset.card_insert_le e E'
    _ = coe r (G.deleteEdges {e}) + 1 := by rw [hcard]

/-- Deleting the empty set of edges is an edge disconnecting set if and only if the graph is in a
failure state. -/
theorem isEdgeDisconnectingSet_empty_iff {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V) :
    IsEdgeDisconnectingSet r G ∅ ↔ IsFailureState r G := by
  simp [isEdgeDisconnectingSet_iff, isFailureState_iff]

/-- For `1 ≤ r * Fintype.card V`, `coe r G = 0` if and only if `G` is in a failure state. -/
theorem coe_eq_zero_iff_isFailureState {V : Type*} [Fintype V] (r : ℝ) (G : SimpleGraph V)
    (hr : 1 ≤ r * Fintype.card V) :
    coe r G = 0 ↔ IsFailureState r G := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨E', hE', hcard⟩ := exists_isEdgeDisconnectingSet_card_eq_coe r G hr
    have hE'0 : E' = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    rwa [hE'0, isEdgeDisconnectingSet_empty_iff] at hE'
  · exact Nat.eq_zero_of_le_zero
      ((coe_le_card ((isEdgeDisconnectingSet_empty_iff r G).mpr hf)).trans_eq Finset.card_empty)

/-! ### 5. Graph Classes `G(n, m)` and Extremal Connectivity Functions -/

/-- The class `GraphClass n m` (denoted $G(n, m)$) of simple graphs on `Fin n` with `m` edges. -/
@[expose] noncomputable def GraphClass (n m : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | let _ := Classical.decRel G.Adj; G.edgeFinset.card = m}

/-- Definitional expansion of `GraphClass`. -/
lemma graphClass_def (n m : ℕ) :
    GraphClass n m = {G | let _ := Classical.decRel G.Adj; G.edgeFinset.card = m} :=
  rfl

/-- Membership characterization for `GraphClass`. -/
@[simp, grind =]
theorem mem_graphClass_iff (n m : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    G ∈ GraphClass n m ↔ G.edgeFinset.card = m := by
  rw [graphClass_def, Set.mem_ofPred_eq]
  dsimp only
  have hinst :
      @SimpleGraph.fintypeEdgeSet (Fin n) G _ (Classical.decRel G.Adj) = ‹Fintype G.edgeSet› :=
    Subsingleton.elim _ _
  rw [hinst]

/-- Membership characterization for `GraphClass` in terms of `Set.ncard`. -/
theorem mem_graphClass_iff_ncard (n m : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ GraphClass n m ↔ G.edgeSet.ncard = m := by
  classical
  rw [mem_graphClass_iff, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- Maximum component order proportion vertex connectivity over `GraphClass n m`. -/
@[expose] noncomputable def covMax (r : ℝ) (n m : ℕ) : ℕ :=
  sSup ((cov r) '' GraphClass n m)

/-- Definitional expansion of `covMax`. -/
lemma covMax_def (r : ℝ) (n m : ℕ) :
    covMax r n m = sSup ((cov r) '' GraphClass n m) :=
  rfl

/-- Minimum component order proportion vertex connectivity over `GraphClass n m`. -/
@[expose] noncomputable def covMin (r : ℝ) (n m : ℕ) : ℕ :=
  sInf ((cov r) '' GraphClass n m)

/-- Definitional expansion of `covMin`. -/
lemma covMin_def (r : ℝ) (n m : ℕ) :
    covMin r n m = sInf ((cov r) '' GraphClass n m) :=
  rfl

/-- Maximum component order proportion edge connectivity over `GraphClass n m`. -/
@[expose] noncomputable def coeMax (r : ℝ) (n m : ℕ) : ℕ :=
  sSup ((coe r) '' GraphClass n m)

/-- Definitional expansion of `coeMax`. -/
lemma coeMax_def (r : ℝ) (n m : ℕ) :
    coeMax r n m = sSup ((coe r) '' GraphClass n m) :=
  rfl

/-- Minimum component order proportion edge connectivity over `GraphClass n m`. -/
@[expose] noncomputable def coeMin (r : ℝ) (n m : ℕ) : ℕ :=
  sInf ((coe r) '' GraphClass n m)

/-- Definitional expansion of `coeMin`. -/
lemma coeMin_def (r : ℝ) (n m : ℕ) :
    coeMin r n m = sInf ((coe r) '' GraphClass n m) :=
  rfl

private lemma bddAbove_image_cov (r : ℝ) (n m : ℕ) :
    BddAbove ((cov r) '' GraphClass n m) :=
  ⟨n, by rintro _ ⟨G, _, rfl⟩; simpa using cov_le_card_verts r G⟩

private lemma bddAbove_image_coe (r : ℝ) (n m : ℕ) :
    BddAbove ((coe r) '' GraphClass n m) := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, rfl⟩
  by_cases hne : ∃ E' : Finset (Sym2 (Fin n)), IsEdgeDisconnectingSet r G E'
  · obtain ⟨E', hE'⟩ := hne
    exact (coe_le_card hE').trans (Finset.card_le_univ E')
  · have hempty :
        {k : ℕ | ∃ E' : Finset (Sym2 (Fin n)),
          IsEdgeDisconnectingSet r G E' ∧ E'.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro E' hE' _
      exact hne ⟨E', hE'⟩
    rw [coe_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Upper-bound characterization of `covMax`. -/
@[simp]
theorem covMax_le_iff (r : ℝ) (n m k : ℕ) :
    covMax r n m ≤ k ↔ ∀ G ∈ GraphClass n m, cov r G ≤ k := by
  by_cases hne : (GraphClass n m).Nonempty
  · have himg : ((cov r) '' GraphClass n m).Nonempty :=
      ⟨cov r hne.some, hne.some, hne.some_mem, rfl⟩
    rw [covMax_def, csSup_le_iff (bddAbove_image_cov r n m) himg]
    simp
  · have hempty : GraphClass n m = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [covMax_def, hempty]

/-- Upper-bound characterization of `coeMax`. -/
@[simp]
theorem coeMax_le_iff (r : ℝ) (n m k : ℕ) :
    coeMax r n m ≤ k ↔ ∀ G ∈ GraphClass n m, coe r G ≤ k := by
  by_cases hne : (GraphClass n m).Nonempty
  · have himg : ((coe r) '' GraphClass n m).Nonempty :=
      ⟨coe r hne.some, hne.some, hne.some_mem, rfl⟩
    rw [coeMax_def, csSup_le_iff (bddAbove_image_coe r n m) himg]
    simp
  · have hempty : GraphClass n m = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [coeMax_def, hempty]

/-- The class `GraphClass n m` is nonempty if and only if `m ≤ Nat.choose n 2`. -/
theorem graphClass_nonempty_iff (n m : ℕ) :
    (GraphClass n m).Nonempty ↔ m ≤ Nat.choose n 2 := by
  classical
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨G, hG⟩
    rw [mem_graphClass_iff] at hG
    simpa [hG] using SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
  · have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    obtain ⟨E', hsub, hcard⟩ := Finset.exists_subset_card_eq (hm.trans_eq htop.symm)
    refine ⟨SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n))), ?_⟩
    rw [mem_graphClass_iff_ncard, SimpleGraph.edgeSet_fromEdgeSet]
    have hdisj : Disjoint (E' : Set (Sym2 (Fin n))) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he hdiag
      exact SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub he) hdiag
    rw [hdisj.sdiff_eq_left, Set.ncard_coe_finset, hcard]

/-- Lower-bound characterization of `covMin` when `m ≤ Nat.choose n 2`. -/
theorem le_covMin_iff (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) (k : ℕ) :
    k ≤ covMin r n m ↔ ∀ G ∈ GraphClass n m, k ≤ cov r G := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((cov r) '' GraphClass n m).Nonempty := ⟨cov r G₀, G₀, hG₀, rfl⟩
  rw [covMin_def, le_csInf_iff (OrderBot.bddBelow _) himg]
  simp

/-- Lower-bound characterization of `coeMin` when `m ≤ Nat.choose n 2`. -/
theorem le_coeMin_iff (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) (k : ℕ) :
    k ≤ coeMin r n m ↔ ∀ G ∈ GraphClass n m, k ≤ coe r G := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((coe r) '' GraphClass n m).Nonempty := ⟨coe r G₀, G₀, hG₀, rfl⟩
  rw [coeMin_def, le_csInf_iff (OrderBot.bddBelow _) himg]
  simp

/-- Every graph `G ∈ GraphClass n m` satisfies `covMin r n m ≤ cov r G`. -/
theorem covMin_le {r : ℝ} {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ GraphClass n m) :
    covMin r n m ≤ cov r G :=
  Nat.sInf_le ⟨G, hG, rfl⟩

/-- When `m ≤ Nat.choose n 2`, some graph in `GraphClass n m` achieves `covMin r n m`. -/
theorem exists_cov_eq_covMin (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) :
    ∃ G ∈ GraphClass n m, cov r G = covMin r n m := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((cov r) '' GraphClass n m).Nonempty := ⟨cov r G₀, G₀, hG₀, rfl⟩
  obtain ⟨G, hG, hEq⟩ := Nat.sInf_mem himg
  exact ⟨G, hG, hEq⟩

/-- Every graph `G ∈ GraphClass n m` satisfies `cov r G ≤ covMax r n m`. -/
theorem le_covMax {r : ℝ} {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ GraphClass n m) :
    cov r G ≤ covMax r n m := by
  rw [covMax_def]
  exact le_csSup (bddAbove_image_cov r n m) ⟨G, hG, rfl⟩

/-- When `m ≤ Nat.choose n 2`, some graph in `GraphClass n m` achieves `covMax r n m`. -/
theorem exists_cov_eq_covMax (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) :
    ∃ G ∈ GraphClass n m, cov r G = covMax r n m := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((cov r) '' GraphClass n m).Nonempty := ⟨cov r G₀, G₀, hG₀, rfl⟩
  obtain ⟨G, hG, hEq⟩ := Nat.sSup_mem himg (bddAbove_image_cov r n m)
  exact ⟨G, hG, hEq⟩

/-- Every graph `G ∈ GraphClass n m` satisfies `coeMin r n m ≤ coe r G`. -/
theorem coeMin_le {r : ℝ} {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ GraphClass n m) :
    coeMin r n m ≤ coe r G :=
  Nat.sInf_le ⟨G, hG, rfl⟩

/-- When `m ≤ Nat.choose n 2`, some graph in `GraphClass n m` achieves `coeMin r n m`. -/
theorem exists_coe_eq_coeMin (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) :
    ∃ G ∈ GraphClass n m, coe r G = coeMin r n m := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((coe r) '' GraphClass n m).Nonempty := ⟨coe r G₀, G₀, hG₀, rfl⟩
  obtain ⟨G, hG, hEq⟩ := Nat.sInf_mem himg
  exact ⟨G, hG, hEq⟩

/-- Every graph `G ∈ GraphClass n m` satisfies `coe r G ≤ coeMax r n m`. -/
theorem le_coeMax {r : ℝ} {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ GraphClass n m) :
    coe r G ≤ coeMax r n m := by
  rw [coeMax_def]
  exact le_csSup (bddAbove_image_coe r n m) ⟨G, hG, rfl⟩

/-- When `m ≤ Nat.choose n 2`, some graph in `GraphClass n m` achieves `coeMax r n m`. -/
theorem exists_coe_eq_coeMax (r : ℝ) (n m : ℕ) (hm : m ≤ Nat.choose n 2) :
    ∃ G ∈ GraphClass n m, coe r G = coeMax r n m := by
  obtain ⟨G₀, hG₀⟩ := (graphClass_nonempty_iff n m).mpr hm
  have himg : ((coe r) '' GraphClass n m).Nonempty := ⟨coe r G₀, G₀, hG₀, rfl⟩
  obtain ⟨G, hG, hEq⟩ := Nat.sSup_mem himg (bddAbove_image_coe r n m)
  exact ⟨G, hG, hEq⟩

end Papers.arxiv_2106_16242
