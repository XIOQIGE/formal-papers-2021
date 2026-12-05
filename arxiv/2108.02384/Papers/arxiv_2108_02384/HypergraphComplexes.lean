module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.List.TFAE
public import PaperLib.Combinatorics.Hypergraph.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Hypergraphs, Associated Simplicial Complexes, and Hypergraph Morphisms

This module formalizes hypergraphs with finite nonempty hyperedges on an ambient vertex type `V`,
their bridges to set-based undirected hypergraphs (`Hypergraph V`) and pre-abstract simplicial
complexes (`PreAbstractSimplicialComplex V`), the associated simplicial complex $\Delta\mathcal{H}$
and lower-associated simplicial complex $\delta\mathcal{H}$ with their Galois adjunctions and
explicit simplex descriptions, and morphisms of hypergraphs with their induced simplicial maps
$\delta\varphi$ and $\Delta\varphi$.

## Main declarations

- **Hypergraphs, complete lattice, and bridges**: `FinHypergraph`, `FinHypergraph.ofFinset`,
  `FinHypergraph.singleton`, `FinHypergraph.toHypergraph`,
  `FinHypergraph.equivSpanningNonemptyHypergraph`, `FinHypergraph.IsNHyperedge`,
  `FinHypergraph.hyperedgeDim`, `FinHypergraph.card_eq_hyperedgeDim_add_one`,
  `FinHypergraph.isNHyperedge_iff_hyperedgeDim`, `FinHypergraph.ofPreComplex`,
  `FinHypergraph.ofPreComplexOrderEmb`, `FinHypergraph.IsSimplicialComplex`,
  `FinHypergraph.IsSimplicialComplex.toPreAbstractSimplicialComplex`,
  `FinHypergraph.isSimplicialComplex_iff_exists_preAbstractSimplicialComplex`.
- **Associated and lower-associated simplicial complexes**: `FinHypergraph.upperComplex`,
  `FinHypergraph.self_le_upperComplex`, `FinHypergraph.upperComplex_le_iff`,
  `FinHypergraph.simplexComplex`, `FinHypergraph.upperComplex_singleton`,
  `FinHypergraph.coe_simplexComplex_eq_orderEmbOfFin_image`, `FinHypergraph.upperComplex_mono`,
  `FinHypergraph.mem_upperComplex_iff`, `FinHypergraph.upperComplex_eq_sSup_image`,
  `FinHypergraph.upperComplex_eq_biSup`, `FinHypergraph.coe_upperComplex_eq_biUnion`,
  `FinHypergraph.lowerComplex`, `FinHypergraph.lowerComplex_le_self`,
  `FinHypergraph.le_lowerComplex_iff`, `FinHypergraph.lowerComplex_mono`,
  `FinHypergraph.mem_lowerComplex_iff`, `FinHypergraph.coe_lowerComplex_eq_sep`,
  `FinHypergraph.coe_lowerComplex_eq_setOf_exists`,
  `FinHypergraph.lowerComplex_le_and_le_upperComplex`,
  `FinHypergraph.upperComplex_ofPreComplex`, `FinHypergraph.lowerComplex_ofPreComplex`,
  `FinHypergraph.lowerComplex_eq_self_iff`, `FinHypergraph.upperComplex_eq_self_iff`,
  `FinHypergraph.lowerComplex_or_upperComplex_eq_self_tfae`.
- **Morphisms of hypergraphs and induced simplicial maps**: `FinHypergraph.Hom`,
  `FinHypergraph.Hom.id`, `FinHypergraph.Hom.comp`, `FinHypergraph.Hom.inclusion`,
  `FinHypergraph.Hom.ofSimplicialMap`, `FinHypergraph.Hom.toSimplicialMap`,
  `FinHypergraph.Hom.lowerSimplicialMap`, `FinHypergraph.Hom.upperSimplicialMap`,
  `FinHypergraph.Hom.upperSimplicialMap_image_eq`, `FinHypergraph.Hom.lowerSimplicialMap_image_eq`,
  `FinHypergraph.Hom.upperSimplicialMap_comp_inclusion`,
  `FinHypergraph.Hom.inclusion_comp_lowerSimplicialMap`.

## Source correspondence

Coverage of Section 2.1 (`lines 290–457`) and Section 2.3 (`lines 644–689`) of
`main.tex` (`arXiv:2108.02384v1`):
- Hyperedges and dimension (`lines 295–312`, `\label{def-rev00}`): `FinHypergraph.IsNHyperedge`,
  `FinHypergraph.hyperedgeDim`, `FinHypergraph.card_eq_hyperedgeDim_add_one`,
  `FinHypergraph.isNHyperedge_iff_hyperedgeDim`.
- Hypergraphs, simplicial complexes, and embedding (`lines 315–330`, `\label{def-rev0}`,
  `\label{def-rev1}`): `FinHypergraph`, `FinHypergraph.equivSpanningNonemptyHypergraph`,
  `FinHypergraph.ofPreComplex`, `FinHypergraph.ofPreComplexOrderEmb`,
  `FinHypergraph.IsSimplicialComplex`,
  `FinHypergraph.isSimplicialComplex_iff_exists_preAbstractSimplicialComplex`.
- Associated simplicial complex $\Delta\mathcal{H}$ and $\Delta\sigma$ (`lines 334–383`,
  `\label{def-rev2}`, `\label{le-rev2.1}`, `\label{eq-md1}`, `\label{le-rev2.2}`, `\label{le-2.cc}`,
  `\label{e10}`): `FinHypergraph.upperComplex`, `FinHypergraph.self_le_upperComplex`,
  `FinHypergraph.upperComplex_le_iff`, `FinHypergraph.simplexComplex`,
  `FinHypergraph.upperComplex_singleton`, `FinHypergraph.coe_simplexComplex_eq_orderEmbOfFin_image`,
  `FinHypergraph.upperComplex_mono`, `FinHypergraph.mem_upperComplex_iff`,
  `FinHypergraph.upperComplex_eq_sSup_image`, `FinHypergraph.coe_upperComplex_eq_biUnion`.
- Lower-associated simplicial complex $\delta\mathcal{H}$ and sandwich characterization
  (`lines 385–456`, `\label{def-rev2.3}`, `\label{le-2.dd}`, `\label{e11}`, `\label{pr-2.ee}`,
  `\label{e1}`): `FinHypergraph.lowerComplex`, `FinHypergraph.lowerComplex_le_self`,
  `FinHypergraph.le_lowerComplex_iff`, `FinHypergraph.mem_lowerComplex_iff`,
  `FinHypergraph.coe_lowerComplex_eq_sep`, `FinHypergraph.coe_lowerComplex_eq_setOf_exists`,
  `FinHypergraph.lowerComplex_le_and_le_upperComplex`, `FinHypergraph.lowerComplex_eq_self_iff`,
  `FinHypergraph.upperComplex_eq_self_iff`,
  `FinHypergraph.lowerComplex_or_upperComplex_eq_self_tfae`.
- Morphisms of hypergraphs and induced simplicial maps (`lines 644–688`, `\label{eq-zxs}`,
  `\label{le-bvc}`): `FinHypergraph.Hom`, `FinHypergraph.Hom.exists_isNHyperedge_image`,
  `FinHypergraph.Hom.lowerSimplicialMap`, `FinHypergraph.Hom.upperSimplicialMap`,
  `FinHypergraph.Hom.upperSimplicialMap_image_eq`, `FinHypergraph.Hom.lowerSimplicialMap_image_eq`,
  `FinHypergraph.Hom.upperSimplicialMap_comp_inclusion`,
  `FinHypergraph.Hom.inclusion_comp_lowerSimplicialMap`.

-/

@[expose] public section

namespace Papers.arxiv_2108_02384

universe u v w

/-- A *hypergraph* on a vertex type `V` with finite nonempty hyperedges: a collection of nonempty
finite subsets (`Finset V`) of `V`. -/
@[ext]
structure FinHypergraph (V : Type u) where
  /-- The collection of hyperedges of the hypergraph as finite subsets of `V`. -/
  edges : Set (Finset V)
  /-- Every hyperedge of the hypergraph is nonempty. -/
  nonempty_of_mem : ∀ ⦃σ : Finset V⦄, σ ∈ edges → σ.Nonempty

namespace FinHypergraph

section Basic
variable {V : Type u}

/-- `FinHypergraph V` is a `SetLike` collection of finite vertex subsets `Finset V`. -/
instance instSetLike : SetLike (FinHypergraph V) (Finset V) where
  coe H := H.edges
  coe_injective _ _ h := FinHypergraph.ext h

@[simp] theorem mem_edges_iff {H : FinHypergraph V} {σ : Finset V} : σ ∈ H.edges ↔ σ ∈ H := Iff.rfl
@[simp] theorem coe_mk (S : Set (Finset V)) (hS : ∀ ⦃σ : Finset V⦄, σ ∈ S → σ.Nonempty) :
    ((⟨S, hS⟩ : FinHypergraph V) : Set (Finset V)) = S := rfl
/-- Every hyperedge `σ ∈ H` is nonempty. -/
theorem nonempty_of_mem_hypergraph {H : FinHypergraph V} {σ : Finset V} (hσ : σ ∈ H) :
    σ.Nonempty := H.nonempty_of_mem hσ
/-- The empty finset is never a hyperedge of a `FinHypergraph`. -/
@[simp] theorem empty_notMem (H : FinHypergraph V) : (∅ : Finset V) ∉ H :=
  fun h ↦ (H.nonempty_of_mem h).ne_empty rfl

/-- Hypergraphs on `V` are partially ordered by hyperedge inclusion `∀ ⦃σ⦄, σ ∈ H → σ ∈ H'`. -/
instance instPartialOrder : PartialOrder (FinHypergraph V) :=
  PartialOrder.ofSetLike (FinHypergraph V)
/-- Hyperedge inclusion characterization of `H ≤ H'`. -/
theorem le_def {H H' : FinHypergraph V} : H ≤ H' ↔ ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ H' := Iff.rfl

/-- The empty hypergraph on `V`, having no hyperedges. -/
instance instBot : Bot (FinHypergraph V) where
  bot := { edges := ∅, nonempty_of_mem := fun _ h ↦ h.elim }
/-- The complete hypergraph on `V`, containing every nonempty finite subset of `V`. -/
instance instTop : Top (FinHypergraph V) where
  top := { edges := {σ | σ.Nonempty}, nonempty_of_mem := fun _ h ↦ h }
/-- Binary union of two hypergraphs on `V`. -/
instance instMax : Max (FinHypergraph V) where
  max H H' :=
    { edges := H.edges ∪ H'.edges
      nonempty_of_mem := fun _ h ↦ h.elim (H.nonempty_of_mem ·) (H'.nonempty_of_mem ·) }
/-- Binary intersection of two hypergraphs on `V`. -/
instance instMin : Min (FinHypergraph V) where
  min H H' := { edges := H.edges ∩ H'.edges, nonempty_of_mem := fun _ h ↦ H.nonempty_of_mem h.1 }
/-- Arbitrary supremum (hyperedge union) of a family of hypergraphs on `V`. -/
instance instSupSet : SupSet (FinHypergraph V) where
  sSup S :=
    { edges := ⋃ H ∈ S, H.edges
      nonempty_of_mem := fun _ h ↦ by
        obtain ⟨H, _, hσ⟩ := Set.mem_iUnion₂.mp h; exact H.nonempty_of_mem hσ }
/-- Arbitrary infimum of a family of hypergraphs on `V` (intersected with nonempty finsets). -/
instance instInfSet : InfSet (FinHypergraph V) where
  sInf S := { edges := (⋂ H ∈ S, H.edges) ∩ {σ | σ.Nonempty}, nonempty_of_mem := fun _ h ↦ h.2 }
/-- `FinHypergraph V` forms a complete join-semilattice under hyperedge union. -/
instance instCompleteSemilatticeSup : CompleteSemilatticeSup (FinHypergraph V) where
  isLUB_sSup _ := .of_image SetLike.coe_subset_coe isLUB_biSup
/-- `FinHypergraph V` forms a complete meet-semilattice under hyperedge intersection. -/
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (FinHypergraph V) where
  isGLB_sInf _ :=
    ⟨fun _ hH ↦ Set.inter_subset_left.trans (Set.biInter_subset_of_mem hH),
      fun H hH _ hσ ↦ ⟨Set.mem_iInter₂.mpr fun _ hH' ↦ hH hH' hσ, H.nonempty_of_mem hσ⟩⟩
/-- `FinHypergraph V` forms a complete lattice ordered by hyperedge inclusion. -/
instance instCompleteLattice : CompleteLattice (FinHypergraph V) where
  sup := max; le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset; inf := min; inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right; le_inf _ _ _ := Set.subset_inter
  le_top H _ hσ := H.nonempty_of_mem hσ; bot_le _ _ hσ := hσ.elim

@[simp] theorem notMem_bot (σ : Finset V) : σ ∉ (⊥ : FinHypergraph V) := id
@[simp, grind =] theorem mem_top_iff {σ : Finset V} : σ ∈ (⊤ : FinHypergraph V) ↔ σ.Nonempty :=
  Iff.rfl
@[simp, grind =] theorem mem_sup_iff {H H' : FinHypergraph V} {σ : Finset V} :
    σ ∈ H ⊔ H' ↔ σ ∈ H ∨ σ ∈ H' := Iff.rfl
@[simp, grind =] theorem mem_inf_iff {H H' : FinHypergraph V} {σ : Finset V} :
    σ ∈ H ⊓ H' ↔ σ ∈ H ∧ σ ∈ H' := Iff.rfl
@[simp, grind =] theorem mem_sSup_iff {S : Set (FinHypergraph V)} {σ : Finset V} :
    σ ∈ sSup S ↔ ∃ H ∈ S, σ ∈ H := by
  change σ ∈ ⋃ H ∈ S, H.edges ↔ ∃ H ∈ S, σ ∈ H; simp
@[simp, grind =] theorem mem_iSup_iff {ι : Sort*} {f : ι → FinHypergraph V} {σ : Finset V} :
    σ ∈ ⨆ i, f i ↔ ∃ i, σ ∈ f i := by rw [iSup, mem_sSup_iff]; simp
@[simp, grind =] theorem mem_sInf_iff {S : Set (FinHypergraph V)} {σ : Finset V} :
    σ ∈ sInf S ↔ (∀ H ∈ S, σ ∈ H) ∧ σ.Nonempty := by
  change σ ∈ (⋂ H ∈ S, H.edges) ∩ {τ | τ.Nonempty} ↔ (∀ H ∈ S, σ ∈ H) ∧ σ.Nonempty
  rw [Set.mem_inter_iff, Set.mem_iInter₂]; rfl
@[simp, grind =] theorem mem_iInf_iff {ι : Sort*} {f : ι → FinHypergraph V} {σ : Finset V} :
    σ ∈ ⨅ i, f i ↔ (∀ i, σ ∈ f i) ∧ σ.Nonempty := by rw [iInf, mem_sInf_iff]; simp

/-- Construct a `FinHypergraph V` from a finite set `S` of nonempty finite vertex subsets. -/
def ofFinset (S : Finset (Finset V)) (hS : ∀ σ ∈ S, σ.Nonempty) : FinHypergraph V where
  edges := (S : Set (Finset V))
  nonempty_of_mem σ hσ := hS σ (Finset.mem_coe.mp hσ)
lemma ofFinset_def (S : Finset (Finset V)) (hS : ∀ σ ∈ S, σ.Nonempty) :
    ofFinset S hS = ⟨(S : Set (Finset V)), fun σ hσ ↦ hS σ (Finset.mem_coe.mp hσ)⟩ := rfl
@[simp, grind =] theorem mem_ofFinset_iff {S : Finset (Finset V)} {hS : ∀ σ ∈ S, σ.Nonempty}
    {σ : Finset V} : σ ∈ ofFinset S hS ↔ σ ∈ S := Finset.mem_coe

/-- The hypergraph on `V` having the single nonempty hyperedge `σ`. -/
def singleton (σ : Finset V) (hσ : σ.Nonempty) : FinHypergraph V where
  edges := {σ}
  nonempty_of_mem _ h := h.symm ▸ hσ
lemma singleton_def (σ : Finset V) (hσ : σ.Nonempty) :
    singleton σ hσ = ⟨{σ}, fun _ h ↦ h.symm ▸ hσ⟩ := rfl
@[simp, grind =] theorem mem_singleton_iff {σ τ : Finset V} {hσ : σ.Nonempty} :
    τ ∈ singleton σ hσ ↔ τ = σ := Iff.rfl
@[simp, grind =] theorem singleton_le_iff {σ : Finset V} {hσ : σ.Nonempty} {H : FinHypergraph V} :
    singleton σ hσ ≤ H ↔ σ ∈ H := by
  change ({σ} : Set (Finset V)) ⊆ (H : Set (Finset V)) ↔ σ ∈ H; exact Set.singleton_subset_iff

/-- View `H : FinHypergraph V` as a spanning set-based undirected hypergraph `Hypergraph V`. -/
def toHypergraph (H : FinHypergraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun σ : Finset V ↦ (σ : Set V)) '' H.edges
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma toHypergraph_def (H : FinHypergraph V) :
    H.toHypergraph =
      ⟨Set.univ, (fun σ : Finset V ↦ (σ : Set V)) '' H.edges, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem toHypergraph_vertexSet (H : FinHypergraph V) :
    H.toHypergraph.vertexSet = Set.univ := rfl
@[simp] theorem toHypergraph_edgeSet (H : FinHypergraph V) :
    H.toHypergraph.edgeSet = (fun σ : Finset V ↦ (σ : Set V)) '' (H : Set (Finset V)) := rfl
/-- Every hyperedge in `H.toHypergraph` is nonempty. -/
theorem toHypergraph_hasNonemptyEdges (H : FinHypergraph V) :
    H.toHypergraph.HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  rintro _ ⟨σ, hσ, rfl⟩; exact Finset.coe_nonempty.mpr (H.nonempty_of_mem hσ)
/-- A finite vertex set belongs to `H` if and only if its coercion is an edge of
`H.toHypergraph`. -/
@[grind =] theorem coe_mem_toHypergraph_edgeSet_iff {H : FinHypergraph V} {σ : Finset V} :
    (σ : Set V) ∈ H.toHypergraph.edgeSet ↔ σ ∈ H := by
  rw [toHypergraph_edgeSet]
  exact ⟨fun ⟨τ, hτ, hEq⟩ ↦ Finset.coe_injective hEq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
/-- The bridge `FinHypergraph.toHypergraph` is injective. -/
theorem toHypergraph_injective : Function.Injective (toHypergraph (V := V)) :=
  fun _ _ h ↦ SetLike.ext fun _ ↦ by
    rw [← coe_mem_toHypergraph_edgeSet_iff, ← coe_mem_toHypergraph_edgeSet_iff, h]

/-- On a finite ambient vertex type `V`, `FinHypergraph V` is canonically equivalent to spanning
set-based hypergraphs `Hypergraph V` with nonempty hyperedges. -/
def equivSpanningNonemptyHypergraph [Finite V] :
    FinHypergraph V ≃ {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.HasNonemptyEdges} where
  toFun H := ⟨H.toHypergraph, rfl, H.toHypergraph_hasNonemptyEdges⟩
  invFun H :=
    { edges := {σ : Finset V | (σ : Set V) ∈ H.1.edgeSet}
      nonempty_of_mem := fun σ hσ ↦
        Finset.coe_nonempty.mp ((Hypergraph.hasNonemptyEdges_def H.1).mp H.2.2 (σ : Set V) hσ) }
  left_inv H := SetLike.ext fun _ ↦ coe_mem_toHypergraph_edgeSet_iff
  right_inv := by
    rintro ⟨H, hV, _⟩; apply Subtype.ext; ext x
    · simp [hV]
    · simp only [toHypergraph_edgeSet, Set.mem_image, coe_mk, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ hσ, fun hx ↦ ?_⟩
      have hxf : x.Finite := Set.toFinite x
      exact ⟨hxf.toFinset, by rwa [Set.Finite.coe_toFinset hxf], Set.Finite.coe_toFinset hxf⟩
lemma equivSpanningNonemptyHypergraph_def [Finite V] (H : FinHypergraph V) :
    equivSpanningNonemptyHypergraph H =
      ⟨H.toHypergraph, rfl, H.toHypergraph_hasNonemptyEdges⟩ := rfl
@[simp, grind =] theorem equivSpanningNonemptyHypergraph_apply [Finite V] (H : FinHypergraph V) :
    (equivSpanningNonemptyHypergraph H : Hypergraph V) = H.toHypergraph := rfl
@[simp, grind =] theorem mem_equivSpanningNonemptyHypergraph_symm_apply [Finite V]
    (H : {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.HasNonemptyEdges}) (σ : Finset V) :
    σ ∈ equivSpanningNonemptyHypergraph.symm H ↔ (σ : Set V) ∈ H.1.edgeSet := Iff.rfl

/-- `σ` is an *`n`-hyperedge* of `H` if `σ ∈ H` and `σ` consists of `n + 1` vertices. -/
def IsNHyperedge (H : FinHypergraph V) (n : ℕ) (σ : Finset V) : Prop :=
  σ ∈ H ∧ σ.card = n + 1
lemma isNHyperedge_def (H : FinHypergraph V) (n : ℕ) (σ : Finset V) :
    H.IsNHyperedge n σ ↔ σ ∈ H ∧ σ.card = n + 1 := Iff.rfl
@[simp, grind =] theorem isNHyperedge_iff {H : FinHypergraph V} {n : ℕ} {σ : Finset V} :
    H.IsNHyperedge n σ ↔ σ ∈ H ∧ σ.card = n + 1 := Iff.rfl
/-- The *dimension* of a finite vertex set `σ` viewed as a hyperedge (`σ.card - 1`). -/
def hyperedgeDim (σ : Finset V) : ℕ := σ.card - 1
lemma hyperedgeDim_def (σ : Finset V) : hyperedgeDim σ = σ.card - 1 := rfl
/-- Every nonempty hyperedge `σ` has cardinality `hyperedgeDim σ + 1`. -/
theorem card_eq_hyperedgeDim_add_one {σ : Finset V} (hσ : σ.Nonempty) :
    σ.card = hyperedgeDim σ + 1 := by
  have hpos : 0 < σ.card := Finset.card_pos.mpr hσ; rw [hyperedgeDim_def]; omega
/-- Because every hyperedge of `H` is nonempty, `σ` is an `n`-hyperedge of `H` if and only if
`σ ∈ H` and `hyperedgeDim σ = n`. -/
theorem isNHyperedge_iff_hyperedgeDim {H : FinHypergraph V} {n : ℕ} {σ : Finset V} :
    H.IsNHyperedge n σ ↔ σ ∈ H ∧ hyperedgeDim σ = n := by
  rw [isNHyperedge_iff]
  refine ⟨fun ⟨hmem, hcard⟩ ↦ ⟨hmem, by rw [hyperedgeDim_def, hcard]; omega⟩,
    fun ⟨hmem, hdim⟩ ↦ ⟨hmem, ?_⟩⟩
  rw [card_eq_hyperedgeDim_add_one (H.nonempty_of_mem hmem), hdim]

/-- Regard `K : PreAbstractSimplicialComplex V` as a `FinHypergraph V` with hyperedges `K.faces`. -/
@[coe]
def ofPreComplex (K : PreAbstractSimplicialComplex V) : FinHypergraph V where
  edges := K.faces
  nonempty_of_mem _ h := (K.isRelLowerSet_faces h).1
lemma ofPreComplex_def (K : PreAbstractSimplicialComplex V) :
    ofPreComplex K = ⟨K.faces, fun _ h ↦ (K.isRelLowerSet_faces h).1⟩ := rfl
/-- Coercion from `PreAbstractSimplicialComplex V` to `FinHypergraph V`. -/
instance instCoePreComplex : Coe (PreAbstractSimplicialComplex V) (FinHypergraph V) where
  coe := ofPreComplex
@[simp, grind =] theorem mem_ofPreComplex {K : PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ (K : FinHypergraph V) ↔ σ ∈ K := Iff.rfl
@[simp] theorem coe_ofPreComplex (K : PreAbstractSimplicialComplex V) :
    ((K : FinHypergraph V) : Set (Finset V)) = (K : Set (Finset V)) := rfl
/-- Viewing a pre-abstract simplicial complex as a hypergraph is injective. -/
theorem ofPreComplex_injective : Function.Injective (ofPreComplex (V := V)) :=
  fun _ _ h ↦ SetLike.ext fun σ ↦ by simpa using SetLike.ext_iff.mp h σ
@[simp, grind =] theorem ofPreComplex_le_iff {K L : PreAbstractSimplicialComplex V} :
    (K : FinHypergraph V) ≤ (L : FinHypergraph V) ↔ K ≤ L := Iff.rfl
/-- Order embedding of `PreAbstractSimplicialComplex V` into `FinHypergraph V`. -/
def ofPreComplexOrderEmb : PreAbstractSimplicialComplex V ↪o FinHypergraph V :=
  OrderEmbedding.ofMapLEIff ofPreComplex fun _ _ ↦ ofPreComplex_le_iff.symm
@[simp] theorem ofPreComplexOrderEmb_apply (K : PreAbstractSimplicialComplex V) :
    ofPreComplexOrderEmb K = (K : FinHypergraph V) := rfl

end Basic

section AssociatedComplexes
variable {V : Type u}

/-- A hypergraph `H` is an *(abstract) simplicial complex* if every nonempty subset `τ` of any
hyperedge `σ ∈ H` is also a hyperedge of `H`. -/
def IsSimplicialComplex (H : FinHypergraph V) : Prop :=
  ∀ ⦃σ : Finset V⦄, σ ∈ H → ∀ ⦃τ : Finset V⦄, τ ⊆ σ → τ.Nonempty → τ ∈ H
lemma isSimplicialComplex_def (H : FinHypergraph V) :
    H.IsSimplicialComplex ↔
      ∀ ⦃σ : Finset V⦄, σ ∈ H → ∀ ⦃τ : Finset V⦄, τ ⊆ σ → τ.Nonempty → τ ∈ H := Iff.rfl
@[grind =] theorem isSimplicialComplex_iff {H : FinHypergraph V} :
    H.IsSimplicialComplex ↔
      ∀ ⦃σ : Finset V⦄, σ ∈ H → ∀ ⦃τ : Finset V⦄, τ ⊆ σ → τ.Nonempty → τ ∈ H := Iff.rfl
/-- Every `(K : FinHypergraph V)` satisfies `IsSimplicialComplex`. -/
@[simp] theorem isSimplicialComplex_ofPreComplex (K : PreAbstractSimplicialComplex V) :
    (K : FinHypergraph V).IsSimplicialComplex :=
  fun _ hσ _ hτσ hτ ↦ (K.isRelLowerSet_faces hσ).2 hτσ hτ

/-- Bundle a downward-closed hypergraph `H` (`hH : H.IsSimplicialComplex`) as a
`PreAbstractSimplicialComplex V`. -/
def IsSimplicialComplex.toPreAbstractSimplicialComplex {H : FinHypergraph V}
    (hH : H.IsSimplicialComplex) : PreAbstractSimplicialComplex V where
  faces := H.edges
  isRelLowerSet_faces := fun {_} hσ ↦ ⟨H.nonempty_of_mem hσ, fun _ hτσ hτ ↦ hH hσ hτσ hτ⟩
@[simp, grind =] theorem IsSimplicialComplex.mem_toPreAbstractSimplicialComplex_iff
    {H : FinHypergraph V} (hH : H.IsSimplicialComplex) {σ : Finset V} :
    σ ∈ hH.toPreAbstractSimplicialComplex ↔ σ ∈ H := Iff.rfl
@[simp] theorem IsSimplicialComplex.ofPreComplex_toPreAbstractSimplicialComplex
    {H : FinHypergraph V} (hH : H.IsSimplicialComplex) :
    (hH.toPreAbstractSimplicialComplex : FinHypergraph V) = H := rfl
/-- `H.IsSimplicialComplex` holds if and only if `H` arises from a `PreAbstractSimplicialComplex V`.
-/
theorem isSimplicialComplex_iff_exists_preAbstractSimplicialComplex {H : FinHypergraph V} :
    H.IsSimplicialComplex ↔ ∃ K : PreAbstractSimplicialComplex V, (K : FinHypergraph V) = H :=
  ⟨fun hH ↦ ⟨hH.toPreAbstractSimplicialComplex, rfl⟩,
    fun ⟨K, hK⟩ ↦ hK ▸ isSimplicialComplex_ofPreComplex K⟩

/-- The *associated simplicial complex* $\Delta\mathcal{H}$ of `H`: the smallest pre-abstract
simplicial complex in which `H` embeds. -/
def upperComplex (H : FinHypergraph V) : PreAbstractSimplicialComplex V :=
  sInf {K : PreAbstractSimplicialComplex V | H ≤ (K : FinHypergraph V)}
lemma upperComplex_def (H : FinHypergraph V) :
    H.upperComplex = sInf {K : PreAbstractSimplicialComplex V | H ≤ (K : FinHypergraph V)} := rfl

/-- The *associated simplicial complex* $\Delta\sigma$ of `σ`: all nonempty subsets of `σ`. -/
def simplexComplex (σ : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.Nonempty ∧ τ ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hsub hne ↦ ⟨hne, hsub.trans h₂⟩⟩
lemma simplexComplex_def (σ : Finset V) :
    (simplexComplex σ).faces = {τ | τ.Nonempty ∧ τ ⊆ σ} := rfl
@[simp, grind =] theorem mem_simplexComplex_iff {σ τ : Finset V} :
    τ ∈ simplexComplex σ ↔ τ.Nonempty ∧ τ ⊆ σ := Iff.rfl
/-- `FinHypergraph.simplexComplex` agrees with `PreAbstractSimplicialComplex.simplex`. -/
theorem simplexComplex_eq_simplex (σ : Finset V) :
    simplexComplex σ = PreAbstractSimplicialComplex.simplex σ :=
  SetLike.ext fun _ ↦ PreAbstractSimplicialComplex.mem_simplex.symm
/-- A nonempty finite set `σ` is a face of `simplexComplex σ`. -/
theorem self_mem_simplexComplex {σ : Finset V} (hσ : σ.Nonempty) : σ ∈ simplexComplex σ :=
  ⟨hσ, Finset.Subset.rfl⟩
/-- `simplexComplex σ ≤ K` if and only if `σ ∈ K` whenever `σ` is nonempty. -/
theorem simplexComplex_le_iff {σ : Finset V} {K : PreAbstractSimplicialComplex V} :
    simplexComplex σ ≤ K ↔ (σ.Nonempty → σ ∈ K) := by
  rw [simplexComplex_eq_simplex, PreAbstractSimplicialComplex.simplex_le_iff]

/-- Every hypergraph `H` embeds into its associated simplicial complex `H.upperComplex`. -/
theorem self_le_upperComplex (H : FinHypergraph V) : H ≤ (H.upperComplex : FinHypergraph V) := by
  intro σ hσ
  have hle : simplexComplex σ ≤ H.upperComplex := by
    rw [upperComplex_def]; exact le_sInf fun K hK ↦ simplexComplex_le_iff.mpr fun _ ↦ hK hσ
  exact hle (self_mem_simplexComplex (H.nonempty_of_mem hσ))
/-- Universal property of $\Delta\mathcal{H}$: `H.upperComplex ≤ K` iff `H` embeds into `K`. -/
@[simp, grind =] theorem upperComplex_le_iff {H : FinHypergraph V}
    {K : PreAbstractSimplicialComplex V} :
    H.upperComplex ≤ K ↔ H ≤ (K : FinHypergraph V) :=
  ⟨fun h ↦ H.self_le_upperComplex.trans (ofPreComplex_le_iff.mpr h), fun h ↦ sInf_le h⟩
/-- For a single nonempty hyperedge `σ`, `(singleton σ hσ).upperComplex = simplexComplex σ`. -/
@[simp] theorem upperComplex_singleton (σ : Finset V) (hσ : σ.Nonempty) :
    (singleton σ hσ).upperComplex = simplexComplex σ := by
  refine le_antisymm ?_ (simplexComplex_le_iff.mpr fun _ ↦
    (singleton σ hσ).self_le_upperComplex (mem_singleton_iff.mpr rfl))
  rw [upperComplex_le_iff, singleton_le_iff]; exact self_mem_simplexComplex hσ

/-- On a linearly ordered vertex set `V`, if `σ.card = n + 1`, the simplices of `simplexComplex σ`
are the nonempty strictly-increasingly indexed subsets via `σ.orderEmbOfFin hcard`. -/
theorem coe_simplexComplex_eq_orderEmbOfFin_image [LinearOrder V] {σ : Finset V} {n : ℕ}
    (hcard : σ.card = n + 1) :
    (simplexComplex σ : Set (Finset V)) =
      {τ : Finset V | ∃ k ≤ n, ∃ g : Fin (k + 1) ↪o Fin (n + 1),
        Finset.univ.image (σ.orderEmbOfFin hcard ∘ g) = τ} := by
  ext τ; simp only [SetLike.mem_coe, mem_simplexComplex_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hτne, hτσ⟩
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
    have hle : τ.card ≤ n + 1 := hcard ▸ Finset.card_le_card hτσ
    let k : ℕ := τ.card - 1
    have hk : k ≤ n := by omega
    have hτcard : τ.card = k + 1 := by omega
    let subEmb : ↥τ ↪o ↥σ :=
      { toFun := fun x ↦ ⟨x.1, hτσ x.2⟩
        inj' := fun x y h ↦ Subtype.ext (congrArg (Subtype.val : ↥σ → V) h)
        map_rel_iff' := Iff.rfl }
    let g : Fin (k + 1) ↪o Fin (n + 1) :=
      ((τ.orderIsoOfFin hτcard).toOrderEmbedding.trans subEmb).trans
        (σ.orderIsoOfFin hcard).symm.toOrderEmbedding
    refine ⟨k, hk, g, ?_⟩
    have hcomp : (σ.orderEmbOfFin hcard ∘ g) = τ.orderEmbOfFin hτcard := by
      ext i
      change ((σ.orderIsoOfFin hcard)
        ((σ.orderIsoOfFin hcard).symm (subEmb (τ.orderIsoOfFin hτcard i)))).1 =
        (τ.orderIsoOfFin hτcard i).1
      rw [OrderIso.apply_symm_apply]; rfl
    rw [hcomp, Finset.image_orderEmbOfFin_univ]
  · rintro ⟨k, -, g, rfl⟩
    refine ⟨Finset.univ_nonempty.image _, fun v hv ↦ ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.orderEmbOfFin_mem σ hcard (g i)

/-- Monotonicity of $\Delta\mathcal{H}$: `H ≤ H'` implies `H.upperComplex ≤ H'.upperComplex`. -/
theorem upperComplex_mono {H H' : FinHypergraph V} (h : H ≤ H') :
    H.upperComplex ≤ H'.upperComplex :=
  upperComplex_le_iff.mpr (h.trans H'.self_le_upperComplex)
/-- `τ ∈ H.upperComplex` if and only if `τ ∈ simplexComplex σ` for some hyperedge `σ ∈ H`. -/
@[simp, grind =] theorem mem_upperComplex_iff {H : FinHypergraph V} {τ : Finset V} :
    τ ∈ H.upperComplex ↔ ∃ σ ∈ H, τ ∈ simplexComplex σ := by
  constructor
  · intro hτ
    let K : PreAbstractSimplicialComplex V := sSup (simplexComplex '' (H : Set (Finset V)))
    have hHK : H ≤ (K : FinHypergraph V) := fun σ hσ ↦
      mem_ofPreComplex.mpr (Set.mem_iUnion₂.mpr
        ⟨simplexComplex σ, Set.mem_image_of_mem _ hσ,
          self_mem_simplexComplex (H.nonempty_of_mem hσ)⟩)
    obtain ⟨L, ⟨σ, hσ, rfl⟩, hτσ⟩ := Set.mem_iUnion₂.mp (upperComplex_le_iff.mpr hHK hτ)
    exact ⟨σ, hσ, hτσ⟩
  · rintro ⟨σ, hσ, hτ⟩
    have hle := upperComplex_mono (singleton_le_iff (hσ := H.nonempty_of_mem hσ).mpr hσ)
    rw [upperComplex_singleton] at hle; exact hle hτ

/-- `H.upperComplex` equals the supremum of `simplexComplex` over the hyperedges of `H`. -/
theorem upperComplex_eq_sSup_image (H : FinHypergraph V) :
    H.upperComplex = sSup (simplexComplex '' (H : Set (Finset V))) :=
  le_antisymm
    (upperComplex_le_iff.mpr fun _ hσ ↦
      IsConcreteLE.le_iff.mp (le_sSup (Set.mem_image_of_mem simplexComplex hσ))
        (self_mem_simplexComplex (H.nonempty_of_mem hσ)))
    (sSup_le fun _ ⟨σ, hσ, hEq⟩ ↦ hEq ▸
      ((upperComplex_singleton σ (H.nonempty_of_mem hσ)).symm.trans_le
        (upperComplex_mono (singleton_le_iff.mpr hσ))))
/-- `H.upperComplex` equals the indexed supremum `⨆ σ ∈ H, simplexComplex σ`. -/
theorem upperComplex_eq_biSup (H : FinHypergraph V) :
    H.upperComplex = ⨆ σ ∈ H, simplexComplex σ := by
  rw [upperComplex_eq_sSup_image, sSup_image]; simp only [SetLike.mem_coe]
/-- Set-union form of $\Delta\mathcal{H}$: simplices of `H.upperComplex` form the union of
`(simplexComplex σ : Set (Finset V))` over `σ ∈ H`. -/
theorem coe_upperComplex_eq_biUnion (H : FinHypergraph V) :
    (H.upperComplex : Set (Finset V)) = ⋃ σ ∈ H, (simplexComplex σ : Set (Finset V)) := by
  ext τ
  simp only [SetLike.mem_coe, mem_upperComplex_iff, Set.mem_iUnion, mem_simplexComplex_iff,
    exists_prop]

/-- The *lower-associated simplicial complex* $\delta\mathcal{H}$ of `H`: the largest pre-abstract
simplicial complex that embeds in `H`. -/
def lowerComplex (H : FinHypergraph V) : PreAbstractSimplicialComplex V :=
  sSup {K : PreAbstractSimplicialComplex V | (K : FinHypergraph V) ≤ H}
lemma lowerComplex_def (H : FinHypergraph V) :
    H.lowerComplex = sSup {K : PreAbstractSimplicialComplex V | (K : FinHypergraph V) ≤ H} := rfl
/-- The lower-associated simplicial complex `H.lowerComplex` embeds in `H`. -/
theorem lowerComplex_le_self (H : FinHypergraph V) : (H.lowerComplex : FinHypergraph V) ≤ H := by
  intro σ hσ; obtain ⟨K, hKH, hσK⟩ := Set.mem_iUnion₂.mp hσ; exact hKH hσK
/-- Universal property of $\delta\mathcal{H}$: `K ≤ H.lowerComplex` iff `K` embeds in `H`. -/
@[simp, grind =] theorem le_lowerComplex_iff {K : PreAbstractSimplicialComplex V}
    {H : FinHypergraph V} :
    K ≤ H.lowerComplex ↔ (K : FinHypergraph V) ≤ H :=
  ⟨fun h ↦ (ofPreComplex_le_iff.mpr h).trans H.lowerComplex_le_self, fun h ↦ le_sSup h⟩
/-- Monotonicity of $\delta\mathcal{H}$: `H ≤ H'` implies `H.lowerComplex ≤ H'.lowerComplex`. -/
theorem lowerComplex_mono {H H' : FinHypergraph V} (h : H ≤ H') :
    H.lowerComplex ≤ H'.lowerComplex :=
  le_lowerComplex_iff.mpr (H.lowerComplex_le_self.trans h)

/-- `σ ∈ H.lowerComplex` iff `σ ∈ H` and `(simplexComplex σ : FinHypergraph V) ≤ H`. -/
@[simp, grind =] theorem mem_lowerComplex_iff {H : FinHypergraph V} {σ : Finset V} :
    σ ∈ H.lowerComplex ↔ σ ∈ H ∧ (simplexComplex σ : FinHypergraph V) ≤ H := by
  refine ⟨fun hσ ↦ ⟨H.lowerComplex_le_self hσ, fun τ hτ ↦ ?_⟩, fun ⟨hσH, hle⟩ ↦
    le_lowerComplex_iff.mpr hle (self_mem_simplexComplex (H.nonempty_of_mem hσH))⟩
  obtain ⟨hτne, hτσ⟩ := mem_simplexComplex_iff.mp hτ
  exact H.lowerComplex_le_self ((H.lowerComplex.isRelLowerSet_faces hσ).2 hτσ hτne)
/-- First set description of $\delta\mathcal{H}$: hyperedges `σ ∈ H` with
`(simplexComplex σ : FinHypergraph V) ≤ H`. -/
theorem coe_lowerComplex_eq_sep (H : FinHypergraph V) :
    (H.lowerComplex : Set (Finset V)) =
      {σ ∈ (H : Set (Finset V)) | (simplexComplex σ : FinHypergraph V) ≤ H} :=
  Set.ext fun _ ↦ mem_lowerComplex_iff
/-- Second set description of $\delta\mathcal{H}$: faces `τ ∈ simplexComplex σ` across all `σ` with
`(simplexComplex σ : FinHypergraph V) ≤ H`. -/
theorem coe_lowerComplex_eq_setOf_exists (H : FinHypergraph V) :
    (H.lowerComplex : Set (Finset V)) =
      {τ | ∃ σ : Finset V, (simplexComplex σ : FinHypergraph V) ≤ H ∧ τ ∈ simplexComplex σ} := by
  ext τ; simp only [SetLike.mem_coe, mem_lowerComplex_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hτH, hle⟩ ↦ ⟨τ, hle, self_mem_simplexComplex (H.nonempty_of_mem hτH)⟩, ?_⟩
  rintro ⟨σ, hle, hτ⟩
  obtain ⟨_, hτσ⟩ := mem_simplexComplex_iff.mp hτ
  exact ⟨hle hτ, fun ρ hρ ↦ hle (mem_simplexComplex_iff.mpr
    ⟨(mem_simplexComplex_iff.mp hρ).1, (mem_simplexComplex_iff.mp hρ).2.trans hτσ⟩)⟩

/-- As hypergraphs, $\delta\mathcal{H} \subseteq \mathcal{H} \subseteq \Delta\mathcal{H}$. -/
theorem lowerComplex_le_and_le_upperComplex (H : FinHypergraph V) :
    (H.lowerComplex : FinHypergraph V) ≤ H ∧ H ≤ (H.upperComplex : FinHypergraph V) :=
  ⟨H.lowerComplex_le_self, H.self_le_upperComplex⟩
/-- `H.lowerComplex` is a subcomplex of `H.upperComplex`. -/
theorem lowerComplex_le_upperComplex (H : FinHypergraph V) : H.lowerComplex ≤ H.upperComplex :=
  ofPreComplex_le_iff.mp (H.lowerComplex_le_self.trans H.self_le_upperComplex)
/-- The associated simplicial complex of `(K : FinHypergraph V)` is `K`. -/
@[simp] theorem upperComplex_ofPreComplex (K : PreAbstractSimplicialComplex V) :
    (K : FinHypergraph V).upperComplex = K :=
  le_antisymm (upperComplex_le_iff.mpr le_rfl) ((K : FinHypergraph V).self_le_upperComplex)
/-- The lower-associated simplicial complex of `(K : FinHypergraph V)` is `K`. -/
@[simp] theorem lowerComplex_ofPreComplex (K : PreAbstractSimplicialComplex V) :
    (K : FinHypergraph V).lowerComplex = K :=
  le_antisymm ((K : FinHypergraph V).lowerComplex_le_self) (le_lowerComplex_iff.mpr le_rfl)
/-- `(H.lowerComplex : FinHypergraph V) = H` if and only if `H` is a simplicial complex. -/
theorem lowerComplex_eq_self_iff (H : FinHypergraph V) :
    (H.lowerComplex : FinHypergraph V) = H ↔ H.IsSimplicialComplex := by
  refine ⟨fun h ↦ h ▸ isSimplicialComplex_ofPreComplex H.lowerComplex, fun hH ↦ ?_⟩
  obtain ⟨K, rfl⟩ := isSimplicialComplex_iff_exists_preAbstractSimplicialComplex.mp hH; simp
/-- `(H.upperComplex : FinHypergraph V) = H` if and only if `H` is a simplicial complex. -/
theorem upperComplex_eq_self_iff (H : FinHypergraph V) :
    (H.upperComplex : FinHypergraph V) = H ↔ H.IsSimplicialComplex := by
  refine ⟨fun h ↦ h ▸ isSimplicialComplex_ofPreComplex H.upperComplex, fun hH ↦ ?_⟩
  obtain ⟨K, rfl⟩ := isSimplicialComplex_iff_exists_preAbstractSimplicialComplex.mp hH; simp

/-- Either equality in $\delta\mathcal{H} \subseteq \mathcal{H} \subseteq \Delta\mathcal{H}$ holds
if and only if both equalities hold, if and only if `H` is a simplicial complex. -/
theorem lowerComplex_or_upperComplex_eq_self_tfae (H : FinHypergraph V) :
    List.TFAE
      [((H.lowerComplex : FinHypergraph V) = H ∨ (H.upperComplex : FinHypergraph V) = H),
        ((H.lowerComplex : FinHypergraph V) = H ∧ (H.upperComplex : FinHypergraph V) = H),
        (H.lowerComplex : FinHypergraph V) = H, (H.upperComplex : FinHypergraph V) = H,
        H.IsSimplicialComplex] := by
  refine List.tfae_of_forall (b := H.IsSimplicialComplex) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [H.lowerComplex_eq_self_iff, H.upperComplex_eq_self_iff, or_self]
  · rw [H.lowerComplex_eq_self_iff, H.upperComplex_eq_self_iff, and_self]
  · exact H.lowerComplex_eq_self_iff
  · exact H.upperComplex_eq_self_iff
  · exact Iff.rfl
end AssociatedComplexes

/-- A *morphism of hypergraphs* from `H : FinHypergraph V` to `H' : FinHypergraph W` is an ambient
vertex map `toFun : V → W` sending every hyperedge `σ ∈ H` to a hyperedge `σ.image toFun ∈ H'`. -/
@[ext]
structure Hom {V : Type u} {W : Type v} [DecidableEq W]
    (H : FinHypergraph V) (H' : FinHypergraph W) where
  /-- The underlying map on ambient vertices. -/
  toFun : V → W
  /-- The vertex image of every hyperedge of `H` is a hyperedge of `H'`. -/
  map_edge' : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ.image toFun ∈ H'

namespace Hom
variable {V : Type u} {W : Type v} {U : Type w} [DecidableEq W]
variable {H H₁ H₂ : FinHypergraph V} {H' : FinHypergraph W}

/-- Hypergraph morphisms coerce to functions between the ambient vertex types. -/
instance instFunLike : FunLike (H.Hom H') V W where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr
@[simp] theorem coe_mk (f : V → W) (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ.image f ∈ H') :
    ⇑(Hom.mk f hf : H.Hom H') = f := rfl
/-- A hypergraph morphism maps every hyperedge of `H` to a hyperedge of `H'`. -/
@[grind =>] theorem map_edge (φ : H.Hom H') {σ : Finset V} (hσ : σ ∈ H) : σ.image φ ∈ H' :=
  φ.map_edge' hσ
/-- Mapping a finite vertex set under a hypergraph morphism does not increase cardinality. -/
theorem card_image_le (φ : H.Hom H') (σ : Finset V) : (σ.image φ).card ≤ σ.card :=
  Finset.card_image_le
/-- Mapping a finite vertex set under a hypergraph morphism does not increase hyperedge dimension.
-/
theorem hyperedgeDim_image_le (φ : H.Hom H') (σ : Finset V) :
    hyperedgeDim (σ.image φ) ≤ hyperedgeDim σ := by
  have h := φ.card_image_le σ; rw [hyperedgeDim_def, hyperedgeDim_def]; omega
/-- A hypergraph morphism sends every `k`-hyperedge `σ` of `H` to an `l`-hyperedge `σ.image φ` of
`H'` for some `l ≤ k`. -/
theorem exists_isNHyperedge_image (φ : H.Hom H') {k : ℕ} {σ : Finset V}
    (hσ : H.IsNHyperedge k σ) : ∃ l ≤ k, H'.IsNHyperedge l (σ.image φ) := by
  obtain ⟨hmem, hdim⟩ := isNHyperedge_iff_hyperedgeDim.mp hσ
  exact ⟨hyperedgeDim (σ.image φ), hdim ▸ φ.hyperedgeDim_image_le σ,
    isNHyperedge_iff_hyperedgeDim.mpr ⟨φ.map_edge hmem, rfl⟩⟩

/-- The identity morphism on a hypergraph `H`. -/
def id [DecidableEq V] (H : FinHypergraph V) : H.Hom H where
  toFun := _root_.id
  map_edge' σ hσ := by rwa [Finset.image_id]
@[simp] theorem coe_id [DecidableEq V] (H : FinHypergraph V) : ⇑(Hom.id H) = _root_.id := rfl
@[simp] theorem id_apply [DecidableEq V] (H : FinHypergraph V) (v : V) : Hom.id H v = v := rfl
/-- Composition of hypergraph morphisms. -/
def comp [DecidableEq U] {H'' : FinHypergraph U} (ψ : H'.Hom H'') (φ : H.Hom H') : H.Hom H'' where
  toFun := ψ ∘ φ
  map_edge' σ hσ := by rw [Finset.image_comp]; exact ψ.map_edge (φ.map_edge hσ)
@[simp] theorem coe_comp [DecidableEq U] {H'' : FinHypergraph U} (ψ : H'.Hom H'') (φ : H.Hom H') :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp] theorem comp_apply [DecidableEq U] {H'' : FinHypergraph U} (ψ : H'.Hom H'') (φ : H.Hom H')
    (v : V) : ψ.comp φ v = ψ (φ v) := rfl
@[simp] theorem comp_id [DecidableEq V] (φ : H.Hom H') : φ.comp (Hom.id H) = φ :=
  DFunLike.coe_injective rfl
@[simp] theorem id_comp (φ : H.Hom H') : (Hom.id H').comp φ = φ :=
  DFunLike.coe_injective rfl
@[simp] theorem comp_assoc {X : Type*} [DecidableEq U] [DecidableEq X] {H'' : FinHypergraph U}
    {H''' : FinHypergraph X} (χ : H''.Hom H''') (ψ : H'.Hom H'') (φ : H.Hom H') :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := DFunLike.coe_injective rfl
/-- Canonical inclusion hypergraph morphism induced by an embedding `H₁ ≤ H₂`. -/
def inclusion [DecidableEq V] (h : H₁ ≤ H₂) : H₁.Hom H₂ where
  toFun := _root_.id
  map_edge' σ hσ := by rw [Finset.image_id]; exact h hσ
@[simp] theorem coe_inclusion [DecidableEq V] (h : H₁ ≤ H₂) : ⇑(inclusion h) = _root_.id := rfl
@[simp] theorem inclusion_apply [DecidableEq V] (h : H₁ ≤ H₂) (v : V) : inclusion h v = v := rfl
@[simp] theorem inclusion_rfl [DecidableEq V] (H : FinHypergraph V) :
    inclusion (le_rfl : H ≤ H) = Hom.id H := rfl

/-- View a simplicial map `f : SimplicialMap K L` as a hypergraph morphism between the underlying
hypergraphs `(K : FinHypergraph V)` and `(L : FinHypergraph W)`. -/
def ofSimplicialMap {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap K L) :
    (K : FinHypergraph V).Hom (L : FinHypergraph W) where
  toFun := f
  map_edge' _ hσ := f.map_face hσ
@[simp] theorem coe_ofSimplicialMap {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (f : PreAbstractSimplicialComplex.SimplicialMap K L) :
    ⇑(ofSimplicialMap f) = f := rfl
@[simp] theorem ofSimplicialMap_apply {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (f : PreAbstractSimplicialComplex.SimplicialMap K L)
    (v : V) : ofSimplicialMap f v = f v := rfl

/-- View a hypergraph morphism between `(K : FinHypergraph V)` and `(L : FinHypergraph W)` as a
`PreAbstractSimplicialComplex.SimplicialMap K L`. -/
def toSimplicialMap {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (φ : (K : FinHypergraph V).Hom (L : FinHypergraph W)) :
    PreAbstractSimplicialComplex.SimplicialMap K L where
  toFun := φ
  map_face' _ hσ := φ.map_edge hσ
@[simp] theorem coe_toSimplicialMap {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (φ : (K : FinHypergraph V).Hom (L : FinHypergraph W)) :
    ⇑φ.toSimplicialMap = φ := rfl
@[simp] theorem toSimplicialMap_apply {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (φ : (K : FinHypergraph V).Hom (L : FinHypergraph W))
    (v : V) : φ.toSimplicialMap v = φ v := rfl
@[simp] theorem toSimplicialMap_ofSimplicialMap {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (f : PreAbstractSimplicialComplex.SimplicialMap K L) :
    (ofSimplicialMap f).toSimplicialMap = f := DFunLike.coe_injective rfl
@[simp] theorem ofSimplicialMap_toSimplicialMap {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (φ : (K : FinHypergraph V).Hom (L : FinHypergraph W)) :
    ofSimplicialMap φ.toSimplicialMap = φ := DFunLike.coe_injective rfl

/-- The simplicial map $\delta\varphi : \delta\mathcal{H} \to \delta\mathcal{H}'$ between
lower-associated simplicial complexes induced by a hypergraph morphism `φ : H.Hom H'`. -/
def lowerSimplicialMap (φ : H.Hom H') :
    PreAbstractSimplicialComplex.SimplicialMap H.lowerComplex H'.lowerComplex where
  toFun := φ
  map_face' σ hσ := by
    obtain ⟨hσH, hle⟩ := mem_lowerComplex_iff.mp hσ
    refine mem_lowerComplex_iff.mpr ⟨φ.map_edge hσH, fun ρ hρ ↦ ?_⟩
    obtain ⟨hρne, hρsub⟩ := mem_simplexComplex_iff.mp hρ
    obtain ⟨τ, hτσ, rfl⟩ := Finset.subset_image_iff.mp hρsub
    exact φ.map_edge (hle (mem_simplexComplex_iff.mpr ⟨Finset.image_nonempty.mp hρne, hτσ⟩))
/-- The simplicial map $\Delta\varphi : \Delta\mathcal{H} \to \Delta\mathcal{H}'$ between
associated simplicial complexes induced by a hypergraph morphism `φ : H.Hom H'`. -/
def upperSimplicialMap (φ : H.Hom H') :
    PreAbstractSimplicialComplex.SimplicialMap H.upperComplex H'.upperComplex where
  toFun := φ
  map_face' τ hτ := by
    obtain ⟨σ, hσH, hτ⟩ := mem_upperComplex_iff.mp hτ
    obtain ⟨hτne, hτσ⟩ := mem_simplexComplex_iff.mp hτ
    exact mem_upperComplex_iff.mpr
      ⟨σ.image φ, φ.map_edge hσH,
        mem_simplexComplex_iff.mpr ⟨hτne.image φ, Finset.image_subset_image hτσ⟩⟩

@[simp] theorem coe_lowerSimplicialMap (φ : H.Hom H') : ⇑φ.lowerSimplicialMap = φ := rfl
@[simp] theorem lowerSimplicialMap_apply (φ : H.Hom H') (v : V) : φ.lowerSimplicialMap v = φ v :=
  rfl
@[simp] theorem coe_upperSimplicialMap (φ : H.Hom H') : ⇑φ.upperSimplicialMap = φ := rfl
@[simp] theorem upperSimplicialMap_apply (φ : H.Hom H') (v : V) : φ.upperSimplicialMap v = φ v :=
  rfl
/-- The induced simplicial map $\Delta\varphi$ agrees with `φ` on finite vertex subsets. -/
theorem upperSimplicialMap_image_eq (φ : H.Hom H') (σ : Finset V) :
    σ.image φ.upperSimplicialMap = σ.image φ := rfl
/-- The induced simplicial map $\delta\varphi$ agrees with `φ` on finite vertex subsets. -/
theorem lowerSimplicialMap_image_eq (φ : H.Hom H') (σ : Finset V) :
    σ.image φ.lowerSimplicialMap = σ.image φ := rfl
/-- On bundled faces, $\Delta\varphi$ sends `⟨σ, H.self_le_upperComplex hσ⟩` to `σ.image φ`. -/
theorem coe_faceOrderHom_upperSimplicialMap (φ : H.Hom H') {σ : Finset V} (hσ : σ ∈ H) :
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom
      φ.upperSimplicialMap ⟨σ, H.self_le_upperComplex hσ⟩ : Finset W) = σ.image φ := by
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
    coe_upperSimplicialMap]
/-- On bundled faces, $\delta\varphi$ sends `⟨σ, hσ⟩` (`hσ : σ ∈ H.lowerComplex`) to `σ.image φ`. -/
theorem coe_faceOrderHom_lowerSimplicialMap (φ : H.Hom H') {σ : Finset V}
    (hσ : σ ∈ H.lowerComplex) :
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom
      φ.lowerSimplicialMap ⟨σ, hσ⟩ : Finset W) = σ.image φ := by
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
    coe_lowerSimplicialMap]

/-- Morphism-level restriction identity $(\Delta\varphi)|_{\mathcal{H}} = \varphi$. -/
theorem upperSimplicialMap_comp_inclusion [DecidableEq V] (φ : H.Hom H') :
    (ofSimplicialMap φ.upperSimplicialMap).comp (inclusion H.self_le_upperComplex) =
      (inclusion H'.self_le_upperComplex).comp φ :=
  DFunLike.coe_injective rfl
/-- Morphism-level restriction identity $\delta\varphi = \varphi|_{\delta\mathcal{H}}$. -/
theorem inclusion_comp_lowerSimplicialMap [DecidableEq V] (φ : H.Hom H') :
    (inclusion H'.lowerComplex_le_self).comp (ofSimplicialMap φ.lowerSimplicialMap) =
      φ.comp (inclusion H.lowerComplex_le_self) :=
  DFunLike.coe_injective rfl

@[simp] theorem lowerSimplicialMap_id [DecidableEq V] (H : FinHypergraph V) :
    (Hom.id H).lowerSimplicialMap = PreAbstractSimplicialComplex.SimplicialMap.id H.lowerComplex :=
  DFunLike.coe_injective (by
    rw [coe_lowerSimplicialMap, coe_id, PreAbstractSimplicialComplex.SimplicialMap.coe_id])
@[simp] theorem lowerSimplicialMap_comp [DecidableEq U] {H'' : FinHypergraph U} (ψ : H'.Hom H'')
    (φ : H.Hom H') :
    (ψ.comp φ).lowerSimplicialMap = ψ.lowerSimplicialMap.comp φ.lowerSimplicialMap :=
  DFunLike.coe_injective (by
    rw [coe_lowerSimplicialMap, coe_comp, PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
      coe_lowerSimplicialMap, coe_lowerSimplicialMap])
@[simp] theorem upperSimplicialMap_id [DecidableEq V] (H : FinHypergraph V) :
    (Hom.id H).upperSimplicialMap = PreAbstractSimplicialComplex.SimplicialMap.id H.upperComplex :=
  DFunLike.coe_injective (by
    rw [coe_upperSimplicialMap, coe_id, PreAbstractSimplicialComplex.SimplicialMap.coe_id])
@[simp] theorem upperSimplicialMap_comp [DecidableEq U] {H'' : FinHypergraph U} (ψ : H'.Hom H'')
    (φ : H.Hom H') :
    (ψ.comp φ).upperSimplicialMap = ψ.upperSimplicialMap.comp φ.upperSimplicialMap :=
  DFunLike.coe_injective (by
    rw [coe_upperSimplicialMap, coe_comp, PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
      coe_upperSimplicialMap, coe_upperSimplicialMap])

end Hom

/-- Concrete non-simplicial hypergraph witness on `Fin 3` (`{{0}, {1}, {0, 1, 2}}`) exhibiting
strict sandwich inclusions `(H.lowerComplex : FinHypergraph (Fin 3)) < H < (H.upperComplex : _)`
together with a dimension-dropping hypergraph morphism into `{{0}, {1}, {0, 1}}`. -/
theorem exists_strict_lowerComplex_lt_self_lt_upperComplex_fin_three :
    ∃ (H H' : FinHypergraph (Fin 3)) (φ : H.Hom H') (σ : Finset (Fin 3)),
      ¬ H.IsSimplicialComplex ∧ (H.lowerComplex : FinHypergraph (Fin 3)) < H ∧
      H < (H.upperComplex : FinHypergraph (Fin 3)) ∧
      H.IsNHyperedge 2 σ ∧ H'.IsNHyperedge 1 (σ.image φ) := by
  let H : FinHypergraph (Fin 3) := ofFinset {{0}, {1}, {0, 1, 2}} (by decide)
  let H' : FinHypergraph (Fin 3) := ofFinset {{0}, {1}, {0, 1}} (by decide)
  let f : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  have hf : ∀ ⦃τ : Finset (Fin 3)⦄, τ ∈ H → τ.image f ∈ H' := by
    intro τ hτ; rw [mem_ofFinset_iff] at hτ ⊢; revert τ; decide
  let φ : H.Hom H' := ⟨f, hf⟩
  have hnot_mem : ({0, 1} : Finset (Fin 3)) ∉ H := by rw [mem_ofFinset_iff]; decide
  have htop_mem : ({0, 1, 2} : Finset (Fin 3)) ∈ H := by rw [mem_ofFinset_iff]; decide
  have hnot_sc : ¬ H.IsSimplicialComplex := fun hsc ↦
    hnot_mem (hsc htop_mem (by decide) (by decide))
  refine ⟨H, H', φ, {0, 1, 2}, hnot_sc,
    lt_of_le_of_ne H.lowerComplex_le_self fun hEq ↦ hnot_sc (H.lowerComplex_eq_self_iff.mp hEq),
    lt_of_le_of_ne H.self_le_upperComplex fun hEq ↦
      hnot_sc (H.upperComplex_eq_self_iff.mp hEq.symm),
    ⟨htop_mem, by decide⟩, φ.map_edge htop_mem, ?_⟩
  change (({0, 1, 2} : Finset (Fin 3)).image f).card = 2; decide

end FinHypergraph

end Papers.arxiv_2108_02384
