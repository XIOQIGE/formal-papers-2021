module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Rabern and Landon Rabern,
   "Structural fixed-point theorems", arXiv:2104.04626 (v1),
   https://arxiv.org/abs/2104.04626. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Dangerous Directed Graphs, Finite Characterization, and Yablo's Digraph

This module formalizes Sections 1 and 2 (together with the finite-subset partial fixed-point lemma
used in Section 3) of Brian Rabern and Landon Rabern, *Structural fixed-point theorems*
(`arXiv:2104.04626v1`):

1. **Assignment patches and coordinate independence**:
   for binary assignments `α : V → Fin 2` and subsets `I : Set V`, the assignment patch
   `assignPatch α I` (`α^I`), coordinate independence `IsIndepOf g I` of Boolean functionals
   `g : (V → Fin 2) → Fin 2`, and coordinate projections `coordFun f v` (`f^v`) of self-maps
   `f : (V → Fin 2) → (V → Fin 2)`.
2. **Functions respecting a digraph and dangerous digraphs**:
   the predicate `Respects G f` requiring each coordinate `f^v` to be independent of the complement
   of `G.outNeighborSet v`, the set `respectingSet G` (`\mathfrak{R}(G)`), dangerous digraphs
   `IsDangerous G` admitting a fixed-point-free respecting function, and the inverse-image
   identity `respectsInvImage_fixedPointFreeSet` expressing dangerous digraphs as
   `\mathfrak{R}^{-1}(\mathfrak{F})`.
3. **Subgraph monotonicity, embeddings, isomorphism invariance, and directed cycles**:
   monotonicity under spanning subdigraphs, induced subdigraphs, and embeddings
   (`isDangerous_mono`, `isDangerous_of_induce`, `isDangerous_of_embedding`), invariance under
   digraph isomorphism (`isDangerous_iff_of_iso`), the forbidding characterization
   `compl_respectsInvImage_fixedPointFreeSet_eq_forbidding`, non-dangerousness of `⊥` and
   empty-vertex digraphs, equivalence between non-acyclicity and existence of a directed cycle
   (`not_isAcyclic_iff_exists_isDirectedCycle`), and dangerousness of every digraph containing a
   directed cycle (`isDangerous_of_isDirectedCycle`).
4. **Finite-subset partial fixed points and finite characterization**:
   existence of partial fixed points on arbitrary finite vertex subsets of acyclic digraphs
   matching any prescribed assignment outside the subset
   (`exists_eq_on_finset_of_isAcyclic_of_respects`), yielding the complete characterization of
   finite dangerous digraphs as those containing a directed cycle
   (`isDangerous_iff_exists_isDirectedCycle_of_finite`, `compl_isDangerous_eq_isAcyclic_of_finite`,
   `compl_respectsInvImage_fixedPointFreeSet_eq_no_directedCycle_of_finite`).
5. **Yablo's infinite acyclic dangerous digraph and finite witnesses**:
   the strict order digraph `yabloDigraph` on `ℕ` (`i < j`), proved nonempty, acyclic, not
   out-locally finite, and dangerous (`yabloDigraph_ne_bot`, `isAcyclic_yabloDigraph`,
   `not_isOutLocallyFinite_yabloDigraph`, `isDangerous_yabloDigraph`), together with finite
   non-degenerate witnesses (`exists_fin_three_dangerous_and_acyclic_witnesses`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `assignPatch`, `IsIndepOf`, `isIndepOf_iff_const_on_assignPatch`, `coordFun`
- `Respects`, `respectingSet`, `IsDangerous`
- `respectsInv`, `fixedPointFreeSet`, `respectsInvImage`, `respectsInvImage_fixedPointFreeSet`
- `isDangerous_mono`, `isDangerous_of_induce`, `isDangerous_of_embedding`,
  `isDangerous_of_hom_injective`, `isDangerous_iff_of_iso`,
  `compl_respectsInvImage_fixedPointFreeSet_eq_forbidding`
- `not_isAcyclic_iff_exists_isDirectedCycle`, `isAcyclic_iff_not_exists_isDirectedCycle`,
  `isDangerous_of_isDirectedCycle`, `isDangerous_of_not_isAcyclic`
- `exists_eq_on_finset_of_isAcyclic_of_respects`, `exists_fixedPt_of_isAcyclic_of_finite`,
  `not_isDangerous_of_isAcyclic_of_finite`, `isDangerous_iff_not_isAcyclic_of_finite`,
  `isDangerous_iff_exists_isDirectedCycle_of_finite`, `compl_isDangerous_eq_isAcyclic_of_finite`,
  `compl_respectsInvImage_fixedPointFreeSet_eq_no_directedCycle_of_finite`
- `yabloDigraph`, `yabloDigraph_ne_bot`, `isAcyclic_yabloDigraph`,
  `not_isOutLocallyFinite_yabloDigraph`, `isDangerous_yabloDigraph`
- `exists_fin_three_dangerous_and_acyclic_witnesses`

## Source correspondence

- Section 1 (`FixedPoint.tex`, lines 77–81, `\cite{yablo93}`): binary assignment conventions
  `V → Fin 2` and Yablo's infinite acyclic paradox digraph (`yabloDigraph`,
  `yabloDigraph_ne_bot`, `isAcyclic_yabloDigraph`, `not_isOutLocallyFinite_yabloDigraph`,
  `isDangerous_yabloDigraph`).
- Section 2 (`FixedPoint.tex`, lines 84–90): `assignPatch`, `IsIndepOf`,
  `isIndepOf_iff_const_on_assignPatch`, `coordFun`, `Respects`, `respectingSet`.
- Section 2, Definition 1 (`FixedPoint.tex`, lines 91–93): `IsDangerous`,
  `isDangerous_iff_exists_fixedPoints_eq_empty`.
- Section 2 (`FixedPoint.tex`, lines 95–96) and Section 3 (`FixedPoint.tex`, line 123):
  `respectsInv`, `fixedPointFreeSet`, `respectsInvImage`, `respectsInvImage_fixedPointFreeSet`,
  `isDangerous_mono`, `isDangerous_of_induce`, `isDangerous_of_embedding`,
  `isDangerous_of_hom_injective`, `isDangerous_iff_of_iso`,
  `compl_respectsInvImage_fixedPointFreeSet_eq_forbidding`,
  `not_isAcyclic_iff_exists_isDirectedCycle`, `isDangerous_of_isDirectedCycle`,
  `exists_eq_on_finset_of_isAcyclic_of_respects`,
  `isDangerous_iff_exists_isDirectedCycle_of_finite`, `compl_isDangerous_eq_isAcyclic_of_finite`,
  `compl_respectsInvImage_fixedPointFreeSet_eq_no_directedCycle_of_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04626

open Function Relation Digraph

/-! ### Section 1: Assignment Patches and Coordinate Independence -/

section PatchesAndIndependence
variable {V : Type*}

/-- For a binary assignment `α : V → Fin 2` and a vertex set `I : Set V`, the assignment patch
`assignPatch α I` (`α^I`) consists of all assignments agreeing with `α` outside `I`. -/
@[expose] def assignPatch (α : V → Fin 2) (I : Set V) : Set (V → Fin 2) :=
  {β | ∀ x ∈ Set.univ \ I, β x = α x}

/-- Definitional unfolding of `assignPatch`. -/
lemma assignPatch_def (α : V → Fin 2) (I : Set V) :
    assignPatch α I = {β | ∀ x ∈ Set.univ \ I, β x = α x} := rfl

@[simp, grind =]
theorem mem_assignPatch_iff {α β : V → Fin 2} {I : Set V} :
    β ∈ assignPatch α I ↔ ∀ x ∈ Set.univ \ I, β x = α x := .rfl

/-- An assignment `β` lies in `assignPatch α I` if and only if `β x = α x` for all `x ∉ I`. -/
theorem mem_assignPatch_iff_forall_notMem {α β : V → Fin 2} {I : Set V} :
    β ∈ assignPatch α I ↔ ∀ x, x ∉ I → β x = α x := by
  simp

/-- Every assignment belongs to its own patch `assignPatch α I`. -/
theorem self_mem_assignPatch (α : V → Fin 2) (I : Set V) : α ∈ assignPatch α I :=
  fun _ _ ↦ rfl

@[simp]
theorem assignPatch_empty (α : V → Fin 2) : assignPatch α ∅ = {α} := by
  ext β
  simp [funext_iff]

@[simp]
theorem assignPatch_univ (α : V → Fin 2) : assignPatch α Set.univ = Set.univ := by
  ext β
  simp

/-- Assignment patches grow monotonically as the free coordinate set `I` enlarges. -/
@[gcongr, mono]
theorem assignPatch_mono {α : V → Fin 2} {I J : Set V} (hIJ : I ⊆ J) :
    assignPatch α I ⊆ assignPatch α J :=
  fun _ hβ x hx ↦ hβ x ⟨hx.1, fun hxI ↦ hx.2 (hIJ hxI)⟩

/-- Two assignment patches `assignPatch α₁ I` and `assignPatch α₂ I` coincide if and only if `α₁`
and `α₂` agree outside `I`. -/
theorem assignPatch_eq_iff {α₁ α₂ : V → Fin 2} {I : Set V} :
    assignPatch α₁ I = assignPatch α₂ I ↔ ∀ x, x ∉ I → α₁ x = α₂ x := by
  constructor
  · intro h x hx
    have hmem : α₁ ∈ assignPatch α₂ I := h ▸ self_mem_assignPatch α₁ I
    exact mem_assignPatch_iff_forall_notMem.mp hmem x hx
  · intro h
    ext β
    simp only [mem_assignPatch_iff_forall_notMem]
    exact forall₂_congr fun x hx ↦ by rw [h x hx]

/-- A Boolean functional `g : (V → Fin 2) → Fin 2` is independent of `I : Set V` if `g` is constant
on `assignPatch α I` for every assignment `α : V → Fin 2`. -/
@[expose] def IsIndepOf (g : (V → Fin 2) → Fin 2) (I : Set V) : Prop :=
  ∀ α : V → Fin 2, ∀ β ∈ assignPatch α I, g β = g α

/-- Definitional unfolding of `IsIndepOf`. -/
lemma isIndepOf_def (g : (V → Fin 2) → Fin 2) (I : Set V) :
    IsIndepOf g I = ∀ α : V → Fin 2, ∀ β ∈ assignPatch α I, g β = g α := rfl

@[grind =]
theorem isIndepOf_iff {g : (V → Fin 2) → Fin 2} {I : Set V} :
    IsIndepOf g I ↔ ∀ α : V → Fin 2, ∀ β ∈ assignPatch α I, g β = g α := .rfl

/-- A Boolean functional `g` is independent of `I` if and only if `g` takes equal values on any
two members of `assignPatch α I` for every `α : V → Fin 2`. -/
theorem isIndepOf_iff_const_on_assignPatch {g : (V → Fin 2) → Fin 2} {I : Set V} :
    IsIndepOf g I ↔
      ∀ α : V → Fin 2, ∀ β₁ ∈ assignPatch α I, ∀ β₂ ∈ assignPatch α I, g β₁ = g β₂ :=
  ⟨fun h α β₁ hβ₁ β₂ hβ₂ ↦ (h α β₁ hβ₁).trans (h α β₂ hβ₂).symm,
    fun h α β hβ ↦ h α β hβ α (self_mem_assignPatch α I)⟩

/-- A Boolean functional `g` is independent of `I` if and only if `g β = g α` whenever `β` and `α`
agree at all coordinates outside `I`. -/
theorem isIndepOf_iff_eq_of_eq_on_compl {g : (V → Fin 2) → Fin 2} {I : Set V} :
    IsIndepOf g I ↔ ∀ α β : V → Fin 2, (∀ x, x ∉ I → β x = α x) → g β = g α := by
  simp_rw [isIndepOf_iff, mem_assignPatch_iff_forall_notMem]

@[simp]
theorem isIndepOf_empty (g : (V → Fin 2) → Fin 2) : IsIndepOf g ∅ := by
  simp [isIndepOf_iff]

/-- A Boolean functional `g` is independent of `Set.univ` if and only if `g` is constant. -/
theorem isIndepOf_univ_iff_exists_const {g : (V → Fin 2) → Fin 2} :
    IsIndepOf g Set.univ ↔ ∃ c : Fin 2, ∀ α : V → Fin 2, g α = c := by
  rw [isIndepOf_iff]
  refine ⟨fun h ↦ ⟨g 0, fun α ↦ h 0 α (by simp)⟩, ?_⟩
  rintro ⟨c, hc⟩ α β _
  rw [hc β, hc α]

/-- Coordinate independence is downward closed with respect to subset inclusion. -/
theorem isIndepOf_anti {g : (V → Fin 2) → Fin 2} {I J : Set V} (hIJ : I ⊆ J)
    (hJ : IsIndepOf g J) : IsIndepOf g I :=
  fun α β hβ ↦ hJ α β (assignPatch_mono hIJ hβ)

/-- The `v`-th coordinate functional `f^v : (V → Fin 2) → Fin 2` of a self-map
`f : (V → Fin 2) → (V → Fin 2)`. -/
@[expose] def coordFun (f : (V → Fin 2) → (V → Fin 2)) (v : V) : (V → Fin 2) → Fin 2 :=
  fun x ↦ f x v

/-- Definitional unfolding of `coordFun`. -/
lemma coordFun_def (f : (V → Fin 2) → (V → Fin 2)) (v : V) :
    coordFun f v = fun x ↦ f x v := rfl

@[simp, grind =]
theorem coordFun_apply (f : (V → Fin 2) → (V → Fin 2)) (v : V) (x : V → Fin 2) :
    coordFun f v x = f x v := rfl

end PatchesAndIndependence

/-! ### Section 2: Functions Respecting a Digraph and Dangerous Digraphs -/

section RespectingAndDangerous
variable {V : Type*}

/-- A map `f : (V → Fin 2) → (V → Fin 2)` respects a digraph `G` if for every vertex `v : V`, the
coordinate functional `coordFun f v` is independent of `Set.univ \ G.outNeighborSet v`. -/
@[expose] def Respects (G : Digraph V) (f : (V → Fin 2) → (V → Fin 2)) : Prop :=
  ∀ v : V, IsIndepOf (coordFun f v) (Set.univ \ G.outNeighborSet v)

/-- Definitional unfolding of `Respects`. -/
lemma respects_def (G : Digraph V) (f : (V → Fin 2) → (V → Fin 2)) :
    Respects G f = ∀ v : V, IsIndepOf (coordFun f v) (Set.univ \ G.outNeighborSet v) := rfl

@[grind =]
theorem respects_iff {G : Digraph V} {f : (V → Fin 2) → (V → Fin 2)} :
    Respects G f ↔ ∀ v : V, IsIndepOf (coordFun f v) (Set.univ \ G.outNeighborSet v) := .rfl

/-- A map `f` respects `G` if and only if for every vertex `v`, the value `f x v` depends only on
the restriction of `x` to `G.outNeighborSet v`. -/
theorem respects_iff_eq_of_eq_on_outNeighborSet {G : Digraph V}
    {f : (V → Fin 2) → (V → Fin 2)} :
    Respects G f ↔
      ∀ v : V, ∀ x y : V → Fin 2, (∀ w ∈ G.outNeighborSet v, y w = x w) → f y v = f x v := by
  simp [respects_iff, isIndepOf_iff_eq_of_eq_on_compl]

/-- If `f` respects `G` and two assignments `x, y` agree on `G.outNeighborSet v`, then
`f y v = f x v`. -/
theorem respects_eq_of_eq_on_outNeighborSet {G : Digraph V} {f : (V → Fin 2) → (V → Fin 2)}
    (hf : Respects G f) {v : V} {x y : V → Fin 2}
    (hxy : ∀ w ∈ G.outNeighborSet v, y w = x w) : f y v = f x v :=
  respects_iff_eq_of_eq_on_outNeighborSet.mp hf v x y hxy

/-- Every constant self-map respects every digraph. -/
theorem respects_const (G : Digraph V) (c : V → Fin 2) : Respects G (fun _ ↦ c) :=
  respects_iff_eq_of_eq_on_outNeighborSet.mpr fun _ _ _ _ ↦ rfl

/-- If `H ≤ G`, every map respecting `H` also respects `G`. -/
theorem respects_mono {H G : Digraph V} {f : (V → Fin 2) → (V → Fin 2)} (hle : H ≤ G)
    (hf : Respects H f) : Respects G f :=
  respects_iff_eq_of_eq_on_outNeighborSet.mpr fun _ _ _ hxy ↦
    respects_eq_of_eq_on_outNeighborSet hf fun w hw ↦ hxy w (hle hw)

/-- A map respects the empty digraph `⊥` if and only if it is constant. -/
theorem respects_bot_iff {f : (V → Fin 2) → (V → Fin 2)} :
    Respects (⊥ : Digraph V) f ↔ ∃ c : V → Fin 2, ∀ x : V → Fin 2, f x = c := by
  refine ⟨fun hf ↦ ⟨f 0, fun x ↦ funext fun v ↦ ?_⟩, ?_⟩
  · exact respects_eq_of_eq_on_outNeighborSet hf fun w hw ↦ (Set.notMem_empty w hw).elim
  · rintro ⟨c, hc⟩
    have hfc : f = fun _ ↦ c := funext hc
    rw [hfc]
    exact respects_const ⊥ c

@[simp]
theorem respects_top (f : (V → Fin 2) → (V → Fin 2)) : Respects (⊤ : Digraph V) f :=
  respects_iff_eq_of_eq_on_outNeighborSet.mpr fun _ _ _ hxy ↦ by
    rw [funext fun w ↦ hxy w trivial]

/-- The set `respectingSet G` (`\mathfrak{R}(G)`) of all self-maps `f : (V → Fin 2) → (V → Fin 2)`
that respect `G`. -/
@[expose] def respectingSet (G : Digraph V) : Set ((V → Fin 2) → (V → Fin 2)) :=
  {f | Respects G f}

/-- Definitional unfolding of `respectingSet`. -/
lemma respectingSet_def (G : Digraph V) : respectingSet G = {f | Respects G f} := rfl

@[simp, grind =]
theorem mem_respectingSet_iff {G : Digraph V} {f : (V → Fin 2) → (V → Fin 2)} :
    f ∈ respectingSet G ↔ Respects G f := .rfl

/-- Spanning subdigraph inclusion induces inclusion of sets of respecting maps. -/
@[gcongr, mono]
theorem respectingSet_mono {H G : Digraph V} (hle : H ≤ G) :
    respectingSet H ⊆ respectingSet G :=
  fun _ hf ↦ respects_mono hle hf

@[simp]
theorem respectingSet_top : respectingSet (⊤ : Digraph V) = Set.univ :=
  Set.eq_univ_of_forall respects_top

/-- A digraph `G` is dangerous if `respectingSet G` contains a fixed-point-free function. -/
@[expose] def IsDangerous (G : Digraph V) : Prop :=
  ∃ f ∈ respectingSet G, ∀ x : V → Fin 2, f x ≠ x

/-- Definitional unfolding of `IsDangerous`. -/
lemma isDangerous_def (G : Digraph V) :
    IsDangerous G = ∃ f ∈ respectingSet G, ∀ x : V → Fin 2, f x ≠ x := rfl

@[grind =]
theorem isDangerous_iff {G : Digraph V} :
    IsDangerous G ↔ ∃ f ∈ respectingSet G, ∀ x : V → Fin 2, f x ≠ x := .rfl

/-- Characterization of `IsDangerous` via emptiness of `Function.fixedPoints`. -/
theorem isDangerous_iff_exists_fixedPoints_eq_empty {G : Digraph V} :
    IsDangerous G ↔ ∃ f ∈ respectingSet G, Function.fixedPoints f = ∅ := by
  simp_rw [isDangerous_iff, Set.eq_empty_iff_forall_notMem, Function.mem_fixedPoints_iff]

/-- For a self-map `f : (V → Fin 2) → (V → Fin 2)`, `respectsInv f` (`\mathfrak{R}^{-1}(f)`) is the
set of digraphs `G` on `V` respected by `f`. -/
@[expose] def respectsInv (f : (V → Fin 2) → (V → Fin 2)) : Set (Digraph V) :=
  {G | f ∈ respectingSet G}

/-- Definitional unfolding of `respectsInv`. -/
lemma respectsInv_def (f : (V → Fin 2) → (V → Fin 2)) :
    respectsInv f = {G | f ∈ respectingSet G} := rfl

@[simp, grind =]
theorem mem_respectsInv_iff {f : (V → Fin 2) → (V → Fin 2)} {G : Digraph V} :
    G ∈ respectsInv f ↔ f ∈ respectingSet G := .rfl

/-- The set `fixedPointFreeSet V` (`\mathfrak{F}`) of all fixed-point-free maps on `V → Fin 2`. -/
@[expose] def fixedPointFreeSet (V : Type*) : Set ((V → Fin 2) → (V → Fin 2)) :=
  {f | ∀ x : V → Fin 2, f x ≠ x}

/-- Definitional unfolding of `fixedPointFreeSet`. -/
lemma fixedPointFreeSet_def (V : Type*) :
    fixedPointFreeSet V = {f | ∀ x : V → Fin 2, f x ≠ x} := rfl

@[simp, grind =]
theorem mem_fixedPointFreeSet_iff {f : (V → Fin 2) → (V → Fin 2)} :
    f ∈ fixedPointFreeSet V ↔ ∀ x : V → Fin 2, f x ≠ x := .rfl

/-- For a family `F` of self-maps on `V → Fin 2`, `respectsInvImage F` (`\mathfrak{R}^{-1}(F)`) is
the set of digraphs on `V` respected by at least one member of `F`. -/
@[expose] def respectsInvImage (F : Set ((V → Fin 2) → (V → Fin 2))) : Set (Digraph V) :=
  {G | ∃ f ∈ F, G ∈ respectsInv f}

/-- Definitional unfolding of `respectsInvImage`. -/
lemma respectsInvImage_def (F : Set ((V → Fin 2) → (V → Fin 2))) :
    respectsInvImage F = {G | ∃ f ∈ F, G ∈ respectsInv f} := rfl

@[simp, grind =]
theorem mem_respectsInvImage_iff {F : Set ((V → Fin 2) → (V → Fin 2))} {G : Digraph V} :
    G ∈ respectsInvImage F ↔ ∃ f ∈ F, G ∈ respectsInv f := .rfl

/-- The inverse image `\mathfrak{R}^{-1}(\mathfrak{F})` of the fixed-point-free maps is precisely
the set of dangerous digraphs on `V`. -/
theorem respectsInvImage_fixedPointFreeSet :
    respectsInvImage (fixedPointFreeSet V) = {G : Digraph V | IsDangerous G} := by
  ext G
  simp [isDangerous_iff, and_comm]

end RespectingAndDangerous

/-! ### Section 3: Subgraph Monotonicity, Embeddings, Isomorphisms, and Boundary Cases -/

section MonotonicityAndIso
variable {V : Type*}

/-- Dangerousness is upward closed under spanning subdigraph inclusion. -/
theorem isDangerous_mono {H G : Digraph V} (hle : H ≤ G) : IsDangerous H → IsDangerous G := by
  rintro ⟨f, hf, hfp⟩
  exact ⟨f, respectingSet_mono hle hf, hfp⟩

/-- If an induced subdigraph `G.induce S` is dangerous, then `G` is dangerous. -/
theorem isDangerous_of_induce {G : Digraph V} {S : Set V} :
    IsDangerous (G.induce S) → IsDangerous G := by
  classical
  rintro ⟨f₀, hf₀, hfp₀⟩
  let f : (V → Fin 2) → (V → Fin 2) := fun x v ↦
    if hv : v ∈ S then f₀ (fun u : S ↦ x u.1) ⟨v, hv⟩ else 0
  have hf_app (x : V → Fin 2) (v : V) :
      f x v = if hv : v ∈ S then f₀ (fun u : S ↦ x u.1) ⟨v, hv⟩ else 0 := rfl
  refine ⟨f, mem_respectingSet_iff.mpr ?_, fun x hx ↦ ?_⟩
  · refine respects_iff_eq_of_eq_on_outNeighborSet.mpr fun v x y hxy ↦ ?_
    rw [hf_app, hf_app]
    split_ifs with hv
    · exact respects_eq_of_eq_on_outNeighborSet (mem_respectingSet_iff.mp hf₀) fun w hw ↦
        hxy w.1 (induce_adj.mp hw)
    · rfl
  · apply hfp₀ (fun u : S ↦ x u.1)
    funext u
    have hfu : f x u.1 = x u.1 := congrFun hx u.1
    simp only [hf_app, u.2, ↓reduceDIte] at hfu
    exact hfu

private lemma isDangerous_imp_of_iso {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (hG : IsDangerous G) : IsDangerous H := by
  rcases hG with ⟨f, hf, hfp⟩
  let f' : (W → Fin 2) → (W → Fin 2) := fun y w ↦ f (y ∘ φ) (φ.symm w)
  have hf'_app (y : W → Fin 2) (w : W) : f' y w = f (y ∘ φ) (φ.symm w) := rfl
  refine ⟨f', mem_respectingSet_iff.mpr ?_, fun y hy ↦ ?_⟩
  · refine respects_iff_eq_of_eq_on_outNeighborSet.mpr fun w y₁ y₂ hy₁₂ ↦ ?_
    refine respects_eq_of_eq_on_outNeighborSet (mem_respectingSet_iff.mp hf) fun u hu ↦ ?_
    have hadj : H.Adj w (φ u) := by
      have hmap : H.Adj (φ (φ.symm w)) (φ u) := φ.map_rel_iff.mpr hu
      rwa [φ.apply_symm_apply] at hmap
    exact hy₁₂ (φ u) hadj
  · apply hfp (y ∘ φ)
    funext v
    have hfv : f' y (φ v) = y (φ v) := congrFun hy (φ v)
    rw [hf'_app, φ.symm_apply_apply] at hfv
    exact hfv

/-- Digraph isomorphisms preserve and reflect dangerousness. -/
theorem isDangerous_iff_of_iso {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    IsDangerous G ↔ IsDangerous H :=
  ⟨isDangerous_imp_of_iso φ, isDangerous_imp_of_iso φ.symm⟩

/-- If `H` embeds into `G` as an induced subdigraph and `H` is dangerous, then `G` is dangerous. -/
theorem isDangerous_of_embedding {V W : Type*} {H : Digraph W} {G : Digraph V}
    (φ : H.Embedding G) : IsDangerous H → IsDangerous G := by
  intro hH
  let ψ : H.Iso (G.induce (Set.range φ)) :=
    { toEquiv := Equiv.ofInjective φ φ.injective
      map_rel_iff' := induce_adj.trans φ.map_rel_iff }
  exact isDangerous_of_induce ((isDangerous_iff_of_iso ψ).mp hH)

/-- If `H` maps into `G` via an injective digraph homomorphism (so `H` is isomorphic to a
not-necessarily-induced subdigraph of `G`) and `H` is dangerous, then `G` is dangerous. -/
theorem isDangerous_of_hom_injective {V W : Type*} {H : Digraph W} {G : Digraph V}
    (φ : H.Hom G) (hφ : Function.Injective φ) : IsDangerous H → IsDangerous G := by
  intro hH
  let e := Equiv.ofInjective φ hφ
  let H' : Digraph (Set.range φ) :=
    { Adj := fun x y ↦ H.Adj (e.symm x) (e.symm y) }
  let ψ : H.Iso H' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [H', e] }
  have hH' : IsDangerous H' := (isDangerous_iff_of_iso ψ).mp hH
  have hle : H' ≤ G.induce (Set.range φ) := by
    intro x y hxy
    refine induce_adj.mpr ?_
    have hx : φ (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    have hy : φ (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [← hx, ← hy]
    exact φ.map_rel hxy
  exact isDangerous_of_induce (isDangerous_mono hle hH')

/-- The complement of `\mathfrak{R}^{-1}(\mathfrak{F})` consists precisely of the digraphs
containing no dangerous spanning subdigraph. -/
theorem compl_respectsInvImage_fixedPointFreeSet_eq_forbidding :
    (respectsInvImage (fixedPointFreeSet V))ᶜ =
      {G : Digraph V | ∀ H ∈ respectsInvImage (fixedPointFreeSet V), ¬ (H ≤ G)} := by
  ext G
  simp only [Set.mem_compl_iff, respectsInvImage_fixedPointFreeSet, Set.mem_ofPred_eq]
  exact ⟨fun hG H hH hle ↦ hG (isDangerous_mono hle hH), fun h hG ↦ h G hG le_rfl⟩

/-- The empty digraph `⊥` has no outgoing arcs and is never dangerous. -/
theorem not_isDangerous_bot : ¬ IsDangerous (⊥ : Digraph V) := by
  rintro ⟨f, hf, hfp⟩
  obtain ⟨c, hc⟩ := respects_bot_iff.mp (mem_respectingSet_iff.mp hf)
  exact hfp c (hc c)

/-- No digraph on an empty vertex type is dangerous, since `V → Fin 2` has a single element. -/
theorem not_isDangerous_of_isEmpty [IsEmpty V] (G : Digraph V) : ¬ IsDangerous G := by
  rintro ⟨f, -, hfp⟩
  exact hfp 0 (Subsingleton.elim (f 0) 0)

end MonotonicityAndIso

/-! ### Section 4: Directed Cycles, Acyclicity, and Dangerousness -/

section DirectedCycles
variable {V : Type*}

private lemma reflTransGen_head_getLast_of_isChain {G : Digraph V} :
    ∀ {L : List V} (hL : L ≠ []), L.IsChain G.Adj →
      ReflTransGen G.Adj (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => .refl
  | a :: b :: t, _, hchain => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hchain
    exact .head hab (reflTransGen_head_getLast_of_isChain (List.cons_ne_nil b t) hbt)

/-- A digraph fails to be acyclic if and only if it contains a directed cycle (`IsDirectedCycle`).
-/
theorem not_isAcyclic_iff_exists_isDirectedCycle {G : Digraph V} :
    ¬ G.IsAcyclic ↔ ∃ C : List V, G.IsDirectedCycle C := by
  constructor
  · intro hnot
    have hex : ∃ (v : V) (c : TauCeti.ArrowWalk G.AdjHom v v), c.IsCycle := by
      rwa [isAcyclic_iff_not_exists_isCycle, Classical.not_not] at hnot
    obtain ⟨v, c, hc⟩ := hex
    obtain ⟨hpos, hnd_tail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
    cases c with
    | nil => exact (Nat.lt_irrefl 0 hpos).elim
    | @cons u _ p e =>
      let p' : TauCeti.ArrowWalk G.AdjHom v u := p
      have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ v u p'
      have hhead : p'.vertices.head hne = v :=
        @Quiver.Path.vertices_head_eq V ⟨G.AdjHom⟩ v u p' hne
      have hlast : p'.vertices.getLast hne = u :=
        @Quiver.Path.vertices_getLast V ⟨G.AdjHom⟩ v u p' hne
      rw [@TauCeti.ArrowWalk.vertices_cons V G.AdjHom v u v p' e, List.concat_eq_append,
        List.tail_append_of_ne_nil hne] at hnd_tail
      have hp_eq : p'.vertices = v :: p'.vertices.tail := by
        conv_lhs => rw [← List.cons_head_tail hne]
        rw [hhead]
      have hp_nd : p'.vertices.Nodup := by
        rw [hp_eq, List.nodup_cons]
        exact ⟨fun hv ↦
            (List.nodup_append.mp hnd_tail).2.2 v hv v (List.mem_singleton_self v) rfl,
          (List.nodup_append.mp hnd_tail).1⟩
      refine ⟨p'.vertices, isDirectedCycle_iff.mpr ⟨hne, hp_nd, Digraph.isChain_vertices p', ?_⟩⟩
      rw [hlast, hhead]
      exact e.down
  · rintro ⟨C, hC⟩ hacyc
    have hreach := reflTransGen_head_getLast_of_isChain hC.ne_nil hC.isChain
    exact hacyc.not_transGen_self (C.head hC.ne_nil) (TransGen.tail' hreach hC.adj_getLast_head)

/-- A digraph is acyclic if and only if it contains no directed cycle (`IsDirectedCycle`). -/
theorem isAcyclic_iff_not_exists_isDirectedCycle {G : Digraph V} :
    G.IsAcyclic ↔ ¬ ∃ C : List V, G.IsDirectedCycle C := by
  rw [← not_isAcyclic_iff_exists_isDirectedCycle, Classical.not_not]

/-- Every digraph containing a directed cycle is dangerous. -/
theorem isDangerous_of_isDirectedCycle {G : Digraph V} {C : List V} (hC : G.IsDirectedCycle C) :
    IsDangerous G := by
  classical
  let n := C.length
  have hn : 0 < n := List.length_pos_iff.mpr hC.ne_nil
  let nextIdx (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  have hadj_next (i : Fin n) : G.Adj (C[i.1]'i.2) (C[(nextIdx i).1]'(nextIdx i).2) := by
    by_cases hlt : i.1 + 1 < n
    · have hmod : (nextIdx i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using List.isChain_iff_getElem.mp hC.isChain i.1 (by omega)
    · have hmod : (nextIdx i).1 = 0 := by
        change (i.1 + 1) % n = 0
        rw [show i.1 + 1 = n by omega, Nat.mod_self]
      have hlast : C[i.1]'i.2 = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hhead : C[(nextIdx i).1]'(nextIdx i).2 = C.head hC.ne_nil := by
        rw [List.head_eq_getElem_zero]
        congr 1
      rw [hlast, hhead]
      exact hC.adj_getLast_head
  let f : (V → Fin 2) → (V → Fin 2) := fun x v ↦
    if hv : ∃ i : Fin n, C[i.1]'i.2 = v then
      let i := hv.choose
      let nextVal := x (C[(nextIdx i).1]'(nextIdx i).2)
      if i.1 = 0 then 1 - nextVal else nextVal
    else 0
  have hf_app (x : V → Fin 2) (v : V) :
      f x v =
        if hv : ∃ i : Fin n, C[i.1]'i.2 = v then
          let i := hv.choose
          let nextVal := x (C[(nextIdx i).1]'(nextIdx i).2)
          if i.1 = 0 then 1 - nextVal else nextVal
        else 0 := rfl
  have hf_cycle (x : V → Fin 2) (i : Fin n) :
      f x (C[i.1]'i.2) =
        if i.1 = 0 then 1 - x (C[(nextIdx i).1]'(nextIdx i).2)
        else x (C[(nextIdx i).1]'(nextIdx i).2) := by
    have hex : ∃ j : Fin n, C[j.1]'j.2 = C[i.1]'i.2 := ⟨i, rfl⟩
    have hchoose : hex.choose = i :=
      (List.nodup_iff_injective_getElem.mp hC.nodup) hex.choose_spec
    simp only [hf_app, hex, ↓reduceDIte, hchoose]
  refine ⟨f, mem_respectingSet_iff.mpr ?_, fun x hx ↦ ?_⟩
  · refine respects_iff_eq_of_eq_on_outNeighborSet.mpr fun v x y hxy ↦ ?_
    by_cases hv : ∃ i : Fin n, C[i.1]'i.2 = v
    · simp only [hf_app, hv, ↓reduceDIte]
      have hadj : G.Adj v (C[(nextIdx hv.choose).1]'(nextIdx hv.choose).2) :=
        (congrArg (fun u ↦ G.Adj u _) hv.choose_spec).mp (hadj_next hv.choose)
      rw [hxy _ (mem_outNeighborSet_iff.mpr hadj)]
    · simp only [hf_app, hv, ↓reduceDIte]
  · have hstep (i : Fin n) :
        x (C[i.1]'i.2) =
          if i.1 = 0 then 1 - x (C[(nextIdx i).1]'(nextIdx i).2)
          else x (C[(nextIdx i).1]'(nextIdx i).2) := by
      rw [← congrFun hx (C[i.1]'i.2), hf_cycle]
    have hconst : ∀ m : ℕ, 1 ≤ m → m ≤ n →
        x (C[1 % n]'(Nat.mod_lt 1 hn)) = x (C[m % n]'(Nat.mod_lt m hn)) := by
      intro m hm1 hmn
      induction m, hm1 using Nat.le_induction with
      | base => rfl
      | succ k hk1 ih =>
        have hkn : k < n := by omega
        have hk_ne : k ≠ 0 := by omega
        have hmod_k : k % n = k := Nat.mod_eq_of_lt hkn
        have hstep_k := hstep ⟨k, hkn⟩
        simp only [hk_ne, ↓reduceIte, nextIdx] at hstep_k
        refine (ih hkn.le).trans ?_
        simpa [hmod_k] using hstep_k
    have h10 : x (C[1 % n]'(Nat.mod_lt 1 hn)) = x (C[0]'hn) := by
      simpa [Nat.mod_self] using hconst n hn le_rfl
    have h0 := hstep ⟨0, hn⟩
    simp only [↓reduceIte, nextIdx, zero_add] at h0
    rw [h10] at h0
    have hflip : ∀ a : Fin 2, a ≠ 1 - a := by decide
    exact hflip (x (C[0]'hn)) h0

/-- Every non-acyclic digraph is dangerous. -/
theorem isDangerous_of_not_isAcyclic {G : Digraph V} (h : ¬ G.IsAcyclic) : IsDangerous G :=
  isDangerous_of_isDirectedCycle (not_isAcyclic_iff_exists_isDirectedCycle.mp h).choose_spec

end DirectedCycles

/-! ### Section 5: Finite-Subset Partial Fixed Points and Finite Characterization -/

section FiniteCharacterization
variable {V : Type*}

/-- On an acyclic digraph `G`, for every finite vertex subset `F`, every assignment `c : V → Fin 2`,
and every map `f` respecting `G`, there exists an assignment `x : V → Fin 2` agreeing with `c`
outside `F` and satisfying `f x v = x v` for all `v ∈ F`. -/
theorem exists_eq_on_finset_of_isAcyclic_of_respects {G : Digraph V} (hG : G.IsAcyclic)
    (F : Finset V) (c : V → Fin 2) {f : (V → Fin 2) → (V → Fin 2)} (hf : Respects G f) :
    ∃ x : V → Fin 2, (∀ v, v ∉ F → x v = c v) ∧ ∀ v ∈ F, f x v = x v := by
  classical
  suffices h : ∀ (n : ℕ) (F : Finset V) (c : V → Fin 2), F.card = n →
      ∃ x : V → Fin 2, (∀ v, v ∉ F → x v = c v) ∧ ∀ v ∈ F, f x v = x v from
    h F.card F c rfl
  intro n
  induction n with
  | zero =>
    intro F c hcard
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨c, fun _ _ ↦ rfl, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
  | succ n ih =>
    intro F c hcard
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty (F : Set V) := hFne.coe_sort
    obtain ⟨s, hs⟩ := (hG.induce (F : Set V)).exists_isSink
    have hs_out : ∀ w ∈ G.outNeighborSet s.1, w ∉ F := fun w hw hwF ↦
      hs.not_adj ⟨w, hwF⟩ (induce_adj.mpr hw)
    let F' : Finset V := F.erase s.1
    let c' : V → Fin 2 := Function.update c s.1 (f c s.1)
    have hcard' : F'.card = n := by
      have hce : (F.erase s.1).card = F.card - 1 := Finset.card_erase_of_mem s.2
      change (F.erase s.1).card = n
      omega
    obtain ⟨x, hx_out, hx_in⟩ := ih F' c' hcard'
    have hx_notMem_F : ∀ v, v ∉ F → x v = c v := by
      intro v hvF
      have hvF' : v ∉ F' := fun h ↦ hvF (Finset.erase_subset s.1 F h)
      have hv_ne : v ≠ s.1 := fun heq ↦ hvF (heq ▸ s.2)
      rw [hx_out v hvF']
      exact Function.update_of_ne hv_ne (f c s.1) c
    refine ⟨x, hx_notMem_F, fun v hvF ↦ ?_⟩
    by_cases hvs : v = s.1
    · subst hvs
      have hxs : x s.1 = f c s.1 := by
        rw [hx_out s.1 (Finset.notMem_erase s.1 F)]
        exact Function.update_self s.1 (f c s.1) c
      have hfx : f x s.1 = f c s.1 :=
        respects_eq_of_eq_on_outNeighborSet hf fun w hw ↦ hx_notMem_F w (hs_out w hw)
      exact hfx.trans hxs.symm
    · exact hx_in v (Finset.mem_erase.mpr ⟨hvs, hvF⟩)

/-- Every map respecting a finite acyclic digraph possesses a fixed point. -/
theorem exists_fixedPt_of_isAcyclic_of_finite [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : (V → Fin 2) → (V → Fin 2)} (hf : Respects G f) : ∃ x : V → Fin 2, f x = x := by
  cases nonempty_fintype V
  obtain ⟨x, -, hx⟩ := exists_eq_on_finset_of_isAcyclic_of_respects hG Finset.univ 0 hf
  exact ⟨x, funext fun v ↦ hx v (Finset.mem_univ v)⟩

/-- No finite acyclic digraph is dangerous. -/
theorem not_isDangerous_of_isAcyclic_of_finite [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    ¬ IsDangerous G := by
  rintro ⟨f, hf, hfp⟩
  obtain ⟨x, hx⟩ := exists_fixedPt_of_isAcyclic_of_finite hG (mem_respectingSet_iff.mp hf)
  exact hfp x hx

/-- A digraph on a finite vertex type is dangerous if and only if it is not acyclic. -/
theorem isDangerous_iff_not_isAcyclic_of_finite [Finite V] {G : Digraph V} :
    IsDangerous G ↔ ¬ G.IsAcyclic :=
  ⟨fun hd hG ↦ not_isDangerous_of_isAcyclic_of_finite hG hd, isDangerous_of_not_isAcyclic⟩

/-- A digraph on a finite vertex type is dangerous if and only if it contains a directed cycle. -/
theorem isDangerous_iff_exists_isDirectedCycle_of_finite [Finite V] {G : Digraph V} :
    IsDangerous G ↔ ∃ C : List V, G.IsDirectedCycle C := by
  rw [isDangerous_iff_not_isAcyclic_of_finite, not_isAcyclic_iff_exists_isDirectedCycle]

/-- On a finite vertex type, the complement of the set of dangerous digraphs is precisely the set
of acyclic digraphs. -/
theorem compl_isDangerous_eq_isAcyclic_of_finite [Finite V] :
    {G : Digraph V | IsDangerous G}ᶜ = {G : Digraph V | G.IsAcyclic} := by
  ext G
  simp [isDangerous_iff_not_isAcyclic_of_finite]

/-- On a finite vertex type, the complement of `\mathfrak{R}^{-1}(\mathfrak{F})` is precisely the
set of digraphs containing no directed cycle. -/
theorem compl_respectsInvImage_fixedPointFreeSet_eq_no_directedCycle_of_finite [Finite V] :
    (respectsInvImage (fixedPointFreeSet V))ᶜ =
      {G : Digraph V | ¬ ∃ C : List V, G.IsDirectedCycle C} := by
  rw [respectsInvImage_fixedPointFreeSet, compl_isDangerous_eq_isAcyclic_of_finite]
  ext G
  simp [isAcyclic_iff_not_exists_isDirectedCycle]

end FiniteCharacterization

/-! ### Section 6: Yablo's Infinite Acyclic Dangerous Digraph and Finite Witnesses -/

section Yablo

/-- Yablo's infinite digraph on `ℕ`, with a directed arc `i → j` whenever `i < j`. -/
@[expose] def yabloDigraph : Digraph ℕ where
  Adj i j := i < j

/-- Definitional unfolding of `yabloDigraph`. -/
lemma yabloDigraph_def : yabloDigraph = ⟨(· < ·)⟩ := rfl

@[simp, grind =]
theorem yabloDigraph_adj {i j : ℕ} : yabloDigraph.Adj i j ↔ i < j := .rfl

/-- Yablo's digraph on `ℕ` is nonempty (contains at least the arc `0 → 1`). -/
theorem yabloDigraph_ne_bot : yabloDigraph ≠ ⊥ := by
  intro h
  have hadj : (⊥ : Digraph ℕ).Adj 0 1 := h ▸ yabloDigraph_adj.mpr Nat.zero_lt_one
  exact hadj

private lemma lt_of_transGen_yabloDigraph {i j : ℕ} (h : TransGen yabloDigraph.Adj i j) :
    i < j := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih => exact ih.trans hadj

/-- Yablo's digraph on `ℕ` is acyclic. -/
theorem isAcyclic_yabloDigraph : yabloDigraph.IsAcyclic :=
  isAcyclic_iff.mpr fun i hi ↦ Nat.lt_irrefl i (lt_of_transGen_yabloDigraph hi)

/-- Yablo's digraph on `ℕ` is not out-locally finite, as every vertex has infinitely many larger
natural numbers as out-neighbors. -/
theorem not_isOutLocallyFinite_yabloDigraph : ¬ yabloDigraph.IsOutLocallyFinite := by
  intro h
  have hfin : (yabloDigraph.outNeighborSet 0).Finite := isOutLocallyFinite_iff.mp h 0
  have hinf : (Set.range Nat.succ).Infinite :=
    Set.infinite_range_of_injective Nat.succ_injective
  exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact Nat.succ_pos n))

/-- Yablo's digraph on `ℕ` is dangerous, witnessing that infinite acyclic digraphs without finite
out-neighborhoods need not have the fixed-point property for respecting functions. -/
theorem isDangerous_yabloDigraph : IsDangerous yabloDigraph := by
  classical
  let f : (ℕ → Fin 2) → (ℕ → Fin 2) := fun x i ↦ if ∀ j > i, x j = 0 then 1 else 0
  have hf_app (x : ℕ → Fin 2) (i : ℕ) :
      f x i = if ∀ j > i, x j = 0 then 1 else 0 := rfl
  refine ⟨f, mem_respectingSet_iff.mpr ?_, fun x hx ↦ ?_⟩
  · refine respects_iff_eq_of_eq_on_outNeighborSet.mpr fun i x y hxy ↦ ?_
    have heq : (∀ j > i, y j = 0) ↔ (∀ j > i, x j = 0) :=
      forall₂_congr fun j hj ↦ by rw [hxy j hj]
    rw [hf_app, hf_app]
    simp only [heq]
  · have hfx (i : ℕ) : x i = if ∀ j > i, x j = 0 then 1 else 0 := by
      rw [← congrFun hx i, hf_app]
    by_cases hall0 : ∀ i : ℕ, x i = 0
    · have h0 := hfx 0
      rw [hall0 0] at h0
      split_ifs at h0 with hgt0
      · exact Fin.zero_ne_one h0
      · exact hgt0 fun j _ ↦ hall0 j
    · push Not at hall0
      obtain ⟨i, hi⟩ := hall0
      have hgt : ∀ j > i, x j = 0 := by
        by_contra hnot
        have hxi := hfx i
        split_ifs at hxi
        exact hi hxi
      have hsucc0 : x (i + 1) = 0 := hgt (i + 1) (Nat.lt_succ_self i)
      have hx1 := hfx (i + 1)
      rw [hsucc0] at hx1
      split_ifs at hx1 with hgt1
      · exact Fin.zero_ne_one hx1
      · exact hgt1 fun k hk ↦ hgt k ((Nat.lt_succ_self i).trans hk)

/-- Non-degenerate finite witness on `Fin 3`: `directedCycle 3` is nonempty, loopless, contains a
directed cycle, and is dangerous, whereas the strict order digraph `⟨(· < ·)⟩` on `Fin 3` is
nonempty, acyclic, and not dangerous. -/
theorem exists_fin_three_dangerous_and_acyclic_witnesses :
    ∃ D₁ D₂ : Digraph (Fin 3),
      D₁ ≠ ⊥ ∧ D₁.IsLoopless ∧ (∃ C : List (Fin 3), D₁.IsDirectedCycle C) ∧ IsDangerous D₁ ∧
      D₂ ≠ ⊥ ∧ D₂.IsAcyclic ∧ ¬ IsDangerous D₂ := by
  let D₂ : Digraph (Fin 3) := ⟨(· < ·)⟩
  have hD₁_ne : directedCycle 3 ≠ ⊥ := by
    intro h
    have hadj : (⊥ : Digraph (Fin 3)).Adj 0 1 :=
      h ▸ (directedCycle_adj (0 : Fin 3) 1).mpr (by decide)
    exact hadj
  have hD₁_loop : (directedCycle 3).IsLoopless := by
    refine isLoopless_iff.mpr fun v hv ↦ ?_
    rw [directedCycle_adj] at hv
    fin_cases v <;> simp at hv
  have hD₂_ne : D₂ ≠ ⊥ := by
    intro h
    have hadj : (⊥ : Digraph (Fin 3)).Adj 0 1 := h ▸ (show (0 : Fin 3) < 1 by decide)
    exact hadj
  have hlt : ∀ {a b : Fin 3}, TransGen D₂.Adj a b → a < b := by
    intro a b h
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih => exact ih.trans hadj
  have hD₂_acyc : D₂.IsAcyclic :=
    isAcyclic_iff.mpr fun i hi ↦ lt_irrefl i (hlt hi)
  exact ⟨directedCycle 3, D₂,
    hD₁_ne, hD₁_loop, ⟨[0, 1, 2], isDirectedCycle_directedCycle_fin3⟩,
    isDangerous_of_isDirectedCycle isDirectedCycle_directedCycle_fin3,
    hD₂_ne, hD₂_acyc, not_isDangerous_of_isAcyclic_of_finite hD₂_acyc⟩

end Yablo

end Papers.arxiv_2104_04626
