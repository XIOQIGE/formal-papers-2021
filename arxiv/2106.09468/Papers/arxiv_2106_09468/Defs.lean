module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Perfect
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Divisibility

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.Coset.Card

/-!
# Core Definitions for Vertex-Regular 1-Factorizations in Infinite Graphs

This module introduces the definitions and basic API used throughout the formalization of
Costa and Traetta's paper *Vertex-regular $1$-factorizations in infinite graphs*
(`arXiv:2106.09468v1`), stated directly on canonical `Mathlib` and `PaperLib` carriers
(`SimpleGraph`, `SimpleGraph.mulCayley`, `SimpleGraph.IsKFactorization`,
`Subgroup`, and `Cardinal`).

While the source paper writes general (not necessarily abelian) groups additively and defines
`Cay[G:S]` via right differences `x - y ∈ S` (invariant under right translations), we use
Mathlib's canonical multiplicative `[Group G]` and `SimpleGraph.mulCayley S` (`u⁻¹ * v ∈ S`,
invariant under left translations via `Equiv.mulLeft`); the two conventions are canonically
isomorphic via inversion `g ↦ g⁻¹` (and `Multiplicative` for additive groups).

## Main declarations

* `IsConnectionSet`, `involutionSet`: connection sets (`1 ∉ S`, `S⁻¹ = S`) and elements of order
  `2` in a group `G`.
* `completeEquipartiteGraphCard`, `IsCompleteEquipartite`: the complete equipartite graph `K_m[n]`
  for arbitrary cardinals `m, n : Cardinal.{u}`, bridged to `SimpleGraph.completeEquipartiteGraph`,
  complete graphs `⊤`, and Cayley complements `mulCayley (H : Set G)ᶜ`.
* `graphAutGroup`, `factorizationAutGroup`, `leftMulSubgroup`, `IsSharplyTransitive`,
  `IsVertexRegularGraph`, `IsGraphDecomposition`, `IsVertexRegularFamily`,
  `IsLeftRegularFamily`: automorphism groups and vertex-regular (`G`-regular) graphs,
  decompositions, and `1`-factorizations.
* `leftDiffSet`, `HasMultiplicityOneDiffs`: difference set and multiplicity-one condition on a
  graph with vertex set `G`.
* `CardinalDivides`, `cardinalQuot`, `IsSubfactorization`: cardinal divisibility `m' ∣ m`, cardinal
  quotient `m / m'`, and subfactorizations via vertex embeddings.

## Source correspondence

Corresponds to definitions in Sections 1, 2, 4, and 5 of `main.tex`
(`arXiv:2106.09468v1`).
-/

@[expose] public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal Pointwise

/-! ### 1. Connection Sets, Involutions, and Cayley Graphs -/

section CayleyBasics

variable {G : Type*} [Group G]

/-- A subset `S : Set G` is a *connection set* if `1 ∉ S` and `S⁻¹ = S`. -/
def IsConnectionSet (S : Set G) : Prop :=
  (1 : G) ∉ S ∧ S⁻¹ = S

/-- Definitional unfolding of `IsConnectionSet`. -/
theorem isConnectionSet_def (S : Set G) :
    IsConnectionSet S = ((1 : G) ∉ S ∧ S⁻¹ = S) := by
  rfl

/-- Logical characterization of `IsConnectionSet`. -/
@[simp]
theorem isConnectionSet_iff {S : Set G} :
    IsConnectionSet S ↔ (1 : G) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h s hs
    rw [← Set.mem_inv, h]
    exact hs
  · intro h
    ext s
    exact ⟨fun hs ↦ inv_inv s ▸ h s⁻¹ hs, fun hs ↦ h s hs⟩

/-- Empty set is a connection set. -/
theorem isConnectionSet_empty : IsConnectionSet (∅ : Set G) := by
  simp

/-- Complement of a subgroup is a connection set. -/
theorem isConnectionSet_subgroup_compl (H : Subgroup G) :
    IsConnectionSet (H : Set G)ᶜ := by
  simp [H.one_mem, inv_mem_iff]

/-- Intersection of two connection sets is a connection set. -/
theorem IsConnectionSet.inter {S₁ S₂ : Set G}
    (h₁ : IsConnectionSet S₁) (h₂ : IsConnectionSet S₂) :
    IsConnectionSet (S₁ ∩ S₂) := by
  rw [isConnectionSet_iff] at h₁ h₂ ⊢
  exact ⟨fun h ↦ h₁.1 h.1, fun s hs ↦ ⟨h₁.2 s hs.1, h₂.2 s hs.2⟩⟩

/-- Set difference of two connection sets is a connection set. -/
theorem IsConnectionSet.sdiff {S₁ S₂ : Set G}
    (h₁ : IsConnectionSet S₁) (h₂ : IsConnectionSet S₂) :
    IsConnectionSet (S₁ \ S₂) := by
  rw [isConnectionSet_iff] at h₁ h₂ ⊢
  refine ⟨fun h ↦ h₁.1 h.1, fun s hs ↦ ⟨h₁.2 s hs.1, fun hinv ↦ hs.2 ?_⟩⟩
  simpa using h₂.2 s⁻¹ hinv

/-- Adjacency in `SimpleGraph.mulCayley S` for a connection set `S`. -/
theorem mulCayley_adj_iff_of_isConnectionSet {S : Set G} (hS : IsConnectionSet S)
    {u v : G} : (mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun huv ↦ ?_⟩
  · rcases h with h | h
    · exact h
    · simpa using (isConnectionSet_iff.mp hS).2 _ h
  · refine ⟨fun heq ↦ ?_, Or.inl huv⟩
    subst heq
    rw [inv_mul_cancel] at huv
    exact (isConnectionSet_iff.mp hS).1 huv

end CayleyBasics

/-- The set `I(G)` of all involutions (elements of order `2`) in `G`. -/
def involutionSet (G : Type*) [Group G] : Set G :=
  {g : G | orderOf g = 2}

/-- Definitional unfolding of `involutionSet`. -/
theorem involutionSet_def (G : Type*) [Group G] :
    involutionSet G = {g : G | orderOf g = 2} := by
  rfl

section InvolutionBasics

variable {G : Type*} [Group G]

/-- Characterization of membership in `involutionSet G`. -/
@[simp]
theorem mem_involutionSet_iff {g : G} :
    g ∈ involutionSet G ↔ g ≠ 1 ∧ g * g = 1 := by
  rw [involutionSet, Set.mem_ofPred_eq, orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨fun ⟨h2, hlt⟩ ↦ ⟨fun hg ↦ ?_, by simpa [sq] using h2⟩, fun ⟨hne, hmul⟩ ↦ ⟨?_, ?_⟩⟩
  · exact hlt 1 (by decide) (by decide) (by simp [hg])
  · simpa [sq] using hmul
  · intro m hmpos hmlt
    have hm : m = 1 := by omega
    subst hm
    simpa using hne

/-- An involution equals its own inverse. -/
theorem inv_eq_self_of_mem_involutionSet {g : G} (hg : g ∈ involutionSet G) :
    g⁻¹ = g := by
  rw [mem_involutionSet_iff] at hg
  exact inv_eq_of_mul_eq_one_right hg.2

/-- Conjugation preserves `involutionSet G`. -/
theorem conj_mem_involutionSet {g x : G} (hx : x ∈ involutionSet G) :
    g⁻¹ * x * g ∈ involutionSet G := by
  rw [mem_involutionSet_iff] at hx ⊢
  refine ⟨fun h ↦ hx.1 ?_, ?_⟩
  · have h1 : g⁻¹ * x * g = g⁻¹ * 1 * g := by simpa using h
    exact mul_left_cancel (mul_right_cancel h1)
  · calc
      (g⁻¹ * x * g) * (g⁻¹ * x * g) = g⁻¹ * (x * (g * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * x) * g := by simp
      _ = 1 := by rw [hx.2]; group

/-- The identity is not an involution. -/
theorem one_notMem_involutionSet : (1 : G) ∉ involutionSet G := by
  simp

/-- `involutionSet G` is a connection set. -/
theorem isConnectionSet_involutionSet : IsConnectionSet (involutionSet G) := by
  rw [isConnectionSet_iff]
  refine ⟨one_notMem_involutionSet, fun g hg ↦ ?_⟩
  rwa [inv_eq_self_of_mem_involutionSet hg]

/-- Any subset of `involutionSet G` is a connection set. -/
theorem isConnectionSet_of_subset_involutionSet {S : Set G}
    (hS : S ⊆ involutionSet G) : IsConnectionSet S := by
  rw [isConnectionSet_iff]
  refine ⟨fun h1 ↦ one_notMem_involutionSet (hS h1), fun g hg ↦ ?_⟩
  rwa [inv_eq_self_of_mem_involutionSet (hS hg)]

end InvolutionBasics

/-! ### 2. Complete Equipartite Graphs on Arbitrary Cardinals -/

section CompleteEquipartite

universe u

/-- The complete equipartite graph `K_m[n]` with `m` parts of size `n`, constructed on
`m.out × n.out` as `SimpleGraph.comap Prod.fst ⊤`. -/
def completeEquipartiteGraphCard (m n : Cardinal.{u}) : SimpleGraph (m.out × n.out) :=
  SimpleGraph.comap Prod.fst (⊤ : SimpleGraph m.out)

/-- Definitional unfolding of `completeEquipartiteGraphCard`. -/
theorem completeEquipartiteGraphCard_def (m n : Cardinal.{u}) :
    completeEquipartiteGraphCard m n = SimpleGraph.comap Prod.fst (⊤ : SimpleGraph m.out) := by
  rfl

/-- Adjacency in `completeEquipartiteGraphCard m n`. -/
@[simp]
theorem completeEquipartiteGraphCard_adj {m n : Cardinal.{u}} {x y : m.out × n.out} :
    (completeEquipartiteGraphCard m n).Adj x y ↔ x.1 ≠ y.1 := by
  rfl

/-- A graph `Λ : SimpleGraph V` is isomorphic to `K_m[n]`. -/
def IsCompleteEquipartite {V : Type u} (Λ : SimpleGraph V) (m n : Cardinal.{u}) : Prop :=
  Nonempty (Λ ≃g completeEquipartiteGraphCard m n)

/-- Definitional unfolding of `IsCompleteEquipartite`. -/
theorem isCompleteEquipartite_def {V : Type u} (Λ : SimpleGraph V) (m n : Cardinal.{u}) :
    IsCompleteEquipartite Λ m n = Nonempty (Λ ≃g completeEquipartiteGraphCard m n) := by
  rfl

/-- `completeEquipartiteGraphCard m n` is complete multipartite. -/
theorem completeEquipartiteGraphCard_isCompleteMultipartite (m n : Cardinal.{u}) :
    (completeEquipartiteGraphCard m n).IsCompleteMultipartite := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  simp only [completeEquipartiteGraphCard_adj, not_not] at hxy hyz ⊢
  exact hxy.trans hyz

/-- `completeEquipartiteGraphCard (r : ℕ) (t : ℕ)` is isomorphic to Mathlib's
`SimpleGraph.completeEquipartiteGraph r t`. -/
theorem completeEquipartiteGraphCard_nat_iso (r t : ℕ) :
    Nonempty (completeEquipartiteGraphCard (r : Cardinal.{u}) (t : Cardinal.{u}) ≃g
      SimpleGraph.completeEquipartiteGraph r t) := by
  have hr : Nonempty ((r : Cardinal.{u}).out ≃ Fin r) := by
    rw [← Cardinal.lift_mk_eq', Cardinal.mk_out, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.lift_natCast]
  have ht : Nonempty ((t : Cardinal.{u}).out ≃ Fin t) := by
    rw [← Cardinal.lift_mk_eq', Cardinal.mk_out, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.lift_natCast]
  obtain ⟨er⟩ := hr
  obtain ⟨et⟩ := ht
  exact ⟨⟨Equiv.prodCongr er et, by simp⟩⟩

/-- `completeEquipartiteGraphCard m 1` is isomorphic to the complete graph `⊤` on `m.out`. -/
theorem completeEquipartiteGraphCard_one_iso_top (m : Cardinal.{u}) :
    Nonempty (completeEquipartiteGraphCard m 1 ≃g (⊤ : SimpleGraph m.out)) := by
  have h1 : Nonempty ((1 : Cardinal.{u}).out ≃ Unit) := by
    rw [← Cardinal.lift_mk_eq', Cardinal.mk_out, Cardinal.mk_unit, Cardinal.lift_one,
      Cardinal.lift_one]
  obtain ⟨e1⟩ := h1
  exact ⟨⟨(Equiv.prodCongr (Equiv.refl m.out) e1).trans (Equiv.prodPUnit m.out), by simp⟩⟩

/-- Any complete graph `⊤ : SimpleGraph V` is isomorphic to `completeEquipartiteGraphCard #V 1`. -/
theorem top_iso_completeEquipartiteGraphCard (V : Type u) :
    Nonempty ((⊤ : SimpleGraph V) ≃g completeEquipartiteGraphCard #V 1) := by
  have hV : Nonempty (V ≃ (#V).out) := by
    rw [← Cardinal.eq, Cardinal.mk_out]
  obtain ⟨eV⟩ := hV
  obtain ⟨e1⟩ := completeEquipartiteGraphCard_one_iso_top #V
  exact ⟨(Iso.completeGraph eV).trans e1.symm⟩

/-- For any subgroup `H ≤ G`, `mulCayley (H : Set G)ᶜ` is isomorphic to
`completeEquipartiteGraphCard #(G ⧸ H) #H`. -/
theorem mulCayley_subgroup_compl_iso_completeEquipartite {G : Type u} [Group G]
    (H : Subgroup G) :
    Nonempty (mulCayley (H : Set G)ᶜ ≃g completeEquipartiteGraphCard #(G ⧸ H) #H) := by
  have hq : Nonempty ((G ⧸ H) ≃ (#(G ⧸ H)).out) := by
    rw [← Cardinal.eq, Cardinal.mk_out]
  have hh : Nonempty (H ≃ (#H).out) := by
    rw [← Cardinal.eq, Cardinal.mk_out]
  obtain ⟨eq⟩ := hq
  obtain ⟨eh⟩ := hh
  let e : G ≃ (#(G ⧸ H)).out × (#H).out :=
    (Subgroup.groupEquivQuotientProdSubgroup (s := H)).trans (Equiv.prodCongr eq eh)
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_subgroup_compl H),
    completeEquipartiteGraphCard_adj]
  have h1 : (e u).1 = eq (u : G ⧸ H) := by
    simp [e, Subgroup.groupEquivQuotientProdSubgroup, Equiv.sigmaEquivProd]
  have h2 : (e v).1 = eq (v : G ⧸ H) := by
    simp [e, Subgroup.groupEquivQuotientProdSubgroup, Equiv.sigmaEquivProd]
  rw [h1, h2, ne_eq, eq.apply_eq_iff_eq, QuotientGroup.eq, Set.mem_compl_iff, SetLike.mem_coe]

end CompleteEquipartite

/-! ### 3. Automorphism Groups, Sharply Transitive Actions, and Regularity -/

section Regularity

/-- Automorphism group of a simple graph `Λ` as a subgroup of `Equiv.Perm V`. -/
def graphAutGroup {V : Type*} (Λ : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ u v : V, Λ.Adj (σ u) (σ v) ↔ Λ.Adj u v}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ u v := by
    simpa [Equiv.Perm.mul_apply] using (hσ (τ u) (τ v)).trans (hτ u v)
  inv_mem' {σ} hσ u v := by
    simpa using (hσ (σ⁻¹ u) (σ⁻¹ v)).symm

/-- Membership characterization in `graphAutGroup`. -/
@[simp]
theorem mem_graphAutGroup_iff {V : Type*} {Λ : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ graphAutGroup Λ ↔ ∀ u v : V, Λ.Adj (σ u) (σ v) ↔ Λ.Adj u v := by
  rfl

/-- Canonical isomorphism `(Λ ≃g Λ) ≃* graphAutGroup Λ`. -/
def graphIsoMulEquivAutGroup {V : Type*} (Λ : SimpleGraph V) :
    (Λ ≃g Λ) ≃* graphAutGroup Λ where
  toFun φ := ⟨φ.toEquiv, fun u v ↦ φ.map_rel_iff⟩
  invFun σ := ⟨σ.1, fun {u v} ↦ σ.2 u v⟩
  left_inv φ := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' φ ψ := by ext; rfl

@[simp]
theorem graphIsoMulEquivAutGroup_apply {V : Type*} (Λ : SimpleGraph V)
    (φ : Λ ≃g Λ) (v : V) :
    ((graphIsoMulEquivAutGroup Λ φ : graphAutGroup Λ) : Equiv.Perm V) v = φ v := by
  rfl

@[simp]
theorem graphIsoMulEquivAutGroup_symm_apply {V : Type*} (Λ : SimpleGraph V)
    (σ : graphAutGroup Λ) (v : V) :
    ((graphIsoMulEquivAutGroup Λ).symm σ) v = (σ : Equiv.Perm V) v := by
  rfl

/-- Left-multiplication permutation subgroup of `Equiv.Perm G`. -/
def leftMulSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  (MulAction.toPermHom G G).range

/-- Membership characterization for `leftMulSubgroup G`. -/
@[simp]
theorem mem_leftMulSubgroup_iff {G : Type*} [Group G] {σ : Equiv.Perm G} :
    σ ∈ leftMulSubgroup G ↔ ∃ g : G, MulAction.toPerm g = σ := by
  rfl

/-- `G` is isomorphic to `leftMulSubgroup G`. -/
noncomputable def leftMulSubgroupMulEquiv (G : Type*) [Group G] :
    G ≃* leftMulSubgroup G :=
  MonoidHom.ofInjective (f := MulAction.toPermHom G G) fun g₁ g₂ h ↦ by
    have hv := DFunLike.congr_fun h 1
    simpa using hv

/-- `leftMulSubgroup G` is contained in `graphAutGroup (mulCayley S)` for every `S : Set G`. -/
theorem leftMulSubgroup_le_graphAutGroup_mulCayley {G : Type*} [Group G] (S : Set G) :
    leftMulSubgroup G ≤ graphAutGroup (mulCayley S) := by
  rintro _ ⟨g, rfl⟩ u v
  exact mulCayley_adj_mul_iff_right

/-- A subgroup `T ≤ Equiv.Perm V` acts *sharply transitively* on `V` if `V` is nonempty and
between any two vertices there is a unique element of `T` mapping the first to the second. -/
def IsSharplyTransitive {V : Type*} (T : Subgroup (Equiv.Perm V)) : Prop :=
  Nonempty V ∧ ∀ u v : V, ∃! t : T, t.1 u = v

/-- Definitional unfolding of `IsSharplyTransitive`. -/
theorem isSharplyTransitive_def {V : Type*} (T : Subgroup (Equiv.Perm V)) :
    IsSharplyTransitive T = (Nonempty V ∧ ∀ u v : V, ∃! t : T, t.1 u = v) := by
  rfl

/-- Logical characterization of `IsSharplyTransitive`. -/
@[simp]
theorem isSharplyTransitive_iff {V : Type*} {T : Subgroup (Equiv.Perm V)} :
    IsSharplyTransitive T ↔ Nonempty V ∧ ∀ u v : V, ∃! t : T, t.1 u = v := by
  rfl

/-- `leftMulSubgroup G` acts sharply transitively on `G`. -/
theorem isSharplyTransitive_leftMulSubgroup (G : Type*) [Group G] :
    IsSharplyTransitive (leftMulSubgroup G) := by
  refine ⟨⟨1⟩, fun u v ↦ ?_⟩
  refine ⟨⟨MulAction.toPerm (v * u⁻¹), ⟨v * u⁻¹, rfl⟩⟩, by simp, ?_⟩
  rintro ⟨_, ⟨g, rfl⟩⟩ hg
  apply Subtype.ext
  have hg' : g * u = v := by simpa using hg
  have : g = v * u⁻¹ := eq_mul_inv_of_mul_eq hg'
  subst this
  rfl

/-- Conjugating a sharply transitive subgroup by a bijection yields a sharply transitive subgroup.
-/
theorem IsSharplyTransitive.conj {V W : Type*} {T : Subgroup (Equiv.Perm V)}
    (hT : IsSharplyTransitive T) (e : V ≃ W) :
    IsSharplyTransitive (T.map (Equiv.permCongrHom e).toMonoidHom) := by
  obtain ⟨v₀⟩ := hT.1
  refine ⟨⟨e v₀⟩, fun u w ↦ ?_⟩
  obtain ⟨t, ht, huniq⟩ := hT.2 (e.symm u) (e.symm w)
  refine ⟨⟨Equiv.permCongr e t.1, t.1, t.2, rfl⟩, ?_, ?_⟩
  · simpa using congrArg e ht
  · rintro ⟨_, ⟨s, hs, rfl⟩⟩ hs_eq
    apply Subtype.ext
    have hs_eq' : s (e.symm u) = e.symm w := by
      have := congrArg e.symm hs_eq
      simpa using this
    have := congrArg Subtype.val (huniq ⟨s, hs⟩ hs_eq')
    dsimp at this ⊢
    rw [this]

/-- A simple graph `Λ` is *vertex-regular under `G`* (`G`-regular) if its automorphism group
contains a subgroup isomorphic to `G` acting sharply transitively on `V`. -/
def IsVertexRegularGraph (G : Type*) [Group G] {V : Type*} (Λ : SimpleGraph V) : Prop :=
  ∃ T : Subgroup (Equiv.Perm V),
    T ≤ graphAutGroup Λ ∧ IsSharplyTransitive T ∧ Nonempty (T ≃* G)

/-- Definitional unfolding of `IsVertexRegularGraph`. -/
theorem isVertexRegularGraph_def (G : Type*) [Group G] {V : Type*} (Λ : SimpleGraph V) :
    IsVertexRegularGraph G Λ =
      (∃ T : Subgroup (Equiv.Perm V),
        T ≤ graphAutGroup Λ ∧ IsSharplyTransitive T ∧ Nonempty (T ≃* G)) := by
  rfl

/-- Homomorphism form of `IsVertexRegularGraph`. -/
theorem isVertexRegularGraph_iff_exists_monoidHom {G : Type*} [Group G]
    {V : Type*} (Λ : SimpleGraph V) :
    IsVertexRegularGraph G Λ ↔
      Nonempty V ∧ ∃ φ : G →* (Λ ≃g Λ), ∀ u v : V, ∃! g : G, φ g u = v := by
  constructor
  · rintro ⟨T, hTaut, ⟨hV, hTsharp⟩, ⟨e⟩⟩
    refine ⟨hV, (graphIsoMulEquivAutGroup Λ).symm.toMonoidHom.comp
      ((Subgroup.inclusion hTaut).comp e.symm.toMonoidHom), fun u v ↦ ?_⟩
    obtain ⟨t, ht, huniq⟩ := hTsharp u v
    refine ⟨e t, by simpa using ht, fun g hg ↦ ?_⟩
    have hteq : (⟨(e.symm g).1, (e.symm g).2⟩ : T) = t :=
      huniq ⟨(e.symm g).1, (e.symm g).2⟩ (by simpa using hg)
    have heq : e.symm g = t := by exact Subtype.ext (congrArg Subtype.val hteq)
    simpa using congrArg e heq
  · rintro ⟨hV, φ, hsharp⟩
    let ψ : G →* Equiv.Perm V :=
      (Subgroup.subtype (graphAutGroup Λ)).comp
        ((graphIsoMulEquivAutGroup Λ).toMonoidHom.comp φ)
    have hψ_inj : Function.Injective ψ := fun g₁ g₂ hg ↦ by
      obtain ⟨v₀⟩ := hV
      obtain ⟨_, _, huniq⟩ := hsharp v₀ (φ g₂ v₀)
      have h1 : φ g₁ v₀ = φ g₂ v₀ := congrArg (fun p : Equiv.Perm V ↦ p v₀) hg
      exact (huniq g₁ h1).trans (huniq g₂ rfl).symm
    refine ⟨ψ.range, ?_, ⟨hV, fun u v ↦ ?_⟩, ⟨(MonoidHom.ofInjective (f := ψ) hψ_inj).symm⟩⟩
    · rintro _ ⟨g, rfl⟩
      exact (graphIsoMulEquivAutGroup Λ (φ g)).2
    · obtain ⟨g, hg, huniq⟩ := hsharp u v
      refine ⟨⟨ψ g, ⟨g, rfl⟩⟩, by simpa [ψ] using hg, ?_⟩
      rintro ⟨_, ⟨g', rfl⟩⟩ hg'
      apply Subtype.ext
      have hg'' : φ g' u = v := by simpa [ψ] using hg'
      rw [huniq g' hg'']

/-- Transporting `IsVertexRegularGraph` across a graph isomorphism. -/
theorem IsVertexRegularGraph.congr {G : Type*} [Group G] {V W : Type*}
    {Λ₁ : SimpleGraph V} {Λ₂ : SimpleGraph W} (h : IsVertexRegularGraph G Λ₁)
    (e : Λ₁ ≃g Λ₂) : IsVertexRegularGraph G Λ₂ := by
  rw [isVertexRegularGraph_iff_exists_monoidHom] at h ⊢
  obtain ⟨⟨v₀⟩, φ, hsharp⟩ := h
  let conjIso : (Λ₁ ≃g Λ₁) ≃* (Λ₂ ≃g Λ₂) :=
    { toFun := fun α ↦ (e.symm.trans α).trans e
      invFun := fun β ↦ (e.trans β).trans e.symm
      left_inv := fun α ↦ by ext x; simp
      right_inv := fun β ↦ by ext x; simp
      map_mul' := fun α₁ α₂ ↦ by ext x; simp }
  refine ⟨⟨e v₀⟩, conjIso.toMonoidHom.comp φ, fun u w ↦ ?_⟩
  obtain ⟨g, hg, huniq⟩ := hsharp (e.symm u) (e.symm w)
  refine ⟨g, ?_, fun g' hg' ↦ ?_⟩
  · simpa [conjIso] using congrArg e hg
  · apply huniq g'
    have := congrArg e.symm hg'
    simpa [conjIso] using this

/-- Every Cayley graph `SimpleGraph.mulCayley S` is vertex-regular under `G`. -/
theorem isVertexRegularGraph_mulCayley {G : Type*} [Group G] (S : Set G) :
    IsVertexRegularGraph G (mulCayley S) :=
  ⟨leftMulSubgroup G, leftMulSubgroup_le_graphAutGroup_mulCayley S,
    isSharplyTransitive_leftMulSubgroup G, ⟨(leftMulSubgroupMulEquiv G).symm⟩⟩

/-- A family `F : ι → SimpleGraph V` is a *decomposition* of `Λ` if its members are edge-disjoint
subgraphs of `Λ` whose supremum is `Λ`. -/
def IsGraphDecomposition {V : Type*} (Λ : SimpleGraph V) {ι : Type*}
    (F : ι → SimpleGraph V) : Prop :=
  (∀ i, F i ≤ Λ) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ ⨆ i, F i = Λ

/-- Definitional unfolding of `IsGraphDecomposition`. -/
theorem isGraphDecomposition_def {V : Type*} (Λ : SimpleGraph V) {ι : Type*}
    (F : ι → SimpleGraph V) :
    IsGraphDecomposition Λ F =
      ((∀ i, F i ≤ Λ) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ ⨆ i, F i = Λ) := by
  rfl

/-- Logical characterization of `IsGraphDecomposition`. -/
@[simp]
theorem isGraphDecomposition_iff {V : Type*} {Λ : SimpleGraph V} {ι : Type*}
    {F : ι → SimpleGraph V} :
    IsGraphDecomposition Λ F ↔
      (∀ i, F i ≤ Λ) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ ⨆ i, F i = Λ := by
  rfl

/-- Every `k`-factorization is a graph decomposition. -/
theorem IsKFactorization.isGraphDecomposition {V : Type*} {Λ : SimpleGraph V} {k : ℕ}
    {ι : Type*} {F : ι → SimpleGraph V} (hF : Λ.IsKFactorization k F) :
    IsGraphDecomposition Λ F :=
  ⟨fun i ↦ (hF.isKFactor i).le, hF.pairwise_disjoint, hF.iSup_eq⟩

/-- Automorphism group of a graph family `F : ι → SimpleGraph V` as a subgroup of
`Equiv.Perm V`: permutations `σ` preserving `Set.range F` under `SimpleGraph.map`. -/
def factorizationAutGroup {V ι : Type*} (F : ι → SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | Set.range (fun i ↦ (F i).map σ.toEmbedding) = Set.range F}
  one_mem' := by
    change Set.range (fun i ↦ (F i).map (1 : Equiv.Perm V).toEmbedding) = Set.range F
    have hone : ∀ G : SimpleGraph V, G.map (1 : Equiv.Perm V).toEmbedding = G := by
      intro G
      ext x y
      have h := map_adj_apply (f := (1 : Equiv.Perm V).toEmbedding) (G := G) (a := x) (b := y)
      simp only [Equiv.coe_toEmbedding, Equiv.Perm.one_apply] at h
      exact h
    simp only [hone]
  mul_mem' {σ τ} hσ hτ := by
    change Set.range (fun i ↦ (F i).map σ.toEmbedding) = Set.range F at hσ
    change Set.range (fun i ↦ (F i).map τ.toEmbedding) = Set.range F at hτ
    have hcomp : ∀ G : SimpleGraph V,
        G.map (σ * τ).toEmbedding = (G.map τ.toEmbedding).map σ.toEmbedding := by
      intro G
      ext x y
      obtain ⟨a, rfl⟩ := σ.surjective x
      obtain ⟨b, rfl⟩ := σ.surjective y
      obtain ⟨u, rfl⟩ := τ.surjective a
      obtain ⟨v, rfl⟩ := τ.surjective b
      have h1 := map_adj_apply (f := (σ * τ).toEmbedding) (G := G) (a := u) (b := v)
      simp only [Equiv.coe_toEmbedding, Equiv.Perm.mul_apply] at h1
      have h2 := map_adj_apply (f := σ.toEmbedding) (G := G.map τ.toEmbedding) (a := τ u) (b := τ v)
      have h3 := map_adj_apply (f := τ.toEmbedding) (G := G) (a := u) (b := v)
      simp only [Equiv.coe_toEmbedding] at h2 h3
      exact h1.trans (h2.trans h3).symm
    ext K
    change K ∈ Set.range (fun i ↦ (F i).map (σ * τ).toEmbedding) ↔ K ∈ Set.range F
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only
      rw [hcomp]
      obtain ⟨j, hj⟩ : (F i).map τ.toEmbedding ∈ Set.range F := hτ ▸ Set.mem_range_self i
      rw [← hj]
      exact hσ ▸ Set.mem_range_self j
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : F i ∈ Set.range (fun j ↦ (F j).map σ.toEmbedding) :=
        hσ.symm ▸ Set.mem_range_self i
      obtain ⟨k, hk⟩ : F j ∈ Set.range (fun k ↦ (F k).map τ.toEmbedding) :=
        hτ.symm ▸ Set.mem_range_self j
      dsimp only at hj hk
      refine ⟨k, ?_⟩
      change (F k).map (σ * τ).toEmbedding = F i
      rw [hcomp, hk, hj]
  inv_mem' {σ} hσ := by
    change Set.range (fun i ↦ (F i).map σ.toEmbedding) = Set.range F at hσ
    have hinv : ∀ G : SimpleGraph V, (G.map σ.toEmbedding).map σ⁻¹.toEmbedding = G := by
      intro G
      ext x y
      have h1 := map_adj_apply (f := σ⁻¹.toEmbedding) (G := G.map σ.toEmbedding)
        (a := σ x) (b := σ y)
      have h2 := map_adj_apply (f := σ.toEmbedding) (G := G) (a := x) (b := y)
      simp only [Equiv.coe_toEmbedding] at h1 h2
      have hx : σ⁻¹ (σ x) = x := by rw [Equiv.Perm.inv_def]; exact σ.symm_apply_apply x
      have hy : σ⁻¹ (σ y) = y := by rw [Equiv.Perm.inv_def]; exact σ.symm_apply_apply y
      rw [hx, hy] at h1
      exact h1.trans h2
    ext K
    change K ∈ Set.range (fun i ↦ (F i).map σ⁻¹.toEmbedding) ↔ K ∈ Set.range F
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : F i ∈ Set.range (fun j ↦ (F j).map σ.toEmbedding) :=
        hσ.symm ▸ Set.mem_range_self i
      dsimp only at hj ⊢
      refine ⟨j, ?_⟩
      rw [← hj, hinv]
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : (F i).map σ.toEmbedding ∈ Set.range F := hσ ▸ Set.mem_range_self i
      refine ⟨j, ?_⟩
      change (F j).map σ⁻¹.toEmbedding = F i
      rw [hj, hinv]

/-- Membership characterization in `factorizationAutGroup`. -/
@[simp]
theorem mem_factorizationAutGroup_iff {V ι : Type*} {F : ι → SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ factorizationAutGroup F ↔
      Set.range (fun i ↦ (F i).map σ.toEmbedding) = Set.range F := by
  rfl

/-- Every automorphism of a decomposition `F` of `Λ` is an automorphism of `Λ`. -/
theorem factorizationAutGroup_le_graphAutGroup {V : Type*} {Λ : SimpleGraph V} {ι : Type*}
    {F : ι → SimpleGraph V} (hF : IsGraphDecomposition Λ F) :
    factorizationAutGroup F ≤ graphAutGroup Λ := by
  intro σ hσ u v
  rw [mem_factorizationAutGroup_iff] at hσ
  have hσinv : σ⁻¹ ∈ factorizationAutGroup F := (factorizationAutGroup F).inv_mem hσ
  rw [mem_factorizationAutGroup_iff] at hσinv
  rw [← hF.2.2, iSup_adj, iSup_adj]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : (F i).map σ⁻¹.toEmbedding ∈ Set.range F := hσinv ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    rw [hj]
    have hmap : ((F i).map σ⁻¹.toEmbedding).Adj (σ⁻¹ (σ u)) (σ⁻¹ (σ v)) :=
      (map_adj_apply (f := σ⁻¹.toEmbedding) (G := F i)).mpr hi
    simpa using hmap
  · rintro ⟨j, hj⟩
    have hmem : (F j).map σ.toEmbedding ∈ Set.range F := hσ ▸ Set.mem_range_self j
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_⟩
    rw [hi]
    exact (map_adj_apply (f := σ.toEmbedding) (G := F j)).mpr hj

/-- A subgroup `T ≤ Equiv.Perm V` preserves `Set.range F` as a set of subgraphs if and only if
`T ≤ factorizationAutGroup F`. -/
theorem subgroup_le_factorizationAutGroup_iff {V ι : Type*} (T : Subgroup (Equiv.Perm V))
    (F : ι → SimpleGraph V) :
    T ≤ factorizationAutGroup F ↔
      ∀ σ ∈ T, ∀ i : ι, (F i).map σ.toEmbedding ∈ Set.range F := by
  constructor
  · intro h σ hσ i
    have hmem := h hσ
    rw [mem_factorizationAutGroup_iff] at hmem
    exact hmem ▸ Set.mem_range_self i
  · intro h σ hσ
    rw [mem_factorizationAutGroup_iff]
    ext K
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact h σ hσ i
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h σ⁻¹ (T.inv_mem hσ) i
      refine ⟨j, ?_⟩
      dsimp only
      rw [hj]
      ext x y
      have h1 := map_adj_apply (f := σ.toEmbedding) (G := (F i).map σ⁻¹.toEmbedding)
        (a := σ⁻¹ x) (b := σ⁻¹ y)
      have h2 := map_adj_apply (f := σ⁻¹.toEmbedding) (G := F i) (a := x) (b := y)
      simp only [Equiv.coe_toEmbedding] at h1 h2
      have hx : σ (σ⁻¹ x) = x := by rw [Equiv.Perm.inv_def]; exact σ.apply_symm_apply x
      have hy : σ (σ⁻¹ y) = y := by rw [Equiv.Perm.inv_def]; exact σ.apply_symm_apply y
      rw [hx, hy] at h1
      exact h1.trans h2

/-- A graph family `F : ι → SimpleGraph V` is *vertex-regular under `G`* (`G`-regular) if
`factorizationAutGroup F` contains a subgroup isomorphic to `G` acting sharply transitively on `V`.
-/
def IsVertexRegularFamily (G : Type*) [Group G] {V ι : Type*}
    (F : ι → SimpleGraph V) : Prop :=
  ∃ T : Subgroup (Equiv.Perm V),
    T ≤ factorizationAutGroup F ∧ IsSharplyTransitive T ∧ Nonempty (T ≃* G)

/-- Definitional unfolding of `IsVertexRegularFamily`. -/
theorem isVertexRegularFamily_def (G : Type*) [Group G] {V ι : Type*}
    (F : ι → SimpleGraph V) :
    IsVertexRegularFamily G F =
      (∃ T : Subgroup (Equiv.Perm V),
        T ≤ factorizationAutGroup F ∧ IsSharplyTransitive T ∧ Nonempty (T ≃* G)) := by
  rfl

/-- Any `G`-regular decomposition of `Λ` witnesses that `Λ` is `G`-regular. -/
theorem IsVertexRegularFamily.isVertexRegularGraph {G : Type*} [Group G]
    {V ι : Type*} {Λ : SimpleGraph V} {F : ι → SimpleGraph V}
    (hreg : IsVertexRegularFamily G F) (hF : IsGraphDecomposition Λ F) :
    IsVertexRegularGraph G Λ := by
  obtain ⟨T, hTF, hTsharp, hTe⟩ := hreg
  exact ⟨T, hTF.trans (factorizationAutGroup_le_graphAutGroup hF), hTsharp, hTe⟩

/-- Transporting `IsVertexRegularFamily` along a vertex bijection `e : V ≃ W`. -/
theorem IsVertexRegularFamily.congr_equiv {G : Type*} [Group G] {V W ι : Type*}
    {F : ι → SimpleGraph V} (hreg : IsVertexRegularFamily G F) (e : V ≃ W) :
    IsVertexRegularFamily G (fun i ↦ (F i).map e.toEmbedding) := by
  obtain ⟨T, hTF, hTsharp, ⟨hTe⟩⟩ := hreg
  let T' : Subgroup (Equiv.Perm W) := T.map (Equiv.permCongrHom e).toMonoidHom
  refine ⟨T', ?_, hTsharp.conj e, ?_⟩
  · rw [subgroup_le_factorizationAutGroup_iff]
    rintro _ ⟨σ, hσ, rfl⟩ i
    have hmem : (F i).map σ.toEmbedding ∈ Set.range F :=
      (subgroup_le_factorizationAutGroup_iff T F).mp hTF σ hσ i
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    dsimp only
    rw [hj]
    ext x y
    simp only [map_adj]
    constructor
    · rintro ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨e u, e v, ⟨u, v, huv, rfl, rfl⟩, by simp, by simp⟩
    · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨σ a, σ b, ⟨a, b, hab, rfl, rfl⟩, by simp, by simp⟩
  · exact ⟨((MulEquiv.subgroupMap (Equiv.permCongrHom e) T).symm).trans hTe⟩

/-- A graph family `F : ι → SimpleGraph G` on vertex set `G` is *left-regular under `G`* if
`leftMulSubgroup G ≤ factorizationAutGroup F`. -/
def IsLeftRegularFamily (G : Type*) [Group G] {ι : Type*} (F : ι → SimpleGraph G) : Prop :=
  leftMulSubgroup G ≤ factorizationAutGroup F

/-- Definitional unfolding of `IsLeftRegularFamily`. -/
theorem isLeftRegularFamily_def (G : Type*) [Group G] {ι : Type*}
    (F : ι → SimpleGraph G) :
    IsLeftRegularFamily G F = (leftMulSubgroup G ≤ factorizationAutGroup F) := by
  rfl

/-- Logical characterization of `IsLeftRegularFamily`. -/
@[simp]
theorem isLeftRegularFamily_iff {G : Type*} [Group G] {ι : Type*}
    {F : ι → SimpleGraph G} :
    IsLeftRegularFamily G F ↔
      ∀ g : G, ∀ i : ι, (F i).map (MulAction.toPerm g).toEmbedding ∈ Set.range F := by
  rw [IsLeftRegularFamily, subgroup_le_factorizationAutGroup_iff]
  simp [mem_leftMulSubgroup_iff]

/-- Every `G`-left-regular family is `G`-regular (`IsVertexRegularFamily`). -/
theorem IsLeftRegularFamily.isVertexRegularFamily {G : Type*} [Group G] {ι : Type*}
    {F : ι → SimpleGraph G} (h : IsLeftRegularFamily G F) :
    IsVertexRegularFamily G F :=
  ⟨leftMulSubgroup G, h, isSharplyTransitive_leftMulSubgroup G,
    ⟨(leftMulSubgroupMulEquiv G).symm⟩⟩

end Regularity

/-! ### 4. Differences of a Graph, Cardinal Divisibility, and Subfactorizations -/

section DifferencesAndSubfactorizations

/-- The set of left differences `u⁻¹ * v` of adjacent pairs `(u, v)` in `Γ : SimpleGraph G`. -/
def leftDiffSet {G : Type*} [Group G] (Γ : SimpleGraph G) : Set G :=
  {d : G | ∃ u v : G, Γ.Adj u v ∧ u⁻¹ * v = d}

/-- Definitional unfolding of `leftDiffSet`. -/
theorem leftDiffSet_def {G : Type*} [Group G] (Γ : SimpleGraph G) :
    leftDiffSet Γ = {d : G | ∃ u v : G, Γ.Adj u v ∧ u⁻¹ * v = d} := by
  rfl

/-- Logical characterization of membership in `leftDiffSet`. -/
@[simp]
theorem mem_leftDiffSet_iff {G : Type*} [Group G] {Γ : SimpleGraph G} {d : G} :
    d ∈ leftDiffSet Γ ↔ ∃ u v : G, Γ.Adj u v ∧ u⁻¹ * v = d := by
  rfl

/-- For any graph `Γ : SimpleGraph G`, `leftDiffSet Γ` is a connection set. -/
theorem isConnectionSet_leftDiffSet {G : Type*} [Group G] (Γ : SimpleGraph G) :
    IsConnectionSet (leftDiffSet Γ) := by
  rw [isConnectionSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, heq⟩
    have h : u = v := by
      calc
        u = u * 1 := (mul_one u).symm
        _ = u * (u⁻¹ * v) := by rw [heq]
        _ = v := mul_inv_cancel_left u v
    exact huv.ne h
  · rintro d ⟨u, v, huv, rfl⟩
    exact ⟨v, u, huv.symm, by simp [mul_inv_rev]⟩

/-- Every element of `leftDiffSet Γ` has multiplicity `1`: the difference map `(u, v) ↦ u⁻¹ * v`
on directed edges (darts) of `Γ` is injective. -/
def HasMultiplicityOneDiffs {G : Type*} [Group G] (Γ : SimpleGraph G) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : G, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ → u₁⁻¹ * v₁ = u₂⁻¹ * v₂ →
    u₁ = u₂ ∧ v₁ = v₂

/-- Definitional unfolding of `HasMultiplicityOneDiffs`. -/
theorem hasMultiplicityOneDiffs_def {G : Type*} [Group G] (Γ : SimpleGraph G) :
    HasMultiplicityOneDiffs Γ =
      (∀ u₁ v₁ u₂ v₂ : G, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ → u₁⁻¹ * v₁ = u₂⁻¹ * v₂ →
        u₁ = u₂ ∧ v₁ = v₂) := by
  rfl

/-- Logical characterization of `HasMultiplicityOneDiffs`. -/
@[simp]
theorem hasMultiplicityOneDiffs_iff {G : Type*} [Group G] {Γ : SimpleGraph G} :
    HasMultiplicityOneDiffs Γ ↔
      ∀ u₁ v₁ u₂ v₂ : G, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ → u₁⁻¹ * v₁ = u₂⁻¹ * v₂ →
        u₁ = u₂ ∧ v₁ = v₂ := by
  rfl

/-- Extended cardinal divisibility `m' ∣ m`: either `m` is infinite and `m' ≤ m`, or `m` is finite
and `m' ∣ m` as cardinals. -/
def CardinalDivides (m' m : Cardinal) : Prop :=
  (Cardinal.aleph0 ≤ m ∧ m' ≤ m) ∨ (m < Cardinal.aleph0 ∧ m' ∣ m)

/-- Definitional unfolding of `CardinalDivides`. -/
theorem cardinalDivides_def (m' m : Cardinal) :
    CardinalDivides m' m =
      ((Cardinal.aleph0 ≤ m ∧ m' ≤ m) ∨ (m < Cardinal.aleph0 ∧ m' ∣ m)) := by
  rfl

/-- Logical characterization of `CardinalDivides`. -/
@[simp]
theorem cardinalDivides_iff {m' m : Cardinal} :
    CardinalDivides m' m ↔
      (Cardinal.aleph0 ≤ m ∧ m' ≤ m) ∨ (m < Cardinal.aleph0 ∧ m' ∣ m) := by
  rfl

/-- For nonzero `m'`, `CardinalDivides m' m` agrees with Mathlib's `m' ∣ m`. -/
theorem cardinalDivides_iff_dvd {m' m : Cardinal} (hm' : m' ≠ 0) :
    CardinalDivides m' m ↔ m' ∣ m := by
  rw [cardinalDivides_iff]
  rcases le_or_gt Cardinal.aleph0 m with hm | hm
  · constructor
    · rintro (⟨-, hle⟩ | ⟨hlt, _⟩)
      · exact Cardinal.dvd_of_le_of_aleph0_le hm' hle hm
      · exact absurd hm hlt.not_ge
    · intro hdvd
      have hm0 : m ≠ 0 := (Cardinal.aleph0_pos.trans_le hm).ne'
      exact Or.inl ⟨hm, Cardinal.le_of_dvd hm0 hdvd⟩
  · simp [hm.not_ge, hm]

/-- Extended cardinal quotient `m / m'`: `m` when `m` is infinite, and the natural-number quotient
`(m.toNat / m'.toNat : ℕ)` when `m` is finite. -/
noncomputable def cardinalQuot (m m' : Cardinal) : Cardinal :=
  if Cardinal.aleph0 ≤ m then m else ((m.toNat / m'.toNat : ℕ) : Cardinal)

/-- Definitional unfolding of `cardinalQuot`. -/
theorem cardinalQuot_def (m m' : Cardinal) :
    cardinalQuot m m' =
      if Cardinal.aleph0 ≤ m then m else ((m.toNat / m'.toNat : ℕ) : Cardinal) := by
  rfl

/-- When `m` is infinite, `cardinalQuot m m' = m`. -/
@[simp]
theorem cardinalQuot_of_aleph0_le {m m' : Cardinal} (hm : Cardinal.aleph0 ≤ m) :
    cardinalQuot m m' = m := by
  simp [cardinalQuot, hm]

/-- When `m` is finite, `cardinalQuot m m'` equals `(m.toNat / m'.toNat : ℕ)`. -/
theorem cardinalQuot_of_lt_aleph0 {m m' : Cardinal} (hm : m < Cardinal.aleph0) :
    cardinalQuot m m' = ((m.toNat / m'.toNat : ℕ) : Cardinal) := by
  simp [cardinalQuot, hm.not_ge]

/-- A `1`-factorization `F : ι → SimpleGraph V` of `Λ` *contains `F' : ι' → SimpleGraph V'` as a
subfactorization* via a graph embedding `e : Λ' ↪g Λ` if every embedded factor
`(F' i).map e.toEmbedding` is either a subgraph of `F j` or edge-disjoint from `F j`. -/
def IsSubfactorization {V' V ι' ι : Type*} {Λ' : SimpleGraph V'} {Λ : SimpleGraph V}
    (F' : ι' → SimpleGraph V') (F : ι → SimpleGraph V) (e : Λ' ↪g Λ) : Prop :=
  ∀ i : ι', ∀ j : ι,
    (F' i).map e.toEmbedding ≤ F j ∨ Disjoint ((F' i).map e.toEmbedding) (F j)

/-- Definitional unfolding of `IsSubfactorization`. -/
theorem isSubfactorization_def {V' V ι' ι : Type*} {Λ' : SimpleGraph V'} {Λ : SimpleGraph V}
    (F' : ι' → SimpleGraph V') (F : ι → SimpleGraph V) (e : Λ' ↪g Λ) :
    IsSubfactorization F' F e =
      (∀ i : ι', ∀ j : ι,
        (F' i).map e.toEmbedding ≤ F j ∨ Disjoint ((F' i).map e.toEmbedding) (F j)) := by
  rfl

/-- Logical characterization of `IsSubfactorization`. -/
@[simp]
theorem isSubfactorization_iff {V' V ι' ι : Type*} {Λ' : SimpleGraph V'} {Λ : SimpleGraph V}
    {F' : ι' → SimpleGraph V'} {F : ι → SimpleGraph V} {e : Λ' ↪g Λ} :
    IsSubfactorization F' F e ↔
      ∀ i : ι', ∀ j : ι,
        (F' i).map e.toEmbedding ≤ F j ∨ Disjoint ((F' i).map e.toEmbedding) (F j) := by
  rfl

/-- On a nonempty vertex set `V'`, if `F` contains `F'` as a subfactorization along `e : Λ' ↪g Λ`,
then every `1`-factor `F' i` embeds into some `1`-factor `F j`. -/
theorem IsSubfactorization.exists_le {V' V ι' ι : Type*} [Nonempty V']
    {Λ' : SimpleGraph V'} {Λ : SimpleGraph V}
    {F' : ι' → SimpleGraph V'} {F : ι → SimpleGraph V} {e : Λ' ↪g Λ}
    (hF' : Λ'.IsKFactorization 1 F') (hF : Λ.IsKFactorization 1 F)
    (hsub : IsSubfactorization F' F e) (i : ι') :
    ∃ j : ι, (F' i).map e.toEmbedding ≤ F j := by
  obtain ⟨u⟩ := ‹Nonempty V'›
  have hne : ((F' i).neighborSet u).Nonempty := by
    rw [← Set.encard_pos, (hF'.isKFactor i).encard_neighborSet u]
    exact zero_lt_one
  obtain ⟨v, huv⟩ := hne
  let x : V := e u
  let y : V := e v
  have hadjΛ : Λ.Adj x y := e.map_adj_iff.mpr ((hF'.isKFactor i).le huv)
  rw [← hF.iSup_eq, iSup_adj] at hadjΛ
  obtain ⟨j, hj⟩ := hadjΛ
  refine ⟨j, (hsub i j).resolve_right fun hdisj ↦ ?_⟩
  rw [disjoint_iff] at hdisj
  have hmap : ((F' i).map e.toEmbedding).Adj x y :=
    (map_adj_apply (f := e.toEmbedding) (G := F' i)).mpr huv
  have hbot : (((F' i).map e.toEmbedding) ⊓ F j).Adj x y := ⟨hmap, hj⟩
  rw [hdisj, bot_adj] at hbot
  exact hbot

end DifferencesAndSubfactorizations

end Papers.arxiv_2106_09468
