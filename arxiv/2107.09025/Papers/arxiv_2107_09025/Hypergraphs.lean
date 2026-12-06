module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Additive.BoseChowla
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort

/-!
# The Sum-Diameter of Uniform Hypergraphs

Formalization of Section 12 (`\label{section: sd hypergraph}`, `main.tex:1470-1569`) of Rupert Li,
*"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `inducedSumHypergraph`, `addIsolatedHypergraph`, `HypergraphIsIsolated`,
  `isIsolated_max_inducedSumHypergraph` (`main.tex:1485-1486`)
- `IsSumHypergraph`, `IsIntegralSumHypergraph`
  (Definition 12.1)
- `IsSumHypergraphLabelingWith`, `IsIntegralSumHypergraphLabelingWith`,
  `IsSumHypergraphLabeling`, `IsIntegralSumHypergraphLabeling`
- `hypergraphSumNumber` ($\sigma$), `hypergraphIntegralSumNumber` ($\zeta$)
  (Definition 12.2)
- `hypergraphSumDiameter` ($\mathrm{sd}$), `hypergraphIntegralSumDiameter` ($\mathrm{isd}$)
  (Definition 12.3)
- `hypergraphIntegralSumDiameter_le_hypergraphSumDiameter`
  (Proposition 12.4)
- `le_hypergraphSumDiameter` (Theorem 12.5)
- `IsBkSet`, `IsBkSet.injOn_powersetCard_sum`, `maxBkSetCard` ($R_k(k!, n)$),
  `bkSetAsymptoticConstant` ($\sigma_k(k!) = \liminf_{n \to \infty} R_k(k!, n) / n^{1/k}$, since
  existence of the limit for $k \ge 3$ is open and agrees with $\lim$ whenever it exists),
  `one_le_bkSetAsymptoticConstant` (Definitions 12.6–12.7, `main.tex:1530-1542`)
- `hypergraphSumDiameter_le_of_bkSet`, `hypergraphSumDiameter_le_bertrand`,
  `hypergraphSumDiameter_le_asymptotic`
  (Theorem 12.8)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset Filter
open scoped Topology

/-! ### 1. Induced $k$-Sum Hypergraphs, Isolated Vertices, and Max-Label Isolation -/

/-- The induced $k$-sum hypergraph of a finite integer set `L : Finset ℤ`: its edges are the
`k`-element subsets of `L` whose integer sum belongs to `L`. -/
def inducedSumHypergraph (k : ℕ) (L : Finset ℤ) : TauCeti.UniformHypergraph k L where
  edges := ((Finset.univ : Finset L).powersetCard k).filter
    fun e : Finset L ↦ (∑ x ∈ e, (x : ℤ)) ∈ L
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `inducedSumHypergraph`. -/
lemma inducedSumHypergraph_def (k : ℕ) (L : Finset ℤ) :
    inducedSumHypergraph k L =
      ⟨((Finset.univ : Finset L).powersetCard k).filter
          fun e : Finset L ↦ (∑ x ∈ e, (x : ℤ)) ∈ L,
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := rfl

/-- Edge finset of `inducedSumHypergraph`. -/
lemma edges_inducedSumHypergraph (k : ℕ) (L : Finset ℤ) :
    (inducedSumHypergraph k L).edges =
      ((Finset.univ : Finset L).powersetCard k).filter
        fun e : Finset L ↦ (∑ x ∈ e, (x : ℤ)) ∈ L := rfl

@[simp]
lemma mem_inducedSumHypergraph_edges_iff {k : ℕ} {L : Finset ℤ} {e : Finset L} :
    e ∈ (inducedSumHypergraph k L).edges ↔ e.card = k ∧ (∑ x ∈ e, (x : ℤ)) ∈ L := by
  rw [edges_inducedSumHypergraph, Finset.mem_filter, Finset.mem_powersetCard,
    and_iff_right (Finset.subset_univ e)]

/-- The `k`-uniform hypergraph obtained from `G` by adjoining `m` isolated vertices. -/
def addIsolatedHypergraph {V : Type*} (k : ℕ) (G : TauCeti.UniformHypergraph k V) (m : ℕ) :
    TauCeti.UniformHypergraph k (V ⊕ Fin m) where
  edges := G.edges.map (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding
  edge_card _ he := by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    simpa using G.edge_card e₀ he₀

/-- Definitional unfolding of `addIsolatedHypergraph`. -/
lemma addIsolatedHypergraph_def {V : Type*} (k : ℕ) (G : TauCeti.UniformHypergraph k V) (m : ℕ) :
    addIsolatedHypergraph k G m =
      ⟨G.edges.map (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding,
        fun _ he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
          simpa using G.edge_card e₀ he₀⟩ := rfl

/-- Edge finset of `addIsolatedHypergraph`. -/
lemma edges_addIsolatedHypergraph {V : Type*} (k : ℕ) (G : TauCeti.UniformHypergraph k V) (m : ℕ) :
    (addIsolatedHypergraph k G m).edges =
      G.edges.map (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding := rfl

@[simp]
lemma mem_addIsolatedHypergraph_edges_iff {V : Type*} {k : ℕ}
    {G : TauCeti.UniformHypergraph k V} {m : ℕ} {e : Finset (V ⊕ Fin m)} :
    e ∈ (addIsolatedHypergraph k G m).edges ↔
      ∃ e₀ ∈ G.edges, e₀.map ⟨Sum.inl, Sum.inl_injective⟩ = e := by
  rw [edges_addIsolatedHypergraph, Finset.mem_map]
  rfl

lemma map_mem_addIsolatedHypergraph_edges_iff {V : Type*} {k : ℕ}
    {G : TauCeti.UniformHypergraph k V} {m : ℕ} {e₀ : Finset V} :
    e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∈ (addIsolatedHypergraph k G m).edges ↔ e₀ ∈ G.edges := by
  rw [mem_addIsolatedHypergraph_edges_iff]
  refine ⟨?_, fun h ↦ ⟨e₀, h, rfl⟩⟩
  rintro ⟨e₁, he₁, hEq⟩
  exact ((Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).injective hEq) ▸ he₁

/-- Isomorphism on `addIsolatedHypergraph` induced by an isomorphism `G.Iso H`. -/
def addIsolatedHypergraphIso {V W : Type*} {k : ℕ}
    {G : TauCeti.UniformHypergraph k V} {H : TauCeti.UniformHypergraph k W}
    (φ : G.Iso H) (m : ℕ) :
    (addIsolatedHypergraph k G m).Iso (addIsolatedHypergraph k H m) where
  toEquiv := Equiv.sumCongr φ.toEquiv (Equiv.refl (Fin m))
  mem_edges_iff e _ := by
    classical
    let ψ := Equiv.sumCongr φ.toEquiv (Equiv.refl (Fin m))
    rw [mem_addIsolatedHypergraph_edges_iff, mem_addIsolatedHypergraph_edges_iff]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨e₀.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr he₀, ?_⟩
      ext (w | i) <;> simp
    · rintro ⟨e₁, he₁, hEq⟩
      refine ⟨e₁.map φ.toEquiv.symm.toEmbedding, ?_, ?_⟩
      · simpa using (φ.symm.map_mem_edges_iff (e := e₁)).mpr he₁
      · have h' := congrArg (Finset.map ψ.symm.toEmbedding) hEq
        have hR : (e.map ψ.toEmbedding).map ψ.symm.toEmbedding = e := by ext x; simp
        have hL : (e₁.map ⟨Sum.inl, Sum.inl_injective⟩).map ψ.symm.toEmbedding =
            (e₁.map φ.toEquiv.symm.toEmbedding).map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext (v | i) <;> simp [ψ]
        rw [hR, hL] at h'
        exact h'

/-- Predicate asserting that vertex `v` belongs to no hyperedge of `G`. -/
def HypergraphIsIsolated {V : Type*} {k : ℕ} (G : TauCeti.UniformHypergraph k V) (v : V) : Prop :=
  ∀ e ∈ G.edges, v ∉ e

/-- Definitional unfolding of `HypergraphIsIsolated`. -/
lemma hypergraphIsIsolated_def {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (v : V) :
    HypergraphIsIsolated G v = ∀ e ∈ G.edges, v ∉ e := rfl

@[simp]
lemma hypergraphIsIsolated_iff {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (v : V) :
    HypergraphIsIsolated G v ↔ ∀ e ∈ G.edges, v ∉ e := Iff.rfl

lemma hypergraphIsIsolated_iff_degree_eq_zero {V : Type*} [DecidableEq V] {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (v : V) :
    HypergraphIsIsolated G v ↔ G.degree v = 0 := by
  rw [TauCeti.UniformHypergraph.degree_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, hypergraphIsIsolated_iff]
  simp [TauCeti.UniformHypergraph.mem_incEdges_iff]

/-- For `2 ≤ k` and a nonempty positive integer set `L`, the maximum label `L.max' hL` is
isolated in `inducedSumHypergraph k L`. -/
lemma isIsolated_max_inducedSumHypergraph {k : ℕ} (hk : 2 ≤ k) {L : Finset ℤ}
    (hL : L.Nonempty) (hp : IsPositiveLabels L) :
    HypergraphIsIsolated (inducedSumHypergraph k L) ⟨L.max' hL, Finset.max'_mem L hL⟩ := by
  intro e he hmem
  rw [mem_inducedSumHypergraph_edges_iff] at he
  let vmax : L := ⟨L.max' hL, Finset.max'_mem L hL⟩
  have hne : (e.erase vmax).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hmem, he.1]; omega)
  obtain ⟨y, hy⟩ := hne
  have hpos : 0 < ∑ x ∈ e.erase vmax, (x : ℤ) :=
    lt_of_lt_of_le (hp y.1 y.2) (Finset.single_le_sum (fun x _ ↦ (hp x.1 x.2).le) hy)
  have hsum : ∑ x ∈ e, (x : ℤ) = L.max' hL + ∑ x ∈ e.erase vmax, (x : ℤ) := by
    simpa [vmax] using (Finset.add_sum_erase e (fun x : L ↦ (x : ℤ)) hmem).symm
  have hle : ∑ x ∈ e, (x : ℤ) ≤ L.max' hL := Finset.le_max' L _ he.2
  linarith

/-! ### 2. $k$-Sum Hypergraphs, Sum Number, and Sum-Diameter (Definitions 12.1–12.3) -/

/-- A $k$-uniform hypergraph `G` is a *$k$-sum hypergraph* if it is isomorphic to
`inducedSumHypergraph k L` for some positive integer set `L : Finset ℤ`. -/
def IsSumHypergraph {V : Type*} {k : ℕ} (G : TauCeti.UniformHypergraph k V) : Prop :=
  ∃ L : Finset ℤ, IsPositiveLabels L ∧ Nonempty (G.Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsSumHypergraph`. -/
lemma isSumHypergraph_def {V : Type*} {k : ℕ} (G : TauCeti.UniformHypergraph k V) :
    IsSumHypergraph G =
      ∃ L : Finset ℤ, IsPositiveLabels L ∧ Nonempty (G.Iso (inducedSumHypergraph k L)) := rfl

/-- A $k$-uniform hypergraph `G` is an *integral $k$-sum hypergraph* if it is isomorphic to
`inducedSumHypergraph k L` for some `L : Finset ℤ`. -/
def IsIntegralSumHypergraph {V : Type*} {k : ℕ} (G : TauCeti.UniformHypergraph k V) : Prop :=
  ∃ L : Finset ℤ, Nonempty (G.Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsIntegralSumHypergraph`. -/
lemma isIntegralSumHypergraph_def {V : Type*} {k : ℕ} (G : TauCeti.UniformHypergraph k V) :
    IsIntegralSumHypergraph G =
      ∃ L : Finset ℤ, Nonempty (G.Iso (inducedSumHypergraph k L)) := rfl

/-- `L` is a positive $k$-sum labeling of `G` with `m` additional isolated vertices. -/
def IsSumHypergraphLabelingWith {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (m : ℕ) (L : Finset ℤ) : Prop :=
  IsPositiveLabels L ∧ Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsSumHypergraphLabelingWith`. -/
lemma isSumHypergraphLabelingWith_def {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (m : ℕ) (L : Finset ℤ) :
    IsSumHypergraphLabelingWith G m L =
      (IsPositiveLabels L ∧
        Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))) := rfl

/-- `L` is an integral $k$-sum labeling of `G` with `m` additional isolated vertices. -/
def IsIntegralSumHypergraphLabelingWith {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (m : ℕ) (L : Finset ℤ) : Prop :=
  Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsIntegralSumHypergraphLabelingWith`. -/
lemma isIntegralSumHypergraphLabelingWith_def {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (m : ℕ) (L : Finset ℤ) :
    IsIntegralSumHypergraphLabelingWith G m L =
      Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L)) := rfl

/-- `L` is a positive $k$-sum labeling of `G` with some number of additional isolated vertices. -/
def IsSumHypergraphLabeling {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (L : Finset ℤ) : Prop :=
  IsPositiveLabels L ∧
    ∃ m : ℕ, Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsSumHypergraphLabeling`. -/
lemma isSumHypergraphLabeling_def {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (L : Finset ℤ) :
    IsSumHypergraphLabeling G L =
      (IsPositiveLabels L ∧
        ∃ m : ℕ, Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))) := rfl

/-- `L` is an integral $k$-sum labeling of `G` with some number of additional isolated vertices. -/
def IsIntegralSumHypergraphLabeling {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (L : Finset ℤ) : Prop :=
  ∃ m : ℕ, Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))

/-- Definitional unfolding of `IsIntegralSumHypergraphLabeling`. -/
lemma isIntegralSumHypergraphLabeling_def {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) (L : Finset ℤ) :
    IsIntegralSumHypergraphLabeling G L =
      ∃ m : ℕ, Nonempty ((addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L)) := rfl

/-- The sum number $\sigma(G)$ of a $k$-uniform hypergraph `G`: minimum number of isolated vertices
that must be added to `G` to yield a $k$-sum hypergraph. -/
noncomputable def hypergraphSumNumber {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf {m : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabelingWith G m L}

/-- The integral sum number $\zeta(G)$ of a $k$-uniform hypergraph `G`. -/
noncomputable def hypergraphIntegralSumNumber {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf {m : ℕ | ∃ L : Finset ℤ, IsIntegralSumHypergraphLabelingWith G m L}

/-- The sum-diameter $\mathrm{sd}(G)$ of a $k$-uniform hypergraph `G`: minimum `labelRange L`
over all positive $k$-sum labelings of `G`. -/
noncomputable def hypergraphSumDiameter {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabeling G L ∧ labelRange L = r}

/-- The integral sum-diameter $\mathrm{isd}(G)$ of a $k$-uniform hypergraph `G`: minimum
`labelRange L` over all integral $k$-sum labelings of `G`. -/
noncomputable def hypergraphIntegralSumDiameter {V : Type*} {k : ℕ}
    (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ, IsIntegralSumHypergraphLabeling G L ∧ labelRange L = r}

lemma hypergraphSumDiameter_le_of_labeling {V : Type*} {k : ℕ}
    {G : TauCeti.UniformHypergraph k V} {L : Finset ℤ} (h : IsSumHypergraphLabeling G L) :
    hypergraphSumDiameter G ≤ labelRange L :=
  Nat.sInf_le ⟨L, h, rfl⟩

lemma hypergraphSumDiameter_eq_of_iso {V W : Type*} {k : ℕ}
    {G : TauCeti.UniformHypergraph k V} {H : TauCeti.UniformHypergraph k W} (φ : G.Iso H) :
    hypergraphSumDiameter G = hypergraphSumDiameter H := by
  have h : {r : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabeling G L ∧ labelRange L = r} =
      {r : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabeling H L ∧ labelRange L = r} := by
    ext r
    constructor <;> rintro ⟨L, ⟨hp, m, ⟨ψ⟩⟩, hr⟩ <;> refine ⟨L, ⟨hp, m, ⟨?_⟩⟩, hr⟩
    · exact (addIsolatedHypergraphIso φ.symm m).trans ψ
    · exact (addIsolatedHypergraphIso φ m).trans ψ
  simp only [hypergraphSumDiameter, h]

/-- For `2 ≤ k`, any nonempty $k$-uniform hypergraph without isolated vertices cannot be a
$k$-sum hypergraph. -/
theorem not_isSumHypergraph_of_no_isolated {V : Type*} [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hno : ∀ v : V, ¬ HypergraphIsIsolated G v) :
    ¬ IsSumHypergraph G := by
  classical
  rintro ⟨L, hp, ⟨φ⟩⟩
  have hL : L.Nonempty := by obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨(φ v).1, (φ v).2⟩
  let v : V := φ.toEquiv.symm ⟨L.max' hL, Finset.max'_mem L hL⟩
  refine hno v fun e he hve ↦ isIsolated_max_inducedSumHypergraph hk hL hp (e.image φ)
    ((φ.mem_edges_image_iff (G.edge_card e he)).mp he) ?_
  have hv_eq : φ v = ⟨L.max' hL, Finset.max'_mem L hL⟩ := φ.toEquiv.apply_symm_apply _
  exact hv_eq ▸ Finset.mem_image_of_mem _ hve

/-! ### 3. $B_k$ Sets and Extremal Quantities $R_k(k!, n)$ and $\sigma_k(k!)$
(Definitions 12.6–12.7) -/

/-- A finite set `A : Finset ℕ` is a $B_k$ set (with multiplicity bound $k!$) if every coefficient
of `(\sum_{a \in A} X^a)^k` in `ℕ[X]` is at most `k!`. -/
def IsBkSet (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m : ℕ, ((∑ a ∈ A, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m ≤ k.factorial

/-- Definitional unfolding of `IsBkSet`. -/
lemma isBkSet_def (k : ℕ) (A : Finset ℕ) :
    IsBkSet k A =
      ∀ m : ℕ, ((∑ a ∈ A, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m ≤ k.factorial := rfl

lemma isBkSet_iff {k : ℕ} {A : Finset ℕ} :
    IsBkSet k A ↔
      ∀ m : ℕ, ((∑ a ∈ A, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m ≤ k.factorial := Iff.rfl

@[simp]
lemma isBkSet_empty (k : ℕ) : IsBkSet k ∅ := by
  intro m
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Finset.sum_empty, pow_zero, Polynomial.coeff_one, Nat.factorial_zero]
    split_ifs <;> omega
  · simp [zero_pow hk]

lemma isBkSet_one (A : Finset ℕ) : IsBkSet 1 A := by
  classical
  intro m
  rw [pow_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Nat.factorial_one]
  calc ∑ x ∈ A, (if m = x then 1 else 0)
      = (A.filter (m = ·)).card := (Finset.card_filter _ _).symm
    _ ≤ ({m} : Finset ℕ).card := Finset.card_le_card fun x hx ↦
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2.symm
    _ = 1 := Finset.card_singleton m

lemma IsBkSet.mono {k : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (hB : IsBkSet k B) : IsBkSet k A := by
  intro m
  rw [Finset.coeff_sum_X_pow_pow_eq_addRepCount]
  exact (Finset.addRepCount_mono hAB m).trans
    ((Finset.coeff_sum_X_pow_pow_eq_addRepCount k B m).symm ▸ hB m)

/-- Every additive $B_k[1]$ set in `ℕ` is a $B_k$ set. -/
lemma isBkSet_of_isAddSidonOfOrder {k : ℕ} {A : Finset ℕ}
    (hA : Set.IsAddSidonOfOrder (A : Set ℕ) k 1) : IsBkSet k A :=
  fun m ↦ Finset.coeff_sum_X_pow_pow_le_factorial hA m

private lemma permTuples_of_powersetCard {k : ℕ} {A e : Finset ℕ} (heA : e ⊆ A) (hec : e.card = k) :
    let P := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun f ↦ Finset.univ.image f = e
    P.card = k.factorial ∧ ∀ f ∈ P, ∑ i, f i = ∑ x ∈ e, x := by
  classical
  let φ : Fin k ≃ e := (e.equivFin.trans (finCongr hec)).symm
  let g : Equiv.Perm (Fin k) → (Fin k → ℕ) := fun σ i ↦ (φ (σ i)).1
  have hg_inj : Function.Injective g := fun σ₁ σ₂ hEq ↦
    Equiv.ext fun i ↦ φ.injective (Subtype.ext (congrFun hEq i))
  have hg_img : ∀ σ, Finset.univ.image (g σ) = e := fun σ ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ (σ i)).2, fun hx ↦ ⟨σ.symm (φ.symm ⟨x, hx⟩), by simp⟩⟩
  have hP_eq : ((Fintype.piFinset fun _ : Fin k ↦ A).filter fun f ↦ Finset.univ.image f = e) =
      Finset.univ.image g := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, hfimg⟩
      have hsub : ∀ i : Fin k, f i ∈ e := fun i ↦
        hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let hbij : Fin k → e := fun i ↦ ⟨f i, hsub i⟩
      have hsurj : Function.Surjective hbij := fun ⟨x, hx⟩ ↦ by
        rw [← hfimg] at hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        exact ⟨i, Subtype.ext hi⟩
      let ψ : Fin k ≃ e := Equiv.ofBijective hbij
        ((Fintype.bijective_iff_surjective_and_card hbij).mpr ⟨hsurj, by simp [hec]⟩)
      refine ⟨ψ.trans φ.symm, funext fun i ↦ ?_⟩
      change (φ ((ψ.trans φ.symm) i)).1 = f i
      simp [ψ, hbij]
    · rintro ⟨σ, rfl⟩
      exact ⟨fun i ↦ heA (φ (σ i)).2, hg_img σ⟩
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [hP_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (hP_eq ▸ hf)
    calc ∑ i : Fin k, g σ i
        = ∑ x : e, (x : ℕ) := Fintype.sum_equiv (σ.trans φ) _ _ fun _ ↦ rfl
      _ = ∑ x ∈ e, x := Finset.sum_coe_sort e (fun x ↦ x)

/-- If `A : Finset ℕ` is a $B_k$ set, then the subset-sum map `e ↦ ∑ x ∈ e, x` is injective on
`A.powersetCard k`. -/
theorem IsBkSet.injOn_powersetCard_sum {k : ℕ} {A : Finset ℕ} (hA : IsBkSet k A) :
    ((A.powersetCard k : Finset (Finset ℕ)) : Set (Finset ℕ)).InjOn fun e ↦ ∑ x ∈ e, x := by
  classical
  intro e₁ he₁ e₂ he₂ hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at he₁ he₂
  by_contra hne
  let m : ℕ := ∑ x ∈ e₁, x
  have hrep : Finset.addRepCount k A m ≤ k.factorial := by
    rw [← Finset.coeff_sum_X_pow_pow_eq_addRepCount]; exact hA m
  let P₁ := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun f ↦ Finset.univ.image f = e₁
  let P₂ := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun f ↦ Finset.univ.image f = e₂
  obtain ⟨hc₁, hs₁⟩ := permTuples_of_powersetCard he₁.1 he₁.2
  obtain ⟨hc₂, hs₂⟩ := permTuples_of_powersetCard he₂.1 he₂.2
  let T := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun f ↦ ∑ i, f i = m
  have hsub₁ : P₁ ⊆ T := fun f hf ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hs₁ f hf⟩
  have hsub₂ : P₂ ⊆ T := fun f hf ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (hs₂ f hf).trans hsum.symm⟩
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦
    hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  have hle : 2 * k.factorial ≤ T.card := by
    calc 2 * k.factorial = P₁.card + P₂.card := by rw [hc₁, hc₂]; ring
      _ = (P₁ ∪ P₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hT_eq : T.card = Finset.addRepCount k A m := (Finset.addRepCount_eq_card_filter k A m).symm
  have hpos := Nat.factorial_pos k
  omega

/-- Affine invariance of $B_k$ sets in `ℕ`: if `A` is a $B_k$ set and `0 < a`, then
`A.image (fun s ↦ a * s + b)` is also a $B_k$ set. -/
lemma IsBkSet.image_mul_add {k : ℕ} {A : Finset ℕ} (hA : IsBkSet k A) {a : ℕ} (ha : 0 < a)
    (b : ℕ) : IsBkSet k (A.image fun s ↦ a * s + b) := by
  classical
  intro m
  rw [Finset.coeff_sum_X_pow_pow_eq_addRepCount, Finset.addRepCount_eq_card_filter]
  set S := (Fintype.piFinset fun _ : Fin k ↦ A.image fun s ↦ a * s + b).filter
    fun t ↦ ∑ i, t i = m
  rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
  · simp [hS]
  · have hpre : ∀ t ∈ S, ∀ i, (t i - b) / a ∈ A ∧ a * ((t i - b) / a) + b = t i := by
      intro t ht i
      obtain ⟨s, hsA, hs⟩ := Finset.mem_image.mp
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 i)
      have hdiv : (t i - b) / a = s := by
        rw [← hs, Nat.add_sub_cancel, Nat.mul_div_cancel_left s ha]
      exact ⟨hdiv ▸ hsA, by rw [hdiv, hs]⟩
    have hsum : ∀ t ∈ S, a * (∑ i, (t i - b) / a) + k * b = ∑ i, t i := fun t ht ↦ by
      calc a * (∑ i, (t i - b) / a) + k * b
          = ∑ i, (a * ((t i - b) / a) + b) := by
            rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ = ∑ i, t i := Finset.sum_congr rfl fun i _ ↦ (hpre t ht i).2
    let m₀ := ∑ i, (t₀ i - b) / a
    let T := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun s ↦ ∑ i, s i = m₀
    have hle : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun t i ↦ (t i - b) / a) ?_ ?_
      · intro t ht
        have ht' := Finset.mem_coe.mp ht
        have hm1 := (hsum t ht').trans (Finset.mem_filter.mp ht').2
        have hm0 := (hsum t₀ ht₀).trans (Finset.mem_filter.mp ht₀).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ (hpre t ht' i).1,
           Nat.mul_left_cancel ha (Nat.add_right_cancel (hm1.trans hm0.symm))⟩)
      · intro t₁ ht₁ t₂ ht₂ hEq
        ext i
        have hi : (t₁ i - b) / a = (t₂ i - b) / a := congrFun hEq i
        rw [← (hpre t₁ (Finset.mem_coe.mp ht₁) i).2,
          ← (hpre t₂ (Finset.mem_coe.mp ht₂) i).2, hi]
    calc S.card ≤ T.card := hle
      _ = Finset.addRepCount k A m₀ := (Finset.addRepCount_eq_card_filter k A m₀).symm
      _ ≤ k.factorial := (Finset.coeff_sum_X_pow_pow_eq_addRepCount k A m₀) ▸ hA m₀

/-- `maxBkSetCard k n` ($R_k(k!, n)$): the largest cardinality of a $B_k$ set contained in
`Finset.Icc 1 n`. -/
noncomputable def maxBkSetCard (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ IsBkSet k A ∧ A.card = m}

/-- Definitional unfolding of `maxBkSetCard`. -/
lemma maxBkSetCard_def (k n : ℕ) :
    maxBkSetCard k n =
      sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ IsBkSet k A ∧ A.card = m} := rfl

private lemma bddAbove_bkSetCardSet (k n : ℕ) :
    BddAbove {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ IsBkSet k A ∧ A.card = m} :=
  ⟨n, by
    rintro m ⟨A, hsub, _, rfl⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)⟩

private lemma nonempty_bkSetCardSet (k n : ℕ) :
    {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ IsBkSet k A ∧ A.card = m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, isBkSet_empty k, Finset.card_empty⟩

lemma maxBkSetCard_le (k n : ℕ) : maxBkSetCard k n ≤ n := by
  rw [maxBkSetCard_def]
  exact csSup_le (nonempty_bkSetCardSet k n) fun m ⟨A, hsub, _, hm⟩ ↦
    hm ▸ (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

lemma le_maxBkSetCard_of_subset {k n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 n) (hA : IsBkSet k A) : A.card ≤ maxBkSetCard k n :=
  le_csSup (bddAbove_bkSetCardSet k n) ⟨A, hsub, hA, rfl⟩

private lemma maxBkSetCard_div_rpow_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) ≤
      ((k : ℝ) * (k.factorial : ℝ)) ^ ((1 : ℝ) / k) := by
  classical
  obtain ⟨A, hsub, hA, hcard⟩ :=
    Nat.sSup_mem (nonempty_bkSetCardSet k n) (bddAbove_bkSetCardSet k n)
  let img := (Fintype.piFinset fun _ : Fin k ↦ A).image fun f ↦ ∑ i, f i
  have himg_sub : img ⊆ Finset.Icc k (k * n) := fun m hm ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hm
    have hb : ∀ i : Fin k, 1 ≤ f i ∧ f i ≤ n := fun i ↦
      Finset.mem_Icc.mp (hsub (Fintype.mem_piFinset.mp hf i))
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum fun i _ ↦ (hb i).1
    · calc ∑ i : Fin k, f i ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ ↦ (hb i).2
        _ = k * n := by simp
  have himg_card : img.card ≤ k * n := by
    have h1 := Finset.card_le_card himg_sub
    rw [Nat.card_Icc] at h1
    have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k hn
    omega
  have hcard' : A.card = maxBkSetCard k n := hcard
  have hle_nat : (maxBkSetCard k n) ^ k ≤ k * n * k.factorial := by
    rw [← hcard', ← Finset.sum_addRepCount k A]
    calc ∑ m ∈ img, Finset.addRepCount k A m
        ≤ ∑ _m ∈ img, k.factorial := Finset.sum_le_sum fun m _ ↦ by
          rw [← Finset.coeff_sum_X_pow_pow_eq_addRepCount]; exact hA m
      _ = img.card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * n * k.factorial := Nat.mul_le_mul_right _ himg_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos hn_pos _
  have hle_real : (maxBkSetCard k n : ℝ) ^ k ≤ ((k : ℝ) * (k.factorial : ℝ)) * (n : ℝ) := by
    have hcast : ((maxBkSetCard k n : ℝ) ^ k) ≤ ((k * n * k.factorial : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    push_cast at hcast; linarith
  have hpow_rpow : ((maxBkSetCard k n : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) =
      (maxBkSetCard k n : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  refine (div_le_iff₀ hrpow_pos).mpr ?_
  calc (maxBkSetCard k n : ℝ)
      = ((maxBkSetCard k n : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) := hpow_rpow.symm
    _ ≤ (((k : ℝ) * (k.factorial : ℝ)) * (n : ℝ)) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hle_real)
          (by positivity)
    _ = ((k : ℝ) * (k.factorial : ℝ)) ^ ((1 : ℝ) / k) * (n : ℝ) ^ ((1 : ℝ) / k) :=
        Real.mul_rpow (by positivity) hn_pos.le

/-- The asymptotic density constant $\sigma_k(k!) = \liminf_{n \to \infty} R_k(k!, n) / n^{1/k}$
(formalized via `Filter.liminf` because limit existence for $k \ge 3$ is unproved; it coincides
with $\lim$ whenever the limit exists). -/
noncomputable def bkSetAsymptoticConstant (k : ℕ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop

/-- Definitional unfolding of `bkSetAsymptoticConstant`. -/
lemma bkSetAsymptoticConstant_def (k : ℕ) :
    bkSetAsymptoticConstant k =
      Filter.liminf (fun n : ℕ ↦ (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop :=
  rfl

/-! ### 4. General $B_k$ Construction, Proposition 12.4, and Theorem 12.5 -/

private lemma no_eq_mul_add_of_lt {a Q P r c : ℤ} (ha : 0 < a)
    (hlo : c < r) (hhi : r - c < a) (heq : a * Q + r = a * P + c) : False := by
  have h1 : P - Q ≤ 0 ∨ 1 ≤ P - Q := by omega
  rcases h1 with h | h <;> nlinarith

private lemma exists_labeling_of_isBkSet {V : Type*} [Fintype V] {k M : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {S : Finset ℕ} (hScard : S.card = Fintype.card V)
    (hSM : S ⊆ Finset.Icc 1 M) (hSBk : IsBkSet k S) :
    ∃ L : Finset ℤ, IsSumHypergraphLabelingWith G G.edges.card L ∧
      (labelRange L : ℤ) ≤ (k : ℤ) ^ 3 * (M : ℤ) + (k : ℤ) := by
  classical
  let sEquiv : V ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  let s : V → ℕ := fun v ↦ (sEquiv v).1
  have hs_inj : Function.Injective s := fun v₁ v₂ h ↦ sEquiv.injective (Subtype.ext h)
  have hs_bounds : ∀ v : V, 1 ≤ s v ∧ s v ≤ M := fun v ↦ Finset.mem_Icc.mp (hSM (sEquiv v).2)
  have h_eq_of_sum : ∀ {e₁ e₂ : Finset V}, e₁.card = k → e₂.card = k →
      (∑ v ∈ e₁, s v = ∑ v ∈ e₂, s v) → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hsum_n
    have mkMem : ∀ {e : Finset V}, e.card = k →
        e.image s ∈ (S.powersetCard k : Set (Finset ℕ)) := fun {e} he ↦
      Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact (sEquiv v).2,
        by rw [Finset.card_image_of_injective _ hs_inj, he]⟩)
    have hA_sum : ∑ x ∈ e₁.image s, x = ∑ x ∈ e₂.image s, x := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hs_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ hs_inj h)]
      exact hsum_n
    exact Finset.image_injective hs_inj
      (hSBk.injOn_powersetCard_sum (mkMem he₁) (mkMem he₂) hA_sum)
  let vLbl : V → ℤ := fun v ↦ (k : ℤ) ^ 2 * (s v : ℤ) + 1
  let edgeList : G.edges ≃ Fin G.edges.card := G.edges.equivFin
  let eLbl : Fin G.edges.card → ℤ := fun j ↦ ∑ v ∈ (edgeList.symm j).1, vLbl v
  have heLbl_form : ∀ j : Fin G.edges.card,
      eLbl j = (k : ℤ) ^ 2 * (∑ v ∈ (edgeList.symm j).1, (s v : ℤ)) + (k : ℤ) := fun j ↦ by
    dsimp only [eLbl, vLbl]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      G.edge_card _ (edgeList.symm j).2, nsmul_eq_mul, mul_one]
  let L : Finset ℤ := (Finset.univ.image vLbl) ∪ (Finset.univ.image eLbl)
  have hk2_pos : (0 : ℤ) < (k : ℤ) ^ 2 := by positivity
  have hv_inj : Function.Injective vLbl := fun v₁ v₂ h ↦
    hs_inj (Int.ofNat.inj (mul_left_cancel₀ hk2_pos.ne' (add_right_cancel h)))
  have he_inj : Function.Injective eLbl := fun j₁ j₂ h ↦ by
    rw [heLbl_form j₁, heLbl_form j₂] at h
    have hsum_n : ∑ v ∈ (edgeList.symm j₁).1, s v = ∑ v ∈ (edgeList.symm j₂).1, s v := by
      exact_mod_cast mul_left_cancel₀ hk2_pos.ne' (add_right_cancel h)
    exact edgeList.symm.injective (Subtype.ext (h_eq_of_sum (G.edge_card _ (edgeList.symm j₁).2)
      (G.edge_card _ (edgeList.symm j₂).2) hsum_n))
  have hv_e_disj : ∀ (v : V) (j : Fin G.edges.card), vLbl v ≠ eLbl j := fun v j h ↦ by
    rw [heLbl_form j] at h
    exact no_eq_mul_add_of_lt hk2_pos (by omega) (by nlinarith) h.symm
  have hp : IsPositiveLabels L := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      have := (hs_bounds v).1; dsimp only [vLbl]; nlinarith
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      rw [heLbl_form j]
      have hnn : 0 ≤ ∑ v ∈ (edgeList.symm j).1, (s v : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      nlinarith
  let fFun : V ⊕ Fin G.edges.card → L := Sum.elim
    (fun v ↦ ⟨vLbl v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩)
    (fun j ↦ ⟨eLbl j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
  have hf_inj : Function.Injective fFun := by
    rintro (v₁ | j₁) (v₂ | j₂) hEq
    · exact congrArg Sum.inl (hv_inj (congrArg Subtype.val hEq))
    · exact (hv_e_disj v₁ j₂ (congrArg Subtype.val hEq)).elim
    · exact (hv_e_disj v₂ j₁ (congrArg Subtype.val hEq).symm).elim
    · exact congrArg Sum.inr (he_inj (congrArg Subtype.val hEq))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h; exact ⟨Sum.inl v, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; exact ⟨Sum.inr j, rfl⟩
  let eqv : V ⊕ Fin G.edges.card ≃ L := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  let inlEmb : V ↪ V ⊕ Fin G.edges.card := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin G.edges.card ↪ V ⊕ Fin G.edges.card := ⟨Sum.inr, Sum.inr_injective⟩
  have hmem_iff : ∀ ⦃e : Finset (V ⊕ Fin G.edges.card)⦄, e.card = k →
      (e ∈ (addIsolatedHypergraph k G G.edges.card).edges ↔
        e.map eqv.toEmbedding ∈ (inducedSumHypergraph k L).edges) := by
    intro e hecard
    rw [mem_addIsolatedHypergraph_edges_iff, mem_inducedSumHypergraph_edges_iff,
      Finset.card_map, and_iff_right hecard, Finset.sum_map]
    let eV : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ e
    let eE : Finset (Fin G.edges.card) := Finset.univ.filter fun j ↦ Sum.inr j ∈ e
    have he_split : e = eV.map inlEmb ∪ eE.map inrEmb := by
      ext (v | j) <;> simp [eV, eE, inlEmb, inrEmb]
    have hdisj_split : Disjoint (eV.map inlEmb) (eE.map inrEmb) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp h2
      exact Sum.inl_ne_inr hEq.symm
    have hcard_split : eV.card + eE.card = k := by
      have h1 := congrArg Finset.card he_split
      rw [Finset.card_union_of_disjoint hdisj_split, Finset.card_map, Finset.card_map] at h1
      omega
    have hsum_split : ∑ w ∈ e, (eqv.toEmbedding w : ℤ) =
        (k : ℤ) ^ 2 * ((∑ v ∈ eV, (s v : ℤ)) +
          ∑ j ∈ eE, ∑ w ∈ (edgeList.symm j).1, (s w : ℤ)) +
          ((eV.card : ℤ) + (eE.card : ℤ) * (k : ℤ)) := by
      rw [he_split, Finset.sum_union hdisj_split, Finset.sum_map, Finset.sum_map]
      have hs1 : ∑ v ∈ eV, (eqv.toEmbedding (inlEmb v) : ℤ) =
          (k : ℤ) ^ 2 * (∑ v ∈ eV, (s v : ℤ)) + (eV.card : ℤ) := by
        change ∑ v ∈ eV, vLbl v = _
        simp [vLbl, Finset.sum_add_distrib, Finset.mul_sum]
      have hs2 : ∑ j ∈ eE, (eqv.toEmbedding (inrEmb j) : ℤ) =
          (k : ℤ) ^ 2 * (∑ j ∈ eE, ∑ w ∈ (edgeList.symm j).1, (s w : ℤ)) +
            (eE.card : ℤ) * (k : ℤ) := by
        change ∑ j ∈ eE, eLbl j = _
        simp [heLbl_form, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hs1, hs2]; ring
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have he_sum : ∑ w ∈ e₀.map ⟨Sum.inl, Sum.inl_injective⟩, (eqv.toEmbedding w : ℤ) =
          eLbl (edgeList ⟨e₀, he₀⟩) := by
        rw [Finset.sum_map]
        change ∑ v ∈ e₀, vLbl v = ∑ v ∈ (edgeList.symm (edgeList ⟨e₀, he₀⟩)).1, vLbl v
        rw [edgeList.symm_apply_apply]
      rw [he_sum]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · intro hmemL
      have heE_zero : eE.card = 0 := by
        by_contra hne0
        let r_rem : ℤ := (eV.card : ℤ) + (eE.card : ℤ) * (k : ℤ)
        have h1 : (1 : ℤ) ≤ eE.card := by exact_mod_cast Nat.pos_of_ne_zero hne0
        have h2 : (eE.card : ℤ) ≤ k := by exact_mod_cast (by omega : eE.card ≤ k)
        have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
        have hr_eq : r_rem = (k : ℤ) + (eE.card : ℤ) * ((k : ℤ) - 1) := by
          have : (eV.card : ℤ) + (eE.card : ℤ) = k := by exact_mod_cast hcard_split
          dsimp only [r_rem]; linarith
        have hr_lo : (k : ℤ) < r_rem := by nlinarith
        have hr_hi : r_rem ≤ (k : ℤ) ^ 2 := by nlinarith
        rcases Finset.mem_union.mp hmemL with hm | hm
        · obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hm
          exact no_eq_mul_add_of_lt hk2_pos (by omega) (by omega) (hsum_split.symm.trans hv₀.symm)
        · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hm
          rw [heLbl_form j₀] at hj₀
          exact no_eq_mul_add_of_lt hk2_pos hr_lo (by omega) (hsum_split.symm.trans hj₀.symm)
      have heE_empty : eE = ∅ := Finset.card_eq_zero.mp heE_zero
      have he_eq_eV : e = eV.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        rw [he_split, heE_empty, Finset.map_empty, Finset.union_empty]
      have hsum_eV : ∑ w ∈ e, (eqv.toEmbedding w : ℤ) =
          (k : ℤ) ^ 2 * (∑ v ∈ eV, (s v : ℤ)) + (k : ℤ) := by
        rw [hsum_split, heE_zero, heE_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_mul,
          add_zero, show eV.card = k by omega]
      rcases Finset.mem_union.mp hmemL with hm | hm
      · obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hm
        exact (no_eq_mul_add_of_lt hk2_pos (by omega) (by nlinarith)
          (hsum_eV.symm.trans hv₀.symm)).elim
      · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hm
        rw [heLbl_form j₀] at hj₀
        have hsum_z : (∑ v ∈ eV, (s v : ℤ)) = (∑ w ∈ (edgeList.symm j₀).1, (s w : ℤ)) :=
          mul_left_cancel₀ hk2_pos.ne' (add_right_cancel (hsum_eV.symm.trans hj₀.symm))
        have heV_eq : eV = (edgeList.symm j₀).1 := h_eq_of_sum (by omega)
          (G.edge_card _ (edgeList.symm j₀).2) (by exact_mod_cast hsum_z)
        exact ⟨eV, heV_eq ▸ (edgeList.symm j₀).2, he_eq_eV.symm⟩
  refine ⟨L, ⟨hp, ⟨⟨eqv, hmem_iff⟩⟩⟩, ?_⟩
  by_cases hL : L.Nonempty
  · refine (labelRange_le_of_subset_Icc hL fun x hx ↦ ⟨(hp x hx).le, ?_⟩).trans_eq (sub_zero _)
    have hk23 : (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 3 := by
      have : (2 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hM_le : (k : ℤ) ^ 2 * (M : ℤ) ≤ (k : ℤ) ^ 3 * (M : ℤ) :=
      mul_le_mul_of_nonneg_right hk23 (Int.natCast_nonneg M)
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      have hsv : (k : ℤ) ^ 2 * (s v : ℤ) ≤ (k : ℤ) ^ 2 * (M : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (hs_bounds v).2) hk2_pos.le
      dsimp only [vLbl]; linarith
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      rw [heLbl_form j]
      have hsum_le : ∑ w ∈ (edgeList.symm j).1, (s w : ℤ) ≤ (k : ℤ) * (M : ℤ) := by
        calc ∑ w ∈ (edgeList.symm j).1, (s w : ℤ)
            ≤ ∑ _w ∈ (edgeList.symm j).1, (M : ℤ) :=
              Finset.sum_le_sum fun w _ ↦ by exact_mod_cast (hs_bounds w).2
          _ = (k : ℤ) * (M : ℤ) := by
              rw [Finset.sum_const, G.edge_card _ (edgeList.symm j).2, nsmul_eq_mul]
      nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; rw [hL, labelRange_empty]; positivity

/-- Given any `(Fintype.card V)`-element $B_k$ subset `S ⊆ Finset.Icc 1 M`,
`hypergraphSumDiameter G ≤ k ^ 3 * M + k` for any `k`-uniform hypergraph `G` on `V` (`2 ≤ k`). -/
theorem hypergraphSumDiameter_le_of_bkSet {V : Type*} [Fintype V] {k M : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) {S : Finset ℕ} (hScard : S.card = Fintype.card V)
    (hSM : S ⊆ Finset.Icc 1 M) (hSBk : IsBkSet k S) :
    hypergraphSumDiameter G ≤ k ^ 3 * M + k := by
  obtain ⟨L, ⟨hp, hiso⟩, hrange⟩ := exists_labeling_of_isBkSet hk G hScard hSM hSBk
  have hcast : (hypergraphSumDiameter G : ℤ) ≤ (k : ℤ) ^ 3 * (M : ℤ) + (k : ℤ) :=
    (Int.ofNat_le.mpr (hypergraphSumDiameter_le_of_labeling ⟨hp, G.edges.card, hiso⟩)).trans hrange
  exact_mod_cast hcast

/-- Finiteness bound: every finite `k`-uniform hypergraph (`2 ≤ k`) admits a positive $k$-sum
labeling with `#G.edges` isolated vertices. -/
theorem exists_isSumHypergraphLabelingWith_card_edges {V : Type*} [Finite V] {k : ℕ}
    (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    ∃ L : Finset ℤ, IsSumHypergraphLabelingWith G G.edges.card L := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hScard, hSIcc, hSidon⟩ :=
    Finset.exists_finset_isAddSidonOfOrder_Icc (Fintype.card V) k (by omega)
  exact ⟨_, (exists_labeling_of_isBkSet hk G hScard hSIcc
    (isBkSet_of_isAddSidonOfOrder hSidon)).choose_spec.1⟩

lemma hypergraphSumNumber_le_card_edges {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) : hypergraphSumNumber G ≤ G.edges.card :=
  let ⟨L, hL⟩ := exists_isSumHypergraphLabelingWith_card_edges hk G
  Nat.sInf_le ⟨L, hL⟩

lemma exists_hypergraphSumDiameter_labeling {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    ∃ L : Finset ℤ, IsSumHypergraphLabeling G L ∧ labelRange L = hypergraphSumDiameter G := by
  obtain ⟨L₀, hp₀, hiso₀⟩ := exists_isSumHypergraphLabelingWith_card_edges hk G
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabeling G L ∧ labelRange L = r})
    ⟨labelRange L₀, ⟨L₀, ⟨hp₀, G.edges.card, hiso₀⟩, rfl⟩⟩

lemma hypergraphIntegralSumNumber_le_hypergraphSumNumber {V : Type*} [Finite V] {k : ℕ}
    (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    hypergraphIntegralSumNumber G ≤ hypergraphSumNumber G := by
  obtain ⟨L₀, hL₀⟩ := exists_isSumHypergraphLabelingWith_card_edges hk G
  obtain ⟨L, _, hiso⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ L : Finset ℤ, IsSumHypergraphLabelingWith G m L})
    ⟨G.edges.card, L₀, hL₀⟩
  exact Nat.sInf_le ⟨L, hiso⟩

/-- **Proposition 12.4**: for `2 ≤ k` and every finite `k`-uniform hypergraph `G`,
`hypergraphIntegralSumDiameter G ≤ hypergraphSumDiameter G`. -/
theorem hypergraphIntegralSumDiameter_le_hypergraphSumDiameter {V : Type*} [Finite V]
    {k : ℕ} (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    hypergraphIntegralSumDiameter G ≤ hypergraphSumDiameter G := by
  obtain ⟨L, ⟨_, m, hiso⟩, hr⟩ := exists_hypergraphSumDiameter_labeling hk G
  rw [← hr]
  exact Nat.sInf_le ⟨L, ⟨m, hiso⟩, rfl⟩

private lemma hypergraph_filter_ge_min_vertexLabel {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 1 ≤ k) {G : TauCeti.UniformHypergraph k V} {m : ℕ} {L : Finset ℤ}
    (hp : IsPositiveLabels L)
    (φ : (addIsolatedHypergraph k G m).Iso (inducedSumHypergraph k L))
    (hS : (Finset.univ.image fun v : V ↦ (φ (Sum.inl v)).1).Nonempty) :
    let L' := L.filter ((Finset.univ.image fun v : V ↦ (φ (Sum.inl v)).1).min' hS ≤ ·)
    IsPositiveLabels L' ∧ ∃ m' ≤ m,
      ∃ ψ : (addIsolatedHypergraph k G m').Iso (inducedSumHypergraph k L'),
        ∀ v : V, (ψ (Sum.inl v)).1 = (φ (Sum.inl v)).1 := by
  classical
  let S : Finset ℤ := Finset.univ.image fun v : V ↦ (φ (Sum.inl v)).1
  intro L'
  refine ⟨fun x hx ↦ hp x (Finset.mem_filter.mp hx).1, ?_⟩
  have hSL' : S ⊆ L' := fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(φ (Sum.inl v)).2, S.min'_le _ hx⟩
  let isoFin : Fin m → L := fun i ↦ φ (Sum.inr i)
  let remFin := (Finset.univ : Finset (Fin m)).filter fun i ↦ S.min' hS ≤ (isoFin i).1
  let m' := remFin.card
  refine ⟨m', (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m), ?_⟩
  let eqRem := remFin.equivFin
  let incl : (V ⊕ Fin m') → (V ⊕ Fin m) := Sum.elim Sum.inl (fun j ↦ Sum.inr (eqRem.symm j).1)
  have hincl_inj : Function.Injective incl := by
    rintro (u | j₁) (v | j₂) hEq
    · exact congrArg Sum.inl (Sum.inl.inj hEq)
    · exact (Sum.inl_ne_inr hEq).elim
    · exact (Sum.inr_ne_inl hEq).elim
    · exact congrArg Sum.inr (eqRem.symm.injective (Subtype.ext (Sum.inr.inj hEq)))
  let fFun : V ⊕ Fin m' → L' := Sum.elim
    (fun v ↦ ⟨(φ (Sum.inl v)).1, hSL' (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩)
    (fun j ↦ ⟨(isoFin (eqRem.symm j).1).1,
      Finset.mem_filter.mpr ⟨(isoFin _).2, (Finset.mem_filter.mp (eqRem.symm j).2).2⟩⟩)
  have hf_val : ∀ w : V ⊕ Fin m', (fFun w).1 = (φ (incl w)).1 := by rintro (v | j) <;> rfl
  have hf_inj : Function.Injective fFun := fun w₁ w₂ hEq ↦ by
    have hv : (φ (incl w₁)).1 = (φ (incl w₂)).1 :=
      (hf_val w₁).symm.trans ((congrArg (Subtype.val : L' → ℤ) hEq).trans (hf_val w₂))
    exact hincl_inj (φ.injective (Subtype.ext hv))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨x, hx⟩
    obtain ⟨hxL, hxmin⟩ := Finset.mem_filter.mp hx
    obtain ⟨w, hw⟩ := φ.toEquiv.surjective ⟨x, hxL⟩
    have hwv : (φ.toEquiv w).1 = x := congrArg (Subtype.val : L → ℤ) hw
    rcases w with v | i
    · exact ⟨Sum.inl v, Subtype.ext hwv⟩
    · have hval : (isoFin i).1 = x := hwv
      have hi : i ∈ remFin := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by rw [hval]; exact hxmin⟩
      refine ⟨Sum.inr (eqRem ⟨i, hi⟩), Subtype.ext ?_⟩
      dsimp [fFun, isoFin]; rw [eqRem.symm_apply_apply]; exact hwv
  let eqv : V ⊕ Fin m' ≃ L' := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  have hval_eq : ∀ w : V ⊕ Fin m', (eqv w : ℤ) = (φ (incl w) : ℤ) := hf_val
  have hmem_iff : ∀ ⦃e : Finset (V ⊕ Fin m')⦄, e.card = k →
      (e ∈ (addIsolatedHypergraph k G m').edges ↔
        e.map eqv.toEmbedding ∈ (inducedSumHypergraph k L').edges) := by
    intro e hecard
    rw [mem_addIsolatedHypergraph_edges_iff, mem_inducedSumHypergraph_edges_iff,
      Finset.card_map, and_iff_right hecard, Finset.sum_map]
    let e_old : Finset (V ⊕ Fin m) := e.map ⟨incl, hincl_inj⟩
    have he_old_card : e_old.card = k := by rw [Finset.card_map, hecard]
    have hsum_old : ∑ x ∈ e, (eqv x : ℤ) = ∑ y ∈ e_old.map φ.toEquiv.toEmbedding, (y : ℤ) := by
      rw [Finset.sum_map, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ hval_eq x
    have hφ_iff := φ.mem_edges_iff he_old_card
    rw [mem_addIsolatedHypergraph_edges_iff, mem_inducedSumHypergraph_edges_iff,
      Finset.card_map, and_iff_right he_old_card] at hφ_iff
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have h1 : e_old = e₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        dsimp only [e_old]; ext (v | i) <;> simp [incl]
      have hmem_L : ∑ y ∈ e_old.map φ.toEquiv.toEmbedding, (y : ℤ) ∈ L :=
        hφ_iff.mp ⟨e₀, he₀, h1.symm⟩
      rw [← hsum_old] at hmem_L
      refine Finset.mem_filter.mpr ⟨hmem_L, ?_⟩
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
        (show 0 < (e₀.map ⟨Sum.inl, Sum.inl_injective⟩).card by
          rw [Finset.card_map, G.edge_card e₀ he₀]; omega)
      exact ((Finset.mem_filter.mp (eqv w₀).2).2).trans (Finset.single_le_sum
        (fun x _ ↦ (hp _ (Finset.mem_filter.mp (eqv x).2).1).le) hw₀)
    · intro hmem_L'
      have hmem_L : ∑ y ∈ e_old.map φ.toEquiv.toEmbedding, (y : ℤ) ∈ L :=
        hsum_old ▸ (Finset.mem_filter.mp hmem_L').1
      obtain ⟨e₀, he₀, he₀_eq⟩ := hφ_iff.mpr hmem_L
      refine ⟨e₀, he₀, ?_⟩
      ext w
      rcases w with v | j
      · simpa [e_old, incl] using congrArg (Sum.inl v ∈ ·) he₀_eq
      · have hiff := congrArg (Sum.inr (eqRem.symm j).1 ∈ ·) he₀_eq
        have hlhs : Sum.inr (eqRem.symm j).1 ∉ e₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        simp only [hlhs, e_old, Finset.mem_map, Function.Embedding.coeFn_mk] at hiff
        constructor
        · intro hx; simp at hx
        · intro hj; exact False.elim (hiff.mpr ⟨Sum.inr j, hj, rfl⟩)
  exact ⟨⟨eqv, hmem_iff⟩, fun _ ↦ rfl⟩

private lemma int_strictMono_add_le {n : ℕ} {f : Fin n → ℤ} (hf : StrictMono f) (h0 : 0 < n)
    (i : Fin n) : f ⟨0, h0⟩ + (i : ℤ) ≤ f i := by
  rcases i with ⟨idx, hi⟩
  induction idx with
  | zero => simp
  | succ idx ih =>
    have hidx : idx < n := Nat.lt_of_succ_lt hi
    have hstep := hf (show (⟨idx, hidx⟩ : Fin n) < ⟨idx + 1, hi⟩ from Nat.lt_succ_self idx)
    have hih := ih hidx
    dsimp at hstep hih
    change f ⟨0, h0⟩ + ((idx + 1 : ℕ) : ℤ) ≤ f ⟨idx + 1, hi⟩
    push_cast
    omega

/-- **Theorem 12.5**: For `2 ≤ k` and a nonempty finite `k`-uniform hypergraph `G` of order
`n = Fintype.card V` without isolated vertices, `n + k * (k - 1) / 2 - 1 ≤ hypergraphSumDiameter G`.
-/
theorem le_hypergraphSumDiameter {V : Type*} [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (hno : ∀ v : V, ¬ HypergraphIsIsolated G v) :
    Fintype.card V + k * (k - 1) / 2 - 1 ≤ hypergraphSumDiameter G := by
  classical
  obtain ⟨L_opt, ⟨hp_opt, m_opt, ⟨φ_opt⟩⟩, hrange_opt⟩ :=
    exists_hypergraphSumDiameter_labeling hk G
  rw [← hrange_opt]
  have hS_opt : (Finset.univ.image fun v : V ↦ (φ_opt (Sum.inl v)).1).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  obtain ⟨hp, m, _, φ, _⟩ := hypergraph_filter_ge_min_vertexLabel (by omega) hp_opt φ_opt hS_opt
  let L := L_opt.filter ((Finset.univ.image fun v : V ↦ (φ_opt (Sum.inl v)).1).min' hS_opt ≤ ·)
  have hL : L.Nonempty := by obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, (φ (Sum.inl v)).2⟩
  refine le_trans ?_ (labelRange_mono hL (Finset.filter_subset _ _))
  let S : Finset ℤ := Finset.univ.image fun v : V ↦ (φ (Sum.inl v)).1
  have hS : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hSL : S ⊆ L := fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact (φ (Sum.inl v)).2
  have hinj_v : Function.Injective fun v : V ↦ (φ (Sum.inl v)).1 := fun u v h ↦
    Sum.inl.inj (φ.injective (Subtype.ext h))
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hinj_v, Finset.card_univ]
  have hkn : k ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hnot := hno v₀; rw [hypergraphIsIsolated_iff] at hnot; push Not at hnot
    obtain ⟨e₀, he₀, _⟩ := hnot
    exact (G.edge_card e₀ he₀).symm.trans_le (Finset.card_le_univ e₀)
  let n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  let a := S.orderEmbOfFin hScard
  have ha0 : a ⟨0, hn_pos⟩ = S.min' hS := Finset.orderEmbOfFin_zero hScard hn_pos
  let vmax_lbl := a ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  obtain ⟨vmax, _, hvmax_eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard _)
  have hnot_vmax := hno vmax; rw [hypergraphIsIsolated_iff] at hnot_vmax; push Not at hnot_vmax
  obtain ⟨e, heG, hvmax_in_e⟩ := hnot_vmax
  let E_lbl : Finset ℤ := e.image fun v : V ↦ (φ (Sum.inl v)).1
  have hE_card : E_lbl.card = k := by
    rw [Finset.card_image_of_injective _ hinj_v, G.edge_card e heG]
  have hE_sub : E_lbl ⊆ S := fun x hx ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hvmax_in_E : vmax_lbl ∈ E_lbl := Finset.mem_image.mpr ⟨vmax, hvmax_in_e, hvmax_eq⟩
  have hE_sum_mem : ∑ x ∈ E_lbl, x ∈ L := by
    have himg : (e.map ⟨Sum.inl, Sum.inl_injective⟩).map φ.toEquiv.toEmbedding ∈
        (inducedSumHypergraph k L).edges := by
      rw [← φ.mem_edges_iff (by rw [Finset.card_map]; exact G.edge_card e heG)]
      exact map_mem_addIsolatedHypergraph_edges_iff.mpr heG
    rw [mem_inducedSumHypergraph_edges_iff, Finset.sum_map, Finset.sum_map] at himg
    have hsum_eq : ∑ x ∈ E_lbl, x = ∑ v ∈ e, (φ (Sum.inl v) : ℤ) :=
      Finset.sum_image fun _ _ _ _ h ↦ hinj_v h
    exact hsum_eq ▸ himg.2
  have hmaxL_ge : ∑ x ∈ E_lbl, x ≤ L.max' hL := L.le_max' _ hE_sum_mem
  let T := E_lbl.erase vmax_lbl
  have hT_card : T.card = k - 1 := by rw [Finset.card_erase_of_mem hvmax_in_E, hE_card]
  let b := T.orderEmbOfFin hT_card
  have hk1_pos : 0 < k - 1 := by omega
  have hb0_ge : a ⟨0, hn_pos⟩ ≤ b ⟨0, hk1_pos⟩ :=
    ha0 ▸ S.min'_le _ (((Finset.erase_subset _ _).trans hE_sub)
      (Finset.orderEmbOfFin_mem T hT_card _))
  have hsum_T_ge : (k - 1 : ℤ) * a ⟨0, hn_pos⟩ + ∑ j : Fin (k - 1), (j : ℤ) ≤ ∑ x ∈ T, x := by
    rw [← Finset.image_orderEmbOfFin_univ T hT_card, Finset.sum_image fun _ _ _ _ h ↦ b.injective h]
    calc (k - 1 : ℤ) * a ⟨0, hn_pos⟩ + ∑ j : Fin (k - 1), (j : ℤ)
        = ∑ j : Fin (k - 1), (a ⟨0, hn_pos⟩ + (j : ℤ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      _ ≤ ∑ j : Fin (k - 1), (b ⟨0, hk1_pos⟩ + (j : ℤ)) :=
          Finset.sum_le_sum fun j _ ↦ add_le_add hb0_ge le_rfl
      _ ≤ ∑ j : Fin (k - 1), b j :=
          Finset.sum_le_sum fun j _ ↦ int_strictMono_add_le b.strictMono hk1_pos j
  have hvmax_ge : a ⟨0, hn_pos⟩ + (n - 1 : ℤ) ≤ vmax_lbl := by
    simpa [vmax_lbl, Nat.cast_sub hn_pos] using
      int_strictMono_add_le a.strictMono hn_pos ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  have hsum_E_eq : ∑ x ∈ E_lbl, x = vmax_lbl + ∑ x ∈ T, x :=
    (Finset.add_sum_erase E_lbl (fun x ↦ x) hvmax_in_E).symm
  have hminL_le : L.min' hL ≤ a ⟨0, hn_pos⟩ := ha0 ▸ L.min'_le _ (hSL (S.min'_mem hS))
  have ha0_pos : (1 : ℤ) ≤ a ⟨0, hn_pos⟩ := ha0 ▸ hp _ (hSL (S.min'_mem hS))
  have hsum_j_nat : 2 * ∑ j : Fin (k - 1), (j : ℕ) = (k - 1) * (k - 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x) (k - 1), mul_comm, Finset.sum_range_id_mul_two,
      show k - 1 - 1 = k - 2 by omega]
  have hsum_j_eq : (∑ j : Fin (k - 1), (j : ℤ)) = (((k - 1) * (k - 2) / 2 : ℕ) : ℤ) := by
    exact_mod_cast (show ∑ j : Fin (k - 1), (j : ℕ) = (k - 1) * (k - 2) / 2 by omega)
  have hnat_id : (k - 1) + (k - 1) * (k - 2) / 2 = k * (k - 1) / 2 := by
    have hmul : k * (k - 1) = (k - 1) * (k - 2) + 2 * (k - 1) := by
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide), add_comm]
  have hrange_z : (n : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) - 1 ≤ (labelRange L : ℤ) := by
    rw [intCast_labelRange hL]
    have h1 : (k : ℤ) - 1 ≤ ((k : ℤ) - 1) * a ⟨0, hn_pos⟩ := by nlinarith
    have h2 : ((k - 1 : ℕ) : ℤ) + (((k - 1) * (k - 2) / 2 : ℕ) : ℤ) =
        ((k * (k - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hnat_id
    have hk1_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk1_cast] at h2
    linarith
  omega

/-! ### 5. Bertrand Bound, PNT Short-Interval Primes, and Theorem 12.8 -/

/-- **Non-asymptotic universal upper bound**: for `2 ≤ k` and every `k`-uniform hypergraph `G` on
a finite vertex type `V`, `hypergraphSumDiameter G ≤ k ^ 3 * (2 * Fintype.card V) ^ k + k`. -/
theorem hypergraphSumDiameter_le_bertrand {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    hypergraphSumDiameter G ≤ k ^ 3 * (2 * Fintype.card V) ^ k + k := by
  obtain ⟨S, hScard, hSIcc, hSidon⟩ :=
    Finset.exists_finset_isAddSidonOfOrder_Icc (Fintype.card V) k (by omega)
  exact hypergraphSumDiameter_le_of_bkSet hk G hScard hSIcc (isBkSet_of_isAddSidonOfOrder hSidon)

private lemma tendsto_log_div_log_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv' : Tendsto (fun x : ℝ ↦ (Real.log c * (Real.log x)⁻¹ + 1)⁻¹) atTop (𝓝 1) := by
    simpa using hinv.inv₀ one_ne_zero
  refine hinv'.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  field_simp [hlogx]

private lemma eventually_exists_prime_Ioc_mul {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ c * x := by
  have hc0 : 0 < c := by linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hc_term : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_mul_const hc0)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx : 2 ≤ c * x := (div_le_iff₀' hc0).mp ((le_max_right _ _).trans hx)
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [(by linarith : x ≠ 0), hc0.ne', hlogx, hlogcx]
  have hdiff : Tendsto
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊c * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
        (x / Real.log x)) atTop (𝓝 (c - 1)) :=
    (hc_term.sub hPNT).congr fun x ↦ (sub_div _ _ _).symm
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hdiff.eventually (Ioi_mem_nhds (show (0 : ℝ) < c - 1 by linarith))] with x hx2 hgt
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hlt_count : Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊c * x⌋₊ := by
    exact_mod_cast (sub_pos.mp ((div_pos_iff_of_pos_right hquot_pos).mp hgt))
  have hy : 0 ≤ (c - 1) * x := mul_nonneg (by linarith) (by linarith)
  have hxy : x + (c - 1) * x = c * x := by ring
  have hcard_pos : 0 < ((Ioc ⌊x⌋₊ ⌊c * x⌋₊).filter Nat.Prime).card := by
    rw [← hxy, Nat.card_primes_Ioc_floor_eq_primeCounting_sub x hy, hxy]; omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  have hp' : p ∈ (Ioc ⌊x⌋₊ ⌊x + (c - 1) * x⌋₊).filter Nat.Prime := by rwa [hxy]
  have hp'' := (Nat.mem_primes_Ioc_floor_iff (by linarith : 0 ≤ x) hy).mp hp'
  rw [hxy] at hp''
  exact ⟨p, hp''⟩

/-- Lower bound $\sigma_k(k!) \ge 1$ (`main.tex:1542`) for all `1 ≤ k`, proved from the
Bose–Chowla construction and the Prime Number Theorem. -/
theorem one_le_bkSetAsymptoticConstant {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ bkSetAsymptoticConstant k := by
  rw [bkSetAsymptoticConstant_def]
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) := by
    refine ⟨((k : ℝ) * (k.factorial : ℝ)) ^ ((1 : ℝ) / k), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact maxBkSetCard_div_rpow_le hk hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine Filter.le_liminf_of_le hbounded.isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmax1 : maxBkSetCard 1 n = n := le_antisymm (maxBkSetCard_le 1 n) (by
      have h := le_maxBkSetCard_of_subset (Subset.rfl : Finset.Icc 1 n ⊆ Finset.Icc 1 n)
        (isBkSet_one _)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hmax1, Nat.cast_one, div_one, Real.rpow_one, div_self hn_pos.ne']
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
    have hr_le : r ≤ Filter.liminf
        (fun n : ℕ ↦ (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop := by
      by_cases hr0 : r ≤ 0
      · exact hr0.trans (Filter.le_liminf_of_le hbounded.isCoboundedUnder_ge
          (Eventually.of_forall fun _ ↦ by positivity))
      · push Not at hr0
        have hc : 1 < 1 / r := (one_lt_div hr0).mpr hr_lt
        have hrpow_atTop : Tendsto (fun n : ℕ ↦ r * (n : ℝ) ^ ((1 : ℝ) / k)) atTop atTop :=
          ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (k : ℝ))).comp
            tendsto_natCast_atTop_atTop).const_mul_atTop hr0
        refine Filter.le_liminf_of_le hbounded.isCoboundedUnder_ge ?_
        filter_upwards [eventually_ge_atTop 1,
          hrpow_atTop.eventually (eventually_exists_prime_Ioc_mul hc)] with n hn ⟨p, hp, hlo, hhi⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hmul_eq : 1 / r * (r * (n : ℝ) ^ ((1 : ℝ) / k)) = (n : ℝ) ^ ((1 : ℝ) / k) := by
          field_simp [hr0.ne']
        rw [hmul_eq] at hhi
        have hpk_le : p ^ k ≤ n := by
          have h1 : (p : ℝ) ^ k ≤ ((n : ℝ) ^ ((1 : ℝ) / k)) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg p) hhi k
          have h2 : ((n : ℝ) ^ ((1 : ℝ) / k)) ^ (k : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
          rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / k)) k, h2] at h1
          exact_mod_cast h1
        have hp_fact : Fact p.Prime := ⟨hp⟩
        have hB_sub : GaloisField.boseChowlaSet p k ⊆ Finset.Icc 1 n :=
          (GaloisField.boseChowlaSet_subset_Icc p k).trans
            (Finset.Icc_subset_Icc_right (Nat.sub_le_of_le_add (by omega)))
        have hp_le_max : p ≤ maxBkSetCard k n := by
          rw [← GaloisField.card_boseChowlaSet (p := p) hk2]
          exact le_maxBkSetCard_of_subset hB_sub
            (isBkSet_of_isAddSidonOfOrder (GaloisField.isAddSidonOfOrder_boseChowlaSet hk2))
        have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos hn_pos _
        calc r = (r * (n : ℝ) ^ ((1 : ℝ) / k)) / (n : ℝ) ^ ((1 : ℝ) / k) := by
              field_simp [hrpow_pos.ne']
          _ ≤ (p : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) :=
              div_le_div_of_nonneg_right hlo.le hrpow_pos.le
          _ ≤ (maxBkSetCard k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hp_le_max) hrpow_pos.le
    linarith

/-- **Theorem 12.8**: There exists a uniform constant `C > 0` such that for every `2 ≤ k` and
sufficiently large `n`, every `k`-uniform hypergraph `G` of order `n` satisfies
`hypergraphSumDiameter G ≤ C * k ^ 3 * n ^ k`. -/
theorem hypergraphSumDiameter_le_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : TauCeti.UniformHypergraph k (Fin n),
        (hypergraphSumDiameter G : ℝ) ≤ C * (k : ℝ) ^ 3 * (n : ℝ) ^ k := by
  refine ⟨4, by norm_num, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc : 1 < 1 + 1 / (k : ℝ) := by have : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos; linarith
  have hev := tendsto_natCast_atTop_atTop.eventually (eventually_exists_prime_Ioc_mul hc)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn ⟨p, hp, hnp, hpcn⟩ G
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hnB : n ≤ (GaloisField.boseChowlaSet p k).card := by
    rw [GaloisField.card_boseChowlaSet hk]
    exact (by exact_mod_cast hnp : n < p).le
  obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hnB
  have hdiam_nat : hypergraphSumDiameter G ≤ k ^ 3 * (p ^ k - 1) + k :=
    hypergraphSumDiameter_le_of_bkSet hk G (by simpa using hScard)
      (hSB.trans (GaloisField.boseChowlaSet_subset_Icc p k))
      ((isBkSet_of_isAddSidonOfOrder (GaloisField.isAddSidonOfOrder_boseChowlaSet hk)).mono hSB)
  have hdiam_le : (hypergraphSumDiameter G : ℝ) ≤ (k : ℝ) ^ 3 * (p : ℝ) ^ k + (k : ℝ) := by
    exact_mod_cast hdiam_nat.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) k)
  have h1k_le_exp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    have hexp : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k : ℝ))]
    have hpow := pow_le_pow_left₀ (by positivity) hexp k
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hk_pos.ne'] at hpow
  have hpk_le : (p : ℝ) ^ k ≤ 3 * (n : ℝ) ^ k := by
    have hpow : (p : ℝ) ^ k ≤ ((1 + 1 / (k : ℝ)) * (n : ℝ)) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hpcn k
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (h1k_le_exp.trans Real.exp_one_lt_three.le)
      (by positivity))
  have hk_le_prod : (k : ℝ) ≤ (k : ℝ) ^ 3 * (n : ℝ) ^ k := by
    have hnk : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hn)
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc (hypergraphSumDiameter G : ℝ)
      ≤ (k : ℝ) ^ 3 * (p : ℝ) ^ k + (k : ℝ) := hdiam_le
    _ ≤ (k : ℝ) ^ 3 * (3 * (n : ℝ) ^ k) + (k : ℝ) ^ 3 * (n : ℝ) ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left hpk_le (by positivity)) hk_le_prod
    _ = 4 * (k : ℝ) ^ 3 * (n : ℝ) ^ k := by ring

end Papers.arxiv_2107_09025
