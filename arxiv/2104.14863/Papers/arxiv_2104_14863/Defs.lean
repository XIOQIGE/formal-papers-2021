module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitava Bhattacharya, Aloysius Godinho,
   Pritam Majumder, Navin Singhi, "Reconstruction of hypergraphs from line graphs and degree
   sequences", arXiv:2104.14863, https://arxiv.org/abs/2104.14863. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.Hypergraph.MultiLineGraph
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Line Graph Characterization Definitions: Classes, Thresholds, and Forbidden Families

This module defines the core carriers, graph invariants, polynomial thresholds, maximal cliques,
claws, and finite forbidden induced subgraph families for Section 2 of Bhattacharya, Godinho,
Majumder, and Singhi on characterizing the line graphs $L_k^{(p)}$ of $k$-uniform multi-hypergraphs
of multiplicity at most $p$.

## Main declarations

- `Papers.arxiv_2104_14863.InLineGraphClass`, `inLineGraphClass_def`, `inLineGraphClass_iff`,
  `inLineGraphClass_of_iso`, `Iso.inLineGraphClass_iff`, `InLineGraphClass.mono_p`,
  `inLineGraphClass_bot`: the line graph class $L_k^{(p)}$, cross-universe hypergraph transport,
  isomorphism invariance, monotonicity in $p$, and empty-graph membership.
- `Papers.arxiv_2104_14863.commonNeighbors`, `mem_commonNeighbors_iff`,
  `commonNeighbors_pair`, `edgeDegree`, `edgeDegree_mk`, `HasMinEdgeDegree`,
  `hasMinEdgeDegree_def`, `hasMinEdgeDegree_iff`: common neighbor sets, triangle-counting edge
  degree, and minimum edge degree $\delta_e(G)$.
- `Papers.arxiv_2104_14863.thresholdPoly`, `thresholdMvPoly`,
  `thresholdMvPoly_totalDegree_le_four`, `eval_thresholdMvPoly`, `cliqueThreshold`,
  `cliqueThreshold_coe_int`, `four_le_cliqueThreshold`, `p_mul_k_lt_cliqueThreshold`: the
  edge-degree threshold $f(k, p) = p k^3 + (p - 3)k + 1$ (written in $\mathbb{N}$ without
  truncation) and clique threshold $p k^2 + (p - 2)k + 2$.
- `Papers.arxiv_2104_14863.IsMaximalClique`, `isMaximalClique_def`,
  `exists_superset_isMaximalClique`, `IsMaximalClique.exists_not_adj_of_notMem`, `clawGraph`,
  `isInducedSubgraphFree_clawGraph_iff`: maximal cliques and $(r)$-claws $K_{1, r}$.
- `Papers.arxiv_2104_14863.IsF1Graph`, `IsF2Graph`, `IsF3Graph`, `Iso.isF1Graph_iff`,
  `Iso.isF2Graph_iff`, `Iso.isF3Graph_iff`, `forbiddenMaxOrder`, `forbiddenFamily`,
  `HasNoForbiddenInduced`, `hasNoForbiddenInduced_iff`: the forbidden families
  $\mathcal{F}_1(p, k), \mathcal{F}_2(p, k), \mathcal{F}_3(p, k)$, the finite family
  $\mathcal{F}(p, k)$, and induced-subgraph freeness equivalence.

## Source correspondence

- `main.tex` (arXiv:2104.14863):
  - Section 1: `InLineGraphClass`, `commonNeighbors`, `edgeDegree`, `HasMinEdgeDegree`,
    `thresholdPoly`, `thresholdMvPoly`.
  - Section 2: `cliqueThreshold`, `IsMaximalClique`, `clawGraph`, `IsF1Graph`, `IsF2Graph`,
    `IsF3Graph`, `forbiddenFamily`, `HasNoForbiddenInduced`.

## Formalization Notes

None (routine natural-number subtraction forms avoid truncation of $p - 3$ and $p - 2$ when
$p \in \{1, 2\}$, while matching the integer polynomials for $k, p \ge 1$).
-/

namespace Papers.arxiv_2104_14863

@[expose] public section

open scoped Finset

universe u v w

/-! ### Line graph class `L_k^{(p)}` -/

section LineGraphClass

/-- The line graph class $L_k^{(p)}$ of simple graphs isomorphic to the line graph of a
`k`-uniform multi-hypergraph `H` with maximum pair degree `H.maxPairDegree ≤ p`. -/
def InLineGraphClass {V : Type u} (G : SimpleGraph V) (k p : ℕ) : Prop :=
  ∃ (X E : Type u) (H : MultiHypergraph X E),
    H.IsUniform k ∧ H.maxPairDegree ≤ p ∧ Nonempty (G ≃g H.lineGraph)

/-- Definitional unfolding of `InLineGraphClass G k p`. -/
lemma inLineGraphClass_def {V : Type u} (G : SimpleGraph V) (k p : ℕ) :
    InLineGraphClass G k p ↔
      ∃ (X E : Type u) (H : MultiHypergraph X E),
        H.IsUniform k ∧ H.maxPairDegree ≤ p ∧ Nonempty (G ≃g H.lineGraph) := Iff.rfl

/-- Characterization of `InLineGraphClass` via explicit pair-degree bounds `H.pairDegree u v ≤ p`
for all distinct vertices `u ≠ v`. -/
lemma inLineGraphClass_iff {V : Type u} {G : SimpleGraph V} {k p : ℕ} :
    InLineGraphClass G k p ↔
      ∃ (X E : Type u) (H : MultiHypergraph X E),
        H.IsUniform k ∧ (∀ u v : X, u ≠ v → H.pairDegree u v ≤ p) ∧
          Nonempty (G ≃g H.lineGraph) := by
  simp only [inLineGraphClass_def, MultiHypergraph.maxPairDegree_le_iff]

/-- If `G : SimpleGraph V` (`V : Type u`) is isomorphic to `H.lineGraph` for a `k`-uniform
multi-hypergraph `H` of maximum pair degree at most `p` in arbitrary universes `(v, w)`, then `G`
belongs to `InLineGraphClass G k p` by transporting `H` into `Type u`. -/
theorem inLineGraphClass_of_iso {V : Type u} {G : SimpleGraph V}
    {X' : Type v} {E' : Type w} {H : MultiHypergraph X' E'} {k p : ℕ}
    (hunif : H.IsUniform k) (hpair : H.maxPairDegree ≤ p) (iso : G ≃g H.lineGraph) :
    InLineGraphClass G k p := by
  classical
  let _ : Fintype V := Fintype.ofEquiv H.edges iso.toEquiv.symm
  let eV : H.verts ≃ ULift.{u} (Fin #H.verts) := H.verts.equivFin.trans Equiv.ulift.symm
  let f : ULift.{u} (Fin #H.verts) ↪ X' :=
    ⟨fun x ↦ (eV.symm x).1, fun _ _ h ↦ eV.symm.injective (Subtype.ext h)⟩
  have hrange : ∀ x' ∈ H.verts, ∃ x : ULift.{u} (Fin #H.verts), f x = x' := fun x' hx' ↦
    ⟨eV ⟨x', hx'⟩, congrArg Subtype.val (eV.symm_apply_apply ⟨x', hx'⟩)⟩
  let H' : MultiHypergraph (ULift.{u} (Fin #H.verts)) V :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun v ↦ (H.inc ((iso v : H.edges) : E')).preimage f f.injective.injOn
      inc_subset_verts := fun _ _ x _ ↦ Finset.mem_univ x
      inc_eq_empty_of_notMem := fun v hv ↦ False.elim (hv (Finset.mem_univ v)) }
  have hmem_inc : ∀ (v : V) (x : ULift.{u} (Fin #H.verts)),
      x ∈ H'.inc v ↔ f x ∈ H.inc ((iso v : H.edges) : E') := fun v x ↦
    Finset.mem_preimage (hf := f.injective.injOn)
  have hunif' : H'.IsUniform k := by
    intro v _
    have hsub : ∀ x' ∈ H.inc ((iso v : H.edges) : E'), x' ∈ Set.range f := fun x' hx' ↦
      hrange x' (H.inc_subset_verts (iso v).2 hx')
    have hcard : #(H'.inc v) = #(H.inc ((iso v : H.edges) : E')) := by
      change #((H.inc ((iso v : H.edges) : E')).preimage f f.injective.injOn) = _
      rw [Finset.card_preimage]
      congr 1
      ext x'
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hsub x'
    rw [hcard]
    exact hunif _ (iso v).2
  have hpair' : H'.maxPairDegree ≤ p := by
    rw [MultiHypergraph.maxPairDegree_le_iff]
    intro x y hxy
    have hfxy : f x ≠ f y := f.injective.ne hxy
    have hle : H.pairDegree (f x) (f y) ≤ p :=
      (MultiHypergraph.pairDegree_le_maxPairDegree hfxy).trans hpair
    have hcard_le : H'.pairDegree x y ≤ H.pairDegree (f x) (f y) := by
      rw [MultiHypergraph.pairDegree_def, MultiHypergraph.pairDegree_def]
      refine Finset.card_le_card_of_injOn (fun v ↦ ((iso v : H.edges) : E')) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, MultiHypergraph.mem_pairIncEdges_iff] at hv ⊢
        exact ⟨(iso v).2, (hmem_inc v x).mp hv.2.1, (hmem_inc v y).mp hv.2.2⟩
      · intro v₁ _ v₂ _ hvv
        exact iso.injective (Subtype.ext hvv)
    exact hcard_le.trans hle
  let iso' : G ≃g H'.lineGraph :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro u v
        rw [MultiHypergraph.lineGraph_adj_iff_exists, ← iso.map_rel_iff,
          MultiHypergraph.lineGraph_adj_iff_exists]
        refine and_congr ?_ ?_
        · constructor
          · intro huv heq
            exact huv (Subtype.ext (iso.injective heq))
          · intro huv heq
            exact huv (congrArg iso (Subtype.ext_iff.mp heq))
        · constructor
          · rintro ⟨x, hxu, hxv⟩
            exact ⟨f x, (hmem_inc u x).mp hxu, (hmem_inc v x).mp hxv⟩
          · rintro ⟨x', hx'u, hx'v⟩
            obtain ⟨x, rfl⟩ := hrange x' (H.inc_subset_verts (iso u).2 hx'u)
            exact ⟨x, (hmem_inc u x).mpr hx'u, (hmem_inc v x).mpr hx'v⟩ }
  exact ⟨ULift.{u} (Fin #H.verts), V, H', hunif', hpair', ⟨iso'⟩⟩

/-- Membership in `InLineGraphClass · k p` is invariant under graph isomorphism. -/
lemma Iso.inLineGraphClass_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {k p : ℕ} :
    InLineGraphClass G₁ k p ↔ InLineGraphClass G₂ k p := by
  refine ⟨fun ⟨_, _, _, hunif, hpair, ⟨iso⟩⟩ ↦ ?_, fun ⟨_, _, _, hunif, hpair, ⟨iso⟩⟩ ↦ ?_⟩
  · exact inLineGraphClass_of_iso hunif hpair (e.symm.trans iso)
  · exact inLineGraphClass_of_iso hunif hpair (e.trans iso)

/-- `InLineGraphClass` is monotone in the maximum pair-degree bound `p`. -/
lemma InLineGraphClass.mono_p {V : Type u} {G : SimpleGraph V} {k p₁ p₂ : ℕ}
    (h : InLineGraphClass G k p₁) (hp : p₁ ≤ p₂) : InLineGraphClass G k p₂ := by
  rcases h with ⟨X, E, H, hunif, hpair, hiso⟩
  exact ⟨X, E, H, hunif, hpair.trans hp, hiso⟩

/-- For any finite vertex type `V` and parameters `k : ℕ`, `1 ≤ p`, the edgeless graph `⊥`
belongs to `InLineGraphClass (⊥ : SimpleGraph V) k p` via disjoint `k`-sets `V × Fin k`. -/
theorem inLineGraphClass_bot {V : Type u} [Finite V] {k p : ℕ} (hp : 1 ≤ p) :
    InLineGraphClass (⊥ : SimpleGraph V) k p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let emb (v : V) : Fin k ↪ V × Fin k :=
    ⟨fun i ↦ (v, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let H : MultiHypergraph (V × Fin k) V :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun v ↦ Finset.univ.map (emb v)
      inc_subset_verts := fun _ _ x _ ↦ Finset.mem_univ x
      inc_eq_empty_of_notMem := fun v hv ↦ False.elim (hv (Finset.mem_univ v)) }
  have hunif : H.IsUniform k := by
    intro v _
    change #(Finset.univ.map (emb v)) = k
    rw [Finset.card_map, Finset.card_fin]
  have hpair : H.maxPairDegree ≤ p := by
    rw [MultiHypergraph.maxPairDegree_le_iff]
    intro x y _
    have hsub : H.pairIncEdges x y ⊆ {x.1} := by
      intro v hv
      rw [MultiHypergraph.mem_pairIncEdges_iff] at hv
      have hxv : x ∈ Finset.univ.map (emb v) := hv.2.1
      rw [Finset.mem_map] at hxv
      rcases hxv with ⟨i, _, hi⟩
      have h1 : v = x.1 := congrArg Prod.fst hi
      simpa [Finset.mem_singleton] using h1
    rw [MultiHypergraph.pairDegree_def]
    exact (Finset.card_le_card hsub).trans (by simp [hp])
  let iso : (⊥ : SimpleGraph V) ≃g H.lineGraph :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro u v
        rw [SimpleGraph.bot_adj, MultiHypergraph.lineGraph_adj_iff_exists]
        constructor
        · rintro ⟨huv, x, hxu, hxv⟩
          have h1 : x ∈ Finset.univ.map (emb u) := hxu
          have h2 : x ∈ Finset.univ.map (emb v) := hxv
          rw [Finset.mem_map] at h1 h2
          rcases h1 with ⟨i, _, hi⟩
          rcases h2 with ⟨j, _, hj⟩
          have hu : u = x.1 := congrArg Prod.fst hi
          have hv : v = x.1 := congrArg Prod.fst hj
          exact False.elim (huv (Subtype.ext (hu.trans hv.symm)))
        · exact False.elim }
  exact ⟨V × Fin k, V, H, hunif, hpair, ⟨iso⟩⟩

end LineGraphClass

/-! ### Common neighbors and edge degree -/

section CommonNeighborsAndEdgeDegree

variable {V : Type*}

/-- The common neighborhood `commonNeighbors G S` of a vertex subset `S : Finset V`, consisting of
all vertices adjacent in `G` to every vertex in `S`. -/
def commonNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ ∀ u ∈ S, G.Adj u v)

/-- Membership characterization for `commonNeighbors G S`. -/
@[simp, grind =] lemma mem_commonNeighbors_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ commonNeighbors G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonNeighbors]

/-- On a pair `{a, b}`, `commonNeighbors G {a, b}` equals `G.neighborFinset a ∩ G.neighborFinset b`.
-/
@[simp, grind =] lemma commonNeighbors_pair (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b : V) :
    commonNeighbors G {a, b} = G.neighborFinset a ∩ G.neighborFinset b := by
  ext v
  simp [Finset.mem_inter]

/-- The edge degree of an edge `e : G.edgeSet` in `G`, equal to the number of triangles containing
`e` (equivalently `#(G.neighborFinset x ∩ G.neighborFinset y)` for `e = s(x, y)`). -/
def edgeDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (e : G.edgeSet) : ℕ :=
  Sym2.lift ⟨fun x y ↦ #(Finset.univ.filter fun v ↦ G.Adj x v ∧ G.Adj y v),
    fun _ _ ↦ congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_comm)⟩ e.1

/-- Evaluation of `edgeDegree` on an edge `⟨s(x, y), h⟩` with `h : s(x, y) ∈ G.edgeSet`. -/
@[simp, grind =] lemma edgeDegree_mk (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {x y : V} (h : s(x, y) ∈ G.edgeSet) :
    edgeDegree G ⟨s(x, y), h⟩ = #(G.neighborFinset x ∩ G.neighborFinset y) := by
  simp only [edgeDegree, Sym2.lift_mk]
  congr 1
  ext v
  simp

/-- Evaluation of `edgeDegree` on an edge formed from `h : G.Adj x y`. -/
lemma edgeDegree_mk_adj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {x y : V} (h : G.Adj x y) :
    edgeDegree G ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = #(G.neighborFinset x ∩ G.neighborFinset y) :=
  edgeDegree_mk G (G.mem_edgeSet.mpr h)

/-- A finite graph `G` has minimum edge degree at least `d` if every edge `e : G.edgeSet` has
`d ≤ edgeDegree G e`. -/
def HasMinEdgeDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ e : G.edgeSet, d ≤ edgeDegree G e

/-- Definitional unfolding of `HasMinEdgeDegree G d`. -/
lemma hasMinEdgeDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ) :
    HasMinEdgeDegree G d ↔ ∀ e : G.edgeSet, d ≤ edgeDegree G e := Iff.rfl

/-- Vertex-pair characterization of `HasMinEdgeDegree G d`. -/
lemma hasMinEdgeDegree_iff [DecidableEq V] {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} :
    HasMinEdgeDegree G d ↔
      ∀ x y : V, G.Adj x y → d ≤ #(G.neighborFinset x ∩ G.neighborFinset y) := by
  constructor
  · intro h x y hxy
    simpa [edgeDegree_mk_adj G hxy] using h ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
  · intro h e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeSet.mp he
      simpa [edgeDegree_mk G he] using h x y hxy

end CommonNeighborsAndEdgeDegree

/-! ### Polynomial threshold bounds -/

section Thresholds

/-- The edge-degree threshold $f(k, p) = p k^3 + (p - 3)k + 1$, written in $\mathbb{N}$ as
`p * k ^ 3 + p * k + 1 - 3 * k` to avoid natural-number subtraction truncation at `p = 1, 2`. -/
def thresholdPoly (k p : ℕ) : ℕ := p * k ^ 3 + p * k + 1 - 3 * k

/-- Bivariate integer polynomial representation of $f(k, p) = p k^3 + (p - 3)k + 1$, with
variable `0` representing `k` and variable `1` representing `p`. -/
noncomputable def thresholdMvPoly : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 * (MvPolynomial.X 0) ^ 3 + (MvPolynomial.X 1 - 3) * MvPolynomial.X 0 + 1

/-- The bivariate threshold polynomial `thresholdMvPoly` has total degree at most `4`. -/
theorem thresholdMvPoly_totalDegree_le_four : thresholdMvPoly.totalDegree ≤ 4 := by
  have h1 : (MvPolynomial.X 1 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 3).totalDegree ≤
      4 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (R := ℤ) 1).le
    have hx0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 3).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_pow _ 3).trans (by simp [MvPolynomial.totalDegree_X])
    omega
  have h2 : (((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) - 3) * MvPolynomial.X 0).totalDegree ≤
      4 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx13 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) - 3).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      have h3 : (3 : MvPolynomial (Fin 2) ℤ).totalDegree = 0 := by
        rw [show (3 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (3 : ℤ) by norm_num,
          MvPolynomial.totalDegree_C]
      rw [MvPolynomial.totalDegree_X, h3]
      omega
    have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (R := ℤ) 0).le
    omega
  have h12 : (MvPolynomial.X 1 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 +
      (MvPolynomial.X 1 - 3) * MvPolynomial.X 0).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
  have hone : (1 : MvPolynomial (Fin 2) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_one
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h12 (by omega))

/-- For `1 ≤ k` and `1 ≤ p`, evaluating `thresholdMvPoly` at `![(k : ℤ), (p : ℤ)]` equals
`(thresholdPoly k p : ℤ)`. -/
theorem eval_thresholdMvPoly {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    MvPolynomial.eval ![(k : ℤ), (p : ℤ)] thresholdMvPoly = (thresholdPoly k p : ℤ) := by
  have hle : 3 * k ≤ p * k ^ 3 + p * k + 1 := by
    have hpk : k ≤ p * k := Nat.le_mul_of_pos_left _ hp
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · have hpk3 : 1 ≤ p * 1 ^ 3 := by simpa using hp
      omega
    · have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
      have hk3 : 2 * k ≤ k ^ 3 := by
        rw [pow_three, ← mul_assoc]
        exact h2k.trans (Nat.le_mul_of_pos_right _ hk)
      have hpk3 : k ^ 3 ≤ p * k ^ 3 := Nat.le_mul_of_pos_left _ hp
      omega
  rw [thresholdPoly, Int.ofNat_sub hle]
  simp [thresholdMvPoly]
  ring

/-- The large-clique threshold $p k^2 + (p - 2)k + 2$, written in $\mathbb{N}$ as
`p * k ^ 2 + p * k + 2 - 2 * k`. -/
def cliqueThreshold (k p : ℕ) : ℕ := p * k ^ 2 + p * k + 2 - 2 * k

/-- Integer cast identity `(cliqueThreshold k p : ℤ) = p * k ^ 2 + (p - 2) * k + 2` for `1 ≤ k`
and `1 ≤ p`. -/
theorem cliqueThreshold_coe_int {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (cliqueThreshold k p : ℤ) = (p : ℤ) * (k : ℤ) ^ 2 + ((p : ℤ) - 2) * (k : ℤ) + 2 := by
  have hle : 2 * k ≤ p * k ^ 2 + p * k + 2 := by
    have hk2 : k ≤ k ^ 2 := by nlinarith
    have hpk2 : k ^ 2 ≤ p * k ^ 2 := Nat.le_mul_of_pos_left _ hp
    have hpk : k ≤ p * k := Nat.le_mul_of_pos_left _ hp
    omega
  rw [cliqueThreshold, Int.ofNat_sub hle]
  push_cast
  ring

/-- For `2 ≤ k` and `1 ≤ p`, the large-clique threshold satisfies `4 ≤ cliqueThreshold k p`. -/
theorem four_le_cliqueThreshold {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    4 ≤ cliqueThreshold k p := by
  rw [cliqueThreshold]
  have hpk2 : k ^ 2 ≤ p * k ^ 2 := Nat.le_mul_of_pos_left _ hp
  have hpk : k ≤ p * k := Nat.le_mul_of_pos_left _ hp
  have hk2 : 2 * k + 2 ≤ k ^ 2 + k := by nlinarith
  omega

/-- For `2 ≤ k` and `1 ≤ p`, `p * k < cliqueThreshold k p`. -/
theorem p_mul_k_lt_cliqueThreshold {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    p * k < cliqueThreshold k p := by
  rw [cliqueThreshold]
  have hpk2 : k ^ 2 ≤ p * k ^ 2 := Nat.le_mul_of_pos_left _ hp
  have hk2 : 2 * k < k ^ 2 + 2 := by nlinarith
  omega

end Thresholds

/-! ### Maximal cliques and claws -/

section MaximalCliquesAndClaws

variable {V : Type*}

/-- A finite vertex subset `K : Finset V` is a *maximal clique* in `G` if it is a clique and no
strictly larger finite clique contains `K`. -/
def IsMaximalClique (G : SimpleGraph V) (K : Finset V) : Prop :=
  G.IsClique (K : Set V) ∧ ∀ K' : Finset V, G.IsClique (K' : Set V) → K ⊆ K' → K' = K

/-- Definitional unfolding of `IsMaximalClique G K`. -/
lemma isMaximalClique_def (G : SimpleGraph V) (K : Finset V) :
    IsMaximalClique G K ↔
      G.IsClique (K : Set V) ∧ ∀ K' : Finset V, G.IsClique (K' : Set V) → K ⊆ K' → K' = K :=
  Iff.rfl

/-- Every clique `K` in a finite graph `G` is contained in a maximal clique `K'`. -/
theorem exists_superset_isMaximalClique [Finite V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) :
    ∃ K' : Finset V, K ⊆ K' ∧ IsMaximalClique G K' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset V) :=
    Finset.univ.filter (fun M : Finset V ↦ K ⊆ M ∧ G.IsClique (M : Set V))
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ K, Finset.Subset.rfl, hK⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S Finset.card ⟨K, hKS⟩
  rcases Finset.mem_filter.mp hMS with ⟨_, hKM, hMclique⟩
  refine ⟨M, hKM, hMclique, fun M' hM'clique hMM' ↦ ?_⟩
  have hM'S : M' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ M', hKM.trans hMM', hM'clique⟩
  exact (Finset.eq_of_subset_of_card_le hMM' (hMmax M' hM'S)).symm

/-- Every vertex `v ∉ K` outside a maximal clique `K` fails to be adjacent to at least one
vertex `u ∈ K`. -/
theorem IsMaximalClique.exists_not_adj_of_notMem {G : SimpleGraph V} {K : Finset V}
    (hK : IsMaximalClique G K) {v : V} (hv : v ∉ K) : ∃ u ∈ K, ¬ G.Adj v u := by
  classical
  by_contra h
  push Not at h
  have hins : G.IsClique ((insert v K : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hv]
    exact ⟨hK.1, h⟩
  have heq := hK.2 (insert v K) hins (Finset.subset_insert v K)
  exact hv (heq ▸ Finset.mem_insert_self v K)

/-- The `r`-claw graph $K_{1, r}$, modeled as `completeBipartiteGraph Unit (Fin r)`. -/
def clawGraph (r : ℕ) : SimpleGraph (Unit ⊕ Fin r) :=
  completeBipartiteGraph Unit (Fin r)

/-- A graph `G` has no induced `r`-claw iff there is no center `x` and embedding `y : Fin r ↪ V`
with `x` adjacent to every `y i` and the leaves `y i` pairwise non-adjacent. -/
theorem isInducedSubgraphFree_clawGraph_iff (G : SimpleGraph V) (r : ℕ) :
    G.IsInducedSubgraphFree (clawGraph r) ↔
      ¬ ∃ (x : V) (y : Fin r ↪ V),
        (∀ i, G.Adj x (y i)) ∧ (∀ i j, i ≠ j → ¬ G.Adj (y i) (y j)) := by
  rw [SimpleGraph.isInducedSubgraphFree_def, SimpleGraph.IsIndContained]
  refine not_congr ⟨fun ⟨f⟩ ↦ ?_, fun ⟨x, y, hadj, hnonadj⟩ ↦ ?_⟩
  · refine ⟨f (Sum.inl ()), ⟨fun i ↦ f (Sum.inr i), fun i j hij ↦
      Sum.inr.inj (f.injective hij)⟩, fun i ↦ ?_, fun i j _ ↦ ?_⟩
    · exact f.map_rel_iff.mpr (by simp [clawGraph])
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by simp [clawGraph])
  · refine ⟨⟨⟨Sum.elim (fun _ ↦ x) y, ?_⟩, ?_⟩⟩
    · intro a b hab
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · rfl
      · exact False.elim (G.ne_of_adj (hadj j) (by simpa using hab))
      · exact False.elim (G.ne_of_adj (hadj i) (by simpa using hab.symm))
      · exact congrArg Sum.inr (y.injective (by simpa using hab))
    · intro a b
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
      · simp [clawGraph]
      · change G.Adj x (y j) ↔ (clawGraph r).Adj (Sum.inl ()) (Sum.inr j)
        rw [iff_true_intro (hadj j)]
        simp [clawGraph]
      · change G.Adj (y i) x ↔ (clawGraph r).Adj (Sum.inr i) (Sum.inl ())
        rw [G.adj_comm, iff_true_intro (hadj i)]
        simp [clawGraph]
      · change G.Adj (y i) (y j) ↔ (clawGraph r).Adj (Sum.inr i) (Sum.inr j)
        have hnot : ¬ (clawGraph r).Adj (Sum.inr i) (Sum.inr j) := by simp [clawGraph]
        rw [iff_false_intro hnot, iff_false]
        by_cases hij : i = j
        · subst hij; exact G.irrefl
        · exact hnonadj i j hij

end MaximalCliquesAndClaws

/-! ### Forbidden families `F_1, F_2, F_3` and `forbiddenFamily` -/

section ForbiddenFamilies

/-- The family $\mathcal{F}_1(p, k)$: finite graphs of order $p k^2 + 3$ having two distinct
non-adjacent vertices $u, v$ that are both adjacent to every other vertex. -/
def IsF1Graph (p k : ℕ) {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  Fintype.card U = p * k ^ 2 + 3 ∧
    ∃ u v : U, u ≠ v ∧ ¬ H.Adj u v ∧ ∀ w : U, w ≠ u → w ≠ v → H.Adj u w ∧ H.Adj v w

/-- The family $\mathcal{F}_2(p, k)$: finite graphs of order $p k^2 + (p - 2)k + 3$ having a
maximal clique `K` of size `cliqueThreshold k p` and a vertex `v ∉ K` adjacent to at least
`p * k + 1` vertices of `K`. -/
def IsF2Graph (p k : ℕ) {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  Fintype.card U = cliqueThreshold k p + 1 ∧
    ∃ (K : Finset U) (v : U),
      IsMaximalClique H K ∧ K.card = cliqueThreshold k p ∧ v ∉ K ∧
        p * k + 1 ≤ (@Finset.filter U (fun u ↦ H.Adj v u) (Classical.decPred _) K).card

/-- Characterization of `IsF2Graph` using an explicit `[DecidableRel H.Adj]` instance. -/
lemma isF2Graph_iff {p k : ℕ} {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj] :
    IsF2Graph p k H ↔
      Fintype.card U = cliqueThreshold k p + 1 ∧
        ∃ (K : Finset U) (v : U),
          IsMaximalClique H K ∧ K.card = cliqueThreshold k p ∧ v ∉ K ∧
            p * k + 1 ≤ (K.filter (fun u ↦ H.Adj v u)).card := by
  simp only [IsF2Graph]
  have hdec : ∀ v : U,
      @Finset.filter U (fun u ↦ H.Adj v u) (Classical.decPred _) =
        Finset.filter (fun u ↦ H.Adj v u) := fun v ↦ by
    funext K
    ext u
    simp
  simp_rw [hdec]

/-- The family $\mathcal{F}_3(p, k)$: finite graphs of order strictly less than
`2 * cliqueThreshold k p` containing two distinct maximal cliques `K₁ ≠ K₂` of size
`cliqueThreshold k p` with `p + 1 ≤ (K₁ ∩ K₂).card`. -/
def IsF3Graph (p k : ℕ) {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  Fintype.card U < 2 * cliqueThreshold k p ∧
    ∃ K₁ K₂ : Finset U,
      IsMaximalClique H K₁ ∧ IsMaximalClique H K₂ ∧ K₁ ≠ K₂ ∧
        K₁.card = cliqueThreshold k p ∧ K₂.card = cliqueThreshold k p ∧
        p + 1 ≤ (@Finset.filter U (· ∈ K₂) (Classical.decPred _) K₁).card

/-- Characterization of `IsF3Graph` using an explicit `[DecidableEq U]` instance. -/
lemma isF3Graph_iff {p k : ℕ} {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U} :
    IsF3Graph p k H ↔
      Fintype.card U < 2 * cliqueThreshold k p ∧
        ∃ K₁ K₂ : Finset U,
          IsMaximalClique H K₁ ∧ IsMaximalClique H K₂ ∧ K₁ ≠ K₂ ∧
            K₁.card = cliqueThreshold k p ∧ K₂.card = cliqueThreshold k p ∧
            p + 1 ≤ (K₁ ∩ K₂).card := by
  simp only [IsF3Graph]
  have hinter : ∀ K₁ K₂ : Finset U,
      @Finset.filter U (· ∈ K₂) (Classical.decPred _) K₁ = K₁ ∩ K₂ := fun K₁ K₂ ↦ by
    ext u
    rw [@Finset.mem_filter U (· ∈ K₂) (Classical.decPred _) K₁ u, Finset.mem_inter]
  simp_rw [hinter]

/-- Graph isomorphisms preserve maximal cliques via `Finset.map`. -/
lemma Iso.isMaximalClique_map {U₁ U₂ : Type*} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) {K : Finset U₁} :
    IsMaximalClique H₂ (K.map e.toEquiv.toEmbedding) ↔ IsMaximalClique H₁ K := by
  classical
  have hclique_iff : ∀ S : Finset U₁,
      H₂.IsClique ((S.map e.toEquiv.toEmbedding : Finset U₂) : Set U₂) ↔
        H₁.IsClique (S : Set U₁) := by
    intro S
    rw [Finset.coe_map, SimpleGraph.isClique_iff, SimpleGraph.isClique_iff]
    constructor
    · intro h u hu v hv huv
      exact e.map_rel_iff.mp (h (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
        (e.injective.ne huv))
    · intro h _ hu _ hv huv
      rcases hu with ⟨u, hu, rfl⟩
      rcases hv with ⟨v, hv, rfl⟩
      exact e.map_rel_iff.mpr (h hu hv fun hEq ↦ huv (congrArg e hEq))
  constructor
  · rintro ⟨hcl, hmax⟩
    refine ⟨(hclique_iff K).mp hcl, fun K' hK' hKK' ↦ ?_⟩
    have heq := hmax (K'.map e.toEquiv.toEmbedding) ((hclique_iff K').mpr hK')
      (Finset.map_subset_map.mpr hKK')
    exact Finset.map_injective e.toEquiv.toEmbedding heq
  · rintro ⟨hcl, hmax⟩
    refine ⟨(hclique_iff K).mpr hcl, fun K' hK' hKK' ↦ ?_⟩
    let K'' : Finset U₁ := K'.map e.toEquiv.symm.toEmbedding
    have hmap : K''.map e.toEquiv.toEmbedding = K' := by
      ext u
      simp [K'']
    have hK''clique : H₁.IsClique (K'' : Set U₁) := by
      rw [← hclique_iff K'', hmap]
      exact hK'
    have hKK'' : K ⊆ K'' := by
      intro x hx
      have hx' : e x ∈ K' := hKK' (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      simp only [K'', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨e x, hx', e.symm_apply_apply x⟩
    have heq := hmax K'' hK''clique hKK''
    rw [← hmap, heq]

private lemma isF1Graph_of_iso {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂)
    (h : IsF1Graph p k H₁) : IsF1Graph p k H₂ := by
  rcases h with ⟨hcard, u, v, huv, hadj, hall⟩
  refine ⟨(Fintype.card_congr e.toEquiv).symm.trans hcard, e u, e v, e.injective.ne huv,
    fun h ↦ hadj (e.map_rel_iff.mp h), fun w hwu hwv ↦ ?_⟩
  have h1 := hall (e.symm w) (fun h ↦ hwu (by rw [← h, e.apply_symm_apply]))
    (fun h ↦ hwv (by rw [← h, e.apply_symm_apply]))
  exact ⟨by simpa using e.map_rel_iff.mpr h1.1, by simpa using e.map_rel_iff.mpr h1.2⟩

/-- `IsF1Graph p k` is invariant under graph isomorphism. -/
lemma Iso.isF1Graph_iff {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    IsF1Graph p k H₁ ↔ IsF1Graph p k H₂ :=
  ⟨isF1Graph_of_iso e, isF1Graph_of_iso e.symm⟩

private lemma isF2Graph_of_iso {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂)
    (h : IsF2Graph p k H₁) : IsF2Graph p k H₂ := by
  classical
  rw [isF2Graph_iff] at h ⊢
  rcases h with ⟨hcard, K, v, hKmax, hKcard, hvK, hdeg⟩
  refine ⟨(Fintype.card_congr e.toEquiv).symm.trans hcard, K.map e.toEquiv.toEmbedding, e v,
    (Iso.isMaximalClique_map e).mpr hKmax, by simpa using hKcard, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hxev⟩
    exact hvK (e.injective hxev ▸ hx)
  · have hfilt : (K.map e.toEquiv.toEmbedding).filter (fun u ↦ H₂.Adj (e v) u) =
        (K.filter (fun u ↦ H₁.Adj v u)).map e.toEquiv.toEmbedding := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hadj⟩
        exact ⟨x, ⟨hx, e.map_rel_iff.mp hadj⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hadj⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, e.map_rel_iff.mpr hadj⟩
    rw [hfilt, Finset.card_map]
    exact hdeg

/-- `IsF2Graph p k` is invariant under graph isomorphism. -/
lemma Iso.isF2Graph_iff {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    IsF2Graph p k H₁ ↔ IsF2Graph p k H₂ :=
  ⟨isF2Graph_of_iso e, isF2Graph_of_iso e.symm⟩

private lemma isF3Graph_of_iso {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂)
    (h : IsF3Graph p k H₁) : IsF3Graph p k H₂ := by
  classical
  rw [isF3Graph_iff] at h ⊢
  rcases h with ⟨hcard, K₁, K₂, hK₁, hK₂, hne, hc₁, hc₂, hinter⟩
  refine ⟨(Fintype.card_congr e.toEquiv).symm.trans_lt hcard,
    K₁.map e.toEquiv.toEmbedding, K₂.map e.toEquiv.toEmbedding,
    (Iso.isMaximalClique_map e).mpr hK₁, (Iso.isMaximalClique_map e).mpr hK₂,
    fun heq ↦ hne (Finset.map_injective e.toEquiv.toEmbedding heq),
    by simpa using hc₁, by simpa using hc₂, ?_⟩
  rw [← Finset.map_inter, Finset.card_map]
  exact hinter

/-- `IsF3Graph p k` is invariant under graph isomorphism. -/
lemma Iso.isF3Graph_iff {p k : ℕ} {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    IsF3Graph p k H₁ ↔ IsF3Graph p k H₂ :=
  ⟨isF3Graph_of_iso e, isF3Graph_of_iso e.symm⟩

/-- Upper bound on the vertex order of every graph in $\mathcal{F}(p, k)$. -/
def forbiddenMaxOrder (p k : ℕ) : ℕ :=
  max (p * k ^ 2 + 3) (max (2 * cliqueThreshold k p) (k + 2))

private lemma cliqueThreshold_add_one_le_forbiddenMaxOrder (p k : ℕ) :
    cliqueThreshold k p + 1 ≤ forbiddenMaxOrder p k := by
  rw [forbiddenMaxOrder]
  by_cases h0 : cliqueThreshold k p = 0
  · rw [h0]
    exact le_trans (by omega) (le_max_left _ _)
  · exact le_trans (by omega : cliqueThreshold k p + 1 ≤ 2 * cliqueThreshold k p)
      (le_trans (le_max_left _ _) (le_max_right _ _))

/-- The finite forbidden family $\mathcal{F}(p, k)$ of graphs on `Fin n`
(`n ≤ forbiddenMaxOrder p k`) belonging to
$\mathcal{F}_1(p, k) \cup \mathcal{F}_2(p, k) \cup \mathcal{F}_3(p, k) \cup
\{(k+1)\text{-claw}\}$. -/
noncomputable def forbiddenFamily (p k : ℕ) :
    Finset (Σ n : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin n)) :=
  Finset.univ.sigma fun n ↦
    @Finset.filter (SimpleGraph (Fin n))
      (fun H ↦ IsF1Graph p k H ∨ IsF2Graph p k H ∨ IsF3Graph p k H ∨
        Nonempty (H ≃g clawGraph (k + 1)))
      (Classical.decPred _) Finset.univ

/-- Membership characterization for `forbiddenFamily p k`. -/
@[simp, grind =] lemma mem_forbiddenFamily_iff {p k : ℕ}
    {F : Σ n : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin n)} :
    F ∈ forbiddenFamily p k ↔
      IsF1Graph p k F.2 ∨ IsF2Graph p k F.2 ∨ IsF3Graph p k F.2 ∨
        Nonempty (F.2 ≃g clawGraph (k + 1)) := by
  rw [forbiddenFamily, Finset.mem_sigma, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- `G` has no forbidden induced subgraph from `forbiddenFamily p k` if
`G.IsInducedSubgraphFree F.2` for every `F ∈ forbiddenFamily p k`. -/
def HasNoForbiddenInduced (p k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ F ∈ forbiddenFamily p k, G.IsInducedSubgraphFree F.2

/-- Definitional unfolding of `HasNoForbiddenInduced p k G`. -/
lemma hasNoForbiddenInduced_def (p k : ℕ) {V : Type*} (G : SimpleGraph V) :
    HasNoForbiddenInduced p k G ↔
      ∀ F ∈ forbiddenFamily p k, G.IsInducedSubgraphFree F.2 := Iff.rfl

/-- If `HasNoForbiddenInduced p k G`, then `G` is induced-`H`-free for every finite graph `H` in
$\mathcal{F}_1(p, k)$ in any universe. -/
lemma HasNoForbiddenInduced.isInducedSubgraphFree_of_isF1Graph {p k : ℕ} {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (hG : HasNoForbiddenInduced p k G)
    (hH : IsF1Graph p k H) : G.IsInducedSubgraphFree H := by
  have hle : Fintype.card U ≤ forbiddenMaxOrder p k := by
    rw [hH.1, forbiddenMaxOrder]
    exact le_max_left _ _
  let n : Fin (forbiddenMaxOrder p k + 1) := ⟨Fintype.card U, Nat.lt_succ_of_le hle⟩
  let e : H ≃g H.overFin (rfl : Fintype.card U = (n : ℕ)) := H.overFinIso rfl
  have hmem : (⟨n, H.overFin (rfl : Fintype.card U = (n : ℕ))⟩ :
      Σ m : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin m)) ∈ forbiddenFamily p k :=
    mem_forbiddenFamily_iff.mpr (Or.inl ((Iso.isF1Graph_iff e).mp hH))
  exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mpr (hG _ hmem)

/-- If `HasNoForbiddenInduced p k G`, then `G` is induced-`H`-free for every finite graph `H` in
$\mathcal{F}_2(p, k)$ in any universe. -/
lemma HasNoForbiddenInduced.isInducedSubgraphFree_of_isF2Graph {p k : ℕ} {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (hG : HasNoForbiddenInduced p k G)
    (hH : IsF2Graph p k H) : G.IsInducedSubgraphFree H := by
  have hle : Fintype.card U ≤ forbiddenMaxOrder p k :=
    hH.1 ▸ cliqueThreshold_add_one_le_forbiddenMaxOrder p k
  let n : Fin (forbiddenMaxOrder p k + 1) := ⟨Fintype.card U, Nat.lt_succ_of_le hle⟩
  let e : H ≃g H.overFin (rfl : Fintype.card U = (n : ℕ)) := H.overFinIso rfl
  have hmem : (⟨n, H.overFin (rfl : Fintype.card U = (n : ℕ))⟩ :
      Σ m : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin m)) ∈ forbiddenFamily p k :=
    mem_forbiddenFamily_iff.mpr (Or.inr (Or.inl ((Iso.isF2Graph_iff e).mp hH)))
  exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mpr (hG _ hmem)

/-- If `HasNoForbiddenInduced p k G`, then `G` is induced-`H`-free for every finite graph `H` in
$\mathcal{F}_3(p, k)$ in any universe. -/
lemma HasNoForbiddenInduced.isInducedSubgraphFree_of_isF3Graph {p k : ℕ} {V U : Type*} [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph U} (hG : HasNoForbiddenInduced p k G)
    (hH : IsF3Graph p k H) : G.IsInducedSubgraphFree H := by
  have hle : Fintype.card U ≤ forbiddenMaxOrder p k := by
    refine le_trans hH.1.le ?_
    rw [forbiddenMaxOrder]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  let n : Fin (forbiddenMaxOrder p k + 1) := ⟨Fintype.card U, Nat.lt_succ_of_le hle⟩
  let e : H ≃g H.overFin (rfl : Fintype.card U = (n : ℕ)) := H.overFinIso rfl
  have hmem : (⟨n, H.overFin (rfl : Fintype.card U = (n : ℕ))⟩ :
      Σ m : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin m)) ∈ forbiddenFamily p k :=
    mem_forbiddenFamily_iff.mpr (Or.inr (Or.inr (Or.inl ((Iso.isF3Graph_iff e).mp hH))))
  exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mpr (hG _ hmem)

/-- If `HasNoForbiddenInduced p k G`, then `G` is induced-`(k + 1)`-claw-free. -/
lemma HasNoForbiddenInduced.isInducedSubgraphFree_claw {p k : ℕ} {V : Type*}
    {G : SimpleGraph V} (hG : HasNoForbiddenInduced p k G) :
    G.IsInducedSubgraphFree (clawGraph (k + 1)) := by
  have hcard : Fintype.card (Unit ⊕ Fin (k + 1)) = k + 2 := by
    simp [Fintype.card_sum]
    omega
  have hle : k + 2 ≤ forbiddenMaxOrder p k := by
    rw [forbiddenMaxOrder]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  let n : Fin (forbiddenMaxOrder p k + 1) := ⟨k + 2, Nat.lt_succ_of_le hle⟩
  let e : clawGraph (k + 1) ≃g (clawGraph (k + 1)).overFin hcard :=
    (clawGraph (k + 1)).overFinIso hcard
  have hmem : (⟨n, (clawGraph (k + 1)).overFin hcard⟩ :
      Σ m : Fin (forbiddenMaxOrder p k + 1), SimpleGraph (Fin m)) ∈ forbiddenFamily p k :=
    mem_forbiddenFamily_iff.mpr (Or.inr (Or.inr (Or.inr ⟨e.symm⟩)))
  exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mpr (hG _ hmem)

/-- Universe-polymorphic characterization of `HasNoForbiddenInduced p k G` over any fixed universe
`w₁`. -/
theorem hasNoForbiddenInduced_iff_univ.{u₁, w₁} (p k : ℕ) {V : Type u₁} (G : SimpleGraph V) :
    HasNoForbiddenInduced p k G ↔
      (∀ {U : Type w₁} [Fintype U] (H : SimpleGraph U),
        IsF1Graph p k H → G.IsInducedSubgraphFree H) ∧
      (∀ {U : Type w₁} [Fintype U] (H : SimpleGraph U),
        IsF2Graph p k H → G.IsInducedSubgraphFree H) ∧
      (∀ {U : Type w₁} [Fintype U] (H : SimpleGraph U),
        IsF3Graph p k H → G.IsInducedSubgraphFree H) ∧
      G.IsInducedSubgraphFree (clawGraph (k + 1)) := by
  constructor
  · intro hG
    exact ⟨fun _ h1 ↦ hG.isInducedSubgraphFree_of_isF1Graph h1,
      fun _ h2 ↦ hG.isInducedSubgraphFree_of_isF2Graph h2,
      fun _ h3 ↦ hG.isInducedSubgraphFree_of_isF3Graph h3,
      hG.isInducedSubgraphFree_claw⟩
  · rintro ⟨h1, h2, h3, hclaw⟩ F hF
    rw [mem_forbiddenFamily_iff] at hF
    let H' : SimpleGraph (ULift.{w₁} (Fin F.1)) := F.2.comap Equiv.ulift
    let e : H' ≃g F.2 := SimpleGraph.Iso.comap Equiv.ulift F.2
    rcases hF with hF1 | hF2 | hF3 | hne
    · exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mp
        (h1 H' ((Iso.isF1Graph_iff e).mpr hF1))
    · exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mp
        (h2 H' ((Iso.isF2Graph_iff e).mpr hF2))
    · exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G e).mp
        (h3 H' ((Iso.isF3Graph_iff e).mpr hF3))
    · obtain ⟨hiso⟩ := hne
      exact (SimpleGraph.Iso.isInducedSubgraphFree_iff_right G hiso.symm).mp hclaw

/-- Characterization of `HasNoForbiddenInduced p k G` in terms of freeness from
$\mathcal{F}_1(p, k), \mathcal{F}_2(p, k), \mathcal{F}_3(p, k)$ and the $(k + 1)$-claw. -/
theorem hasNoForbiddenInduced_iff (p k : ℕ) {V : Type*} (G : SimpleGraph V) :
    HasNoForbiddenInduced p k G ↔
      (∀ {U : Type} [Fintype U] (H : SimpleGraph U),
        IsF1Graph p k H → G.IsInducedSubgraphFree H) ∧
      (∀ {U : Type} [Fintype U] (H : SimpleGraph U),
        IsF2Graph p k H → G.IsInducedSubgraphFree H) ∧
      (∀ {U : Type} [Fintype U] (H : SimpleGraph U),
        IsF3Graph p k H → G.IsInducedSubgraphFree H) ∧
      G.IsInducedSubgraphFree (clawGraph (k + 1)) :=
  hasNoForbiddenInduced_iff_univ.{_, 0} p k G

end ForbiddenFamilies

end

end Papers.arxiv_2104_14863
