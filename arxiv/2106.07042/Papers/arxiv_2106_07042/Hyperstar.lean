module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2106_07042.Energy

/-!
# Spectrum, Adjacency Energy, and Extremal Bounds for Hyperstars

This module formalizes Section 3 (*The energy of a hyperstar*) of Cardoso, Del-Vecchio, Portugal,
and Trevisan, *Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`), developing `k`-power
hypergraphs `G^k`, `k`-uniform hyperstars `(S_n)^k`, twin-vertex eigenvector equality, the exact
characteristic polynomial and eigenvalue multiset of `(S_n)^k`, its closed-form adjacency energy,
sharp extremal energy bounds among hyperstars on `t` vertices, and the benchmark `(S_4)^3` under
standard Lean axioms.

## Main declarations

- **Power hypergraphs & stars (`SimpleGraph`)**: `SimpleGraph.powerHypergraph`,
  `SimpleGraph.isUniform_powerHypergraph`, `SimpleGraph.powerHypergraph_order`,
  `SimpleGraph.powerHypergraph_size`, `SimpleGraph.finStarGraph`,
  `SimpleGraph.finStarGraphEdgeEquiv`, `SimpleGraph.card_finStarGraph_edgeSet`.
- **Hyperstars & twin-vertex eigenvectors (`Hypergraph`)**: `Hypergraph.hyperstar`,
  `Hypergraph.isUniform_hyperstar`, `Hypergraph.hyperstar_order`, `Hypergraph.hyperstar_size`,
  `Hypergraph.IsHyperstar`, `Hypergraph.isHyperstar_hyperstar`, `Hypergraph.Iso.isHyperstar_iff`,
  `Hypergraph.add_degree_mul_eq_sum_vecSum`, `Hypergraph.eq_of_incEdges_eq_of_mulVec_adjMatrix`.
- **Spectrum, energy & extremal bounds (`Hypergraph`)**: `Hypergraph.hyperstarRootPos`,
  `Hypergraph.hyperstarRootNeg`, `Hypergraph.hyperstar_quadratic_eq_mul`,
  `Hypergraph.hyperstar_charpoly`, `Hypergraph.hyperstar_roots_charpoly`,
  `Hypergraph.hyperstar_energy`, `Hypergraph.hyperstar_two_right_energy`,
  `Hypergraph.hyperstar_two_left_energy`,
  `Hypergraph.IsHyperstar.hyperstar_two_right_energy_le`,
  `Hypergraph.IsHyperstar.energy_le_hyperstar_two_left_energy`,
  `Hypergraph.IsHyperstar.extremal_energy`.
- **Benchmark `(S_4)^3` (`Hypergraph`)**: `Hypergraph.isHyperstar_hyperstar_four_three`,
  `Hypergraph.hyperstar_four_three_order`, `Hypergraph.hyperstar_four_three_energy`,
  `Hypergraph.hyperstar_four_three_strict_bounds`.

## Source correspondence

Corresponds to `Energia_hipergrafos.tex`, Section 3 (139–284):
- Power hypergraphs and hyperstars (lines 144–155): `SimpleGraph.powerHypergraph`,
  `SimpleGraph.finStarGraph`, `Hypergraph.hyperstar`, `Hypergraph.IsHyperstar`.
- Benchmark `(S_4)^3`, Example 3.2 (Fig. 1, lines 157–193):
  `Hypergraph.isHyperstar_hyperstar_four_three`, `Hypergraph.hyperstar_four_three_order`,
  `Hypergraph.hyperstar_four_three_energy`, `Hypergraph.hyperstar_four_three_strict_bounds`.
- Lemma 1 (lines 196–205): `Hypergraph.add_degree_mul_eq_sum_vecSum`,
  `Hypergraph.eq_of_incEdges_eq_of_mulVec_adjMatrix` (generalized to arbitrary finite hypergraphs).
- Spectrum & energy of `(S_n)^k` (lines 207–263): `Hypergraph.hyperstarRootPos`,
  `Hypergraph.hyperstarRootNeg`, `Hypergraph.hyperstar_charpoly`,
  `Hypergraph.hyperstar_roots_charpoly`, `Hypergraph.hyperstar_energy`.
- Extremal hyperstar energy on `t` vertices (lines 266–283):
  `Hypergraph.IsHyperstar.extremal_energy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

/-! ### 1. Power Hypergraphs `G^k` and Canonical Finite Star Graphs `finStarGraph n` -/

namespace SimpleGraph

open _root_.SimpleGraph

section PowerHypergraph

variable {V : Type*}

/-- The *`k`-power hypergraph* `G^k` of a simple graph `G : SimpleGraph V`, obtained by adjoining
`k - 2` private degree-one vertices `(e, i) : G.edgeSet × Fin (k - 2)` to each edge `e ∈ E(G)`. -/
@[expose] def powerHypergraph (G : SimpleGraph V) (k : ℕ) :
    Hypergraph (V ⊕ (G.edgeSet × Fin (k - 2))) where
  vertexSet := Set.univ
  edgeSet := {f | ∃ e : G.edgeSet,
    f = (Sum.inl '' {v : V | v ∈ e.1}) ∪ (Sum.inr '' ({e} ×ˢ Set.univ))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma powerHypergraph_def (G : SimpleGraph V) (k : ℕ) :
    powerHypergraph G k =
      ⟨Set.univ, {f | ∃ e : G.edgeSet,
        f = (Sum.inl '' {v : V | v ∈ e.1}) ∪ (Sum.inr '' ({e} ×ˢ Set.univ))},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem powerHypergraph_vertexSet (G : SimpleGraph V) (k : ℕ) :
    V(powerHypergraph G k) = Set.univ := rfl

@[simp, grind =] theorem mem_powerHypergraph_edgeSet_iff {G : SimpleGraph V} {k : ℕ}
    {f : Set (V ⊕ (G.edgeSet × Fin (k - 2)))} :
    f ∈ E(powerHypergraph G k) ↔
      ∃ e : G.edgeSet,
        f = (Sum.inl '' {v : V | v ∈ e.1}) ∪ (Sum.inr '' ({e} ×ˢ Set.univ)) := Iff.rfl

private def powerEdge (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    Set (V ⊕ (G.edgeSet × Fin (k - 2))) :=
  (Sum.inl '' {v : V | v ∈ e.1}) ∪ (Sum.inr '' ({e} ×ˢ Set.univ))

private lemma powerEdge_injective (G : SimpleGraph V) (k : ℕ) :
    Function.Injective (powerEdge G k) := by
  intro e₁ e₂ h
  have hpre := congrArg (Set.preimage Sum.inl) h
  have hinl : ∀ e : G.edgeSet, Sum.inl ⁻¹' powerEdge G k e = {v : V | v ∈ e.1} := fun e ↦ by
    ext v; simp [powerEdge]
  rw [hinl, hinl] at hpre
  exact Subtype.ext (Sym2.ext fun v ↦ by simpa using Set.ext_iff.mp hpre v)

/-- For `2 ≤ k`, the `k`-power hypergraph `powerHypergraph G k` of any simple graph `G` is
`k`-uniform. -/
theorem isUniform_powerHypergraph (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (powerHypergraph G k).IsUniform k := by
  rw [Hypergraph.isUniform_def]
  rintro f ⟨⟨z, hz⟩, rfl⟩
  induction z using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (G.mem_edgeSet.mp hz).ne
    let e : G.edgeSet := ⟨s(u, v), hz⟩
    have hs₁ : (Sum.inl '' {w : V | w ∈ s(u, v)} : Set (V ⊕ (G.edgeSet × Fin (k - 2)))) =
        {Sum.inl u, Sum.inl v} := by ext x; simp [Sym2.mem_iff, eq_comm]
    have hs₂ : (Sum.inr '' (({e} : Set G.edgeSet) ×ˢ (Set.univ : Set (Fin (k - 2)))) :
        Set (V ⊕ (G.edgeSet × Fin (k - 2)))) =
        Set.range (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) : V ⊕ (G.edgeSet × Fin (k - 2)))) := by
      ext x; simp
    rw [hs₁, hs₂]
    have hfin₁ := Set.toFinite ({Sum.inl u, Sum.inl v} : Set (V ⊕ (G.edgeSet × Fin (k - 2))))
    have hfin₂ := Set.finite_range (fun i : Fin (k - 2) ↦
      (Sum.inr (e, i) : V ⊕ (G.edgeSet × Fin (k - 2))))
    have hdisj : Disjoint ({Sum.inl u, Sum.inl v} : Set (V ⊕ (G.edgeSet × Fin (k - 2))))
        (Set.range fun i : Fin (k - 2) ↦ Sum.inr (e, i)) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by rcases h₁ with rfl | rfl <;> rcases h₂ with ⟨_, ⟨⟩⟩
    have hinj₂ : Function.Injective
        (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) : V ⊕ (G.edgeSet × Fin (k - 2)))) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
    refine ⟨hfin₁.union hfin₂, ?_⟩
    rw [Set.ncard_union_eq hdisj hfin₁ hfin₂, Set.ncard_pair (Sum.inl_injective.ne huv),
      Set.ncard_range_of_injective hinj₂, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- The order of `powerHypergraph G k` on a finite vertex and edge set is
`|V| + |E(G)| * (k - 2)`. -/
theorem powerHypergraph_order (G : SimpleGraph V) (k : ℕ) [Fintype V] [Fintype G.edgeSet] :
    (powerHypergraph G k).order = Fintype.card V + Fintype.card G.edgeSet * (k - 2) := by
  rw [Hypergraph.order_def, powerHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Unconditional size identity: `(powerHypergraph G k).size = G.edgeSet.ncard`. -/
theorem powerHypergraph_size_eq_ncard (G : SimpleGraph V) (k : ℕ) :
    (powerHypergraph G k).size = G.edgeSet.ncard := by
  have hrange : E(powerHypergraph G k) = Set.range (powerEdge G k) :=
    Set.ext fun _ ↦ ⟨fun ⟨e, hf⟩ ↦ ⟨e, hf.symm⟩, fun ⟨e, hf⟩ ↦ ⟨e, hf.symm⟩⟩
  rw [Hypergraph.size_def, hrange]
  rcases G.edgeSet.finite_or_infinite with hfin | hinf
  · have : Finite G.edgeSet := hfin.to_subtype
    rw [Set.ncard_range_of_injective (powerEdge_injective G k), Nat.card_coe_set_eq]
  · have : Infinite G.edgeSet := hinf.to_subtype
    rw [(Set.infinite_range_of_injective (powerEdge_injective G k)).ncard, hinf.ncard]

/-- The size (number of hyperedges) of `powerHypergraph G k` equals `Fintype.card G.edgeSet`. -/
theorem powerHypergraph_size (G : SimpleGraph V) (k : ℕ) [Fintype G.edgeSet] :
    (powerHypergraph G k).size = Fintype.card G.edgeSet := by
  rw [powerHypergraph_size_eq_ncard G k, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

end PowerHypergraph

section FinStarGraph

/-- Canonical star graph `S_n` on `Fin n` centered at `0` when `0 < n` (and `⊥` when `n = 0`). -/
@[expose] def finStarGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h : 0 < n then SimpleGraph.starGraph ⟨0, h⟩ else ⊥

lemma finStarGraph_def (n : ℕ) :
    finStarGraph n = if h : 0 < n then SimpleGraph.starGraph ⟨0, h⟩ else ⊥ := rfl

@[simp] theorem finStarGraph_zero : finStarGraph 0 = ⊥ := rfl

/-- For `0 < n`, `finStarGraph n` is the star graph centered at `0`. -/
theorem finStarGraph_of_pos {n : ℕ} (h : 0 < n) :
    finStarGraph n = SimpleGraph.starGraph ⟨0, h⟩ := dite_eq_left h

/-- Decidable adjacency on `finStarGraph n`. -/
instance instDecidableRelFinStarGraphAdj (n : ℕ) : DecidableRel (finStarGraph n).Adj :=
  fun u v ↦ by rw [finStarGraph_def]; split_ifs <;> exact inferInstance

@[simp, grind =] theorem finStarGraph_adj {n : ℕ} {u v : Fin n} :
    (finStarGraph n).Adj u v ↔ u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0) := by
  rw [finStarGraph_of_pos (Nat.zero_lt_of_lt u.isLt), starGraph_adj, Fin.ext_iff, Fin.ext_iff]

/-- Canonical bijection between `Fin (n - 1)` and the edges of `finStarGraph n`, sending `b` to
`s(0, b + 1)`. -/
@[expose] def finStarGraphEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (finStarGraph n).edgeSet where
  toFun b := ⟨s(⟨0, by have := b.isLt; omega⟩, ⟨b.1 + 1, by have := b.isLt; omega⟩), by
    rw [mem_edgeSet, finStarGraph_adj]
    exact ⟨fun h ↦ by simp [Fin.ext_iff] at h, Or.inl rfl⟩⟩
  invFun e := ⟨Sym2.lift ⟨fun u v : Fin n ↦ u.1 + v.1 - 1, fun u v ↦ by dsimp; omega⟩ e.1, by
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, finStarGraph_adj] at hz
      have huv : u.1 ≠ v.1 := fun h ↦ hz.1 (Fin.ext h)
      have := u.isLt; have := v.isLt; dsimp only [Sym2.lift_mk]
      rcases hz.2 with h0 | h0 <;> omega⟩
  left_inv b := by ext; dsimp only [Sym2.lift_mk]; omega
  right_inv e := by
    rcases e with ⟨z, hz⟩; apply Subtype.ext; induction z using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, finStarGraph_adj] at hz
      have huv : u.1 ≠ v.1 := fun h ↦ hz.1 (Fin.ext h)
      have := u.isLt; have := v.isLt; dsimp only [Sym2.lift_mk]
      rcases hz.2 with h0 | h0
      · exact congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext h0.symm) (Fin.ext (by dsimp; omega))
      · exact (congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext h0.symm)
          (Fin.ext (by dsimp; omega))).trans Sym2.eq_swap

@[simp] theorem finStarGraphEdgeEquiv_apply_coe {n : ℕ} (b : Fin (n - 1)) :
    ((finStarGraphEdgeEquiv n b : (finStarGraph n).edgeSet) : Sym2 (Fin n)) =
      s(⟨0, by have := b.isLt; omega⟩, ⟨b.1 + 1, by have := b.isLt; omega⟩) := rfl

/-- `finStarGraph n` has exactly `n - 1` edges. -/
theorem card_finStarGraph_edgeSet (n : ℕ) :
    Fintype.card (finStarGraph n).edgeSet = n - 1 := by
  simpa using (Fintype.card_congr (finStarGraphEdgeEquiv n)).symm

end FinStarGraph

end SimpleGraph

/-! ### 2. Hyperstars `(S_n)^k` and the Isomorphism-Invariant Class `IsHyperstar` -/

namespace Hypergraph

open _root_.Hypergraph

section HyperstarDefs

variable {V W : Type*}

/-- The *`k`-uniform hyperstar* `(S_n)^k`: the `k`-power hypergraph of the canonical star `S_n` on
`Fin n`. -/
@[expose] def hyperstar (n k : ℕ) :
    Hypergraph (Fin n ⊕ ((SimpleGraph.finStarGraph n).edgeSet × Fin (k - 2))) :=
  SimpleGraph.powerHypergraph (SimpleGraph.finStarGraph n) k

lemma hyperstar_def (n k : ℕ) :
    hyperstar n k = SimpleGraph.powerHypergraph (SimpleGraph.finStarGraph n) k := rfl
@[simp] theorem hyperstar_vertexSet (n k : ℕ) : V(hyperstar n k) = Set.univ := rfl

/-- For `2 ≤ k`, `hyperstar n k` is `k`-uniform. -/
theorem isUniform_hyperstar (n : ℕ) {k : ℕ} (hk : 2 ≤ k) : (hyperstar n k).IsUniform k :=
  SimpleGraph.isUniform_powerHypergraph (SimpleGraph.finStarGraph n) hk

/-- For `1 ≤ n` and `2 ≤ k`, `hyperstar n k` has `(n - 1) * (k - 1) + 1` vertices. -/
theorem hyperstar_order {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (hyperstar n k).order = (n - 1) * (k - 1) + 1 := by
  rw [hyperstar_def, SimpleGraph.powerHypergraph_order, Fintype.card_fin,
    SimpleGraph.card_finStarGraph_edgeSet]
  have h1 : (n - 1) * (k - 1) = (n - 1) * ((k - 2) + 1) := by congr 1; omega
  rw [h1, mul_add, mul_one]; omega

/-- `hyperstar n k` has `n - 1` hyperedges. -/
@[simp] theorem hyperstar_size (n k : ℕ) : (hyperstar n k).size = n - 1 := by
  rw [hyperstar_def, SimpleGraph.powerHypergraph_size, SimpleGraph.card_finStarGraph_edgeSet]

/-- A hypergraph `S` is a *hyperstar* if it is isomorphic to `hyperstar n k` (`(S_n)^k`) for some
integers `n ≥ 2` and `k ≥ 2`. -/
def IsHyperstar (S : Hypergraph V) : Prop := ∃ n ≥ 2, ∃ k ≥ 2, Nonempty (S.Iso (hyperstar n k))

lemma isHyperstar_def (S : Hypergraph V) :
    IsHyperstar S ↔ ∃ n ≥ 2, ∃ k ≥ 2, Nonempty (S.Iso (hyperstar n k)) := Iff.rfl
@[grind =] theorem isHyperstar_iff {S : Hypergraph V} :
    IsHyperstar S ↔ ∃ n ≥ 2, ∃ k ≥ 2, Nonempty (S.Iso (hyperstar n k)) := Iff.rfl

/-- For `2 ≤ n` and `2 ≤ k`, `hyperstar n k` is a hyperstar. -/
theorem isHyperstar_hyperstar {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    IsHyperstar (hyperstar n k) := ⟨n, hn, k, hk, ⟨Iso.refl _⟩⟩

/-- Hypergraph isomorphisms preserve `IsHyperstar`. -/
theorem Iso.isHyperstar {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsHyperstar G) : IsHyperstar H := by
  rcases hG with ⟨n, hn, k, hk, ⟨ψ⟩⟩
  exact ⟨n, hn, k, hk, ⟨φ.symm.trans ψ⟩⟩

/-- Hypergraph isomorphisms preserve `IsHyperstar` in both directions. -/
theorem Iso.isHyperstar_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsHyperstar G ↔ IsHyperstar H := ⟨Iso.isHyperstar φ, Iso.isHyperstar φ.symm⟩

/-- Every hyperstar has at least `2` vertices. -/
theorem IsHyperstar.two_le_order {S : Hypergraph V} (hS : IsHyperstar S) : 2 ≤ S.order := by
  rcases hS with ⟨n, hn, k, hk, ⟨φ⟩⟩
  rw [φ.order_eq, hyperstar_order (by omega) hk]
  have hpos : 1 ≤ (n - 1) * (k - 1) :=
    Nat.mul_le_mul (show 1 ≤ n - 1 by omega) (show 1 ≤ k - 1 by omega)
  omega

end HyperstarDefs

/-! ### 3. Twin-Vertex Eigenvector Coordinate Equality -/

section TwinVertices

variable {V : Type*}

/-- Shifted incidence-sum equation for an adjacency eigenpair `(μ, x)`: at every vertex `u ∈ V(H)`,
`(μ + d(u)) * x u = ∑_{e ∈ E_[u]} x(e)`. -/
theorem add_degree_mul_eq_sum_vecSum (H : Hypergraph V) (hV : V(H).Finite) [Fintype V(H)]
    {μ : ℝ} {x : V(H) → ℝ} (hx : adjMatrix H *ᵥ x = μ • x) (u : V(H)) :
    (μ + (H.degree u.1 : ℝ)) * x u =
      ∑ e ∈ (H.finite_incEdges hV u.1).toFinset, vecSum H e x := by
  have hmul : (adjMatrix H *ᵥ x) u = μ * x u := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx u
  rw [mulVec_adjMatrix_apply hV x u] at hmul
  have hdiff : ∀ e ∈ (H.finite_incEdges hV u.1).toFinset,
      vecSum H (e \ {u.1}) x = vecSum H e x - x u := fun e he ↦
    vecSum_diff_singleton hV (((H.finite_incEdges hV u.1).mem_toFinset.mp he).2) x
  rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV u.1), ← degree_def] at hmul
  linarith

/-- If two vertices `u, v` of a finite hypergraph `H` belong to the exact same hyperedges
(`H.incEdges u.1 = H.incEdges v.1`), then every eigenvector `x` of `adjMatrix H` for an eigenvalue
`μ ≠ -d(u)` satisfies `x u = x v`. -/
theorem eq_of_incEdges_eq_of_mulVec_adjMatrix (H : Hypergraph V) [Fintype V(H)]
    {u v : V(H)} {μ : ℝ} {x : V(H) → ℝ}
    (hinc : H.incEdges u.1 = H.incEdges v.1)
    (hx : adjMatrix H *ᵥ x = μ • x)
    (hμ : μ ≠ -(H.degree u.1 : ℝ)) :
    x u = x v := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have hu := add_degree_mul_eq_sum_vecSum H hV hx u
  have hv := add_degree_mul_eq_sum_vecSum H hV hx v
  have hfin : (H.finite_incEdges hV u.1).toFinset = (H.finite_incEdges hV v.1).toFinset := by
    ext e; simp [hinc]
  have hdeg : H.degree u.1 = H.degree v.1 := by rw [degree_def, degree_def, hinc]
  rw [hfin] at hu
  rw [← hdeg, ← hu] at hv
  exact mul_left_cancel₀ (fun h0 ↦ hμ (by linarith)) hv.symm

end TwinVertices

/-! ### 4. Characteristic Polynomial and Eigenvalue Multiset of `(S_n)^k` -/

section HyperstarSpectrum

/-- Positive root `r^+ = ((k - 2) + √((k - 2)^2 + 4(n - 1)(k - 1))) / 2` of the quadratic factor
`X^2 - (k - 2)X - (n - 1)(k - 1)` of `charpoly (hyperstar n k)`. -/
@[expose] noncomputable def hyperstarRootPos (n k : ℕ) : ℝ :=
  (((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))) / 2

lemma hyperstarRootPos_def (n k : ℕ) :
    hyperstarRootPos n k =
      (((k : ℝ) - 2) + Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))) / 2 :=
  rfl

/-- Nonpositive root `r^- = ((k - 2) - √((k - 2)^2 + 4(n - 1)(k - 1))) / 2` of the quadratic factor
`X^2 - (k - 2)X - (n - 1)(k - 1)` of `charpoly (hyperstar n k)`. -/
@[expose] noncomputable def hyperstarRootNeg (n k : ℕ) : ℝ :=
  (((k : ℝ) - 2) - Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))) / 2

lemma hyperstarRootNeg_def (n k : ℕ) :
    hyperstarRootNeg n k =
      (((k : ℝ) - 2) - Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))) / 2 :=
  rfl

private lemma hyperstar_discriminant_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 ≤ ((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1) := by
  have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith

/-- Factorization of `X^2 - (k - 2)X - (n - 1)(k - 1)` over `ℝ` into linear factors at
`hyperstarRootPos n k` and `hyperstarRootNeg n k` for `1 ≤ n` and `1 ≤ k`. -/
theorem hyperstar_quadratic_eq_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
        Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1)) =
      (Polynomial.X - Polynomial.C (hyperstarRootPos n k)) *
        (Polynomial.X - Polynomial.C (hyperstarRootNeg n k)) := by
  set s := Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))
  have hsum : hyperstarRootPos n k + hyperstarRootNeg n k = (k : ℝ) - 2 := by
    rw [hyperstarRootPos_def, hyperstarRootNeg_def]; ring
  have hprod : ((n : ℝ) - 1) * ((k : ℝ) - 1) = -(hyperstarRootPos n k * hyperstarRootNeg n k) := by
    have hsq : s ^ 2 = ((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1) :=
      Real.sq_sqrt (hyperstar_discriminant_nonneg hn hk)
    rw [hyperstarRootPos_def, hyperstarRootNeg_def]
    linarith [show (((k : ℝ) - 2 + s) / 2) * (((k : ℝ) - 2 - s) / 2) =
      (((k : ℝ) - 2) ^ 2 - s ^ 2) / 4 by ring]
  rw [← hsum, hprod, map_neg, sub_neg_eq_add, map_add, map_mul]; ring

/-- `hyperstarRootPos n k` is a root of `X^2 - (k - 2)X - (n - 1)(k - 1)` for `1 ≤ n` and
`1 ≤ k`. -/
theorem eval_hyperstarRootPos_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
      Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1))).eval (hyperstarRootPos n k) = 0 := by
  rw [hyperstar_quadratic_eq_mul hn hk]; simp

/-- `hyperstarRootNeg n k` is a root of `X^2 - (k - 2)X - (n - 1)(k - 1)` for `1 ≤ n` and
`1 ≤ k`. -/
theorem eval_hyperstarRootNeg_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
      Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1))).eval (hyperstarRootNeg n k) = 0 := by
  rw [hyperstar_quadratic_eq_mul hn hk]; simp

/-- Exact root multiset of `X^2 - (k - 2)X - (n - 1)(k - 1)` for `1 ≤ n` and `1 ≤ k`. -/
theorem roots_hyperstar_quadratic {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
        Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1))).roots =
      {hyperstarRootPos n k, hyperstarRootNeg n k} := by
  rw [hyperstar_quadratic_eq_mul hn hk,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private def onesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1

private def offDiagOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def hyperstarModelMatrix (n k : ℕ) :
    Matrix (Unit ⊕ (Fin (k - 1) × Fin (n - 1))) (Unit ⊕ (Fin (k - 1) × Fin (n - 1))) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
    (Matrix.blockDiagonal fun _ : Fin (n - 1) ↦ offDiagOnes (k - 1))

private def hyperstarVertEquiv {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Unit ⊕ (Fin (k - 1) × Fin (n - 1)) ≃ V(hyperstar n k) where
  toFun
    | .inl () => ⟨.inl ⟨0, by omega⟩, Set.mem_univ _⟩
    | .inr (i, b) =>
      if hi : i.1 = 0 then ⟨.inl ⟨b.1 + 1, by have := b.isLt; omega⟩, Set.mem_univ _⟩
      else ⟨.inr (SimpleGraph.finStarGraphEdgeEquiv n b, ⟨i.1 - 1, by have := i.isLt; omega⟩),
        Set.mem_univ _⟩
  invFun w :=
    match w.1 with
    | .inl v =>
      if hv : v.1 = 0 then .inl () else .inr (⟨0, by omega⟩, ⟨v.1 - 1, by have := v.isLt; omega⟩)
    | .inr (e, j) =>
      .inr (⟨j.1 + 1, by have := j.isLt; omega⟩, (SimpleGraph.finStarGraphEdgeEquiv n).symm e)
  left_inv x := by
    rcases x with ⟨⟨⟩⟩ | ⟨i, b⟩
    · simp
    · by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          add_tsub_cancel_right]
        exact congrArg Sum.inr (Prod.ext (Fin.ext hi.symm) rfl)
      · have hi_lt := i.isLt
        simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  right_inv w := by
    rcases w with ⟨v | ⟨e, j⟩, hw⟩
    · by_cases hv : v.1 = 0
      · exact Subtype.ext (by simpa [hv] using Fin.ext hv.symm)
      · have hv_lt := v.isLt
        apply Subtype.ext
        simp only [hv, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by dsimp; omega)
    · exact Subtype.ext (by simp)

private def hyperstarBranchEdge (n k : ℕ) (b : Fin (n - 1)) :
    Set (Fin n ⊕ ((SimpleGraph.finStarGraph n).edgeSet × Fin (k - 2))) :=
  SimpleGraph.powerEdge (SimpleGraph.finStarGraph n) k (SimpleGraph.finStarGraphEdgeEquiv n b)

private lemma hyperstar_edgeSet_eq_range_branchEdge (n k : ℕ) :
    E(hyperstar n k) = Set.range (hyperstarBranchEdge n k) := by
  ext f
  simp only [hyperstar_def, SimpleGraph.mem_powerHypergraph_edgeSet_iff, Set.mem_range,
    hyperstarBranchEdge, SimpleGraph.powerEdge]
  exact ⟨fun ⟨e, hf⟩ ↦ ⟨(SimpleGraph.finStarGraphEdgeEquiv n).symm e, by simpa using hf.symm⟩,
    fun ⟨b, hf⟩ ↦ ⟨SimpleGraph.finStarGraphEdgeEquiv n b, hf.symm⟩⟩

private lemma hyperstarBranchEdge_injective (n k : ℕ) :
    Function.Injective (hyperstarBranchEdge n k) :=
  (SimpleGraph.powerEdge_injective (SimpleGraph.finStarGraph n) k).comp
    (SimpleGraph.finStarGraphEdgeEquiv n).injective

private lemma mem_hyperstarBranchEdge_inl {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (u : Unit) (b₀ : Fin (n - 1)) :
    (hyperstarVertEquiv hn hk (.inl u)).1 ∈ hyperstarBranchEdge n k b₀ := by
  cases u
  exact Or.inl ⟨⟨0, by omega⟩, by simp [SimpleGraph.finStarGraphEdgeEquiv_apply_coe], rfl⟩

private lemma mem_hyperstarBranchEdge_inr_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (i : Fin (k - 1)) (b b₀ : Fin (n - 1)) :
    (hyperstarVertEquiv hn hk (.inr (i, b))).1 ∈ hyperstarBranchEdge n k b₀ ↔ b = b₀ := by
  by_cases hi : i.1 = 0
  · have hb := b.isLt; have hb₀ := b₀.isLt
    simp only [hyperstarVertEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, hyperstarBranchEdge,
      SimpleGraph.powerEdge, Set.mem_union, Set.mem_image, Sum.inl.injEq, Set.mem_ofPred_eq,
      SimpleGraph.finStarGraphEdgeEquiv_apply_coe, Sym2.mem_iff, reduceCtorEq, and_false,
      exists_false, or_false, Fin.ext_iff]
    exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun h ↦ ⟨⟨b.1 + 1, by omega⟩, Or.inr (by dsimp; omega), rfl⟩⟩
  · simp only [hyperstarVertEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, hyperstarBranchEdge,
      SimpleGraph.powerEdge]
    refine ⟨?_, fun h ↦ h ▸ Or.inr ⟨(_, _), ⟨rfl, Set.mem_univ _⟩, rfl⟩⟩
    rintro (⟨_, _, ⟨⟩⟩ | ⟨⟨e', j'⟩, ⟨he, -⟩, hinr⟩)
    injection hinr with hp; injection hp with he' _
    exact (SimpleGraph.finStarGraphEdgeEquiv n).injective (he'.symm.trans he)

private lemma setDegree_hyperstarVertEquiv_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (x y : Unit ⊕ (Fin (k - 1) × Fin (n - 1))) :
    setDegree (hyperstar n k) {(hyperstarVertEquiv hn hk x).1, (hyperstarVertEquiv hn hk y).1} =
      {b₀ : Fin (n - 1) |
        (hyperstarVertEquiv hn hk x).1 ∈ hyperstarBranchEdge n k b₀ ∧
          (hyperstarVertEquiv hn hk y).1 ∈ hyperstarBranchEdge n k b₀}.ncard := by
  let S := {b₀ : Fin (n - 1) | (hyperstarVertEquiv hn hk x).1 ∈ hyperstarBranchEdge n k b₀ ∧
    (hyperstarVertEquiv hn hk y).1 ∈ hyperstarBranchEdge n k b₀}
  have hset : {f ∈ E(hyperstar n k) |
      {(hyperstarVertEquiv hn hk x).1, (hyperstarVertEquiv hn hk y).1} ⊆ f} =
      hyperstarBranchEdge n k '' S := by
    ext f; rw [hyperstar_edgeSet_eq_range_branchEdge]; constructor
    · rintro ⟨⟨b₀, rfl⟩, hsub⟩
      exact ⟨b₀, ⟨hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
    · rintro ⟨b₀, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨b₀, rfl⟩, Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)⟩
  rw [setDegree_def, hset, Set.ncard_image_of_injective S (hyperstarBranchEdge_injective n k)]

private lemma reindex_hyperstar_adjMatrix {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Matrix.reindex (hyperstarVertEquiv hn hk).symm (hyperstarVertEquiv hn hk).symm
      (adjMatrix (hyperstar n k)) = hyperstarModelMatrix n k := by
  ext x y
  change adjMatrix (hyperstar n k) (hyperstarVertEquiv hn hk x) (hyperstarVertEquiv hn hk y) =
    hyperstarModelMatrix n k x y
  by_cases hxy : x = y
  · subst hxy; rw [adjMatrix_apply_self]
    rcases x with ⟨⟨⟩⟩ | ⟨i, b⟩ <;>
      simp [hyperstarModelMatrix, Matrix.blockDiagonal_apply, offDiagOnes]
  · rw [adjMatrix_apply_of_ne _ ((hyperstarVertEquiv hn hk).injective.ne hxy),
      setDegree_hyperstarVertEquiv_eq hn hk x y]
    rcases x with u | ⟨i₁, b₁⟩ <;> rcases y with v | ⟨i₂, b₂⟩
    · exact False.elim (hxy (by cases u; cases v; rfl))
    · have hS : {b₀ : Fin (n - 1) |
          (hyperstarVertEquiv hn hk (.inl u)).1 ∈ hyperstarBranchEdge n k b₀ ∧
            (hyperstarVertEquiv hn hk (.inr (i₂, b₂))).1 ∈ hyperstarBranchEdge n k b₀} = {b₂} := by
        ext b₀
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_hyperstarBranchEdge_inl hn hk,
          mem_hyperstarBranchEdge_inr_iff hn hk, true_and]
        exact eq_comm
      rw [hS, Set.ncard_singleton]; simp [hyperstarModelMatrix]
    · have hS : {b₀ : Fin (n - 1) |
          (hyperstarVertEquiv hn hk (.inr (i₁, b₁))).1 ∈ hyperstarBranchEdge n k b₀ ∧
            (hyperstarVertEquiv hn hk (.inl v)).1 ∈ hyperstarBranchEdge n k b₀} = {b₁} := by
        ext b₀
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_hyperstarBranchEdge_inl hn hk,
          mem_hyperstarBranchEdge_inr_iff hn hk, and_true]
        exact eq_comm
      rw [hS, Set.ncard_singleton]; simp [hyperstarModelMatrix]
    · by_cases hb : b₁ = b₂
      · subst hb
        have hi : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
        have hS : {b₀ : Fin (n - 1) |
            (hyperstarVertEquiv hn hk (.inr (i₁, b₁))).1 ∈ hyperstarBranchEdge n k b₀ ∧
              (hyperstarVertEquiv hn hk (.inr (i₂, b₁))).1 ∈ hyperstarBranchEdge n k b₀} =
            {b₁} := by
          ext b₀
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            mem_hyperstarBranchEdge_inr_iff hn hk, and_self]
          exact eq_comm
        rw [hS, Set.ncard_singleton]
        simp [hyperstarModelMatrix, Matrix.blockDiagonal_apply, offDiagOnes, hi]
      · have hS : {b₀ : Fin (n - 1) |
            (hyperstarVertEquiv hn hk (.inr (i₁, b₁))).1 ∈ hyperstarBranchEdge n k b₀ ∧
              (hyperstarVertEquiv hn hk (.inr (i₂, b₂))).1 ∈ hyperstarBranchEdge n k b₀} = ∅ := by
          ext b₀
          simp only [Set.mem_ofPred_eq, mem_hyperstarBranchEdge_inr_iff hn hk,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl rfl; exact hb rfl
        rw [hS, Set.ncard_empty]
        simp [hyperstarModelMatrix, Matrix.blockDiagonal_apply, hb]

private lemma onesMatrix_mul_onesMatrix (m : ℕ) :
    onesMatrix m * onesMatrix m = (m : ℝ) • onesMatrix m := by
  ext i j; simp [onesMatrix, Matrix.mul_apply]

private lemma shiftedOnes_mul_inv {m : ℕ} {u : ℝ} (hu : u ≠ 0) (hv : u - (m : ℝ) ≠ 0) :
    (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m) *
      (u⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + (u - (m : ℝ))⁻¹ • onesMatrix m)) = 1 ∧
    (u⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + (u - (m : ℝ))⁻¹ • onesMatrix m)) *
      (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m) = 1 := by
  have hc : u * (u - (m : ℝ))⁻¹ - 1 - (u - (m : ℝ))⁻¹ * (m : ℝ) = 0 := by field_simp [hv]; ring
  have hL : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m) *
      (1 + (u - (m : ℝ))⁻¹ • onesMatrix m) = u • 1 := by
    calc (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m) *
          (1 + (u - (m : ℝ))⁻¹ • onesMatrix m)
        = u • 1 + (u * (u - (m : ℝ))⁻¹ - 1 - (u - (m : ℝ))⁻¹ * (m : ℝ)) • onesMatrix m := by
          rw [sub_mul, mul_add, mul_add, mul_one, mul_one, smul_mul_assoc, one_mul, mul_smul_comm,
            onesMatrix_mul_onesMatrix, smul_smul, smul_smul, sub_smul, sub_smul, one_smul]
          abel
      _ = u • 1 := by rw [hc, zero_smul, add_zero]
  have h1 : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m) *
      (u⁻¹ • (1 + (u - (m : ℝ))⁻¹ • onesMatrix m)) = 1 := by
    rw [mul_smul_comm, hL, smul_smul, inv_mul_cancel₀ hu, one_smul]
  refine ⟨h1, Matrix.transpose_injective ?_⟩
  simp only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_smul, show (onesMatrix m)ᵀ = onesMatrix m from rfl, h1]

private lemma det_shiftedOnes {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : u ≠ 0) :
    (u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m).det =
      u ^ (m - 1) * (u - (m : ℝ)) := by
  let col : Matrix (Fin m) Unit ℝ := Matrix.of fun _ _ ↦ -u⁻¹
  let row : Matrix Unit (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
  have hfac : u • (1 : Matrix (Fin m) (Fin m) ℝ) - onesMatrix m = u • (1 + col * row) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, onesMatrix, Matrix.of_apply,
      Matrix.add_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, col, row,
      smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one, mul_add, mul_neg, mul_inv_cancel₀ hu]; ring
    · simp [hij, mul_inv_cancel₀ hu]
  rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, row, col,
    Matrix.of_apply, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hu_pow : u ^ m = u ^ (m - 1) * u := by conv_lhs => rw [hm_eq, pow_succ]
  rw [hu_pow]; field_simp [hu]; ring

private lemma eval_hyperstarModelMatrix_charpoly {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {t : ℝ} (hu : t + 1 ≠ 0) (hv : t - ((k : ℝ) - 2) ≠ 0) :
    (hyperstarModelMatrix n k).charpoly.eval t =
      (t + 1) ^ ((n - 1) * (k - 2)) * (t - ((k : ℝ) - 2)) ^ (n - 2) *
        (t ^ 2 - ((k : ℝ) - 2) * t - ((n : ℝ) - 1) * ((k : ℝ) - 1)) := by
  rw [Matrix.eval_charpoly]
  let m := k - 1; let r := n - 1
  have hm : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hr_cast : (r : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub_eq : (t + 1) - (m : ℝ) = t - ((k : ℝ) - 2) := by rw [hm_cast]; ring
  have hv' : (t + 1) - (m : ℝ) ≠ 0 := hsub_eq.symm ▸ hv
  let K : Matrix (Fin m) (Fin m) ℝ := (t + 1) • 1 - onesMatrix m
  let Kinv : Matrix (Fin m) (Fin m) ℝ := (t + 1)⁻¹ • (1 + ((t + 1) - (m : ℝ))⁻¹ • onesMatrix m)
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ t
  let B : Matrix Unit (Fin m × Fin r) ℝ := Matrix.of fun _ _ ↦ -1
  let C : Matrix (Fin m × Fin r) Unit ℝ := Matrix.of fun _ _ ↦ -1
  let D : Matrix (Fin m × Fin r) (Fin m × Fin r) ℝ := Matrix.blockDiagonal fun _ : Fin r ↦ K
  let Dinv := Matrix.blockDiagonal fun _ : Fin r ↦ Kinv
  have hsub : Matrix.scalar (Unit ⊕ (Fin m × Fin r)) t - hyperstarModelMatrix n k =
      Matrix.fromBlocks A B C D := by
    ext x y; rcases x with ⟨⟨⟩⟩ | ⟨i₁, b₁⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨i₂, b₂⟩
    · simp [hyperstarModelMatrix, A]
    · simp [hyperstarModelMatrix, B]
    · simp [hyperstarModelMatrix, C]
    · by_cases hb : b₁ = b₂
      · subst hb; by_cases hi : i₁ = i₂
        · subst hi; simp [hyperstarModelMatrix, D, K, onesMatrix, offDiagOnes]
        · simp [hyperstarModelMatrix, D, K, onesMatrix, offDiagOnes, hi,
            show (i₁, b₁) ≠ (i₂, b₁) from fun h ↦ hi (Prod.mk.inj h).1]
      · simp [hyperstarModelMatrix, D, Matrix.blockDiagonal_apply, hb,
          show (i₁, b₁) ≠ (i₂, b₂) from fun h ↦ hb (Prod.mk.inj h).2]
  have hKinv := shiftedOnes_mul_inv (m := m) hu hv'
  let _ : Invertible D := ⟨Dinv,
    by dsimp only [D, Dinv]; rw [← Matrix.blockDiagonal_mul, funext fun _ ↦ hKinv.2]
       exact Matrix.blockDiagonal_one,
    by dsimp only [D, Dinv]; rw [← Matrix.blockDiagonal_mul, funext fun _ ↦ hKinv.1]
       exact Matrix.blockDiagonal_one⟩
  have hdetD : D.det = (t + 1) ^ (r * (k - 2)) * (t - ((k : ℝ) - 2)) ^ r := by
    dsimp only [D]
    rw [Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      det_shiftedOnes hm hu, show m - 1 = k - 2 by omega, hsub_eq, mul_pow, ← pow_mul,
      mul_comm (k - 2) r]
  have hcol : ∀ j : Fin m, ∑ i : Fin m, Kinv i j = (t - ((k : ℝ) - 2))⁻¹ := fun j ↦ by
    simp only [Kinv, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, onesMatrix,
      Matrix.of_apply, smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsub_eq]
    field_simp [hu, hv]; rw [hm_cast]; ring
  have hBD : ∀ y : Fin m × Fin r, (B * Dinv) () y = -(t - ((k : ℝ) - 2))⁻¹ := fun ⟨j, b₂⟩ ↦ by
    simp only [Matrix.mul_apply, B, Dinv, Matrix.of_apply, Matrix.blockDiagonal_apply,
      Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        ∑ b₁ : Fin r, (-1 : ℝ) * (if b₁ = b₂ then Kinv i j else 0) = -Kinv i j := fun i ↦ by
      have h1 : ∀ b₁ : Fin r, (-1 : ℝ) * (if b₁ = b₂ then Kinv i j else 0) =
          if b₁ = b₂ then -Kinv i j else 0 := fun b₁ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun b₁ _ ↦ h1 b₁, Finset.sum_ite_eq' Finset.univ b₂]; simp
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_neg_distrib, hcol j]
  have hBDC : (B * Dinv * C) () () = (r : ℝ) * (m : ℝ) * (t - ((k : ℝ) - 2))⁻¹ := by
    rw [Matrix.mul_apply]
    simp only [hBD, C, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  rw [hsub, Matrix.det_fromBlocks₂₂, show ⅟D = Dinv from rfl, hdetD, Matrix.det_unique]
  simp only [Matrix.sub_apply, A, Matrix.of_apply, hBDC]
  have hpow : (t - ((k : ℝ) - 2)) ^ r =
      (t - ((k : ℝ) - 2)) ^ (n - 2) * (t - ((k : ℝ) - 2)) := by
    rw [show r = (n - 2) + 1 by omega, pow_succ]
  have hquad : (t - ((k : ℝ) - 2)) * (t - (r : ℝ) * (m : ℝ) * (t - ((k : ℝ) - 2))⁻¹) =
      t ^ 2 - ((k : ℝ) - 2) * t - ((n : ℝ) - 1) * ((k : ℝ) - 1) := by
    rw [hr_cast, hm_cast]; field_simp [hv]
  rw [hpow, show (t + 1) ^ (r * (k - 2)) * ((t - ((k : ℝ) - 2)) ^ (n - 2) * (t - ((k : ℝ) - 2))) *
      (t - (r : ℝ) * (m : ℝ) * (t - ((k : ℝ) - 2))⁻¹) =
      (t + 1) ^ ((n - 1) * (k - 2)) * (t - ((k : ℝ) - 2)) ^ (n - 2) *
      ((t - ((k : ℝ) - 2)) * (t - (r : ℝ) * (m : ℝ) * (t - ((k : ℝ) - 2))⁻¹)) by ring, hquad]

/-- Characteristic polynomial of the `k`-uniform hyperstar `(S_n)^k` for `2 ≤ n` and `2 ≤ k`:
`P(X) = (X + 1)^{(n - 1)(k - 2)} (X - (k - 2))^{n - 2} (X^2 - (k - 2)X - (n - 1)(k - 1))`. -/
theorem hyperstar_charpoly {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    charpoly (hyperstar n k) =
      (Polynomial.X + 1) ^ ((n - 1) * (k - 2)) *
        (Polynomial.X - Polynomial.C ((k : ℝ) - 2)) ^ (n - 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
          Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1))) := by
  classical
  have hchar : charpoly (hyperstar n k) = (hyperstarModelMatrix n k).charpoly := by
    rw [charpoly_eq_adjMatrix_charpoly (hyperstar n k), ← reindex_hyperstar_adjMatrix hn hk,
      Matrix.charpoly_reindex]
  rw [hchar]; refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) + (k : ℝ) + 1
  have hinj : Function.Injective f := fun a b hab ↦
    Nat.cast_injective (show (a : ℝ) = (b : ℝ) by dsimp [f] at hab; linarith)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩; simp only [Set.mem_ofPred_eq]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  rw [eval_hyperstarModelMatrix_charpoly hn hk (by dsimp [f]; linarith) (by dsimp [f]; linarith)]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]

/-- Exact multiset of adjacency eigenvalues of `(S_n)^k` for `2 ≤ n` and `2 ≤ k`:
`-1` with multiplicity `(n - 1)(k - 2)`, `k - 2` with multiplicity `n - 2`, `hyperstarRootPos n k`,
and `hyperstarRootNeg n k`. -/
theorem hyperstar_roots_charpoly {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (charpoly (hyperstar n k)).roots =
      Multiset.replicate ((n - 1) * (k - 2)) (-1 : ℝ) +
        Multiset.replicate (n - 2) ((k : ℝ) - 2) +
        {hyperstarRootPos n k, hyperstarRootNeg n k} := by
  have hp₁ : ((Polynomial.X + 1 : ℝ[X]) ^ ((n - 1) * (k - 2))) ≠ 0 :=
    pow_ne_zero _ (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  have hp₂ : ((Polynomial.X - Polynomial.C ((k : ℝ) - 2)) ^ (n - 2)) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp₃ : (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 2) * Polynomial.X -
      Polynomial.C (((n : ℝ) - 1) * ((k : ℝ) - 1))) ≠ 0 := by
    rw [hyperstar_quadratic_eq_mul (by omega) (by omega)]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [hyperstar_charpoly hn hk, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp₁ hp₂) hp₃),
    Polynomial.roots_mul (mul_ne_zero hp₁ hp₂), Polynomial.roots_pow, Polynomial.roots_pow,
    roots_hyperstar_quadratic (by omega) (by omega),
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by simp,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

end HyperstarSpectrum

/-! ### 5. Adjacency Energy of `(S_n)^k` and Extremal Bounds Among Hyperstars -/

section HyperstarEnergy

variable {V : Type*}

/-- Closed-form adjacency energy of `(S_n)^k` for `1 ≤ n` and `2 ≤ k`:
`E((S_n)^k) = (k - 2)(2n - 3) + √((k - 2)^2 + 4(n - 1)(k - 1))`. -/
theorem hyperstar_energy {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    energy (hyperstar n k) =
      ((k : ℝ) - 2) * (2 * (n : ℝ) - 3) +
        Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1)) := by
  have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
    linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.ofNat_le_cast.mpr hk]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hord : (hyperstar 1 k).order = 1 := by simpa using hyperstar_order le_rfl hk
    let i₀ : Fin (hyperstar 1 k).order := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (hyperstar 1 k).order)) = {i₀} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := i.isLt; dsimp [i₀]; omega)
    have hsum := sum_adjEigenvalues_eq_zero (hyperstar 1 k)
    rw [huniv, Finset.sum_singleton] at hsum
    rw [energy_def, huniv, Finset.sum_singleton, hsum, abs_zero]
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, Real.sqrt_sq hk2]
    ring
  · have hn' : 2 ≤ n := hn2
    rw [energy_eq_sum_abs_roots_charpoly, hyperstar_roots_charpoly hn' hk]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, abs_neg, abs_one, mul_one, abs_of_nonneg hk2]
    rw [show (({hyperstarRootPos n k, hyperstarRootNeg n k} : Multiset ℝ).map abs).sum =
      |hyperstarRootPos n k| + |hyperstarRootNeg n k| by simp [Multiset.insert_eq_cons]]
    set S := Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))
    have hleS : (k : ℝ) - 2 ≤ S := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn'
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      exact (Real.sqrt_sq hk2).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    rw [abs_of_nonneg (by rw [hyperstarRootPos_def]; linarith),
      abs_of_nonpos (by rw [hyperstarRootNeg_def]; linarith), hyperstarRootPos_def,
      hyperstarRootNeg_def, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hk,
      Nat.cast_sub hn', Nat.cast_one, Nat.cast_ofNat]
    ring

/-- The `2`-uniform star `S_t = hyperstar t 2` (`1 ≤ t`) has energy `2 √(t - 1)`. -/
theorem hyperstar_two_right_energy {t : ℕ} (ht : 1 ≤ t) :
    energy (hyperstar t 2) = 2 * Real.sqrt ((t : ℝ) - 1) := by
  rw [hyperstar_energy ht le_rfl]
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ (t : ℝ) from Nat.one_le_cast.mpr ht]
  have h4 : (4 : ℝ) * ((t : ℝ) - 1) * ((2 : ℝ) - 1) = (2 * Real.sqrt ((t : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht1]; ring
  simp only [Nat.cast_ofNat, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, h4]
  exact Real.sqrt_sq (by positivity)

/-- The `t`-uniform single-edge hyperstar `(S_2)^t = hyperstar 2 t` (`2 ≤ t`) has energy
`2 (t - 1)`. -/
theorem hyperstar_two_left_energy {t : ℕ} (ht : 2 ≤ t) :
    energy (hyperstar 2 t) = 2 * ((t : ℝ) - 1) := by
  rw [hyperstar_energy (by decide) ht]
  have hsq : (((t : ℝ) - 2) ^ 2 + 4 * ((2 : ℝ) - 1) * ((t : ℝ) - 1)) = (t : ℝ) ^ 2 := by
    norm_num; ring
  rw [Nat.cast_ofNat, hsq, Real.sqrt_sq (Nat.cast_nonneg t)]
  ring

private lemma sub_one_mul_sub_one_cast_eq {n k t : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hord : (n - 1) * (k - 1) + 1 = t) :
    ((n : ℝ) - 1) * ((k : ℝ) - 1) = (t : ℝ) - 1 := by
  have hcast := congrArg (Nat.cast (R := ℝ)) (show (n - 1) * (k - 1) = t - 1 by omega)
  simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ t)] using hcast

/-- Lower extremal energy bound: among all hyperstars `S` on `t` vertices, the `2`-uniform star
`S_t = hyperstar t 2` minimizes the adjacency energy (`E(S_t) ≤ E(S)`). -/
theorem IsHyperstar.hyperstar_two_right_energy_le {S : Hypergraph V} {t : ℕ}
    (hS : IsHyperstar S) (ht : S.order = t) :
    energy (hyperstar t 2) ≤ energy S := by
  have ht2 : 2 ≤ t := ht ▸ hS.two_le_order
  rcases hS with ⟨n, hn, k, hk, ⟨φ⟩⟩
  have hut := sub_one_mul_sub_one_cast_eq hn hk
    ((hyperstar_order (by omega) hk).symm.trans (φ.order_eq.symm.trans ht))
  rw [hyperstar_two_right_energy (by omega), Iso.energy_eq φ, hyperstar_energy (by omega) hk]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (t : ℝ) from Nat.ofNat_le_cast.mpr ht2]
  have hsqrt : 2 * Real.sqrt ((t : ℝ) - 1) ≤
      Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1)) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.sqrt ((t : ℝ) - 1) by positivity), mul_pow,
      Real.sq_sqrt ht1]
    exact Real.sqrt_le_sqrt (by nlinarith [hut])
  nlinarith

/-- Upper extremal energy bound: among all hyperstars `S` on `t` vertices, the `t`-uniform
single-edge hyperstar `(S_2)^t = hyperstar 2 t` maximizes the adjacency energy
(`E(S) ≤ E((S_2)^t)`). -/
theorem IsHyperstar.energy_le_hyperstar_two_left_energy {S : Hypergraph V} {t : ℕ}
    (hS : IsHyperstar S) (ht : S.order = t) :
    energy S ≤ energy (hyperstar 2 t) := by
  have ht2 : 2 ≤ t := ht ▸ hS.two_le_order
  rcases hS with ⟨n, hn, k, hk, ⟨φ⟩⟩
  have hut := sub_one_mul_sub_one_cast_eq hn hk
    ((hyperstar_order (by omega) hk).symm.trans (φ.order_eq.symm.trans ht))
  rw [hyperstar_two_left_energy ht2, Iso.energy_eq φ, hyperstar_energy (by omega) hk]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  set a : ℝ := (n : ℝ) - 1; set m : ℝ := (k : ℝ) - 1
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hsqrt : Real.sqrt (((k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1)) ≤
      2 * a + m - 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hid : (2 * a + m - 1) ^ 2 - (((k : ℝ) - 2) ^ 2 + 4 * a * m) = 4 * a * (a - 1) := by
      dsimp [a, m]; ring
    nlinarith
  have hgoal : ((k : ℝ) - 2) * (2 * (n : ℝ) - 3) + (2 * a + m - 1) = 2 * ((t : ℝ) - 1) := by
    rw [← hut]; dsimp [a, m]; ring
  linarith

/-- Complete four-part extremal energy chain for any hyperstar `S` on `t` vertices:
`2 √(t - 1) = E(S_t) ≤ E(S) ≤ E((S_2)^t) = 2 (t - 1)`. -/
theorem IsHyperstar.extremal_energy {S : Hypergraph V} {t : ℕ}
    (hS : IsHyperstar S) (ht : S.order = t) :
    energy (hyperstar t 2) = 2 * Real.sqrt ((t : ℝ) - 1) ∧
      energy (hyperstar t 2) ≤ energy S ∧
      energy S ≤ energy (hyperstar 2 t) ∧
      energy (hyperstar 2 t) = 2 * ((t : ℝ) - 1) :=
  ⟨hyperstar_two_right_energy (by have := hS.two_le_order; omega),
    hS.hyperstar_two_right_energy_le ht,
    hS.energy_le_hyperstar_two_left_energy ht,
    hyperstar_two_left_energy (ht ▸ hS.two_le_order)⟩

end HyperstarEnergy

/-! ### 6. Concrete Intended-Domain Benchmark `(S_4)^3` -/

section BenchmarkWitness

/-- `(S_4)^3` (`hyperstar 4 3`) is a non-degenerate `3`-uniform hyperstar. -/
theorem isHyperstar_hyperstar_four_three : IsHyperstar (hyperstar 4 3) :=
  isHyperstar_hyperstar (by decide) (by decide)

/-- `(S_4)^3` (`hyperstar 4 3`) has `7` vertices (`3` edges of rank `3` sharing the center). -/
@[simp] theorem hyperstar_four_three_order : (hyperstar 4 3).order = 7 :=
  hyperstar_order (by decide) (by decide)

/-- `(S_4)^3` (`hyperstar 4 3`) has exact even integer adjacency energy `10`. -/
@[simp] theorem hyperstar_four_three_energy : energy (hyperstar 4 3) = 10 := by
  rw [hyperstar_energy (by decide) (by decide)]
  simp only [Nat.cast_ofNat]
  rw [show (((3 : ℝ) - 2) ^ 2 + 4 * ((4 : ℝ) - 1) * ((3 : ℝ) - 1)) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]
  norm_num

/-- On `t = 7` vertices, `(S_4)^3` lies strictly between the extremal hyperstar bounds
`2 √6 = E(S_7) < E((S_4)^3) = 10 < 12 = E((S_2)^7)`. -/
theorem hyperstar_four_three_strict_bounds :
    2 * Real.sqrt 6 < energy (hyperstar 4 3) ∧ energy (hyperstar 4 3) < 12 := by
  rw [hyperstar_four_three_energy]; refine ⟨?_, by norm_num⟩
  have : Real.sqrt 6 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end BenchmarkWitness

end Hypergraph

end Papers.arxiv_2106_07042
