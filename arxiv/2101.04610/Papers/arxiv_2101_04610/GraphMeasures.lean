module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Nelly Litvak, Clara
   Stegehuis, "Locating highly connected clusters in large networks with HyperLogLog counters",
   arXiv:2101.04610 (v1), https://arxiv.org/abs/2101.04610, DOI:
   https://doi.org/10.1093/comnet/cnab023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04610.Algorithms

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Conductance, Edge-Boundary Identity, and Transitivity

Formalizes the graph clustering functionals, exact ball-subgraph cut-volume identity, and
HyperLogLog-based ratio estimators from Sections 3.1 and 4.3 of Weedage, Litvak, and Stegehuis
(`arXiv:2101.04610v1`):

1. **Conductance (`def:conductance`, `eq:simplifiedconductance`)**: undirected edge boundary
   `edgeBoundaryFinset`, vertex-set volume `vertexVolume`, full conductance `conductance`,
   simplified conductance `simplifiedConductance`, and their equality when
   `vertexVolume G S ≤ G.edgeFinset.card`.
2. **Ball-subgraph boundary and volume theorem (`th:edgeboundary`, `eq:edgeboundarysubgraph`,
   `eq:volumesubgraph`)**: exact proofs that `|\mathcal{E}_r^-(v)| = \mathrm{vol}(\mathcal{B}_r(v))`
   and `|\delta(\mathcal{B}_r(v))| = 2|\mathcal{E}_r(v)| - |\mathcal{E}_r^-(v)|`, yielding
   `\phi_{\mathrm{simp}}(\mathcal{B}_r(v)) = 2|\mathcal{E}_r(v)| / |\mathcal{E}_r^-(v)| - 1`.
3. **Transitivity (`def:transitivity`) and estimators (`eq:conductanceestimate`,
   `eq:transitivity_estimator`)**: `transitivity`, `ballTransitivity`, `conductanceEstimator`,
   and `transitivityEstimator`.

## Main declarations

- `Papers.arxiv_2101_04610.edgeBoundaryFinset`, `Papers.arxiv_2101_04610.vertexVolume`,
  `Papers.arxiv_2101_04610.conductance`, `Papers.arxiv_2101_04610.simplifiedConductance`,
  `Papers.arxiv_2101_04610.conductance_eq_simplifiedConductance`.
- `Papers.arxiv_2101_04610.card_outEdgeBallFinset_eq_vertexVolume`,
  `Papers.arxiv_2101_04610.card_edgeBoundary_nodeBall_add_outEdgeBall`,
  `Papers.arxiv_2101_04610.card_edgeBoundary_nodeBall`,
  `Papers.arxiv_2101_04610.simplifiedConductance_nodeBall_eq`.
- `Papers.arxiv_2101_04610.transitivity`, `Papers.arxiv_2101_04610.ballTransitivity`,
  `Papers.arxiv_2101_04610.conductanceEstimator`,
  `Papers.arxiv_2101_04610.transitivityEstimator`.

## Source correspondence

- `article.tex` (`arXiv:2101.04610v1`):
  - `\label{def:conductance}` (L207–213) & `\label{eq:simplifiedconductance}` (L216):
    `edgeBoundaryFinset`, `vertexVolume`, `conductance`, `simplifiedConductance`,
    `conductance_eq_simplifiedConductance`.
  - `\label{th:edgeboundary}`, `\label{eq:volumesubgraph}`
    (L335–355): `card_outEdgeBallFinset_eq_vertexVolume`,
    `card_edgeBoundary_nodeBall_add_outEdgeBall`, `card_edgeBoundary_nodeBall`,
    `simplifiedConductance_nodeBall_eq`.
  - `\label{eq:conductanceestimate}` (L360): `conductanceEstimator`.
  - `\label{def:transitivity}` (L503–509): `transitivity`, `ballTransitivity`.
  - `\label{eq:transitivity_estimator}` (L516): `transitivityEstimator`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 3 / line 834).
-/

@[expose] public section

open Finset SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2101_04610

/-! ### 1. Edge Boundary, Volume, and Conductance -/

section Conductance

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The undirected edge boundary `\delta(S) = \{\{x, y\} \in E \mid x \in S, y \notin S\}` of a
vertex subset `S` (Definition 4). -/
def edgeBoundaryFinset [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ (∃ x ∈ S, x ∈ e) ∧ ∃ y ∉ S, y ∈ e)

theorem edgeBoundaryFinset_def [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryFinset G S = G.edgeFinset.filter (fun e ↦ (∃ x ∈ S, x ∈ e) ∧ ∃ y ∉ S, y ∈ e) :=
  rfl

@[simp, grind =]
theorem sym2_mem_edgeBoundaryFinset_iff [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} {u v : V} :
    s(u, v) ∈ edgeBoundaryFinset G S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [edgeBoundaryFinset, Finset.mem_filter, mem_edgeFinset, Sym2.mem_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, rfl | rfl⟩, ⟨y, hy, rfl | rfl⟩⟩
    · exact (hy hx).elim
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact (hy hx).elim
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨⟨u, hu, Or.inl rfl⟩, ⟨v, hv, Or.inr rfl⟩⟩
    · exact ⟨⟨v, hv, Or.inr rfl⟩, ⟨u, hu, Or.inl rfl⟩⟩

/-- The volume `\mathrm{vol}(S) = \sum_{x \in S} \deg(x)` of a vertex subset `S` (Definition 4). -/
def vertexVolume [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ x ∈ S, G.degree x

theorem vertexVolume_def [DecidableRel G.Adj] (S : Finset V) :
    vertexVolume G S = ∑ x ∈ S, G.degree x := rfl

/-- Full conductance `\phi(S) = |\delta(S)| / \min(\mathrm{vol}(S), 2|E| - \mathrm{vol}(S))`
(Definition 4). -/
noncomputable def conductance [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ((edgeBoundaryFinset G S).card : ℝ) /
    ((min (vertexVolume G S) (2 * G.edgeFinset.card - vertexVolume G S) : ℕ) : ℝ)

/-- Simplified conductance `\phi(S) = |\delta(S)| / \mathrm{vol}(S)` used when
`\mathrm{vol}(S) \le |E|` (equation `eq:simplifiedconductance`). -/
noncomputable def simplifiedConductance [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ((edgeBoundaryFinset G S).card : ℝ) / (vertexVolume G S : ℝ)

theorem simplifiedConductance_def [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    simplifiedConductance G S = ((edgeBoundaryFinset G S).card : ℝ) / (vertexVolume G S : ℝ) :=
  rfl

/-- Whenever `\mathrm{vol}(S) \le |E|`, full conductance agrees with simplified conductance. -/
theorem conductance_eq_simplifiedConductance [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    (hvol : vertexVolume G S ≤ G.edgeFinset.card) :
    conductance G S = simplifiedConductance G S := by
  have hmin : min (vertexVolume G S) (2 * G.edgeFinset.card - vertexVolume G S) =
      vertexVolume G S :=
    min_eq_left (by omega)
  simp [conductance, simplifiedConductance, hmin]

end Conductance

/-! ### 2. Ball-Subgraph Edge Boundary and Volume Theorem -/

section EdgeBoundaryTheorem

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- Equation `eq:volumesubgraph` of Theorem 2: for every ball subgraph `\mathcal{B}_r(v)`,
`|\mathcal{E}_r^-(v)| = \mathrm{vol}(\mathcal{B}_r(v))`. -/
theorem card_outEdgeBallFinset_eq_vertexVolume [DecidableRel G.Adj] (v : V) (r : ℕ) :
    (outEdgeBallFinset G v r).card = vertexVolume G (nodeBallFinset G v r) := by
  classical
  have hdisj : ((nodeBallFinset G v r).biUnion fun x ↦
      (G.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) =
      outEdgeBallFinset G v r := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_map, G.mem_neighborFinset, mem_outEdgeBallFinset]
    constructor
    · rintro ⟨x', hx', y', hadj, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hadj, hx'⟩
    · rintro ⟨hadj, hx⟩
      exact ⟨x, hx, y, hadj, rfl⟩
  rw [← hdisj, Finset.card_biUnion]
  · simp [vertexVolume, Finset.card_map, G.card_neighborFinset_eq_degree]
  · intro x _ x' _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    simp only [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨y₁, _, rfl⟩
    rcases hp2 with ⟨y₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Natural-number identity underlying Theorem 2:
`|\delta(\mathcal{B}_r(v))| + |\mathcal{E}_r^-(v)| = 2 |\mathcal{E}_r(v)|`. -/
theorem card_edgeBoundary_nodeBall_add_outEdgeBall [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (r : ℕ) :
    (edgeBoundaryFinset G (nodeBallFinset G v r)).card + (outEdgeBallFinset G v r).card =
      2 * (edgeBallFinset G v r).card := by
  set S := nodeBallFinset G v r
  set E_all := edgeBallFinset G v r
  set E_bd := edgeBoundaryFinset G S
  set E_in := E_all.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  have hpart : E_bd ∪ E_in = E_all ∧ Disjoint E_bd E_in := by
    refine ⟨?_, ?_⟩
    · ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [E_bd, E_in, E_all, S, Finset.mem_union, Finset.mem_filter,
          sym2_mem_edgeBoundaryFinset_iff, mem_edgeBallFinset, mem_edgeSet, Sym2.mem_iff]
        constructor
        · rintro (⟨hadj, ⟨hx, _⟩ | ⟨hy, _⟩⟩ | ⟨⟨hadj, z, hz, hze⟩, _⟩)
          · exact ⟨hadj, x, hx, Or.inl rfl⟩
          · exact ⟨hadj, y, hy, Or.inr rfl⟩
          · exact ⟨hadj, z, hz, hze⟩
        · rintro ⟨hadj, z, hz, rfl | rfl⟩
          · by_cases hy : y ∈ S
            · exact Or.inr ⟨⟨hadj, z, hz, Or.inl rfl⟩, fun u hu ↦ by
                rcases hu with rfl | rfl <;> assumption⟩
            · exact Or.inl ⟨hadj, Or.inl ⟨hz, hy⟩⟩
          · by_cases hx : x ∈ S
            · exact Or.inr ⟨⟨hadj, z, hz, Or.inr rfl⟩, fun u hu ↦ by
                rcases hu with rfl | rfl <;> assumption⟩
            · exact Or.inl ⟨hadj, Or.inr ⟨hz, hx⟩⟩
    · refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
      simp only [E_bd, edgeBoundaryFinset, Finset.mem_filter] at he1
      simp only [E_in, Finset.mem_filter] at he2
      obtain ⟨y, hyS, hye⟩ := he1.2.2
      exact hyS (he2.2 y hye)
  have hcard_all : E_all.card = E_bd.card + E_in.card := by
    rw [← hpart.1, Finset.card_union_of_disjoint hpart.2]
  have hfiber : ∀ e ∈ E_all,
      ((outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = e)).card =
        if e ∈ E_bd then 1 else 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [E_all, mem_edgeBallFinset, mem_edgeSet, Sym2.mem_iff] at he
      obtain ⟨hadj, z, hz, rfl | rfl⟩ := he
      · have hzS : z ∈ S := hz
        by_cases hy : y ∈ S
        · have hnotbd : s(z, y) ∉ E_bd := by
            simp [E_bd, sym2_mem_edgeBoundaryFinset_iff, hzS, hy]
          split_ifs
          have hpair : (outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = s(z, y)) =
              {(z, y), (y, z)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, mem_outEdgeBallFinset, Sym2.eq_iff,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨hadj, hz⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨hadj.symm, hy⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hpair, Finset.card_pair]
          intro h
          exact hadj.ne (Prod.mk.inj h).1
        · have hbd : s(z, y) ∈ E_bd := by
            simp [E_bd, sym2_mem_edgeBoundaryFinset_iff, hadj, hzS, hy]
          split_ifs
          have hsing : (outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = s(z, y)) =
              {(z, y)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, mem_outEdgeBallFinset, Sym2.eq_iff,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, ha⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨rfl, rfl⟩
              · exact (hy ha).elim
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨hadj, hz⟩, Or.inl ⟨rfl, rfl⟩⟩
          rw [hsing, Finset.card_singleton]
      · have hzS : z ∈ S := hz
        by_cases hx : x ∈ S
        · have hnotbd : s(x, z) ∉ E_bd := by
            simp [E_bd, sym2_mem_edgeBoundaryFinset_iff, hx, hzS]
          split_ifs
          have hpair : (outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = s(x, z)) =
              {(x, z), (z, x)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, mem_outEdgeBallFinset, Sym2.eq_iff,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨hadj, hx⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨hadj.symm, hz⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hpair, Finset.card_pair]
          intro h
          exact hadj.ne (Prod.mk.inj h).1
        · have hbd : s(x, z) ∈ E_bd := by
            simp [E_bd, sym2_mem_edgeBoundaryFinset_iff, hadj, hx, hzS]
          split_ifs
          have hsing : (outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = s(x, z)) =
              {(z, x)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, mem_outEdgeBallFinset, Sym2.eq_iff,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, ha⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact (hx ha).elim
              · exact ⟨rfl, rfl⟩
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨hadj.symm, hz⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hsing, Finset.card_singleton]
  have hmaps : ∀ p ∈ outEdgeBallFinset G v r, s(p.1, p.2) ∈ E_all := by
    intro ⟨x, y⟩ hp
    simp only [mem_outEdgeBallFinset] at hp
    simp only [E_all, mem_edgeBallFinset, mem_edgeSet, Sym2.mem_iff]
    exact ⟨hp.1, x, hp.2, Or.inl rfl⟩
  have hsum : (outEdgeBallFinset G v r).card =
      ∑ e ∈ E_all, ((outEdgeBallFinset G v r).filter (fun p ↦ s(p.1, p.2) = e)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsum_bd : (∑ e ∈ E_bd, if e ∈ E_bd then (1 : ℕ) else 2) = E_bd.card := by
    rw [Finset.sum_congr rfl (fun e he ↦ by split_ifs; rfl), Finset.sum_const, smul_eq_mul,
      mul_one]
  have hsum_in : (∑ e ∈ E_in, if e ∈ E_bd then (1 : ℕ) else 2) = 2 * E_in.card := by
    rw [Finset.sum_congr rfl (fun e he ↦ by
      have hnot : e ∉ E_bd := Finset.disjoint_right.mp hpart.2 he
      split_ifs
      rfl), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum, Finset.sum_congr rfl hfiber, ← hpart.1, Finset.sum_union hpart.2, hsum_bd, hsum_in,
    hpart.1]
  change E_bd.card + (E_bd.card + 2 * E_in.card) = 2 * E_all.card
  omega

/-- Equation `eq:edgeboundarysubgraph` of Theorem 2:
`|\delta(\mathcal{B}_r(v))| = 2|\mathcal{E}_r(v)| - |\mathcal{E}_r^-(v)|`. -/
theorem card_edgeBoundary_nodeBall [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    ((edgeBoundaryFinset G (nodeBallFinset G v r)).card : ℝ) =
      2 * ((edgeBallFinset G v r).card : ℝ) - ((outEdgeBallFinset G v r).card : ℝ) := by
  have h : (((edgeBoundaryFinset G (nodeBallFinset G v r)).card +
      (outEdgeBallFinset G v r).card : ℕ) : ℝ) =
      ((2 * (edgeBallFinset G v r).card : ℕ) : ℝ) := by
    exact_mod_cast card_edgeBoundary_nodeBall_add_outEdgeBall G v r
  push_cast at h
  linarith

/-- Exact ball conductance formula (`eq:conductanceestimate`): when `0 < |\mathcal{E}_r^-(v)|`,
`\phi_{\mathrm{simp}}(\mathcal{B}_r(v)) = 2 |\mathcal{E}_r(v)| / |\mathcal{E}_r^-(v)| - 1`. -/
theorem simplifiedConductance_nodeBall_eq [DecidableEq V] [DecidableRel G.Adj] {v : V} {r : ℕ}
    (hne : 0 < (outEdgeBallFinset G v r).card) :
    simplifiedConductance G (nodeBallFinset G v r) =
      2 * (((edgeBallFinset G v r).card : ℝ) / ((outEdgeBallFinset G v r).card : ℝ)) - 1 := by
  have hpos : (0 : ℝ) < (outEdgeBallFinset G v r).card := Nat.cast_pos.mpr hne
  rw [simplifiedConductance, ← card_outEdgeBallFinset_eq_vertexVolume, card_edgeBoundary_nodeBall]
  field_simp

end EdgeBoundaryTheorem

/-! ### 3. Transitivity and HyperLogLog Ratio Estimators -/

section TransitivityAndEstimators

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- Global graph transitivity `t(G) = 3 \Delta(G) / w(G)` (Definition 7), where `\Delta(G)` is the
number of triangles and `w(G)` is the number of wedges in `G`. -/
noncomputable def transitivity [DecidableEq V] [DecidableRel G.Adj] : ℝ :=
  3 * ((G.cliqueFinset 3).card : ℝ) / ((graphWedgeFinset G).card : ℝ)

theorem transitivity_def [DecidableEq V] [DecidableRel G.Adj] :
    transitivity G = 3 * ((G.cliqueFinset 3).card : ℝ) / ((graphWedgeFinset G).card : ℝ) :=
  rfl

/-- Ball-subgraph transitivity `t(\mathcal{B}_r(v)) = 3 \Delta_r(v) / w_r(v)`. -/
noncomputable def ballTransitivity [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) : ℝ :=
  3 * ((triangleBallFinset G v r).card : ℝ) / ((wedgeBallFinset G v r).card : ℝ)

theorem ballTransitivity_def [DecidableEq V] [DecidableRel G.Adj] (v : V) (r : ℕ) :
    ballTransitivity G v r =
      3 * ((triangleBallFinset G v r).card : ℝ) / ((wedgeBallFinset G v r).card : ℝ) :=
  rfl

/-- Conductance estimator `\hat{\phi} = (2 \widehat{|\mathcal{E}_r(v)|} -
\widehat{|\mathcal{E}_r^-(v)|}) / \widehat{|\mathcal{E}_r^-(v)|}` (`eq:conductanceestimate`). -/
noncomputable def conductanceEstimator (estEdge estDirEdge : ℝ) : ℝ :=
  (2 * estEdge - estDirEdge) / estDirEdge

theorem conductanceEstimator_def (estEdge estDirEdge : ℝ) :
    conductanceEstimator estEdge estDirEdge = (2 * estEdge - estDirEdge) / estDirEdge :=
  rfl

theorem conductanceEstimator_eq_two_mul_div_sub_one {estEdge estDirEdge : ℝ}
    (hne : estDirEdge ≠ 0) :
    conductanceEstimator estEdge estDirEdge = 2 * (estEdge / estDirEdge) - 1 := by
  rw [conductanceEstimator]
  field_simp

/-- Transitivity estimator `\hat{t}(\mathcal{B}_r(v)) = 3 \hat{\Delta}_r(v) / \hat{w}_r(v)`
(`eq:transitivity_estimator`). -/
noncomputable def transitivityEstimator (estTriangle estWedge : ℝ) : ℝ :=
  3 * estTriangle / estWedge

theorem transitivityEstimator_def (estTriangle estWedge : ℝ) :
    transitivityEstimator estTriangle estWedge = 3 * estTriangle / estWedge :=
  rfl

end TransitivityAndEstimators

end Papers.arxiv_2101_04610
