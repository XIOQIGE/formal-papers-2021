module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2111_04363.Defs

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Restrained Double Roman Domination on Cardinal Products of Graphs

General degree and connectivity bounds and exact values for the restrained double Roman domination
number $\gamma_{rdR}(G \times H)$ on cardinal (tensor/direct) products of graphs in Lean with
standard axioms.

## Main declarations

- **Tensor-product degrees, general bounds, and boundary counterexamples**:
  `neighborFinset_tensorProd`, `degree_tensorProd`, `maxDegree_tensorProd`,
  `ceil_three_mul_card_div_maxDegree_mul_add_one_le_tensorProd`,
  `restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two`,
  `four_le_card_mul_of_tensorProd_connected`,
  `restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two_of_nontrivial`,
  `tensorProd_obs_lower_counterexample`, `tensorProd_obs_upper_counterexample`.
- **Cardinal products with $P_2$ over bipartite graphs, trees, odd-cycle-free graphs, and paths**:
  `pathGraphTwoTensorProdIsoSum`, `nonempty_pathGraph_two_tensorProd_iso_sum_of_isBipartite`,
  `two_le_doubleRomanDominationNumber`, `two_le_restrainedDoubleRomanDominationNumber`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isBipartite`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_lt_of_isBipartite`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isTree`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_forall_isCycle_even`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_pathGraph`.
- **Cardinal products $P_2 \times C_{2n+1}$ (repaired congruence and counterexamples)**:
  `oddCycleCrtEquiv`, `pathGraphTwoTensorProdOddCycleIso`,
  `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle`,
  `pathGraph_two_tensorProd_cycleGraph_three_counterexample`,
  `pathGraph_two_tensorProd_cycleGraph_thirteen_counterexample`.
- **Column-weight structure and discharging on $C_3 \times C_m$**:
  `finCycPrev`, `finCycNext`, `finCycShiftEquiv`, `c3TensorColWeight`, `sum_c3TensorColWeight`,
  `c3TensorColWeight_lembag`, `c3TensorColWeight_L1`, `c3TensorColWeight_L2`,
  `c3TensorColWeight_L3`, `c3TensorColWeight_L4`,
  `restrainedDoubleRomanDominationNumber_cycleGraph_three_tensorProd`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 341–582), where
the cardinal product $G \times H$ is modeled by `G.tensorProd H`:
- Section 4, Observation 4.2 (lines 341–350): degree multiplicativity
  $\Delta(G \times H) = \Delta(G)\Delta(H)$, lower bound
  $\gamma_{rdR}(G \times H) \ge \lceil 3nm / (\Delta(G)\Delta(H) + 1) \rceil$, and connected upper
  bound $\gamma_{rdR}(G \times H) \le 2nm - 2$.
- Section 4, Theorem 4.3 (lines 352–359): $\gamma_{rdR}(P_2 \times T) = 2\gamma_{rdR}(T) <
  \gamma_{rdR}(P_2)\gamma_{rdR}(T)$ for trees $T$ and graphs $G$ without odd cycles.
- Section 4, `` (lines 361–370): exact value of $\gamma_{rdR}(P_2 \times P_n)$ for all
  $n \ge 1$.
- Section 4, Theorem 4.5 (lines 372–385): isomorphism $P_2 \times C_{2n+1} \cong C_{4n+2}$ and
  repaired exact formula for $\gamma_{rdR}(P_2 \times C_{2n+1})$.
- Section 4, `` (lines 439–484) and Theorem 4.7 (lines 486–582): column-weight
  bounds (L1)–(L4) and exact value $\gamma_{rdR}(C_3 \times C_m) = 2m$ for all $m \ge 3$.

## Formalization Notes

- In Section 4, Theorem 4.5 (`arXiv:2111.04363v1`, lines 372–385), the isomorphism
  $P_2 \times C_{2n+1} \cong C_{4n+2}$ is stated correctly, and $\gamma_{rdR}(C_{4n+2}) = 4n + 2$
  holds if and only if $4n + 2 \equiv 0 \pmod{3}$, i.e., $n \equiv 1 \pmod{3}$. The source text
  writes the congruence condition as $n \equiv 0 \pmod{6}$. This fails in both directions: at
  $n = 1$ ($1 \not\equiv 0 \pmod{6}$), $P_2 \times C_3 \cong C_6$ has $\gamma_{rdR} = 6 \ne 8$
  (`pathGraph_two_tensorProd_cycleGraph_three_counterexample`), while at $n = 6$
  ($6 \equiv 0 \pmod{6}$), $P_2 \times C_{13} \cong C_{26}$ has $\gamma_{rdR} = 28 \ne 26$
  (`pathGraph_two_tensorProd_cycleGraph_thirteen_counterexample`). The sharp repaired statement
  uses `n % 3 = 1` (`restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle`).
- In Section 4, Observation 4.2 (`arXiv:2111.04363v1`, lines 341–350), the proof invokes Volkmann's
  lower bound (which requires $\Delta \ge 1$) and the connected upper bound $2|V| - 2$ (which
  requires $|V| \ge 3$). Both hypotheses are made explicit (`1 ≤ G.maxDegree`, `1 ≤ H.maxDegree`
  and `3 ≤ Fintype.card V * Fintype.card W`, or `[Nontrivial (V × W)]` under connectivity), and
  their necessity is witnessed by `tensorProd_obs_lower_counterexample` ($G = \overline{K_2}$,
  $H = C_3$) and `tensorProd_obs_upper_counterexample` ($G = H = P_1$).
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Degree Multiplicativity and General Bounds on Cardinal Products -/

section ObservationBounds

variable {V W : Type*}

/-- The open neighborhood of `(u, w)` in `G.tensorProd H` is the Cartesian product of the open
neighborhoods of `u` in `G` and `w` in `H`. -/
theorem neighborFinset_tensorProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] (u : V) (w : W) :
    (G.tensorProd H).neighborFinset (u, w) = G.neighborFinset u ×ˢ H.neighborFinset w := by
  ext ⟨x, y⟩
  simp [SimpleGraph.mem_neighborFinset]

/-- Vertex degrees multiply under the cardinal (tensor) product:
$\deg_{G \times H}(u, w) = \deg_G(u) \cdot \deg_H(w)$. -/
@[simp]
theorem degree_tensorProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] (u : V) (w : W) :
    (G.tensorProd H).degree (u, w) = G.degree u * H.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_tensorProd, Finset.card_product,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]

/-- Maximum degrees multiply under the cardinal (tensor) product:
$\Delta(G \times H) = \Delta(G) \cdot \Delta(H)$. -/
@[simp]
theorem maxDegree_tensorProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).maxDegree = G.maxDegree * H.maxDegree := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun ⟨u, w⟩ ↦ ?_
    rw [degree_tensorProd]
    exact Nat.mul_le_mul (G.degree_le_maxDegree u) (H.degree_le_maxDegree w)
  · cases isEmpty_or_nonempty V
    · simp
    · cases isEmpty_or_nonempty W
      · simp
      · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
        obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
        rw [hu, hw, ← degree_tensorProd (G := G) (H := H)]
        exact (G.tensorProd H).degree_le_maxDegree (u, w)

/-- Maximum-degree lower bound on $\gamma_{dR}(G \times H)$ when $\Delta(G) \ge 1$ and
$\Delta(H) \ge 1$. -/
theorem ceil_three_mul_card_div_maxDegree_mul_add_one_le_doubleRomanDominationNumber_tensorProd
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hΔG : 1 ≤ G.maxDegree) (hΔH : 1 ≤ H.maxDegree) :
    ⌈(3 * (Fintype.card V * Fintype.card W) : ℚ) / (G.maxDegree * H.maxDegree + 1 : ℚ)⌉₊ ≤
      doubleRomanDominationNumber (G.tensorProd H) := by
  have hΔ : 1 ≤ (G.tensorProd H).maxDegree := by
    rw [maxDegree_tensorProd]
    exact Nat.mul_pos hΔG hΔH
  have hle := ceil_three_mul_card_div_maxDegree_add_one_le_doubleRomanDominationNumber
    (G.tensorProd H) hΔ
  rwa [Fintype.card_prod, maxDegree_tensorProd, Nat.cast_mul, Nat.cast_mul] at hle

/-- Maximum-degree lower bound on $\gamma_{rdR}(G \times H)$: for finite graphs `G` and `H` with
$\Delta(G) \ge 1$ and $\Delta(H) \ge 1$,
$\lceil 3|V||W| / (\Delta(G)\Delta(H) + 1) \rceil \le \gamma_{rdR}(G \times H)$. -/
theorem ceil_three_mul_card_div_maxDegree_mul_add_one_le_tensorProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hΔG : 1 ≤ G.maxDegree) (hΔH : 1 ≤ H.maxDegree) :
    ⌈(3 * (Fintype.card V * Fintype.card W) : ℚ) / (G.maxDegree * H.maxDegree + 1 : ℚ)⌉₊ ≤
      restrainedDoubleRomanDominationNumber (G.tensorProd H) :=
  (ceil_three_mul_card_div_maxDegree_mul_add_one_le_doubleRomanDominationNumber_tensorProd
    hΔG hΔH).trans
    (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber (G.tensorProd H))

/-- Connected upper bound on $\gamma_{rdR}(G \times H)$: if `G.tensorProd H` is connected and has
at least `3` vertices, then $\gamma_{rdR}(G \times H) \le 2|V||W| - 2$. -/
theorem restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two [Fintype V]
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (hconn : (G.tensorProd H).Connected)
    (hcard : 3 ≤ Fintype.card V * Fintype.card W) :
    restrainedDoubleRomanDominationNumber (G.tensorProd H) ≤
      2 * (Fintype.card V * Fintype.card W) - 2 := by
  have hle := restrainedDoubleRomanDominationNumber_le_two_mul_card_sub_two hconn
    (by rwa [Fintype.card_prod])
  rwa [Fintype.card_prod] at hle

/-- Every connected cardinal product `G.tensorProd H` on a nontrivial vertex type `V × W` has
`|V| ≥ 2` and `|W| ≥ 2`, hence `4 ≤ |V| * |W|`. -/
theorem four_le_card_mul_of_tensorProd_connected [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hconn : (G.tensorProd H).Connected) [Nontrivial (V × W)] :
    4 ≤ Fintype.card V * Fintype.card W := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (V × W)
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hadj _ =>
    obtain ⟨haG, haH⟩ := SimpleGraph.tensorProd_adj.mp hadj
    have hV : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨x.1, z.1, haG.ne⟩
    have hW : 2 ≤ Fintype.card W :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨x.2, z.2, haH.ne⟩
    exact Nat.mul_le_mul hV hW

/-- Connected upper bound on $\gamma_{rdR}(G \times H)$ for any nontrivial vertex product `V × W`:
connectivity of `G.tensorProd H` forces $|V||W| \ge 4$, hence
$\gamma_{rdR}(G \times H) \le 2|V||W| - 2$. -/
theorem restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two_of_nontrivial
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconn : (G.tensorProd H).Connected) [Nontrivial (V × W)] :
    restrainedDoubleRomanDominationNumber (G.tensorProd H) ≤
      2 * (Fintype.card V * Fintype.card W) - 2 :=
  restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two hconn
    (Nat.le_trans (by decide : 3 ≤ 4) (four_le_card_mul_of_tensorProd_connected hconn))

/-- Counterexample showing necessity of $\Delta(G) \ge 1$ in the cardinal-product lower bound:
for $G = \bot$ on `Fin 2` and $H = C_3$, $\gamma_{rdR}(G \times H) = 12$ whereas
$\lceil 3 \cdot (2 \cdot 3) / (\Delta(G)\Delta(H) + 1) \rceil = 18$. -/
theorem tensorProd_obs_lower_counterexample :
    restrainedDoubleRomanDominationNumber
      ((⊥ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.cycleGraph 3)) = 12 ∧
    ⌈(3 * (Fintype.card (Fin 2) * Fintype.card (Fin 3)) : ℚ) /
      ((⊥ : SimpleGraph (Fin 2)).maxDegree * (SimpleGraph.cycleGraph 3).maxDegree + 1 : ℚ)⌉₊ = 18 ∧
    ¬ (⌈(3 * (Fintype.card (Fin 2) * Fintype.card (Fin 3)) : ℚ) /
        ((⊥ : SimpleGraph (Fin 2)).maxDegree *
          (SimpleGraph.cycleGraph 3).maxDegree + 1 : ℚ)⌉₊ ≤
      restrainedDoubleRomanDominationNumber
        ((⊥ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.cycleGraph 3))) := by
  have hval : restrainedDoubleRomanDominationNumber
      ((⊥ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.cycleGraph 3)) = 12 := by
    rw [SimpleGraph.bot_tensorProd, restrainedDoubleRomanDominationNumber_bot]
    decide
  have hceil : ⌈(3 * (Fintype.card (Fin 2) * Fintype.card (Fin 3)) : ℚ) /
      ((⊥ : SimpleGraph (Fin 2)).maxDegree *
        (SimpleGraph.cycleGraph 3).maxDegree + 1 : ℚ)⌉₊ = 18 := by
    rw [SimpleGraph.maxDegree_bot_eq_zero]
    norm_num
  exact ⟨hval, hceil, by omega⟩

/-- Counterexample showing necessity of $|V||W| \ge 3$ (or nontriviality) in the connected
cardinal-product upper bound: for $G = P_1$ and $H = P_1$, `G.tensorProd H` is connected and
$\gamma_{rdR}(P_1 \times P_1) = 2$, whereas $2 \cdot (1 \cdot 1) - 2 = 0$. -/
theorem tensorProd_obs_upper_counterexample :
    ((SimpleGraph.pathGraph 1).tensorProd (SimpleGraph.pathGraph 1)).Connected ∧
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 1).tensorProd (SimpleGraph.pathGraph 1)) = 2 ∧
    ¬ (restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph 1).tensorProd (SimpleGraph.pathGraph 1)) ≤
      2 * (Fintype.card (Fin 1) * Fintype.card (Fin 1)) - 2) := by
  have hconn : ((SimpleGraph.pathGraph 1).tensorProd (SimpleGraph.pathGraph 1)).Connected :=
    SimpleGraph.Connected.of_subsingleton
  have hval : restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 1).tensorProd (SimpleGraph.pathGraph 1)) = 2 := by
    rw [restrainedDoubleRomanDominationNumber_of_subsingleton]
    decide
  exact ⟨hconn, hval, by rw [hval]; decide⟩

end ObservationBounds

/-! ### 2. Cardinal Products $P_2 \times G$ for Bipartite Graphs, Trees, and Paths -/

section BipartiteAndPathProducts

variable {V : Type*}

private lemma fin_two_add_one_ne (x : Fin 2) : x + 1 ≠ x := by
  fin_cases x <;> decide

private lemma fin_two_add_one_eq_of_ne {i x : Fin 2} (h : i ≠ x) : x + 1 = i := by
  fin_cases i <;> fin_cases x <;> simp_all

private lemma fin_two_ne_iff_eq_add_one {x y : Fin 2} : x ≠ y ↔ x = y + 1 := by
  fin_cases x <;> fin_cases y <;> decide

/-- Explicit graph isomorphism `(SimpleGraph.pathGraph 2).tensorProd G ≃g G ⊕g G` induced by a
`2`-coloring `c : G.Coloring (Fin 2)`: the two disjoint copies of `G` are `{(c v, v) | v}` and
`{(c v + 1, v) | v}`. -/
def pathGraphTwoTensorProdIsoSum {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    (SimpleGraph.pathGraph 2).tensorProd G ≃g G ⊕g G where
  toFun p := if p.1 = c p.2 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun v ↦ (c v, v)) (fun v ↦ (c v + 1, v)) s
  left_inv := fun ⟨i, v⟩ ↦ by
    dsimp
    split_ifs with h
    · exact Prod.ext h.symm rfl
    · exact Prod.ext (fin_two_add_one_eq_of_ne h) rfl
  right_inv := fun s ↦ by
    cases s with
    | inl v => simp
    | inr v => simp
  map_rel_iff' := by
    intro ⟨i, u⟩ ⟨j, v⟩
    simp only [Equiv.coe_fn_mk, SimpleGraph.tensorProd_adj, SimpleGraph.pathGraph_two_eq_top,
      SimpleGraph.top_adj]
    split_ifs with hiu hjv hjv
    · simp only [SimpleGraph.sum_adj_inl]
      exact ⟨fun h ↦ ⟨hiu.trans_ne (hjv.symm ▸ c.valid h), h⟩, fun h ↦ h.2⟩
    · simp only [SimpleGraph.sum_adj, false_iff, not_and]
      intro hij hadj
      have hcv : c u ≠ c v := c.valid hadj
      have hjeq : j = c v + 1 := (fin_two_add_one_eq_of_ne hjv).symm
      exact hij (hiu.trans ((fin_two_ne_iff_eq_add_one.mp hcv).trans hjeq.symm))
    · simp only [SimpleGraph.sum_adj, false_iff, not_and]
      intro hij hadj
      have hcv : c v ≠ c u := c.valid hadj.symm
      have hieq : i = c u + 1 := (fin_two_add_one_eq_of_ne hiu).symm
      exact hij (hieq.trans (fin_two_ne_iff_eq_add_one.mp hcv).symm |>.trans hjv.symm)
    · simp only [SimpleGraph.sum_adj_inr]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      rw [(fin_two_add_one_eq_of_ne hiu).symm, (fin_two_add_one_eq_of_ne hjv).symm]
      exact fun heq ↦ c.valid h (add_right_cancel heq)

/-- For every bipartite graph `G`, `(SimpleGraph.pathGraph 2).tensorProd G` is isomorphic to the
disjoint sum `G ⊕g G` of two copies of `G`. -/
theorem nonempty_pathGraph_two_tensorProd_iso_sum_of_isBipartite {G : SimpleGraph V}
    (hG : G.IsBipartite) : Nonempty ((SimpleGraph.pathGraph 2).tensorProd G ≃g G ⊕g G) :=
  let ⟨c⟩ := hG
  ⟨pathGraphTwoTensorProdIsoSum c⟩

/-- Every finite graph on a nonempty vertex type satisfies `2 ≤ doubleRomanDominationNumber G`. -/
theorem two_le_doubleRomanDominationNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 ≤ doubleRomanDominationNumber G := by
  rw [le_doubleRomanDominationNumber_iff]
  intro f hf
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hex : ∃ u : V, 2 ≤ f u := by
    by_cases hv2 : 2 ≤ f v₀
    · exact ⟨v₀, hv2⟩
    · rcases (by omega : f v₀ = 0 ∨ f v₀ = 1) with hv0 | hv1
      · rcases hf.zero_dom hv0 with ⟨u₁, _, _, _, _, hu₁, _⟩ | ⟨u, _, hu⟩
        · exact ⟨u₁, by omega⟩
        · exact ⟨u, by omega⟩
      · obtain ⟨u, _, hu⟩ := hf.one_dom hv1
        exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hex
  exact hu.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))

/-- Every finite graph on a nonempty vertex type satisfies
`2 ≤ restrainedDoubleRomanDominationNumber G`. -/
theorem two_le_restrainedDoubleRomanDominationNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 ≤ restrainedDoubleRomanDominationNumber G :=
  (two_le_doubleRomanDominationNumber G).trans
    (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber G)

/-- For any finite bipartite graph `G`, $\gamma_{dR}(P_2 \times G) = 2\gamma_{dR}(G)$. -/
theorem doubleRomanDominationNumber_pathGraph_two_tensorProd_of_isBipartite [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    doubleRomanDominationNumber ((SimpleGraph.pathGraph 2).tensorProd G) =
      2 * doubleRomanDominationNumber G := by
  obtain ⟨e⟩ := nonempty_pathGraph_two_tensorProd_iso_sum_of_isBipartite hG
  rw [doubleRomanDominationNumber_congr e, doubleRomanDominationNumber_sum, two_mul]

/-- For any finite bipartite graph `G`, $\gamma_{rdR}(P_2 \times G) = 2\gamma_{rdR}(G)$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isBipartite [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    restrainedDoubleRomanDominationNumber ((SimpleGraph.pathGraph 2).tensorProd G) =
      2 * restrainedDoubleRomanDominationNumber G := by
  obtain ⟨e⟩ := nonempty_pathGraph_two_tensorProd_iso_sum_of_isBipartite hG
  rw [restrainedDoubleRomanDominationNumber_congr e, restrainedDoubleRomanDominationNumber_sum,
    two_mul]

/-- For any nonempty finite bipartite graph `G`,
$2\gamma_{rdR}(G) < \gamma_{rdR}(P_2) \cdot \gamma_{rdR}(G)$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_lt_of_isBipartite
    [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 * restrainedDoubleRomanDominationNumber G <
      restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 2) *
        restrainedDoubleRomanDominationNumber G := by
  rw [restrainedDoubleRomanDominationNumber_pathGraph_two]
  have hpos := two_le_restrainedDoubleRomanDominationNumber G
  omega

/-- For any finite tree `T`,
$\gamma_{rdR}(P_2 \times T) = 2\gamma_{rdR}(T) < \gamma_{rdR}(P_2) \cdot \gamma_{rdR}(T)$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    restrainedDoubleRomanDominationNumber ((SimpleGraph.pathGraph 2).tensorProd T) =
      2 * restrainedDoubleRomanDominationNumber T ∧
    2 * restrainedDoubleRomanDominationNumber T <
      restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 2) *
        restrainedDoubleRomanDominationNumber T := by
  have : Nonempty V := hT.connected.nonempty
  exact ⟨restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isBipartite
      hT.isBipartite,
    restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_lt_of_isBipartite T⟩

/-- For any nonempty finite graph `G` without odd cycles,
$\gamma_{rdR}(P_2 \times G) = 2\gamma_{rdR}(G) < \gamma_{rdR}(P_2) \cdot \gamma_{rdR}(G)$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_forall_isCycle_even
    [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → Even c.length) :
    restrainedDoubleRomanDominationNumber ((SimpleGraph.pathGraph 2).tensorProd G) =
      2 * restrainedDoubleRomanDominationNumber G ∧
    2 * restrainedDoubleRomanDominationNumber G <
      restrainedDoubleRomanDominationNumber (SimpleGraph.pathGraph 2) *
        restrainedDoubleRomanDominationNumber G :=
  ⟨restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isBipartite
      (SimpleGraph.isBipartite_iff_forall_isCycle_even.mpr hG),
    restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_lt_of_isBipartite G⟩

/-- Exact restrained double Roman domination number of $P_2 \times P_n$ for every $n \ge 1$:
$\gamma_{rdR}(P_2 \times P_n) = 2n + 4$ for $n \ge 4$ and $2n + 2$ for $1 \le n \le 3$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_pathGraph {n : ℕ}
    (hn : 1 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.pathGraph n)) =
        if 4 ≤ n then 2 * n + 4 else 2 * n + 2 := by
  have hT : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  rw [(restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isTree hT).1]
  split_ifs with h4
  · rw [restrainedDoubleRomanDominationNumber_pathGraph n h4]
    omega
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl <;> simp

end BipartiteAndPathProducts

/-! ### 3. Cardinal Products $P_2 \times C_{2n+1}$: Repaired Formula and Counterexamples -/

section OddCycleProduct

/-- Chinese Remainder bijection `Fin (4 * n + 2) ≃ Fin 2 × Fin (2 * n + 1)` ($n \ge 1$) sending
`k` to `(k mod 2, k mod (2n + 1))`. -/
def oddCycleCrtEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin (4 * n + 2) ≃ Fin 2 × Fin (2 * n + 1) where
  toFun k := (⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩, ⟨k.1 % (2 * n + 1), Nat.mod_lt _ (by omega)⟩)
  invFun p :=
    ⟨if p.2.1 % 2 = p.1.1 then p.2.1 else p.2.1 + (2 * n + 1), by
      have := p.2.2
      split_ifs <;> omega⟩
  left_inv k := by
    ext
    simp only
    by_cases hk : k.1 < 2 * n + 1
    · simp [Nat.mod_eq_of_lt hk]
    · have hm : k.1 - (2 * n + 1) < 2 * n + 1 := by omega
      have hkeq : k.1 = (k.1 - (2 * n + 1)) + (2 * n + 1) := by omega
      have hmod : k.1 % (2 * n + 1) = k.1 - (2 * n + 1) := by
        conv_lhs => rw [hkeq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      simp only [hmod]
      split_ifs with hpar <;> omega
  right_inv := fun ⟨a, b⟩ ↦ by
    have ha : a.1 < 2 := a.2
    have hb : b.1 < 2 * n + 1 := b.2
    ext <;> dsimp
    · split_ifs with h
      · exact h
      · omega
    · split_ifs with h
      · exact Nat.mod_eq_of_lt hb
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma oddCycleCrtEquiv_add_one {n : ℕ} (hn : 1 ≤ n) (u : Fin (4 * n + 2)) :
    have : NeZero (4 * n + 2) := ⟨by omega⟩
    have : NeZero (2 * n + 1) := ⟨by omega⟩
    oddCycleCrtEquiv hn (u + 1) =
      ((oddCycleCrtEquiv hn u).1 + 1, (oddCycleCrtEquiv hn u).2 + 1) := by
  have : NeZero (4 * n + 2) := ⟨by omega⟩
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hu1 : (u + 1).1 = (u.1 + 1) % (4 * n + 2) := by
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * n + 2)]
  have hdvd2 : 2 ∣ 4 * n + 2 := ⟨2 * n + 1, by omega⟩
  have hdvdN : 2 * n + 1 ∣ 4 * n + 2 := ⟨2, by omega⟩
  ext
  · dsimp [oddCycleCrtEquiv]
    rw [hu1, Nat.mod_mod_of_dvd _ hdvd2, Fin.val_add, Fin.val_one]
    dsimp
    exact (Nat.mod_add_mod u.1 2 1).symm
  · dsimp [oddCycleCrtEquiv]
    rw [hu1, Nat.mod_mod_of_dvd _ hdvdN, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
    dsimp
    exact (Nat.mod_add_mod u.1 (2 * n + 1) 1).symm

/-- Explicit graph isomorphism
`(SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph (2 * n + 1)) ≃g
  SimpleGraph.cycleGraph (4 * n + 2)` for every $n \ge 1$, constructed via the Chinese Remainder
bijection `k ↦ (k mod 2, k mod (2n + 1))`. -/
def pathGraphTwoTensorProdOddCycleIso {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph (2 * n + 1)) ≃g
      SimpleGraph.cycleGraph (4 * n + 2) where
  toEquiv := (oddCycleCrtEquiv hn).symm
  map_rel_iff' := by
    have : NeZero (4 * n + 2) := ⟨by omega⟩
    have : NeZero (2 * n + 1) := ⟨by omega⟩
    intro x y
    let u := (oddCycleCrtEquiv hn).symm x
    let v := (oddCycleCrtEquiv hn).symm y
    have hx : x = oddCycleCrtEquiv hn u := ((oddCycleCrtEquiv hn).apply_symm_apply x).symm
    have hy : y = oddCycleCrtEquiv hn v := ((oddCycleCrtEquiv hn).apply_symm_apply y).symm
    change (SimpleGraph.cycleGraph (4 * n + 2)).Adj u v ↔
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph (2 * n + 1))).Adj x y
    rw [hx, hy]
    simp only [SimpleGraph.tensorProd_adj, SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj]
    constructor
    · intro hadj
      have hstep : ∀ w : Fin (4 * n + 2),
          (oddCycleCrtEquiv hn w).1 ≠ (oddCycleCrtEquiv hn (w + 1)).1 ∧
            (SimpleGraph.cycleGraph (2 * n + 1)).Adj (oddCycleCrtEquiv hn w).2
              (oddCycleCrtEquiv hn (w + 1)).2 := fun w ↦ by
        rw [oddCycleCrtEquiv_add_one hn w]
        exact ⟨(fin_two_add_one_ne _).symm, TauCeti.cycleGraph_adj_add_one (by omega) _⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hv | hu
      · rw [hv]
        exact hstep u
      · rw [hu]
        obtain ⟨h1, h2⟩ := hstep v
        exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨hpar, hcyc⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with hb | hb
      · have hphi : oddCycleCrtEquiv hn v = oddCycleCrtEquiv hn (u + 1) := by
          rw [oddCycleCrtEquiv_add_one hn u]
          exact Prod.ext (fin_two_ne_iff_eq_add_one.mp hpar.symm) hb
        rw [(oddCycleCrtEquiv hn).injective hphi]
        exact TauCeti.cycleGraph_adj_add_one (by omega) u
      · have hphi : oddCycleCrtEquiv hn u = oddCycleCrtEquiv hn (v + 1) := by
          rw [oddCycleCrtEquiv_add_one hn v]
          exact Prod.ext (fin_two_ne_iff_eq_add_one.mp hpar) hb
        rw [(oddCycleCrtEquiv hn).injective hphi]
        exact (TauCeti.cycleGraph_adj_add_one (by omega) v).symm

/-- Repaired exact formula for $\gamma_{rdR}(P_2 \times C_{2n+1})$ ($n \ge 1$): since
$P_2 \times C_{2n+1} \cong C_{4n+2}$ and $4n + 2 \equiv 0 \pmod{3} \iff n \equiv 1 \pmod{3}$,
$\gamma_{rdR}(P_2 \times C_{2n+1}) = 4n + 2$ when $n \equiv 1 \pmod{3}$ and $4n + 4$ otherwise. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle {n : ℕ}
    (hn : 1 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph (2 * n + 1))) =
        if n % 3 = 1 then 4 * n + 2 else 4 * n + 4 := by
  rw [restrainedDoubleRomanDominationNumber_congr (pathGraphTwoTensorProdOddCycleIso hn),
    restrainedDoubleRomanDominationNumber_cycleGraph (4 * n + 2) (by omega)]
  have hmod : (4 * n + 2) % 3 = 0 ↔ n % 3 = 1 := by omega
  simp [hmod]

/-- Counterexample at $n = 1$ refuting the $n \equiv 0 \pmod{6}$ condition: $1 \not\equiv 0
\pmod{6}$, yet $\gamma_{rdR}(P_2 \times C_3) = 6 \ne 4 \cdot 1 + 4$. -/
theorem pathGraph_two_tensorProd_cycleGraph_three_counterexample :
    1 % 6 ≠ 0 ∧
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph 3)) = 6 ∧
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph 3)) ≠ 4 * 1 + 4 := by
  have h := restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle
    (n := 1) (by decide)
  norm_num at h
  exact ⟨by decide, h, by rw [h]; decide⟩

/-- Counterexample at $n = 6$ refuting the $n \equiv 0 \pmod{6}$ condition: $6 \equiv 0 \pmod{6}$,
yet $\gamma_{rdR}(P_2 \times C_{13}) = 28 \ne 4 \cdot 6 + 2$. -/
theorem pathGraph_two_tensorProd_cycleGraph_thirteen_counterexample :
    6 % 6 = 0 ∧
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph 13)) = 28 ∧
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).tensorProd (SimpleGraph.cycleGraph 13)) ≠ 4 * 6 + 2 := by
  have h := restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle
    (n := 6) (by decide)
  norm_num at h
  exact ⟨by decide, h, by rw [h]; decide⟩

end OddCycleProduct

/-! ### 4. Column-Weight Lemma and Exact Value $\gamma_{rdR}(C_3 \times C_m) = 2m$ -/

section CycleThreeProduct

/-- Cyclic predecessor `(j - 1) mod m` on `Fin m`. -/
def finCycPrev {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.1 + m - 1) % m, Nat.mod_lt _ j.pos⟩

/-- Unfolding equation for `finCycPrev`. -/
lemma finCycPrev_def {m : ℕ} (j : Fin m) :
    finCycPrev j = ⟨(j.1 + m - 1) % m, Nat.mod_lt _ j.pos⟩ := rfl

/-- Underlying natural value of `finCycPrev j`. -/
@[simp, grind =]
lemma val_finCycPrev {m : ℕ} (j : Fin m) : (finCycPrev j).1 = (j.1 + m - 1) % m := rfl

/-- Cyclic successor `(j + 1) mod m` on `Fin m`. -/
def finCycNext {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩

/-- Unfolding equation for `finCycNext`. -/
lemma finCycNext_def {m : ℕ} (j : Fin m) :
    finCycNext j = ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩ := rfl

/-- Underlying natural value of `finCycNext j`. -/
@[simp, grind =]
lemma val_finCycNext {m : ℕ} (j : Fin m) : (finCycNext j).1 = (j.1 + 1) % m := rfl

/-- `finCycPrev` is the left inverse of `finCycNext`. -/
@[simp]
lemma finCycPrev_finCycNext {m : ℕ} (j : Fin m) : finCycPrev (finCycNext j) = j := by
  have hj : j.1 < m := j.2
  ext
  simp only [val_finCycPrev, val_finCycNext]
  by_cases hlt : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + m - 1 = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have heq : j.1 + 1 = m := by omega
    rw [heq, Nat.mod_self, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `finCycNext` is the right inverse of `finCycPrev`. -/
@[simp]
lemma finCycNext_finCycPrev {m : ℕ} (j : Fin m) : finCycNext (finCycPrev j) = j := by
  have hj : j.1 < m := j.2
  have hm0 : 0 < m := j.pos
  ext
  simp only [val_finCycNext, val_finCycPrev]
  by_cases h0 : j.1 = 0
  · have hp : (j.1 + m - 1) % m = m - 1 := by
      rw [h0, show 0 + m - 1 = m - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hp, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
  · have hp : (j.1 + m - 1) % m = j.1 - 1 := by
      rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hp, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]

/-- Cyclic shift bijection on `Fin m` sending `j` to `finCycNext j`. -/
def finCycShiftEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := finCycNext
  invFun := finCycPrev
  left_inv := finCycPrev_finCycNext
  right_inv := finCycNext_finCycPrev

/-- When `2 ≤ m`, `finCycNext j` coincides with `j + 1` in `Fin m`. -/
lemma finCycNext_eq_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    finCycNext j = j + 1 := by
  ext
  rw [val_finCycNext, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- When `2 ≤ m`, `finCycPrev j` coincides with `j - 1` in `Fin m`. -/
lemma finCycPrev_eq_sub_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    finCycPrev j = j - 1 := by
  calc finCycPrev j = finCycPrev (finCycNext (j - 1)) := by
        rw [finCycNext_eq_add_one hm, sub_add_cancel]
    _ = j - 1 := finCycPrev_finCycNext (j - 1)

private lemma finCycPrev_ne_finCycNext {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    finCycPrev j ≠ finCycNext j := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [val_finCycPrev, val_finCycNext] at hval
  have hj : j.1 < m := j.2
  by_cases h0 : j.1 = 0
  · rw [h0, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    omega
  · rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hlast : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hval
      omega
    · rw [show j.1 + 1 = m by omega, Nat.mod_self] at hval
      omega

private lemma cycleGraph_adj_iff_prev_or_next {m : ℕ} (hm : 3 ≤ m) (j u : Fin m) :
    (SimpleGraph.cycleGraph m).Adj j u ↔ u = finCycPrev j ∨ u = finCycNext j := by
  have : NeZero m := ⟨by omega⟩
  rw [finCycPrev_eq_sub_one (by omega), finCycNext_eq_add_one (by omega)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | hprev
    · exact Or.inr rfl
    · exact Or.inl (eq_sub_of_add_eq hprev.symm)
  · rcases h with rfl | rfl
    · simpa using (TauCeti.cycleGraph_adj_add_one hm (j - 1)).symm
    · exact TauCeti.cycleGraph_adj_add_one hm j

/-- Weight $f_j = f(0, j) + f(1, j) + f(2, j)$ of column `j` in `Fin 3 × Fin m`. -/
def c3TensorColWeight {m : ℕ} (f : Fin 3 × Fin m → ℕ) (j : Fin m) : ℕ :=
  f (0, j) + f (1, j) + f (2, j)

/-- Unfolding equation for `c3TensorColWeight`. -/
lemma c3TensorColWeight_def {m : ℕ} (f : Fin 3 × Fin m → ℕ) (j : Fin m) :
    c3TensorColWeight f j = f (0, j) + f (1, j) + f (2, j) := rfl

/-- Evaluation of `c3TensorColWeight` as a `Fin 3` sum. -/
lemma c3TensorColWeight_eq_sum {m : ℕ} (f : Fin 3 × Fin m → ℕ) (j : Fin m) :
    c3TensorColWeight f j = ∑ i : Fin 3, f (i, j) := by
  rw [Fin.sum_univ_three]
  rfl

/-- Summing `c3TensorColWeight f j` over all columns `j : Fin m` recovers `drdWeight f`. -/
@[simp]
theorem sum_c3TensorColWeight {m : ℕ} (f : Fin 3 × Fin m → ℕ) :
    ∑ j : Fin m, c3TensorColWeight f j = drdWeight f := by
  simp_rw [c3TensorColWeight_eq_sum]
  rw [Finset.sum_comm, drdWeight_def, Fintype.sum_prod_type]

private lemma fin_three_eq_or_eq_of_ne {i i₁ i₂ k : Fin 3}
    (h01 : i ≠ i₁) (h02 : i ≠ i₂) (h12 : i₁ ≠ i₂) (hk : k ≠ i) : k = i₁ ∨ k = i₂ := by
  omega

private lemma two_sub_le_c3_neighbors_sub_one {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f)
    (i i₁ i₂ : Fin 3) (h01 : i ≠ i₁) (h02 : i ≠ i₂) (h12 : i₁ ≠ i₂) (j : Fin m) :
    2 - f (i, j) ≤
      (f (i₁, finCycPrev j) - 1) + (f (i₁, finCycNext j) - 1) +
        (f (i₂, finCycPrev j) - 1) + (f (i₂, finCycNext j) - 1) := by
  let p := finCycPrev j
  let q := finCycNext j
  have hpq : p ≠ q := finCycPrev_ne_finCycNext hm j
  let N : Finset (Fin 3 × Fin m) := {(i₁, p), (i₁, q), (i₂, p), (i₂, q)}
  have hsumN : ∑ u ∈ N, (f u - 1) =
      (f (i₁, p) - 1) + (f (i₁, q) - 1) + (f (i₂, p) - 1) + (f (i₂, q) - 1) := by
    have hm1 : (i₁, p) ∉ ({(i₁, q), (i₂, p), (i₂, q)} : Finset (Fin 3 × Fin m)) := by
      simp [hpq, h12]
    have hm2 : (i₁, q) ∉ ({(i₂, p), (i₂, q)} : Finset (Fin 3 × Fin m)) := by
      simp [h12]
    have hm3 : (i₂, p) ∉ ({(i₂, q)} : Finset (Fin 3 × Fin m)) := by
      simp [hpq]
    dsimp [N]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    omega
  have hmemN : ∀ u : Fin 3 × Fin m,
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)).Adj (i, j) u → u ∈ N := by
    rintro ⟨k, c⟩ hadj
    rw [SimpleGraph.tensorProd_adj, SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj,
      cycleGraph_adj_iff_prev_or_next hm] at hadj
    obtain ⟨hk, hc⟩ := hadj
    have hk_or : k = i₁ ∨ k = i₂ := fin_three_eq_or_eq_of_ne h01 h02 h12 hk.symm
    dsimp [N, p, q]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk_or with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  rw [← hsumN]
  by_cases h2 : 2 ≤ f (i, j)
  · omega
  · rcases (by omega : f (i, j) = 0 ∨ f (i, j) = 1) with hv0 | hv1
    · rw [hv0]
      rcases hf.zero_dom hv0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, ha, hu⟩
      · have hsub : ({u₁, u₂} : Finset (Fin 3 × Fin m)) ⊆ N := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hmemN _ ha₁
          · exact hmemN _ ha₂
        have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ f w - 1) hsub
        rw [Finset.sum_pair hne, hu₁, hu₂] at hle
        omega
      · have hle := Finset.single_le_sum (f := fun w ↦ f w - 1) (fun _ _ ↦ Nat.zero_le _)
          (hmemN u ha)
        omega
    · rw [hv1]
      obtain ⟨u, ha, hu⟩ := hf.one_dom hv1
      have hle := Finset.single_le_sum (f := fun w ↦ f w - 1) (fun _ _ ↦ Nat.zero_le _)
        (hmemN u ha)
      omega

/-- Combined column-weight bounds (L1)–(L4) for any RDRD-function on $C_3 \times C_m$
($m \ge 3$). -/
theorem c3TensorColWeight_lembag {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f) (j : Fin m) :
    (c3TensorColWeight f j = 0 →
        6 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j)) ∧
      (c3TensorColWeight f j = 1 →
        5 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j)) ∧
      (c3TensorColWeight f j = 3 →
        3 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j)) ∧
      (4 ≤ c3TensorColWeight f j → c3TensorColWeight f j ≤ 5 →
        2 ≤ c3TensorColWeight f (finCycPrev j) ∨ 2 ≤ c3TensorColWeight f (finCycNext j)) := by
  have h0 := two_sub_le_c3_neighbors_sub_one hm hf.1 0 1 2 (by decide) (by decide) (by decide) j
  have h1 := two_sub_le_c3_neighbors_sub_one hm hf.1 1 0 2 (by decide) (by decide) (by decide) j
  have h2 := two_sub_le_c3_neighbors_sub_one hm hf.1 2 0 1 (by decide) (by decide) (by decide) j
  have hb0 := hf.le_three (0, j)
  have hb1 := hf.le_three (1, j)
  have hb2 := hf.le_three (2, j)
  have ha0 := hf.le_three (0, finCycPrev j)
  have ha1 := hf.le_three (1, finCycPrev j)
  have ha2 := hf.le_three (2, finCycPrev j)
  have hc0 := hf.le_three (0, finCycNext j)
  have hc1 := hf.le_three (1, finCycNext j)
  have hc2 := hf.le_three (2, finCycNext j)
  simp only [c3TensorColWeight_def]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Column-weight property (L1) on $C_3 \times C_m$ ($m \ge 3$): if column `j` has weight `0`
under an RDRD-function `f`, then its two neighboring columns have combined weight at least `6`. -/
theorem c3TensorColWeight_L1 {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f)
    (j : Fin m) (hj : c3TensorColWeight f j = 0) :
    6 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j) :=
  (c3TensorColWeight_lembag hm hf j).1 hj

/-- Column-weight property (L2) on $C_3 \times C_m$ ($m \ge 3$): if column `j` has weight `1`
under an RDRD-function `f`, then its two neighboring columns have combined weight at least `5`. -/
theorem c3TensorColWeight_L2 {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f)
    (j : Fin m) (hj : c3TensorColWeight f j = 1) :
    5 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j) :=
  (c3TensorColWeight_lembag hm hf j).2.1 hj

/-- Column-weight property (L3) on $C_3 \times C_m$ ($m \ge 3$): if column `j` has weight `3`
under an RDRD-function `f`, then its two neighboring columns have combined weight at least `3`. -/
theorem c3TensorColWeight_L3 {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f)
    (j : Fin m) (hj : c3TensorColWeight f j = 3) :
    3 ≤ c3TensorColWeight f (finCycPrev j) + c3TensorColWeight f (finCycNext j) :=
  (c3TensorColWeight_lembag hm hf j).2.2.1 hj

/-- Column-weight property (L4) on $C_3 \times C_m$ ($m \ge 3$): if column `j` has weight `4` or
`5` under an RDRD-function `f`, then at least one neighboring column has weight at least `2`. -/
theorem c3TensorColWeight_L4 {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f)
    (j : Fin m) (hj4 : 4 ≤ c3TensorColWeight f j) (hj5 : c3TensorColWeight f j ≤ 5) :
    2 ≤ c3TensorColWeight f (finCycPrev j) ∨ 2 ≤ c3TensorColWeight f (finCycNext j) :=
  (c3TensorColWeight_lembag hm hf j).2.2.2 hj4 hj5

private def c3ChargeTransfer (src dst : ℕ) : ℤ :=
  if 2 ≤ dst ∨ src ≤ 2 then 0 else if src = 3 then 1 else 2

private def c3FinalCharge {m : ℕ} (w : Fin m → ℕ) (j : Fin m) : ℤ :=
  (w j : ℤ) + c3ChargeTransfer (w (finCycPrev j)) (w j) +
    c3ChargeTransfer (w (finCycNext j)) (w j) -
    c3ChargeTransfer (w j) (w (finCycPrev j)) -
    c3ChargeTransfer (w j) (w (finCycNext j))

private lemma sum_c3FinalCharge {m : ℕ} (w : Fin m → ℕ) :
    ∑ j : Fin m, c3FinalCharge w j = ∑ j : Fin m, (w j : ℤ) := by
  have hs1 : ∑ j : Fin m, c3ChargeTransfer (w (finCycPrev j)) (w j) =
      ∑ j : Fin m, c3ChargeTransfer (w j) (w (finCycNext j)) := by
    rw [← Equiv.sum_comp (finCycShiftEquiv m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [finCycShiftEquiv]
  have hs2 : ∑ j : Fin m, c3ChargeTransfer (w (finCycNext j)) (w j) =
      ∑ j : Fin m, c3ChargeTransfer (w j) (w (finCycPrev j)) := by
    rw [← Equiv.sum_comp (finCycShiftEquiv m).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [finCycShiftEquiv]
  simp only [c3FinalCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2]
  omega

private lemma two_le_c3FinalCharge {m : ℕ} (hm : 3 ≤ m) {f : Fin 3 × Fin m → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f) (j : Fin m) :
    2 ≤ c3FinalCharge (c3TensorColWeight f) j := by
  obtain ⟨hL1, hL2, hL3, hL4⟩ := c3TensorColWeight_lembag hm hf j
  dsimp [c3FinalCharge, c3ChargeTransfer]
  split_ifs <;> omega

/-- Exact restrained double Roman domination number of $C_3 \times C_m$ for every $m \ge 3$:
$\gamma_{rdR}(C_3 \times C_m) = 2m$. -/
theorem restrainedDoubleRomanDominationNumber_cycleGraph_three_tensorProd {m : ℕ} (hm : 3 ≤ m) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) = 2 * m := by
  apply le_antisymm
  · let f : Fin 3 × Fin m → ℕ := fun x ↦ if x.1 = 1 then 2 else 0
    have hf : IsRestrainedDoubleRomanDominating
        ((SimpleGraph.cycleGraph 3).tensorProd (SimpleGraph.cycleGraph m)) f := by
      refine ⟨⟨fun x ↦ by dsimp [f]; split_ifs <;> decide, fun ⟨i, j⟩ hx ↦ ?_,
        fun x hx ↦ by dsimp [f] at hx; split_ifs at hx; omega⟩, fun ⟨i, j⟩ hx ↦ ?_⟩
      · have hi1 : i ≠ 1 := fun h ↦ by simp [f, h] at hx
        have hpq : finCycPrev j ≠ finCycNext j := finCycPrev_ne_finCycNext hm j
        refine Or.inl ⟨(1, finCycPrev j), (1, finCycNext j), fun heq ↦ hpq (Prod.mk.inj heq).2,
          ?_, ?_, rfl, rfl⟩
        · rw [SimpleGraph.tensorProd_adj, SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj,
            cycleGraph_adj_iff_prev_or_next hm]
          exact ⟨hi1, Or.inl rfl⟩
        · rw [SimpleGraph.tensorProd_adj, SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj,
            cycleGraph_adj_iff_prev_or_next hm]
          exact ⟨hi1, Or.inr rfl⟩
      · have hi1 : i ≠ 1 := fun h ↦ by simp [f, h] at hx
        have hk : ∃ k : Fin 3, k ≠ 1 ∧ i ≠ k := by
          fin_cases i
          · exact ⟨2, by decide, by decide⟩
          · exact absurd rfl hi1
          · exact ⟨0, by decide, by decide⟩
        obtain ⟨k, hk1, hik⟩ := hk
        refine ⟨(k, finCycNext j), ?_, by simp [f, hk1]⟩
        rw [SimpleGraph.tensorProd_adj, SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj,
          cycleGraph_adj_iff_prev_or_next hm]
        exact ⟨hik, Or.inr rfl⟩
    have hw : drdWeight f = 2 * m := by
      rw [← sum_c3TensorColWeight]
      have hcol : ∀ j : Fin m, c3TensorColWeight f j = 2 := fun j ↦ by
        simp [c3TensorColWeight, f]
      rw [Finset.sum_congr rfl fun j _ ↦ hcol j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    exact
      (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq hw
  · rw [le_restrainedDoubleRomanDominationNumber_iff]
    intro f hf
    have hsum : (2 * m : ℤ) ≤ ∑ j : Fin m, (c3TensorColWeight f j : ℤ) := by
      calc (2 * m : ℤ) = ∑ _j : Fin m, (2 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ j : Fin m, c3FinalCharge (c3TensorColWeight f) j :=
            Finset.sum_le_sum fun j _ ↦ two_le_c3FinalCharge hm hf j
        _ = ∑ j : Fin m, (c3TensorColWeight f j : ℤ) := sum_c3FinalCharge _
    have hcast : ((2 * m : ℕ) : ℤ) ≤ ((drdWeight f : ℕ) : ℤ) := by
      rw [← sum_c3TensorColWeight]
      push_cast
      exact hsum
    exact Int.ofNat_le.mp hcast

end CycleThreeProduct

end Papers.arxiv_2111_04363
