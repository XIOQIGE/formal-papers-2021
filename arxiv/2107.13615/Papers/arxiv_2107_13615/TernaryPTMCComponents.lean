module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13615.IsolatedTernaryPTMC

/-!
# Component Structure of $t$-PTMCs in $\Gamma_2$ and Section 5 Remark Analysis

This module formalizes the connected-component structure of arbitrary $t$-PTMCs in $\Gamma_2$ and
completes the analysis of the Section 5 Remark (`dm051022.tex:392-393`) of Dejter, Fuentes, and
Araujo / Martinez (`arXiv:2107.13615`) in Lean under standard Lean axioms.

Every $t$-PTMC $S$ in $\Gamma_n$ satisfies two-neighbor closure: any vertex $w \in V(\Gamma_n)$
adjacent to two distinct vertices of $S$ must itself lie in $S$, since otherwise $w$ would have two
distinct closest codewords at truncated distance $1$. Specializing to $\Gamma_2 = T_1 \square T_1$,
every connected component $C$ of $\Gamma_2[S]$ is a Cartesian product $A_0 \times A_1 \subseteq
V(T_1) \times V(T_1)$ of nonempty connected triangle-closed subsets of `triTree`; in particular,
every edge of $\Gamma_2[C]$ belongs to a $K_3$ triangle inside $\Gamma_2[C]$, and every finite
connected component of $\Gamma_2[S]$ has odd cardinality. Consequently, neither a $4$-cycle nor the
explicit union `fig5EightSquares` of the eight yellow $4$-cycles meeting at vertex `10` in the
eight tersquares $[^{xy}_{22}]$, $[^{xxy}_{202}]$, $[^{xxy}_{212}]$, $[^{xyy}_{220}]$,
$[^{xyy}_{221}]$, $[^{xxyy}_{2020}]$, $[^{xxyy}_{2021}]$, and $[^{xxyy}_{2120}]$ of Figure 5 can
appear as a connected component (or component isomorphism type) of any $t$-PTMC in $\Gamma_2$.

## Main declarations

- **Two-neighbor closure and Cartesian-product / triangle closure**:
  `mem_of_adj_two_ternaryCompoundGraph`, `IsTriTreeTriangleClosed`,
  `ternaryCompound2_tptmc_comp_product_and_triangle_closed`,
  `exists_triangle_of_adj_tptmc_comp_gamma2`.
- **Odd cardinality of finite components**:
  `odd_card_of_connected_triangleClosed_triTree`, `odd_natCard_of_finite_comp_tptmc_gamma2`.
- **General obstructions and Figure 5 eight-square counterexample**:
  `no_tptmc_comp_iso_of_edge_without_triangle_gamma2`,
  `no_tptmc_with_iso_of_edge_without_triangle_gamma2`,
  `fig5Square`, `fig5EightSquares`, `card_fig5EightSquares`,
  `edge_without_triangle_fig5EightSquares`, `no_tptmc_comp_iso_fig5EightSquares_gamma2`,
  `no_tptmc_with_fig5EightSquares_gamma2`, `not_isGraphTPTMC_fig5EightSquares`,
  `fig5Vertex10EightSquares`, `card_fig5Vertex10EightSquares`,
  `edge_without_triangle_fig5Vertex10EightSquares`,
  `no_tptmc_with_fig5Vertex10EightSquares_gamma2`.

## Source correspondence

- `dm051022.tex`:
  - Section 5 Remark (lines 392–393) and Figure 5 (`dm051022.tex:386-393`).

## Formalization Notes

- Section 5 Remark (`dm051022.tex:392-393`) states that the argument of Theorem `2PTMC` can be
  modified to obtain a $2$-PTMC$[H]$ in $\Gamma_2$ where $H$ is either a $4$-cycle or the union of
  yellow squares sharing a common vertex across neighboring $2$-hives, such as the eight squares at
  vertex `10` in $[^{xy}_{22}]$, $[^{xxy}_{202}]$, $[^{xxy}_{212}]$, $[^{xyy}_{220}]$,
  $[^{xyy}_{221}]$, $[^{xxyy}_{2020}]$, $[^{xxyy}_{2021}]$, and $[^{xxyy}_{2120}]$ of Figure 5.
  Both `no_tptmc_with_fig5EightSquares_gamma2` and `exists_triangle_of_adj_tptmc_comp_gamma2`
  prove that no such $t$-PTMC exists in $\Gamma_2$ for any $t \in \mathbb{N}$: every edge of any
  induced component of a $t$-PTMC in $\Gamma_2$ lies in a $K_3$ triangle, whereas
  `fig5EightSquares` is a $32$-vertex configuration containing edges without common neighbors
  (`edge_without_triangle_fig5EightSquares`), and cannot be isomorphic to any component of a
  $t$-PTMC in $\Gamma_2$.
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

open SimpleGraph

/-! ### 1. Two-Neighbor Closure and Component Structure of $t$-PTMCs in $\Gamma_2$ -/

section ComponentStructure

/-- In $\Gamma_n$, any vertex adjacent to two distinct vertices of a $t$-PTMC `S` belongs to `S`. -/
theorem mem_of_adj_two_ternaryCompoundGraph {n t : ℕ} {S : Set (Fin n → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph n) ternaryTruncDist t S)
    {w u v : Fin n → TriVertex} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hwu : (ternaryCompoundGraph n).Adj w u) (hwv : (ternaryCompoundGraph n).Adj w v) :
    w ∈ S := by
  by_contra hw
  have hmin : ∀ p ∈ S, (ternaryCompoundGraph n).Adj w p → ∀ s' ∈ S,
      ternaryTruncDist w p ≤ ternaryTruncDist w s' := by
    intro p _ hadj s' hs'
    have h1 : ternaryTruncDist w p = 1 := ternaryTruncDist_eq_one_iff_adj.mpr hadj
    have hne0 : ternaryTruncDist w s' ≠ 0 :=
      mt ternaryTruncDist_eq_zero_iff.mp fun hEq ↦ hw (hEq ▸ hs')
    omega
  obtain ⟨s, -, hsuniq⟩ := hS.existsUnique_closest w
  exact huv ((hsuniq u ⟨hu, hmin u hu hwu⟩).trans (hsuniq v ⟨hv, hmin v hv hwv⟩).symm)

/-- A subset `A ⊆ V(T_1)` is **triangle-closed** if for every `triTree`-edge in `A`, the entire
containing triangle of `T_1` lies in `A`. -/
def IsTriTreeTriangleClosed (A : Set TriVertex) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, triTree.Adj x y →
    ∀ t : TriNode, x ∈ Set.range (triVertex t) → y ∈ Set.range (triVertex t) →
      Set.range (triVertex t) ⊆ A

/-- Definitional unfolding of `IsTriTreeTriangleClosed`. -/
lemma isTriTreeTriangleClosed_def (A : Set TriVertex) :
    IsTriTreeTriangleClosed A =
      (∀ x ∈ A, ∀ y ∈ A, triTree.Adj x y →
        ∀ t : TriNode, x ∈ Set.range (triVertex t) → y ∈ Set.range (triVertex t) →
          Set.range (triVertex t) ⊆ A) := rfl

private lemma adj_gamma2_left {x₁ x₂ y : TriVertex} (h : triTree.Adj x₁ x₂) :
    (ternaryCompoundGraph 2).Adj ![x₁, y] ![x₂, y] :=
  ⟨0, h, fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); rfl]⟩

private lemma adj_gamma2_right {x y₁ y₂ : TriVertex} (h : triTree.Adj y₁ y₂) :
    (ternaryCompoundGraph 2).Adj ![x, y₁] ![x, y₂] :=
  ⟨1, h, fun j hj ↦ by fin_cases j <;> [rfl; exact False.elim (hj rfl)]⟩

private lemma vec2_eq (v : Fin 2 → TriVertex) : ![v 0, v 1] = v :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma mem_comp_of_adj_gamma2 {S : Set (Fin 2 → TriVertex)}
    {C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent}
    {u w : Fin 2 → TriVertex} (huC : u ∈ inducedCompVerts S C) (hwS : w ∈ S)
    (hadj : (ternaryCompoundGraph 2).Adj u w) :
    w ∈ inducedCompVerts S C := by
  obtain ⟨huS, hmk⟩ := mem_inducedCompVerts.mp huC
  have hadj_ind : ((ternaryCompoundGraph 2).induce S).Adj ⟨w, hwS⟩ ⟨u, huS⟩ := hadj.symm
  exact mem_inducedCompVerts.mpr
    ⟨hwS, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_ind).trans hmk⟩

private def sliceReachLeft (S : Set (Fin 2 → TriVertex))
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) (y a₁ a₂ : TriVertex) : Prop :=
  ∃ (h₁ : ![a₁, y] ∈ inducedCompVerts S C) (h₂ : ![a₂, y] ∈ inducedCompVerts S C),
    (triTree.induce {x | ![x, y] ∈ inducedCompVerts S C}).Reachable ⟨a₁, h₁⟩ ⟨a₂, h₂⟩

private def sliceReachRight (S : Set (Fin 2 → TriVertex))
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) (x b₁ b₂ : TriVertex) : Prop :=
  ∃ (h₁ : ![x, b₁] ∈ inducedCompVerts S C) (h₂ : ![x, b₂] ∈ inducedCompVerts S C),
    (triTree.induce {y | ![x, y] ∈ inducedCompVerts S C}).Reachable ⟨b₁, h₁⟩ ⟨b₂, h₂⟩

private lemma walk_lift_left {t : ℕ} {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    {C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent} {y₀ y₁ : TriVertex}
    (hadj : triTree.Adj y₀ y₁) :
    ∀ {a₁ a₂ : {x | ![x, y₀] ∈ inducedCompVerts S C}}
      (_ : (triTree.induce {x | ![x, y₀] ∈ inducedCompVerts S C}).Walk a₁ a₂),
      ![a₁.1, y₁] ∈ inducedCompVerts S C → sliceReachLeft S C y₁ a₁.1 a₂.1
  | _, _, .nil, ha => ⟨ha, ha, Reachable.refl _⟩
  | p, _, @Walk.cons _ _ _ q _ hpq rest, hp => by
    have hne : (![p.1, y₁] : Fin 2 → TriVertex) ≠ ![q.1, y₀] := fun hEq ↦
      hadj.ne.symm (by simpa using congrFun hEq 1)
    have hqS : ![q.1, y₁] ∈ S := mem_of_adj_two_ternaryCompoundGraph hS
      (inducedCompVerts_subset S C hp) (inducedCompVerts_subset S C q.2) hne
      (adj_gamma2_left hpq.symm) (adj_gamma2_right hadj.symm)
    have hqC : ![q.1, y₁] ∈ inducedCompVerts S C :=
      mem_comp_of_adj_gamma2 hp hqS (adj_gamma2_left hpq)
    obtain ⟨_, hrC, hqr⟩ := walk_lift_left hS hadj rest hqC
    have hpq' : (triTree.induce {x | ![x, y₁] ∈ inducedCompVerts S C}).Adj ⟨p.1, hp⟩ ⟨q.1, hqC⟩ :=
      hpq
    exact ⟨hp, hrC, (Adj.reachable hpq').trans hqr⟩

private lemma walk_lift_right {t : ℕ} {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    {C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent} {x₀ x₁ : TriVertex}
    (hadj : triTree.Adj x₀ x₁) :
    ∀ {b₁ b₂ : {y | ![x₀, y] ∈ inducedCompVerts S C}}
      (_ : (triTree.induce {y | ![x₀, y] ∈ inducedCompVerts S C}).Walk b₁ b₂),
      ![x₁, b₁.1] ∈ inducedCompVerts S C → sliceReachRight S C x₁ b₁.1 b₂.1
  | _, _, .nil, hb => ⟨hb, hb, Reachable.refl _⟩
  | p, _, @Walk.cons _ _ _ q _ hpq rest, hp => by
    have hne : (![x₁, p.1] : Fin 2 → TriVertex) ≠ ![x₀, q.1] := fun hEq ↦
      hadj.ne.symm (by simpa using congrFun hEq 0)
    have hqS : ![x₁, q.1] ∈ S := mem_of_adj_two_ternaryCompoundGraph hS
      (inducedCompVerts_subset S C hp) (inducedCompVerts_subset S C q.2) hne
      (adj_gamma2_right hpq.symm) (adj_gamma2_left hadj.symm)
    have hqC : ![x₁, q.1] ∈ inducedCompVerts S C :=
      mem_comp_of_adj_gamma2 hp hqS (adj_gamma2_right hpq)
    obtain ⟨_, hrC, hqr⟩ := walk_lift_right hS hadj rest hqC
    have hpq' : (triTree.induce {y | ![x₁, y] ∈ inducedCompVerts S C}).Adj ⟨p.1, hp⟩ ⟨q.1, hqC⟩ :=
      hpq
    exact ⟨hp, hrC, (Adj.reachable hpq').trans hqr⟩

private lemma walk_slice_reach {t : ℕ} {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    {C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent} :
    ∀ {u v : S}
      (_ : ((ternaryCompoundGraph 2).induce S).Walk u v),
      u.1 ∈ inducedCompVerts S C →
      sliceReachLeft S C (v.1 1) (u.1 0) (v.1 0) ∧
      sliceReachRight S C (u.1 0) (u.1 1) (v.1 1)
  | u, _, .nil, huC =>
    have hu' : ![u.1 0, u.1 1] ∈ inducedCompVerts S C := by rw [vec2_eq]; exact huC
    ⟨⟨hu', hu', Reachable.refl _⟩, ⟨hu', hu', Reachable.refl _⟩⟩
  | u, z, @Walk.cons _ _ _ w _ hadj rest, huC => by
    have hwC : w.1 ∈ inducedCompVerts S C := mem_comp_of_adj_gamma2 huC w.2 hadj
    obtain ⟨⟨hwz_l1, hwz_l2, hwz_l⟩, ⟨hwz_r1, hwz_r2, hwz_r⟩⟩ := walk_slice_reach hS rest hwC
    have hadj_uw : (ternaryCompoundGraph 2).Adj u.1 w.1 := hadj
    obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp hadj_uw
    fin_cases i
    · change triTree.Adj (u.1 0) (w.1 0) at hadji
      have hu1 : u.1 1 = w.1 1 := heq 1 (by decide)
      obtain ⟨wk⟩ := hwz_r
      have huw_mem : ![u.1 0, w.1 1] ∈ inducedCompVerts S C := by
        rw [← hu1, vec2_eq]; exact huC
      obtain ⟨_, huz_C, huz_r⟩ := walk_lift_right hS hadji.symm wk huw_mem
      have hadji' :
          (triTree.induce {x | ![x, z.1 1] ∈ inducedCompVerts S C}).Adj
            ⟨u.1 0, huz_C⟩ ⟨w.1 0, hwz_l1⟩ := hadji
      have huz_r' : sliceReachRight S C (u.1 0) (u.1 1) (z.1 1) := by
        have hsr : sliceReachRight S C (u.1 0) (w.1 1) (z.1 1) := ⟨huw_mem, huz_C, huz_r⟩
        exact hu1 ▸ hsr
      exact ⟨⟨huz_C, hwz_l2, (Adj.reachable hadji').trans hwz_l⟩, huz_r'⟩
    · change triTree.Adj (u.1 1) (w.1 1) at hadji
      have hu0 : u.1 0 = w.1 0 := heq 0 (by decide)
      have hsl : sliceReachLeft S C (z.1 1) (u.1 0) (z.1 0) := by
        have hsl0 : sliceReachLeft S C (z.1 1) (w.1 0) (z.1 0) := ⟨hwz_l1, hwz_l2, hwz_l⟩
        exact hu0 ▸ hsl0
      have hsr : sliceReachRight S C (u.1 0) (u.1 1) (z.1 1) := by
        have hsr0 : sliceReachRight S C (u.1 0) (w.1 1) (z.1 1) :=
          hu0 ▸ (⟨hwz_r1, hwz_r2, hwz_r⟩ : sliceReachRight S C (w.1 0) (w.1 1) (z.1 1))
        obtain ⟨hw1_C, hz1_C, hr⟩ := hsr0
        have hu_self : ![u.1 0, u.1 1] ∈ inducedCompVerts S C := by rw [vec2_eq]; exact huC
        have hadji' :
            (triTree.induce {y | ![u.1 0, y] ∈ inducedCompVerts S C}).Adj
              ⟨u.1 1, hu_self⟩ ⟨w.1 1, hw1_C⟩ := hadji
        exact ⟨hu_self, hz1_C, (Adj.reachable hadji').trans hr⟩
      exact ⟨hsl, hsr⟩

/-- For every $t$-PTMC `S` in $\Gamma_2$ and every connected component `C` of $\Gamma_2[S]$, the
vertex set `inducedCompVerts S C` is a Cartesian product `A₀ × A₁` of nonempty connected
triangle-closed subsets of `triTree`. -/
theorem ternaryCompound2_tptmc_comp_product_and_triangle_closed {t : ℕ}
    {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) :
    let A₀ : Set TriVertex := (fun v : Fin 2 → TriVertex ↦ v 0) '' inducedCompVerts S C
    let A₁ : Set TriVertex := (fun v : Fin 2 → TriVertex ↦ v 1) '' inducedCompVerts S C
    A₀.Nonempty ∧ A₁.Nonempty ∧
    (triTree.induce A₀).Connected ∧ (triTree.induce A₁).Connected ∧
    IsTriTreeTriangleClosed A₀ ∧ IsTriTreeTriangleClosed A₁ ∧
    inducedCompVerts S C = { v | v 0 ∈ A₀ ∧ v 1 ∈ A₁ } := by
  intro A₀ A₁
  obtain ⟨u₀, hu₀C⟩ := inducedCompVerts_nonempty S C
  have hprod_mem : ∀ x ∈ A₀, ∀ y ∈ A₁, ![x, y] ∈ inducedCompVerts S C := by
    rintro x ⟨u, huC, rfl⟩ y ⟨v, hvC, rfl⟩
    obtain ⟨huS, hmk_u⟩ := mem_inducedCompVerts.mp huC
    obtain ⟨hvS, hmk_v⟩ := mem_inducedCompVerts.mp hvC
    obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hmk_u.trans hmk_v.symm)
    exact (walk_slice_reach hS wk huC).1.1
  have hprod_eq : inducedCompVerts S C = { v | v 0 ∈ A₀ ∧ v 1 ∈ A₁ } := by
    ext v
    refine ⟨fun hv ↦ ⟨⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩⟩, fun ⟨hv0, hv1⟩ ↦ ?_⟩
    simpa only [vec2_eq] using hprod_mem (v 0) hv0 (v 1) hv1
  have hconn0 : (triTree.induce A₀).Connected :=
    { preconnected := fun ⟨_, u₁, hu₁C, rfl⟩ ⟨_, u₂, hu₂C, rfl⟩ ↦ by
        obtain ⟨_, hmk₁⟩ := mem_inducedCompVerts.mp hu₁C
        obtain ⟨_, hmk₂⟩ := mem_inducedCompVerts.mp hu₂C
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hmk₁.trans hmk₂.symm)
        obtain ⟨_, _, ⟨wk'⟩⟩ := (walk_slice_reach hS wk hu₁C).1
        let f : triTree.induce {x | ![x, u₂ 1] ∈ inducedCompVerts S C} →g triTree.induce A₀ :=
          ⟨fun z ↦ ⟨z.1, ![z.1, u₂ 1], z.2, rfl⟩, fun hadj ↦ hadj⟩
        exact ⟨wk'.map f⟩
      nonempty := ⟨⟨u₀ 0, u₀, hu₀C, rfl⟩⟩ }
  have hconn1 : (triTree.induce A₁).Connected :=
    { preconnected := fun ⟨_, u₁, hu₁C, rfl⟩ ⟨_, u₂, hu₂C, rfl⟩ ↦ by
        obtain ⟨_, hmk₁⟩ := mem_inducedCompVerts.mp hu₁C
        obtain ⟨_, hmk₂⟩ := mem_inducedCompVerts.mp hu₂C
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hmk₁.trans hmk₂.symm)
        obtain ⟨_, _, ⟨wk'⟩⟩ := (walk_slice_reach hS wk hu₁C).2
        let f : triTree.induce {y | ![u₁ 0, y] ∈ inducedCompVerts S C} →g triTree.induce A₁ :=
          ⟨fun z ↦ ⟨z.1, ![u₁ 0, z.1], z.2, rfl⟩, fun hadj ↦ hadj⟩
        exact ⟨wk'.map f⟩
      nonempty := ⟨⟨u₀ 1, u₀, hu₀C, rfl⟩⟩ }
  have htri0 : IsTriTreeTriangleClosed A₀ := by
    rintro x hxA y hyA hxy node ⟨cx, rfl⟩ ⟨cy, rfl⟩ z ⟨cz, rfl⟩
    by_cases hzx : cz = cx
    · subst hzx; exact hxA
    · by_cases hzy : cz = cy
      · subst hzy; exact hyA
      · have hxz : triTree.Adj (triVertex node cx) (triVertex node cz) :=
          (triVertex_adj_iff node).mpr (Ne.symm hzx)
        have hyz : triTree.Adj (triVertex node cy) (triVertex node cz) :=
          (triVertex_adj_iff node).mpr (Ne.symm hzy)
        have hxC := hprod_mem _ hxA (u₀ 1) ⟨u₀, hu₀C, rfl⟩
        have hyC := hprod_mem _ hyA (u₀ 1) ⟨u₀, hu₀C, rfl⟩
        have hne : (![triVertex node cx, u₀ 1] : Fin 2 → TriVertex) ≠ ![triVertex node cy, u₀ 1] :=
          fun hEq ↦ hxy.ne (by simpa using congrFun hEq 0)
        have hzS : ![triVertex node cz, u₀ 1] ∈ S := mem_of_adj_two_ternaryCompoundGraph hS
          (inducedCompVerts_subset S C hxC) (inducedCompVerts_subset S C hyC) hne
          (adj_gamma2_left hxz.symm) (adj_gamma2_left hyz.symm)
        exact ⟨![triVertex node cz, u₀ 1], mem_comp_of_adj_gamma2 hxC hzS (adj_gamma2_left hxz),
          rfl⟩
  have htri1 : IsTriTreeTriangleClosed A₁ := by
    rintro x hxA y hyA hxy node ⟨cx, rfl⟩ ⟨cy, rfl⟩ z ⟨cz, rfl⟩
    by_cases hzx : cz = cx
    · subst hzx; exact hxA
    · by_cases hzy : cz = cy
      · subst hzy; exact hyA
      · have hxz : triTree.Adj (triVertex node cx) (triVertex node cz) :=
          (triVertex_adj_iff node).mpr (Ne.symm hzx)
        have hyz : triTree.Adj (triVertex node cy) (triVertex node cz) :=
          (triVertex_adj_iff node).mpr (Ne.symm hzy)
        have hxC := hprod_mem (u₀ 0) ⟨u₀, hu₀C, rfl⟩ _ hxA
        have hyC := hprod_mem (u₀ 0) ⟨u₀, hu₀C, rfl⟩ _ hyA
        have hne : (![u₀ 0, triVertex node cx] : Fin 2 → TriVertex) ≠ ![u₀ 0, triVertex node cy] :=
          fun hEq ↦ hxy.ne (by simpa using congrFun hEq 1)
        have hzS : ![u₀ 0, triVertex node cz] ∈ S := mem_of_adj_two_ternaryCompoundGraph hS
          (inducedCompVerts_subset S C hxC) (inducedCompVerts_subset S C hyC) hne
          (adj_gamma2_right hxz.symm) (adj_gamma2_right hyz.symm)
        exact ⟨![u₀ 0, triVertex node cz], mem_comp_of_adj_gamma2 hxC hzS (adj_gamma2_right hxz),
          rfl⟩
  exact ⟨⟨u₀ 0, u₀, hu₀C, rfl⟩, ⟨u₀ 1, u₀, hu₀C, rfl⟩, hconn0, hconn1, htri0, htri1, hprod_eq⟩

/-- Every edge of an induced component `C` of a $t$-PTMC in $\Gamma_2$ belongs to a $K_3$ triangle
inside `inducedCompVerts S C`. -/
theorem exists_triangle_of_adj_tptmc_comp_gamma2 {t : ℕ} {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent)
    {u v : Fin 2 → TriVertex} (hu : u ∈ inducedCompVerts S C) (hv : v ∈ inducedCompVerts S C)
    (hadj : (ternaryCompoundGraph 2).Adj u v) :
    ∃ w ∈ inducedCompVerts S C, (ternaryCompoundGraph 2).Adj u w ∧
      (ternaryCompoundGraph 2).Adj v w := by
  obtain ⟨-, -, -, -, htri0, htri1, hprod⟩ :=
    ternaryCompound2_tptmc_comp_product_and_triangle_closed hS C
  obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp hadj
  obtain ⟨node, ⟨⟨cu, hcu⟩, ⟨cv, hcv⟩⟩, -⟩ := existsUnique_triNode_of_adj hadji
  have hcne : cu ≠ cv := fun hEq ↦ hadji.ne (hcu.symm.trans (hEq ▸ hcv))
  let cw : Fin 3 := otherFin3 cu (if otherFin3 cu 0 = cv then 1 else 0)
  have hcw_u : cw ≠ cu := otherFin3_ne cu _
  have hcw_v : cw ≠ cv := by dsimp only [cw]; fin_cases cu <;> fin_cases cv <;> decide
  have hadj_uw : triTree.Adj (u i) (triVertex node cw) :=
    hcu ▸ (triVertex_adj_iff node).mpr hcw_u.symm
  have hadj_vw : triTree.Adj (v i) (triVertex node cw) :=
    hcv ▸ (triVertex_adj_iff node).mpr hcw_v.symm
  fin_cases i
  · have hw0 : triVertex node cw ∈ (fun z : Fin 2 → TriVertex ↦ z 0) '' inducedCompVerts S C :=
      htri0 (u 0) ⟨u, hu, rfl⟩ (v 0) ⟨v, hv, rfl⟩ hadji node ⟨cu, hcu⟩ ⟨cv, hcv⟩ ⟨cw, rfl⟩
    refine ⟨![triVertex node cw, u 1], ?_, ?_, ?_⟩
    · rw [hprod]; exact ⟨hw0, ⟨u, hu, rfl⟩⟩
    · rw [← vec2_eq u]; exact adj_gamma2_left hadj_uw
    · rw [← vec2_eq v, ← heq 1 (by decide)]; exact adj_gamma2_left hadj_vw
  · have hw1 : triVertex node cw ∈ (fun z : Fin 2 → TriVertex ↦ z 1) '' inducedCompVerts S C :=
      htri1 (u 1) ⟨u, hu, rfl⟩ (v 1) ⟨v, hv, rfl⟩ hadji node ⟨cu, hcu⟩ ⟨cv, hcv⟩ ⟨cw, rfl⟩
    refine ⟨![u 0, triVertex node cw], ?_, ?_, ?_⟩
    · rw [hprod]; exact ⟨⟨u, hu, rfl⟩, hw1⟩
    · rw [← vec2_eq u]; exact adj_gamma2_right hadj_uw
    · rw [← vec2_eq v, ← heq 0 (by decide)]; exact adj_gamma2_right hadj_vw

end ComponentStructure

/-! ### 2. Odd Cardinality of Finite Triangle-Closed Components -/

section OddCardinality

private lemma triTree_adj_length_le_parent {u v : TriVertex} (hadj : triTree.Adj u v)
    (hle : v.1.length ≤ u.1.length) :
    u ∈ Set.range (triVertex (triNodeParent u)) ∧ v ∈ Set.range (triVertex (triNodeParent u)) := by
  have hpu := List.length_pos_iff.mpr u.2.1
  refine ⟨(triVertex_mem_iff _ _).mpr (Or.inr rfl), (triVertex_mem_iff _ _).mpr ?_⟩
  rcases hadj.2 with h1 | h2 | h3
  · exact Or.inr h1.symm
  · exact Or.inl h2.symm
  · exfalso
    have hl := congrArg List.length h3
    have hpv := List.length_pos_iff.mpr v.2.1
    rw [List.length_tail] at hl; omega

private lemma triTree_adj_of_max_length {s : Finset TriVertex} {u v : TriVertex}
    (hv : v ∈ s) (hmax : ∀ z ∈ s, z.1.length ≤ u.1.length)
    (hadj : triTree.Adj u v) :
    u.1.tail = v.1.tail ∨ u.1.tail = v.1 := by
  rcases hadj.2 with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso
    have hl := congrArg List.length h3
    have hpv := List.length_pos_iff.mpr v.2.1
    have hle := hmax v hv
    rw [List.length_tail] at hl; omega

private lemma exists_adj_in_connected_finset {s : Finset TriVertex}
    (hconn : (triTree.induce (s : Set TriVertex)).Connected) {u : TriVertex} (hu : u ∈ s)
    (hgt1 : 1 < s.card) :
    ∃ v ∈ s, triTree.Adj u v := by
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne hgt1 u
  obtain ⟨wk⟩ := hconn.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  cases wk with
  | nil => exact False.elim (hwu rfl)
  | @cons _ y _ hadj _ => exact ⟨y.1, y.2, hadj⟩

private lemma walk_erase_siblings_aux {s : Finset TriVertex} {u₁ u₂ p : TriVertex}
    (hp : p ∈ (s.erase u₁).erase u₂)
    (hleaf₁ : ∀ z ∈ s, triTree.Adj u₁ z → z = p ∨ z = u₂)
    (hleaf₂ : ∀ z ∈ s, triTree.Adj u₂ z → z = p ∨ z = u₁) :
    ∀ {a b : (s : Set TriVertex)} (_ : (triTree.induce (s : Set TriVertex)).Walk a b)
      (hb : b.1 ∈ (s.erase u₁).erase u₂),
      (∀ ha : a.1 ∈ (s.erase u₁).erase u₂,
        (triTree.induce (((s.erase u₁).erase u₂ : Finset TriVertex) : Set TriVertex)).Reachable
          ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∧
      ((a.1 = u₁ ∨ a.1 = u₂) →
        (triTree.induce (((s.erase u₁).erase u₂ : Finset TriVertex) : Set TriVertex)).Reachable
          ⟨p, hp⟩ ⟨b.1, hb⟩)
  | a, _, .nil, hb =>
    ⟨fun _ ↦ Reachable.refl _, fun ha_u ↦ by
      have hb1 : a.1 ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
      have hb2 : a.1 ≠ u₂ := (Finset.mem_erase.mp hb).1
      exact False.elim (ha_u.elim hb1 hb2)⟩
  | a, _, @Walk.cons _ _ _ b _ hab rest, hc => by
    obtain ⟨ih_in, ih_out⟩ := walk_erase_siblings_aux hp hleaf₁ hleaf₂ rest hc
    refine ⟨fun ha ↦ ?_, fun ha_u ↦ ?_⟩
    · by_cases hb_mem : b.1 ∈ (s.erase u₁).erase u₂
      · have hab' :
            (triTree.induce (((s.erase u₁).erase u₂ : Finset TriVertex) : Set TriVertex)).Adj
              ⟨a.1, ha⟩ ⟨b.1, hb_mem⟩ := hab
        exact (Adj.reachable hab').trans (ih_in hb_mem)
      · have hb_u : b.1 = u₁ ∨ b.1 = u₂ := by
          by_cases h2 : b.1 = u₂
          · exact Or.inr h2
          · by_cases h1 : b.1 = u₁
            · exact Or.inl h1
            · exact False.elim (hb_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, b.2⟩⟩))
        have ha_eq_p : a.1 = p := by
          have ha_ne1 : a.1 ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
          have ha_ne2 : a.1 ≠ u₂ := (Finset.mem_erase.mp ha).1
          rcases hb_u with hb1 | hb2
          · exact (hleaf₁ a.1 a.2 (hb1 ▸ hab.symm)).resolve_right ha_ne2
          · exact (hleaf₂ a.1 a.2 (hb2 ▸ hab.symm)).resolve_right ha_ne1
        have hsub : (⟨a.1, ha⟩ : (((s.erase u₁).erase u₂ : Finset TriVertex) : Set TriVertex)) =
            ⟨p, hp⟩ := Subtype.ext ha_eq_p
        exact hsub ▸ ih_out hb_u
    · by_cases hb_mem : b.1 ∈ (s.erase u₁).erase u₂
      · have hb_eq_p : b.1 = p := by
          have hb1 : b.1 ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_mem)).1
          have hb2 : b.1 ≠ u₂ := (Finset.mem_erase.mp hb_mem).1
          rcases ha_u with ha1 | ha2
          · exact (hleaf₁ b.1 b.2 (ha1 ▸ hab)).resolve_right hb2
          · exact (hleaf₂ b.1 b.2 (ha2 ▸ hab)).resolve_right hb1
        have hsub : (⟨p, hp⟩ : (((s.erase u₁).erase u₂ : Finset TriVertex) : Set TriVertex)) =
            ⟨b.1, hb_mem⟩ := Subtype.ext hb_eq_p.symm
        exact hsub ▸ ih_in hb_mem
      · have hb_u : b.1 = u₁ ∨ b.1 = u₂ := by
          by_cases h2 : b.1 = u₂
          · exact Or.inr h2
          · by_cases h1 : b.1 = u₁
            · exact Or.inl h1
            · exact False.elim (hb_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, b.2⟩⟩))
        exact ih_out hb_u

/-- Every finite nonempty connected triangle-closed subset `s` of `triTree` has odd cardinality. -/
theorem odd_card_of_connected_triangleClosed_triTree :
    ∀ (s : Finset TriVertex), s.Nonempty →
      (triTree.induce (s : Set TriVertex)).Connected →
      IsTriTreeTriangleClosed (s : Set TriVertex) →
      Odd s.card := by
  have hmain : ∀ (k : ℕ) (s : Finset TriVertex), s.card = k → s.Nonempty →
      (triTree.induce (s : Set TriVertex)).Connected →
      IsTriTreeTriangleClosed (s : Set TriVertex) → Odd k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hn hne hconn htri
      by_cases hk1 : s.card ≤ 1
      · have hc1 : k = 1 := by have := Finset.card_pos.mpr hne; omega
        rw [hc1]; exact odd_one
      · have hk_gt1 : 1 < s.card := Nat.lt_of_not_ge hk1
        obtain ⟨u, hu, hmax⟩ := s.exists_max_image (fun z : TriVertex ↦ z.1.length) hne
        obtain ⟨v, hv, hadj_uv⟩ := exists_adj_in_connected_finset hconn hu hk_gt1
        obtain ⟨hu_par, hv_par⟩ := triTree_adj_length_le_parent hadj_uv (hmax v hv)
        have hrange_sub : Set.range (triVertex (triNodeParent u)) ⊆ (s : Set TriVertex) :=
          htri u hu v hv hadj_uv (triNodeParent u) hu_par hv_par
        by_cases hlen1 : u.1.length ≤ 1
        · have hs_eq : s = Finset.univ.image (triVertex triNodeNil) := by
            have hpar_nil : triNodeParent u = triNodeNil := by
              apply Subtype.ext
              have hpu := List.length_pos_iff.mpr u.2.1
              have htl : u.1.tail.length = 0 := by rw [List.length_tail]; omega
              exact List.length_eq_zero_iff.mp htl
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ hrange_sub (hpar_nil.symm ▸ ⟨c, rfl⟩)⟩
            have hz_len : z.1.length = 1 := by
              have hpz := List.length_pos_iff.mpr z.2.1
              have hle := hmax z hz; omega
            obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hz_len
            exact ⟨c, Subtype.ext (by simp [hc])⟩
          have hk3 : k = 3 := by
            rw [← hn, hs_eq, Finset.card_image_of_injective _ (triVertex_injective triNodeNil),
              Finset.card_univ, Fintype.card_fin]
          rw [hk3]; decide
        · have hlen_gt1 : 1 < u.1.length := Nat.lt_of_not_ge hlen1
          have hpar_ne_nil : (triNodeParent u).1 ≠ [] := by
            rw [triNodeParent_val, ← List.length_pos_iff, List.length_tail]; omega
          rcases hnode : (triNodeParent u).1 with _ | ⟨a, w⟩
          · exact False.elim (hpar_ne_nil hnode)
          · let node : TriNode := triNodeParent u
            have hnode_eq : node = ⟨a :: w, hnode ▸ node.2⟩ := Subtype.ext hnode
            let p : TriVertex := triVertex node a
            let c₁ : Fin 3 := otherFin3 a 0
            let c₂ : Fin 3 := otherFin3 a 1
            let u₁ : TriVertex := triVertex node c₁
            let u₂ : TriVertex := triVertex node c₂
            have hp_val : p.1 = a :: w := by simp [p, hnode_eq]
            have hc12 : c₁ ≠ c₂ := (otherFin3_lt a).ne
            have hp_ne_u1 : p ≠ u₁ := fun h ↦
              (otherFin3_ne a 0).symm (triVertex_injective node h)
            have hp_ne_u2 : p ≠ u₂ := fun h ↦
              (otherFin3_ne a 1).symm (triVertex_injective node h)
            have hu1_ne_u2 : u₁ ≠ u₂ := fun h ↦ hc12 (triVertex_injective node h)
            have hp_s : p ∈ s := hrange_sub ⟨a, rfl⟩
            have hu₁_s : u₁ ∈ s := hrange_sub ⟨c₁, rfl⟩
            have hu₂_s : u₂ ∈ s := hrange_sub ⟨c₂, rfl⟩
            have hu_len : u.1.length = w.length + 2 := by
              have ht : u.1.tail.length = (a :: w).length := congrArg List.length hnode
              have hpu := List.length_pos_iff.mpr u.2.1
              rw [List.length_tail, List.length_cons] at ht; omega
            have hleaf : ∀ (c c' : Fin 3), c ≠ a → c' ≠ a → c ≠ c' →
                ∀ z ∈ s, triTree.Adj (triVertex node c) z →
                  z = p ∨ z = triVertex node c' := by
              intro c c' hca hc'a hcc' z hz hadj
              have hval : (triVertex node c).1 = c :: a :: w := by simp [hnode_eq, hca]
              have hlen_c : (triVertex node c).1.length = u.1.length := by
                rw [hval, List.length_cons, List.length_cons, hu_len]
              have hmax_c : ∀ x ∈ s, x.1.length ≤ (triVertex node c).1.length :=
                fun x hx ↦ hlen_c ▸ hmax x hx
              rcases triTree_adj_of_max_length hz hmax_c hadj with h1 | h2
              · rw [hval, List.tail_cons] at h1
                rcases z with ⟨zl, zlne, zlch⟩
                cases zl with
                | nil => exact False.elim (zlne rfl)
                | cons d tl =>
                  simp only [List.tail_cons] at h1; subst h1
                  have hda : d ≠ a := (List.isChain_cons_cons.mp zlch).1
                  have hdc : d ≠ c := fun hd ↦ by
                    subst hd; exact hadj.ne (Subtype.ext hval)
                  have hd_eq : d = c' := by
                    fin_cases a <;> fin_cases c <;> fin_cases c' <;> fin_cases d <;>
                      first | rfl | exact False.elim (hca rfl) | exact False.elim (hc'a rfl) |
                        exact False.elim (hcc' rfl) | exact False.elim (hda rfl) |
                        exact False.elim (hdc rfl)
                  subst hd_eq
                  exact Or.inr (Subtype.ext (by simp [hnode_eq, hc'a]))
              · rw [hval, List.tail_cons] at h2
                exact Or.inl (Subtype.ext (h2.symm.trans hp_val.symm))
            have hleaf₁ : ∀ z ∈ s, triTree.Adj u₁ z → z = p ∨ z = u₂ :=
              hleaf c₁ c₂ (otherFin3_ne a 0) (otherFin3_ne a 1) hc12
            have hleaf₂ : ∀ z ∈ s, triTree.Adj u₂ z → z = p ∨ z = u₁ :=
              hleaf c₂ c₁ (otherFin3_ne a 1) (otherFin3_ne a 0) hc12.symm
            let s' : Finset TriVertex := (s.erase u₁).erase u₂
            have hp_s' : p ∈ s' :=
              Finset.mem_erase.mpr ⟨hp_ne_u2, Finset.mem_erase.mpr ⟨hp_ne_u1, hp_s⟩⟩
            have hu₂_er : u₂ ∈ s.erase u₁ := Finset.mem_erase.mpr ⟨hu1_ne_u2.symm, hu₂_s⟩
            have hcard_s' : s'.card + 2 = s.card := by
              have h1 := Finset.card_erase_add_one hu₂_er
              have h2 := Finset.card_erase_add_one hu₁_s
              dsimp only [s']; omega
            have hconn_s' : (triTree.induce (s' : Set TriVertex)).Connected :=
              { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
                  have hx_s : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
                  have hy_s : y ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
                  obtain ⟨wk⟩ := hconn.preconnected ⟨x, hx_s⟩ ⟨y, hy_s⟩
                  exact (walk_erase_siblings_aux hp_s' hleaf₁ hleaf₂ wk hy).1 hx
                nonempty := ⟨⟨p, hp_s'⟩⟩ }
            have htri_s' : IsTriTreeTriangleClosed (s' : Set TriVertex) := by
              intro x hx y hy hxy t hxt hyt z hzt
              have hx_s : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
              have hy_s : y ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
              have hz_s : z ∈ (s : Set TriVertex) := htri x hx_s y hy_s hxy t hxt hyt hzt
              by_cases hzx : z = x
              · subst hzx; exact hx
              · by_cases hzy : z = y
                · subst hzy; exact hy
                · obtain ⟨cx, hcx⟩ := hxt; obtain ⟨cy, hcy⟩ := hyt; obtain ⟨cz, hcz⟩ := hzt
                  have hzx_adj : triTree.Adj z x := by
                    rw [← hcz, ← hcx, triVertex_adj_iff]
                    exact fun h ↦ hzx (hcz.symm.trans (congrArg (triVertex t) h |>.trans hcx))
                  have hzy_adj : triTree.Adj z y := by
                    rw [← hcz, ← hcy, triVertex_adj_iff]
                    exact fun h ↦ hzy (hcz.symm.trans (congrArg (triVertex t) h |>.trans hcy))
                  have hz_ne1 : z ≠ u₁ := fun hz1 ↦ by
                    rcases hleaf₁ _ hx_s (hz1 ▸ hzx_adj) with hxp | hxu2 <;>
                      rcases hleaf₁ _ hy_s (hz1 ▸ hzy_adj) with hyp | hyu2
                    · exact hxy.ne (hxp.trans hyp.symm)
                    · exact (Finset.mem_erase.mp hy).1 hyu2
                    · exact (Finset.mem_erase.mp hx).1 hxu2
                    · exact (Finset.mem_erase.mp hx).1 hxu2
                  have hz_ne2 : z ≠ u₂ := fun hz2 ↦ by
                    rcases hleaf₂ _ hx_s (hz2 ▸ hzx_adj) with hxp | hxu1 <;>
                      rcases hleaf₂ _ hy_s (hz2 ▸ hzy_adj) with hyp | hyu1
                    · exact hxy.ne (hxp.trans hyp.symm)
                    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1 hyu1
                    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 hxu1
                    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 hxu1
                  exact Finset.mem_erase.mpr ⟨hz_ne2, Finset.mem_erase.mpr ⟨hz_ne1, hz_s⟩⟩
            obtain ⟨m, hm⟩ := ih s'.card (by rw [← hn, ← hcard_s']; omega) s' rfl
              ⟨p, hp_s'⟩ hconn_s' htri_s'
            exact ⟨m + 1, by omega⟩
  exact fun s hne hconn htri ↦ hmain s.card s rfl hne hconn htri

/-- Every finite connected component `C` of any $t$-PTMC in $\Gamma_2$ has odd vertex count. -/
theorem odd_natCard_of_finite_comp_tptmc_gamma2 {t : ℕ} {S : Set (Fin 2 → TriVertex)}
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent)
    (hfin : (inducedCompVerts S C).Finite) :
    Odd (Nat.card (inducedCompVerts S C)) := by
  obtain ⟨hne0, hne1, hconn0, hconn1, htri0, htri1, hprod⟩ :=
    ternaryCompound2_tptmc_comp_product_and_triangle_closed hS C
  have hfin0 : ((fun v : Fin 2 → TriVertex ↦ v 0) '' inducedCompVerts S C).Finite :=
    hfin.image _
  have hfin1 : ((fun v : Fin 2 → TriVertex ↦ v 1) '' inducedCompVerts S C).Finite :=
    hfin.image _
  let s₀ := hfin0.toFinset
  let s₁ := hfin1.toFinset
  have hs₀_coe : (s₀ : Set TriVertex) = (fun v : Fin 2 → TriVertex ↦ v 0) '' inducedCompVerts S C :=
    hfin0.coe_toFinset
  have hs₁_coe : (s₁ : Set TriVertex) = (fun v : Fin 2 → TriVertex ↦ v 1) '' inducedCompVerts S C :=
    hfin1.coe_toFinset
  have hodd0 : Odd s₀.card := odd_card_of_connected_triangleClosed_triTree s₀
    (by obtain ⟨x, hx⟩ := hne0; exact ⟨x, hfin0.mem_toFinset.mpr hx⟩)
    (hs₀_coe.symm ▸ hconn0) (hs₀_coe.symm ▸ htri0)
  have hodd1 : Odd s₁.card := odd_card_of_connected_triangleClosed_triTree s₁
    (by obtain ⟨y, hy⟩ := hne1; exact ⟨y, hfin1.mem_toFinset.mpr hy⟩)
    (hs₁_coe.symm ▸ hconn1) (hs₁_coe.symm ▸ htri1)
  let e : inducedCompVerts S C ≃ s₀ × s₁ :=
    { toFun := fun v ↦
        (⟨v.1 0, hfin0.mem_toFinset.mpr ⟨v.1, v.2, rfl⟩⟩,
         ⟨v.1 1, hfin1.mem_toFinset.mpr ⟨v.1, v.2, rfl⟩⟩)
      invFun := fun p ↦
        ⟨![p.1.1, p.2.1], by
          rw [hprod]; exact ⟨hfin0.mem_toFinset.mp p.1.2, hfin1.mem_toFinset.mp p.2.2⟩⟩
      left_inv := fun v ↦ Subtype.ext (vec2_eq v.1)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe]
  exact Odd.mul hodd0 hodd1

end OddCardinality

/-! ### 3. General Triangle Obstruction and Eight-Square Refutation -/

section EightSquares

/-- No connected component of a $t$-PTMC in $\Gamma_2$ can be graph-isomorphic to a graph `H` that
contains an edge with no completing triangle vertex. -/
theorem no_tptmc_comp_iso_of_edge_without_triangle_gamma2 {W : Type*} {H : SimpleGraph W}
    (hedge : ∃ a b : W, H.Adj a b ∧ ∀ c : W, ¬ (H.Adj a c ∧ H.Adj b c))
    (t : ℕ) (S : Set (Fin 2 → TriVertex))
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) :
    ¬ Nonempty (H ≃g (ternaryCompoundGraph 2).induce (inducedCompVerts S C)) := by
  rintro ⟨iso⟩
  obtain ⟨a, b, hab, hnotri⟩ := hedge
  have hab_C : (ternaryCompoundGraph 2).Adj (iso a).1 (iso b).1 := iso.map_adj_iff.mpr hab
  obtain ⟨w, hwC, haw, hbw⟩ :=
    exists_triangle_of_adj_tptmc_comp_gamma2 hS C (iso a).2 (iso b).2 hab_C
  let c : W := iso.symm ⟨w, hwC⟩
  have hc_val : (iso c).1 = w := congrArg Subtype.val (iso.apply_symm_apply ⟨w, hwC⟩)
  have hac : H.Adj a c := iso.map_adj_iff.mp (by
    change (ternaryCompoundGraph 2).Adj (iso a).1 (iso c).1; rw [hc_val]; exact haw)
  have hbc : H.Adj b c := iso.map_adj_iff.mp (by
    change (ternaryCompoundGraph 2).Adj (iso b).1 (iso c).1; rw [hc_val]; exact hbw)
  exact hnotri c ⟨hac, hbc⟩

/-- No subset `S ⊆ V(Γ_2)` can be a $t$-PTMC$[H]$ when `H` contains an edge with no completing
triangle vertex. -/
theorem no_tptmc_with_iso_of_edge_without_triangle_gamma2 {W : Type*} {H : SimpleGraph W}
    (hedge : ∃ a b : W, H.Adj a b ∧ ∀ c : W, ¬ (H.Adj a c ∧ H.Adj b c))
    (t : ℕ) (S : Set (Fin 2 → TriVertex)) :
    ¬ IsGraphTPTMCWithIso (ternaryCompoundGraph 2) ternaryTruncDist t H S := by
  rintro ⟨hS, hC⟩
  obtain ⟨u₀⟩ := (connected_ternaryCompoundGraph 2).nonempty
  obtain ⟨C, -, -⟩ := hS.existsUnique_comp u₀
  exact no_tptmc_comp_iso_of_edge_without_triangle_gamma2 hedge t S hS C (hC C)

/-- Helper constructing a `TriNode` of length `1`. -/
def triNode1 (a : Fin 3) : TriNode := ⟨[a], List.isChain_singleton a⟩

/-- Helper constructing a `TriNode` of length `2`. -/
def triNode2 (a b : Fin 3) (h : a ≠ b) : TriNode :=
  ⟨[a, b], List.isChain_pair.mpr h⟩

/-- External $4$-cycle in a tersquare `(t₀, t₁)` given by excluding colors `(e₀, e₁)` in the two
coordinate triangles. -/
def fig5Square (t₀ t₁ : TriNode) (e₀ e₁ : Fin 3) : Finset (Fin 2 → TriVertex) :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ e₀ ∧ p.2 ≠ e₁).image
    fun p ↦ ![triVertex t₀ p.1, triVertex t₁ p.2]

/-- Explicit $32$-vertex union in $\Gamma_2$ of the eight external $4$-cycles in tersquares
$[^{xy}_{22}]$, $[^{xxy}_{202}]$, $[^{xxy}_{212}]$, $[^{xyy}_{220}]$, $[^{xyy}_{221}]$,
$[^{xxyy}_{2020}]$, $[^{xxyy}_{2021}]$, and $[^{xxyy}_{2120}]$. -/
def fig5EightSquares : Finset (Fin 2 → TriVertex) :=
  fig5Square (triNode1 2) (triNode1 2) 2 2 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode1 2) 0 2 ∪
  fig5Square (triNode2 1 2 (by decide)) (triNode1 2) 1 2 ∪
  fig5Square (triNode1 2) (triNode2 0 2 (by decide)) 2 0 ∪
  fig5Square (triNode1 2) (triNode2 1 2 (by decide)) 2 1 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode2 0 2 (by decide)) 0 0 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode2 1 2 (by decide)) 0 1 ∪
  fig5Square (triNode2 1 2 (by decide)) (triNode2 0 2 (by decide)) 1 0

/-- `fig5EightSquares` consists of `32` vertices in $\Gamma_2$. -/
theorem card_fig5EightSquares : fig5EightSquares.card = 32 := by decide

/-- `fig5EightSquares` contains an induced edge in $\Gamma_2$ with no common neighbor in
`fig5EightSquares`. -/
theorem edge_without_triangle_fig5EightSquares :
    ∃ a b : (fig5EightSquares : Set (Fin 2 → TriVertex)),
      ((ternaryCompoundGraph 2).induce (fig5EightSquares : Set (Fin 2 → TriVertex))).Adj a b ∧
      ∀ c : (fig5EightSquares : Set (Fin 2 → TriVertex)),
        ¬ (((ternaryCompoundGraph 2).induce (fig5EightSquares : Set (Fin 2 → TriVertex))).Adj a c ∧
          ((ternaryCompoundGraph 2).induce
            (fig5EightSquares : Set (Fin 2 → TriVertex))).Adj b c) := by
  let u : Fin 2 → TriVertex := ![triVertex (triNode1 2) 1, triVertex (triNode1 2) 0]
  let v : Fin 2 → TriVertex := ![triVertex (triNode1 2) 0, triVertex (triNode1 2) 0]
  have hu : u ∈ fig5EightSquares := by decide
  have hv : v ∈ fig5EightSquares := by decide
  have hadj : (ternaryCompoundGraph 2).Adj u v :=
    adj_gamma2_left ((triVertex_adj_iff (triNode1 2)).mpr (by decide))
  have hno : ∀ w ∈ fig5EightSquares,
      ¬ ((ternaryCompoundGraph 2).Adj u w ∧ (ternaryCompoundGraph 2).Adj v w) := by
    have hchk : ∀ w ∈ fig5EightSquares,
        ¬ (((triTree.Adj (u 0) (w 0) ∧ u 1 = w 1) ∨ (u 0 = w 0 ∧ triTree.Adj (u 1) (w 1))) ∧
           ((triTree.Adj (v 0) (w 0) ∧ v 1 = w 1) ∨ (v 0 = w 0 ∧ triTree.Adj (v 1) (w 1)))) := by
      decide
    intro w hw ⟨huw, hvw⟩
    have huw' : (triTree.Adj (u 0) (w 0) ∧ u 1 = w 1) ∨ (u 0 = w 0 ∧ triTree.Adj (u 1) (w 1)) := by
      obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp huw
      fin_cases i
      · exact Or.inl ⟨hadji, heq 1 (by decide)⟩
      · exact Or.inr ⟨heq 0 (by decide), hadji⟩
    have hvw' : (triTree.Adj (v 0) (w 0) ∧ v 1 = w 1) ∨ (v 0 = w 0 ∧ triTree.Adj (v 1) (w 1)) := by
      obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp hvw
      fin_cases i
      · exact Or.inl ⟨hadji, heq 1 (by decide)⟩
      · exact Or.inr ⟨heq 0 (by decide), hadji⟩
    exact hchk w hw ⟨huw', hvw'⟩
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, fun ⟨w, hw⟩ h ↦ hno w hw h⟩

/-- For every $t \in \mathbb{N}$ and every $t$-PTMC `S` in $\Gamma_2$, no connected component of
$\Gamma_2[S]$ is isomorphic to $\Gamma_2[\mathrm{fig5EightSquares}]$. -/
theorem no_tptmc_comp_iso_fig5EightSquares_gamma2 (t : ℕ) (S : Set (Fin 2 → TriVertex))
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) :
    ¬ Nonempty (((ternaryCompoundGraph 2).induce (fig5EightSquares : Set (Fin 2 → TriVertex))) ≃g
      (ternaryCompoundGraph 2).induce (inducedCompVerts S C)) :=
  no_tptmc_comp_iso_of_edge_without_triangle_gamma2 edge_without_triangle_fig5EightSquares t S hS C

/-- For every $t \in \mathbb{N}$ and every subset `S ⊆ V(Γ_2)`, `S` cannot be a
$t$-PTMC$[\Gamma_2[\mathrm{fig5EightSquares}]]$ in $\Gamma_2$. -/
theorem no_tptmc_with_fig5EightSquares_gamma2 (t : ℕ) (S : Set (Fin 2 → TriVertex)) :
    ¬ IsGraphTPTMCWithIso (ternaryCompoundGraph 2) ternaryTruncDist t
      ((ternaryCompoundGraph 2).induce (fig5EightSquares : Set (Fin 2 → TriVertex))) S :=
  no_tptmc_with_iso_of_edge_without_triangle_gamma2 edge_without_triangle_fig5EightSquares t S

/-- `fig5EightSquares` itself is not a $t$-PTMC in $\Gamma_2$ for any $t \in \mathbb{N}$. -/
theorem not_isGraphTPTMC_fig5EightSquares (t : ℕ) :
    ¬ IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t
      (fig5EightSquares : Set (Fin 2 → TriVertex)) := by
  intro hS
  let u : Fin 2 → TriVertex := ![triVertex (triNode1 2) 1, triVertex (triNode1 2) 0]
  let v : Fin 2 → TriVertex := ![triVertex (triNode1 2) 0, triVertex (triNode1 2) 0]
  let w : Fin 2 → TriVertex := ![triVertex (triNode1 2) 2, triVertex (triNode1 2) 0]
  have hu : u ∈ (fig5EightSquares : Set (Fin 2 → TriVertex)) := by decide
  have hv : v ∈ (fig5EightSquares : Set (Fin 2 → TriVertex)) := by decide
  have huv : u ≠ v := by decide
  have hwu : (ternaryCompoundGraph 2).Adj w u :=
    adj_gamma2_left ((triVertex_adj_iff (triNode1 2)).mpr (by decide))
  have hwv : (ternaryCompoundGraph 2).Adj w v :=
    adj_gamma2_left ((triVertex_adj_iff (triNode1 2)).mpr (by decide))
  have hw_mem : w ∈ fig5EightSquares :=
    mem_of_adj_two_ternaryCompoundGraph hS hu hv huv hwu hwv
  have hw_not : w ∉ fig5EightSquares := by decide
  exact hw_not hw_mem

/-- Connected $15$-vertex union in $\Gamma_2$ of the eight $4$-cycles sharing vertex `10`
(`![triVertex (triNode1 2) 1, triVertex (triNode1 2) 0]`) across tersquares $[^{xy}_{22}]$,
$[^{xxy}_{202}]$, $[^{xxy}_{212}]$, $[^{xyy}_{220}]$, $[^{xyy}_{221}]$, $[^{xxyy}_{2020}]$,
$[^{xxyy}_{2021}]$, and $[^{xxyy}_{2120}]$. -/
def fig5Vertex10EightSquares : Finset (Fin 2 → TriVertex) :=
  fig5Square (triNode1 2) (triNode1 2) 2 2 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode1 2) 1 2 ∪
  fig5Square (triNode2 1 2 (by decide)) (triNode1 2) 0 2 ∪
  fig5Square (triNode1 2) (triNode2 0 2 (by decide)) 2 1 ∪
  fig5Square (triNode1 2) (triNode2 1 2 (by decide)) 2 0 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode2 0 2 (by decide)) 1 1 ∪
  fig5Square (triNode2 0 2 (by decide)) (triNode2 1 2 (by decide)) 1 0 ∪
  fig5Square (triNode2 1 2 (by decide)) (triNode2 0 2 (by decide)) 0 1

/-- `fig5Vertex10EightSquares` consists of `15` vertices in $\Gamma_2$. -/
theorem card_fig5Vertex10EightSquares : fig5Vertex10EightSquares.card = 15 := by decide

/-- `fig5Vertex10EightSquares` contains an induced edge in $\Gamma_2$ with no common neighbor in
`fig5Vertex10EightSquares`. -/
theorem edge_without_triangle_fig5Vertex10EightSquares :
    ∃ a b : (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex)),
      ((ternaryCompoundGraph 2).induce
        (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex))).Adj a b ∧
      ∀ c : (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex)),
        ¬ (((ternaryCompoundGraph 2).induce
            (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex))).Adj a c ∧
          ((ternaryCompoundGraph 2).induce
            (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex))).Adj b c) := by
  let u : Fin 2 → TriVertex := ![triVertex (triNode1 2) 1, triVertex (triNode1 2) 0]
  let v : Fin 2 → TriVertex := ![triVertex (triNode1 2) 0, triVertex (triNode1 2) 0]
  have hu : u ∈ fig5Vertex10EightSquares := by decide
  have hv : v ∈ fig5Vertex10EightSquares := by decide
  have hadj : (ternaryCompoundGraph 2).Adj u v :=
    adj_gamma2_left ((triVertex_adj_iff (triNode1 2)).mpr (by decide))
  have hno : ∀ w ∈ fig5Vertex10EightSquares,
      ¬ ((ternaryCompoundGraph 2).Adj u w ∧ (ternaryCompoundGraph 2).Adj v w) := by
    have hchk : ∀ w ∈ fig5Vertex10EightSquares,
        ¬ (((triTree.Adj (u 0) (w 0) ∧ u 1 = w 1) ∨ (u 0 = w 0 ∧ triTree.Adj (u 1) (w 1))) ∧
           ((triTree.Adj (v 0) (w 0) ∧ v 1 = w 1) ∨ (v 0 = w 0 ∧ triTree.Adj (v 1) (w 1)))) := by
      decide
    intro w hw ⟨huw, hvw⟩
    have huw' : (triTree.Adj (u 0) (w 0) ∧ u 1 = w 1) ∨ (u 0 = w 0 ∧ triTree.Adj (u 1) (w 1)) := by
      obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp huw
      fin_cases i
      · exact Or.inl ⟨hadji, heq 1 (by decide)⟩
      · exact Or.inr ⟨heq 0 (by decide), hadji⟩
    have hvw' : (triTree.Adj (v 0) (w 0) ∧ v 1 = w 1) ∨ (v 0 = w 0 ∧ triTree.Adj (v 1) (w 1)) := by
      obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp hvw
      fin_cases i
      · exact Or.inl ⟨hadji, heq 1 (by decide)⟩
      · exact Or.inr ⟨heq 0 (by decide), hadji⟩
    exact hchk w hw ⟨huw', hvw'⟩
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, fun ⟨w, hw⟩ h ↦ hno w hw h⟩

/-- For every $t \in \mathbb{N}$ and every subset `S ⊆ V(Γ_2)`, `S` cannot be a
$t$-PTMC$[\Gamma_2[\mathrm{fig5Vertex10EightSquares}]]$ in $\Gamma_2$. -/
theorem no_tptmc_with_fig5Vertex10EightSquares_gamma2 (t : ℕ) (S : Set (Fin 2 → TriVertex)) :
    ¬ IsGraphTPTMCWithIso (ternaryCompoundGraph 2) ternaryTruncDist t
      ((ternaryCompoundGraph 2).induce (fig5Vertex10EightSquares : Set (Fin 2 → TriVertex))) S :=
  no_tptmc_with_iso_of_edge_without_triangle_gamma2
    edge_without_triangle_fig5Vertex10EightSquares t S

end EightSquares

end Papers.arxiv_2107_13615
