module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, and Christophe Duhamel, "A min-max regret
approach for the Steiner Tree Problem with Interval Costs", arXiv:2101.03347,
https://arxiv.org/abs/2101.03347. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03347.Formulation
public import Papers.arxiv_2101_03347.Benders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Min-Max Regret Steiner Tree Problem: Statement-Discrepancy Counterexamples

Standalone Lean 4 counterexamples on connected finite complete graphs (`K_2` on `Fin 2` and `K_3` on
`Fin 3`, with `r ∈ Q` and `0 < l e ≤ u e` on all edges) for the four formulation and statement
discrepancies in Sections 3–4 (``, ``) of
`main.tex` (`arXiv:2101.03347`).

## Main declarations

- `Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow_fin_two`: literal root-commodity
  inclusion (`k ∈ Q`) is infeasible on `K_2` (`Q = {0, 1}`, `r = 0`), cross-referencing
  `Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow` and
  `Papers.arxiv_2101_03347.sInf_detStpUndirectedFlow_eq_optDetSteinerCost`.
- `Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_two`: literal doubled
  projection `2 * y k u v ≤ xDir u v` on `{0, 1}` variables forces `y = 0` on `K_2`
  (`Q = {0, 1}`, `r = 0`), cross-referencing
  `Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_three` and
  `Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`.
- `Papers.arxiv_2101_03347.exists_symmetrizedDirectedArc_doubles_cost_fin_two`: rewriting
  `y_{ij}^k + y_{ij}^k` as `y_{ij}^k + y_{ji}^k ≤ x_{ij}` on directed `x_{ij}` doubles the cost on
  `K_2` (`2 ≠ 1`).
- `Papers.arxiv_2101_03347.exists_sameRoot_directedArc_regret_mismatch_fin_three`: on `K_3`
  (`Q = {0, 1, 2}`, **common root** `r = 0`), valid flows `0 → 1 → 2` and `0 → 2 → 1` make the
  literal directed-arc sum `2 ≠ 11` and inflate regret to `18 > 9`.
- `Papers.arxiv_2101_03347.exists_nonAcyclic_steinerFlow_fin_three`: on `K_3` (`Q = {0, 1, 2}`,
  `r = 0`), `x = 1` on all edges satisfies both `IsUndirectedSteinerFlow` and
  `IsDirectedSteinerFlow` while inducing cyclic `⊤`.
- `Papers.arxiv_2101_03347.exists_benders_nonterm_zX_gt_incumbentMin`: valid Benders trajectory on
  `K_3` (`Q = {0, 1}`, `0 < l ≤ u`) satisfying
  `Papers.arxiv_2101_03347.mmrBenders_finite_termination` hypotheses with
  `lb 1 = mmrStpOptVal = ub 1 < Z(X 1)`.

## Source correspondence

Corresponds to Section 3 (``, `\eqref{eq:STP_objective}`–
`\eqref{eq:STP_yDomain}`, `\eqref{eq:genericObj}`, `\eqref{eq:MMR-STPObjective}`–
`\eqref{eq:MMR-STPThetaDomain}`) and Section 4 (``, line 163) of
`main.tex` (`arXiv:2101.03347`).

## Formalization notes

Summary of the four formulation discrepancies in Sections 3–4 of `arXiv:2101.03347` witnessed by
these counterexamples:
1. **Root commodity inclusion (`k ∈ Q`)**: `\eqref{eq:STP_flow}` and `\eqref{eq:MMR-STPFlow}`
   include `k = r`, yielding `0 = 1`
   (`Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow_fin_two`).
2. **Doubled projection (`y_{ij}^k + y_{ij}^k ≤ x_{ij}`)**: `\eqref{eq:STP_projection}` and
   `\eqref{eq:MMR-STPyAndZ}` force `y = 0`
   (`Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_two`), and symmetrizing on
   directed `x_{ij}` doubles the cost
   (`Papers.arxiv_2101_03347.exists_symmetrizedDirectedArc_doubles_cost_fin_two`).
3. **Directed-arc scenario sum**: `\eqref{eq:genericObj}` and `\eqref{eq:MMR-STPRobustCost}` sum
   over directed arcs, undercounting shared edges even at a common root `r = 0`
   (`Papers.arxiv_2101_03347.exists_sameRoot_directedArc_regret_mismatch_fin_three`).
4. **Cyclic flows and Benders stopping index**: feasible flows admit cycles
   (`Papers.arxiv_2101_03347.exists_nonAcyclic_steinerFlow_fin_three`), and the Section 4 stopping
   criterion must evaluate `\min_{k ≤ h} Z(X^k)` rather than `Z(X^h)`
   (`Papers.arxiv_2101_03347.exists_benders_nonterm_zX_gt_incumbentMin`).
-/

public section

namespace Papers.arxiv_2101_03347

open SimpleGraph

section Helpers

private lemma isSteinerTree_path_fin_three {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (Q : Finset (Fin 3)) :
    let G := (⊤ : SimpleGraph (Fin 3))
    let T := G.subgraphOfAdj (show G.Adj a b from hab) ⊔
      G.subgraphOfAdj (show G.Adj b c from hbc)
    G.IsSteinerTree (Q : Set (Fin 3)) T ∧ T.edgeFinset' = {s(a, b), s(b, c)} := by
  intro G T
  have hverts : T.verts = Set.univ := by
    ext v; have hmem : v = a ∨ v = b ∨ v = c := by omega
    simp only [T, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hmem with rfl | rfl | rfl <;> simp
  have hedges : T.edgeSet = {s(a, b), s(b, c)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Subgraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, T,
      Subgraph.sup_adj, subgraphOfAdj_adj]; tauto
  have hfin : T.edgeFinset' = {s(a, b), s(b, c)} := by
    ext e; rw [Subgraph.mem_edgeFinset', hedges]; simp
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.verts → Fin 3)) := by
    intro e₁ e₂ h; induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ => simpa [Sym2.eq, Subtype.ext_iff] using h
  have hne : s(a, b) ≠ s(b, c) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hac h1]
  have hcardE : Nat.card T.coe.edgeSet = 2 := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj,
      T.image_coe_edgeSet_coe, hedges, Set.ncard_pair hne]
  have hcardV : Nat.card T.verts = 3 := by rw [hverts, Nat.card_coe_set_eq, Set.ncard_univ]; simp
  have hconn : T.Connected := Subgraph.connected_sup
    (Subgraph.subgraphOfAdj_connected _).preconnected
    (Subgraph.subgraphOfAdj_connected _).preconnected ⟨b, by simp⟩
  exact ⟨isSteinerTree_iff.mpr ⟨isTree_iff_connected_and_card.mpr ⟨hconn.coe, by omega⟩,
    hverts ▸ Set.subset_univ _⟩, hfin⟩

private lemma steinerTree_fin_three_edgeFinset'_cases {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) T) :
    T.edgeFinset' = {s(0, 1)} ∨ T.edgeFinset' = {s(0, 2), s(1, 2)} ∨
      T.edgeFinset' = {s(0, 1), s(0, 2)} ∨ T.edgeFinset' = {s(0, 1), s(1, 2)} := by
  have h0 : (0 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  have h1 : (1 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  by_cases h2 : (2 : Fin 3) ∈ T.verts
  · have hv : T.verts = Set.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    have hc2 : T.edgeFinset'.card = 2 := by omega
    have hsub : T.edgeFinset' ⊆ {s(0, 1), s(0, 2), s(1, 2)} := fun e he ↦ by
      have heG := T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he)
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, top_adj] at heG; fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have htwo : ∀ {e₁ e₂ e₃ : Sym2 (Fin 3)}, e₁ ≠ e₂ →
        e₃ ∉ T.edgeFinset' → T.edgeFinset' ⊆ {e₁, e₂, e₃} → T.edgeFinset' = {e₁, e₂} :=
      fun h12 hnot hsub' ↦ Finset.eq_of_subset_of_card_le (fun e he ↦ by
        have hm := hsub' he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl <;>
          [exact Or.inl rfl; exact Or.inr rfl; exact absurd he hnot])
        (by rw [Finset.card_pair h12, hc2])
    by_cases h01 : s(0, 1) ∈ T.edgeFinset'
    · by_cases h02 : s(0, 2) ∈ T.edgeFinset'
      · by_cases h12 : s(1, 2) ∈ T.edgeFinset'
        · exfalso
          have hle := Finset.card_le_card (show ({s(0, 1), s(0, 2), s(1, 2)} :
              Finset (Sym2 (Fin 3))) ⊆ T.edgeFinset' from fun e he ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption)
          have hc3 : ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 3 := by decide
          omega
        · exact Or.inr (Or.inr (Or.inl (htwo (by decide) h12 hsub)))
      · exact Or.inr (Or.inr (Or.inr (htwo (by decide) h02 fun e he ↦ by
          have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)))
    · exact Or.inr (Or.inl (htwo (by decide) h01 fun e he ↦ by
        have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto))
  · left
    have hv : T.verts = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_pair (by decide)] at hcard
    have hc1 : T.edgeFinset'.card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc1
    have he_set : e ∈ T.edgeSet := Subgraph.mem_edgeFinset'.mp (he ▸ Finset.mem_singleton_self e)
    have he_eq : e = s(0, 1) := by
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ T.verts := T.edge_vert he_set; have hb : b ∈ T.verts := T.edge_vert he_set.symm
      rw [hv] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl (T.adj_sub he_set).ne | rfl | rw [Sym2.eq_swap]
    rw [he, he_eq]

private lemma isDirectedSteinerFlow_fin_three_of {xDir : Fin 3 → Fin 3 → ℝ}
    {y : Fin 3 → Fin 3 → Fin 3 → ℝ} (hx0 : ∀ a, xDir a a = 0)
    (hxBin : ∀ a b, a ≠ b → Optimization.IsBinary (xDir a b))
    (hxAnti : ∀ a b, xDir a b + xDir b a ≤ 1) (hy0 : ∀ k a, y k a a = 0)
    (hyBin : ∀ k a b, a ≠ b → Optimization.IsBinary (y k a b))
    (hfc : ∀ k : Fin 3, k ≠ 0 → ∀ j : Fin 3,
      (∑ i : Fin 3, if j ≠ i then y k j i else 0) -
        (∑ i : Fin 3, if i ≠ j then y k i j else 0) =
        if j = 0 then 1 else if j = k then -1 else 0)
    (hle : ∀ k a b, k ≠ 0 → a ≠ b → y k a b ≤ xDir a b) :
    (⊤ : SimpleGraph (Fin 3)).IsDirectedSteinerFlow {0, 1, 2} 0 xDir y := by
  rw [isDirectedSteinerFlow_iff]
  refine ⟨fun a b ↦ ⟨fun h ↦ hxBin a b h, fun h ↦
      (show a = b by simpa [top_adj] using h) ▸ hx0 a⟩,
    fun a b _ ↦ hxAnti a b,
    fun k _ _ a b ↦ ⟨fun h ↦ hyBin k a b h, fun h ↦
      (show a = b by simpa [top_adj] using h) ▸ hy0 k a⟩,
    fun k _ hkr j ↦ hfc k hkr j, fun k _ hkr a b hadj ↦ hle k a b hkr hadj⟩

end Helpers

/-! ### 1. Literal root-commodity inclusion (`k ∈ Q` instead of `k ∈ Q \ {r}`) -/

section RootCommodityDiscrepancy

/-- **Statement discrepancy 1 counterexample on `K_2` (`Fin 2`, connected)**: with `Q = {0, 1}`,
`r = 0`, and `l ≡ 1 ≤ u ≡ 2`, imposing literal multi-commodity flow conservation for all `k ∈ Q`
(including `k = 0`) is infeasible, whereas `SimpleGraph.IsUndirectedSteinerFlow` is feasible and
matches `Papers.arxiv_2101_03347.optDetSteinerCost`. Cross-references
`Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow` and
`Papers.arxiv_2101_03347.sInf_detStpUndirectedFlow_eq_optDetSteinerCost`. -/
theorem not_exists_literalRootCommodityFlow_fin_two :
    let G := (⊤ : SimpleGraph (Fin 2)); let Q : Finset (Fin 2) := {0, 1}
    let l : Sym2 (Fin 2) → ℝ := fun _ ↦ 1; let u : Sym2 (Fin 2) → ℝ := fun _ ↦ 2
    G.Connected ∧ (0 : Fin 2) ∈ Q ∧ (∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e) ∧
    (¬ ∃ y0 : Fin 2 → Fin 2 → ℝ, ∀ j : Fin 2,
      (∑ i : Fin 2, if G.Adj j i then y0 j i else 0) -
        (∑ i : Fin 2, if G.Adj i j then y0 i j else 0) =
        if j = 0 then 1 else if j = 0 then -1 else 0) ∧
    (¬ ∃ y : Fin 2 → Fin 2 → Fin 2 → ℝ, ∀ k ∈ Q, ∀ j : Fin 2,
      (∑ i : Fin 2, if G.Adj j i then y k j i else 0) -
        (∑ i : Fin 2, if G.Adj i j then y k i j else 0) =
        if j = 0 then 1 else if j = k then -1 else 0) ∧
    (∃ x y, G.IsUndirectedSteinerFlow Q 0 x y) ∧
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
        z = ∑ e : Sym2 (Fin 2), l e * x e} = optDetSteinerCost G Q l := by
  intro G Q l u
  have hQ0 : (0 : Fin 2) ∈ Q := by simp [Q]
  have hbounds : ∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e := fun _ _ ↦ by dsimp [l, u]; norm_num
  have hno0 : ¬ ∃ y0 : Fin 2 → Fin 2 → ℝ, ∀ j : Fin 2,
      (∑ i : Fin 2, if G.Adj j i then y0 j i else 0) -
        (∑ i : Fin 2, if G.Adj i j then y0 i j else 0) =
        if j = 0 then 1 else if j = 0 then -1 else 0 := by
    rintro ⟨y0, hy0⟩; have h0 := hy0 0; have h1 := hy0 1
    simp [G, top_adj, Fin.sum_univ_two] at h0 h1; linarith
  obtain ⟨T, hT⟩ := steinerTrees_nonempty (V := Fin 2) connected_top Q
  obtain ⟨x, y, hflow, _⟩ := (mem_steinerTrees_iff.mp hT).exists_isUndirectedSteinerFlow hQ0
  refine ⟨connected_top, hQ0, hbounds, hno0, not_exists_literalRootCommodityFlow G hQ0,
    ⟨x, y, hflow⟩, sInf_detStpUndirectedFlow_eq_optDetSteinerCost connected_top hQ0
      fun e he ↦ (hbounds e he).1.le⟩

end RootCommodityDiscrepancy

/-! ### 2. Doubled projection inequality and directed-arc symmetrization -/

section DoubledCouplingDiscrepancy

/-- **Statement discrepancy 2 counterexample on `K_2` (`Fin 2`, connected)**: with `Q = {0, 1}`,
`r = 0`, and `l ≡ 1 ≤ u ≡ 2`, the literal doubled projection `2 * y k u v ≤ xDir u v` on binary
`{0, 1}` variables forces `y = 0` and admits zero solutions, even though `K_2` has a Steiner tree
and the repaired bidirected MILP attains `Papers.arxiv_2101_03347.mmrStpOptVal`. Cross-references
`Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_three` and
`Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`. -/
theorem not_exists_doubledCouplingBinaryFlow_fin_two :
    let G := (⊤ : SimpleGraph (Fin 2)); let Q : Finset (Fin 2) := {0, 1}
    let l : Sym2 (Fin 2) → ℝ := fun _ ↦ 1; let u : Sym2 (Fin 2) → ℝ := fun _ ↦ 2
    G.Connected ∧ (0 : Fin 2) ∈ Q ∧ (∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e) ∧
    (steinerTrees G Q).Nonempty ∧
    (∀ (xDir : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ a b, G.Adj a b → Optimization.IsBinary (xDir a b)) →
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → Optimization.IsBinary (y k a b)) →
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → y k a b + y k a b ≤ xDir a b) →
      ∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → y k a b = 0) ∧
    (¬ ∃ (xDir : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ a b, G.Adj a b → Optimization.IsBinary (xDir a b)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → Optimization.IsBinary (y k a b)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ j : Fin 2,
        (∑ i : Fin 2, if G.Adj j i then y k j i else 0) -
          (∑ i : Fin 2, if G.Adj i j then y k i j else 0) =
          if j = 0 then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → 2 * y k a b ≤ xDir a b)) ∧
    (∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q 0 l u xDir y θ) ∧
    sInf {v : ℝ | ∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q 0 l u xDir y θ ∧
        v = mmrStpMipObj u (G.undirectedOfDirected xDir) θ} =
      mmrStpOptVal G Q l u := by
  intro G Q l u
  have hQ0 : (0 : Fin 2) ∈ Q := by simp [Q]
  have hQ1 : (1 : Fin 2) ∈ Q := by simp [Q]
  have hbounds : ∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e := fun _ _ ↦ by dsimp [l, u]; norm_num
  have hforce : ∀ (xDir : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ a b, G.Adj a b → Optimization.IsBinary (xDir a b)) →
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → Optimization.IsBinary (y k a b)) →
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → y k a b + y k a b ≤ xDir a b) →
      ∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → y k a b = 0 := by
    intro xDir y hxB hyB hcou k hk hkr a b hadj
    have hle := hcou k hk hkr a b hadj; have hx1 := (hxB a b hadj).le_one
    have hyb := hyB k hk hkr a b hadj; rw [Optimization.isBinary_iff] at hyb
    rcases hyb with h0 | h1 <;> [exact h0; (exfalso; linarith)]
  have hinfeas : ¬ ∃ (xDir : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ a b, G.Adj a b → Optimization.IsBinary (xDir a b)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → Optimization.IsBinary (y k a b)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ j : Fin 2,
        (∑ i : Fin 2, if G.Adj j i then y k j i else 0) -
          (∑ i : Fin 2, if G.Adj i j then y k i j else 0) =
          if j = 0 then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → 2 * y k a b ≤ xDir a b) := by
    rintro ⟨xDir, y, hxBin, hyBin, hfc, hcou⟩
    have hy0 := hforce xDir y hxBin hyBin
      (fun k hk hkr a b hadj ↦ by linarith [hcou k hk hkr a b hadj]) 1 hQ1 (by decide)
    have h0 := hfc 1 hQ1 (by decide) 0
    simp [G, top_adj, Fin.sum_univ_two, hy0 0 1 (by decide), hy0 1 0 (by decide)] at h0
  obtain ⟨T, hT⟩ := steinerTrees_nonempty (V := Fin 2) connected_top Q
  obtain ⟨xDir, y, θ, hfeas, _⟩ :=
    exists_isDirectedMMRSTPMIPFeasible_of_isSteinerTree hQ0 l u (mem_steinerTrees_iff.mp hT)
  refine ⟨connected_top, hQ0, hbounds, ⟨T, hT⟩, hforce, hinfeas, ⟨xDir, y, θ, hfeas⟩,
    sInf_directedMmrStpMipObj_eq_mmrStpOptVal connected_top hQ0
      fun e he ↦ ⟨(hbounds e he).1.le, (hbounds e he).2⟩⟩

/-- **Symmetrized directed-arc coupling doubles deterministic cost on `K_2`**: replacing
`y_{ij}^k + y_{ij}^k ≤ x_{ij}` by `y_{ij}^k + y_{ji}^k ≤ x_{ij}` while keeping directed arc
variables `x_{ij}` forces both `xDir 0 1 = 1` and `xDir 1 0 = 1` on `K_2` (`Q = {0, 1}`, `r = 0`,
`c ≡ 1`), making the objective `2 ≠ 1 = optDetSteinerCost G Q c`. -/
theorem exists_symmetrizedDirectedArc_doubles_cost_fin_two :
    let G := (⊤ : SimpleGraph (Fin 2))
    let Q : Finset (Fin 2) := {0, 1}
    let c : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
    let SymFlow : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → Fin 2 → ℝ) → Prop := fun xDir y ↦
      (∀ a b, (G.Adj a b → Optimization.IsBinary (xDir a b)) ∧ (¬ G.Adj a b → xDir a b = 0)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b,
        (G.Adj a b → Optimization.IsBinary (y k a b)) ∧ (¬ G.Adj a b → y k a b = 0)) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ j : Fin 2,
        (∑ i : Fin 2, if G.Adj j i then y k j i else 0) -
          (∑ i : Fin 2, if G.Adj i j then y k i j else 0) =
          if j = 0 then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ 0 → ∀ a b, G.Adj a b → y k a b + y k b a ≤ xDir a b)
    G.Connected ∧
    (0 : Fin 2) ∈ Q ∧
    (∀ e ∈ G.edgeSet, 0 < c e) ∧
    optDetSteinerCost G Q c = 1 ∧
    (∀ xDir y, SymFlow xDir y →
      xDir 0 1 = 1 ∧ xDir 1 0 = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, c s(i, j) * xDir i j) = 2) ∧
    (∃ xDir y, SymFlow xDir y ∧ y 1 0 1 = 1 ∧ xDir 0 1 = 1 ∧ xDir 1 0 = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, c s(i, j) * xDir i j) = 2) ∧
    (2 : ℝ) ≠ optDetSteinerCost G Q c := by
  intro G Q c SymFlow
  have hQ0 : (0 : Fin 2) ∈ Q := by simp [Q]
  have hQ1 : (1 : Fin 2) ∈ Q := by simp [Q]
  have hcpos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ _ ↦ by dsimp [c]; norm_num
  have hTreeCost : ∀ T ∈ steinerTrees G Q, steinerEdgeCost c T = 1 := fun T hT ↦ by
    rw [mem_steinerTrees_iff] at hT
    have hv : T.verts = Set.univ := by
      ext v; simp only [Set.mem_univ, iff_true]; fin_cases v <;> exact hT.subset_verts (by simp [Q])
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    rw [steinerEdgeCost_apply]; simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc1 : T.edgeFinset'.card = 1 := by omega
    rw [hc1]; norm_num
  have hOpt : optDetSteinerCost G Q c = 1 := by
    obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty (V := Fin 2) connected_top Q
    exact le_antisymm ((optDetSteinerCost_le hT₀).trans_eq (hTreeCost T₀ hT₀))
      (le_optDetSteinerCost connected_top fun T hT ↦ (hTreeCost T hT).ge)
  have hForce : ∀ xDir y, SymFlow xDir y →
      xDir 0 1 = 1 ∧ xDir 1 0 = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, c s(i, j) * xDir i j) = 2 := by
    rintro xDir y ⟨hxSpec, hySpec, hfc, hcou⟩
    have hfc0 := hfc 1 hQ1 (by decide) 0; simp [G, top_adj, Fin.sum_univ_two] at hfc0
    have hy01_bin := (hySpec 1 hQ1 (by decide) 0 1).1 (by decide)
    have hy10_bin := (hySpec 1 hQ1 (by decide) 1 0).1 (by decide)
    rw [Optimization.isBinary_iff] at hy01_bin hy10_bin
    have hy01_eq : y 1 0 1 = 1 := by
      rcases hy01_bin with h0 | h1 <;> rcases hy10_bin with h0' | h1' <;> linarith
    have hy10_eq : y 1 1 0 = 0 := by linarith
    have hx01_eq : xDir 0 1 = 1 := ((hxSpec 0 1).1 (by decide)).eq_one_of_ne_zero fun h0 ↦ by
      linarith [hcou 1 hQ1 (by decide) 0 1 (by decide)]
    have hx10_eq : xDir 1 0 = 1 := ((hxSpec 1 0).1 (by decide)).eq_one_of_ne_zero fun h0 ↦ by
      linarith [hcou 1 hQ1 (by decide) 1 0 (by decide)]
    refine ⟨hx01_eq, hx10_eq, ?_⟩
    simp [c, Fin.sum_univ_two, (hxSpec 0 0).2 (G.loopless.irrefl 0),
      (hxSpec 1 1).2 (G.loopless.irrefl 1), hx01_eq, hx10_eq]; norm_num
  let xDir : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a ≠ b then 1 else 0
  let y : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k a b ↦ if k = 1 ∧ a = 0 ∧ b = 1 then 1 else 0
  have hSym : SymFlow xDir y :=
    ⟨fun a b ↦ ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ by
        simp [xDir, show a = b by simpa [G, top_adj] using h]⟩,
      fun k _ _ a b ↦ ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ by
        have hab : a = b := by simpa [G, top_adj] using h
        subst hab; fin_cases a <;> simp [y]⟩,
      fun k hk _ j ↦ by
        have hk1 : k = 1 := by fin_cases k <;> simp_all
        subst hk1; fin_cases j <;> simp [G, top_adj, y, Fin.sum_univ_two],
      fun k hk _ a b hadj ↦ by
        have hab : a ≠ b := G.ne_of_adj hadj
        fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [xDir, y]⟩
  obtain ⟨hx01, hx10, hsum⟩ := hForce xDir y hSym
  refine ⟨connected_top, hQ0, hcpos, hOpt, hForce,
    ⟨xDir, y, hSym, by simp [y], hx01, hx10, hsum⟩, by rw [hOpt]; norm_num⟩

end DoubledCouplingDiscrepancy

/-! ### 3. Same-root directed-arc worst-case scenario mismatch on `K_3` -/

section SameRootDirectedArcDiscrepancy

/-- **Statement discrepancy 3 counterexample with common root `r = 0` on `K_3` (`Fin 3`,
connected)**: for `Q = {0, 1, 2}`, fixed root `r = 0`, and `l ≡ 1`, `u ≡ 10` (`0 < l < u`), the
paths `T_x` (`0 — 1 — 2`) and `T_z` (`0 — 2 — 1`) admit valid
`SimpleGraph.IsDirectedSteinerFlow Q 0` orientations `xDir` and `zDir` with the **same** root `0`.
Opposing orientations on `s(1, 2)` make the literal directed-arc sum `2 ≠ 11` and inflate regret to
`18 > 9 = mmrStpOptVal G Q l u`. Cross-references
`Papers.arxiv_2101_03347.exists_directedArcInnerCost_ne_worstCase_fin_three` and
`Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`. -/
theorem exists_sameRoot_directedArc_regret_mismatch_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3)); let Q : Finset (Fin 3) := {0, 1, 2}
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1; let u : Sym2 (Fin 3) → ℝ := fun _ ↦ 10
    let T_x := G.subgraphOfAdj (by decide : G.Adj 0 1) ⊔ G.subgraphOfAdj (by decide : G.Adj 1 2)
    let T_z := G.subgraphOfAdj (by decide : G.Adj 0 2) ⊔ G.subgraphOfAdj (by decide : G.Adj 2 1)
    G.Connected ∧ (0 : Fin 3) ∈ Q ∧ (∀ e ∈ G.edgeSet, 0 < l e ∧ l e < u e) ∧
    T_x ∈ steinerTrees G Q ∧ T_z ∈ steinerTrees G Q ∧
    mmrStpOptVal G Q l u = 9 ∧ steinerRobustCost G Q l u T_x = 9 ∧
    steinerEdgeCost (worstCaseSteinerScenario l u T_x) T_z = 11 ∧
    (∃ xDir yx zDir yz,
      G.IsDirectedSteinerFlow Q 0 xDir yx ∧
      G.IsDirectedSteinerFlow Q 0 zDir yz ∧
      (∀ e, G.undirectedOfDirected xDir e = 1 ↔ e ∈ T_x.edgeSet) ∧
      (∀ e, G.undirectedOfDirected zDir e = 1 ↔ e ∈ T_z.edgeSet) ∧
      xDir 0 1 = 1 ∧ xDir 1 2 = 1 ∧ zDir 0 2 = 1 ∧ zDir 2 1 = 1 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) = 2 ∧
      (2 : ℝ) ≠ steinerEdgeCost (worstCaseSteinerScenario l u T_x) T_z ∧
      (∑ i : Fin 3, ∑ j : Fin 3, u s(i, j) * xDir i j) -
        (∑ i : Fin 3, ∑ j : Fin 3,
          (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) = 18 ∧
      mmrStpOptVal G Q l u <
        (∑ i : Fin 3, ∑ j : Fin 3, u s(i, j) * xDir i j) -
          (∑ i : Fin 3, ∑ j : Fin 3,
            (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) ∧
      ∀ θ : ℝ, θ ≤ (∑ i : Fin 3, ∑ j : Fin 3,
          (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) →
        18 ≤ (∑ i : Fin 3, ∑ j : Fin 3, u s(i, j) * xDir i j) - θ) ∧
    sInf {v : ℝ | ∃ xDir y θ, IsDirectedMMRSTPMIPFeasible G Q 0 l u xDir y θ ∧
        v = mmrStpMipObj u (G.undirectedOfDirected xDir) θ} =
      mmrStpOptVal G Q l u := by
  intro G Q l u T_x T_z
  have hQ0 : (0 : Fin 3) ∈ Q := by simp [Q]
  have hbounds : ∀ e ∈ G.edgeSet, 0 < l e ∧ l e < u e := fun _ _ ↦ by dsimp [l, u]; norm_num
  have hTx_pair := isSteinerTree_path_fin_three (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) Q
  have hTz_pair := isSteinerTree_path_fin_three (a := 0) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) Q
  have hTx_mem : T_x ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hTx_pair.1
  have hTz_mem : T_z ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr hTz_pair.1
  have hTx_fin : T_x.edgeFinset' = {s(0, 1), s(1, 2)} := hTx_pair.2
  have hTz_fin : T_z.edgeFinset' = {s(0, 2), s(1, 2)} := by
    rw [hTz_pair.2, Sym2.eq_swap (a := 2) (b := 1)]
  have hCasesQ : ∀ T ∈ steinerTrees G Q,
      T.edgeFinset' = {s(0, 2), s(1, 2)} ∨ T.edgeFinset' = {s(0, 1), s(0, 2)} ∨
      T.edgeFinset' = {s(0, 1), s(1, 2)} := fun T hT ↦ by
    rw [mem_steinerTrees_iff] at hT
    have hT01 : G.IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) T :=
      hT.mono_terminals fun v hv ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Q] at hv ⊢
        rcases hv with rfl | rfl <;> simp
    rcases steinerTree_fin_three_edgeFinset'_cases hT01 with h1' | h234
    · have hv : T.verts = Set.univ := by
        ext v; simp only [Set.mem_univ, iff_true]
        fin_cases v <;> exact hT.subset_verts (by simp [Q])
      have hcard := hT.card_edgeFinset'_add_one
      rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, h1'] at hcard
      norm_num at hcard
    · exact h234
  have hCostInner : ∀ T Z : G.Subgraph,
      (T.edgeFinset' = {s(0, 2), s(1, 2)} ∨ T.edgeFinset' = {s(0, 1), s(0, 2)} ∨
        T.edgeFinset' = {s(0, 1), s(1, 2)}) →
      (Z.edgeFinset' = {s(0, 2), s(1, 2)} ∨ Z.edgeFinset' = {s(0, 1), s(0, 2)} ∨
        Z.edgeFinset' = {s(0, 1), s(1, 2)}) →
      steinerEdgeCost u T = 20 ∧
      (T.edgeFinset' ≠ Z.edgeFinset' →
        steinerEdgeCost (worstCaseSteinerScenario l u T) Z = 11) := fun T Z hT hZ ↦
    ⟨by rcases hT with hT' | hT' | hT' <;>
        (rw [steinerEdgeCost_apply, hT', Finset.sum_pair (by decide)]; simp [u]; norm_num),
      fun hne ↦ by
        rcases hT with hT' | hT' | hT' <;> rcases hZ with hZ' | hZ' | hZ' <;>
          first
          | exact absurd (hT'.trans hZ'.symm) hne
          | (rw [steinerEdgeCost_apply, hZ', Finset.sum_pair (by decide)];
              simp [worstCaseSteinerScenario_apply, hT', l, u]; norm_num)⟩
  have hRob_eq_9 : ∀ T ∈ steinerTrees G Q, steinerRobustCost G Q l u T = 9 := fun T hT ↦ by
    have hTC := hCasesQ T hT
    have hSelf : steinerEdgeCost (worstCaseSteinerScenario l u T) T = 20 := by
      rw [steinerEdgeCost_worstCaseSteinerScenario_self]; exact (hCostInner T T hTC hTC).1
    have hOpt11 : optDetSteinerCost G Q (worstCaseSteinerScenario l u T) = 11 := by
      refine le_antisymm ?_ (le_optDetSteinerCost connected_top fun Z hZ ↦ ?_)
      · by_cases heq : T.edgeFinset' = T_z.edgeFinset'
        · exact (optDetSteinerCost_le hTx_mem).trans_eq
            ((hCostInner T T_x hTC (hCasesQ T_x hTx_mem)).2 (by rw [heq, hTz_fin, hTx_fin]; decide))
        · exact (optDetSteinerCost_le hTz_mem).trans_eq
            ((hCostInner T T_z hTC (hCasesQ T_z hTz_mem)).2 heq)
      · by_cases heq : T.edgeFinset' = Z.edgeFinset'
        · rw [steinerEdgeCost_apply, ← heq, ← steinerEdgeCost_apply, hSelf]; norm_num
        · exact ((hCostInner T Z hTC (hCasesQ Z hZ)).2 heq).ge
    rw [steinerRobustCost_eq_sub, (hCostInner T T hTC hTC).1, hOpt11]; norm_num
  have hOptVal9 : mmrStpOptVal G Q l u = 9 :=
    le_antisymm ((mmrStpOptVal_le hTx_mem).trans_eq (hRob_eq_9 T_x hTx_mem))
      (le_mmrStpOptVal connected_top fun T hT ↦ (hRob_eq_9 T hT).ge)
  have hWorst11 : steinerEdgeCost (worstCaseSteinerScenario l u T_x) T_z = 11 :=
    (hCostInner T_x T_z (hCasesQ T_x hTx_mem) (hCasesQ T_z hTz_mem)).2
      (by rw [hTx_fin, hTz_fin]; decide)
  let xDir : Fin 3 → Fin 3 → ℝ := fun a b ↦
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
  let yx : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦
    if (k = 1 ∧ a = 0 ∧ b = 1) ∨ (k = 2 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) then 1 else 0
  let zDir : Fin 3 → Fin 3 → ℝ := fun a b ↦
    if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0
  let yz : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦
    if (k = 2 ∧ a = 0 ∧ b = 2) ∨ (k = 1 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) then 1 else 0
  have hxFlow : G.IsDirectedSteinerFlow Q 0 xDir yx := isDirectedSteinerFlow_fin_three_of
    (fun a ↦ by fin_cases a <;> simp [xDir]) (fun _ _ _ ↦ Optimization.isBinary_ite _)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [xDir])
    (fun k a ↦ by fin_cases k <;> fin_cases a <;> simp [yx])
    (fun _ _ _ _ ↦ Optimization.isBinary_ite _) (fun k hkr j ↦ by
      fin_cases k <;> [exact absurd rfl hkr; (fin_cases j <;> simp [yx, Fin.sum_univ_three]);
        (fin_cases j <;> simp [yx, Fin.sum_univ_three])])
    (fun k a b _ _ ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [xDir, yx])
  have hzFlow : G.IsDirectedSteinerFlow Q 0 zDir yz := isDirectedSteinerFlow_fin_three_of
    (fun a ↦ by fin_cases a <;> simp [zDir]) (fun _ _ _ ↦ Optimization.isBinary_ite _)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [zDir])
    (fun k a ↦ by fin_cases k <;> fin_cases a <;> simp [yz])
    (fun _ _ _ _ ↦ Optimization.isBinary_ite _) (fun k hkr j ↦ by
      fin_cases k <;> [exact absurd rfl hkr; (fin_cases j <;> simp [yz, Fin.sum_univ_three]);
        (fin_cases j <;> simp [yz, Fin.sum_univ_three])])
    (fun k a b _ _ ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [zDir, yz])
  have hxEdge : ∀ e, G.undirectedOfDirected xDir e = 1 ↔ e ∈ T_x.edgeSet := fun e ↦ by
    rw [← Subgraph.mem_edgeFinset', hTx_fin]; induction e using Sym2.ind with | _ a b =>
    rw [undirectedOfDirected_mk]; fin_cases a <;> fin_cases b <;> simp [G, top_adj, xDir]
  have hzEdge : ∀ e, G.undirectedOfDirected zDir e = 1 ↔ e ∈ T_z.edgeSet := fun e ↦ by
    rw [← Subgraph.mem_edgeFinset', hTz_fin]; induction e using Sym2.ind with | _ a b =>
    rw [undirectedOfDirected_mk]; fin_cases a <;> fin_cases b <;> simp [G, top_adj, zDir]
  have hInner2 : (∑ i : Fin 3, ∑ j : Fin 3,
      (l s(i, j) + (u s(i, j) - l s(i, j)) * xDir i j) * zDir i j) = 2 := by
    simp only [Fin.sum_univ_three, l, u, xDir, zDir]; norm_num
  have hOuter20 : (∑ i : Fin 3, ∑ j : Fin 3, u s(i, j) * xDir i j) = 20 := by
    simp only [Fin.sum_univ_three, u, xDir]; norm_num
  refine ⟨connected_top, hQ0, hbounds, hTx_mem, hTz_mem, hOptVal9, hRob_eq_9 T_x hTx_mem,
    hWorst11, ⟨xDir, yx, zDir, yz, hxFlow, hzFlow, hxEdge, hzEdge, by simp [xDir], by simp [xDir],
      by simp [zDir], by simp [zDir], hInner2, by rw [hWorst11]; norm_num,
      by rw [hInner2, hOuter20]; norm_num, by rw [hOptVal9, hInner2, hOuter20]; norm_num,
      fun θ hθ ↦ by rw [hInner2] at hθ; rw [hOuter20]; linarith⟩,
    sInf_directedMmrStpMipObj_eq_mmrStpOptVal connected_top hQ0
      fun e he ↦ ⟨(hbounds e he).1.le, (hbounds e he).2.le⟩⟩

end SameRootDirectedArcDiscrepancy

/-! ### 4. Non-tree flow-polytope cycles and Benders incumbent-index stopping gap -/

section CyclesAndBendersDiscrepancy

/-- **Statement discrepancy 4a counterexample (cyclic feasible flows on `K_3`)**: on `K_3` (`Fin 3`,
connected) with `Q = {0, 1, 2}`, `r = 0`, and `c ≡ 1`, setting `x = 1` on all edges satisfies both
`SimpleGraph.IsUndirectedSteinerFlow` and `SimpleGraph.IsDirectedSteinerFlow`, yet its active
graph equals `⊤` and is not acyclic (while optimal flows achieve `optDetSteinerCost G Q c = 2`).
-/
theorem exists_nonAcyclic_steinerFlow_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3)); let Q : Finset (Fin 3) := {0, 1, 2}
    let c : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let x : Sym2 (Fin 3) → ℝ := fun e ↦ if e ∈ G.edgeSet then 1 else 0
    let xDir : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a < b then 1 else 0
    let y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k a b ↦
      if (k = 1 ∧ a = 0 ∧ b = 1) ∨ (k = 2 ∧ a = 0 ∧ b = 2) then 1 else 0
    G.Connected ∧ (0 : Fin 3) ∈ Q ∧ (∀ e ∈ G.edgeSet, 0 < c e) ∧
    G.IsUndirectedSteinerFlow Q 0 x y ∧ G.IsDirectedSteinerFlow Q 0 xDir y ∧
    G.undirectedOfDirected xDir = x ∧ xDir 0 1 = 1 ∧ xDir 0 2 = 1 ∧ xDir 1 2 = 1 ∧
    fromEdgeSet {e ∈ G.edgeSet | x e = 1} = G ∧
    ¬ (fromEdgeSet {e ∈ G.edgeSet | x e = 1}).IsAcyclic ∧ ¬ (⊤ : G.Subgraph).coe.IsTree ∧
    (∑ e : Sym2 (Fin 3), c e * x e) = 3 ∧ optDetSteinerCost G Q c = 2 ∧
    optDetSteinerCost G Q c < ∑ e : Sym2 (Fin 3), c e * x e := by
  intro G Q c x xDir y
  have hQ0 : (0 : Fin 3) ∈ Q := by simp [Q]
  have hcpos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ _ ↦ by dsimp [c]; norm_num
  have hDir : G.IsDirectedSteinerFlow Q 0 xDir y := isDirectedSteinerFlow_fin_three_of
    (fun a ↦ by fin_cases a <;> simp [xDir]) (fun _ _ _ ↦ Optimization.isBinary_ite _)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [xDir])
    (fun k a ↦ by fin_cases k <;> fin_cases a <;> simp [y])
    (fun _ _ _ _ ↦ Optimization.isBinary_ite _) (fun k hkr j ↦ by
      fin_cases k <;> [exact absurd rfl hkr; (fin_cases j <;> simp [y, Fin.sum_univ_three]);
        (fin_cases j <;> simp [y, Fin.sum_univ_three])])
    (fun k a b _ _ ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [xDir, y])
  have hUndEq : G.undirectedOfDirected xDir = x := by
    ext e; induction e using Sym2.ind with | _ a b =>
    rw [undirectedOfDirected_mk]; fin_cases a <;> fin_cases b <;> simp [G, top_adj, xDir, x]
  have hActiveEq : fromEdgeSet {e ∈ G.edgeSet | x e = 1} = G := by
    ext a b; simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, x, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not, ne_eq]
    exact ⟨fun ⟨⟨h, _⟩, _⟩ ↦ h, fun h ↦ ⟨⟨h, h⟩, G.ne_of_adj h⟩⟩
  have hNotAcyc : ¬ G.IsAcyclic := fun ha ↦ by
    have hle := ha.ncard_edgeSet_add_one_le_card
    have he : G.edgeSet.ncard = 3 := by rw [← coe_edgeFinset (G := G), Set.ncard_coe_finset]; decide
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega
  have hNotAcycAct : ¬ (fromEdgeSet {e ∈ G.edgeSet | x e = 1}).IsAcyclic := by
    rw [hActiveEq]; exact hNotAcyc
  have hNotTree : ¬ (⊤ : G.Subgraph).coe.IsTree := fun htree ↦
    hNotAcyc (htree.isAcyclic.comap Subgraph.topIso.symm.toHom Subgraph.topIso.symm.injective)
  have hCostX : (∑ e : Sym2 (Fin 3), c e * x e) = 3 := by
    rw [← hUndEq, sum_sym2_mul_undirectedOfDirected c fun a b h ↦ hDir.xDir_eq_zero h]
    simp only [Fin.sum_univ_three, c, xDir]; norm_num
  have hTreeCost : ∀ T ∈ steinerTrees G Q, steinerEdgeCost c T = 2 := fun T hT ↦ by
    rw [mem_steinerTrees_iff] at hT
    have hv : T.verts = Set.univ := by
      ext v; simp only [Set.mem_univ, iff_true]; fin_cases v <;> exact hT.subset_verts (by simp [Q])
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    rw [steinerEdgeCost_apply]; simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc2 : T.edgeFinset'.card = 2 := by omega
    rw [hc2]; norm_num
  have hOpt2 : optDetSteinerCost G Q c = 2 := by
    obtain ⟨T₀, hT₀⟩ := steinerTrees_nonempty (V := Fin 3) connected_top Q
    exact le_antisymm ((optDetSteinerCost_le hT₀).trans_eq (hTreeCost T₀ hT₀))
      (le_optDetSteinerCost connected_top fun T hT ↦ (hTreeCost T hT).ge)
  refine ⟨connected_top, hQ0, hcpos, hUndEq ▸ hDir.toUndirected, hDir, hUndEq, by simp [xDir],
    by simp [xDir], by simp [xDir], hActiveEq, hNotAcycAct, hNotTree, hCostX, hOpt2, by linarith⟩

private def bendersErratum_u (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 6 else if e = s(0, 2) then 2 else 5

private def bendersErratum_T3 : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
  (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 0) ⊔
    (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)

private lemma bendersErratum_u_apply (e : Sym2 (Fin 3)) :
    bendersErratum_u e = if e = s(0, 1) then 6 else if e = s(0, 2) then 2 else 5 := rfl

private lemma bendersErratum_T3_pair :
    (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
      bendersErratum_T3 ∧ bendersErratum_T3.edgeFinset' = {s(0, 1), s(0, 2)} := by
  have h := isSteinerTree_path_fin_three (a := 1) (b := 0) (c := 2)
    (by decide) (by decide) (by decide) ({0, 1} : Finset (Fin 3))
  exact ⟨h.1, by rw [bendersErratum_T3, h.2, Sym2.eq_swap (a := 1) (b := 0)]⟩

private lemma bendersErratum_T1_fin :
    directTerminalSubgraph.edgeFinset' = {s(0, 1)} := by
  ext e; simp [directTerminalSubgraph_def]

private lemma bendersErratum_T2_fin :
    steinerNodeSubgraph.edgeFinset' = {s(0, 2), s(1, 2)} := by
  ext e; simp [steinerNodeSubgraph_def, or_comm]

private lemma bendersErratum_table {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : T ∈ steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3))) :
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let cS : (⊤ : SimpleGraph (Fin 3)).Subgraph →
        (⊤ : SimpleGraph (Fin 3)).Subgraph → ℝ :=
      fun X Z ↦ steinerEdgeCost (worstCaseSteinerScenario l bendersErratum_u X) Z
    (steinerEdgeCost bendersErratum_u T = 6 ∧ cS T bendersErratum_T3 = 7 ∧
      cS T steinerNodeSubgraph = 2 ∧ cS T directTerminalSubgraph = 6) ∨
    (steinerEdgeCost bendersErratum_u T = 7 ∧ cS T bendersErratum_T3 = 3 ∧
      cS T steinerNodeSubgraph = 7 ∧ cS T directTerminalSubgraph = 1) ∨
    (steinerEdgeCost bendersErratum_u T = 8 ∧ cS T bendersErratum_T3 = 8 ∧
      cS T steinerNodeSubgraph = 3 ∧ cS T directTerminalSubgraph = 6) ∨
    (steinerEdgeCost bendersErratum_u T = 11 ∧ cS T bendersErratum_T3 = 7 ∧
      cS T steinerNodeSubgraph = 6 ∧ cS T directTerminalSubgraph = 6) := by
  intro l cS
  have hcT3 : ∀ X, cS X bendersErratum_T3 =
      worstCaseSteinerScenario l bendersErratum_u X s(0, 1) +
        worstCaseSteinerScenario l bendersErratum_u X s(0, 2) := fun X ↦ by
    change steinerEdgeCost _ bendersErratum_T3 = _
    rw [steinerEdgeCost_apply, bendersErratum_T3_pair.2, Finset.sum_pair (by decide)]
  have hcT2 : ∀ X, cS X steinerNodeSubgraph =
      worstCaseSteinerScenario l bendersErratum_u X s(0, 2) +
        worstCaseSteinerScenario l bendersErratum_u X s(1, 2) := fun X ↦ by
    change steinerEdgeCost _ steinerNodeSubgraph = _
    rw [steinerEdgeCost_apply, bendersErratum_T2_fin, Finset.sum_pair (by decide)]
  have hcT1 : ∀ X, cS X directTerminalSubgraph =
      worstCaseSteinerScenario l bendersErratum_u X s(0, 1) := fun X ↦ by
    change steinerEdgeCost _ directTerminalSubgraph = _
    rw [steinerEdgeCost_apply, bendersErratum_T1_fin, Finset.sum_singleton]
  have hU2 : ∀ {e₁ e₂ : Sym2 (Fin 3)}, e₁ ≠ e₂ → T.edgeFinset' = {e₁, e₂} →
      steinerEdgeCost bendersErratum_u T = bendersErratum_u e₁ + bendersErratum_u e₂ :=
    fun hne hE ↦ by rw [steinerEdgeCost_apply, hE, Finset.sum_pair hne]
  rcases steinerTree_fin_three_edgeFinset'_cases (mem_steinerTrees_iff.mp hT) with
    hT' | hT' | hT' | hT'
  · left; refine ⟨by simp [steinerEdgeCost_apply, hT', bendersErratum_u_apply], ?_, ?_, ?_⟩ <;>
      [ (simp [hcT3, worstCaseSteinerScenario_apply, hT', l, bendersErratum_u_apply]; norm_num);
        (simp [hcT2, worstCaseSteinerScenario_apply, hT', l]; norm_num);
        simp [hcT1, worstCaseSteinerScenario_apply, hT', bendersErratum_u_apply] ]
  · right; left
    refine ⟨by rw [hU2 (by decide) hT']; simp [bendersErratum_u_apply]; norm_num, ?_, ?_, ?_⟩ <;>
      [ (simp [hcT3, worstCaseSteinerScenario_apply, hT', l, bendersErratum_u_apply]; norm_num);
        (simp [hcT2, worstCaseSteinerScenario_apply, hT', bendersErratum_u_apply]; norm_num);
        simp [hcT1, worstCaseSteinerScenario_apply, hT', l] ]
  · right; right; left
    refine ⟨by rw [hU2 (by decide) hT']; simp [bendersErratum_u_apply]; norm_num, ?_, ?_, ?_⟩ <;>
      [ (simp [hcT3, worstCaseSteinerScenario_apply, hT', bendersErratum_u_apply]; norm_num);
        (simp [hcT2, worstCaseSteinerScenario_apply, hT', l, bendersErratum_u_apply]; norm_num);
        simp [hcT1, worstCaseSteinerScenario_apply, hT', bendersErratum_u_apply] ]
  · right; right; right
    refine ⟨by rw [hU2 (by decide) hT']; simp [bendersErratum_u_apply]; norm_num, ?_, ?_, ?_⟩ <;>
      [ (simp [hcT3, worstCaseSteinerScenario_apply, hT', l, bendersErratum_u_apply]; norm_num);
        (simp [hcT2, worstCaseSteinerScenario_apply, hT', l, bendersErratum_u_apply]; norm_num);
        simp [hcT1, worstCaseSteinerScenario_apply, hT', bendersErratum_u_apply] ]

private lemma bendersErratum_subproblem_opts :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    optDetSteinerCost G Q
        (worstCaseSteinerScenario l bendersErratum_u directTerminalSubgraph) = 2 ∧
    optDetSteinerCost G Q
        (worstCaseSteinerScenario l bendersErratum_u steinerNodeSubgraph) = 1 := by
  intro G Q l
  have hT₁_mem : directTerminalSubgraph ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph
  have hT₂_mem : steinerNodeSubgraph ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_steinerNodeSubgraph
  refine ⟨le_antisymm ((optDetSteinerCost_le hT₂_mem).trans_eq ?_)
      (le_optDetSteinerCost connected_top fun Z hZ ↦ ?_),
    le_antisymm ((optDetSteinerCost_le hT₁_mem).trans_eq ?_)
      (le_optDetSteinerCost connected_top fun Z hZ ↦ ?_)⟩
  · simp [steinerEdgeCost_apply, bendersErratum_T2_fin, worstCaseSteinerScenario_apply,
      bendersErratum_T1_fin, l]; norm_num
  · rcases steinerTree_fin_three_edgeFinset'_cases (mem_steinerTrees_iff.mp hZ) with
      hZ' | hZ' | hZ' | hZ' <;> first
      | (rw [steinerEdgeCost_apply, hZ', Finset.sum_singleton];
          simp [worstCaseSteinerScenario_apply, bendersErratum_T1_fin, bendersErratum_u_apply];
          norm_num)
      | (rw [steinerEdgeCost_apply, hZ', Finset.sum_pair (by decide)];
          simp [worstCaseSteinerScenario_apply, bendersErratum_T1_fin, l, bendersErratum_u_apply];
          norm_num)
  · simp [steinerEdgeCost_apply, bendersErratum_T1_fin, worstCaseSteinerScenario_apply,
      bendersErratum_T2_fin, l]
  · rcases steinerTree_fin_three_edgeFinset'_cases (mem_steinerTrees_iff.mp hZ) with
      hZ' | hZ' | hZ' | hZ' <;> first
      | (rw [steinerEdgeCost_apply, hZ', Finset.sum_singleton];
          simp [worstCaseSteinerScenario_apply, bendersErratum_T2_fin, l])
      | (rw [steinerEdgeCost_apply, hZ', Finset.sum_pair (by decide)];
          simp [worstCaseSteinerScenario_apply, bendersErratum_T2_fin, l, bendersErratum_u_apply];
          done)
      | (rw [steinerEdgeCost_apply, hZ', Finset.sum_pair (by decide)];
          simp [worstCaseSteinerScenario_apply, bendersErratum_T2_fin, bendersErratum_u_apply];
          norm_num)

private lemma bendersErratum_T1_vals :
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let cS : (⊤ : SimpleGraph (Fin 3)).Subgraph →
        (⊤ : SimpleGraph (Fin 3)).Subgraph → ℝ :=
      fun X Z ↦ steinerEdgeCost (worstCaseSteinerScenario l bendersErratum_u X) Z
    steinerEdgeCost bendersErratum_u directTerminalSubgraph = 6 ∧
    cS directTerminalSubgraph bendersErratum_T3 = 7 ∧
    cS directTerminalSubgraph steinerNodeSubgraph = 2 ∧
    cS directTerminalSubgraph directTerminalSubgraph = 6 := by
  intro l cS
  have hT₁_mem : directTerminalSubgraph ∈
      steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
    mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph
  rcases bendersErratum_table hT₁_mem with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  all_goals
    exfalso; simp [steinerEdgeCost_apply, bendersErratum_T1_fin, bendersErratum_u_apply] at h

private lemma bendersErratum_T2_vals :
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let cS : (⊤ : SimpleGraph (Fin 3)).Subgraph →
        (⊤ : SimpleGraph (Fin 3)).Subgraph → ℝ :=
      fun X Z ↦ steinerEdgeCost (worstCaseSteinerScenario l bendersErratum_u X) Z
    steinerEdgeCost bendersErratum_u steinerNodeSubgraph = 7 ∧
    cS steinerNodeSubgraph bendersErratum_T3 = 3 ∧
    cS steinerNodeSubgraph steinerNodeSubgraph = 7 ∧
    cS steinerNodeSubgraph directTerminalSubgraph = 1 := by
  intro l cS
  have hT₂_mem : steinerNodeSubgraph ∈
      steinerTrees (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
    mem_steinerTrees_iff.mpr isSteinerTree_steinerNodeSubgraph
  rcases bendersErratum_table hT₂_mem with ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩
  · exfalso; simp [steinerEdgeCost_apply, bendersErratum_T2_fin, bendersErratum_u_apply] at h
    norm_num at h
  · exact h
  all_goals
    exfalso; simp [steinerEdgeCost_apply, bendersErratum_T2_fin, bendersErratum_u_apply] at h
    norm_num at h

/-- **Statement discrepancy 4b counterexample (Benders stopping criterion must use incumbent
minimum)**: on `K_3` (`Fin 3`, connected) with `Q = {0, 1}`, `l ≡ 1`, and `u = (6, 2, 5)`, a valid
Benders trajectory satisfying all hypotheses of
`Papers.arxiv_2101_03347.mmrBenders_finite_termination` has `lb 0 < ub 0` and at step `1` attains
`lb 1 = mmrStpOptVal G Q l u = ub 1 = 4` while `lb 1 < 6 = steinerRobustCost G Q l u (X 1)`. -/
theorem exists_benders_nonterm_zX_gt_incumbentMin :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let u : Sym2 (Fin 3) → ℝ := fun e ↦
      if e = s(0, 1) then 6 else if e = s(0, 2) then 2 else 5
    G.Connected ∧ Q.Nonempty ∧ (∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e) ∧
    ∃ (Γ₀ : Set G.Subgraph) (Γ : ℕ → Set G.Subgraph) (X : ℕ → G.Subgraph)
      (θ : ℕ → ℝ) (Y : ℕ → G.Subgraph),
      Γ₀ ⊆ steinerTrees G Q ∧ Γ₀.Nonempty ∧ Γ 0 = Γ₀ ∧
      (∀ h, Γ (h + 1) ⊆ steinerTrees G Q) ∧ (∀ h, Γ h ⊆ Γ (h + 1)) ∧
      (∀ h, mmrBendersMasterFeasible G Q l u (Γ h) (X h) (θ h)) ∧
      (∀ h, IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
        {p | mmrBendersMasterFeasible G Q l u (Γ h) p.1 p.2} (X h, θ h)) ∧
      (∀ h, Y h ∈ steinerTrees G Q) ∧
      (∀ h, IsMinOn (steinerEdgeCost (worstCaseSteinerScenario l u (X h)))
        (steinerTrees G Q) (Y h)) ∧
      (∀ h, mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h →
        Y h ∈ Γ (h + 1)) ∧
      mmrBendersMasterObj u (X 0) (θ 0) < mmrBendersUBSequence G Q l u X 0 ∧
      mmrBendersMasterObj u (X 1) (θ 1) = mmrStpOptVal G Q l u ∧
      mmrBendersUBSequence G Q l u X 1 = mmrStpOptVal G Q l u ∧
      mmrBendersMasterLB G Q l u (Γ 1) = mmrStpOptVal G Q l u ∧
      mmrBendersMasterObj u (X 1) (θ 1) < steinerRobustCost G Q l u (X 1) ∧
      IsMMRSTPOptimal G Q l u (X 0) ∧ ¬ IsMMRSTPOptimal G Q l u (X 1) := by
  intro G Q l u
  have huEq : u = bendersErratum_u := funext fun _ ↦ rfl
  have hQne : Q.Nonempty := ⟨0, by simp [Q]⟩
  have hbounds : ∀ e ∈ G.edgeSet, 0 < l e ∧ l e ≤ u e := fun e _ ↦ by
    dsimp [l, u]; split_ifs <;> norm_num
  let T₁ := directTerminalSubgraph
  let T₂ := steinerNodeSubgraph
  let T₃ := bendersErratum_T3
  have hT₁_mem : T₁ ∈ steinerTrees G Q :=
    mem_steinerTrees_iff.mpr isSteinerTree_directTerminalSubgraph
  have hT₂_mem : T₂ ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr isSteinerTree_steinerNodeSubgraph
  have hT₃_mem : T₃ ∈ steinerTrees G Q := mem_steinerTrees_iff.mpr bendersErratum_T3_pair.1
  let cS : G.Subgraph → G.Subgraph → ℝ :=
    fun T Z ↦ steinerEdgeCost (worstCaseSteinerScenario l u T) Z
  have hTable : ∀ T ∈ steinerTrees G Q,
      (steinerEdgeCost u T = 6 ∧ cS T T₃ = 7 ∧ cS T T₂ = 2 ∧ cS T T₁ = 6) ∨
      (steinerEdgeCost u T = 7 ∧ cS T T₃ = 3 ∧ cS T T₂ = 7 ∧ cS T T₁ = 1) ∨
      (steinerEdgeCost u T = 8 ∧ cS T T₃ = 8 ∧ cS T T₂ = 3 ∧ cS T T₁ = 6) ∨
      (steinerEdgeCost u T = 11 ∧ cS T T₃ = 7 ∧ cS T T₂ = 6 ∧ cS T T₁ = 6) :=
    fun T hT ↦ by rw [huEq]; exact bendersErratum_table hT
  obtain ⟨hCostU_T₁, hS1_all⟩ := bendersErratum_T1_vals
  obtain ⟨hCostU_T₂, hS2_all⟩ := bendersErratum_T2_vals
  have ⟨hS1_opt, hS2_opt⟩ := bendersErratum_subproblem_opts
  rw [← huEq] at hCostU_T₁ hS1_all hCostU_T₂ hS2_all hS1_opt hS2_opt
  have hRob_T₁ : steinerRobustCost G Q l u T₁ = 4 := by
    rw [steinerRobustCost_eq_sub, hCostU_T₁, hS1_opt]; norm_num
  have hRob_T₂ : steinerRobustCost G Q l u T₂ = 6 := by
    rw [steinerRobustCost_eq_sub, hCostU_T₂, hS2_opt]; norm_num
  have hRob_ge4 : ∀ T ∈ steinerTrees G Q, 4 ≤ steinerRobustCost G Q l u T := fun T hT ↦ by
    rw [steinerRobustCost_eq_sub]
    rcases hTable T hT with ⟨hU, _, h2, _⟩ | ⟨hU, _, _, h1⟩ | ⟨hU, _, h2, _⟩ | ⟨hU, _, _, h1⟩ <;>
      [linarith [optDetSteinerCost_le (c := worstCaseSteinerScenario l u T) hT₂_mem, h2];
       linarith [optDetSteinerCost_le (c := worstCaseSteinerScenario l u T) hT₁_mem, h1];
       linarith [optDetSteinerCost_le (c := worstCaseSteinerScenario l u T) hT₂_mem, h2];
       linarith [optDetSteinerCost_le (c := worstCaseSteinerScenario l u T) hT₁_mem, h1]]
  have hOptVal4 : mmrStpOptVal G Q l u = 4 := le_antisymm
    ((mmrStpOptVal_le hT₁_mem).trans_eq hRob_T₁) (le_mmrStpOptVal connected_top hRob_ge4)
  let Γ₀ : Set G.Subgraph := {T₃}
  let Γ : ℕ → Set G.Subgraph | 0 => {T₃} | 1 => {T₃, T₂} | _ + 2 => {T₃, T₂, T₁}
  let X : ℕ → G.Subgraph | 0 => T₁ | 1 => T₂ | _ + 2 => T₁
  let θ : ℕ → ℝ | 0 => 7 | 1 => 3 | _ + 2 => 2
  let Y : ℕ → G.Subgraph | 0 => T₂ | 1 => T₁ | _ + 2 => T₂
  have hΓ₀Sub : Γ₀ ⊆ steinerTrees G Q := fun Z hZ ↦ (Set.mem_singleton_iff.mp hZ) ▸ hT₃_mem
  have hΓSuccSub : ∀ h, Γ (h + 1) ⊆ steinerTrees G Q := fun h Z hZ ↦ by
    rcases h with _ | _ <;> simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ <;>
      rcases hZ with rfl | rfl | rfl <;> assumption
  have hΓMono : ∀ h, Γ h ⊆ Γ (h + 1) := fun h Z hZ ↦ by
    rcases h with _ | _ | _ <;> [simp_all [Γ];
      (simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ ⊢;
        rcases hZ with rfl | rfl <;> simp); exact hZ]
  have hMasterFeas : ∀ h, mmrBendersMasterFeasible G Q l u (Γ h) (X h) (θ h) := fun h ↦ by
    rw [mmrBendersMasterFeasible_iff]; rcases h with _ | _ | _
    · exact ⟨hT₁_mem, fun Z hZ ↦ by rw [Set.mem_singleton_iff.mp hZ]; exact hS1_all.1.ge⟩
    · refine ⟨hT₂_mem, fun Z hZ ↦ ?_⟩
      simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl <;> [exact hS2_all.1.ge; linarith [hS2_all.2.1]]
    · refine ⟨hT₁_mem, fun Z hZ ↦ ?_⟩
      simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl <;> [linarith [hS1_all.1]; exact hS1_all.2.1.ge;
        linarith [hS1_all.2.2]]
  have hMasterMin : ∀ h, IsMinOn (fun p : G.Subgraph × ℝ ↦ mmrBendersMasterObj u p.1 p.2)
      {p | mmrBendersMasterFeasible G Q l u (Γ h) p.1 p.2} (X h, θ h) := fun h ↦ by
    rw [isMinOn_iff]; rintro ⟨T, θ'⟩ hFeas
    rw [Set.mem_ofPred_eq, mmrBendersMasterFeasible_iff] at hFeas; obtain ⟨hT, hCuts⟩ := hFeas
    change mmrBendersMasterObj u (X h) (θ h) ≤ mmrBendersMasterObj u T θ'
    rw [mmrBendersMasterObj_apply, mmrBendersMasterObj_apply]; rcases h with _ | _ | m
    · change steinerEdgeCost u T₁ - 7 ≤ _
      rcases hTable T hT with ⟨hU, h3, _, _⟩ | ⟨hU, h3, _, _⟩ | ⟨hU, h3, _, _⟩ |
        ⟨hU, h3, _, _⟩ <;> linarith [hCostU_T₁, hCuts T₃ (by simp [Γ]), h3]
    · change steinerEdgeCost u T₂ - 3 ≤ _
      rcases hTable T hT with ⟨hU, h3, h2, _⟩ | ⟨hU, h3, h2, _⟩ | ⟨hU, h3, h2, _⟩ |
        ⟨hU, h3, h2, _⟩ <;> linarith [hCostU_T₂, hCuts T₃ (by simp [Γ]), hCuts T₂ (by simp [Γ]),
          h3, h2]
    · change steinerEdgeCost u T₁ - 2 ≤ _
      rcases hTable T hT with ⟨hU, _, h2, h1⟩ | ⟨hU, _, h2, h1⟩ | ⟨hU, _, h2, h1⟩ |
        ⟨hU, _, h2, h1⟩ <;> linarith [hCostU_T₁, hCuts T₂ (by simp [Γ]), hCuts T₁ (by simp [Γ]),
          h2, h1]
  have hYMem : ∀ h, Y h ∈ steinerTrees G Q := fun h ↦ by rcases h with _ | _ | _ <;> assumption
  have hYOpt : ∀ h, IsMinOn (steinerEdgeCost (worstCaseSteinerScenario l u (X h)))
      (steinerTrees G Q) (Y h) := fun h Z hZ ↦ by
    rcases h with _ | _ | _
    · change steinerEdgeCost (worstCaseSteinerScenario l u T₁) T₂ ≤
        steinerEdgeCost (worstCaseSteinerScenario l u T₁) Z
      exact ((hS1_all.2.1.trans hS1_opt.symm).trans_le (optDetSteinerCost_le hZ))
    · change steinerEdgeCost (worstCaseSteinerScenario l u T₂) T₁ ≤
        steinerEdgeCost (worstCaseSteinerScenario l u T₂) Z
      exact ((hS2_all.2.2.trans hS2_opt.symm).trans_le (optDetSteinerCost_le hZ))
    · change steinerEdgeCost (worstCaseSteinerScenario l u T₁) T₂ ≤
        steinerEdgeCost (worstCaseSteinerScenario l u T₁) Z
      exact ((hS1_all.2.1.trans hS1_opt.symm).trans_le (optDetSteinerCost_le hZ))
  have hSep : ∀ h, mmrBendersMasterObj u (X h) (θ h) < mmrBendersUBSequence G Q l u X h →
      Y h ∈ Γ (h + 1) := fun h _ ↦ by rcases h with _ | _ | _ <;> simp [Y, Γ]
  have hLB0 : mmrBendersMasterObj u (X 0) (θ 0) = -1 := by
    rw [mmrBendersMasterObj_apply]; change steinerEdgeCost u T₁ - 7 = -1; linarith [hCostU_T₁]
  have hLB1 : mmrBendersMasterObj u (X 1) (θ 1) = 4 := by
    rw [mmrBendersMasterObj_apply]; change steinerEdgeCost u T₂ - 3 = 4; linarith [hCostU_T₂]
  have hUB1 : mmrBendersUBSequence G Q l u X 1 = 4 := by
    rw [mmrBendersUBSequence_succ, mmrBendersUBSequence_zero,
      PaperLib.Optimization.bendersUpperBoundUpdate_apply]
    change min (steinerRobustCost G Q l u T₁) (steinerRobustCost G Q l u T₂) = 4
    rw [hRob_T₁, hRob_T₂]; norm_num
  have hTerm := mmrBenders_finite_termination connected_top hQne hΓ₀Sub ⟨T₃, Set.mem_singleton _⟩
    rfl hΓSuccSub hΓMono hMasterFeas hMasterMin hYMem hYOpt hSep
  have hMasterLB1 : mmrBendersMasterLB G Q l u (Γ 1) = 4 := ((hTerm.1 1).1).trans hLB1
  have hOptX0 : IsMMRSTPOptimal G Q l u (X 0) := isMMRSTPOptimal_iff.mpr
    ⟨hT₁_mem, isMinOn_iff.mpr fun T hT ↦ hRob_T₁.le.trans (hRob_ge4 T hT)⟩
  have hNotOptX1 : ¬ IsMMRSTPOptimal G Q l u (X 1) := fun hOpt ↦ by
    have hle : steinerRobustCost G Q l u T₂ ≤ steinerRobustCost G Q l u T₁ := hOpt.isMinOn hT₁_mem
    linarith [hRob_T₁, hRob_T₂]
  refine ⟨connected_top, hQne, hbounds, Γ₀, Γ, X, θ, Y, hΓ₀Sub, ⟨T₃, Set.mem_singleton _⟩, rfl,
    hΓSuccSub, hΓMono, hMasterFeas, hMasterMin, hYMem, hYOpt, hSep,
    by rw [mmrBendersUBSequence_zero]; change _ < steinerRobustCost G Q l u T₁
       linarith [hLB0, hRob_T₁],
    by rw [hLB1, hOptVal4], by rw [hUB1, hOptVal4], hMasterLB1.trans hOptVal4.symm,
    by change _ < steinerRobustCost G Q l u T₂; linarith [hLB1, hRob_T₂], hOptX0, hNotOptX1⟩

end CyclesAndBendersDiscrepancy

end Papers.arxiv_2101_03347

end
