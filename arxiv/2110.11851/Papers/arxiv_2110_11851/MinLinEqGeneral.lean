module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.MinLinEqDefs
import Papers.arxiv_2110_11851.MinLinEqBranch3
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `NP`-Hardness of General-Graph `\minLinEqQ` (`arXiv:2110.11851`, Theorem 5.2 Stage 1)

Combines the `q = 2` direct reduction and the `q ≥ 3` clique-plus-midpoint gadget from
`MinLinEqBranch3.lean` to prove unconditional `NP`-hardness of general-graph `\minLinEqQ`
(`minLinEq_npHard`) for every `q ≥ 2`.

## Main results

* `maxCutToMinLinEq_mem_iff`: `x ∈ SimpleMaxCut ↔ maxCutToMinLinEq q x ∈ MinLinEq q` (`2 ≤ q`).
* `polyTimeReducible_SimpleMaxCut_MinLinEq`: `SimpleMaxCut ≤_p MinLinEq q` for all `2 ≤ q`.
* `minLinEq_npHard`: `MinLinEq q` is `NP`-hard for all `2 ≤ q`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity

section MinLinEqNPHardness

private theorem list_map_range_getD {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

/-- Correctness of `maxCutToMinLinEq q` for every `q ≥ 2`. -/
theorem maxCutToMinLinEq_mem_iff {q : ℕ} (hq : 2 ≤ q) (x : SimpleMaxCutInstance) :
    x ∈ SimpleMaxCut ↔ maxCutToMinLinEq q x ∈ MinLinEq q := by
  classical
  have : NeZero q := ⟨by omega⟩
  let G := x.graph
  let vs := G.distinctVertices
  let n := vs.length
  let K := x.bound
  let Gfin := simpleMaxCutFinGraph G
  have hmG : graphEdgeCount G vs n = Gfin.edgeFinset.card :=
    graphEdgeCount_eq_card_edgeFinset G
  -- Case 1: `K = 0`.
  by_cases hK0 : K = 0
  · have hc1 : (K == 0) = true := beq_iff_eq.mpr hK0
    rw [maxCutToMinLinEq_eq]
    dsimp only [G, vs, n, K] at hc1 ⊢
    simp only [hc1, ↓reduceIte]
    constructor
    · intro _
      rw [mem_MinLinEq_iff]
      let y0 : MinLinEqInstance := ⟨1, [[false]], [[0]], 0⟩
      have h0 : (y0.toLinearEq q).toUG.unsatCount (fun _ => 0) = 0 := by
        rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj := SimpleGraph.mem_edgeFinset.mp
            ((UniqueGamesInstance.mem_unsatEdges ..).mp he).1
          have hu : u.val < 1 := u.isLt; have hv : v.val < 1 := v.isLt
          have huv : u.val = v.val := by omega
          exact y0.toGraph.ne_of_adj hadj (Fin.ext huv)
      exact ((y0.toLinearEq q).toUG.optVal_le _).trans_eq h0
    · intro _
      exact ⟨∅, by rw [show x.bound = K from rfl, hK0]; exact Nat.zero_le _⟩
  have hK0' : (K == 0) = false := beq_false_of_ne hK0
  -- Case 2: `n < 2` or `mG < K`.
  by_cases hsmall : n < 2 ∨ Gfin.edgeFinset.card < K
  · have hc2 : (decide (n < 2) || decide (Gfin.edgeFinset.card < K)) = true := by
      rcases hsmall with h | h <;> simp [h]
    have hred : maxCutToMinLinEq q x =
        ⟨3, [[false, true, true], [true, false, true], [true, true, false]],
          [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 0⟩ := by
      rw [maxCutToMinLinEq_eq]
      dsimp only [G, vs, n, K] at hK0' hc2 hmG ⊢
      simp only [hK0', hmG, hc2, Bool.false_eq_true, ↓reduceIte]
    rw [hred]
    have hno_lhs : x ∉ SimpleMaxCut := by
      rw [simpleMaxCut_mem_iff_fin]; rintro ⟨T, hT⟩
      have hle : ((simpleMaxCutFinGraph x.graph).edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card ≤
          Gfin.edgeFinset.card := Finset.card_filter_le _ _
      rcases hsmall with hn2 | hKbig
      · have h0 : Gfin.edgeFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he; induction e using Sym2.ind with
          | _ u v =>
            have hu : u.val < n := u.isLt; have hv : v.val < n := v.isLt
            have huv : u.val = v.val := by omega
            exact Gfin.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he) (Fin.ext huv)
        dsimp only [K] at hK0; omega
      · dsimp only [K] at hKbig; omega
    exact ⟨fun h => (hno_lhs h).elim, fun h => (noGadget_not_mem_MinLinEq hq h).elim⟩
  push Not at hsmall
  obtain ⟨hn2, hKle⟩ := hsmall
  have hc2 : (decide (n < 2) || decide (Gfin.edgeFinset.card < K)) = false := by
    simp [not_lt.mpr hn2, not_lt.mpr hKle]
  -- Case 3: `q = 2`.
  by_cases hq2 : q = 2
  · subst hq2
    have hred : maxCutToMinLinEq 2 x =
        ⟨n,
          (List.range n).map fun u => (List.range n).map fun v =>
            G.adjBool (vs.getD u 0) (vs.getD v 0),
          (List.range n).map fun _ => (List.range n).map fun _ => 1,
          Gfin.edgeFinset.card - K⟩ := by
      rw [maxCutToMinLinEq_eq]
      dsimp only [G, vs, n, K] at hK0' hc2 hmG ⊢
      simp only [hK0', hmG, hc2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [hred, simpleMaxCut_mem_iff_fin, mem_MinLinEq_iff]
    let y : MinLinEqInstance :=
      ⟨n,
        (List.range n).map fun u => (List.range n).map fun v =>
          G.adjBool (vs.getD u 0) (vs.getD v 0),
        (List.range n).map fun _ => (List.range n).map fun _ => 1,
        Gfin.edgeFinset.card - K⟩
    have hgraph_eq : ∀ u v : Fin n, y.toGraph.Adj u v ↔ Gfin.Adj u v := by
      intro u v
      rw [y.toGraph_adj, MinLinEqInstance.hasEdge_eq, simpleMaxCutFinGraph_adj]
      have h1 : (y.adjTable.getD u.val []).getD v.val false =
          G.adjBool (vs.getD u.val 0) (vs.getD v.val 0) := by
        dsimp only [y]
        rw [list_map_range_getD _ _ _ _ u.isLt, list_map_range_getD _ _ _ _ v.isLt]
      have h2 : (y.adjTable.getD v.val []).getD u.val false =
          G.adjBool (vs.getD u.val 0) (vs.getD v.val 0) := by
        have hget : (y.adjTable.getD v.val []).getD u.val false =
            G.adjBool (vs.getD v.val 0) (vs.getD u.val 0) := by
          dsimp only [y]
          rw [list_map_range_getD _ _ _ _ v.isLt, list_map_range_getD _ _ _ _ u.isLt]
        rw [hget]
        cases ha : G.adjBool (vs.getD v.val 0) (vs.getD u.val 0) <;>
          cases hb : G.adjBool (vs.getD u.val 0) (vs.getD v.val 0)
        · rfl
        · rw [Graph.adjBool_eq_false_iff] at ha; rw [Graph.adjBool_eq_true_iff] at hb
          exact (ha hb.symm).elim
        · rw [Graph.adjBool_eq_true_iff] at ha; rw [Graph.adjBool_eq_false_iff] at hb
          exact (hb ha.symm).elim
        · rfl
      rw [h1, h2, Bool.or_self]
      constructor
      · intro h; simp only [Bool.and_eq_true] at h; exact h.2
      · intro h
        have hne : u.val ≠ v.val := fun heq => by
          rw [heq] at h
          exact G.toSimpleGraph.loopless.irrefl _ ((Graph.adjBool_eq_true_iff ..).mp h)
        rw [bne_iff_ne.mpr hne, h]; rfl
    have hrel : ∀ f : Fin n → ZMod 2,
        let T : Finset (Fin n) := Finset.univ.filter fun u => f u = 1
        (y.toLinearEq 2).toUG.unsatCount f +
          (Gfin.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
              fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card =
          Gfin.edgeFinset.card := by
      intro f T
      rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
      have hedge_eq : y.toGraph.edgeFinset = Gfin.edgeFinset := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, hgraph_eq]
      have huns_eq : (y.toLinearEq 2).toUG.unsatEdges f =
          Gfin.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (¬ ((u ∈ T) ≠ (v ∈ T))),
              fun u v => by dsimp only; simp only [ne_comm]⟩ e = true := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          rw [UniqueGamesInstance.mem_unsatEdges, Finset.mem_filter, hedge_eq,
            UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply]
          refine and_congr_right fun hmem => ?_
          have hne : u ≠ v := Gfin.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hmem)
          have hc1 : (y.toLinearEq 2).c u v = 1 := by
            rw [y.toLinearEq_c]; simp only [hne, ↓reduceIte]
            dsimp only [y]
            split_ifs with hlt
            · rw [list_map_range_getD _ _ _ _ u.isLt, list_map_range_getD _ _ _ _ v.isLt]; rfl
            · rw [list_map_range_getD _ _ _ _ v.isLt, list_map_range_getD _ _ _ _ u.isLt]; decide
          rw [hc1]
          simp only [Sym2.lift_mk, decide_eq_true_eq, T, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hu2 : f u = 0 ∨ f u = 1 := by
            generalize f u = z; fin_cases z
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hv2 : f v = 0 ∨ f v = 1 := by
            generalize f v = z; fin_cases z
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hu2 with hu | hu <;> rcases hv2 with hv | hv <;> simp [hu, hv]
      rw [huns_eq]
      have hdisj : Disjoint
          (Gfin.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (¬ ((u ∈ T) ≠ (v ∈ T))),
              fun u v => by dsimp only; simp only [ne_comm]⟩ e = true)
          (Gfin.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
              fun u v => by dsimp only; simp only [ne_comm]⟩ e = true) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1 h2
          exact h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq]; tauto
    constructor
    · rintro ⟨T, hT⟩
      let f : Fin n → ZMod 2 := fun u => if u ∈ T then 1 else 0
      have hT_eq : (Finset.univ.filter fun u : Fin n => f u = 1) = T := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with hu <;> simp [hu]
      have hr := hrel f
      dsimp only at hr; rw [hT_eq] at hr
      set cutT := (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
      have hT' : K ≤ cutT := hT
      have hr' : (y.toLinearEq 2).toUG.unsatCount f + cutT = Gfin.edgeFinset.card := hr
      have hle : (y.toLinearEq 2).toUG.unsatCount f ≤ Gfin.edgeFinset.card - K := by omega
      exact ((y.toLinearEq 2).toUG.optVal_le f).trans hle
    · intro hopt
      obtain ⟨f, hf⟩ := (y.toLinearEq 2).toUG.exists_optimal
      let T : Finset (Fin n) := Finset.univ.filter fun u => f u = 1
      set cutT := (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
      have hr : (y.toLinearEq 2).toUG.unsatCount f + cutT = Gfin.edgeFinset.card := hrel f
      have hopt' : (y.toLinearEq 2).toUG.unsatCount f ≤ Gfin.edgeFinset.card - K := by
        rw [hf]; exact hopt
      refine ⟨T, ?_⟩
      change K ≤ cutT
      omega
  -- Case 4: `3 ≤ q`.
  have hq3 : 3 ≤ q := by omega
  have hq2' : (q == 2) = false := beq_false_of_ne hq2
  have hred : maxCutToMinLinEq q x =
      let M := n * n + 2 * n + 2
      let N := n + 2 * M + 2 * n * n
      ⟨N,
        (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
        (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
        n * M + 2 * Gfin.edgeFinset.card - K⟩ := by
    rw [maxCutToMinLinEq_eq]
    dsimp only [G, vs, n, K] at hK0' hc2 hmG ⊢
    simp only [hK0', hmG, hc2, hq2', Bool.false_eq_true, ↓reduceIte]
  rw [hred, simpleMaxCut_mem_iff_fin]
  exact maxCutToMinLinEq_branch3_iff hq3 x hn2 (Nat.pos_of_ne_zero hK0) hKle

/-- Polynomial-time many-one reduction `SimpleMaxCut ≤_p MinLinEq q` for every `q ≥ 2`. -/
theorem polyTimeReducible_SimpleMaxCut_MinLinEq {q : ℕ} (hq : 2 ≤ q) :
    PolyTimeReducible encSimpleMaxCut encMinLinEq SimpleMaxCut (MinLinEq q) :=
  ⟨maxCutToMinLinEq q, computableInPolyTime_maxCutToMinLinEq q, maxCutToMinLinEq_mem_iff hq⟩

/-- General-graph `\minLinEqQ` is `NP`-hard for every `q ≥ 2`. -/
theorem minLinEq_npHard {q : ℕ} (hq : 2 ≤ q) : NPHard encMinLinEq (MinLinEq q) :=
  SimpleMaxCut_npHard.trans (polyTimeReducible_SimpleMaxCut_MinLinEq hq)

end MinLinEqNPHardness

end Papers.arxiv_2110_11851
