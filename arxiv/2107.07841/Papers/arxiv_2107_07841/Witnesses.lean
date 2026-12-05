module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.GoelLowerBound
public import Papers.arxiv_2107_07841.LowerBound
public import Papers.arxiv_2107_07841.HardInstance

/-!
# Non-Degenerate Intended-Domain Witnesses

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for the
main structures, predicates, and algorithmic models introduced in the formalization of
Konrad and Naidu (`arXiv:2107.07841`):
- A concrete `(r = 2, t = 4)`-Ruzsa-Szemerédi bipartite graph on `Fin 4 × Fin 4` (an 8-cycle
  partitioned into four induced matchings of size 2 that pair into two disjoint perfect matchings).
- Concrete non-degenerate instances of `LambdaSetup (Fin 4) (Fin 4)` (`N = 4, r = 2, r' = 1, t = 2`)
  and `LambdaPlusSetup (Fin 4) (Fin 4)` (`N = 4, r = 2, r' = 1, t = 1` with nonempty `nearPerfect`
  and `completionF`).
- A concrete intended-domain execution witness of Algorithms 1–3 on `hardInstanceGraph 3`
  (12 vertices, `μ(G) = 6`, first-pass greedy matching of size `3`), showing that Algorithm 3 finds
  a genuine 3-augmenting path and produces a strictly larger valid matching of size `≥ 4`.
- Concrete `TwoPassGreedyStreaming` and `RandomizedTwoPassGreedy` witnesses.
-/

namespace Papers.arxiv_2107_07841

public section

/-! ### 1. Concrete `(2, 4)`-Ruzsa-Szemerédi Graph, `LambdaSetup`, and `LambdaPlusSetup` -/

section ConcreteRS

private def rsM0 : Finset (Fin 4 × Fin 4) := {(0, 0), (2, 2)}
private def rsM0' : Finset (Fin 4 × Fin 4) := {(1, 1), (3, 3)}
private def rsM1 : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}
private def rsM1' : Finset (Fin 4 × Fin 4) := {(1, 2), (3, 0)}

/-- Concrete 8-cycle bipartite graph on `Fin 4 × Fin 4`, partitioned into four induced matchings
of size `2` that pair into two disjoint perfect matchings `rsM0 ∪ rsM0'` and `rsM1 ∪ rsM1'`. -/
def witnessRSGraph : BipartiteGraph (Fin 4) (Fin 4) :=
  ⟨rsM0 ∪ rsM0' ∪ rsM1 ∪ rsM1'⟩

/-- `witnessRSGraph` is a genuine `(2, 4)`-Ruzsa-Szemerédi graph on `8` vertices with `8` edges
and every vertex of degree `2`. -/
theorem witnessRSGraph_isRuzsaSzemeredi : witnessRSGraph.IsRuzsaSzemerediGraph 2 4 := by
  rw [BipartiteGraph.isRuzsaSzemerediGraph_iff]
  let fam : Fin 4 → Finset (Fin 4 × Fin 4) := ![rsM0, rsM0', rsM1, rsM1']
  refine ⟨fam, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [fam, rsM0, rsM0', rsM1, rsM1']
  · intro e
    simp only [witnessRSGraph, Finset.mem_union]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  · intro i
    fin_cases i <;> decide
  · intro i
    rw [BipartiteGraph.isInducedMatching_iff_bipartite, BipartiteGraph.isMatching_iff]
    fin_cases i <;>
      refine ⟨⟨by decide, by decide, by decide⟩, by decide⟩

private def witnessSubRSGraph : BipartiteGraph (Fin 4) (Fin 4) := ⟨rsM0 ∪ rsM1⟩

private def equivX0 : Fin 2 ≃ {b : Fin 4 // b ∉ BipartiteGraph.rightVerts rsM0} where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun b := match b.1, b.2 with
    | 1, _ => ⟨0, by decide⟩
    | 3, _ => ⟨1, by decide⟩
    | 0, hv => False.elim (hv (by decide))
    | 2, hv => False.elim (hv (by decide))
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by
    rcases b with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv (by decide))
    · rfl
    · exact False.elim (hv (by decide))
    · rfl

private def equivX1 : Fin 2 ≃ {b : Fin 4 // b ∉ BipartiteGraph.rightVerts rsM1} where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
  invFun b := match b.1, b.2 with
    | 0, _ => ⟨0, by decide⟩
    | 2, _ => ⟨1, by decide⟩
    | 1, hv => False.elim (hv (by decide))
    | 3, hv => False.elim (hv (by decide))
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by
    rcases b with ⟨v, hv⟩
    fin_cases v
    · rfl
    · exact False.elim (hv (by decide))
    · rfl
    · exact False.elim (hv (by decide))

private def equivY01 : Fin 2 ≃ {a : Fin 4 // a ∉ BipartiteGraph.leftVerts rsM0} where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun a := match a.1, a.2 with
    | 1, _ => ⟨0, by decide⟩
    | 3, _ => ⟨1, by decide⟩
    | 0, hv => False.elim (hv (by decide))
    | 2, hv => False.elim (hv (by decide))
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv (by decide))
    · rfl
    · exact False.elim (hv (by decide))
    · rfl

private def equivY1 : Fin 2 ≃ {a : Fin 4 // a ∉ BipartiteGraph.leftVerts rsM1} where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  invFun a := match a.1, a.2 with
    | 1, _ => ⟨0, by decide⟩
    | 3, _ => ⟨1, by decide⟩
    | 0, hv => False.elim (hv (by decide))
    | 2, hv => False.elim (hv (by decide))
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv (by decide))
    · rfl
    · exact False.elim (hv (by decide))
    · rfl

/-- Non-degenerate intended-domain witness of `LambdaSetup (Fin 4) (Fin 4)` with
`N = 4, r = 2, r' = 1, t = 2` (two induced matchings sharing left vertices `{0, 2}`). -/
def witnessLambdaSetup : LambdaSetup (Fin 4) (Fin 4) where
  N := 4
  r := 2
  r' := 1
  t := 2
  G_RS := witnessSubRSGraph
  M := ![rsM0, rsM1]
  cardA := by decide
  cardB := by decide
  hr' := by omega
  ht_pos := by omega
  hdisj := fun i j hne => by fin_cases i <;> fin_cases j <;> simp_all [rsM0, rsM1]
  hpart := fun e => by
    simp only [witnessSubRSGraph, Finset.mem_union, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  hcard := fun i => by fin_cases i <;> decide
  hind := fun i => by
    rw [BipartiteGraph.isInducedMatching_iff_bipartite, BipartiteGraph.isMatching_iff]
    fin_cases i <;> refine ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  eX := fun s => match s with
    | ⟨0, _⟩ => equivX0
    | ⟨1, _⟩ => equivX1
  eY := fun s => match s with
    | ⟨0, _⟩ => equivY01
    | ⟨1, _⟩ => equivY1

/-- Non-degenerate intended-domain witness of `LambdaPlusSetup (Fin 4) (Fin 4)` with
`N = 4, r = 2, r' = 1, t = 1`, nonempty `nearPerfect = {(0, 0), (2, 2)}`, and nonempty
`completionF = {(1, 1), (3, 3)}`. -/
def witnessLambdaPlusSetup : LambdaPlusSetup (Fin 4) (Fin 4) where
  N := 4
  r := 2
  r' := 1
  t := 1
  G_RS := ⟨rsM1⟩
  M := fun _ => rsM1
  cardA := by decide
  cardB := by decide
  hr' := by omega
  ht_pos := by omega
  hdisj := fun i j hne => False.elim (hne (Subsingleton.elim i j))
  hpart := fun e => by simp
  hcard := fun _ => by decide
  hind := fun _ => by
    rw [BipartiteGraph.isInducedMatching_iff_bipartite, BipartiteGraph.isMatching_iff]
    exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  eX := fun _ => equivX1
  eY := fun _ => equivY1
  nearPerfect := rsM0
  completionF := rsM0'
  hNP_disj_F := by decide
  hP_match := by
    rw [BipartiteGraph.isMatching_iff]
    exact ⟨by decide, by decide, by decide⟩
  hP_perfect := by decide
  hNP_cross := fun _ => by decide

/-- Joint non-vacuity of `LambdaSetup` and `LambdaPlusSetup`: `witnessLambdaPlusSetup.fixedP` is
a maximal matching of size `4` in every sampled augmented graph `G⁺`, while `μ(G) ≥ 5`. -/
theorem witness_lambdaPlus_nondegenerate (a : witnessLambdaPlusSetup.AliceInput)
    (s : Fin witnessLambdaPlusSetup.t) :
    witnessLambdaPlusSetup.t = 1 ∧
    (witnessLambdaPlusSetup.graphPlus a s).IsMaximalMatching witnessLambdaPlusSetup.fixedP ∧
    witnessLambdaPlusSetup.fixedP.card = 4 ∧
    5 ≤ (witnessLambdaPlusSetup.toLambdaSetup.graph a s).matchingNumber :=
  ⟨rfl, witnessLambdaPlusSetup.isMaximalMatching_fixedP a s, witnessLambdaPlusSetup.card_fixedP,
    witnessLambdaPlusSetup.toLambdaSetup.matchingNumber_ge a s⟩

end ConcreteRS

/-! ### 2. Concrete Execution Witness of Algorithms 1–3 on `hardInstanceGraph 3` -/

section ConcreteAlgorithm

private theorem witness_mainAlgo_augments_aux
    (G : BipartiteGraph (HardVert 3) (HardVert 3))
    (π : List (HardVert 3 × HardVert 3))
    (M SL SR : Finset (HardVert 3 × HardVert 3))
    (hG : G = hardInstanceGraph 3)
    (hπ : π = hardInstanceStream 3)
    (hM : M = greedyMatching π)
    (hSL : SL = mainAlgoSL π M M 1)
    (hSR : SR = mainAlgoSR π M M 1) :
    IsEdgeStream G π ∧
    G.matchingNumber = 6 ∧
    M.card = 3 ∧
    ∃ Q ⊆ mainAlgoCandidatePaths SL SR M,
      IsVertexDisjointPathSet Q ∧
      G.IsMatching (mainAlgoAugment M Q) ∧
      4 ≤ (mainAlgoAugment M Q).card := by
  have hstream : IsEdgeStream G π := by rw [hG, hπ]; exact isEdgeStream_hardInstance 3
  have hmu : G.matchingNumber = 6 := by rw [hG]; exact matchingNumber_hardInstance 3
  have hM_eq : M = hardInstanceM 3 := by rw [hM, hπ]; exact greedyMatching_hardInstance 3
  have hM_card : M.card = 3 := by rw [hM_eq, card_hardInstanceM]
  have hMmax : G.IsMaximalMatching M := by
    rw [hM]; exact isMaximalMatching_greedyMatching hstream
  have hMm : G.IsMatching M := (BipartiteGraph.isMaximalMatching_iff.mp hMmax).1
  let p0 : ThreeAugPath (HardVert 3) (HardVert 3) :=
    ⟨Sum.inl 1, Sum.inr 1, Sum.inl 1, Sum.inr 1⟩
  have hp0_mem : p0 ∈ mainAlgoCandidatePaths SL SR M := by
    rw [mem_mainAlgoCandidatePaths_iff]
    have hpredL : (fun e : HardVert 3 × HardVert 3 =>
        decide (e.1 ∈ BipartiteGraph.leftVerts (hardInstanceM 3) ∧
          e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts (hardInstanceM 3))) =
        (fun e => e.1.isLeft && e.2.isRight) := by
      funext ⟨u, v⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_leftVerts_hardInstanceM,
        mem_rightVerts_hardInstanceM]
      cases u <;> cases v <;> simp
    have hpredR : (fun e : HardVert 3 × HardVert 3 =>
        decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts (hardInstanceM 3) ∧
          e.2 ∈ BipartiteGraph.rightVerts (hardInstanceM 3))) =
        (fun e => e.1.isRight && e.2.isLeft) := by
      funext ⟨u, v⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_leftVerts_hardInstanceM,
        mem_rightVerts_hardInstanceM]
      cases u <;> cases v <;> simp
    have hL : (Sum.inl (1 : Fin 3), Sum.inr (1 : Fin 3)) ∈
        mainAlgoSL (hardInstanceStream 3) (hardInstanceM 3) (hardInstanceM 3) 1 := by
      rw [mainAlgoSL_eq, substream_eq_filter, hpredL]
      have hlist : (hardInstanceStream 3).filter (fun e => e.1.isLeft && e.2.isRight) =
          [(Sum.inl 2, Sum.inr 0), (Sum.inl 2, Sum.inr 1), (Sum.inl 2, Sum.inr 2),
           (Sum.inl 1, Sum.inr 0), (Sum.inl 1, Sum.inr 1), (Sum.inl 0, Sum.inr 0)] := rfl
      rw [hlist]
      have hcalc : greedySemiMatching 1
          ([(Sum.inl 2, Sum.inr 0), (Sum.inl 2, Sum.inr 1), (Sum.inl 2, Sum.inr 2),
            (Sum.inl 1, Sum.inr 0), (Sum.inl 1, Sum.inr 1), (Sum.inl 0, Sum.inr 0)] :
            List (HardVert 3 × HardVert 3)) =
          ({(Sum.inl 2, Sum.inr 0), (Sum.inl 1, Sum.inr 1)} :
            Finset (HardVert 3 × HardVert 3)) := by decide
      rw [hcalc]
      simp
    have hM1 : (Sum.inl (1 : Fin 3), Sum.inl (1 : Fin 3)) ∈ hardInstanceM 3 :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hR : (Sum.inr (1 : Fin 3), Sum.inl (1 : Fin 3)) ∈
        mainAlgoSR (hardInstanceStream 3) (hardInstanceM 3) (hardInstanceM 3) 1 := by
      rw [mainAlgoSR_eq, substream_eq_filter, hpredR]
      refine Finset.mem_map.mpr ⟨(Sum.inl (1 : Fin 3), Sum.inr (1 : Fin 3)), ?_, rfl⟩
      have hlist : ((hardInstanceStream 3).filter
            (fun e => e.1.isRight && e.2.isLeft)).map Prod.swap =
          [(Sum.inl 0, Sum.inr 2), (Sum.inl 1, Sum.inr 2), (Sum.inl 2, Sum.inr 2),
           (Sum.inl 0, Sum.inr 1), (Sum.inl 1, Sum.inr 1), (Sum.inl 0, Sum.inr 0)] := rfl
      rw [hlist]
      have hcalc : greedySemiMatching 1
          ([(Sum.inl 0, Sum.inr 2), (Sum.inl 1, Sum.inr 2), (Sum.inl 2, Sum.inr 2),
            (Sum.inl 0, Sum.inr 1), (Sum.inl 1, Sum.inr 1), (Sum.inl 0, Sum.inr 0)] :
            List (HardVert 3 × HardVert 3)) =
          ({(Sum.inl 0, Sum.inr 2), (Sum.inl 1, Sum.inr 1)} :
            Finset (HardVert 3 × HardVert 3)) := by decide
      rw [hcalc]
      simp
    rw [hSL, hSR, hπ, hM_eq]
    exact ⟨hL, hM1, hR⟩
  have hQsub : ({p0} : Finset (ThreeAugPath (HardVert 3) (HardVert 3))) ⊆
      mainAlgoCandidatePaths SL SR M := by
    intro q hq
    rw [Finset.mem_singleton] at hq
    rwa [hq]
  have hQdisj : IsVertexDisjointPathSet
      ({p0} : Finset (ThreeAugPath (HardVert 3) (HardVert 3))) := by
    rw [isVertexDisjointPathSet_iff]
    intro p₁ h₁ p₂ h₂ hne
    rw [Finset.mem_singleton] at h₁ h₂
    exact False.elim (hne (h₁.trans h₂.symm))
  have hSL_sub : SL ⊆ (mainAlgoGL G M M).edges := by
    rw [hSL]
    exact (BipartiteGraph.isSemiMatching_iff.mp (isSemiMatching_greedySemiMatching
      (G := mainAlgoGL G M M) 1
      (π := substream π (BipartiteGraph.leftVerts M) (Finset.univ \ BipartiteGraph.rightVerts M))
      fun e he => by
        have h := mem_substream_iff.mp he
        exact BipartiteGraph.mem_induce_edges.mpr
          ⟨(isEdgeStream_iff.mp hstream).2 e |>.mp h.1, h.2.1, h.2.2⟩)).1
  have hSR_sub : SR ⊆ (mainAlgoGR G M M).edges := fun e he => by
    rw [hSR] at he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    have hsemi := BipartiteGraph.isSemiMatching_iff.mp (isSemiMatching_greedySemiMatching
      (G := (mainAlgoGR G M M).swap) 1
      (π := (substream π (Finset.univ \ BipartiteGraph.leftVerts M)
        (BipartiteGraph.rightVerts M)).map Prod.swap)
      fun x hx => by
        rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩
        have h := mem_substream_iff.mp hx'
        exact BipartiteGraph.mem_swap_edges.mpr (BipartiteGraph.mem_induce_edges.mpr
          ⟨(isEdgeStream_iff.mp hstream).2 x' |>.mp h.1, h.2.1, h.2.2⟩))
    exact BipartiteGraph.mem_swap_edges.mp (hsemi.1 he')
  have haug := mainAlgoAugment_isMatching_and_card hMm Finset.Subset.rfl hSL_sub hSR_sub
    hQsub hQdisj
  refine ⟨hstream, hmu, hM_card, {p0}, hQsub, hQdisj, haug.1, ?_⟩
  rw [haug.2, hM_card, Finset.card_singleton]

/-- Non-degenerate execution witness of Algorithms 1–3 on `hardInstanceGraph 3` (`12` vertices,
`μ(G) = 6`):
- `hardInstanceStream 3` is a valid edge stream;
- First-pass `Greedy` returns `M = hardInstanceM 3` of size `3` (strictly sub-optimal);
- With `d = 1` and `M' = M`, Algorithm 3 finds a genuine 3-augmenting path in `𝒫` and augments `M`
  to a strictly larger valid matching of size at least `4` in `hardInstanceGraph 3`. -/
theorem witness_mainAlgo_augments :
    let G := hardInstanceGraph 3
    let π := hardInstanceStream 3
    let M := greedyMatching π
    let SL := mainAlgoSL π M M 1
    let SR := mainAlgoSR π M M 1
    IsEdgeStream G π ∧
    G.matchingNumber = 6 ∧
    M.card = 3 ∧
    ∃ Q ⊆ mainAlgoCandidatePaths SL SR M,
      IsVertexDisjointPathSet Q ∧
      G.IsMatching (mainAlgoAugment M Q) ∧
      4 ≤ (mainAlgoAugment M Q).card :=
  witness_mainAlgo_augments_aux _ _ _ _ _ rfl rfl rfl rfl rfl

end ConcreteAlgorithm

/-! ### 3. Concrete Streaming Algorithm Witness -/

section ConcreteStreaming

/-- Concrete deterministic two-pass greedy-first streaming algorithm on `HardVert 2 × HardVert 2`
that computes `Greedy` in pass 1 and outputs the first-pass matching using `0` bits of extra
second-pass state (`SpaceLE 16 0`). -/
@[expose]
def witnessTwoPassGreedy : TwoPassGreedyStreaming Unit (HardVert 2) (HardVert 2) where
  pass2 M :=
    { init := ()
      update := fun _ _ => ()
      output := fun _ => M }

/-- `witnessTwoPassGreedy` (and its deterministic `RandomizedTwoPassGreedy` lift `PMF.pure`)
uses `0` bits of second-pass space and achieves a `1/2`-approximation on `hardInstanceGraph 2`
(`8` vertices, `μ(G) = 4`, output size `2`). -/
theorem witness_streaming_nondegenerate :
    let μ : RandomizedTwoPassGreedy Unit (HardVert 2) (HardVert 2) := PMF.pure witnessTwoPassGreedy
    μ.SpaceLE 16 0 ∧
    (hardInstanceGraph 2).IsMatching (witnessTwoPassGreedy.run (hardInstanceStream 2)) ∧
    (1 / 2 : ℝ) * ((hardInstanceGraph 2).matchingNumber : ℝ) ≤
      ((witnessTwoPassGreedy.run (hardInstanceStream 2)).card : ℝ) := by
  intro μ
  refine ⟨?_, ?_, ?_⟩
  · rw [RandomizedTwoPassGreedy.spaceLE_iff]
    intro alg halg
    have hEq : alg = witnessTwoPassGreedy := by simpa [μ] using halg
    subst hEq
    rw [TwoPassGreedyStreaming.spaceLE_iff]
    intro M
    refine ⟨fun _ => fun i => Fin.elim0 i, fun x _ y _ _ => Subsingleton.elim x y⟩
  · have hrun : witnessTwoPassGreedy.run (hardInstanceStream 2) = hardInstanceM 2 := by
      have hfold : ∀ (l : List (HardVert 2 × HardVert 2)),
          (witnessTwoPassGreedy.pass2 (greedyMatching (hardInstanceStream 2))).state l = () :=
        fun _ => rfl
      simpa [TwoPassGreedyStreaming.run_eq, Cslib.Streaming.Algorithm.run, witnessTwoPassGreedy]
        using greedyMatching_hardInstance 2
    rw [hrun]
    exact (BipartiteGraph.isMaximalMatching_iff.mp (isMaximalMatching_hardInstanceM 2)).1
  · have hrun : witnessTwoPassGreedy.run (hardInstanceStream 2) = hardInstanceM 2 := by
      simpa [TwoPassGreedyStreaming.run_eq, Cslib.Streaming.Algorithm.run, witnessTwoPassGreedy]
        using greedyMatching_hardInstance 2
    rw [hrun, card_hardInstanceM, matchingNumber_hardInstance]
    norm_num

end ConcreteStreaming

end

end Papers.arxiv_2107_07841
