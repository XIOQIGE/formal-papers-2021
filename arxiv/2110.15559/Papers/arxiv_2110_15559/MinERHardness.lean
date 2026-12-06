module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2110_15559.MinEPHardness
public import Papers.arxiv_2110_15559.MinERReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Min-ER HRLQ (Theorem 3, Section 4)

Completes the polynomial-time many-one reduction from `Cslib.Complexity.Clique` to `MinERHRLQ`,
proving **Theorem 3** (`main.tex:257-259, 302-303`) of Changyong Hu and Vijay K. Garg,
*"Minimal Envy Matchings in the Hospitals/Residents Problem with Lower Quotas"*
(`arXiv:2110.15559`) unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2110_15559.trivialNoMinER`: fixed infeasible HRLQ instance (0 residents, 1
  hospital with quota `[1, 1]`).
- `Papers.arxiv_2110_15559.cliqueToMinER`: polynomial-time reduction from `CliqueInstance` to
  `HRLQDecisionInstance`.

## Main results

- `Papers.arxiv_2110_15559.cliqueToMinER_mem_iff`: membership equivalence
  `x ∈ Clique ↔ cliqueToMinER x ∈ MinERHRLQ`.
- `Papers.arxiv_2110_15559.computableInPolyTime_cliqueToMinER`: polynomial-time computability of
  `cliqueToMinER`.
- `Papers.arxiv_2110_15559.polyTimeReducible_Clique_MinERHRLQ`,
  `Papers.arxiv_2110_15559.minERHRLQ_npHard`: **Theorem 3** (`main.tex:257-259`) — Min-ER HRLQ
  is NP-hard.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Correspondence Between `Cslib.Complexity.Clique` and `IsEdgeListClique` -/

/-- Correspondence between `Cslib.Complexity.Clique` and `IsEdgeListClique` on
`canonicalEdges`. -/
theorem mem_Clique_iff_isEdgeListClique (x : CliqueInstance) :
    x ∈ Clique ↔
      x.m ≤ x.graph.distinctVertices.length ∧
        ∃ Vc : Finset (Fin x.graph.distinctVertices.length),
          IsEdgeListClique (canonicalEdges x.graph) Vc ∧ Vc.card = x.m := by
  classical
  rw [mem_Clique_iff]
  let e := x.graph.vertexEquiv
  constructor
  · rintro ⟨S, hSV, hSclq, hScard⟩
    let Vc : Finset (Fin x.graph.distinctVertices.length) :=
      Finset.univ.filter fun i ↦ (e i : ℕ) ∈ S
    have hcard_eq : Vc.card = S.card := by
      have hEq : Vc.image (fun i ↦ (e i : ℕ)) = S := by
        ext v
        simp only [Vc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          exact ⟨e.symm ⟨v, hSV v hv⟩, by simpa using hv, by simp⟩
      have hinj : Function.Injective (fun i ↦ (e i : ℕ)) :=
        Subtype.val_injective.comp e.injective
      rw [← hEq, Finset.card_image_of_injective _ hinj]
    have hm_le : x.m ≤ x.graph.distinctVertices.length := by
      rw [← hScard, ← hcard_eq]
      exact (Finset.card_le_univ Vc).trans (by simp)
    refine ⟨hm_le, Vc, ?_, hcard_eq.trans hScard⟩
    intro u hu v hv huv
    have huS : (e u : ℕ) ∈ S := (Finset.mem_filter.1 hu).2
    have hvS : (e v : ℕ) ∈ S := (Finset.mem_filter.1 hv).2
    have hne : (e u : ℕ) ≠ (e v : ℕ) := by
      intro hEq
      have : u = v := e.injective (Subtype.ext hEq)
      omega
    have hadj := hSclq huS hvS hne
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at hadj
    exact mem_canonicalEdges_iff.2 ⟨huv, v.2, hadj⟩
  · rintro ⟨_, Vc, hVc_clq, hVc_card⟩
    let S : Finset ℕ := Vc.image fun i ↦ (e i : ℕ)
    have hinj : Function.Injective (fun i ↦ (e i : ℕ)) :=
      Subtype.val_injective.comp e.injective
    refine ⟨S, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.1 hv with ⟨i, _, rfl⟩
      exact (e i).2
    · intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨iu, hiu, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨iv, hiv, rfl⟩
      have hne : iu.1 ≠ iv.1 := fun hEq ↦ huv (congrArg (fun i ↦ (e i : ℕ)) (Fin.ext hEq))
      have hval_u : (e iu : ℕ) = x.graph.distinctVertices.getD iu.1 0 :=
        Graph.vertexEquiv_apply x.graph iu
      have hval_v : (e iv : ℕ) = x.graph.distinctVertices.getD iv.1 0 :=
        Graph.vertexEquiv_apply x.graph iv
      rw [hval_u, hval_v]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (mem_canonicalEdges_iff.1 (hVc_clq iu hiu iv hiv hlt)).2.2
      · exact (mem_canonicalEdges_iff.1 (hVc_clq iv hiv iu hiu hlt)).2.2.symm
    · rw [Finset.card_image_of_injective _ hinj, hVc_card]

/-! ### 2. Polynomial-Time Reduction `cliqueToMinER` and Theorem 3 -/

/-- A fixed trivial NO-instance of Min-ER HRLQ (0 residents, 1 hospital with quota `[1, 1]`). -/
@[expose] def trivialNoMinER : HRLQDecisionInstance := trivialNoMinEP01

/-- `trivialNoMinER` is not in `MinERHRLQ`. -/
theorem trivialNoMinER_not_mem_MinERHRLQ : trivialNoMinER ∉ MinERHRLQ :=
  fun ⟨hv, M, hM, _⟩ ↦ trivialNoMinEP01_infeasible hv ⟨M, hM⟩

/-- Polynomial-time reduction from `Clique` to `MinERHRLQ` (`main.tex:263-284, 302`). -/
@[expose] def cliqueToMinER (x : CliqueInstance) : HRLQDecisionInstance :=
  let n := x.graph.distinctVertices.length
  let edges := canonicalEdges x.graph
  let m := edges.length
  if x.m ≤ n ∧ Nat.choose x.m 2 ≤ m then
    { inst := erRawInstance n edges x.m
      bound := (m - Nat.choose x.m 2) * erCopyCount n + n }
  else
    trivialNoMinER

/-- **Correctness of `cliqueToMinER`**: `x ∈ Clique ↔ cliqueToMinER x ∈ MinERHRLQ`. -/
theorem cliqueToMinER_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToMinER x ∈ MinERHRLQ := by
  rw [mem_Clique_iff_isEdgeListClique]
  unfold cliqueToMinER
  set n := x.graph.distinctVertices.length
  set edges := canonicalEdges x.graph
  set m := edges.length
  have hedges : ValidUndirectedEdges n edges := canonicalEdges_isValid x.graph
  dsimp only
  by_cases hcond : x.m ≤ n ∧ Nat.choose x.m 2 ≤ edges.length
  · have hite : (if x.m ≤ n ∧ Nat.choose x.m 2 ≤ edges.length then
        ({ inst := erRawInstance n edges x.m,
           bound := (edges.length - Nat.choose x.m 2) * erCopyCount n + n } : HRLQDecisionInstance)
      else trivialNoMinER) =
      { inst := erRawInstance n edges x.m,
        bound := (m - Nat.choose x.m 2) * erCopyCount n + n } := by
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte, m]
    rw [hite]
    simp only [hcond.1, true_and]
    constructor
    · intro hclq
      obtain ⟨_, M, hM_feas, hM_er⟩ := lemma_yes_er hedges hcond.1 hclq
      exact ⟨erRawInstance_isValid hedges hcond.1, M, hM_feas, hM_er⟩
    · rintro ⟨hv, M, hM_feas, hM_er⟩
      by_contra hno
      have hge := lemma_no_er hedges hcond.1 hcond.2 hno M hM_feas
      change (erInstance hedges hcond.1).envyResidentCount M ≤
        (m - Nat.choose x.m 2) * erCopyCount n + n at hM_er
      have hgap : (m - Nat.choose x.m 2) * erCopyCount n + n <
          (m - Nat.choose x.m 2 + 1) * erCopyCount n := by
        rw [erCopyCount_eq_succ]; nlinarith
      dsimp only [m] at hM_er hgap
      omega
  · have hite : (if x.m ≤ n ∧ Nat.choose x.m 2 ≤ edges.length then
        ({ inst := erRawInstance n edges x.m,
           bound := (edges.length - Nat.choose x.m 2) * erCopyCount n + n } : HRLQDecisionInstance)
      else trivialNoMinER) = trivialNoMinER := by
      simp only [hcond, ↓reduceIte]
    rw [hite]
    refine iff_of_false ?_ trivialNoMinER_not_mem_MinERHRLQ
    rintro ⟨hxm, hclq⟩
    have hch := (lemma_yes_er hedges hxm hclq).1
    exact hcond ⟨hxm, hch⟩

/-! ### 3. Polynomial-Time Computability of `cliqueToMinER` -/

/-- Exact unary representation of `Nat.choose k 2` as `((List.range k).flatMap List.range).length`,
avoiding division in the polynomial-time certificate. -/
private lemma length_flatMap_range_eq_choose_two (k : ℕ) :
    ((List.range k).flatMap List.range).length = Nat.choose k 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, List.length_range, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_comm]

private def clqCappedM (x : CliqueInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.m).reverse

private lemma clqCappedM_eq (x : CliqueInstance)
    (hx : x.m ≤ x.graph.distinctVertices.length) : clqCappedM x = x.m := by
  simp only [clqCappedM, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]
  exact min_eq_right hx

private lemma computableInPolyTime_clqCappedM :
    ComputableInPolyTime clqCappedM encCliqueInstance encUnary := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph)
      encCliqueInstance encGraph := encCliqueInstance_graph_polyTime id'
  have hmBin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := encCliqueInstance_m_polyTime id'
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  exact bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hmBin))

private lemma computableInPolyTime_clqChoose :
    ComputableInPolyTime (fun x : CliqueInstance ↦ Nat.choose (clqCappedM x) 2)
      encCliqueInstance encUnary := by
  have heq : (fun x : CliqueInstance ↦ Nat.choose (clqCappedM x) 2) =
      fun x ↦ ((List.range (clqCappedM x)).flatMap List.range).length := funext fun x ↦
    (length_flatMap_range_eq_choose_two (clqCappedM x)).symm
  rw [heq]
  have hflat : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (List.range (clqCappedM x)).flatMap List.range)
      encCliqueInstance (encList encUnary) :=
    flatMapWithInput (range.comp computableInPolyTime_clqCappedM)
      (range.comp (snd encCliqueInstance encUnary))
  exact (length_list encUnary).comp hflat

private lemma computableInPolyTime_clqCond :
    ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (x.m ≤ x.graph.distinctVertices.length) &&
        decide (Nat.choose (clqCappedM x) 2 ≤ (canonicalEdges x.graph).length))
      encCliqueInstance encBool := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph)
      encCliqueInstance encGraph := encCliqueInstance_graph_polyTime id'
  have hmBin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := encCliqueInstance_m_polyTime id'
  have hedges : ComputableInPolyTime (fun x : CliqueInstance ↦ canonicalEdges x.graph)
      encCliqueInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hmE : ComputableInPolyTime (fun x : CliqueInstance ↦ (canonicalEdges x.graph).length)
      encCliqueInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  have hle_n : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.m ≤ x.graph.distinctVertices.length))
      encCliqueInstance encBool := by
    have heq : (fun x : CliqueInstance ↦ decide (x.m ≤ x.graph.distinctVertices.length)) =
        fun x ↦ decide (clqCappedM x = x.m) := funext fun x ↦ by
      simp only [clqCappedM, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
        Cslib.BitString.binaryValue_reverse_bits, min_eq_right_iff]
    rw [heq]
    exact (unary_to_binary.comp computableInPolyTime_clqCappedM).decide_eq' hmBin
  have hle_m : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (Nat.choose (clqCappedM x) 2 ≤ (canonicalEdges x.graph).length))
      encCliqueInstance encBool := unary_le' computableInPolyTime_clqChoose hmE
  exact bool_and.comp (hle_n.prod hle_m)

private lemma computableInPolyTime_clqBranch :
    ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (⟨erRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (clqCappedM x),
          ((canonicalEdges x.graph).length - Nat.choose (clqCappedM x) 2) *
            erCopyCount x.graph.distinctVertices.length + x.graph.distinctVertices.length⟩ :
          HRLQDecisionInstance))
      encCliqueInstance encHRLQDecisionInstance := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph)
      encCliqueInstance encGraph := encCliqueInstance_graph_polyTime id'
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hedges : ComputableInPolyTime (fun x : CliqueInstance ↦ canonicalEdges x.graph)
      encCliqueInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hmE : ComputableInPolyTime (fun x : CliqueInstance ↦ (canonicalEdges x.graph).length)
      encCliqueInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  have ht : ComputableInPolyTime
      (fun x : CliqueInstance ↦ erCopyCount x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    unary_add.comp (hn.prod (const 1))
  have hheq : ∀ (F : ℕ → List (ℕ × ℕ) → ℕ → RawHRLQInstance),
      ((fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ F p.1.1 p.1.2 p.2) ∘
        fun x : CliqueInstance ↦
          ((x.graph.distinctVertices.length, canonicalEdges x.graph), clqCappedM x)) =
      fun x ↦ F x.graph.distinctVertices.length (canonicalEdges x.graph) (clqCappedM x) :=
    fun _ ↦ rfl
  have hraw : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        erRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (clqCappedM x))
      encCliqueInstance encRawHRLQInstance :=
    hheq erRawInstance ▸
      computableInPolyTime_erRawInstance.comp
        ((hn.prod hedges).prod computableInPolyTime_clqCappedM)
  have hbound : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        ((canonicalEdges x.graph).length - Nat.choose (clqCappedM x) 2) *
          erCopyCount x.graph.distinctVertices.length + x.graph.distinctVertices.length)
      encCliqueInstance encNat :=
    unary_to_binary.comp (unary_add.comp
      ((unary_mul.comp ((unary_sub.comp (hmE.prod computableInPolyTime_clqChoose)).prod ht)).prod
        hn))
  exact computableInPolyTime_hrlqDecisionInstance_mk hraw hbound

/-- Polynomial-time computability of `cliqueToMinER`. -/
theorem computableInPolyTime_cliqueToMinER :
    ComputableInPolyTime cliqueToMinER encCliqueInstance encHRLQDecisionInstance := by
  have hfn : cliqueToMinER = fun x ↦
      if decide (x.m ≤ x.graph.distinctVertices.length) &&
          decide (Nat.choose (clqCappedM x) 2 ≤ (canonicalEdges x.graph).length) then
        ⟨erRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (clqCappedM x),
         ((canonicalEdges x.graph).length - Nat.choose (clqCappedM x) 2) *
           erCopyCount x.graph.distinctVertices.length + x.graph.distinctVertices.length⟩
      else trivialNoMinER := funext fun x ↦ by
    unfold cliqueToMinER
    by_cases h1 : x.m ≤ x.graph.distinctVertices.length
    · rw [clqCappedM_eq x h1]
      by_cases h2 : Nat.choose x.m 2 ≤ (canonicalEdges x.graph).length
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hfn]
  have hconst : ComputableInPolyTime (fun _ : CliqueInstance ↦ trivialNoMinER)
      encCliqueInstance encHRLQDecisionInstance := const trivialNoMinER
  exact ite' computableInPolyTime_clqCond computableInPolyTime_clqBranch hconst

/-- `Clique` reduces in polynomial time to Min-ER HRLQ (`main.tex:260-303`). -/
theorem polyTimeReducible_Clique_MinERHRLQ :
    PolyTimeReducible encCliqueInstance encHRLQDecisionInstance Clique MinERHRLQ :=
  ⟨cliqueToMinER, computableInPolyTime_cliqueToMinER, cliqueToMinER_mem_iff⟩

/-- **Theorem 3 (`main.tex:257-259`)**: Min-ER HRLQ is NP-hard. -/
theorem minERHRLQ_npHard : NPHard encHRLQDecisionInstance MinERHRLQ :=
  Clique_npHard.trans polyTimeReducible_Clique_MinERHRLQ

end Papers.arxiv_2110_15559
