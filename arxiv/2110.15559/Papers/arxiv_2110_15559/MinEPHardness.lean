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

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2110_15559.MinEPReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of 0-1 Min-EP HRLQ (Theorem 1, Section 3)

Completes the polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` to
`MinEP01HRLQ` (and `MinEPHRLQ` and `MinBP01HRLQ`), proving **Theorem 1** (`main.tex:126-128,
236-239`) of Changyong Hu and Vijay K. Garg, *"Minimal Envy Matchings in the Hospitals/Residents
Problem with Lower Quotas"* (`arXiv:2110.15559`) unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2110_15559.canonicalEdges`: canonical duplicate-free list of ordered undirected
  edges `(i, j)` (`i < j < n`) of `G : Cslib.Complexity.Graph` indexed by `G.distinctVertices`.
- `Papers.arxiv_2110_15559.trivialNoMinEP01`: fixed infeasible 0-1 HRLQ instance (0 residents,
  1 hospital with quota `[1, 1]`).
- `Papers.arxiv_2110_15559.vcToMinEP01`: polynomial-time reduction from `VertexCoverInstance` to
  `HRLQDecisionInstance`.

## Main results

- `Papers.arxiv_2110_15559.canonicalEdges_isValid`,
  `Papers.arxiv_2110_15559.computableInPolyTime_canonicalEdges`: validity and polynomial-time
  computability of `canonicalEdges`.
- `Papers.arxiv_2110_15559.vcToMinEP01_mem_iff`: membership equivalence
  `x ∈ VertexCover ↔ vcToMinEP01 x ∈ MinEP01HRLQ`.
- `Papers.arxiv_2110_15559.computableInPolyTime_vcToMinEP01`: polynomial-time computability of
  `vcToMinEP01`.
- `Papers.arxiv_2110_15559.polyTimeReducible_VertexCover_MinEP01HRLQ`,
  `Papers.arxiv_2110_15559.minEP01HRLQ_npHard`: **Theorem 1** (`main.tex:126-128`) — 0-1 Min-EP
  HRLQ is NP-hard.
- `Papers.arxiv_2110_15559.minEPHRLQ_npHard`,
  `Papers.arxiv_2110_15559.minBP01HRLQ_npHard`: NP-hardness of Min-EP HRLQ and 0-1 Min-BP HRLQ
  (`main.tex:239`).
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Canonical Undirected Edge List of a `Cslib.Complexity.Graph` -/

/-- Canonical duplicate-free list of ordered edges `(i, j)` (`i < j < n`) of `G` on the distinct
declared vertex positions `0, ..., G.distinctVertices.length - 1`. -/
@[expose] def canonicalEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map
      fun j ↦ (i, j)

/-- Membership characterization of `canonicalEdges G`. -/
theorem mem_canonicalEdges_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ canonicalEdges G ↔
      e.1 < e.2 ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  unfold canonicalEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl⟩
    exact ⟨hij, hj, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨e.1, lt_trans hij hj, e.2, ⟨hj, hij, hadj⟩, Prod.mk.eta⟩

/-- `canonicalEdges G` is a valid undirected edge list on `G.distinctVertices.length` vertices. -/
theorem canonicalEdges_isValid (G : Graph) :
    ValidUndirectedEdges G.distinctVertices.length (canonicalEdges G) := by
  refine ⟨?_, fun e he ↦ ?_⟩
  · unfold canonicalEdges
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_range.filter _).map fun j₁ j₂ h ↦ (Prod.mk.inj h).2, ?_⟩
    refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne e he₁ he₂ ↦ ?_
    simp only [List.mem_map] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  · have h := mem_canonicalEdges_iff.1 he
    exact ⟨h.1, h.2.1⟩

/-- `canonicalEdges G` is computable in polynomial time with unary vertex-position indices. -/
theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold canonicalEdges
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hvs
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) := by fun_prop
  refine flatMapWithInput hrange ?_
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range p.1.distinctVertices.length).filter fun j ↦
        decide (p.2 < j) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput (hrange.comp (fst encGraph encUnary)) ?_
    have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      unary_lt' (snd encGraph encUnary |>.comp (fst _ _)) (snd _ _)
    have hvs' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
      hvs.comp ((fst encGraph encUnary).comp (fst _ _))
    have hvi : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hvs' ((snd encGraph encUnary).comp (fst _ _)) 0
    have hvj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hvs' (snd _ _) 0
    have hadj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      Graph.computableInPolyTime_adjBool_comp ((fst encGraph encUnary).comp (fst _ _)) hvi hvj
    exact bool_and.comp (hlt.prod hadj)
  exact mapWith ((snd encGraph encUnary |>.comp (fst _ _)).prod (snd _ _)) id' hfilt

/-- Correspondence between `Cslib.Complexity.VertexCover` and `IsEdgeListCover` on
`canonicalEdges`. -/
theorem mem_VertexCover_iff_isEdgeListCover (x : VertexCoverInstance) :
    x ∈ VertexCover ↔
      x.k ≤ x.graph.distinctVertices.length ∧
        ∃ Vc : Finset (Fin x.graph.distinctVertices.length),
          IsEdgeListCover (canonicalEdges x.graph) Vc ∧ Vc.card ≤ x.k := by
  classical
  rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices]
  refine and_congr_right fun _ ↦ ?_
  let e := x.graph.vertexEquiv
  constructor
  · rintro ⟨S, hSV, hScov, hScard⟩
    let Vc : Finset (Fin x.graph.distinctVertices.length) :=
      Finset.univ.filter fun i ↦ (e i : ℕ) ∈ S
    refine ⟨Vc, ?_, ?_⟩
    · intro edge hedge
      obtain ⟨hij, hj, hadj⟩ := mem_canonicalEdges_iff.1 hedge
      have hi : edge.1 < x.graph.distinctVertices.length := lt_trans hij hj
      refine ⟨hi, hj, ?_⟩
      have hu : (e ⟨edge.1, hi⟩ : ℕ) = x.graph.distinctVertices.getD edge.1 0 :=
        Graph.vertexEquiv_apply x.graph ⟨edge.1, hi⟩
      have hv : (e ⟨edge.2, hj⟩ : ℕ) = x.graph.distinctVertices.getD edge.2 0 :=
        Graph.vertexEquiv_apply x.graph ⟨edge.2, hj⟩
      rw [← hu, ← hv] at hadj
      rcases hScov _ (e ⟨edge.1, hi⟩).2 _ (e ⟨edge.2, hj⟩).2 hadj with h1 | h2
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    · have hsub : Vc.image (fun i ↦ (e i : ℕ)) ⊆ S := by
        intro v hv
        rcases Finset.mem_image.1 hv with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.1 hi).2
      have hinj : Function.Injective (fun i ↦ (e i : ℕ)) :=
        Subtype.val_injective.comp e.injective
      calc Vc.card = (Vc.image (fun i ↦ (e i : ℕ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub
        _ ≤ x.k := hScard
  · rintro ⟨Vc, hVc_cov, hVc_card⟩
    let S : Finset ℕ := Vc.image fun i ↦ (e i : ℕ)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.1 hv with ⟨i, _, rfl⟩
      exact (e i).2
    · intro u hu v hv hadj
      let iu := e.symm ⟨u, hu⟩
      let iv := e.symm ⟨v, hv⟩
      have hne : iu.1 ≠ iv.1 := by
        intro hEq
        have : (⟨u, hu⟩ : {w // w ∈ x.graph.vertices}) = ⟨v, hv⟩ := by
          have := congrArg e (Fin.ext hEq)
          simpa [iu, iv] using this
        exact hadj.ne (congrArg Subtype.val this)
      have hval_u : x.graph.distinctVertices.getD iu.1 0 = u := by
        rw [← Graph.vertexEquiv_apply x.graph iu]; simp [iu, e]
      have hval_v : x.graph.distinctVertices.getD iv.1 0 = v := by
        rw [← Graph.vertexEquiv_apply x.graph iv]; simp [iv, e]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hmem : (iu.1, iv.1) ∈ canonicalEdges x.graph :=
          mem_canonicalEdges_iff.2 ⟨hlt, iv.2, by rwa [hval_u, hval_v]⟩
        rcases hVc_cov _ hmem with ⟨_, _, h1 | h2⟩
        · exact Or.inl (Finset.mem_image.2 ⟨iu, h1, by simp [iu]⟩)
        · exact Or.inr (Finset.mem_image.2 ⟨iv, h2, by simp [iv]⟩)
      · have hmem : (iv.1, iu.1) ∈ canonicalEdges x.graph :=
          mem_canonicalEdges_iff.2 ⟨hlt, iu.2, by rw [hval_u, hval_v]; exact hadj.symm⟩
        rcases hVc_cov _ hmem with ⟨_, _, h1 | h2⟩
        · exact Or.inr (Finset.mem_image.2 ⟨iv, h1, by simp [iv]⟩)
        · exact Or.inl (Finset.mem_image.2 ⟨iu, h2, by simp [iu]⟩)
    · exact (Finset.card_image_le).trans hVc_card

/-! ### 2. Polynomial-Time Reduction `vcToMinEP01` and Theorem 1 -/

/-- A fixed trivial NO-instance of 0-1 Min-EP HRLQ (0 residents, 1 hospital with quota `[1, 1]`,
which admits no feasible matching). Used only when `x.k > n`. -/
@[expose] def trivialNoMinEP01 : HRLQDecisionInstance :=
  { inst :=
      { numResidents := 0
        numHospitals := 1
        resPrefs := []
        hospPrefs := [[]]
        lowers := [1]
        uppers := [1] }
    bound := 0 }

/-- `trivialNoMinEP01` admits no feasible matching. -/
theorem trivialNoMinEP01_infeasible (hv : trivialNoMinEP01.inst.IsValid) :
    ¬ (trivialNoMinEP01.inst.toHRLQInstance hv).HasFeasibleMatching := by
  rintro ⟨M, hM⟩
  have hsum := (trivialNoMinEP01.inst.toHRLQInstance hv).sum_lower_le_of_isFeasibleMatching hM
  have h0 : (trivialNoMinEP01.inst.toHRLQInstance hv).lower ⟨0, by decide⟩ = 1 :=
    RawHRLQInstance.toHRLQInstance_lower _ hv ⟨0, by decide⟩
  have hle : (trivialNoMinEP01.inst.toHRLQInstance hv).lower ⟨0, by decide⟩ ≤
      ∑ h : Fin trivialNoMinEP01.inst.numHospitals,
        (trivialNoMinEP01.inst.toHRLQInstance hv).lower h :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hzero : trivialNoMinEP01.inst.numResidents = 0 := rfl
  omega

/-- `trivialNoMinEP01` is not in `MinEPHRLQ` (nor in `MinEP01HRLQ` or `MinBP01HRLQ`). -/
theorem trivialNoMinEP01_not_mem_MinEPHRLQ : trivialNoMinEP01 ∉ MinEPHRLQ :=
  fun ⟨hv, M, hM, _⟩ ↦ trivialNoMinEP01_infeasible hv ⟨M, hM⟩

/-- Polynomial-time reduction from `VertexCover` to 0-1 Min-EP HRLQ (`main.tex:132-178`). -/
@[expose] def vcToMinEP01 (x : VertexCoverInstance) : HRLQDecisionInstance :=
  let n := x.graph.distinctVertices.length
  let edges := canonicalEdges x.graph
  if x.k ≤ n then
    { inst := epRawInstance n edges x.k
      bound := n * n + edges.length }
  else
    trivialNoMinEP01

/-- **Correctness of `vcToMinEP01`**: `x ∈ VertexCover ↔ vcToMinEP01 x ∈ MinEP01HRLQ`. -/
theorem vcToMinEP01_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vcToMinEP01 x ∈ MinEP01HRLQ := by
  rw [mem_VertexCover_iff_isEdgeListCover]
  unfold vcToMinEP01
  set n := x.graph.distinctVertices.length
  set edges := canonicalEdges x.graph
  have hedges : ValidUndirectedEdges n edges := canonicalEdges_isValid x.graph
  by_cases hk : x.k ≤ n
  · simp only [hk, ↓reduceIte, true_and]
    constructor
    · intro hvc
      obtain ⟨M, hM_feas, hM_ep, _⟩ := lemma_yes_ep hedges hk hvc
      exact ⟨epRawInstance_isValid hedges hk, epInstance_isZeroOneQuota hedges hk, M, hM_feas,
        hM_ep⟩
    · rintro ⟨hv, _, M, hM_feas, hM_ep⟩
      by_contra hno
      have hge := lemma_no_ep hedges hk hno M hM_feas
      change (epInstance hedges hk).envyPairCount M ≤ n * n + edges.length at hM_ep
      omega
  · simp only [hk, ↓reduceIte, false_and, false_iff]
    rintro ⟨hv, _, M, hM_feas, hM_ep⟩
    exact trivialNoMinEP01_not_mem_MinEPHRLQ ⟨hv, M, hM_feas, hM_ep⟩

/-- `vcToMinEP01` also preserves membership in unrestricted `MinEPHRLQ`. -/
theorem vcToMinEP01_mem_MinEPHRLQ_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vcToMinEP01 x ∈ MinEPHRLQ := by
  rw [vcToMinEP01_mem_iff]
  constructor
  · rintro ⟨hv, _, M, hM, hle⟩; exact ⟨hv, M, hM, hle⟩
  · intro hmem
    by_cases hk : x.k ≤ x.graph.distinctVertices.length
    · have hdef : vcToMinEP01 x =
          { inst := epRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) x.k
            bound := x.graph.distinctVertices.length * x.graph.distinctVertices.length +
              (canonicalEdges x.graph).length } := by
        unfold vcToMinEP01; simp only [hk, ↓reduceIte]
      rw [hdef] at hmem ⊢
      rcases hmem with ⟨hv, M, hM, hle⟩
      exact ⟨hv, epInstance_isZeroOneQuota (canonicalEdges_isValid x.graph) hk, M, hM, hle⟩
    · have hdef : vcToMinEP01 x = trivialNoMinEP01 := by
        unfold vcToMinEP01; simp only [hk, ↓reduceIte]
      rw [hdef] at hmem
      exact absurd hmem trivialNoMinEP01_not_mem_MinEPHRLQ

/-- `vcToMinEP01` also preserves membership in 0-1 `MinBP01HRLQ` (`main.tex:239`). -/
theorem vcToMinEP01_mem_MinBP01HRLQ_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vcToMinEP01 x ∈ MinBP01HRLQ := by
  rw [mem_VertexCover_iff_isEdgeListCover]
  unfold vcToMinEP01
  set n := x.graph.distinctVertices.length
  set edges := canonicalEdges x.graph
  have hedges : ValidUndirectedEdges n edges := canonicalEdges_isValid x.graph
  by_cases hk : x.k ≤ n
  · simp only [hk, ↓reduceIte, true_and]
    constructor
    · intro hvc
      obtain ⟨M, hM_feas, _, hM_bp⟩ := lemma_yes_ep hedges hk hvc
      exact ⟨epRawInstance_isValid hedges hk, epInstance_isZeroOneQuota hedges hk, M, hM_feas,
        hM_bp⟩
    · rintro ⟨hv, _, M, hM_feas, hM_bp⟩
      have hstruct := epInstance_feasible_structure hedges hk hM_feas
      have hfull : ∀ h, (epInstance hedges hk).IsFullySubscribed M h := fun h ↦
        (hstruct.1 h).trans (epInstance_quota hedges hk h).symm
      have heq := (epInstance hedges hk).blockingPairCount_eq_envyPairCount_of_fullySubscribed hfull
      change (epInstance hedges hk).blockingPairCount M ≤ n * n + edges.length at hM_bp
      rw [heq] at hM_bp
      by_contra hno
      have hge := lemma_no_ep hedges hk hno M hM_feas
      omega
  · simp only [hk, ↓reduceIte, false_and, false_iff]
    rintro ⟨hv, _, M, hM_feas, _⟩
    exact trivialNoMinEP01_infeasible hv ⟨M, hM_feas⟩

/-! ### 3. Polynomial-Time Computability of `vcToMinEP01` -/

private def vcCappedK (x : VertexCoverInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse

private lemma vcCappedK_eq (x : VertexCoverInstance)
    (hx : x.k ≤ x.graph.distinctVertices.length) : vcCappedK x = x.k := by
  simp only [vcCappedK, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]
  exact min_eq_right hx

private lemma computableInPolyTime_vcCappedK :
    ComputableInPolyTime vcCappedK encVertexCoverInstance encUnary := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hkBin : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  exact bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hkBin))

private lemma computableInPolyTime_vcCond :
    ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool := by
  have hkBin : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have heq : (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length)) =
      fun x ↦ decide (vcCappedK x = x.k) := funext fun x ↦ by
    simp only [vcCappedK, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, min_eq_right_iff]
  rw [heq]
  exact (unary_to_binary.comp computableInPolyTime_vcCappedK).decide_eq' hkBin

private lemma computableInPolyTime_vcRaw :
    ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        epRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (vcCappedK x))
      encVertexCoverInstance encRawHRLQInstance := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hedges : ComputableInPolyTime (fun x : VertexCoverInstance ↦ canonicalEdges x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hheq : ∀ (F : ℕ → List (ℕ × ℕ) → ℕ → RawHRLQInstance),
      ((fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ F p.1.1 p.1.2 p.2) ∘
        fun x : VertexCoverInstance ↦
          ((x.graph.distinctVertices.length, canonicalEdges x.graph), vcCappedK x)) =
      fun x ↦ F x.graph.distinctVertices.length (canonicalEdges x.graph) (vcCappedK x) :=
    fun _ ↦ rfl
  exact hheq epRawInstance ▸
    computableInPolyTime_epRawInstance.comp ((hn.prod hedges).prod computableInPolyTime_vcCappedK)

private lemma computableInPolyTime_vcBound :
    ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          (canonicalEdges x.graph).length)
      encVertexCoverInstance encNat := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hedges : ComputableInPolyTime (fun x : VertexCoverInstance ↦ canonicalEdges x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance ↦ (canonicalEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  exact unary_to_binary.comp (unary_add.comp ((unary_mul.comp (hn.prod hn)).prod hm))

private lemma computableInPolyTime_vcBranch :
    ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (⟨epRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (vcCappedK x),
          x.graph.distinctVertices.length * x.graph.distinctVertices.length +
            (canonicalEdges x.graph).length⟩ : HRLQDecisionInstance))
      encVertexCoverInstance encHRLQDecisionInstance :=
  computableInPolyTime_hrlqDecisionInstance_mk computableInPolyTime_vcRaw
    computableInPolyTime_vcBound

/-- Polynomial-time computability of `vcToMinEP01`. -/
theorem computableInPolyTime_vcToMinEP01 :
    ComputableInPolyTime vcToMinEP01 encVertexCoverInstance encHRLQDecisionInstance := by
  have hfn : vcToMinEP01 = fun x ↦
      if decide (x.k ≤ x.graph.distinctVertices.length) then
        ⟨epRawInstance x.graph.distinctVertices.length (canonicalEdges x.graph) (vcCappedK x),
         x.graph.distinctVertices.length * x.graph.distinctVertices.length +
           (canonicalEdges x.graph).length⟩
      else trivialNoMinEP01 := funext fun x ↦ by
    unfold vcToMinEP01
    by_cases hk : x.k ≤ x.graph.distinctVertices.length
    · simp only [hk, decide_true, ↓reduceIte, vcCappedK_eq x hk]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hfn]
  have hconst : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ trivialNoMinEP01)
      encVertexCoverInstance encHRLQDecisionInstance := const trivialNoMinEP01
  exact ite' computableInPolyTime_vcCond computableInPolyTime_vcBranch hconst

/-- `VertexCover` reduces in polynomial time to 0-1 Min-EP HRLQ (`main.tex:129-237`). -/
theorem polyTimeReducible_VertexCover_MinEP01HRLQ :
    PolyTimeReducible encVertexCoverInstance encHRLQDecisionInstance VertexCover MinEP01HRLQ :=
  ⟨vcToMinEP01, computableInPolyTime_vcToMinEP01, vcToMinEP01_mem_iff⟩

/-- **Theorem 1 (`main.tex:126-128`)**: 0-1 Min-EP HRLQ is NP-hard. -/
theorem minEP01HRLQ_npHard : NPHard encHRLQDecisionInstance MinEP01HRLQ :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_MinEP01HRLQ

/-- Unrestricted Min-EP HRLQ is NP-hard. -/
theorem minEPHRLQ_npHard : NPHard encHRLQDecisionInstance MinEPHRLQ :=
  VertexCover_npHard.trans
    ⟨vcToMinEP01, computableInPolyTime_vcToMinEP01, vcToMinEP01_mem_MinEPHRLQ_iff⟩

/-- Remark (`main.tex:239`): 0-1 Min-BP HRLQ is also NP-hard via the same reduction. -/
theorem minBP01HRLQ_npHard : NPHard encHRLQDecisionInstance MinBP01HRLQ :=
  VertexCover_npHard.trans
    ⟨vcToMinEP01, computableInPolyTime_vcToMinEP01, vcToMinEP01_mem_MinBP01HRLQ_iff⟩

end Papers.arxiv_2110_15559
