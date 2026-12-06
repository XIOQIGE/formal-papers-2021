module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2110_02555.CubicVertexCover
public import Papers.arxiv_2110_02555.Defs
public import Papers.arxiv_2110_02555.ShortListCounts
public import Papers.arxiv_2110_02555.ShortListGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# NP-Completeness and NP-Hardness for Short-List SRI (Section 3, Theorems 1–5)

Formalization of all theoretical results in Section 3 of `arXiv:2110.02555`:

* **Claims 1 & 2, Theorem 1** (`main.tex:191-193, 442-493`): `3-FC-DEC-SRI` is NP-complete (and
  `FC-DEC-SRI` is NP-complete).
* **Theorem 2** (`main.tex:499-505`): `3-RM-DEC-SRI` is NP-complete, and any polynomial-time
  rank-maximal SRI solver on instances with preference list length `≤ 3` places `3-FC-DEC-SRI ∈ P`.
* **First Proof of Theorem 3** (`main.tex:520-546`): exact profile-sum and reverse-profile
  monotonicity identity for the Cseh–Irving–Manlove reduction.
* **Claims 3 & 4, Theorem 4** (`main.tex:561-600`): `3-LC-DEC-SRI` is NP-complete (and
  `LC-DEC-SRI` is NP-complete).
* **Theorem 3 (Second Proof)** (`main.tex:514-516, 602-606`): `3-GEN-DEC-SRI` is NP-complete, and
  any polynomial-time generous SRI solver on instances with list length `≤ 3` places
  `3-LC-DEC-SRI ∈ P`.
* **Claims 5 & 6, Theorem 5** (`main.tex:610-659`): `3-EGAL-SRI-DEC` is NP-complete (and
  `EGAL-SRI-DEC` is NP-complete).

## Main results

* `ThreeFCDecSRI_npComplete`, `FCDecSRI_npComplete`.
* `ThreeRMDecSRI_npComplete`, `threeFC_mem_P_of_polyTime_threeRM_solver`.
* `firstProof_generous_profile_identity`.
* `ThreeLCDecSRI_npComplete`, `LCDecSRI_npComplete`.
* `ThreeGenDecSRI_npComplete`, `threeLC_mem_P_of_polyTime_threeGen_solver`.
* `ThreeEgalDecSRI_npComplete`, `EgalDecSRI_npComplete`,
  `threeEgal_mem_P_of_polyTime_threeEgal_solver`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM SRIInstance

private theorem poly_congr_slh {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Constant YES/NO instances and shared cubic-instance helper -/

/-- Two-agent complete SRI instance whose unique stable matching has regret `1`, cost `2`,
and two first choices. -/
@[expose] def sriPairTwo : SRIInstance := ⟨[[1], [0]]⟩

private theorem sriPairTwo_unique {M : SRIMatching} (hM : sriPairTwo.IsStable M) :
    M.ofPartner 0 = some 1 ∧ M.ofPartner 1 = some 0 := by
  have hwf : sriPairTwo.IsWellFormed :=
    (isWellFormedBool_eq_true_iff sriPairTwo).mp (by decide)
  have h01 : M.ofPartner 0 = some 1 := by
    by_contra hne
    have h0_none : M.ofPartner 0 = none := by
      cases h : M.ofPartner 0 with
      | none => rfl
      | some b =>
        have hb := (hM.1.acceptable h).mem_left
        simp only [sriPairTwo, prefList, List.getD_cons_zero, List.mem_singleton] at hb
        exact absurd (hb ▸ h) hne
    have h1_none : M.ofPartner 1 = none := by
      cases h : M.ofPartner 1 with
      | none => rfl
      | some b =>
        have hb := (hM.1.acceptable h).mem_left
        simp only [sriPairTwo, prefList, List.getD_cons_succ, List.getD_cons_zero,
          List.mem_singleton] at hb
        have := hM.1.symm (hb ▸ h)
        rw [h0_none] at this; cases this
    exact hM.not_blockingPair (a := 0) (b := 1)
      ⟨by omega, (hwf.acceptable_iff (by decide)).mpr (by decide),
      ⟨by decide, by rw [h0_none]; trivial⟩, ⟨by decide, by rw [h1_none]; trivial⟩⟩
  exact ⟨h01, hM.1.symm h01⟩

private theorem emptySRI_wf : (⟨[]⟩ : SRIInstance).IsWellFormed :=
  (isWellFormedBool_eq_true_iff ⟨[]⟩).mp rfl

private theorem emptySRI_hasMaxPrefLen : (⟨[]⟩ : SRIInstance).HasMaxPrefLen 3 := by
  intro _ h; cases h

private theorem emptySRI_emptyMatching_stable :
    (⟨[]⟩ : SRIInstance).IsStable ⟨[]⟩ :=
  (isStableBool_eq_true_iff ⟨[]⟩ ⟨[]⟩).mp rfl

private theorem cubicVC_zero_iff {x : VertexCoverInstance}
    (hcub : IsCubicGraph x.graph) (h0 : x.graph.distinctVertices.length = 0) :
    x ∈ CubicVertexCover ↔ x.k = 0 := by
  have hnil : x.graph.distinctVertices = [] := List.eq_nil_of_length_eq_zero h0
  rw [mem_CubicVertexCover_iff, mem_VertexCover_iff_exists_card_le,
    ← Graph.length_distinctVertices, h0]
  constructor
  · rintro ⟨_, hk0, _⟩; omega
  · intro hk0
    refine ⟨hcub, by omega, ∅, by simp, fun u hu => ?_, by simp⟩
    have := Graph.mem_distinctVertices.mpr hu
    rw [hnil] at this; simp at this

private theorem cubicVC_not_mem_of_lt {x : VertexCoverInstance}
    (hlt : x.graph.distinctVertices.length < x.k) : x ∉ CubicVertexCover := by
  rintro ⟨_, hvc⟩
  obtain ⟨hk_le, _⟩ := mem_VertexCover_iff_exists_card_le.mp hvc
  rw [← Graph.length_distinctVertices] at hk_le
  omega

private theorem cubicVC_reduction_iff {α : Type} (S : Set α) {bad zero main : α}
    (x : VertexCoverInstance)
    (hbad : bad ∉ S) (hzero : zero ∈ S)
    (hmain : IsCubicGraph x.graph → 0 < x.graph.distinctVertices.length →
      x.k ≤ x.graph.distinctVertices.length →
      (main ∈ S ↔ x ∈ CubicVertexCover)) :
    (let n := x.graph.distinctVertices.length
     if !isCubicGraphBool x.graph || decide (n < x.k) then bad
     else if n = 0 then zero
     else main) ∈ S ↔ x ∈ CubicVertexCover := by
  dsimp only
  by_cases hcub_b : isCubicGraphBool x.graph = true
  · have hcub : IsCubicGraph x.graph := (isCubicGraphBool_eq_true_iff x.graph).mp hcub_b
    by_cases hlt : x.graph.distinctVertices.length < x.k
    · simp only [hcub_b, Bool.not_true, Bool.false_or, hlt, decide_true, ↓reduceIte]
      exact ⟨fun h => absurd h hbad, fun h => absurd h (cubicVC_not_mem_of_lt hlt)⟩
    · simp only [hcub_b, Bool.not_true, Bool.false_or, hlt, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : x.graph.distinctVertices.length = 0
      · simp only [h0, ↓reduceIte]
        have hk0 : x.k = 0 := by omega
        rw [cubicVC_zero_iff hcub h0]
        exact ⟨fun _ => hk0, fun _ => hzero⟩
      · simp only [h0, ↓reduceIte]
        exact hmain hcub (Nat.pos_of_ne_zero h0) (by omega)
  · simp only [Bool.not_eq_true] at hcub_b
    simp only [hcub_b, Bool.not_false, Bool.true_or, ↓reduceIte]
    exact ⟨fun h => absurd h hbad, fun ⟨hcub, _⟩ =>
      absurd ((isCubicGraphBool_eq_true_iff x.graph).mpr hcub) (by simp [hcub_b])⟩

/-! ### Claims 1 & 2, Theorem 1 (`3-FC-DEC-SRI` and `FC-DEC-SRI` NP-complete) -/

/-- **Claim 1** (`main.tex:442-454`): if a cubic graph `G` has a vertex cover of size `≤ K`, then
`cubicToGadgetSRI G true` admits a stable matching with at least `14 * n - K` first choices. -/
theorem claim1_threeFC_forward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {K : ℕ}
    {C : Finset ℕ} (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C)
    (hcard : C.card ≤ K) :
    ∃ M, (cubicToGadgetSRI G true).IsStable M ∧
      14 * G.distinctVertices.length - K ≤ (cubicToGadgetSRI G true).firstChoiceCount M := by
  refine ⟨gadgetMatchingOfCover G C, gadgetMatchingOfCover_isStable true hcub hcov, ?_⟩
  have hfc := (gadget_true_counts hcub hCV).1
  omega

/-- **Claim 2** (`main.tex:456-490`): if `cubicToGadgetSRI G true` admits a stable matching with
at least `14 * n - K` first choices (`K ≤ n`), then `G` has a vertex cover of size at most `K`. -/
theorem claim2_threeFC_backward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {K : ℕ}
    {M : SRIMatching}
    (hM : (cubicToGadgetSRI G true).IsStable M)
    (hfc : 14 * G.distinctVertices.length - K ≤ (cubicToGadgetSRI G true).firstChoiceCount M) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) ∧
      C.card ≤ K := by
  obtain ⟨C, hCV, hcov, rfl⟩ := gadget_stable_classification true hcub hM
  have hcnt := (gadget_true_counts hcub hCV).1
  have hCle : C.card ≤ G.distinctVertices.length := by
    rw [Graph.length_distinctVertices G]
    exact Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hCV v hv)
  exact ⟨C, hCV, hcov, by omega⟩

/-- Reduction from `CubicVertexCover` to `ThreeFCDecSRI`. -/
@[expose] def cubicVCToThreeFC (x : VertexCoverInstance) : SRIInstance × ℕ :=
  let n := x.graph.distinctVertices.length
  if !isCubicGraphBool x.graph || decide (n < x.k) then (⟨[]⟩, 1)
  else if n = 0 then (⟨[]⟩, 0)
  else (cubicToGadgetSRI x.graph true, 14 * n - x.k)

theorem cubicVCToThreeFC_mem_iff (x : VertexCoverInstance) :
    cubicVCToThreeFC x ∈ ThreeFCDecSRI ↔ x ∈ CubicVertexCover := by
  unfold cubicVCToThreeFC
  refine cubicVC_reduction_iff ThreeFCDecSRI x (fun ⟨_, _, M, _, hle⟩ => by
      simp [firstChoiceCount, countRank, numAgents] at hle)
    ⟨emptySRI_wf, emptySRI_hasMaxPrefLen, ⟨[]⟩, emptySRI_emptyMatching_stable, Nat.zero_le _⟩
    fun hcub _ hk_le => ?_
  rw [ThreeFCDecSRI, Set.mem_ofPred_eq, mem_CubicVertexCover_iff,
    mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices x.graph]
  constructor
  · rintro ⟨_, _, M, hM, hfc⟩
    exact ⟨hcub, hk_le, claim2_threeFC_backward hcub hM hfc⟩
  · rintro ⟨_, _, C, hCV, hcov, hcard⟩
    exact ⟨cubicToGadgetSRI_isWellFormed true hcub, cubicToGadgetSRI_hasMaxPrefLen _ true,
      claim1_threeFC_forward hcub hCV hcov hcard⟩

private theorem computableInPolyTime_vcLen_bin :
    ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        (encVertexCoverInstance_graph_polyTime .id')))

private theorem computableInPolyTime_vcBad :
    ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        !isCubicGraphBool x.graph || decide (x.graph.distinctVertices.length < x.k))
      encVertexCoverInstance encBool :=
  ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp
      (poly_congr_slh
        (computableInPolyTime_isCubicGraphBool.comp (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]))
    (ComputableInPolyTime.binary_lt' computableInPolyTime_vcLen_bin
      (encVertexCoverInstance_k_polyTime .id'))

private theorem computableInPolyTime_cubicVCRed {α : Type} {encOut : α ↪ List Bool}
    (bad zero : α) {main : VertexCoverInstance → α}
    (hmain : ComputableInPolyTime main encVertexCoverInstance encOut) :
    ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let n := x.graph.distinctVertices.length
        if !isCubicGraphBool x.graph || decide (n < x.k) then bad
        else if n = 0 then zero
        else main x)
      encVertexCoverInstance encOut := by
  have hbr0 := ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' computableInPolyTime_vcLen_bin (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const zero) hmain
  exact poly_congr_slh (ComputableInPolyTime.ite' computableInPolyTime_vcBad
      (ComputableInPolyTime.const bad) hbr0) fun x => by
    dsimp only [Function.comp_def]
    by_cases h1 :
        (!isCubicGraphBool x.graph || decide (x.graph.distinctVertices.length < x.k)) = true <;>
      by_cases h2 : x.graph.distinctVertices.length = 0 <;> simp [h1, h2]

theorem computableInPolyTime_cubicVCToThreeFC :
    ComputableInPolyTime cubicVCToThreeFC encVertexCoverInstance encSRINat := by
  unfold cubicVCToThreeFC
  exact computableInPolyTime_cubicVCRed ((⟨[]⟩ : SRIInstance), 1) ((⟨[]⟩ : SRIInstance), 0)
    ((poly_congr_slh
        ((computableInPolyTime_cubicToGadgetSRI true).comp
          (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 14)
          computableInPolyTime_vcLen_bin)
        (encVertexCoverInstance_k_polyTime .id')))

theorem polyTimeReducible_CubicVertexCover_ThreeFCDecSRI :
    PolyTimeReducible encVertexCoverInstance encSRINat CubicVertexCover ThreeFCDecSRI :=
  ⟨cubicVCToThreeFC, computableInPolyTime_cubicVCToThreeFC, fun x =>
    (cubicVCToThreeFC_mem_iff x).symm⟩

/-- **Theorem 1** (`main.tex:191-193`): `3-FC-DEC-SRI` is NP-hard. -/
theorem ThreeFCDecSRI_npHard : NPHard encSRINat ThreeFCDecSRI :=
  CubicVertexCover_npHard.trans polyTimeReducible_CubicVertexCover_ThreeFCDecSRI

/-- **Theorem 1** (`main.tex:191-193`): `3-FC-DEC-SRI` is NP-complete. -/
theorem ThreeFCDecSRI_npComplete : NPComplete encSRINat ThreeFCDecSRI :=
  ⟨ThreeFCDecSRI_mem_NP, ThreeFCDecSRI_npHard⟩

/-- `FC-DEC-SRI` is NP-complete (immediate from `ThreeFCDecSRI_npComplete`). -/
theorem FCDecSRI_npComplete : NPComplete encSRINat FCDecSRI := by
  refine ⟨FCDecSRI_mem_NP, ThreeFCDecSRI_npHard.trans ?_⟩
  refine ⟨fun p => if hasMaxPrefLenBool 3 p.1 then p else (⟨[]⟩, 1), ?_, fun p => ?_⟩
  · exact ComputableInPolyTime.ite'
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _))
      ComputableInPolyTime.id' (ComputableInPolyTime.const ((⟨[]⟩ : SRIInstance), 1))
  · by_cases h : p.1.HasMaxPrefLen 3
    · simp [(hasMaxPrefLenBool_eq_true_iff 3 p.1).mpr h, ThreeFCDecSRI, FCDecSRI, h]
    · have hf : hasMaxPrefLenBool 3 p.1 = false :=
        Bool.eq_false_iff.mpr fun ht => h ((hasMaxPrefLenBool_eq_true_iff 3 p.1).mp ht)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ThreeFCDecSRI, FCDecSRI, Set.mem_ofPred_eq,
        h, false_and, and_false, false_iff]
      rintro ⟨_, M, _, hle⟩
      simp [firstChoiceCount, countRank, numAgents] at hle

/-! ### Theorem 2 (`3-RM-DEC-SRI` NP-complete and Rank-maximal SRI NP-hard) -/

/-- Reduction from `CubicVertexCover` to `ThreeRMDecSRI`. -/
@[expose] def cubicVCToThreeRM (x : VertexCoverInstance) : SRIInstance × List ℕ :=
  let n := x.graph.distinctVertices.length
  if !isCubicGraphBool x.graph || decide (n < x.k) then (⟨[]⟩, [1])
  else if n = 0 then (⟨[]⟩, [])
  else (cubicToGadgetSRI x.graph true, [14 * n - x.k, 0, 0])

theorem cubicVCToThreeRM_mem_iff (x : VertexCoverInstance) :
    cubicVCToThreeRM x ∈ ThreeRMDecSRI ↔ x ∈ CubicVertexCover := by
  unfold cubicVCToThreeRM
  refine cubicVC_reduction_iff ThreeRMDecSRI x (fun ⟨_, _, hlen, _⟩ => by simp [maxPrefLen] at hlen)
    ⟨emptySRI_wf, emptySRI_hasMaxPrefLen, rfl, ⟨[]⟩, emptySRI_emptyMatching_stable, Or.inl rfl⟩
    fun hcub hpos hk_le => ?_
  have hmaxL : (cubicToGadgetSRI x.graph true).maxPrefLen = 3 :=
    cubicToGadgetSRI_maxPrefLen true hpos
  rw [ThreeRMDecSRI, Set.mem_ofPred_eq, mem_CubicVertexCover_iff,
    mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices x.graph]
  constructor
  · rintro ⟨_, _, _, M, hM, hlex⟩
    have hprof_eq : (cubicToGadgetSRI x.graph true).profile M =
        [(cubicToGadgetSRI x.graph true).firstChoiceCount M,
         (cubicToGadgetSRI x.graph true).countRank M 2,
         (cubicToGadgetSRI x.graph true).countRank M 3] := by
      unfold profile firstChoiceCount; rw [hmaxL]; rfl
    rw [hprof_eq] at hlex
    exact ⟨hcub, hk_le, claim2_threeFC_backward hcub hM hlex.head_le⟩
  · rintro ⟨_, _, C, hCV, hcov, hcard⟩
    refine ⟨cubicToGadgetSRI_isWellFormed true hcub, cubicToGadgetSRI_hasMaxPrefLen _ true,
      by simp [hmaxL], gadgetMatchingOfCover x.graph C,
      gadgetMatchingOfCover_isStable true hcub hcov, ?_⟩
    have hcnt := gadget_true_counts hcub hCV
    have hprof_eq :
        (cubicToGadgetSRI x.graph true).profile (gadgetMatchingOfCover x.graph C) =
        [14 * x.graph.distinctVertices.length - C.card, C.card,
         4 * x.graph.distinctVertices.length] := by
      unfold profile; rw [hmaxL]
      change [(cubicToGadgetSRI x.graph true).firstChoiceCount _,
        (cubicToGadgetSRI x.graph true).countRank _ 2,
        (cubicToGadgetSRI x.graph true).countRank _ 3] = _
      rw [hcnt.1, hcnt.2.1, hcnt.2.2.1]
    rw [hprof_eq]
    have hle1 : 14 * x.graph.distinctVertices.length - x.k ≤
        14 * x.graph.distinctVertices.length - C.card := by omega
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · exact Or.inr (List.Lex.rel hlt1)
    · rw [heq1]
      rcases Nat.eq_zero_or_pos C.card with hc0 | hcpos
      · rw [hc0]
        exact Or.inr (List.Lex.cons (List.Lex.cons (List.Lex.rel (by omega))))
      · exact Or.inr (List.Lex.cons (List.Lex.rel hcpos))

theorem computableInPolyTime_cubicVCToThreeRM :
    ComputableInPolyTime cubicVCToThreeRM encVertexCoverInstance encSRIProfile := by
  unfold cubicVCToThreeRM
  exact computableInPolyTime_cubicVCRed ((⟨[]⟩ : SRIInstance), [1]) ((⟨[]⟩ : SRIInstance), [])
    ((poly_congr_slh
        ((computableInPolyTime_cubicToGadgetSRI true).comp
          (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.cons'
        (ComputableInPolyTime.binary_sub'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 14)
            computableInPolyTime_vcLen_bin)
          (encVertexCoverInstance_k_polyTime .id'))
        (ComputableInPolyTime.const [0, 0])))

/-- **Theorem 2** (`main.tex:499-505`): `3-RM-DEC-SRI` is NP-complete. -/
theorem ThreeRMDecSRI_npComplete : NPComplete encSRIProfile ThreeRMDecSRI :=
  ⟨ThreeRMDecSRI_mem_NP,
    CubicVertexCover_npHard.trans
      ⟨cubicVCToThreeRM, computableInPolyTime_cubicVCToThreeRM, fun x =>
        (cubicVCToThreeRM_mem_iff x).symm⟩⟩

private theorem mem_P_of_polyTime_threeSolver
    {L : Set (SRIInstance × ℕ)}
    {solve : SRIInstance → Option SRIMatching}
    {check : (SRIInstance × ℕ) → SRIMatching → Bool}
    (hpoly : ComputableInPolyTime solve encSRIInstance (encOption encSRIMatching))
    (hcheck : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => check q.1 q.2)
      (encPair encSRINat encSRIMatching) encBool)
    (hguard : ∀ p ∈ L, p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3)
    (hiff : ∀ p, p.1.IsWellFormed → p.1.HasMaxPrefLen 3 →
      (p ∈ L ↔ match solve p.1 with | none => false | some M => check p M)) :
    L ∈ P encSRINat := by
  let dec : SRIInstance × ℕ → Bool := fun p =>
    if isWellFormedBool p.1 && hasMaxPrefLenBool 3 p.1 then
      match solve p.1 with | none => false | some M => check p M
    else false
  have hdec_poly : ComputableInPolyTime dec encSRINat encBool := by
    have hsolve := poly_congr_slh (hpoly.comp (ComputableInPolyTime.fst encSRIInstance encNat))
      fun _ => by dsimp only [Function.comp_def]
    have hmatch : ComputableInPolyTime
        (fun p : SRIInstance × ℕ => match solve p.1 with | none => false | some M => check p M)
        encSRINat encBool :=
      poly_congr_slh (ComputableInPolyTime.optionElimWithInput
        (body := fun (p : SRIInstance × ℕ) (M : SRIMatching) => check p M)
        hsolve (ComputableInPolyTime.const false) hcheck) fun p => by
        cases solve p.1 <;> rfl
    exact poly_congr_slh (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
        ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _)))
      hmatch (ComputableInPolyTime.const false)) fun _ => rfl
  refine ⟨dec, hdec_poly, fun p => ?_⟩
  dsimp only [dec]
  by_cases hwf : p.1.IsWellFormed
  · by_cases hlen : p.1.HasMaxPrefLen 3
    · simp only [(isWellFormedBool_eq_true_iff _).mpr hwf,
        (hasMaxPrefLenBool_eq_true_iff 3 _).mpr hlen, Bool.and_self, ↓reduceIte]
      have h := hiff p hwf hlen
      cases hsol : solve p.1 <;> simpa [hsol] using h
    · have hf : hasMaxPrefLenBool 3 p.1 = false :=
        Bool.eq_false_iff.mpr fun ht => hlen ((hasMaxPrefLenBool_eq_true_iff 3 p.1).mp ht)
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, iff_false]
      exact fun hp => hlen (hguard p hp).2
  · have hf : isWellFormedBool p.1 = false :=
      Bool.eq_false_iff.mpr fun ht => hwf ((isWellFormedBool_eq_true_iff p.1).mp ht)
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, iff_false]
    exact fun hp => hwf (hguard p hp).1

/-- **Theorem 2 (optimization hardness, `main.tex:499-505`)**: if there is a polynomial-time
algorithm finding a rank-maximal stable matching for every well-formed SRI instance with preference
lists of length at most `3`, then `3-FC-DEC-SRI ∈ P` (so `P = NP`). -/
theorem threeFC_mem_P_of_polyTime_threeRM_solver
    (solve : SRIInstance → Option SRIMatching)
    (hpoly : ComputableInPolyTime solve encSRIInstance (encOption encSRIMatching))
    (hsound : ∀ I, I.IsWellFormed → I.HasMaxPrefLen 3 →
      (∀ M, solve I = some M → I.IsRankMaximal M) ∧
      (I.AdmitsStableMatching → (solve I).isSome)) :
    ThreeFCDecSRI ∈ P encSRINat := by
  refine mem_P_of_polyTime_threeSolver
    (check := fun p M => decide (p.2 ≤ p.1.firstChoiceCount M)) hpoly
    (ComputableInPolyTime.binary_le'
      ((ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp
        (poly_congr_slh (computableInPolyTime_firstChoiceCount.comp
          (((ComputableInPolyTime.fst encSRIInstance encNat).comp
            (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
          fun _ => rfl)))
    (fun _ hp => ⟨hp.1, hp.2.1⟩) fun p hwf hlen => ?_
  obtain ⟨hrm, hcomp⟩ := hsound p.1 hwf hlen
  cases hsol : solve p.1 with
  | none =>
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨_, _, M, hM, _⟩
    have := hcomp ⟨M, hM⟩
    rw [hsol] at this; simp at this
  | some M =>
    simp only [decide_eq_true_eq]
    have hfc_M : p.1.IsFirstChoiceMaximal M := (hrm M hsol).isFirstChoiceMaximal
    exact ⟨fun ⟨_, _, M', hM', hle'⟩ => le_trans hle' (hfc_M.2 M' hM'),
      fun hle => ⟨hwf, hlen, M, hfc_M.1, hle⟩⟩

/-! ### First proof of Theorem 3: profile-sum identity (`main.tex:534-541`) -/

/-- **Profile-sum and reverse-profile identity for the First Proof of Theorem 3**
(`main.tex:534-541`): in the Cseh–Irving–Manlove cubic-vertex-cover reduction, `k` covered vertices
(`⟨4, 0, 4⟩`), `n - k` uncovered vertices (`⟨4, 1, 3⟩`), `m` edge gadgets (`⟨2, 1, 1⟩`), and `n`
auxiliary gadgets (`⟨4, 0, 0⟩`) yield profile `⟨8 n + 2 m, n - k + m, 3 n + m + k⟩`, whose reverse
profile is lexicographically `≤ ⟨3 n + m + K, n - K + m, 8 n + 2 m⟩` iff `k ≤ K`. -/
theorem firstProof_generous_profile_identity {n m k K : ℕ} (hk : k ≤ n) (hK : K ≤ n) :
    (4 * k + 4 * (n - k) + 2 * m + 4 * n = 8 * n + 2 * m) ∧
    (0 * k + 1 * (n - k) + 1 * m + 0 * n = n - k + m) ∧
    (4 * k + 3 * (n - k) + 1 * m + 0 * n = 3 * n + m + k) ∧
    (ListLexLe [3 * n + m + k, n - k + m, 8 * n + 2 * m]
      [3 * n + m + K, n - K + m, 8 * n + 2 * m] ↔ k ≤ K) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  constructor
  · intro hlex
    have h1 := hlex.head_le
    omega
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inr (List.Lex.rel (by omega))
    · exact Or.inl rfl

/-! ### Claims 3 & 4, Theorem 4 (`3-LC-DEC-SRI` and `LC-DEC-SRI` NP-complete) -/

/-- **Claim 3** (`main.tex:573-583`): if a cubic graph `G` (`n ≥ 1`) has a vertex cover of size
`≤ K`, then `cubicToGadgetSRI G false` admits a minimum-regret stable matching with regret `3` and
at most `3 * n + K` third choices. -/
theorem claim3_threeLC_forward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    (hne : 0 < G.distinctVertices.length) {K : ℕ} {C : Finset ℕ}
    (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C)
    (hcard : C.card ≤ K) :
    ∃ M, (cubicToGadgetSRI G false).IsMinRegret M ∧
      (cubicToGadgetSRI G false).countRank M ((cubicToGadgetSRI G false).regret M) ≤
        3 * G.distinctVertices.length + K := by
  have hM := gadgetMatchingOfCover_isStable false hcub hcov
  obtain ⟨hreg, hmin⟩ := gadget_false_regret hcub hne hM
  refine ⟨gadgetMatchingOfCover G C, hmin, ?_⟩
  rw [hreg, (gadget_false_counts hcub hCV).2.2]
  omega

/-- **Claim 4** (`main.tex:585-597`): if `cubicToGadgetSRI G false` (`n ≥ 1`) admits a stable
matching with at most `3 * n + K` third choices, then `G` has a vertex cover of size at most `K`. -/
theorem claim4_threeLC_backward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {K : ℕ}
    {M : SRIMatching} (hM : (cubicToGadgetSRI G false).IsStable M)
    (hc3 : (cubicToGadgetSRI G false).countRank M 3 ≤ 3 * G.distinctVertices.length + K) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) ∧
      C.card ≤ K := by
  obtain ⟨C, hCV, hcov, rfl⟩ := gadget_stable_classification false hcub hM
  have hcnt := (gadget_false_counts hcub hCV).2.2
  exact ⟨C, hCV, hcov, by omega⟩

/-- Reduction from `CubicVertexCover` to `ThreeLCDecSRI`. -/
@[expose] def cubicVCToThreeLC (x : VertexCoverInstance) : SRIInstance × ℕ :=
  let n := x.graph.distinctVertices.length
  if !isCubicGraphBool x.graph || decide (n < x.k) then (sriPairTwo, 0)
  else if n = 0 then (⟨[]⟩, 0)
  else (cubicToGadgetSRI x.graph false, 3 * n + x.k)

private theorem sriPairTwo_not_mem_LC : (sriPairTwo, 0) ∉ LCDecSRI := by
  rintro ⟨_, M, hmin, hle⟩
  obtain ⟨h0, h1⟩ := sriPairTwo_unique hmin.1
  have hr : sriPairTwo.regret M = 1 := by
    apply le_antisymm
    · refine regret_le_of_forall fun a ha b hab => ?_
      have ha2 : a < 2 := ha
      interval_cases a
      · rw [h0] at hab; cases hab; decide
      · rw [h1] at hab; cases hab; decide
    · have := rank_le_regret (I := sriPairTwo) (M := M) (by decide : 0 < sriPairTwo.numAgents) h0
      simpa [sriPairTwo, rank, prefList] using this
  dsimp only at hle
  rw [hr] at hle
  have hcnt : sriPairTwo.countRank M 1 = 2 := by
    unfold countRank
    have h2 : List.range sriPairTwo.numAgents = [0, 1] := rfl
    rw [h2]
    simp [h0, h1, sriPairTwo, rank, prefList]
  omega

theorem cubicVCToThreeLC_mem_iff (x : VertexCoverInstance) :
    cubicVCToThreeLC x ∈ ThreeLCDecSRI ↔ x ∈ CubicVertexCover := by
  unfold cubicVCToThreeLC
  refine cubicVC_reduction_iff ThreeLCDecSRI x
    (fun ⟨_, _, hlc⟩ => absurd hlc sriPairTwo_not_mem_LC)
    ⟨emptySRI_wf, emptySRI_hasMaxPrefLen, emptySRI_wf,
      ⟨[]⟩, ⟨emptySRI_emptyMatching_stable, fun M' _ => by simp [regret, numAgents]⟩,
      by simp [countRank, numAgents]⟩
    fun hcub hpos hk_le => ?_
  rw [ThreeLCDecSRI, Set.mem_ofPred_eq, LCDecSRI, Set.mem_ofPred_eq,
    mem_CubicVertexCover_iff, mem_VertexCover_iff_exists_card_le,
    ← Graph.length_distinctVertices x.graph]
  constructor
  · rintro ⟨_, _, _, M, hmin, hle⟩
    rw [(gadget_false_regret hcub hpos hmin.1).1] at hle
    exact ⟨hcub, hk_le, claim4_threeLC_backward hcub hmin.1 hle⟩
  · rintro ⟨_, _, C, hCV, hcov, hcard⟩
    have hwf := cubicToGadgetSRI_isWellFormed false hcub
    exact ⟨hwf, cubicToGadgetSRI_hasMaxPrefLen _ false, hwf,
      claim3_threeLC_forward hcub hpos hCV hcov hcard⟩

theorem computableInPolyTime_cubicVCToThreeLC :
    ComputableInPolyTime cubicVCToThreeLC encVertexCoverInstance encSRINat := by
  unfold cubicVCToThreeLC
  exact computableInPolyTime_cubicVCRed (sriPairTwo, 0) ((⟨[]⟩ : SRIInstance), 0)
    ((poly_congr_slh
        ((computableInPolyTime_cubicToGadgetSRI false).comp
          (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
          computableInPolyTime_vcLen_bin)
        (encVertexCoverInstance_k_polyTime .id')))

theorem polyTimeReducible_CubicVertexCover_ThreeLCDecSRI :
    PolyTimeReducible encVertexCoverInstance encSRINat CubicVertexCover ThreeLCDecSRI :=
  ⟨cubicVCToThreeLC, computableInPolyTime_cubicVCToThreeLC, fun x =>
    (cubicVCToThreeLC_mem_iff x).symm⟩

/-- **Theorem 4** (`main.tex:561-563`): `3-LC-DEC-SRI` is NP-hard. -/
theorem ThreeLCDecSRI_npHard : NPHard encSRINat ThreeLCDecSRI :=
  CubicVertexCover_npHard.trans polyTimeReducible_CubicVertexCover_ThreeLCDecSRI

/-- **Theorem 4** (`main.tex:561-563`): `3-LC-DEC-SRI` is NP-complete. -/
theorem ThreeLCDecSRI_npComplete : NPComplete encSRINat ThreeLCDecSRI :=
  ⟨ThreeLCDecSRI_mem_NP, ThreeLCDecSRI_npHard⟩

/-- `LC-DEC-SRI` is NP-complete (immediate from `ThreeLCDecSRI_npComplete`). -/
theorem LCDecSRI_npComplete : NPComplete encSRINat LCDecSRI := by
  refine ⟨LCDecSRI_mem_NP, ThreeLCDecSRI_npHard.trans ?_⟩
  refine ⟨fun p => if hasMaxPrefLenBool 3 p.1 then p else (sriPairTwo, 0), ?_, fun p => ?_⟩
  · exact ComputableInPolyTime.ite'
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _))
      ComputableInPolyTime.id' (ComputableInPolyTime.const (sriPairTwo, 0))
  · by_cases h : p.1.HasMaxPrefLen 3
    · simp only [(hasMaxPrefLenBool_eq_true_iff 3 p.1).mpr h, ↓reduceIte, ThreeLCDecSRI,
        Set.mem_ofPred_eq, h, true_and, and_iff_right_iff_imp]
      exact fun hlc => hlc.1
    · have hf : hasMaxPrefLenBool 3 p.1 = false :=
        Bool.eq_false_iff.mpr fun ht => h ((hasMaxPrefLenBool_eq_true_iff 3 p.1).mp ht)
      simp [ThreeLCDecSRI, h, hf, sriPairTwo_not_mem_LC]

/-! ### Theorem 3 (Second Proof: `3-GEN-DEC-SRI` NP-complete and Generous SRI NP-hard) -/

/-- Reduction from `CubicVertexCover` to `ThreeGenDecSRI`. -/
@[expose] def cubicVCToThreeGen (x : VertexCoverInstance) : SRIInstance × List ℕ :=
  let n := x.graph.distinctVertices.length
  if !isCubicGraphBool x.graph || decide (n < x.k) then (⟨[]⟩, [1])
  else if n = 0 then (⟨[]⟩, [])
  else (cubicToGadgetSRI x.graph false, [3 * n + x.k, n - x.k, 14 * n])

theorem cubicVCToThreeGen_mem_iff (x : VertexCoverInstance) :
    cubicVCToThreeGen x ∈ ThreeGenDecSRI ↔ x ∈ CubicVertexCover := by
  unfold cubicVCToThreeGen
  refine cubicVC_reduction_iff ThreeGenDecSRI x
    (fun ⟨_, _, hlen, _⟩ => by simp [maxPrefLen] at hlen)
    ⟨emptySRI_wf, emptySRI_hasMaxPrefLen, rfl, ⟨[]⟩, emptySRI_emptyMatching_stable, Or.inl rfl⟩
    fun hcub hpos hk_le => ?_
  have hmaxL : (cubicToGadgetSRI x.graph false).maxPrefLen = 3 :=
    cubicToGadgetSRI_maxPrefLen false hpos
  rw [ThreeGenDecSRI, Set.mem_ofPred_eq, mem_CubicVertexCover_iff,
    mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices x.graph]
  constructor
  · rintro ⟨_, _, _, M, hM, hlex⟩
    have hrprof : (cubicToGadgetSRI x.graph false).reverseProfile M =
        [(cubicToGadgetSRI x.graph false).countRank M 3,
         (cubicToGadgetSRI x.graph false).countRank M 2,
         (cubicToGadgetSRI x.graph false).countRank M 1] := by
      unfold reverseProfile profile; rw [hmaxL]; rfl
    rw [hrprof] at hlex
    exact ⟨hcub, hk_le, claim4_threeLC_backward hcub hM hlex.head_le⟩
  · rintro ⟨_, _, C, hCV, hcov, hcard⟩
    refine ⟨cubicToGadgetSRI_isWellFormed false hcub, cubicToGadgetSRI_hasMaxPrefLen _ false,
      by simp [hmaxL], gadgetMatchingOfCover x.graph C,
      gadgetMatchingOfCover_isStable false hcub hcov, ?_⟩
    have hcnt := gadget_false_counts hcub hCV
    have hrprof : (cubicToGadgetSRI x.graph false).reverseProfile
          (gadgetMatchingOfCover x.graph C) =
        [3 * x.graph.distinctVertices.length + C.card,
         x.graph.distinctVertices.length - C.card,
         14 * x.graph.distinctVertices.length] := by
      unfold reverseProfile profile; rw [hmaxL]
      change [(cubicToGadgetSRI x.graph false).countRank _ 3,
        (cubicToGadgetSRI x.graph false).countRank _ 2,
        (cubicToGadgetSRI x.graph false).countRank _ 1] = _
      rw [hcnt.1, hcnt.2.1, hcnt.2.2]
    rw [hrprof]
    rcases lt_or_eq_of_le hcard with hlt' | heq'
    · exact Or.inr (List.Lex.rel (by omega))
    · rw [heq']; exact Or.inl rfl

theorem computableInPolyTime_cubicVCToThreeGen :
    ComputableInPolyTime cubicVCToThreeGen encVertexCoverInstance encSRIProfile := by
  unfold cubicVCToThreeGen
  have hk := encVertexCoverInstance_k_polyTime .id'
  have hn_b := computableInPolyTime_vcLen_bin
  exact computableInPolyTime_cubicVCRed ((⟨[]⟩ : SRIInstance), [1]) ((⟨[]⟩ : SRIInstance), [])
    ((poly_congr_slh
        ((computableInPolyTime_cubicToGadgetSRI false).comp
          (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.cons'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hn_b) hk)
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.binary_sub' hn_b hk)
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 14) hn_b)
            (ComputableInPolyTime.const [])))))

/-- **Theorem 3** (`main.tex:514-516, 602-606`): `3-GEN-DEC-SRI` is NP-complete. -/
theorem ThreeGenDecSRI_npComplete : NPComplete encSRIProfile ThreeGenDecSRI :=
  ⟨ThreeGenDecSRI_mem_NP,
    CubicVertexCover_npHard.trans
      ⟨cubicVCToThreeGen, computableInPolyTime_cubicVCToThreeGen, fun x =>
        (cubicVCToThreeGen_mem_iff x).symm⟩⟩

/-- **Theorem 3 (optimization hardness, `main.tex:514-516, 602-606`)**: if there is a
polynomial-time algorithm finding a generous stable matching for every well-formed SRI instance
with preference lists of length at most `3`, then `3-LC-DEC-SRI ∈ P` (so `P = NP`). -/
theorem threeLC_mem_P_of_polyTime_threeGen_solver
    (solve : SRIInstance → Option SRIMatching)
    (hpoly : ComputableInPolyTime solve encSRIInstance (encOption encSRIMatching))
    (hsound : ∀ I, I.IsWellFormed → I.HasMaxPrefLen 3 →
      (∀ M, solve I = some M → I.IsGenerous M) ∧
      (I.AdmitsStableMatching → (solve I).isSome)) :
    ThreeLCDecSRI ∈ P encSRINat := by
  have hI2 : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.1)
      (encPair encSRINat encSRIMatching) encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)
  have hK2 : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.2)
      (encPair encSRINat encSRIMatching) encNat :=
    (ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)
  have hM2 : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.2)
      (encPair encSRINat encSRIMatching) encSRIMatching :=
    ComputableInPolyTime.snd _ _
  have hreg2 := ComputableInPolyTime.unary_to_binary.comp
    (poly_congr_slh (computableInPolyTime_regret.comp (hI2.prod hM2))
      fun _ => by dsimp only [Function.comp_def])
  have hcnt2 := ComputableInPolyTime.unary_to_binary.comp
    (poly_congr_slh (computableInPolyTime_countRank.comp ((hI2.prod hM2).prod hreg2))
      fun _ => by dsimp only [Function.comp_def])
  refine mem_P_of_polyTime_threeSolver
    (check := fun p M => decide (p.1.countRank M (p.1.regret M) ≤ p.2)) hpoly
    (ComputableInPolyTime.binary_le' hcnt2 hK2)
    (fun _ hp => ⟨hp.1, hp.2.1⟩) fun p hwf hlen => ?_
  obtain ⟨hgen, hcomp⟩ := hsound p.1 hwf hlen
  cases hsol : solve p.1 with
  | none =>
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨_, _, _, M, hmin, _⟩
    have := hcomp ⟨M, hmin.1⟩
    rw [hsol] at this; simp at this
  | some M =>
    simp only [decide_eq_true_eq]
    have hlc_M : p.1.IsLCOptimal M := (hgen M hsol).isLCOptimal
    exact ⟨fun ⟨_, _, _, M', hmin', hle'⟩ => le_trans (hlc_M.2 M' hmin') hle',
      fun hle => ⟨hwf, hlen, hwf, M, hlc_M.1, hle⟩⟩

/-! ### Claims 5 & 6, Theorem 5 (`3-EGAL-SRI-DEC` and `EGAL-SRI-DEC` NP-complete) -/

/-- **Claim 5** (`main.tex:633-643`): if a cubic graph `G` has a vertex cover of size `≤ K`, then
`cubicToGadgetSRI G true` admits a stable matching of egalitarian cost at most `26 * n + K`. -/
theorem claim5_threeEgal_forward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {K : ℕ}
    {C : Finset ℕ} (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C)
    (hcard : C.card ≤ K) :
    ∃ M, (cubicToGadgetSRI G true).IsStable M ∧
      (cubicToGadgetSRI G true).matchingCost M ≤ 26 * G.distinctVertices.length + K := by
  refine ⟨gadgetMatchingOfCover G C, gadgetMatchingOfCover_isStable true hcub hcov, ?_⟩
  rw [(gadget_true_counts hcub hCV).2.2.2]
  omega

/-- **Claim 6** (`main.tex:645-657`): if `cubicToGadgetSRI G true` admits a stable matching of
egalitarian cost at most `26 * n + K`, then `G` has a vertex cover of size at most `K`. -/
theorem claim6_threeEgal_backward {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {K : ℕ}
    {M : SRIMatching} (hM : (cubicToGadgetSRI G true).IsStable M)
    (hcost : (cubicToGadgetSRI G true).matchingCost M ≤ 26 * G.distinctVertices.length + K) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) ∧
      C.card ≤ K := by
  obtain ⟨C, hCV, hcov, rfl⟩ := gadget_stable_classification true hcub hM
  have hc := (gadget_true_counts hcub hCV).2.2.2
  exact ⟨C, hCV, hcov, by omega⟩

/-- Reduction from `CubicVertexCover` to `ThreeEgalDecSRI`. -/
@[expose] def cubicVCToThreeEgal (x : VertexCoverInstance) : SRIInstance × ℕ :=
  let n := x.graph.distinctVertices.length
  if !isCubicGraphBool x.graph || decide (n < x.k) then (sriPairTwo, 0)
  else if n = 0 then (⟨[]⟩, 0)
  else (cubicToGadgetSRI x.graph true, 26 * n + x.k)

private theorem sriPairTwo_not_mem_Egal : (sriPairTwo, 0) ∉ EgalDecSRI := by
  rintro ⟨_, M, hM, hle⟩
  obtain ⟨h0, h1⟩ := sriPairTwo_unique hM
  dsimp only at hle
  have hc : sriPairTwo.matchingCost M = 2 := by
    unfold matchingCost
    have h2 : List.range sriPairTwo.numAgents = [0, 1] := rfl
    rw [h2]; simp [h0, h1, sriPairTwo, rank, prefList]
  omega

theorem cubicVCToThreeEgal_mem_iff (x : VertexCoverInstance) :
    cubicVCToThreeEgal x ∈ ThreeEgalDecSRI ↔ x ∈ CubicVertexCover := by
  unfold cubicVCToThreeEgal
  refine cubicVC_reduction_iff ThreeEgalDecSRI x
    (fun ⟨_, _, heg⟩ => absurd heg sriPairTwo_not_mem_Egal)
    ⟨emptySRI_wf, emptySRI_hasMaxPrefLen, emptySRI_wf,
      ⟨[]⟩, emptySRI_emptyMatching_stable, by simp [matchingCost, numAgents]⟩
    fun hcub _ hk_le => ?_
  rw [ThreeEgalDecSRI, Set.mem_ofPred_eq, EgalDecSRI, Set.mem_ofPred_eq,
    mem_CubicVertexCover_iff, mem_VertexCover_iff_exists_card_le,
    ← Graph.length_distinctVertices x.graph]
  constructor
  · rintro ⟨_, _, _, M, hM, hcost⟩
    exact ⟨hcub, hk_le, claim6_threeEgal_backward hcub hM hcost⟩
  · rintro ⟨_, _, C, hCV, hcov, hcard⟩
    have hwf := cubicToGadgetSRI_isWellFormed true hcub
    exact ⟨hwf, cubicToGadgetSRI_hasMaxPrefLen _ true, hwf,
      claim5_threeEgal_forward hcub hCV hcov hcard⟩

theorem computableInPolyTime_cubicVCToThreeEgal :
    ComputableInPolyTime cubicVCToThreeEgal encVertexCoverInstance encSRINat := by
  unfold cubicVCToThreeEgal
  exact computableInPolyTime_cubicVCRed (sriPairTwo, 0) ((⟨[]⟩ : SRIInstance), 0)
    ((poly_congr_slh
        ((computableInPolyTime_cubicToGadgetSRI true).comp
          (encVertexCoverInstance_graph_polyTime .id'))
        fun _ => by dsimp only [Function.comp_def]).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 26)
          computableInPolyTime_vcLen_bin)
        (encVertexCoverInstance_k_polyTime .id')))

theorem polyTimeReducible_CubicVertexCover_ThreeEgalDecSRI :
    PolyTimeReducible encVertexCoverInstance encSRINat CubicVertexCover ThreeEgalDecSRI :=
  ⟨cubicVCToThreeEgal, computableInPolyTime_cubicVCToThreeEgal, fun x =>
    (cubicVCToThreeEgal_mem_iff x).symm⟩

/-- **Theorem 5** (`main.tex:610-659`): `3-EGAL-SRI-DEC` is NP-hard. -/
theorem ThreeEgalDecSRI_npHard : NPHard encSRINat ThreeEgalDecSRI :=
  CubicVertexCover_npHard.trans polyTimeReducible_CubicVertexCover_ThreeEgalDecSRI

/-- **Theorem 5** (`main.tex:610-659`): `3-EGAL-SRI-DEC` is NP-complete. -/
theorem ThreeEgalDecSRI_npComplete : NPComplete encSRINat ThreeEgalDecSRI :=
  ⟨ThreeEgalDecSRI_mem_NP, ThreeEgalDecSRI_npHard⟩

/-- `EGAL-SRI-DEC` is NP-complete (immediate from `ThreeEgalDecSRI_npComplete`). -/
theorem EgalDecSRI_npComplete : NPComplete encSRINat EgalDecSRI := by
  refine ⟨EgalDecSRI_mem_NP, ThreeEgalDecSRI_npHard.trans ?_⟩
  refine ⟨fun p => if hasMaxPrefLenBool 3 p.1 then p else (sriPairTwo, 0), ?_, fun p => ?_⟩
  · exact ComputableInPolyTime.ite'
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _))
      ComputableInPolyTime.id' (ComputableInPolyTime.const (sriPairTwo, 0))
  · by_cases h : p.1.HasMaxPrefLen 3
    · simp only [(hasMaxPrefLenBool_eq_true_iff 3 p.1).mpr h, ↓reduceIte, ThreeEgalDecSRI,
        Set.mem_ofPred_eq, h, true_and, and_iff_right_iff_imp]
      exact fun heg => heg.1
    · have hf : hasMaxPrefLenBool 3 p.1 = false :=
        Bool.eq_false_iff.mpr fun ht => h ((hasMaxPrefLenBool_eq_true_iff 3 p.1).mp ht)
      simp [ThreeEgalDecSRI, h, hf, sriPairTwo_not_mem_Egal]

/-- **Theorem 5 (optimization hardness, `main.tex:610-622`)**: if there is a polynomial-time
algorithm finding an egalitarian stable matching for every well-formed SRI instance with preference
lists of length at most `3`, then `3-EGAL-SRI-DEC ∈ P` (so `P = NP`). -/
theorem threeEgal_mem_P_of_polyTime_threeEgal_solver
    (solve : SRIInstance → Option SRIMatching)
    (hpoly : ComputableInPolyTime solve encSRIInstance (encOption encSRIMatching))
    (hsound : ∀ I, I.IsWellFormed → I.HasMaxPrefLen 3 →
      (∀ M, solve I = some M → I.IsEgalitarian M) ∧
      (I.AdmitsStableMatching → (solve I).isSome)) :
    ThreeEgalDecSRI ∈ P encSRINat := by
  refine mem_P_of_polyTime_threeSolver
    (check := fun p M => decide (p.1.matchingCost M ≤ p.2)) hpoly
    (ComputableInPolyTime.binary_le'
      (poly_congr_slh (computableInPolyTime_matchingCost.comp
        (((ComputableInPolyTime.fst encSRIInstance encNat).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
        fun _ => by dsimp only [Function.comp_def])
      ((ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)))
    (fun _ hp => ⟨hp.1, hp.2.1⟩) fun p hwf hlen => ?_
  obtain ⟨hegal, hcomp⟩ := hsound p.1 hwf hlen
  cases hsol : solve p.1 with
  | none =>
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨_, _, _, M, hM, _⟩
    have := hcomp ⟨M, hM⟩
    rw [hsol] at this; simp at this
  | some M =>
    simp only [decide_eq_true_eq]
    have hM_eg := hegal M hsol
    exact ⟨fun ⟨_, _, _, M', hM', hle'⟩ => le_trans (hM_eg.2 M' hM') hle',
      fun hle => ⟨hwf, hlen, hwf, M, hM_eg.1, hle⟩⟩

end Papers.arxiv_2110_02555
