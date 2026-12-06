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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2110_02555.Defs
public import Papers.arxiv_2110_02555.ShortListGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_02555.MinRegret
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Short-List Gadget Rank Counts and NP Membership of SRI Decision Problems

Computes exact rank counts, egalitarian cost, and regret for `gadgetMatchingOfCover` on the
18-agent-per-vertex gadget of Section 3 (`arXiv:2110.02555`), and proves NP membership for all
eight SRI decision problems (`FCDecSRI`, `ThreeFCDecSRI`, `ThreeRMDecSRI`, `ThreeGenDecSRI`,
`LCDecSRI`, `ThreeLCDecSRI`, `EgalDecSRI`, `ThreeEgalDecSRI`).

## Main results

* `gadget_true_counts`, `gadget_false_counts`, `gadget_false_regret`.
* `sri_mem_NP_of_check` and NP membership of all eight SRI decision problems.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM SRIInstance

private theorem poly_congr_slh {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Exact rank counts, profiles, costs, and regret of `gadgetMatchingOfCover` -/

private theorem countP_range_mul_18 (n : ℕ) (P : ℕ → Bool) :
    (List.range (18 * n)).countP P =
      ∑ i ∈ Finset.range n, ((List.range 18).countP fun r => P (18 * i + r)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 18 * (k + 1) = 18 * k + 18 by ring, List.range_add, List.countP_append, ih,
      Finset.sum_range_succ, List.countP_map]
    rfl

private theorem foldl_add_range_mul_18 (n : ℕ) (f : ℕ → ℕ) :
    (List.range (18 * n)).foldl (fun acc a => acc + f a) 0 =
      ∑ i ∈ Finset.range n, (List.range 18).foldl (fun acc r => acc + f (18 * i + r)) 0 := by
  have hshift : ∀ (l : List ℕ) (g : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
    intro l g; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + g x), ih (g x), Nat.add_assoc]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 18 * (k + 1) = 18 * k + 18 by ring, List.range_add, List.foldl_append, ih,
      Finset.sum_range_succ, hshift, List.foldl_map]

private theorem countP_congr_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_congr h]

private theorem block_countRank_true {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    (C : Finset ℕ) {i : ℕ} (hi : i < G.distinctVertices.length) (k : ℕ) :
    ((List.range 18).countP fun r =>
        match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
        | some b => decide ((cubicToGadgetSRI G true).rank (18 * i + r) b = k)
        | none => false) =
      if k = 1 then (if G.distinctVertices.getD i 0 ∈ C then 13 else 14)
      else if k = 2 then (if G.distinctVertices.getD i 0 ∈ C then 1 else 0)
      else if k = 3 then 4
      else 0 := by
  have hterm : ∀ r < 18,
      (match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
        | some b => decide ((cubicToGadgetSRI G true).rank (18 * i + r) b = k)
        | none => false) =
      decide ((if G.distinctVertices.getD i 0 ∈ C then
        if r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 then 3 else if r = 6 then 2 else 1
      else
        if r = 0 ∨ r = 2 ∨ r = 4 then 3 else if r = 6 then 3 else 1) = k) := by
    intro r hr
    have hv := block_rank_val true hcub C hi hr
    have hsome : ((gadgetMatchingOfCover G C).ofPartner (18 * i + r)).isSome := by
      rw [gadgetMatchingOfCover_ofPartner C hi hr]
      cases decide (G.distinctVertices.getD i 0 ∈ C) <;> interval_cases r <;> rfl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    rw [hb] at hv ⊢
    simpa using congrArg (fun x => decide (x = k)) hv
  rw [countP_congr_eq fun r hr => hterm r (List.mem_range.mp hr)]
  by_cases hiC : G.distinctVertices.getD i 0 ∈ C <;>
    (simp only [hiC, ↓reduceIte]; rcases eq_or_ne k 1 with rfl | h1; · decide) <;>
    (rcases eq_or_ne k 2 with rfl | h2; · decide) <;>
    (rcases eq_or_ne k 3 with rfl | h3; · decide) <;>
    (simp only [h1, h2, h3, ↓reduceIte]; rw [List.countP_eq_zero]; intro r _;
      simp only [decide_eq_true_eq]; split_ifs <;> omega)

private theorem block_countRank_false {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    (C : Finset ℕ) {i : ℕ} (hi : i < G.distinctVertices.length) (k : ℕ) :
    ((List.range 18).countP fun r =>
        match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
        | some b => decide ((cubicToGadgetSRI G false).rank (18 * i + r) b = k)
        | none => false) =
      if k = 1 then 14
      else if k = 2 then (if G.distinctVertices.getD i 0 ∈ C then 0 else 1)
      else if k = 3 then (if G.distinctVertices.getD i 0 ∈ C then 4 else 3)
      else 0 := by
  have hterm : ∀ r < 18,
      (match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
        | some b => decide ((cubicToGadgetSRI G false).rank (18 * i + r) b = k)
        | none => false) =
      decide ((if G.distinctVertices.getD i 0 ∈ C then
        if r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 then 3 else if r = 6 then 1 else 1
      else
        if r = 0 ∨ r = 2 ∨ r = 4 then 3 else if r = 6 then 2 else 1) = k) := by
    intro r hr
    have hv := block_rank_val false hcub C hi hr
    have hsome : ((gadgetMatchingOfCover G C).ofPartner (18 * i + r)).isSome := by
      rw [gadgetMatchingOfCover_ofPartner C hi hr]
      cases decide (G.distinctVertices.getD i 0 ∈ C) <;> interval_cases r <;> rfl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    rw [hb] at hv ⊢
    simpa using congrArg (fun x => decide (x = k)) hv
  rw [countP_congr_eq fun r hr => hterm r (List.mem_range.mp hr)]
  by_cases hiC : G.distinctVertices.getD i 0 ∈ C <;>
    (simp only [hiC, ↓reduceIte]; rcases eq_or_ne k 1 with rfl | h1; · decide) <;>
    (rcases eq_or_ne k 2 with rfl | h2; · decide) <;>
    (rcases eq_or_ne k 3 with rfl | h3; · decide) <;>
    (simp only [h1, h2, h3, ↓reduceIte]; rw [List.countP_eq_zero]; intro r _;
      simp only [decide_eq_true_eq]; split_ifs <;> omega)

private theorem sum_ind_eq_card {G : Cslib.Complexity.Graph} {C : Finset ℕ}
    (hCV : ∀ v ∈ C, v ∈ G.vertices) :
    (∑ i ∈ Finset.range G.distinctVertices.length,
        if G.distinctVertices.getD i 0 ∈ C then 1 else 0) = C.card := by
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun i _ => G.distinctVertices.getD i 0) ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
    exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (hCV v hv))
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, List.getD_eq_getElem _ _ hi⟩
    rwa [List.getD_eq_getElem _ _ hi]

theorem gadget_true_counts {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {C : Finset ℕ}
    (hCV : ∀ v ∈ C, v ∈ G.vertices) :
    let I := cubicToGadgetSRI G true
    let M := gadgetMatchingOfCover G C
    let n := G.distinctVertices.length
    I.firstChoiceCount M = 14 * n - C.card ∧
    I.countRank M 2 = C.card ∧
    I.countRank M 3 = 4 * n ∧
    I.matchingCost M = 26 * n + C.card := by
  set I := cubicToGadgetSRI G true
  set M := gadgetMatchingOfCover G C
  set n := G.distinctVertices.length
  have hC_le : C.card ≤ n := by
    change C.card ≤ G.distinctVertices.length
    rw [Graph.length_distinctVertices G]
    exact Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hCV v hv)
  have hsumC := sum_ind_eq_card hCV
  have hcr : ∀ k, I.countRank M k =
      ∑ i ∈ Finset.range n,
        (if k = 1 then (if G.distinctVertices.getD i 0 ∈ C then 13 else 14)
        else if k = 2 then (if G.distinctVertices.getD i 0 ∈ C then 1 else 0)
        else if k = 3 then 4
        else 0) := by
    intro k
    unfold countRank
    rw [cubicToGadgetSRI_numAgents, countP_range_mul_18]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact block_countRank_true hcub C (Finset.mem_range.mp hi) k
  have hc1 : I.firstChoiceCount M = 14 * n - C.card := by
    unfold firstChoiceCount
    rw [hcr 1]
    have hsplit : ∀ i ∈ Finset.range n,
        (if G.distinctVertices.getD i 0 ∈ C then 13 else 14) +
          (if G.distinctVertices.getD i 0 ∈ C then 1 else 0) = 14 := by
      intro i _; split_ifs <;> rfl
    have htot : (∑ i ∈ Finset.range n, if G.distinctVertices.getD i 0 ∈ C then 13 else 14) +
        C.card = 14 * n := by
      rw [← hsumC, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const, Finset.card_range]
      simp; ring
    simp only [↓reduceIte]
    omega
  have hc2 : I.countRank M 2 = C.card := by
    rw [hcr 2]; simpa using hsumC
  have hc3 : I.countRank M 3 = 4 * n := by
    rw [hcr 3]; simp; ring
  have hcost : I.matchingCost M = 26 * n + C.card := by
    have hblock_cost : ∀ i < n,
        (List.range 18).foldl (fun acc r => acc + match M.ofPartner (18 * i + r) with
          | some b => I.rank (18 * i + r) b | none => 0) 0 =
        if G.distinctVertices.getD i 0 ∈ C then 27 else 26 := by
      intro i hi
      have h18 : List.range 18 =
          [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := rfl
      rw [h18]
      simp only [List.foldl_cons, List.foldl_nil]
      have hv : ∀ r < 18,
          (match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
            | some b => (cubicToGadgetSRI G true).rank (18 * i + r) b | none => 0) = _ :=
        fun r hr => block_rank_val true hcub C hi hr
      dsimp only [M, I]
      rw [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega),
        hv 5 (by omega), hv 6 (by omega), hv 7 (by omega), hv 8 (by omega), hv 9 (by omega),
        hv 10 (by omega), hv 11 (by omega), hv 12 (by omega), hv 13 (by omega), hv 14 (by omega),
        hv 15 (by omega), hv 16 (by omega), hv 17 (by omega)]
      by_cases hiC : G.distinctVertices.getD i 0 ∈ C <;> (simp only [hiC, ↓reduceIte]; decide)
    unfold matchingCost
    rw [cubicToGadgetSRI_numAgents]
    have hfold_eq :
        (List.range (18 * n)).foldl (fun acc a =>
          match M.ofPartner a with | some b => acc + I.rank a b | none => acc) 0 =
        (List.range (18 * n)).foldl (fun acc a =>
          acc + match M.ofPartner a with | some b => I.rank a b | none => 0) 0 := by
      congr 1; funext acc a; cases M.ofPartner a <;> simp
    change (List.range (18 * n)).foldl (fun acc a =>
      match M.ofPartner a with | some b => acc + I.rank a b | none => acc) 0 = _
    rw [hfold_eq, foldl_add_range_mul_18]
    rw [Finset.sum_congr rfl fun i hi => hblock_cost i (Finset.mem_range.mp hi)]
    have hsplit : ∀ i ∈ Finset.range n,
        (if G.distinctVertices.getD i 0 ∈ C then 27 else 26) =
          26 + if G.distinctVertices.getD i 0 ∈ C then 1 else 0 := by
      intro i _; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, hsumC]
    simp; ring
  exact ⟨hc1, hc2, hc3, hcost⟩

theorem gadget_false_counts {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G) {C : Finset ℕ}
    (hCV : ∀ v ∈ C, v ∈ G.vertices) :
    let I := cubicToGadgetSRI G false
    let M := gadgetMatchingOfCover G C
    let n := G.distinctVertices.length
    I.countRank M 1 = 14 * n ∧
    I.countRank M 2 = n - C.card ∧
    I.countRank M 3 = 3 * n + C.card := by
  set I := cubicToGadgetSRI G false
  set M := gadgetMatchingOfCover G C
  set n := G.distinctVertices.length
  have hC_le : C.card ≤ n := by
    change C.card ≤ G.distinctVertices.length
    rw [Graph.length_distinctVertices G]
    exact Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hCV v hv)
  have hsumC := sum_ind_eq_card hCV
  have hcr : ∀ k, I.countRank M k =
      ∑ i ∈ Finset.range n,
        (if k = 1 then 14
        else if k = 2 then (if G.distinctVertices.getD i 0 ∈ C then 0 else 1)
        else if k = 3 then (if G.distinctVertices.getD i 0 ∈ C then 4 else 3)
        else 0) := by
    intro k
    unfold countRank
    rw [cubicToGadgetSRI_numAgents, countP_range_mul_18]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact block_countRank_false hcub C (Finset.mem_range.mp hi) k
  refine ⟨?_, ?_, ?_⟩
  · rw [hcr 1]; simp; ring
  · rw [hcr 2]
    have hsplit : ∀ i ∈ Finset.range n,
        (if G.distinctVertices.getD i 0 ∈ C then 0 else 1) +
          (if G.distinctVertices.getD i 0 ∈ C then 1 else 0) = 1 := by
      intro i _; split_ifs <;> rfl
    have htot : (∑ i ∈ Finset.range n, if G.distinctVertices.getD i 0 ∈ C then 0 else 1) +
        C.card = n := by
      rw [← hsumC, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const,
        Finset.card_range]
      simp
    simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    omega
  · rw [hcr 3]
    have hsplit : ∀ i ∈ Finset.range n,
        (if G.distinctVertices.getD i 0 ∈ C then 4 else 3) =
          3 + if G.distinctVertices.getD i 0 ∈ C then 1 else 0 := by
      intro i _; split_ifs <;> rfl
    simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      hsumC]
    simp; ring

theorem gadget_false_regret {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    (hne : 0 < G.distinctVertices.length) {M : SRIMatching}
    (hM : (cubicToGadgetSRI G false).IsStable M) :
    (cubicToGadgetSRI G false).regret M = 3 ∧
    (cubicToGadgetSRI G false).IsMinRegret M := by
  have hreg_all : ∀ N, (cubicToGadgetSRI G false).IsStable N →
      (cubicToGadgetSRI G false).regret N = 3 := by
    intro N hN
    obtain ⟨C, hCV, _, rfl⟩ := gadget_stable_classification false hcub hN
    have hle : (cubicToGadgetSRI G false).regret (gadgetMatchingOfCover G C) ≤ 3 := by
      rw [← cubicToGadgetSRI_maxPrefLen false hne]
      exact (cubicToGadgetSRI G false).regret_le_maxPrefLen _
    have hc3 := (gadget_false_counts hcub hCV).2.2
    have hge : 3 ≤ (cubicToGadgetSRI G false).regret (gadgetMatchingOfCover G C) := by
      by_contra hlt
      have h0 := countRank_eq_zero_of_regret_lt (I := cubicToGadgetSRI G false)
        (M := gadgetMatchingOfCover G C) (by omega : (cubicToGadgetSRI G false).regret _ < 3)
      omega
    omega
  exact ⟨hreg_all M hM, ⟨hM, fun M' hM' => by rw [hreg_all M hM, hreg_all M' hM']⟩⟩

/-! ### Generic NP membership via padded matching certificates -/

private theorem decodeMatching_append_replicate' (n : ℕ) (u : List Bool) (k : ℕ)
    (hu : u.length = n * n) :
    decodeMatching n (u ++ List.replicate k false) = decodeMatching n u := by
  unfold decodeMatching
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have ha_lt : a < n := List.mem_range.mp ha
  refine List.find?_congr fun b hb => ?_
  have hb_lt : b < n := List.mem_range.mp hb
  have hidx : a * n + b < u.length := by
    rw [hu]
    have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha_lt
    nlinarith
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hidx, List.getD_eq_getElem _ _ hidx]

/-- Generic `NP` membership for SRI decision problems `(I, t)` verified by a polynomial-time
instance guard `guard` and matching predicate `check` (certifying an `n × n` adjacency bit-matrix
padded to `(enc (I, t)).length ^ 2`). -/
theorem sri_mem_NP_of_check {τ : Type} {encT : τ ↪ List Bool}
    {A : Set (SRIInstance × τ)}
    {guard : SRIInstance × τ → Bool}
    {check : (SRIInstance × τ) × SRIMatching → Bool}
    (hguard : ComputableInPolyTime guard (encPair encSRIInstance encT) encBool)
    (hcheck : ComputableInPolyTime check
      (encPair (encPair encSRIInstance encT) encSRIMatching) encBool)
    (hspec : ∀ p, p ∈ A ↔
      guard p = true ∧ ∃ M, p.1.IsStable M ∧ check (p, M) = true) :
    A ∈ NP (encPair encSRIInstance encT) := by
  let E := encPair encSRIInstance encT
  let V : (SRIInstance × τ) × List Bool → Bool := fun q =>
    let M := decodeMatching q.1.1.numAgents q.2
    guard q.1 && isStableBool q.1.1 M && check (q.1, M)
  have hdec : ComputableInPolyTime
      (fun q : (SRIInstance × τ) × List Bool => decodeMatching q.1.1.numAgents q.2)
      (encPair E encBits) encSRIMatching :=
    poly_congr_slh (computableInPolyTime_decodeMatching.comp
      ((computableInPolyTime_numAgents.comp
        ((ComputableInPolyTime.fst encSRIInstance encT).comp
          (ComputableInPolyTime.fst E encBits))).prod
        (ComputableInPolyTime.snd E encBits))) fun _ => by dsimp only [Function.comp_def]
  have hI : ComputableInPolyTime (fun q : (SRIInstance × τ) × List Bool => q.1.1)
      (encPair E encBits) encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encT).comp (ComputableInPolyTime.fst E encBits)
  have hV_poly : ComputableInPolyTime V (encPair E encBits) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (hguard.comp (ComputableInPolyTime.fst E encBits))
        (poly_congr_slh (computableInPolyTime_isStableBool.comp (hI.prod hdec))
          fun _ => by dsimp only [Function.comp_def]))
      (poly_congr_slh (hcheck.comp ((ComputableInPolyTime.fst E encBits).prod hdec))
        fun _ => by dsimp only [Function.comp_def])
  refine ⟨Polynomial.X ^ 2, V, hV_poly, ?_⟩
  refine IsVerifier.of_padding (fun p w _ hVw => ?_) (fun p hp => ?_)
  · simp only [V, Bool.and_eq_true, isStableBool_eq_true_iff] at hVw
    exact (hspec p).mpr ⟨hVw.1.1, decodeMatching p.1.numAgents w, hVw.1.2, hVw.2⟩
  · obtain ⟨hg, M, hM, hchk⟩ := (hspec p).mp hp
    refine ⟨encodeMatchingBits p.1.numAgents M, ?_, fun k => ?_⟩
    · rw [length_encodeMatchingBits, Polynomial.eval_pow, Polynomial.eval_X, sq]
      have h1 : p.1.numAgents ≤ (encSRIInstance p.1).length :=
        numAgents_le_length_encSRIInstance p.1
      have h2 : (encSRIInstance p.1).length ≤ (E p).length :=
        length_le_encPair_left encSRIInstance encT p
      exact Nat.mul_le_mul (le_trans h1 h2) (le_trans h1 h2)
    · simp only [V, decodeMatching_append_replicate' _ _ _ (length_encodeMatchingBits _ _),
        decodeMatching_encodeMatchingBits hM.1, hg, (isStableBool_eq_true_iff _ _).mpr hM, hchk,
        Bool.and_self]

theorem FCDecSRI_mem_NP : FCDecSRI ∈ NP encSRINat := by
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × ℕ => isWellFormedBool p.1)
    (check := fun q : (SRIInstance × ℕ) × SRIMatching =>
      decide (q.1.2 ≤ q.1.1.firstChoiceCount q.2))
    (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.binary_le'
      ((ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp
        (poly_congr_slh (computableInPolyTime_firstChoiceCount.comp
          (((ComputableInPolyTime.fst encSRIInstance encNat).comp
            (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
          fun _ => rfl)))
    fun p => by simp [FCDecSRI, isWellFormedBool_eq_true_iff]

theorem ThreeFCDecSRI_mem_NP : ThreeFCDecSRI ∈ NP encSRINat := by
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × ℕ => isWellFormedBool p.1 && hasMaxPrefLenBool 3 p.1)
    (check := fun q : (SRIInstance × ℕ) × SRIMatching =>
      decide (q.1.2 ≤ q.1.1.firstChoiceCount q.2))
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _)))
    (ComputableInPolyTime.binary_le'
      ((ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp
        (poly_congr_slh (computableInPolyTime_firstChoiceCount.comp
          (((ComputableInPolyTime.fst encSRIInstance encNat).comp
            (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
          fun _ => rfl)))
    fun p => by
      simp [ThreeFCDecSRI, isWellFormedBool_eq_true_iff, hasMaxPrefLenBool_eq_true_iff, and_assoc]

theorem ThreeRMDecSRI_mem_NP : ThreeRMDecSRI ∈ NP encSRIProfile := by
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × List ℕ =>
      isWellFormedBool p.1 && hasMaxPrefLenBool 3 p.1 && decide (p.2.length = p.1.maxPrefLen))
    (check := fun q : (SRIInstance × List ℕ) × SRIMatching =>
      listLexLeBool q.1.2 (q.1.1.profile q.2))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
        ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)))
        (ComputableInPolyTime.unary_to_binary.comp
          (computableInPolyTime_maxPrefLen.comp (ComputableInPolyTime.fst _ _)))))
    (poly_congr_slh (computableInPolyTime_listLexLeBool.comp
      (((ComputableInPolyTime.snd encSRIInstance (encList encNat)).comp
        (ComputableInPolyTime.fst _ _)).prod
        (poly_congr_slh (computableInPolyTime_profile.comp
          (((ComputableInPolyTime.fst encSRIInstance (encList encNat)).comp
            (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
          fun _ => by dsimp only [Function.comp_def])))
      fun _ => by dsimp only [Function.comp_def])
    fun p => by
      simp [ThreeRMDecSRI, isWellFormedBool_eq_true_iff, hasMaxPrefLenBool_eq_true_iff,
        listLexLeBool_eq_true_iff, and_assoc]

theorem ThreeGenDecSRI_mem_NP : ThreeGenDecSRI ∈ NP encSRIProfile := by
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × List ℕ =>
      isWellFormedBool p.1 && hasMaxPrefLenBool 3 p.1 && decide (p.2.length = p.1.maxPrefLen))
    (check := fun q : (SRIInstance × List ℕ) × SRIMatching =>
      listLexLeBool (q.1.1.reverseProfile q.2) q.1.2)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
        ((computableInPolyTime_hasMaxPrefLenBool 3).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)))
        (ComputableInPolyTime.unary_to_binary.comp
          (computableInPolyTime_maxPrefLen.comp (ComputableInPolyTime.fst _ _)))))
    (poly_congr_slh (computableInPolyTime_listLexLeBool.comp
      ((poly_congr_slh (computableInPolyTime_reverseProfile.comp
        (((ComputableInPolyTime.fst encSRIInstance (encList encNat)).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
        fun _ => by dsimp only [Function.comp_def]).prod
        ((ComputableInPolyTime.snd encSRIInstance (encList encNat)).comp
          (ComputableInPolyTime.fst _ _))))
      fun _ => by dsimp only [Function.comp_def])
    fun p => by
      simp [ThreeGenDecSRI, isWellFormedBool_eq_true_iff, hasMaxPrefLenBool_eq_true_iff,
        listLexLeBool_eq_true_iff, and_assoc]

theorem LCDecSRI_mem_NP : LCDecSRI ∈ NP encSRINat := by
  let E := encSRINat
  let hI : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.1)
      (encPair E encSRIMatching) encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encNat).comp
      (ComputableInPolyTime.fst E encSRIMatching)
  let hK : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.2)
      (encPair E encSRIMatching) encNat :=
    (ComputableInPolyTime.snd encSRIInstance encNat).comp
      (ComputableInPolyTime.fst E encSRIMatching)
  let hM : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.2)
      (encPair E encSRIMatching) encSRIMatching :=
    ComputableInPolyTime.snd E encSRIMatching
  let hreg : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.1.regret q.2)
      (encPair E encSRIMatching) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (poly_congr_slh (computableInPolyTime_regret.comp (hI.prod hM)) fun _ => rfl)
  let hminR : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × SRIMatching => computeMinRegret q.1.1)
      (encPair E encSRIMatching) encNat :=
    poly_congr_slh (computableInPolyTime_computeMinRegret.comp hI)
      fun _ => by dsimp only [Function.comp_def]
  let hcnt : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × SRIMatching => q.1.1.countRank q.2 (q.1.1.regret q.2))
      (encPair E encSRIMatching) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (poly_congr_slh (computableInPolyTime_countRank.comp ((hI.prod hM).prod hreg)) fun _ => rfl)
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × ℕ => isWellFormedBool p.1)
    (check := fun q : (SRIInstance × ℕ) × SRIMatching =>
      decide (q.1.1.regret q.2 = computeMinRegret q.1.1) &&
      decide (q.1.1.countRank q.2 (q.1.1.regret q.2) ≤ q.1.2))
    (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' hreg hminR)
      (ComputableInPolyTime.binary_le' hcnt hK))
    fun p => by
      simp only [LCDecSRI, Set.mem_ofPred_eq, isWellFormedBool_eq_true_iff, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hwf, M, hmin, hle⟩
        refine ⟨hwf, M, hmin.1, ?_, hle⟩
        rw [computeMinRegret_eq hwf ⟨M, hmin.1⟩]
        exact hmin.regret_eq_minRegret
      · rintro ⟨hwf, M, hM, hreq, hle⟩
        refine ⟨hwf, M, ⟨hM, fun M' hM' => ?_⟩, hle⟩
        obtain ⟨M₀, hM₀⟩ := exists_isMinRegret_of_admits ⟨M, hM⟩
        rw [hreq, computeMinRegret_eq hwf ⟨M, hM⟩, ← hM₀.regret_eq_minRegret]
        exact hM₀.2 M' hM'

theorem ThreeLCDecSRI_mem_NP : ThreeLCDecSRI ∈ NP encSRINat := by
  obtain ⟨m, V, hV_poly, hV_ver⟩ := LCDecSRI_mem_NP
  refine ⟨m, fun q => hasMaxPrefLenBool 3 q.1.1 && V q,
    ComputableInPolyTime.bool_and'
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp
        ((ComputableInPolyTime.fst encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)))
      hV_poly,
    fun p => ?_⟩
  constructor
  · rintro ⟨_, hlen, hlc⟩
    obtain ⟨w, hw, hVw⟩ := (hV_ver p).mp hlc
    exact ⟨w, hw, by simp [(hasMaxPrefLenBool_eq_true_iff 3 p.1).mpr hlen, hVw]⟩
  · rintro ⟨w, hw, hboth⟩
    simp only [Bool.and_eq_true] at hboth
    have hlc := (hV_ver p).mpr ⟨w, hw, hboth.2⟩
    exact ⟨hlc.1, (hasMaxPrefLenBool_eq_true_iff 3 p.1).mp hboth.1, hlc⟩

theorem EgalDecSRI_mem_NP : EgalDecSRI ∈ NP encSRINat := by
  refine sri_mem_NP_of_check
    (guard := fun p : SRIInstance × ℕ => isWellFormedBool p.1)
    (check := fun q : (SRIInstance × ℕ) × SRIMatching =>
      decide (q.1.1.matchingCost q.2 ≤ q.1.2))
    (computableInPolyTime_isWellFormedBool.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.binary_le'
      (poly_congr_slh (computableInPolyTime_matchingCost.comp
        (((ComputableInPolyTime.fst encSRIInstance encNat).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
        fun _ => by dsimp only [Function.comp_def])
      ((ComputableInPolyTime.snd encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)))
    fun p => by simp [EgalDecSRI, isWellFormedBool_eq_true_iff]

theorem ThreeEgalDecSRI_mem_NP : ThreeEgalDecSRI ∈ NP encSRINat := by
  obtain ⟨m, V, hV_poly, hV_ver⟩ := EgalDecSRI_mem_NP
  refine ⟨m, fun q => hasMaxPrefLenBool 3 q.1.1 && V q,
    ComputableInPolyTime.bool_and'
      ((computableInPolyTime_hasMaxPrefLenBool 3).comp
        ((ComputableInPolyTime.fst encSRIInstance encNat).comp (ComputableInPolyTime.fst _ _)))
      hV_poly,
    fun p => ?_⟩
  constructor
  · rintro ⟨_, hlen, heg⟩
    obtain ⟨w, hw, hVw⟩ := (hV_ver p).mp heg
    exact ⟨w, hw, by simp [(hasMaxPrefLenBool_eq_true_iff 3 p.1).mpr hlen, hVw]⟩
  · rintro ⟨w, hw, hboth⟩
    simp only [Bool.and_eq_true] at hboth
    have heg := (hV_ver p).mpr ⟨w, hw, hboth.2⟩
    exact ⟨heg.1, (hasMaxPrefLenBool_eq_true_iff 3 p.1).mp hboth.1, heg⟩


end Papers.arxiv_2110_02555
