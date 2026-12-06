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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2110_02555.IrvingPhase2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Papers.arxiv_2110_02555.IrvingPolyTime
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Forced-Edge SRI Solver

Polynomial-time forced-edge SRI subroutine ([FleinerIrvingManlove2007]; used in Theorem 8 of
`arXiv:2110.02555`): given an SRI instance `I` and a list `F` of disjoint desired pairs, decides
in polynomial time whether `I` admits a stable matching containing every pair in `F` and returns
one when it exists.

## Main definitions

* `forcedUsed`, `forcedPartner`, `forcedReducedInstance`, `solveForcedEdges`.

## Main results

* `solveForcedEdges_sound`, `solveForcedEdges_complete`, `computableInPolyTime_solveForcedEdges`.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr'' {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Part 1: Forced-edge SRI (`solveForcedEdges`) -/

/-- All endpoints appearing in the forced pair list `F`. -/
@[expose] def forcedUsed (F : List (ℕ × ℕ)) : List ℕ :=
  F.flatMap fun e => [e.1, e.2]

/-- Partner assigned to `x` by the forced pair list `F`, if `x` appears in `F`. -/
@[expose] def forcedPartner (F : List (ℕ × ℕ)) (x : ℕ) : Option ℕ :=
  match F.find? fun e => decide (e.1 = x) || decide (e.2 = x) with
  | none => none
  | some e => if e.1 = x then some e.2 else some e.1

/-- Boolean validation that `I` is well-formed and `F` is a valid internally stable partial
matching of disjoint pairs in `I`. -/
@[expose] def isValidForcedBool (I : SRIInstance) (F : List (ℕ × ℕ)) : Bool :=
  let used := forcedUsed F
  isWellFormedBool I &&
    F.all (fun e =>
      decide (e.1 < I.numAgents) && decide (e.2 < I.numAgents) &&
      decide (e.1 ≠ e.2) && decide (e.2 ∈ I.prefList e.1)) &&
    (List.range used.length).all (fun i =>
      (List.range used.length).all fun j =>
        decide (i = j) || decide (used.getD i 0 ≠ used.getD j 0)) &&
    used.all (fun a => used.all fun b =>
      !(decide (a ≠ b) && decide (b ∈ I.prefList a) &&
        I.prefersOptBool a b (forcedPartner F a) &&
        I.prefersOptBool b a (forcedPartner F b)))

/-- `mustBeatBool I F w z = true` iff some agent `u` in `F` prefers `w` to `F(u)` while `w`
prefers `u` to `z`. -/
@[expose] def mustBeatBool (I : SRIInstance) (F : List (ℕ × ℕ)) (w z : ℕ) : Bool :=
  F.any fun e =>
    (I.prefersBool e.1 w e.2 && I.prefersBool w e.1 z) ||
    (I.prefersBool e.2 w e.1 && I.prefersBool w e.2 z)

/-- `mustMatchBool I F w = true` iff some agent `u` in `F` prefers `w` to `F(u)` (so leaving `w`
unmatched would create a blocking pair `{u, w}`). -/
@[expose] def mustMatchBool (I : SRIInstance) (F : List (ℕ × ℕ)) (w : ℕ) : Bool :=
  F.any fun e => I.prefersBool e.1 w e.2 || I.prefersBool e.2 w e.1

/-- Reduced SRI instance on the same agent universe `0 .. n-1`: forced agents have empty lists, and
remaining agents keep only partners that cannot induce a blocking pair with any forced agent. -/
@[expose] def forcedReducedInstance (I : SRIInstance) (F : List (ℕ × ℕ)) : SRIInstance :=
  let used := forcedUsed F
  ⟨(List.range I.numAgents).map fun w =>
    if w ∈ used then []
    else (I.prefList w).filter fun z =>
      !(z ∈ used) && !mustBeatBool I F w z && !mustBeatBool I F z w⟩

/-- Polynomial-time forced-edge SRI solver ([FleinerIrvingManlove2007]). -/
@[expose] def solveForcedEdges (I : SRIInstance) (F : List (ℕ × ℕ)) : Option SRIMatching :=
  if isValidForcedBool I F then
    let used := forcedUsed F
    let IF := forcedReducedInstance I F
    match irving IF with
    | none => none
    | some M' =>
      if (List.range I.numAgents).all fun w =>
          decide (w ∈ used) || !mustMatchBool I F w || (M'.ofPartner w).isSome then
        some ⟨(List.range I.numAgents).map fun w =>
          if w ∈ used then forcedPartner F w else M'.ofPartner w⟩
      else none
  else none

private theorem mem_forcedUsed_iff {F : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ forcedUsed F ↔ ∃ e ∈ F, e.1 = x ∨ e.2 = x := by
  simp [forcedUsed, List.mem_flatMap, eq_comm]

private theorem forcedUsed_nodup_iff (F : List (ℕ × ℕ)) :
    (forcedUsed F).Nodup ↔
      ∀ i < (forcedUsed F).length, ∀ j < (forcedUsed F).length,
        i = j ∨ (forcedUsed F).getD i 0 ≠ (forcedUsed F).getD j 0 := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro hEq
      exact hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq))
  · intro hall ⟨i, hi⟩ ⟨j, hj⟩ hEq
    rcases hall i hi j hj with hij | hne
    · exact Fin.ext hij
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hne
      exact absurd hEq hne

private theorem isSome_iff_of_isStable_fe {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (h₁ : I.IsStable M₁) (h₂ : I.IsStable M₂) (a : ℕ) (ha : a < I.numAgents) :
    (M₁.ofPartner a).isSome = true ↔ (M₂.ofPartner a).isSome = true := by
  have hmem : a ∈ I.matchedSet M₁ ↔ a ∈ I.matchedSet M₂ := by
    rw [matchedSet_eq_of_isStable h₁ h₂]
  simp only [mem_matchedSet_iff, ha, true_and, Option.isSome_iff_exists] at hmem ⊢
  exact hmem

private theorem forcedUsed_length (F : List (ℕ × ℕ)) :
    (forcedUsed F).length = 2 * F.length := by
  unfold forcedUsed
  induction F with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons]; omega

private theorem forcedUsed_getElem (F : List (ℕ × ℕ)) (k : ℕ) (hk : k < F.length) :
    (forcedUsed F)[2 * k]'(by rw [forcedUsed_length]; omega) = F[k].1 ∧
    (forcedUsed F)[2 * k + 1]'(by rw [forcedUsed_length]; omega) = F[k].2 := by
  unfold forcedUsed
  induction F generalizing k with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k' =>
      have h1 := ih k' (Nat.lt_of_succ_lt_succ hk)
      simpa [List.flatMap_cons, show 2 * (k' + 1) = 2 * k' + 2 by omega] using h1

private theorem forcedPartner_of_mem_left {F : List (ℕ × ℕ)} (hnodup : (forcedUsed F).Nodup)
    {u v : ℕ} (hmem : (u, v) ∈ F) :
    forcedPartner F u = some v ∧ forcedPartner F v = some u := by
  have hflat_len := forcedUsed_length F
  have hunique : ∀ e ∈ F, (e.1 = u ∨ e.2 = u) → e = (u, v) := by
    intro e he hOr
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
    rcases hOr with h1 | h2
    · have hget_eq : (forcedUsed F)[2 * j]'(by omega) = (forcedUsed F)[2 * i]'(by omega) := by
        rw [(forcedUsed_getElem F j hj).1, (forcedUsed_getElem F i hi).1, hj_eq, hi_eq, h1]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
      have hji : j = i := by omega
      subst hji; rw [← hj_eq, hi_eq]
    · have hget_eq : (forcedUsed F)[2 * j + 1]'(by omega) = (forcedUsed F)[2 * i]'(by omega) := by
        rw [(forcedUsed_getElem F j hj).2, (forcedUsed_getElem F i hi).1, hj_eq, hi_eq, h2]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
      omega
  have hunique_v : ∀ e ∈ F, (e.1 = v ∨ e.2 = v) → e = (u, v) := by
    intro e he hOr
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
    rcases hOr with h1 | h2
    · have hget_eq : (forcedUsed F)[2 * j]'(by omega) = (forcedUsed F)[2 * i + 1]'(by omega) := by
        rw [(forcedUsed_getElem F j hj).1, (forcedUsed_getElem F i hi).2, hj_eq, hi_eq, h1]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
      omega
    · have hget_eq :
          (forcedUsed F)[2 * j + 1]'(by omega) = (forcedUsed F)[2 * i + 1]'(by omega) := by
        rw [(forcedUsed_getElem F j hj).2, (forcedUsed_getElem F i hi).2, hj_eq, hi_eq, h2]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
      have hji : j = i := by omega
      subst hji; rw [← hj_eq, hi_eq]
  have huv_ne : u ≠ v := by
    intro hEq; subst hEq
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hget_eq : (forcedUsed F)[2 * i]'(by omega) = (forcedUsed F)[2 * i + 1]'(by omega) := by
      rw [(forcedUsed_getElem F i hi).1, (forcedUsed_getElem F i hi).2, hi_eq]
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget_eq
    omega
  constructor
  · unfold forcedPartner
    have hsome : (F.find? fun e => decide (e.1 = u) || decide (e.2 = u)).isSome := by
      rw [List.find?_isSome]
      exact ⟨(u, v), hmem, by simp⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hspec : e.1 = u ∨ e.2 = u := by simpa using List.find?_some he
    have he_eq := hunique e (List.mem_of_find?_eq_some he) hspec
    rw [he, he_eq]; simp
  · unfold forcedPartner
    have hsome : (F.find? fun e => decide (e.1 = v) || decide (e.2 = v)).isSome := by
      rw [List.find?_isSome]
      exact ⟨(u, v), hmem, by simp⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hspec : e.1 = v ∨ e.2 = v := by simpa using List.find?_some he
    have he_eq := hunique_v e (List.mem_of_find?_eq_some he) hspec
    rw [he, he_eq]; simp [huv_ne]

private theorem mustBeatBool_eq_true_iff (I : SRIInstance) (F : List (ℕ × ℕ)) (w z : ℕ) :
    mustBeatBool I F w z = true ↔
      ∃ e ∈ F, (I.Prefers e.1 w e.2 ∧ I.Prefers w e.1 z) ∨
        (I.Prefers e.2 w e.1 ∧ I.Prefers w e.2 z) := by
  simp [mustBeatBool, List.any_eq_true, prefersBool_eq_true_iff]

private theorem mustMatchBool_eq_true_iff (I : SRIInstance) (F : List (ℕ × ℕ)) (w : ℕ) :
    mustMatchBool I F w = true ↔
      ∃ e ∈ F, I.Prefers e.1 w e.2 ∨ I.Prefers e.2 w e.1 := by
  simp [mustMatchBool, List.any_eq_true, prefersBool_eq_true_iff]

private theorem forcedReducedInstance_numAgents (I : SRIInstance) (F : List (ℕ × ℕ)) :
    (forcedReducedInstance I F).numAgents = I.numAgents := by
  simp [forcedReducedInstance, numAgents]

private theorem forcedReducedInstance_prefList {I : SRIInstance} {F : List (ℕ × ℕ)} {w : ℕ}
    (hw : w < I.numAgents) :
    (forcedReducedInstance I F).prefList w =
      if w ∈ forcedUsed F then []
      else (I.prefList w).filter fun z =>
        !(z ∈ forcedUsed F) && !mustBeatBool I F w z && !mustBeatBool I F z w := by
  rw [prefList_eq_getElem (by rw [forcedReducedInstance_numAgents]; exact hw)]
  simp [forcedReducedInstance]

private theorem forcedReducedInstance_isSubTable {I : SRIInstance} (hwf : I.IsWellFormed)
    (F : List (ℕ × ℕ)) : IsSubTable I (forcedReducedInstance I F) := by
  refine ⟨forcedReducedInstance_numAgents I F, fun w hw => ?_, fun w hw z hz => ?_⟩
  · rw [forcedReducedInstance_prefList hw]
    split_ifs
    · exact List.nil_sublist _
    · exact List.filter_sublist
  · rw [forcedReducedInstance_prefList hw, forcedReducedInstance_prefList hz]
    by_cases hwu : w ∈ forcedUsed F <;> by_cases hzu : z ∈ forcedUsed F
    · simp [hwu, hzu]
    · simp [hwu, hzu]
    · simp [hwu, hzu]
    · simp only [hwu, hzu, ↓reduceIte, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, hwf.2.2 w hw z hz]
      tauto

private theorem mem_forcedReducedInstance_iff {I : SRIInstance} {F : List (ℕ × ℕ)} {w z : ℕ}
    (hw : w < I.numAgents) :
    z ∈ (forcedReducedInstance I F).prefList w ↔
      w ∉ forcedUsed F ∧ z ∉ forcedUsed F ∧ z ∈ I.prefList w ∧
        mustBeatBool I F w z = false ∧ mustBeatBool I F z w = false := by
  rw [forcedReducedInstance_prefList hw]
  by_cases hwu : w ∈ forcedUsed F
  · simp [hwu]
  · simp only [hwu, ↓reduceIte, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    tauto

/-- **Soundness of `solveForcedEdges`**: if `solveForcedEdges I F = some M`, then `M` is a stable
matching of `I` containing every pair in `F`. -/
theorem solveForcedEdges_sound {I : SRIInstance} {F : List (ℕ × ℕ)} {M : SRIMatching}
    (hwf : I.IsWellFormed) (h : solveForcedEdges I F = some M) :
    I.IsStable M ∧ ∀ e ∈ F, M.ofPartner e.1 = some e.2 := by
  unfold solveForcedEdges at h
  split_ifs at h with hval
  · simp only [isValidForcedBool, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
    obtain ⟨⟨⟨_, hF_acc⟩, hnodup_b⟩, hno_int_bp⟩ := hval
    have hnodup : (forcedUsed F).Nodup := (forcedUsed_nodup_iff F).mpr fun i hi j hj => by
      have := hnodup_b i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
      simpa using this
    have hsub := forcedReducedInstance_isSubTable hwf F
    have hIF_wf : (forcedReducedInstance I F).IsWellFormed := hsub.isWellFormed hwf
    dsimp only at h
    cases hirv : irving (forcedReducedInstance I F) with
    | none => rw [hirv] at h; cases h
    | some M' =>
      rw [hirv] at h
      have hM'_stab : (forcedReducedInstance I F).IsStable M' := irving_sound hIF_wf hirv
      dsimp only at h
      split_ifs at h with hall_m
      · have hM_eq : M = ⟨(List.range I.numAgents).map fun w =>
            if w ∈ forcedUsed F then forcedPartner F w else M'.ofPartner w⟩ :=
          (Option.some.inj h).symm
        subst hM_eq
        have hM_of : ∀ w < I.numAgents,
            SRIMatching.ofPartner ⟨(List.range I.numAgents).map fun w =>
              if w ∈ forcedUsed F then forcedPartner F w else M'.ofPartner w⟩ w =
            if w ∈ forcedUsed F then forcedPartner F w else M'.ofPartner w := by
          intro w hw
          rw [SRIMatching.ofPartner_mk, List.getD_eq_getElem _ _ (by simp [hw])]
          simp
        have hF_mem : ∀ e ∈ F,
            SRIMatching.ofPartner ⟨(List.range I.numAgents).map fun w =>
              if w ∈ forcedUsed F then forcedPartner F w else M'.ofPartner w⟩ e.1 = some e.2 := by
          intro ⟨u, v⟩ huv
          have hacc := hF_acc (u, v) huv
          have hu_lt : u < I.numAgents := hacc.1.1.1
          rw [hM_of u hu_lt]
          have hu_used : u ∈ forcedUsed F := mem_forcedUsed_iff.mpr ⟨(u, v), huv, Or.inl rfl⟩
          simp only [hu_used, ↓reduceIte]
          exact (forcedPartner_of_mem_left hnodup huv).1
        have hM_match : I.IsMatching ⟨(List.range I.numAgents).map fun w =>
            if w ∈ forcedUsed F then forcedPartner F w else M'.ofPartner w⟩ := by
          refine ⟨by simp [numAgents], fun a ha b hab => ?_⟩
          rw [hM_of a ha] at hab
          split_ifs at hab with hau
          · obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp hau
            have hacc := hF_acc (u, v) huv
            have hp := forcedPartner_of_mem_left hnodup huv
            rcases hOr with rfl | rfl
            · rw [hp.1] at hab
              have hbv : v = b := Option.some.inj hab
              subst hbv
              refine ⟨hacc.1.2, (hwf.acceptable_iff ha).mpr hacc.2, ?_⟩
              rw [hM_of v hacc.1.1.2]
              have hv_used : v ∈ forcedUsed F := mem_forcedUsed_iff.mpr ⟨(u, v), huv, Or.inr rfl⟩
              simp [hv_used, hp.2]
            · rw [hp.2] at hab
              have hbu : u = b := Option.some.inj hab
              subst hbu
              refine ⟨hacc.1.2.symm, ((hwf.acceptable_iff hacc.1.1.1).mpr hacc.2).symm, ?_⟩
              rw [hM_of u hacc.1.1.1]
              have hu_used : u ∈ forcedUsed F := mem_forcedUsed_iff.mpr ⟨(u, v), huv, Or.inl rfl⟩
              simp [hu_used, hp.1]
          · have hab_IF := hM'_stab.1.acceptable hab
            have hmem_IF : b ∈ (forcedReducedInstance I F).prefList a := hab_IF.mem_left
            have hmem_spec := (mem_forcedReducedInstance_iff ha).mp hmem_IF
            have hacc : I.Acceptable a b := (hwf.acceptable_iff ha).mpr hmem_spec.2.2.1
            have hb_lt : b < I.numAgents := hacc.lt_right
            refine ⟨hM'_stab.1.ne_partner hab, hacc, ?_⟩
            rw [hM_of b hb_lt]
            simp [hmem_spec.2.1, hM'_stab.1.symm hab]
        have hmust_sat : ∀ w < I.numAgents, w ∉ forcedUsed F → mustMatchBool I F w = true →
            (M'.ofPartner w).isSome := by
          intro w hw hwu hm
          rw [List.all_eq_true] at hall_m
          have := hall_m w (List.mem_range.mpr hw)
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
          rcases this with (h1 | h2) | h3
          · exact absurd h1 hwu
          · rw [hm] at h2; cases h2
          · exact h3
        -- Helper: for `w ∉ used`, if some `e ∈ F` prefers `w` to its partner, `w` gets a partner
        -- better than that forced agent!
        have hbeats_forced : ∀ w < I.numAgents, w ∉ forcedUsed F →
            ∀ e ∈ F,
              (I.Prefers e.1 w e.2 → ∃ z, M'.ofPartner w = some z ∧ I.Prefers w z e.1) ∧
              (I.Prefers e.2 w e.1 → ∃ z, M'.ofPartner w = some z ∧ I.Prefers w z e.2) := by
          intro w hw hwu e he
          constructor
          · intro hpref
            have hmm : mustMatchBool I F w = true :=
              (mustMatchBool_eq_true_iff I F w).mpr ⟨e, he, Or.inl hpref⟩
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hmust_sat w hw hwu hmm)
            have hz_IF := (mem_forcedReducedInstance_iff hw).mp (hM'_stab.1.acceptable hz).mem_left
            have hnot_mb : ¬ (I.Prefers e.1 w e.2 ∧ I.Prefers w e.1 z) := by
              intro hboth
              have hmb : mustBeatBool I F w z = true :=
                (mustBeatBool_eq_true_iff I F w z).mpr ⟨e, he, Or.inl hboth⟩
              rw [hz_IF.2.2.2.1] at hmb; cases hmb
            have hnot_pref : ¬ I.Prefers w e.1 z := fun hp => hnot_mb ⟨hpref, hp⟩
            have he1_in_w : e.1 ∈ I.prefList w := by
              have hacc_e := hF_acc e he
              exact (hwf.2.2 e.1 hacc_e.1.1.1 w hw).mp hpref.1
            have hze1_ne : z ≠ e.1 := fun hEq =>
              hz_IF.2.1 (hEq ▸ mem_forcedUsed_iff.mpr ⟨e, he, Or.inl rfl⟩)
            rcases prefers_or_prefers_of_ne hz_IF.2.2.1 he1_in_w hze1_ne with hze | hez
            · exact ⟨z, hz, hze⟩
            · exact absurd hez hnot_pref
          · intro hpref
            have hmm : mustMatchBool I F w = true :=
              (mustMatchBool_eq_true_iff I F w).mpr ⟨e, he, Or.inr hpref⟩
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hmust_sat w hw hwu hmm)
            have hz_IF := (mem_forcedReducedInstance_iff hw).mp (hM'_stab.1.acceptable hz).mem_left
            have hnot_mb : ¬ (I.Prefers e.2 w e.1 ∧ I.Prefers w e.2 z) := by
              intro hboth
              have hmb : mustBeatBool I F w z = true :=
                (mustBeatBool_eq_true_iff I F w z).mpr ⟨e, he, Or.inr hboth⟩
              rw [hz_IF.2.2.2.1] at hmb; cases hmb
            have hnot_pref : ¬ I.Prefers w e.2 z := fun hp => hnot_mb ⟨hpref, hp⟩
            have he2_in_w : e.2 ∈ I.prefList w := by
              have hacc_e := hF_acc e he
              exact (hwf.2.2 e.2 hacc_e.1.1.2 w hw).mp hpref.1
            have hze2_ne : z ≠ e.2 := fun hEq =>
              hz_IF.2.1 (hEq ▸ mem_forcedUsed_iff.mpr ⟨e, he, Or.inr rfl⟩)
            rcases prefers_or_prefers_of_ne hz_IF.2.2.1 he2_in_w hze2_ne with hze | hez
            · exact ⟨z, hz, hze⟩
            · exact absurd hez hnot_pref
        refine ⟨⟨hM_match, fun a ha b hb hbp => ?_⟩, hF_mem⟩
        obtain ⟨hne_ab, hacc_ab, hpa, hpb⟩ := hbp
        rw [hM_of a ha] at hpa
        rw [hM_of b hb] at hpb
        by_cases hau : a ∈ forcedUsed F <;> by_cases hbu : b ∈ forcedUsed F
        · simp only [hau, ↓reduceIte] at hpa
          simp only [hbu, ↓reduceIte] at hpb
          have hno := hno_int_bp a hau b hbu
          have h1 : decide (a ≠ b) = true := decide_eq_true hne_ab
          have h2 : decide (b ∈ I.prefList a) = true := decide_eq_true hacc_ab.mem_left
          have h3 : I.prefersOptBool a b (forcedPartner F a) = true :=
            prefersOptBool_eq_true_iff.mpr hpa
          have h4 : I.prefersOptBool b a (forcedPartner F b) = true :=
            prefersOptBool_eq_true_iff.mpr hpb
          simp [h1, h2, h3, h4] at hno
        · simp only [hau, ↓reduceIte] at hpa
          simp only [hbu, ↓reduceIte] at hpb
          obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp hau
          have hp := forcedPartner_of_mem_left hnodup huv
          rcases hOr with rfl | rfl
          · rw [hp.1] at hpa
            obtain ⟨z, hz, hzb⟩ := (hbeats_forced b hb hbu (u, v) huv).1 hpa.2
            rw [hz] at hpb
            exact hzb.asymm hpb.2
          · rw [hp.2] at hpa
            obtain ⟨z, hz, hzb⟩ := (hbeats_forced b hb hbu (u, v) huv).2 hpa.2
            rw [hz] at hpb
            exact hzb.asymm hpb.2
        · simp only [hau, ↓reduceIte] at hpa
          simp only [hbu, ↓reduceIte] at hpb
          obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp hbu
          have hp := forcedPartner_of_mem_left hnodup huv
          rcases hOr with rfl | rfl
          · rw [hp.1] at hpb
            obtain ⟨z, hz, hza⟩ := (hbeats_forced a ha hau (u, v) huv).1 hpb.2
            rw [hz] at hpa
            exact hza.asymm hpa.2
          · rw [hp.2] at hpb
            obtain ⟨z, hz, hza⟩ := (hbeats_forced a ha hau (u, v) huv).2 hpb.2
            rw [hz] at hpa
            exact hza.asymm hpa.2
        · simp only [hau, ↓reduceIte] at hpa
          simp only [hbu, ↓reduceIte] at hpb
          by_cases hab_IF : b ∈ (forcedReducedInstance I F).prefList a
          · have hacc_IF : (forcedReducedInstance I F).Acceptable a b :=
              (hIF_wf.acceptable_iff (forcedReducedInstance_numAgents I F ▸ ha)).mpr hab_IF
            have hpo_lift : ∀ {u v : ℕ}, u < I.numAgents →
                v ∈ (forcedReducedInstance I F).prefList u →
                I.PrefersOpt u v (M'.ofPartner u) →
                (forcedReducedInstance I F).PrefersOpt u v (M'.ofPartner u) := by
              intro u v hu hv_IF hpo
              cases hMu : M'.ofPartner u with
              | none => exact ⟨hv_IF, trivial⟩
              | some w =>
                rw [hMu] at hpo
                have hw_IF : w ∈ (forcedReducedInstance I F).prefList u :=
                  (hM'_stab.1.acceptable hMu).mem_left
                exact ⟨hv_IF, (hsub.prefers_iff hwf hu).mpr ⟨hv_IF, hw_IF, hpo.2⟩⟩
            exact hM'_stab.not_blockingPair ⟨hne_ab, hacc_IF,
              hpo_lift ha hab_IF hpa, hpo_lift hb hacc_IF.mem_right hpb⟩
          · rw [mem_forcedReducedInstance_iff ha] at hab_IF
            have hmb : mustBeatBool I F a b = true ∨ mustBeatBool I F b a = true := by
              cases h1 : mustBeatBool I F a b <;> cases h2 : mustBeatBool I F b a
              · exact absurd ⟨hau, hbu, hacc_ab.mem_left, h1, h2⟩ hab_IF
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact Or.inl rfl
            rcases hmb with hmb_a | hmb_b
            · obtain ⟨e, he, ⟨hpe, hwa⟩ | ⟨hpe, hwa⟩⟩ :=
                (mustBeatBool_eq_true_iff I F a b).mp hmb_a
              · obtain ⟨z, hz, hza⟩ := (hbeats_forced a ha hau e he).1 hpe
                rw [hz] at hpa
                exact (hza.trans hwa).asymm hpa.2
              · obtain ⟨z, hz, hza⟩ := (hbeats_forced a ha hau e he).2 hpe
                rw [hz] at hpa
                exact (hza.trans hwa).asymm hpa.2
            · obtain ⟨e, he, ⟨hpe, hwb⟩ | ⟨hpe, hwb⟩⟩ :=
                (mustBeatBool_eq_true_iff I F b a).mp hmb_b
              · obtain ⟨z, hz, hzb⟩ := (hbeats_forced b hb hbu e he).1 hpe
                rw [hz] at hpb
                exact (hzb.trans hwb).asymm hpb.2
              · obtain ⟨z, hz, hzb⟩ := (hbeats_forced b hb hbu e he).2 hpe
                rw [hz] at hpb
                exact (hzb.trans hwb).asymm hpb.2

/-- **Completeness of `solveForcedEdges`**: if `I` is well-formed, `F` has disjoint endpoints, and
`I` admits a stable matching containing all pairs in `F`, then `solveForcedEdges I F` finds one. -/
theorem solveForcedEdges_complete {I : SRIInstance} {F : List (ℕ × ℕ)}
    (hwf : I.IsWellFormed) (hnodup : (forcedUsed F).Nodup)
    (hex : ∃ M, I.IsStable M ∧ ∀ e ∈ F, M.ofPartner e.1 = some e.2) :
    ∃ M, solveForcedEdges I F = some M ∧ I.IsStable M ∧ ∀ e ∈ F, M.ofPartner e.1 = some e.2 := by
  obtain ⟨M₀, hM₀, hF₀⟩ := hex
  have hM₀_used : ∀ x ∈ forcedUsed F, M₀.ofPartner x = forcedPartner F x := by
    intro x hx
    obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp hx
    have hp := forcedPartner_of_mem_left hnodup huv
    rcases hOr with rfl | rfl
    · rw [hp.1]; exact hF₀ (u, v) huv
    · rw [hp.2]; exact hM₀.1.symm (hF₀ (u, v) huv)
  have hval : isValidForcedBool I F = true := by
    unfold isValidForcedBool
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨(isWellFormedBool_eq_true_iff I).mpr hwf, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      have hMe := hF₀ e he
      have hacc := hM₀.1.acceptable hMe
      simp [hacc.lt_left, hacc.lt_right, hM₀.1.ne_partner hMe, hacc.mem_left]
    · rw [List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro j hj
      have := (forcedUsed_nodup_iff F).mp hnodup i (List.mem_range.mp hi) j (List.mem_range.mp hj)
      simpa using this
    · rw [List.all_eq_true]
      intro a ha
      rw [List.all_eq_true]
      intro b hb
      by_contra hfalse
      have ht : (decide (a ≠ b) && decide (b ∈ I.prefList a) &&
          I.prefersOptBool a b (forcedPartner F a) &&
          I.prefersOptBool b a (forcedPartner F b)) = true := by
        cases h : (decide (a ≠ b) && decide (b ∈ I.prefList a) &&
            I.prefersOptBool a b (forcedPartner F a) &&
            I.prefersOptBool b a (forcedPartner F b))
        · exfalso; exact hfalse (by rw [h]; rfl)
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, prefersOptBool_eq_true_iff] at ht
      obtain ⟨⟨⟨hne, hba⟩, hpa⟩, hpb⟩ := ht
      have ha_lt : a < I.numAgents := by
        obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp ha
        have hacc := hM₀.1.acceptable (hF₀ (u, v) huv)
        rcases hOr with rfl | rfl <;> [exact hacc.lt_left; exact hacc.lt_right]
      rw [← hM₀_used a ha] at hpa
      rw [← hM₀_used b hb] at hpb
      exact hM₀.not_blockingPair ⟨hne, (hwf.acceptable_iff ha_lt).mpr hba, hpa, hpb⟩
  let M' : SRIMatching := ⟨(List.range I.numAgents).map fun w =>
    if w ∈ forcedUsed F then none else M₀.ofPartner w⟩
  have hM'_of : ∀ w < I.numAgents,
      M'.ofPartner w = if w ∈ forcedUsed F then none else M₀.ofPartner w := by
    intro w hw
    change M'.partner.getD w none = _
    rw [List.getD_eq_getElem _ _ (by simp [M', hw])]
    simp [M']
  have hsub := forcedReducedInstance_isSubTable hwf F
  have hIF_wf := hsub.isWellFormed hwf
  have hM'_stab : (forcedReducedInstance I F).IsStable M' := by
    have hM'_match : (forcedReducedInstance I F).IsMatching M' := by
      refine ⟨?_, fun a ha b hab => ?_⟩
      · show M'.partner.length = (forcedReducedInstance I F).numAgents
        rw [forcedReducedInstance_numAgents]
        simp [M']
      have ha_I : a < I.numAgents := forcedReducedInstance_numAgents I F ▸ ha
      rw [hM'_of a ha_I] at hab
      by_cases hau : a ∈ forcedUsed F
      · simp [hau] at hab
      · simp only [hau, ↓reduceIte] at hab
        have hacc₀ := hM₀.1.acceptable hab
        have hb_I : b < I.numAgents := hacc₀.lt_right
        have hbu : b ∉ forcedUsed F := by
          intro hbu_mem
          obtain ⟨⟨u, v⟩, huv, hOr⟩ := mem_forcedUsed_iff.mp hbu_mem
          have hsym := hM₀.1.symm hab
          rcases hOr with rfl | rfl
          · rw [hF₀ (u, v) huv] at hsym
            exact hau (Option.some.inj hsym ▸ mem_forcedUsed_iff.mpr ⟨(u, v), huv, Or.inr rfl⟩)
          · rw [hM₀.1.symm (hF₀ (u, v) huv)] at hsym
            exact hau (Option.some.inj hsym ▸ mem_forcedUsed_iff.mpr ⟨(u, v), huv, Or.inl rfl⟩)
        have hno_mb : ∀ w z, w < I.numAgents → M₀.ofPartner w = some z →
            mustBeatBool I F w z = false := by
          intro w z hw hMw
          cases h : mustBeatBool I F w z
          · rfl
          · exfalso
            obtain ⟨e, he, ⟨hpe, hpw⟩ | ⟨hpe, hpw⟩⟩ := (mustBeatBool_eq_true_iff I F w z).mp h
            · have hacc_ew : I.Acceptable e.1 w :=
                (hwf.acceptable_iff (hM₀.1.acceptable (hF₀ e he)).lt_left).mpr hpe.1
              exact hM₀.not_blockingPair ⟨hwf.ne_of_acceptable hacc_ew, hacc_ew,
                ⟨hacc_ew.mem_left, by rw [hF₀ e he]; exact hpe⟩,
                ⟨hacc_ew.mem_right, by rw [hMw]; exact hpw⟩⟩
            · have hacc_ew : I.Acceptable e.2 w :=
                (hwf.acceptable_iff (hM₀.1.acceptable (hF₀ e he)).lt_right).mpr hpe.1
              exact hM₀.not_blockingPair ⟨hwf.ne_of_acceptable hacc_ew, hacc_ew,
                ⟨hacc_ew.mem_left, by rw [hM₀.1.symm (hF₀ e he)]; exact hpe⟩,
                ⟨hacc_ew.mem_right, by rw [hMw]; exact hpw⟩⟩
        have hab_IF : b ∈ (forcedReducedInstance I F).prefList a :=
          (mem_forcedReducedInstance_iff ha_I).mpr
            ⟨hau, hbu, hacc₀.mem_left, hno_mb a b ha_I hab, hno_mb b a hb_I (hM₀.1.symm hab)⟩
        refine ⟨hM₀.1.ne_partner hab, (hIF_wf.acceptable_iff ha).mpr hab_IF, ?_⟩
        rw [hM'_of b hb_I]
        simp [hbu, hM₀.1.symm hab]
    refine ⟨hM'_match, fun a ha b hb hbp => ?_⟩
    have ha_I : a < I.numAgents := forcedReducedInstance_numAgents I F ▸ ha
    have hb_I : b < I.numAgents := forcedReducedInstance_numAgents I F ▸ hb
    have hmem_IF := (mem_forcedReducedInstance_iff ha_I).mp hbp.2.1.mem_left
    have hacc_I : I.Acceptable a b := (hwf.acceptable_iff ha_I).mpr hmem_IF.2.2.1
    have hpo_down : ∀ {u v : ℕ}, u < I.numAgents → u ∉ forcedUsed F →
        (forcedReducedInstance I F).PrefersOpt u v (M'.ofPartner u) →
        I.PrefersOpt u v (M₀.ofPartner u) := by
      intro u v hu huu hpo
      rw [hM'_of u hu] at hpo
      simp only [huu, ↓reduceIte] at hpo
      cases hMu : M₀.ofPartner u with
      | none => exact ⟨(hsub.2.1 u hu).subset hpo.1, trivial⟩
      | some w =>
        rw [hMu] at hpo
        exact ⟨(hsub.2.1 u hu).subset hpo.1, ((hsub.prefers_iff hwf hu).mp hpo.2).2.2⟩
    exact hM₀.not_blockingPair ⟨hbp.1, hacc_I,
      hpo_down ha_I hmem_IF.1 hbp.2.2.1, hpo_down hb_I hmem_IF.2.1 hbp.2.2.2⟩
  obtain ⟨M'', hM''_eq, hM''_stab⟩ := irving_complete hIF_wf ⟨M', hM'_stab⟩
  have hsame := isSome_iff_of_isStable_fe hM''_stab hM'_stab
  have hall_m : ((List.range I.numAgents).all fun w =>
      decide (w ∈ forcedUsed F) || !mustMatchBool I F w || (M''.ofPartner w).isSome) = true := by
    rw [List.all_eq_true]
    intro w hw
    have hw_I : w < I.numAgents := List.mem_range.mp hw
    by_cases hwu : w ∈ forcedUsed F
    · simp [hwu]
    · by_cases hmm : mustMatchBool I F w = true
      · have hw_IF : w < (forcedReducedInstance I F).numAgents := by
          rw [forcedReducedInstance_numAgents]; exact hw_I
        have hM'_some : (M'.ofPartner w).isSome := by
          rw [hM'_of w hw_I]
          simp only [hwu, ↓reduceIte]
          by_contra hnone
          have hMw : M₀.ofPartner w = none := by
            cases h : M₀.ofPartner w with
            | none => rfl
            | some _ => simp [h] at hnone
          obtain ⟨e, he, hpe | hpe⟩ := (mustMatchBool_eq_true_iff I F w).mp hmm
          · have hacc_ew : I.Acceptable e.1 w :=
              (hwf.acceptable_iff (hM₀.1.acceptable (hF₀ e he)).lt_left).mpr hpe.1
            exact hM₀.not_blockingPair ⟨hwf.ne_of_acceptable hacc_ew, hacc_ew,
              ⟨hacc_ew.mem_left, by rw [hF₀ e he]; exact hpe⟩,
              ⟨hacc_ew.mem_right, by rw [hMw]; trivial⟩⟩
          · have hacc_ew : I.Acceptable e.2 w :=
              (hwf.acceptable_iff (hM₀.1.acceptable (hF₀ e he)).lt_right).mpr hpe.1
            exact hM₀.not_blockingPair ⟨hwf.ne_of_acceptable hacc_ew, hacc_ew,
              ⟨hacc_ew.mem_left, by rw [hM₀.1.symm (hF₀ e he)]; exact hpe⟩,
              ⟨hacc_ew.mem_right, by rw [hMw]; trivial⟩⟩
        have hM''_some : (M''.ofPartner w).isSome := (hsame w hw_IF).mpr hM'_some
        simp [hM''_some]
      · have hf : mustMatchBool I F w = false := by
          cases h : mustMatchBool I F w <;> simp_all
        simp [hf]
  let Mres : SRIMatching := ⟨(List.range I.numAgents).map fun w =>
    if w ∈ forcedUsed F then forcedPartner F w else M''.ofPartner w⟩
  have hsol : solveForcedEdges I F = some Mres := by
    unfold solveForcedEdges
    simp [hval, hM''_eq, hall_m, Mres]
  obtain ⟨hstab, hF_res⟩ := solveForcedEdges_sound hwf hsol
  exact ⟨Mres, hsol, hstab, hF_res⟩


/-! ### Part 3: Polynomial-time certificates -/

private theorem computableInPolyTime_forcedUsed :
    ComputableInPolyTime forcedUsed (encList (encPair encNat encNat)) (encList encNat) := by
  unfold forcedUsed
  have hpair : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => [p.2.1, p.2.2])
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) (encList encNat) :=
    ComputableInPolyTime.cons'
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.cons'
        ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.flatMapWith hpair ComputableInPolyTime.id' ComputableInPolyTime.id'

private theorem computableInPolyTime_forcedPartner :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => forcedPartner p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) (encOption encNat) := by
  unfold forcedPartner
  let E := encPair (encList (encPair encNat encNat)) encNat
  have hF : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1)
      E (encList (encPair encNat encNat)) := ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hpred : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.2) || decide (q.2.2 = q.1.2))
      (encPair E (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
        (hx.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
        (hx.comp (ComputableInPolyTime.fst _ _)))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (ℕ × ℕ) × ℕ) (e : ℕ × ℕ) => decide (e.1 = p.2) || decide (e.2 = p.2))
    hF hpred
  have hsome : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => if q.2.1 = q.1.2 then some q.2.2 else some q.2.1)
      (encPair E (encPair encNat encNat)) (encOption encNat) :=
    poly_congr'' (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
          (hx.comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.optionSome encNat).comp
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)))
        ((ComputableInPolyTime.optionSome encNat).comp
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))))
      fun q => by by_cases h : q.2.1 = q.1.2 <;> simp [h]
  exact poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : List (ℕ × ℕ) × ℕ) (e : ℕ × ℕ) =>
        if e.1 = p.2 then some e.2 else some e.1)
      hfind (ComputableInPolyTime.const none) hsome) fun p => by
    cases p.1.find? (fun e => decide (e.1 = p.2) || decide (e.2 = p.2)) <;> rfl

theorem forcedUsed_map {α : Type} (l : List α) (f : α → ℕ × ℕ) :
    forcedUsed (l.map f) = l.flatMap fun x => [(f x).1, (f x).2] := by
  unfold forcedUsed; rw [List.flatMap_map]

private abbrev encForcedList : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)
private abbrev encSRIForced : SRIInstance × List (ℕ × ℕ) ↪ List Bool :=
  encPair encSRIInstance encForcedList

private theorem computableInPolyTime_isValidForcedBool :
    ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => isValidForcedBool p.1 p.2)
      encSRIForced encBool := by
  unfold isValidForcedBool
  let E := encSRIForced
  have hI : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hF : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => p.2) E encForcedList :=
    ComputableInPolyTime.snd _ _
  have hused : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => forcedUsed p.2)
      E (encList encNat) := computableInPolyTime_forcedUsed.comp hF
  have hwf_b := computableInPolyTime_isWellFormedBool.comp hI
  have hacc_e : ComputableInPolyTime
      (fun q : (SRIInstance × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 < q.1.1.numAgents) && decide (q.2.2 < q.1.1.numAgents) &&
        decide (q.2.1 ≠ q.2.2) && decide (q.2.2 ∈ q.1.1.prefList q.2.1))
      (encPair E (encPair encNat encNat)) encBool := by
    let E2 := encPair E (encPair encNat encNat)
    have hI2 : ComputableInPolyTime (fun q : (SRIInstance × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
        E2 encSRIInstance := hI.comp (ComputableInPolyTime.fst _ _)
    have hn2 : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.numAgents) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_numAgents.comp hI2)
    have he1 : ComputableInPolyTime (fun q : (SRIInstance × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        E2 encNat := (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime (fun q : (SRIInstance × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        E2 encNat := (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_lt' he1 hn2)
          (ComputableInPolyTime.binary_lt' he2 hn2))
        (ComputableInPolyTime.decide_ne he1 he2))
      (ComputableInPolyTime.decide_mem
        (computableInPolyTime_prefList_binary.comp (hI2.prod he1)) he2)
  have hF_all := ComputableInPolyTime.allWithInput
    (test := fun (p : SRIInstance × List (ℕ × ℕ)) (e : ℕ × ℕ) =>
      decide (e.1 < p.1.numAgents) && decide (e.2 < p.1.numAgents) &&
      decide (e.1 ≠ e.2) && decide (e.2 ∈ p.1.prefList e.1))
    hF hacc_e
  have hru : ComputableInPolyTime
      (fun p : SRIInstance × List (ℕ × ℕ) => List.range (forcedUsed p.2).length)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hused)
  have hnodup_outer : ComputableInPolyTime
      (fun p : SRIInstance × List (ℕ × ℕ) =>
        (List.range (forcedUsed p.2).length).all fun i =>
          (List.range (forcedUsed p.2).length).all fun j =>
            decide (i = j) || decide ((forcedUsed p.2).getD i 0 ≠ (forcedUsed p.2).getD j 0))
      E encBool := by
    let E2 := encPair E encUnary
    have hru2 := hru.comp (ComputableInPolyTime.fst E encUnary)
    have hinner : ComputableInPolyTime
        (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ =>
          decide (w.1.2 = w.2) ||
          decide ((forcedUsed w.1.1.2).getD w.1.2 0 ≠ (forcedUsed w.1.1.2).getD w.2 0))
        (encPair E2 encUnary) encBool := by
      let E3 := encPair E2 encUnary
      have hu3 : ComputableInPolyTime
          (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => forcedUsed w.1.1.2)
          E3 (encList encNat) :=
        hused.comp
          ((ComputableInPolyTime.fst E encUnary).comp (ComputableInPolyTime.fst E2 encUnary))
      have hi3 : ComputableInPolyTime (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.1.2)
          E3 encUnary :=
        (ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst E2 encUnary)
      have hj3 : ComputableInPolyTime (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.2)
          E3 encUnary := ComputableInPolyTime.snd E2 encUnary
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.unary_to_binary.comp hi3)
          (ComputableInPolyTime.unary_to_binary.comp hj3))
        (ComputableInPolyTime.decide_ne
          (ComputableInPolyTime.listGetDWithInput hu3 hi3 0)
          (ComputableInPolyTime.listGetDWithInput hu3 hj3 0))
    exact ComputableInPolyTime.allWithInput hru (ComputableInPolyTime.allWithInput hru2 hinner)
  have hbp_outer : ComputableInPolyTime
      (fun p : SRIInstance × List (ℕ × ℕ) =>
        (forcedUsed p.2).all fun a => (forcedUsed p.2).all fun b =>
          !(decide (a ≠ b) && decide (b ∈ p.1.prefList a) &&
            p.1.prefersOptBool a b (forcedPartner p.2 a) &&
            p.1.prefersOptBool b a (forcedPartner p.2 b)))
      E encBool := by
    let E2 := encPair E encNat
    have hu2 := hused.comp (ComputableInPolyTime.fst E encNat)
    have hinner : ComputableInPolyTime
        (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ =>
          !(decide (w.1.2 ≠ w.2) && decide (w.2 ∈ w.1.1.1.prefList w.1.2) &&
            w.1.1.1.prefersOptBool w.1.2 w.2 (forcedPartner w.1.1.2 w.1.2) &&
            w.1.1.1.prefersOptBool w.2 w.1.2 (forcedPartner w.1.1.2 w.2)))
        (encPair E2 encNat) encBool := by
      let E3 := encPair E2 encNat
      have hI3 : ComputableInPolyTime
          (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.1.1.1) E3 encSRIInstance :=
        hI.comp ((ComputableInPolyTime.fst E encNat).comp (ComputableInPolyTime.fst E2 encNat))
      have hF3 : ComputableInPolyTime
          (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.1.1.2) E3 encForcedList :=
        hF.comp ((ComputableInPolyTime.fst E encNat).comp (ComputableInPolyTime.fst E2 encNat))
      have ha3 : ComputableInPolyTime (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.1.2)
          E3 encNat := (ComputableInPolyTime.snd E encNat).comp (ComputableInPolyTime.fst E2 encNat)
      have hb3 : ComputableInPolyTime (fun w : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => w.2)
          E3 encNat := ComputableInPolyTime.snd E2 encNat
      have hpa := computableInPolyTime_prefersOptBool.comp
        (((hI3.prod ha3).prod hb3).prod (computableInPolyTime_forcedPartner.comp (hF3.prod ha3)))
      have hpb := computableInPolyTime_prefersOptBool.comp
        (((hI3.prod hb3).prod ha3).prod (computableInPolyTime_forcedPartner.comp (hF3.prod hb3)))
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.decide_ne ha3 hb3)
              (ComputableInPolyTime.decide_mem
                (computableInPolyTime_prefList_binary.comp (hI3.prod ha3)) hb3))
            hpa)
          hpb)
    exact ComputableInPolyTime.allWithInput hused (ComputableInPolyTime.allWithInput hu2 hinner)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf_b hF_all) hnodup_outer)
    hbp_outer

private theorem computableInPolyTime_mustBeatBool :
    ComputableInPolyTime
      (fun p : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => mustBeatBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSRIInstance (encList (encPair encNat encNat))) encNat) encNat)
      encBool := by
  unfold mustBeatBool
  let EF := encList (encPair encNat encNat)
  let E0 := encPair encSRIInstance EF
  let E1 := encPair E0 encNat
  let E := encPair E1 encNat
  have hF : ComputableInPolyTime (fun p : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2) E EF :=
    (ComputableInPolyTime.snd encSRIInstance EF).comp
      ((ComputableInPolyTime.fst E0 encNat).comp (ComputableInPolyTime.fst E1 encNat))
  have hpred : ComputableInPolyTime
      (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
        (q.1.1.1.1.prefersBool q.2.1 q.1.1.2 q.2.2 && q.1.1.1.1.prefersBool q.1.1.2 q.2.1 q.1.2) ||
        (q.1.1.1.1.prefersBool q.2.2 q.1.1.2 q.2.1 && q.1.1.1.1.prefersBool q.1.1.2 q.2.2 q.1.2))
      (encPair E (encPair encNat encNat)) encBool := by
    let E2 := encPair E (encPair encNat encNat)
    have hI : ComputableInPolyTime
        (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.1)
        E2 encSRIInstance :=
      (ComputableInPolyTime.fst encSRIInstance EF).comp
        ((ComputableInPolyTime.fst E0 encNat).comp
          ((ComputableInPolyTime.fst E1 encNat).comp
            (ComputableInPolyTime.fst E (encPair encNat encNat))))
    have hw : ComputableInPolyTime
        (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2) E2 encNat :=
      (ComputableInPolyTime.snd E0 encNat).comp
        ((ComputableInPolyTime.fst E1 encNat).comp
          (ComputableInPolyTime.fst E (encPair encNat encNat)))
    have hz : ComputableInPolyTime
        (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2) E2 encNat :=
      (ComputableInPolyTime.snd E1 encNat).comp
        (ComputableInPolyTime.fst E (encPair encNat encNat))
    have he1 : ComputableInPolyTime
        (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1) E2 encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd E (encPair encNat encNat))
    have he2 : ComputableInPolyTime
        (fun q : (((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) E2 encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd E (encPair encNat encNat))
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_prefersBool.comp (((hI.prod he1).prod hw).prod he2))
        (computableInPolyTime_prefersBool.comp (((hI.prod hw).prod he1).prod hz)))
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_prefersBool.comp (((hI.prod he2).prod hw).prod he1))
        (computableInPolyTime_prefersBool.comp (((hI.prod hw).prod he2).prod hz)))
  exact ComputableInPolyTime.anyWithInput hF hpred

private theorem computableInPolyTime_mustMatchBool :
    ComputableInPolyTime
      (fun p : (SRIInstance × List (ℕ × ℕ)) × ℕ => mustMatchBool p.1.1 p.1.2 p.2)
      (encPair (encPair encSRIInstance (encList (encPair encNat encNat))) encNat) encBool := by
  unfold mustMatchBool
  let EF := encList (encPair encNat encNat)
  let E0 := encPair encSRIInstance EF
  let E := encPair E0 encNat
  have hF : ComputableInPolyTime (fun p : (SRIInstance × List (ℕ × ℕ)) × ℕ => p.1.2) E EF :=
    (ComputableInPolyTime.snd encSRIInstance EF).comp (ComputableInPolyTime.fst E0 encNat)
  have hpred : ComputableInPolyTime
      (fun q : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        q.1.1.1.prefersBool q.2.1 q.1.2 q.2.2 || q.1.1.1.prefersBool q.2.2 q.1.2 q.2.1)
      (encPair E (encPair encNat encNat)) encBool := by
    let E2 := encPair E (encPair encNat encNat)
    have hI : ComputableInPolyTime
        (fun q : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.1) E2 encSRIInstance :=
      (ComputableInPolyTime.fst encSRIInstance EF).comp
        ((ComputableInPolyTime.fst E0 encNat).comp
          (ComputableInPolyTime.fst E (encPair encNat encNat)))
    have hw : ComputableInPolyTime
        (fun q : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.2) E2 encNat :=
      (ComputableInPolyTime.snd E0 encNat).comp
        (ComputableInPolyTime.fst E (encPair encNat encNat))
    have he1 : ComputableInPolyTime
        (fun q : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.1) E2 encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd E (encPair encNat encNat))
    have he2 : ComputableInPolyTime
        (fun q : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.2.2) E2 encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd E (encPair encNat encNat))
    exact ComputableInPolyTime.bool_or'
      (computableInPolyTime_prefersBool.comp (((hI.prod he1).prod hw).prod he2))
      (computableInPolyTime_prefersBool.comp (((hI.prod he2).prod hw).prod he1))
  exact ComputableInPolyTime.anyWithInput hF hpred

private theorem computableInPolyTime_forcedReducedInstance :
    ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => forcedReducedInstance p.1 p.2)
      encSRIForced encSRIInstance := by
  unfold forcedReducedInstance
  let E := encSRIForced
  have hI : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hused : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => forcedUsed p.2)
      E (encList encNat) := computableInPolyTime_forcedUsed.comp (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => List.range p.1.numAgents)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hI)
  have hrow : ComputableInPolyTime
      (fun q : (SRIInstance × List (ℕ × ℕ)) × ℕ =>
        if q.2 ∈ forcedUsed q.1.2 then []
        else (q.1.1.prefList q.2).filter fun z =>
          !(z ∈ forcedUsed q.1.2) && !mustBeatBool q.1.1 q.1.2 q.2 z &&
          !mustBeatBool q.1.1 q.1.2 z q.2)
      (encPair E encUnary) (encList encNat) := by
    let E2 := encPair E encUnary
    have hw_bin : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × ℕ => q.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd E encUnary)
    have hused2 : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × ℕ => forcedUsed q.1.2) E2 (encList encNat) :=
      hused.comp (ComputableInPolyTime.fst E encUnary)
    have hlist : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × ℕ => q.1.1.prefList q.2) E2 (encList encNat) :=
      computableInPolyTime_prefList_unary.comp
        ((hI.comp (ComputableInPolyTime.fst E encUnary)).prod (ComputableInPolyTime.snd E encUnary))
    have hfilt : ComputableInPolyTime
        (fun r : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ =>
          !(r.2 ∈ forcedUsed r.1.1.2) && !mustBeatBool r.1.1.1 r.1.1.2 r.1.2 r.2 &&
          !mustBeatBool r.1.1.1 r.1.1.2 r.2 r.1.2)
        (encPair E2 encNat) encBool := by
      let E3 := encPair E2 encNat
      have hIF3 : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1) E3 E :=
        (ComputableInPolyTime.fst E encUnary).comp (ComputableInPolyTime.fst E2 encNat)
      have hw3 : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.2) E3 encNat :=
        hw_bin.comp (ComputableInPolyTime.fst E2 encNat)
      have hz3 : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × ℕ) × ℕ => r.2) E3 encNat :=
        ComputableInPolyTime.snd E2 encNat
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.decide_mem (hused.comp hIF3) hz3))
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_mustBeatBool.comp ((hIF3.prod hw3).prod hz3))))
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_mustBeatBool.comp ((hIF3.prod hz3).prod hw3)))
    exact poly_congr'' (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_mem hused2 hw_bin)
        (ComputableInPolyTime.const [])
        (ComputableInPolyTime.filterWithInput
          (test := fun (q : (SRIInstance × List (ℕ × ℕ)) × ℕ) (z : ℕ) =>
            !(z ∈ forcedUsed q.1.2) && !mustBeatBool q.1.1 q.1.2 q.2 z &&
            !mustBeatBool q.1.1 q.1.2 z q.2)
          hlist hfilt)) fun q => by
      by_cases h : q.2 ∈ forcedUsed q.1.2 <;> simp [h]
  exact computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hr)

/-- **Polynomial-time certificate for `solveForcedEdges`**. -/
@[fun_prop]
theorem computableInPolyTime_solveForcedEdges :
    ComputableInPolyTime (fun p : SRIInstance × List (ℕ × ℕ) => solveForcedEdges p.1 p.2)
      (encPair encSRIInstance (encList (encPair encNat encNat))) (encOption encSRIMatching) := by
  unfold solveForcedEdges
  let E := encSRIForced
  have hI := ComputableInPolyTime.fst encSRIInstance encForcedList
  have hF := ComputableInPolyTime.snd encSRIInstance encForcedList
  have hirv := computableInPolyTime_irving.comp computableInPolyTime_forcedReducedInstance
  have hsome_body : ComputableInPolyTime
      (fun q : (SRIInstance × List (ℕ × ℕ)) × SRIMatching =>
        if (List.range q.1.1.numAgents).all fun w =>
            decide (w ∈ forcedUsed q.1.2) || !mustMatchBool q.1.1 q.1.2 w ||
            (q.2.ofPartner w).isSome then
          some ⟨(List.range q.1.1.numAgents).map fun w =>
            if w ∈ forcedUsed q.1.2 then forcedPartner q.1.2 w else q.2.ofPartner w⟩
        else none)
      (encPair E encSRIMatching) (encOption encSRIMatching) := by
    let E2 := encPair E encSRIMatching
    have hIF2 : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × SRIMatching => q.1) E2 E :=
      ComputableInPolyTime.fst E encSRIMatching
    have hM2 : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × SRIMatching => q.2) E2 encSRIMatching :=
      ComputableInPolyTime.snd E encSRIMatching
    have hr2 : ComputableInPolyTime
        (fun q : (SRIInstance × List (ℕ × ℕ)) × SRIMatching => List.range q.1.1.numAgents)
        E2 (encList encUnary) :=
      ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp (hI.comp hIF2))
    have hchk_inner : ComputableInPolyTime
        (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ =>
          decide (r.2 ∈ forcedUsed r.1.1.2) || !mustMatchBool r.1.1.1 r.1.1.2 r.2 ||
          (r.1.2.ofPartner r.2).isSome)
        (encPair E2 encUnary) encBool := by
      let E3 := encPair E2 encUnary
      have hIF3 := hIF2.comp (ComputableInPolyTime.fst E2 encUnary)
      have hw_u : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ => r.2) E3 encUnary :=
        ComputableInPolyTime.snd E2 encUnary
      have hw_b : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ => r.2) E3 encNat :=
        ComputableInPolyTime.unary_to_binary.comp hw_u
      have hpart := computableInPolyTime_ofPartner_unary.comp
        ((hM2.comp (ComputableInPolyTime.fst E2 encUnary)).prod hw_u)
      have hisSome : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ =>
            (r.1.2.ofPartner r.2).isSome) E3 encBool :=
        poly_congr'' (ComputableInPolyTime.optionElimWithInput
            (body := fun (_ : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ) (_ : ℕ) => true)
            hpart (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)) fun r => by
          dsimp only [Function.comp_def]
          cases r.1.2.ofPartner r.2 <;> rfl
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.decide_mem
            (computableInPolyTime_forcedUsed.comp (hF.comp hIF3)) hw_b)
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_mustMatchBool.comp (hIF3.prod hw_b))))
        hisSome
    have hchk := ComputableInPolyTime.allWithInput
      (test := fun (q : (SRIInstance × List (ℕ × ℕ)) × SRIMatching) (w : ℕ) =>
        decide (w ∈ forcedUsed q.1.2) || !mustMatchBool q.1.1 q.1.2 w || (q.2.ofPartner w).isSome)
      hr2 hchk_inner
    have hmap_inner : ComputableInPolyTime
        (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ =>
          if r.2 ∈ forcedUsed r.1.1.2 then forcedPartner r.1.1.2 r.2 else r.1.2.ofPartner r.2)
        (encPair E2 encUnary) (encOption encNat) := by
      let E3 := encPair E2 encUnary
      have hF3 := (hF.comp hIF2).comp (ComputableInPolyTime.fst E2 encUnary)
      have hw_u : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ => r.2) E3 encUnary :=
        ComputableInPolyTime.snd E2 encUnary
      have hw_b : ComputableInPolyTime
          (fun r : ((SRIInstance × List (ℕ × ℕ)) × SRIMatching) × ℕ => r.2) E3 encNat :=
        ComputableInPolyTime.unary_to_binary.comp hw_u
      exact poly_congr'' (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_mem (computableInPolyTime_forcedUsed.comp hF3) hw_b)
          (computableInPolyTime_forcedPartner.comp (hF3.prod hw_b))
          (computableInPolyTime_ofPartner_unary.comp
            ((hM2.comp (ComputableInPolyTime.fst E2 encUnary)).prod hw_u))) fun r => by
        by_cases h : r.2 ∈ forcedUsed r.1.1.2 <;> simp [h]
    have hbuild := (ComputableInPolyTime.optionSome encSRIMatching).comp
      (computableInPolyTime_mkSRIMatching.comp
        (ComputableInPolyTime.mapWith hmap_inner ComputableInPolyTime.id' hr2))
    exact poly_congr'' (ComputableInPolyTime.ite' hchk hbuild (ComputableInPolyTime.const none))
      fun q => by dsimp only; split_ifs <;> rfl
  have hmatch : ComputableInPolyTime
      (fun p : SRIInstance × List (ℕ × ℕ) =>
        match irving (forcedReducedInstance p.1 p.2) with
        | none => none
        | some M' =>
          if (List.range p.1.numAgents).all fun w =>
              decide (w ∈ forcedUsed p.2) || !mustMatchBool p.1 p.2 w ||
              (M'.ofPartner w).isSome then
            some (SRIMatching.mk ((List.range p.1.numAgents).map fun w =>
              if w ∈ forcedUsed p.2 then forcedPartner p.2 w else M'.ofPartner w))
          else none)
      E (encOption encSRIMatching) :=
    poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : SRIInstance × List (ℕ × ℕ)) (M' : SRIMatching) =>
        if (List.range p.1.numAgents).all fun w =>
            decide (w ∈ forcedUsed p.2) || !mustMatchBool p.1 p.2 w ||
            (M'.ofPartner w).isSome then
          some (SRIMatching.mk ((List.range p.1.numAgents).map fun w =>
            if w ∈ forcedUsed p.2 then forcedPartner p.2 w else M'.ofPartner w))
        else none)
      hirv (ComputableInPolyTime.const none) hsome_body) fun p => by
      dsimp only [Function.comp_def]
      cases irving (forcedReducedInstance p.1 p.2) <;> rfl
  exact poly_congr'' (ComputableInPolyTime.ite' computableInPolyTime_isValidForcedBool
      hmatch (ComputableInPolyTime.const none)) fun p => by
    by_cases h : isValidForcedBool p.1 p.2 = true <;> simp [h]


end Papers.arxiv_2110_02555
