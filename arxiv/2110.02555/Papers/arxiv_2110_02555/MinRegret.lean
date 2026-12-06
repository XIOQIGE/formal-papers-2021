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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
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
# Unmatched-Agent Cleaning and Exact Minimum-Regret SRI

Polynomial-time unmatched-agent cleaning, regret truncation, and exact minimum-regret SRI solver
(used for `3-LC-DEC-SRI ∈ NP` and the corrected truncation step of Theorem 9 of `arXiv:2110.02555`).

## Main definitions

* `cleanUnmatched`, `truncateAtRegret`, `minRegretMatching`, `computeMinRegret`,
  `minRegretInstance`.

## Main results

* `cleanUnmatched_isStable_iff`, `truncateAtRegret_isStable_iff`, `minRegretMatching_sound`,
  `minRegretMatching_complete`, `computeMinRegret_eq`, `minRegretInstance_isStable_iff`.
* `computableInPolyTime_cleanUnmatched`, `computableInPolyTime_minRegretMatching`,
  `computableInPolyTime_computeMinRegret`, `computableInPolyTime_minRegretInstance`.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr'' {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem isSome_iff_of_isStable_mr {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (h₁ : I.IsStable M₁) (h₂ : I.IsStable M₂) (a : ℕ) (ha : a < I.numAgents) :
    (M₁.ofPartner a).isSome = true ↔ (M₂.ofPartner a).isSome = true := by
  have hmem : a ∈ I.matchedSet M₁ ↔ a ∈ I.matchedSet M₂ := by
    rw [matchedSet_eq_of_isStable h₁ h₂]
  simp only [mem_matchedSet_iff, ha, true_and, Option.isSome_iff_exists] at hmem ⊢
  exact hmem

/-! ### Part 2: Unmatched-agent cleaning and exact minimum-regret SRI -/

/-- Remove all agents left unmatched by `M₀`, together with any pair `{a, b}` of matched agents
where an unmatched agent `u` is preferred by `a` over `b` (or by `b` over `a`). -/
@[expose] def cleanUnmatched (I : SRIInstance) (M₀ : SRIMatching) : SRIInstance :=
  ⟨(List.range I.numAgents).map fun a =>
    if (M₀.ofPartner a).isSome then
      (I.prefList a).filter fun b =>
        (M₀.ofPartner b).isSome &&
        (List.range I.numAgents).all (fun u =>
          (M₀.ofPartner u).isSome || !decide (u ∈ I.prefList a) || I.prefersBool a b u) &&
        (List.range I.numAgents).all (fun u =>
          (M₀.ofPartner u).isSome || !decide (u ∈ I.prefList b) || I.prefersBool b a u)
    else []⟩

/-- Truncate a cleaned subtable `J` of `I` to pairs `{a, b}` with `I.rank a b ≤ r` and
`I.rank b a ≤ r`. -/
@[expose] def truncateAtRegret (I J : SRIInstance) (r : ℕ) : SRIInstance :=
  ⟨(List.range J.numAgents).map fun a =>
    (J.prefList a).filter fun b =>
      decide (I.rank a b ≤ r) && decide (I.rank b a ≤ r)⟩

/-- Polynomial-time algorithm computing a minimum-regret stable matching of `I` (or `none` if `I`
is ill-formed or admits no stable matching). -/
@[expose] def minRegretMatching (I : SRIInstance) : Option SRIMatching :=
  if isWellFormedBool I then
    match irving I with
    | none => none
    | some M₀ =>
      let Ic := cleanUnmatched I M₀
      match (List.range (I.maxPrefLen + 1)).find? fun r =>
          match irving (truncateAtRegret I Ic r) with
          | none => false
          | some M =>
            (List.range I.numAgents).all fun a =>
              !(M₀.ofPartner a).isSome || (M.ofPartner a).isSome with
      | none => some M₀
      | some r => irving (truncateAtRegret I Ic r)
  else none

/-- Polynomial-time computation of the exact minimum regret of `I` (`0` if unsolvable). -/
@[expose] def computeMinRegret (I : SRIInstance) : ℕ :=
  match minRegretMatching I with
  | none => 0
  | some M => I.regret M

/-- The cleaned and regret-truncated sub-instance `J_R` of `I` whose stable matchings are in
exact bijection with the minimum-regret stable matchings of `I`. -/
@[expose] def minRegretInstance (I : SRIInstance) : SRIInstance :=
  match irving I with
  | none => I
  | some M₀ => truncateAtRegret I (cleanUnmatched I M₀) (computeMinRegret I)

/-- When `irving I = some M₀`, `minRegretInstance I` equals the cleaned, regret-truncated
sub-instance `truncateAtRegret I (cleanUnmatched I M₀) (computeMinRegret I)`. -/
theorem minRegretInstance_eq_of_irving {I : SRIInstance} {M₀ : SRIMatching}
    (h : irving I = some M₀) :
    minRegretInstance I = truncateAtRegret I (cleanUnmatched I M₀) (computeMinRegret I) := by
  unfold minRegretInstance; rw [h]

theorem cleanUnmatched_numAgents (I : SRIInstance) (M₀ : SRIMatching) :
    (cleanUnmatched I M₀).numAgents = I.numAgents := by
  simp [cleanUnmatched, numAgents]

theorem cleanUnmatched_prefList {I : SRIInstance} {M₀ : SRIMatching} {a : ℕ}
    (ha : a < I.numAgents) :
    (cleanUnmatched I M₀).prefList a =
      if (M₀.ofPartner a).isSome then
        (I.prefList a).filter fun b =>
          (M₀.ofPartner b).isSome &&
          (List.range I.numAgents).all (fun u =>
            (M₀.ofPartner u).isSome || !decide (u ∈ I.prefList a) || I.prefersBool a b u) &&
          (List.range I.numAgents).all (fun u =>
            (M₀.ofPartner u).isSome || !decide (u ∈ I.prefList b) || I.prefersBool b a u)
      else [] := by
  rw [prefList_eq_getElem (by rw [cleanUnmatched_numAgents]; exact ha)]
  simp [cleanUnmatched]

theorem mem_cleanUnmatched_iff {I : SRIInstance} {M₀ : SRIMatching} {a b : ℕ}
    (ha : a < I.numAgents) :
    b ∈ (cleanUnmatched I M₀).prefList a ↔
      (M₀.ofPartner a).isSome ∧ (M₀.ofPartner b).isSome ∧ b ∈ I.prefList a ∧
      (∀ u < I.numAgents, M₀.ofPartner u = none → u ∈ I.prefList a → I.Prefers a b u) ∧
      (∀ u < I.numAgents, M₀.ofPartner u = none → u ∈ I.prefList b → I.Prefers b a u) := by
  rw [cleanUnmatched_prefList ha]
  by_cases ha_m : (M₀.ofPartner a).isSome = true
  · simp only [ha_m, ↓reduceIte, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      prefersBool_eq_true_iff]
    constructor
    · rintro ⟨hb_I, ⟨hb_m, h1⟩, h2⟩
      refine ⟨trivial, hb_m, hb_I, fun u hu hnone hu_a => ?_, fun u hu hnone hu_b => ?_⟩
      · rcases h1 u hu with (hm | hna) | hp
        · rw [hnone] at hm; cases hm
        · exact absurd hu_a hna
        · exact hp
      · rcases h2 u hu with (hm | hnb) | hp
        · rw [hnone] at hm; cases hm
        · exact absurd hu_b hnb
        · exact hp
    · rintro ⟨_, hb_m, hb_I, h1, h2⟩
      refine ⟨hb_I, ⟨hb_m, fun u hu => ?_⟩, fun u hu => ?_⟩
      · cases hMu : M₀.ofPartner u with
        | some _ => left; left; simp
        | none =>
          by_cases hua : u ∈ I.prefList a
          · right; exact h1 u hu hMu hua
          · left; right; exact hua
      · cases hMu : M₀.ofPartner u with
        | some _ => left; left; simp
        | none =>
          by_cases hub : u ∈ I.prefList b
          · right; exact h2 u hu hMu hub
          · left; right; exact hub
  · simp [ha_m]

theorem cleanUnmatched_isSubTable {I : SRIInstance} (hwf : I.IsWellFormed) (M₀ : SRIMatching) :
    IsSubTable I (cleanUnmatched I M₀) := by
  refine ⟨cleanUnmatched_numAgents I M₀, fun a ha => ?_, fun a ha b hb => ?_⟩
  · rw [cleanUnmatched_prefList ha]
    split_ifs
    · exact List.filter_sublist
    · exact List.nil_sublist _
  · rw [mem_cleanUnmatched_iff ha, mem_cleanUnmatched_iff hb, hwf.2.2 a ha b hb]
    tauto

/-- **Exact stability bijection for `cleanUnmatched`**: when `M₀` is any stable matching of `I`,
`cleanUnmatched I M₀` has the exact same set of stable matchings as `I`. -/
theorem cleanUnmatched_isStable_iff {I : SRIInstance} {M₀ : SRIMatching}
    (hwf : I.IsWellFormed) (hM₀ : I.IsStable M₀) (M : SRIMatching) :
    (cleanUnmatched I M₀).IsStable M ↔ I.IsStable M := by
  have hsub := cleanUnmatched_isSubTable hwf M₀
  have hIc_wf := hsub.isWellFormed hwf
  have hfwd : ∀ N, I.IsStable N → (cleanUnmatched I M₀).IsStable N := by
    intro N hN
    have hsame := isSome_iff_of_isStable_mr hN hM₀
    have hN_match : (cleanUnmatched I M₀).IsMatching N := by
      refine ⟨by rw [cleanUnmatched_numAgents]; exact hN.1.1, fun a ha b hab => ?_⟩
      have ha_I : a < I.numAgents := cleanUnmatched_numAgents I M₀ ▸ ha
      have hacc := hN.1.acceptable hab
      have hb_I : b < I.numAgents := hacc.lt_right
      have ha_m : (M₀.ofPartner a).isSome := (hsame a ha_I).mp (by simp [hab])
      have hb_m : (M₀.ofPartner b).isSome := (hsame b hb_I).mp (by simp [hN.1.symm hab])
      have hmem_Ic : b ∈ (cleanUnmatched I M₀).prefList a := by
        rw [mem_cleanUnmatched_iff ha_I]
        refine ⟨ha_m, hb_m, hacc.mem_left, fun u hu hnone hu_a => ?_, fun u hu hnone hu_b => ?_⟩
        · have hu_N : N.ofPartner u = none := by
            cases h : N.ofPartner u with
            | none => rfl
            | some _ =>
              have := (hsame u hu).mp (by simp [h]); rw [hnone] at this; cases this
          have hbu_ne : b ≠ u := fun hEq => by
            have := hN.1.symm hab; rw [hEq, hu_N] at this; cases this
          rcases prefers_or_prefers_of_ne hacc.mem_left hu_a hbu_ne with hbu | hub
          · exact hbu
          · exfalso
            have hacc_au : I.Acceptable a u := (hwf.acceptable_iff ha_I).mpr hu_a
            exact hN.not_blockingPair ⟨hwf.ne_of_acceptable hacc_au, hacc_au,
              ⟨hacc_au.mem_left, by rw [hab]; exact hub⟩,
              ⟨hacc_au.mem_right, by rw [hu_N]; trivial⟩⟩
        · have hu_N : N.ofPartner u = none := by
            cases h : N.ofPartner u with
            | none => rfl
            | some _ =>
              have := (hsame u hu).mp (by simp [h]); rw [hnone] at this; cases this
          have hau_ne : a ≠ u := fun hEq => by
            rw [hEq, hu_N] at hab; cases hab
          rcases prefers_or_prefers_of_ne hacc.mem_right hu_b hau_ne with hau | hua
          · exact hau
          · exfalso
            have hacc_bu : I.Acceptable b u := (hwf.acceptable_iff hb_I).mpr hu_b
            exact hN.not_blockingPair ⟨hwf.ne_of_acceptable hacc_bu, hacc_bu,
              ⟨hacc_bu.mem_left, by rw [hN.1.symm hab]; exact hua⟩,
              ⟨hacc_bu.mem_right, by rw [hu_N]; trivial⟩⟩
      exact ⟨hN.1.ne_partner hab, (hIc_wf.acceptable_iff ha).mpr hmem_Ic, hN.1.symm hab⟩
    refine ⟨hN_match, fun a ha b hb hbp => ?_⟩
    have ha_I : a < I.numAgents := cleanUnmatched_numAgents I M₀ ▸ ha
    have hb_I : b < I.numAgents := cleanUnmatched_numAgents I M₀ ▸ hb
    have hacc_I : I.Acceptable a b :=
      (hwf.acceptable_iff ha_I).mpr ((hsub.2.1 a ha_I).subset hbp.2.1.mem_left)
    have hpo_down : ∀ {u v : ℕ}, u < I.numAgents →
        (cleanUnmatched I M₀).PrefersOpt u v (N.ofPartner u) →
        I.PrefersOpt u v (N.ofPartner u) := by
      intro u v hu hpo
      cases hNu : N.ofPartner u with
      | none => exact ⟨(hsub.2.1 u hu).subset hpo.1, trivial⟩
      | some w =>
        rw [hNu] at hpo
        exact ⟨(hsub.2.1 u hu).subset hpo.1, ((hsub.prefers_iff hwf hu).mp hpo.2).2.2⟩
    exact hN.not_blockingPair ⟨hbp.1, hacc_I, hpo_down ha_I hbp.2.2.1, hpo_down hb_I hbp.2.2.2⟩
  constructor
  · intro hM_Ic
    have hM₀_Ic : (cleanUnmatched I M₀).IsStable M₀ := hfwd M₀ hM₀
    have hsame := isSome_iff_of_isStable_mr hM_Ic hM₀_Ic
    have hM_match : I.IsMatching M := by
      refine ⟨by rw [← cleanUnmatched_numAgents I M₀]; exact hM_Ic.1.1, fun a ha b hab => ?_⟩
      have hacc_Ic := hM_Ic.1.acceptable hab
      exact ⟨hM_Ic.1.ne_partner hab,
        (hwf.acceptable_iff ha).mpr ((hsub.2.1 a ha).subset hacc_Ic.mem_left),
        hM_Ic.1.symm hab⟩
    refine ⟨hM_match, fun a ha b hb hbp => ?_⟩
    obtain ⟨hne, hacc, hpa, hpb⟩ := hbp
    have ha_Ic : a < (cleanUnmatched I M₀).numAgents := cleanUnmatched_numAgents I M₀ ▸ ha
    have hb_Ic : b < (cleanUnmatched I M₀).numAgents := cleanUnmatched_numAgents I M₀ ▸ hb
    by_cases ham : (M₀.ofPartner a).isSome = true <;> by_cases hbm : (M₀.ofPartner b).isSome = true
    · by_cases hab_Ic : b ∈ (cleanUnmatched I M₀).prefList a
      · have hacc_Ic : (cleanUnmatched I M₀).Acceptable a b :=
          (hIc_wf.acceptable_iff ha_Ic).mpr hab_Ic
        have hpo_lift : ∀ {u v : ℕ}, u < I.numAgents →
            v ∈ (cleanUnmatched I M₀).prefList u →
            I.PrefersOpt u v (M.ofPartner u) →
            (cleanUnmatched I M₀).PrefersOpt u v (M.ofPartner u) := by
          intro u v hu hv_Ic hpo
          cases hMu : M.ofPartner u with
          | none => exact ⟨hv_Ic, trivial⟩
          | some w =>
            rw [hMu] at hpo
            have hw_Ic := (hM_Ic.1.acceptable hMu).mem_left
            exact ⟨hv_Ic, (hsub.prefers_iff hwf hu).mpr ⟨hv_Ic, hw_Ic, hpo.2⟩⟩
        exact hM_Ic.not_blockingPair ⟨hne, hacc_Ic,
          hpo_lift ha hab_Ic hpa, hpo_lift hb hacc_Ic.mem_right hpb⟩
      · rw [mem_cleanUnmatched_iff ha] at hab_Ic
        have hex : (∃ u < I.numAgents, M₀.ofPartner u = none ∧ u ∈ I.prefList a ∧
              ¬ I.Prefers a b u) ∨
            (∃ u < I.numAgents, M₀.ofPartner u = none ∧ u ∈ I.prefList b ∧
              ¬ I.Prefers b a u) := by
          by_contra hno
          push Not at hno
          exact hab_Ic ⟨ham, hbm, hacc.mem_left,
            fun u hu hn hua => hno.1 u hu hn hua,
            fun u hu hn hub => hno.2 u hu hn hub⟩
        rcases hex with ⟨u, hu, hnone, hua, hnot⟩ | ⟨u, hu, hnone, hub, hnot⟩
        · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hsame a ha_Ic).mpr ham)
          have hz_Ic := (mem_cleanUnmatched_iff ha).mp (hM_Ic.1.acceptable hz).mem_left
          have hzu : I.Prefers a z u := hz_Ic.2.2.2.1 u hu hnone hua
          have hbu_ne : b ≠ u := fun hEq => by rw [hEq, hnone] at hbm; cases hbm
          have hub : I.Prefers a u b :=
            (prefers_or_prefers_of_ne hacc.mem_left hua hbu_ne).resolve_left hnot
          rw [hz] at hpa
          exact (hzu.trans hub).asymm hpa.2
        · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hsame b hb_Ic).mpr hbm)
          have hz_Ic := (mem_cleanUnmatched_iff hb).mp (hM_Ic.1.acceptable hz).mem_left
          have hzu : I.Prefers b z u := hz_Ic.2.2.2.1 u hu hnone hub
          have hau_ne : a ≠ u := fun hEq => by rw [hEq, hnone] at ham; cases ham
          have hua : I.Prefers b u a :=
            (prefers_or_prefers_of_ne hacc.mem_right hub hau_ne).resolve_left hnot
          rw [hz] at hpb
          exact (hzu.trans hua).asymm hpb.2
    · have hb_none : M₀.ofPartner b = none := by
        cases h : M₀.ofPartner b with
        | none => rfl
        | some _ => simp [h] at hbm
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hsame a ha_Ic).mpr ham)
      have hz_Ic := (mem_cleanUnmatched_iff ha).mp (hM_Ic.1.acceptable hz).mem_left
      have hzb : I.Prefers a z b := hz_Ic.2.2.2.1 b hb hb_none hacc.mem_left
      rw [hz] at hpa
      exact hzb.asymm hpa.2
    · have ha_none : M₀.ofPartner a = none := by
        cases h : M₀.ofPartner a with
        | none => rfl
        | some _ => simp [h] at ham
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hsame b hb_Ic).mpr hbm)
      have hz_Ic := (mem_cleanUnmatched_iff hb).mp (hM_Ic.1.acceptable hz).mem_left
      have hza : I.Prefers b z a := hz_Ic.2.2.2.1 a ha ha_none hacc.mem_right
      rw [hz] at hpb
      exact hza.asymm hpb.2
    · have ha_none : M₀.ofPartner a = none := by
        cases h : M₀.ofPartner a with
        | none => rfl
        | some _ => simp [h] at ham
      have hb_none : M₀.ofPartner b = none := by
        cases h : M₀.ofPartner b with
        | none => rfl
        | some _ => simp [h] at hbm
      exact hM₀.not_blockingPair ⟨hne, hacc,
        ⟨hacc.mem_left, by rw [ha_none]; trivial⟩,
        ⟨hacc.mem_right, by rw [hb_none]; trivial⟩⟩
  · exact hfwd M

theorem truncateAtRegret_numAgents (I J : SRIInstance) (r : ℕ) :
    (truncateAtRegret I J r).numAgents = J.numAgents := by
  simp [truncateAtRegret, numAgents]

theorem truncateAtRegret_prefList {I J : SRIInstance} {r a : ℕ} (ha : a < J.numAgents) :
    (truncateAtRegret I J r).prefList a =
      (J.prefList a).filter fun b => decide (I.rank a b ≤ r) && decide (I.rank b a ≤ r) := by
  rw [prefList_eq_getElem (by rw [truncateAtRegret_numAgents]; exact ha)]
  simp [truncateAtRegret]

theorem mem_truncateAtRegret_iff {I J : SRIInstance} {r a b : ℕ} (ha : a < J.numAgents) :
    b ∈ (truncateAtRegret I J r).prefList a ↔
      b ∈ J.prefList a ∧ I.rank a b ≤ r ∧ I.rank b a ≤ r := by
  rw [truncateAtRegret_prefList ha, List.mem_filter]
  simp

theorem truncateAtRegret_isSubTable {I J : SRIInstance} (hJwf : J.IsWellFormed) (r : ℕ) :
    IsSubTable J (truncateAtRegret I J r) := by
  refine ⟨truncateAtRegret_numAgents I J r, fun a ha => ?_, fun a ha b hb => ?_⟩
  · rw [truncateAtRegret_prefList ha]; exact List.filter_sublist
  · rw [mem_truncateAtRegret_iff ha, mem_truncateAtRegret_iff hb, hJwf.2.2 a ha b hb]
    tauto

/-- **Exact characterization of bounded-regret stable matchings via cleaned truncation**:
for any stable matching `M₀` of `I` and threshold `r`, a matching `M` is stable in `I` with
`I.regret M ≤ r` if and only if `M` is stable in `truncateAtRegret I (cleanUnmatched I M₀) r` and
matches every agent matched by `M₀`. -/
theorem truncateAtRegret_isStable_iff {I : SRIInstance} {M₀ : SRIMatching}
    (hwf : I.IsWellFormed) (hM₀ : I.IsStable M₀) (r : ℕ) (M : SRIMatching) :
    (I.IsStable M ∧ I.regret M ≤ r) ↔
      ((truncateAtRegret I (cleanUnmatched I M₀) r).IsStable M ∧
        ∀ a < I.numAgents, (M₀.ofPartner a).isSome → (M.ofPartner a).isSome) := by
  set Ic := cleanUnmatched I M₀
  set J := truncateAtRegret I Ic r
  have hsub_Ic := cleanUnmatched_isSubTable hwf M₀
  have hIc_wf := hsub_Ic.isWellFormed hwf
  have hsub_J := truncateAtRegret_isSubTable (I := I) hIc_wf r
  have hJ_wf := hsub_J.isWellFormed hIc_wf
  have hJ_n : J.numAgents = I.numAgents := by
    rw [truncateAtRegret_numAgents, cleanUnmatched_numAgents]
  have hrank_le : ∀ {a b : ℕ}, b ∈ I.prefList a → I.rank a b = (I.prefList a).idxOf b + 1 := by
    intro a b hb; simp [rank, hb]
  constructor
  · rintro ⟨hM, hreg⟩
    have hM_Ic : Ic.IsStable M := (cleanUnmatched_isStable_iff hwf hM₀ M).mpr hM
    have hsame := isSome_iff_of_isStable_mr hM hM₀
    have hM_match : J.IsMatching M := by
      refine ⟨by rw [hJ_n]; exact hM.1.1, fun a ha b hab => ?_⟩
      have ha_I : a < I.numAgents := hJ_n ▸ ha
      have ha_Ic : a < Ic.numAgents := cleanUnmatched_numAgents I M₀ ▸ ha_I
      have hacc_Ic := hM_Ic.1.acceptable hab
      have hba := hM.1.symm hab
      have hrb : I.rank a b ≤ r := le_trans (rank_le_regret ha_I hab) hreg
      have hra : I.rank b a ≤ r := le_trans (rank_le_regret (hM.1.partner_lt hab) hba) hreg
      have hmem_J : b ∈ J.prefList a :=
        (mem_truncateAtRegret_iff ha_Ic).mpr ⟨hacc_Ic.mem_left, hrb, hra⟩
      exact ⟨hM.1.ne_partner hab, (hJ_wf.acceptable_iff ha).mpr hmem_J, hba⟩
    have hM_J : J.IsStable M := by
      refine ⟨hM_match, fun a ha b hb hbp => ?_⟩
      have ha_Ic : a < Ic.numAgents := truncateAtRegret_numAgents I Ic r ▸ ha
      have hb_Ic : b < Ic.numAgents := truncateAtRegret_numAgents I Ic r ▸ hb
      have hacc_Ic : Ic.Acceptable a b :=
        (hIc_wf.acceptable_iff ha_Ic).mpr ((hsub_J.2.1 a ha_Ic).subset hbp.2.1.mem_left)
      have hpo_down : ∀ {u v : ℕ}, u < Ic.numAgents →
          J.PrefersOpt u v (M.ofPartner u) → Ic.PrefersOpt u v (M.ofPartner u) := by
        intro u v hu hpo
        cases hMu : M.ofPartner u with
        | none => exact ⟨(hsub_J.2.1 u hu).subset hpo.1, trivial⟩
        | some w =>
          rw [hMu] at hpo
          exact ⟨(hsub_J.2.1 u hu).subset hpo.1, ((hsub_J.prefers_iff hIc_wf hu).mp hpo.2).2.2⟩
      exact hM_Ic.not_blockingPair
        ⟨hbp.1, hacc_Ic, hpo_down ha_Ic hbp.2.2.1, hpo_down hb_Ic hbp.2.2.2⟩
    exact ⟨hM_J, fun a ha hm => (hsame a ha).mpr hm⟩
  · rintro ⟨hM_J, hall_m⟩
    have hM_Ic_match : Ic.IsMatching M := by
      refine ⟨by rw [← truncateAtRegret_numAgents I Ic r]; exact hM_J.1.1, fun a ha b hab => ?_⟩
      have hacc_J := hM_J.1.acceptable hab
      exact ⟨hM_J.1.ne_partner hab,
        (hIc_wf.acceptable_iff ha).mpr ((hsub_J.2.1 a ha).subset hacc_J.mem_left),
        hM_J.1.symm hab⟩
    have hM_Ic : Ic.IsStable M := by
      refine ⟨hM_Ic_match, fun a ha b hb hbp => ?_⟩
      have ha_I : a < I.numAgents := cleanUnmatched_numAgents I M₀ ▸ ha
      have hb_I : b < I.numAgents := cleanUnmatched_numAgents I M₀ ▸ hb
      have ha_J : a < J.numAgents := truncateAtRegret_numAgents I Ic r ▸ ha
      by_cases hab_J : b ∈ J.prefList a
      · have hacc_J : J.Acceptable a b := (hJ_wf.acceptable_iff ha_J).mpr hab_J
        have hpo_lift : ∀ {u v : ℕ}, u < Ic.numAgents → v ∈ J.prefList u →
            Ic.PrefersOpt u v (M.ofPartner u) → J.PrefersOpt u v (M.ofPartner u) := by
          intro u v hu hv_J hpo
          cases hMu : M.ofPartner u with
          | none => exact ⟨hv_J, trivial⟩
          | some w =>
            rw [hMu] at hpo
            have hw_J := (hM_J.1.acceptable hMu).mem_left
            exact ⟨hv_J, (hsub_J.prefers_iff hIc_wf hu).mpr ⟨hv_J, hw_J, hpo.2⟩⟩
        exact hM_J.not_blockingPair ⟨hbp.1, hacc_J,
          hpo_lift ha hab_J hbp.2.2.1, hpo_lift hb hacc_J.mem_right hbp.2.2.2⟩
      · rw [mem_truncateAtRegret_iff ha] at hab_J
        have hgt : r < I.rank a b ∨ r < I.rank b a := by
          by_contra hnot
          push Not at hnot
          exact hab_J ⟨hbp.2.1.mem_left, hnot.1, hnot.2⟩
        rcases hgt with hgt_a | hgt_b
        · have ham := ((mem_cleanUnmatched_iff ha_I).mp hbp.2.1.mem_left).1
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hall_m a ha_I ham)
          have hz_J := (mem_truncateAtRegret_iff ha).mp (hM_J.1.acceptable hz).mem_left
          have hza_I : z ∈ I.prefList a := (hsub_Ic.2.1 a ha_I).subset hz_J.1
          have hba_I : b ∈ I.prefList a := (hsub_Ic.2.1 a ha_I).subset hbp.2.1.mem_left
          have hIpref : I.Prefers a z b := by
            refine ⟨hza_I, hba_I, ?_⟩
            have h1 := hrank_le hza_I
            have h2 := hrank_le hba_I
            omega
          have hIc_pref : Ic.Prefers a z b :=
            (hsub_Ic.prefers_iff hwf ha_I).mpr ⟨hz_J.1, hbp.2.1.mem_left, hIpref⟩
          have hpa := hbp.2.2.1
          rw [hz] at hpa
          exact hIc_pref.asymm hpa.2
        · have hbm := ((mem_cleanUnmatched_iff hb_I).mp hbp.2.1.mem_right).1
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hall_m b hb_I hbm)
          have hz_J := (mem_truncateAtRegret_iff hb).mp (hM_J.1.acceptable hz).mem_left
          have hzb_I : z ∈ I.prefList b := (hsub_Ic.2.1 b hb_I).subset hz_J.1
          have hab_I : a ∈ I.prefList b := (hsub_Ic.2.1 b hb_I).subset hbp.2.1.mem_right
          have hIpref : I.Prefers b z a := by
            refine ⟨hzb_I, hab_I, ?_⟩
            have h1 := hrank_le hzb_I
            have h2 := hrank_le hab_I
            omega
          have hIc_pref : Ic.Prefers b z a :=
            (hsub_Ic.prefers_iff hwf hb_I).mpr ⟨hz_J.1, hbp.2.1.mem_right, hIpref⟩
          have hpb := hbp.2.2.2
          rw [hz] at hpb
          exact hIc_pref.asymm hpb.2
    have hM_I : I.IsStable M := (cleanUnmatched_isStable_iff hwf hM₀ M).mp hM_Ic
    have hreg : I.regret M ≤ r := by
      refine regret_le_of_forall fun a ha b hab => ?_
      have ha_Ic : a < Ic.numAgents := cleanUnmatched_numAgents I M₀ ▸ ha
      exact ((mem_truncateAtRegret_iff ha_Ic).mp (hM_J.1.acceptable hab).mem_left).2.1
    exact ⟨hM_I, hreg⟩

private theorem regret_le_maxPrefLen {I : SRIInstance} {M : SRIMatching} (hM : I.IsMatching M) :
    I.regret M ≤ I.maxPrefLen := by
  refine regret_le_of_forall fun a ha b hab => ?_
  have hb_in : b ∈ I.prefList a := (hM.acceptable hab).mem_left
  have h1 : I.rank a b ≤ (I.prefList a).length := by
    simp only [rank, hb_in, ↓reduceIte]
    exact List.idxOf_lt_length_of_mem hb_in
  have h2 : (I.prefList a).length ≤ I.maxPrefLen := by
    unfold maxPrefLen
    have hmem : I.prefList a ∈ I.prefs := by
      rw [prefList_eq_getElem ha]
      exact List.getElem_mem ha
    have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), ∀ l ∈ ls,
        l.length ≤ ls.foldl (fun a x => max a x.length) acc := by
      intro ls
      induction ls with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
        intro acc l hl
        rcases List.mem_cons.mp hl with rfl | hys
        · have hge : ∀ (zs : List (List ℕ)) (m : ℕ),
              m ≤ zs.foldl (fun a x => max a x.length) m := by
            intro zs; induction zs with
            | nil => intro _; exact le_rfl
            | cons z zs ihz =>
              intro m
              exact le_trans (le_max_left m z.length) (ihz (max m z.length))
          exact le_trans (le_max_right acc l.length) (hge ys (max acc l.length))
        · exact ih (max acc y.length) l hys
    exact hfold I.prefs 0 _ hmem
  omega

/-- **Soundness of `minRegretMatching`**: whenever `I` is well-formed and
`minRegretMatching I = some M`, `M` is a minimum-regret stable matching of `I`. -/
theorem minRegretMatching_sound {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (h : minRegretMatching I = some M) : I.IsMinRegret M := by
  unfold minRegretMatching at h
  rw [(isWellFormedBool_eq_true_iff I).mpr hwf] at h
  simp only [↓reduceIte] at h
  cases hirv0 : irving I with
  | none => rw [hirv0] at h; cases h
  | some M₀ =>
    rw [hirv0] at h
    have hM₀ := irving_sound hwf hirv0
    set Ic := cleanUnmatched I M₀
    have hIc_wf := (cleanUnmatched_isSubTable hwf M₀).isWellFormed hwf
    let P : ℕ → Bool := fun r =>
      match irving (truncateAtRegret I Ic r) with
      | none => false
      | some M' =>
        (List.range I.numAgents).all fun a =>
          !(M₀.ofPartner a).isSome || (M'.ofPartner a).isSome
    have hP_iff : ∀ r, P r = true ↔ ∃ M', I.IsStable M' ∧ I.regret M' ≤ r := by
      intro r
      have hJ_wf := (truncateAtRegret_isSubTable (I := I) hIc_wf r).isWellFormed hIc_wf
      constructor
      · intro hPr
        dsimp only [P] at hPr
        cases hJ : irving (truncateAtRegret I Ic r) with
        | none => rw [hJ] at hPr; cases hPr
        | some M' =>
          rw [hJ] at hPr
          have hM'_J := irving_sound hJ_wf hJ
          have hall : ∀ a < I.numAgents, (M₀.ofPartner a).isSome → (M'.ofPartner a).isSome := by
            intro a ha hm
            rw [List.all_eq_true] at hPr
            have := hPr a (List.mem_range.mpr ha)
            simp only [hm, Bool.not_true, Bool.false_or] at this
            exact this
          exact ⟨M', (truncateAtRegret_isStable_iff hwf hM₀ r M').mpr ⟨hM'_J, hall⟩⟩
      · rintro ⟨M', hM', hreg⟩
        obtain ⟨hM'_J, hall'⟩ := (truncateAtRegret_isStable_iff hwf hM₀ r M').mp ⟨hM', hreg⟩
        obtain ⟨M'', hM''_eq, hM''_J⟩ := irving_complete hJ_wf ⟨M', hM'_J⟩
        have hsame := isSome_iff_of_isStable_mr hM''_J hM'_J
        dsimp only [P]
        rw [hM''_eq, List.all_eq_true]
        intro a ha
        have ha_I : a < I.numAgents := List.mem_range.mp ha
        have ha_J : a < (truncateAtRegret I Ic r).numAgents := by
          rw [truncateAtRegret_numAgents, cleanUnmatched_numAgents]; exact ha_I
        by_cases hm : (M₀.ofPartner a).isSome = true
        · have := (hsame a ha_J).mpr (hall' a ha_I hm)
          simp [this]
        · simp [hm]
    have hex_P : ∃ r ∈ List.range (I.maxPrefLen + 1), P r = true := by
      refine ⟨I.regret M₀, List.mem_range.mpr (Nat.lt_succ_of_le (regret_le_maxPrefLen hM₀.1)), ?_⟩
      exact (hP_iff _).mpr ⟨M₀, hM₀, le_rfl⟩
    have hsome : ((List.range (I.maxPrefLen + 1)).find? P).isSome :=
      List.find?_isSome.mpr hex_P
    obtain ⟨r, hr_find⟩ := Option.isSome_iff_exists.mp hsome
    dsimp only at h
    change (match (List.range (I.maxPrefLen + 1)).find? P with
        | none => some M₀
        | some r => irving (truncateAtRegret I Ic r)) = some M at h
    rw [hr_find] at h
    dsimp only at h
    have hr_P : P r = true := List.find?_some hr_find
    have hr_lt : r < I.maxPrefLen + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hr_find)
    have hJ_wf := (truncateAtRegret_isSubTable (I := I) hIc_wf r).isWellFormed hIc_wf
    have hM_J : (truncateAtRegret I Ic r).IsStable M := irving_sound hJ_wf h
    have hall : ∀ a < I.numAgents, (M₀.ofPartner a).isSome → (M.ofPartner a).isSome := by
      dsimp only [P] at hr_P
      rw [h, List.all_eq_true] at hr_P
      intro a ha hm
      have := hr_P a (List.mem_range.mpr ha)
      simp only [hm, Bool.not_true, Bool.false_or] at this
      exact this
    obtain ⟨hM_I, hM_reg⟩ := (truncateAtRegret_isStable_iff hwf hM₀ r M).mpr ⟨hM_J, hall⟩
    refine ⟨hM_I, fun M' hM' => ?_⟩
    by_contra hlt
    have hr'_lt : I.regret M' < r := by omega
    have hr'_mem : I.regret M' < I.maxPrefLen + 1 := by omega
    obtain ⟨_, xs, ys, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hr_find
    have hlen_xs : xs.length = r := by
      have := congrArg (fun l => l[xs.length]?) hsplit
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
      have hxs_lt : xs.length < I.maxPrefLen + 1 := by
        have hl := congrArg List.length hsplit
        simp only [List.length_range, List.length_append, List.length_cons] at hl
        omega
      rw [List.getElem?_eq_getElem (by simp [hxs_lt]), List.getElem_range] at this
      exact Option.some.inj this
    have hget := congrArg (fun l => l[I.regret M']?) hsplit
    rw [List.getElem?_eq_getElem (by simp [hr'_mem]), List.getElem_range,
      List.getElem?_append_left (hlen_xs ▸ hr'_lt)] at hget
    have hmem_xs : I.regret M' ∈ xs := List.mem_of_getElem? hget.symm
    have hfalse := hpre (I.regret M') hmem_xs
    have htrue := (hP_iff (I.regret M')).mpr ⟨M', hM', le_rfl⟩
    rw [htrue] at hfalse
    simp at hfalse

/-- **Completeness of `minRegretMatching`**: whenever `I` is well-formed and admits a stable
matching, `minRegretMatching I` returns `some M` with `I.IsMinRegret M`. -/
theorem minRegretMatching_complete {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) :
    ∃ M, minRegretMatching I = some M ∧ I.IsMinRegret M := by
  obtain ⟨M₀, hirv0, hM₀⟩ := irving_complete hwf hadm
  have hIc_wf := (cleanUnmatched_isSubTable hwf M₀).isWellFormed hwf
  set Ic := cleanUnmatched I M₀
  let P : ℕ → Bool := fun r =>
    match irving (truncateAtRegret I Ic r) with
    | none => false
    | some M' =>
      (List.range I.numAgents).all fun a =>
        !(M₀.ofPartner a).isSome || (M'.ofPartner a).isSome
  have hex : (minRegretMatching I).isSome := by
    unfold minRegretMatching
    rw [(isWellFormedBool_eq_true_iff I).mpr hwf]
    simp only [↓reduceIte, hirv0]
    cases hfind : (List.range (I.maxPrefLen + 1)).find? P with
    | none => simp
    | some r =>
      have hr_P : P r = true := List.find?_some hfind
      dsimp only [P] at hr_P
      cases hJ : irving (truncateAtRegret I Ic r) with
      | none => rw [hJ] at hr_P; cases hr_P
      | some _ => simp [Ic, hJ]
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hex
  exact ⟨M, hM, minRegretMatching_sound hwf hM⟩

/-- `computeMinRegret I` equals `I.minRegret` whenever `I` is well-formed and solvable. -/
theorem computeMinRegret_eq {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) :
    computeMinRegret I = I.minRegret := by
  obtain ⟨M, hM, hmin⟩ := minRegretMatching_complete hwf hadm
  unfold computeMinRegret
  rw [hM]
  exact hmin.regret_eq_minRegret

/-- **Exact bijection for `minRegretInstance`**: whenever `I` is well-formed and admits a stable
matching, a matching `M` is stable in `minRegretInstance I` if and only if `M` is a minimum-regret
stable matching of `I`. -/
theorem minRegretInstance_isStable_iff {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) (M : SRIMatching) :
    (minRegretInstance I).IsStable M ↔ I.IsMinRegret M := by
  obtain ⟨M₀, hirv0, hM₀⟩ := irving_complete hwf hadm
  obtain ⟨M_opt, _, hopt⟩ := minRegretMatching_complete hwf hadm
  have hR_eq : computeMinRegret I = I.minRegret := computeMinRegret_eq hwf hadm
  have hopt_reg : I.regret M_opt = I.minRegret := hopt.regret_eq_minRegret
  unfold minRegretInstance
  rw [hirv0, hR_eq]
  set Ic := cleanUnmatched I M₀
  set J := truncateAtRegret I Ic I.minRegret
  have hIc_wf := (cleanUnmatched_isSubTable hwf M₀).isWellFormed hwf
  have hJ_wf := (truncateAtRegret_isSubTable (I := I) hIc_wf I.minRegret).isWellFormed hIc_wf
  obtain ⟨hopt_J, hopt_m⟩ :=
    (truncateAtRegret_isStable_iff hwf hM₀ I.minRegret M_opt).mp ⟨hopt.1, le_of_eq hopt_reg⟩
  constructor
  · intro hM_J
    dsimp only at hM_J
    have hsame := isSome_iff_of_isStable_mr hM_J hopt_J
    have hall : ∀ a < I.numAgents, (M₀.ofPartner a).isSome → (M.ofPartner a).isSome := by
      intro a ha hm
      have ha_J : a < J.numAgents := by
        rw [truncateAtRegret_numAgents, cleanUnmatched_numAgents]; exact ha
      exact (hsame a ha_J).mpr (hopt_m a ha hm)
    obtain ⟨hM_I, hreg_le⟩ := (truncateAtRegret_isStable_iff hwf hM₀ I.minRegret M).mpr ⟨hM_J, hall⟩
    refine ⟨hM_I, fun M' hM' => le_trans hreg_le ?_⟩
    rw [← hopt_reg]
    exact hopt.2 M' hM'
  · intro hmin
    have hreg_le : I.regret M ≤ I.minRegret := le_of_eq hmin.regret_eq_minRegret
    exact ((truncateAtRegret_isStable_iff hwf hM₀ I.minRegret M).mp ⟨hmin.1, hreg_le⟩).1


private theorem computableInPolyTime_optionIsSome_nat :
    ComputableInPolyTime (fun o : Option ℕ => o.isSome) (encOption encNat) encBool :=
  poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option ℕ) (_ : ℕ) => true)
      ComputableInPolyTime.id' (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)) fun o => by
    cases o <;> rfl

/-- Polynomial-time certificate for `cleanUnmatched`. -/
@[fun_prop]
theorem computableInPolyTime_cleanUnmatched :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => cleanUnmatched p.1 p.2)
      (encPair encSRIInstance encSRIMatching) encSRIInstance := by
  unfold cleanUnmatched
  let E := encPair encSRIInstance encSRIMatching
  have hI : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hM : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.2) E encSRIMatching :=
    ComputableInPolyTime.snd _ _
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.numAgents)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hI)
  have hrow : ComputableInPolyTime
      (fun q : (SRIInstance × SRIMatching) × ℕ =>
        if (q.1.2.ofPartner q.2).isSome then
          (q.1.1.prefList q.2).filter fun b =>
            (q.1.2.ofPartner b).isSome &&
            (List.range q.1.1.numAgents).all (fun u =>
              (q.1.2.ofPartner u).isSome || !decide (u ∈ q.1.1.prefList q.2) ||
              q.1.1.prefersBool q.2 b u) &&
            (List.range q.1.1.numAgents).all (fun u =>
              (q.1.2.ofPartner u).isSome || !decide (u ∈ q.1.1.prefList b) ||
              q.1.1.prefersBool b q.2 u)
        else [])
      (encPair E encUnary) (encList encNat) := by
    let E2 := encPair E encUnary
    have hI2 : ComputableInPolyTime (fun q : (SRIInstance × SRIMatching) × ℕ => q.1.1)
        E2 encSRIInstance := hI.comp (ComputableInPolyTime.fst E encUnary)
    have hM2 : ComputableInPolyTime (fun q : (SRIInstance × SRIMatching) × ℕ => q.1.2)
        E2 encSRIMatching := hM.comp (ComputableInPolyTime.fst E encUnary)
    have ha_u : ComputableInPolyTime (fun q : (SRIInstance × SRIMatching) × ℕ => q.2) E2 encUnary :=
      ComputableInPolyTime.snd E encUnary
    have ha_is := computableInPolyTime_optionIsSome_nat.comp
      (computableInPolyTime_ofPartner_unary.comp (hM2.prod ha_u))
    have hlist := computableInPolyTime_prefList_unary.comp (hI2.prod ha_u)
    have hfilt : ComputableInPolyTime
        (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
          (r.1.1.2.ofPartner r.2).isSome &&
          (List.range r.1.1.1.numAgents).all (fun u =>
            (r.1.1.2.ofPartner u).isSome || !decide (u ∈ r.1.1.1.prefList r.1.2) ||
            r.1.1.1.prefersBool r.1.2 r.2 u) &&
          (List.range r.1.1.1.numAgents).all (fun u =>
            (r.1.1.2.ofPartner u).isSome || !decide (u ∈ r.1.1.1.prefList r.2) ||
            r.1.1.1.prefersBool r.2 r.1.2 u))
        (encPair E2 encNat) encBool := by
      let E3 := encPair E2 encNat
      have hI3 := hI2.comp (ComputableInPolyTime.fst E2 encNat)
      have hM3 := hM2.comp (ComputableInPolyTime.fst E2 encNat)
      have ha3_u := ha_u.comp (ComputableInPolyTime.fst E2 encNat)
      have hb3 : ComputableInPolyTime
          (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.2) E3 encNat :=
        ComputableInPolyTime.snd E2 encNat
      have hr3 := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hI3)
      have hb_is := computableInPolyTime_optionIsSome_nat.comp
        (computableInPolyTime_ofPartner_binary.comp (hM3.prod hb3))
      have hall1 : ComputableInPolyTime
          (fun w : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ =>
            (w.1.1.1.2.ofPartner w.2).isSome || !decide (w.2 ∈ w.1.1.1.1.prefList w.1.1.2) ||
            w.1.1.1.1.prefersBool w.1.1.2 w.1.2 w.2)
          (encPair E3 encUnary) encBool := by
        let E4 := encPair E3 encUnary
        have hI4 := hI3.comp (ComputableInPolyTime.fst E3 encUnary)
        have hM4 := hM3.comp (ComputableInPolyTime.fst E3 encUnary)
        have ha4_b := ComputableInPolyTime.unary_to_binary.comp
          (ha3_u.comp (ComputableInPolyTime.fst E3 encUnary))
        have hb4 := hb3.comp (ComputableInPolyTime.fst E3 encUnary)
        have hu4_u : ComputableInPolyTime
            (fun w : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => w.2) E4 encUnary :=
          ComputableInPolyTime.snd E3 encUnary
        have hu4_b := ComputableInPolyTime.unary_to_binary.comp hu4_u
        exact ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_or'
            (computableInPolyTime_optionIsSome_nat.comp
              (computableInPolyTime_ofPartner_unary.comp (hM4.prod hu4_u)))
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.decide_mem
                (computableInPolyTime_prefList_binary.comp (hI4.prod ha4_b)) hu4_b)))
          (computableInPolyTime_prefersBool.comp (((hI4.prod ha4_b).prod hb4).prod hu4_b))
      have hall2 : ComputableInPolyTime
          (fun w : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ =>
            (w.1.1.1.2.ofPartner w.2).isSome || !decide (w.2 ∈ w.1.1.1.1.prefList w.1.2) ||
            w.1.1.1.1.prefersBool w.1.2 w.1.1.2 w.2)
          (encPair E3 encUnary) encBool := by
        let E4 := encPair E3 encUnary
        have hI4 := hI3.comp (ComputableInPolyTime.fst E3 encUnary)
        have hM4 := hM3.comp (ComputableInPolyTime.fst E3 encUnary)
        have ha4_b := ComputableInPolyTime.unary_to_binary.comp
          (ha3_u.comp (ComputableInPolyTime.fst E3 encUnary))
        have hb4 := hb3.comp (ComputableInPolyTime.fst E3 encUnary)
        have hu4_u : ComputableInPolyTime
            (fun w : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => w.2) E4 encUnary :=
          ComputableInPolyTime.snd E3 encUnary
        have hu4_b := ComputableInPolyTime.unary_to_binary.comp hu4_u
        exact ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_or'
            (computableInPolyTime_optionIsSome_nat.comp
              (computableInPolyTime_ofPartner_unary.comp (hM4.prod hu4_u)))
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.decide_mem
                (computableInPolyTime_prefList_binary.comp (hI4.prod hb4)) hu4_b)))
          (computableInPolyTime_prefersBool.comp (((hI4.prod hb4).prod ha4_b).prod hu4_b))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hb_is (ComputableInPolyTime.allWithInput hr3 hall1))
        (ComputableInPolyTime.allWithInput hr3 hall2)
    exact poly_congr'' (ComputableInPolyTime.ite' ha_is
        (ComputableInPolyTime.filterWithInput
          (test := fun (q : (SRIInstance × SRIMatching) × ℕ) (b : ℕ) =>
            (q.1.2.ofPartner b).isSome &&
            (List.range q.1.1.numAgents).all (fun u =>
              (q.1.2.ofPartner u).isSome || !decide (u ∈ q.1.1.prefList q.2) ||
              q.1.1.prefersBool q.2 b u) &&
            (List.range q.1.1.numAgents).all (fun u =>
              (q.1.2.ofPartner u).isSome || !decide (u ∈ q.1.1.prefList b) ||
              q.1.1.prefersBool b q.2 u))
          hlist hfilt)
        (ComputableInPolyTime.const []))
      fun q => by
        dsimp only [Function.comp_def]
  exact computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hr)

/-- Polynomial-time certificate for `truncateAtRegret` (with unary threshold `r`). -/
@[fun_prop]
theorem computableInPolyTime_truncateAtRegret_unary :
    ComputableInPolyTime
      (fun p : (SRIInstance × SRIInstance) × ℕ => truncateAtRegret p.1.1 p.1.2 p.2)
      (encPair (encPair encSRIInstance encSRIInstance) encUnary) encSRIInstance := by
  unfold truncateAtRegret
  let E0 := encPair encSRIInstance encSRIInstance
  let E := encPair E0 encUnary
  have hI : ComputableInPolyTime
      (fun p : (SRIInstance × SRIInstance) × ℕ => p.1.1) E encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encSRIInstance).comp
      (ComputableInPolyTime.fst E0 encUnary)
  have hJ : ComputableInPolyTime
      (fun p : (SRIInstance × SRIInstance) × ℕ => p.1.2) E encSRIInstance :=
    (ComputableInPolyTime.snd encSRIInstance encSRIInstance).comp
      (ComputableInPolyTime.fst E0 encUnary)
  have hr_u : ComputableInPolyTime (fun p : (SRIInstance × SRIInstance) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd E0 encUnary
  have hrange := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hJ)
  have hrow : ComputableInPolyTime
      (fun q : ((SRIInstance × SRIInstance) × ℕ) × ℕ =>
        (q.1.1.2.prefList q.2).filter fun b =>
          decide (q.1.1.1.rank q.2 b ≤ q.1.2) && decide (q.1.1.1.rank b q.2 ≤ q.1.2))
      (encPair E encUnary) (encList encNat) := by
    let E2 := encPair E encUnary
    have hlist := computableInPolyTime_prefList_unary.comp
      ((hJ.comp (ComputableInPolyTime.fst E encUnary)).prod (ComputableInPolyTime.snd E encUnary))
    have hfilt : ComputableInPolyTime
        (fun w : (((SRIInstance × SRIInstance) × ℕ) × ℕ) × ℕ =>
          decide (w.1.1.1.1.rank w.1.2 w.2 ≤ w.1.1.2) &&
          decide (w.1.1.1.1.rank w.2 w.1.2 ≤ w.1.1.2))
        (encPair E2 encNat) encBool := by
      let E3 := encPair E2 encNat
      have hI3 := hI.comp ((ComputableInPolyTime.fst E encUnary).comp
        (ComputableInPolyTime.fst E2 encNat))
      have hr3 := hr_u.comp ((ComputableInPolyTime.fst E encUnary).comp
        (ComputableInPolyTime.fst E2 encNat))
      have ha3_u := (ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst E2 encNat)
      have ha3_b := ComputableInPolyTime.unary_to_binary.comp ha3_u
      have hb3 : ComputableInPolyTime
          (fun w : (((SRIInstance × SRIInstance) × ℕ) × ℕ) × ℕ => w.2) E3 encNat :=
        ComputableInPolyTime.snd E2 encNat
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le.comp
          ((computableInPolyTime_rank_unary.comp ((hI3.prod ha3_b).prod hb3)).prod hr3))
        (ComputableInPolyTime.unary_le.comp
          ((computableInPolyTime_rank_unary.comp ((hI3.prod hb3).prod ha3_b)).prod hr3))
    exact ComputableInPolyTime.filterWithInput hlist hfilt
  exact computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hrange)

/-- **Polynomial-time certificate for `minRegretMatching`**. -/
@[fun_prop]
theorem computableInPolyTime_minRegretMatching :
    ComputableInPolyTime minRegretMatching encSRIInstance (encOption encSRIMatching) := by
  unfold minRegretMatching
  have hsome_M0 : ComputableInPolyTime
      (fun q : SRIInstance × SRIMatching =>
        let Ic := cleanUnmatched q.1 q.2
        match (List.range (q.1.maxPrefLen + 1)).find? fun r =>
            match irving (truncateAtRegret q.1 Ic r) with
            | none => false
            | some M =>
              (List.range q.1.numAgents).all fun a =>
                !(q.2.ofPartner a).isSome || (M.ofPartner a).isSome with
        | none => some q.2
        | some r => irving (truncateAtRegret q.1 Ic r))
      (encPair encSRIInstance encSRIMatching) (encOption encSRIMatching) := by
    let E := encPair encSRIInstance encSRIMatching
    have hI : ComputableInPolyTime (fun q : SRIInstance × SRIMatching => q.1) E encSRIInstance :=
      ComputableInPolyTime.fst _ _
    have hM0 : ComputableInPolyTime (fun q : SRIInstance × SRIMatching => q.2) E encSRIMatching :=
      ComputableInPolyTime.snd _ _
    have hIc := computableInPolyTime_cleanUnmatched
    have hr_L : ComputableInPolyTime
        (fun q : SRIInstance × SRIMatching => List.range (q.1.maxPrefLen + 1))
        E (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_maxPrefLen.comp hI)
          (ComputableInPolyTime.const 1))
    have htrunc_r : ComputableInPolyTime
        (fun w : (SRIInstance × SRIMatching) × ℕ =>
          truncateAtRegret w.1.1 (cleanUnmatched w.1.1 w.1.2) w.2)
        (encPair E encUnary) encSRIInstance :=
      poly_congr'' (computableInPolyTime_truncateAtRegret_unary.comp
        (((hI.comp (ComputableInPolyTime.fst E encUnary)).prod
          (poly_congr'' (hIc.comp (ComputableInPolyTime.fst E encUnary))
            fun _ => by dsimp only [Function.comp_def])).prod
          (ComputableInPolyTime.snd E encUnary)))
        fun _ => by dsimp only [Function.comp_def]
    have hirv_r : ComputableInPolyTime
        (fun w : (SRIInstance × SRIMatching) × ℕ =>
          irving (truncateAtRegret w.1.1 (cleanUnmatched w.1.1 w.1.2) w.2))
        (encPair E encUnary) (encOption encSRIMatching) :=
      poly_congr'' (computableInPolyTime_irving.comp htrunc_r)
        fun _ => by dsimp only [Function.comp_def]
    have htest : ComputableInPolyTime
        (fun w : (SRIInstance × SRIMatching) × ℕ =>
          match irving (truncateAtRegret w.1.1 (cleanUnmatched w.1.1 w.1.2) w.2) with
          | none => false
          | some M =>
            (List.range w.1.1.numAgents).all fun a =>
              !(w.1.2.ofPartner a).isSome || (M.ofPartner a).isSome)
        (encPair E encUnary) encBool := by
      let E2 := encPair E encUnary
      have hbody : ComputableInPolyTime
          (fun z : ((SRIInstance × SRIMatching) × ℕ) × SRIMatching =>
            (List.range z.1.1.1.numAgents).all fun a =>
              !(z.1.1.2.ofPartner a).isSome || (z.2.ofPartner a).isSome)
          (encPair E2 encSRIMatching) encBool := by
        let E3 := encPair E2 encSRIMatching
        have hI3 := hI.comp ((ComputableInPolyTime.fst E encUnary).comp
          (ComputableInPolyTime.fst E2 encSRIMatching))
        have hM03 := hM0.comp ((ComputableInPolyTime.fst E encUnary).comp
          (ComputableInPolyTime.fst E2 encSRIMatching))
        have hM3 : ComputableInPolyTime
            (fun z : ((SRIInstance × SRIMatching) × ℕ) × SRIMatching => z.2)
            E3 encSRIMatching := ComputableInPolyTime.snd E2 encSRIMatching
        have hr3 := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hI3)
        have hchk : ComputableInPolyTime
            (fun u : (((SRIInstance × SRIMatching) × ℕ) × SRIMatching) × ℕ =>
              !(u.1.1.1.2.ofPartner u.2).isSome || (u.1.2.ofPartner u.2).isSome)
            (encPair E3 encUnary) encBool :=
          ComputableInPolyTime.bool_or'
            (ComputableInPolyTime.bool_not.comp
              (computableInPolyTime_optionIsSome_nat.comp
                (computableInPolyTime_ofPartner_unary.comp
                  ((hM03.comp (ComputableInPolyTime.fst E3 encUnary)).prod
                    (ComputableInPolyTime.snd E3 encUnary)))))
            (computableInPolyTime_optionIsSome_nat.comp
              (computableInPolyTime_ofPartner_unary.comp
                ((hM3.comp (ComputableInPolyTime.fst E3 encUnary)).prod
                  (ComputableInPolyTime.snd E3 encUnary))))
        exact ComputableInPolyTime.allWithInput hr3 hchk
      exact poly_congr'' (ComputableInPolyTime.optionElimWithInput
          (body := fun (w : (SRIInstance × SRIMatching) × ℕ) (M : SRIMatching) =>
            (List.range w.1.1.numAgents).all fun a =>
              !(w.1.2.ofPartner a).isSome || (M.ofPartner a).isSome)
          hirv_r (ComputableInPolyTime.const false) hbody) fun w => by
        cases irving (truncateAtRegret w.1.1 (cleanUnmatched w.1.1 w.1.2) w.2) <;> rfl
    have hfind := ComputableInPolyTime.findWithInput
      (test := fun (q : SRIInstance × SRIMatching) (r : ℕ) =>
        match irving (truncateAtRegret q.1 (cleanUnmatched q.1 q.2) r) with
        | none => false
        | some M =>
          (List.range q.1.numAgents).all fun a =>
            !(q.2.ofPartner a).isSome || (M.ofPartner a).isSome)
      hr_L htest
    exact poly_congr'' (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : SRIInstance × SRIMatching) (r : ℕ) =>
          irving (truncateAtRegret q.1 (cleanUnmatched q.1 q.2) r))
        hfind ((ComputableInPolyTime.optionSome encSRIMatching).comp hM0) hirv_r) fun q => by
      dsimp only [Function.comp_def]
      cases (List.range (q.1.maxPrefLen + 1)).find? (fun r =>
        match irving (truncateAtRegret q.1 (cleanUnmatched q.1 q.2) r) with
        | none => false
        | some M =>
          (List.range q.1.numAgents).all fun a =>
            !(q.2.ofPartner a).isSome || (M.ofPartner a).isSome) <;> rfl
  have hmatch : ComputableInPolyTime
      (fun I : SRIInstance =>
        match irving I with
        | none => none
        | some M₀ =>
          let Ic := cleanUnmatched I M₀
          match (List.range (I.maxPrefLen + 1)).find? fun r =>
              match irving (truncateAtRegret I Ic r) with
              | none => false
              | some M =>
                (List.range I.numAgents).all fun a =>
                  !(M₀.ofPartner a).isSome || (M.ofPartner a).isSome with
          | none => some M₀
          | some r => irving (truncateAtRegret I Ic r))
      encSRIInstance (encOption encSRIMatching) :=
    poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (I : SRIInstance) (M₀ : SRIMatching) =>
        let Ic := cleanUnmatched I M₀
        match (List.range (I.maxPrefLen + 1)).find? fun r =>
            match irving (truncateAtRegret I Ic r) with
            | none => false
            | some M =>
              (List.range I.numAgents).all fun a =>
                !(M₀.ofPartner a).isSome || (M.ofPartner a).isSome with
        | none => some M₀
        | some r => irving (truncateAtRegret I Ic r))
      computableInPolyTime_irving (ComputableInPolyTime.const none) hsome_M0) fun I => by
      cases irving I <;> rfl
  exact poly_congr'' (ComputableInPolyTime.ite' computableInPolyTime_isWellFormedBool
      hmatch (ComputableInPolyTime.const none)) fun I => by
    by_cases h : isWellFormedBool I = true <;> simp [h]

/-- **Polynomial-time certificate for `computeMinRegret`** (unary output). -/
@[fun_prop]
theorem computableInPolyTime_computeMinRegret_unary :
    ComputableInPolyTime computeMinRegret encSRIInstance encUnary := by
  unfold computeMinRegret
  exact poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (I : SRIInstance) (M : SRIMatching) => I.regret M)
      computableInPolyTime_minRegretMatching (ComputableInPolyTime.const 0)
      computableInPolyTime_regret) fun I => by
    cases minRegretMatching I <;> rfl

/-- **Polynomial-time certificate for `computeMinRegret`** (binary output). -/
@[fun_prop]
theorem computableInPolyTime_computeMinRegret :
    ComputableInPolyTime computeMinRegret encSRIInstance encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_computeMinRegret_unary

/-- **Polynomial-time certificate for `minRegretInstance`**. -/
@[fun_prop]
theorem computableInPolyTime_minRegretInstance :
    ComputableInPolyTime minRegretInstance encSRIInstance encSRIInstance := by
  unfold minRegretInstance
  have hbody : ComputableInPolyTime
      (fun q : SRIInstance × SRIMatching =>
        truncateAtRegret q.1 (cleanUnmatched q.1 q.2) (computeMinRegret q.1))
      (encPair encSRIInstance encSRIMatching) encSRIInstance :=
    poly_congr'' (computableInPolyTime_truncateAtRegret_unary.comp
      (((ComputableInPolyTime.fst encSRIInstance encSRIMatching).prod
        computableInPolyTime_cleanUnmatched).prod
          (poly_congr'' (computableInPolyTime_computeMinRegret_unary.comp
            (ComputableInPolyTime.fst encSRIInstance encSRIMatching))
            fun _ => by dsimp only [Function.comp_def])))
      fun _ => by dsimp only [Function.comp_def]
  exact poly_congr'' (ComputableInPolyTime.optionElimWithInput
      (body := fun (I : SRIInstance) (M₀ : SRIMatching) =>
        truncateAtRegret I (cleanUnmatched I M₀) (computeMinRegret I))
      computableInPolyTime_irving ComputableInPolyTime.id' hbody) fun I => by
    cases irving I <;> rfl

end Papers.arxiv_2110_02555
