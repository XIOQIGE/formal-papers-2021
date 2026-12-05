/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04353.Elimination

import Mathlib.Tactic.FinCases

/-!
# Reachability Between Original and Reduced Reaction Networks

Lean 4 formalization under standard Lean axioms of state reachability between a reaction network
and its species-elimination reduction, closure dominance and exact reachability equivalence on
non-touching states when eliminating intermediate species, and the six-species sharpness
counterexample showing failure of converse reachability for general non-interacting species from
the second half of Section 5 (`Properties of reduced RNs`, ``, lines 832–885) of
Linard Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`).

All statements are formulated directly on the canonical carriers `Fin n → ℕ` and
`(Fin n → ℕ) × (Fin n → ℕ)`, reusing `LeadsTo`, `rcl`, `reducedRN`, `IsNonInteracting`, and
`IsIntermediate` from `Papers.arxiv_2105_04353.Algebra`,
`Papers.arxiv_2105_04353.Reachability`, and `Papers.arxiv_2105_04353.Elimination`.

## Main declarations

* **Forward reachability from reduced networks**: `ReactionNetwork.LeadsTo.of_reducedRN`,
  `ReactionNetwork.reachableStates_reducedRN_subset`.
* **Closure dominance & converse reachability for intermediate species**:
  `ReactionNetwork.IsIntermediate.exists_mem_rcl_reducedRN_le_and_equiv`,
  `ReactionNetwork.IsIntermediate.leadsTo_reducedRN`,
  `ReactionNetwork.IsIntermediate.leadsTo_reducedRN_iff`,
  `ReactionNetwork.IsIntermediate.leadsTo_reducedRN_of_eq`,
  `ReactionNetwork.IsIntermediate.leadsTo_reducedRN_iff_of_eq`,
  `ReactionNetwork.IsIntermediate.reachableStates_reducedRN_inter_eq`.
* **Six-species sharpness counterexample for non-interacting species**:
  `ReactionNetwork.nonInteractingReachRN`,
  `ReactionNetwork.isReactionNetwork_nonInteractingReachRN`,
  `ReactionNetwork.isNonInteracting_nonInteractingReachRN`,
  `ReactionNetwork.not_isIntermediate_nonInteractingReachRN`,
  `ReactionNetwork.reactantTouching_nonInteractingReachRN`,
  `ReactionNetwork.productTouching_nonInteractingReachRN`,
  `ReactionNetwork.nonTouching_nonInteractingReachRN`,
  `ReactionNetwork.isEliminable_nonInteractingReachRN`,
  `ReactionNetwork.reducedRN_nonInteractingReachRN`,
  `ReactionNetwork.nonInteractingReachRN_rsumList`,
  `ReactionNetwork.leadsTo_nonInteractingReachRN`,
  `ReactionNetwork.support_union_inter_nonInteractingReachRN`,
  `ReactionNetwork.reachableStates_reducedRN_nonInteractingReachRN`,
  `ReactionNetwork.not_leadsTo_reducedRN_nonInteractingReachRN`,
  `ReactionNetwork.exists_isNonInteracting_leadsTo_and_not_leadsTo_reducedRN`.

## Source correspondence

`sum_arxiv.tex` (`arXiv:2105.04353`), Section 5 (lines 832–885):
* ``, `` (lines 835–840 & 846; omitting unneeded
  `IsReactionNetwork R` and `IsEliminable R U F` hypotheses generalizes `` to
  arbitrary reaction sets `R`, `F` and species subsets `U`): `LeadsTo.of_reducedRN`,
  `reachableStates_reducedRN_subset`.
* ``, ``, ``, `` (lines 841–872; omitting
  unneeded `IsReactionNetwork R` and `IsEliminable R U F` hypotheses generalizes ``,
  and dropping neutral intermediate cycles `(x₁, x₁) ≈ᵣ (0, 0)` excluded from
  `contractedReactions` (``) yields `w ≤ r ∧ w ≈ᵣ r` in
  `rcl (reducedRN R U (reactantTouching R U))`):
  `IsIntermediate.exists_mem_rcl_reducedRN_le_and_equiv`, `IsIntermediate.leadsTo_reducedRN`,
  `IsIntermediate.leadsTo_reducedRN_iff`, `IsIntermediate.leadsTo_reducedRN_of_eq`,
  `IsIntermediate.leadsTo_reducedRN_iff_of_eq`,
  `IsIntermediate.reachableStates_reducedRN_inter_eq`.
* Counterexample following `` (lines 876–885): `nonInteractingReachRN`,
  `isReactionNetwork_nonInteractingReachRN`, `isNonInteracting_nonInteractingReachRN`,
  `not_isIntermediate_nonInteractingReachRN`, `reactantTouching_nonInteractingReachRN`,
  `productTouching_nonInteractingReachRN`, `nonTouching_nonInteractingReachRN`,
  `isEliminable_nonInteractingReachRN`, `reducedRN_nonInteractingReachRN`,
  `nonInteractingReachRN_rsumList`, `leadsTo_nonInteractingReachRN`,
  `support_union_inter_nonInteractingReachRN`, `reachableStates_reducedRN_nonInteractingReachRN`,
  `not_leadsTo_reducedRN_nonInteractingReachRN`,
  `exists_isNonInteracting_leadsTo_and_not_leadsTo_reducedRN`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Reachability from the reduced reaction network to the original network -/

section ForwardReachability

variable {n : ℕ}

/-- Any state transition reachable via the reduced reaction network `reducedRN R U F` is also
reachable via the original reaction set `R`. -/
theorem LeadsTo.of_reducedRN {R F : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
    {x x' : Fin n → ℕ} (h : LeadsTo (reducedRN R U F) x x') : LeadsTo R x x' := by
  obtain ⟨r, hr, hle, hgain⟩ := leadsTo_iff_exists_mem_rcl.1 h
  exact leadsTo_iff_exists_mem_rcl.2
    ⟨r, nonTouching_subset (rcl R) U (rcl_reducedRN_subset_nonTouching_rcl R U F hr), hle, hgain⟩

/-- For every initial state `x`, the set of states reachable from `x` via `reducedRN R U F` is
contained in `reachableStates R x`. -/
theorem reachableStates_reducedRN_subset (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (U : Set (Fin n)) (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    reachableStates (reducedRN R U F) x ⊆ reachableStates R x :=
  fun _ hx' ↦ LeadsTo.of_reducedRN hx'

end ForwardReachability

/-! ### Closure dominance and converse reachability for intermediate species -/

section IntermediateReachability

variable {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}

private lemma exists_split_first {α : Type*} (p : α → Prop) {l : List α}
    (hex : ∃ a ∈ l, p a) :
    ∃ mid rk rest, l = mid ++ rk :: rest ∧ (∀ a ∈ mid, ¬ p a) ∧ p rk := by
  induction l with
  | nil => simp at hex
  | cons a tail ih =>
    by_cases ha : p a
    · exact ⟨[], a, tail, rfl, by simp, ha⟩
    · rcases hex with ⟨b, hb, hpb⟩
      rcases List.mem_cons.1 hb with rfl | hbt
      · exact absurd hpb ha
      · obtain ⟨mid, rk, rest, hsplit, hmid, hrk⟩ := ih ⟨b, hbt, hpb⟩
        refine ⟨a :: mid, rk, rest, by simp [hsplit], fun x hx ↦ ?_, hrk⟩
        rcases List.mem_cons.1 hx with rfl | hxm
        · exact ha
        · exact hmid x hxm

private lemma rsumList_fst_apply_eq_zero_of_forall {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    {i : Fin n} (h : ∀ s ∈ rs, s.1 i = 0) : (rsumList rs).1 i = 0 := by
  induction rs with
  | nil => rfl
  | cons s tail ih =>
    rw [rsumList_cons, rsum_fst_apply, h s List.mem_cons_self,
      ih fun t ht ↦ h t (List.mem_cons_of_mem s ht)]
    omega

private lemma speciesVec_inf_eq_zero_of_apply_eq_zero {u : Fin n} {y : Fin n → ℕ}
    (hu : y u = 0) : speciesVec u ⊓ y = 0 := by
  ext i
  change min (speciesVec u i) (y i) = 0
  by_cases hiu : i = u
  · subst hiu; simp [hu]
  · simp [speciesVec_apply, hiu]

private lemma right_mem_nonTouching_of_rsum_mem_nonTouching
    {p q : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ nonTouching (rcl R) U)
    (hq : q ∈ rcl R) (hpq : p ⊕ᵣ q ∈ nonTouching (rcl R) U) :
    q ∈ nonTouching (rcl R) U := by
  obtain ⟨_, hp₁, hp₂⟩ := mem_nonTouching_iff.1 hp
  obtain ⟨_, hpq₁, hpq₂⟩ := mem_nonTouching_iff.1 hpq
  refine mem_nonTouching_iff.2 ⟨hq, inter_support_eq_empty_iff.2 fun u hu ↦ ?_,
    inter_support_eq_empty_iff.2 fun u hu ↦ ?_⟩
  · have h1 := inter_support_eq_empty_iff.1 hp₁ u hu
    have h2 := inter_support_eq_empty_iff.1 hp₂ u hu
    have h3 := inter_support_eq_empty_iff.1 hpq₁ u hu
    rw [rsum_fst_apply] at h3; omega
  · have h2 := inter_support_eq_empty_iff.1 hp₂ u hu
    have h4 := inter_support_eq_empty_iff.1 hpq₂ u hu
    rw [rsum_snd_apply] at h4; omega

private lemma le_and_reactionEquiv_diag_rsum (x : Fin n → ℕ)
    (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    q ≤ (x, x) ⊕ᵣ q ∧ q ≈ᵣ (x, x) ⊕ᵣ q := by
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [rsum_fst_apply]; omega
  · simp only [rsum_snd_apply]; omega
  · rw [reactionEquiv_iff, netGain_rsum]
    ext i; simp

private lemma token_exit_le_of_isIntermediate (hint : IsIntermediate R U)
    {r₀ : (Fin n → ℕ) × (Fin n → ℕ)} (hr₀ : r₀ ∈ productTouching R U)
    {x₁ : Fin n → ℕ} {u₁ : Fin n} (hu₁ : u₁ ∈ U)
    {fs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hfs : ∀ s ∈ fs, s ∈ reactantTouching R U)
    (hsum : r₀ ⊕ᵣ rsumList fs = (x₁, speciesVec u₁))
    {tail : List ((Fin n → ℕ) × (Fin n → ℕ))} (htail : ∀ s ∈ tail, s ∈ R)
    (hnon : (x₁, speciesVec u₁) ⊕ᵣ rsumList tail ∈ nonTouching (rcl R) U) :
    ∃ (x_end : Fin n → ℕ) (fs' rem : List ((Fin n → ℕ) × (Fin n → ℕ))),
      U ∩ Function.support x_end = ∅ ∧
        (∀ s ∈ fs', s ∈ reactantTouching R U) ∧
        r₀ ⊕ᵣ rsumList fs' = (x₁, x_end) ∧
        (∀ s ∈ rem, s ∈ R) ∧
        rem.length < tail.length ∧
        (x₁, x_end) ⊕ᵣ rsumList rem ≤ (x₁, speciesVec u₁) ⊕ᵣ rsumList tail ∧
        ((x₁, x_end) ⊕ᵣ rsumList rem ≈ᵣ (x₁, speciesVec u₁) ⊕ᵣ rsumList tail) ∧
        (x₁, x_end) ⊕ᵣ rsumList rem ∈ nonTouching (rcl R) U := by
  induction hlen : tail.length using Nat.strong_induction_on generalizing u₁ fs tail with
  | _ m ih =>
    have hsnd0 : ((x₁, speciesVec u₁) ⊕ᵣ rsumList tail).2 u₁ = 0 :=
      inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hnon).2.2 u₁ hu₁
    simp only [rsum_snd_apply, speciesVec_self] at hsnd0
    have hfst_ne : (rsumList tail).1 u₁ ≠ 0 := by omega
    have hex : ∃ s ∈ tail, s.1 u₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hfst_ne (rsumList_fst_apply_eq_zero_of_forall hall)
    obtain ⟨mid, rk, rest, htail_eq, hmid_neg, hrk_ne⟩ :=
      exists_split_first (fun s : (Fin n → ℕ) × (Fin n → ℕ) ↦ s.1 u₁ ≠ 0) hex
    have hmid0 : ∀ s ∈ mid, s.1 u₁ = 0 := fun s hs ↦ not_not.1 (hmid_neg s hs)
    have hrk_R : rk ∈ R := htail rk (by simp [htail_eq])
    have hrem_R : ∀ s ∈ mid ++ rest, s ∈ R := fun s hs ↦ by
      rcases List.mem_append.1 hs with hm | hr
      · exact htail s (by simp [htail_eq, hm])
      · exact htail s (by simp [htail_eq, hr])
    have hrk_touch : rk ∈ reactantTouching R U := ⟨hrk_R, u₁, hu₁, hrk_ne⟩
    have hrk_le1 : rk.1 u₁ ≤ 1 := (hint.isNonInteracting rk hrk_R).1.1 u₁ hu₁
    have hrk_fst : rk.1 = speciesVec u₁ :=
      (hint.2 rk hrk_R u₁ hu₁).1 (by omega)
    let x₂ : Fin n → ℕ := rk.2
    have hrk_pair : rk = (speciesVec u₁, x₂) := Prod.ext hrk_fst rfl
    have hfs₁ : ∀ s ∈ fs ++ [rk], s ∈ reactantTouching R U := fun s hs ↦ by
      rcases List.mem_append.1 hs with hf | hr
      · exact hfs s hf
      · exact List.mem_singleton.1 hr ▸ hrk_touch
    have hchain : (x₁, speciesVec u₁) ⊕ᵣ (speciesVec u₁, x₂) = (x₁, x₂) :=
      (rsum_eq_fst_snd_iff (x₁, speciesVec u₁) (speciesVec u₁, x₂)).2 rfl
    have hsum₁ : r₀ ⊕ᵣ rsumList (fs ++ [rk]) = (x₁, x₂) := by
      rw [rsumList_concat, ← rsum_assoc, hsum, hrk_pair, hchain]
    have hinf : speciesVec u₁ ⊓ (rsumList mid).1 = 0 :=
      speciesVec_inf_eq_zero_of_apply_eq_zero (rsumList_fst_apply_eq_zero_of_forall hmid0)
    obtain ⟨hcomm_eq, hcomm_le⟩ :=
      rsum_comm_mid_le_of_inf_eq_zero x₁ (speciesVec u₁) x₂ (rsumList mid) hinf
    rw [hchain] at hcomm_eq hcomm_le
    obtain ⟨hstep_eq, hstep_le⟩ :=
      rsum_le_rsum_left_of_reactionEquiv_of_le (rsumList rest) hcomm_eq hcomm_le
    have h_lhs : ((x₁, x₂) ⊕ᵣ rsumList mid) ⊕ᵣ rsumList rest =
        (x₁, x₂) ⊕ᵣ rsumList (mid ++ rest) := by
      rw [rsum_assoc, ← rsumList_append]
    have h_rhs :
        ((x₁, speciesVec u₁) ⊕ᵣ rsumList mid ⊕ᵣ (speciesVec u₁, x₂)) ⊕ᵣ rsumList rest =
          (x₁, speciesVec u₁) ⊕ᵣ rsumList tail := by
      rw [← hrk_pair, htail_eq, rsumList_append, rsumList_cons]
      simp only [rsum_assoc]
    rw [h_lhs, h_rhs] at hstep_eq hstep_le
    have hpair_rcl : (x₁, x₂) ∈ rcl R :=
      hsum₁ ▸ rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
        (rsumList_mem_rcl_of_mem fun s hs ↦ (hfs₁ s hs).1)
    have hstep_rcl : (x₁, x₂) ⊕ᵣ rsumList (mid ++ rest) ∈ rcl R :=
      rsum_mem_rcl hpair_rcl (rsumList_mem_rcl_of_mem hrem_R)
    have hstep_non : (x₁, x₂) ⊕ᵣ rsumList (mid ++ rest) ∈ nonTouching (rcl R) U :=
      mem_nonTouching_iff.2
        ⟨hstep_rcl,
          inter_support_eq_empty_of_le hstep_le.1 (mem_nonTouching_iff.1 hnon).2.1,
          inter_support_eq_empty_of_le hstep_le.2 (mem_nonTouching_iff.1 hnon).2.2⟩
    have hlen_lt : (mid ++ rest).length < m := by
      rw [← hlen, htail_eq, List.length_append, List.length_append, List.length_cons]
      omega
    by_cases hx₂ : (U ∩ Function.support x₂).Nonempty
    · obtain ⟨u₂, hu₂, hx₂_eq⟩ := hint.exists_snd_eq_speciesVec ⟨hrk_R, hx₂⟩
      change x₂ = speciesVec u₂ at hx₂_eq
      rw [hx₂_eq] at hsum₁ hstep_eq hstep_le hstep_non
      obtain ⟨x_end, fs', rem, hx_end, hfs', hsum', hrem', hlen_rem, hle', heq', hnon'⟩ :=
        ih (mid ++ rest).length hlen_lt hu₂ hfs₁ hsum₁ hrem_R hstep_non rfl
      refine ⟨x_end, fs', rem, hx_end, hfs', hsum', hrem', ?_, le_trans hle' hstep_le,
        heq'.trans hstep_eq, hnon'⟩
      omega
    · refine ⟨x₂, fs ++ [rk], mid ++ rest, Set.not_nonempty_iff_eq_empty.1 hx₂, hfs₁, hsum₁,
        hrem_R, ?_, hstep_le, hstep_eq, hstep_non⟩
      omega

private lemma exists_mem_rcl_reducedRN_le_and_equiv_of_list (hint : IsIntermediate R U)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ s ∈ rs, s ∈ R)
    (hnon : rsumList rs ∈ nonTouching (rcl R) U) :
    ∃ w ∈ rcl (reducedRN R U (reactantTouching R U)),
      w ≤ rsumList rs ∧ w ≈ᵣ rsumList rs := by
  induction hlen : rs.length using Nat.strong_induction_on generalizing rs with
  | _ m ih =>
    by_cases hex : ∃ s ∈ rs, s ∉ nonTouching R U
    · obtain ⟨pref, r₁, tail, hrs_eq, hpref_neg, hr₁_not⟩ :=
        exists_split_first (· ∉ nonTouching R U) hex
      have hpref : ∀ s ∈ pref, s ∈ nonTouching R U := fun s hs ↦ not_not.1 (hpref_neg s hs)
      cases pref with
      | cons a pref' =>
        have hpref_red : rsumList (a :: pref') ∈ rcl (reducedRN R U (reactantTouching R U)) :=
          rsumList_mem_rcl_of_mem fun s hs ↦ Or.inl (hpref s hs)
        have hpref_non : rsumList (a :: pref') ∈ nonTouching (rcl R) U :=
          rcl_nonTouching_subset R U (rsumList_mem_rcl_of_mem hpref)
        have hsuff_R : ∀ s ∈ r₁ :: tail, s ∈ R := fun s hs ↦ hrs s (by simp [hrs_eq, hs])
        have hsplit_sum : rsumList rs = rsumList (a :: pref') ⊕ᵣ rsumList (r₁ :: tail) := by
          rw [hrs_eq, rsumList_append]
        have hsuff_non : rsumList (r₁ :: tail) ∈ nonTouching (rcl R) U :=
          right_mem_nonTouching_of_rsum_mem_nonTouching hpref_non
            (rsumList_mem_rcl_of_mem hsuff_R) (hsplit_sum ▸ hnon)
        have hlen_lt : (r₁ :: tail).length < m := by
          rw [← hlen, hrs_eq, List.length_append, List.length_cons, List.length_cons]
          omega
        obtain ⟨w₂, hw₂_rcl, hw₂_le, hw₂_eq⟩ :=
          ih (r₁ :: tail).length hlen_lt hsuff_R hsuff_non rfl
        obtain ⟨hmul_eq, hmul_le⟩ :=
          rsum_le_rsum_right_of_reactionEquiv_of_le (rsumList (a :: pref')) hw₂_eq hw₂_le
        exact ⟨rsumList (a :: pref') ⊕ᵣ w₂, rsum_mem_rcl hpref_red hw₂_rcl,
          hsplit_sum ▸ hmul_le, hsplit_sum ▸ hmul_eq⟩
      | nil =>
        have hrs_cons : rs = r₁ :: tail := by simpa using hrs_eq
        have hr₁_R : r₁ ∈ R := hrs r₁ (by simp [hrs_cons])
        have htail_R : ∀ s ∈ tail, s ∈ R := fun s hs ↦ hrs s (by simp [hrs_cons, hs])
        have hnon_cons : r₁ ⊕ᵣ rsumList tail ∈ nonTouching (rcl R) U := by
          simpa [hrs_cons] using hnon
        have hr₁_not_react : r₁ ∉ reactantTouching R U :=
          not_mem_reactantTouching_of_fst_le R (fst_le_rsum_fst r₁ (rsumList tail))
            (mem_nonTouching_iff.1 hnon_cons).2.1
        have hr₁_prod : r₁ ∈ productTouching R U := by
          by_contra hr₁_not_prod
          exact hr₁_not (mem_nonTouching_iff_notMem.2 ⟨hr₁_R, hr₁_not_react, hr₁_not_prod⟩)
        obtain ⟨u₁, hu₁, hr₁_snd⟩ := hint.exists_snd_eq_speciesVec hr₁_prod
        let x₁ : Fin n → ℕ := r₁.1
        have hx₁ : U ∩ Function.support x₁ = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ hr₁_not_react ⟨hr₁_R, u, hu⟩
        have hr₁_pair : r₁ = (x₁, speciesVec u₁) := Prod.ext rfl hr₁_snd
        obtain ⟨x_end, fs', rem, hx_end, hfs', hsum_fs', hrem_R, hlen_rem,
            hle_s1, heq_s1, hnon_s1⟩ :=
          token_exit_le_of_isIntermediate hint hr₁_prod hu₁ (fs := []) (by simp)
            (by simp [← hr₁_pair]) htail_R (hr₁_pair ▸ hnon_cons)
        have hpair_rcl : (x₁, x_end) ∈ rcl R :=
          hsum_fs' ▸ rsum_mem_rcl (mem_rcl_of_mem hr₁_R)
            (rsumList_mem_rcl_of_mem fun s hs ↦ (hfs' s hs).1)
        have hpair_non : (x₁, x_end) ∈ nonTouching (rcl R) U :=
          mem_nonTouching_iff.2 ⟨hpair_rcl, hx₁, hx_end⟩
        have hrem_non : rsumList rem ∈ nonTouching (rcl R) U :=
          right_mem_nonTouching_of_rsum_mem_nonTouching hpair_non
            (rsumList_mem_rcl_of_mem hrem_R) hnon_s1
        have hlen_lt : rem.length < m := by
          rw [← hlen, hrs_cons, List.length_cons]; omega
        obtain ⟨w_rem, hw_rem_rcl, hw_rem_le, hw_rem_eq⟩ :=
          ih rem.length hlen_lt hrem_R hrem_non rfl
        have hrs_sum : rsumList rs = (x₁, speciesVec u₁) ⊕ᵣ rsumList tail := by
          rw [hrs_cons, rsumList_cons, hr₁_pair]
        by_cases hdiag : (x₁, x_end) ≈ᵣ (0, 0)
        · have hx_eq : x₁ = x_end := reactionEquiv_zero_iff.1 hdiag
          obtain ⟨hd_le, hd_eq⟩ := le_and_reactionEquiv_diag_rsum x₁ (rsumList rem)
          rw [← hx_eq] at hle_s1 heq_s1
          exact ⟨w_rem, hw_rem_rcl,
            hrs_sum ▸ le_trans hw_rem_le (le_trans hd_le hle_s1),
            hrs_sum ▸ hw_rem_eq.trans (hd_eq.trans heq_s1)⟩
        · have hmem_red : (x₁, x_end) ∈ reducedRN R U (reactantTouching R U) :=
            Or.inr (mem_contractedReactions_iff.2
              ⟨hpair_non, hdiag, r₁, hr₁_prod, rsumList fs',
                rsumList_mem_rcl_of_mem hfs', hsum_fs'⟩)
          obtain ⟨hmul_eq, hmul_le⟩ :=
            rsum_le_rsum_right_of_reactionEquiv_of_le (x₁, x_end) hw_rem_eq hw_rem_le
          exact ⟨(x₁, x_end) ⊕ᵣ w_rem, rsum_mem_rcl (mem_rcl_of_mem hmem_red) hw_rem_rcl,
            hrs_sum ▸ le_trans hmul_le hle_s1, hrs_sum ▸ hmul_eq.trans heq_s1⟩
    · refine ⟨rsumList rs, rsumList_mem_rcl_of_mem fun s hs ↦ Or.inl ?_,
        le_rfl, ReactionEquiv.refl _⟩
      by_contra hnot
      exact hex ⟨s, hs, hnot⟩

/-- When `U` consists of intermediate species in `R`, every reaction `r ∈ nonTouching (rcl R) U` is
coordinatewise dominated by a stoichiometrically equivalent reaction `w` in
`rcl (reducedRN R U (reactantTouching R U))`. -/
theorem IsIntermediate.exists_mem_rcl_reducedRN_le_and_equiv (hint : IsIntermediate R U)
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ nonTouching (rcl R) U) :
    ∃ w ∈ rcl (reducedRN R U (reactantTouching R U)), w ≤ r ∧ w ≈ᵣ r := by
  obtain ⟨⟨rs, hrs, rfl⟩, _, _⟩ := mem_nonTouching_iff.1 hr
  exact exists_mem_rcl_reducedRN_le_and_equiv_of_list hint hrs hr

/-- When `U` consists of intermediate species in `R` and neither `x` nor `x'` has support meeting
`U`, reachability from `x` to `x'` via `R` implies reachability via
`reducedRN R U (reactantTouching R U)`. -/
theorem IsIntermediate.leadsTo_reducedRN (hint : IsIntermediate R U) {x x' : Fin n → ℕ}
    (hx : (Function.support x ∪ Function.support x') ∩ U = ∅) (h : LeadsTo R x x') :
    LeadsTo (reducedRN R U (reactantTouching R U)) x x' := by
  obtain ⟨r, hr_rcl, hr_le, hr_eq⟩ := leadsTo_iff_exists_mem_rcl_le_and_equiv.1 h
  have hx_empty : U ∩ Function.support x = ∅ := by
    rw [Set.inter_comm]
    exact Set.eq_empty_of_subset (Set.inter_subset_inter_left U Set.subset_union_left) hx
  have hx'_empty : U ∩ Function.support x' = ∅ := by
    rw [Set.inter_comm]
    exact Set.eq_empty_of_subset (Set.inter_subset_inter_left U Set.subset_union_right) hx
  have hr_non : r ∈ nonTouching (rcl R) U :=
    mem_nonTouching_iff.2
      ⟨hr_rcl, inter_support_eq_empty_of_le hr_le.1 hx_empty,
        inter_support_eq_empty_of_le hr_le.2 hx'_empty⟩
  obtain ⟨w, hw_rcl, hw_le, hw_eq⟩ := hint.exists_mem_rcl_reducedRN_le_and_equiv hr_non
  exact leadsTo_iff_exists_mem_rcl_le_and_equiv.2
    ⟨w, hw_rcl, le_trans hw_le hr_le, hr_eq.trans hw_eq.symm⟩

/-- Exact reachability equivalence between `reducedRN R U (reactantTouching R U)` and `R` on states
`x, x'` whose supports do not intersect an intermediate-species set `U`. -/
theorem IsIntermediate.leadsTo_reducedRN_iff (hint : IsIntermediate R U) {x x' : Fin n → ℕ}
    (hx : (Function.support x ∪ Function.support x') ∩ U = ∅) :
    LeadsTo (reducedRN R U (reactantTouching R U)) x x' ↔ LeadsTo R x x' :=
  ⟨LeadsTo.of_reducedRN, hint.leadsTo_reducedRN hx⟩

/-- Converse reachability for `reducedRN R U F` when `U` consists of intermediate species and
`F = reactantTouching R U`. -/
theorem IsIntermediate.leadsTo_reducedRN_of_eq (hint : IsIntermediate R U)
    {F : Set ((Fin n → ℕ) × (Fin n → ℕ))} (hF : F = reactantTouching R U) {x x' : Fin n → ℕ}
    (hx : (Function.support x ∪ Function.support x') ∩ U = ∅) (h : LeadsTo R x x') :
    LeadsTo (reducedRN R U F) x x' :=
  hF ▸ hint.leadsTo_reducedRN hx h

/-- Exact reachability equivalence for `reducedRN R U F` when `U` consists of intermediate species
and `F = reactantTouching R U`. -/
theorem IsIntermediate.leadsTo_reducedRN_iff_of_eq (hint : IsIntermediate R U)
    {F : Set ((Fin n → ℕ) × (Fin n → ℕ))} (hF : F = reactantTouching R U) {x x' : Fin n → ℕ}
    (hx : (Function.support x ∪ Function.support x') ∩ U = ∅) :
    LeadsTo (reducedRN R U F) x x' ↔ LeadsTo R x x' :=
  hF ▸ hint.leadsTo_reducedRN_iff hx

/-- From any `U`-free initial state `x`, `reducedRN R U (reactantTouching R U)` and `R` have
identical `U`-free reachable state sets whenever `IsIntermediate R U`. -/
theorem IsIntermediate.reachableStates_reducedRN_inter_eq (hint : IsIntermediate R U)
    {x : Fin n → ℕ} (hx : U ∩ Function.support x = ∅) :
    reachableStates (reducedRN R U (reactantTouching R U)) x ∩
        {x' | U ∩ Function.support x' = ∅} =
      reachableStates R x ∩ {x' | U ∩ Function.support x' = ∅} := by
  ext x'
  simp only [Set.mem_inter_iff, mem_reachableStates_iff, Set.mem_ofPred_eq]
  refine and_congr_left fun hx' ↦ hint.leadsTo_reducedRN_iff ?_
  rw [Set.union_inter_distrib_right, Set.inter_comm (Function.support x) U,
    Set.inter_comm (Function.support x') U, hx, hx', Set.empty_union]

end IntermediateReachability

/-! ### Six-species sharpness counterexample for non-interacting species -/

section NonInteractingCounterexample

/-- Six-species reaction network `S₁ → S₂ + U → S₃`, `S₂ → S₄`, `S₄ + U → S₅`, indexed on
`Fin 6` by `0 = S₁`, `1 = S₂`, `2 = S₃`, `3 = S₄`, `4 = S₅`, `5 = U`. -/
def nonInteractingReachRN : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(speciesVec 0, speciesVec 1 + speciesVec 5),
   (speciesVec 1 + speciesVec 5, speciesVec 2),
   (speciesVec 1, speciesVec 3),
   (speciesVec 3 + speciesVec 5, speciesVec 4)}

lemma nonInteractingReachRN_def :
    nonInteractingReachRN =
      {(speciesVec 0, speciesVec 1 + speciesVec 5),
       (speciesVec 1 + speciesVec 5, speciesVec 2),
       (speciesVec 1, speciesVec 3),
       (speciesVec 3 + speciesVec 5, speciesVec 4)} := by rfl

private lemma hasAtMostOneUnitIn_singleton {n : ℕ} {u₀ : Fin n} {x : Fin n → ℕ}
    (h : x u₀ ≤ 1) : HasAtMostOneUnitIn ({u₀} : Set (Fin n)) x :=
  hasAtMostOneUnitIn_iff.2
    ⟨fun _ hi ↦ Set.mem_singleton_iff.1 hi ▸ h,
      fun _ hi _ hj hij ↦ absurd ((Set.mem_singleton_iff.1 hi).trans
        (Set.mem_singleton_iff.1 hj).symm) hij⟩

/-- `nonInteractingReachRN` is a genuine reaction network (no reaction equivalent to `(0, 0)`). -/
theorem isReactionNetwork_nonInteractingReachRN : IsReactionNetwork nonInteractingReachRN := by
  rw [isReactionNetwork_iff_forall_ne, nonInteractingReachRN_def]
  rintro r (rfl | rfl | rfl | rfl) h
  · have h0 := congr_fun h 0; simp [speciesVec_apply] at h0
  · have h2 := congr_fun h 2; simp [speciesVec_apply] at h2
  · have h1 := congr_fun h 1; simp [speciesVec_apply] at h1
  · have h4 := congr_fun h 4; simp [speciesVec_apply] at h4

/-- In `nonInteractingReachRN`, species `{5}` (`{U}`) is non-interacting. -/
theorem isNonInteracting_nonInteractingReachRN :
    IsNonInteracting nonInteractingReachRN {5} := by
  rw [isNonInteracting_iff, nonInteractingReachRN_def]
  rintro r (rfl | rfl | rfl | rfl) <;>
    exact ⟨hasAtMostOneUnitIn_singleton (by simp [speciesVec_apply]),
      hasAtMostOneUnitIn_singleton (by simp [speciesVec_apply])⟩

/-- In `nonInteractingReachRN`, `{5}` (`{U}`) is not an intermediate species because `S₁ → S₂ + U`
co-produces `S₂` alongside `U`. -/
theorem not_isIntermediate_nonInteractingReachRN :
    ¬ IsIntermediate nonInteractingReachRN {5} := by
  intro hint
  have hmem : (speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5) ∈ nonInteractingReachRN := by
    rw [nonInteractingReachRN_def]; simp
  have h5 : ((speciesVec 1 + speciesVec 5 : Fin 6 → ℕ) 5) = 1 := by simp [speciesVec_apply]
  have heq := ((isIntermediate_iff.1 hint).2 _ hmem 5 (Set.mem_singleton 5)).2 h5
  have h1 := congr_fun heq 1
  simp [speciesVec_apply] at h1

/-- Reactant-touching subset `R_U` of `nonInteractingReachRN` for `U = {5}`. -/
theorem reactantTouching_nonInteractingReachRN :
    reactantTouching nonInteractingReachRN {5} =
      {(speciesVec 1 + speciesVec 5, speciesVec 2),
       (speciesVec 3 + speciesVec 5, speciesVec 4)} := by
  ext r
  simp only [mem_reactantTouching_iff, nonInteractingReachRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, inter_support_nonempty_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, u, rfl, hpos⟩
    · simp [speciesVec_apply] at hpos
    · exact Or.inl rfl
    · simp [speciesVec_apply] at hpos
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), 5, rfl, by simp [speciesVec_apply]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), 5, rfl, by simp [speciesVec_apply]⟩

/-- Product-touching subset `R_U'` of `nonInteractingReachRN` for `U = {5}`. -/
theorem productTouching_nonInteractingReachRN :
    productTouching nonInteractingReachRN {5} =
      {(speciesVec 0, speciesVec 1 + speciesVec 5)} := by
  ext r
  simp only [mem_productTouching_iff, nonInteractingReachRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, inter_support_nonempty_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, u, rfl, hpos⟩
    · rfl
    · simp [speciesVec_apply] at hpos
    · simp [speciesVec_apply] at hpos
    · simp [speciesVec_apply] at hpos
  · rintro rfl
    exact ⟨Or.inl rfl, 5, rfl, by simp [speciesVec_apply]⟩

/-- Non-touching subset `R_0` of `nonInteractingReachRN` for `U = {5}`. -/
theorem nonTouching_nonInteractingReachRN :
    nonTouching nonInteractingReachRN {5} = {(speciesVec 1, speciesVec 3)} := by
  ext r
  rw [mem_nonTouching_iff_notMem, reactantTouching_nonInteractingReachRN,
    productTouching_nonInteractingReachRN, nonInteractingReachRN_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, ⟨hn1, hn2⟩, hn3⟩
    · exact absurd rfl hn3
    · exact absurd rfl hn1
    · rfl
    · exact absurd rfl hn2
  · rintro rfl
    refine ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨?_, ?_⟩, ?_⟩
    · intro h; have h5 := congr_fun (congr_arg Prod.fst h) 5; simp [speciesVec_apply] at h5
    · intro h; have h5 := congr_fun (congr_arg Prod.fst h) 5; simp [speciesVec_apply] at h5
    · intro h; have h5 := congr_fun (congr_arg Prod.snd h) 5; simp [speciesVec_apply] at h5

private lemma rsum_step1_step2 :
    (speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5) ⊕ᵣ
        (speciesVec 1 + speciesVec 5, speciesVec 2) =
      (speciesVec 0, speciesVec 2) :=
  (rsum_eq_fst_snd_iff _ _).2 rfl

private lemma rsum_step1_step4 :
    (speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5) ⊕ᵣ
        (speciesVec 3 + speciesVec 5, speciesVec 4) =
      (speciesVec 0 + speciesVec 3, speciesVec 1 + speciesVec 4) := by
  ext i <;> fin_cases i <;> rfl

private lemma step1_step2_mem_nonTouching_rcl :
    (speciesVec (n := 6) 0, speciesVec 2) ∈ nonTouching (rcl nonInteractingReachRN) {5} := by
  refine mem_nonTouching_iff.2 ⟨?_, ?_, ?_⟩
  · rw [← rsum_step1_step2]
    refine rsum_mem_rcl (mem_rcl_of_mem ?_) (mem_rcl_of_mem ?_) <;>
      · rw [nonInteractingReachRN_def]; simp
  · exact inter_support_eq_empty_iff.2 fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu; simp [speciesVec_apply]
  · exact inter_support_eq_empty_iff.2 fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu; simp [speciesVec_apply]

private lemma step1_step4_mem_nonTouching_rcl :
    (speciesVec (n := 6) 0 + speciesVec 3, speciesVec 1 + speciesVec 4) ∈
      nonTouching (rcl nonInteractingReachRN) {5} := by
  refine mem_nonTouching_iff.2 ⟨?_, ?_, ?_⟩
  · rw [← rsum_step1_step4]
    refine rsum_mem_rcl (mem_rcl_of_mem ?_) (mem_rcl_of_mem ?_) <;>
      · rw [nonInteractingReachRN_def]; simp
  · exact inter_support_eq_empty_iff.2 fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu; simp [speciesVec_apply]
  · exact inter_support_eq_empty_iff.2 fun u hu ↦ by
      rw [Set.mem_singleton_iff] at hu; subst hu; simp [speciesVec_apply]

private lemma two_fast_steps_fst_five_pos
    {s₁ s₂ : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (rest : List ((Fin 6 → ℕ) × (Fin 6 → ℕ)))
    (hs₁ : s₁ ∈ reactantTouching nonInteractingReachRN {5})
    (hs₂ : s₂ ∈ reactantTouching nonInteractingReachRN {5}) :
    1 ≤ ((speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5) ⊕ᵣ
        rsumList (s₁ :: s₂ :: rest)).1 5 := by
  rw [reactantTouching_nonInteractingReachRN] at hs₁ hs₂
  have hassoc :
      (speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5) ⊕ᵣ rsumList (s₁ :: s₂ :: rest) =
        (((speciesVec 0, speciesVec 1 + speciesVec 5) ⊕ᵣ s₁) ⊕ᵣ s₂) ⊕ᵣ rsumList rest := by
    simp [rsum_assoc]
  rw [hassoc]
  refine le_trans ?_ (fst_le_rsum_fst _ (rsumList rest) 5)
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> decide

/-- Species `{5}` (`{U}`) is eliminable in `nonInteractingReachRN` with respect to
`reactantTouching nonInteractingReachRN {5}`. -/
theorem isEliminable_nonInteractingReachRN :
    IsEliminable nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5}) := by
  rw [isEliminable_iff]
  refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  rw [productTouching_nonInteractingReachRN, Set.mem_singleton_iff] at hr₀
  subst hr₀
  obtain ⟨rs, hrs, rfl⟩ := mem_rcl_iff.1 hr₁
  rcases rs with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
  · refine ⟨(speciesVec 1 + speciesVec 5, speciesVec 2), mem_rcl_of_mem ?_, ?_⟩
    · rw [reactantTouching_nonInteractingReachRN]; simp
    · simpa [rsum_step1_step2] using step1_step2_mem_nonTouching_rcl
  · have hs₁ := hrs s₁ List.mem_cons_self
    rw [reactantTouching_nonInteractingReachRN] at hs₁
    rcases hs₁ with rfl | rfl
    · exact ⟨(0, 0), zero_mem_rcl _, by simpa [rsum_step1_step2] using
        step1_step2_mem_nonTouching_rcl⟩
    · exact ⟨(0, 0), zero_mem_rcl _, by simpa [rsum_step1_step4] using
        step1_step4_mem_nonTouching_rcl⟩
  · exfalso
    apply hnot
    refine ⟨rsum_mem_rcl (mem_rcl_of_mem (by rw [nonInteractingReachRN_def]; simp))
      (rsumList_mem_rcl_of_mem fun s hs ↦ (hrs s hs).1), ?_⟩
    exact inter_support_nonempty_iff.2
      ⟨5, Set.mem_singleton 5, two_fast_steps_fst_five_pos rest
        (hrs s₁ List.mem_cons_self) (hrs s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self))⟩

/-- Eliminating `{5}` (`{U}`) from `nonInteractingReachRN` with respect to
`reactantTouching nonInteractingReachRN {5}` yields `{S₂ → S₄, S₁ → S₃, S₁ + S₄ → S₂ + S₅}`. -/
theorem reducedRN_nonInteractingReachRN :
    reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5}) =
      {(speciesVec 1, speciesVec 3),
       (speciesVec 0, speciesVec 2),
       (speciesVec 0 + speciesVec 3, speciesVec 1 + speciesVec 4)} := by
  ext r
  rw [reducedRN_def, nonTouching_nonInteractingReachRN]
  simp only [Set.mem_union, mem_contractedReactions_iff, productTouching_nonInteractingReachRN,
    Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨hnon, _, r₁, hr₁, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨rs, hrs, rfl⟩ := mem_rcl_iff.1 hr₁
      rcases rs with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
      · have h5 := inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hnon).2.2 5
          (Set.mem_singleton 5)
        simp [speciesVec_apply] at h5
      · have hs₁ := hrs s₁ List.mem_cons_self
        rw [reactantTouching_nonInteractingReachRN] at hs₁
        rcases hs₁ with rfl | rfl
        · exact Or.inr (Or.inl (by simp [rsum_step1_step2]))
        · exact Or.inr (Or.inr (by simp [rsum_step1_step4]))
      · have h5 := inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hnon).2.1 5
          (Set.mem_singleton 5)
        have hpos := two_fast_steps_fst_five_pos rest
          (hrs s₁ List.mem_cons_self) (hrs s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self))
        omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ⟨step1_step2_mem_nonTouching_rcl, ?_,
        (speciesVec 1 + speciesVec 5, speciesVec 2), mem_rcl_of_mem ?_, rsum_step1_step2⟩
      · rw [reactionEquiv_zero_iff]
        intro h; have h0 := congr_fun h 0; simp [speciesVec_apply] at h0
      · rw [reactantTouching_nonInteractingReachRN]; simp
    · refine Or.inr ⟨step1_step4_mem_nonTouching_rcl, ?_,
        (speciesVec 3 + speciesVec 5, speciesVec 4), mem_rcl_of_mem ?_, rsum_step1_step4⟩
      · rw [reactionEquiv_zero_iff]
        intro h; have h0 := congr_fun h 0; simp [speciesVec_apply] at h0
      · rw [reactantTouching_nonInteractingReachRN]; simp

/-- Ordered sum identity `(S₁ → S₂ + U) ⊕ᵣ (S₂ → S₄) ⊕ᵣ (S₄ + U → S₅) = (S₁, S₅)` in
`nonInteractingReachRN`. -/
theorem nonInteractingReachRN_rsumList :
    rsumList
      [(speciesVec (n := 6) 0, speciesVec 1 + speciesVec 5),
       (speciesVec 1, speciesVec 3),
       (speciesVec 3 + speciesVec 5, speciesVec 4)] =
      (speciesVec 0, speciesVec 4) := by
  ext i <;> fin_cases i <;> rfl

/-- State `S₁ = speciesVec 0` leads to `S₅ = speciesVec 4` in `nonInteractingReachRN`. -/
theorem leadsTo_nonInteractingReachRN :
    LeadsTo nonInteractingReachRN (speciesVec 0) (speciesVec 4) := by
  refine leadsTo_iff_exists_mem_rcl_le_and_equiv.2
    ⟨(speciesVec 0, speciesVec 4), ⟨[(speciesVec 0, speciesVec 1 + speciesVec 5),
      (speciesVec 1, speciesVec 3), (speciesVec 3 + speciesVec 5, speciesVec 4)], ?_,
      nonInteractingReachRN_rsumList⟩, le_rfl, ReactionEquiv.refl _⟩
  intro s hs
  rw [nonInteractingReachRN_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp

/-- Neither `S₁ = speciesVec 0` nor `S₅ = speciesVec 4` has support meeting `{5}` (`{U}`). -/
theorem support_union_inter_nonInteractingReachRN :
    (Function.support (speciesVec (n := 6) 0) ∪
        Function.support (speciesVec (n := 6) 4)) ∩ {5} = ∅ := by
  rw [support_speciesVec, support_speciesVec]
  ext i
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro (rfl | rfl) h <;> exact absurd h (by decide)

/-- Starting from `S₁ = speciesVec 0`, the exact set of states reachable via
`reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5})` is
`{S₁, S₃} = {speciesVec 0, speciesVec 2}`. -/
theorem reachableStates_reducedRN_nonInteractingReachRN :
    reachableStates
        (reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5}))
        (speciesVec 0) =
      {speciesVec 0, speciesVec 2} := by
  let Rstar := reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5})
  refine Set.Subset.antisymm (fun x' hx' ↦ ?_) (fun x' hx' ↦ ?_)
  · rw [mem_reachableStates_iff, leadsTo_iff_reflTransGen_firesInOneStep] at hx'
    induction hx' with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨r, hr, hle, hgain⟩ := firesInOneStep_iff.1 hstep
      rw [reducedRN_nonInteractingReachRN] at hr
      rcases ih with rfl | rfl
      · rcases hr with rfl | rfl | rfl
        · have h1 := hle 1; simp [speciesVec_apply] at h1
        · refine Or.inr (toIntVec_inj.1 ?_)
          rw [hgain]
          ext i; fin_cases i <;> rfl
        · have h3 := hle 3; simp [speciesVec_apply] at h3
      · rcases hr with rfl | rfl | rfl
        · have h1 := hle 1; simp [speciesVec_apply] at h1
        · have h0 := hle 0; simp [speciesVec_apply] at h0
        · have h3 := hle 3; simp [speciesVec_apply] at h3
  · rcases hx' with rfl | rfl
    · exact self_mem_reachableStates Rstar (speciesVec 0)
    · rw [mem_reachableStates_iff]
      refine LeadsTo.of_mem (r := (speciesVec 0, speciesVec 2)) ?_
      rw [reducedRN_nonInteractingReachRN]
      simp

/-- State `S₁ = speciesVec 0` does not lead to `S₅ = speciesVec 4` via the reduced reaction network
`reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5})`. -/
theorem not_leadsTo_reducedRN_nonInteractingReachRN :
    ¬ LeadsTo (reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5}))
        (speciesVec 0) (speciesVec 4) := by
  intro h
  have hmem : speciesVec (n := 6) 4 ∈
      reachableStates
        (reducedRN nonInteractingReachRN {5} (reactantTouching nonInteractingReachRN {5}))
        (speciesVec 0) := h
  rw [reachableStates_reducedRN_nonInteractingReachRN] at hmem
  rcases hmem with h40 | h42
  · exact absurd (speciesVec_inj.1 h40) (by decide)
  · exact absurd (speciesVec_inj.1 h42) (by decide)

/-- Sharpness of the intermediate-species hypothesis for converse reduced reachability: there exist
a reaction network `R`, a non-interacting species subset `U` eliminable with respect to
`reactantTouching R U`, and `U`-free states `x, x'` such that `LeadsTo R x x'` holds while
`LeadsTo (reducedRN R U (reactantTouching R U)) x x'` fails. -/
theorem exists_isNonInteracting_leadsTo_and_not_leadsTo_reducedRN :
    ∃ (R : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ))) (U : Set (Fin 6)) (x x' : Fin 6 → ℕ),
      IsReactionNetwork R ∧
        IsNonInteracting R U ∧
        IsEliminable R U (reactantTouching R U) ∧
        (Function.support x ∪ Function.support x') ∩ U = ∅ ∧
        LeadsTo R x x' ∧
        ¬ LeadsTo (reducedRN R U (reactantTouching R U)) x x' :=
  ⟨nonInteractingReachRN, {5}, speciesVec 0, speciesVec 4,
    isReactionNetwork_nonInteractingReachRN,
    isNonInteracting_nonInteractingReachRN,
    isEliminable_nonInteractingReachRN,
    support_union_inter_nonInteractingReachRN,
    leadsTo_nonInteractingReachRN,
    not_leadsTo_reducedRN_nonInteractingReachRN⟩

end NonInteractingCounterexample

end ReactionNetwork
end Papers.arxiv_2105_04353
