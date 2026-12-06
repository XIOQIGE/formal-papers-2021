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
public import Papers.arxiv_2110_02555.BipartiteMinCut
public import Papers.arxiv_2110_02555.MinRegret
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Papers.arxiv_2110_02555.BipartitePolyTime
import Papers.arxiv_2110_02555.IrvingPolyTime
import Papers.arxiv_2110_02555.PicardPolyTime
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Section 4.2: 2-Approximation for LC-SRI and Raw Truncation Counterexample

Formalizes Section 4.2 of Simola–Manlove (`main.tex:849-885`), including:

1. A concrete 13-agent counterexample (`rawTruncateCounterexample`) disproving the raw rank-`≤ R`
   truncation claim at `main.tex:858` (both symmetrized and asymmetric): removing entries of rank
   `> R` without first cleaning unmatched agents can admit stable matchings that are NOT stable in
   the original instance `I` (the exact repair is `minRegretInstance`, certified by
   `minRegretInstance_isStable_iff` in `MinRegret.lean`).
2. The Teo–Sethuraman 2-approximation algorithm `uShapedTwoApprox` for Optimal SRI under U-shaped
   cost functions (`main.tex:860-870`), using the doubled-bipartite min-cut solver
   `minCostBipStable` and self-symmetric clamping `clampInstance` + `irving`.
3. **Theorem 9** (`main.tex:853-884`): `lcSriTwoApprox` runs in polynomial time and produces a
   minimum-regret stable matching with at most twice the minimum number of `R`-th choices.

## Main definitions

* `rawTruncateCounterexample`: 13-agent well-formed SRI instance with unique stable matching of
  regret `R = 3` whose raw rank-`≤ 3` truncation admits a non-stable matching of the original.
* `uShapedTwoApprox`: polynomial-time 2-approximation for U-shaped Optimal SRI on instances where
  every agent with a non-empty preference list is matched in stable matchings.
* `lcCostMat`: `{0, 1}` cost matrix charging `1` iff `I.rank i j = R`.
* `lcSriTwoApprox`: polynomial-time 2-approximation algorithm for LC-SRI (Theorem 9).

## Main results

* `rawTruncate_counterexample_disproof`: public disproof of the raw truncation claim at
  `main.tex:858` under standard Lean axioms.
* `uShapedTwoApprox_spec`: 2-approximation guarantee for U-shaped Optimal SRI.
* `lcSriTwoApprox_spec`: **Theorem 9** — correctness and 2-approximation bound for LC-SRI.
* `computableInPolyTime_lcSriTwoApprox`: polynomial-time Turing-machine certificate for Theorem 9.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance Turing.MultiTapeTM

/-! ### Counterexample to raw rank-`≤ R` truncation (`main.tex:858`) -/

/-- Asymmetric raw rank-`≤ R` truncation: drops every entry of rank `> R` from each agent's
preference list (`main.tex:858`). -/
@[expose] def rawTruncateAsymm (I : SRIInstance) (R : ℕ) : SRIInstance :=
  ⟨(List.range I.numAgents).map fun i => (I.prefList i).filter fun j => decide (I.rank i j ≤ R)⟩

/-- Concrete 13-agent well-formed SRI instance with unique stable matching
`{0,1},{2,3},{5,6},{7,8},{9,10},{11,12}` (agent `4` unmatched, minimum regret `R = 3`), whose
raw rank-`≤ 3` truncation drops `{0, 4}` and admits `{0,3},{1,2},{5,6},{7,8},{9,10},{11,12}`,
which is blocked by `{0, 4}` in the original instance. -/
@[expose] def rawTruncateCounterexample : SRIInstance :=
  ⟨[ [1, 4, 3],
     [2, 0],
     [3, 1],
     [0, 2],
     [5, 6, 7, 0],
     [6, 4],
     [5, 4],
     [8, 4],
     [7],
     [10, 11],
     [9, 11],
     [9, 10, 12],
     [11] ]⟩

/-- The unique stable matching of `rawTruncateCounterexample` (agent `4` unmatched, regret `3`). -/
@[expose] def rawTruncateUniqMatching : SRIMatching :=
  ⟨[some 1, some 0, some 3, some 2, none, some 6, some 5, some 8, some 7,
    some 10, some 9, some 12, some 11]⟩

/-- A matching stable in the raw rank-`≤ 3` truncation of `rawTruncateCounterexample`, but blocked
by `{0, 4}` in `rawTruncateCounterexample`. -/
@[expose] def rawTruncateBadMatching : SRIMatching :=
  ⟨[some 3, some 2, some 1, some 0, none, some 6, some 5, some 8, some 7,
    some 10, some 9, some 12, some 11]⟩

theorem rawTruncateCounterexample_isWellFormed : rawTruncateCounterexample.IsWellFormed :=
  (isWellFormedBool_eq_true_iff rawTruncateCounterexample).mp (by decide)

theorem rawTruncateUniqMatching_isStable :
    rawTruncateCounterexample.IsStable rawTruncateUniqMatching :=
  (isStableBool_eq_true_iff rawTruncateCounterexample rawTruncateUniqMatching).mp (by decide)

private theorem mutual_first_choice_matched {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsStable M) {a b : ℕ}
    (ha : a < I.numAgents) (hb : b < I.numAgents) (hne : a ≠ b)
    (ha1 : (I.prefList a).head? = some b) (hb1 : (I.prefList b).head? = some a) :
    M.ofPartner a = some b := by
  have hb_in : b ∈ I.prefList a := List.mem_of_head? ha1
  have ha_in : a ∈ I.prefList b := List.mem_of_head? hb1
  have hacc : I.Acceptable a b := ⟨⟨ha, hb_in⟩, ⟨hb, ha_in⟩⟩
  by_contra hne_m
  have hpo : ∀ {u v : ℕ}, (I.prefList u).head? = some v → M.ofPartner u ≠ some v →
      I.PrefersOpt u v (M.ofPartner u) := by
    intro u v hhd hneq
    have hv_in : v ∈ I.prefList u := List.mem_of_head? hhd
    cases hm : M.ofPartner u with
    | none => exact ⟨hv_in, trivial⟩
    | some w =>
      refine ⟨hv_in, hv_in, (hM.1.acceptable hm).mem_left, ?_⟩
      cases hpl : I.prefList u with
      | nil => rw [hpl] at hhd; cases hhd
      | cons x xs =>
        rw [hpl, List.head?_cons] at hhd
        cases Option.some.inj hhd
        have hw_ne : w ≠ v := fun hEq => hneq (by rw [hm, hEq])
        have hidx_v : (v :: xs).idxOf v = 0 := by simp
        have hidx_w : 0 < (v :: xs).idxOf w := by
          rw [List.idxOf_cons_ne _ hw_ne.symm]; omega
        omega
  have hne_b : M.ofPartner b ≠ some a := fun hba => hne_m (hM.1.symm hba)
  exact hM.not_blockingPair ⟨hne, hacc, hpo ha1 hne_m, hpo hb1 hne_b⟩

/-- `rawTruncateUniqMatching` is the unique stable matching of `rawTruncateCounterexample`. -/
theorem rawTruncateCounterexample_unique_stable {M : SRIMatching}
    (hM : rawTruncateCounterexample.IsStable M) : M = rawTruncateUniqMatching := by
  have hm56 : M.ofPartner 5 = some 6 :=
    mutual_first_choice_matched hM (by decide) (by decide) (by decide) rfl rfl
  have hm65 : M.ofPartner 6 = some 5 := hM.1.symm hm56
  have hm78 : M.ofPartner 7 = some 8 :=
    mutual_first_choice_matched hM (by decide) (by decide) (by decide) rfl rfl
  have hm87 : M.ofPartner 8 = some 7 := hM.1.symm hm78
  have hm910 : M.ofPartner 9 = some 10 :=
    mutual_first_choice_matched hM (by decide) (by decide) (by decide) rfl rfl
  have hm109 : M.ofPartner 10 = some 9 := hM.1.symm hm910
  have hm1211 : M.ofPartner 12 = some 11 := by
    cases h12 : M.ofPartner 12 with
    | some x =>
      have hx := (hM.1.acceptable h12).mem_left
      change x ∈ [11] at hx
      rw [List.mem_singleton] at hx; subst hx; rfl
    | none =>
      exfalso
      have h11_ne9 : M.ofPartner 11 ≠ some 9 := fun h => by
        have := hM.1.symm h; rw [hm910] at this; cases this
      have h11_ne10 : M.ofPartner 11 ≠ some 10 := fun h => by
        have := hM.1.symm h; rw [hm109] at this; cases this
      have h11_none : M.ofPartner 11 = none := by
        cases h11 : M.ofPartner 11 with
        | none => rfl
        | some y =>
          have hy := (hM.1.acceptable h11).mem_left
          change y ∈ [9, 10, 12] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact absurd h11 h11_ne9
          · exact absurd h11 h11_ne10
          · have := hM.1.symm h11; rw [h12] at this; cases this
      exact hM.not_blockingPair (a := 11) (b := 12)
        ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
          ⟨by decide, by rw [h11_none]; trivial⟩, ⟨by decide, by rw [h12]; trivial⟩⟩
  have hm1112 : M.ofPartner 11 = some 12 := hM.1.symm hm1211
  have hm4_ne0 : M.ofPartner 4 ≠ some 0 := by
    intro h40
    have h04 : M.ofPartner 0 = some 4 := hM.1.symm h40
    cases h1 : M.ofPartner 1 with
    | none =>
      exact hM.not_blockingPair (a := 0) (b := 1)
        ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
          ⟨by decide, by rw [h04]; exact prefersBool_eq_true_iff.mp (by decide)⟩,
          ⟨by decide, by rw [h1]; trivial⟩⟩
    | some y =>
      have hy := (hM.1.acceptable h1).mem_left
      change y ∈ [2, 0] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · have h21 : M.ofPartner 2 = some 1 := hM.1.symm h1
        have h3_none : M.ofPartner 3 = none := by
          cases h3 : M.ofPartner 3 with
          | none => rfl
          | some z =>
            have hz := (hM.1.acceptable h3).mem_left
            change z ∈ [0, 2] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · have := hM.1.symm h3; rw [h04] at this; cases this
            · have := hM.1.symm h3; rw [h21] at this; cases this
        exact hM.not_blockingPair (a := 2) (b := 3)
          ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
            ⟨by decide, by rw [h21]; exact prefersBool_eq_true_iff.mp (by decide)⟩,
            ⟨by decide, by rw [h3_none]; trivial⟩⟩
      · have := hM.1.symm h1; rw [h04] at this; cases this
  have hm4 : M.ofPartner 4 = none := by
    cases h4 : M.ofPartner 4 with
    | none => rfl
    | some x =>
      have hx := (hM.1.acceptable h4).mem_left
      change x ∈ [5, 6, 7, 0] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have := hM.1.symm h4; rw [hm56] at this; cases this
      · have := hM.1.symm h4; rw [hm65] at this; cases this
      · have := hM.1.symm h4; rw [hm78] at this; cases this
      · exact absurd h4 hm4_ne0
  have hm01 : M.ofPartner 0 = some 1 := by
    cases h0 : M.ofPartner 0 with
    | none =>
      exact absurd (hM.not_blockingPair (a := 0) (b := 4)
        ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
          ⟨by decide, by rw [h0]; trivial⟩, ⟨by decide, by rw [hm4]; trivial⟩⟩) id
    | some x =>
      have hx := (hM.1.acceptable h0).mem_left
      change x ∈ [1, 4, 3] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · have := hM.1.symm h0; rw [hm4] at this; cases this
      · exact absurd (hM.not_blockingPair (a := 0) (b := 4)
          ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
            ⟨by decide, by rw [h0]; exact prefersBool_eq_true_iff.mp (by decide)⟩,
            ⟨by decide, by rw [hm4]; trivial⟩⟩) id
  have hm10 : M.ofPartner 1 = some 0 := hM.1.symm hm01
  have hm23 : M.ofPartner 2 = some 3 := by
    cases h2 : M.ofPartner 2 with
    | none =>
      have h3_none : M.ofPartner 3 = none := by
        cases h3 : M.ofPartner 3 with
        | none => rfl
        | some z =>
          have hz := (hM.1.acceptable h3).mem_left
          change z ∈ [0, 2] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · have := hM.1.symm h3; rw [hm01] at this; cases this
          · have := hM.1.symm h3; rw [h2] at this; cases this
      exact absurd (hM.not_blockingPair (a := 2) (b := 3)
        ⟨by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
          ⟨by decide, by rw [h2]; trivial⟩, ⟨by decide, by rw [h3_none]; trivial⟩⟩) id
    | some x =>
      have hx := (hM.1.acceptable h2).mem_left
      change x ∈ [3, 1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · have := hM.1.symm h2; rw [hm10] at this; cases this
  have hm32 : M.ofPartner 3 = some 2 := hM.1.symm hm23
  cases M with
  | mk partner =>
    have hlen : partner.length = 13 := hM.1.1
    change SRIMatching.mk partner = rawTruncateUniqMatching
    congr 1
    apply List.ext_getElem (by rw [hlen]; rfl)
    intro i hi₁ hi₂
    have hi : i < 13 := by omega
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂]
    interval_cases i
    · exact hm01
    · exact hm10
    · exact hm23
    · exact hm32
    · exact hm4
    · exact hm56
    · exact hm65
    · exact hm78
    · exact hm87
    · exact hm910
    · exact hm109
    · exact hm1112
    · exact hm1211

theorem rawTruncateCounterexample_minRegret_eq : rawTruncateCounterexample.minRegret = 3 := by
  have hmin : rawTruncateCounterexample.IsMinRegret rawTruncateUniqMatching :=
    ⟨rawTruncateUniqMatching_isStable, fun M' hM' => by
      rw [rawTruncateCounterexample_unique_stable hM']⟩
  rw [← hmin.regret_eq_minRegret]
  decide

/-- **Public disproof of raw rank-`≤ R` truncation (`main.tex:858`)**: on the well-formed 13-agent
instance `I = rawTruncateCounterexample` with minimum regret `R = 3`, the matching
`M = rawTruncateBadMatching` is stable in both the symmetrized raw truncation
`truncateAtRegret I I 3` and the asymmetric raw truncation `rawTruncateAsymm I 3`, yet is NOT
stable (hence not a minimum-regret stable matching) in `I`. -/
theorem rawTruncate_counterexample_disproof :
    let I := rawTruncateCounterexample
    let R := I.minRegret
    let M := rawTruncateBadMatching
    I.IsWellFormed ∧ I.AdmitsStableMatching ∧ R = 3 ∧
      (truncateAtRegret I I R).IsWellFormed ∧
      (truncateAtRegret I I R).IsStable M ∧
      (rawTruncateAsymm I R).IsStable M ∧
      ¬ I.IsStable M ∧ ¬ I.IsMinRegret M := by
  have hwf := rawTruncateCounterexample_isWellFormed
  have hR := rawTruncateCounterexample_minRegret_eq
  have hwf_sym :
      (truncateAtRegret rawTruncateCounterexample rawTruncateCounterexample 3).IsWellFormed :=
    (truncateAtRegret_isSubTable hwf 3).isWellFormed hwf
  have hstab_sym : (truncateAtRegret rawTruncateCounterexample rawTruncateCounterexample 3).IsStable
      rawTruncateBadMatching :=
    (isStableBool_eq_true_iff _ rawTruncateBadMatching).mp (by decide)
  have hnot_stab : ¬ rawTruncateCounterexample.IsStable rawTruncateBadMatching := by
    intro h
    have hEq := rawTruncateCounterexample_unique_stable h
    have h0 := congrArg (fun m => m.ofPartner 0) hEq
    cases h0
  have hstab_asymm : (rawTruncateAsymm rawTruncateCounterexample 3).IsStable
      rawTruncateBadMatching := by
    refine ⟨⟨by decide, fun a ha b hab => ?_⟩, fun a ha b hb hbp => ?_⟩
    · have hacc_s := hstab_sym.1.acceptable hab
      have ha_s : a < rawTruncateCounterexample.numAgents := ha
      have hb_s : b < rawTruncateCounterexample.numAgents := hacc_s.lt_right
      have hba_sym := (mem_truncateAtRegret_iff (I := rawTruncateCounterexample)
        (J := rawTruncateCounterexample) ha_s).mp hacc_s.mem_left
      have hab_sym := (mem_truncateAtRegret_iff (I := rawTruncateCounterexample)
        (J := rawTruncateCounterexample) hb_s).mp hacc_s.mem_right
      refine ⟨hstab_sym.1.ne_partner hab, ⟨⟨ha, ?_⟩, ⟨hb_s, ?_⟩⟩, hstab_sym.1.symm hab⟩
      · rw [prefList_eq_getElem ha]
        simp only [rawTruncateAsymm, List.getElem_map, List.getElem_range, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨hba_sym.1, hba_sym.2.1⟩
      · rw [prefList_eq_getElem (by simpa [rawTruncateAsymm, numAgents] using hb_s)]
        simp only [rawTruncateAsymm, List.getElem_map, List.getElem_range, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨hab_sym.1, hab_sym.2.1⟩
    · have hmem_a : b ∈ (rawTruncateAsymm rawTruncateCounterexample 3).prefList a :=
        hbp.2.1.mem_left
      have hmem_b : a ∈ (rawTruncateAsymm rawTruncateCounterexample 3).prefList b :=
        hbp.2.1.mem_right
      rw [prefList_eq_getElem ha] at hmem_a
      rw [prefList_eq_getElem hb] at hmem_b
      simp only [rawTruncateAsymm, List.getElem_map, List.getElem_range, List.mem_filter,
        decide_eq_true_eq] at hmem_a hmem_b
      have ha_I : a < rawTruncateCounterexample.numAgents := ha
      have hb_I : b < rawTruncateCounterexample.numAgents := hb
      have hmem_sa : b ∈ (truncateAtRegret rawTruncateCounterexample
          rawTruncateCounterexample 3).prefList a :=
        (mem_truncateAtRegret_iff ha_I).mpr ⟨hmem_a.1, hmem_a.2, hmem_b.2⟩
      have hmem_sb : a ∈ (truncateAtRegret rawTruncateCounterexample
          rawTruncateCounterexample 3).prefList b :=
        (mem_truncateAtRegret_iff hb_I).mpr ⟨hmem_b.1, hmem_b.2, hmem_a.2⟩
      have hsub_a : ((rawTruncateAsymm rawTruncateCounterexample 3).prefList a).Sublist
          (rawTruncateCounterexample.prefList a) := by
        rw [prefList_eq_getElem ha]; simp only [rawTruncateAsymm, List.getElem_map,
          List.getElem_range]; exact List.filter_sublist
      have hsub_b : ((rawTruncateAsymm rawTruncateCounterexample 3).prefList b).Sublist
          (rawTruncateCounterexample.prefList b) := by
        rw [prefList_eq_getElem hb]; simp only [rawTruncateAsymm, List.getElem_map,
          List.getElem_range]; exact List.filter_sublist
      have hsub_sa : ((truncateAtRegret rawTruncateCounterexample
          rawTruncateCounterexample 3).prefList a).Sublist
          (rawTruncateCounterexample.prefList a) :=
        (truncateAtRegret_isSubTable (I := rawTruncateCounterexample) hwf 3).2.1 a ha_I
      have hsub_sb : ((truncateAtRegret rawTruncateCounterexample
          rawTruncateCounterexample 3).prefList b).Sublist
          (rawTruncateCounterexample.prefList b) :=
        (truncateAtRegret_isSubTable (I := rawTruncateCounterexample) hwf 3).2.1 b hb_I
      have hlift : ∀ {u v : ℕ}, (hu : u < rawTruncateCounterexample.numAgents) →
          v ∈ (truncateAtRegret rawTruncateCounterexample rawTruncateCounterexample 3).prefList u →
          ((rawTruncateAsymm rawTruncateCounterexample 3).prefList u).Sublist
            (rawTruncateCounterexample.prefList u) →
          ((truncateAtRegret rawTruncateCounterexample
              rawTruncateCounterexample 3).prefList u).Sublist
            (rawTruncateCounterexample.prefList u) →
          (rawTruncateAsymm rawTruncateCounterexample 3).PrefersOpt u v
            (rawTruncateBadMatching.ofPartner u) →
          (truncateAtRegret rawTruncateCounterexample rawTruncateCounterexample 3).PrefersOpt u v
            (rawTruncateBadMatching.ofPartner u) := by
        intro u v hu hv_s hsub1 hsub2 hpo
        cases hm : rawTruncateBadMatching.ofPartner u with
        | none => exact ⟨hv_s, trivial⟩
        | some w =>
          rw [hm] at hpo
          have hw_s : w ∈ (truncateAtRegret rawTruncateCounterexample
              rawTruncateCounterexample 3).prefList u :=
            (hstab_sym.1.acceptable hm).mem_left
          have hpref_I := (prefers_of_sublist (hwf.1 u hu) hsub1 hpo.2.1 hpo.2.2.1).mp hpo.2.2.2
          exact ⟨hv_s, hv_s, hw_s,
            (prefers_of_sublist (hwf.1 u hu) hsub2 hv_s hw_s).mpr hpref_I⟩
      exact hstab_sym.not_blockingPair ⟨hbp.1, ⟨⟨ha_I, hmem_sa⟩, ⟨hb_I, hmem_sb⟩⟩,
        hlift ha_I hmem_sa hsub_a hsub_sa hbp.2.2.1,
        hlift hb_I hmem_sb hsub_b hsub_sb hbp.2.2.2⟩
  refine ⟨hwf, ⟨rawTruncateUniqMatching, rawTruncateUniqMatching_isStable⟩, hR, ?_, ?_, ?_,
    hnot_stab, fun h => hnot_stab h.1⟩
  · rwa [hR]
  · rwa [hR]
  · rwa [hR]

/-! ### General 2-approximation for U-shaped Optimal SRI (`main.tex:860-870`) -/

/-- General Teo–Sethuraman 2-approximation algorithm for Optimal SRI under U-shaped costs
bounded by `C`: solves the doubled-bipartite min-cost stable matching via `minCostBipStable`,
clamps `J` to the self-symmetric interval `[μ ∧ μᵀ, μ ∨ μᵀ]`, and runs Irving's algorithm. -/
@[expose] def uShapedTwoApprox (J : SRIInstance) (c : List (List ℕ)) (C : ℕ) :
    Option SRIMatching :=
  match minCostBipStable J c C with
  | none => none
  | some μ => irving (clampInstance J μ)

private theorem list_sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem weightedCost_eq_finset_sum (I : SRIInstance) (c : ℕ → ℕ → ℕ) (M : SRIMatching) :
    I.weightedCost c M = ∑ a ∈ Finset.range I.numAgents,
      match M.ofPartner a with | some b => c a b | none => 0 := by
  unfold weightedCost
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc a => match M.ofPartner a with | some b => acc + c a b | none => acc) init =
        init + (l.map fun a => match M.ofPartner a with | some b => c a b | none => 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      cases M.ofPartner x <;> simp only <;> omega
  exact (hgen (List.range I.numAgents) 0).trans (by rw [Nat.zero_add, list_sum_range_eq_finset_sum])

/-- Symmetrized bipartite cost splits into the sum of direct costs along `μ` plus direct costs
along `μᵀ`. -/
theorem bipCost_eq_sum_add_transpose {J : SRIInstance} {c : List (List ℕ)} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hM : IsBipMatching J μ) :
    bipCost J c μ = ∑ i ∈ Finset.range J.numAgents,
      ((match μ.getD i none with | none => 0 | some a => (c.getD i []).getD a 0) +
       (match (bipTranspose J.numAgents μ).getD i none with
        | none => 0 | some b => (c.getD i []).getD b 0)) := by
  rw [bipCost_eq_finset_sum, Finset.sum_add_distrib]
  have hsplit : (∑ p ∈ Finset.range J.numAgents,
      match μ.getD p none with
      | none => 0
      | some r => (c.getD p []).getD r 0 + (c.getD r []).getD p 0) =
      (∑ p ∈ Finset.range J.numAgents,
        match μ.getD p none with | none => 0 | some r => (c.getD p []).getD r 0) +
      (∑ p ∈ Finset.range J.numAgents,
        match μ.getD p none with | none => 0 | some r => (c.getD r []).getD p 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases μ.getD p none <;> simp
  refine hsplit.trans ?_
  congr 1
  let A : Finset ℕ := (Finset.range J.numAgents).filter fun i => J.prefList i ≠ []
  have hzero1 : ∀ p ∈ Finset.range J.numAgents, p ∉ A →
      (match μ.getD p none with | none => 0 | some r => (c.getD r []).getD p 0) = 0 := by
    intro p hp hpA
    have hp_lt := Finset.mem_range.mp hp
    have hemp : J.prefList p = [] := by
      by_contra hne; exact hpA (Finset.mem_filter.mpr ⟨hp, hne⟩)
    rw [(hM.2.1 p hp_lt).1 hemp]
  have hzero2 : ∀ r ∈ Finset.range J.numAgents, r ∉ A →
      (match (bipTranspose J.numAgents μ).getD r none with
        | none => 0 | some p => (c.getD r []).getD p 0) = 0 := by
    intro r hr hrA
    have hr_lt := Finset.mem_range.mp hr
    have hemp : J.prefList r = [] := by
      by_contra hne; exact hrA (Finset.mem_filter.mpr ⟨hr, hne⟩)
    rw [((hM.transpose hwf).2.1 r hr_lt).1 hemp]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero1,
      ← Finset.sum_subset (Finset.filter_subset _ _) hzero2]
  refine Finset.sum_nbij (fun p => (μ.getD p none).getD 0) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨r, hr_in, hEq⟩ := (hM.2.1 p hp.1).2 hp.2
    have hr_lt := (hwf.2.1 p hp.1 r hr_in).1
    have hp_in_r := (hwf.2.2 p hp.1 r hr_lt).mp hr_in
    rw [hEq, Option.getD_some]
    exact ⟨hr_lt, List.ne_nil_of_mem hp_in_r⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨r₁, _, e1⟩ := (hM.2.1 p₁ hp₁.1).2 hp₁.2
    obtain ⟨r₂, _, e2⟩ := (hM.2.1 p₂ hp₂.1).2 hp₂.2
    dsimp only at hEq
    rw [e1, e2, Option.getD_some, Option.getD_some] at hEq
    exact hM.2.2 p₁ hp₁.1 p₂ hp₂.1 r₂ (hEq ▸ e1) e2
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨p, hp_lt, hEq⟩ := hM.surj_on_nonempty hwf hr.1 hr.2
    have hp_ne : J.prefList p ≠ [] := List.ne_nil_of_mem (hM.mem_pref_of_eq_some hp_lt hEq)
    refine ⟨p, ?_, by dsimp only; rw [hEq]; rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp_lt, hp_ne⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨r, hr_in, hEq⟩ := (hM.2.1 p hp.1).2 hp.2
    have hr_lt := (hwf.2.1 p hp.1 r hr_in).1
    have htr : (bipTranspose J.numAgents μ).getD r none = some p := by
      rw [bipTranspose_getD μ hr_lt]
      exact (bipInv_eq_some_iff hM).mpr ⟨hp.1, hEq⟩
    rw [hEq, Option.getD_some, htr]

/-- On a symmetric stable matching `M` whose matched set equals `{i | J.prefList i ≠ []}`, the
symmetrized bipartite cost equals `2 * weightedCost J cFn M`. -/
theorem bipCost_of_symm {J : SRIInstance} {c : List (List ℕ)} {M : SRIMatching}
    (hwf : J.IsWellFormed) (hM : J.IsStable M)
    (hfull : ∀ i < J.numAgents, (M.ofPartner i).isSome ↔ J.prefList i ≠ []) :
    bipCost J c M.partner =
      2 * J.weightedCost (fun i j => (c.getD i []).getD j 0) M := by
  obtain ⟨hS, htr⟩ := isBipStable_of_isStable hwf hM hfull
  rw [bipCost_eq_sum_add_transpose hwf hS.1, htr, weightedCost_eq_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (match M.ofPartner i with | none => 0 | some a => (c.getD i []).getD a 0) +
      (match M.ofPartner i with | none => 0 | some b => (c.getD i []).getD b 0) = _
  cases M.ofPartner i <;> simp; omega

private theorem uShaped_le_max {J : SRIInstance} {cFn : ℕ → ℕ → ℕ}
    (hU : J.IsUShaped cFn) {i lo m hi : ℕ} (hi_lt : i < J.numAgents)
    (hlo_in : lo ∈ J.prefList i) (hm_in : m ∈ J.prefList i) (hhi_in : hi ∈ J.prefList i)
    (hlo_le : J.rank i lo ≤ J.rank i m) (hm_le : J.rank i m ≤ J.rank i hi) :
    cFn i m ≤ cFn i lo + cFn i hi := by
  obtain ⟨k, _, hdec, hinc⟩ := hU i hi_lt
  have h1 : (J.prefList i).idxOf lo < (J.prefList i).length := List.idxOf_lt_length_of_mem hlo_in
  have h2 : (J.prefList i).idxOf m < (J.prefList i).length := List.idxOf_lt_length_of_mem hm_in
  have h3 : (J.prefList i).idxOf hi < (J.prefList i).length := List.idxOf_lt_length_of_mem hhi_in
  have hidx_lo : (J.prefList i).idxOf lo ≤ (J.prefList i).idxOf m := by
    unfold rank at hlo_le; simp only [hlo_in, hm_in, ↓reduceIte] at hlo_le; omega
  have hidx_hi : (J.prefList i).idxOf m ≤ (J.prefList i).idxOf hi := by
    unfold rank at hm_le; simp only [hm_in, hhi_in, ↓reduceIte] at hm_le; omega
  have hget_lo : (J.prefList i)[(J.prefList i).idxOf lo] = lo := List.getElem_idxOf h1
  have hget_m : (J.prefList i)[(J.prefList i).idxOf m] = m := List.getElem_idxOf h2
  have hget_hi : (J.prefList i)[(J.prefList i).idxOf hi] = hi := List.getElem_idxOf h3
  by_cases hmk : (J.prefList i).idxOf m ≤ k
  · have h := hdec _ _ h1 h2 hidx_lo hmk
    rw [hget_lo, hget_m] at h; omega
  · have h := hinc _ _ h2 h3 (by omega) hidx_hi
    rw [hget_m, hget_hi] at h; omega

/-- **Teo–Sethuraman 2-approximation guarantee for U-shaped Optimal SRI (`main.tex:860-870`)**:
whenever `J` is well-formed, admits a stable matching matching every agent with a non-empty
preference list, and `c` is a U-shaped cost matrix bounded by `C`, `uShapedTwoApprox J c C`
returns a stable matching `M` whose weighted cost is at most `2` times the optimum. -/
theorem uShapedTwoApprox_spec {J : SRIInstance} {c : List (List ℕ)} {C : ℕ}
    (hwf : J.IsWellFormed) (hC : ∀ i j, (c.getD i []).getD j 0 ≤ C)
    (hU : J.IsUShaped (fun i j => (c.getD i []).getD j 0))
    {M₀ : SRIMatching} (hM₀ : J.IsStable M₀)
    (hfull : ∀ i < J.numAgents, (M₀.ofPartner i).isSome ↔ J.prefList i ≠ []) :
    ∃ M, uShapedTwoApprox J c C = some M ∧ J.IsStable M ∧
      ∀ M', J.IsStable M' →
        J.weightedCost (fun i j => (c.getD i []).getD j 0) M ≤
          2 * J.weightedCost (fun i j => (c.getD i []).getD j 0) M' := by
  have hex_bip : ∃ ν, IsBipStable J ν := ⟨M₀.partner, (isBipStable_of_isStable hwf hM₀ hfull).1⟩
  obtain ⟨μ, hmin_eq, hμ_stab, hμ_opt⟩ := minCostBipStable_spec hwf hC hex_bip
  obtain ⟨Mc, hMc_stab, _⟩ := clampInstance_admits hwf hμ_stab hM₀ hfull
  obtain ⟨M, hirv_eq, hM_clamp⟩ := irving_complete (clampInstance_isWellFormed hwf μ) ⟨Mc, hMc_stab⟩
  obtain ⟨hM_stab, hM_full, hM_range⟩ :=
    isStable_of_clampInstance_isStable hwf hμ_stab hM₀ hfull hM_clamp
  have hout : uShapedTwoApprox J c C = some M := by
    unfold uShapedTwoApprox; rw [hmin_eq]; dsimp only; exact hirv_eq
  refine ⟨M, hout, hM_stab, fun M' hM' => ?_⟩
  have hM'_full : ∀ i < J.numAgents, (M'.ofPartner i).isSome ↔ J.prefList i ≠ [] := by
    intro i hi
    rw [← hfull i hi]
    have hEq := matchedSet_eq_of_isStable hM' hM₀
    constructor
    · intro h
      have hm := mem_matchedSet_iff.mpr ⟨hi, Option.isSome_iff_exists.mp h⟩
      rw [hEq, mem_matchedSet_iff] at hm
      exact Option.isSome_iff_exists.mpr hm.2
    · intro h
      have hm := mem_matchedSet_iff.mpr ⟨hi, Option.isSome_iff_exists.mp h⟩
      rw [← hEq, mem_matchedSet_iff] at hm
      exact Option.isSome_iff_exists.mpr hm.2
  have hM_le_bip : J.weightedCost (fun i j => (c.getD i []).getD j 0) M ≤ bipCost J c μ := by
    rw [weightedCost_eq_finset_sum, bipCost_eq_sum_add_transpose hwf hμ_stab.1]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    by_cases hemp : J.prefList i = []
    · have hnone : M.ofPartner i = none := by
        cases h : M.ofPartner i with
        | none => rfl
        | some _ => exact absurd hemp ((hM_full i hi_lt).mp (by simp [h]))
      rw [hnone]; exact Nat.zero_le _
    · obtain ⟨lo, hi_p, m, hlo, hhi, hm, hlo_le, hm_le⟩ := hM_range i hi_lt hemp
      obtain ⟨a, ha_in, ha⟩ := (hμ_stab.1.2.1 i hi_lt).2 hemp
      obtain ⟨b, hb_in, hb⟩ := ((hμ_stab.transpose hwf).1.2.1 i hi_lt).2 hemp
      rw [bipMeet_getD hi_lt, ha, hb] at hlo
      rw [bipJoin_getD hi_lt, ha, hb] at hhi
      have hlo_eq := Option.some.inj hlo
      have hhi_eq := Option.some.inj hhi
      have hm_in : m ∈ J.prefList i := (hM_stab.1.acceptable hm).mem_left
      have hlo_in : lo ∈ J.prefList i := by
        split_ifs at hlo_eq <;> subst hlo_eq <;> assumption
      have hhi_in : hi_p ∈ J.prefList i := by
        split_ifs at hhi_eq <;> subst hhi_eq <;> assumption
      have hu := uShaped_le_max hU hi_lt hlo_in hm_in hhi_in hlo_le hm_le
      rw [hm, ha, hb]
      dsimp only at hu ⊢
      split_ifs at hlo_eq hhi_eq <;> subst hlo_eq <;> subst hhi_eq <;> omega
  have hbip_le : bipCost J c μ ≤ bipCost J c M'.partner :=
    hμ_opt M'.partner (isBipStable_of_isStable hwf hM' hM'_full).1
  rw [bipCost_of_symm hwf hM' hM'_full] at hbip_le
  exact hM_le_bip.trans hbip_le

/-! ### Theorem 9: 2-Approximation for LC-SRI (`main.tex:853-884`) -/

/-- The `{0, 1}` cost matrix charging `1` to `(i, j)` iff `j` is `i`'s `R`-th choice in `I`
(`main.tex:871-877`). -/
@[expose] def lcCostMat (I : SRIInstance) (R : ℕ) : List (List ℕ) :=
  (List.range I.numAgents).map fun i =>
    (List.range I.numAgents).map fun j =>
      if I.rank i j == R then 1 else 0

/-- **Theorem 9 algorithm (`lcSriTwoApprox`)**: given an SRI instance `I`, verifies well-formedness
and existence of a stable matching via `irving`, constructs the exact minimum-regret sub-instance
`J = minRegretInstance I` and minimum regret `R = computeMinRegret I`, and runs the
Teo–Sethuraman U-shaped 2-approximation with cost `lcCostMat I R`. -/
@[expose] def lcSriTwoApprox (I : SRIInstance) : Option SRIMatching :=
  if isWellFormedBool I && (irving I).isSome then
    let J := minRegretInstance I
    let R := computeMinRegret I
    uShapedTwoApprox J (lcCostMat I R) 1
  else none

private theorem lcCostMat_entry {I : SRIInstance} {R i j : ℕ}
    (hi : i < I.numAgents) (hj : j < I.numAgents) :
    ((lcCostMat I R).getD i []).getD j 0 = if I.rank i j = R then 1 else 0 := by
  have hrow : (lcCostMat I R).getD i [] =
      (List.range I.numAgents).map fun j => if I.rank i j == R then 1 else 0 := by
    unfold lcCostMat
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  by_cases h : I.rank i j = R <;> simp [h]

private theorem lcCostMat_le_one (I : SRIInstance) (R i j : ℕ) :
    ((lcCostMat I R).getD i []).getD j 0 ≤ 1 := by
  by_cases hi : i < I.numAgents
  · by_cases hj : j < I.numAgents
    · rw [lcCostMat_entry hi hj]; split_ifs <;> omega
    · have hrow : (lcCostMat I R).getD i [] =
          (List.range I.numAgents).map fun j => if I.rank i j == R then 1 else 0 := by
        unfold lcCostMat
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      rw [hrow, List.getD_eq_default _ _ (by simp; omega)]
      exact Nat.zero_le _
  · have hrow : (lcCostMat I R).getD i [] = [] := by
      unfold lcCostMat; rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [hrow]; simp

private theorem sublist_idxOf_le_of_nodup {l₁ l₂ : List ℕ}
    (hnd : l₂.Nodup) (hsub : l₁.Sublist l₂) {a b : ℕ}
    (ha : a < l₁.length) (hb : b < l₁.length) (hab : a ≤ b) :
    l₂.idxOf l₁[a] ≤ l₂.idxOf l₁[b] := by
  induction hsub generalizing a b with
  | slnil => simp at ha
  | cons x hs ih =>
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hnea : x ≠ _ := fun h => hx_not (hs.subset (h ▸ List.getElem_mem ha))
    have hneb : x ≠ _ := fun h => hx_not (hs.subset (h ▸ List.getElem_mem hb))
    rw [List.idxOf_cons_ne _ (by simp [hnea]), List.idxOf_cons_ne _ (by simp [hneb])]
    exact Nat.add_le_add_right (ih hnd' ha hb hab) 1
  | cons_cons x hs ih =>
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    cases a with
    | zero => simp [List.idxOf_cons_self]
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have ha' : a' < _ := Nat.lt_of_succ_lt_succ ha
        have hb' : b' < _ := Nat.lt_of_succ_lt_succ hb
        have hnea : x ≠ _ := fun h => hx_not (hs.subset (h ▸ List.getElem_mem ha'))
        have hneb : x ≠ _ := fun h => hx_not (hs.subset (h ▸ List.getElem_mem hb'))
        simp only [List.getElem_cons_succ]
        rw [List.idxOf_cons_ne _ (by simp [hnea]), List.idxOf_cons_ne _ (by simp [hneb])]
        exact Nat.add_le_add_right (ih hnd' ha' hb' (Nat.le_of_succ_le_succ hab)) 1

/-- `lcCostMat I I.minRegret` is U-shaped on `minRegretInstance I` (`main.tex:879-882`). -/
theorem lcCostMat_isUShaped_minRegretInstance {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) :
    (minRegretInstance I).IsUShaped
      (fun i j => ((lcCostMat I I.minRegret).getD i []).getD j 0) := by
  obtain ⟨M₀, hirv0, _⟩ := irving_complete hwf hadm
  have hR_eq : computeMinRegret I = I.minRegret := computeMinRegret_eq hwf hadm
  rw [minRegretInstance_eq_of_irving hirv0, hR_eq]
  set Ic := cleanUnmatched I M₀
  set J := truncateAtRegret I Ic I.minRegret
  have hsub_Ic := cleanUnmatched_isSubTable hwf M₀
  have hsub_J := truncateAtRegret_isSubTable (I := I) (hsub_Ic.isWellFormed hwf) I.minRegret
  intro i hi
  have hi_I : i < I.numAgents := by
    rwa [truncateAtRegret_numAgents, cleanUnmatched_numAgents] at hi
  refine ⟨0, Nat.zero_le _, fun a b ha hb hab hbk => ?_, fun a b ha hb _ hab => ?_⟩
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; exact le_rfl
  · have hsub_i : (J.prefList i).Sublist (I.prefList i) :=
      (hsub_J.2.1 i (cleanUnmatched_numAgents I M₀ ▸ hi_I)).trans (hsub_Ic.2.1 i hi_I)
    have hma_J : (J.prefList i)[a] ∈ J.prefList i := List.getElem_mem ha
    have hmb_J : (J.prefList i)[b] ∈ J.prefList i := List.getElem_mem hb
    have hma_I : (J.prefList i)[a] ∈ I.prefList i := hsub_i.subset hma_J
    have hmb_I : (J.prefList i)[b] ∈ I.prefList i := hsub_i.subset hmb_J
    have hta := (hwf.2.1 i hi_I _ hma_I).1
    have htb := (hwf.2.1 i hi_I _ hmb_I).1
    dsimp only
    rw [lcCostMat_entry hi_I hta, lcCostMat_entry hi_I htb]
    have hle_R : I.rank i (J.prefList i)[b] ≤ I.minRegret :=
      ((mem_truncateAtRegret_iff (cleanUnmatched_numAgents I M₀ ▸ hi_I)).mp hmb_J).2.1
    have hidx_le : (I.prefList i).idxOf (J.prefList i)[a] ≤
        (I.prefList i).idxOf (J.prefList i)[b] :=
      sublist_idxOf_le_of_nodup (hwf.1 i hi_I) hsub_i ha hb hab
    have hrk_le : I.rank i (J.prefList i)[a] ≤ I.rank i (J.prefList i)[b] := by
      unfold rank; simp only [hma_I, hmb_I, ↓reduceIte]; omega
    split_ifs <;> omega

/-- Weighted cost under `lcCostMat I R` equals `I.countRank M R` (`main.tex:883`). -/
theorem weightedCost_lcCostMat_eq_countRank {I J : SRIInstance} {R : ℕ} {M : SRIMatching}
    (hnum : J.numAgents = I.numAgents) (hM : I.IsMatching M) :
    J.weightedCost (fun i j => ((lcCostMat I R).getD i []).getD j 0) M = I.countRank M R := by
  rw [weightedCost_eq_finset_sum, hnum]
  unfold countRank
  have hcount : ∀ (l : List ℕ) (p : ℕ → Bool),
      l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases p x <;> simp; omega
  rw [hcount, list_sum_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_lt := Finset.mem_range.mp ha
  cases hm : M.ofPartner a with
  | none => simp
  | some b =>
    have hb_lt := (hM.acceptable hm).lt_right
    dsimp only
    rw [lcCostMat_entry ha_lt hb_lt]
    by_cases hr : I.rank a b = R <;> simp [hr]

/-- **Theorem 9 (`main.tex:853-884`)**: `lcSriTwoApprox` is a 2-approximation algorithm for LC-SRI.
Whenever `I` is well-formed and admits a stable matching, `lcSriTwoApprox I` returns a
minimum-regret stable matching `M` whose number of `R`-th choices (`R = I.minRegret`) is at most
twice that of any minimum-regret stable matching `M'`. -/
theorem lcSriTwoApprox_spec {I : SRIInstance} (hwf : I.IsWellFormed)
    (hadm : I.AdmitsStableMatching) :
    ∃ M, lcSriTwoApprox I = some M ∧ I.IsMinRegret M ∧
      ∀ M', I.IsMinRegret M' →
        I.countRank M I.minRegret ≤ 2 * I.countRank M' I.minRegret := by
  obtain ⟨M₀, hirv0, hM₀⟩ := irving_complete hwf hadm
  obtain ⟨M_opt, _, hopt⟩ := minRegretMatching_complete hwf hadm
  have hR_eq : computeMinRegret I = I.minRegret := computeMinRegret_eq hwf hadm
  set J := minRegretInstance I
  have hJ_eq : J = truncateAtRegret I (cleanUnmatched I M₀) I.minRegret := by
    rw [show J = minRegretInstance I from rfl, minRegretInstance_eq_of_irving hirv0, hR_eq]
  have hIc_wf := (cleanUnmatched_isSubTable hwf M₀).isWellFormed hwf
  have hJ_wf : J.IsWellFormed := by
    rw [hJ_eq]; exact (truncateAtRegret_isSubTable (I := I) hIc_wf I.minRegret).isWellFormed hIc_wf
  have hJ_num : J.numAgents = I.numAgents := by
    rw [hJ_eq, truncateAtRegret_numAgents, cleanUnmatched_numAgents]
  have hopt_J : J.IsStable M_opt := (minRegretInstance_isStable_iff hwf hadm M_opt).mpr hopt
  have hfull : ∀ i < J.numAgents, (M_opt.ofPartner i).isSome ↔ J.prefList i ≠ [] := by
    intro i hi
    have hi_I : i < I.numAgents := hJ_num ▸ hi
    constructor
    · intro hs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      exact List.ne_nil_of_mem (hopt_J.1.acceptable hb).mem_left
    · intro hne
      obtain ⟨b, hb_in⟩ := List.exists_mem_of_ne_nil _ hne
      rw [hJ_eq] at hb_in
      have hb_Ic := ((mem_truncateAtRegret_iff (cleanUnmatched_numAgents I M₀ ▸ hi_I)).mp hb_in).1
      have hi_M0 := ((mem_cleanUnmatched_iff hi_I).mp hb_Ic).1
      have hEq := matchedSet_eq_of_isStable hopt.1 hM₀
      have hm := mem_matchedSet_iff.mpr ⟨hi_I, Option.isSome_iff_exists.mp hi_M0⟩
      rw [← hEq, mem_matchedSet_iff] at hm
      exact Option.isSome_iff_exists.mpr hm.2
  have hU := lcCostMat_isUShaped_minRegretInstance hwf hadm
  obtain ⟨M, happrox_eq, hM_J, hM_bound⟩ :=
    uShapedTwoApprox_spec hJ_wf (lcCostMat_le_one I I.minRegret) hU hopt_J hfull
  have hM_min : I.IsMinRegret M := (minRegretInstance_isStable_iff hwf hadm M).mp hM_J
  have hout : lcSriTwoApprox I = some M := by
    unfold lcSriTwoApprox
    rw [(isWellFormedBool_eq_true_iff I).mpr hwf, hirv0, hR_eq]
    simpa only [Option.isSome_some, Bool.and_self, ↓reduceIte] using happrox_eq
  refine ⟨M, hout, hM_min, fun M' hM' => ?_⟩
  have hM'_J : J.IsStable M' := (minRegretInstance_isStable_iff hwf hadm M').mpr hM'
  have hbound := hM_bound M' hM'_J
  rwa [weightedCost_lcCostMat_eq_countRank hJ_num hM_min.1.1,
    weightedCost_lcCostMat_eq_countRank hJ_num hM'.1.1] at hbound

/-- On well-formed instances with no stable matching, `lcSriTwoApprox` returns `none`. -/
theorem lcSriTwoApprox_eq_none_of_not_admits {I : SRIInstance} (hwf : I.IsWellFormed)
    (hno : ¬ I.AdmitsStableMatching) : lcSriTwoApprox I = none := by
  have hirv_none : irving I = none := by
    cases h : irving I with
    | none => rfl
    | some M => exact absurd ⟨M, irving_sound hwf h⟩ hno
  unfold lcSriTwoApprox
  simp [hirv_none]

/-! ### Polynomial-time Turing-machine certificates for Section 4.2 -/

private theorem poly_congr_2a {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-- **Polynomial-time certificate for `uShapedTwoApprox` with unary cost bound `C`**. -/
@[fun_prop]
theorem computableInPolyTime_uShapedTwoApprox_unary :
    ComputableInPolyTime
      (fun x : (SRIInstance × List (List ℕ)) × ℕ => uShapedTwoApprox x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance (encList (encList encNat))) encUnary)
      (encOption encSRIMatching) := by
  let E0 := encPair encSRIInstance (encList (encList encNat))
  let E := encPair E0 encUnary
  have hJ : ComputableInPolyTime (fun x : (SRIInstance × List (List ℕ)) × ℕ => x.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance (encList (encList encNat))).comp
      (ComputableInPolyTime.fst E0 encUnary)
  have hbody : ComputableInPolyTime
      (fun q : ((SRIInstance × List (List ℕ)) × ℕ) × List (Option ℕ) =>
        irving (clampInstance q.1.1.1 q.2))
      (encPair E (encList (encOption encNat))) (encOption encSRIMatching) :=
    poly_congr_2a (computableInPolyTime_irving.comp
      (computableInPolyTime_clampInstance.comp
        ((hJ.comp (ComputableInPolyTime.fst E (encList (encOption encNat)))).prod
          (ComputableInPolyTime.snd E (encList (encOption encNat)))))) fun _ => rfl
  have hnone : ComputableInPolyTime
      (fun _ : (SRIInstance × List (List ℕ)) × ℕ => (none : Option SRIMatching))
      E (encOption encSRIMatching) := ComputableInPolyTime.const none
  exact poly_congr_2a (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : (SRIInstance × List (List ℕ)) × ℕ) (μ : List (Option ℕ)) =>
        irving (clampInstance x.1.1 μ))
      computableInPolyTime_minCostBipStable_unary hnone hbody)
    fun x => by
      unfold uShapedTwoApprox
      generalize minCostBipStable x.1.1 x.1.2 x.2 = opt
      cases opt <;> rfl

/-- **Polynomial-time certificate for `uShapedTwoApprox` with any fixed cost upper bound `C`**. -/
@[fun_prop]
theorem computableInPolyTime_uShapedTwoApprox (C : ℕ) :
    ComputableInPolyTime
      (fun x : SRIInstance × List (List ℕ) => uShapedTwoApprox x.1 x.2 C)
      (encPair encSRIInstance (encList (encList encNat))) (encOption encSRIMatching) :=
  computableInPolyTime_uShapedTwoApprox_unary.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const C))

/-- **Polynomial-time certificate for `lcCostMat`**. -/
@[fun_prop]
theorem computableInPolyTime_lcCostMat :
    ComputableInPolyTime (fun x : SRIInstance × ℕ => lcCostMat x.1 x.2)
      (encPair encSRIInstance encNat) (encList (encList encNat)) := by
  unfold lcCostMat
  let E := encPair encSRIInstance encNat
  have hI : ComputableInPolyTime (fun x : SRIInstance × ℕ => x.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hR : ComputableInPolyTime (fun x : SRIInstance × ℕ => x.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hn := computableInPolyTime_numAgents.comp hI
  have hr := ComputableInPolyTime.range.comp hn
  have hrow : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × ℕ =>
        (List.range q.1.1.numAgents).map fun j =>
          if q.1.1.rank q.2 j == q.1.2 then 1 else 0)
      (encPair E encUnary) (encList encNat) := by
    let Q := encPair E encUnary
    have hcell : ComputableInPolyTime
        (fun w : ((SRIInstance × ℕ) × ℕ) × ℕ =>
          if w.1.1.1.rank w.1.2 w.2 == w.1.1.2 then 1 else 0)
        (encPair Q encUnary) encNat := by
      have hIw := (hI.comp (ComputableInPolyTime.fst E encUnary)).comp
        (ComputableInPolyTime.fst Q encUnary)
      have hRw := (hR.comp (ComputableInPolyTime.fst E encUnary)).comp
        (ComputableInPolyTime.fst Q encUnary)
      have hi_b := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst Q encUnary))
      have hj_b := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd Q encUnary)
      have hrk := computableInPolyTime_rank_binary.comp ((hIw.prod hi_b).prod hj_b)
      exact poly_congr_2a (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hrk hRw)
          (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)) fun w => by
        dsimp only [Function.comp_def]
        by_cases h : w.1.1.1.rank w.1.2 w.2 = w.1.1.2 <;> simp [h]
    exact ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
      (hr.comp (ComputableInPolyTime.fst E encUnary))
  exact ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hr

/-- **Theorem 9 polynomial-time certificate**: `lcSriTwoApprox` is computable in polynomial time
on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_lcSriTwoApprox :
    ComputableInPolyTime lcSriTwoApprox encSRIInstance (encOption encSRIMatching) := by
  unfold lcSriTwoApprox
  have hcond := ComputableInPolyTime.bool_and'
    computableInPolyTime_isWellFormedBool
    (ComputableInPolyTime.optionIsSome computableInPolyTime_irving)
  have hJ := computableInPolyTime_minRegretInstance
  have hc := computableInPolyTime_lcCostMat.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_computeMinRegret)
  have hthen := (computableInPolyTime_uShapedTwoApprox 1).comp (hJ.prod hc)
  exact ComputableInPolyTime.ite' hcond hthen (ComputableInPolyTime.const none)

end Papers.arxiv_2110_02555
