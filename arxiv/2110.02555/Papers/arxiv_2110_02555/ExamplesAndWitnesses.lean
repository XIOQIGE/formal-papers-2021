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

public import Papers.arxiv_2110_02555.Defs
public import Papers.arxiv_2110_02555.IPCPModels
public import Papers.arxiv_2110_02555.SubcubicVertexCover
public import Papers.arxiv_2110_02555.TwoApproxLCSRI
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Papers.arxiv_2110_02555.Irving

/-!
# Table 1, Appendix A Examples, and Unconditional Non-Vacuity Witnesses

Formalizes Table 1 (`main.tex:71-84`), Appendix A Tables 8–11 (`main.tex:1362-1440`), and
unconditional non-degenerate joint non-vacuity witnesses for the main structures and theorems.

## Main results

* `galeShapleyNoStable_isSR`, `galeShapleyNoStable_not_admits`: Table 1 (`main.tex:71-84`).
* `appA_stable_classification`, `appA_profiles`, `appA_costs`, `appA_isEgalitarian_iff`,
  `appA_isFirstChoiceMaximal_iff`, `appA_isRankMaximal_iff`, `appA_isMinRegret_iff`,
  `appA_isGenerous_iff`: Appendix A Tables 8–11.
* `witness_cubicVertexCover`, `witness_theorem9_and_models`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### Table 1: Gale–Shapley SR instance with no stable matching (`main.tex:71-84`) -/

/-- Gale–Shapley 4-agent SR instance (`main.tex:71-81`) parameterized by agent `a₄`'s arbitrary
preference list `p4` over `{0, 1, 2}`. -/
@[expose] def galeShapleyNoStable (p4 : List ℕ) : SRIInstance :=
  ⟨[[1, 2, 3], [2, 0, 3], [0, 1, 3], p4]⟩

/-- Concrete default instantiation of Table 1 with `a₄ : a₁, a₂, a₃`. -/
@[expose] def galeShapleyNoStableDefault : SRIInstance :=
  galeShapleyNoStable [0, 1, 2]

theorem galeShapleyNoStable_isSR {p4 : List ℕ} (hp4 : p4.Perm [0, 1, 2]) :
    (galeShapleyNoStable p4).IsSR := by
  have hmem : ∀ x, x ∈ p4 ↔ x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
    rw [hp4.mem_iff]; simp
  have hnd : p4.Nodup := hp4.nodup_iff.mpr (by decide)
  have hwf : (galeShapleyNoStable p4).IsWellFormed := by
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · change i < 4 at hi
      interval_cases i
      · simp [galeShapleyNoStable, prefList]
      · simp [galeShapleyNoStable, prefList]
      · simp [galeShapleyNoStable, prefList]
      · exact hnd
    · change i < 4 at hi
      interval_cases i
      · change j ∈ [1, 2, 3] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> simp [galeShapleyNoStable, numAgents]
      · change j ∈ [2, 0, 3] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> simp [galeShapleyNoStable, numAgents]
      · change j ∈ [0, 1, 3] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> simp [galeShapleyNoStable, numAgents]
      · change j ∈ p4 at hj
        rcases (hmem j).mp hj with rfl | rfl | rfl <;> simp [galeShapleyNoStable, numAgents]
    · change i < 4 at hi; change j < 4 at hj
      interval_cases i <;> interval_cases j <;> simp [galeShapleyNoStable, prefList, hmem]
  refine ⟨hwf, fun i hi j hj hne => ?_⟩
  change i < 4 at hi; change j < 4 at hj
  interval_cases i <;> interval_cases j <;> simp_all [galeShapleyNoStable, prefList]

/-- **Table 1 (`main.tex:71-84`)**: `galeShapleyNoStable p4` admits no stable matching for any
preference list `p4` containing `0, 1, 2`. -/
theorem galeShapleyNoStable_not_admits {p4 : List ℕ}
    (h0 : 0 ∈ p4) (h1 : 1 ∈ p4) (h2 : 2 ∈ p4) :
    ¬ (galeShapleyNoStable p4).AdmitsStableMatching := by
  rintro ⟨M, hM⟩
  set I := galeShapleyNoStable p4
  have hnum : I.numAgents = 4 := rfl
  have hp0 : I.prefList 0 = [1, 2, 3] := rfl
  have hp1 : I.prefList 1 = [2, 0, 3] := rfl
  have hp2 : I.prefList 2 = [0, 1, 3] := rfl
  have hp3 : I.prefList 3 = p4 := rfl
  have hacc01 : I.Acceptable 0 1 := ⟨⟨by omega, by simp [hp0]⟩, ⟨by omega, by simp [hp1]⟩⟩
  have hacc12 : I.Acceptable 1 2 := ⟨⟨by omega, by simp [hp1]⟩, ⟨by omega, by simp [hp2]⟩⟩
  have hacc20 : I.Acceptable 2 0 := ⟨⟨by omega, by simp [hp2]⟩, ⟨by omega, by simp [hp0]⟩⟩
  have hacc03 : I.Acceptable 0 3 := ⟨⟨by omega, by simp [hp0]⟩, ⟨by omega, by simpa [hp3] using h0⟩⟩
  have hacc13 : I.Acceptable 1 3 := ⟨⟨by omega, by simp [hp1]⟩, ⟨by omega, by simpa [hp3] using h1⟩⟩
  have hacc23 : I.Acceptable 2 3 := ⟨⟨by omega, by simp [hp2]⟩, ⟨by omega, by simpa [hp3] using h2⟩⟩
  have hpr0_23 : I.Prefers 0 2 3 := ⟨by simp [hp0], by simp [hp0], by rw [hp0]; decide⟩
  have hpr0_12 : I.Prefers 0 1 2 := ⟨by simp [hp0], by simp [hp0], by rw [hp0]; decide⟩
  have hpr1_03 : I.Prefers 1 0 3 := ⟨by simp [hp1], by simp [hp1], by rw [hp1]; decide⟩
  have hpr1_20 : I.Prefers 1 2 0 := ⟨by simp [hp1], by simp [hp1], by rw [hp1]; decide⟩
  have hpr2_01 : I.Prefers 2 0 1 := ⟨by simp [hp2], by simp [hp2], by rw [hp2]; decide⟩
  have hpr2_13 : I.Prefers 2 1 3 := ⟨by simp [hp2], by simp [hp2], by rw [hp2]; decide⟩
  cases h3 : M.ofPartner 3 with
  | none =>
    cases hm0 : M.ofPartner 0 with
    | none =>
      exact hM.not_blockingPair ⟨by decide, hacc03,
        ⟨by simp [hp0], by rw [hm0]; trivial⟩, ⟨by simpa [hp3] using h0, by rw [h3]; trivial⟩⟩
    | some x =>
      have hx := (hM.1.acceptable hm0).mem_left
      rw [hp0] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · have hm1 : M.ofPartner 1 = some 0 := hM.1.symm hm0
        have hm2 : M.ofPartner 2 = none := by
          cases h : M.ofPartner 2 with
          | none => rfl
          | some y =>
            have hy := (hM.1.acceptable h).mem_left
            rw [hp2] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · have := hM.1.symm h; rw [hm0] at this; cases this
            · have := hM.1.symm h; rw [hm1] at this; cases this
            · have := hM.1.symm h; rw [h3] at this; cases this
        exact hM.not_blockingPair ⟨by decide, hacc23,
          ⟨by simp [hp2], by rw [hm2]; trivial⟩, ⟨by simpa [hp3] using h2, by rw [h3]; trivial⟩⟩
      · have hm2 : M.ofPartner 2 = some 0 := hM.1.symm hm0
        have hm1 : M.ofPartner 1 = none := by
          cases h : M.ofPartner 1 with
          | none => rfl
          | some y =>
            have hy := (hM.1.acceptable h).mem_left
            rw [hp1] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · have := hM.1.symm h; rw [hm2] at this; cases this
            · have := hM.1.symm h; rw [hm0] at this; cases this
            · have := hM.1.symm h; rw [h3] at this; cases this
        exact hM.not_blockingPair ⟨by decide, hacc13,
          ⟨by simp [hp1], by rw [hm1]; trivial⟩, ⟨by simpa [hp3] using h1, by rw [h3]; trivial⟩⟩
      · have := hM.1.symm hm0; rw [h3] at this; cases this
  | some a =>
    have ha_lt : a < 4 := (hM.1.acceptable h3).lt_right
    have ha_ne : 3 ≠ a := hM.1.ne_partner h3
    have hma : M.ofPartner a = some 3 := hM.1.symm h3
    interval_cases a
    · cases hm2 : M.ofPartner 2 with
      | none =>
        exact hM.not_blockingPair ⟨by decide, hacc20,
          ⟨by simp [hp2], by rw [hm2]; trivial⟩, ⟨by simp [hp0], by rw [hma]; exact hpr0_23⟩⟩
      | some y =>
        have hy := (hM.1.acceptable hm2).mem_left
        rw [hp2] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · have := hM.1.symm hm2; rw [hma] at this; cases this
        · exact hM.not_blockingPair ⟨by decide, hacc20,
            ⟨by simp [hp2], by rw [hm2]; exact hpr2_01⟩,
            ⟨by simp [hp0], by rw [hma]; exact hpr0_23⟩⟩
        · have := hM.1.symm hm2; rw [h3] at this; cases this
    · cases hm0 : M.ofPartner 0 with
      | none =>
        exact hM.not_blockingPair ⟨by decide, hacc01,
          ⟨by simp [hp0], by rw [hm0]; trivial⟩, ⟨by simp [hp1], by rw [hma]; exact hpr1_03⟩⟩
      | some y =>
        have hy := (hM.1.acceptable hm0).mem_left
        rw [hp0] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · have := hM.1.symm hm0; rw [hma] at this; cases this
        · exact hM.not_blockingPair ⟨by decide, hacc01,
            ⟨by simp [hp0], by rw [hm0]; exact hpr0_12⟩,
            ⟨by simp [hp1], by rw [hma]; exact hpr1_03⟩⟩
        · have := hM.1.symm hm0; rw [h3] at this; cases this
    · cases hm1 : M.ofPartner 1 with
      | none =>
        exact hM.not_blockingPair ⟨by decide, hacc12,
          ⟨by simp [hp1], by rw [hm1]; trivial⟩, ⟨by simp [hp2], by rw [hma]; exact hpr2_13⟩⟩
      | some y =>
        have hy := (hM.1.acceptable hm1).mem_left
        rw [hp1] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · have := hM.1.symm hm1; rw [hma] at this; cases this
        · exact hM.not_blockingPair ⟨by decide, hacc12,
            ⟨by simp [hp1], by rw [hm1]; exact hpr1_20⟩,
            ⟨by simp [hp2], by rw [hma]; exact hpr2_13⟩⟩
        · have := hM.1.symm hm1; rw [h3] at this; cases this
    · exact ha_ne rfl


/-! ### Appendix A: 10-Agent SR Example (`main.tex:1362-1440`, Tables 8–11) -/

/-- The 10-agent complete SR instance from Table 8 (`main.tex:1364-1380`, 0-indexed `0..9` for
`a₁..a₁₀`). -/
@[expose] def appAInstance : SRIInstance :=
  ⟨[ [7, 1, 8, 2, 5, 3, 4, 6, 9],
     [3, 2, 7, 8, 4, 0, 9, 5, 6],
     [4, 5, 7, 1, 0, 6, 9, 3, 8],
     [9, 6, 8, 2, 0, 5, 1, 4, 7],
     [6, 3, 9, 7, 1, 5, 2, 0, 8],
     [1, 7, 6, 2, 3, 9, 0, 4, 8],
     [1, 0, 7, 2, 4, 9, 3, 5, 8],
     [9, 3, 1, 4, 5, 6, 0, 2, 8],
     [5, 6, 1, 4, 9, 2, 3, 7, 0],
     [2, 0, 5, 4, 1, 8, 7, 3, 6] ]⟩

/-- Stable matching `R₁` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R1 : SRIMatching :=
  ⟨[some 2, some 3, some 0, some 1, some 6, some 7, some 4, some 5, some 9, some 8]⟩

/-- Stable matching `R₂` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R2 : SRIMatching :=
  ⟨[some 6, some 7, some 4, some 8, some 2, some 9, some 0, some 1, some 3, some 5]⟩

/-- Stable matching `R₃` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R3 : SRIMatching :=
  ⟨[some 3, some 8, some 5, some 0, some 6, some 2, some 4, some 9, some 1, some 7]⟩

/-- Stable matching `R₄` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R4 : SRIMatching :=
  ⟨[some 3, some 2, some 1, some 0, some 6, some 7, some 4, some 5, some 9, some 8]⟩

/-- Stable matching `R₅` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R5 : SRIMatching :=
  ⟨[some 3, some 7, some 5, some 0, some 6, some 2, some 4, some 1, some 9, some 8]⟩

/-- Stable matching `R₆` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R6 : SRIMatching :=
  ⟨[some 6, some 2, some 1, some 8, some 9, some 7, some 0, some 5, some 3, some 4]⟩

/-- Stable matching `R₇` from Table 9 (`main.tex:1382-1395`). -/
@[expose] def appA_R7 : SRIMatching :=
  ⟨[some 6, some 7, some 5, some 8, some 9, some 2, some 0, some 1, some 3, some 4]⟩

/-- List of all seven Appendix A stable matchings `[R₁, …, R₇]`. -/
@[expose] def appAMatchings : List SRIMatching :=
  [appA_R1, appA_R2, appA_R3, appA_R4, appA_R5, appA_R6, appA_R7]

theorem appAInstance_isWellFormed : appAInstance.IsWellFormed :=
  (isWellFormedBool_eq_true_iff appAInstance).mp (by decide)

theorem appAInstance_isSR : appAInstance.IsSR := by
  refine ⟨appAInstance_isWellFormed, fun i hi j hj hne => ?_⟩
  change i < 10 at hi; change j < 10 at hj
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hne | decide

theorem appA_all_seven_isStable : ∀ M ∈ appAMatchings, appAInstance.IsStable M := by
  intro M hM
  simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (isStableBool_eq_true_iff appAInstance _).mp (by decide)

private def appAPhase1 : SRIInstance :=
  ⟨[ [7, 1, 2, 5, 3, 6],
     [3, 2, 7, 8, 4, 0, 9, 5],
     [4, 5, 1, 0, 6, 9],
     [8, 0, 5, 1],
     [6, 9, 7, 1, 5, 2],
     [1, 7, 2, 3, 9, 0, 4, 8],
     [0, 7, 2, 4],
     [9, 1, 4, 5, 6, 0],
     [5, 1, 9, 3],
     [2, 5, 4, 1, 8, 7] ]⟩

private theorem irvingPhase1_appA : irvingPhase1 appAInstance = appAPhase1 := by
  rw [irvingPhase1_eq_iterate]
  have h16 : phase1Step^[16] appAInstance = appAPhase1 := by
    apply SRIInstance.ext; decide
  have hfix : phase1Step appAPhase1 = appAPhase1 := by
    apply SRIInstance.ext; decide
  have h100 : (appAInstance.numAgents * appAInstance.numAgents) = 84 + 16 := rfl
  rw [h100, Function.iterate_add_apply, h16]
  exact Function.iterate_fixed hfix 84

private def enumPerfect (T : SRIInstance) : List ℕ → List (Option ℕ) → List SRIMatching
  | [], acc => [⟨acc⟩]
  | u :: rest, acc =>
    match acc.getD u none with
    | some _ => enumPerfect T rest acc
    | none =>
      (T.prefList u).flatMap fun v =>
        if (acc.getD v none).isNone then
          enumPerfect T rest ((acc.set u (some v)).set v (some u))
        else []

private theorem mem_enumPerfect {T : SRIInstance} {M : SRIMatching}
    (hMlen : M.partner.length = T.numAgents)
    (hMsym : ∀ a < T.numAgents, ∀ b, M.ofPartner a = some b →
      a ≠ b ∧ b < T.numAgents ∧ b ∈ T.prefList a ∧ M.ofPartner b = some a)
    (hMfull : ∀ a < T.numAgents, ∃ b, M.ofPartner a = some b)
    (order : List ℕ) (hord : ∀ u ∈ order, u < T.numAgents)
    (acc : List (Option ℕ)) (hlen : acc.length = T.numAgents)
    (hagree : ∀ i < T.numAgents, ∀ j, acc.getD i none = some j → M.ofPartner i = some j)
    (hsym_acc : ∀ i < T.numAgents, ∀ j, acc.getD i none = some j →
      j < T.numAgents ∧ acc.getD j none = some i)
    (hcov : ∀ i < T.numAgents, i ∉ order → (acc.getD i none).isSome) :
    M ∈ enumPerfect T order acc := by
  induction order generalizing acc with
  | nil =>
    simp only [enumPerfect, List.mem_singleton]
    cases M with
    | mk partner =>
      congr 1
      apply List.ext_getElem (hMlen.trans hlen.symm)
      intro i hi₁ hi₂
      have hi : i < T.numAgents := hMlen ▸ hi₁
      rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂]
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (hcov i hi (List.not_mem_nil))
      rw [hj]
      exact hagree i hi j hj
  | cons u rest ih =>
    have hu : u < T.numAgents := hord u (List.mem_cons_self ..)
    unfold enumPerfect
    cases hacc_u : acc.getD u none with
    | some w =>
      refine ih (fun x hx => hord x (List.mem_cons_of_mem _ hx)) acc hlen hagree hsym_acc
        fun i hi hni => ?_
      by_cases hiu : i = u
      · subst hiu; rw [hacc_u]; rfl
      · exact hcov i hi (fun h => hni ((List.mem_cons.mp h).resolve_left hiu))
    | none =>
      obtain ⟨v, hv⟩ := hMfull u hu
      obtain ⟨huv, hv_lt, hv_in, hvu⟩ := hMsym u hu v hv
      have hacc_v : acc.getD v none = none := by
        cases h : acc.getD v none with
        | none => rfl
        | some z =>
          have hmz := hagree v hv_lt z h
          have hzu : z = u := Option.some.inj (hmz.symm.trans hvu)
          subst hzu
          have hrev := (hsym_acc v hv_lt z h).2
          rw [hacc_u] at hrev; cases hrev
      simp only [List.mem_flatMap]
      refine ⟨v, hv_in, ?_⟩
      simp only [hacc_v, Option.isNone_none, ↓reduceIte]
      have hlen' : ((acc.set u (some v)).set v (some u)).length = T.numAgents := by simp [hlen]
      refine ih (fun x hx => hord x (List.mem_cons_of_mem _ hx)) _ hlen' ?_ ?_ ?_
      · intro i hi j hij
        by_cases hiv : i = v
        · subst hiv
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hv_lt]), List.getElem_set_self] at hij
          cases Option.some.inj hij; exact hvu
        · rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]),
            List.getElem_set_ne (Ne.symm hiv)] at hij
          by_cases hiu : i = u
          · subst hiu; rw [List.getElem_set_self] at hij; cases Option.some.inj hij; exact hv
          · rw [List.getElem_set_ne (Ne.symm hiu)] at hij
            exact hagree i hi j (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hij)
      · intro i hi j hij
        by_cases hiv : i = v
        · subst hiv
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hv_lt]), List.getElem_set_self] at hij
          cases Option.some.inj hij
          refine ⟨hu, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hu]), List.getElem_set_ne (Ne.symm huv),
            List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]),
            List.getElem_set_ne (Ne.symm hiv)] at hij
          by_cases hiu : i = u
          · subst hiu
            rw [List.getElem_set_self] at hij; cases Option.some.inj hij
            refine ⟨hv_lt, ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp [hlen, hv_lt]), List.getElem_set_self]
          · rw [List.getElem_set_ne (Ne.symm hiu)] at hij
            have hold : acc.getD i none = some j := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact hij
            obtain ⟨hj_lt, hj_rev⟩ := hsym_acc i hi j hold
            have hju : j ≠ u := fun hEq => by subst hEq; rw [hacc_u] at hj_rev; cases hj_rev
            have hjv : j ≠ v := fun hEq => by subst hEq; rw [hacc_v] at hj_rev; cases hj_rev
            refine ⟨hj_lt, ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp [hlen, hj_lt]),
              List.getElem_set_ne (Ne.symm hjv), List.getElem_set_ne (Ne.symm hju),
              ← List.getD_eq_getElem _ none (by omega)]
            exact hj_rev
      · intro i hi hni
        by_cases hiv : i = v
        · subst hiv
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hv_lt]), List.getElem_set_self]; rfl
        · rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]), List.getElem_set_ne (Ne.symm hiv)]
          by_cases hiu : i = u
          · subst hiu; rw [List.getElem_set_self]; rfl
          · rw [List.getElem_set_ne (Ne.symm hiu), ← List.getD_eq_getElem _ none (by omega)]
            exact hcov i hi (fun h => hni ((List.mem_cons.mp h).resolve_left hiu))

/-- **Appendix A Table 9 completeness (`main.tex:1382-1395`)**: `R₁, …, R₇` are *all* stable
matchings of `appAInstance`. -/
theorem appA_stable_classification (M : SRIMatching) :
    appAInstance.IsStable M ↔ M ∈ appAMatchings := by
  constructor
  · intro hM
    have hwf := appAInstance_isWellFormed
    obtain ⟨hst, hcont_all⟩ := irvingPhase1_spec hwf
    have hcont : ContainedIn appAPhase1 M := irvingPhase1_appA ▸ hcont_all M hM
    have hR1 : appAInstance.IsStable appA_R1 :=
      appA_all_seven_isStable appA_R1 (List.mem_cons_self ..)
    have hsame := matchedSet_eq_of_isStable hM hR1
    have hfull : ∀ a < appAPhase1.numAgents, ∃ b, M.ofPartner a = some b := by
      intro a ha
      have ha_I : a < appAInstance.numAgents := ha
      have hm1 : a ∈ appAInstance.matchedSet appA_R1 := by
        rw [mem_matchedSet_iff]; refine ⟨ha_I, ?_⟩
        change a < 10 at ha_I; interval_cases a <;> exact ⟨_, rfl⟩
      rw [← hsame, mem_matchedSet_iff] at hm1
      exact hm1.2
    have hmem_enum : M ∈ enumPerfect appAPhase1 [3, 6, 8, 0, 2, 4, 7, 9, 1, 5]
        (List.replicate 10 none) :=
      mem_enumPerfect (T := appAPhase1) hM.1.1
        (fun a ha b hab => ⟨hM.1.ne_partner hab, (hM.1.acceptable hab).lt_right,
          hcont a ha b hab, hM.1.symm hab⟩)
        hfull [3, 6, 8, 0, 2, 4, 7, 9, 1, 5] (by decide) (List.replicate 10 none) rfl
        (fun i hi j hij => by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hi),
            List.getElem_replicate] at hij
          cases hij)
        (fun i hi j hij => by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hi),
            List.getElem_replicate] at hij
          cases hij)
        (fun i hi hni => by
          exfalso; change i < 10 at hi; interval_cases i <;> exact hni (by decide))
    have hcheck : ((enumPerfect appAPhase1 [3, 6, 8, 0, 2, 4, 7, 9, 1, 5]
        (List.replicate 10 none)).filter (isStableBool appAInstance)).all
          (fun N => decide (N.partner ∈ appAMatchings.map SRIMatching.partner)) = true := by
      decide
    have hmem_fil : M ∈ (enumPerfect appAPhase1 [3, 6, 8, 0, 2, 4, 7, 9, 1, 5]
        (List.replicate 10 none)).filter (isStableBool appAInstance) :=
      List.mem_filter.mpr ⟨hmem_enum, (isStableBool_eq_true_iff appAInstance M).mpr hM⟩
    have hp_mem : M.partner ∈ appAMatchings.map SRIMatching.partner :=
      of_decide_eq_true (List.all_eq_true.mp hcheck M hmem_fil)
    obtain ⟨N, hN_mem, hN_eq⟩ := List.mem_map.mp hp_mem
    have hMN : M = N := SRIMatching.ext hN_eq.symm
    exact hMN ▸ hN_mem
  · exact appA_all_seven_isStable M

/-- **Appendix A Table 10 (`main.tex:1397-1410`)**: exact profiles of `R₁, …, R₇`. -/
theorem appA_profiles :
    appAInstance.profile appA_R1 = [2, 1, 0, 1, 4, 1, 1, 0, 0] ∧
    appAInstance.profile appA_R2 = [1, 1, 4, 0, 0, 1, 2, 1, 0] ∧
    appAInstance.profile appA_R3 = [2, 1, 1, 2, 2, 1, 1, 0, 0] ∧
    appAInstance.profile appA_R4 = [1, 2, 0, 1, 4, 2, 0, 0, 0] ∧
    appAInstance.profile appA_R5 = [1, 1, 2, 1, 3, 2, 0, 0, 0] ∧
    appAInstance.profile appA_R6 = [0, 3, 2, 2, 1, 0, 1, 1, 0] ∧
    appAInstance.profile appA_R7 = [0, 2, 4, 2, 0, 0, 1, 1, 0] := by
  decide

/-- **Appendix A Table 11 (`main.tex:1412-1425`)**: exact egalitarian costs of `R₁, …, R₇`. -/
theorem appA_costs :
    appAInstance.matchingCost appA_R1 = 41 ∧
    appAInstance.matchingCost appA_R2 = 43 ∧
    appAInstance.matchingCost appA_R3 = 38 ∧
    appAInstance.matchingCost appA_R4 = 41 ∧
    appAInstance.matchingCost appA_R5 = 40 ∧
    appAInstance.matchingCost appA_R6 = 40 ∧
    appAInstance.matchingCost appA_R7 = 39 := by
  decide

/-- **Appendix A.1 (`main.tex:1427-1428`)**: `R₃` is the unique egalitarian stable matching. -/
theorem appA_isEgalitarian_iff (M : SRIMatching) :
    appAInstance.IsEgalitarian M ↔ M = appA_R3 := by
  constructor
  · rintro ⟨hM, hmin⟩
    have hmem := (appA_stable_classification M).mp hM
    have hle := hmin appA_R3 (appA_all_seven_isStable appA_R3 (by simp [appAMatchings]))
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (exfalso; revert hle; decide)
  · rintro rfl
    refine ⟨appA_all_seven_isStable appA_R3 (by simp [appAMatchings]), fun M' hM' => ?_⟩
    have hmem := (appA_stable_classification M').mp hM'
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Appendix A.2 (`main.tex:1430-1431`)**: `R₁` and `R₃` are the first-choice-maximal stable
matchings. -/
theorem appA_isFirstChoiceMaximal_iff (M : SRIMatching) :
    appAInstance.IsFirstChoiceMaximal M ↔ M = appA_R1 ∨ M = appA_R3 := by
  constructor
  · rintro ⟨hM, hmax⟩
    have hmem := (appA_stable_classification M).mp hM
    have hge := hmax appA_R1 (appA_all_seven_isStable appA_R1 (by simp [appAMatchings]))
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; revert hge; decide
    · exact Or.inr rfl
    · exfalso; revert hge; decide
    · exfalso; revert hge; decide
    · exfalso; revert hge; decide
    · exfalso; revert hge; decide
  · rintro (rfl | rfl)
    · refine ⟨appA_all_seven_isStable appA_R1 (by simp [appAMatchings]), fun M' hM' => ?_⟩
      have hmem := (appA_stable_classification M').mp hM'
      simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨appA_all_seven_isStable appA_R3 (by simp [appAMatchings]), fun M' hM' => ?_⟩
      have hmem := (appA_stable_classification M').mp hM'
      simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Appendix A.3 (`main.tex:1433-1434`)**: `R₃` is the unique rank-maximal stable matching. -/
theorem appA_isRankMaximal_iff (M : SRIMatching) :
    appAInstance.IsRankMaximal M ↔ M = appA_R3 := by
  constructor
  · rintro ⟨hM, hmax⟩
    have hmem := (appA_stable_classification M).mp hM
    have hge := (listLexLeBool_eq_true_iff _ _).mpr
      (hmax appA_R3 (appA_all_seven_isStable appA_R3 (by simp [appAMatchings])))
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (exfalso; revert hge; decide)
  · rintro rfl
    refine ⟨appA_all_seven_isStable appA_R3 (by simp [appAMatchings]), fun M' hM' => ?_⟩
    rw [← listLexLeBool_eq_true_iff]
    have hmem := (appA_stable_classification M').mp hM'
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Appendix A.4 (`main.tex:1436-1437`)**: `R₄` and `R₅` are the minimum-regret stable matchings
(with minimum regret `6`). -/
theorem appA_isMinRegret_iff (M : SRIMatching) :
    appAInstance.IsMinRegret M ↔ M = appA_R4 ∨ M = appA_R5 := by
  constructor
  · rintro ⟨hM, hmin⟩
    have hmem := (appA_stable_classification M).mp hM
    have hle := hmin appA_R4 (appA_all_seven_isStable appA_R4 (by simp [appAMatchings]))
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; revert hle; decide
    · exfalso; revert hle; decide
    · exfalso; revert hle; decide
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; revert hle; decide
    · exfalso; revert hle; decide
  · rintro (rfl | rfl)
    · refine ⟨appA_all_seven_isStable appA_R4 (by simp [appAMatchings]), fun M' hM' => ?_⟩
      have hmem := (appA_stable_classification M').mp hM'
      simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨appA_all_seven_isStable appA_R5 (by simp [appAMatchings]), fun M' hM' => ?_⟩
      have hmem := (appA_stable_classification M').mp hM'
      simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Appendix A.5 (`main.tex:1439-1440`)**: `R₅` is the unique generous stable matching. -/
theorem appA_isGenerous_iff (M : SRIMatching) :
    appAInstance.IsGenerous M ↔ M = appA_R5 := by
  constructor
  · rintro ⟨hM, hmin⟩
    have hmem := (appA_stable_classification M).mp hM
    have hle := (listLexLeBool_eq_true_iff _ _).mpr
      (hmin appA_R5 (appA_all_seven_isStable appA_R5 (by simp [appAMatchings])))
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (exfalso; revert hle; decide)
  · rintro rfl
    refine ⟨appA_all_seven_isStable appA_R5 (by simp [appAMatchings]), fun M' hM' => ?_⟩
    rw [← listLexLeBool_eq_true_iff]
    have hmem := (appA_stable_classification M').mp hM'
    simp only [appAMatchings, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate joint witness for `CubicVertexCover`: the complete graph `K₄` is cubic with
4 vertices, admits a vertex cover of size 3, and admits no vertex cover of size 2. -/
theorem witness_cubicVertexCover :
    IsCubicGraph k4Graph ∧ k4Yes ∈ CubicVertexCover ∧ k4No ∉ CubicVertexCover :=
  ⟨k4Graph_isCubic, k4Yes_mem, fun h => k4No_not_mem h.2⟩

/-- Non-degenerate joint witness for Theorem 9 (`lcSriTwoApprox`) and Section 5 IP/CP models on
`appAInstance` (10 agents, 7 distinct stable matchings, minimum regret `6`, optimal LC count
`2`). -/
theorem witness_theorem9_and_models :
    appAInstance.IsSR ∧
    appAInstance.minRegret = 6 ∧
    (∃ M, lcSriTwoApprox appAInstance = some M ∧ appAInstance.IsMinRegret M ∧
      appAInstance.countRank M 6 ≤ 4) ∧
    IPFeasible appAInstance (ipMatrixOfMatching appA_R5) ∧
    CPStableFeasible appAInstance (cpAssignOfMatching appAInstance appA_R5) := by
  have hwf := appAInstance_isWellFormed
  have hR5 := appA_all_seven_isStable appA_R5 (by simp [appAMatchings])
  have hR5_min : appAInstance.IsMinRegret appA_R5 := (appA_isMinRegret_iff appA_R5).mpr (Or.inr rfl)
  have hmin6 : appAInstance.minRegret = 6 := by
    rw [← hR5_min.regret_eq_minRegret]; decide
  obtain ⟨M, hEq, hmin, hbound⟩ := lcSriTwoApprox_spec hwf ⟨appA_R5, hR5⟩
  have hR5_c : appAInstance.countRank appA_R5 6 = 2 := by decide
  refine ⟨appAInstance_isSR, hmin6, ⟨M, hEq, hmin, ?_⟩,
    ipFeasible_of_isStable hwf hR5, cpStableFeasible_of_isStable hwf hR5⟩
  have hb := hbound appA_R5 hR5_min
  rw [hmin6, hR5_c] at hb
  exact hb

end Papers.arxiv_2110_02555
