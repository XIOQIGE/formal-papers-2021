module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.Confusion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Walk-Level Knockout and Confusion Schedule Feasibility

Formalization of the walk-level knockout and confusion action-schedule checks used inside the
Section 5.3 (`lines 1644–1651`) successive shortest path (`SSP`) heuristic of J. E. Beasley,
*A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, June 2021, rev. September 2021):

- Walk-level knockout schedule feasibility check
  (`Papers.arxiv_2106_08826.walkHasKnockoutSchedule`) and soundness lifting to both single-agent
  (`Unit`) and `α`-indexed multi-agent movement-and-knockout MIP feasible solutions with
  heterogeneous per-agent costs `C` and durations `Δ`
  (`Papers.arxiv_2106_08826.walkHasKnockoutSchedule_agent_sound`,
  `Papers.arxiv_2106_08826.walkHasKnockoutSchedule_sound`).
- Walk-level sensor-confusion `PED` evaluation (`Papers.arxiv_2106_08826.walkConfusionPED`),
  confusion schedule feasibility check (`Papers.arxiv_2106_08826.walkHasConfusionSchedule`), and
  soundness lifting to both single-agent (`Unit`) and `α`-indexed multi-agent
  movement-and-confusion MIP feasible solutions achieving required `PED ≥ qStar` with
  heterogeneous per-agent parameters `C, Cc, Δc`
  (`Papers.arxiv_2106_08826.walkHasConfusionSchedule_agent_sound`,
  `Papers.arxiv_2106_08826.walkHasConfusionSchedule_sound`).

## Main declarations

- `Papers.arxiv_2106_08826.walkHasKnockoutSchedule`,
  `Papers.arxiv_2106_08826.walkHasKnockoutSchedule_eq_true_iff`,
  `Papers.arxiv_2106_08826.walkHasKnockoutSchedule_agent_sound`,
  `Papers.arxiv_2106_08826.walkHasKnockoutSchedule_sound`.
- `Papers.arxiv_2106_08826.walkConfusionPED`,
  `Papers.arxiv_2106_08826.walkHasConfusionSchedule`,
  `Papers.arxiv_2106_08826.walkHasConfusionSchedule_eq_true_iff`,
  `Papers.arxiv_2106_08826.walkHasConfusionSchedule_agent_sound`,
  `Papers.arxiv_2106_08826.walkHasConfusionSchedule_sound`.

## Source correspondence

Corresponds to Section 5.3 (`report.tex`, lines 1644–1651) and Section 7.1 (`Table 1` Cases 1–5,
lines 2510–2681) of `arXiv:2106.08826`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08826

/-! ### Single-used-agent multi-agent walk lifting and action schedules -/

section WalkSchedule

private noncomputable def singleAgentPos {V α : Type*} {G : SimpleGraph V} (γ : α → V)
    {target : V} (T : ℕ) (a : α) (w : G.Walk (γ a) target) (b : α) (t : Fin (T + 1)) :
    Option V :=
  @dite _ (b = a) (Classical.propDecidable _)
    (fun _ ↦ if t.val ≤ max 1 w.length then some (w.getVert t.val) else none)
    (fun _ ↦ if t.val = 0 then some (γ b) else none)

private lemma singleAgentPos_self {V α : Type*} {G : SimpleGraph V} (γ : α → V) {target : V}
    (T : ℕ) (a : α) (w : G.Walk (γ a) target) (t : Fin (T + 1)) :
    singleAgentPos γ T a w a t =
      if t.val ≤ max 1 w.length then some (w.getVert t.val) else none := by
  simp [singleAgentPos]

private lemma singleAgentPos_ne {V α : Type*} {G : SimpleGraph V} (γ : α → V) {target : V}
    (T : ℕ) {a b : α} (w : G.Walk (γ a) target) (hba : b ≠ a) (t : Fin (T + 1)) :
    singleAgentPos γ T a w b t = if t.val = 0 then some (γ b) else none := by
  simp [singleAgentPos, hba]

private lemma isAbsorbingWalk_singleAgentPos {V α : Type*} {G : SimpleGraph V} (γ : α → V)
    {target : V} (T : ℕ) (a : α) (w : G.Walk (γ a) target) :
    IsAbsorbingWalk G γ T (singleAgentPos γ T a w) := by
  refine ⟨fun b ↦ ?_, fun b t ↦ ?_⟩
  · by_cases hb : b = a
    · subst hb
      simp [singleAgentPos_self]
    · simp [singleAgentPos_ne γ T w hb]
  · by_cases hb : b = a
    · subst hb
      rw [singleAgentPos_self, singleAgentPos_self]
      by_cases h1 : t.val.succ ≤ max 1 w.length
      · have h0 : t.val ≤ max 1 w.length := Nat.le_of_succ_le h1
        simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte,
          isAbsorbingStep_some_some]
        by_cases hlt : t.val < w.length
        · exact Or.inr (w.adj_getVert_succ hlt)
        · left
          have hge : w.length ≤ t.val := Nat.le_of_not_lt hlt
          rw [w.getVert_of_length_le hge, w.getVert_of_length_le (hge.trans (Nat.le_succ _))]
      · simp only [Fin.val_castSucc, Fin.val_succ, h1, ↓reduceIte]
        split_ifs <;> simp
    · rw [singleAgentPos_ne γ T w hb, singleAgentPos_ne γ T w hb]
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      cases singleAgentPos γ T a w b t.castSucc <;> split_ifs <;> simp

private lemma singleAgentWalk_movement_props {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} (γ : α → V) {target : V} {T : ℕ} (a : α) (w : G.Walk (γ a) target)
    (hwT : w.length ≤ T) (hTpos : 0 < T) (hfirst : ∀ i < w.length, w.getVert i ≠ target) :
    IsMovementFeasible G γ T (indicatorOfWalk (singleAgentPos γ T a w)) ∧
      IsSingleUsedAgent (indicatorOfWalk (singleAgentPos γ T a w)) ∧
      SatisfiesHorizonTarget (indicatorOfWalk (singleAgentPos γ T a w)) target ∧
      SatisfiesTargetExit (indicatorOfWalk (singleAgentPos γ T a w)) target ∧
      SatisfiesExcessAgents (indicatorOfWalk (singleAgentPos γ T a w)) target ∧
      minTimeObj (indicatorOfWalk (singleAgentPos γ T a w)) target =
        (max 1 w.length : ℝ) := by
  classical
  let pos := singleAgentPos γ T a w
  let x := indicatorOfWalk pos
  have hxfeas : IsMovementFeasible G γ T x :=
    isMovementFeasible_indicatorOfWalk_iff.mpr (isAbsorbingWalk_singleAgentPos γ T a w)
  have hmax_le_T : max 1 w.length ≤ T := max_le hTpos hwT
  let tHit : Fin (T + 1) := ⟨max 1 w.length, Nat.lt_succ_of_le hmax_le_T⟩
  have htHit_pos : 0 < tHit.val := by simp [tHit]
  have hpos_hit : pos a tHit = some target := by
    dsimp only [pos]
    rw [singleAgentPos_self]
    simp only [tHit, le_rfl, ↓reduceIte]
    rw [w.getVert_of_length_le (le_max_right 1 w.length)]
  have hx_hit : x a tHit (some target) = 1 := indicatorOfWalk_eq_one_iff.mpr hpos_hit
  have hmemHit : tHit ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ tHit, htHit_pos⟩
  have ha_tgt : 1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      x a t (some target) :=
    hx_hit.symm.le.trans (Finset.single_le_sum
      (fun t _ ↦ (hxfeas.binary a t (some target)).nonneg) hmemHit)
  have hsingle : IsSingleUsedAgent x := fun hT ↦ by
    let t1 : Fin (T + 1) := ⟨1, Nat.succ_lt_succ hT⟩
    have hx_a0 : x a t1 none = 0 := by
      rw [indicatorOfWalk_eq_zero_iff]
      dsimp only [pos]
      rw [singleAgentPos_self]
      have h1le : t1.val ≤ max 1 w.length := le_max_left 1 w.length
      simp [h1le]
    have hx_ne1 : ∀ b ∈ Finset.univ.erase a, x b t1 none = 1 := fun b hb ↦ by
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [indicatorOfWalk_eq_one_iff]
      dsimp only [pos]
      rw [singleAgentPos_ne γ T w hba]
      simp [t1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hx_a0, zero_add,
      Finset.sum_congr rfl hx_ne1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.erase a).card + 1 = Fintype.card α :=
      Finset.card_erase_add_one (Finset.mem_univ a)
    have hcast : ((Finset.univ.erase a).card : ℝ) + 1 = (Fintype.card α : ℝ) := by
      exact_mod_cast hcard
    linarith
  have htgt : SatisfiesHorizonTarget x target := by
    rw [satisfiesHorizonTarget_iff]
    exact ha_tgt.trans (Finset.single_le_sum
      (f := fun b ↦ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        x b t (some target))
      (fun b _ ↦ Finset.sum_nonneg fun t _ ↦ (hxfeas.binary b t (some target)).nonneg)
      (Finset.mem_univ a))
  have hexit : SatisfiesTargetExit x target := fun b t htpos ↦ by
    by_cases hb : b = a
    · subst hb
      by_cases hlt : t.val < max 1 w.length
      · have hwpos : 0 < w.length := by
          by_contra h0
          have h0' : w.length = 0 := Nat.eq_zero_of_not_pos h0
          simp [h0'] at hlt
          omega
        have hmax : max 1 w.length = w.length := max_eq_right hwpos
        have hne : w.getVert t.val ≠ target := hfirst t.val (hmax ▸ hlt)
        have hx0 : x b t.castSucc (some target) = 0 := by
          rw [indicatorOfWalk_eq_zero_iff]
          dsimp only [pos]
          rw [singleAgentPos_self]
          simp only [Fin.val_castSucc, hlt.le, ↓reduceIte, ne_eq, Option.some.injEq]
          exact hne
        rw [hx0]; exact (hxfeas.binary b t.succ none).nonneg
      · have hgt : max 1 w.length < t.succ.val := by simp only [Fin.val_succ]; omega
        have hx1 : x b t.succ none = 1 := by
          rw [indicatorOfWalk_eq_one_iff]
          dsimp only [pos]
          rw [singleAgentPos_self]
          split_ifs with hle
          · exact absurd hgt (not_lt_of_ge hle)
          · rfl
        rw [hx1]; exact (hxfeas.binary b t.castSucc (some target)).le_one
    · have hx0 : x b t.castSucc (some target) = 0 := by
        rw [indicatorOfWalk_eq_zero_iff]
        dsimp only [pos]
        rw [singleAgentPos_ne γ T w hb]
        have hne0 : t.val ≠ 0 := Nat.ne_of_gt htpos
        simp [Fin.val_castSucc, hne0]
      rw [hx0]; exact (hxfeas.binary b t.succ none).nonneg
  have hexcess : SatisfiesExcessAgents x target := fun b hT ↦ by
    by_cases hb : b = a
    · subst hb
      linarith [(hxfeas.binary b ⟨1, Nat.succ_lt_succ hT⟩ none).nonneg]
    · have hx1 : x b ⟨1, Nat.succ_lt_succ hT⟩ none = 1 := by
        rw [indicatorOfWalk_eq_one_iff]
        dsimp only [pos]
        rw [singleAgentPos_ne γ T w hb]
        simp
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          x b t (some target) :=
        Finset.sum_nonneg fun t _ ↦ (hxfeas.binary b t (some target)).nonneg
      linarith
  have hmin : minTimeObj x target = (max 1 w.length : ℝ) := by
    rw [minTimeObj_eq_sum_pos]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ Finset.sum_eq_zero fun t ht ↦ by
        have htpos : 0 < t.val := (Finset.mem_filter.mp ht).2
        have hx0 : x b t (some target) = 0 := by
          rw [indicatorOfWalk_eq_zero_iff]
          dsimp only [pos]
          rw [singleAgentPos_ne γ T w hba]
          have hne0 : t.val ≠ 0 := Nat.ne_of_gt htpos
          simp [hne0]
        rw [hx0, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
    rw [Finset.sum_eq_single tHit
      (fun t ht hne ↦ by
        have h0 : x a t (some target) = 0 := by
          rw [indicatorOfWalk_eq_zero_iff]
          dsimp only [pos]
          rw [singleAgentPos_self]
          split_ifs with hle
          · intro hEq
            have hvt : w.getVert t.val = target := Option.some.inj hEq
            have hlt : t.val < max 1 w.length := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
            have hwpos : 0 < w.length := by
              by_contra h0
              have h0' : w.length = 0 := Nat.eq_zero_of_not_pos h0
              rw [h0'] at hlt
              have hlt1 : t.val < 1 := by simpa using hlt
              exact absurd (Finset.mem_filter.mp ht).2 (by omega)
            have hmax : max 1 w.length = w.length := max_eq_right hwpos
            exact hfirst t.val (hmax ▸ hlt) hvt
          · exact (Option.some_ne_none _).symm
        rw [h0, mul_zero])
      (fun hnot ↦ absurd hmemHit hnot)]
    rw [hx_hit, mul_one]
    simp [tHit]
  exact ⟨hxfeas, hsingle, htgt, hexit, hexcess, hmin⟩

section KnockoutWalkSchedule

variable {V σ : Type*} [Fintype σ]

/-- Decidable check whether a walk `w : G.Walk s₀ target` admits a valid single-agent knockout
schedule within budget `B` and detection limit `Ω`. -/
@[expose] noncomputable def walkHasKnockoutSchedule
    (K d : σ → V → Bool) (target : V) (Ω : ℕ) (C₀ B : ℝ) (Δ T : ℕ)
    {G : SimpleGraph V} {s₀ : V} (w : G.Walk s₀ target) : Bool :=
  @decide (w.length ≤ T ∧ 0 < T ∧ 0 < Ω ∧
    ∃ S : Finset (Fin (T + 1)),
      (∀ τ ∈ S, 0 < τ.val ∧ τ.val ≤ w.length ∧ ∃ s : σ, K s (w.getVert τ.val) = true) ∧
      C₀ * (S.card : ℝ) ≤ B ∧
      ∀ (t : Fin (T + 1)), 0 < t.val → t.val ≤ w.length → w.getVert t.val ≠ target →
        (Finset.univ.filter fun s : σ ↦
          d s (w.getVert t.val) = true ∧
          ¬ ∃ τ ∈ S, max 1 (t.val - Δ) ≤ τ.val ∧ τ.val ≤ t.val ∧
            K s (w.getVert τ.val) = true).card < Ω) (Classical.propDecidable _)

lemma walkHasKnockoutSchedule_eq_true_iff
    {K d : σ → V → Bool} {target : V} {Ω : ℕ} {C₀ B : ℝ} {Δ T : ℕ}
    {G : SimpleGraph V} {s₀ : V} {w : G.Walk s₀ target} :
    walkHasKnockoutSchedule K d target Ω C₀ B Δ T w = true ↔
      w.length ≤ T ∧ 0 < T ∧ 0 < Ω ∧
      ∃ S : Finset (Fin (T + 1)),
        (∀ τ ∈ S, 0 < τ.val ∧ τ.val ≤ w.length ∧ ∃ s : σ, K s (w.getVert τ.val) = true) ∧
        C₀ * (S.card : ℝ) ≤ B ∧
        ∀ (t : Fin (T + 1)), 0 < t.val → t.val ≤ w.length → w.getVert t.val ≠ target →
          (Finset.univ.filter fun s : σ ↦
            d s (w.getVert t.val) = true ∧
            ¬ ∃ τ ∈ S, max 1 (t.val - Δ) ≤ τ.val ∧ τ.val ≤ t.val ∧
              K s (w.getVert τ.val) = true).card < Ω := by
  simp [walkHasKnockoutSchedule]

/-- Multi-agent soundness of `walkHasKnockoutSchedule`: for any agent `a : α`, a walk
`w : G.Walk (γ a) target` passing `walkHasKnockoutSchedule K d target Ω (C a) B (Δ a) T w` lifts
to a genuine `α`-indexed movement and knockout feasible solution (sending excess agents `b ≠ a` to
`none` at `t = 1`) with heterogeneous costs `C` and durations `Δ`, achieving
`minTimeObj x target = max 1 w.length`. -/
theorem walkHasKnockoutSchedule_agent_sound {α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} {K d : σ → V → Bool} {γ : α → V} {target : V} {Ω : ℕ}
    {C : α → ℝ} {B : ℝ} {Δ : α → ℕ} {T : ℕ} {a : α} (w : G.Walk (γ a) target)
    (hfirst : ∀ i < w.length, w.getVert i ≠ target)
    (hsched : walkHasKnockoutSchedule K d target Ω (C a) B (Δ a) T w = true) :
    ∃ (x : α → Fin (T + 1) → Option V → ℝ)
      (αVar : α → Fin (T + 1) → V → ℝ)
      (lam : σ → Fin (T + 1) → ℝ)
      (y : σ → α → Fin (T + 1) → ℝ),
      IsMovementFeasible G γ T x ∧
      IsSingleUsedAgent x ∧
      SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧
      SatisfiesExcessAgents x target ∧
      SatisfiesExcessAgentsKnockout x αVar target ∧
      IsKnockoutFeasible K d target Ω C B Δ (T : ℝ) x αVar lam y ∧
      minTimeObj x target = (max 1 w.length : ℝ) := by
  classical
  obtain ⟨hwT, hTpos, hΩpos, S, hSsub, hSbud, hScard⟩ :=
    walkHasKnockoutSchedule_eq_true_iff.mp hsched
  let pos := singleAgentPos γ T a w
  let x := indicatorOfWalk pos
  obtain ⟨hxfeas, hsingle, htgt, hexit, hexcess0, hmin⟩ :=
    singleAgentWalk_movement_props γ a w hwT hTpos hfirst
  let αVar : α → Fin (T + 1) → V → ℝ := fun b t v ↦
    if b = a ∧ t ∈ S ∧ v = w.getVert t.val then 1 else 0
  let lam : σ → Fin (T + 1) → ℝ := fun s t ↦
    if 0 < t.val ∧ 0 < knockoutWindowCount K Δ αVar s t then 1 else 0
  let y := canonicalDetectVar d target Ω x lam
  have hαbin : ∀ b t v, Optimization.IsBinary (αVar b t v) := fun _ _ _ ↦
    Optimization.isBinary_ite _
  have hlambin : ∀ s t, Optimization.IsBinary (lam s t) := fun _ _ ↦
    Optimization.isBinary_ite _
  have hbin : IsBinaryKnockoutVars αVar lam y :=
    ⟨hαbin, hlambin, isBinary_canonicalDetectVar d target Ω x lam⟩
  have hexcess : SatisfiesExcessAgentsKnockout x αVar target := fun b hT ↦ by
    have hαnn : 0 ≤ ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        αVar b t v :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t _ ↦ (hαbin b t v).nonneg
    linarith [hexcess0 b hT]
  have hat : SatisfiesKnockoutAtVertex x αVar := fun b t v _ ↦ by
    dsimp only [αVar]
    split_ifs with h
    · rcases h with ⟨rfl, htS, rfl⟩
      have ht_le : t.val ≤ max 1 w.length := (hSsub t htS).2.1.trans (le_max_right _ _)
      have h1 : x b t (some (w.getVert t.val)) = 1 := by
        rw [indicatorOfWalk_eq_one_iff]
        dsimp only [pos]
        rw [singleAgentPos_self]
        simp [ht_le]
      rw [h1]
    · exact (hxfeas.binary b t (some v)).nonneg
  have huseful : SatisfiesKnockoutUseful K αVar := fun b t v _ hv ↦ by
    dsimp only [αVar]
    split_ifs with h
    · obtain ⟨s, hs⟩ := (hSsub t h.2.1).2.2
      exact absurd (h.2.2 ▸ hs) (by simp [hv s])
    · rfl
  have hbud : SatisfiesKnockoutBudget C B αVar := by
    rw [satisfiesKnockoutBudget_iff]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        simp [αVar, hba])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin (T + 1),
        (∑ v : V, C a * αVar a t v) = if t ∈ S then C a else 0 := fun t ↦ by
      by_cases htS : t ∈ S
      · simp only [htS, ↓reduceIte]
        rw [Finset.sum_eq_single (w.getVert t.val)
          (fun v _ hv ↦ by simp [αVar, htS, hv])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [αVar, htS]
      · simp only [htS, ↓reduceIte]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [αVar, htS]
    simp_rw [hinner, Finset.sum_ite_mem]
    have hinter : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) ∩ S = S := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      exact fun htS ↦ (hSsub t htS).1
    rw [hinter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hSbud
  have hTpos_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hM_bound : ∀ s (t : Fin (T + 1)), 0 < t.val →
      knockoutWindowCount K Δ αVar s t ≤ (T : ℝ) := fun s t _ ↦ by
    rw [knockoutWindowCount_def]
    have hstep :
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ K s j = true),
          ∑ b : α, ∑ τ ∈ Finset.univ.filter
            (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ b) ≤ τ.val ∧ τ.val ≤ t.val),
            αVar b τ j) ≤
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val), (1 : ℝ) := by
      calc
        _ = ∑ j ∈ Finset.univ.filter (fun j : V ↦ K s j = true),
            ∑ τ ∈ Finset.univ.filter
              (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
              αVar a τ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_eq_single a
            (fun b _ hba ↦ Finset.sum_eq_zero fun τ _ ↦ by simp [αVar, hba])
            (fun hnot ↦ absurd (Finset.mem_univ a) hnot)
        _ = ∑ τ ∈ Finset.univ.filter
              (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val),
            ∑ j ∈ Finset.univ.filter (fun j : V ↦ K s j = true), αVar a τ j := Finset.sum_comm
        _ ≤ ∑ τ ∈ Finset.univ.filter
              (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δ a) ≤ τ.val ∧ τ.val ≤ t.val), (1 : ℝ) := by
          refine Finset.sum_le_sum fun τ hτ ↦ ?_
          have hτpos : 0 < τ.val := lt_of_lt_of_le (by simp) (Finset.mem_filter.mp hτ).2.1
          have hsub_u : (∑ j ∈ Finset.univ.filter (fun j : V ↦ K s j = true), αVar a τ j) ≤
              ∑ j : V, x a τ (some j) := by
            refine (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hαbin a τ j).nonneg).trans ?_
            exact Finset.sum_le_sum fun j _ ↦ hat a τ j hτpos
          have hsum1 : x a τ none + ∑ j : V, x a τ (some j) = 1 := by
            rw [← Fintype.sum_option]
            exact hxfeas.posSum.sum_eq_one_all hxfeas.initPos a τ
          linarith [(hxfeas.binary a τ none).nonneg]
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val), (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ ?_) (fun _ _ _ ↦ zero_le_one)
          rw [Finset.mem_filter] at hτ ⊢
          exact ⟨Finset.mem_univ τ, lt_of_lt_of_le (by simp) hτ.2.1⟩
    have hcardT : (Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val)).card = T := by
      have h1 : (Finset.univ.filter (fun τ : Fin (T + 1) ↦ 0 < τ.val)) =
          (Finset.univ : Finset (Fin (T + 1))).erase 0 := by
        ext τ
        simp [Fin.pos_iff_ne_zero]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardT] at hstep
    exact hstep
  have hdis : SatisfiesSensorDisabledUpper K Δ αVar lam ∧
      SatisfiesSensorDisabledLower K Δ (T : ℝ) αVar lam :=
    (satisfiesSensorDisabled_iff_eq_one_iff hbin hTpos_real hM_bound).mpr fun s t ht ↦ by
      dsimp only [lam]
      split_ifs with h
      · exact ⟨fun _ ↦ h.2, fun _ ↦ rfl⟩
      · exact ⟨fun h01 ↦ by norm_num at h01, fun hk ↦ absurd ⟨ht, hk⟩ h⟩
  have hlim : SatisfiesDetectLimit Ω y := fun b t ht ↦ by
    have hsum_card : ∑ s : σ, y s b t =
        ((Finset.univ.filter fun s : σ ↦ y s b t = 1).card : ℝ) := by
      have hrew : ∑ s : σ, y s b t =
          ∑ s : σ, if y s b t = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by
          rcases hbin.y s b t with h | h <;> rw [h] <;> norm_num
      rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    by_cases hb : b = a
    · subst hb
      have hsub : (Finset.univ.filter fun s : σ ↦ y s b t = 1) ⊆
          Finset.univ.filter fun s : σ ↦
            d s (w.getVert t.val) = true ∧
            ¬ ∃ τ ∈ S, max 1 (t.val - Δ b) ≤ τ.val ∧ τ.val ≤ t.val ∧
              K s (w.getVert τ.val) = true := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        obtain ⟨_, hl0, v, hv, hd, hx1⟩ := canonicalDetectVar_eq_one_iff.mp hs.2
        have hpos_v : pos b t = some v := indicatorOfWalk_eq_one_iff.mp hx1
        dsimp only [pos] at hpos_v
        rw [singleAgentPos_self] at hpos_v
        have htv : t.val ≤ max 1 w.length ∧ w.getVert t.val = v := by
          split_ifs at hpos_v with hle
          exact ⟨hle, Option.some.inj hpos_v⟩
        have hvt : v ≠ target := (mem_vulnerableVertices_iff.mp hv).1
        refine ⟨Finset.mem_univ s, htv.2.symm ▸ hd, ?_⟩
        rintro ⟨τ, hτS, hlo, hhi, hK⟩
        have hkw0 : knockoutWindowCount K Δ αVar s t = 0 := by
          by_contra hne
          have hnn := knockoutWindowCount_nonneg K Δ
            (fun b' τ' v' ↦ (hαbin b' τ' v').nonneg) s t
          have hpos : 0 < knockoutWindowCount K Δ αVar s t :=
            lt_of_le_of_ne hnn (Ne.symm hne)
          have h1 : lam s t = 1 := by
            dsimp only [lam]
            split_ifs with h
            · rfl
            · exact absurd ⟨ht, hpos⟩ h
          linarith
        have hterm : αVar b τ (w.getVert τ.val) ≤ knockoutWindowCount K Δ αVar s t := by
          rw [knockoutWindowCount_def]
          have h1 : αVar b τ (w.getVert τ.val) ≤
              ∑ τ' ∈ Finset.univ.filter
                (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δ b) ≤ τ'.val ∧ τ'.val ≤ t.val),
                αVar b τ' (w.getVert τ.val) :=
            Finset.single_le_sum (fun τ' _ ↦ (hαbin b τ' (w.getVert τ.val)).nonneg)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hlo, hhi⟩)
          have h2 : (∑ τ' ∈ Finset.univ.filter
                (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δ b) ≤ τ'.val ∧ τ'.val ≤ t.val),
                αVar b τ' (w.getVert τ.val)) ≤
              ∑ b' : α, ∑ τ' ∈ Finset.univ.filter
                (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δ b') ≤ τ'.val ∧ τ'.val ≤ t.val),
                αVar b' τ' (w.getVert τ.val) :=
            Finset.single_le_sum
              (f := fun b' ↦ ∑ τ' ∈ Finset.univ.filter
                (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δ b') ≤ τ'.val ∧ τ'.val ≤ t.val),
                αVar b' τ' (w.getVert τ.val))
              (fun b' _ ↦ Finset.sum_nonneg fun τ' _ ↦ (hαbin b' τ' (w.getVert τ.val)).nonneg)
              (Finset.mem_univ b)
          refine h1.trans (h2.trans (Finset.single_le_sum
            (f := fun j ↦ ∑ b' : α, ∑ τ' ∈ Finset.univ.filter
              (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δ b') ≤ τ'.val ∧ τ'.val ≤ t.val),
              αVar b' τ' j)
            (fun j _ ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun τ' _ ↦
              (hαbin b' τ' j).nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (w.getVert τ.val), hK⟩)))
        have hα1 : αVar b τ (w.getVert τ.val) = 1 := by simp [αVar, hτS]
        linarith
      by_cases hle_w : t.val ≤ w.length
      · by_cases hne : w.getVert t.val = target
        · have hempty : Finset.univ.filter (fun s : σ ↦ y s b t = 1) = ∅ := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hs
            obtain ⟨_, _, v, hv, _, hx1⟩ := canonicalDetectVar_eq_one_iff.mp hs
            have hpos_v : pos b t = some v := indicatorOfWalk_eq_one_iff.mp hx1
            dsimp only [pos] at hpos_v
            rw [singleAgentPos_self] at hpos_v
            have hle_m : t.val ≤ max 1 w.length := hle_w.trans (le_max_right _ _)
            simp only [hle_m, ↓reduceIte] at hpos_v
            have hv_eq : w.getVert t.val = v := Option.some.inj hpos_v
            exact (mem_vulnerableVertices_iff.mp hv).1 (hv_eq.symm.trans hne)
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          have : (1 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩpos
          linarith
        · have hlt_card : (Finset.univ.filter fun s : σ ↦ y s b t = 1).card < Ω :=
            (Finset.card_le_card hsub).trans_lt (hScard t ht hle_w hne)
          have hcast :
              ((Finset.univ.filter fun s : σ ↦ y s b t = 1).card : ℝ) + 1 ≤ (Ω : ℝ) := by
            exact_mod_cast (hlt_card : (Finset.univ.filter fun s : σ ↦ y s b t = 1).card + 1 ≤ Ω)
          linarith
      · have hempty : Finset.univ.filter (fun s : σ ↦ y s b t = 1) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hs
          obtain ⟨_, _, v, hv, _, hx1⟩ := canonicalDetectVar_eq_one_iff.mp hs
          have hpos_v : pos b t = some v := indicatorOfWalk_eq_one_iff.mp hx1
          dsimp only [pos] at hpos_v
          rw [singleAgentPos_self] at hpos_v
          split_ifs at hpos_v with hle_m
          have hv_eq : w.getVert t.val = v := Option.some.inj hpos_v
          have hwt : w.getVert t.val = target := w.getVert_of_length_le (le_of_not_ge hle_w)
          exact (mem_vulnerableVertices_iff.mp hv).1 (hv_eq.symm.trans hwt)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        have : (1 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩpos
        linarith
    · have hempty : Finset.univ.filter (fun s : σ ↦ y s b t = 1) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hs
        obtain ⟨_, _, v, _, _, hx1⟩ := canonicalDetectVar_eq_one_iff.mp hs
        have hpos_v : pos b t = some v := indicatorOfWalk_eq_one_iff.mp hx1
        dsimp only [pos] at hpos_v
        rw [singleAgentPos_ne γ T w hb] at hpos_v
        have hne0 : t.val ≠ 0 := Nat.ne_of_gt ht
        simp [hne0] at hpos_v
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have : (1 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩpos
      linarith
  have hkfeas : IsKnockoutFeasible K d target Ω C B Δ (T : ℝ) x αVar lam y :=
    ⟨hbin, hat, huseful, hbud, hdis.1, hdis.2,
      satisfiesDetectLower_canonicalDetectVar hxfeas.binary hlambin, hlim⟩
  exact ⟨x, αVar, lam, y, hxfeas, hsingle, htgt, hexit, hexcess0, hexcess, hkfeas, hmin⟩

/-- Soundness of `walkHasKnockoutSchedule`: any walk passing `walkHasKnockoutSchedule` induces
a full `Unit`-agent movement and knockout feasible solution with `minTimeObj x target = max 1
w.length`. -/
theorem walkHasKnockoutSchedule_sound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K d : σ → V → Bool} {target : V} {Ω : ℕ} {C₀ B : ℝ}
    {Δ T : ℕ} {s₀ : V} (w : G.Walk s₀ target)
    (hfirst : ∀ i < w.length, w.getVert i ≠ target)
    (hsched : walkHasKnockoutSchedule K d target Ω C₀ B Δ T w = true) :
    ∃ (x : Unit → Fin (T + 1) → Option V → ℝ)
      (αVar : Unit → Fin (T + 1) → V → ℝ)
      (lam : σ → Fin (T + 1) → ℝ)
      (y : σ → Unit → Fin (T + 1) → ℝ),
      IsMovementFeasible G (fun _ ↦ s₀) T x ∧
      SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧
      SatisfiesExcessAgentsKnockout x αVar target ∧
      IsKnockoutFeasible K d target Ω (fun _ ↦ C₀) B (fun _ ↦ Δ) (T : ℝ) x αVar lam y ∧
      minTimeObj x target = (max 1 w.length : ℝ) := by
  obtain ⟨x, αVar, lam, y, hx, _, htgt, hexit, _, hexcess, hkfeas, hmin⟩ :=
    walkHasKnockoutSchedule_agent_sound (α := Unit) (γ := fun _ ↦ s₀) (C := fun _ ↦ C₀)
      (Δ := fun _ ↦ Δ) (a := ()) w hfirst hsched
  exact ⟨x, αVar, lam, y, hx, htgt, hexit, hexcess, hkfeas, hmin⟩

end KnockoutWalkSchedule

section ConfusionWalkSchedule

variable {V : Type*}

/-- Confusion-aware `PED` along a walk `w` under confusion initiation steps `S` and duration
`Δc₀`: product of baseline `Q` at unconfused non-target positive walk steps and confused `Qc` at
confused non-target positive walk steps. -/
@[expose] noncomputable def walkConfusionPED (Q Qc : V → ℝ) (target : V) (Δc₀ T : ℕ)
    {G : SimpleGraph V} {s₀ : V} (w : G.Walk s₀ target) (S : Finset (Fin (T + 1))) : ℝ :=
  (∏ t ∈ @Finset.filter (Fin (T + 1)) (fun t ↦
      0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧
        ¬ ∃ τ ∈ S, max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val)
      (Classical.decPred _) Finset.univ,
    Q (w.getVert t.val)) *
  (∏ t ∈ @Finset.filter (Fin (T + 1)) (fun t ↦
      0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧
        ∃ τ ∈ S, max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val)
      (Classical.decPred _) Finset.univ,
    Qc (w.getVert t.val))

lemma walkConfusionPED_def (Q Qc : V → ℝ) (target : V) (Δc₀ T : ℕ)
    {G : SimpleGraph V} {s₀ : V} (w : G.Walk s₀ target) (S : Finset (Fin (T + 1))) :
    walkConfusionPED Q Qc target Δc₀ T w S =
      (∏ t ∈ @Finset.filter (Fin (T + 1)) (fun t ↦
          0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧
            ¬ ∃ τ ∈ S, max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val)
          (Classical.decPred _) Finset.univ,
        Q (w.getVert t.val)) *
      (∏ t ∈ @Finset.filter (Fin (T + 1)) (fun t ↦
          0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧
            ∃ τ ∈ S, max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val)
          (Classical.decPred _) Finset.univ,
        Qc (w.getVert t.val)) := rfl

/-- Decidable check whether a walk `w : G.Walk s₀ target` admits a valid single-agent confusion
schedule `S` within budget `B`, non-overlapping confusion window duration `Δc₀`, and required
`PED` threshold `qStar` (Section 5.3 & Section 5.1). -/
@[expose] noncomputable def walkHasConfusionSchedule
    (Q Qc : V → ℝ) (target : V) (Cc₀ B qStar : ℝ) (Δc₀ T : ℕ)
    {G : SimpleGraph V} {s₀ : V} (w : G.Walk s₀ target) : Bool :=
  @decide (w.length ≤ T ∧ 0 < T ∧
    ∃ S : Finset (Fin (T + 1)),
      (∀ τ ∈ S, 0 < τ.val ∧ τ.val ≤ max 1 w.length) ∧
      (∀ t : Fin (T + 1), 0 < t.val →
        (S.filter fun τ ↦ max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val).card ≤ 1) ∧
      Cc₀ * (S.card : ℝ) ≤ B ∧
      qStar ≤ walkConfusionPED Q Qc target Δc₀ T w S) (Classical.propDecidable _)

lemma walkHasConfusionSchedule_eq_true_iff
    {Q Qc : V → ℝ} {target : V} {Cc₀ B qStar : ℝ} {Δc₀ T : ℕ}
    {G : SimpleGraph V} {s₀ : V} {w : G.Walk s₀ target} :
    walkHasConfusionSchedule Q Qc target Cc₀ B qStar Δc₀ T w = true ↔
      w.length ≤ T ∧ 0 < T ∧
      ∃ S : Finset (Fin (T + 1)),
        (∀ τ ∈ S, 0 < τ.val ∧ τ.val ≤ max 1 w.length) ∧
        (∀ t : Fin (T + 1), 0 < t.val →
          (S.filter fun τ ↦ max 1 (t.val - Δc₀) ≤ τ.val ∧ τ.val ≤ t.val).card ≤ 1) ∧
        Cc₀ * (S.card : ℝ) ≤ B ∧
        qStar ≤ walkConfusionPED Q Qc target Δc₀ T w S := by
  simp [walkHasConfusionSchedule]

private lemma singleAgent_confusionFactor_eq {α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} (γ : α → V) {target : V} {T : ℕ} (a : α) (w : G.Walk (γ a) target)
    (F : V → ℝ) (z : Fin (T + 1) → ℝ) (zVal : ℝ) (p : Fin (T + 1) → Prop)
    (hp : ∀ t : Fin (T + 1), 0 < t.val → (z t = zVal ↔ p t)) :
    (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ b : α,
      ∏ v ∈ @Finset.filter V
        (fun v ↦ v ≠ target ∧ indicatorOfWalk (singleAgentPos γ T a w) b t (some v) = 1 ∧
          z t = zVal) (Classical.decPred _) Finset.univ, F v) =
    ∏ t ∈ @Finset.filter (Fin (T + 1))
      (fun t ↦ 0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧ p t)
      (Classical.decPred _) Finset.univ, F (w.getVert t.val) := by
  classical
  let x := indicatorOfWalk (singleAgentPos γ T a w)
  have hstep : ∀ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      (∏ b : α, ∏ v ∈ @Finset.filter V
        (fun v ↦ v ≠ target ∧ x b t (some v) = 1 ∧ z t = zVal)
        (Classical.decPred _) Finset.univ, F v) =
      if t.val ≤ w.length ∧ w.getVert t.val ≠ target ∧ p t then F (w.getVert t.val) else 1 := by
    intro t ht
    have htpos : 0 < t.val := (Finset.mem_filter.mp ht).2
    rw [Finset.prod_eq_single a
      (fun b _ hba ↦ by
        have hempty : @Finset.filter V
            (fun v ↦ v ≠ target ∧ x b t (some v) = 1 ∧ z t = zVal)
            (Classical.decPred _) Finset.univ = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, hxv, _⟩
          have hpos_v : singleAgentPos γ T a w b t = some v := indicatorOfWalk_eq_one_iff.mp hxv
          rw [singleAgentPos_ne γ T w hba] at hpos_v
          have hne0 : t.val ≠ 0 := Nat.ne_of_gt htpos
          simp [hne0] at hpos_v
        rw [hempty, Finset.prod_empty])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
    split_ifs with hcond
    · rcases hcond with ⟨htle, hvt, hpt⟩
      have hz : z t = zVal := (hp t htpos).mpr hpt
      have hx1 : x a t (some (w.getVert t.val)) = 1 := by
        dsimp only [x]
        rw [indicatorOfWalk_eq_one_iff, singleAgentPos_self]
        have hle_m : t.val ≤ max 1 w.length := htle.trans (le_max_right _ _)
        simp [hle_m]
      have hset : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = zVal)
          (Classical.decPred _) Finset.univ = {w.getVert t.val} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hxv, _⟩
          have hpos_v : singleAgentPos γ T a w a t = some v := indicatorOfWalk_eq_one_iff.mp hxv
          rw [singleAgentPos_self] at hpos_v
          have hle_m : t.val ≤ max 1 w.length := htle.trans (le_max_right _ _)
          simp only [hle_m, ↓reduceIte] at hpos_v
          exact (Option.some.inj hpos_v).symm
        · rintro rfl
          exact ⟨hvt, hx1, hz⟩
      rw [hset, Finset.prod_singleton]
    · have hempty : @Finset.filter V
          (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = zVal)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hvt, hxv, hz⟩
        have hpt : p t := (hp t htpos).mp hz
        have hpos_v : singleAgentPos γ T a w a t = some v := indicatorOfWalk_eq_one_iff.mp hxv
        rw [singleAgentPos_self] at hpos_v
        split_ifs at hpos_v with hle_m
        have hv_eq : w.getVert t.val = v := Option.some.inj hpos_v
        have htle : t.val ≤ w.length := by
          by_contra hgt
          have hwt : w.getVert t.val = target := w.getVert_of_length_le (le_of_not_ge hgt)
          exact hvt (hv_eq.symm.trans hwt)
        exact hcond ⟨htle, hv_eq ▸ hvt, hpt⟩
      rw [hempty, Finset.prod_empty]
  rw [Finset.prod_congr rfl hstep, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext t
  simp

/-- Multi-agent soundness of `walkHasConfusionSchedule`: for any agent `a : α`, a walk
`w : G.Walk (γ a) target` passing
`walkHasConfusionSchedule Q Qc target (Cc a) B qStar (Δc a) T w` lifts to a genuine `α`-indexed
movement and confusion feasible solution (with zero knockouts and excess agents `b ≠ a` sent to
`none` at `t = 1`) satisfying heterogeneous parameters `C, Cc, Δc`, required `PED` threshold
`SatisfiesRequiredPED Q Qc target qStar x z`, and `minTimeObj x target = max 1 w.length`. -/
theorem walkHasConfusionSchedule_agent_sound {α : Type*} [Fintype V] [Fintype α]
    {G : SimpleGraph V} {Q Qc : V → ℝ} {γ : α → V} {target : V}
    {C Cc : α → ℝ} {B qStar : ℝ} {Δc : α → ℕ} {T : ℕ} {a : α} (w : G.Walk (γ a) target)
    (hfirst : ∀ i < w.length, w.getVert i ≠ target)
    (hsched : walkHasConfusionSchedule Q Qc target (Cc a) B qStar (Δc a) T w = true) :
    ∃ (x : α → Fin (T + 1) → Option V → ℝ)
      (β : α → Fin (T + 1) → ℝ)
      (z : Fin (T + 1) → ℝ)
      (δ : α → Fin (T + 1) → V → ℝ),
      IsMovementFeasible G γ T x ∧
      IsSingleUsedAgent x ∧
      SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧
      SatisfiesExcessAgents x target ∧
      SatisfiesExcessAgentsAction x (fun _ _ _ ↦ 0) β target ∧
      IsConfusionFeasible C Cc B Δc target x (fun _ _ _ ↦ 0) β z δ ∧
      SatisfiesRequiredPED Q Qc target qStar x z ∧
      minTimeObj x target = (max 1 w.length : ℝ) := by
  classical
  obtain ⟨hwT, hTpos, S, hSsub, hSwin, hSbud, hSped⟩ :=
    walkHasConfusionSchedule_eq_true_iff.mp hsched
  let pos := singleAgentPos γ T a w
  let x := indicatorOfWalk pos
  obtain ⟨hxfeas, hsingle, htgt, hexit, hexcess0, hmin⟩ :=
    singleAgentWalk_movement_props γ a w hwT hTpos hfirst
  let β : α → Fin (T + 1) → ℝ := fun b τ ↦ if b = a ∧ τ ∈ S then 1 else 0
  let z : Fin (T + 1) → ℝ := fun t ↦
    if 0 < t.val ∧ ∃ τ ∈ S, max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val then 1 else 0
  let δ : α → Fin (T + 1) → V → ℝ := fun b t v ↦
    if 0 < t.val ∧ v ≠ target then x b t (some v) * z t else 0
  have hβbin : ∀ b τ, Optimization.IsBinary (β b τ) := fun _ _ ↦ Optimization.isBinary_ite _
  have hzbin : ∀ t, Optimization.IsBinary (z t) := fun _ ↦ Optimization.isBinary_ite _
  have hδbin : ∀ b t v, Optimization.IsBinary (δ b t v) := fun b t v ↦ by
    dsimp only [δ, x, pos]
    split_ifs
    · rcases hxfeas.binary b t (some v) with hx | hx <;> rcases hzbin t with hz | hz <;>
        rw [hx, hz] <;> norm_num
    · exact Or.inl rfl
  have hbin : IsBinaryConfusionVars β z δ := ⟨hβbin, hzbin, hδbin⟩
  have hexcess : SatisfiesExcessAgentsAction x (fun _ _ _ ↦ 0) β target := fun b hT ↦ by
    have hα0 : (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (0 : ℝ)) = 0 := by simp
    have hβnn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β b t :=
      Finset.sum_nonneg fun t _ ↦ (hβbin b t).nonneg
    linarith [hexcess0 b hT]
  have hc1 : SatisfiesConfusionActive Δc β z := fun t ht ↦ by
    rw [confusionWindowCount_def]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ Finset.sum_eq_zero fun τ _ ↦ by simp [β, hba])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
    have hrew : (∑ τ ∈ Finset.univ.filter
          (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val), β a τ) =
        ((S.filter fun τ ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val).card : ℝ) := by
      have h1 : ∀ τ : Fin (T + 1), β a τ = if τ ∈ S then 1 else 0 := fun τ ↦ by simp [β]
      simp_rw [h1, Finset.sum_ite_mem]
      have hinter : Finset.univ.filter
            (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val) ∩ S =
          S.filter (fun τ ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val) := by
        ext τ
        simp [and_comm]
      rw [hinter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    by_cases hex : ∃ τ ∈ S, max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val
    · have hz1 : z t = 1 := by
        dsimp only [z]
        split_ifs with h
        · rfl
        · exact absurd ⟨ht, hex⟩ h
      obtain ⟨τ, hτS, hlo, hhi⟩ := hex
      have hpos_card : 1 ≤ (S.filter fun τ ↦
          max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val).card :=
        Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτS, hlo, hhi⟩⟩
      have hcard1 : (S.filter fun τ ↦
          max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val).card = 1 :=
        le_antisymm (hSwin t ht) hpos_card
      rw [hz1, hcard1, Nat.cast_one]
    · have hz0 : z t = 0 := by
        dsimp only [z]
        split_ifs with h
        · exact absurd h.2 hex
        · rfl
      have hempty : (S.filter fun τ ↦
          max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val) = ∅ := by
        ext τ
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hτS hlo hhi
        exact hex ⟨τ, hτS, hlo, hhi⟩
      rw [hz0, hempty, Finset.card_empty, Nat.cast_zero]
  have hc1a : SatisfiesConfusionWhenActive x β := fun b τ hτ ↦ by
    dsimp only [β]
    split_ifs with h
    · rcases h with ⟨rfl, hτS⟩
      have hle_m : τ.val ≤ max 1 w.length := (hSsub τ hτS).2
      have hx0 : x b τ none = 0 := by
        rw [indicatorOfWalk_eq_zero_iff]
        dsimp only [pos]
        rw [singleAgentPos_self]
        simp [hle_m]
      linarith
    · linarith [(hxfeas.binary b τ none).le_one]
  have hbud : SatisfiesActionBudget C Cc B (fun _ _ (_ : V) ↦ 0) β := by
    rw [satisfiesActionBudget_iff]
    have h0 : (∑ b : α, ∑ v : V,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C b * (0 : ℝ)) = 0 := by
      simp
    rw [h0, zero_add]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ Finset.sum_eq_zero fun t _ ↦ by simp [β, hba])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
    have h1 : ∀ t : Fin (T + 1), Cc a * β a t = if t ∈ S then Cc a else 0 := fun t ↦ by
      by_cases htS : t ∈ S <;> simp [β, htS]
    simp_rw [h1, Finset.sum_ite_mem]
    have hinter : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) ∩ S = S := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      exact fun htS ↦ (hSsub t htS).1
    rw [hinter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hSbud
  have hdelta : SatisfiesConfusionDelta target x z δ :=
    (satisfiesConfusionDelta_iff_eq_mul hxfeas.binary hzbin hδbin).mpr fun b t v ht hv ↦ by
      dsimp only [δ]
      split_ifs with h
      · rfl
      · exact absurd ⟨ht, hv⟩ h
  have hcfeas : IsConfusionFeasible C Cc B Δc target x (fun _ _ _ ↦ 0) β z δ :=
    ⟨hbin, hc1, hc1a, hbud, hdelta⟩
  have hped_eq : confusionPathPED Q Qc target x z = walkConfusionPED Q Qc target (Δc a) T w S := by
    rw [confusionPathPED_def, walkConfusionPED_def]
    have hf0 := singleAgent_confusionFactor_eq γ a w Q z 0
      (fun t ↦ ¬ ∃ τ ∈ S, max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val)
      (fun t ht ↦ by
        dsimp only [z]
        split_ifs with h <;> simp_all)
    have hf1 := singleAgent_confusionFactor_eq γ a w Qc z 1
      (fun t ↦ ∃ τ ∈ S, max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val)
      (fun t ht ↦ by
        dsimp only [z]
        split_ifs with h <;> simp_all)
    exact congrArg₂ (· * ·) hf0 hf1
  have hreq : SatisfiesRequiredPED Q Qc target qStar x z := by
    rw [satisfiesRequiredPED_iff, hped_eq]
    exact hSped
  exact ⟨x, β, z, δ, hxfeas, hsingle, htgt, hexit, hexcess0, hexcess, hcfeas, hreq, hmin⟩

/-- Single-agent (`Unit`) soundness of `walkHasConfusionSchedule`: any walk passing
`walkHasConfusionSchedule` induces a `Unit`-agent movement and confusion feasible solution
satisfying `SatisfiesRequiredPED Q Qc target qStar x z` and `minTimeObj x target = max 1
w.length`. -/
theorem walkHasConfusionSchedule_sound [Fintype V]
    {G : SimpleGraph V} {Q Qc : V → ℝ} {target : V} {C₀ Cc₀ B qStar : ℝ}
    {Δc₀ T : ℕ} {s₀ : V} (w : G.Walk s₀ target)
    (hfirst : ∀ i < w.length, w.getVert i ≠ target)
    (hsched : walkHasConfusionSchedule Q Qc target Cc₀ B qStar Δc₀ T w = true) :
    ∃ (x : Unit → Fin (T + 1) → Option V → ℝ)
      (β : Unit → Fin (T + 1) → ℝ)
      (z : Fin (T + 1) → ℝ)
      (δ : Unit → Fin (T + 1) → V → ℝ),
      IsMovementFeasible G (fun _ ↦ s₀) T x ∧
      SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧
      SatisfiesExcessAgentsAction x (fun _ _ _ ↦ 0) β target ∧
      IsConfusionFeasible (fun _ ↦ C₀) (fun _ ↦ Cc₀) B (fun _ ↦ Δc₀) target x
        (fun _ _ _ ↦ 0) β z δ ∧
      SatisfiesRequiredPED Q Qc target qStar x z ∧
      minTimeObj x target = (max 1 w.length : ℝ) := by
  obtain ⟨x, β, z, δ, hx, _, htgt, hexit, _, hexcess, hcfeas, hreq, hmin⟩ :=
    walkHasConfusionSchedule_agent_sound (α := Unit) (γ := fun _ ↦ s₀) (C := fun _ ↦ C₀)
      (Cc := fun _ ↦ Cc₀) (Δc := fun _ ↦ Δc₀) (a := ()) w hfirst hsched
  exact ⟨x, β, z, δ, hx, htgt, hexit, hexcess, hcfeas, hreq, hmin⟩

end ConfusionWalkSchedule

end WalkSchedule

end Papers.arxiv_2106_08826
