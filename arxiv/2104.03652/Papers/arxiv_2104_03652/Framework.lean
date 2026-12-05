module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_03652.Filtering
public import Papers.arxiv_2104_03652.Reformulation

/-!
# Soundness, Invariants, and Epsilon-Global Optimality of the Framework

Monotonicity, feasible-witness invariants, exact infeasibility certification, universal
feasible-point survival, termination `ε`-global optimality, the concrete `HC4Revise` + `CLUTCH`
instantiation (`hc4ClutchStrategies`), and the literal Algorithm 2 execution loop (`alg2Init`,
`alg2Step`, `Alg2Reachable`) for mixed categorical spatial branch-and-bound
(`arXiv:2104.03652v5`, Section 3 `\label{sec:icp-framework}`,
Algorithm 2).

## Main declarations

- `frameworkStep_ub_le`, `frameworkRun_ub_le`, `FrameworkReachable.ub_ne_bot_and_spec`,
  `FrameworkReachable.globalMinVal_le_ub`,
  `FrameworkReachable.ub_eq_top_of_feasibleSet_eq_empty`,
  `FrameworkReachable.ub_le_or_exists_mem_queue`,
  `FrameworkReachable.ub_eq_top_iff_feasibleSet_eq_empty`,
  `FrameworkReachable.epsilon_optimal_of_isGlobalMin`,
  `FrameworkReachable.ub_eq_coe_of_isGlobalMin_zero`,
  `FrameworkReachable.epsilon_optimal_of_nonempty_bddBelow`,
  `FrameworkReachable.epsilon_optimal_of_continuousOn`.
- `hc4ClutchStrategies`, `hc4ClutchStrategies_epsilon_optimal`,
  `hc4ClutchStrategies_fin1_fin2_witness`.
- `IsSingleChildInserter`, `dfsInsertOne`, `isSingleChildInserter_dfsInsertOne`, `alg2Init`,
  `alg2Step`, `Alg2Reachable`, `alg2Step_ub_le`, `Alg2Reachable.ub_ne_bot_and_spec`,
  `Alg2Reachable.ub_le_or_exists_mem_queue`, `Alg2Reachable.ub_eq_top_iff_feasibleSet_eq_empty`,
  `Alg2Reachable.epsilon_optimal_of_isGlobalMin`,
  `Alg2Reachable.epsilon_optimal_of_continuousOn`, `alg2Reachable_fin1_fin2_witness`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{sec:icp-framework}`, `\label{alg:framework}` (Section 3, Algorithm 2):
  `frameworkStep_ub_le`, `frameworkRun_ub_le`, `FrameworkReachable.ub_ne_bot_and_spec`,
  `FrameworkReachable.globalMinVal_le_ub`,
  `FrameworkReachable.ub_eq_top_of_feasibleSet_eq_empty`,
  `FrameworkReachable.ub_le_or_exists_mem_queue`,
  `FrameworkReachable.ub_eq_top_iff_feasibleSet_eq_empty`,
  `FrameworkReachable.epsilon_optimal_of_isGlobalMin`,
  `FrameworkReachable.ub_eq_coe_of_isGlobalMin_zero`,
  `FrameworkReachable.epsilon_optimal_of_nonempty_bddBelow`,
  `FrameworkReachable.epsilon_optimal_of_continuousOn`, `hc4ClutchStrategies`,
  `hc4ClutchStrategies_epsilon_optimal`, `hc4ClutchStrategies_fin1_fin2_witness`,
  `IsSingleChildInserter`, `dfsInsertOne`, `isSingleChildInserter_dfsInsertOne`, `alg2Init`,
  `alg2Step`, `Alg2Reachable`, `alg2Step_ub_le`, `Alg2Reachable.ub_ne_bot_and_spec`,
  `Alg2Reachable.ub_le_or_exists_mem_queue`,
  `Alg2Reachable.ub_eq_top_iff_feasibleSet_eq_empty`,
  `Alg2Reachable.epsilon_optimal_of_isGlobalMin`,
  `Alg2Reachable.epsilon_optimal_of_continuousOn`, `alg2Reachable_fin1_fin2_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Part 3: Soundness, invariants, and epsilon-global optimality of the framework -/

section FrameworkSoundness
variable {ιₓ ιᵧ κ : Type*}

/-- Single-step monotonicity of the incumbent upper bound under `IsUpperBoundRule`:
`(frameworkStep P ε ops st).ub ≤ st.ub`. -/
theorem frameworkStep_ub_le {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} (hUb : IsUpperBoundRule P ops.upperBound)
    (st : FrameworkState ιₓ ιᵧ) : (frameworkStep P ε ops st).ub ≤ st.ub := by
  classical
  cases hext : ops.extract st.queue with
  | none => rw [frameworkStep_of_extract_eq_none P ε ops hext]
  | some node =>
    rcases node with ⟨⟨B, lbPrev⟩, rest⟩
    by_cases hprev : IsPrunedByBound st.ub lbPrev ε
    · rw [frameworkStep_of_pruned_prev P ε ops hext hprev]
    · by_cases hcurr : IsPrunedByBound st.ub (ops.lowerBound B) ε
      · rw [frameworkStep_of_pruned_curr P ε ops hext hprev hcurr]
      · cases hbox : clutchProd P.catalog (ops.filter st.ub B) with
        | bot => rw [frameworkStep_of_clutch_eq_bot P ε ops hext hprev hcurr hbox]
        | coe s =>
          rw [frameworkStep_of_clutch_eq_coe P ε ops hext hprev hcurr hbox]; exact hUb.1 st.ub s

/-- Bounded-step monotonicity of the incumbent upper bound under `IsUpperBoundRule`:
`(frameworkRun P ε ops n st).ub ≤ st.ub`. -/
theorem frameworkRun_ub_le {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} (hUb : IsUpperBoundRule P ops.upperBound)
    (n : ℕ) (st : FrameworkState ιₓ ιᵧ) : (frameworkRun P ε ops n st).ub ≤ st.ub := by
  induction n generalizing st with
  | zero => exact le_rfl
  | succ n ih =>
    rw [frameworkRun_succ]
    split_ifs; exacts [le_rfl, (ih _).trans (frameworkStep_ub_le hUb st)]

namespace FrameworkReachable

/-- Incumbent witness invariant: under `IsUpperBoundRule`, every reachable state `st` satisfies
`st.ub ≠ ⊥`, and either `st.ub = ⊤` or `st.ub` equals `(P.obj z.1 z.2 : EReal)` for an actual
feasible point `z ∈ P.feasibleSet`. -/
theorem ub_ne_bot_and_spec {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hUb : IsUpperBoundRule P ops.upperBound) (hr : FrameworkReachable P ε ops st) :
    st.ub ≠ ⊥ ∧ (st.ub = ⊤ ∨ ∃ z ∈ P.feasibleSet, st.ub = (P.obj z.1 z.2 : EReal)) := by
  induction hr with
  | init => exact ⟨top_ne_bot, Or.inl rfl⟩
  | @step st₀ _ ih =>
    classical
    cases hext : ops.extract st₀.queue with
    | none => rwa [frameworkStep_of_extract_eq_none P ε ops hext]
    | some node =>
      rcases node with ⟨⟨B, lbPrev⟩, rest⟩
      by_cases hprev : IsPrunedByBound st₀.ub lbPrev ε
      · rwa [frameworkStep_of_pruned_prev P ε ops hext hprev]
      · by_cases hcurr : IsPrunedByBound st₀.ub (ops.lowerBound B) ε
        · rwa [frameworkStep_of_pruned_curr P ε ops hext hprev hcurr]
        · cases hbox : clutchProd P.catalog (ops.filter st₀.ub B) with
          | bot => rwa [frameworkStep_of_clutch_eq_bot P ε ops hext hprev hcurr hbox]
          | coe s =>
            rw [frameworkStep_of_clutch_eq_coe P ε ops hext hprev hcurr hbox]; dsimp only
            rcases lt_or_eq_of_le (hUb.1 st₀.ub s) with hlt | heq
            · obtain ⟨z, hzF, hzobj⟩ := hUb.2 st₀.ub s hlt
              exact ⟨hzobj ▸ EReal.coe_ne_bot _, Or.inr ⟨z, hzF, hzobj.symm⟩⟩
            · rwa [heq]

/-- Every reachable state incumbent upper-bounds the global optimal value `P.globalMinVal`. -/
theorem globalMinVal_le_ub {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hUb : IsUpperBoundRule P ops.upperBound) (hr : FrameworkReachable P ε ops st) :
    P.globalMinVal ≤ st.ub := by
  rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, hobj⟩
  · exact htop ▸ le_top
  · exact hobj ▸ P.globalMinVal_le_of_isFeasible (P.mem_feasibleSet_iff.1 hzF)

/-- Infeasibility invariance: if `P.feasibleSet = ∅` and `IsUpperBoundRule P ops.upperBound`, then
`st.ub = ⊤` at every reachable state `st`. -/
theorem ub_eq_top_of_feasibleSet_eq_empty {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hUb : IsUpperBoundRule P ops.upperBound) (hr : FrameworkReachable P ε ops st)
    (hemp : P.feasibleSet = ∅) : st.ub = ⊤ := by
  rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, _⟩
  · exact htop
  · rw [hemp] at hzF; cases hzF

/-- Universal feasible-point survival invariant of the branch-and-bound framework: for every
reachable state `st` and every feasible point `z ∈ P.feasibleSet`, either the incumbent satisfies
`st.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal)`, or some active queue node `(B, lb)` contains `z`
with `lb ≤ (P.obj z.1 z.2 : EReal)`. -/
theorem ub_le_or_exists_mem_queue {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P ε ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P ε ops st) {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hzF : z ∈ P.feasibleSet) :
    st.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal) ∨
      ∃ item ∈ st.queue, z ∈ item.1 ∧ item.2 ≤ (P.obj z.1 z.2 : EReal) := by
  induction hr with
  | init =>
    refine Or.inr ⟨(P.initialBox, ⊥), by simp, ?_, bot_le⟩
    have hfeas := P.isFeasible_iff.1 (P.mem_feasibleSet_iff.1 hzF)
    exact P.mem_initialBox_iff.2 ⟨hfeas.1, hfeas.2.1⟩
  | @step st₀ _ ih =>
    rcases ih with hle | ⟨item₀, hitem₀_q, hz₀, hlb₀⟩
    · exact Or.inl ((frameworkStep_ub_le hUb st₀).trans hle)
    · by_cases hle_now : st₀.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal)
      · exact Or.inl ((frameworkStep_ub_le hUb st₀).trans hle_now)
      · have hlt_now : ((P.obj z.1 z.2 + ε : ℝ) : EReal) < st₀.ub := lt_of_not_ge hle_now
        cases hext : ops.extract st₀.queue with
        | none =>
          exact absurd ((hExt.eq_none_iff st₀.queue).1 hext) (List.ne_nil_of_mem hitem₀_q)
        | some node =>
          rcases node with ⟨⟨B, lbPrev⟩, rest⟩
          rcases (hExt.mem_iff_of_eq_some hext item₀).1 hitem₀_q with heq_item | hmem_rest
          · rw [heq_item] at hz₀ hlb₀
            have hnot_prev : ¬ IsPrunedByBound st₀.ub lbPrev ε := fun hp ↦
              (not_le_of_gt (lt_add_of_isPrunedByBound hp hlb₀)) hlt_now.le
            have hlb_curr : ops.lowerBound B ≤ (P.obj z.1 z.2 : EReal) := hLb B z hz₀ hzF
            have hnot_curr : ¬ IsPrunedByBound st₀.ub (ops.lowerBound B) ε := fun hp ↦
              (not_le_of_gt (lt_add_of_isPrunedByBound hp hlb_curr)) hlt_now.le
            have hfeas := P.isFeasible_iff.1 (P.mem_feasibleSet_iff.1 hzF)
            have hz_clutch : z ∈ clutchProd P.catalog (ops.filter st₀.ub B) :=
              (isContractor_clutchProd P.catalog).mem_of_mem ((hFilt st₀.ub).mem_of_mem hz₀
                ⟨P.mem_constraintSet_iff.2 hfeas.2.2.1, P.mem_cutoffSet_iff.2 hlt_now.le⟩)
                hfeas.2.2.2
            cases hbox : clutchProd P.catalog (ops.filter st₀.ub B) with
            | bot => rw [hbox] at hz_clutch; cases hz_clutch
            | coe s =>
              rw [hbox] at hz_clutch
              rw [frameworkStep_of_clutch_eq_coe P ε ops hext hnot_prev hnot_curr hbox]; dsimp only
              rcases hBr.subset_union s hz_clutch with hbr₁ | hbr₂
              · exact Or.inr ⟨_, hIns.mem_left rest _ _,
                  (isContractor_clutchProd P.catalog).mem_of_mem hbr₁ hfeas.2.2.2, hlb_curr⟩
              · exact Or.inr ⟨_, hIns.mem_right rest _ _,
                  (isContractor_clutchProd P.catalog).mem_of_mem hbr₂ hfeas.2.2.2, hlb_curr⟩
          · have hsurv : ∃ item ∈ rest, z ∈ item.1 ∧ item.2 ≤ (P.obj z.1 z.2 : EReal) :=
              ⟨item₀, hmem_rest, hz₀, hlb₀⟩
            by_cases hprev : IsPrunedByBound st₀.ub lbPrev ε
            · rw [frameworkStep_of_pruned_prev P ε ops hext hprev]; exact Or.inr hsurv
            · by_cases hcurr : IsPrunedByBound st₀.ub (ops.lowerBound B) ε
              · rw [frameworkStep_of_pruned_curr P ε ops hext hprev hcurr]; exact Or.inr hsurv
              · cases hbox : clutchProd P.catalog (ops.filter st₀.ub B) with
                | bot =>
                  rw [frameworkStep_of_clutch_eq_bot P ε ops hext hprev hcurr hbox]
                  exact Or.inr hsurv
                | coe s =>
                  rw [frameworkStep_of_clutch_eq_coe P ε ops hext hprev hcurr hbox]
                  exact Or.inr ⟨item₀, hIns.mem_of_mem_rest _ _ hmem_rest, hz₀, hlb₀⟩

/-- Exact infeasibility characterization upon termination (`st.queue = []`): `st.ub = ⊤` if and
only if `P.feasibleSet = ∅`. -/
theorem ub_eq_top_iff_feasibleSet_eq_empty {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P ε ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P ε ops st) (hnil : st.queue = []) :
    st.ub = ⊤ ↔ P.feasibleSet = ∅ := by
  refine ⟨fun htop ↦ eq_empty_iff_forall_notMem.2 fun z hzF ↦ ?_,
    hr.ub_eq_top_of_feasibleSet_eq_empty hUb⟩
  rcases hr.ub_le_or_exists_mem_queue hExt hIns hLb hFilt hUb hBr hzF with hle | ⟨_, hmem, _⟩
  · rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
  · rw [hnil] at hmem; cases hmem

/-- Main epsilon-global optimality theorem upon termination (`st.queue = []`) when `P` attains a
global minimizer `(xStar, yStar)`: `st.ub` is a finite feasible objective value `r` satisfying
`P.obj xStar yStar ≤ r` and `r - P.obj xStar yStar ≤ ε`. -/
theorem epsilon_optimal_of_isGlobalMin {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P ε ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P ε ops st) (hnil : st.queue = [])
    {xStar : ιₓ → ℝ} {yStar : ιᵧ → ℝ} (hmin : P.IsGlobalMin xStar yStar) :
    ∃ r : ℝ, st.ub = (r : EReal) ∧ (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
      P.obj xStar yStar ≤ r ∧ r - P.obj xStar yStar ≤ ε := by
  have hle_ub : st.ub ≤ ((P.obj xStar yStar + ε : ℝ) : EReal) := by
    rcases hr.ub_le_or_exists_mem_queue hExt hIns hLb hFilt hUb hBr
        (show (xStar, yStar) ∈ P.feasibleSet from P.mem_feasibleSet_iff.2 hmin.1) with
      hle | ⟨_, hmem, _⟩
    · exact hle
    · rw [hnil] at hmem; cases hmem
  rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, hzobj⟩
  · rw [htop, top_le_iff] at hle_ub; exact absurd hle_ub (EReal.coe_ne_top _)
  · refine ⟨P.obj z.1 z.2, hzobj, ⟨z, hzF, rfl⟩,
      hmin.2 z.1 z.2 (P.mem_feasibleSet_iff.1 hzF), ?_⟩
    rw [hzobj, EReal.coe_le_coe_iff] at hle_ub; linarith

/-- Exact global optimality at tolerance `ε = 0` when `P` attains a global minimizer
`(xStar, yStar)` and `st.queue = []`: `st.ub = (P.obj xStar yStar : EReal)`. -/
theorem ub_eq_coe_of_isGlobalMin_zero {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P 0 ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P 0 ops st) (hnil : st.queue = [])
    {xStar : ιₓ → ℝ} {yStar : ιᵧ → ℝ} (hmin : P.IsGlobalMin xStar yStar) :
    st.ub = (P.obj xStar yStar : EReal) := by
  obtain ⟨r, hub, _, hge, hle⟩ :=
    hr.epsilon_optimal_of_isGlobalMin hExt hIns hLb hFilt hUb hBr hnil hmin
  have hr_eq : r = P.obj xStar yStar := by linarith
  rw [hub, hr_eq]

/-- General infimal epsilon-global optimality upon termination (`st.queue = []`) without
assuming attainment: whenever `P.feasibleSet` is nonempty and the objective image is bounded below,
`st.ub` is a finite feasible objective value `r` within `ε` of the infimum. -/
theorem epsilon_optimal_of_nonempty_bddBelow {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P ε ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P ε ops st) (hnil : st.queue = [])
    (hne : P.feasibleSet.Nonempty)
    (hbdd : BddBelow ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2) '' P.feasibleSet)) :
    ∃ r : ℝ, st.ub = (r : EReal) ∧ (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
      sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2) '' P.feasibleSet) ≤ r ∧
      r - sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2) '' P.feasibleSet) ≤ ε := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hle_z₀ : st.ub ≤ ((P.obj z₀.1 z₀.2 + ε : ℝ) : EReal) := by
    rcases hr.ub_le_or_exists_mem_queue hExt hIns hLb hFilt hUb hBr hz₀ with hle | ⟨_, hmem, _⟩
    · exact hle
    · rw [hnil] at hmem; cases hmem
  rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, hzobj⟩
  · rw [htop, top_le_iff] at hle_z₀; exact absurd hle_z₀ (EReal.coe_ne_top _)
  · refine ⟨P.obj z.1 z.2, hzobj, ⟨z, hzF, rfl⟩, csInf_le hbdd ⟨z, hzF, rfl⟩, ?_⟩
    have hlow : P.obj z.1 z.2 - ε ≤
        sInf ((fun z' : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z'.1 z'.2) '' P.feasibleSet) := by
      refine le_csInf ⟨P.obj z₀.1 z₀.2, z₀, hz₀, rfl⟩ ?_
      rintro _ ⟨w, hwF, rfl⟩
      rcases hr.ub_le_or_exists_mem_queue hExt hIns hLb hFilt hUb hBr hwF with hle | ⟨_, hmem, _⟩
      · rw [hzobj, EReal.coe_le_coe_iff] at hle; linarith
      · rw [hnil] at hmem; cases hmem
    linarith

/-- Compact-continuous termination corollary: whenever `P.feasibleSet` is nonempty and `P.obj` and
`P.constr` are continuous in `x` on `P.boxX` for each catalog item `y ∈ P.catalog`, any terminated
state (`st.queue = []`) yields a finite feasible `ε`-optimal incumbent relative to a Weierstrass
global minimizer `(xStar, yStar)`. -/
theorem epsilon_optimal_of_continuousOn {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
    (hLb : IsLowerBoundRule P ops.lowerBound) (hFilt : IsDynamicFilterRule P ε ops.filter)
    (hUb : IsUpperBoundRule P ops.upperBound) (hBr : IsBranchRule ops.branch)
    (hr : FrameworkReachable P ε ops st) (hnil : st.queue = [])
    (hne : P.feasibleSet.Nonempty)
    (hobj : ∀ y ∈ P.catalog, ContinuousOn (fun x ↦ P.obj x y) P.boxX)
    (hconstr : ∀ y ∈ P.catalog, ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) :
    ∃ (xStar : ιₓ → ℝ) (yStar : ιᵧ → ℝ) (r : ℝ),
      P.IsGlobalMin xStar yStar ∧ st.ub = (r : EReal) ∧
      (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
      P.obj xStar yStar ≤ r ∧ r - P.obj xStar yStar ≤ ε := by
  obtain ⟨xStar, yStar, hmin, _⟩ := P.exists_isGlobalMin_of_nonempty hne hobj hconstr
  obtain ⟨r, hub, hz, hge, hle⟩ :=
    hr.epsilon_optimal_of_isGlobalMin hExt hIns hLb hFilt hUb hBr hnil hmin
  exact ⟨xStar, yStar, r, hmin, hub, hz, hge, hle⟩

end FrameworkReachable

/-! #### Concrete `HC4Revise` + `CLUTCH` strategy instantiation -/

/-- Concrete `FrameworkStrategies` realization combining priority extraction (favoring smallest
finite lower bounds), `intervalExprLowerBound`, `hc4ProblemFilter`, `midpointUpperBound`,
`largestWidthBranch`, and `bfsInsertChildren`. -/
noncomputable def hc4ClutchStrategies [Fintype ιₓ] [DecidableEq ιₓ]
    [Fintype ιᵧ] [DecidableEq ιᵧ] [Nonempty (ιₓ ⊕ ιᵧ)]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ))) : FrameworkStrategies ιₓ ιᵧ where
  extract := priorityExtract (fun item ↦ match item.2 with | (r : ℝ) => -r | _ => 0)
  lowerBound := intervalExprLowerBound eObj
  filter := hc4ProblemFilter P ε eObj constraints
  upperBound := midpointUpperBound P
  branch := largestWidthBranch
  insertChildren := bfsInsertChildren

/-- Unconditional soundness and epsilon-global optimality for `hc4ClutchStrategies`: given exact
syntax-tree representations `eObj` and `constraints` of `P.obj` and `P.constr`, every terminated
state (`st.queue = []`) certifies infeasibility (`st.ub = ⊤ ↔ P.feasibleSet = ∅`) and achieves
`ε`-global optimality at any global minimizer `(xStar, yStar)`. -/
theorem hc4ClutchStrategies_epsilon_optimal [Fintype ιₓ] [DecidableEq ιₓ]
    [Fintype ιᵧ] [DecidableEq ιᵧ] [Nonempty (ιₓ ⊕ ιᵧ)]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ)))
    (heObj : ∀ x y, eObj.eval (Sum.elim x y) = P.obj x y)
    (hcon : ∀ p ∈ constraints, ∀ x y, p.2.eval (Sum.elim x y) = P.constr x y p.1)
    {st : FrameworkState ιₓ ιᵧ}
    (hr : FrameworkReachable P ε (hc4ClutchStrategies P ε eObj constraints) st)
    (hnil : st.queue = []) :
    (st.ub = ⊤ ↔ P.feasibleSet = ∅) ∧
      (∀ xStar yStar, P.IsGlobalMin xStar yStar →
        ∃ r : ℝ, st.ub = (r : EReal) ∧ (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
          P.obj xStar yStar ≤ r ∧ r - P.obj xStar yStar ≤ ε) := by
  have hExt : IsQueueExtractor (hc4ClutchStrategies P ε eObj constraints).extract :=
    isQueueExtractor_priorityExtract _
  have hIns : IsChildInserter (hc4ClutchStrategies P ε eObj constraints).insertChildren :=
    isChildInserter_bfsInsertChildren
  have hLb : IsLowerBoundRule P (hc4ClutchStrategies P ε eObj constraints).lowerBound :=
    isLowerBoundRule_intervalExprLowerBound P heObj
  have hFilt : IsDynamicFilterRule P ε (hc4ClutchStrategies P ε eObj constraints).filter :=
    isDynamicFilterRule_hc4ProblemFilter P ε heObj hcon
  have hUb : IsUpperBoundRule P (hc4ClutchStrategies P ε eObj constraints).upperBound :=
    isUpperBoundRule_midpointUpperBound P
  have hBr : IsBranchRule (hc4ClutchStrategies P ε eObj constraints).branch :=
    isBranchRule_largestWidthBranch
  refine ⟨hr.ub_eq_top_iff_feasibleSet_eq_empty hExt hIns hLb hFilt hUb hBr hnil,
    fun xStar yStar hmin ↦ hr.epsilon_optimal_of_isGlobalMin hExt hIns hLb hFilt hUb hBr hnil hmin⟩

/-! #### Literal Algorithm 2 execution loop with pre-filtering and child pruning -/

/-- Single-child insertion specification: `insertOne rest c` has exact set membership
`{c} ∪ {x | x ∈ rest}`. -/
def IsSingleChildInserter {α : Type*} (insertOne : List α → α → List α) : Prop :=
  ∀ rest c x, x ∈ insertOne rest c ↔ x = c ∨ x ∈ rest
/-- Unfolded definition of `IsSingleChildInserter`. -/
theorem isSingleChildInserter_def {α : Type*} (insertOne : List α → α → List α) :
    IsSingleChildInserter insertOne = (∀ rest c x, x ∈ insertOne rest c ↔ x = c ∨ x ∈ rest) := by
  rfl
@[simp, grind =] theorem isSingleChildInserter_iff {α : Type*} {insertOne : List α → α → List α} :
    IsSingleChildInserter insertOne ↔ ∀ rest c x, x ∈ insertOne rest c ↔ x = c ∨ x ∈ rest :=
  Iff.rfl
/-- Inserted child membership in `insertOne rest c`. -/
theorem IsSingleChildInserter.mem_self {α : Type*} {insertOne : List α → α → List α}
    (h : IsSingleChildInserter insertOne) (rest : List α) (c : α) : c ∈ insertOne rest c :=
  (h rest c c).2 (Or.inl rfl)
/-- Residual queue preservation under `insertOne rest c`. -/
theorem IsSingleChildInserter.mem_of_mem_rest {α : Type*} {insertOne : List α → α → List α}
    (h : IsSingleChildInserter insertOne) {rest : List α} (c : α) {x : α} (hx : x ∈ rest) :
    x ∈ insertOne rest c := (h rest c x).2 (Or.inr hx)

/-- Depth-first single-child insertion prepending `c` onto `rest`. -/
def dfsInsertOne {α : Type*} (rest : List α) (c : α) : List α := c :: rest

/-- Unfolded list-cons definition of `dfsInsertOne`. -/
@[simp] theorem dfsInsertOne_def {α : Type*} (rest : List α) (c : α) :
    dfsInsertOne rest c = c :: rest := by rfl

/-- `dfsInsertOne` satisfies `IsSingleChildInserter`. -/
theorem isSingleChildInserter_dfsInsertOne {α : Type*} :
    IsSingleChildInserter (dfsInsertOne (α := α)) := fun rest c x ↦ by
  simp only [dfsInsertOne_def, List.mem_cons]

/-- Literal Algorithm 2 initialization: contracts `P.initialBox` via `ops.filter ⊤` and
`clutchProd P.catalog`, evaluates `ops.lowerBound` on `D`, and enqueues `[(D, ops.lowerBound D)]`
unless `D = ⊥`. -/
noncomputable def alg2Init (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ops : FrameworkStrategies ιₓ ιᵧ) :
    FrameworkState ιₓ ιᵧ :=
  let D := clutchProd P.catalog (ops.filter ⊤ P.initialBox)
  ⟨⊤, match D with | ⊥ => [] | _ => [(D, ops.lowerBound D)]⟩
@[simp] theorem alg2Init_ub (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (ops : FrameworkStrategies ιₓ ιᵧ) : (alg2Init P ops).ub = ⊤ := by rfl
/-- Initial worklist queue produced by `alg2Init`. -/
theorem alg2Init_queue (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ops : FrameworkStrategies ιₓ ιᵧ) :
    (alg2Init P ops).queue = let D := clutchProd P.catalog (ops.filter ⊤ P.initialBox)
      match D with | ⊥ => [] | _ => [(D, ops.lowerBound D)] := by rfl

/-- Literal single iteration of Algorithm 2: extracts `(B, lbPrev)`, prunes against `st.ub - ε`,
discards `⊥`, updates `ub'`, bisects `s`, filters and `CLUTCH`-contracts children at `ub'`,
evaluates `lbᵢ`, prunes empty or dominated children, and inserts survivors via
`ops.insertChildren` or `insertOne`. -/
noncomputable def alg2Step (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ)
    (insertOne : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal → List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal))
    (st : FrameworkState ιₓ ιᵧ) : FrameworkState ιₓ ιᵧ :=
  match ops.extract st.queue with
  | none => st
  | some ((B, lbPrev), rest) => by
    classical
    exact if IsPrunedByBound st.ub lbPrev ε then ⟨st.ub, rest⟩
      else match B with
        | ⊥ => ⟨st.ub, rest⟩
        | (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) =>
          let ub' := ops.upperBound st.ub s; let b := ops.branch s
          let f₁ := clutchProd P.catalog (ops.filter ub' b.1)
          let f₂ := clutchProd P.catalog (ops.filter ub' b.2)
          let lb₁ := ops.lowerBound f₁; let lb₂ := ops.lowerBound f₂
          let k₁ := ¬ (f₁ = ⊥ ∨ IsPrunedByBound ub' lb₁ ε)
          let k₂ := ¬ (f₂ = ⊥ ∨ IsPrunedByBound ub' lb₂ ε)
          ⟨ub', if k₁ then if k₂ then ops.insertChildren rest (f₁, lb₁) (f₂, lb₂)
              else insertOne rest (f₁, lb₁)
            else if k₂ then insertOne rest (f₂, lb₂) else rest⟩

/-- Inductive reachability of Algorithm 2 states from `alg2Init P ops` under `alg2Step`. -/
inductive Alg2Reachable (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ)
    (insertOne : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal → List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)) :
    FrameworkState ιₓ ιᵧ → Prop where
  /-- The initial pre-filtered state `alg2Init P ops` is reachable. -/
  | init : Alg2Reachable P ε ops insertOne (alg2Init P ops)
  /-- Reachability is preserved by `alg2Step P ε ops insertOne`. -/
  | step {st : FrameworkState ιₓ ιᵧ} : Alg2Reachable P ε ops insertOne st →
      Alg2Reachable P ε ops insertOne (alg2Step P ε ops insertOne st)

/-- Single-step monotonicity of the incumbent upper bound in Algorithm 2 under
`IsUpperBoundRule`: `(alg2Step P ε ops insertOne st).ub ≤ st.ub`. -/
theorem alg2Step_ub_le {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ}
    {insertOne : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal → List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
    (hUb : IsUpperBoundRule P ops.upperBound) (st : FrameworkState ιₓ ιᵧ) :
    (alg2Step P ε ops insertOne st).ub ≤ st.ub := by
  dsimp only [alg2Step]
  cases hext : ops.extract st.queue with
  | none => exact le_rfl
  | some node =>
    rcases node with ⟨⟨B, lbPrev⟩, rest⟩; dsimp only; split_ifs
    · exact le_rfl
    · cases B with
      | bot => exact le_rfl
      | coe s => exact hUb.1 st.ub s

namespace Alg2Reachable
variable {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ} {ops : FrameworkStrategies ιₓ ιᵧ}
  {insertOne : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal → List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
  {st : FrameworkState ιₓ ιᵧ}

/-- Incumbent witness invariant for Algorithm 2: under `IsUpperBoundRule`, every reachable state
`st` satisfies `st.ub ≠ ⊥`, and either `st.ub = ⊤` or `st.ub = (P.obj z.1 z.2 : EReal)` for some
feasible `z ∈ P.feasibleSet`. -/
theorem ub_ne_bot_and_spec (hUb : IsUpperBoundRule P ops.upperBound)
    (hr : Alg2Reachable P ε ops insertOne st) :
    st.ub ≠ ⊥ ∧ (st.ub = ⊤ ∨ ∃ z ∈ P.feasibleSet, st.ub = (P.obj z.1 z.2 : EReal)) := by
  induction hr with
  | init => exact ⟨top_ne_bot, Or.inl rfl⟩
  | @step st₀ _ ih =>
    dsimp only [alg2Step]
    cases hext : ops.extract st₀.queue with
    | none => exact ih
    | some node =>
      rcases node with ⟨⟨B, lbPrev⟩, rest⟩; dsimp only; split_ifs
      · exact ih
      · cases B with
        | bot => exact ih
        | coe s =>
          dsimp only [Interval.coe, WithBot.some]
          rcases lt_or_eq_of_le (hUb.1 st₀.ub s) with hlt | heq
          · obtain ⟨z, hzF, hzobj⟩ := hUb.2 st₀.ub s hlt
            exact ⟨hzobj ▸ EReal.coe_ne_bot _, Or.inr ⟨z, hzF, hzobj.symm⟩⟩
          · rwa [heq]

private lemma alg2_child_survives (hLb : IsLowerBoundRule P ops.lowerBound)
    (hFilt : IsDynamicFilterRule P ε ops.filter) {ub' : EReal} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)}
    (hzF : z ∈ P.feasibleSet) (hlt : ((P.obj z.1 z.2 + ε : ℝ) : EReal) < ub')
    {child : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hz_child : z ∈ child) :
    let f := clutchProd P.catalog (ops.filter ub' child); let lb := ops.lowerBound f
    z ∈ f ∧ lb ≤ (P.obj z.1 z.2 : EReal) ∧ ¬ (f = ⊥ ∨ IsPrunedByBound ub' lb ε) := by
  have hfeas := P.isFeasible_iff.1 (P.mem_feasibleSet_iff.1 hzF)
  have hz_f : z ∈ clutchProd P.catalog (ops.filter ub' child) :=
    (isContractor_clutchProd P.catalog).mem_of_mem ((hFilt ub').mem_of_mem hz_child
      ⟨P.mem_constraintSet_iff.2 hfeas.2.2.1, P.mem_cutoffSet_iff.2 hlt.le⟩) hfeas.2.2.2
  have hne : clutchProd P.catalog (ops.filter ub' child) ≠ ⊥ :=
    fun h ↦ by rw [h] at hz_f; cases hz_f
  have hlb := hLb _ z hz_f hzF
  exact ⟨hz_f, hlb, not_or.2 ⟨hne, fun p ↦ (not_le_of_gt (lt_add_of_isPrunedByBound p hlb)) hlt.le⟩⟩

section Alg2QueueOps
variable (hExt : IsQueueExtractor ops.extract) (hIns : IsChildInserter ops.insertChildren)
  (hOne : IsSingleChildInserter insertOne) (hLb : IsLowerBoundRule P ops.lowerBound)
  (hFilt : IsDynamicFilterRule P ε ops.filter) (hUb : IsUpperBoundRule P ops.upperBound)
  (hBr : IsBranchRule ops.branch)
include hExt hIns hOne hLb hFilt hUb hBr

/-- Universal feasible-point survival invariant for Algorithm 2: for every reachable state `st` and
feasible `z ∈ P.feasibleSet`, either `st.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal)`, or some active
queue node `(B, lb)` contains `z` with `lb ≤ (P.obj z.1 z.2 : EReal)`. -/
theorem ub_le_or_exists_mem_queue (hr : Alg2Reachable P ε ops insertOne st)
    {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hzF : z ∈ P.feasibleSet) :
    st.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal) ∨
      ∃ item ∈ st.queue, z ∈ item.1 ∧ item.2 ≤ (P.obj z.1 z.2 : EReal) := by
  classical
  induction hr with
  | init =>
    have hfeas := P.isFeasible_iff.1 (P.mem_feasibleSet_iff.1 hzF)
    have hz_D : z ∈ clutchProd P.catalog (ops.filter ⊤ P.initialBox) :=
      (isContractor_clutchProd P.catalog).mem_of_mem
        ((hFilt ⊤).mem_of_mem (P.mem_initialBox_iff.2 ⟨hfeas.1, hfeas.2.1⟩)
          ⟨P.mem_constraintSet_iff.2 hfeas.2.2.1, P.mem_cutoffSet_iff.2 le_top⟩) hfeas.2.2.2
    rw [alg2Init_queue]; dsimp only
    cases hD : clutchProd P.catalog (ops.filter ⊤ P.initialBox) with
    | bot => rw [hD] at hz_D; cases hz_D
    | coe sD =>
      refine Or.inr ⟨(↑sD, ops.lowerBound ↑sD), ?_, hD ▸ hz_D, hD ▸ hLb _ z hz_D hzF⟩
      dsimp only [Interval.coe, WithBot.some]; exact List.mem_singleton.2 rfl
  | @step st₀ _ ih =>
    rcases ih with hle | ⟨item₀, hitem₀_q, hz₀, hlb₀⟩
    · exact Or.inl ((alg2Step_ub_le hUb st₀).trans hle)
    · by_cases hle_now : st₀.ub ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal)
      · exact Or.inl ((alg2Step_ub_le hUb st₀).trans hle_now)
      · have hlt_now : ((P.obj z.1 z.2 + ε : ℝ) : EReal) < st₀.ub := lt_of_not_ge hle_now
        cases hext : ops.extract st₀.queue with
        | none => exact absurd ((hExt.eq_none_iff st₀.queue).1 hext) (List.ne_nil_of_mem hitem₀_q)
        | some node =>
          rcases node with ⟨⟨B, lbPrev⟩, rest⟩
          dsimp only [alg2Step]; rw [hext]; dsimp only
          rcases (hExt.mem_iff_of_eq_some hext item₀).1 hitem₀_q with heq_item | hmem_rest
          · rw [heq_item] at hz₀ hlb₀
            have hnot_prev : ¬ IsPrunedByBound st₀.ub lbPrev ε := fun hp ↦
              (not_le_of_gt (lt_add_of_isPrunedByBound hp hlb₀)) hlt_now.le
            rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot_prev]
            cases hB : B with
            | bot => rw [hB] at hz₀; cases hz₀
            | coe s =>
              dsimp only [Interval.coe, WithBot.some]
              by_cases hle_ub' : ops.upperBound st₀.ub s ≤ ((P.obj z.1 z.2 + ε : ℝ) : EReal)
              · exact Or.inl hle_ub'
              · have hlt_ub' : ((P.obj z.1 z.2 + ε : ℝ) : EReal) < ops.upperBound st₀.ub s :=
                  lt_of_not_ge hle_ub'
                rcases hBr.subset_union s (hB ▸ hz₀) with hbr₁ | hbr₂
                · obtain ⟨hz₁, hlb₁, hk₁⟩ := alg2_child_survives hLb hFilt hzF hlt_ub' hbr₁
                  refine Or.inr ⟨(_, _), ?_, hz₁, hlb₁⟩
                  split_ifs
                  all_goals first
                    | exact hIns.mem_left rest _ _
                    | exact hOne.mem_self rest _
                · obtain ⟨hz₂, hlb₂, hk₂⟩ := alg2_child_survives hLb hFilt hzF hlt_ub' hbr₂
                  refine Or.inr ⟨(_, _), ?_, hz₂, hlb₂⟩
                  split_ifs
                  all_goals first
                    | exact hIns.mem_right rest _ _
                    | exact hOne.mem_self rest _
          · split_ifs
            · exact Or.inr ⟨item₀, hmem_rest, hz₀, hlb₀⟩
            · cases B with
              | bot => exact Or.inr ⟨item₀, hmem_rest, hz₀, hlb₀⟩
              | coe s =>
                dsimp only [Interval.coe, WithBot.some]
                refine Or.inr ⟨item₀, ?_, hz₀, hlb₀⟩
                split_ifs
                all_goals first
                  | exact hIns.mem_of_mem_rest _ _ hmem_rest
                  | exact hOne.mem_of_mem_rest _ hmem_rest
                  | exact hmem_rest

/-- Exact infeasibility characterization for Algorithm 2 upon termination (`st.queue = []`):
`st.ub = ⊤` if and only if `P.feasibleSet = ∅`. -/
theorem ub_eq_top_iff_feasibleSet_eq_empty (hr : Alg2Reachable P ε ops insertOne st)
    (hnil : st.queue = []) : st.ub = ⊤ ↔ P.feasibleSet = ∅ := by
  refine ⟨fun htop ↦ eq_empty_iff_forall_notMem.2 fun z hzF ↦ ?_, fun hemp ↦ ?_⟩
  · rcases hr.ub_le_or_exists_mem_queue hExt hIns hOne hLb hFilt hUb hBr hzF with hle | ⟨_, h, _⟩
    · rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
    · rw [hnil] at h; cases h
  · rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, _⟩
    · exact htop
    · rw [hemp] at hzF; cases hzF

/-- Main epsilon-global optimality theorem for Algorithm 2 upon termination (`st.queue = []`)
when `P` attains `(xStar, yStar)`. -/
theorem epsilon_optimal_of_isGlobalMin (hr : Alg2Reachable P ε ops insertOne st)
    (hnil : st.queue = []) {xStar : ιₓ → ℝ} {yStar : ιᵧ → ℝ} (hmin : P.IsGlobalMin xStar yStar) :
    ∃ r : ℝ, st.ub = (r : EReal) ∧ (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
      P.obj xStar yStar ≤ r ∧ r - P.obj xStar yStar ≤ ε := by
  have hle_ub : st.ub ≤ ((P.obj xStar yStar + ε : ℝ) : EReal) := by
    rcases hr.ub_le_or_exists_mem_queue hExt hIns hOne hLb hFilt hUb hBr
        (show (xStar, yStar) ∈ P.feasibleSet from P.mem_feasibleSet_iff.2 hmin.1) with hle | ⟨_, h,
          _⟩
    · exact hle
    · rw [hnil] at h; cases h
  rcases (hr.ub_ne_bot_and_spec hUb).2 with htop | ⟨z, hzF, hzobj⟩
  · rw [htop, top_le_iff] at hle_ub; exact absurd hle_ub (EReal.coe_ne_top _)
  · refine ⟨P.obj z.1 z.2, hzobj, ⟨z, hzF, rfl⟩,
      hmin.2 z.1 z.2 (P.mem_feasibleSet_iff.1 hzF), ?_⟩
    rw [hzobj, EReal.coe_le_coe_iff] at hle_ub; linarith

/-- Compact-continuous termination corollary for Algorithm 2: when `P.feasibleSet` is nonempty
and `P.obj`, `P.constr` are continuous on `P.boxX` for each `y ∈ P.catalog`, any terminated state
yields an `ε`-optimal incumbent relative to a Weierstrass minimizer `(xStar, yStar)`. -/
theorem epsilon_optimal_of_continuousOn (hr : Alg2Reachable P ε ops insertOne st)
    (hnil : st.queue = []) (hne : P.feasibleSet.Nonempty)
    (hobj : ∀ y ∈ P.catalog, ContinuousOn (fun x ↦ P.obj x y) P.boxX)
    (hconstr : ∀ y ∈ P.catalog, ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) :
    ∃ (xStar : ιₓ → ℝ) (yStar : ιᵧ → ℝ) (r : ℝ),
      P.IsGlobalMin xStar yStar ∧ st.ub = (r : EReal) ∧
      (∃ z ∈ P.feasibleSet, P.obj z.1 z.2 = r) ∧
      P.obj xStar yStar ≤ r ∧ r - P.obj xStar yStar ≤ ε := by
  obtain ⟨xStar, yStar, hmin, _⟩ := P.exists_isGlobalMin_of_nonempty hne hobj hconstr
  obtain ⟨r, hub, hz, hge, hle⟩ :=
    hr.epsilon_optimal_of_isGlobalMin hExt hIns hOne hLb hFilt hUb hBr hnil hmin
  exact ⟨xStar, yStar, r, hmin, hub, hz, hge, hle⟩

end Alg2QueueOps
end Alg2Reachable

end FrameworkSoundness

/-! ### Part 4: Concrete `Fin 1` / `Fin 2` non-vacuity and termination witnesses -/

section NonVacuity

private noncomputable def witCat0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 / 2 else -1
private def witCat1 : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
private noncomputable def witCat2 : Fin 2 → ℝ := fun j ↦ if j = 0 then 5 / 2 else 1
private noncomputable def witCatalog : Finset (Fin 2 → ℝ) := by
  classical exact {witCat0, witCat1, witCat2}

private noncomputable def witnessBoxProblem : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1) where
  boxX := ⟨⟨fun _ ↦ 2, fun _ ↦ 4⟩, fun _ ↦ by norm_num⟩
  boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -2, fun j ↦ if j = 0 then 4 else 2⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩
  obj := fun _ y ↦ y 0
  constr := fun x y _ ↦ x 0 - (y 0 + 1)
  cLo := fun _ ↦ 0
  cHi := fun _ ↦ 0
  catalog := witCatalog

private def witEObj : IntervalExpr (Fin 1 ⊕ Fin 2) := .var (Sum.inr 0)
private def witCExpr : IntervalExpr (Fin 1 ⊕ Fin 2) :=
  .sub (.var (Sum.inl 0)) (.add (.var (Sum.inr 0)) (.const 1))

private def witBox (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨⟨(fun _ ↦ xLo, fun j ↦ if j = 0 then y1Lo else y2Lo),
    (fun _ ↦ xHi, fun j ↦ if j = 0 then y1Hi else y2Hi)⟩,
   ⟨fun _ ↦ hx, fun j ↦ by fin_cases j <;> simp [hy1, hy2]⟩⟩

private noncomputable def witRootBox : NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  witBox 2 4 (3 / 2) (5 / 2) (-1) 1 (by norm_num) (by norm_num) (by norm_num)

private lemma wit_feas {x0 : ℝ} {y : Fin 2 → ℝ} (hx : 2 ≤ x0 ∧ x0 ≤ 4) (hy0 : 0 ≤ y 0 ∧ y 0 ≤ 4)
    (hy1 : -2 ≤ y 1 ∧ y 1 ≤ 2) (hc : x0 - (y 0 + 1) = 0) (hyC : y ∈ witCatalog) :
    witnessBoxProblem.IsFeasible (fun _ ↦ x0) y :=
  ⟨⟨fun _ ↦ hx.1, fun _ ↦ hx.2⟩,
   ⟨fun j ↦ by fin_cases j <;> simp [witnessBoxProblem, hy0.1, hy1.1],
    fun j ↦ by fin_cases j <;> simp [witnessBoxProblem, hy0.2, hy1.2]⟩,
   fun _ ↦ by simp [witnessBoxProblem, hc], hyC⟩

private lemma wit_isGlobalMin_zero : witnessBoxProblem.IsGlobalMin (fun _ ↦ 5 / 2) witCat0 := by
  refine ⟨wit_feas (by norm_num) (by norm_num [witCat0]) (by norm_num [witCat0])
    (by norm_num [witCat0]) (by simp [witCatalog]), fun x' y' hy' ↦ ?_⟩
  have hyC := hy'.2.2.2
  simp only [witnessBoxProblem, witCatalog, Finset.mem_insert, Finset.mem_singleton] at hyC
  rcases hyC with rfl | rfl | rfl <;> norm_num [witnessBoxProblem, witCat0, witCat1, witCat2]

private lemma wit_hc4Constraints :
    hc4ConstraintsContractor witnessBoxProblem [(0, witCExpr)] witnessBoxProblem.initialBox =
      (witBox 2 4 1 3 (-2) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  have hinit : witnessBoxProblem.initialBox =
      (witBox 2 4 0 4 (-2) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _) := rfl
  rw [hc4ConstraintsContractor_def, List.foldl_cons, List.foldl_nil, hinit, intervalToSumBox_coe,
    hc4ReviseIcc_def]
  simp only [witnessBoxProblem]
  let env := (intervalToSumBox (witBox 2 4 0 4 (-2) 2 (by norm_num) (by norm_num) (by norm_num) :
    Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)))).coord
  have h0 : env (Sum.inl 0) = Interval.ofEndpoints 2 4 (by norm_num) := rfl
  have h1 : env (Sum.inr 0) = Interval.ofEndpoints 0 4 (by norm_num) := rfl
  have hpr : projIcc 0 0 (witCExpr.evalInterval env) = Interval.ofEndpoints 0 0 le_rfl := by
    simp only [witCExpr, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_var,
      IntervalExpr.evalInterval_add, IntervalExpr.evalInterval_const, h0, h1,
      ← Interval.ofEndpoints_eq_pure, Interval.add_ofEndpoints, Interval.sub_ofEndpoints]
    rw [projIcc_of_le le_rfl, Interval.inf_ofEndpoints_of_le (by norm_num) le_rfl (by norm_num),
      Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  change sumBoxToInterval (Interval.pi (witCExpr.propagate env
    (projIcc 0 0 (witCExpr.evalInterval env)))) = _
  rw [hpr, witCExpr, IntervalExpr.propagate_sub, IntervalExpr.evalInterval_var,
    IntervalExpr.evalInterval_add, IntervalExpr.evalInterval_var, IntervalExpr.evalInterval_const,
    h0, h1, ← Interval.ofEndpoints_eq_pure, Interval.add_ofEndpoints, projSubLeft_def,
    Interval.add_ofEndpoints,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]
  have hL : Interval.ofEndpoints 2 4 (by norm_num) ⊓ Interval.ofEndpoints (max 2 (0 + (0 + 1)))
      (min 4 (0 + (4 + 1))) (by norm_num) = Interval.ofEndpoints 2 4 (by norm_num) := by
    rw [Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num),
      Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  have hupd0 : Function.update env (Sum.inl 0) (Interval.ofEndpoints 2 4 (by norm_num)) = env := by
    ext v; by_cases hv : v = Sum.inl 0 <;> simp [hv, h0]
  rw [IntervalExpr.propagate_var, h0, hL, hupd0]; dsimp only
  rw [IntervalExpr.evalInterval_var, h0, projSubRight_def, Interval.sub_ofEndpoints,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num),
    IntervalExpr.propagate_add, IntervalExpr.evalInterval_var, IntervalExpr.evalInterval_const, h1,
    ← Interval.ofEndpoints_eq_pure, projAddLeft_def, Interval.sub_ofEndpoints,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]
  have haL : Interval.ofEndpoints 0 4 (by norm_num) ⊓ Interval.ofEndpoints
      (max 0 (max (0 + 1) (2 - 0) - 1)) (min 4 (min (4 + 1) (4 - 0) - 1)) (by norm_num) =
      Interval.ofEndpoints 1 3 (by norm_num) := by
    rw [Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num),
      Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  rw [IntervalExpr.propagate_var, h1, haL]
  have hmem1 : (1 : ℝ) ∈ projAddRight (Interval.ofEndpoints (max (0 + 1) (2 - 0))
      (min (4 + 1) (4 - 0)) (by norm_num)) ((IntervalExpr.var (Sum.inr 0)).evalInterval
      (Function.update env (Sum.inr 0) (Interval.ofEndpoints 1 3 (by norm_num))))
      (Interval.ofEndpoints 1 1 le_rfl) := by
    rw [IntervalExpr.evalInterval_var, Function.update_self]
    exact mem_projAddRight (u₁ := 2) (by simp; norm_num) (by simp) (by simp; norm_num)
  rw [IntervalExpr.propagate_const_of_mem _ hmem1]
  let B₁ := witBox 2 4 1 3 (-2) 2 (by norm_num) (by norm_num) (by norm_num)
  have hpi :
      Interval.pi (Function.update env (Sum.inr 0) (Interval.ofEndpoints 1 3 (by norm_num))) =
      intervalToSumBox (B₁ : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
    rw [← Interval.pi_coord (intervalToSumBox (B₁ : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))))]
    congr 1; ext v; rcases v with i | j
    · fin_cases i; rfl
    · fin_cases j <;> simp [env, B₁, witBox] <;> rfl
  rw [hpi, sumBoxToInterval_intervalToSumBox]

private lemma wit_clutchProd_eq_root {y1Lo y1Hi : ℝ} (hy1 : y1Lo ≤ y1Hi)
    (h10 : y1Lo ≤ 3 / 2) (h12 : 5 / 2 ≤ y1Hi) :
    clutchProd witCatalog
        (witBox 2 4 y1Lo y1Hi (-2) 2 (by norm_num) hy1 (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (witRootBox : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  let sX : NonemptyInterval (Fin 1 → ℝ) := ⟨⟨fun _ ↦ 2, fun _ ↦ 4⟩, fun _ ↦ by norm_num⟩
  let sY : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then y1Lo else -2, fun j ↦ if j = 0 then y1Hi else 2⟩,
      fun j ↦ by fin_cases j <;> simp [hy1]⟩
  have hprod : (sX : Interval (Fin 1 → ℝ)).prod (sY : Interval (Fin 2 → ℝ)) =
      (witBox 2 4 y1Lo y1Hi (-2) 2 (by norm_num) hy1 (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
    rw [Interval.coe_prod_coe]; rfl
  rw [← hprod, clutchProd_prod]
  have hcl : clutch witCatalog sY =
      ((⟨⟨witCat0, witCat2⟩, fun j ↦ by fin_cases j <;> norm_num [witCat0, witCat2]⟩ :
        NonemptyInterval (Fin 2 → ℝ)) : Interval _) := by
    refine le_antisymm (clutch_le_of_inter_subset fun y ⟨_, hyC⟩ ↦ ?_) ?_
    · simp only [witCatalog, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hyC
      rcases hyC with rfl | rfl | rfl <;>
        exact ⟨fun j ↦ by fin_cases j <;> norm_num [witCat0, witCat1, witCat2],
          fun j ↦ by fin_cases j <;> norm_num [witCat0, witCat1, witCat2]⟩
    · have h0c : witCat0 ∈ clutch witCatalog sY := coe_inter_subset_clutch _ _
        ⟨⟨fun j ↦ by fin_cases j <;> norm_num [sY, witCat0, h10],
          fun j ↦ by fin_cases j <;> norm_num [sY, witCat0]; linarith⟩, by simp [witCatalog]⟩
      have h2c : witCat2 ∈ clutch witCatalog sY := coe_inter_subset_clutch _ _
        ⟨⟨fun j ↦ by fin_cases j <;> norm_num [sY, witCat2]; linarith,
          fun j ↦ by fin_cases j <;> norm_num [sY, witCat2, h12]⟩, by simp [witCatalog]⟩
      cases hc : clutch witCatalog sY with
      | bot => rw [hc] at h0c; cases h0c
      | coe t => rw [hc] at h0c h2c; exact Interval.coe_le_coe.2 ⟨h0c.1, h2c.2⟩
  rw [hcl, Interval.coe_prod_coe, Interval.coe_inj]
  apply NonemptyInterval.toProd_injective
  ext1 <;> [ext1; ext1]
  · ext i; rfl
  · ext j; fin_cases j <;> rfl
  · ext i; rfl
  · ext j; fin_cases j <;> rfl

private lemma wit_midpointUpperBound_root :
    midpointUpperBound witnessBoxProblem ⊤ witRootBox = ((2 : ℝ) : EReal) := by
  classical
  rw [midpointUpperBound_def]; dsimp only
  have hmidX : (⟨⟨witRootBox.fst.1, witRootBox.snd.1⟩, witRootBox.fst_le_snd.1⟩ :
      NonemptyInterval (Fin 1 → ℝ)).boxMidpoint = fun _ ↦ 3 := by
    ext i; simp [NonemptyInterval.boxMidpoint_apply, witRootBox, witBox]; norm_num
  have hmidY : (⟨⟨witRootBox.fst.2, witRootBox.snd.2⟩, witRootBox.fst_le_snd.2⟩ :
      NonemptyInterval (Fin 2 → ℝ)).boxMidpoint = witCat1 := by
    ext j; fin_cases j <;> norm_num [NonemptyInterval.boxMidpoint_apply, witRootBox, witBox,
      witCat1]
  have hfeas : witnessBoxProblem.IsFeasible (fun _ ↦ 3) witCat1 :=
    wit_feas (by norm_num) (by norm_num [witCat1]) (by norm_num [witCat1])
      (by norm_num [witCat1]) (by simp [witCatalog])
  rw [hmidX, hmidY, ite_eq_left hfeas, min_top_left]; simp [witnessBoxProblem, witCat1]

private lemma isPrunedByBound_two_of_le_root {B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))}
    (hle : B ≤ (witRootBox : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)))) :
    IsPrunedByBound ((2 : ℝ) : EReal) (intervalExprLowerBound witEObj B) 1 := by
  cases B with
  | bot => rw [intervalExprLowerBound_bot, isPrunedByBound_coe]; exact EReal.coe_lt_top _
  | coe t =>
    rw [Interval.coe_le_coe] at hle
    have hlb : intervalExprLowerBound witEObj (t : Interval _) = ((t.fst.2 0 : ℝ) : EReal) := rfl
    rw [hlb, isPrunedByBound_coe, EReal.coe_lt_coe_iff]
    have hle0 : (3 / 2 : ℝ) ≤ t.fst.2 0 := hle.1.2 0
    linarith

private lemma priorityExtract_singleton {α : Type*} (prio : α → ℝ) (a : α) :
    priorityExtract prio [a] = some (a, []) := by
  cases h : priorityExtract prio [a] with
  | none => simp [priorityExtract_eq_none_iff] at h
  | some node =>
    rcases node with ⟨item, rest⟩
    have hp := priorityExtract_perm_of_eq_some h
    rcases rest with _ | ⟨b, tl⟩
    · rw [List.mem_singleton.1 (hp.symm.mem_iff.2 (List.mem_singleton.2 rfl))]
    · have hlen := hp.length_eq; simp at hlen

/-- Concrete non-degenerate `Fin 1 × Fin 2` termination witness for `hc4ClutchStrategies`:
`witnessBoxProblem` (`catalog = {(3/2, -1), (2, 0), (5/2, 1)}`, `ε = 1`) has nonempty feasible
set and global minimizer `(5/2, (3/2, -1))` (value `3/2`), while `hc4ClutchStrategies` terminates in
3 steps with `queue = []` and `ub = 2`. -/
theorem hc4ClutchStrategies_fin1_fin2_witness :
    ∃ (P : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1))
      (eObj : IntervalExpr (Fin 1 ⊕ Fin 2))
      (constraints : List (Fin 1 × IntervalExpr (Fin 1 ⊕ Fin 2)))
      (st : FrameworkState (Fin 1) (Fin 2)),
      (∀ x y, eObj.eval (Sum.elim x y) = P.obj x y) ∧
      (∀ p ∈ constraints, ∀ x y, p.2.eval (Sum.elim x y) = P.constr x y p.1) ∧
      P.feasibleSet.Nonempty ∧
      (∃ xStar yStar, P.IsGlobalMin xStar yStar) ∧
      FrameworkReachable P 1 (hc4ClutchStrategies P 1 eObj constraints) st ∧
      st.queue = [] ∧
      st.ub = ((2 : ℝ) : EReal) := by
  let P := witnessBoxProblem
  let ops := hc4ClutchStrategies P 1 witEObj [(0, witCExpr)]
  refine ⟨P, witEObj, [(0, witCExpr)], frameworkRun P 1 ops 3 P.initialState, fun _ _ ↦ rfl,
    fun p hp _ _ ↦ by simp only [List.mem_singleton] at hp; subst hp; rfl,
    ⟨(_, _), wit_isGlobalMin_zero.1⟩, ⟨_, _, wit_isGlobalMin_zero⟩,
    frameworkReachable_frameworkRun P 1 ops 3, ?_⟩
  let c₁ := clutchProd P.catalog (ops.branch witRootBox).1
  let c₂ := clutchProd P.catalog (ops.branch witRootBox).2
  have hc₁ : c₁ ≤ (witRootBox : Interval _) :=
    (clutchProd_le _ _).trans (isBranchRule_largestWidthBranch.fst_le witRootBox)
  have hc₂ : c₂ ≤ (witRootBox : Interval _) :=
    (clutchProd_le _ _).trans (isBranchRule_largestWidthBranch.snd_le witRootBox)
  have hstep1 : frameworkStep P 1 ops P.initialState =
      ⟨((2 : ℝ) : EReal), [(c₁, ((0 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ := by
    have hext1 : ops.extract P.initialState.queue = some ((P.initialBox, ⊥), []) := by
      simpa [ops, hc4ClutchStrategies, P] using
        priorityExtract_singleton _ (P.initialBox, (⊥ : EReal))
    have hfilt1 : clutchProd P.catalog (ops.filter P.initialState.ub P.initialBox) =
        (witRootBox : Interval _) := by
      rw [P.initialState_ub]; dsimp only [ops, hc4ClutchStrategies]
      rw [hc4ProblemFilter_def, hc4CutoffContractor_top, wit_hc4Constraints]
      exact wit_clutchProd_eq_root (by norm_num) (by norm_num) (by norm_num)
    rw [frameworkStep_of_clutch_eq_coe P 1 ops hext1 (by simp [P]) (by simp [P]) hfilt1]
    have hlb0 : ops.lowerBound P.initialBox = ((0 : ℝ) : EReal) := rfl
    rw [hlb0, P.initialState_ub]
    dsimp only [ops, hc4ClutchStrategies]
    rw [wit_midpointUpperBound_root]; rfl
  let st₁ : FrameworkState (Fin 1) (Fin 2) :=
    ⟨((2 : ℝ) : EReal), [(c₁, ((0 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩
  have hnot_zero : ¬ IsPrunedByBound ((2 : ℝ) : EReal) ((0 : ℝ) : EReal) 1 := by
    rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff]; norm_num
  obtain ⟨⟨⟨B₂, lb₂⟩, rest₂⟩, hext2⟩ : ∃ node, ops.extract st₁.queue = some node :=
    Option.ne_none_iff_exists'.1 fun h ↦
      List.cons_ne_nil _ _ (((isQueueExtractor_priorityExtract _).eq_none_iff st₁.queue).1 h)
  have hp := priorityExtract_perm_of_eq_some hext2
  rcases rest₂ with _ | ⟨x₂, _ | _⟩
  · have hlen := hp.length_eq; simp [st₁] at hlen
  · have hmem : ∀ q ∈ st₁.queue, q.1 ≤ (witRootBox : Interval _) ∧ q.2 = ((0 : ℝ) : EReal) := by
      intro q hq
      simp only [st₁, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨‹_›, rfl⟩
    have hB₂ := hmem _ (hp.mem_iff.2 (List.mem_cons_self ..))
    have hx₂ := hmem _ (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let st₂ : FrameworkState (Fin 1) (Fin 2) := ⟨((2 : ℝ) : EReal), [x₂]⟩
    have hext3 : ops.extract st₂.queue = some ((x₂.1, x₂.2), []) := by
      simpa [ops, hc4ClutchStrategies, st₂] using priorityExtract_singleton _ x₂
    have hstep2 : frameworkStep P 1 ops st₁ = st₂ :=
      frameworkStep_of_pruned_curr P 1 ops hext2
        (by rw [show lb₂ = ((0 : ℝ) : EReal) from hB₂.2]; exact hnot_zero)
        (isPrunedByBound_two_of_le_root hB₂.1)
    have hstep3 : frameworkStep P 1 ops st₂ = ⟨((2 : ℝ) : EReal), []⟩ :=
      frameworkStep_of_pruned_curr P 1 ops hext3 (by rw [hx₂.2]; exact hnot_zero)
        (isPrunedByBound_two_of_le_root hx₂.1)
    have hrun3 : frameworkRun P 1 ops 3 P.initialState = ⟨((2 : ℝ) : EReal), []⟩ := by
      rw [frameworkRun_succ_of_queue_ne_nil P 1 ops 2 (by simp [P]), hstep1,
        frameworkRun_succ_of_queue_ne_nil P 1 ops 1 (by simp), hstep2,
        frameworkRun_succ_of_queue_ne_nil P 1 ops 0 (by simp [st₂]), hstep3, frameworkRun_zero]
    exact ⟨by rw [hrun3], by rw [hrun3]⟩
  · have hlen := hp.length_eq; simp [st₁] at hlen

/-- Concrete non-degenerate `Fin 1 × Fin 2` joint witness for `Alg2Reachable` with concrete
single-child inserter `dfsInsertOne`: all seven strategy specifications hold alongside
`ContinuousOn` objective and constraint hypotheses, and `alg2Step` terminates in one step from
`alg2Init` with `queue = []` and `ub = 2`. -/
theorem alg2Reachable_fin1_fin2_witness :
    ∃ (P : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1))
      (ops : FrameworkStrategies (Fin 1) (Fin 2))
      (insertOne : List (Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) × EReal) →
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) × EReal →
        List (Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) × EReal))
      (st : FrameworkState (Fin 1) (Fin 2)),
      P.feasibleSet.Nonempty ∧
      (∀ y ∈ P.catalog, ContinuousOn (fun x ↦ P.obj x y) P.boxX) ∧
      (∀ y ∈ P.catalog, ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) ∧
      IsQueueExtractor ops.extract ∧
      IsChildInserter ops.insertChildren ∧
      IsSingleChildInserter insertOne ∧
      IsLowerBoundRule P ops.lowerBound ∧
      IsDynamicFilterRule P 1 ops.filter ∧
      IsUpperBoundRule P ops.upperBound ∧
      IsBranchRule ops.branch ∧
      Alg2Reachable P 1 ops insertOne st ∧
      st.queue = [] ∧
      st.ub = ((2 : ℝ) : EReal) := by
  let P := witnessBoxProblem
  let ops : FrameworkStrategies (Fin 1) (Fin 2) :=
    { extract := dfsExtract, lowerBound := intervalExprLowerBound witEObj
      filter := fun _ B ↦ B, upperBound := midpointUpperBound P
      branch := bisectPropertyCoord 0, insertChildren := dfsInsertChildren }
  let st := alg2Step P 1 ops dfsInsertOne (alg2Init P ops)
  refine ⟨P, ops, dfsInsertOne, st, ⟨(_, _), wit_isGlobalMin_zero.1⟩,
    fun _ _ ↦ continuousOn_const,
    fun _ _ _ ↦ (continuous_apply 0).continuousOn.sub continuousOn_const,
    isQueueExtractor_dfsExtract, isChildInserter_dfsInsertChildren,
    isSingleChildInserter_dfsInsertOne, isLowerBoundRule_intervalExprLowerBound P fun _ _ ↦ rfl,
    isDynamicFilterRule_const_id P 1, isUpperBoundRule_midpointUpperBound P,
    isBranchRule_bisectPropertyCoord 0, Alg2Reachable.init.step, ?_⟩
  have hD : clutchProd P.catalog (ops.filter ⊤ P.initialBox) = (witRootBox : Interval _) :=
    wit_clutchProd_eq_root (by norm_num) (by norm_num) (by norm_num)
  have hq : (alg2Init P ops).queue = [((witRootBox : Interval _), ops.lowerBound witRootBox)] := by
    rw [alg2Init_queue, hD]; rfl
  have hstep : st = ⟨((2 : ℝ) : EReal), []⟩ := by
    classical
    dsimp only [st, alg2Step, ops]
    rw [hq, dfsExtract_cons, alg2Init_ub]; dsimp only
    rw [ite_eq_right (not_isPrunedByBound_top _ _)]
    dsimp only [Interval.coe, WithBot.some]
    rw [wit_midpointUpperBound_root]
    have hp₁ : IsPrunedByBound ((2 : ℝ) : EReal) (intervalExprLowerBound witEObj
        (clutchProd P.catalog ((bisectPropertyCoord 0 witRootBox).1))) 1 :=
      isPrunedByBound_two_of_le_root
        ((clutchProd_le _ _).trans ((isBranchRule_bisectPropertyCoord 0).fst_le witRootBox))
    have hp₂ : IsPrunedByBound ((2 : ℝ) : EReal) (intervalExprLowerBound witEObj
        (clutchProd P.catalog ((bisectPropertyCoord 0 witRootBox).2))) 1 :=
      isPrunedByBound_two_of_le_root
        ((clutchProd_le _ _).trans ((isBranchRule_bisectPropertyCoord 0).snd_le witRootBox))
    split_ifs <;> simp_all
  exact ⟨by rw [hstep], by rw [hstep]⟩

end NonVacuity

end Papers.arxiv_2104_03652
