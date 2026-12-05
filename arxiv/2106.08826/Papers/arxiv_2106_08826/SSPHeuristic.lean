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

public import Papers.arxiv_2106_08826.ActiveWalkBFS
public import Papers.arxiv_2106_08826.SSPWalkSchedule

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Successive Shortest Path (SSP) Heuristic

Formalization of the Section 5.3 (`lines 1644–1651`) successive shortest path (`SSP`) heuristic of
J. E. Beasley, *A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, June 2021, rev. September 2021), building on
`Papers.arxiv_2106_08826.ActiveWalkBFS` and `Papers.arxiv_2106_08826.SSPWalkSchedule`:

- Single-agent successive shortest path loop (`Papers.arxiv_2106_08826.sspAgentLoop`) using
  `Papers.arxiv_2106_08826.shortestActiveWalk` and
  `Papers.arxiv_2106_08826.maxSensorVertex`, together with general, knockout, and confusion
  soundness (`Papers.arxiv_2106_08826.sspAgentLoop_sound`,
  `Papers.arxiv_2106_08826.sspAgentLoop_knockout_sound`,
  `Papers.arxiv_2106_08826.sspAgentLoop_confusion_sound`).
- Multi-agent selection over all agents (`Papers.arxiv_2106_08826.sspMultiAgent`,
  `Papers.arxiv_2106_08826.sspMultiAgent_sound`) with genuine `α`-indexed heterogeneous
  multi-agent knockout and confusion MIP soundness
  (`Papers.arxiv_2106_08826.sspMultiAgent_knockout_sound`,
  `Papers.arxiv_2106_08826.sspMultiAgent_confusion_sound`).
- Concrete suboptimality witness (`Papers.arxiv_2106_08826.sspHeuristic_suboptimal_witness`),
  confirming the non-exact nature of the heuristic noted in Section 7 (`Tables 1–2`), and a
  2-agent heterogeneous confusion witness
  (`Papers.arxiv_2106_08826.sspMultiAgent_confusion_witness`).

## Main declarations

- `Papers.arxiv_2106_08826.sspAgentLoop`,
  `Papers.arxiv_2106_08826.sspAgentLoop_sound`,
  `Papers.arxiv_2106_08826.sspAgentLoop_knockout_sound`,
  `Papers.arxiv_2106_08826.sspAgentLoop_confusion_sound`.
- `Papers.arxiv_2106_08826.sspMultiAgent`,
  `Papers.arxiv_2106_08826.sspMultiAgent_sound`,
  `Papers.arxiv_2106_08826.sspMultiAgent_knockout_sound`,
  `Papers.arxiv_2106_08826.sspMultiAgent_confusion_sound`.
- `Papers.arxiv_2106_08826.sspHeuristic_suboptimal_witness`,
  `Papers.arxiv_2106_08826.sspMultiAgent_confusion_witness`.

## Source correspondence

Corresponds to Section 5.3 (`report.tex`, lines 1644–1651) and Section 7.1 (`Table 1` Cases 1–5,
lines 2510–2681) of `arXiv:2106.08826`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08826

/-! ### Successive shortest path procedures and soundness -/

section SSPProcedure

variable {V α σ : Type*} [Fintype σ]

/-- Single-agent successive shortest path (`SSP`) loop (Section 5.3): repeatedly compute the
shortest walk in `G` from `s₀` to `target` within `active`, return the walk if `canTraverse` holds,
otherwise delete from `active` the vertex on the walk covered by the most sensors (`d`). -/
noncomputable def sspAgentLoop [DecidableEq V] (G : SimpleGraph V) (d : σ → V → Bool)
    (s₀ target : V) (canTraverse : Finset V → G.Walk s₀ target → Bool) (active : Finset V) :
    Option { w : G.Walk s₀ target // ∀ v ∈ w.support, v ∈ active } :=
  match shortestActiveWalk G active s₀ target with
  | none => none
  | some ⟨w, hw⟩ =>
    if canTraverse active w then some ⟨w, hw⟩
    else
      let vDel := maxSensorVertex d w.support w.support_ne_nil
      have hvDel_mem : vDel ∈ active := hw vDel (maxSensorVertex_mem d w.support _)
      have _hcard : (active.erase vDel).card < active.card :=
        Finset.card_erase_lt_of_mem hvDel_mem
      match sspAgentLoop G d s₀ target canTraverse (active.erase vDel) with
      | none => none
      | some ⟨w', hw'⟩ =>
        some ⟨w', fun v hv ↦ Finset.erase_subset vDel active (hw' v hv)⟩
termination_by active.card

/-- Soundness of `sspAgentLoop`: any walk returned by `sspAgentLoop` comes from some active
subset `active' ⊆ active` on which `canTraverse active' w = true`, avoids `target` at every
strictly earlier index `i < w.length`, and is shortest among walks in `G` staying inside `active'`.
-/
theorem sspAgentLoop_sound [DecidableEq V] (G : SimpleGraph V) (d : σ → V → Bool)
    (s₀ target : V) (canTraverse : Finset V → G.Walk s₀ target → Bool)
    (active : Finset V) {w : G.Walk s₀ target} {hw : ∀ v ∈ w.support, v ∈ active}
    (hres : sspAgentLoop G d s₀ target canTraverse active = some ⟨w, hw⟩) :
    ∃ active' ⊆ active, (∀ v ∈ w.support, v ∈ active') ∧
      canTraverse active' w = true ∧
      (∀ i < w.length, w.getVert i ≠ target) ∧
      (∀ q : G.Walk s₀ target, (∀ v ∈ q.support, v ∈ active') → w.length ≤ q.length) := by
  unfold sspAgentLoop at hres
  cases hsaw : shortestActiveWalk G active s₀ target with
  | none => simp [hsaw] at hres
  | some p =>
    rcases p with ⟨w₀, hw₀⟩
    rw [hsaw] at hres
    dsimp only at hres
    split_ifs at hres with hok
    · injection hres with hsub
      have hw_eq : w₀ = w := congrArg Subtype.val hsub
      subst hw_eq
      exact ⟨active, Finset.Subset.rfl, hw₀, hok,
        fun _ hi ↦ shortestActiveWalk_getVert_ne_target G hsaw hi,
        shortestActiveWalk_optimal G hsaw⟩
    · let vDel := maxSensorVertex d w₀.support w₀.support_ne_nil
      have hvDel_mem : vDel ∈ active := hw₀ vDel (maxSensorVertex_mem d w₀.support _)
      have _hcard : (active.erase (maxSensorVertex d w₀.support w₀.support_ne_nil)).card <
          active.card :=
        Finset.card_erase_lt_of_mem hvDel_mem
      cases hrec : sspAgentLoop G d s₀ target canTraverse
          (active.erase (maxSensorVertex d w₀.support w₀.support_ne_nil)) with
      | none => simp [hrec] at hres
      | some p' =>
        rcases p' with ⟨w', hw'⟩
        rw [hrec] at hres
        dsimp only at hres
        injection hres with hsub
        have hw_eq : w' = w := congrArg Subtype.val hsub
        subst hw_eq
        obtain ⟨active', hsub', hw_act, hok', hfirst, hopt⟩ :=
          sspAgentLoop_sound G d s₀ target canTraverse
            (active.erase (maxSensorVertex d w₀.support w₀.support_ne_nil)) hrec
        refine ⟨active', hsub'.trans ?_, hw_act, hok', hfirst, hopt⟩
        intro z hz
        exact Finset.erase_subset vDel active hz
termination_by active.card

/-- Knockout-feasibility soundness for `sspAgentLoop`: whenever `sspAgentLoop` with
`walkHasKnockoutSchedule` returns a walk `w`, that walk lifts to a full `Unit`-agent movement and
knockout feasible solution achieving `minTimeObj x target = max 1 w.length`. -/
theorem sspAgentLoop_knockout_sound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K d : σ → V → Bool) (s₀ target : V) (Ω : ℕ) (C₀ B : ℝ) (Δ T : ℕ)
    (active : Finset V) {w : G.Walk s₀ target} {hw : ∀ v ∈ w.support, v ∈ active}
    (hres : sspAgentLoop G d s₀ target
      (fun _ ↦ walkHasKnockoutSchedule K d target Ω C₀ B Δ T) active = some ⟨w, hw⟩) :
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
  obtain ⟨_, _, _, hsched, hfirst, _⟩ := sspAgentLoop_sound G d s₀ target _ active hres
  exact walkHasKnockoutSchedule_sound w hfirst hsched

/-- Confusion-feasibility soundness for `sspAgentLoop` (Section 5.3 & `Table 1` Cases 4–5):
whenever `sspAgentLoop` with `walkHasConfusionSchedule` returns a walk `w`, that walk lifts to a
`Unit`-agent movement and confusion feasible solution achieving required `PED ≥ qStar` and
`minTimeObj x target = max 1 w.length`. -/
theorem sspAgentLoop_confusion_sound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : σ → V → Bool) (Q Qc : V → ℝ) (s₀ target : V)
    (C₀ Cc₀ B qStar : ℝ) (Δc₀ T : ℕ)
    (active : Finset V) {w : G.Walk s₀ target} {hw : ∀ v ∈ w.support, v ∈ active}
    (hres : sspAgentLoop G d s₀ target
      (fun _ ↦ walkHasConfusionSchedule Q Qc target Cc₀ B qStar Δc₀ T) active = some ⟨w, hw⟩) :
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
  obtain ⟨_, _, _, hsched, hfirst, _⟩ := sspAgentLoop_sound G d s₀ target _ active hres
  exact walkHasConfusionSchedule_sound w hfirst hsched

private def foldMinWalk {G : SimpleGraph V} {γ : α → V} {target : V} :
    Option (Σ a : α, G.Walk (γ a) target) → List (Σ a : α, G.Walk (γ a) target) →
    Option (Σ a : α, G.Walk (γ a) target)
  | best, [] => best
  | none, cur :: rest => foldMinWalk (some cur) rest
  | some b, cur :: rest =>
    foldMinWalk (if cur.2.length < b.2.length then some cur else some b) rest

private lemma foldMinWalk_isSome_of_some {G : SimpleGraph V} {γ : α → V} {target : V}
    (b : Σ a : α, G.Walk (γ a) target) (cands : List (Σ a : α, G.Walk (γ a) target)) :
    (foldMinWalk (some b) cands).isSome = true := by
  induction cands generalizing b with
  | nil => rfl
  | cons cur rest ih =>
    dsimp only [foldMinWalk]
    split_ifs
    · exact ih cur
    · exact ih b

private lemma foldMinWalk_mem {G : SimpleGraph V} {γ : α → V} {target : V}
    (best : Option (Σ a : α, G.Walk (γ a) target)) (cands : List (Σ a : α, G.Walk (γ a) target))
    {res : Σ a : α, G.Walk (γ a) target} (hres : foldMinWalk best cands = some res) :
    best = some res ∨ res ∈ cands := by
  induction cands generalizing best with
  | nil => exact Or.inl hres
  | cons cur rest ih =>
    cases best with
    | none =>
      rcases ih (some cur) hres with h | h
      · injection h with h; subst h; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | some b =>
      dsimp only [foldMinWalk] at hres
      split_ifs at hres
      · rcases ih (some cur) hres with h | h
        · injection h with h; subst h; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases ih (some b) hres with h | h
        · injection h with h; subst h; exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma foldMinWalk_le {G : SimpleGraph V} {γ : α → V} {target : V}
    (best : Option (Σ a : α, G.Walk (γ a) target)) (cands : List (Σ a : α, G.Walk (γ a) target))
    {res : Σ a : α, G.Walk (γ a) target} (hres : foldMinWalk best cands = some res) :
    (∀ b, best = some b → res.2.length ≤ b.2.length) ∧
      ∀ x ∈ cands, res.2.length ≤ x.2.length := by
  induction cands generalizing best with
  | nil =>
    exact ⟨fun b hb ↦ by rw [show res = b from Option.some.inj (hres.symm.trans hb)],
      fun _ h ↦ by simp at h⟩
  | cons cur rest ih =>
    cases best with
    | none =>
      obtain ⟨hb, hr⟩ := ih (some cur) hres
      refine ⟨fun _ h ↦ (by cases h), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb x rfl
      · exact hr x hx
    | some b =>
      dsimp only [foldMinWalk] at hres
      split_ifs at hres with hlt
      · obtain ⟨hc, hr⟩ := ih (some cur) hres
        refine ⟨fun b' hb' ↦ ?_, fun x hx ↦ ?_⟩
        · injection hb' with hb'; subst hb'
          exact (hc cur rfl).trans hlt.le
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hc x rfl
          · exact hr x hx
      · obtain ⟨hb, hr⟩ := ih (some b) hres
        refine ⟨hb, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hb b rfl).trans (le_of_not_gt hlt)
        · exact hr x hx

/-- Multi-agent successive shortest path (`SSP`) heuristic (Section 5.3, lines 1646–1647): run
`sspAgentLoop` for each agent `a : α` from `γ a` to `target` and return a shortest feasible agent
and walk if at least one agent succeeds. -/
noncomputable def sspMultiAgent [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (d : σ → V → Bool) (γ : α → V) (target : V)
    (canTraverse : ∀ a : α, Finset V → G.Walk (γ a) target → Bool) :
    Option (Σ a : α, G.Walk (γ a) target) :=
  let cands : List (Σ a : α, G.Walk (γ a) target) :=
    (Finset.univ : Finset α).toList.filterMap fun a ↦
      match sspAgentLoop G d (γ a) target (canTraverse a) Finset.univ with
      | none => none
      | some ⟨w, _⟩ => some ⟨a, w⟩
  foldMinWalk none cands

/-- Soundness and inter-agent length minimality of `sspMultiAgent`: any `some ⟨a, w⟩` returned by
`sspMultiAgent` comes from `sspAgentLoop` for `a`, admits an active subset on which
`canTraverse a active' w = true`, avoids `target` at indices `i < w.length`, and has length at
most that of every walk returned by `sspAgentLoop` for any agent `b : α`. -/
theorem sspMultiAgent_sound [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (d : σ → V → Bool) (γ : α → V) (target : V)
    (canTraverse : ∀ a : α, Finset V → G.Walk (γ a) target → Bool)
    {a : α} {w : G.Walk (γ a) target}
    (hres : sspMultiAgent G d γ target canTraverse = some ⟨a, w⟩) :
    (∃ hw, sspAgentLoop G d (γ a) target (canTraverse a) Finset.univ = some ⟨w, hw⟩) ∧
      (∃ active', (∀ v ∈ w.support, v ∈ active') ∧ canTraverse a active' w = true) ∧
      (∀ i < w.length, w.getVert i ≠ target) ∧
      (∀ (b : α) {wb : G.Walk (γ b) target}
        {hwb : ∀ v ∈ wb.support, v ∈ (Finset.univ : Finset V)},
        sspAgentLoop G d (γ b) target (canTraverse b) Finset.univ = some ⟨wb, hwb⟩ →
          w.length ≤ wb.length) := by
  dsimp only [sspMultiAgent] at hres
  set cands : List (Σ a : α, G.Walk (γ a) target) :=
    (Finset.univ : Finset α).toList.filterMap fun b ↦
      match sspAgentLoop G d (γ b) target (canTraverse b) Finset.univ with
      | none => none
      | some ⟨wb, _⟩ => some ⟨b, wb⟩
  have hmem : (⟨a, w⟩ : Σ a : α, G.Walk (γ a) target) ∈ cands := by
    rcases foldMinWalk_mem none cands hres with h | h
    · cases h
    · exact h
  rw [List.mem_filterMap] at hmem
  obtain ⟨a', _, ha'⟩ := hmem
  cases hloop : sspAgentLoop G d (γ a') target (canTraverse a') Finset.univ with
  | none => simp [hloop] at ha'
  | some p =>
    rcases p with ⟨w', hw'⟩
    simp only [hloop] at ha'
    injection ha' with hsig
    cases hsig
    obtain ⟨active', _, hw_act, hok, hfirst, _⟩ :=
      sspAgentLoop_sound G d (γ a) target (canTraverse a) Finset.univ hloop
    refine ⟨⟨hw', hloop⟩, ⟨active', hw_act, hok⟩, hfirst, fun b wb hwb hloop_b ↦ ?_⟩
    have hmem_b : (⟨b, wb⟩ : Σ a : α, G.Walk (γ a) target) ∈ cands := by
      rw [List.mem_filterMap]
      refine ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), ?_⟩
      simp [hloop_b]
    exact (foldMinWalk_le none cands hres).2 ⟨b, wb⟩ hmem_b

/-- Completeness helper: if `sspAgentLoop` succeeds for at least one agent `b : α`, then
`sspMultiAgent` returns `some ⟨a, w⟩` with `w.length ≤ wb.length`. -/
theorem sspMultiAgent_exists_of_agentLoop [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (d : σ → V → Bool) (γ : α → V) (target : V)
    (canTraverse : ∀ a : α, Finset V → G.Walk (γ a) target → Bool)
    {b : α} {wb : G.Walk (γ b) target} {hwb : ∀ v ∈ wb.support, v ∈ (Finset.univ : Finset V)}
    (hb : sspAgentLoop G d (γ b) target (canTraverse b) Finset.univ = some ⟨wb, hwb⟩) :
    ∃ (a : α) (w : G.Walk (γ a) target),
      sspMultiAgent G d γ target canTraverse = some ⟨a, w⟩ ∧ w.length ≤ wb.length := by
  let cands : List (Σ a : α, G.Walk (γ a) target) :=
    (Finset.univ : Finset α).toList.filterMap fun a ↦
      match sspAgentLoop G d (γ a) target (canTraverse a) Finset.univ with
      | none => none
      | some ⟨w, _⟩ => some ⟨a, w⟩
  have hmem : (⟨b, wb⟩ : Σ a : α, G.Walk (γ a) target) ∈ cands := by
    rw [List.mem_filterMap]
    exact ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), by simp [hb]⟩
  have hsome : (sspMultiAgent G d γ target canTraverse).isSome = true := by
    dsimp only [sspMultiAgent]
    change (foldMinWalk none cands).isSome = true
    cases hc : cands with
    | nil => rw [hc] at hmem; simp at hmem
    | cons cur rest => exact foldMinWalk_isSome_of_some cur rest
  obtain ⟨⟨a, w⟩, hres⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨a, w, hres, (sspMultiAgent_sound G d γ target canTraverse hres).2.2.2 b hb⟩

/-- Multi-agent knockout-feasibility soundness for `sspMultiAgent`: whenever `sspMultiAgent` with
per-agent `walkHasKnockoutSchedule K d target Ω (C b) B (Δ b) T` returns `some ⟨a, w⟩`, that pair
lifts to a genuine `α`-indexed movement and knockout feasible solution (sending excess agents
`b ≠ a` to `none` at `t = 1`) with heterogeneous costs `C` and durations `Δ`, achieving
`minTimeObj x target = max 1 w.length`. -/
theorem sspMultiAgent_knockout_sound [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (K d : σ → V → Bool) (γ : α → V) (target : V)
    (Ω : ℕ) (C : α → ℝ) (B : ℝ) (Δ : α → ℕ) (T : ℕ) {a : α} {w : G.Walk (γ a) target}
    (hres : sspMultiAgent G d γ target
      (fun b _ ↦ walkHasKnockoutSchedule K d target Ω (C b) B (Δ b) T) = some ⟨a, w⟩) :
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
  obtain ⟨_, ⟨_, _, hsched⟩, hfirst, _⟩ := sspMultiAgent_sound G d γ target _ hres
  exact walkHasKnockoutSchedule_agent_sound w hfirst hsched

/-- Multi-agent confusion-feasibility soundness for `sspMultiAgent` (Section 5.3 & `Table 1`
Cases 4–5): whenever `sspMultiAgent` with per-agent
`walkHasConfusionSchedule Q Qc target (Cc b) B qStar (Δc b) T` returns `some ⟨a, w⟩`, that pair
lifts to a genuine `α`-indexed movement and confusion feasible solution (sending excess agents
`b ≠ a` to `none` at `t = 1` with zero actions) under heterogeneous parameters `C, Cc, Δc`,
achieving `SatisfiesRequiredPED Q Qc target qStar x z` and `minTimeObj x target = max 1 w.length`.
-/
theorem sspMultiAgent_confusion_sound [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (d : σ → V → Bool) (Q Qc : V → ℝ) (γ : α → V) (target : V)
    (C Cc : α → ℝ) (B qStar : ℝ) (Δc : α → ℕ) (T : ℕ) {a : α} {w : G.Walk (γ a) target}
    (hres : sspMultiAgent G d γ target
      (fun b _ ↦ walkHasConfusionSchedule Q Qc target (Cc b) B qStar (Δc b) T) =
        some ⟨a, w⟩) :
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
  obtain ⟨_, ⟨_, _, hsched⟩, hfirst, _⟩ := sspMultiAgent_sound G d γ target _ hres
  exact walkHasConfusionSchedule_agent_sound w hfirst hsched

end SSPProcedure

/-! ### Concrete suboptimality and multi-agent confusion witnesses -/

section Witnesses

/-- Concrete suboptimality counterexample for the Section 5.3 `SSP` heuristic (matching `Tables 1–2`
`Not opt`): on a 6-vertex graph (`0 → 1 → 5` of length 2, `0 → 2 → 1 → 5` of length 3, and
`0 → 2 → 3 → 4 → 5` of length 4) with `Ω = 2`, `B = 1`, `C₀ = 1`, `Δ = 5`, `T = 5`, two sensors
covering only vertex `1`, and knockout available only from vertex `2`, `sspAgentLoop` first tries
`0 → 1 → 5`, fails to clear `1`, deletes `1`, and returns `0 → 2 → 3 → 4 → 5` of length `4`, whereas
the optimal solution uses `0 → 2 → 1 → 5` (knocking out at `2`) in time `3 < 4`. -/
theorem sspHeuristic_suboptimal_witness :
    let G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)
    let d : Fin 2 → Fin 6 → Bool := fun _ v ↦ decide (v = 1)
    let K : Fin 2 → Fin 6 → Bool := fun _ v ↦ decide (v = 2)
    let canTrav := fun (_ : Finset (Fin 6)) (w : G.Walk (0 : Fin 6) 5) ↦
      walkHasKnockoutSchedule K d 5 2 1 1 5 5 w
    (∃ (wH : G.Walk (0 : Fin 6) 5) (hwH : ∀ v ∈ wH.support, v ∈ (Finset.univ : Finset (Fin 6))),
      sspAgentLoop G d 0 5 canTrav Finset.univ = some ⟨wH, hwH⟩ ∧ wH.length = 4) ∧
    (∃ (x : Unit → Fin 6 → Option (Fin 6) → ℝ)
       (αVar : Unit → Fin 6 → Fin 6 → ℝ)
       (lam : Fin 2 → Fin 6 → ℝ)
       (y : Fin 2 → Unit → Fin 6 → ℝ),
      IsMovementFeasible G (fun _ ↦ (0 : Fin 6)) 5 x ∧
      SatisfiesHorizonTarget x 5 ∧
      SatisfiesTargetExit x 5 ∧
      SatisfiesExcessAgentsKnockout x αVar 5 ∧
      IsKnockoutFeasible K d 5 2 (fun _ ↦ 1) 1 (fun _ ↦ 5) 5 x αVar lam y ∧
      minTimeObj x 5 = 3) := by
  let G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)
  let d : Fin 2 → Fin 6 → Bool := fun _ v ↦ decide (v = 1)
  let K : Fin 2 → Fin 6 → Bool := fun _ v ↦ decide (v = 2)
  have h01 : G.Adj 0 1 := by simp [G]
  have h15 : G.Adj 1 5 := by simp [G]
  have h02 : G.Adj 0 2 := by simp [G]
  have h21 : G.Adj 2 1 := by simp [G]
  have h23 : G.Adj 2 3 := by simp [G]
  have h34 : G.Adj 3 4 := by simp [G]
  have h45 : G.Adj 4 5 := by simp [G]
  let canTrav := fun (_ : Finset (Fin 6)) (w : G.Walk (0 : Fin 6) 5) ↦
    walkHasKnockoutSchedule K d 5 2 1 1 5 5 w
  constructor
  · let q1 : G.Walk (0 : Fin 6) 5 := .cons h01 (.cons h15 .nil)
    have hcomp1 := shortestActiveWalk_complete G q1 (fun _ _ ↦ Finset.mem_univ _)
    cases hsaw1 : shortestActiveWalk G Finset.univ 0 5 with
    | none => simp [hsaw1] at hcomp1
    | some p1 =>
      rcases p1 with ⟨w1, hw1_act⟩
      have hw1_len : w1.length = 2 := by
        have hle := shortestActiveWalk_optimal G hsaw1 q1 (fun _ _ ↦ Finset.mem_univ _)
        have hq1_len : q1.length = 2 := rfl
        have hge : 2 ≤ w1.length := by
          cases w1 with
          | @cons _ u _ hu0 w1' =>
            cases w1' with
            | nil => simp [G] at hu0
            | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
        omega
      have hw1_mid : w1.getVert 1 = 1 := by
        have hadj0 : G.Adj 0 (w1.getVert 1) := by
          simpa using w1.adj_getVert_succ (i := 0) (by omega)
        have hadj5 : G.Adj (w1.getVert 1) 5 := by
          have := w1.adj_getVert_succ (i := 1) (by omega)
          rwa [show w1.getVert 2 = 5 from w1.getVert_of_length_le (by omega)] at this
        simp only [G, SimpleGraph.fromRel_adj] at hadj0
        rcases hadj0.2 with h | h
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h2
          · simp at h1
          · rw [h2] at hadj5; simp [G] at hadj5
          · simp at h1
          · simp at h1
          · simp at h1
          · simp at h1
        · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            simp at h2
      have hfail1 : canTrav Finset.univ w1 = false := by
        rw [Bool.eq_false_iff]; intro htr
        obtain ⟨_, _, _, S, _, _, hScard⟩ := walkHasKnockoutSchedule_eq_true_iff.mp htr
        have hcard1 := hScard ⟨1, by simp⟩ (by simp) (by simp [hw1_len])
          (by simp [hw1_mid])
        have hfilt : (Finset.univ.filter fun s : Fin 2 ↦
            d s (w1.getVert 1) = true ∧
            ¬ ∃ τ ∈ S, max 1 (1 - 5) ≤ τ.val ∧ τ.val ≤ 1 ∧
              K s (w1.getVert τ.val) = true) = Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨by simp [hw1_mid, d], ?_⟩
          rintro ⟨τ, _, _, hhi, hK⟩
          have hτ1 : τ.val = 1 := by omega
          rw [hτ1, hw1_mid] at hK
          simp [K] at hK
        rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard1
        omega
      have hvDel1 : maxSensorVertex d w1.support w1.support_ne_nil = 1 := by
        have hmem1 : (1 : Fin 6) ∈ w1.support := by
          rw [← hw1_mid]
          exact SimpleGraph.Walk.getVert_mem_support w1 1
        have hle := le_sensorCoverCount_maxSensorVertex d w1.support w1.support_ne_nil hmem1
        have hcnt1 : sensorCoverCount d 1 = 2 := by decide
        have hcnt_le : ∀ v : Fin 6, 2 ≤ sensorCoverCount d v → v = 1 := fun v hv ↦ by
          rw [sensorCoverCount_def] at hv
          fin_cases v <;> simp_all [d]
        exact hcnt_le _ (hcnt1.symm.trans_le hle)
      let act2 : Finset (Fin 6) := Finset.univ.erase 1
      let q2 : G.Walk (0 : Fin 6) 5 := .cons h02 (.cons h23 (.cons h34 (.cons h45 .nil)))
      have hq2_act : ∀ v ∈ q2.support, v ∈ act2 := fun v hv ↦ by
        simp only [q2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
      have hcomp2 := shortestActiveWalk_complete G q2 hq2_act
      cases hsaw2 : shortestActiveWalk G act2 0 5 with
      | none => simp [hsaw2] at hcomp2
      | some p2 =>
        rcases p2 with ⟨w2, hw2_act⟩
        have hw2_len : w2.length = 4 := by
          have hle := shortestActiveWalk_optimal G hsaw2 q2 hq2_act
          have hq2_len : q2.length = 4 := rfl
          have hge : 4 ≤ w2.length := by
            by_contra hlt4
            have hno1 : ∀ z ∈ w2.support, z ≠ 1 := fun z hz hz1 ↦ by
              have hzmem := hw2_act z hz
              rw [hz1] at hzmem
              simp [act2] at hzmem
            cases w2 with
            | @cons _ u1 _ hu0 w2a =>
              have hu1_ne : u1 ≠ 1 := hno1 u1 (by simp)
              have hu1_eq : u1 = 2 := by
                simp only [G, SimpleGraph.fromRel_adj] at hu0
                rcases hu0.2 with h | h
                · rcases h with ⟨_, k2⟩ | ⟨k1, _⟩ | ⟨_, k2⟩ | ⟨k1, _⟩ | ⟨k1, _⟩ |
                    ⟨k1, _⟩ | ⟨k1, _⟩
                  · exact absurd k2 hu1_ne
                  · simp at k1
                  · exact k2
                  · simp at k1
                  · simp at k1
                  · simp at k1
                  · simp at k1
                · rcases h with ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ |
                    ⟨_, k2⟩ | ⟨_, k2⟩ <;> simp at k2
              subst hu1_eq
              cases w2a with
              | @cons _ u2 _ hu12 w2b =>
                have hu2_ne : u2 ≠ 1 := hno1 u2 (by simp)
                cases w2b with
                | nil => simp [G] at hu12
                | @cons _ u3 _ hu23 w2c =>
                  cases w2c with
                  | nil =>
                    simp only [G, SimpleGraph.fromRel_adj] at hu12 hu23
                    have h2_03 : u2 = 0 ∨ u2 = 3 := by
                      rcases hu12.2 with h | h
                      · rcases h with ⟨k1, _⟩ | ⟨k1, _⟩ | ⟨k1, _⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ |
                          ⟨k1, _⟩ | ⟨k1, _⟩
                        · simp at k1
                        · simp at k1
                        · simp at k1
                        · exact absurd k2 hu2_ne
                        · exact Or.inr k2
                        · simp at k1
                        · simp at k1
                      · rcases h with ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨k1, _⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ |
                          ⟨_, k2⟩ | ⟨_, k2⟩
                        · simp at k2
                        · simp at k2
                        · exact Or.inl k1
                        · simp at k2
                        · simp at k2
                        · simp at k2
                        · simp at k2
                    rcases h2_03 with rfl | rfl <;> simp at hu23
                  | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlt4; omega
          omega
        have hok2 : canTrav act2 w2 = true := by
          rw [walkHasKnockoutSchedule_eq_true_iff]
          refine ⟨by simp [hw2_len], by simp, by simp, ∅, by simp, by norm_num, ?_⟩
          intro t htpos htle hne
          have hne1 : w2.getVert t.val ≠ 1 := fun h1 ↦ by
            have hmem := hw2_act (w2.getVert t.val) (SimpleGraph.Walk.getVert_mem_support w2 t.val)
            rw [h1] at hmem
            simp [act2] at hmem
          have hfilt0 : (Finset.univ.filter fun s : Fin 2 ↦
              d s (w2.getVert t.val) = true ∧
              ¬ ∃ τ ∈ (∅ : Finset (Fin 6)), max 1 (t.val - 5) ≤ τ.val ∧ τ.val ≤ t.val ∧
                K s (w2.getVert τ.val) = true) = ∅ := by
            ext s; simp [d, hne1]
          rw [hfilt0, Finset.card_empty]; norm_num
        have hstep1 : sspAgentLoop G d 0 5 canTrav Finset.univ =
            some ⟨w2, fun v hv ↦ Finset.mem_univ v⟩ := by
          rw [sspAgentLoop]
          simp only [hsaw1, hfail1, Bool.false_eq_true, ↓reduceIte]
          have hstep2_gen : ∀ (s : Finset (Fin 6)) (hs : s = act2),
              sspAgentLoop G d 0 5 canTrav s =
                some ⟨w2, fun v hv ↦ hs ▸ hw2_act v hv⟩ := by
            rintro _ rfl
            rw [sspAgentLoop]
            simp only [hsaw2, hok2, ↓reduceIte]
          rw [hstep2_gen _ (by rw [hvDel1])]
        exact ⟨w2, fun v _ ↦ Finset.mem_univ v, hstep1, hw2_len⟩
  · let wOpt : G.Walk (0 : Fin 6) 5 := .cons h02 (.cons h21 (.cons h15 .nil))
    have hfirst : ∀ i < wOpt.length, wOpt.getVert i ≠ 5 := by
      intro i hi
      have : i < 3 := hi
      interval_cases i <;> simp [wOpt]
    have hsched : walkHasKnockoutSchedule K d 5 2 1 1 5 5 wOpt = true := by
      rw [walkHasKnockoutSchedule_eq_true_iff]
      refine ⟨by simp [wOpt], by simp, by simp, {1}, fun τ hτ ↦ by
          simp only [Finset.mem_singleton] at hτ; subst hτ; simp [wOpt, K],
        by norm_num, fun t ht hle hne ↦ ?_⟩
      have hlen3 : wOpt.length = 3 := rfl
      have h1 : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
      rcases h1 with h1 | h2 | h3
      · have hv2 : wOpt.getVert t.val = 2 := by simp [h1, wOpt]
        have hfilt : (Finset.univ.filter fun s : Fin 2 ↦
            d s (wOpt.getVert t.val) = true ∧
            ¬ ∃ τ ∈ ({1} : Finset (Fin 6)), max 1 (t.val - 5) ≤ τ.val ∧ τ.val ≤ t.val ∧
              K s (wOpt.getVert τ.val) = true) = ∅ := by
          ext s; simp [d, hv2]
        rw [hfilt, Finset.card_empty]; norm_num
      · have hfilt : (Finset.univ.filter fun s : Fin 2 ↦
            d s (wOpt.getVert t.val) = true ∧
            ¬ ∃ τ ∈ ({1} : Finset (Fin 6)), max 1 (t.val - 5) ≤ τ.val ∧ τ.val ≤ t.val ∧
              K s (wOpt.getVert τ.val) = true) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_not]
          intro _
          exact ⟨1, Finset.mem_singleton_self 1, by omega, by omega, by simp [wOpt, K]⟩
        rw [hfilt, Finset.card_empty]; norm_num
      · exact absurd (by simp [h3, wOpt] : wOpt.getVert t.val = 5) hne
    obtain ⟨x, αVar, lam, y, hx, htgt, hexit, hexcess, hkfeas, hmin⟩ :=
      walkHasKnockoutSchedule_sound wOpt hfirst hsched
    exact ⟨x, αVar, lam, y, hx, htgt, hexit, hexcess, hkfeas, by simpa [wOpt] using hmin⟩

/-- Concrete 2-agent heterogeneous confusion witness for `sspMultiAgent` on
`SimpleGraph.pathGraph 3` (`0 - 1 - 2`, `target = 2`, `γ = fun _ ↦ 0`): agent `0` has confusion
cost `Cc 0 = 2 > B = 1` whereas agent `1` has confusion cost `Cc 1 = 1 ≤ B = 1` and duration
`Δc 1 = 2`, so `sspMultiAgent` selects agent `1` on `0 → 1 → 2` and lifts via
`sspMultiAgent_confusion_sound` to a genuine `Fin 2`-indexed feasible movement-and-confusion
solution achieving `PED ≥ 3/4` and `minTimeObj = 2`. -/
theorem sspMultiAgent_confusion_witness :
    let G := SimpleGraph.pathGraph 3
    let d : Unit → Fin 3 → Bool := fun _ v ↦ decide (v = 1)
    let Q : Fin 3 → ℝ := fun v ↦ if v = 1 then 1 / 4 else 1
    let Qc : Fin 3 → ℝ := fun _ ↦ 1
    let γ : Fin 2 → Fin 3 := fun _ ↦ 0
    let C : Fin 2 → ℝ := fun _ ↦ 1
    let Cc : Fin 2 → ℝ := ![2, 1]
    let Δc : Fin 2 → ℕ := ![1, 2]
    ∃ (a : Fin 2) (w : G.Walk (γ a) 2)
      (x : Fin 2 → Fin 3 → Option (Fin 3) → ℝ)
      (β : Fin 2 → Fin 3 → ℝ)
      (z : Fin 3 → ℝ)
      (δ : Fin 2 → Fin 3 → Fin 3 → ℝ),
      sspMultiAgent G d γ 2
        (fun b _ ↦ walkHasConfusionSchedule Q Qc 2 (Cc b) 1 (3 / 4) (Δc b) 2) =
          some ⟨a, w⟩ ∧
      a = 1 ∧
      IsMovementFeasible G γ 2 x ∧
      IsSingleUsedAgent x ∧
      SatisfiesHorizonTarget x 2 ∧
      SatisfiesTargetExit x 2 ∧
      SatisfiesExcessAgents x 2 ∧
      SatisfiesExcessAgentsAction x (fun _ _ _ ↦ 0) β 2 ∧
      IsConfusionFeasible C Cc 1 Δc 2 x (fun _ _ _ ↦ 0) β z δ ∧
      SatisfiesRequiredPED Q Qc 2 (3 / 4) x z ∧
      minTimeObj x 2 = 2 := by
  let G := SimpleGraph.pathGraph 3
  let d : Unit → Fin 3 → Bool := fun _ v ↦ decide (v = 1)
  let Q : Fin 3 → ℝ := fun v ↦ if v = 1 then 1 / 4 else 1
  let Qc : Fin 3 → ℝ := fun _ ↦ 1
  let γ : Fin 2 → Fin 3 := fun _ ↦ 0
  let C : Fin 2 → ℝ := fun _ ↦ 1
  let Cc : Fin 2 → ℝ := ![2, 1]
  let Δc : Fin 2 → ℕ := ![1, 2]
  have h01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have h12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  let q : G.Walk (0 : Fin 3) 2 := .cons h01 (.cons h12 .nil)
  have hcomp := shortestActiveWalk_complete G q (fun _ _ ↦ Finset.mem_univ _)
  cases hsaw : shortestActiveWalk G Finset.univ (0 : Fin 3) 2 with
  | none => simp [hsaw] at hcomp
  | some p =>
    rcases p with ⟨w1, hw1⟩
    have hw1_len : w1.length = 2 := by
      have hle := shortestActiveWalk_optimal G hsaw q (fun _ _ ↦ Finset.mem_univ _)
      have hq_len : q.length = 2 := rfl
      have hge : 2 ≤ w1.length := by
        cases w1 with
        | @cons _ u _ hu0 w1' =>
          cases w1' with
          | nil => simp [G, SimpleGraph.pathGraph_adj] at hu0
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
      omega
    have hok1 : walkHasConfusionSchedule Q Qc 2 (Cc 1) 1 (3 / 4) (Δc 1) 2 w1 = true := by
      rw [walkHasConfusionSchedule_eq_true_iff]
      refine ⟨by simp [hw1_len], by simp, {1}, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        simp only [Finset.mem_singleton] at hτ
        subst hτ
        simp [hw1_len]
      · intro t _
        exact (Finset.card_filter_le _ _).trans (by simp)
      · simp [Cc]
      · rw [walkConfusionPED_def]
        have hempty : @Finset.filter (Fin 3) (fun t ↦
            0 < t.val ∧ t.val ≤ w1.length ∧ w1.getVert t.val ≠ 2 ∧
              ¬ ∃ τ ∈ ({1} : Finset (Fin 3)),
                max 1 (t.val - Δc 1) ≤ τ.val ∧ τ.val ≤ t.val)
            (Classical.decPred _) Finset.univ = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_not]
          intro htpos htle hne
          have ht1 : t.val = 1 := by
            have ht2 : t.val ≠ 2 := fun h2 ↦ hne (by
              rw [h2]; exact w1.getVert_of_length_le (by omega))
            omega
          exact ⟨1, Finset.mem_singleton_self 1, by simp [Δc], by omega⟩
        rw [hempty, Finset.prod_empty, one_mul, Finset.prod_const_one]
        norm_num
    have hloop1 : sspAgentLoop G d (γ 1) 2
        (fun _ ↦ walkHasConfusionSchedule Q Qc 2 (Cc 1) 1 (3 / 4) (Δc 1) 2) Finset.univ =
          some ⟨w1, hw1⟩ := by
      rw [sspAgentLoop]
      simp [γ, hsaw, hok1]
    obtain ⟨a, w, hres, hw_le⟩ := sspMultiAgent_exists_of_agentLoop G d γ 2
      (fun b _ ↦ walkHasConfusionSchedule Q Qc 2 (Cc b) 1 (3 / 4) (Δc b) 2) hloop1
    have ha1 : a = 1 := by
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · exfalso
        obtain ⟨_, ⟨_, _, hsched0⟩, _, _⟩ := sspMultiAgent_sound G d γ 2 _ hres
        obtain ⟨_, _, S, _, _, hbud0, hped0⟩ := walkHasConfusionSchedule_eq_true_iff.mp hsched0
        have hS0 : S = ∅ := by
          by_contra hne
          obtain ⟨τ, hτ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨τ, hτ⟩
          have hcard_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
          rw [show Cc 0 = 2 from rfl] at hbud0
          linarith
        subst hS0
        have hw0_ge : 2 ≤ w.length := by
          cases w with
          | @cons _ u _ hu0 w' =>
            cases w' with
            | nil => simp [G, γ, SimpleGraph.pathGraph_adj] at hu0
            | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
        have hw0_len : w.length = 2 := by omega
        have hw0_mid : w.getVert 1 = 1 := by
          have hadj0 : G.Adj 0 (w.getVert 1) := by
            simpa [γ] using w.adj_getVert_succ (i := 0) (by omega)
          have hadj0' : 1 = (w.getVert 1).val := by
            simpa [G, SimpleGraph.pathGraph_adj] using hadj0
          exact Fin.ext hadj0'.symm
        rw [walkConfusionPED_def] at hped0
        have h1_set : @Finset.filter (Fin 3) (fun t ↦
            0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ 2 ∧
              ¬ ∃ τ ∈ (∅ : Finset (Fin 3)),
                max 1 (t.val - Δc 0) ≤ τ.val ∧ τ.val ≤ t.val)
            (Classical.decPred _) Finset.univ = {1} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            false_and, exists_false, not_false_eq_true, and_true, Finset.mem_singleton]
          constructor
          · rintro ⟨htpos, htle, hne⟩
            have ht2 : t.val ≠ 2 := fun h2 ↦ hne (by
              rw [h2]; exact w.getVert_of_length_le (by omega))
            ext; simp; omega
          · rintro rfl
            exact ⟨by simp, by simp [hw0_len], by simp [hw0_mid]⟩
        have h2_set : @Finset.filter (Fin 3) (fun t ↦
            0 < t.val ∧ t.val ≤ w.length ∧ w.getVert t.val ≠ 2 ∧
              ∃ τ ∈ (∅ : Finset (Fin 3)),
                max 1 (t.val - Δc 0) ≤ τ.val ∧ τ.val ≤ t.val)
            (Classical.decPred _) Finset.univ = ∅ := by
          ext t; simp
        rw [h1_set, h2_set, Finset.prod_singleton, Finset.prod_empty, mul_one] at hped0
        have hQ1 : Q (w.getVert (1 : Fin 3).val) = 1 / 4 := by simp [hw0_mid, Q]
        linarith
      · rfl
    have hw_ge2 : 2 ≤ w.length := by
      cases w with
      | @cons _ u _ hu0 w' =>
        cases w' with
        | nil => simp [G, γ, SimpleGraph.pathGraph_adj] at hu0
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
    have hw_len2 : w.length = 2 := by omega
    obtain ⟨x, β, z, δ, hx, hsingle, htgt, hexit, hexcess0, hexcess, hcfeas, hreq, hmin⟩ :=
      sspMultiAgent_confusion_sound G d Q Qc γ 2 C Cc 1 (3 / 4) Δc 2 hres
    exact ⟨a, w, x, β, z, δ, hres, ha1, hx, hsingle, htgt, hexit, hexcess0, hexcess, hcfeas,
      hreq, by simpa [hw_len2] using hmin⟩

end Witnesses

end Papers.arxiv_2106_08826
