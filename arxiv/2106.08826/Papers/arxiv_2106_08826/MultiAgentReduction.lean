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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Agent Variable Reduction Analysis

Analysis of the shortest-path variable reduction `\label{reduction2}`
(`t + D_{vN} > T → x_{avt} = 0`) in multi-agent formulations with knockout (`\label{eqexcess1}`,
Section 3.3) or confusion (`\label{eqexcess2}`, Section 5) from J. E. Beasley, *A discrete
optimisation approach for target path planning whilst evading sensors* (`arXiv:2106.08826`, June
2021, rev. September 2021):

- Explicit multi-agent counterexamples showing that `\label{reduction2}` fails under
  `SatisfiesTargetExit` together with `SatisfiesExcessAgentsKnockout` or
  `SatisfiesExcessAgentsAction` whenever a supporting
  agent executes a knockout or confusion action at `t ≥ 1` and exits to `none` without reaching
  `target` (`Papers.arxiv_2106_08826.reduction2_multiagent_knockout_counterexample`,
  `Papers.arxiv_2106_08826.reduction2_multiagent_confusion_counterexample`).
- Repaired agent-level reductions for action-free agents
  (`Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_no_action`,
  `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_no_knockout`) and unconditional single-agent
  validity under `SatisfiesHorizonTarget`
  (`Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_horizon_subsingleton`).

## Main declarations

- `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_no_action`,
  `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_no_knockout`,
  `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_horizon_subsingleton`.
- `Papers.arxiv_2106_08826.reduction2_multiagent_knockout_counterexample`,
  `Papers.arxiv_2106_08826.reduction2_multiagent_confusion_counterexample`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2106.08826`):
- Section 2.3 (`\label{reduction2}`, line 893), Section 3.3 (`\label{eqexcess1}`, line 1077), and
  Section 5 (`\label{eqexcess2}`, line 1497).

## Formalization Notes

- In `\label{reduction2}` (line 893), once `\label{eqexcess0}` is relaxed to `\label{eqexcess1}`
  (Section 3.3, line 1077) or `\label{eqexcess2}` (Section 5, line 1497), a multi-agent solution
  can use one agent solely to initiate a knockout or confusion action at a vertex `v` with
  `T < t + D_{vN}` and exit to `none` without visiting `target`. See
  `reduction2_multiagent_knockout_counterexample`, `reduction2_multiagent_confusion_counterexample`,
  and the repaired statements `eq_zero_of_add_edist_gt_of_no_action`,
  `eq_zero_of_add_edist_gt_of_no_knockout`, and
  `eq_zero_of_add_edist_gt_of_horizon_subsingleton`.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Private helpers -/

section Helpers

private lemma exists_eq_one_of_one_le_sum_binary {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) (hle : 1 ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, f i = 1 := by
  by_contra hnone; push Not at hnone
  have hzero : ∑ i ∈ s, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hf i hi).eq_zero_of_ne_one (hnone i hi)
  linarith

private lemma pathGraph4_edist_zero_three :
    (SimpleGraph.pathGraph 4).edist 0 3 = 3 := by
  have h03 : (SimpleGraph.pathGraph 4).edist 0 3 ≤ 3 := by
    have h01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (SimpleGraph.pathGraph 4).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    have h23 : (SimpleGraph.pathGraph 4).Adj 2 3 := by simp [SimpleGraph.pathGraph_adj]
    simpa using SimpleGraph.edist_le (.cons h01 (.cons h12 h23.toWalk))
  have hgt2 : 2 < (SimpleGraph.pathGraph 4).edist 0 3 := by
    by_contra hle; push Not at hle
    have hne_top : (SimpleGraph.pathGraph 4).edist 0 3 ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) h03
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : w.length ≤ 2 := Nat.cast_le.mp (hw.symm ▸ hle)
    have hshort : (SimpleGraph.pathGraph 4).Adj 0 3 ∨
        ∃ u : Fin 4, (SimpleGraph.pathGraph 4).Adj 0 u ∧ (SimpleGraph.pathGraph 4).Adj u 3 := by
      cases w with
      | cons hu0 w' =>
        rcases w' with _ | ⟨huv, w''⟩
        · exact Or.inl hu0
        · rcases w'' with _ | ⟨_, _⟩
          · exact Or.inr ⟨_, hu0, huv⟩
          · simp at hlen
    rcases hshort with h03' | ⟨u, hu0, hu3⟩
    · simp [SimpleGraph.pathGraph_adj] at h03'
    · fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]
  exact le_antisymm h03 (Order.add_one_le_of_lt hgt2)

end Helpers

/-! ### Multi-agent `\label{reduction2}` erratum and repaired reductions -/

section MultiAgentReduction2

variable {V α : Type*} [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}

/-- Repaired `\label{reduction2}` under `\label{eqexcess2}`: for any individual agent `a` that
neither initiates a knockout nor initiates a confusion action at any positive time step `t ≥ 1`,
`T < t + G.edist v target` forces `x a t (some v) = 0`. -/
theorem eq_zero_of_add_edist_gt_of_no_action {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {αVar : α → Fin (T + 1) → V → ℝ}
    {β : α → Fin (T + 1) → ℝ} {target : V} (hexit : SatisfiesTargetExit x target)
    (hexcess : SatisfiesExcessAgentsAction x αVar β target)
    {a : α} (hα0 : ∀ t v, 0 < t.val → αVar a t v = 0)
    (hβ0 : ∀ t, 0 < t.val → β a t = 0)
    {t : Fin (T + 1)} {v : V} (htpos : 0 < t.val)
    (hgt : (T : ℕ∞) < (t.val : ℕ∞) + G.edist v target) : x a t (some v) = 0 := by
  classical
  have hT : 0 < T := by have := t.isLt; omega
  refine (hfeas.binary a t (some v)).eq_zero_of_ne_one fun h1 ↦ ?_
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  have hpos_t : pos a t = some v := by rw [hx] at h1; exact indicatorOfWalk_eq_one_iff.mp h1
  let tOne : Fin (T + 1) := ⟨1, Nat.succ_lt_succ hT⟩
  have hnone1 : x a tOne none = 0 := by
    rw [hx, indicatorOfWalk_eq_zero_iff]
    intro hnone
    have hnone_t := hwalk.eq_none_of_le htpos hnone
    rw [hpos_t] at hnone_t
    cases hnone_t
  have hex := hexcess a hT
  have hsumα : ∑ v' : V, ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val),
      αVar a s v' = 0 :=
    Finset.sum_eq_zero fun v' _ ↦
      Finset.sum_eq_zero fun s hs ↦ hα0 s v' (Finset.mem_filter.mp hs).2
  have hsumβ : ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val), β a s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ hβ0 s (Finset.mem_filter.mp hs).2
  change 1 - (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val), x a s (some target)) -
      (∑ v' : V, ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val), αVar a s v') -
      (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val), β a s) ≤ x a tOne none at hex
  rw [hnone1, hsumα, hsumβ] at hex
  have hsum1 : 1 ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val),
      x a s (some target) := by linarith
  obtain ⟨t', ht'mem, ht'1⟩ := exists_eq_one_of_one_le_sum_binary
    (Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val))
    (fun s _ ↦ hfeas.binary a s (some target)) hsum1
  obtain ⟨_, hbound, ht'le⟩ :=
    hfeas.le_and_add_edist_le_of_targetExit hexit (Finset.mem_filter.mp ht'mem).2 ht'1 h1
  exact absurd (hbound.trans ht'le) (not_le_of_gt hgt)

/-- Repaired `\label{reduction2}` under `\label{eqexcess1}`: for any individual agent `a` that
never initiates a knockout action at any positive time step `t ≥ 1`, `T < t + G.edist v target`
forces `x a t (some v) = 0`. -/
theorem eq_zero_of_add_edist_gt_of_no_knockout {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {αVar : α → Fin (T + 1) → V → ℝ} {target : V}
    (hexit : SatisfiesTargetExit x target)
    (hexcess : SatisfiesExcessAgentsKnockout x αVar target)
    {a : α} (hα0 : ∀ t v, 0 < t.val → αVar a t v = 0)
    {t : Fin (T + 1)} {v : V} (htpos : 0 < t.val)
    (hgt : (T : ℕ∞) < (t.val : ℕ∞) + G.edist v target) : x a t (some v) = 0 :=
  eq_zero_of_add_edist_gt_of_no_action hfeas hexit
    (satisfiesExcessAgentsAction_of_satisfiesExcessAgentsKnockout (fun _ _ _ ↦ le_rfl) hexcess)
    hα0 (fun _ _ ↦ rfl) htpos hgt

/-- Single-agent horizon-target variant of `\label{reduction2}`: when `α` is a `Subsingleton`
and `SatisfiesHorizonTarget x target` and `SatisfiesTargetExit x target` hold,
`T < t.val + G.edist v target` forces `x a t (some v) = 0` even when the agent initiates knockout
or confusion actions. -/
theorem eq_zero_of_add_edist_gt_of_horizon_subsingleton [Fintype α] [Subsingleton α]
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    {target : V} (htgt : SatisfiesHorizonTarget x target)
    (hexit : SatisfiesTargetExit x target) {a : α} {t : Fin (T + 1)} {v : V}
    (hgt : (T : ℕ∞) < (t.val : ℕ∞) + G.edist v target) : x a t (some v) = 0 := by
  classical
  refine (hfeas.binary a t (some v)).eq_zero_of_ne_one fun h1 ↦ ?_
  have hsum_le : 1 ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val),
      x a s (some target) := by
    have h := htgt
    rw [satisfiesHorizonTarget_iff, Finset.sum_eq_single a
      (fun b _ hba ↦ absurd (Subsingleton.elim b a) hba)
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)] at h
    exact h
  obtain ⟨t', ht'mem, ht'1⟩ := exists_eq_one_of_one_le_sum_binary
    (Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val))
    (fun s _ ↦ hfeas.binary a s (some target)) hsum_le
  obtain ⟨_, hbound, ht'le⟩ :=
    hfeas.le_and_add_edist_le_of_targetExit hexit (Finset.mem_filter.mp ht'mem).2 ht'1 h1
  exact absurd (hbound.trans ht'le) (not_le_of_gt hgt)

/-- Multi-agent knockout counterexample to `\label{reduction2}`: on `SimpleGraph.pathGraph 4`
(`T = 3`, two agents `Fin 2` starting at `0`, `target = 3`, two sensors covering `v = 1` with
`Ω = 2` and `d s 3 = false`), even with `SatisfiesHorizonTarget`, `SatisfiesTargetExit`,
`SatisfiesExcessAgentsKnockout`, and
`IsKnockoutFeasible` (`B = 1`, `M = 1`), supporting agent `1` knocks out both sensors at
`(t = 1, v = 0)` so agent `0` passes safely through `1` to reach `target = 3`, and then exits
to `none` at `t = 2`, giving `1 + G.edist 0 3 = 4 > 3 = T` with `x 1 1 (some 0) = 1 ≠ 0`. -/
theorem reduction2_multiagent_knockout_counterexample :
    let G := SimpleGraph.pathGraph 4
    let d : Fin 2 → Fin 4 → Bool := fun _ v ↦ decide (v = 1)
    let K : Fin 2 → Fin 4 → Bool := fun _ v ↦ decide (v = 0)
    ∃ (x : Fin 2 → Fin 4 → Option (Fin 4) → ℝ)
      (αVar : Fin 2 → Fin 4 → Fin 4 → ℝ)
      (lam : Fin 2 → Fin 4 → ℝ)
      (y : Fin 2 → Fin 2 → Fin 4 → ℝ),
      (∀ s, d s 3 = false) ∧ (1 : Fin 4) ∈ vulnerableVertices d 3 2 ∧
      IsMovementFeasible G (fun _ ↦ (0 : Fin 4)) 3 x ∧
      SatisfiesHorizonTarget x 3 ∧
      SatisfiesTargetExit x 3 ∧
      SatisfiesExcessAgentsKnockout x αVar 3 ∧
      IsKnockoutFeasible K d 3 2 (fun _ ↦ 1) 1 (fun _ ↦ 1) 1 x αVar lam y ∧
      ((3 : ℕ) : ℕ∞) < ((1 : Fin 4).val : ℕ∞) + G.edist 0 3 ∧
      x 1 1 (some 0) = 1 := by
  let G := SimpleGraph.pathGraph 4
  let d : Fin 2 → Fin 4 → Bool := fun _ v ↦ decide (v = 1)
  let K : Fin 2 → Fin 4 → Bool := fun _ v ↦ decide (v = 0)
  let pos : Fin 2 → Fin 4 → Option (Fin 4) := fun a t ↦
    if a = 0 then
      match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => some 3
    else
      if t.val ≤ 1 then some 0 else none
  let x := indicatorOfWalk pos
  let αVar : Fin 2 → Fin 4 → Fin 4 → ℝ := fun a t v ↦
    if a = 1 ∧ t.val = 1 ∧ v = 0 then 1 else 0
  let lam : Fin 2 → Fin 4 → ℝ := fun _ t ↦
    if t.val = 1 ∨ t.val = 2 then 1 else 0
  let y : Fin 2 → Fin 2 → Fin 4 → ℝ := fun _ _ _ ↦ 0
  have hwalk : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 4)) 3 pos := by
    refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a t ↦ ?_⟩
    fin_cases a <;> fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hxfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have htgt : SatisfiesHorizonTarget x 3 := by
    rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hexit : SatisfiesTargetExit x 3 := fun a t ht ↦ by
    fin_cases a <;> fin_cases t <;> first
      | exact absurd ht (by decide)
      | norm_num [x, indicatorOfWalk_apply, pos]
  have hexcess : SatisfiesExcessAgentsKnockout x αVar 3 := fun a _ ↦ by
    fin_cases a <;>
      · simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
        norm_num [x, indicatorOfWalk_apply, pos, αVar]
  have hbin : IsBinaryKnockoutVars αVar lam y :=
    ⟨fun _ _ _ ↦ Optimization.isBinary_ite _, fun _ _ ↦ Optimization.isBinary_ite _,
      fun _ _ _ ↦ Optimization.isBinary_zero⟩
  have hat : SatisfiesKnockoutAtVertex x αVar := fun a t v ht ↦ by
    fin_cases a <;> fin_cases t <;> fin_cases v <;> first
      | exact absurd ht (by decide)
      | norm_num [αVar, x, indicatorOfWalk_apply, pos]
  have hbud : SatisfiesKnockoutBudget (fun _ ↦ (1 : ℝ)) 1 αVar := by
    rw [satisfiesKnockoutBudget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [αVar]
  have hcnt : ∀ s (t : Fin 4), 0 < t.val →
      knockoutWindowCount K (fun _ ↦ 1) αVar s t = lam s t := fun s t ht ↦ by
    rw [knockoutWindowCount_def]
    have hKs : Finset.univ.filter (fun j : Fin 4 ↦ K s j = true) = {0} := by decide
    rw [hKs, Finset.sum_singleton, Fin.sum_univ_two]
    fin_cases t
    · exact absurd ht (by decide)
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (1 - 1) ≤ τ.val ∧ τ.val ≤ 1) =
          {1} := by decide
      rw [hf, Finset.sum_singleton, Finset.sum_singleton]; norm_num [lam, αVar]
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (2 - 1) ≤ τ.val ∧ τ.val ≤ 2) =
          {1, 2} := by decide
      rw [hf, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num [lam, αVar]
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (3 - 1) ≤ τ.val ∧ τ.val ≤ 3) =
          {2, 3} := by decide
      rw [hf, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; norm_num [lam, αVar]
  have hdet_lo : SatisfiesDetectLower d 3 2 x lam y := fun s a t v ht hv _ ↦ by
    fin_cases t <;> fin_cases a <;> fin_cases v <;> first
      | exact absurd ht (by decide)
      | exact absurd rfl (mem_vulnerableVertices_iff.mp hv).1
      | (dsimp only [y]; norm_num [x, indicatorOfWalk_apply, pos, lam])
  have hdet_lim : SatisfiesDetectLimit 2 y := fun _ _ _ ↦ by
    dsimp only [y]; norm_num
  have huseful : SatisfiesKnockoutUseful K αVar := fun _ _ v _ hK ↦ by
    have h0 := hK 0
    have hv0 : v ≠ 0 := by intro h; subst h; simp [K] at h0
    simp [αVar, hv0]
  have hv1 : (1 : Fin 4) ∈ vulnerableVertices d 3 2 := by
    rw [mem_vulnerableVertices_iff]; refine ⟨by decide, ?_⟩
    have hf : Finset.univ.filter (fun s : Fin 2 ↦ d s 1 = true) = Finset.univ := by decide
    rw [hf, Finset.card_univ, Fintype.card_fin]
  refine ⟨x, αVar, lam, y, fun _ ↦ rfl, hv1, hxfeas, htgt, hexit, hexcess,
    ⟨hbin, hat, huseful, hbud, fun s t ht ↦ by rw [hcnt s t ht],
      fun s t ht ↦ by rw [hcnt s t ht, div_one], hdet_lo, hdet_lim⟩,
    ?_, ?_⟩
  · change ((3 : ℕ) : ℕ∞) < ((1 : Fin 4).val : ℕ∞) + G.edist 0 3
    rw [pathGraph4_edist_zero_three]; decide
  · simp [x, indicatorOfWalk_apply, pos]

/-- Multi-agent confusion counterexample to `\label{reduction2}`: on `SimpleGraph.pathGraph 4`
(`T = 3`, two agents `Fin 2` starting at `0`, `target = 3`, confusion costs `Cc = ![2, 1]`,
`B = 1`, `Q 1 = 1/2 < 3/4 ≤ 9/10 = Qc 1`), even with `SatisfiesHorizonTarget`,
`SatisfiesTargetExit`, `SatisfiesExcessAgentsAction`,
`IsConfusionFeasible`, and `SatisfiesRequiredPED Q Qc 3 (3 / 4) x z`, agent `0` cannot afford
to confuse (`Cc 0 = 2 > B`), so agent `1` must initiate confusion at `t = 1` while at vertex `0`
and exit to `none` at `t = 2`, giving `1 + G.edist 0 3 = 4 > 3 = T` with
`x 1 1 (some 0) = 1 ≠ 0`. -/
theorem reduction2_multiagent_confusion_counterexample :
    let G := SimpleGraph.pathGraph 4
    let Q : Fin 4 → ℝ := fun v ↦ if v = 1 then 1 / 2 else 1
    let Qc : Fin 4 → ℝ := fun v ↦ if v = 1 then 9 / 10 else 1
    ∃ (x : Fin 2 → Fin 4 → Option (Fin 4) → ℝ)
      (αVar : Fin 2 → Fin 4 → Fin 4 → ℝ)
      (β : Fin 2 → Fin 4 → ℝ)
      (z : Fin 4 → ℝ)
      (δ : Fin 2 → Fin 4 → Fin 4 → ℝ),
      IsMovementFeasible G (fun _ ↦ (0 : Fin 4)) 3 x ∧
      SatisfiesHorizonTarget x 3 ∧
      SatisfiesTargetExit x 3 ∧
      SatisfiesExcessAgentsAction x αVar β 3 ∧
      IsConfusionFeasible (fun _ ↦ (1 : ℝ)) ![2, 1] 1 (fun _ ↦ 2) 3
        x αVar β z δ ∧
      SatisfiesRequiredPED Q Qc 3 (3 / 4) x z ∧
      pathPED Q 3 x < 3 / 4 ∧
      ((3 : ℕ) : ℕ∞) < ((1 : Fin 4).val : ℕ∞) + G.edist 0 3 ∧
      x 1 1 (some 0) = 1 := by
  let G := SimpleGraph.pathGraph 4
  let Q : Fin 4 → ℝ := fun v ↦ if v = 1 then 1 / 2 else 1
  let Qc : Fin 4 → ℝ := fun v ↦ if v = 1 then 9 / 10 else 1
  let pos : Fin 2 → Fin 4 → Option (Fin 4) := fun a t ↦
    if a = 0 then
      match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => some 3
    else
      if t.val ≤ 1 then some 0 else none
  let x := indicatorOfWalk pos
  let αVar : Fin 2 → Fin 4 → Fin 4 → ℝ := fun _ _ _ ↦ 0
  let β : Fin 2 → Fin 4 → ℝ := fun a t ↦ if a = 1 ∧ t.val = 1 then 1 else 0
  let z : Fin 4 → ℝ := fun t ↦ if 0 < t.val then 1 else 0
  let δ : Fin 2 → Fin 4 → Fin 4 → ℝ := fun a t v ↦
    if (a = 0 ∧ (t.val = 1 ∧ v = 1 ∨ t.val = 2 ∧ v = 2)) ∨
        (a = 1 ∧ t.val = 1 ∧ v = 0) then 1 else 0
  have hwalk : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 4)) 3 pos := by
    refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a t ↦ ?_⟩
    fin_cases a <;> fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hxfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have htgt : SatisfiesHorizonTarget x 3 := by
    rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hexit : SatisfiesTargetExit x 3 := fun a t ht ↦ by
    fin_cases a <;> fin_cases t <;> first
      | exact absurd ht (by decide)
      | norm_num [x, indicatorOfWalk_apply, pos]
  have hexcess : SatisfiesExcessAgentsAction x αVar β 3 := fun a _ ↦ by
    fin_cases a <;>
      · simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
        norm_num [x, indicatorOfWalk_apply, pos, αVar, β]
  have hbin : IsBinaryConfusionVars β z δ :=
    ⟨fun _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_ite _,
      fun _ _ _ ↦ Optimization.isBinary_ite _⟩
  have hc1 : SatisfiesConfusionActive (fun _ ↦ 2) β z := fun t ht ↦ by
    rw [confusionWindowCount_def, Fin.sum_univ_two]
    fin_cases t
    · exact absurd ht (by decide)
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (1 - 2) ≤ τ.val ∧ τ.val ≤ 1) =
          {1} := by decide
      simp only [hf, Finset.sum_singleton, z, β]; norm_num
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (2 - 2) ≤ τ.val ∧ τ.val ≤ 2) =
          {1, 2} := by decide
      simp only [hf, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), z, β]; norm_num
    · have hf : Finset.univ.filter (fun τ : Fin 4 ↦ max 1 (3 - 2) ≤ τ.val ∧ τ.val ≤ 3) =
          {1, 2, 3} := by decide
      simp only [hf, Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), z, β]; norm_num
  have hc1a : SatisfiesConfusionWhenActive x β := fun a t ht ↦ by
    fin_cases a <;> fin_cases t <;> first
      | exact absurd ht (by decide)
      | norm_num [β, x, indicatorOfWalk_apply, pos]
  have hbud : SatisfiesActionBudget (fun _ ↦ (1 : ℝ)) ![2, 1] 1 αVar β := by
    rw [satisfiesActionBudget_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [αVar, β]
  have hdelta : SatisfiesConfusionDelta 3 x z δ :=
    (satisfiesConfusionDelta_iff_eq_one hxfeas.binary hbin.z hbin.delta).mpr
      fun a t v ht hv ↦ by
        fin_cases a <;> fin_cases t <;> fin_cases v <;> first
          | exact absurd ht (by decide)
          | exact absurd rfl hv
          | norm_num [δ, x, indicatorOfWalk_apply, pos, z]
  have hped_base : pathPED Q 3 x = 1 / 2 := by
    rw [pathPED_indicatorOfWalk, pathPEDOfWalk_def, Finset.prod_filter,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [pos, Q]
  have hped_conf : confusionPathPED Q Qc 3 x z = 9 / 10 := by
    rw [confusionPathPED_def]
    have hL : ∏ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 < t.val), ∏ a : Fin 2,
        ∏ v ∈ @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ, Q v = 1 :=
      Finset.prod_eq_one fun t ht ↦ Finset.prod_eq_one fun a _ ↦ by
        have hz1 : z t = 1 := by
          dsimp [z]; split_ifs with h <;> [rfl; exact absurd (Finset.mem_filter.mp ht).2 h]
        have hz0 : z t ≠ 0 := by rw [hz1]; norm_num
        have he : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x a t (some v) = 1 ∧ z t = 0)
            (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz0]
        rw [he, Finset.prod_empty]
    have hR : ∏ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 < t.val), ∏ a : Fin 2,
        ∏ v ∈ @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, Qc v = 9 / 10 := by
      have hf : Finset.univ.filter (fun t : Fin 4 ↦ 0 < t.val) = {1, 2, 3} := by decide
      rw [hf, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two]
      have hs01 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 0 1 (some v) = 1 ∧ z 1 = 1)
          (Classical.decPred _) Finset.univ = {1} := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs11 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 1 1 (some v) = 1 ∧ z 1 = 1)
          (Classical.decPred _) Finset.univ = {0} := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs02 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 0 2 (some v) = 1 ∧ z 2 = 1)
          (Classical.decPred _) Finset.univ = {2} := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs12 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 1 2 (some v) = 1 ∧ z 2 = 1)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs03 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 0 3 (some v) = 1 ∧ z 3 = 1)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs13 : @Finset.filter (Fin 4) (fun v ↦ v ≠ 3 ∧ x 1 3 (some v) = 1 ∧ z 3 = 1)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      rw [hs01, hs11, hs02, hs12, hs03, hs13]
      simp [Qc]
    rw [hL, hR, one_mul]
  refine ⟨x, αVar, β, z, δ, hxfeas, htgt, hexit, hexcess,
    ⟨hbin, hc1, hc1a, hbud, hdelta⟩, by rw [satisfiesRequiredPED_iff, hped_conf]; norm_num,
    by rw [hped_base]; norm_num, ?_, ?_⟩
  · change ((3 : ℕ) : ℕ∞) < ((1 : Fin 4).val : ℕ∞) + G.edist 0 3
    rw [pathGraph4_edist_zero_three]; decide
  · simp [x, indicatorOfWalk_apply, pos]

end MultiAgentReduction2

end Papers.arxiv_2106_08826
