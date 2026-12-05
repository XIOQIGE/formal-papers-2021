module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Zomer, Nikola Bešinović, Mathijs M.
   de Weerdt, Rob M. P. Goverde, "The Maintenance Scheduling and Location Choice Problem for
   Railway Rolling Stock", arXiv:2103.00454, https://arxiv.org/abs/2103.00454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2103_00454.RAPP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum-Cut Conflict Generation and Redundant-Cut Post-Processing

Formalizes Steps 2–4 of the minimum-cut combinatorial Benders cut generation procedure for the
Maintenance Scheduling and Location Choice Problem (MSLCP) on top of the single-team Relaxed
Activity Planning Problem (RAPP) flow network under standard Lean axioms.

Given a RAPP instance and an $s$–$t$ flow $f$, the residual capacity assignment `rappResidualCap`
equips `TauCeti.ResidualHom` with forward slack capacities $c_e - f_e$ and reverse cancellation
capacities $f_e$. Restricting residual arrows to non-terminal vertices $u, v \notin \{s, t\}$
defines the *Reachable Components graph* $H = (N_G, E_H)$. Whenever $f$ is a maximum $s$–$t$ flow
and $(s, q_0)$ has positive residual capacity, the reachable job set
$C_{q_0} = \{q_0\} \cup (D(H, q_0) \cap Q)$ satisfies $|P(C_{q_0})| < \sum_{q \in C_{q_0}} v_q$,
certifying infeasibility of both the restricted RAPP subproblem and — via single-team relaxation
soundness — the restricted continuous 1-team APP subproblem (`appMinTeams (appInst.restrict C) 1 =
⊤`). Post-processing sorts raw conflict sets by cardinality and retains a duplicate-free,
inclusion-minimal antichain covering every generated conflict set.

## Main declarations

- **Residual graph and Reachable Components graph $H$**: `RAPPVertex.IsNonTerminal`,
  `rappResidualCap`, `ComponentHom`, `componentResidualCap`, `HReachable`,
  `HReachable.toPositiveReachable`.
- **Minimum-cut conflict job extraction and RAPP soundness**: `cutJobs`, `self_mem_cutJobs`,
  `cutJobs_nonempty`, `minCutCuts`, `nonempty_of_mem_minCutCuts`,
  `cutJobs_card_biUnion_lt_sum_dur`, `cutJobs_infeasible`,
  `exists_cutJobs_of_not_rappFeasible`.
- **Single-team APP infeasibility corollaries**: `cutJobs_not_appFeasible_one`,
  `cutJobs_appMinTeams_one_eq_top`, `minCutCuts_not_appFeasible_one`,
  `minCutCuts_appMinTeams_one_eq_top`, `exists_minCutCuts_appMinTeams_one_eq_top`.
- **Step 4 redundant-cut post-processing**: `insertIrredundantCut`, `removeRedundantCuts`,
  `mem_removeRedundantCuts_mem`, `forall_mem_exists_subset_removeRedundantCuts`,
  `removeRedundantCuts_nodup`, `removeRedundantCuts_antichain`.
- **Worked four-job illustrative example**: `example4JobInst`, `example4JobFlowFun`,
  `example4JobFlow`, `example4JobFlow_val`, `example4JobFlow_isMaximum`,
  `example4Job_not_rappFeasible`, `example4Job_cutJobs_zero`, `example4Job_cutJobs_two`,
  `example4Job_cutJobs_three`, `example4Job_minCutCuts`, `example4Job_removeRedundantCuts`.

## Source correspondence

Corresponds to Section 5.3.4 (`sec:CMSLCPmodel_mincut`, `05_MSLCP.tex`, lines 205–284) of
`arXiv:2103.00454v1`:

- `05_MSLCP.tex`, lines 222–241 (`\paragraph{Step 2: determine the residual graph}`,
  `fig:intelligentcutgen_residualgraph`): `rappResidualCap`.
- `05_MSLCP.tex`, lines 243–257 (`\paragraph{Step 3: define the Reachable Components graph}`,
  `fig:intelligentcutgen_reachablecomponents`): `ComponentHom`, `HReachable`, `cutJobs`,
  `minCutCuts`, `cutJobs_card_biUnion_lt_sum_dur`, `cutJobs_infeasible`,
  `exists_cutJobs_of_not_rappFeasible`, `cutJobs_not_appFeasible_one`,
  `minCutCuts_not_appFeasible_one`, `minCutCuts_appMinTeams_one_eq_top`.
- `05_MSLCP.tex`, lines 258–283 (`\paragraph{Step 4: cut set post-processing}`,
  Algorithm `alg:intcuts_removeredundant`): `insertIrredundantCut`, `removeRedundantCuts`,
  `mem_removeRedundantCuts_mem`, `forall_mem_exists_subset_removeRedundantCuts`,
  `removeRedundantCuts_nodup`, `removeRedundantCuts_antichain`.
- `05_MSLCP.tex`, lines 205–211, 219, 235–241, 248–257 (four-job illustrative example):
  `example4JobInst`, `example4JobFlow`, `example4JobFlow_val`, `example4JobFlow_isMaximum`,
  `example4Job_not_rappFeasible`, `example4Job_cutJobs_zero`, `example4Job_cutJobs_two`,
  `example4Job_cutJobs_three`, `example4Job_minCutCuts`, `example4Job_removeRedundantCuts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_00454

open Finset

/-! ### 1. Residual graph, Reachable Components graph $H$, and min-cut conflict sets -/

/-- Predicate identifying non-terminal (job or instant) vertices $u \notin \{s, t\}$ of $G$. -/
def RAPPVertex.IsNonTerminal {Q P : Type*} : RAPPVertex Q P → Prop
  | .source | .sink => False
  | .job _ | .instant _ => True

@[simp, grind =]
theorem RAPPVertex.isNonTerminal_iff {Q P : Type*} {v : RAPPVertex Q P} :
    v.IsNonTerminal ↔ v ≠ .source ∧ v ≠ .sink := by
  cases v <;> simp [RAPPVertex.IsNonTerminal]

/-- Decidability of `RAPPVertex.IsNonTerminal`. -/
instance RAPPVertex.instDecidableIsNonTerminal {Q P : Type*} (v : RAPPVertex Q P) :
    Decidable v.IsNonTerminal := by
  cases v with
  | source | sink => exact isFalse (by simp)
  | job _ | instant _ => exact isTrue (by simp)

section MinCutGeneration

variable {Q : Type*} [Fintype Q]

/-- Residual capacities $c_R$ on `TauCeti.ResidualHom (RAPPHom inst)` associated with a RAPP
$s$–$t$ flow `f`: `rappCap inst e - f.toFun e` on forward copies `Sum.inl e` and `f.toFun e` on
reverse copies `Sum.inr e`. -/
def rappResidualCap (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    TauCeti.Assignment (TauCeti.ResidualHom (RAPPHom inst)) ℝ :=
  TauCeti.residualCapacity 0 (rappCap inst) f.toFun

theorem rappResidualCap_def (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    rappResidualCap inst f = TauCeti.residualCapacity 0 (rappCap inst) f.toFun := by rfl

@[simp, grind =]
theorem rappResidualCap_inl (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    {u v : RAPPVertex Q inst.allInstants} (e : RAPPHom inst u v) :
    rappResidualCap inst f (Sum.inl e) = rappCap inst e - f.toFun e := by
  rw [rappResidualCap_def, TauCeti.residualCapacity_inl]

@[simp, grind =]
theorem rappResidualCap_inr (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    {u v : RAPPVertex Q inst.allInstants} (e : RAPPHom inst v u) :
    rappResidualCap inst f (Sum.inr e) = f.toFun e :=
  (TauCeti.residualCapacity_inr 0 (rappCap inst) f.toFun e).trans (sub_zero _)

/-- Arrow family of the Reachable Components graph $H = (N_G, E_H)$: residual arrows whose
endpoints are both non-terminal ($u, v \notin \{s, t\}$). -/
abbrev ComponentHom (inst : RAPPInstance Q)
    (u v : RAPPVertex Q inst.allInstants) : Type _ :=
  { _e : TauCeti.ResidualHom (RAPPHom inst) u v // u.IsNonTerminal ∧ v.IsNonTerminal }

/-- Residual capacity assignment restricted to the non-terminal arrow family `ComponentHom inst`. -/
def componentResidualCap (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    TauCeti.Assignment (ComponentHom inst) ℝ :=
  fun _ _ e ↦ rappResidualCap inst f e.1

@[simp, grind =]
theorem componentResidualCap_apply (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    {u v : RAPPVertex Q inst.allInstants} (e : ComponentHom inst u v) :
    componentResidualCap inst f e = rappResidualCap inst f e.1 := by rfl

/-- Directed positive-capacity reachability $v \in D(H, u)$ in the Reachable Components graph
$H = (N_G, E_H)$, defined via `TauCeti.PositiveReachable` on `ComponentHom inst`. -/
def HReachable (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    (u v : RAPPVertex Q inst.allInstants) : Prop :=
  TauCeti.PositiveReachable (componentResidualCap inst f) u v

theorem hReachable_def (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    (u v : RAPPVertex Q inst.allInstants) :
    HReachable inst f u v ↔
      TauCeti.PositiveReachable (componentResidualCap inst f) u v := by rfl

/-- Reflexivity of reachability in $H$. -/
@[refl, simp]
theorem HReachable.refl (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink)
    (u : RAPPVertex Q inst.allInstants) : HReachable inst f u u :=
  TauCeti.PositiveReachable.refl _ u

/-- Transitivity of reachability in $H$. -/
theorem HReachable.trans {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink}
    {u v w : RAPPVertex Q inst.allInstants}
    (h1 : HReachable inst f u v) (h2 : HReachable inst f v w) :
    HReachable inst f u w :=
  TauCeti.PositiveReachable.trans h1 h2

/-- Extending `HReachable` by one residual arrow between non-terminal vertices of positive
residual capacity. -/
theorem HReachable.tail {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink}
    {u v w : RAPPVertex Q inst.allInstants}
    (h : HReachable inst f u v) (e : TauCeti.ResidualHom (RAPPHom inst) v w)
    (hv : v.IsNonTerminal) (hw : w.IsNonTerminal) (he : 0 < rappResidualCap inst f e) :
    HReachable inst f u w :=
  TauCeti.PositiveReachable.tail h ⟨e, hv, hw⟩ he

/-- Every positive-capacity walk in $H$ embeds as a positive-capacity walk in the full residual
network $R$. -/
theorem HReachable.toPositiveReachable {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink}
    {u v : RAPPVertex Q inst.allInstants} (h : HReachable inst f u v) :
    TauCeti.PositiveReachable (rappResidualCap inst f) u v := by
  rw [hReachable_def, TauCeti.positiveReachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _ u
  | tail _ he ih => exact ih.tail he.choose.1 he.choose_spec

/-- Conflict job set $C_{q_0} = \{q_0\} \cup (D(H, q_0) \cap Q)$ extracted from the Reachable
Components graph $H$ starting at job $q_0$. -/
noncomputable def cutJobs (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) (q₀ : Q) : Finset Q := by
  classical
  exact insert q₀ (Finset.univ.filter fun q ↦ HReachable inst f (.job q₀) (.job q))

/-- Membership in `cutJobs inst f q₀` holds precisely for jobs reachable from `.job q₀` in $H$
(since `HReachable` is reflexive, `q₀` itself is automatically reachable). -/
@[simp, grind =]
theorem mem_cutJobs_iff {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink} {q₀ q : Q} :
    q ∈ cutJobs inst f q₀ ↔ HReachable inst f (.job q₀) (.job q) := by
  classical
  simp only [cutJobs, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun hq ↦ hq ▸ .refl inst f _) id, Or.inr⟩

/-- Every conflict set `cutJobs inst f q₀` contains its seed job `q₀`. -/
theorem self_mem_cutJobs (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) (q₀ : Q) :
    q₀ ∈ cutJobs inst f q₀ :=
  mem_cutJobs_iff.2 (.refl inst f _)

/-- Every extracted conflict set `cutJobs inst f q₀` is nonempty. -/
theorem cutJobs_nonempty (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) (q₀ : Q) :
    (cutJobs inst f q₀).Nonempty :=
  ⟨q₀, self_mem_cutJobs inst f q₀⟩

/-- Finite set of all conflict cuts $\{C_{q_0} : q_0 \in Q,\; c_R(s, q_0) > 0\}$ generated from
unsaturated source-to-job arcs in Step 3. -/
noncomputable def minCutCuts (inst : RAPPInstance Q)
    (f : TauCeti.Flow (rappCap inst) .source .sink) : Finset (Finset Q) := by
  classical
  exact (Finset.univ.filter fun q₀ : Q ↦
    0 < rappResidualCap inst f (Sum.inl (.sourceToJob q₀))).image (cutJobs inst f)

@[simp, grind =]
theorem mem_minCutCuts_iff {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink} {C : Finset Q} :
    C ∈ minCutCuts inst f ↔
      ∃ q₀ : Q, 0 < rappResidualCap inst f (Sum.inl (.sourceToJob q₀)) ∧
        cutJobs inst f q₀ = C := by
  classical
  simp [minCutCuts]

/-- Every conflict cut in `minCutCuts inst f` is nonempty. -/
theorem nonempty_of_mem_minCutCuts {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink} {C : Finset Q}
    (hC : C ∈ minCutCuts inst f) : C.Nonempty := by
  obtain ⟨q₀, -, rfl⟩ := mem_minCutCuts_iff.1 hC
  exact cutJobs_nonempty inst f q₀

/-- **Soundness of min-cut conflict job extraction.** If `f` is a maximum $s$–$t$ flow in the RAPP
network and `q₀` has positive residual capacity from `.source` to `.job q₀`
(`f.toFun (.sourceToJob q₀) < inst.intDur q₀`), then the conflict set `C := cutJobs inst f q₀`
satisfies $|P(C)| < \sum_{q \in C} v_q$. -/
theorem cutJobs_card_biUnion_lt_sum_dur {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink} (hf : f.IsMaximum) {q₀ : Q}
    (hq₀ : f.toFun (.sourceToJob q₀) < (inst.intDur q₀ : ℝ)) :
    ((cutJobs inst f q₀).biUnion inst.jobInstants).card <
      ∑ q ∈ cutJobs inst f q₀, inst.intDur q := by
  classical
  set C := cutJobs inst f q₀
  have hst : (RAPPVertex.source : RAPPVertex Q inst.allInstants) ≠ .sink := by rintro ⟨⟩
  have hnotReach : ¬ TauCeti.PositiveReachable (rappResidualCap inst f) .source .sink :=
    (TauCeti.Flow.isMaximum_iff_not_positiveReachable hst f).1 hf
  have hsrc_q₀ : TauCeti.PositiveReachable (rappResidualCap inst f) .source (.job q₀) :=
    .single (Sum.inl (.sourceToJob q₀)) (by simpa [rappResidualCap_inl] using sub_pos.mpr hq₀)
  have hinstant_sat : ∀ (p : inst.allInstants),
      p.1 ∈ C.biUnion inst.jobInstants →
      (∑ q ∈ C,
        if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0) = 1 := by
    intro p hpC
    obtain ⟨q₁, hq₁C, hpq₁⟩ := Finset.mem_biUnion.1 hpC
    have hreach_q₁ : HReachable inst f (.job q₀) (.job q₁) := mem_cutJobs_iff.1 hq₁C
    rcases lt_or_eq_of_le
        ((f.le_upper (.jobToInstant q₁ p hpq₁)).trans_eq (rappCap_jobToInstant inst q₁ p hpq₁))
        with hlt | heq1
    · have hreach_p : HReachable inst f (.job q₀) (.instant p) :=
        hreach_q₁.tail (Sum.inl (.jobToInstant q₁ p hpq₁)) (by simp) (by simp)
          (by simpa [rappResidualCap_inl] using sub_pos.mpr hlt)
      have hp_sink : f.toFun (.instantToSink p) = 1 :=
        le_antisymm ((f.le_upper (.instantToSink p)).trans_eq (rappCap_instantToSink inst p))
          (not_lt.1 fun hlt_sink ↦ hnotReach
            ((hsrc_q₀.trans hreach_p.toPositiveReachable).tail (Sum.inl (.instantToSink p))
              (by simpa [rappResidualCap_inl] using sub_pos.mpr hlt_sink)))
      have hout_zero : (∑ q ∈ Cᶜ,
          if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0) = 0 :=
        Finset.sum_eq_zero fun q hqC ↦ by
          rw [Finset.mem_compl] at hqC
          split_ifs with hp
          · exact le_antisymm (not_lt.1 fun hpos ↦ hqC (mem_cutJobs_iff.2
              (hreach_p.tail (Sum.inr (.jobToInstant q p hp)) (by simp) (by simp)
                (by simpa [rappResidualCap_inr] using hpos))))
              (f.nonneg (.jobToInstant q p hp))
          · rfl
      have hcons_p := rappFlow_instant_conservation inst f p
      rwa [← Finset.sum_add_sum_compl C, hout_zero, add_zero, hp_sink] at hcons_p
    · have hcons_p := rappFlow_instant_conservation inst f p
      have hle_sink : f.toFun (.instantToSink p) ≤ 1 :=
        (f.le_upper (.instantToSink p)).trans_eq (rappCap_instantToSink inst p)
      have hnn : ∀ q : Q,
          0 ≤ (if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0) :=
        fun q ↦ by split_ifs with hp <;> first | exact f.nonneg _ | exact le_rfl
      have hle_sumC : (1 : ℝ) ≤ ∑ q ∈ C,
          if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0 := by
        simpa [hpq₁, heq1] using Finset.single_le_sum (fun q _ ↦ hnn q) hq₁C
      have hsumC_le_all := Finset.sum_le_univ_sum_of_nonneg hnn (s := C)
      linarith
  have hsum_flow_eq_card :
      (∑ q ∈ C, f.toFun (.sourceToJob q)) = ((C.biUnion inst.jobInstants).card : ℝ) := by
    rw [Finset.sum_congr rfl fun q _ ↦ rappFlow_job_conservation inst f q, Finset.sum_comm]
    have hp_val : ∀ p : inst.allInstants,
        (∑ q ∈ C,
          if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0) =
        if p.1 ∈ C.biUnion inst.jobInstants then (1 : ℝ) else 0 := fun p ↦ by
      split_ifs with hpC
      · exact hinstant_sat p hpC
      · exact Finset.sum_eq_zero fun q hqC ↦ by
          split_ifs with hp
          · exact absurd (Finset.mem_biUnion.2 ⟨q, hqC, hp⟩) hpC
          · rfl
    simp_rw [hp_val]
    exact inst.sum_ite_biUnion_eq_card C
  have hstrict : (∑ q ∈ C, f.toFun (.sourceToJob q)) < ∑ q ∈ C, (inst.intDur q : ℝ) :=
    Finset.sum_lt_sum
      (fun q _ ↦ (f.le_upper (.sourceToJob q)).trans_eq (rappCap_sourceToJob inst q))
      ⟨q₀, self_mem_cutJobs inst f q₀, hq₀⟩
  rw [hsum_flow_eq_card] at hstrict
  exact_mod_cast hstrict

/-- **Infeasibility of extracted min-cut conflict sets.** Under a maximum RAPP flow `f`, every job
`q₀` with unsaturated source arc `(s, q₀)` yields a conflict subset `cutJobs inst f q₀` whose
restricted `RAPPInstance` is infeasible. -/
theorem cutJobs_infeasible {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink} (hf : f.IsMaximum) {q₀ : Q}
    (hq₀ : f.toFun (.sourceToJob q₀) < (inst.intDur q₀ : ℝ)) :
    ¬ RAPPFeasible (inst.restrict (cutJobs inst f q₀)) :=
  (not_rappFeasible_of_card_biUnion_lt (cutJobs_card_biUnion_lt_sum_dur hf hq₀)).1

/-- **Completeness of min-cut conflict generation.** Whenever `inst` is RAPP-infeasible and `f` is
any maximum $s$–$t$ flow, at least one job `q₀` has positive residual capacity from `.source`, so
`minCutCuts inst f` is nonempty and every conflict set `C ∈ minCutCuts inst f` is RAPP-infeasible.
-/
theorem exists_cutJobs_of_not_rappFeasible {inst : RAPPInstance Q}
    (hInfeas : ¬ RAPPFeasible inst)
    {f : TauCeti.Flow (rappCap inst) .source .sink} (hf : f.IsMaximum) :
    (∃ q₀ : Q, f.toFun (.sourceToJob q₀) < (inst.intDur q₀ : ℝ)) ∧
      (minCutCuts inst f).Nonempty ∧
      ∀ C ∈ minCutCuts inst f, ¬ RAPPFeasible (inst.restrict C) := by
  have hex : ∃ q₀ : Q, f.toFun (.sourceToJob q₀) < (inst.intDur q₀ : ℝ) := by
    by_contra! hall
    exact hInfeas ((rappFeasible_def inst).2 ⟨f, (rappFlow_val_eq_sum_sourceToJob inst f).trans
      (Finset.sum_congr rfl fun q _ ↦ le_antisymm
        ((f.le_upper (.sourceToJob q)).trans_eq (rappCap_sourceToJob inst q)) (hall q))⟩)
  obtain ⟨q₀, hq₀⟩ := hex
  have hpos₀ : 0 < rappResidualCap inst f (Sum.inl (.sourceToJob q₀)) := by
    simpa [rappResidualCap_inl] using sub_pos.mpr hq₀
  refine ⟨⟨q₀, hq₀⟩, ⟨cutJobs inst f q₀, mem_minCutCuts_iff.2 ⟨q₀, hpos₀, rfl⟩⟩, fun C hC ↦ ?_⟩
  obtain ⟨q₁, hq₁, rfl⟩ := mem_minCutCuts_iff.1 hC
  rw [rappResidualCap_inl, rappCap_sourceToJob] at hq₁
  exact cutJobs_infeasible hf (sub_pos.1 hq₁)

/-! ### 2. Single-team APP infeasibility corollaries for min-cut conflict sets -/

/-- Under a maximum $s$–$t$ flow `f` on `appInst.toRAPPInstance intDur hRel hDurEq`, any job `q₀`
with unsaturated source arc `(s, q₀)` yields a conflict set `cutJobs ... q₀` that is infeasible
for the continuous 1-team APP (`¬ APPFeasible (appInst.restrict _) 1`). -/
theorem cutJobs_not_appFeasible_one {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    {f : TauCeti.Flow (rappCap (appInst.toRAPPInstance intDur hRel hDurEq)) .source .sink}
    (hf : f.IsMaximum) {q₀ : Q}
    (hq₀ : f.toFun (.sourceToJob q₀) <
      ((appInst.toRAPPInstance intDur hRel hDurEq).intDur q₀ : ℝ)) :
    ¬ APPFeasible
      (appInst.restrict (cutJobs (appInst.toRAPPInstance intDur hRel hDurEq) f q₀)) 1 := by
  have hRappInfeas := cutJobs_infeasible hf hq₀
  rw [APPInstance.toRAPPInstance_restrict] at hRappInfeas
  exact not_appFeasible_one_of_not_rappFeasible hRappInfeas

/-- Under a maximum $s$–$t$ flow `f` on `appInst.toRAPPInstance intDur hRel hDurEq`, any job `q₀`
with unsaturated source arc `(s, q₀)` yields a conflict set whose single-team APP objective equals
`⊤`. -/
theorem cutJobs_appMinTeams_one_eq_top {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    {f : TauCeti.Flow (rappCap (appInst.toRAPPInstance intDur hRel hDurEq)) .source .sink}
    (hf : f.IsMaximum) {q₀ : Q}
    (hq₀ : f.toFun (.sourceToJob q₀) <
      ((appInst.toRAPPInstance intDur hRel hDurEq).intDur q₀ : ℝ)) :
    appMinTeams
      (appInst.restrict (cutJobs (appInst.toRAPPInstance intDur hRel hDurEq) f q₀)) 1 = ⊤ :=
  (appMinTeams_eq_top_iff _ 1).2 (cutJobs_not_appFeasible_one hf hq₀)

/-- Every conflict cut `C ∈ minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f` extracted
from a maximum flow `f` is infeasible for the continuous single-team APP. -/
theorem minCutCuts_not_appFeasible_one {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    {f : TauCeti.Flow (rappCap (appInst.toRAPPInstance intDur hRel hDurEq)) .source .sink}
    (hf : f.IsMaximum) {C : Finset Q}
    (hC : C ∈ minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f) :
    ¬ APPFeasible (appInst.restrict C) 1 := by
  obtain ⟨q₀, hpos, rfl⟩ := mem_minCutCuts_iff.1 hC
  rw [rappResidualCap_inl, rappCap_sourceToJob] at hpos
  exact cutJobs_not_appFeasible_one hf (sub_pos.1 hpos)

/-- Every conflict cut `C ∈ minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f` extracted
from a maximum flow `f` satisfies `appMinTeams (appInst.restrict C) 1 = ⊤`, certifying validity as
a single-team combinatorial Benders cut for the MLCP. -/
theorem minCutCuts_appMinTeams_one_eq_top {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    {f : TauCeti.Flow (rappCap (appInst.toRAPPInstance intDur hRel hDurEq)) .source .sink}
    (hf : f.IsMaximum) {C : Finset Q}
    (hC : C ∈ minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f) :
    appMinTeams (appInst.restrict C) 1 = ⊤ :=
  (appMinTeams_eq_top_iff _ 1).2 (minCutCuts_not_appFeasible_one hf hC)

/-- Whenever `appInst.toRAPPInstance intDur hRel hDurEq` is RAPP-infeasible and `f` is a maximum
flow, `minCutCuts` is nonempty and every generated conflict cut `C` is nonempty and satisfies
`appMinTeams (appInst.restrict C) 1 = ⊤`. -/
theorem exists_minCutCuts_appMinTeams_one_eq_top {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    (hInfeas : ¬ RAPPFeasible (appInst.toRAPPInstance intDur hRel hDurEq))
    {f : TauCeti.Flow (rappCap (appInst.toRAPPInstance intDur hRel hDurEq)) .source .sink}
    (hf : f.IsMaximum) :
    (minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f).Nonempty ∧
      ∀ C ∈ minCutCuts (appInst.toRAPPInstance intDur hRel hDurEq) f,
        C.Nonempty ∧ appMinTeams (appInst.restrict C) 1 = ⊤ :=
  ⟨(exists_cutJobs_of_not_rappFeasible hInfeas hf).2.1,
   fun _ hC ↦ ⟨nonempty_of_mem_minCutCuts hC, minCutCuts_appMinTeams_one_eq_top hf hC⟩⟩

end MinCutGeneration

/-! ### 3. Step 4: Redundant-cut post-processing (`alg:intcuts_removeredundant`) -/

section RemoveRedundant

/-- Step of Algorithm `alg:intcuts_removeredundant`: appends `c` to the accumulator `acc` if and
only if no already retained cut `c' ∈ acc` is a subset of `c`. -/
def insertIrredundantCut {α : Type*} [DecidableEq α]
    (acc : List (Finset α)) (c : Finset α) : List (Finset α) :=
  if acc.any (fun c' ↦ decide (c' ⊆ c)) then acc else acc ++ [c]

theorem insertIrredundantCut_def {α : Type*} [DecidableEq α]
    (acc : List (Finset α)) (c : Finset α) :
    insertIrredundantCut acc c =
      if acc.any (fun c' ↦ decide (c' ⊆ c)) then acc else acc ++ [c] := by rfl

private lemma mem_insertIrredundantCut_sub {α : Type*} [DecidableEq α]
    {acc : List (Finset α)} {c x : Finset α}
    (hx : x ∈ insertIrredundantCut acc c) : x ∈ acc ∨ x = c := by
  unfold insertIrredundantCut at hx
  split_ifs at hx with h
  · exact Or.inl hx
  · rwa [List.mem_append, List.mem_singleton] at hx

private lemma subset_insertIrredundantCut {α : Type*} [DecidableEq α]
    (acc : List (Finset α)) (c : Finset α) :
    ∀ x ∈ acc, x ∈ insertIrredundantCut acc c := fun _ hx ↦ by
  unfold insertIrredundantCut; split_ifs <;> first | exact hx | exact List.mem_append_left _ hx

private lemma exists_subset_insertIrredundantCut {α : Type*} [DecidableEq α]
    (acc : List (Finset α)) (c : Finset α) :
    ∃ c' ∈ insertIrredundantCut acc c, c' ⊆ c := by
  unfold insertIrredundantCut; split_ifs with h
  · obtain ⟨c', hc'acc, hc'sub⟩ := List.any_eq_true.1 h
    exact ⟨c', hc'acc, of_decide_eq_true hc'sub⟩
  · exact ⟨c, List.mem_append_right _ (List.mem_singleton_self c), Finset.Subset.refl c⟩

private lemma foldl_insertIrredundantCut_sub {α : Type*} [DecidableEq α]
    (L acc : List (Finset α)) :
    ∀ x ∈ L.foldl insertIrredundantCut acc, x ∈ acc ∨ x ∈ L := by
  induction L generalizing acc with
  | nil => exact fun _ hx ↦ Or.inl hx
  | cons c rest ih =>
    intro x hx
    rcases ih (insertIrredundantCut acc c) x hx with hacc | hrest
    · exact (mem_insertIrredundantCut_sub hacc).elim Or.inl
        (fun hxc ↦ Or.inr (hxc ▸ List.mem_cons_self))
    · exact Or.inr (List.mem_cons_of_mem c hrest)

private lemma subset_foldl_insertIrredundantCut {α : Type*} [DecidableEq α]
    (L acc : List (Finset α)) :
    ∀ x ∈ acc, x ∈ L.foldl insertIrredundantCut acc := by
  induction L generalizing acc with
  | nil => exact fun _ hx ↦ hx
  | cons c rest ih =>
    exact fun x hx ↦ ih _ x (subset_insertIrredundantCut acc c x hx)

private lemma exists_subset_foldl_insertIrredundantCut {α : Type*} [DecidableEq α]
    (L acc : List (Finset α)) :
    ∀ c ∈ L, ∃ c' ∈ L.foldl insertIrredundantCut acc, c' ⊆ c := by
  induction L generalizing acc with
  | nil => intro _ hc; cases hc
  | cons d rest ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hrest
    · obtain ⟨c', hc', hsub⟩ := exists_subset_insertIrredundantCut acc c
      exact ⟨c', subset_foldl_insertIrredundantCut rest _ c' hc', hsub⟩
    · exact ih _ c hrest

private lemma insertIrredundantCut_nodup_antichain {α : Type*} [DecidableEq α]
    {acc : List (Finset α)} {c : Finset α} (hnodup : acc.Nodup)
    (hanti : ∀ c₁ ∈ acc, ∀ c₂ ∈ acc, c₁ ⊆ c₂ → c₁ = c₂)
    (hcard : ∀ c' ∈ acc, c'.card ≤ c.card) :
    (insertIrredundantCut acc c).Nodup ∧
      ∀ c₁ ∈ insertIrredundantCut acc c,
        ∀ c₂ ∈ insertIrredundantCut acc c, c₁ ⊆ c₂ → c₁ = c₂ := by
  unfold insertIrredundantCut; split_ifs with h
  · exact ⟨hnodup, hanti⟩
  · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
    have hc_notMem : c ∉ acc := fun hmem ↦ h c hmem (Finset.Subset.refl c)
    refine ⟨List.nodup_append.2 ⟨hnodup, List.nodup_singleton c, fun x hx y hy hxy ↦ ?_⟩,
      fun c₁ hc₁ c₂ hc₂ hsub ↦ ?_⟩
    · rw [List.mem_singleton] at hy; subst hy hxy; exact hc_notMem hx
    · rw [List.mem_append, List.mem_singleton] at hc₁ hc₂
      rcases hc₁ with hc₁ | rfl <;> rcases hc₂ with hc₂ | rfl
      · exact hanti c₁ hc₁ c₂ hc₂ hsub
      · exact absurd hsub (h c₁ hc₁)
      · exact Finset.eq_of_subset_of_card_le hsub (hcard c₂ hc₂)
      · rfl

private lemma foldl_insertIrredundantCut_nodup_antichain {α : Type*} [DecidableEq α]
    (L acc : List (Finset α)) (hsorted : L.Pairwise (fun a b ↦ a.card ≤ b.card))
    (hnodup : acc.Nodup) (hanti : ∀ c₁ ∈ acc, ∀ c₂ ∈ acc, c₁ ⊆ c₂ → c₁ = c₂)
    (hbound : ∀ x ∈ acc, ∀ y ∈ L, x.card ≤ y.card) :
    (L.foldl insertIrredundantCut acc).Nodup ∧
      ∀ c₁ ∈ L.foldl insertIrredundantCut acc,
        ∀ c₂ ∈ L.foldl insertIrredundantCut acc, c₁ ⊆ c₂ → c₁ = c₂ := by
  induction L generalizing acc with
  | nil => exact ⟨hnodup, hanti⟩
  | cons c rest ih =>
    obtain ⟨hcrest, hrest_pw⟩ := List.pairwise_cons.1 hsorted
    obtain ⟨hnodup', hanti'⟩ := insertIrredundantCut_nodup_antichain hnodup hanti
      (fun x hx ↦ hbound x hx c List.mem_cons_self)
    refine ih _ hrest_pw hnodup' hanti' fun x hx y hy ↦ ?_
    exact (mem_insertIrredundantCut_sub hx).elim
      (fun hx_acc ↦ hbound x hx_acc y (List.mem_cons_of_mem c hy))
      (fun hxc ↦ hxc ▸ hcrest y hy)

/-- Redundant-cut removal procedure (`alg:intcuts_removeredundant`): sorts `C` in nondecreasing
order of cardinality via `List.mergeSort` and greedily retains each cut `c` that is not a superset
of any already retained cut. -/
def removeRedundantCuts {α : Type*} [DecidableEq α] (C : List (Finset α)) : List (Finset α) :=
  (C.mergeSort (fun a b ↦ decide (a.card ≤ b.card))).foldl insertIrredundantCut []

theorem removeRedundantCuts_def {α : Type*} [DecidableEq α] (C : List (Finset α)) :
    removeRedundantCuts C =
      (C.mergeSort (fun a b ↦ decide (a.card ≤ b.card))).foldl insertIrredundantCut [] := by rfl

/-- Every cut retained by `removeRedundantCuts C` comes from the original cut list `C`. -/
theorem mem_removeRedundantCuts_mem {α : Type*} [DecidableEq α]
    {C : List (Finset α)} {c : Finset α} (hc : c ∈ removeRedundantCuts C) : c ∈ C := by
  rw [removeRedundantCuts_def] at hc
  exact (foldl_insertIrredundantCut_sub _ [] c hc).elim
    (fun h ↦ False.elim (List.not_mem_nil h)) List.mem_mergeSort.1

/-- Coverage preservation of `removeRedundantCuts`: every cut `c ∈ C` is a superset of at least one
retained cut `c' ∈ removeRedundantCuts C`. -/
theorem forall_mem_exists_subset_removeRedundantCuts {α : Type*} [DecidableEq α]
    (C : List (Finset α)) :
    ∀ c ∈ C, ∃ c' ∈ removeRedundantCuts C, c' ⊆ c := fun c hc ↦ by
  rw [removeRedundantCuts_def]
  exact exists_subset_foldl_insertIrredundantCut _ [] c (List.mem_mergeSort.2 hc)

private lemma sorted_card_mergeSort {α : Type*} (C : List (Finset α)) :
    (C.mergeSort (fun a b ↦ decide (a.card ≤ b.card))).Pairwise
      (fun a b ↦ a.card ≤ b.card) := by
  refine (List.pairwise_mergeSort (le := fun a b : Finset α ↦ decide (a.card ≤ b.card))
    (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b ↦ Bool.or_eq_true_iff.2 <| (Nat.le_total a.card b.card).imp
      decide_eq_true decide_eq_true) C).imp of_decide_eq_true

/-- `removeRedundantCuts C` contains no duplicate cuts. -/
theorem removeRedundantCuts_nodup {α : Type*} [DecidableEq α] (C : List (Finset α)) :
    (removeRedundantCuts C).Nodup := by
  rw [removeRedundantCuts_def]
  exact (foldl_insertIrredundantCut_nodup_antichain _ [] (sorted_card_mergeSort C)
    List.nodup_nil (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ h ↦ False.elim (List.not_mem_nil h))).1

/-- Antichain property of `removeRedundantCuts`: no retained cut is a strict subset of another
retained cut (`c₁ ⊆ c₂ → c₁ = c₂`). -/
theorem removeRedundantCuts_antichain {α : Type*} [DecidableEq α] (C : List (Finset α)) :
    ∀ c₁ ∈ removeRedundantCuts C, ∀ c₂ ∈ removeRedundantCuts C, c₁ ⊆ c₂ → c₁ = c₂ := by
  rw [removeRedundantCuts_def]
  exact (foldl_insertIrredundantCut_nodup_antichain _ [] (sorted_card_mergeSort C)
    List.nodup_nil (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ h ↦ False.elim (List.not_mem_nil h))).2

end RemoveRedundant

/-! ### 4. Worked four-job example (`05_MSLCP.tex`, lines 205–257) -/

section Example4Jobs

/-- Worked four-job `RAPPInstance` on `Fin 4`: jobs `0, 1` are available at instants `{0, 1}`,
jobs `2, 3` are available at instants `{2, 3}`, and every job has duration `2`. -/
def example4JobInst : RAPPInstance (Fin 4) where
  avail | 0 => {0, 1} | 1 => {0, 1} | 2 => {2, 3} | 3 => {2, 3}
  intDur _ := 2
  hDurPos _ := by decide
  hAvailCard q := by fin_cases q <;> decide

@[simp]
private lemma example4JobInst_avail_zero : example4JobInst.avail 0 = {0, 1} := rfl

@[simp]
private lemma example4JobInst_avail_one : example4JobInst.avail 1 = {0, 1} := rfl

@[simp]
private lemma example4JobInst_avail_two : example4JobInst.avail 2 = {2, 3} := rfl

@[simp]
private lemma example4JobInst_avail_three : example4JobInst.avail 3 = {2, 3} := rfl

@[simp]
private lemma example4JobInst_intDur (q : Fin 4) : example4JobInst.intDur q = 2 := rfl

@[simp]
private lemma example4JobInst_jobInstants (q : Fin 4) :
    example4JobInst.jobInstants q = example4JobInst.avail q :=
  RAPPInstance.jobInstants_def example4JobInst q

private lemma example4JobInst_allInstants :
    example4JobInst.allInstants = {0, 1, 2, 3} := by
  ext x
  simp only [RAPPInstance.mem_allInstants_iff, example4JobInst_jobInstants]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · fin_cases q <;> simp at hq ⊢ <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨2, by simp⟩

/-- Underlying edge assignment of the illustrative flow of value `4`
(`fig:intelligentcutgen_flowgraphs`): `0` through job `0`, `2` through job `1` (at instants
`0, 1`), `1` through job `2` (at instant `2`), and `1` through job `3` (at instant `3`). -/
def example4JobFlowFun : TauCeti.Assignment (RAPPHom example4JobInst) ℝ
  | _, _, .sourceToJob 0 => 0 | _, _, .sourceToJob 1 => 2
  | _, _, .sourceToJob 2 => 1 | _, _, .sourceToJob 3 => 1
  | _, _, .jobToInstant 0 _ _ => 0 | _, _, .jobToInstant 1 _ _ => 1
  | _, _, .jobToInstant 2 p _ => if p.1 = 2 then 1 else 0
  | _, _, .jobToInstant 3 p _ => if p.1 = 3 then 1 else 0
  | _, _, .instantToSink _ => 1

/-- Explicit $s$–$t$ flow of value `4` on `example4JobInst` matching
`fig:intelligentcutgen_flowgraphs`. -/
def example4JobFlow : TauCeti.Flow (rappCap example4JobInst) .source .sink where
  toFun := example4JobFlowFun
  mem_Icc := by
    refine ⟨fun _ _ e ↦ ?_, fun _ _ e ↦ ?_⟩
    · cases e with
      | sourceToJob q => fin_cases q <;> norm_num [example4JobFlowFun]
      | jobToInstant q p _ =>
        fin_cases q <;> dsimp [example4JobFlowFun] <;> try norm_num
        all_goals split_ifs <;> norm_num
      | instantToSink _ => norm_num [example4JobFlowFun]
    · cases e with
      | sourceToJob q => fin_cases q <;> norm_num [example4JobFlowFun]
      | jobToInstant q p _ =>
        fin_cases q <;> simp only [rappCap_jobToInstant] <;> dsimp [example4JobFlowFun] <;>
          try norm_num
        all_goals split_ifs <;> norm_num
      | instantToSink _ => norm_num [example4JobFlowFun]
  conserve v hvs hvt := by
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | job q =>
      rw [TauCeti.excessAt_def, rappHom_sum_in_job, rappHom_sum_out_job, sub_eq_zero]
      let g : Fin 4 → ℕ → ℝ := fun q x ↦
        if x ∈ example4JobInst.jobInstants q then
          match q with
          | 0 => 0 | 1 => 1 | 2 => if x = 2 then 1 else 0 | 3 => if x = 3 then 1 else 0
        else 0
      have hterm : ∀ p : example4JobInst.allInstants,
          (if hp : p.1 ∈ example4JobInst.jobInstants q then
            example4JobFlowFun (.jobToInstant q p hp) else 0) = g q p.1 := fun p ↦ by
        fin_cases q <;> dsimp [g, example4JobFlowFun]
      simp_rw [hterm]
      rw [Finset.sum_coe_sort example4JobInst.allInstants (g q)]
      conv_rhs => rw [example4JobInst_allInstants]
      fin_cases q <;> norm_num [g, example4JobFlowFun];
      exact_mod_cast (by decide)
    | instant p =>
      rcases p with ⟨x, hx⟩
      rw [TauCeti.excessAt_def, rappHom_sum_in_instant, rappHom_sum_out_instant,
        sub_eq_zero, Fin.sum_univ_four]
      have hx' : x ∈ ({0, 1, 2, 3} : Finset ℕ) := example4JobInst_allInstants ▸ hx
      fin_cases hx' <;> norm_num [example4JobFlowFun]
  excessAt_sink_nonneg := by
    rw [TauCeti.excessAt_def, rappHom_sum_in_sink, rappHom_sum_out_sink, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by norm_num [example4JobFlowFun]

/-- The flow `example4JobFlow` has value `4`, strictly less than the total job duration `8`. -/
theorem example4JobFlow_val :
    example4JobFlow.val = 4 ∧
      (∑ q : Fin 4, (example4JobInst.intDur q : ℝ)) = 8 :=
  ⟨by rw [rappFlow_val_eq_sum_sourceToJob, Fin.sum_univ_four];
      norm_num [example4JobFlow, example4JobFlowFun],
   by rw [Fin.sum_univ_four]; norm_num⟩

/-- `example4JobFlow` is a maximum $s$–$t$ flow on `example4JobInst`, certified by the sink cut
$S = N_G \setminus \{t\}$ of capacity $|P| = 4$. -/
theorem example4JobFlow_isMaximum : example4JobFlow.IsMaximum := by
  let S : Finset (RAPPVertex (Fin 4) example4JobInst.allInstants) :=
    ({RAPPVertex.sink} : Finset (RAPPVertex (Fin 4) example4JobInst.allInstants))ᶜ
  have hcap : TauCeti.arrowSum (rappCap example4JobInst) S Sᶜ = 4 := by
    have hSc : Sᶜ = {RAPPVertex.sink} := compl_compl _
    rw [hSc, TauCeti.arrowSum_def]
    simp only [Finset.sum_singleton]
    have hzero : (∑ e : RAPPHom example4JobInst .sink .sink, rappCap example4JobInst e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by cases e
    have hcompl := Finset.sum_add_sum_compl S
      (fun v ↦ ∑ e : RAPPHom example4JobInst v .sink, rappCap example4JobInst e)
    rw [hSc, Finset.sum_singleton, hzero, add_zero] at hcompl
    rw [hcompl, rappHom_sum_in_sink]
    simp only [rappCap_instantToSink, Finset.sum_const, Finset.card_univ, nsmul_one]
    rw [Fintype.card_coe, example4JobInst_allInstants]; norm_num
  rw [← TauCeti.Flow.isMaximum_toBoundedFlow]
  refine TauCeti.BoundedFlow.isMaximum_of_val_eq_cutBound _ (S := S) (by simp [S]) (by simp [S]) ?_
  rw [TauCeti.cutBound_zero_left, hcap]
  exact example4JobFlow_val.1

/-- The four-job illustrative instance is RAPP-infeasible. -/
theorem example4Job_not_rappFeasible : ¬ RAPPFeasible example4JobInst := by
  rw [rappFeasible_iff_capacity_eq]
  intro h
  have hv := h example4JobFlow example4JobFlow_isMaximum
  rw [example4JobFlow_val.1, example4JobFlow_val.2] at hv
  norm_num at hv

private def inJobInstantBlock (jobs : Finset (Fin 4)) (insts : Finset ℕ) :
    RAPPVertex (Fin 4) example4JobInst.allInstants → Prop
  | .job q => q ∈ jobs | .instant p => p.1 ∈ insts | _ => False

private lemma example4Job_block_closed (jobs : Finset (Fin 4)) (insts : Finset ℕ)
    (hfwd : ∀ q ∈ jobs, example4JobInst.jobInstants q ⊆ insts)
    (hbwd : ∀ q : Fin 4, ∀ p ∈ insts, p ∈ example4JobInst.jobInstants q → q ∈ jobs)
    {u v : RAPPVertex (Fin 4) example4JobInst.allInstants}
    (hreach : HReachable example4JobInst example4JobFlow u v)
    (hu : inJobInstantBlock jobs insts u) :
    inJobInstantBlock jobs insts v := by
  refine TauCeti.PositiveReachable.mem_of_mem
    (C := Set.ofPred (inJobInstantBlock jobs insts)) hreach hu ?_
  rintro x y ⟨ef | eb, hx_nt, hy_nt⟩ hx _
  · cases ef with
    | sourceToJob _ => exact False.elim hx_nt
    | instantToSink _ => exact False.elim hy_nt
    | jobToInstant q p hp => exact hfwd q hx hp
  · cases eb with
    | sourceToJob _ => exact False.elim hy_nt
    | instantToSink _ => exact False.elim hx_nt
    | jobToInstant q p hp => exact hbwd q p.1 hx hp

/-- Starting at unsaturated job `0` ($q_1$), `cutJobs` extracts the conflict set $\{0, 1\}$. -/
theorem example4Job_cutJobs_zero :
    cutJobs example4JobInst example4JobFlow 0 = {0, 1} := by
  ext q; rw [mem_cutJobs_iff]
  refine ⟨fun h ↦ example4Job_block_closed {0, 1} {0, 1}
    (fun q' hq' ↦ by fin_cases hq' <;> simp)
    (fun q' p hp ↦ by fin_cases q' <;> fin_cases hp <;> simp) h
    (by simp [inJobInstantBlock]), fun hq ↦ ?_⟩
  fin_cases hq
  · exact .refl _ _ _
  · let p0 : example4JobInst.allInstants := ⟨0, by rw [example4JobInst_allInstants]; decide⟩
    exact (HReachable.tail (.refl _ _ _) (Sum.inl (.jobToInstant 0 p0 (by simp [p0])))
      (by simp) (by simp) (by norm_num [example4JobFlow, example4JobFlowFun])).tail
      (Sum.inr (.jobToInstant 1 p0 (by simp [p0]))) (by simp) (by simp)
      (by norm_num [example4JobFlow, example4JobFlowFun])

/-- Starting at unsaturated job `2` ($q_3$), `cutJobs` extracts the conflict set $\{2, 3\}$. -/
theorem example4Job_cutJobs_two :
    cutJobs example4JobInst example4JobFlow 2 = {2, 3} := by
  ext q; rw [mem_cutJobs_iff]
  refine ⟨fun h ↦ example4Job_block_closed {2, 3} {2, 3}
    (fun q' hq' ↦ by fin_cases hq' <;> simp)
    (fun q' p hp ↦ by fin_cases q' <;> fin_cases hp <;> simp) h
    (by simp [inJobInstantBlock]), fun hq ↦ ?_⟩
  fin_cases hq
  · exact .refl _ _ _
  · let p3 : example4JobInst.allInstants := ⟨3, by rw [example4JobInst_allInstants]; decide⟩
    exact (HReachable.tail (.refl _ _ _) (Sum.inl (.jobToInstant 2 p3 (by simp [p3])))
      (by simp) (by simp) (by norm_num [example4JobFlow, example4JobFlowFun, p3])).tail
      (Sum.inr (.jobToInstant 3 p3 (by simp [p3]))) (by simp) (by simp)
      (by norm_num [example4JobFlow, example4JobFlowFun, p3])

/-- Starting at unsaturated job `3` ($q_4$), `cutJobs` also extracts $\{2, 3\}$. -/
theorem example4Job_cutJobs_three :
    cutJobs example4JobInst example4JobFlow 3 = {2, 3} := by
  ext q; rw [mem_cutJobs_iff]
  refine ⟨fun h ↦ example4Job_block_closed {2, 3} {2, 3}
    (fun q' hq' ↦ by fin_cases hq' <;> simp)
    (fun q' p hp ↦ by fin_cases q' <;> fin_cases hp <;> simp) h
    (by simp [inJobInstantBlock]), fun hq ↦ ?_⟩
  fin_cases hq
  · let p2 : example4JobInst.allInstants := ⟨2, by rw [example4JobInst_allInstants]; decide⟩
    exact (HReachable.tail (.refl _ _ _) (Sum.inl (.jobToInstant 3 p2 (by simp [p2])))
      (by simp) (by simp) (by norm_num [example4JobFlow, example4JobFlowFun, p2])).tail
      (Sum.inr (.jobToInstant 2 p2 (by simp [p2]))) (by simp) (by simp)
      (by norm_num [example4JobFlow, example4JobFlowFun, p2])
  · exact .refl _ _ _

/-- `minCutCuts` on the four-job example equals `{{0, 1}, {2, 3}}`. -/
theorem example4Job_minCutCuts :
    minCutCuts example4JobInst example4JobFlow = {{0, 1}, {2, 3}} := by
  ext C; rw [mem_minCutCuts_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨q₀, hpos, hC⟩ ↦ ?_, ?_⟩
  · subst hC; fin_cases q₀
    · exact Or.inl example4Job_cutJobs_zero
    · exfalso
      norm_num [example4JobFlow, example4JobFlowFun] at hpos
    · exact Or.inr example4Job_cutJobs_two
    · exact Or.inr example4Job_cutJobs_three
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num [example4JobFlow, example4JobFlowFun], example4Job_cutJobs_zero⟩
    · exact ⟨2, by norm_num [example4JobFlow, example4JobFlowFun], example4Job_cutJobs_two⟩

/-- Applying `removeRedundantCuts` to the three raw cuts `[{0, 1}, {2, 3}, {2, 3}]` generated from
unsaturated jobs `0`, `2`, and `3` deduplicates them to a duplicate-free list of length `2` whose
cut set is `{{0, 1}, {2, 3}}`. -/
theorem example4Job_removeRedundantCuts :
    let raw : List (Finset (Fin 4)) :=
      [cutJobs example4JobInst example4JobFlow 0,
       cutJobs example4JobInst example4JobFlow 2,
       cutJobs example4JobInst example4JobFlow 3]
    (removeRedundantCuts raw).Nodup ∧
      (removeRedundantCuts raw).toFinset = {{0, 1}, {2, 3}} ∧
      (removeRedundantCuts raw).length = 2 := by
  intro raw
  have hraw : raw = [{0, 1}, {2, 3}, {2, 3}] := by
    simp [raw, example4Job_cutJobs_zero, example4Job_cutJobs_two, example4Job_cutJobs_three]
  have hnodup : (removeRedundantCuts raw).Nodup := removeRedundantCuts_nodup raw
  have hfinset : (removeRedundantCuts raw).toFinset = {{0, 1}, {2, 3}} := by
    ext c; rw [List.mem_toFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, ?_⟩
    · have hmem := mem_removeRedundantCuts_mem hc; rw [hraw] at hmem; simpa using hmem
    · rintro (rfl | rfl)
      · obtain ⟨c', hc'mem, hc'sub⟩ :=
          forall_mem_exists_subset_removeRedundantCuts raw {0, 1} (by simp [hraw])
        have hc'raw := mem_removeRedundantCuts_mem hc'mem
        rw [hraw, List.mem_cons, List.mem_cons, List.mem_singleton] at hc'raw
        rcases hc'raw with rfl | rfl | rfl
        · exact hc'mem
        all_goals
          exact absurd (hc'sub (by decide : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))) (by decide)
      · obtain ⟨c', hc'mem, hc'sub⟩ :=
          forall_mem_exists_subset_removeRedundantCuts raw {2, 3} (by simp [hraw])
        have hc'raw := mem_removeRedundantCuts_mem hc'mem
        rw [hraw, List.mem_cons, List.mem_cons, List.mem_singleton] at hc'raw
        rcases hc'raw with rfl | rfl | rfl
        · exact absurd (hc'sub (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)
        all_goals exact hc'mem
  exact ⟨hnodup, hfinset, by rw [← List.toFinset_card_of_nodup hnodup, hfinset]; decide⟩

end Example4Jobs

end Papers.arxiv_2103_00454
