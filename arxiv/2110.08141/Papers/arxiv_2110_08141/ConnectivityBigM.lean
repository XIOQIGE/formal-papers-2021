module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncheng Li, Trivikram Dokka, Guglielmo
   Lulli, Fabrizio Lacalandra, "Data-driven Heuristics for DC optimal transmission switching
   problem", arXiv:2110.08141, https://arxiv.org/abs/2110.08141. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08141.Model
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Optimal Solutions and Elementary-Path Big-$M$ Bounds

This module formalizes Propositions 1 and 2 of `arXiv:2110.08141`, establishing:

1. **Connectivity of Optimal DC OTS Solutions**
   (`DCOTSNetwork.exists_connected_feasible_of_feasible`, `DCOTSNetwork.exists_connected_optimal`):
   on a connected power network with nonnegative branch capacities, any feasible (respectively,
   optimal) DC OTS solution can be transformed without changing active power injections, branch
   flows, or objective value into a feasible (respectively, optimal) solution whose switched-on
   branches form a connected graph.
2. **Elementary-Path Big-$M$ Validity** (`NetworkPath`, `DCOTSNetwork.angle_diff_le_pathWeight`,
   `DCOTSNetwork.validBigM_of_onService_path`): if an elementary path $P$ between the endpoints of
   branch $e_0$ has all branches switched on, then $B_{e_0} \sum_{e \in P} \bar{f}_e / B_e$ is a
   valid big-$M$ value for branch $e_0$.
3. **Longest-Path Big-$M$ Optimality Preservation** (`DCOTSNetwork.longestPathBigM_valid_connected`,
   `DCOTSNetwork.longestPathBigM_preserves_optimal`, `DCOTSNetwork.longestPathBigM`): choosing
   $M_e$ as $B_e$ times the maximum elementary-path weight between the endpoints of $e$ never cuts
   off connected feasible solutions and therefore preserves at least one global optimal DC OTS
   solution.

## Source correspondence

- `OTS_paper.tex` (`arXiv:2110.08141`, Section 2):
  - Proposition 1 (lines 150--152).
  - Proposition 2 (lines 157--163).
  - Longest-path big-$M$ validity remark (line 166).
-/

namespace Papers.arxiv_2110_08141

open Finset SimpleGraph

public section

section ConnectedOptimal

universe u v

variable {N : Type u} {E : Type v}

/-- Along any walk in `net.baseGraph` from a vertex reachable from `u` in `net.activeGraph st` to
a vertex unreachable from `u` in `net.activeGraph st`, there exists a branch `e₀` whose endpoints
are not mutually reachable in `net.activeGraph st`. -/
private lemma exists_unreachable_edge_of_walk (net : DCOTSNetwork N E) (st : DCOTSState N E)
    {u x y : N} (p : net.baseGraph.Walk x y)
    (hx : (net.activeGraph st).Reachable u x)
    (hy : ¬ (net.activeGraph st).Reachable u y) :
    ∃ e₀ : E, ¬ (net.activeGraph st).Reachable (net.src e₀) (net.dst e₀) := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a c d hadj q ih =>
    by_cases hc : (net.activeGraph st).Reachable u c
    · exact ih hc hy
    · rcases hadj with ⟨_, e₀, hend⟩
      refine ⟨e₀, fun hreach ↦ hc (hx.trans ?_)⟩
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach
      · exact hreach.symm

/-- Shifting all phase angles in the connected component of `net.dst e₀` in `net.activeGraph st` by
`st.angle (net.src e₀) - st.angle (net.dst e₀)` and switching branch `e₀` on (`x_{e₀} = 1`). -/
private noncomputable def shiftAngleAndSwitchOn (net : DCOTSNetwork N E) (st : DCOTSState N E)
    (e₀ : E) : DCOTSState N E :=
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidablePred ((net.activeGraph st).Reachable (net.dst e₀)) := Classical.decPred _
  let δ : ℝ := st.angle (net.src e₀) - st.angle (net.dst e₀)
  { power := st.power
    flow := st.flow
    angle := fun w ↦
      if (net.activeGraph st).Reachable (net.dst e₀) w then st.angle w + δ else st.angle w
    switch := Function.update st.switch e₀ 1 }

/-- When `e₀` connects two distinct components of `net.activeGraph st` in a feasible state `st`,
`shiftAngleAndSwitchOn net st e₀` remains feasible and strictly reduces the number of switched-off
branches. -/
private lemma shiftAngleAndSwitchOn_isFeasible [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    {st : DCOTSState N E} (hfeas : net.IsFeasible st) {e₀ : E}
    (hdisconn : ¬ (net.activeGraph st).Reachable (net.src e₀) (net.dst e₀)) :
    net.IsFeasible (shiftAngleAndSwitchOn net st e₀) ∧
      (univ.filter (fun e : E ↦ (shiftAngleAndSwitchOn net st e₀).switch e = 0)).card <
        (univ.filter (fun e : E ↦ st.switch e = 0)).card := by
  classical
  rcases hfeas with ⟨hbal, hkir, hfl, hgen, hbin⟩
  set a := net.src e₀
  set b := net.dst e₀
  have hab : a ≠ b := fun h ↦ hdisconn (h ▸ Reachable.refl a)
  have hx0 : st.switch e₀ = 0 := by
    rcases hbin e₀ with h0 | h1
    · exact h0
    · exfalso
      apply hdisconn
      exact Adj.reachable ⟨hab, e₀, h1, Or.inl ⟨rfl, rfl⟩⟩
  have hf0 : st.flow e₀ = 0 := by
    obtain ⟨hfl1, hfl2⟩ := hfl e₀
    rw [hx0, mul_zero] at hfl1 hfl2
    linarith
  set st' := shiftAngleAndSwitchOn net st e₀
  have hst'_pow : st'.power = st.power := rfl
  have hst'_flow : st'.flow = st.flow := rfl
  have hst'_sw : st'.switch = Function.update st.switch e₀ 1 := by
    ext e
    dsimp [st', shiftAngleAndSwitchOn]
  have hst'_ang : ∀ w : N, st'.angle w =
      if (net.activeGraph st).Reachable b w then st.angle w + (st.angle a - st.angle b)
      else st.angle w := by
    intro w
    dsimp [st', shiftAngleAndSwitchOn]
  refine ⟨⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun i hi ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · by_cases hi : i ∈ net.generators
    · rw [net.powerBalanceAt_of_mem st' hi, hst'_pow, hst'_flow]
      exact (net.powerBalanceAt_of_mem st hi).mp (hbal i)
    · rw [net.powerBalanceAt_of_notMem st' hi, hst'_flow]
      exact (net.powerBalanceAt_of_notMem st hi).mp (hbal i)
  · by_cases he : e = e₀
    · subst he
      have hnot_ba : ¬ (net.activeGraph st).Reachable b a := fun h ↦ hdisconn h.symm
      have ha' : st'.angle a = st.angle a := by simp [hst'_ang, hnot_ba]
      have hb' : st'.angle b = st.angle a := by simp [hst'_ang]
      have hsw' : st'.switch e = 1 := by simp [hst'_sw]
      rw [DCOTSNetwork.switchingKirchhoffAt_def, hst'_flow, hf0, ha', hb', hsw']
      ring
    · have hsw' : st'.switch e = st.switch e := by simp [hst'_sw, he]
      rcases hbin e with h0 | h1
      · have hfe : st.flow e = 0 := by
          have hk := hkir e
          rw [DCOTSNetwork.switchingKirchhoffAt_def, h0, mul_zero] at hk
          exact hk
        rw [DCOTSNetwork.switchingKirchhoffAt_def, hst'_flow, hfe, hsw', h0, mul_zero]
      · have hreach_ends : (net.activeGraph st).Reachable (net.src e) (net.dst e) := by
          by_cases hsd : net.src e = net.dst e
          · exact hsd ▸ Reachable.refl (net.src e)
          · exact Adj.reachable ⟨hsd, e, h1, Or.inl ⟨rfl, rfl⟩⟩
        have hiff :
            (net.activeGraph st).Reachable b (net.src e) ↔
              (net.activeGraph st).Reachable b (net.dst e) :=
          ⟨fun h ↦ h.trans hreach_ends, fun h ↦ h.trans hreach_ends.symm⟩
        have hang_eq :
            st'.angle (net.src e) - st'.angle (net.dst e) =
              st.angle (net.src e) - st.angle (net.dst e) := by
          rw [hst'_ang (net.src e), hst'_ang (net.dst e)]
          by_cases hb_src : (net.activeGraph st).Reachable b (net.src e)
          · have hb_dst : (net.activeGraph st).Reachable b (net.dst e) := hiff.mp hb_src
            simp [hb_src, hb_dst]
          · have hb_dst : ¬ (net.activeGraph st).Reachable b (net.dst e) :=
              fun h ↦ hb_src (hiff.mpr h)
            simp [hb_src, hb_dst]
        rw [DCOTSNetwork.switchingKirchhoffAt_def, hst'_flow, hang_eq, hsw']
        exact hkir e
  · by_cases he : e = e₀
    · subst he
      have hsw' : st'.switch e = 1 := by simp [hst'_sw]
      rw [DCOTSNetwork.flowLimitAt_def, hst'_flow, hf0, hsw']
      have hc := hcap e
      exact ⟨by linarith, by linarith⟩
    · have hsw' : st'.switch e = st.switch e := by simp [hst'_sw, he]
      rw [DCOTSNetwork.flowLimitAt_def, hst'_flow, hsw']
      exact hfl e
  · rw [DCOTSNetwork.genLimitAt_def, hst'_pow]
    exact hgen i hi
  · by_cases he : e = e₀
    · exact Or.inr (by simp [hst'_sw, he])
    · have hsw' : st'.switch e = st.switch e := by simp [hst'_sw, he]
      rw [hsw']
      exact hbin e
  · refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      by_cases he0 : e = e₀
      · subst he0
        simp [hst'_sw] at he
      · simpa [hst'_sw, he0] using he
    · have he₀_mem : e₀ ∈ univ.filter (fun e : E ↦ st.switch e = 0) := by
        simp [hx0]
      have he₀_mem' := hsub he₀_mem
      simp [hst'_sw] at he₀_mem'

/-- Auxiliary strong induction on the number of switched-off branches establishing that every
feasible DC OTS solution admits a connected feasible counterpart with identical power dispatch
and branch flows. -/
private lemma exists_connected_feasible_aux [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (hconn : net.baseGraph.Connected) [Nonempty N]
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e) :
    ∀ (k : ℕ) (st : DCOTSState N E),
      (univ.filter (fun e : E ↦ st.switch e = 0)).card = k →
      net.IsFeasible st →
      ∃ st' : DCOTSState N E,
        net.IsFeasible st' ∧ st'.power = st.power ∧ st'.flow = st.flow ∧
          net.IsConnectedSolution st' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro st hk hfeas
    by_cases hact : net.IsConnectedSolution st
    · exact ⟨st, hfeas, rfl, rfl, hact⟩
    · have hnot_pre : ¬ (net.activeGraph st).Preconnected :=
        fun hpre ↦ hact ⟨hpre⟩
      unfold SimpleGraph.Preconnected at hnot_pre
      push Not at hnot_pre
      obtain ⟨u, v, huv⟩ := hnot_pre
      obtain ⟨p⟩ := hconn.preconnected u v
      obtain ⟨e₀, hdisconn⟩ :=
        exists_unreachable_edge_of_walk net st p (Reachable.refl u) huv
      obtain ⟨hfeas1, hlt⟩ := shiftAngleAndSwitchOn_isFeasible net hcap hfeas hdisconn
      rw [hk] at hlt
      obtain ⟨st'', hfeas'', hpow'', hflow'', hconn''⟩ :=
        ih _ hlt (shiftAngleAndSwitchOn net st e₀) rfl hfeas1
      exact ⟨st'', hfeas'', hpow'', hflow'', hconn''⟩

/-- **Proposition 1 (feasibility form)**: on a connected power network with nonnegative thermal
flow limits, any feasible DC OTS state can be modified (by switching on inter-component branches
and shifting phase angles on disconnected components) into a feasible state with the exact same
generation dispatch and branch flows whose switched-on branches form a connected graph. -/
theorem DCOTSNetwork.exists_connected_feasible_of_feasible [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (hconn : net.baseGraph.Connected) [Nonempty N]
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    {st : DCOTSState N E} (hfeas : net.IsFeasible st) :
    ∃ st' : DCOTSState N E,
      net.IsFeasible st' ∧ st'.power = st.power ∧ st'.flow = st.flow ∧
        net.IsConnectedSolution st' :=
  exists_connected_feasible_aux net hconn hcap _ st rfl hfeas

/-- **Proposition 1**: in the DC OTS problem on a connected
network with nonnegative thermal capacities, there exists an optimal solution in which the lines
switched on form a connected network. -/
theorem DCOTSNetwork.exists_connected_optimal [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (hconn : net.baseGraph.Connected) [Nonempty N]
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    {st : DCOTSState N E} (hopt : net.IsOptimal st) :
    ∃ st' : DCOTSState N E, net.IsOptimal st' ∧ net.IsConnectedSolution st' := by
  obtain ⟨st', hfeas', hpow', _, hconn'⟩ :=
    net.exists_connected_feasible_of_feasible hconn hcap hopt.1
  refine ⟨st', ⟨hfeas', fun st'' hfeas'' ↦ ?_⟩, hconn'⟩
  rw [hpow']
  exact hopt.2 st'' hfeas''

end ConnectedOptimal

section ElementaryPathBigM

universe u v

variable {N : Type u} {E : Type v}

/-- Starting bus of an oriented branch step `(e, dir)`: `net.src e` when `dir = true` and
`net.dst e` when `dir = false`. -/
@[expose] def DCOTSNetwork.stepSrc (net : DCOTSNetwork N E) (s : E × Bool) : N :=
  if s.2 then net.src s.1 else net.dst s.1

/-- Ending bus of an oriented branch step `(e, dir)`: `net.dst e` when `dir = true` and
`net.src e` when `dir = false`. -/
@[expose] def DCOTSNetwork.stepDst (net : DCOTSNetwork N E) (s : E × Bool) : N :=
  if s.2 then net.dst s.1 else net.src s.1

lemma DCOTSNetwork.stepSrc_true (net : DCOTSNetwork N E) (e : E) :
    net.stepSrc (e, true) = net.src e :=
  rfl

lemma DCOTSNetwork.stepSrc_false (net : DCOTSNetwork N E) (e : E) :
    net.stepSrc (e, false) = net.dst e :=
  rfl

lemma DCOTSNetwork.stepDst_true (net : DCOTSNetwork N E) (e : E) :
    net.stepDst (e, true) = net.dst e :=
  rfl

lemma DCOTSNetwork.stepDst_false (net : DCOTSNetwork N E) (e : E) :
    net.stepDst (e, false) = net.src e :=
  rfl

/-- Inductive consistency condition that a list of oriented branch traversals connects bus `i` to
bus `j`. -/
@[expose] def DCOTSNetwork.IsWalkSteps (net : DCOTSNetwork N E) : N → N → List (E × Bool) → Prop
  | i, j, [] => i = j
  | i, j, s :: ss => net.stepSrc s = i ∧ net.IsWalkSteps (net.stepDst s) j ss

lemma DCOTSNetwork.isWalkSteps_nil (net : DCOTSNetwork N E) (i j : N) :
    net.IsWalkSteps i j [] ↔ i = j := by rfl

lemma DCOTSNetwork.isWalkSteps_cons (net : DCOTSNetwork N E) (i j : N)
    (s : E × Bool) (ss : List (E × Bool)) :
    net.IsWalkSteps i j (s :: ss) ↔
      net.stepSrc s = i ∧ net.IsWalkSteps (net.stepDst s) j ss := by rfl

/-- Sequence of buses visited along a list of oriented steps starting from bus `i`. -/
@[expose] def DCOTSNetwork.walkVertices (net : DCOTSNetwork N E) (i : N) : List (E × Bool) → List N
  | [] => [i]
  | s :: ss => i :: net.walkVertices (net.stepDst s) ss

lemma DCOTSNetwork.walkVertices_nil (net : DCOTSNetwork N E) (i : N) :
    net.walkVertices i [] = [i] :=
  rfl

lemma DCOTSNetwork.walkVertices_cons (net : DCOTSNetwork N E) (i : N)
    (s : E × Bool) (ss : List (E × Bool)) :
    net.walkVertices i (s :: ss) = i :: net.walkVertices (net.stepDst s) ss :=
  rfl

lemma DCOTSNetwork.walkVertices_length (net : DCOTSNetwork N E) (i : N) (steps : List (E × Bool)) :
    (net.walkVertices i steps).length = steps.length + 1 := by
  induction steps generalizing i with
  | nil => rw [net.walkVertices_nil]; rfl
  | cons s ss ih =>
    rw [net.walkVertices_cons, List.length_cons, ih (net.stepDst s), List.length_cons]

/-- An oriented path from bus `i` to bus `j` in a directed power network `net`. -/
structure NetworkPath (net : DCOTSNetwork N E) (i j : N) where
  /-- Sequence of oriented branch traversals `(e, dir)`. -/
  steps : List (E × Bool)
  /-- Endpoint consistency of the step sequence from `i` to `j`. -/
  isWalk : net.IsWalkSteps i j steps

/-- Sequence of buses visited by `P : NetworkPath net i j`. -/
@[expose] def NetworkPath.vertices {net : DCOTSNetwork N E} {i j : N} (P : NetworkPath net i j) :
    List N :=
  net.walkVertices i P.steps

lemma NetworkPath.vertices_def {net : DCOTSNetwork N E} {i j : N} (P : NetworkPath net i j) :
    P.vertices = net.walkVertices i P.steps :=
  rfl

/-- A path `P` is elementary (simple) if it visits no bus more than once. -/
@[expose] def NetworkPath.IsElementary {net : DCOTSNetwork N E} {i j : N}
    (P : NetworkPath net i j) : Prop :=
  P.vertices.Nodup

lemma NetworkPath.isElementary_iff {net : DCOTSNetwork N E} {i j : N} (P : NetworkPath net i j) :
    P.IsElementary ↔ P.vertices.Nodup := by rfl

/-- A path `P` is on service in state `st` if every branch traversed by `P` is switched on
($x_e = 1$). -/
@[expose] def NetworkPath.IsOnService {net : DCOTSNetwork N E} {i j : N}
    (P : NetworkPath net i j) (st : DCOTSState N E) : Prop :=
  ∀ s ∈ P.steps, st.switch s.1 = 1

lemma NetworkPath.isOnService_iff {net : DCOTSNetwork N E} {i j : N}
    (P : NetworkPath net i j) (st : DCOTSState N E) :
    P.IsOnService st ↔ ∀ s ∈ P.steps, st.switch s.1 = 1 := by rfl

/-- Path weight $\sum_{(u,v) \in P} \frac{\bar{f}_{uv}}{B_{uv}}$ defined in Section 2 of
`arXiv:2110.08141`. -/
@[expose] noncomputable def DCOTSNetwork.pathWeight (net : DCOTSNetwork N E) {i j : N}
    (P : NetworkPath net i j) : ℝ :=
  (P.steps.map (fun s ↦ net.flowLimit s.1 / net.susceptance s.1)).sum

lemma DCOTSNetwork.pathWeight_def (net : DCOTSNetwork N E) {i j : N}
    (P : NetworkPath net i j) :
    net.pathWeight P = (P.steps.map (fun s ↦ net.flowLimit s.1 / net.susceptance s.1)).sum :=
  rfl

/-- Single-step phase-angle difference bound on an active branch: when $x_e = 1$ and $B_e > 0$,
$|\theta_{\mathrm{stepSrc}(s)} - \theta_{\mathrm{stepDst}(s)}| \leq \bar{f}_e / B_e$. -/
private lemma abs_angle_step_le [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) {st : DCOTSState N E} (hfeas : net.IsFeasible st)
    {s : E × Bool} (hon : st.switch s.1 = 1) (hb : 0 < net.susceptance s.1) :
    |st.angle (net.stepSrc s) - st.angle (net.stepDst s)| ≤
      net.flowLimit s.1 / net.susceptance s.1 := by
  have hkir := hfeas.2.1 s.1
  have hfl := hfeas.2.2.1 s.1
  simp only [DCOTSNetwork.switchingKirchhoffAt_def, hon, mul_one] at hkir
  simp only [DCOTSNetwork.flowLimitAt_def, hon, mul_one] at hfl
  have habs_flow : |st.flow s.1| ≤ net.flowLimit s.1 := abs_le.mpr hfl
  rw [hkir, abs_mul, abs_of_pos hb] at habs_flow
  have hdiff :
      |st.angle (net.src s.1) - st.angle (net.dst s.1)| ≤
        net.flowLimit s.1 / net.susceptance s.1 :=
    (le_div_iff₀' hb).mpr habs_flow
  cases hdir : s.2
  · simp only [DCOTSNetwork.stepSrc, DCOTSNetwork.stepDst, hdir, Bool.false_eq_true, ↓reduceIte]
    rw [abs_sub_comm]
    exact hdiff
  · simp only [DCOTSNetwork.stepSrc, DCOTSNetwork.stepDst, hdir, ↓reduceIte]
    exact hdiff

/-- Inductive triangle-inequality bound along an on-service walk of oriented steps. -/
private lemma angle_diff_le_steps_weight [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) {st : DCOTSState N E} (hfeas : net.IsFeasible st) :
    ∀ {i j : N} (steps : List (E × Bool)),
      net.IsWalkSteps i j steps →
      (∀ s ∈ steps, st.switch s.1 = 1) →
      (∀ s ∈ steps, 0 < net.susceptance s.1) →
      |st.angle i - st.angle j| ≤
        (steps.map (fun s ↦ net.flowLimit s.1 / net.susceptance s.1)).sum
  | i, j, [], hw, _, _ => by
    rw [DCOTSNetwork.isWalkSteps_nil] at hw
    subst hw
    simp
  | i, j, s :: ss, hw, hon, hb => by
    rw [DCOTSNetwork.isWalkSteps_cons] at hw
    rcases hw with ⟨hsrc, hw'⟩
    have hs_on : st.switch s.1 = 1 := hon s (List.mem_cons_self ..)
    have hs_b : 0 < net.susceptance s.1 := hb s (List.mem_cons_self ..)
    have hstep := abs_angle_step_le net hfeas hs_on hs_b
    rw [hsrc] at hstep
    have htail :=
      angle_diff_le_steps_weight net hfeas ss hw'
        (fun s' hs' ↦ hon s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' ↦ hb s' (List.mem_cons_of_mem _ hs'))
    simp only [List.map_cons, List.sum_cons]
    calc
      |st.angle i - st.angle j|
          ≤ |st.angle i - st.angle (net.stepDst s)| + |st.angle (net.stepDst s) - st.angle j| :=
        abs_sub_le _ _ _
      _ ≤ net.flowLimit s.1 / net.susceptance s.1 +
            (ss.map (fun s' ↦ net.flowLimit s'.1 / net.susceptance s'.1)).sum :=
        add_le_add hstep htail

/-- For any on-service path `P` from bus `i` to bus `j` whose branches have positive susceptance,
the phase-angle difference $|\theta_i - \theta_j|$ is bounded above by the path weight
$\sum_{(u,v) \in P} \bar{f}_{uv} / B_{uv}$. -/
theorem DCOTSNetwork.angle_diff_le_pathWeight [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) {st : DCOTSState N E} (hfeas : net.IsFeasible st)
    {i j : N} {P : NetworkPath net i j}
    (hon : P.IsOnService st)
    (hb_pos : ∀ s ∈ P.steps, 0 < net.susceptance s.1) :
    |st.angle i - st.angle j| ≤ net.pathWeight P :=
  angle_diff_le_steps_weight net hfeas P.steps P.isWalk hon hb_pos

/-- **Proposition 2**: in the DC OTS problem, if an elementary path
$P$ from $\mathrm{src}(e_0)$ to $\mathrm{dst}(e_0)$ is on service (with positive susceptances along
$P$ and $B_{e_0} \geq 0$), then $M_{e_0} = B_{e_0} \sum_{(u,v) \in P} \bar{f}_{uv} / B_{uv}$
satisfies the big-$M$ linearized Kirchhoff constraint on branch $e_0$. -/
theorem DCOTSNetwork.validBigM_of_onService_path [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (M : E → ℝ) {st : DCOTSState N E} (hfeas : net.IsFeasible st)
    {e₀ : E} (P : NetworkPath net (net.src e₀) (net.dst e₀))
    (_helem : P.IsElementary) (hon : P.IsOnService st)
    (hb_pos : ∀ s ∈ P.steps, 0 < net.susceptance s.1)
    (hb₀ : 0 ≤ net.susceptance e₀)
    (hM : M e₀ = net.susceptance e₀ * net.pathWeight P) :
    net.linearizedKirchhoffAt M st e₀ := by
  rcases hfeas.2.2.2.2 e₀ with hx0 | hx1
  · rw [net.linearizedKirchhoffAt_iff_of_switch_zero M st hx0 (hfeas.2.2.1 e₀)]
    rw [abs_mul, abs_of_nonneg hb₀, hM]
    exact mul_le_mul_of_nonneg_left
      (net.angle_diff_le_pathWeight (P := P) hfeas hon hb_pos) hb₀
  · exact (net.linearizedKirchhoffAt_iff_of_switch_one M st hx1).mpr (hfeas.2.1 e₀)

/-- Converting a walk in `net.activeGraph st` into an on-service `NetworkPath` with the exact same
vertex support. -/
private noncomputable def walkToNetworkPath (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    ∀ {u v : N} (w : (net.activeGraph st).Walk u v),
      { P : NetworkPath net u v // P.vertices = w.support ∧ P.IsOnService st }
  | _, _, Walk.nil =>
    ⟨{ steps := [], isWalk := rfl }, rfl, fun _ h ↦ nomatch h⟩
  | u, x, Walk.cons (v := w) hadj q => by
    classical
    let e : E := Classical.choose hadj.2
    have he_spec := Classical.choose_spec hadj.2
    have hxe : st.switch e = 1 := he_spec.1
    have hend := he_spec.2
    let s : E × Bool :=
      if net.src e = u ∧ net.dst e = w then (e, true) else (e, false)
    have hsrc : net.stepSrc s = u := by
      by_cases hdir : net.src e = u ∧ net.dst e = w
      · have hs : s = (e, true) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hdir)
        rw [hs]
        exact hdir.1
      · have hs : s = (e, false) := ite_eq_right_iff.mpr fun h ↦ False.elim (hdir h)
        rw [hs]
        rcases hend with h1 | h2
        · exact False.elim (hdir h1)
        · exact h2.2
    have hdst : net.stepDst s = w := by
      by_cases hdir : net.src e = u ∧ net.dst e = w
      · have hs : s = (e, true) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hdir)
        rw [hs]
        exact hdir.2
      · have hs : s = (e, false) := ite_eq_right_iff.mpr fun h ↦ False.elim (hdir h)
        rw [hs]
        rcases hend with h1 | h2
        · exact False.elim (hdir h1)
        · exact h2.1
    have hs_on : st.switch s.1 = 1 := by
      by_cases hdir : net.src e = u ∧ net.dst e = w
      · have hs : s = (e, true) := ite_eq_left_iff.mpr fun h ↦ False.elim (h hdir)
        rw [hs]
        exact hxe
      · have hs : s = (e, false) := ite_eq_right_iff.mpr fun h ↦ False.elim (hdir h)
        rw [hs]
        exact hxe
    obtain ⟨P', hverts', hon'⟩ := walkToNetworkPath net st q
    have hwalk : net.IsWalkSteps u x (s :: P'.steps) := by
      rw [DCOTSNetwork.isWalkSteps_cons, hsrc, hdst]
      exact ⟨rfl, P'.isWalk⟩
    refine ⟨{ steps := s :: P'.steps, isWalk := hwalk }, ?_, ?_⟩
    · simp only [NetworkPath.vertices, DCOTSNetwork.walkVertices, Walk.support_cons, hdst]
      exact congrArg (u :: ·) hverts'
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs_on
      · exact hon' s' hmem

/-- Whenever bus `j` is reachable from bus `i` in `net.activeGraph st`, there exists an elementary
on-service path from `i` to `j`. -/
theorem DCOTSNetwork.exists_elementary_onService_path_of_reachable
    (net : DCOTSNetwork N E) {st : DCOTSState N E} {i j : N}
    (hreach : (net.activeGraph st).Reachable i j) :
    ∃ P : NetworkPath net i j, P.IsElementary ∧ P.IsOnService st := by
  classical
  obtain ⟨w⟩ := hreach
  obtain ⟨P, hverts, hon⟩ := walkToNetworkPath net st w.toPath.1
  refine ⟨P, ?_, hon⟩
  rw [NetworkPath.isElementary_iff, hverts]
  exact w.toPath.2.support_nodup

/-- In any connected DC OTS solution (`net.IsConnectedSolution st`), every pair of buses `(i, j)`
is joined by an elementary path on service. -/
theorem DCOTSNetwork.exists_elementary_onService_path
    (net : DCOTSNetwork N E) {st : DCOTSState N E}
    (hconn : net.IsConnectedSolution st) (i j : N) :
    ∃ P : NetworkPath net i j, P.IsElementary ∧ P.IsOnService st :=
  net.exists_elementary_onService_path_of_reachable (hconn.preconnected i j)

/-- **Longest-path big-$M$ validity on connected feasible solutions (Section 2, line 166)**:
if $M_e = B_e W_e$ where $W_e$ upper-bounds the weight of every elementary path from
$\mathrm{src}(e)$ to $\mathrm{dst}(e)$ (with $B_e > 0$ for all $e$), then $M$ is valid on all
connected feasible DC OTS solutions. -/
theorem DCOTSNetwork.longestPathBigM_valid_connected [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) {W M : E → ℝ}
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    (hW : ∀ (e : E) (P : NetworkPath net (net.src e) (net.dst e)),
      P.IsElementary → net.pathWeight P ≤ W e)
    (hM : ∀ e : E, M e = net.susceptance e * W e) :
    net.IsValidBigMOn
      { st : DCOTSState N E | net.IsFeasible st ∧ net.IsConnectedSolution st } M := by
  rintro st ⟨hfeas, hconn⟩
  refine net.isLinearizedFeasible_of_isFeasible M hfeas fun e _ ↦ ?_
  obtain ⟨P, helem, hon⟩ := net.exists_elementary_onService_path hconn (net.src e) (net.dst e)
  rw [abs_mul, abs_of_pos (hb_pos e), hM e]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hb_pos e))
  exact (net.angle_diff_le_pathWeight hfeas hon (fun s _ ↦ hb_pos s.1)).trans (hW e P helem)

/-- **Longest-path big-$M$ optimality preservation**: on a connected power network with
nonnegative flow limits and positive branch susceptances, any longest-path big-$M$ parameter
$M_e = B_e W_e$ preserves at least one global optimal solution of the nonlinear DC OTS problem. -/
theorem DCOTSNetwork.longestPathBigM_preserves_optimal [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (hconn : net.baseGraph.Connected) [Nonempty N]
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    {W M : E → ℝ}
    (hW : ∀ (e : E) (P : NetworkPath net (net.src e) (net.dst e)),
      P.IsElementary → net.pathWeight P ≤ W e)
    (hM : ∀ e : E, M e = net.susceptance e * W e)
    {st : DCOTSState N E} (hopt : net.IsOptimal st) :
    ∃ st' : DCOTSState N E,
      net.IsOptimal st' ∧ net.IsConnectedSolution st' ∧ net.IsLinearizedFeasible M st' := by
  obtain ⟨st', hopt', hconn'⟩ := net.exists_connected_optimal hconn hcap hopt
  refine ⟨st', hopt', hconn', ?_⟩
  exact net.longestPathBigM_valid_connected hb_pos hW hM st' ⟨hopt'.1, hconn'⟩

/-- Canonical topological longest-elementary-path weight between `net.src e` and `net.dst e`:
$\sup \{ \sum_{(u,v) \in P} \bar{f}_{uv} / B_{uv} : P \text{ elementary path from }
\mathrm{src}(e) \text{ to } \mathrm{dst}(e) \}$. -/
@[expose] noncomputable def DCOTSNetwork.longestPathWeight (net : DCOTSNetwork N E) (e : E) : ℝ :=
  sSup { w : ℝ | ∃ P : NetworkPath net (net.src e) (net.dst e),
    P.IsElementary ∧ w = net.pathWeight P }

/-- Canonical longest-path big-$M$ parameter $M_e^{\mathrm{LP}} = B_e \cdot W_e^{\mathrm{LP}}$. -/
@[expose] noncomputable def DCOTSNetwork.longestPathBigM (net : DCOTSNetwork N E) (e : E) : ℝ :=
  net.susceptance e * net.longestPathWeight e

lemma DCOTSNetwork.longestPathBigM_def (net : DCOTSNetwork N E) (e : E) :
    net.longestPathBigM e = net.susceptance e * net.longestPathWeight e :=
  rfl

/-- On a finite network with nonnegative flow limits and positive susceptances, the weight of every
elementary path between the endpoints of `e` is bounded above by `net.longestPathWeight e`. -/
theorem DCOTSNetwork.pathWeight_le_longestPathWeight [Finite N] [Finite E]
    (net : DCOTSNetwork N E)
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    (e : E) (P : NetworkPath net (net.src e) (net.dst e)) (helem : P.IsElementary) :
    net.pathWeight P ≤ net.longestPathWeight e := by
  cases nonempty_fintype N
  cases nonempty_fintype E
  let totalRatio : ℝ := ∑ e' : E, net.flowLimit e' / net.susceptance e'
  have hterm_nonneg : ∀ e' : E, 0 ≤ net.flowLimit e' / net.susceptance e' :=
    fun e' ↦ div_nonneg (hcap e') (le_of_lt (hb_pos e'))
  have hterm_le : ∀ e' : E, net.flowLimit e' / net.susceptance e' ≤ totalRatio :=
    fun e' ↦ Finset.single_le_sum (fun e'' _ ↦ hterm_nonneg e'') (Finset.mem_univ e')
  have hbdd : BddAbove { w : ℝ | ∃ Q : NetworkPath net (net.src e) (net.dst e),
      Q.IsElementary ∧ w = net.pathWeight Q } := by
    refine ⟨(Fintype.card N : ℝ) * totalRatio, ?_⟩
    rintro w ⟨Q, hQelem, rfl⟩
    have hlen_verts : Q.vertices.length ≤ Fintype.card N := hQelem.length_le_card
    have hlen_steps : Q.steps.length ≤ Fintype.card N := by
      have hv := net.walkVertices_length (net.src e) Q.steps
      rw [← NetworkPath.vertices_def] at hv
      omega
    have hsum_le :
        (Q.steps.map (fun s ↦ net.flowLimit s.1 / net.susceptance s.1)).sum ≤
          (Q.steps.length : ℝ) * totalRatio := by
      induction Q.steps with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc
          net.flowLimit s.1 / net.susceptance s.1 +
              (ss.map (fun s' ↦ net.flowLimit s'.1 / net.susceptance s'.1)).sum
              ≤ totalRatio + (ss.length : ℝ) * totalRatio :=
            add_le_add (hterm_le s.1) ih
          _ = ((ss.length : ℝ) + 1) * totalRatio := by ring
    have htotal_nonneg : 0 ≤ totalRatio := Finset.sum_nonneg fun e' _ ↦ hterm_nonneg e'
    calc
      net.pathWeight Q ≤ (Q.steps.length : ℝ) * totalRatio := hsum_le
      _ ≤ (Fintype.card N : ℝ) * totalRatio :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen_steps) htotal_nonneg
  exact le_csSup hbdd ⟨P, helem, rfl⟩

/-- The canonical longest-path big-$M$ vector `net.longestPathBigM` is valid on all connected
feasible DC OTS solutions. -/
theorem DCOTSNetwork.longestPathBigM_isValidBigMOn_connected [DecidableEq N] [Finite N] [Fintype E]
    (net : DCOTSNetwork N E)
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e) :
    net.IsValidBigMOn
      { st : DCOTSState N E | net.IsFeasible st ∧ net.IsConnectedSolution st }
      net.longestPathBigM :=
  net.longestPathBigM_valid_connected hb_pos
    (net.pathWeight_le_longestPathWeight hcap hb_pos)
    (fun _ ↦ rfl)

/-- The canonical longest-path big-$M$ vector `net.longestPathBigM` preserves global optimality
of the DC OTS problem on any connected network with nonnegative capacities and positive
susceptances. -/
theorem DCOTSNetwork.longestPathBigM_preserves_optimal_canonical
    [DecidableEq N] [Finite N] [Fintype E]
    (net : DCOTSNetwork N E) (hconn : net.baseGraph.Connected) [Nonempty N]
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    {st : DCOTSState N E} (hopt : net.IsOptimal st) :
    ∃ st' : DCOTSState N E,
      net.IsOptimal st' ∧ net.IsConnectedSolution st' ∧
        net.IsLinearizedFeasible net.longestPathBigM st' :=
  net.longestPathBigM_preserves_optimal hconn hcap hb_pos
    (net.pathWeight_le_longestPathWeight hcap hb_pos)
    (fun _ ↦ rfl) hopt

private lemma bddAbove_connected_angleDiff [DecidableEq N] [Finite N] [Fintype E]
    (net : DCOTSNetwork N E)
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    (e : E) :
    BddAbove { δ : ℝ | ∃ st : DCOTSState N E, net.IsFeasible st ∧ net.IsConnectedSolution st ∧
      δ = |st.angle (net.src e) - st.angle (net.dst e)| } := by
  refine ⟨net.longestPathWeight e, ?_⟩
  rintro δ ⟨st, hfeas, hconn, rfl⟩
  obtain ⟨P, helem, hon⟩ := net.exists_elementary_onService_path hconn (net.src e) (net.dst e)
  exact (net.angle_diff_le_pathWeight hfeas hon (fun s _ ↦ hb_pos s.1)).trans
    (net.pathWeight_le_longestPathWeight hcap hb_pos e P helem)

/-- The theoretical minimum big-$M$ vector `net.optBigM` is valid on all connected feasible
DC OTS solutions. -/
theorem DCOTSNetwork.optBigM_isValidBigMOn_connected [DecidableEq N] [Finite N] [Fintype E]
    (net : DCOTSNetwork N E)
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e) :
    net.IsValidBigMOn
      { st : DCOTSState N E | net.IsFeasible st ∧ net.IsConnectedSolution st }
      net.optBigM := by
  rintro st ⟨hfeas, hconn⟩
  refine net.isLinearizedFeasible_of_isFeasible net.optBigM hfeas fun e _ ↦ ?_
  rw [abs_mul, abs_of_pos (hb_pos e), DCOTSNetwork.optBigM_def]
  refine mul_le_mul_of_nonneg_left ?_ (hb_pos e).le
  exact le_csSup (bddAbove_connected_angleDiff net hcap hb_pos e) ⟨st, hfeas, hconn, rfl⟩

/-- On a finite network with nonnegative capacities and positive susceptances, the theoretical
minimum big-$M$ value `net.optBigM e` never exceeds the longest-path big-$M$ value
`net.longestPathBigM e`. -/
theorem DCOTSNetwork.optBigM_le_longestPathBigM [DecidableEq N] [Finite N] [Fintype E]
    (net : DCOTSNetwork N E)
    (hcap : ∀ e : E, 0 ≤ net.flowLimit e)
    (hb_pos : ∀ e : E, 0 < net.susceptance e)
    (e : E) :
    net.optBigM e ≤ net.longestPathBigM e := by
  rw [DCOTSNetwork.optBigM_def, DCOTSNetwork.longestPathBigM_def]
  refine mul_le_mul_of_nonneg_left ?_ (hb_pos e).le
  set S : Set ℝ :=
    { δ : ℝ | ∃ st : DCOTSState N E, net.IsFeasible st ∧ net.IsConnectedSolution st ∧
      δ = |st.angle (net.src e) - st.angle (net.dst e)| }
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro δ ⟨st, hfeas, hconn, rfl⟩
    obtain ⟨P, helem, hon⟩ := net.exists_elementary_onService_path hconn (net.src e) (net.dst e)
    exact (net.angle_diff_le_pathWeight hfeas hon (fun s _ ↦ hb_pos s.1)).trans
      (net.pathWeight_le_longestPathWeight hcap hb_pos e P helem)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    refine Real.sSup_nonneg ?_
    rintro w ⟨P, _, rfl⟩
    rw [DCOTSNetwork.pathWeight_def]
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
    exact div_nonneg (hcap s.1) (hb_pos s.1).le

end ElementaryPathBigM

end

end Papers.arxiv_2110_08141
