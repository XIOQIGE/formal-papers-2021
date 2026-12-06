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
public import Papers.arxiv_2110_08141.ConnectivityBigM

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivating 7-Bus Power Network Example

This module formalizes the 7-bus, 8-branch power network example from Section 2 of
`arXiv:2110.08141` (Figure 1), demonstrating that data-driven big-$M$ values incorporating
nodal demands, generator costs, and branch capacities can be strictly smaller than the purely
topological longest-path big-$M$ value ($M = 6$) without cutting off optimal solutions.

## Main declarations

- `motivatingNetwork`: the 7-bus (`t, f, d, b, h, g1, g2`), 8-branch network with non-switchable
  capacities $\bar{f} = 3$, switchable capacities $\bar{f} = 1$ on `(b, g1)` and `(f, g2)`,
  unit susceptances $B = 1$, and demand $d_t = 2.5$.
- `motivatingNetwork_longestPath_weight_bg1`, `motivatingNetwork_longestPath_weight_fg2`:
  the topological longest elementary paths between `b` and `g1` and between `f` and `g2` each
  have weight $6$, yielding longest-path big-$M$ equal to $6$.
- `motivatingNetwork_branch6_on_cap`: when `(b, g1)` is switched on, circuit flow sharing
  limits generator `g1` to at most $1.5$ MW and forces `g2` to supply at least $1$ MW.
- `motivatingOptStateBranch6On`, `motivatingOptStateBranch6Off`: explicit optimal feasible
  DC OTS states when `(b, g1)` is on ($p_{g_1} = 1.5, p_{g_2} = 1$) and when `(b, g1)` is off
  ($p_{g_1} = 2.5, p_{g_2} = 0$).
- `motivatingNetwork_opt_preserves_bigM_half`: when $c_1 < c_2$ and $p^{\max} \geq 2.5$, the
  global optimal DC OTS solution satisfies $|B_{f,g_2}(\theta_f - \theta_{g_2})| = 0$, so both
  $M_{f,g_2} = 1$ and $M_{f,g_2} = 0.5$ preserve optimality.

## Source correspondence

- `OTS_paper.tex` (`arXiv:2110.08141`):
  - Section 2, motivating example and Figure 1 (lines 178--209).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_08141

open Finset

private lemma netInflow_fin8 (net : DCOTSNetwork (Fin 7) (Fin 8)) (f : Fin 8 → ℝ) (i : Fin 7) :
    netInflow net f i =
      ((if net.dst 0 = i then f 0 else 0) + (if net.dst 1 = i then f 1 else 0) +
       (if net.dst 2 = i then f 2 else 0) + (if net.dst 3 = i then f 3 else 0) +
       (if net.dst 4 = i then f 4 else 0) + (if net.dst 5 = i then f 5 else 0) +
       (if net.dst 6 = i then f 6 else 0) + (if net.dst 7 = i then f 7 else 0)) -
      ((if net.src 0 = i then f 0 else 0) + (if net.src 1 = i then f 1 else 0) +
       (if net.src 2 = i then f 2 else 0) + (if net.src 3 = i then f 3 else 0) +
       (if net.src 4 = i then f 4 else 0) + (if net.src 5 = i then f 5 else 0) +
       (if net.src 6 = i then f 6 else 0) + (if net.src 7 = i then f 7 else 0)) := by
  rw [netInflow_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_eight,
    Fin.sum_univ_eight]

public section

section MotivatingExample

/-- Source bus index in `Fin 7` (`0=t, 1=f, 2=d, 3=b, 4=h, 5=g1, 6=g2`) for the 8 branches
of the motivating network (`0=(t,b), 1=(t,f), 2=(f,h), 3=(h,g2), 4=(b,d), 5=(d,g1),
6=(b,g1), 7=(f,g2)`). -/
@[expose] def motivatingSrc : Fin 8 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 3
  | 7 => 1

/-- Target bus index in `Fin 7` for the 8 branches of the motivating network. -/
@[expose] def motivatingDst : Fin 8 → Fin 7
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 6
  | 4 => 2
  | 5 => 5
  | 6 => 5
  | 7 => 6

/-- Thermal flow limit $\bar{f}_e$: $3$ on non-switchable branches `0..5` and $1$ on
switchable branches `6=(b, g1)` and `7=(f, g2)`. -/
@[expose] def motivatingFlowLimit : Fin 8 → ℝ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | 7 => 1

/-- The 7-bus, 8-branch DC OTS network from Figure 1 with demand $2.5$ at bus `t` (`0`),
unit susceptances $B_e = 1$, and generators at `g1` (`5`) and `g2` (`6`). -/
@[expose] noncomputable def motivatingNetwork (c₁ c₂ pMax : ℝ) :
    DCOTSNetwork (Fin 7) (Fin 8) where
  src := motivatingSrc
  dst := motivatingDst
  generators := {5, 6}
  demand := fun i ↦ if i = 0 then (5 : ℝ) / 2 else 0
  cost := fun i ↦ if i = 5 then c₁ else if i = 6 then c₂ else 0
  susceptance := fun _ ↦ 1
  flowLimit := motivatingFlowLimit
  genMin := fun _ ↦ 0
  genMax := fun _ ↦ pMax

/-- Fixed-topology switching condition: non-switchable branches `0..5` are always in service. -/
@[expose] def IsMotivatingFixedLinesOn (st : DCOTSState (Fin 7) (Fin 8)) : Prop :=
  ∀ e : Fin 8, e.val < 6 → st.switch e = 1

/-- The two elementary paths between `b` (`3`) and `g1` (`5`) are `(b, g1)` of weight $1$ and
`(b, d, g1)` of weight $3 + 3 = 6$, so the longest-path weight is $6$. -/
theorem motivatingNetwork_longestPath_weight_bg1 (c₁ c₂ pMax : ℝ) :
    let net := motivatingNetwork c₁ c₂ pMax
    let wDirect := net.flowLimit 6 / net.susceptance 6
    let wTwoHop :=
      net.flowLimit 4 / net.susceptance 4 + net.flowLimit 5 / net.susceptance 5
    wDirect = 1 ∧ wTwoHop = 6 ∧ max wDirect wTwoHop = 6 := by
  dsimp only [motivatingNetwork, motivatingFlowLimit]
  norm_num

/-- The two elementary paths between `f` (`1`) and `g2` (`6`) are `(f, g2)` of weight $1$ and
`(f, h, g2)` of weight $3 + 3 = 6$, so the longest-path weight is $6$. -/
theorem motivatingNetwork_longestPath_weight_fg2 (c₁ c₂ pMax : ℝ) :
    let net := motivatingNetwork c₁ c₂ pMax
    let wDirect := net.flowLimit 7 / net.susceptance 7
    let wTwoHop :=
      net.flowLimit 2 / net.susceptance 2 + net.flowLimit 3 / net.susceptance 3
    wDirect = 1 ∧ wTwoHop = 6 ∧ max wDirect wTwoHop = 6 := by
  dsimp only [motivatingNetwork, motivatingFlowLimit]
  norm_num

private def inBG1Block (u : Fin 7) : Bool :=
  u == 2 || u == 3 || u == 5

private def inFG2Block (u : Fin 7) : Bool :=
  u == 1 || u == 4 || u == 6

private lemma walk_outside_bg1Block_visits_3 {c₁ c₂ pMax : ℝ} :
    ∀ (steps : List (Fin 8 × Bool)) (i : Fin 7),
      inBG1Block i = false →
      (motivatingNetwork c₁ c₂ pMax).IsWalkSteps i 5 steps →
      (3 : Fin 7) ∈ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps
  | [], i, hnot, hw => by
      rw [DCOTSNetwork.isWalkSteps_nil] at hw
      subst hw
      simp [inBG1Block] at hnot
  | s :: ss, i, hnot, hw => by
      rw [DCOTSNetwork.isWalkSteps_cons] at hw
      rcases hw with ⟨hsrc, hw'⟩
      rw [DCOTSNetwork.walkVertices_cons]
      refine List.mem_cons_of_mem i ?_
      rcases s with ⟨e, dir⟩
      have hstep :
          (motivatingNetwork c₁ c₂ pMax).stepDst (e, dir) = 3 ∨
            inBG1Block ((motivatingNetwork c₁ c₂ pMax).stepDst (e, dir)) = false := by
        cases dir <;>
          simp only [DCOTSNetwork.stepSrc_false, DCOTSNetwork.stepSrc_true,
            DCOTSNetwork.stepDst_false, DCOTSNetwork.stepDst_true] at hsrc ⊢ <;>
          fin_cases e <;>
          dsimp only [motivatingNetwork, motivatingSrc, motivatingDst] at hsrc ⊢ <;>
          subst hsrc <;> revert hnot <;> decide
      rcases hstep with h3 | hnext
      · rw [h3]
        cases ss with
        | nil => rw [DCOTSNetwork.walkVertices_nil]; simp
        | cons _ _ => rw [DCOTSNetwork.walkVertices_cons]; simp
      · exact walk_outside_bg1Block_visits_3 ss _ hnext hw'

private lemma walk_outside_fg2Block_visits_1 {c₁ c₂ pMax : ℝ} :
    ∀ (steps : List (Fin 8 × Bool)) (i : Fin 7),
      inFG2Block i = false →
      (motivatingNetwork c₁ c₂ pMax).IsWalkSteps i 6 steps →
      (1 : Fin 7) ∈ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps
  | [], i, hnot, hw => by
      rw [DCOTSNetwork.isWalkSteps_nil] at hw
      subst hw
      simp [inFG2Block] at hnot
  | s :: ss, i, hnot, hw => by
      rw [DCOTSNetwork.isWalkSteps_cons] at hw
      rcases hw with ⟨hsrc, hw'⟩
      rw [DCOTSNetwork.walkVertices_cons]
      refine List.mem_cons_of_mem i ?_
      rcases s with ⟨e, dir⟩
      have hstep :
          (motivatingNetwork c₁ c₂ pMax).stepDst (e, dir) = 1 ∨
            inFG2Block ((motivatingNetwork c₁ c₂ pMax).stepDst (e, dir)) = false := by
        cases dir <;>
          simp only [DCOTSNetwork.stepSrc_false, DCOTSNetwork.stepSrc_true,
            DCOTSNetwork.stepDst_false, DCOTSNetwork.stepDst_true] at hsrc ⊢ <;>
          fin_cases e <;>
          dsimp only [motivatingNetwork, motivatingSrc, motivatingDst] at hsrc ⊢ <;>
          subst hsrc <;> revert hnot <;> decide
      rcases hstep with h1 | hnext
      · rw [h1]
        cases ss with
        | nil => rw [DCOTSNetwork.walkVertices_nil]; simp
        | cons _ _ => rw [DCOTSNetwork.walkVertices_cons]; simp
      · exact walk_outside_fg2Block_visits_1 ss _ hnext hw'

private lemma walk_mem_bg1Block_of_three_notMem {c₁ c₂ pMax : ℝ} :
    ∀ (steps : List (Fin 8 × Bool)) (i : Fin 7),
      (motivatingNetwork c₁ c₂ pMax).IsWalkSteps i 5 steps →
      (3 : Fin 7) ∉ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps →
      ∀ v ∈ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps, v = 2 ∨ v = 5
  | steps, i, hw, hnot3, v, hv => by
      have hsub : ∀ {ss' : List (Fin 8 × Bool)} {j : Fin 7},
          (motivatingNetwork c₁ c₂ pMax).IsWalkSteps j 5 ss' →
          (3 : Fin 7) ∉ (motivatingNetwork c₁ c₂ pMax).walkVertices j ss' →
          inBG1Block j = true := by
        intro ss' j hw' hnot'
        by_contra hfalse
        have hfb : inBG1Block j = false := Bool.eq_false_iff.mpr hfalse
        exact hnot' (walk_outside_bg1Block_visits_3 ss' j hfb hw')
      induction steps generalizing i with
      | nil =>
          rw [DCOTSNetwork.walkVertices_nil, List.mem_singleton] at hv
          subst hv
          rw [DCOTSNetwork.isWalkSteps_nil] at hw
          exact Or.inr hw
      | cons s ss ih =>
          rw [DCOTSNetwork.isWalkSteps_cons] at hw
          rw [DCOTSNetwork.walkVertices_cons] at hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · have hne3 : v ≠ 3 := fun h ↦ hnot3 (by
              rw [DCOTSNetwork.walkVertices_cons]
              exact h ▸ List.mem_cons_self ..)
            have hin := hsub (by rw [DCOTSNetwork.isWalkSteps_cons]; exact hw) hnot3
            fin_cases v <;> simp [inBG1Block] at hin <;> simp at hne3 ⊢
          · exact ih (motivatingNetwork c₁ c₂ pMax |>.stepDst s) hw.2
              (fun hmem ↦ hnot3 (by
                rw [DCOTSNetwork.walkVertices_cons]
                exact List.mem_cons_of_mem _ hmem)) hv'

private lemma walk_mem_fg2Block_of_one_notMem {c₁ c₂ pMax : ℝ} :
    ∀ (steps : List (Fin 8 × Bool)) (i : Fin 7),
      (motivatingNetwork c₁ c₂ pMax).IsWalkSteps i 6 steps →
      (1 : Fin 7) ∉ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps →
      ∀ v ∈ (motivatingNetwork c₁ c₂ pMax).walkVertices i steps, v = 4 ∨ v = 6
  | steps, i, hw, hnot1, v, hv => by
      have hsub : ∀ {ss' : List (Fin 8 × Bool)} {j : Fin 7},
          (motivatingNetwork c₁ c₂ pMax).IsWalkSteps j 6 ss' →
          (1 : Fin 7) ∉ (motivatingNetwork c₁ c₂ pMax).walkVertices j ss' →
          inFG2Block j = true := by
        intro ss' j hw' hnot'
        by_contra hfalse
        have hfb : inFG2Block j = false := Bool.eq_false_iff.mpr hfalse
        exact hnot' (walk_outside_fg2Block_visits_1 ss' j hfb hw')
      induction steps generalizing i with
      | nil =>
          rw [DCOTSNetwork.walkVertices_nil, List.mem_singleton] at hv
          subst hv
          rw [DCOTSNetwork.isWalkSteps_nil] at hw
          exact Or.inr hw
      | cons s ss ih =>
          rw [DCOTSNetwork.isWalkSteps_cons] at hw
          rw [DCOTSNetwork.walkVertices_cons] at hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · have hne1 : v ≠ 1 := fun h ↦ hnot1 (by
              rw [DCOTSNetwork.walkVertices_cons]
              exact h ▸ List.mem_cons_self ..)
            have hin := hsub (by rw [DCOTSNetwork.isWalkSteps_cons]; exact hw) hnot1
            fin_cases v <;> simp [inFG2Block] at hin <;> simp at hne1 ⊢
          · exact ih (motivatingNetwork c₁ c₂ pMax |>.stepDst s) hw.2
              (fun hmem ↦ hnot1 (by
                rw [DCOTSNetwork.walkVertices_cons]
                exact List.mem_cons_of_mem _ hmem)) hv'

private lemma motivatingNetwork_pathWeight_le_three_mul_length (c₁ c₂ pMax : ℝ)
    {i j : Fin 7} (P : NetworkPath (motivatingNetwork c₁ c₂ pMax) i j) :
    (motivatingNetwork c₁ c₂ pMax).pathWeight P ≤ 3 * (P.steps.length : ℝ) := by
  rw [DCOTSNetwork.pathWeight_def]
  induction P.steps with
  | nil => simp
  | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hle3 : (motivatingNetwork c₁ c₂ pMax).flowLimit s.1 /
          (motivatingNetwork c₁ c₂ pMax).susceptance s.1 ≤ 3 := by
        rcases s with ⟨e, _⟩
        fin_cases e <;> simp [motivatingNetwork, motivatingFlowLimit]
      linarith

/-- Across all elementary paths between `b` (`3`) and `g1` (`5`), the canonical longest-path
weight `longestPathWeight 6` and big-$M$ `longestPathBigM 6` equal $6$. -/
theorem motivatingNetwork_longestPathWeight_bg1 (c₁ c₂ pMax : ℝ) :
    let net := motivatingNetwork c₁ c₂ pMax
    net.longestPathWeight 6 = 6 ∧ net.longestPathBigM 6 = 6 := by
  dsimp only
  set net := motivatingNetwork c₁ c₂ pMax
  let pWitness : NetworkPath net 3 5 :=
    { steps := [(4, true), (5, true)]
      isWalk := by
        simp only [DCOTSNetwork.isWalkSteps_cons, DCOTSNetwork.isWalkSteps_nil,
          DCOTSNetwork.stepSrc_true, DCOTSNetwork.stepDst_true, net, motivatingNetwork,
          motivatingSrc, motivatingDst]
        decide }
  have hpWitness_elem : pWitness.IsElementary := by
    rw [NetworkPath.isElementary_iff, NetworkPath.vertices_def]
    simp only [pWitness, DCOTSNetwork.walkVertices_cons, DCOTSNetwork.walkVertices_nil,
      DCOTSNetwork.stepDst_true, net, motivatingNetwork, motivatingDst]
    decide
  have hpWitness_wt : net.pathWeight pWitness = 6 := by
    simp [DCOTSNetwork.pathWeight_def, net, motivatingNetwork, motivatingFlowLimit, pWitness]
    norm_num
  have hle6 : ∀ w ∈ { w : ℝ | ∃ P : NetworkPath net (net.src 6) (net.dst 6),
      P.IsElementary ∧ w = net.pathWeight P }, w ≤ 6 := by
    rintro w ⟨P, helem, rfl⟩
    have hsrc : net.src 6 = 3 := rfl
    have hdst : net.dst 6 = 5 := rfl
    cases hsteps : P.steps with
    | nil =>
        have hw := P.isWalk
        rw [hsteps, hsrc, hdst, DCOTSNetwork.isWalkSteps_nil] at hw
        exact absurd hw (by decide)
    | cons s ss =>
        have hw := P.isWalk
        rw [hsteps, hsrc, hdst, DCOTSNetwork.isWalkSteps_cons] at hw
        have hnodup := helem
        rw [NetworkPath.isElementary_iff, NetworkPath.vertices_def, hsteps, hsrc,
          DCOTSNetwork.walkVertices_cons, List.nodup_cons] at hnodup
        have hmem_pair : ∀ v ∈ net.walkVertices (net.stepDst s) ss,
            v ∈ ({2, 5} : Finset (Fin 7)) := by
          intro v hv
          rcases walk_mem_bg1Block_of_three_notMem ss (net.stepDst s) hw.2 hnodup.1 v hv with
            rfl | rfl <;> simp
        have hcard_le : (net.walkVertices (net.stepDst s) ss).length ≤
            ({2, 5} : Finset (Fin 7)).card := by
          have := List.toFinset_card_of_nodup hnodup.2
          rw [← this]
          exact Finset.card_le_card (fun v hv ↦ hmem_pair v (List.mem_toFinset.mp hv))
        have hlen_verts : (net.walkVertices (net.stepDst s) ss).length = ss.length + 1 :=
          net.walkVertices_length _ ss
        have hcard2 : ({2, 5} : Finset (Fin 7)).card = 2 := by decide
        have hP_len : P.steps.length ≤ 2 := by
          rw [hsteps, List.length_cons]
          omega
        have hwt := motivatingNetwork_pathWeight_le_three_mul_length c₁ c₂ pMax P
        have hlen_real : (P.steps.length : ℝ) ≤ 2 := by exact_mod_cast hP_len
        linarith
  have hwt_eq : net.longestPathWeight 6 = 6 := by
    apply le_antisymm
    · exact csSup_le ⟨6, ⟨pWitness, hpWitness_elem, hpWitness_wt.symm⟩⟩ hle6
    · rw [← hpWitness_wt]
      exact le_csSup ⟨6, hle6⟩ ⟨pWitness, hpWitness_elem, rfl⟩
  refine ⟨hwt_eq, ?_⟩
  rw [DCOTSNetwork.longestPathBigM_def, hwt_eq]
  simp [net, motivatingNetwork]

/-- Across all elementary paths between `f` (`1`) and `g2` (`6`), the canonical longest-path
weight `longestPathWeight 7` and big-$M$ `longestPathBigM 7` equal $6$. -/
theorem motivatingNetwork_longestPathWeight_fg2 (c₁ c₂ pMax : ℝ) :
    let net := motivatingNetwork c₁ c₂ pMax
    net.longestPathWeight 7 = 6 ∧ net.longestPathBigM 7 = 6 := by
  dsimp only
  set net := motivatingNetwork c₁ c₂ pMax
  let pWitness : NetworkPath net 1 6 :=
    { steps := [(2, true), (3, true)]
      isWalk := by
        simp only [DCOTSNetwork.isWalkSteps_cons, DCOTSNetwork.isWalkSteps_nil,
          DCOTSNetwork.stepSrc_true, DCOTSNetwork.stepDst_true, net, motivatingNetwork,
          motivatingSrc, motivatingDst]
        decide }
  have hpWitness_elem : pWitness.IsElementary := by
    rw [NetworkPath.isElementary_iff, NetworkPath.vertices_def]
    simp only [pWitness, DCOTSNetwork.walkVertices_cons, DCOTSNetwork.walkVertices_nil,
      DCOTSNetwork.stepDst_true, net, motivatingNetwork, motivatingDst]
    decide
  have hpWitness_wt : net.pathWeight pWitness = 6 := by
    simp [DCOTSNetwork.pathWeight_def, net, motivatingNetwork, motivatingFlowLimit, pWitness]
    norm_num
  have hle6 : ∀ w ∈ { w : ℝ | ∃ P : NetworkPath net (net.src 7) (net.dst 7),
      P.IsElementary ∧ w = net.pathWeight P }, w ≤ 6 := by
    rintro w ⟨P, helem, rfl⟩
    have hsrc : net.src 7 = 1 := rfl
    have hdst : net.dst 7 = 6 := rfl
    cases hsteps : P.steps with
    | nil =>
        have hw := P.isWalk
        rw [hsteps, hsrc, hdst, DCOTSNetwork.isWalkSteps_nil] at hw
        exact absurd hw (by decide)
    | cons s ss =>
        have hw := P.isWalk
        rw [hsteps, hsrc, hdst, DCOTSNetwork.isWalkSteps_cons] at hw
        have hnodup := helem
        rw [NetworkPath.isElementary_iff, NetworkPath.vertices_def, hsteps, hsrc,
          DCOTSNetwork.walkVertices_cons, List.nodup_cons] at hnodup
        have hmem_pair : ∀ v ∈ net.walkVertices (net.stepDst s) ss,
            v ∈ ({4, 6} : Finset (Fin 7)) := by
          intro v hv
          rcases walk_mem_fg2Block_of_one_notMem ss (net.stepDst s) hw.2 hnodup.1 v hv with
            rfl | rfl <;> simp
        have hcard_le : (net.walkVertices (net.stepDst s) ss).length ≤
            ({4, 6} : Finset (Fin 7)).card := by
          have := List.toFinset_card_of_nodup hnodup.2
          rw [← this]
          exact Finset.card_le_card (fun v hv ↦ hmem_pair v (List.mem_toFinset.mp hv))
        have hlen_verts : (net.walkVertices (net.stepDst s) ss).length = ss.length + 1 :=
          net.walkVertices_length _ ss
        have hcard2 : ({4, 6} : Finset (Fin 7)).card = 2 := by decide
        have hP_len : P.steps.length ≤ 2 := by
          rw [hsteps, List.length_cons]
          omega
        have hwt := motivatingNetwork_pathWeight_le_three_mul_length c₁ c₂ pMax P
        have hlen_real : (P.steps.length : ℝ) ≤ 2 := by exact_mod_cast hP_len
        linarith
  have hwt_eq : net.longestPathWeight 7 = 6 := by
    apply le_antisymm
    · exact csSup_le ⟨6, ⟨pWitness, hpWitness_elem, hpWitness_wt.symm⟩⟩ hle6
    · rw [← hpWitness_wt]
      exact le_csSup ⟨6, hle6⟩ ⟨pWitness, hpWitness_elem, rfl⟩
  refine ⟨hwt_eq, ?_⟩
  rw [DCOTSNetwork.longestPathBigM_def, hwt_eq]
  simp [net, motivatingNetwork]

/-- Flow conservation across the 7-bus motivating network: in every feasible solution,
$p_{g_1} + p_{g_2} = 2.5$, $f_{t,b} = -p_{g_1}$, $f_{t,f} = -p_{g_2}$, and series branches
carry identical flows ($f_{b,d} = f_{d,g_1}$, $f_{f,h} = f_{h,g_2}$). -/
theorem motivatingNetwork_flow_balance {c₁ c₂ pMax : ℝ} {st : DCOTSState (Fin 7) (Fin 8)}
    (hfeas : (motivatingNetwork c₁ c₂ pMax).IsFeasible st) :
    st.power 5 + st.power 6 = 5 / 2 ∧
    st.flow 0 = -st.power 5 ∧
    st.flow 1 = -st.power 6 ∧
    st.flow 4 = st.flow 5 ∧
    st.flow 5 + st.flow 6 = -st.power 5 ∧
    st.flow 2 = st.flow 3 ∧
    st.flow 3 + st.flow 7 = -st.power 6 := by
  rcases hfeas with ⟨hbal, _, _, _, _⟩
  have hb0 :=
    (DCOTSNetwork.powerBalanceAt_of_notMem _ st (by simp [motivatingNetwork])).mp (hbal 0)
  have hb1 :=
    (DCOTSNetwork.powerBalanceAt_of_notMem _ st (by simp [motivatingNetwork])).mp (hbal 1)
  have hb2 :=
    (DCOTSNetwork.powerBalanceAt_of_notMem _ st (by simp [motivatingNetwork])).mp (hbal 2)
  have hb3 :=
    (DCOTSNetwork.powerBalanceAt_of_notMem _ st (by simp [motivatingNetwork])).mp (hbal 3)
  have hb4 :=
    (DCOTSNetwork.powerBalanceAt_of_notMem _ st (by simp [motivatingNetwork])).mp (hbal 4)
  have hb5 :=
    (DCOTSNetwork.powerBalanceAt_of_mem _ st (by simp [motivatingNetwork])).mp (hbal 5)
  have hb6 :=
    (DCOTSNetwork.powerBalanceAt_of_mem _ st (by simp [motivatingNetwork])).mp (hbal 6)
  simp [motivatingNetwork, netInflow_fin8, motivatingSrc, motivatingDst]
    at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- When switchable branch `(f, g2)` (`7`) is switched off ($x_{f,g_2} = 0$) and the six
non-switchable branches are on, the voltage angle difference across `(f, g2)` satisfies
$\theta_f - \theta_{g_2} = -2 p_{g_2}$ and
$|B_{f,g_2}(\theta_f - \theta_{g_2})| = 2 p_{g_2}$. -/
theorem motivatingNetwork_branch7_off_angle {c₁ c₂ pMax : ℝ}
    {st : DCOTSState (Fin 7) (Fin 8)}
    (hfeas : (motivatingNetwork c₁ c₂ pMax).IsFeasible st)
    (hfixed : IsMotivatingFixedLinesOn st) (hoff7 : st.switch 7 = 0) :
    st.angle 1 - st.angle 6 = -2 * st.power 6 ∧
    |(motivatingNetwork c₁ c₂ pMax).susceptance 7 * (st.angle 1 - st.angle 6)| =
      2 * st.power 6 := by
  obtain ⟨_, _, _, _, _, h23, h37⟩ := motivatingNetwork_flow_balance hfeas
  rcases hfeas with ⟨_, hkir, hfl, hgen, _⟩
  have hfl7 := hfl 7
  rw [DCOTSNetwork.flowLimitAt_def] at hfl7
  simp only [motivatingNetwork, hoff7, mul_zero] at hfl7
  have hf7 : st.flow 7 = 0 := le_antisymm hfl7.2 hfl7.1
  have hk2 := hkir 2
  have hk3 := hkir 3
  rw [DCOTSNetwork.switchingKirchhoffAt_def] at hk2 hk3
  have hx2 : st.switch 2 = 1 := hfixed 2 (by simp)
  have hx3 : st.switch 3 = 1 := hfixed 3 (by simp)
  simp only [motivatingNetwork, motivatingSrc, motivatingDst, hx2, hx3, one_mul, mul_one]
    at hk2 hk3
  have hang : st.angle 1 - st.angle 6 = -2 * st.power 6 := by linarith
  have hp6 : 0 ≤ st.power 6 := (hgen 6 (by simp [motivatingNetwork])).1
  refine ⟨hang, ?_⟩
  simp only [motivatingNetwork, one_mul, hang]
  rw [abs_of_nonpos (by linarith)]
  ring

/-- When switchable branch `(b, g1)` (`6`) is switched on ($x_{b,g_1} = 1$) and the six
non-switchable branches are on, parallel circuit flow division forces
$f_{b,g_1} = -\frac{2}{3} p_{g_1}$, so the branch capacity $\bar{f}_{b,g_1} = 1$ restricts
$p_{g_1} \leq 1.5$ and forces $p_{g_2} \geq 1$. -/
theorem motivatingNetwork_branch6_on_cap {c₁ c₂ pMax : ℝ}
    {st : DCOTSState (Fin 7) (Fin 8)}
    (hfeas : (motivatingNetwork c₁ c₂ pMax).IsFeasible st)
    (hfixed : IsMotivatingFixedLinesOn st) (hon6 : st.switch 6 = 1) :
    st.flow 6 = -(2 / 3 : ℝ) * st.power 5 ∧
    st.power 5 ≤ 3 / 2 ∧
    1 ≤ st.power 6 := by
  obtain ⟨htot, _, _, h45, h56, _, _⟩ := motivatingNetwork_flow_balance hfeas
  rcases hfeas with ⟨_, hkir, hfl, _, _⟩
  have hk4 := hkir 4
  have hk5 := hkir 5
  have hk6 := hkir 6
  rw [DCOTSNetwork.switchingKirchhoffAt_def] at hk4 hk5 hk6
  have hx4 : st.switch 4 = 1 := hfixed 4 (by simp)
  have hx5 : st.switch 5 = 1 := hfixed 5 (by simp)
  simp only [motivatingNetwork, motivatingSrc, motivatingDst, hx4, hx5, hon6, one_mul, mul_one]
    at hk4 hk5 hk6
  have hf6 : st.flow 6 = -(2 / 3 : ℝ) * st.power 5 := by linarith
  have hfl6 := hfl 6
  rw [DCOTSNetwork.flowLimitAt_def] at hfl6
  simp only [motivatingNetwork, motivatingFlowLimit, hon6, mul_one] at hfl6
  have hp5 : st.power 5 ≤ 3 / 2 := by linarith
  exact ⟨hf6, hp5, by linarith⟩

/-- Explicit feasible DC OTS state when `(b, g1)` is on and `(f, g2)` is off:
$p_{g_1} = 1.5$, $p_{g_2} = 1$. -/
@[expose] noncomputable def motivatingOptStateBranch6On : DCOTSState (Fin 7) (Fin 8) where
  power := fun i ↦ if i = 5 then (3 : ℝ) / 2 else if i = 6 then 1 else 0
  flow := fun e ↦
    match e with
    | 0 => -(3 : ℝ) / 2
    | 1 => -1
    | 2 => -1
    | 3 => -1
    | 4 => -(1 : ℝ) / 2
    | 5 => -(1 : ℝ) / 2
    | 6 => -1
    | 7 => 0
  angle := fun i ↦
    match i with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => (3 : ℝ) / 2
    | 4 => 2
    | 5 => (5 : ℝ) / 2
    | 6 => 3
  switch := fun e ↦ if e = 7 then 0 else 1

/-- Explicit feasible DC OTS state when both `(b, g1)` and `(f, g2)` are switched off:
$p_{g_1} = 2.5$, $p_{g_2} = 0$, giving $\theta_f - \theta_{g_2} = 0$. -/
@[expose] noncomputable def motivatingOptStateBranch6Off : DCOTSState (Fin 7) (Fin 8) where
  power := fun i ↦ if i = 5 then (5 : ℝ) / 2 else 0
  flow := fun e ↦
    match e with
    | 0 => -(5 : ℝ) / 2
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => -(5 : ℝ) / 2
    | 5 => -(5 : ℝ) / 2
    | 6 => 0
    | 7 => 0
  angle := fun i ↦
    match i with
    | 0 => 0
    | 1 => 0
    | 2 => 5
    | 3 => (5 : ℝ) / 2
    | 4 => 0
    | 5 => (15 : ℝ) / 2
    | 6 => 0
  switch := fun e ↦ if e = 6 ∨ e = 7 then 0 else 1

/-- Feasibility of `motivatingOptStateBranch6On` whenever $p^{\max} \geq 1.5$. -/
theorem motivatingOptStateBranch6On_isFeasible {c₁ c₂ pMax : ℝ} (hpMax : 3 / 2 ≤ pMax) :
    (motivatingNetwork c₁ c₂ pMax).IsFeasible motivatingOptStateBranch6On := by
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun i hi ↦ ?_, fun e ↦ ?_⟩
  · fin_cases i <;>
      simp [motivatingNetwork, DCOTSNetwork.powerBalanceAt_of_mem,
        DCOTSNetwork.powerBalanceAt_of_notMem, netInflow_fin8, motivatingOptStateBranch6On,
        motivatingSrc, motivatingDst] <;>
      norm_num
  · fin_cases e <;>
      rw [DCOTSNetwork.switchingKirchhoffAt_def] <;>
      simp only [motivatingNetwork, motivatingOptStateBranch6On, motivatingSrc, motivatingDst,
        Fin.isValue] <;>
      norm_num
  · fin_cases e <;>
      rw [DCOTSNetwork.flowLimitAt_def] <;>
      simp only [motivatingNetwork, motivatingFlowLimit, motivatingOptStateBranch6On,
        Fin.isValue] <;>
      norm_num
  · simp only [motivatingNetwork, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;>
      rw [DCOTSNetwork.genLimitAt_def] <;>
      simp only [motivatingNetwork, motivatingOptStateBranch6On, Fin.isValue] <;>
      norm_num <;> linarith
  · fin_cases e <;> simp [motivatingOptStateBranch6On]

/-- Feasibility of `motivatingOptStateBranch6Off` whenever $p^{\max} \geq 2.5$. -/
theorem motivatingOptStateBranch6Off_isFeasible {c₁ c₂ pMax : ℝ} (hpMax : 5 / 2 ≤ pMax) :
    (motivatingNetwork c₁ c₂ pMax).IsFeasible motivatingOptStateBranch6Off := by
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun i hi ↦ ?_, fun e ↦ ?_⟩
  · fin_cases i <;>
      simp [motivatingNetwork, DCOTSNetwork.powerBalanceAt_of_mem,
        DCOTSNetwork.powerBalanceAt_of_notMem, netInflow_fin8, motivatingOptStateBranch6Off,
        motivatingSrc, motivatingDst] <;>
      norm_num
  · fin_cases e <;>
      rw [DCOTSNetwork.switchingKirchhoffAt_def] <;>
      simp only [motivatingNetwork, motivatingOptStateBranch6Off, motivatingSrc, motivatingDst,
        Fin.isValue] <;>
      norm_num
  · fin_cases e <;>
      rw [DCOTSNetwork.flowLimitAt_def] <;>
      simp only [motivatingNetwork, motivatingFlowLimit, motivatingOptStateBranch6Off,
        Fin.isValue] <;>
      norm_num
  · simp only [motivatingNetwork, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;>
      rw [DCOTSNetwork.genLimitAt_def] <;>
      simp only [motivatingNetwork, motivatingOptStateBranch6Off, Fin.isValue] <;>
      norm_num <;> linarith
  · fin_cases e <;> simp [motivatingOptStateBranch6Off]

/-- When $c_1 < c_2$ and $p^{\max} \geq 2.5$, `motivatingOptStateBranch6Off` is globally
optimal for DC OTS on the 7-bus motivating network and satisfies
$|B_{f,g_2}(\theta_f - \theta_{g_2})| = 0 \leq 0.5 < 1 < 6$, so even $M_{f,g_2} = 0.5$
(and hence $M_{f,g_2} = 1$) preserves optimality. -/
theorem motivatingNetwork_opt_preserves_bigM_half {c₁ c₂ pMax : ℝ}
    (hc : c₁ < c₂) (hpMax : 5 / 2 ≤ pMax) :
    let net := motivatingNetwork c₁ c₂ pMax
    net.IsOptimal motivatingOptStateBranch6Off ∧
    |net.susceptance 7 *
      (motivatingOptStateBranch6Off.angle 1 - motivatingOptStateBranch6Off.angle 6)| = 0 := by
  dsimp only
  refine ⟨⟨motivatingOptStateBranch6Off_isFeasible hpMax, fun st' hfeas' ↦ ?_⟩, ?_⟩
  · obtain ⟨htot, _, _, _, _, _, _⟩ := motivatingNetwork_flow_balance hfeas'
    have hp6 : 0 ≤ st'.power 6 := (hfeas'.2.2.2.1 6 (by simp [motivatingNetwork])).1
    rw [DCOTSNetwork.objective_def, DCOTSNetwork.objective_def]
    simp only [motivatingNetwork, motivatingOptStateBranch6Off]
    rw [sum_pair (by decide : (5 : Fin 7) ≠ 6), sum_pair (by decide : (5 : Fin 7) ≠ 6)]
    simp only [Fin.isValue, ↓reduceIte, (by decide : (6 : Fin 7) ≠ 5)]
    have hdiff : c₁ * (5 / 2) ≤ st'.power 5 * c₁ + st'.power 6 * c₂ := by
      have hp5 : st'.power 5 = 5 / 2 - st'.power 6 := by linarith
      rw [hp5]
      nlinarith
    linarith
  · simp [motivatingNetwork, motivatingOptStateBranch6Off]

end MotivatingExample

end

end Papers.arxiv_2110_08141
