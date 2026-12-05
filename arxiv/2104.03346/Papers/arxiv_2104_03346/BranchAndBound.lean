module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.BranchAndBoundModel
public import Papers.arxiv_2104_03346.Theorem1Counterexamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Branch-and-Bound Algorithm 1 (`arXiv:2104.03346v1`, Section IV-B)

Formalization of Algorithm 1 (node branching, pruning, bound soundness, monotonicity, finite
termination, `ε`-global optimality, and the Algorithm 1 Line 9 bound-update erratum witness) of
*Optimal Resource Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization
Framework* (`arXiv:2104.03346v1`, `Large_IRS_SWIPT.tex:481-503`) under standard Lean axioms:

- **Algorithm 1 soundness, monotonicity, finite termination, and `ε`-optimality**: `bnbInit`,
  `bnbStep`, `bnbInvariant_init`, `bnbInvariant_step`, `bnb_bounds_valid`, `bnb_bounds_monotone`,
  `nodePotential`, `bnbPotential`, `bnb_finite_termination`, `bnb_eps_optimal`, and
  `bnb_exact_optimal_of_active_empty`.
- **Algorithm 1 Line 9 compiled-source erratum witness**: `alg1_line9_swap_counterexample` on
  `rankTwoRelaxedProb` (`F_L = 1 < 4 = F_U = prob2OptVal`).
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Algorithm 1 State Transitions and Frontier Maintenance -/

private noncomputable def mergeIncumbent {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (inc cand : Option (LiftedAllocation ιA ιI ιS ιT)) :
    Option (LiftedAllocation ιA ιI ιS ιT) :=
  match inc, cand with
  | none, c => c
  | some x, none => some x
  | some x, some y => if prob2Obj y < prob2Obj x then some y else some x

private lemma mergeIncumbent_spec_left {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    {inc cand : Option (LiftedAllocation ιA ιI ιS ιT)} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : inc = some x) : ∃ z, mergeIncumbent inc cand = some z ∧ prob2Obj z ≤ prob2Obj x := by
  subst hx; cases cand with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y =>
    simp only [mergeIncumbent]; split_ifs with h
    <;> [exact ⟨y, rfl, le_of_lt h⟩; exact ⟨x, rfl, le_rfl⟩]

private lemma mergeIncumbent_spec_right {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    {inc cand : Option (LiftedAllocation ιA ιI ιS ιT)} {y : LiftedAllocation ιA ιI ιS ιT}
    (hy : cand = some y) : ∃ z, mergeIncumbent inc cand = some z ∧ prob2Obj z ≤ prob2Obj y := by
  subst hy; cases inc with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x =>
    simp only [mergeIncumbent]; split_ifs with h
    <;> [exact ⟨y, rfl, le_rfl⟩; exact ⟨x, rfl, not_lt.mp h⟩]

private lemma mergeIncumbent_feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {inc cand : Option (LiftedAllocation ιA ιI ιS ιT)}
    (h1 : ∀ x, inc = some x → Prob2Feasible P x)
    (h2 : ∀ y, cand = some y → Prob2Feasible P y) :
    ∀ z, mergeIncumbent inc cand = some z → Prob2Feasible P z := by
  cases inc with
  | none => exact h2
  | some x => cases cand with
    | none => exact h1
    | some y => intro z hz; simp only [mergeIncumbent] at hz; split_ifs at hz <;>
        first | exact h2 z hz | exact h1 z hz

private noncomputable def pruneNodes {ιS ιT : Type*} (u : Option ℝ) (l : List (BnbNode ιS ιT)) :
    List (BnbNode ιS ιT) := by
  classical
  exact match u with | none => l | some ub => l.filter fun n ↦ decide (n.lb ≤ ub)

private lemma mem_pruneNodes_iff {ιS ιT : Type*} {u : Option ℝ} {l : List (BnbNode ιS ιT)}
    {n : BnbNode ιS ιT} : n ∈ pruneNodes u l ↔ n ∈ l ∧ ∀ ub, u = some ub → n.lb ≤ ub := by
  classical
  cases u with
  | none => simp [pruneNodes]
  | some ub =>
    simp only [pruneNodes, List.mem_filter, decide_eq_true_eq, Option.some.injEq]
    exact ⟨fun ⟨hn, hle⟩ ↦ ⟨hn, fun ub' hub' ↦ hub' ▸ hle⟩, fun ⟨hn, hle⟩ ↦ ⟨hn, hle ub rfl⟩⟩

private lemma pruneNodes_sub {ιS ιT : Type*} {u : Option ℝ} {l : List (BnbNode ιS ιT)}
    {n : BnbNode ιS ιT} (hn : n ∈ pruneNodes u l) : n ∈ l := (mem_pruneNodes_iff.mp hn).1

private lemma pruneNodes_sum_le {ιS ιT : Type*} (u : Option ℝ) (l : List (BnbNode ιS ιT))
    (f : BnbNode ιS ιT → ℕ) : ((pruneNodes u l).map f).sum ≤ (l.map f).sum := by
  classical
  cases u with
  | none => simp [pruneNodes]
  | some ub =>
    simp only [pruneNodes]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]; split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega

private lemma pruneNodes_coverage {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT}
    {inc : Option (LiftedAllocation ιA ιI ιS ιT)} {l : List (BnbNode ιS ιT)}
    {n : BnbNode ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob2Feasible P x) (hn : n ∈ l) (hnAdm : n.box.Admits x.b)
    (hValid : ∀ y, Prob4Feasible P n.box y → n.lb ≤ prob2Obj y) :
    (∃ xBest, inc = some xBest ∧ prob2Obj xBest ≤ prob2Obj x) ∨
    (∃ m ∈ pruneNodes (inc.map prob2Obj) l, m.box.Admits x.b) := by
  by_cases hnKept : n ∈ pruneNodes (inc.map prob2Obj) l
  · exact Or.inr ⟨n, hnKept, hnAdm⟩
  · left; rw [mem_pruneNodes_iff] at hnKept; push Not at hnKept
    obtain ⟨u, hu, huLt⟩ := hnKept hn
    obtain ⟨xBest, hxBest, hxEq⟩ := Option.mem_map.mp hu
    exact ⟨xBest, hxBest, by linarith [hValid x ((prob4Feasible_iff P n.box x).mpr ⟨hx, hnAdm⟩)]⟩

private noncomputable def extractMinNode {ιS ιT : Type*} :
    List (BnbNode ιS ιT) → Option (BnbNode ιS ιT × List (BnbNode ιS ιT))
  | [] => none
  | n :: ns => match extractMinNode ns with
    | none => some (n, [])
    | some (m, rest) => if n.lb ≤ m.lb then some (n, ns) else some (m, n :: rest)

private lemma extractMinNode_eq_none_iff {ιS ιT : Type*} (l : List (BnbNode ιS ιT)) :
    extractMinNode l = none ↔ l = [] := by
  cases l with
  | nil => simp [extractMinNode]
  | cons a t =>
    simp only [extractMinNode]
    cases extractMinNode t with | none => simp | some p => dsimp only; split_ifs <;> simp

private lemma extractMinNode_spec {ιS ιT : Type*} (l : List (BnbNode ιS ιT))
    {nStar : BnbNode ιS ιT} {rest : List (BnbNode ιS ιT)}
    (h : extractMinNode l = some (nStar, rest)) (f : BnbNode ιS ιT → ℕ) :
    nStar ∈ l ∧ (∀ n ∈ rest, n ∈ l) ∧ (∀ n ∈ l, n = nStar ∨ n ∈ rest) ∧
    (∀ n ∈ l, nStar.lb ≤ n.lb) ∧ (l.map f).sum = f nStar + (rest.map f).sum := by
  induction l generalizing nStar rest with
  | nil => simp [extractMinNode] at h
  | cons a t ih =>
    simp only [extractMinNode] at h
    cases ht : extractMinNode t with
    | none =>
      rw [ht] at h; rcases (extractMinNode_eq_none_iff t).mp ht with rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨by simp, fun _ hn ↦ by simp at hn, fun n hn ↦ ?_, fun n hn ↦ ?_, by simp⟩
      · exact Or.inl (List.mem_singleton.mp hn)
      · rw [List.mem_singleton.mp hn]
    | some p =>
      rw [ht] at h; rcases p with ⟨m, r⟩; dsimp only at h
      obtain ⟨hm, hr, hPart, hMin, hSum⟩ := ih ht
      split_ifs at h with hle <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      · refine ⟨by simp, fun _ hn ↦ by simp [hn], fun _ hn ↦ List.mem_cons.mp hn,
          fun n hn ↦ ?_, by simp⟩
        rcases List.mem_cons.mp hn with rfl | hnt <;> [exact le_rfl; exact hle.trans (hMin n hnt)]
      · refine ⟨by simp [hm], fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hn with rfl | hnr <;> [simp; simp [hr n hnr]]
        · rcases List.mem_cons.mp hn with rfl | hnt
          · exact Or.inr (by simp)
          · rcases hPart n hnt with rfl | hnr <;> simp [*]
        · rcases List.mem_cons.mp hn with rfl | hnt <;> [exact le_of_not_ge hle; exact hMin n hnt]
        · simp only [List.map_cons, List.sum_cons]; omega

/-- Root initialization of Algorithm 1 (Line 1, L485-486): solves the continuous relaxation at
`BnbBox.root` via `exists_isMinOn_prob4RelaxedFeasible` for an optimal `xRel` giving `L^{(1)}`
and evaluates the optimal rounded binary incumbent `U^{(1)}` when feasible. -/
noncomputable def bnbInit {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) : BnbFrontier ιA ιI ιS ιT := by
  classical
  exact if h : ∃ x, Prob4RelaxedFeasible P BnbBox.root x then
    let xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible h)
    let inc := roundedCandidate P xRel.b
    ⟨[⟨BnbBox.root, prob2Obj xRel⟩], inc, inc.map prob2Obj⟩
  else ⟨[], none, none⟩

private noncomputable def evalChildNode {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (parentLb : ℝ) (Bchild : BnbBox ιS ιT) :
    Option (BnbNode ιS ιT) × Option (LiftedAllocation ιA ιI ιS ιT) := by
  classical
  exact if h : ∃ x, Prob4RelaxedFeasible P Bchild x then
    let xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible h)
    (some ⟨Bchild, max parentLb (prob2Obj xRel)⟩, roundedCandidate P xRel.b)
  else (none, none)

/-- One iteration of Algorithm 1 (Lines 3-9, L488-496): selects a minimum-LB node `n*`, retires
leaves (`freeCount = 0`) by solving `(prob4)` directly, or branches internal nodes via Eq. (30)
using an optimal relaxed solution `xRel`, updates the incumbent from rounded solutions, and prunes
nodes with `lb > U`. -/
noncomputable def bnbStep {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (F : BnbFrontier ιA ιI ιS ιT) :
    BnbFrontier ιA ιI ιS ιT := by
  classical
  exact match extractMinNode F.active with
  | none => F
  | some (nStar, rest) =>
    if hFree : nStar.box.freeVars.Nonempty then
      if hRel : ∃ x, Prob4RelaxedFeasible P nStar.box x then
        let xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible hRel)
        let idx := selectBranchIdx nStar.box hFree xRel.b (roundModeSelection xRel.b)
        let resL := evalChildNode P nStar.lb (nStar.box.fix idx false)
        let resR := evalChildNode P nStar.lb (nStar.box.fix idx true)
        let inc' := mergeIncumbent (mergeIncumbent F.incumbent resL.2) resR.2
        ⟨pruneNodes (inc'.map prob2Obj) (resL.1.toList ++ resR.1.toList ++ rest),
          inc', inc'.map prob2Obj⟩
      else ⟨pruneNodes F.upperBound rest, F.incumbent, F.upperBound⟩
    else
      if hLeaf : ∃ x, Prob4Feasible P nStar.box x then
        let inc' := mergeIncumbent F.incumbent
          (some (Classical.choose (exists_isMinOn_prob4Feasible hLeaf)))
        ⟨pruneNodes (inc'.map prob2Obj) rest, inc', inc'.map prob2Obj⟩
      else ⟨pruneNodes F.upperBound rest, F.incumbent, F.upperBound⟩

/-- Root initialization satisfies `BnbInvariant P`. -/
theorem bnbInvariant_init {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) : BnbInvariant P (bnbInit P) := by
  classical
  dsimp only [bnbInit]; split_ifs with h <;> rw [bnbInvariant_iff]
  · have hSpec := Classical.choose_spec (exists_isMinOn_prob4RelaxedFeasible h)
    refine ⟨fun n hn y hy ↦ ?_, rfl,
      fun _ hB ↦ (roundedCandidate_spec P _).2 _ hB |>.2.1, fun x hx ↦ ?_⟩
    · rcases List.mem_singleton.mp hn with rfl
      exact hSpec.2 y (prob4Feasible_implies_prob4Relaxed hy)
    · exact Or.inr ⟨⟨BnbBox.root, _⟩, List.mem_singleton.mpr rfl,
        ((prob4Feasible_iff P _ x).mp ((prob4Feasible_root_iff P x).mpr hx)).2⟩
  · exact ⟨by simp, rfl, fun _ h0 ↦ by simp at h0, fun x hx ↦
      absurd ⟨x, prob4Feasible_implies_prob4Relaxed ((prob4Feasible_root_iff P x).mpr hx)⟩ h⟩

private lemma evalChildNode_spec {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (parentLb : ℝ) (Bchild : BnbBox ιS ιT) :
    (∀ nc, (evalChildNode P parentLb Bchild).1 = some nc →
      nc.box = Bchild ∧ parentLb ≤ nc.lb ∧
      ((∀ x, Prob4Feasible P Bchild x → parentLb ≤ prob2Obj x) →
        ∀ x, Prob4Feasible P Bchild x → nc.lb ≤ prob2Obj x)) ∧
    ((evalChildNode P parentLb Bchild).1 = none → ¬ ∃ x, Prob4Feasible P Bchild x) ∧
    (∀ y, (evalChildNode P parentLb Bchild).2 = some y → Prob2Feasible P y) := by
  classical
  dsimp only [evalChildNode]; split_ifs with h
  · have hSpec := Classical.choose_spec (exists_isMinOn_prob4RelaxedFeasible h)
    refine ⟨fun nc hnc ↦ ?_, fun h0 ↦ by simp at h0,
      fun y hy ↦ (roundedCandidate_spec P _).2 y hy |>.2.1⟩
    have hEq := Option.some.inj hnc; subst hEq
    exact ⟨rfl, le_max_left _ _, fun hPar x hx ↦
      max_le (hPar x hx) (hSpec.2 x (prob4Feasible_implies_prob4Relaxed hx))⟩
  · exact ⟨fun nc hnc ↦ by simp at hnc,
      fun _ ⟨x, hx⟩ ↦ h ⟨x, prob4Feasible_implies_prob4Relaxed hx⟩, fun y hy ↦ by simp at hy⟩

private lemma dropNode_invariant {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    {nStar : BnbNode ιS ιT} {rest : List (BnbNode ιS ιT)}
    (hLb : ∀ n ∈ F.active, ∀ x, Prob4Feasible P n.box x → n.lb ≤ prob2Obj x)
    (hUb : F.upperBound = F.incumbent.map prob2Obj)
    (hInc : ∀ xBest, F.incumbent = some xBest → Prob2Feasible P xBest)
    (hCov : ∀ x, Prob2Feasible P x →
      (∃ xBest, F.incumbent = some xBest ∧ prob2Obj xBest ≤ prob2Obj x) ∨
      (∃ n ∈ F.active, n.box.Admits x.b))
    (hRestMem : ∀ n ∈ rest, n ∈ F.active) (hPart : ∀ n ∈ F.active, n = nStar ∨ n ∈ rest)
    (hDrop : ∀ x, Prob2Feasible P x → ¬ nStar.box.Admits x.b) :
    BnbInvariant P ⟨pruneNodes F.upperBound rest, F.incumbent, F.upperBound⟩ := by
  rw [bnbInvariant_iff]
  refine ⟨fun n hn y hy ↦ hLb n (hRestMem n (pruneNodes_sub hn)) y hy, hUb, hInc, fun x hx ↦ ?_⟩
  rcases hCov x hx with ⟨xOld, hxOld, hxOldLe⟩ | ⟨n, hnMem, hnAdm⟩
  · exact Or.inl ⟨xOld, hxOld, hxOldLe⟩
  · rcases hPart n hnMem with rfl | hnRest
    · exact absurd hnAdm (hDrop x hx)
    · rw [hUb]; exact pruneNodes_coverage hx hnRest hnAdm (hLb n hnMem)

/-- Every iteration `bnbStep P` preserves `BnbInvariant P` (including pruning soundness). -/
theorem bnbInvariant_step {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT] [Nonempty ιS]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    (hInv : BnbInvariant P F) : BnbInvariant P (bnbStep P F) := by
  classical
  obtain ⟨hLb, hUb, hInc, hCov⟩ := (bnbInvariant_iff P F).mp hInv
  dsimp only [bnbStep]
  cases hExt : extractMinNode F.active with
  | none => exact hInv
  | some p =>
    rcases p with ⟨nStar, rest⟩; dsimp only
    obtain ⟨hnStarMem, hRestMem, hPart, _, _⟩ := extractMinNode_spec F.active hExt (fun _ ↦ 0)
    split_ifs with hFree
    · rename_i hRel
      set xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible hRel)
      set idx := selectBranchIdx nStar.box hFree xRel.b (roundModeSelection xRel.b)
      set resL := evalChildNode P nStar.lb (nStar.box.fix idx false)
      set resR := evalChildNode P nStar.lb (nStar.box.fix idx true)
      have hIdx : nStar.box idx = none := (BnbBox.mem_freeVars_iff nStar.box idx).mp
        (selectBranchIdx_mem_freeVars nStar.box hFree xRel.b _)
      have hL := evalChildNode_spec P nStar.lb (nStar.box.fix idx false)
      have hR := evalChildNode_spec P nStar.lb (nStar.box.fix idx true)
      have hParL : ∀ y, Prob4Feasible P (nStar.box.fix idx false) y → nStar.lb ≤ prob2Obj y :=
        fun y hy ↦ hLb nStar hnStarMem y (prob4Feasible_mono_fix hIdx hy)
      have hParR : ∀ y, Prob4Feasible P (nStar.box.fix idx true) y → nStar.lb ≤ prob2Obj y :=
        fun y hy ↦ hLb nStar hnStarMem y (prob4Feasible_mono_fix hIdx hy)
      rw [bnbInvariant_iff]
      refine ⟨?_, rfl, mergeIncumbent_feasible (mergeIncumbent_feasible hInc hL.2.2) hR.2.2,
        fun x hx ↦ ?_⟩
      · intro n hn y hy
        have hnRaw := pruneNodes_sub hn
        simp only [List.mem_append, Option.mem_toList] at hnRaw
        rcases hnRaw with (hnl | hnr) | hnRest
        · exact (hL.1 n hnl).2.2 hParL y ((hL.1 n hnl).1 ▸ hy)
        · exact (hR.1 n hnr).2.2 hParR y ((hR.1 n hnr).1 ▸ hy)
        · exact hLb n (hRestMem n hnRest) y hy
      · rcases hCov x hx with ⟨xOld, hxOld, hxOldLe⟩ | ⟨n, hnMem, hnAdm⟩
        · obtain ⟨z1, hz1, hz1Le⟩ := mergeIncumbent_spec_left (cand := resL.2) hxOld
          obtain ⟨z2, hz2, hz2Le⟩ := mergeIncumbent_spec_left (cand := resR.2) hz1
          exact Or.inl ⟨z2, hz2, hz2Le.trans (hz1Le.trans hxOldLe)⟩
        · rcases hPart n hnMem with rfl | hnRest
          · rcases (prob4Feasible_partition P hIdx x).mp
                ((prob4Feasible_iff P _ x).mpr ⟨hx, hnAdm⟩) with hxL | hxR
            · cases hCL : resL.1 with
              | none => exact absurd ⟨x, hxL⟩ (hL.2.1 hCL)
              | some nc =>
                obtain ⟨hbox, _, hVal⟩ := hL.1 nc hCL
                exact pruneNodes_coverage hx (by simp)
                  (hbox ▸ ((prob4Feasible_iff _ _ _).mp hxL).2)
                  (fun y hy ↦ hVal hParL y (hbox ▸ hy))
            · cases hCR : resR.1 with
              | none => exact absurd ⟨x, hxR⟩ (hR.2.1 hCR)
              | some nc =>
                obtain ⟨hbox, _, hVal⟩ := hR.1 nc hCR
                exact pruneNodes_coverage hx (by simp)
                  (hbox ▸ ((prob4Feasible_iff _ _ _).mp hxR).2)
                  (fun y hy ↦ hVal hParR y (hbox ▸ hy))
          · exact pruneNodes_coverage hx (List.mem_append.mpr (Or.inr hnRest)) hnAdm
              (hLb n (hRestMem n hnRest))
    · rename_i hRel
      exact dropNode_invariant hLb hUb hInc hCov hRestMem hPart fun x hx hadm ↦
        hRel ⟨x, prob4Feasible_implies_prob4Relaxed ((prob4Feasible_iff _ _ _).mpr ⟨hx, hadm⟩)⟩
    · rename_i hLeaf
      have hLeafSpec := Classical.choose_spec (exists_isMinOn_prob4Feasible hLeaf)
      have hInc' := mergeIncumbent_feasible hInc fun y hy ↦
        (Option.some.inj hy) ▸ ((prob4Feasible_iff _ _ _).mp hLeafSpec.1).1
      rw [bnbInvariant_iff]
      refine ⟨fun n hn y hy ↦ hLb n (hRestMem n (pruneNodes_sub hn)) y hy, rfl, hInc',
        fun x hx ↦ ?_⟩
      rcases hCov x hx with ⟨xOld, hxOld, hxOldLe⟩ | ⟨n, hnMem, hnAdm⟩
      · obtain ⟨z, hz, hzLe⟩ := mergeIncumbent_spec_left
          (cand := some (Classical.choose (exists_isMinOn_prob4Feasible hLeaf))) hxOld
        exact Or.inl ⟨z, hz, hzLe.trans hxOldLe⟩
      · rcases hPart n hnMem with rfl | hnRest
        · obtain ⟨z, hz, hzLe⟩ := mergeIncumbent_spec_right (inc := F.incumbent)
            (y := Classical.choose (exists_isMinOn_prob4Feasible hLeaf)) rfl
          exact Or.inl ⟨z, hz,
            hzLe.trans (hLeafSpec.2 x ((prob4Feasible_iff _ _ _).mpr ⟨hx, hnAdm⟩))⟩
        · exact pruneNodes_coverage hx hnRest hnAdm (hLb n hnMem)
    · rename_i hLeaf
      exact dropNode_invariant hLb hUb hInc hCov hRestMem hPart fun x hx hadm ↦
        hLeaf ⟨x, (prob4Feasible_iff _ _ _).mpr ⟨hx, hadm⟩⟩

private lemma globalLowerBound_le_frontier {ιA ιI ιS ιT : Type*} {F : BnbFrontier ιA ιI ιS ιT}
    {L fl : ℝ} (hL : globalLowerBound F = some L) (hf : frontierLowerBound F = some fl) :
    L ≤ fl := by
  rw [globalLowerBound_def, hf] at hL
  cases hu : F.upperBound with
  | none => rw [hu] at hL; exact le_of_eq (Option.some.inj hL).symm
  | some ub => rw [hu] at hL; exact (Option.some.inj hL) ▸ min_le_left fl ub

/-- Validity of global lower and upper bounds under `BnbInvariant P F`. -/
theorem bnb_bounds_valid {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    (hInv : BnbInvariant P F) :
    (∀ L, globalLowerBound F = some L → ∀ x, Prob2Feasible P x → L ≤ prob2Obj x) ∧
    (∀ xBest, F.incumbent = some xBest →
      Prob2Feasible P xBest ∧ F.upperBound = some (prob2Obj xBest) ∧
      prob2OptVal P ≤ prob2Obj xBest) := by
  obtain ⟨hLb, hUb, hInc, hCov⟩ := (bnbInvariant_iff P F).mp hInv
  refine ⟨fun L hL x hx ↦ ?_, fun xBest hxBest ↦ ?_⟩
  · rcases hCov x hx with ⟨xBest, hxBest, hxBestLe⟩ | ⟨n, hnMem, hnAdm⟩
    · have hu : F.upperBound = some (prob2Obj xBest) := by rw [hUb, hxBest]; rfl
      rw [globalLowerBound_def] at hL
      cases hf : frontierLowerBound F with
      | none => rw [hf, hu] at hL; linarith [Option.some.inj hL]
      | some fl =>
        rw [hf, hu] at hL; exact ((Option.some.inj hL) ▸ min_le_right fl _).trans hxBestLe
    · cases hf : frontierLowerBound F with
      | none => rw [(frontierLowerBound_eq_none_iff F).mp hf] at hnMem; simp at hnMem
      | some fl =>
        exact (globalLowerBound_le_frontier hL hf).trans
          ((frontierLowerBound_le hf n hnMem).trans
            (hLb n hnMem x ((prob4Feasible_iff _ _ _).mpr ⟨hx, hnAdm⟩)))
  · have hxFeas := hInc xBest hxBest
    exact ⟨hxFeas, by rw [hUb, hxBest]; rfl, prob2OptVal_le_of_prob2Feasible hxFeas⟩

/-- Under `bnbStep P`, the global lower bound is non-decreasing and the incumbent upper bound is
non-increasing. -/
theorem bnb_bounds_monotone {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT] [Nonempty ιS]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    (hInv : BnbInvariant P F) :
    (∀ L_old L_new, globalLowerBound F = some L_old →
      globalLowerBound (bnbStep P F) = some L_new → L_old ≤ L_new) ∧
    (∀ U_old, F.upperBound = some U_old →
      ∃ U_new, (bnbStep P F).upperBound = some U_new ∧ U_new ≤ U_old) := by
  classical
  have hInv' := bnbInvariant_step hInv
  obtain ⟨_, hUb', hInc', _⟩ := (bnbInvariant_iff P _).mp hInv'
  have hValid := (bnb_bounds_valid hInv).1
  obtain ⟨hLb, hUb, hInc, hCov⟩ := (bnbInvariant_iff P F).mp hInv
  refine ⟨fun L_old L_new hOld hNew ↦ ?_, fun U_old hUold ↦ ?_⟩
  · have hNodesLe : ∀ n ∈ (bnbStep P F).active, L_old ≤ n.lb := by
      have hAllOld : ∀ n ∈ F.active, L_old ≤ n.lb := fun n hn ↦ by
        cases hf : frontierLowerBound F with
        | none => rw [(frontierLowerBound_eq_none_iff F).mp hf] at hn; simp at hn
        | some fl =>
          exact (globalLowerBound_le_frontier hOld hf).trans (frontierLowerBound_le hf n hn)
      dsimp only [bnbStep]
      cases hExt : extractMinNode F.active with
      | none => exact hAllOld
      | some p =>
        rcases p with ⟨nStar, rest⟩; dsimp only
        obtain ⟨hnStarMem, hRestMem, _, _, _⟩ := extractMinNode_spec F.active hExt (fun _ ↦ 0)
        split_ifs <;> try exact fun n hn ↦ hAllOld n (hRestMem n (pruneNodes_sub hn))
        intro n hn; have hnRaw := pruneNodes_sub hn
        simp only [List.mem_append, Option.mem_toList] at hnRaw
        rcases hnRaw with (hnl | hnr) | hnRest
        · exact (hAllOld nStar hnStarMem).trans ((evalChildNode_spec P nStar.lb _).1 n hnl).2.1
        · exact (hAllOld nStar hnStarMem).trans ((evalChildNode_spec P nStar.lb _).1 n hnr).2.1
        · exact hAllOld n (hRestMem n hnRest)
    have hUbLe : ∀ u', (bnbStep P F).upperBound = some u' → L_old ≤ u' := by
      intro u' hu'; rw [hUb'] at hu'
      obtain ⟨xBest', hxBest', hxEq⟩ := Option.mem_map.mp hu'
      rw [← hxEq]; exact hValid L_old hOld xBest' (hInc' xBest' hxBest')
    rw [globalLowerBound_def] at hNew
    cases hf' : frontierLowerBound (bnbStep P F) <;> cases hu' : (bnbStep P F).upperBound <;>
      rw [hf', hu'] at hNew
    · simp at hNew
    · exact (Option.some.inj hNew) ▸ hUbLe _ hu'
    · exact (Option.some.inj hNew) ▸ le_frontierLowerBound hNodesLe hf'
    · exact (Option.some.inj hNew) ▸ le_min (le_frontierLowerBound hNodesLe hf') (hUbLe _ hu')
  · rw [hUb] at hUold; obtain ⟨xOld, hxOld, _⟩ := Option.mem_map.mp hUold
    have hStepInc : ∃ xNew, (bnbStep P F).incumbent = some xNew ∧
        prob2Obj xNew ≤ prob2Obj xOld := by
      dsimp only [bnbStep]
      cases hExt : extractMinNode F.active with
      | none => exact ⟨xOld, hxOld, le_rfl⟩
      | some p =>
        rcases p with ⟨nStar, rest⟩; dsimp only
        split_ifs <;> try exact ⟨xOld, hxOld, le_rfl⟩
        · obtain ⟨z1, hz1, hz1Le⟩ := mergeIncumbent_spec_left
            (cand := (evalChildNode P nStar.lb _).2) hxOld
          obtain ⟨z2, hz2, hz2Le⟩ := mergeIncumbent_spec_left
            (cand := (evalChildNode P nStar.lb _).2) hz1
          exact ⟨z2, hz2, hz2Le.trans hz1Le⟩
        · rename_i hLeaf
          exact mergeIncumbent_spec_left
            (cand := some (Classical.choose (exists_isMinOn_prob4Feasible hLeaf))) hxOld
    obtain ⟨xNew, hxNew, hxNewLe⟩ := hStepInc
    refine ⟨prob2Obj xNew, ?_, by linarith⟩; rw [hUb', hxNew]; rfl

/-- Potential of a BnB node `2 ^ (freeCount + 1) - 1`. -/
def nodePotential {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (n : BnbNode ιS ιT) : ℕ :=
  2 ^ (n.box.freeCount + 1) - 1

/-- Potential of a BnB frontier `∑_{n ∈ active} (2 ^ (n.box.freeCount + 1) - 1)`. -/
def bnbPotential {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (F : BnbFrontier ιA ιI ιS ιT) : ℕ :=
  (F.active.map nodePotential).sum

private lemma one_le_nodePotential {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (n : BnbNode ιS ιT) :
    1 ≤ nodePotential n := by
  have : 2 ≤ 2 ^ (n.box.freeCount + 1) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [nodePotential]; omega

private lemma bnbPotential_step_lt {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) {F : BnbFrontier ιA ιI ιS ιT} (hne : F.active ≠ []) :
    bnbPotential (bnbStep P F) + 1 ≤ bnbPotential F := by
  classical
  dsimp only [bnbPotential, bnbStep]
  cases hExt : extractMinNode F.active with
  | none => exact absurd ((extractMinNode_eq_none_iff F.active).mp hExt) hne
  | some p =>
    rcases p with ⟨nStar, rest⟩; dsimp only
    have hSum := (extractMinNode_spec F.active hExt nodePotential).2.2.2.2
    have hOne := one_le_nodePotential nStar
    split_ifs with hFree
    · rename_i hRel; dsimp only
      set xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible hRel)
      set idx := selectBranchIdx nStar.box hFree xRel.b (roundModeSelection xRel.b)
      have hIdx : nStar.box idx = none := (BnbBox.mem_freeVars_iff nStar.box idx).mp
        (selectBranchIdx_mem_freeVars nStar.box hFree xRel.b _)
      have hPrune := pruneNodes_sum_le
        ((mergeIncumbent (mergeIncumbent F.incumbent
          (evalChildNode P nStar.lb (nStar.box.fix idx false)).2)
          (evalChildNode P nStar.lb (nStar.box.fix idx true)).2).map prob2Obj)
        ((evalChildNode P nStar.lb (nStar.box.fix idx false)).1.toList ++
          (evalChildNode P nStar.lb (nStar.box.fix idx true)).1.toList ++ rest)
        nodePotential
      have hChildBound : ∀ val : Bool,
          ((evalChildNode P nStar.lb (nStar.box.fix idx val)).1.toList.map nodePotential).sum ≤
            2 ^ nStar.box.freeCount - 1 := fun val ↦ by
        have hfc := freeCount_fix_lt hIdx val
        cases hc : (evalChildNode P nStar.lb (nStar.box.fix idx val)).1 with
        | none => simp
        | some nc =>
          have hbox := ((evalChildNode_spec P nStar.lb (nStar.box.fix idx val)).1 nc hc).1
          simp only [Option.toList_some, List.map_singleton, List.sum_singleton, nodePotential,
            hbox, hfc]; exact le_rfl
      have hNodeSplit : nodePotential nStar = 2 * (2 ^ nStar.box.freeCount - 1) + 1 := by
        have : 1 ≤ 2 ^ nStar.box.freeCount := Nat.one_le_pow _ _ (by decide)
        dsimp only [nodePotential]; rw [Nat.pow_succ']; omega
      have hL := hChildBound false; have hR := hChildBound true
      simp only [List.map_append, List.sum_append] at hPrune; omega
    all_goals
      dsimp only
      refine Nat.le_trans (Nat.add_le_add_right (pruneNodes_sum_le _ rest nodePotential) 1) ?_
      omega

/-- Finite termination of Algorithm 1: starting from `bnbInit P`, the active frontier becomes empty
within at most `2 ^ (|ιS| * (|ιT| + 1) + 1) - 1` iterations. -/
theorem bnb_finite_termination {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) :
    let N := 2 ^ (Fintype.card ιS * (Fintype.card ιT + 1) + 1) - 1
    ((bnbStep P)^[N] (bnbInit P)).active = [] ∧
    ∀ m, ((bnbStep P)^[m] (bnbInit P)).active = [] ∨
      bnbPotential ((bnbStep P)^[m] (bnbInit P)) + m ≤ N := by
  classical
  intro N
  have hInitLe : bnbPotential (bnbInit P) ≤ N := by
    dsimp only [bnbInit, bnbPotential]; split_ifs <;> simp [nodePotential, BnbBox.freeCount_root, N]
  have hStepInv : ∀ m, ((bnbStep P)^[m] (bnbInit P)).active = [] ∨
      bnbPotential ((bnbStep P)^[m] (bnbInit P)) + m ≤ N := by
    intro m; induction m with
    | zero => simpa using Or.inr hInitLe
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hEmpty | hPot
      · left; dsimp only [bnbStep]; rw [(extractMinNode_eq_none_iff _).mpr hEmpty]; exact hEmpty
      · by_cases hne : ((bnbStep P)^[m] (bnbInit P)).active = []
        · left; dsimp only [bnbStep]; rw [(extractMinNode_eq_none_iff _).mpr hne]; exact hne
        · right; have hDec := bnbPotential_step_lt P hne; omega
  refine ⟨?_, hStepInv⟩
  rcases hStepInv N with hEmpty | hPot
  · exact hEmpty
  · cases hList : ((bnbStep P)^[N] (bnbInit P)).active with
    | nil => rfl
    | cons a _ =>
      have h1 := one_le_nodePotential a
      simp only [bnbPotential, hList, List.map_cons, List.sum_cons] at hPot; omega

/-- `ε`-optimality of Algorithm 1: whenever `(U - L) / L ≤ ε` with `0 < L`, the incumbent
`xBest` is `(prob2)`-feasible and `(1 + ε)`-optimal over all `(prob2)`-feasible solutions. -/
theorem bnb_eps_optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    {xBest : LiftedAllocation ιA ιI ιS ιT} {L ε : ℝ}
    (hInv : BnbInvariant P F) (hInc : F.incumbent = some xBest)
    (hL : globalLowerBound F = some L) (hLPos : 0 < L)
    (hGap : (prob2Obj xBest - L) / L ≤ ε) :
    Prob2Feasible P xBest ∧ ∀ x, Prob2Feasible P x → prob2Obj xBest ≤ (1 + ε) * prob2Obj x := by
  have hValid := bnb_bounds_valid hInv
  have hxBest := hValid.2 xBest hInc
  have hEpsNonneg : 0 ≤ ε := le_trans
    (div_nonneg (sub_nonneg.mpr (hValid.1 L hL xBest hxBest.1)) (le_of_lt hLPos)) hGap
  have hBestLe : prob2Obj xBest ≤ (1 + ε) * L := by linarith [(div_le_iff₀ hLPos).mp hGap]
  exact ⟨hxBest.1, fun x hx ↦ hBestLe.trans (mul_le_mul_of_nonneg_left
    (hValid.1 L hL x hx) (by linarith))⟩

/-- Exact global optimality when the BnB active frontier empties on a feasible problem (`ε = 0`). -/
theorem bnb_exact_optimal_of_active_empty {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {F : BnbFrontier ιA ιI ιS ιT}
    (hInv : BnbInvariant P F) (hEmpty : F.active = []) (hFeas : ∃ x, Prob2Feasible P x) :
    ∃ xOpt, F.incumbent = some xOpt ∧ Prob2Feasible P xOpt ∧
      ∀ x, Prob2Feasible P x → prob2Obj xOpt ≤ prob2Obj x := by
  obtain ⟨_, _, hInc, hCov⟩ := (bnbInvariant_iff P F).mp hInv
  obtain ⟨x0, hx0⟩ := hFeas
  rcases hCov x0 hx0 with ⟨xOpt, hxOpt, _⟩ | ⟨n, hn, _⟩
  · refine ⟨xOpt, hxOpt, hInc xOpt hxOpt, fun x hx ↦ ?_⟩
    rcases hCov x hx with ⟨x', hx', hx'Le⟩ | ⟨n, hn, _⟩
    · rw [hxOpt] at hx'; rw [Option.some.inj hx']; exact hx'Le
    · simp [hEmpty] at hn
  · simp [hEmpty] at hn

/-! ## Algorithm 1 Line 9 Compiled-Source Erratum Witness -/

/-- Concrete compiled-source erratum counterexample for Algorithm 1 Line 9
(`Large_IRS_SWIPT.tex:495`) on `rankTwoRelaxedProb`:
- Root initialization `F := bnbInit rankTwoRelaxedProb` produces lower bound
  `frontierLowerBound F = some 1` (`F_L = 1`) and upper bound `F.upperBound = some 4` (`F_U = 4`),
  with exact optimum `prob2OptVal rankTwoRelaxedProb = 4`.
- Applying the literal printed Line 9 swap `L := F_U = 4`, `U := F_L = 1` yields `U < L` and
  violates `L ≤ prob2OptVal rankTwoRelaxedProb ≤ U`. -/
theorem alg1_line9_swap_counterexample :
    let P := rankTwoRelaxedProb
    let F := bnbInit P
    frontierLowerBound F = some 1 ∧
    globalLowerBound F = some 1 ∧
    F.upperBound = some 4 ∧
    prob2OptVal P = 4 ∧
    (∀ x, Prob2Feasible P x → 4 ≤ prob2Obj x) ∧
    (let F_L : ℝ := 1
     let F_U : ℝ := 4
     let L := F_U
     let U := F_L
     F_L < F_U ∧ U < L ∧ ¬ (L ≤ prob2OptVal P ∧ prob2OptVal P ≤ U)) := by
  classical
  set P := rankTwoRelaxedProb
  obtain ⟨hWP, _, hRelAlloc, hObj1, hMinRel, _⟩ := rankTwoRelaxedProb_spec
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he0_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have hI_none : ∀ s, P.hI 0 s none = 0 := fun s ↦ by
    simp only [P, rankTwoRelaxedProb_def, extChannel_none]
  have hI0 : P.hI 0 0 (some 0) = e₀ := by
    simp only [P, rankTwoRelaxedProb_def, extChannel_some, ↓reduceIte]; rfl
  have hI1 : P.hI 0 1 (some 0) = e₁ := by
    simp only [P, rankTwoRelaxedProb_def, extChannel_some,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rfl
  have heffNorm : ∀ b : Fin 2 → Option (Fin 1) → ℝ,
      (∀ t : Option (Fin 1), Optimization.IsSos1 (fun s ↦ b s t)) →
      ‖effectiveChannel (P.hI 0) b‖ = 1 := by
    intro b hSos
    obtain ⟨s₀, hs₀, _⟩ := (hSos (some 0)).existsUnique_eq_one
    have hEq : effectiveChannel (P.hI 0) b = P.hI 0 s₀ (some 0) := by
      rw [effectiveChannel_def, Fin.sum_univ_two]
      simp_rw [option_fin1_sum, hI_none, smul_zero, zero_add]
      rcases (by fin_cases s₀ <;> simp : s₀ = 0 ∨ s₀ = 1) with rfl | rfl
      · have hz := (hSos (some 0)).eq_zero_of_ne hs₀ (by decide : (1 : Fin 2) ≠ 0)
        simp [hs₀, hz]
      · have hz := (hSos (some 0)).eq_zero_of_ne hs₀ (by decide : (0 : Fin 2) ≠ 1)
        simp [hs₀, hz]
    rw [hEq]
    rcases (by fin_cases s₀ <;> simp : s₀ = 0 ∨ s₀ = 1) with rfl | rfl
    · rw [hI0]; exact he0_norm
    · rw [hI1]; exact he1_norm
  have hLower2 : ∀ x, Prob2Feasible P x → 4 ≤ prob2Obj x := by
    intro x hx
    obtain ⟨w, _, h1, hObj⟩ := prob2_to_prob1 hWP hx
    rw [prob1Feasible_iff] at h1
    have hSinr := h1.1 0
    rw [irSinr_def] at hSinr
    set h := effectiveChannel (P.hI 0) x.b
    have hq0 : 0 ≤ (quadForm h h x.V).re := quadForm_self_re_nonneg h h1.2.2.1
    have hden : 0 < (∑ r ∈ Finset.univ.erase (0 : Fin 1), ‖inner ℂ h (w r)‖ ^ 2) +
        (quadForm h h x.V).re + P.noiseVar 0 := by
      rw [fin1_erase_sum, zero_add]; simp only [P, rankTwoRelaxedProb_def]; linarith
    have hSinr' := (le_div_iff₀ hden).mp hSinr
    rw [fin1_erase_sum, zero_add] at hSinr'
    have hcs_sq : ‖inner ℂ h (w 0)‖ ^ 2 ≤ (‖h‖ * ‖w 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm h (w 0)) 2
    rw [heffNorm x.b h1.2.2.2, one_mul] at hcs_sq
    have hVtr : 0 ≤ (x.V.trace).re := trace_re_nonneg_of_posSemidef h1.2.2.1
    have hp1 : 1 ≤ prob1Obj w x.V := by
      rw [prob1Obj_def, Fin.sum_univ_one]
      simp only [P, rankTwoRelaxedProb_def] at hSinr'; linarith
    rw [hObj, Fintype.card_fin]; norm_num at *; linarith
  have hWitness : ∀ bTilde : Fin 2 → Option (Fin 1) → ℝ,
      ∃ xWit, Prob2Feasible P xWit ∧ xWit.b = roundModeSelection bTilde ∧ prob2Obj xWit = 4 := by
    intro bTilde
    set bBar := roundModeSelection bTilde
    set s₀ := roundTileMode bTilde (some 0)
    let w₀ : EuclideanSpace ℂ (Fin 2) := if s₀ = 0 then e₀ else e₁
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ w₀
    have hw₀_norm : ‖w₀‖ ^ 2 = 1 := by
      dsimp only [w₀]; split_ifs <;> [rw [he0_norm]; rw [he1_norm]] <;> norm_num
    have heff : effectiveChannel (P.hI 0) bBar = w₀ := by
      rw [effectiveChannel_def, Fin.sum_univ_two]
      simp_rw [option_fin1_sum, hI_none, smul_zero, zero_add]
      by_cases hs0 : s₀ = 0
      · have hb0 : bBar 0 (some 0) = 1 := by simp [bBar, s₀, hs0]
        have hb1 : bBar 1 (some 0) = 0 := by simp [bBar, s₀, hs0]
        rw [hb0, hb1, hI0, hI1]; simp [w₀, hs0]
      · have hs1 : s₀ = 1 := by omega
        have hb0 : bBar 0 (some 0) = 0 := by simp [bBar, s₀, hs1]
        have hb1 : bBar 1 (some 0) = 1 := by simp [bBar, s₀, hs1]
        rw [hb0, hb1, hI0, hI1]; simp [w₀, hs0]
    have hEI : P.hE 0 = P.hI 0 := by simp only [P, rankTwoRelaxedProb_def]
    have hInner : inner ℂ w₀ w₀ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [w₀]; split_ifs <;> simp [e₀, e₁, dotProduct, Fin.sum_univ_two]
    have h1 : Prob1Feasible P w 0 bBar := by
      rw [prob1Feasible_iff]
      refine ⟨fun k ↦ ?_, fun j ↦ ?_, Matrix.PosSemidef.zero, roundModeSelection_isSos1 bTilde⟩
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [irSinr_def, fin1_erase_sum, zero_add, heff, quadForm_def, Matrix.zero_mulVec,
          dotProduct_zero, Complex.zero_re, zero_add]
        simp only [w, P, rankTwoRelaxedProb_def]; rw [hInner]; norm_num
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        have hEr : erReceivedPower P w 0 bBar 0 = 1 := by
          rw [erReceivedPower_def, Fin.sum_univ_one, hEI, heff, quadForm_def, Matrix.zero_mulVec,
            dotProduct_zero, Complex.zero_re, add_zero]
          dsimp only [w]; rw [hInner]; norm_num
        rw [hEr]; simp only [P, rankTwoRelaxedProb_def]
        exact (EhCircuit.harvestedPower_strictMono ⟨2, 1, 0⟩
          (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).le
    have h1Obj : prob1Obj w 0 = 1 := by
      rw [prob1Obj_def, Fin.sum_univ_one, Matrix.trace_zero, Complex.zero_re, add_zero, hw₀_norm]
    have hBox := (prob1BoxFeasible_iff P w 0 bBar).mp
      (prob1BoxFeasible_of_prob1Obj_le h1 (by simp only [P, rankTwoRelaxedProb_def]; linarith))
    obtain ⟨h2, hObj2⟩ := prob1_to_prob2 hWP h1 hBox.2.1 hBox.2.2
    rw [h1Obj, Fintype.card_fin] at hObj2; norm_num at hObj2
    exact ⟨liftPolicy w 0 bBar, h2, funext fun _ ↦ funext fun _ ↦ liftPolicy_b _ _ _ _ _, hObj2⟩
  have hRoot : ∃ x, Prob4RelaxedFeasible P BnbBox.root x :=
    ⟨rankTwoRelaxedAlloc, (prob4RelaxedFeasible_root_iff P _).mpr hRelAlloc⟩
  have hInitEq : bnbInit P =
      let xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible hRoot)
      let inc := roundedCandidate P xRel.b
      ⟨[⟨BnbBox.root, prob2Obj xRel⟩], inc, inc.map prob2Obj⟩ := by
    dsimp only [bnbInit]; simp only [hRoot, ↓reduceDIte]
  set xRel := Classical.choose (exists_isMinOn_prob4RelaxedFeasible hRoot)
  have hRelSpec := Classical.choose_spec (exists_isMinOn_prob4RelaxedFeasible hRoot)
  have hRelObj : prob2Obj xRel = 1 := le_antisymm
    (hObj1 ▸ hRelSpec.2 rankTwoRelaxedAlloc ((prob4RelaxedFeasible_root_iff P _).mpr hRelAlloc))
    (hObj1 ▸ hMinRel xRel ((prob4RelaxedFeasible_root_iff P _).mp hRelSpec.1))
  obtain ⟨xWit, hxWit2, hxWitB, hxWitObj⟩ := hWitness xRel.b
  have hCand : (roundedCandidate P xRel.b).map prob2Obj = some 4 := by
    have hEx : ∃ y, Prob3Feasible P y ∧ y.b = roundModeSelection xRel.b :=
      ⟨xWit, ((prob2Feasible_iff P _).mp hxWit2).1, hxWitB⟩
    cases hRC : roundedCandidate P xRel.b with
    | none => exact absurd ((roundedCandidate_spec P xRel.b).1.mp hRC) (not_not.mpr hEx)
    | some xBest =>
      obtain ⟨_, hxBest2, _, hxBestMin⟩ := (roundedCandidate_spec P xRel.b).2 xBest hRC
      have hxBestObj : prob2Obj xBest = 4 := le_antisymm
        (hxWitObj ▸ hxBestMin xWit ((prob2Feasible_iff P _).mp hxWit2).1 hxWitB)
        (hLower2 xBest hxBest2)
      simp [hxBestObj]
  have hFL : frontierLowerBound (bnbInit P) = some 1 := by
    cases hfl : frontierLowerBound (bnbInit P) with
    | none =>
      have hEmp := (frontierLowerBound_eq_none_iff (bnbInit P)).mp hfl
      rw [hInitEq] at hEmp; simp at hEmp
    | some m =>
      have h1 : m ≤ 1 := hRelObj ▸ frontierLowerBound_le hfl ⟨BnbBox.root, prob2Obj xRel⟩
        (by rw [hInitEq]; simp)
      have h2 : 1 ≤ m := le_frontierLowerBound (fun n hn ↦ by
        rw [hInitEq, List.mem_singleton] at hn; simp [hn, hRelObj]) hfl
      rw [show m = 1 by linarith]
  have hFU : (bnbInit P).upperBound = some 4 := by rw [hInitEq]; exact hCand
  have hGL : globalLowerBound (bnbInit P) = some 1 := by
    rw [globalLowerBound_def, hFL, hFU]; norm_num
  have hOpt : prob2OptVal P = 4 := by
    obtain ⟨x0, hx02, _, hx0Obj⟩ := hWitness (fun _ _ ↦ 1)
    refine le_antisymm (hx0Obj ▸ prob2OptVal_le_of_prob2Feasible hx02) ?_
    rw [prob2OptVal_def]
    exact le_csInf ⟨4, x0, hx02, hx0Obj⟩ fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hLower2 y hy
  refine ⟨hFL, hGL, hFU, hOpt, hLower2, by norm_num, by norm_num, ?_⟩
  intro ⟨hL, _⟩; linarith

end Papers.arxiv_2104_03346
