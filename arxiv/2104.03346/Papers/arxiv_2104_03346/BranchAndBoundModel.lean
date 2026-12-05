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

public import Papers.arxiv_2104_03346.PenaltyMethod
public import Papers.arxiv_2104_03346.RankOneSDR

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound Rounding, Partitioning, Subproblem `(prob4)`, and Frontier API

Formalization of Section IV-B (`Large_IRS_SWIPT.tex:420-480`, Eqs. (29)–(31)) of *Optimal Resource
Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization Framework*
(`arXiv:2104.03346v1`) under standard Lean axioms:

- **Optimal value and rounding rule** (`(rounding)`, Eq. (29)): `prob2OptVal`,
  `prob2OptVal_le_of_prob2Feasible`, `roundTileMode`, `le_roundTileMode`, `roundModeSelection`,
  `roundModeSelection_isSos1`, `roundModeSelection_eq_self_of_isSos1`,
  `prob2Feasible_of_prob3Feasible_of_eq_roundModeSelection`, and `round_upper_bound`.
- **Subproblems `(prob4)` and partitioning `(partition)`** (Eqs. (30)–(31)):
  `admits_root_iff`, `Prob4Feasible`, `Prob4RelaxedFeasible`, `prob4Feasible_partition`,
  `prob4Feasible_partition_disjoint`, `prob4Relaxed_mono_fix`, `prob4Feasible_mono_fix`,
  `freeVars_fix`, `freeCount_fix_lt`, `admits_isBinary_of_freeCount_zero`, `branchGap`,
  `selectBranchIdx`, and compiled-source erratum witness `c4Bar_printed_omission_witness`.
- **Compactness and attainment**: `isClosed_admits`, `isCompact_prob4Feasible`,
  `isCompact_prob4RelaxedFeasible`, `exists_isMinOn_prob4Feasible`,
  `exists_isMinOn_prob4RelaxedFeasible`, and `exists_isMinOn_prob3_fixed_b`.
- **Frontier bounds, invariant, and optimal rounded candidate**: `frontierLowerBound`,
  `globalLowerBound`, `BnbInvariant`, `roundedCandidate`, `roundedCandidate_spec`, and
  `roundedCandidate_sdr_bridge`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Section IV-B.1: Optimal Value and Rounding Rule `(rounding)` (Eq. (29)) -/

/-- Optimal value `F* = inf { prob2Obj x | Prob2Feasible P x }` of `(prob2)`. -/
noncomputable def prob2OptVal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) : ℝ :=
  sInf (prob2Obj '' {y | Prob2Feasible P y})

lemma prob2OptVal_def {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) :
    prob2OptVal P = sInf (prob2Obj '' {y | Prob2Feasible P y}) := by rfl

lemma prob2Feasible_implies_prob3Relaxed {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob2Feasible P x) : Prob3RelaxedFeasible P x :=
  ((prob3Feasible_iff P x).mp ((prob2Feasible_iff P x).mp hx).1).1

/-- Any `(prob2)`-feasible allocation provides an upper bound on `prob2OptVal P`. -/
theorem prob2OptVal_le_of_prob2Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob2Feasible P x) : prob2OptVal P ≤ prob2Obj x := by
  rw [prob2OptVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, hy, hEq⟩ ↦
    hEq ▸ prob2Obj_nonneg (prob2Feasible_implies_prob3Relaxed hy)⟩ ⟨x, hx, rfl⟩

/-- Rounding index `s† = arg max_{s ∈ S} b_{s,t}` in `(rounding)` (Eq. (29)). -/
noncomputable def roundTileMode {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS]
    (b : ιS → Option ιT → ℝ) (t : Option ιT) : ιS :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset ιS) (fun s ↦ b s t) Finset.univ_nonempty)

/-- `roundTileMode b t` maximizes `s ↦ b s t` over `ιS`. -/
theorem le_roundTileMode {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS]
    (b : ιS → Option ιT → ℝ) (s : ιS) (t : Option ιT) : b s t ≤ b (roundTileMode b t) t :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset ιS)
    (fun s ↦ b s t) Finset.univ_nonempty)).2 s (Finset.mem_univ s)

/-- Rounded binary transmission-mode matrix `b̄_{s,t}` setting `s†` to `1` and others to `0`. -/
noncomputable def roundModeSelection {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS] [DecidableEq ιS]
    (b : ιS → Option ιT → ℝ) : ιS → Option ιT → ℝ :=
  fun s t ↦ if s = roundTileMode b t then 1 else 0

lemma roundModeSelection_def {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS] [DecidableEq ιS]
    (b : ιS → Option ιT → ℝ) :
    roundModeSelection b = fun s t ↦ if s = roundTileMode b t then 1 else 0 := by rfl

@[simp]
lemma roundModeSelection_apply {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS] [DecidableEq ιS]
    (b : ιS → Option ιT → ℝ) (s : ιS) (t : Option ιT) :
    roundModeSelection b s t = if s = roundTileMode b t then 1 else 0 := by rfl

/-- The rounded selection `roundModeSelection b` satisfies `C4` (binary) and `C5` (SOS1). -/
theorem roundModeSelection_isSos1 {ιS ιT : Type*} [Fintype ιS] [Nonempty ιS] [DecidableEq ιS]
    (b : ιS → Option ιT → ℝ) (t : Option ιT) :
    Optimization.IsSos1 (fun s ↦ roundModeSelection b s t) := by
  rw [roundModeSelection_def]; exact Optimization.isSos1_single (roundTileMode b t)

/-- If `b` is already SOS1 at every tile, rounding returns `b` unchanged. -/
theorem roundModeSelection_eq_self_of_isSos1 {ιS ιT : Type*}
    [Fintype ιS] [Nonempty ιS] [DecidableEq ιS]
    {b : ιS → Option ιT → ℝ} (hb : ∀ t, Optimization.IsSos1 (fun s ↦ b s t)) :
    roundModeSelection b = b := by
  ext s t
  have ht := hb t
  obtain ⟨s₀, hs₀, huniq⟩ := ht.existsUnique_eq_one
  have hge : 1 ≤ b (roundTileMode b t) t := hs₀ ▸ le_roundTileMode b s₀ t
  have hstar : roundTileMode b t = s₀ := huniq _ (le_antisymm (ht.le_one _) hge)
  rw [roundModeSelection_apply, hstar]
  split_ifs with h
  · rw [h, hs₀]
  · exact (ht.eq_zero_of_ne hs₀ h).symm

/-- Any `(prob3)`-feasible allocation whose mode vector equals `roundModeSelection b̃` is
`(prob2)`-feasible. -/
theorem prob2Feasible_of_prob3Feasible_of_eq_roundModeSelection {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    {bTilde : ιS → Option ιT → ℝ} (hx : Prob3Feasible P x)
    (hb : x.b = roundModeSelection bTilde) : Prob2Feasible P x := by
  rw [prob2Feasible_iff]
  refine ⟨hx, fun s t ↦ ?_⟩
  rw [hb]; exact ((Optimization.isSos1_iff _).mp (roundModeSelection_isSos1 bTilde t)).1 s

/-- Every `(prob3)`-feasible point obtained by fixing `x.b = roundModeSelection b̃` yields a valid
upper bound `prob2OptVal P ≤ prob2Obj x` on the global optimum of `(prob2)`. -/
theorem round_upper_bound {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    {bTilde : ιS → Option ιT → ℝ} (hx : Prob3Feasible P x)
    (hb : x.b = roundModeSelection bTilde) :
    Prob2Feasible P x ∧ prob2OptVal P ≤ prob2Obj x :=
  let hx2 := prob2Feasible_of_prob3Feasible_of_eq_roundModeSelection hx hb
  ⟨hx2, prob2OptVal_le_of_prob2Feasible hx2⟩

/-! ## Section IV-B.2: Subproblems `(prob4)` and Partitioning `(partition)` (Eqs. (30)–(31)) -/

/-- Characterization of root-box admissibility. -/
theorem admits_root_iff {ιS ιT : Type*} (b : ιS → Option ιT → ℝ) :
    (BnbBox.root : BnbBox ιS ιT).Admits b ↔ ∀ s t, 0 ≤ b s t ∧ b s t ≤ 1 := by
  simp [BnbBox.admits_iff, BnbBox.root_apply, Prod.forall]

/-- Feasibility predicate for subproblem `(prob4)` (`P_0` / `P_1`, Eq. (31)) on box `B`. -/
def Prob4Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT)
    (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  Prob2Feasible P x ∧ B.Admits x.b

lemma prob4Feasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT)
    (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob4Feasible P B x ↔ Prob2Feasible P x ∧ B.Admits x.b := by rfl

/-- Feasibility predicate for the continuous rank-relaxed subproblem `(prob4)` on box `B`. -/
def Prob4RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT)
    (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  Prob3RelaxedFeasible P x ∧ B.Admits x.b

lemma prob4RelaxedFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT)
    (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob4RelaxedFeasible P B x ↔ Prob3RelaxedFeasible P x ∧ B.Admits x.b := by rfl

lemma prob4Feasible_implies_prob4Relaxed {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {B : BnbBox ιS ιT}
    {x : LiftedAllocation ιA ιI ιS ιT} (hx : Prob4Feasible P B x) :
    Prob4RelaxedFeasible P B x := ⟨prob2Feasible_implies_prob3Relaxed hx.1, hx.2⟩

lemma prob4Feasible_root_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob4Feasible P BnbBox.root x ↔ Prob2Feasible P x := by
  rw [prob4Feasible_iff, admits_root_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ((prob3RelaxedFeasible_iff P x).mp
    (prob2Feasible_implies_prob3Relaxed h)).2.2.2.2.1⟩⟩

lemma prob4RelaxedFeasible_root_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob4RelaxedFeasible P BnbBox.root x ↔ Prob3RelaxedFeasible P x := by
  rw [prob4RelaxedFeasible_iff, admits_root_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ((prob3RelaxedFeasible_iff P x).mp h).2.2.2.2.1⟩⟩

private lemma admits_mono_fix {ιS ιT : Type*} [DecidableEq ιS] [DecidableEq ιT]
    {B : BnbBox ιS ιT} {idx : ιS × Option ιT} {val : Bool} {b : ιS → Option ιT → ℝ}
    (hidx : B idx = none) (hfix : (B.fix idx val).Admits b) : B.Admits b := by
  rw [BnbBox.admits_iff]
  intro p; by_cases hp : p = idx
  · subst hp; rw [hidx]; exact hfix.bounds p.1 p.2
  · have hEq : B.fix idx val p = B p := by simp [hp]
    have hp' := (BnbBox.admits_iff _ _).mp hfix p; rwa [hEq] at hp'

/-- Fixing an unfixed variable tightens the relaxed `(prob4)` feasible region. -/
theorem prob4Relaxed_mono_fix {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {B : BnbBox ιS ιT} {idx : ιS × Option ιT} {val : Bool}
    {x : LiftedAllocation ιA ιI ιS ιT} (hidx : B idx = none)
    (hx : Prob4RelaxedFeasible P (B.fix idx val) x) : Prob4RelaxedFeasible P B x :=
  ⟨hx.1, admits_mono_fix hidx hx.2⟩

/-- Fixing an unfixed variable tightens the exact `(prob4)` feasible region. -/
theorem prob4Feasible_mono_fix {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {B : BnbBox ιS ιT} {idx : ιS × Option ιT} {val : Bool}
    {x : LiftedAllocation ιA ιI ιS ιT} (hidx : B idx = none)
    (hx : Prob4Feasible P (B.fix idx val) x) : Prob4Feasible P B x :=
  ⟨hx.1, admits_mono_fix hidx hx.2⟩

/-- Partitioning on any unfixed coordinate `idx` (`B idx = none`) splits `(prob4)` into two
disjoint child subproblems `P_0` and `P_1`. -/
theorem prob4Feasible_partition {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) {B : BnbBox ιS ιT}
    {idx : ιS × Option ιT} (hidx : B idx = none) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob4Feasible P B x ↔
      Prob4Feasible P (B.fix idx false) x ∨ Prob4Feasible P (B.fix idx true) x := by
  constructor
  · intro hx
    rcases (Optimization.isBinary_iff _).mp (((prob2Feasible_iff P x).mp hx.1).2 idx.1 idx.2) with
      h0 | h1
    · left; refine ⟨hx.1, (BnbBox.admits_iff _ _).mpr fun p ↦ ?_⟩
      by_cases hp : p = idx
      · subst hp; simpa using h0
      · simpa [hp] using (BnbBox.admits_iff _ _).mp hx.2 p
    · right; refine ⟨hx.1, (BnbBox.admits_iff _ _).mpr fun p ↦ ?_⟩
      by_cases hp : p = idx
      · subst hp; simpa using h1
      · simpa [hp] using (BnbBox.admits_iff _ _).mp hx.2 p
  · rintro (h | h) <;> exact prob4Feasible_mono_fix hidx h

/-- The two child subproblems `P_0` and `P_1` are mutually disjoint. -/
theorem prob4Feasible_partition_disjoint {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [DecidableEq ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT)
    (idx : ιS × Option ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    ¬ (Prob4Feasible P (B.fix idx false) x ∧ Prob4Feasible P (B.fix idx true) x) := by
  rintro ⟨h0, h1⟩
  have hz : x.b idx.1 idx.2 = 0 := by simpa using (BnbBox.admits_iff _ _).mp h0.2 idx
  have ho : x.b idx.1 idx.2 = 1 := by simpa using (BnbBox.admits_iff _ _).mp h1.2 idx
  linarith

lemma freeVars_fix {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] [DecidableEq ιS] [DecidableEq ιT]
    (B : BnbBox ιS ιT) (idx : ιS × Option ιT) (val : Bool) :
    (B.fix idx val).freeVars = B.freeVars.erase idx := by
  ext p; simp only [BnbBox.mem_freeVars_iff, BnbBox.fix_apply, Finset.mem_erase]
  split_ifs with h
  · simp [h]
  · exact ⟨fun hb ↦ ⟨h, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩

/-- Fixing an unfixed coordinate strictly reduces `freeCount` by exactly `1`. -/
theorem freeCount_fix_lt {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    [DecidableEq ιS] [DecidableEq ιT]
    {B : BnbBox ιS ιT} {idx : ιS × Option ιT} (hidx : B idx = none) (val : Bool) :
    (B.fix idx val).freeCount + 1 = B.freeCount := by
  rw [BnbBox.freeCount_def, BnbBox.freeCount_def, freeVars_fix]
  exact Finset.card_erase_add_one ((BnbBox.mem_freeVars_iff B idx).mpr hidx)

/-- When `B.freeCount = 0`, every box-admissible allocation is binary everywhere. -/
theorem admits_isBinary_of_freeCount_zero {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    {B : BnbBox ιS ιT} {b : ιS → Option ιT → ℝ}
    (hZero : B.freeCount = 0) (hB : B.Admits b) (s : ιS) (t : Option ιT) :
    Optimization.IsBinary (b s t) := by
  have hNotNone : B (s, t) ≠ none := by
    rw [BnbBox.freeCount_def] at hZero
    have hNotMem : (s, t) ∉ B.freeVars := by simp [Finset.card_eq_zero.mp hZero]
    simpa [BnbBox.mem_freeVars_iff] using hNotMem
  have hp := (BnbBox.admits_iff B b).mp hB (s, t)
  cases h : B (s, t) with
  | none => exact absurd h hNotNone
  | some v => cases v <;> simp only [h] at hp <;> rw [hp] <;>
      first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one

/-- Branching discrepancy `|b̃_{s,t} - b̄_{s,t}|` in `(partition)` (Eq. (30)). -/
def branchGap {ιS ιT : Type*} (bTilde bBar : ιS → Option ιT → ℝ)
    (idx : ιS × Option ιT) : ℝ := |bTilde idx.1 idx.2 - bBar idx.1 idx.2|

lemma branchGap_def {ιS ιT : Type*} (bTilde bBar : ιS → Option ιT → ℝ)
    (idx : ιS × Option ιT) :
    branchGap bTilde bBar idx = |bTilde idx.1 idx.2 - bBar idx.1 idx.2| := by rfl

@[simp] lemma branchGap_apply {ιS ιT : Type*} (bTilde bBar : ιS → Option ιT → ℝ)
    (idx : ιS × Option ιT) :
    branchGap bTilde bBar idx = |bTilde idx.1 idx.2 - bBar idx.1 idx.2| := by rfl

/-- Selected branching index `(s*, t*) = arg max_{(s,t) ∈ freeVars} |b̃_{s,t} - b̄_{s,t}|`
in `(partition)` (Eq. (30)). -/
noncomputable def selectBranchIdx {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (B : BnbBox ιS ιT) (hFree : B.freeVars.Nonempty)
    (bTilde bBar : ιS → Option ιT → ℝ) : ιS × Option ιT :=
  Classical.choose (Finset.exists_max_image B.freeVars (branchGap bTilde bBar) hFree)

theorem selectBranchIdx_mem_freeVars {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (B : BnbBox ιS ιT) (hFree : B.freeVars.Nonempty) (bTilde bBar : ιS → Option ιT → ℝ) :
    selectBranchIdx B hFree bTilde bBar ∈ B.freeVars :=
  (Classical.choose_spec
    (Finset.exists_max_image B.freeVars (branchGap bTilde bBar) hFree)).1

theorem branchGap_le_selectBranchIdx {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (B : BnbBox ιS ιT) (hFree : B.freeVars.Nonempty) (bTilde bBar : ιS → Option ιT → ℝ)
    {idx : ιS × Option ιT} (hIdx : idx ∈ B.freeVars) :
    branchGap bTilde bBar idx ≤ branchGap bTilde bBar (selectBranchIdx B hFree bTilde bBar) :=
  (Classical.choose_spec
    (Finset.exists_max_image B.freeVars (branchGap bTilde bBar) hFree)).2 idx hIdx

/-- Compiled-source erratum witness for `C̄4` (Eq. (31), L467) and Alg. 1 Line 5 (L491):
for `S = Fin 2, T = Fin 2`, the printed index set `{p | p.1 ≠ s* ∧ p.2 ≠ t*}` omits
`(s*, t')` (`t' ≠ t*`) and `(s', t*)` (`s' ≠ s*`), whereas fixing `(s*, t*)` leaves both free. -/
theorem c4Bar_printed_omission_witness (sStar tStar : Fin 2) (val : Bool) :
    let printed : Set (Fin 2 × Fin 2) := {p | p.1 ≠ sStar ∧ p.2 ≠ tStar}
    ∃ s' t' : Fin 2, s' ≠ sStar ∧ t' ≠ tStar ∧
      (sStar, t') ∉ printed ∧ (s', tStar) ∉ printed ∧
      (BnbBox.root.fix (sStar, some tStar) val) (sStar, some t') = none ∧
      (BnbBox.root.fix (sStar, some tStar) val) (s', some tStar) = none := by
  refine ⟨sStar + 1, tStar + 1, ?_, ?_, by simp, by simp, ?_, ?_⟩
  · fin_cases sStar <;> decide
  · fin_cases tStar <;> decide
  · simp [BnbBox.fix_apply, show tStar + 1 ≠ tStar by fin_cases tStar <;> decide]
  · simp [BnbBox.fix_apply, show sStar + 1 ≠ sStar by fin_cases sStar <;> decide]

/-! ## Compactness & Attainment for `(prob4)` and Fixed-Mode `(prob3)` -/

/-- Closedness of `{x | B.Admits x.b}` on `LiftedAllocation`. -/
lemma isClosed_admits {ιA ιI ιS ιT : Type*} (B : BnbBox ιS ιT) :
    IsClosed {x : LiftedAllocation ιA ιI ιS ιT | B.Admits x.b} := by
  simp_rw [BnbBox.admits_iff]
  refine isClosed_forall fun p ↦ ?_
  cases B p with
  | none =>
    dsimp only
    exact isClosed_and (isClosed_le continuous_const (LiftedAllocation.continuous_b_apply p.1 p.2))
      (isClosed_le (LiftedAllocation.continuous_b_apply p.1 p.2) continuous_const)
  | some v =>
    cases v <;> dsimp only <;>
      exact isClosed_eq (LiftedAllocation.continuous_b_apply p.1 p.2) continuous_const

/-- Compactness of the `(prob4)` feasible set `{x | Prob4Feasible P B x}`, derived directly from
`isCompact_prob2Feasible`. -/
theorem isCompact_prob4Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT) :
    IsCompact {x | Prob4Feasible P B x} :=
  (isCompact_prob2Feasible P).inter_right (isClosed_admits B)

/-- Compactness of the relaxed `(prob4)` feasible set `{x | Prob4RelaxedFeasible P B x}`. -/
theorem isCompact_prob4RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (B : BnbBox ιS ιT) :
    IsCompact {x | Prob4RelaxedFeasible P B x} :=
  (isCompact_prob3RelaxedFeasible P).inter_right (isClosed_admits B)

/-- Whenever `(prob4)` on box `B` is feasible, `prob2Obj` attains its minimum on
`{x | Prob4Feasible P B x}`. -/
theorem exists_isMinOn_prob4Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {B : BnbBox ιS ιT} (hne : ∃ x, Prob4Feasible P B x) :
    ∃ xStar, Prob4Feasible P B xStar ∧ ∀ x, Prob4Feasible P B x → prob2Obj xStar ≤ prob2Obj x := by
  obtain ⟨xStar, hxMem, hxMin⟩ :=
    (isCompact_prob4Feasible P B).exists_isMinOn hne continuous_prob2Obj.continuousOn
  exact ⟨xStar, hxMem, fun x hx ↦ hxMin hx⟩

/-- Whenever relaxed `(prob4)` on box `B` is feasible, `prob2Obj` attains its minimum on
`{x | Prob4RelaxedFeasible P B x}`. -/
theorem exists_isMinOn_prob4RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {B : BnbBox ιS ιT}
    (hne : ∃ x, Prob4RelaxedFeasible P B x) :
    ∃ xStar, Prob4RelaxedFeasible P B xStar ∧
      ∀ x, Prob4RelaxedFeasible P B x → prob2Obj xStar ≤ prob2Obj x := by
  obtain ⟨xStar, hxMem, hxMin⟩ :=
    (isCompact_prob4RelaxedFeasible P B).exists_isMinOn hne continuous_prob2Obj.continuousOn
  exact ⟨xStar, hxMem, fun x hx ↦ hxMin hx⟩

/-- Whenever `(prob3)` with fixed mode selection `b₀` is feasible, `prob2Obj` attains its minimum
on `{x | Prob3Feasible P x ∧ x.b = b₀}`. -/
theorem exists_isMinOn_prob3_fixed_b {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {b₀ : ιS → Option ιT → ℝ}
    (hne : ∃ x, Prob3Feasible P x ∧ x.b = b₀) :
    ∃ xStar, Prob3Feasible P xStar ∧ xStar.b = b₀ ∧
      ∀ x, Prob3Feasible P x → x.b = b₀ → prob2Obj xStar ≤ prob2Obj x := by
  have hClosed : IsClosed {x : LiftedAllocation ιA ιI ιS ιT | x.b = b₀} := by
    rw [show {x : LiftedAllocation ιA ιI ιS ιT | x.b = b₀} =
        {x | ∀ s t, x.b s t = b₀ s t} by
      ext x; simp [funext_iff]]
    exact isClosed_forall fun s ↦ isClosed_forall fun t ↦
      isClosed_eq (LiftedAllocation.continuous_b_apply s t) continuous_const
  obtain ⟨xStar, hxMem, hxMin⟩ :=
    ((isCompact_prob3Feasible P).inter_right hClosed).exists_isMinOn hne
      continuous_prob2Obj.continuousOn
  exact ⟨xStar, hxMem.1, hxMem.2, fun x hx hb ↦ hxMin ⟨hx, hb⟩⟩

/-! ## Frontier Bounds, Invariant, and Optimal Rounded Incumbent Solver -/

private def listMinLB {ιS ιT : Type*} : List (BnbNode ιS ιT) → Option ℝ
  | [] => none
  | n :: ns => match listMinLB ns with
    | none => some n.lb
    | some m => some (min n.lb m)

private lemma listMinLB_spec {ιS ιT : Type*} (l : List (BnbNode ιS ιT)) :
    (listMinLB l = none ↔ l = []) ∧
    (∀ m, listMinLB l = some m → (∀ n ∈ l, m ≤ n.lb) ∧ ∀ c, (∀ n ∈ l, c ≤ n.lb) → c ≤ m) := by
  induction l with
  | nil => simp [listMinLB]
  | cons a t ih =>
    simp only [listMinLB]
    cases ht : listMinLB t with
    | none =>
      rcases ih.1.mp ht with rfl
      refine ⟨by simp, fun m hm ↦ ⟨fun n hn ↦ ?_,
        fun c hc ↦ (Option.some.inj hm) ▸ hc a (by simp)⟩⟩
      rw [List.mem_singleton.mp hn, ← Option.some.inj hm]
    | some m' =>
      obtain ⟨hLe, hMin⟩ := ih.2 m' ht; refine ⟨by simp, fun m hm ↦ ?_⟩
      rw [← Option.some.inj hm]
      refine ⟨fun n hn ↦ ?_,
        fun c hc ↦ le_min (hc a (by simp)) (hMin c fun n hn ↦ hc n (by simp [hn]))⟩
      rcases List.mem_cons.mp hn with rfl | hnt
      <;> [exact min_le_left _ _; exact (min_le_right _ _).trans (hLe n hnt)]

/-- Minimum lower bound among active frontier nodes (`none` when `active = []`). -/
def frontierLowerBound {ιA ιI ιS ιT : Type*} (F : BnbFrontier ιA ιI ιS ιT) : Option ℝ :=
  listMinLB F.active

lemma frontierLowerBound_eq_none_iff {ιA ιI ιS ιT : Type*} (F : BnbFrontier ιA ιI ιS ιT) :
    frontierLowerBound F = none ↔ F.active = [] := (listMinLB_spec F.active).1

lemma frontierLowerBound_le {ιA ιI ιS ιT : Type*} {F : BnbFrontier ιA ιI ιS ιT} {m : ℝ}
    (hm : frontierLowerBound F = some m) : ∀ n ∈ F.active, m ≤ n.lb :=
  ((listMinLB_spec F.active).2 m hm).1

lemma le_frontierLowerBound {ιA ιI ιS ιT : Type*} {F : BnbFrontier ιA ιI ιS ιT} {c m : ℝ}
    (hc : ∀ n ∈ F.active, c ≤ n.lb) (hm : frontierLowerBound F = some m) : c ≤ m :=
  ((listMinLB_spec F.active).2 m hm).2 c hc

/-- Global lower bound combining the active frontier minimum and current upper bound:
`min (frontierLowerBound F) F.upperBound` (in `ℝ ∪ {+∞}`). -/
def globalLowerBound {ιA ιI ιS ιT : Type*} (F : BnbFrontier ιA ιI ιS ιT) : Option ℝ :=
  match frontierLowerBound F, F.upperBound with
  | some l, some u => some (min l u)
  | some l, none => some l
  | none, some u => some u
  | none, none => none

lemma globalLowerBound_def {ιA ιI ιS ιT : Type*} (F : BnbFrontier ιA ιI ιS ιT) :
    globalLowerBound F =
      match frontierLowerBound F, F.upperBound with
      | some l, some u => some (min l u)
      | some l, none => some l
      | none, some u => some u
      | none, none => none := by rfl

/-- Covering and soundness invariant for a BnB frontier `F` on problem `P`. -/
def BnbInvariant {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (F : BnbFrontier ιA ιI ιS ιT) : Prop :=
  (∀ n ∈ F.active, ∀ x, Prob4Feasible P n.box x → n.lb ≤ prob2Obj x) ∧
  (F.upperBound = F.incumbent.map prob2Obj) ∧
  (∀ xBest, F.incumbent = some xBest → Prob2Feasible P xBest) ∧
  (∀ x, Prob2Feasible P x →
    (∃ xBest, F.incumbent = some xBest ∧ prob2Obj xBest ≤ prob2Obj x) ∨
    (∃ n ∈ F.active, n.box.Admits x.b))

lemma bnbInvariant_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (F : BnbFrontier ιA ιI ιS ιT) :
    BnbInvariant P F ↔
      (∀ n ∈ F.active, ∀ x, Prob4Feasible P n.box x → n.lb ≤ prob2Obj x) ∧
      (F.upperBound = F.incumbent.map prob2Obj) ∧
      (∀ xBest, F.incumbent = some xBest → Prob2Feasible P xBest) ∧
      (∀ x, Prob2Feasible P x →
        (∃ xBest, F.incumbent = some xBest ∧ prob2Obj xBest ≤ prob2Obj x) ∨
        (∃ n ∈ F.active, n.box.Admits x.b)) := by rfl

/-- Optimal fixed-mode rounded `(prob2)` candidate (Section IV-B, L453 & Algorithm 1 Line 7):
solves `(prob3)` (equivalently `(prob2)`) for the minimum-power allocation with `x.b` fixed to
`roundModeSelection bTilde`, when feasible. -/
noncomputable def roundedCandidate {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (bTilde : ιS → Option ιT → ℝ) :
    Option (LiftedAllocation ιA ιI ιS ιT) := by
  classical
  exact if h : ∃ x, Prob3Feasible P x ∧ x.b = roundModeSelection bTilde
    then some (Classical.choose (exists_isMinOn_prob3_fixed_b h)) else none

/-- Full specification of `roundedCandidate`: it is `some xStar` iff fixed-mode `(prob3)` at
`roundModeSelection bTilde` is feasible, in which case `xStar` is `(prob2)`-feasible and achieves
the minimum `prob2Obj` among all fixed-mode feasible allocations. -/
theorem roundedCandidate_spec {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (bTilde : ιS → Option ιT → ℝ) :
    (roundedCandidate P bTilde = none ↔
      ¬ ∃ x, Prob3Feasible P x ∧ x.b = roundModeSelection bTilde) ∧
    (∀ xStar, roundedCandidate P bTilde = some xStar →
      Prob3Feasible P xStar ∧ Prob2Feasible P xStar ∧
      xStar.b = roundModeSelection bTilde ∧
      ∀ x, Prob3Feasible P x → x.b = roundModeSelection bTilde → prob2Obj xStar ≤ prob2Obj x) := by
  classical
  dsimp only [roundedCandidate]; split_ifs with h
  · have hSpec := Classical.choose_spec (exists_isMinOn_prob3_fixed_b h)
    refine ⟨by simp [h], fun xStar hxStar ↦ ?_⟩
    rw [← Option.some.inj hxStar]
    exact ⟨hSpec.1, prob2Feasible_of_prob3Feasible_of_eq_roundModeSelection hSpec.1 hSpec.2.1,
      hSpec.2.1, hSpec.2.2⟩
  · exact ⟨by simp [h], fun xStar hxStar ↦ by simp at hxStar⟩

/-- Bridge between `roundedCandidate` and fixed-binary rank-1 SDR reconstruction (`RankOneSDR`):
any fixed-binary SDR solution `(W, V)` for `roundModeSelection bTilde` with `sdrObj W V ≤ P.pMax`
guarantees `roundedCandidate P bTilde = some xStar` with `prob2Obj xStar ≤ (T + 1)^2 * sdrObj W V`;
conversely, every `xStar` returned by `roundedCandidate` yields a rank-`≤ 1`
`FixedBinarySDRFeasible` policy achieving `(T + 1)^2 * sdrObj xStar.W xStar.V`. -/
theorem roundedCandidate_sdr_bridge {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    [DecidableEq ιA] [DecidableEq ιI] [DecidableEq ιS] [Nonempty ιS]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hWP : P.WellPosed) (bTilde : ιS → Option ιT → ℝ) :
    (∀ W V, FixedBinarySDRFeasible P (roundModeSelection bTilde) W V → sdrObj W V ≤ P.pMax →
      ∃ xStar, roundedCandidate P bTilde = some xStar ∧ Prob2Feasible P xStar ∧
        xStar.b = roundModeSelection bTilde ∧
        prob2Obj xStar ≤ ((Fintype.card ιT + 1 : ℝ) ^ 2) * sdrObj W V) ∧
    (∀ xStar, roundedCandidate P bTilde = some xStar →
      ∃ w : ιI → EuclideanSpace ℂ ιA,
        (∀ k, xStar.W k = outerProd (w k)) ∧
        FixedBinarySDRFeasible P (roundModeSelection bTilde) xStar.W xStar.V ∧
        prob2Obj xStar = ((Fintype.card ιT + 1 : ℝ) ^ 2) * sdrObj xStar.W xStar.V) := by
  constructor
  · intro W V hSDR hpMax
    obtain ⟨_, h2, hobj⟩ := prob2Feasible_of_fixedBinarySDRFeasible hWP hSDR hpMax
    have h3 : Prob3Feasible P _ := ((prob2Feasible_iff P _).mp h2).1
    have hEx : ∃ y, Prob3Feasible P y ∧ y.b = roundModeSelection bTilde :=
      ⟨_, h3, funext fun _ ↦ funext fun _ ↦ liftPolicy_b _ _ _ _ _⟩
    obtain ⟨hNone, hSome⟩ := roundedCandidate_spec P bTilde
    cases hRC : roundedCandidate P bTilde with
    | none => exact absurd (hNone.mp hRC) (not_not.mpr hEx)
    | some xStar =>
      obtain ⟨_, hx2, hxb, hxMin⟩ := hSome xStar hRC
      exact ⟨xStar, rfl, hx2, hxb,
        hobj ▸ hxMin _ h3 (funext fun _ ↦ funext fun _ ↦ liftPolicy_b _ _ _ _ _)⟩
  · intro xStar hRC
    obtain ⟨_, hx2, hxb, _⟩ := (roundedCandidate_spec P bTilde).2 xStar hRC
    obtain ⟨w, hw, h1, hobj⟩ := prob2_to_prob1 hWP hx2
    have hWP' := (SwiptProblem.wellPosed_iff P).mp hWP
    rcases hWP' with ⟨hsinr, hnoise, hmax, _, heh, _⟩
    rcases (prob1Feasible_iff P w xStar.V xStar.b).mp h1 with ⟨hc1, hc2, hV, hSos⟩
    have hSDR : FixedBinarySDRFeasible P (roundModeSelection bTilde) xStar.W xStar.V := by
      rw [← hxb, fixedBinarySDRFeasible_iff]
      refine ⟨hSos, fun k ↦ (hw k).symm ▸ posSemidef_outerProd (w k), hV, fun k ↦ ?_, fun j ↦ ?_⟩
      · have hk := hc1 k; rw [irSinr_def] at hk
        set h := effectiveChannel (P.hI k) xStar.b
        set B := (∑ r ∈ Finset.univ.erase k, (quadForm h h (xStar.W r)).re) +
          (quadForm h h xStar.V).re
        have hB : B = (∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) +
            (quadForm h h xStar.V).re := by
          simp_rw [B, hw, quadForm_outerProd_re]
        have hB0 : 0 ≤ (∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) +
            (quadForm h h xStar.V).re :=
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (quadForm_self_re_nonneg h hV)
        have hden : 0 < (∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) +
            (quadForm h h xStar.V).re + P.noiseVar k := add_pos_of_nonneg_of_pos hB0 (hnoise k)
        have hmul := (le_div_iff₀ hden).mp hk
        have hreq := hsinr k
        have hinv := mul_le_mul_of_nonneg_left hmul (one_div_nonneg.mpr hreq.le)
        have heq : 1 / P.sinrReq k *
            (P.sinrReq k * ((∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) +
              (quadForm h h xStar.V).re + P.noiseVar k)) =
            (∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) +
              (quadForm h h xStar.V).re + P.noiseVar k := by field_simp [hreq.ne']
        change P.noiseVar k ≤ 1 / P.sinrReq k * (quadForm h h (xStar.W k)).re - B
        rw [hw k, quadForm_outerProd_re, hB]; linarith
      · have hj := (P.ehCircuit j).harvestedPower_ge_iff_exp_le (hmax j) (heh j).1 (heh j).2 _
          |>.mp (hc2 j)
        rw [erReceivedPower_def] at hj
        simp_rw [← quadForm_outerProd_re, ← hw] at hj; exact hj
    refine ⟨w, hw, hSDR, ?_⟩
    rw [hobj, prob1Obj_def, sdrObj_def]
    simp_rw [hw, trace_outerProd_re]

end Papers.arxiv_2104_03346
