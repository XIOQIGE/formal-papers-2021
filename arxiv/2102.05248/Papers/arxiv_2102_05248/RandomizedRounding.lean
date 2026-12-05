module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2102_05248.BidModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Randomized Rounding Schemes, Failure Counterexamples, and Bad Theoretical Bounds

Randomized rounding schemes (`RR-Child(ε)`, `RR-Parent(ε)`, `RR-Fair`), termination guarantees,
nonexistence of universal deterministic rounding rules, unclamped-rounding failure networks, and
arbitrarily bad LP lower-bound / randomized-rounding upper-bound networks from Hemanshu Kaul and
Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2`
(*EJOR* 302(2):781–797, 2022), formalized under standard Lean axioms.

## Main declarations

- `rrClamp`, `rrFairProb`, `rrRealizationProb`, `LidNetwork.rrChildProb`,
  `LidNetwork.rrParentProb`, `LidNetwork.rrSuccessProb`, `LidNetwork.rrFailureProb`,
  `LidNetwork.tendsto_rrFailureProb_pow_atTop`, `LidNetwork.tendsto_rrScheme_failure_pow_atTop`,
  `LidNetwork.bidOpt_le_rrFeasible`, `LidNetwork.lidOpt_le_bidOpt_le_rrFeasible`.
- `counter1Network`, `counter1Network_rrSuccessProb_zero`, `counter2Network`,
  `counter2Network_rrSuccessProb_zero`, `no_universal_deterministic_round`,
  `no_universal_deterministic_threshold_ge`, `no_universal_deterministic_threshold_gt`.
- `badBoundLpNetwork`, `badBoundLpNetwork_gap`, `badBoundRrPaperNetwork`,
  `badBoundRrPaperNetwork_false_branch_lt_four_mul`, `badBoundRrRepairedNetwork`,
  `badBoundRrRepairedNetwork_lidOpt_unique`, `badBoundRrRepairedNetwork_true_branch_ge`.

## Source correspondence & errata

- `sec_applications.tex` (`\label{subsubsec:rr}`, lines 10–16): `rrClamp`, `rrFairProb`,
  `rrRealizationProb`, `LidNetwork.rrChildProb`, `LidNetwork.rrParentProb`,
  `LidNetwork.rrSuccessProb`, `LidNetwork.rrFailureProb`,
  `LidNetwork.tendsto_rrFailureProb_pow_atTop`, `LidNetwork.tendsto_rrScheme_failure_pow_atTop`,
  `LidNetwork.bidOpt_le_rrFeasible`, `no_universal_deterministic_round`,
  `no_universal_deterministic_threshold_ge`, `no_universal_deterministic_threshold_gt`.
- `app_failure.tex` (`\label{app:rrfailure}`, `counter_1.pdf`, `counter_2.pdf`):
  `counter1Network`, `counter1Network_rrSuccessProb_zero`, `counter2Network`,
  `counter2Network_rrSuccessProb_zero`.
- `app_bounds.tex` (`\label{app:boundexample}`, `bad_bound_alt.pdf`, `bad_bound_rr.pdf`):
  `badBoundLpNetwork`, `badBoundRrPaperNetwork`, `badBoundRrPaperNetwork_false_branch_lt_four_mul`,
  and `badBoundRrRepairedNetwork`.
- Erratum (`app_bounds.tex`, line 8, `bad_bound_rr.pdf`): the 4-node network has `BIDM`-feasible
  `y = false` solutions `![4, 0, 0, 4, 0]` (`obj = 4`) and unsaturated `![3, 0, 1, 3, 0]`
  (`obj = M + 3`), both `< 4 M` (`badBoundRrPaperNetwork_false_branch_lt_four_mul`), rather than
  minimum `4 M`; `badBoundRrRepairedNetwork` restores the claimed `O(M)` gap.
-/

public section

open Finset Filter Matrix
open scoped BigOperators Matrix Graph Topology

namespace Papers.arxiv_2102_05248

/-! ### 1. Randomized Rounding Schemes, Realization Measure, and Termination Guarantee -/

/-- Probability clamping operator `max (min p (1 - ε)) ε` restricting `p` to `[ε, 1 - ε]`. -/
def rrClamp (ε p : ℝ) : ℝ := max (min p (1 - ε)) ε
theorem rrClamp_def (ε p : ℝ) : rrClamp ε p = max (min p (1 - ε)) ε := by rfl
theorem le_rrClamp (ε p : ℝ) : ε ≤ rrClamp ε p := le_max_right _ _
theorem rrClamp_le {ε : ℝ} (hε : ε ≤ 1 / 2) (p : ℝ) : rrClamp ε p ≤ 1 - ε :=
  max_le (min_le_right _ _) (by linarith)
theorem rrClamp_mem_Icc {ε : ℝ} (hε : ε ≤ 1 / 2) (p : ℝ) : rrClamp ε p ∈ Set.Icc ε (1 - ε) :=
  ⟨le_rrClamp ε p, rrClamp_le hε p⟩
theorem rrClamp_eq_self {ε : ℝ} (p : ℝ) (hp0 : ε ≤ p) (hp1 : p ≤ 1 - ε) : rrClamp ε p = p := by
  rw [rrClamp_def, min_eq_left hp1, max_eq_left hp0]
@[simp] theorem rrClamp_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : rrClamp 0 p = p :=
  rrClamp_eq_self p hp0 (by linarith)

/-- Fair randomized rounding (`RR-Fair`) assigns probability `1 / 2` to every interdependence. -/
noncomputable def rrFairProb {I : Type*} : I → ℝ := fun _ ↦ 1 / 2
theorem rrFairProb_def (I : Type*) : @rrFairProb I = fun _ ↦ 1 / 2 := by rfl
@[simp] theorem rrFairProb_apply {I : Type*} (t : I) : rrFairProb t = 1 / 2 := by rfl
theorem rrFairProb_mem_Icc {I : Type*} {ε : ℝ} (hε : ε ≤ 1 / 2) (t : I) :
    rrFairProb t ∈ Set.Icc ε (1 - ε) := by
  simp only [rrFairProb_apply, Set.mem_Icc]; constructor <;> linarith

/-- Product realization probability of `y : I → Bool` under marginals `P : I → ℝ`. -/
def rrRealizationProb {I : Type*} [Fintype I] (P : I → ℝ) (y : I → Bool) : ℝ :=
  ∏ t : I, if y t then P t else 1 - P t
theorem rrRealizationProb_def {I : Type*} [Fintype I] (P : I → ℝ) :
    rrRealizationProb P = fun y ↦ ∏ t : I, if y t then P t else 1 - P t := by rfl
@[simp] theorem rrRealizationProb_apply {I : Type*} [Fintype I] (P : I → ℝ) (y : I → Bool) :
    rrRealizationProb P y = ∏ t : I, if y t then P t else 1 - P t := by rfl

/-- Realization probabilities are nonnegative whenever `P t ∈ [0, 1]` for all `t`. -/
theorem rrRealizationProb_nonneg {I : Type*} [Fintype I] {P : I → ℝ}
    (hP : ∀ t : I, P t ∈ Set.Icc 0 1) (y : I → Bool) : 0 ≤ rrRealizationProb P y := by
  rw [rrRealizationProb_apply]; refine Finset.prod_nonneg fun t _ ↦ ?_
  rcases hP t with ⟨h0, h1⟩; cases y t <;> simp <;> linarith

/-- Realization probabilities sum to `1` over all `y : I → Bool`. -/
theorem sum_rrRealizationProb_eq_one {I : Type*} [Fintype I] [DecidableEq I] (P : I → ℝ) :
    ∑ y : I → Bool, rrRealizationProb P y = 1 := by
  simp only [rrRealizationProb_apply]
  rw [← Fintype.prod_sum (fun (t : I) (b : Bool) ↦ if b then P t else 1 - P t)]
  simp

/-- When `P t ∈ [ε, 1 - ε]` (`0 ≤ ε`), each outcome has probability at least `ε ^ |I|`. -/
theorem pow_le_rrRealizationProb {I : Type*} [Fintype I] {ε : ℝ} {P : I → ℝ} (hε0 : 0 ≤ ε)
    (hP : ∀ t : I, P t ∈ Set.Icc ε (1 - ε)) (y : I → Bool) :
    ε ^ Fintype.card I ≤ rrRealizationProb P y := by
  classical
  rw [rrRealizationProb_apply, ← Finset.card_univ]
  have hterm (t : I) : ε ≤ if y t then P t else 1 - P t := by
    rcases hP t with ⟨h1, h2⟩; cases y t <;> simp <;> linarith
  refine Finset.induction_on (Finset.univ : Finset I) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
  exact mul_le_mul (hterm a) ih (pow_nonneg hε0 _) (hε0.trans (hterm a))

/-- Strict positivity of every realization probability when `ε > 0` and `P t ∈ [ε, 1 - ε]`. -/
theorem rrRealizationProb_pos {I : Type*} [Fintype I] {ε : ℝ} {P : I → ℝ} (hε0 : 0 < ε)
    (hP : ∀ t : I, P t ∈ Set.Icc ε (1 - ε)) (y : I → Bool) : 0 < rrRealizationProb P y :=
  (pow_pos hε0 _).trans_le (pow_le_rrRealizationProb hε0.le hP y)

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- Clamped child-saturation probability `RR-Child(ε)`. -/
noncomputable def rrChildProb (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) (t : I) : ℝ :=
  rrClamp ε (x (N.child t) / N.finCap (N.child t))
theorem rrChildProb_def (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) :
    N.rrChildProb ε x = fun t ↦ rrClamp ε (x (N.child t) / N.finCap (N.child t)) := by rfl
@[simp] theorem rrChildProb_apply (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) (t : I) :
    N.rrChildProb ε x t = rrClamp ε (x (N.child t) / N.finCap (N.child t)) := by rfl
theorem rrChildProb_mem_Icc (N : LidNetwork V E I) {ε : ℝ} (hε : ε ≤ 1 / 2) (x : E → ℝ) (t : I) :
    N.rrChildProb ε x t ∈ Set.Icc ε (1 - ε) := rrClamp_mem_Icc hε _

/-- Clamped parent-saturation probability `RR-Parent(ε)`. -/
noncomputable def rrParentProb (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) (t : I) : ℝ :=
  rrClamp ε (x (N.parent t) / N.finCap (N.parent t))
theorem rrParentProb_def (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) :
    N.rrParentProb ε x = fun t ↦ rrClamp ε (x (N.parent t) / N.finCap (N.parent t)) := by rfl
@[simp] theorem rrParentProb_apply (N : LidNetwork V E I) (ε : ℝ) (x : E → ℝ) (t : I) :
    N.rrParentProb ε x t = rrClamp ε (x (N.parent t) / N.finCap (N.parent t)) := by rfl
theorem rrParentProb_mem_Icc (N : LidNetwork V E I) {ε : ℝ} (hε : ε ≤ 1 / 2) (x : E → ℝ) (t : I) :
    N.rrParentProb ε x t ∈ Set.Icc ε (1 - ε) := rrClamp_mem_Icc hε _

/-- Single-draw probability of obtaining a `BIDM`-feasible binary assignment `y` under `P`. -/
noncomputable def rrSuccessProb (N : LidNetwork V E I) (P : I → ℝ) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : I → Bool ↦ ∃ x : E → ℝ, N.IsBidFeasible x y),
    rrRealizationProb P y

/-- Single-draw failure probability `1 - rrSuccessProb P`. -/
noncomputable def rrFailureProb (N : LidNetwork V E I) (P : I → ℝ) : ℝ := 1 - N.rrSuccessProb P
theorem rrFailureProb_def (N : LidNetwork V E I) (P : I → ℝ) :
    N.rrFailureProb P = 1 - N.rrSuccessProb P := by rfl

/-- When `BIDM` is feasible and `P t ∈ [ε, 1 - ε]` (`0 ≤ ε`), single-draw success probability is
at least `ε ^ |I|`. -/
theorem pow_le_rrSuccessProb (N : LidNetwork V E I) {ε : ℝ} {P : I → ℝ} (hε0 : 0 ≤ ε)
    (hP : ∀ t : I, P t ∈ Set.Icc ε (1 - ε)) (hfeas : ∃ x y, N.IsBidFeasible x y) :
    ε ^ Fintype.card I ≤ N.rrSuccessProb P := by
  classical
  rcases hfeas with ⟨x, y, hxy⟩
  have hmem : y ∈ Finset.univ.filter (fun y' ↦ ∃ x', N.IsBidFeasible x' y') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxy⟩
  have hnn (y' : I → Bool) : 0 ≤ rrRealizationProb P y' :=
    rrRealizationProb_nonneg (fun t ↦ ⟨hε0.trans (hP t).1, (hP t).2.trans (by linarith)⟩) y'
  calc ε ^ Fintype.card I ≤ rrRealizationProb P y := pow_le_rrRealizationProb hε0 hP y
    _ ≤ N.rrSuccessProb P := Finset.single_le_sum (fun y' _ ↦ hnn y') hmem

/-- Single-draw failure probability is nonnegative whenever `P t ∈ [0, 1]`. -/
theorem rrFailureProb_nonneg (N : LidNetwork V E I) {P : I → ℝ}
    (hP : ∀ t : I, P t ∈ Set.Icc 0 1) : 0 ≤ N.rrFailureProb P := by
  classical
  let _ := Classical.decEq I
  rw [rrFailureProb_def, sub_nonneg, rrSuccessProb, ← sum_rrRealizationProb_eq_one P]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
    fun y _ _ ↦ rrRealizationProb_nonneg hP y

/-- Asymptotic termination guarantee: when `BIDM` is feasible, `0 < ε`, and `P t ∈ [ε, 1 - ε]`,
failure probability after `k` independent draws tends to `0`. -/
theorem tendsto_rrFailureProb_pow_atTop (N : LidNetwork V E I) {ε : ℝ} {P : I → ℝ}
    (hε0 : 0 < ε) (hP : ∀ t : I, P t ∈ Set.Icc ε (1 - ε))
    (hfeas : ∃ x y, N.IsBidFeasible x y) :
    Filter.Tendsto (fun k : ℕ ↦ (N.rrFailureProb P) ^ k) Filter.atTop (nhds 0) := by
  have hP01 : ∀ t : I, P t ∈ Set.Icc 0 1 := fun t ↦
    ⟨hε0.le.trans (hP t).1, (hP t).2.trans (by linarith)⟩
  have hpow : 0 < ε ^ Fintype.card I := pow_pos hε0 _
  have hsuc : ε ^ Fintype.card I ≤ N.rrSuccessProb P := N.pow_le_rrSuccessProb hε0.le hP hfeas
  have hflt : N.rrFailureProb P < 1 := by rw [rrFailureProb_def]; linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (N.rrFailureProb_nonneg hP01) hflt

/-- Exact termination guarantee for all three clamped randomized rounding schemes (`RR-Child(ε)`,
`RR-Parent(ε)`, and `RR-Fair`) whenever `BIDM` is feasible and `0 < ε ≤ 1 / 2`. -/
theorem tendsto_rrScheme_failure_pow_atTop (N : LidNetwork V E I)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (x : E → ℝ) (hfeas : ∃ x₀ y₀, N.IsBidFeasible x₀ y₀) :
    Filter.Tendsto (fun k ↦ (N.rrFailureProb (N.rrChildProb ε x)) ^ k) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (N.rrFailureProb (N.rrParentProb ε x)) ^ k) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (N.rrFailureProb rrFairProb) ^ k) Filter.atTop (nhds 0) :=
  ⟨N.tendsto_rrFailureProb_pow_atTop hε0 (N.rrChildProb_mem_Icc hε x) hfeas,
   N.tendsto_rrFailureProb_pow_atTop hε0 (N.rrParentProb_mem_Icc hε x) hfeas,
   N.tendsto_rrFailureProb_pow_atTop hε0 (rrFairProb_mem_Icc hε) hfeas⟩

/-- Any optimal `BIDM` solution bounds every feasible randomized rounding solution from below. -/
theorem bidOpt_le_rrFeasible {N : LidNetwork V E I} {x_opt x_rr : E → ℝ} {y_rr : I → Bool}
    (hopt : ∀ x y, N.IsBidFeasible x y → N.obj x_opt ≤ N.obj x) (hrr : N.IsBidFeasible x_rr y_rr) :
    N.obj x_opt ≤ N.obj x_rr := hopt x_rr y_rr hrr

/-- Combined theoretical bracket `obj x_lid ≤ obj x_bid ≤ obj x_rr`. -/
theorem lidOpt_le_bidOpt_le_rrFeasible {N : LidNetwork V E I} {x_lid x_opt x_rr : E → ℝ}
    {y_opt y_rr : I → Bool} (hlid : ∀ x, N.IsLidFeasible x → N.obj x_lid ≤ N.obj x)
    (hopt_feas : N.IsBidFeasible x_opt y_opt)
    (hopt_min : ∀ x y, N.IsBidFeasible x y → N.obj x_opt ≤ N.obj x)
    (hrr : N.IsBidFeasible x_rr y_rr) (hparent : ∀ t : I, 0 < N.finCap (N.parent t))
    (hchild : ∀ t : I, N.cap (N.child t) ≠ ⊤)
    (hα : ∀ t : I, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t))
    (hβ : ∀ t : I, N.beta t = 0) : N.obj x_lid ≤ N.obj x_opt ∧ N.obj x_opt ≤ N.obj x_rr :=
  ⟨lidOpt_le_bidOpt hlid hopt_feas hparent hchild hα hβ, bidOpt_le_rrFeasible hopt_min hrr⟩

end LidNetwork

/-! ### 2. Unclamped Rounding Failures (`counter_1.pdf`, `counter_2.pdf`)
& Threshold Impossibility -/

/-- First unclamped-rounding failure network (`13` nodes, `16` arcs, `2` interdependencies). -/
noncomputable def counter1Network : LidNetwork (Fin 13) (Fin 16) (Fin 2) :=
  { graph := { src := ![0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 0, 8, 9, 0, 10, 11]
               tgt := ![1, 2, 12, 3, 4, 5, 6, 6, 7, 12, 8, 9, 12, 10, 11, 12] }
    supply := ![5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5]
    sum_supply_eq_zero := by simp [Fin.sum_univ_succ]
    cost := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
    cap := ![(1 : ℝ), (2 : ℝ), ⊤, ⊤, ⊤, ⊤, (2 : ℝ), (1 : ℝ),
             (2 : ℝ), ⊤, ⊤, (2 : ℝ), ⊤, ⊤, (5 : ℝ), ⊤]
    cap_nonneg := fun e ↦ by fin_cases e <;> simp
    parent := ![1, 8], child := ![6, 11], alpha := ![1, 1], beta := ![0, 0]
    parent_injective := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
    child_injective := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
    parent_ne_child := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t <;> simp <;> linarith }

/-- Optimal `LIDM` flow on `counter1Network` (cost `0`), saturating `parent 1` and `child 1`. -/
def counter1LpOptFlow : Fin 16 → ℝ := ![1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 0, 0]

private lemma counter1_node_eqs {x : Fin 16 → ℝ}
    (h : counter1Network.incMatrix *ᵥ x = counter1Network.supply) :
    x 1 = x 0 ∧ x 2 = x 1 ∧ x 8 = x 6 + x 7 ∧ x 9 = x 8 ∧ x 12 = x 11 ∧ x 15 = x 14 ∧
      x 2 + x 9 + x 12 + x 15 = 5 := by
  have h1 := flow_at h 1; have h2 := flow_at h 2; have h6 := flow_at h 6; have h7 := flow_at h 7
  have h9 := flow_at h 9; have h11 := flow_at h 11; have h12 := flow_at h 12
  simp [Fin.sum_univ_succ, LidNetwork.incMatrix_apply, counter1Network] at h1 h2 h6 h7 h9 h11 h12
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- `counter1Network` admits a feasible `BIDM` solution (`y = fun _ ↦ false`). -/
theorem counter1Network_bidFeasible :
    counter1Network.IsBidFeasible (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5])
      (fun _ ↦ false) := by
  rw [LidNetwork.isBidFeasible_iff]
  refine ⟨?_, fun e ↦ by fin_cases e <;> simp [counter1Network],
    fun t ↦ by fin_cases t <;> simp [counter1Network],
    fun t ↦ by fin_cases t <;> simp [counter1Network]⟩
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, LidNetwork.incMatrix_apply,
      counter1Network]

/-- Every optimal `LIDM` flow on `counter1Network` saturates `parent 1` and `child 1`. -/
theorem counter1Network_lidOpt_saturates :
    counter1Network.IsLidFeasible counter1LpOptFlow ∧ counter1Network.obj counter1LpOptFlow = 0 ∧
      (∀ x : Fin 16 → ℝ, counter1Network.IsLidFeasible x → 0 ≤ counter1Network.obj x) ∧
      ∀ x : Fin 16 → ℝ, counter1Network.IsLidFeasible x → counter1Network.obj x ≤ 0 →
        x (counter1Network.parent 1) = counter1Network.finCap (counter1Network.parent 1) ∧
          x (counter1Network.child 1) = counter1Network.finCap (counter1Network.child 1) := by
  have hobj (x : Fin 16 → ℝ) : counter1Network.obj x = x 14 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_succ, counter1Network]
  refine ⟨?_, by simp [hobj, counter1LpOptFlow], fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · rw [LidNetwork.isLidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [counter1Network, counter1LpOptFlow],
      fun t ↦ by fin_cases t <;> simp [counter1Network, counter1LpOptFlow]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      LidNetwork.incMatrix_apply, counter1Network, counter1LpOptFlow] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff] at hx; rw [hobj]; exact (hx.2.1 14).1
  · rw [LidNetwork.isLidFeasible_iff] at hx; rcases hx with ⟨hflow, hcap, hlink⟩
    obtain ⟨he1, he2, he8, he9, he12, he15, hsum⟩ := counter1_node_eqs hflow
    have hx0 := WithTop.coe_le_coe.mp (hcap 0).2; have hx7 := WithTop.coe_le_coe.mp (hcap 7).2
    have hx8 := WithTop.coe_le_coe.mp (hcap 8).2; have hx11 := WithTop.coe_le_coe.mp (hcap 11).2
    have hl0 := hlink 0; have hl1 := hlink 1; have hx14 := le_antisymm (hobj x ▸ hle) (hcap 14).1
    simp [counter1Network] at hl0 hl1
    change x 8 = counter1Network.finCap 8 ∧ x 11 = counter1Network.finCap 11
    have hc8 : counter1Network.finCap 8 = 2 := by simp [counter1Network]
    have hc11 : counter1Network.finCap 11 = 2 := by simp [counter1Network]
    rw [hc8, hc11]; exact ⟨by linarith, by linarith⟩

/-- No `BIDM`-feasible solution on `counter1Network` can set `y 1 = true`. -/
theorem counter1Network_false_of_bidFeasible {x : Fin 16 → ℝ} {y : Fin 2 → Bool}
    (h : counter1Network.IsBidFeasible x y) : y 1 = false := by
  have h' := (counter1Network.isBidFeasible_iff x y).mp h
  obtain ⟨he1, _, he8, _, _, _, _⟩ := counter1_node_eqs h'.1
  have hx0 := WithTop.coe_le_coe.mp (h'.2.1 0).2
  have hx7 := WithTop.coe_le_coe.mp (h'.2.1 7).2
  have hy0 : y 0 = false := by
    by_contra hy0; have hp0 := (h.parent_eq_finCap_of_true (Bool.eq_true_of_not_eq_false hy0)).2
    simp [counter1Network] at hp0; linarith
  have hx6 : x 6 = 0 := by simpa [counter1Network] using h.child_eq_zero_of_false hy0
  by_contra hy1; have hp1 := (h.parent_eq_finCap_of_true (Bool.eq_true_of_not_eq_false hy1)).2
  simp [counter1Network] at hp1; linarith

/-- On every optimal `LIDM` flow of `counter1Network`, `RR-Child(0)` and `RR-Parent(0)` fail. -/
theorem counter1Network_rrSuccessProb_zero {x : Fin 16 → ℝ}
    (hx : counter1Network.IsLidFeasible x) (hopt : counter1Network.obj x ≤ 0) :
    counter1Network.rrSuccessProb (counter1Network.rrChildProb 0 x) = 0 ∧
      counter1Network.rrSuccessProb (counter1Network.rrParentProb 0 x) = 0 := by
  classical
  obtain ⟨hp1, hc1⟩ := counter1Network_lidOpt_saturates.2.2.2 x hx hopt
  have hzero (P : Fin 2 → ℝ) (hP1 : P 1 = 1) : counter1Network.rrSuccessProb P = 0 := by
    simp only [LidNetwork.rrSuccessProb]; refine Finset.sum_eq_zero fun y hy ↦ ?_
    rcases (Finset.mem_filter.mp hy).2 with ⟨_, hxb⟩
    simp [rrRealizationProb_apply, Fin.prod_univ_two, hP1,
      counter1Network_false_of_bidFeasible hxb]
  exact ⟨hzero _ (by rw [LidNetwork.rrChildProb_apply, hc1]; simp [counter1Network, rrClamp]),
    hzero _ (by rw [LidNetwork.rrParentProb_apply, hp1]; simp [counter1Network, rrClamp])⟩

/-- Second unclamped-rounding failure network (`10` nodes, `12` arcs, `2` interdependencies). -/
noncomputable def counter2Network : LidNetwork (Fin 10) (Fin 12) (Fin 2) :=
  { graph := { src := ![0, 1, 2, 0, 3, 4, 0, 5, 6, 0, 7, 8]
               tgt := ![1, 2, 9, 3, 4, 9, 5, 6, 9, 7, 8, 9] }
    supply := ![3, 0, 0, 0, 0, 0, 0, 0, 0, -3], sum_supply_eq_zero := by simp [Fin.sum_univ_succ]
    cost := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]
    cap := ![(1 : ℝ), (2 : ℝ), ⊤, ⊤, (4 : ℝ), ⊤, ⊤, (1 : ℝ), ⊤, ⊤, (1 : ℝ), ⊤]
    cap_nonneg := fun e ↦ by fin_cases e <;> simp
    parent := ![1, 7], child := ![4, 10], alpha := ![2, 1], beta := ![0, 0]
    parent_injective := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
    child_injective := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
    parent_ne_child := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t <;> simp <;> linarith }

/-- Optimal `LIDM` flow on `counter2Network` (cost `0`), sending `0` flow on pair `1`. -/
def counter2LpOptFlow : Fin 12 → ℝ := ![1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0]

private lemma counter2_node_eqs {x : Fin 12 → ℝ}
    (h : counter2Network.incMatrix *ᵥ x = counter2Network.supply) :
    x 1 = x 0 ∧ x 2 = x 1 ∧ x 5 = x 4 ∧ x 8 = x 7 ∧ x 11 = x 10 ∧ x 2 + x 5 + x 8 + x 11 = 3 := by
  have h1 := flow_at h 1; have h2 := flow_at h 2; have h4 := flow_at h 4
  have h6 := flow_at h 6; have h8 := flow_at h 8; have h9 := flow_at h 9
  simp [Fin.sum_univ_succ, LidNetwork.incMatrix_apply, counter2Network] at h1 h2 h4 h6 h8 h9
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `counter2Network` admits a feasible `BIDM` solution (`y = ![false, true]`). -/
theorem counter2Network_bidFeasible :
    counter2Network.IsBidFeasible (![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]) ![false, true] := by
  rw [LidNetwork.isBidFeasible_iff]
  refine ⟨?_, fun e ↦ by fin_cases e <;> simp [counter2Network],
    fun t ↦ by fin_cases t <;> simp [counter2Network],
    fun t ↦ by fin_cases t <;> simp [counter2Network]⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    LidNetwork.incMatrix_apply, counter2Network] <;> norm_num

/-- Every optimal `LIDM` flow on `counter2Network` sends `0` flow on `parent 1` and `child 1`. -/
theorem counter2Network_lidOpt_zero_pair1 :
    counter2Network.IsLidFeasible counter2LpOptFlow ∧ counter2Network.obj counter2LpOptFlow = 0 ∧
      (∀ x : Fin 12 → ℝ, counter2Network.IsLidFeasible x → 0 ≤ counter2Network.obj x) ∧
      ∀ x : Fin 12 → ℝ, counter2Network.IsLidFeasible x → counter2Network.obj x ≤ 0 →
        x (counter2Network.parent 1) = 0 ∧ x (counter2Network.child 1) = 0 := by
  have hobj (x : Fin 12 → ℝ) : counter2Network.obj x = x 7 + x 10 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_succ, counter2Network]
  refine ⟨?_, by simp [hobj, counter2LpOptFlow], fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · rw [LidNetwork.isLidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [counter2Network, counter2LpOptFlow]; norm_cast,
      fun t ↦ by fin_cases t <;> simp [counter2Network, counter2LpOptFlow]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      LidNetwork.incMatrix_apply, counter2Network, counter2LpOptFlow] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff] at hx; rw [hobj]; linarith [(hx.2.1 7).1, (hx.2.1 10).1]
  · rw [LidNetwork.isLidFeasible_iff] at hx; rw [hobj] at hle
    simp only [counter2Network, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [(hx.2.1 7).1, (hx.2.1 10).1], by linarith [(hx.2.1 7).1, (hx.2.1 10).1]⟩

/-- Every `BIDM`-feasible solution on `counter2Network` requires `y 1 = true`. -/
theorem counter2Network_true_of_bidFeasible {x : Fin 12 → ℝ} {y : Fin 2 → Bool}
    (h : counter2Network.IsBidFeasible x y) : y 1 = true := by
  have h' := (counter2Network.isBidFeasible_iff x y).mp h
  obtain ⟨he1, he2, he5, he8, he11, hsum⟩ := counter2_node_eqs h'.1
  have hx0 := WithTop.coe_le_coe.mp (h'.2.1 0).2
  have hx7 := WithTop.coe_le_coe.mp (h'.2.1 7).2
  have hy0 : y 0 = false := by
    by_contra hy0; have hp0 := (h.parent_eq_finCap_of_true (Bool.eq_true_of_not_eq_false hy0)).2
    simp [counter2Network] at hp0; linarith
  have hx4 : x 4 = 0 := by simpa [counter2Network] using h.child_eq_zero_of_false hy0
  by_contra hy1
  have hx10 : x 10 = 0 := by
    simpa [counter2Network] using h.child_eq_zero_of_false (Bool.eq_false_iff.mpr hy1)
  linarith

/-- On every optimal `LIDM` flow of `counter2Network`, `RR-Child(0)` and `RR-Parent(0)` fail. -/
theorem counter2Network_rrSuccessProb_zero {x : Fin 12 → ℝ}
    (hx : counter2Network.IsLidFeasible x) (hopt : counter2Network.obj x ≤ 0) :
    counter2Network.rrSuccessProb (counter2Network.rrChildProb 0 x) = 0 ∧
      counter2Network.rrSuccessProb (counter2Network.rrParentProb 0 x) = 0 := by
  classical
  obtain ⟨hp1, hc1⟩ := counter2Network_lidOpt_zero_pair1.2.2.2 x hx hopt
  have hzero (P : Fin 2 → ℝ) (hP1 : P 1 = 0) : counter2Network.rrSuccessProb P = 0 := by
    simp only [LidNetwork.rrSuccessProb]; refine Finset.sum_eq_zero fun y hy ↦ ?_
    rcases (Finset.mem_filter.mp hy).2 with ⟨_, hxb⟩
    simp [rrRealizationProb_apply, Fin.prod_univ_two, hP1,
      counter2Network_true_of_bidFeasible hxb]
  exact ⟨hzero _ (by rw [LidNetwork.rrChildProb_apply, hc1, zero_div]; norm_num [rrClamp]),
    hzero _ (by rw [LidNetwork.rrParentProb_apply, hp1, zero_div]; norm_num [rrClamp])⟩

/-- No deterministic rule `round : ℝ → Bool` satisfying `round 1 = true ∨ round 0 = false`
guarantees a feasible `BIDM` binary assignment from optimal LP child or parent saturations. -/
theorem no_universal_deterministic_round (round : ℝ → Bool)
    (hround : round 1 = true ∨ round 0 = false) :
    ∃ (m n : ℕ) (N : LidNetwork (Fin m) (Fin n) (Fin 2)) (x_opt : Fin n → ℝ),
      (∀ t, 0 < N.finCap (N.parent t)) ∧ (∀ t, 0 < N.finCap (N.child t)) ∧
      (∀ t, N.cap (N.child t) ≠ ⊤) ∧
      (∀ t, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t)) ∧ (∀ t, N.beta t = 0) ∧
      (∃ x y, N.IsBidFeasible x y) ∧ N.IsLidFeasible x_opt ∧
      (∀ x, N.IsLidFeasible x → N.obj x_opt ≤ N.obj x) ∧
      (∀ x, ¬ N.IsBidFeasible x (fun t ↦ round (x_opt (N.child t) / N.finCap (N.child t)))) ∧
      (∀ x, ¬ N.IsBidFeasible x
        (fun t ↦ round (x_opt (N.parent t) / N.finCap (N.parent t)))) := by
  rcases hround with h1 | h0
  · refine ⟨13, 16, counter1Network, counter1LpOptFlow,
      fun t ↦ by fin_cases t <;> simp [counter1Network],
      fun t ↦ by fin_cases t <;> simp [counter1Network],
      fun t ↦ by fin_cases t <;> simp [counter1Network],
      fun t ↦ by fin_cases t <;> simp [counter1Network],
      fun t ↦ by fin_cases t <;> simp [counter1Network],
      ⟨_, _, counter1Network_bidFeasible⟩, counter1Network_lidOpt_saturates.1,
      fun x hx ↦ counter1Network_lidOpt_saturates.2.1.trans_le
        (counter1Network_lidOpt_saturates.2.2.1 x hx), fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · have hy1 := counter1Network_false_of_bidFeasible hx
      simp [counter1Network, counter1LpOptFlow, h1] at hy1
  · refine ⟨10, 12, counter2Network, counter2LpOptFlow,
      fun t ↦ by fin_cases t <;> simp [counter2Network],
      fun t ↦ by fin_cases t <;> simp [counter2Network],
      fun t ↦ by fin_cases t <;> simp [counter2Network],
      fun t ↦ by fin_cases t <;> simp [counter2Network]; norm_num,
      fun t ↦ by fin_cases t <;> simp [counter2Network],
      ⟨_, _, counter2Network_bidFeasible⟩, counter2Network_lidOpt_zero_pair1.1,
      fun x hx ↦ counter2Network_lidOpt_zero_pair1.2.1.trans_le
        (counter2Network_lidOpt_zero_pair1.2.2.1 x hx), fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · have hy1 := counter2Network_true_of_bidFeasible hx
      simp [counter2Network, counter2LpOptFlow, h0] at hy1

/-- No deterministic weak threshold `τ : ℝ` (`decide (τ ≤ p)`) guarantees `BIDM` feasibility. -/
theorem no_universal_deterministic_threshold_ge (τ : ℝ) :
    ∃ (m n : ℕ) (N : LidNetwork (Fin m) (Fin n) (Fin 2)) (x_opt : Fin n → ℝ),
      (∀ t, 0 < N.finCap (N.parent t)) ∧ (∀ t, 0 < N.finCap (N.child t)) ∧
      (∀ t, N.cap (N.child t) ≠ ⊤) ∧
      (∀ t, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t)) ∧ (∀ t, N.beta t = 0) ∧
      (∃ x y, N.IsBidFeasible x y) ∧ N.IsLidFeasible x_opt ∧
      (∀ x, N.IsLidFeasible x → N.obj x_opt ≤ N.obj x) ∧
      (∀ x, ¬ N.IsBidFeasible x
        (fun t ↦ decide (τ ≤ x_opt (N.child t) / N.finCap (N.child t)))) ∧
      (∀ x, ¬ N.IsBidFeasible x
        (fun t ↦ decide (τ ≤ x_opt (N.parent t) / N.finCap (N.parent t)))) :=
  no_universal_deterministic_round (fun p ↦ decide (τ ≤ p)) <|
    if h : τ ≤ 1 then .inl (decide_eq_true h) else .inr (decide_eq_false (by linarith))

/-- No deterministic strict threshold `τ : ℝ` (`decide (τ < p)`) guarantees `BIDM` feasibility. -/
theorem no_universal_deterministic_threshold_gt (τ : ℝ) :
    ∃ (m n : ℕ) (N : LidNetwork (Fin m) (Fin n) (Fin 2)) (x_opt : Fin n → ℝ),
      (∀ t, 0 < N.finCap (N.parent t)) ∧ (∀ t, 0 < N.finCap (N.child t)) ∧
      (∀ t, N.cap (N.child t) ≠ ⊤) ∧
      (∀ t, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t)) ∧ (∀ t, N.beta t = 0) ∧
      (∃ x y, N.IsBidFeasible x y) ∧ N.IsLidFeasible x_opt ∧
      (∀ x, N.IsLidFeasible x → N.obj x_opt ≤ N.obj x) ∧
      (∀ x, ¬ N.IsBidFeasible x
        (fun t ↦ decide (τ < x_opt (N.child t) / N.finCap (N.child t)))) ∧
      (∀ x, ¬ N.IsBidFeasible x
        (fun t ↦ decide (τ < x_opt (N.parent t) / N.finCap (N.parent t)))) :=
  no_universal_deterministic_round (fun p ↦ decide (τ < p)) <|
    if h : τ < 1 then .inl (decide_eq_true h) else .inr (decide_eq_false (by linarith))

/-! ### 3. Arbitrarily Bad LP Lower Bound and Randomized Rounding Upper Bound Networks -/

/-- Four-node, five-arc network with bypass `(M, 2)` on arc `0 → 3`. -/
noncomputable def badBoundLpNetwork (M : ℝ) : LidNetwork (Fin 4) (Fin 5) (Fin 1) :=
  { graph := { src := ![0, 0, 0, 1, 2], tgt := ![1, 2, 3, 3, 3] }
    supply := ![2, 0, 0, -2], sum_supply_eq_zero := by simp [Fin.sum_univ_four]
    cost := ![0, 0, M, 0, 0], cap := ![(1 : ℝ), (1 : ℝ), (2 : ℝ), (2 : ℝ), (2 : ℝ)]
    cap_nonneg := fun e ↦ by fin_cases e <;> simp
    parent := ![3], child := ![4], alpha := ![1], beta := ![0]
    parent_injective := fun i j _ ↦ Subsingleton.elim i j
    child_injective := fun i j _ ↦ Subsingleton.elim i j
    parent_ne_child := fun i j ↦ by fin_cases i; fin_cases j; decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t; simp; linarith }

/-- The independent arcs of `badBoundLpNetwork M` form a connected spanning subgraph. -/
theorem badBoundLpNetwork_connected_indep (M : ℝ) :
    ((badBoundLpNetwork M).arcSubgraph (badBoundLpNetwork M).indepArcs).Connected :=
  connected_fourNode_indep (badBoundLpNetwork M) rfl rfl rfl rfl

/-- Arbitrarily bad LP relaxation lower bound on `badBoundLpNetwork M` (`0 ≤ M`). -/
theorem badBoundLpNetwork_gap {M : ℝ} (hM : 0 ≤ M) :
    (badBoundLpNetwork M).IsLidFeasible ![1, 1, 0, 1, 1] ∧
      (badBoundLpNetwork M).obj ![1, 1, 0, 1, 1] = 0 ∧
      (∀ x, (badBoundLpNetwork M).IsLidFeasible x → 0 ≤ (badBoundLpNetwork M).obj x) ∧
      (badBoundLpNetwork M).IsBidFeasible ![1, 0, 1, 1, 0] (fun _ ↦ false) ∧
      (badBoundLpNetwork M).obj ![1, 0, 1, 1, 0] = M ∧
      (∀ x y, (badBoundLpNetwork M).IsBidFeasible x y → M ≤ (badBoundLpNetwork M).obj x) := by
  have hobj (x : Fin 5 → ℝ) : (badBoundLpNetwork M).obj x = M * x 2 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_five, badBoundLpNetwork]
  refine ⟨?_, by simp [hobj], fun x hx ↦ ?_, ?_, by simp [hobj], fun x y hxy ↦ ?_⟩
  · rw [LidNetwork.isLidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundLpNetwork],
      fun t ↦ by fin_cases t; simp [badBoundLpNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, badBoundLpNetwork] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff] at hx; rw [hobj]; exact mul_nonneg hM (hx.2.1 2).1
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundLpNetwork],
      fun t ↦ by fin_cases t; simp [badBoundLpNetwork],
      fun t ↦ by fin_cases t; simp [badBoundLpNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, badBoundLpNetwork] <;> norm_num
  · have hxy' := ((badBoundLpNetwork M).isBidFeasible_iff x y).mp hxy
    have h1 := flow_at hxy'.1 1; have h3 := flow_at hxy'.1 3
    simp [Fin.sum_univ_five, LidNetwork.incMatrix_apply, badBoundLpNetwork] at h1 h3
    have hx0 := WithTop.coe_le_coe.mp (hxy'.2.1 0).2
    have hy0 : y 0 = false := by
      by_contra hy0; have hp := (hxy.parent_eq_finCap_of_true (Bool.eq_true_of_not_eq_false hy0)).2
      simp [badBoundLpNetwork] at hp; linarith
    have hx4 : x 4 = 0 := by simpa [badBoundLpNetwork] using hxy.child_eq_zero_of_false hy0
    rw [hobj]; nlinarith

/-- Four-node, five-arc network with supplies `+4`/`-4`, parent `(1, 4)`, child `(0, 4)`, and
bypass `(M, 4)`. -/
noncomputable def badBoundRrPaperNetwork (M : ℝ) : LidNetwork (Fin 4) (Fin 5) (Fin 1) :=
  { graph := { src := ![0, 0, 0, 1, 2], tgt := ![1, 2, 3, 3, 3] }
    supply := ![4, 0, 0, -4], sum_supply_eq_zero := by simp [Fin.sum_univ_four]
    cost := ![0, 0, M, 1, 0], cap := ![⊤, ⊤, (4 : ℝ), (4 : ℝ), (4 : ℝ)]
    cap_nonneg := fun e ↦ by fin_cases e <;> simp
    parent := ![3], child := ![4], alpha := ![1], beta := ![0]
    parent_injective := fun i j _ ↦ Subsingleton.elim i j
    child_injective := fun i j _ ↦ Subsingleton.elim i j
    parent_ne_child := fun i j ↦ by fin_cases i; fin_cases j; decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t; simp; linarith }

/-- The independent arcs of `badBoundRrPaperNetwork M` form a connected spanning subgraph. -/
theorem badBoundRrPaperNetwork_connected_indep (M : ℝ) :
    ((badBoundRrPaperNetwork M).arcSubgraph (badBoundRrPaperNetwork M).indepArcs).Connected :=
  connected_fourNode_indep (badBoundRrPaperNetwork M) rfl rfl rfl rfl

/-- For `M > 1 / 2`, `![2, 2, 0, 2, 2]` is the unique optimal `LIDM` flow on
`badBoundRrPaperNetwork M` (cost `2`, half-saturating both parent and child). -/
theorem badBoundRrPaperNetwork_lidOpt_unique {M : ℝ} (hM : 1 / 2 < M) :
    (badBoundRrPaperNetwork M).IsLidFeasible ![2, 2, 0, 2, 2] ∧
      (badBoundRrPaperNetwork M).obj ![2, 2, 0, 2, 2] = 2 ∧
      ∀ x, (badBoundRrPaperNetwork M).IsLidFeasible x →
        2 ≤ (badBoundRrPaperNetwork M).obj x ∧
          ((badBoundRrPaperNetwork M).obj x ≤ 2 → x = ![2, 2, 0, 2, 2]) := by
  have hobj (x : Fin 5 → ℝ) : (badBoundRrPaperNetwork M).obj x = M * x 2 + x 3 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_five, badBoundRrPaperNetwork]
  refine ⟨?_, by simp [hobj], fun x hx ↦ ?_⟩
  · rw [LidNetwork.isLidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundRrPaperNetwork] <;> norm_cast,
      fun t ↦ by fin_cases t; simp [badBoundRrPaperNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, badBoundRrPaperNetwork] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff] at hx
    have h1 := flow_at hx.1 1; have h2 := flow_at hx.1 2; have h3 := flow_at hx.1 3
    have hl := hx.2.2 0; have hx2_0 := (hx.2.1 2).1
    simp [Fin.sum_univ_five, LidNetwork.incMatrix_apply, badBoundRrPaperNetwork] at h1 h2 h3 hl
    rw [hobj]; refine ⟨by nlinarith, fun hle ↦ ?_⟩
    have hx2_eq : x 2 = 0 := by nlinarith
    rw [hx2_eq, mul_zero, zero_add] at hle
    have hx3_eq : x 3 = 2 := by linarith
    ext e; fin_cases e <;> simp <;> linarith

/-- Counterexample on `badBoundRrPaperNetwork M` (`1 < M`): on `y 0 = false`, `![4, 0, 0, 4, 0]`
has cost `4 < 4 * M` and strictly unsaturated `![3, 0, 1, 3, 0]` has cost `M + 3 < 4 * M`. -/
theorem badBoundRrPaperNetwork_false_branch_lt_four_mul {M : ℝ} (hM : 1 < M) :
    (badBoundRrPaperNetwork M).IsBidFeasible ![4, 0, 0, 4, 0] (fun _ ↦ false) ∧
      (badBoundRrPaperNetwork M).obj ![4, 0, 0, 4, 0] = 4 ∧ 4 < 4 * M ∧
      (badBoundRrPaperNetwork M).IsBidFeasible ![3, 0, 1, 3, 0] (fun _ ↦ false) ∧
      (![3, 0, 1, 3, 0] : Fin 5 → ℝ) ((badBoundRrPaperNetwork M).parent 0) <
        (badBoundRrPaperNetwork M).finCap ((badBoundRrPaperNetwork M).parent 0) ∧
      (badBoundRrPaperNetwork M).obj ![3, 0, 1, 3, 0] = M + 3 ∧ M + 3 < 4 * M := by
  have hobj (x : Fin 5 → ℝ) : (badBoundRrPaperNetwork M).obj x = M * x 2 + x 3 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_five, badBoundRrPaperNetwork]
  refine ⟨?_, by simp [hobj], by linarith, ?_,
    by simp [badBoundRrPaperNetwork]; norm_num, by simp [hobj], by linarith⟩
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundRrPaperNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrPaperNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrPaperNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, badBoundRrPaperNetwork]
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundRrPaperNetwork]; norm_cast,
      fun t ↦ by fin_cases t; simp [badBoundRrPaperNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrPaperNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, badBoundRrPaperNetwork] <;> norm_num

/-- Repaired five-node, seven-arc network (`M > 2`) with arbitrarily large gap `M - 2` on
`y = true` versus the `BIDM` optimum `2` on `y = false`. -/
noncomputable def badBoundRrRepairedNetwork (M : ℝ) : LidNetwork (Fin 5) (Fin 7) (Fin 1) :=
  { graph := { src := ![0, 1, 1, 4, 0, 2, 0], tgt := ![1, 3, 4, 3, 2, 3, 3] }
    supply := ![2, 0, 0, -2, 0], sum_supply_eq_zero := by simp [Fin.sum_univ_five]
    cost := ![0, 0, M, 0, 0, 0, 2], cap := ![(2 : ℝ), (1 : ℝ), ⊤, ⊤, ⊤, (2 : ℝ), ⊤]
    cap_nonneg := fun e ↦ by fin_cases e <;> simp
    parent := ![0], child := ![5], alpha := ![1], beta := ![0]
    parent_injective := fun i j _ ↦ Subsingleton.elim i j
    child_injective := fun i j _ ↦ Subsingleton.elim i j
    parent_ne_child := fun i j ↦ by fin_cases i; fin_cases j; decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t; simp; linarith }

/-- Unique optimal `LIDM` flow on `badBoundRrRepairedNetwork M` (`0 < M`). -/
def badBoundRrRepairedLpOpt : Fin 7 → ℝ := ![1, 1, 0, 0, 1, 1, 0]

/-- The independent arcs of `badBoundRrRepairedNetwork M` form a connected spanning subgraph. -/
theorem badBoundRrRepairedNetwork_connected_indep (M : ℝ) :
    ((badBoundRrRepairedNetwork M).arcSubgraph
      (badBoundRrRepairedNetwork M).indepArcs).Connected := by
  refine connected_arcSubgraph_of_reachable (badBoundRrRepairedNetwork M) 3 fun v ↦ ?_
  have hmem (e : Fin 7) (h : e ≠ 0 ∧ e ≠ 5) : e ∈ (badBoundRrRepairedNetwork M).indepArcs := by
    rw [LidNetwork.mem_indepArcs, LidNetwork.isIndepArc_iff, LidNetwork.isInterdepArc_iff,
      LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]; push Not
    exact ⟨fun t ↦ by fin_cases t; exact h.1.symm, fun t ↦ by fin_cases t; exact h.2.symm⟩
  have hr (e : Fin 7) (h : e ≠ 0 ∧ e ≠ 5) :=
    reachable_of_mem_arcSubgraph (badBoundRrRepairedNetwork M) (hmem e h)
  fin_cases v
  · exact (hr 6 (by decide)).symm
  · exact (hr 1 (by decide)).symm
  · exact (hr 6 (by decide)).symm.trans (hr 4 (by decide))
  · exact Graph.Reachable.refl (Set.mem_univ _)
  · exact (hr 3 (by decide)).symm

/-- For `M > 0`, `badBoundRrRepairedLpOpt` is the unique optimal `LIDM` flow and every scheme
(`RR-Child(ε)`, `RR-Parent(ε)` for `ε ≤ 1 / 2`, and `RR-Fair`) assigns probability `1 / 2` to
`fun _ ↦ true`. -/
theorem badBoundRrRepairedNetwork_lidOpt_unique {M : ℝ} (hM : 0 < M) :
    (badBoundRrRepairedNetwork M).IsLidFeasible badBoundRrRepairedLpOpt ∧
      (badBoundRrRepairedNetwork M).obj badBoundRrRepairedLpOpt = 0 ∧
      (∀ x, (badBoundRrRepairedNetwork M).IsLidFeasible x →
        0 ≤ (badBoundRrRepairedNetwork M).obj x ∧
          ((badBoundRrRepairedNetwork M).obj x ≤ 0 → x = badBoundRrRepairedLpOpt)) ∧
      ∀ {ε : ℝ}, ε ≤ 1 / 2 →
        rrRealizationProb ((badBoundRrRepairedNetwork M).rrChildProb ε badBoundRrRepairedLpOpt)
            (fun _ ↦ true) = 1 / 2 ∧
          rrRealizationProb ((badBoundRrRepairedNetwork M).rrParentProb ε badBoundRrRepairedLpOpt)
            (fun _ ↦ true) = 1 / 2 ∧
          rrRealizationProb rrFairProb (fun _ : Fin 1 ↦ true) = 1 / 2 := by
  have hobj (x : Fin 7 → ℝ) : (badBoundRrRepairedNetwork M).obj x = M * x 2 + 2 * x 6 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_succ, badBoundRrRepairedNetwork]
  refine ⟨?_, by simp [hobj, badBoundRrRepairedLpOpt], fun x hx ↦ ?_, fun {ε} hε ↦ ?_⟩
  · rw [LidNetwork.isLidFeasible_iff]
    refine ⟨?_,
      fun e ↦ by fin_cases e <;> simp [badBoundRrRepairedNetwork, badBoundRrRepairedLpOpt],
      fun t ↦ by fin_cases t; simp [badBoundRrRepairedNetwork, badBoundRrRepairedLpOpt]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      LidNetwork.incMatrix_apply, badBoundRrRepairedNetwork, badBoundRrRepairedLpOpt] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff] at hx
    have h0 := flow_at hx.1 0; have h1 := flow_at hx.1 1; have h2 := flow_at hx.1 2
    have h3 := flow_at hx.1 3; have h4 := flow_at hx.1 4; have hl := hx.2.2 0
    have hx1 := WithTop.coe_le_coe.mp (hx.2.1 1).2; have hx2 := (hx.2.1 2).1
    have hx6 := (hx.2.1 6).1
    simp [Fin.sum_univ_succ, LidNetwork.incMatrix_apply,
      badBoundRrRepairedNetwork] at h0 h1 h2 h3 h4 hl
    rw [hobj]; refine ⟨by nlinarith, fun hle ↦ ?_⟩
    have hx2_eq : x 2 = 0 := by nlinarith
    rw [hx2_eq, mul_zero, zero_add] at hle
    have hx6_eq : x 6 = 0 := by linarith
    ext e; fin_cases e <;> simp [badBoundRrRepairedLpOpt] <;> linarith
  · have hclamp : rrClamp ε 2⁻¹ = 2⁻¹ := by
      simpa using rrClamp_eq_self (1 / 2) hε (by linarith : (1 : ℝ) / 2 ≤ 1 - ε)
    exact ⟨by simp [rrRealizationProb_apply, LidNetwork.rrChildProb_apply,
        badBoundRrRepairedNetwork, badBoundRrRepairedLpOpt, hclamp],
      by simp [rrRealizationProb_apply, LidNetwork.rrParentProb_apply,
        badBoundRrRepairedNetwork, badBoundRrRepairedLpOpt, hclamp],
      by simp [rrRealizationProb_apply]⟩

/-- For `M > 2` on `badBoundRrRepairedNetwork M`, the optimal `BIDM` objective is `2`
(`y = false`), whereas `y = true` is `BIDM`-feasible with minimum objective `M`. -/
theorem badBoundRrRepairedNetwork_true_branch_ge {M : ℝ} (hM : 2 < M) :
    (badBoundRrRepairedNetwork M).IsBidFeasible ![1, 1, 0, 0, 0, 0, 1] (fun _ ↦ false) ∧
      (badBoundRrRepairedNetwork M).obj ![1, 1, 0, 0, 0, 0, 1] = 2 ∧
      (∀ x y, (badBoundRrRepairedNetwork M).IsBidFeasible x y →
        2 ≤ (badBoundRrRepairedNetwork M).obj x) ∧
      (badBoundRrRepairedNetwork M).IsBidFeasible ![2, 1, 1, 1, 0, 0, 0] (fun _ ↦ true) ∧
      (badBoundRrRepairedNetwork M).obj ![2, 1, 1, 1, 0, 0, 0] = M ∧
      (∀ x, (badBoundRrRepairedNetwork M).IsBidFeasible x (fun _ ↦ true) →
        M ≤ (badBoundRrRepairedNetwork M).obj x) := by
  have hobj (x : Fin 7 → ℝ) : (badBoundRrRepairedNetwork M).obj x = M * x 2 + 2 * x 6 := by
    simp [LidNetwork.obj_def, Fin.sum_univ_succ, badBoundRrRepairedNetwork]
  refine ⟨?_, by simp [hobj], fun x y hxy ↦ ?_, ?_, by simp [hobj], fun x hx ↦ ?_⟩
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundRrRepairedNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrRepairedNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrRepairedNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      LidNetwork.incMatrix_apply, badBoundRrRepairedNetwork] <;> norm_num
  · have hxy' := ((badBoundRrRepairedNetwork M).isBidFeasible_iff x y).mp hxy
    have h1 := flow_at hxy'.1 1; have h3 := flow_at hxy'.1 3; have h4 := flow_at hxy'.1 4
    simp [Fin.sum_univ_succ, LidNetwork.incMatrix_apply, badBoundRrRepairedNetwork] at h1 h3 h4
    have hx1 := WithTop.coe_le_coe.mp (hxy'.2.1 1).2
    have hx2 := (hxy'.2.1 2).1; have hx6 := (hxy'.2.1 6).1
    rw [hobj]; cases hy0 : y 0
    · have hx5 : x 5 = 0 := by
        simpa [badBoundRrRepairedNetwork] using hxy.child_eq_zero_of_false hy0
      nlinarith
    · have hp := (hxy.parent_eq_finCap_of_true hy0).2
      simp [badBoundRrRepairedNetwork] at hp; nlinarith
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [badBoundRrRepairedNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrRepairedNetwork],
      fun t ↦ by fin_cases t; simp [badBoundRrRepairedNetwork]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      LidNetwork.incMatrix_apply, badBoundRrRepairedNetwork] <;> norm_num
  · have hx' := ((badBoundRrRepairedNetwork M).isBidFeasible_iff x _).mp hx
    have h1 := flow_at hx'.1 1; have hp := (hx.parent_eq_finCap_of_true (t := 0) rfl).2
    have hx1 := WithTop.coe_le_coe.mp (hx'.2.1 1).2; have hx6 := (hx'.2.1 6).1
    simp [Fin.sum_univ_succ, LidNetwork.incMatrix_apply, badBoundRrRepairedNetwork] at h1 hp
    rw [hobj]; nlinarith

end Papers.arxiv_2102_05248
