module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2111_09989.Defs
public import Papers.arxiv_2111_09989.LogLikelihood
public import Papers.arxiv_2111_09989.OrderStats

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.StoppedValue

/-!
# Stopping Rules, Decision Rules, Proposition 3.1, and Exponential Consistency

Formalizes Section 3.2 and the definitions of Section 3.3 of Aristomenis Tsopelakos and Georgios
Fellouris, *Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989`), under
standard Lean axioms: the clamped top-`k` decision rule, the gap, intersection, and
gap-intersection stopping rules, Proposition 3.1 familywise error bounds for arbitrary sampling
rules, tail-event inclusions for upper-bound analysis, and exponential consistency.

## Main declarations

* **Decision rule**: `paperDecisionRule`, `paperDecisionRule_def`,
  `paperDecisionRule_eq_topK_of_eq`, `paperDecisionRule_eq_filter_pos_of_zero_M`,
  `measurable_paperDecisionRule`, `paperDecisionRule_mem_admissibleSets`,
  `isDecisionRule_paperDecisionRule`.
* **First hitting times**: `firstHit`, `firstHit_def`, `one_le_firstHit`, `firstHit_le_iff`,
  `firstHit_gt_iff`, `firstHit_eq_coe_imp`, `firstHit_lt_top_imp`, `isStoppingRule_firstHit`.
* **Stopping conditions and rules**: `gapStopCond`, `intersectionStopCond`, `giStopCond`,
  `gapStoppingRule`, `intersectionStoppingRule`, `giStoppingRule`,
  `giStoppingRule_eq_intersectionStoppingRule`, `gapThreshold`, `giThresholdA`, `giThresholdB`,
  `giThresholdC`, `giThresholdD`, `paperStoppingRule`, and their `IsStoppingRule` proofs.
* **Proposition 3.1**: `satisfiesErrorConstraints_gapStoppingRule`,
  `satisfiesErrorConstraints_giStoppingRule`, `satisfiesErrorConstraints_paperStoppingRule`.
* **Tail-event inclusions**: `gapStoppingRule_gt_imp_exists_pairLLR_lt`,
  `giStoppingRule_gt_imp_of_lt_lt`, `giStoppingRule_gt_imp_of_card_eq_l`,
  `giStoppingRule_gt_imp_of_card_eq_u`.
* **Exponential consistency**: `consistencyTime`, `consistencyTime_def`, `consistencyTime_gt_iff`,
  `IsExpConsistentUnder`, `isExpConsistentUnder_def`, `IsExpConsistent`, `isExpConsistent_def`.

## Source correspondence

* `arxiv.tex`:
  - Section 3.2 (`\label{subsec:stop_deci}`, lines 267–324): `\label{gap}`, and Proposition 3.1.
  - Section 3.3 (lines 334–340): `consistencyTime`, `IsExpConsistentUnder`,
    `IsExpConsistent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09989

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Paper decision rule -/

section DecisionRule

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- The clamped top-`k` decision rule `\Delta_n^R` declaring the `(p^R(n) ∨ l) ∧ u` sources with
the largest local log-likelihood ratios as anomalous. -/
noncomputable def paperDecisionRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) (ω : Ω) : Finset (Fin prob.M) :=
  clampedTopK (fun i ↦ localLLR prob S R i n ω) prob.l prob.u

/-- Definitional unfolding of `paperDecisionRule`. -/
theorem paperDecisionRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    paperDecisionRule prob S R n ω =
      clampedTopK (fun i ↦ localLLR prob S R i n ω) prob.l prob.u := by rfl

/-- When `l = u`, `paperDecisionRule` selects the top `l` sources by local LLR. -/
theorem paperDecisionRule_eq_topK_of_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hlu : prob.l = prob.u) (n : ℕ) (ω : Ω) :
    paperDecisionRule prob S R n ω = topK (fun i ↦ localLLR prob S R i n ω) prob.l := by
  rw [paperDecisionRule_def, clampedTopK_eq_topK_of_eq _ hlu]

/-- When `l = 0` and `u = M`, `paperDecisionRule` selects all sources with strictly positive
local LLR. -/
theorem paperDecisionRule_eq_filter_pos_of_zero_M (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M)) (hl : prob.l = 0)
    (hu : prob.u = prob.M) (n : ℕ) (ω : Ω) :
    paperDecisionRule prob S R n ω =
      Finset.univ.filter (fun i : Fin prob.M ↦ 0 < localLLR prob S R i n ω) := by
  rw [paperDecisionRule_def, hl, hu, clampedTopK_eq_filter_pos_of_zero_M]

/-- At every time `n`, `paperDecisionRule prob S R n` is `ℱ_n^R`-measurable. -/
theorem measurable_paperDecisionRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (paperDecisionRule prob S R n) := by
  rw [show paperDecisionRule prob S R n =
      fun ω ↦ clampedTopK (fun i ↦ localLLR prob S R i n ω) prob.l prob.u from
    funext fun ω ↦ paperDecisionRule_def prob S R n ω]
  exact measurable_clampedTopK (fun i ↦ measurable_localLLR prob S R i n) prob.l prob.u

/-- `paperDecisionRule` always outputs an admissible subset of `Fin prob.M`. -/
theorem paperDecisionRule_mem_admissibleSets (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    paperDecisionRule prob S R n ω ∈ prob.admissibleSets := by
  rw [paperDecisionRule_def, AnomalyProblem.mem_admissibleSets_iff]
  exact clampedTopK_card_mem _ prob.hl_le prob.hu_le

/-- `paperDecisionRule` is a valid decision rule for every sampling rule `R`. -/
theorem isDecisionRule_paperDecisionRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) :
    IsDecisionRule prob S R (paperDecisionRule prob S R) :=
  ⟨fun n ↦ measurable_paperDecisionRule prob S R n,
   fun n ω ↦ paperDecisionRule_mem_admissibleSets prob S R n ω⟩

end DecisionRule

/-! ### First hitting times in `WithTop ℕ` -/

section FirstHit

variable {Ω : Type*}

/-- First hitting time `inf {n ≥ 1 : P n ω}` valued in `WithTop ℕ`. -/
noncomputable def firstHit (P : ℕ → Ω → Prop) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ P n ω}

/-- Definitional unfolding of `firstHit`. -/
theorem firstHit_def (P : ℕ → Ω → Prop) (ω : Ω) : firstHit P ω =
    sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ P n ω} := by rfl

/-- Every `firstHit` time is at least `1`. -/
theorem one_le_firstHit (P : ℕ → Ω → Prop) (ω : Ω) : (1 : WithTop ℕ) ≤ firstHit P ω := by
  rw [firstHit_def]
  refine le_sInf fun t ht ↦ ?_
  rcases ht with ⟨n, hn1, rfl, _⟩
  exact WithTop.coe_le_coe.mpr hn1

/-- `firstHit P ω ≤ n` iff `P k ω` holds for some `1 ≤ k ≤ n`. -/
theorem firstHit_le_iff (P : ℕ → Ω → Prop) (ω : Ω) (n : ℕ) :
    firstHit P ω ≤ (n : WithTop ℕ) ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ P k ω := by
  classical
  rw [firstHit_def]
  constructor
  · intro hle
    have hne : {t : WithTop ℕ | ∃ m : ℕ, 1 ≤ m ∧ t = (m : WithTop ℕ) ∧ P m ω}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hle
      have htop : (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ) := by
        simpa only [WithTop.sInf_empty] using hle
      exact (WithTop.coe_lt_top n).not_ge htop
    have hex : ∃ m : ℕ, 1 ≤ m ∧ P m ω := by
      rcases hne with ⟨_, m, hm1, _, hmP⟩; exact ⟨m, hm1, hmP⟩
    let k := Nat.find hex
    have hk : 1 ≤ k ∧ P k ω := Nat.find_spec hex
    have hkle : (k : WithTop ℕ) ≤
        sInf {t : WithTop ℕ | ∃ m : ℕ, 1 ≤ m ∧ t = (m : WithTop ℕ) ∧ P m ω} := by
      refine le_sInf fun t ht ↦ ?_
      rcases ht with ⟨m, hm1, rfl, hmP⟩
      exact WithTop.coe_le_coe.mpr (Nat.find_min' hex ⟨hm1, hmP⟩)
    exact ⟨k, hk.1, WithTop.coe_le_coe.mp (hkle.trans hle), hk.2⟩
  · rintro ⟨k, hk1, hkn, hkP⟩
    have hmem : (k : WithTop ℕ) ∈
        {t : WithTop ℕ | ∃ m : ℕ, 1 ≤ m ∧ t = (m : WithTop ℕ) ∧ P m ω} :=
      ⟨k, hk1, rfl, hkP⟩
    exact (sInf_le hmem).trans (WithTop.coe_le_coe.mpr hkn)

/-- `n < firstHit P ω` iff `P k ω` fails for every `1 ≤ k ≤ n`. -/
theorem firstHit_gt_iff (P : ℕ → Ω → Prop) (ω : Ω) (n : ℕ) :
    (n : WithTop ℕ) < firstHit P ω ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ P k ω := by
  rw [← not_le, firstHit_le_iff]; push Not; rfl

/-- If `firstHit P ω = n`, then `1 ≤ n` and `P n ω` holds. -/
theorem firstHit_eq_coe_imp {P : ℕ → Ω → Prop} {ω : Ω} {n : ℕ}
    (h : firstHit P ω = (n : WithTop ℕ)) : 1 ≤ n ∧ P n ω := by
  obtain ⟨k, hk1, hkn, hkP⟩ := (firstHit_le_iff P ω n).mp h.le
  have hle : firstHit P ω ≤ (k : WithTop ℕ) := (firstHit_le_iff P ω k).mpr ⟨k, hk1, le_rfl, hkP⟩
  rw [h] at hle
  have hnk : n ≤ k := WithTop.coe_le_coe.mp hle
  have heq : k = n := le_antisymm hkn hnk
  exact heq ▸ ⟨hk1, hkP⟩

/-- If `firstHit P ω < ⊤`, then `firstHit P ω = n` for some `n ≥ 1` with `P n ω`. -/
theorem firstHit_lt_top_imp {P : ℕ → Ω → Prop} {ω : Ω} (h : firstHit P ω < ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ firstHit P ω = (n : WithTop ℕ) ∧ P n ω := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp h)
  obtain ⟨hn1, hnP⟩ := firstHit_eq_coe_imp hn.symm
  exact ⟨n, hn1, hn.symm, hnP⟩

/-- Pointwise equivalence of predicates for `n ≥ 1` yields equal first hitting times. -/
theorem firstHit_congr {P Q : ℕ → Ω → Prop} {ω : Ω}
    (h : ∀ n : ℕ, 1 ≤ n → (P n ω ↔ Q n ω)) : firstHit P ω = firstHit Q ω := by
  simp only [firstHit_def]
  congr 1; ext t; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨n, hn1, ht, hP⟩ ↦ ⟨n, hn1, ht, (h n hn1).mp hP⟩,
         fun ⟨n, hn1, ht, hQ⟩ ↦ ⟨n, hn1, ht, (h n hn1).mpr hQ⟩⟩

/-- If each stopping event `{ω | P n ω}` (`n ≥ 1`) is `ℱ_n^R`-measurable, then `firstHit P` is a
valid stopping rule for `R`. -/
theorem isStoppingRule_firstHit {𝕊 : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {P : ℕ → Ω → Prop} (hP : ∀ n : ℕ, 1 ≤ n → MeasurableSet[samplingSigma prob S R n] {ω | P n ω}) :
    IsStoppingRule prob S R hR (firstHit P) := by
  refine ⟨fun n ↦ ?_, one_le_firstHit P⟩
  change MeasurableSet[samplingSigma prob S R n] {ω | firstHit P ω ≤ (n : WithTop ℕ)}
  have heq : {ω | firstHit P ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 n, {ω | P k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstHit_le_iff, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk1, hkn, hkP⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hkP⟩,
           fun ⟨k, ⟨hk1, hkn⟩, hkP⟩ ↦ ⟨k, hk1, hkn, hkP⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k hk ↦
    samplingSigma_mono prob S R (Finset.mem_Icc.mp hk).2 _ (hP k (Finset.mem_Icc.mp hk).1)

end FirstHit

/-! ### Stopping conditions, stopping rules, and paper thresholds -/

section StoppingRules

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Gap stopping condition at time `n`: `Λ_{(l)}^R(n) - Λ_{(l+1)}^R(n) ≥ c` in `EReal`. -/
def gapStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  (c : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.l -
    orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1)

/-- Definitional unfolding of `gapStopCond`. -/
theorem gapStopCond_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : ℝ) (n : ℕ) (ω : Ω) :
    gapStopCond prob S R c n ω = ((c : EReal) ≤
      orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.l -
      orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1)) := by rfl

private lemma measurableSet_le' {α β : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [OpensMeasurableSpace β] {f g : α → β}
    (hf : Measurable[mα] f) (hg : Measurable[mα] g) :
    MeasurableSet[mα] {a | f a ≤ g a} := by
  let _ : MeasurableSpace α := mα
  exact measurableSet_le hf hg

/-- `gapStopCond` defines an `ℱ_n^R`-measurable event at every time `n`. -/
theorem measurableSet_gapStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : ℝ) (n : ℕ) :
    MeasurableSet[samplingSigma prob S R n] {ω | gapStopCond prob S R c n ω} :=
  measurableSet_le' (mα := samplingSigma prob S R n) measurable_const
    (measurable_orderStatEReal_sub_succ (fun i ↦ measurable_localLLR prob S R i n) prob.l)

/-- Intersection stopping condition at time `n`: every `Λ_i^R(n)` lies outside `(-a, b)`. -/
def intersectionStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ i : Fin prob.M, localLLR prob S R i n ω ≤ -a ∨ b ≤ localLLR prob S R i n ω

/-- Definitional unfolding of `intersectionStopCond`. -/
theorem intersectionStopCond_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b : ℝ) (n : ℕ) (ω : Ω) :
    intersectionStopCond prob S R a b n ω =
      (∀ i : Fin prob.M, localLLR prob S R i n ω ≤ -a ∨ b ≤ localLLR prob S R i n ω) := by rfl

/-- `intersectionStopCond` defines an `ℱ_n^R`-measurable event at every time `n`. -/
theorem measurableSet_intersectionStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b : ℝ) (n : ℕ) :
    MeasurableSet[samplingSigma prob S R n] {ω | intersectionStopCond prob S R a b n ω} := by
  have heq : {ω | intersectionStopCond prob S R a b n ω} =
      ⋂ i : Fin prob.M, ({ω | localLLR prob S R i n ω ≤ -a} ∪
        {ω | b ≤ localLLR prob S R i n ω}) := by
    ext ω; simp [intersectionStopCond_def]
  rw [heq]
  exact @MeasurableSet.iInter _ _ (samplingSigma prob S R n) _ _ fun i ↦
    (measurableSet_le' (mα := samplingSigma prob S R n) (measurable_localLLR prob S R i n)
      measurable_const).union
      (measurableSet_le' (mα := samplingSigma prob S R n) measurable_const
        (measurable_localLLR prob S R i n))

/-- Gap-intersection stopping condition at time `n` (`\eqref{gap_intersection}`): either the lower
boundary gap-and-threshold condition, the interior intersection condition, or the upper boundary
gap-and-threshold condition holds. -/
def giStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b c d : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  let x := fun i ↦ localLLR prob S R i n ω
  (orderStatEReal x (prob.l + 1) ≤ (-a : EReal) ∧
      (c : EReal) ≤ orderStatEReal x prob.l - orderStatEReal x (prob.l + 1)) ∨
    (prob.l ≤ posCount x ∧ posCount x ≤ prob.u ∧
      ∀ i : Fin prob.M, x i ≤ -a ∨ b ≤ x i) ∨
    ((b : EReal) ≤ orderStatEReal x prob.u ∧
      (d : EReal) ≤ orderStatEReal x prob.u - orderStatEReal x (prob.u + 1))

/-- Definitional unfolding of `giStopCond`. -/
theorem giStopCond_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b c d : ℝ) (n : ℕ) (ω : Ω) :
    giStopCond prob S R a b c d n ω =
      ((orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1) ≤ (-a : EReal) ∧
          (c : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.l -
            orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1)) ∨
        (prob.l ≤ posCount (fun i ↦ localLLR prob S R i n ω) ∧
          posCount (fun i ↦ localLLR prob S R i n ω) ≤ prob.u ∧
          ∀ i : Fin prob.M, localLLR prob S R i n ω ≤ -a ∨ b ≤ localLLR prob S R i n ω) ∨
        ((b : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.u ∧
          (d : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.u -
            orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.u + 1))) := by rfl

/-- `giStopCond` defines an `ℱ_n^R`-measurable event at every time `n`. -/
theorem measurableSet_giStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b c d : ℝ) (n : ℕ) :
    MeasurableSet[samplingSigma prob S R n] {ω | giStopCond prob S R a b c d n ω} := by
  have hX : ∀ i, Measurable[samplingSigma prob S R n] (localLLR prob S R i n) :=
    fun i ↦ measurable_localLLR prob S R i n
  have hb1 : MeasurableSet[samplingSigma prob S R n] {ω |
      orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1) ≤ (-a : EReal) ∧
      (c : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.l -
        orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.l + 1)} :=
    (measurableSet_le' (mα := samplingSigma prob S R n)
      (measurable_orderStatEReal hX (prob.l + 1)) measurable_const).inter
      (measurableSet_le' (mα := samplingSigma prob S R n) measurable_const
        (measurable_orderStatEReal_sub_succ hX prob.l))
  have hb2 : MeasurableSet[samplingSigma prob S R n] {ω |
      prob.l ≤ posCount (fun i ↦ localLLR prob S R i n ω) ∧
      posCount (fun i ↦ localLLR prob S R i n ω) ≤ prob.u ∧
      ∀ i : Fin prob.M, localLLR prob S R i n ω ≤ -a ∨ b ≤ localLLR prob S R i n ω} := by
    have hpc := measurable_posCount hX
    have hl : MeasurableSet[samplingSigma prob S R n]
        {ω | prob.l ≤ posCount (fun i ↦ localLLR prob S R i n ω)} :=
      hpc (MeasurableSet.of_discrete (s := {k : ℕ | prob.l ≤ k}))
    have hu : MeasurableSet[samplingSigma prob S R n]
        {ω | posCount (fun i ↦ localLLR prob S R i n ω) ≤ prob.u} :=
      hpc (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ prob.u}))
    exact hl.inter (hu.inter (measurableSet_intersectionStopCond prob S R a b n))
  have hb3 : MeasurableSet[samplingSigma prob S R n] {ω |
      (b : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.u ∧
      (d : EReal) ≤ orderStatEReal (fun i ↦ localLLR prob S R i n ω) prob.u -
        orderStatEReal (fun i ↦ localLLR prob S R i n ω) (prob.u + 1)} :=
    (measurableSet_le' (mα := samplingSigma prob S R n) measurable_const
      (measurable_orderStatEReal hX prob.u)).inter
      (measurableSet_le' (mα := samplingSigma prob S R n) measurable_const
        (measurable_orderStatEReal_sub_succ hX prob.u))
  exact hb1.union (hb2.union hb3)

/-- When `l = 0` and `u = M`, the gap-intersection stopping condition coincides with the
intersection stopping condition. -/
theorem giStopCond_iff_intersectionStopCond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hl : prob.l = 0) (hu : prob.u = prob.M)
    (a b c d : ℝ) (n : ℕ) (ω : Ω) :
    giStopCond prob S R a b c d n ω ↔ intersectionStopCond prob S R a b n ω := by
  let x : Fin prob.M → ℝ := fun i ↦ localLLR prob S R i n ω
  rw [giStopCond_def, intersectionStopCond_def, hl, hu]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨h3, _⟩)
    · have hall := (orderStatEReal_succ_le_iff_forall_compl_topK (x := x) (Nat.zero_le _)).mp h1
      intro i; exact Or.inl (hall i (by simp))
    · exact h2
    · have hall := (ge_orderStatEReal_iff_forall_topK (x := x) le_rfl).mp h3
      intro i; exact Or.inr (hall i (by simp))
  · intro h; exact Or.inr (Or.inl ⟨Nat.zero_le _, posCount_le x, h⟩)

/-- Gap stopping rule (`\eqref{gap}`): first time `n ≥ 1` where
`Λ_{(l)}^R(n) - Λ_{(l+1)}^R(n) ≥ c`. -/
noncomputable def gapStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : ℝ) : Ω → WithTop ℕ :=
  firstHit (gapStopCond prob S R c)

/-- Definitional unfolding of `gapStoppingRule`. -/
theorem gapStoppingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : ℝ) :
    gapStoppingRule prob S R c = firstHit (gapStopCond prob S R c) := by rfl

/-- `gapStoppingRule` is a valid stopping rule for every sampling rule `R`. -/
theorem isStoppingRule_gapStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (c : ℝ) :
    IsStoppingRule prob S R hR (gapStoppingRule prob S R c) :=
  isStoppingRule_firstHit prob S hR fun n _ ↦ measurableSet_gapStopCond prob S R c n

/-- Intersection stopping rule (`\eqref{intersection}`): first time `n ≥ 1` where every local LLR
lies outside `(-a, b)`. -/
noncomputable def intersectionStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b : ℝ) : Ω → WithTop ℕ :=
  firstHit (intersectionStopCond prob S R a b)

/-- Definitional unfolding of `intersectionStoppingRule`. -/
theorem intersectionStoppingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b : ℝ) :
    intersectionStoppingRule prob S R a b = firstHit (intersectionStopCond prob S R a b) := by rfl

/-- `intersectionStoppingRule` is a valid stopping rule for every sampling rule `R`. -/
theorem isStoppingRule_intersectionStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (a b : ℝ) :
    IsStoppingRule prob S R hR (intersectionStoppingRule prob S R a b) :=
  isStoppingRule_firstHit prob S hR fun n _ ↦ measurableSet_intersectionStopCond prob S R a b n

/-- Gap-intersection stopping rule (`\eqref{gap_intersection}`): first time `n ≥ 1` where
`giStopCond` holds. -/
noncomputable def giStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b c d : ℝ) : Ω → WithTop ℕ :=
  firstHit (giStopCond prob S R a b c d)

/-- Definitional unfolding of `giStoppingRule`. -/
theorem giStoppingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (a b c d : ℝ) :
    giStoppingRule prob S R a b c d = firstHit (giStopCond prob S R a b c d) := by rfl

/-- `giStoppingRule` is a valid stopping rule for every sampling rule `R`. -/
theorem isStoppingRule_giStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (a b c d : ℝ) :
    IsStoppingRule prob S R hR (giStoppingRule prob S R a b c d) :=
  isStoppingRule_firstHit prob S hR fun n _ ↦ measurableSet_giStopCond prob S R a b c d n

/-- When `l = 0` and `u = M`, `giStoppingRule` coincides with `intersectionStoppingRule`. -/
theorem giStoppingRule_eq_intersectionStoppingRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M)) (hl : prob.l = 0)
    (hu : prob.u = prob.M) (a b c d : ℝ) :
    giStoppingRule prob S R a b c d = intersectionStoppingRule prob S R a b :=
  funext fun ω ↦ firstHit_congr fun n _ ↦
    giStopCond_iff_intersectionStopCond prob S R hl hu a b c d n ω

/-- Gap-rule threshold `c = |log(α ∧ β)| + log(l (M - l))` (`\eqref{thresholds_gap}`). -/
noncomputable def gapThreshold (M l : ℕ) (α β : ℝ) : ℝ :=
  |Real.log (min α β)| + Real.log ((l : ℝ) * (M - l : ℝ))

/-- Definitional unfolding of `gapThreshold`. -/
theorem gapThreshold_def (M l : ℕ) (α β : ℝ) :
    gapThreshold M l α β = |Real.log (min α β)| + Real.log ((l : ℝ) * (M - l : ℝ)) := by rfl

/-- Gap-intersection lower threshold `a = |log β| + log M` (`\eqref{thresholds_gi}`). -/
noncomputable def giThresholdA (M : ℕ) (β : ℝ) : ℝ := |Real.log β| + Real.log (M : ℝ)

/-- Definitional unfolding of `giThresholdA`. -/
theorem giThresholdA_def (M : ℕ) (β : ℝ) : giThresholdA M β = |Real.log β| + Real.log (M : ℝ) := by
  rfl

/-- Gap-intersection upper threshold `b = |log α| + log M` (`\eqref{thresholds_gi}`). -/
noncomputable def giThresholdB (M : ℕ) (α : ℝ) : ℝ := |Real.log α| + Real.log (M : ℝ)

/-- Definitional unfolding of `giThresholdB`. -/
theorem giThresholdB_def (M : ℕ) (α : ℝ) : giThresholdB M α = |Real.log α| + Real.log (M : ℝ) := by
  rfl

/-- Gap-intersection lower-gap threshold `c = |log α| + log((M - l) M)`
(`\eqref{thresholds_gi}`). -/
noncomputable def giThresholdC (M l : ℕ) (α : ℝ) : ℝ :=
  |Real.log α| + Real.log (((M - l : ℕ) : ℝ) * (M : ℝ))

/-- Definitional unfolding of `giThresholdC`. -/
theorem giThresholdC_def (M l : ℕ) (α : ℝ) :
    giThresholdC M l α = |Real.log α| + Real.log (((M - l : ℕ) : ℝ) * (M : ℝ)) := by rfl

/-- Gap-intersection upper-gap threshold `d = |log β| + log(u M)` (`\eqref{thresholds_gi}`). -/
noncomputable def giThresholdD (M u : ℕ) (β : ℝ) : ℝ :=
  |Real.log β| + Real.log ((u : ℝ) * (M : ℝ))

/-- Definitional unfolding of `giThresholdD`. -/
theorem giThresholdD_def (M u : ℕ) (β : ℝ) :
    giThresholdD M u β = |Real.log β| + Real.log ((u : ℝ) * (M : ℝ)) := by rfl

/-- For `0 < α, β` with `min α β < 1` and `0 < l < M`, `gapThreshold M l α β` is strictly
positive. -/
theorem gapThreshold_pos {M l : ℕ} (hl0 : 0 < l) (hlM : l < M) {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hmin1 : min α β < 1) :
    0 < gapThreshold M l α β := by
  rw [gapThreshold_def]
  have hmin0 : 0 < min α β := lt_min hα0 hβ0
  have h1 : 0 < |Real.log (min α β)| := abs_pos.mpr (Real.log_neg hmin0 hmin1).ne
  have h2 : (1 : ℝ) ≤ (l : ℝ) * (M - l : ℝ) := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
    have hml1 : (1 : ℝ) ≤ (M : ℝ) - (l : ℝ) := by
      have h : (l : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlM
      linarith
    nlinarith
  linarith [Real.log_nonneg h2]

/-- For `0 < β < 1` and `1 ≤ M`, `giThresholdA M β` is strictly positive. -/
theorem giThresholdA_pos {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < giThresholdA M β := by
  rw [giThresholdA_def]
  have h1 : 0 < |Real.log β| := abs_pos.mpr (Real.log_neg hβ0 hβ1).ne
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith [Real.log_nonneg h2]

/-- For `0 < α < 1` and `1 ≤ M`, `giThresholdB M α` is strictly positive. -/
theorem giThresholdB_pos {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < giThresholdB M α := by
  rw [giThresholdB_def]
  have h1 : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα0 hα1).ne
  have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith [Real.log_nonneg h2]

/-- For `0 < α < 1` and `l < M`, `giThresholdC M l α` is strictly positive. -/
theorem giThresholdC_pos {M l : ℕ} (hlM : l < M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < giThresholdC M l α := by
  rw [giThresholdC_def]
  have h1 : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα0 hα1).ne
  have h2 : (1 : ℝ) ≤ ((M - l : ℕ) : ℝ) * (M : ℝ) := by
    have hml : (1 : ℝ) ≤ ((M - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.zero_le l).trans_lt hlM
    nlinarith
  linarith [Real.log_nonneg h2]

/-- For `0 < β < 1`, `1 ≤ u`, and `1 ≤ M`, `giThresholdD M u β` is strictly positive. -/
theorem giThresholdD_pos {M u : ℕ} (hu : 1 ≤ u) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < giThresholdD M u β := by
  rw [giThresholdD_def]
  have h1 : 0 < |Real.log β| := abs_pos.mpr (Real.log_neg hβ0 hβ1).ne
  have h2 : (1 : ℝ) ≤ (u : ℝ) * (M : ℝ) := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  linarith [Real.log_nonneg h2]

private lemma exp_neg_abs_log_add_log {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) :
    Real.exp (-(|Real.log ε| + Real.log C)) = ε / C := by
  rw [abs_of_neg (Real.log_neg hε0 hε1), neg_add, neg_neg, Real.exp_add, Real.exp_neg,
    Real.exp_log hε0, Real.exp_log hC, div_eq_mul_inv]

/-- Exponential identity for `gapThreshold` when `0 < α, β`, `min α β < 1`, and `0 < l < M`. -/
theorem exp_neg_gapThreshold {M l : ℕ} (hl0 : 0 < l) (hlM : l < M) {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hmin1 : min α β < 1) :
    Real.exp (-gapThreshold M l α β) = min α β / ((l : ℝ) * (M - l : ℝ)) := by
  rw [gapThreshold_def]
  have hml : (0 : ℝ) < (M : ℝ) - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hlM)
  exact exp_neg_abs_log_add_log (lt_min hα0 hβ0) hmin1 (mul_pos (by exact_mod_cast hl0) hml)

/-- Exponential identity for `giThresholdA` when `0 < β < 1` and `1 ≤ M`. -/
theorem exp_neg_giThresholdA {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-giThresholdA M β) = β / (M : ℝ) := by
  rw [giThresholdA_def]
  exact exp_neg_abs_log_add_log hβ0 hβ1 (by exact_mod_cast hM)

/-- Exponential identity for `giThresholdB` when `0 < α < 1` and `1 ≤ M`. -/
theorem exp_neg_giThresholdB {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-giThresholdB M α) = α / (M : ℝ) := by
  rw [giThresholdB_def]
  exact exp_neg_abs_log_add_log hα0 hα1 (by exact_mod_cast hM)

/-- Exponential identity for `giThresholdC` when `0 < α < 1` and `l < M`. -/
theorem exp_neg_giThresholdC {M l : ℕ} (hlM : l < M) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-giThresholdC M l α) = α / (((M - l : ℕ) : ℝ) * (M : ℝ)) := by
  rw [giThresholdC_def]
  have hml : (0 : ℝ) < ((M - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlM
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.zero_le l).trans_lt hlM
  exact exp_neg_abs_log_add_log hα0 hα1 (mul_pos hml hM)

/-- Exponential identity for `giThresholdD` when `0 < β < 1`, `1 ≤ u`, and `1 ≤ M`. -/
theorem exp_neg_giThresholdD {M u : ℕ} (hu : 1 ≤ u) (hM : 1 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.exp (-giThresholdD M u β) = β / ((u : ℝ) * (M : ℝ)) := by
  rw [giThresholdD_def]
  exact exp_neg_abs_log_add_log hβ0 hβ1 (mul_pos (by exact_mod_cast hu) (by exact_mod_cast hM))

/-- Unified stopping rule `T^R` with the Proposition 3.1 thresholds: uses `gapStoppingRule` when
`l = u` and `giStoppingRule` when `l < u`. -/
noncomputable def paperStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (α β : ℝ) : Ω → WithTop ℕ :=
  if prob.l = prob.u then
    gapStoppingRule prob S R (gapThreshold prob.M prob.l α β)
  else
    giStoppingRule prob S R (giThresholdA prob.M β) (giThresholdB prob.M α)
      (giThresholdC prob.M prob.l α) (giThresholdD prob.M prob.u β)

/-- Definitional unfolding of `paperStoppingRule`. -/
theorem paperStoppingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (α β : ℝ) :
    paperStoppingRule prob S R α β =
      if prob.l = prob.u then
        gapStoppingRule prob S R (gapThreshold prob.M prob.l α β)
      else
        giStoppingRule prob S R (giThresholdA prob.M β) (giThresholdB prob.M α)
          (giThresholdC prob.M prob.l α) (giThresholdD prob.M prob.u β) := by rfl

/-- When `l = u`, `paperStoppingRule` reduces to `gapStoppingRule` with `gapThreshold`. -/
theorem paperStoppingRule_of_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hlu : prob.l = prob.u) (α β : ℝ) :
    paperStoppingRule prob S R α β =
      gapStoppingRule prob S R (gapThreshold prob.M prob.l α β) := by
  rw [paperStoppingRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]

/-- When `l < u`, `paperStoppingRule` reduces to `giStoppingRule` with `giThresholdA`..`D`. -/
theorem paperStoppingRule_of_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hlu : prob.l < prob.u) (α β : ℝ) :
    paperStoppingRule prob S R α β =
      giStoppingRule prob S R (giThresholdA prob.M β) (giThresholdB prob.M α)
        (giThresholdC prob.M prob.l α) (giThresholdD prob.M prob.u β) := by
  rw [paperStoppingRule_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne]

/-- `paperStoppingRule` is a valid stopping rule for every sampling rule `R`. -/
theorem isStoppingRule_paperStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (α β : ℝ) :
    IsStoppingRule prob S R hR (paperStoppingRule prob S R α β) := by
  rw [paperStoppingRule_def]
  split_ifs
  · exact isStoppingRule_gapStoppingRule prob S hR _
  · exact isStoppingRule_giStoppingRule prob S hR _ _ _ _

end StoppingRules

/-! ### Proposition 3.1: Familywise error bounds -/

section Proposition31

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma exists_mem_notMem_of_card_le' {α : Type*} {U V : Finset α}
    (hcard : U.card ≤ V.card) {a : α} (haU : a ∈ U) (haV : a ∉ V) :
    ∃ b ∈ V, b ∉ U := by
  classical
  by_contra! hsub
  have hsub_erase : V ⊆ U.erase a := fun b hb ↦
    Finset.mem_erase.mpr ⟨fun hba ↦ haV (hba ▸ hb), hsub b hb⟩
  exact ((Finset.card_le_card hsub_erase).trans_lt (Finset.card_erase_lt_of_mem haU)).not_ge hcard

private lemma measureReal_biUnion_finset_le' {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)

private lemma measureReal_union_le' {μ : Measure Ω} [IsFiniteMeasure μ] (s t : Set Ω) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

/-- Proposition 3.1 (`l = u` case, `\eqref{thresholds_gap}`): for any sampling rule `R` and
`α, β ∈ (0, 1)`, the gap stopping rule with threshold `gapThreshold prob.M prob.l α β` paired with
`paperDecisionRule` satisfies the familywise error constraints `(α, β)`. -/
theorem satisfiesErrorConstraints_gapStoppingRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l = prob.u) {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hmin1 : min α β < 1) :
    SatisfiesErrorConstraints prob S
      (gapStoppingRule prob S R (gapThreshold prob.M prob.l α β))
      (paperDecisionRule prob S R) α β := by
  let c := gapThreshold prob.M prob.l α β
  let T := gapStoppingRule prob S R c
  let Δ := paperDecisionRule prob S R
  have hT : IsStoppingRule prob S R hR T := isStoppingRule_gapStoppingRule prob S hR c
  obtain ⟨hl0, hlM⟩ := prob.hl_eq hlu
  have hexp : Real.exp (-c) = min α β / ((prob.l : ℝ) * (prob.M - prob.l : ℝ)) :=
    exp_neg_gapThreshold hl0 hlM hα0 hβ0 hmin1
  intro A hA
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hAcard : A.card = prob.l := le_antisymm (hlu ▸ hA.2) hA.1
  have hAc_card : Aᶜ.card = prob.M - prob.l := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]
  have hbound : ∀ E : Set Ω,
      E ⊆ ⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω} →
      (S.meas A).real E ≤ min α β := fun E hE ↦ by
    calc (S.meas A).real E
        ≤ (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ,
            {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          measureReal_mono hE (measure_ne_top _ _)
      _ ≤ ∑ i ∈ A, (S.meas A).real (⋃ j ∈ Aᶜ,
            {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          measureReal_biUnion_finset_le' A _
      _ ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ,
            (S.meas A).real {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω} :=
          Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le' Aᶜ _
      _ ≤ ∑ i ∈ A, ∑ _j ∈ Aᶜ, Real.exp (-c) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            measureReal_stoppedValue_pairLLR_ge_le_exp_neg prob S hR hA hi
              (Finset.mem_compl.mp hj) hT.1 c
      _ = (A.card : ℝ) * (Aᶜ.card : ℝ) * Real.exp (-c) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = min α β := by
          rw [hAcard, hAc_card, hexp, Nat.cast_sub hlM.le]
          have hl_ne : (prob.l : ℝ) ≠ 0 := by exact_mod_cast hl0.ne'
          have hml_ne : (prob.M : ℝ) - (prob.l : ℝ) ≠ 0 :=
            sub_ne_zero.mpr (by exact_mod_cast hlM.ne')
          field_simp [hl_ne, hml_ne]
  have hgap_pair : ∀ ω, T ω < ⊤ → ∀ j ∈ stoppedValue Δ T ω, ∀ i ∉ stoppedValue Δ T ω,
      c ≤ stoppedValue (pairLLR prob S R j i) T ω := fun ω hlt j hj i hi ↦ by
    obtain ⟨n, _, hn, hcond⟩ := firstHit_lt_top_imp hlt
    have hn' : T ω = (n : WithTop ℕ) := hn
    rw [stoppedValue_of_eq hn'] at hj hi ⊢
    dsimp only [Δ] at hj hi
    rw [paperDecisionRule_eq_topK_of_eq prob S R hlu] at hj hi
    have hall := (ereal_gap_ge_iff_forall (prob.hl_le.trans prob.hu_le)).mp hcond
    rw [pairLLR_def]
    exact hall j hj i hi
  constructor
  · refine (hbound _ ?_).trans (min_le_left α β)
    rintro ω ⟨hlt, j, hj⟩
    obtain ⟨hjΔ, hjA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨n, _, hn, _⟩ := firstHit_lt_top_imp hlt
    have hn' : T ω = (n : WithTop ℕ) := hn
    have hΔcard : (stoppedValue Δ T ω).card = A.card := by
      rw [stoppedValue_of_eq hn']; dsimp only [Δ]
      rw [paperDecisionRule_eq_topK_of_eq prob S R hlu,
        card_topK _ (prob.hl_le.trans prob.hu_le), hAcard]
    obtain ⟨i, hiA, hiΔ⟩ := exists_mem_notMem_of_card_le' hΔcard.le hjΔ hjA
    exact Set.mem_biUnion hiA (Set.mem_biUnion (Finset.mem_compl.mpr hjA)
      ⟨hlt, hgap_pair ω hlt j hjΔ i hiΔ⟩)
  · refine (hbound _ ?_).trans (min_le_right α β)
    rintro ω ⟨hlt, i, hi⟩
    obtain ⟨hiA, hiΔ⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨n, _, hn, _⟩ := firstHit_lt_top_imp hlt
    have hn' : T ω = (n : WithTop ℕ) := hn
    have hΔcard : A.card = (stoppedValue Δ T ω).card := by
      rw [stoppedValue_of_eq hn']; dsimp only [Δ]
      rw [paperDecisionRule_eq_topK_of_eq prob S R hlu,
        card_topK _ (prob.hl_le.trans prob.hu_le), hAcard]
    obtain ⟨j, hjΔ, hjA⟩ := exists_mem_notMem_of_card_le' hΔcard.le hiA hiΔ
    exact Set.mem_biUnion hiA (Set.mem_biUnion (Finset.mem_compl.mpr hjA)
      ⟨hlt, hgap_pair ω hlt j hjΔ i hiΔ⟩)

/-- Proposition 3.1 (`l < u` case, `\eqref{thresholds_gi}`): for any sampling rule `R` and
`α, β ∈ (0, 1)`, the gap-intersection stopping rule with thresholds `giThresholdA`..`D` paired with
`paperDecisionRule` satisfies the familywise error constraints `(α, β)`. -/
theorem satisfiesErrorConstraints_giStoppingRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l < prob.u) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    SatisfiesErrorConstraints prob S
      (giStoppingRule prob S R (giThresholdA prob.M β) (giThresholdB prob.M α)
        (giThresholdC prob.M prob.l α) (giThresholdD prob.M prob.u β))
      (paperDecisionRule prob S R) α β := by
  let a := giThresholdA prob.M β
  let b := giThresholdB prob.M α
  let c := giThresholdC prob.M prob.l α
  let d := giThresholdD prob.M prob.u β
  let T := giStoppingRule prob S R a b c d
  let Δ := paperDecisionRule prob S R
  have hT : IsStoppingRule prob S R hR T := isStoppingRule_giStoppingRule prob S hR a b c d
  have hM1 : 1 ≤ prob.M := prob.pos_M
  have hu1 : 1 ≤ prob.u := (Nat.zero_le prob.l).trans_lt hlu
  have hlM : prob.l < prob.M := hlu.trans_le prob.hu_le
  have ha_pos : 0 < a := giThresholdA_pos hM1 hβ0 hβ1
  have hb_pos : 0 < b := giThresholdB_pos hM1 hα0 hα1
  have hexpA : Real.exp (-a) = β / (prob.M : ℝ) := exp_neg_giThresholdA hM1 hβ0 hβ1
  have hexpB : Real.exp (-b) = α / (prob.M : ℝ) := exp_neg_giThresholdB hM1 hα0 hα1
  have hexpC : Real.exp (-c) = α / (((prob.M - prob.l : ℕ) : ℝ) * (prob.M : ℝ)) :=
    exp_neg_giThresholdC hlM hα0 hα1
  have hexpD : Real.exp (-d) = β / ((prob.u : ℝ) * (prob.M : ℝ)) :=
    exp_neg_giThresholdD hu1 hM1 hβ0 hβ1
  intro A hA
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hAM : A.card ≤ prob.M := hA.2.trans prob.hu_le
  have hAc_card : (Aᶜ.card : ℝ) = (prob.M : ℝ) - (A.card : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hAM]
  constructor
  · -- False alarm bound: `P_A(T < ⊤, (Δ_T \ A).Nonempty) ≤ α`
    have hsub : {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ A).Nonempty} ⊆
        (⋃ j ∈ Aᶜ, {ω | T ω < ⊤ ∧ b ≤ stoppedValue (localLLR prob S R j) T ω}) ∪
        (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω}) := by
      rintro ω ⟨hlt, j, hj⟩
      obtain ⟨hjΔ, hjA⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨n, _, hn, hcond⟩ := firstHit_lt_top_imp hlt
      have hn' : T ω = (n : WithTop ℕ) := hn
      let x : Fin prob.M → ℝ := fun k ↦ localLLR prob S R k n ω
      rw [stoppedValue_of_eq hn'] at hjΔ
      dsimp only [Δ] at hjΔ
      rw [paperDecisionRule_def] at hjΔ
      have hjΔ' : j ∈ clampedTopK x prob.l prob.u := by simpa [x] using hjΔ
      rw [giStopCond_def] at hcond
      rcases hcond with ⟨h1a, h1c⟩ | ⟨h2l, h2u, h2all⟩ | ⟨h3b, _⟩
      · -- Branch 1: lower boundary
        have hple : posCount x ≤ prob.l :=
          posCount_le_of_orderStatEReal_succ_le_zero hlM.le
            (h1a.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
        rw [clampedTopK_eq_topK_of_posCount_le x hple prob.hl_le] at hjΔ'
        have hcard_le : (topK x prob.l).card ≤ A.card := by
          rw [card_topK x hlM.le]; exact hA.1
        obtain ⟨i, hiA, hiTop⟩ := exists_mem_notMem_of_card_le' hcard_le hjΔ' hjA
        have hall := (ereal_gap_ge_iff_forall hlM.le).mp h1c
        refine Or.inr (Set.mem_biUnion hiA (Set.mem_biUnion (Finset.mem_compl.mpr hjA) ⟨hlt, ?_⟩))
        rw [stoppedValue_of_eq hn', pairLLR_def]
        exact hall j hjΔ' i hiTop
      · -- Branch 2: interior intersection
        rw [clampedTopK_eq_filter_pos_of_mem x h2l h2u, Finset.mem_filter] at hjΔ'
        have hbj : b ≤ x j := (h2all j).resolve_left (by linarith [hjΔ'.2])
        refine Or.inl (Set.mem_biUnion (Finset.mem_compl.mpr hjA) ⟨hlt, ?_⟩)
        rwa [stoppedValue_of_eq hn']
      · -- Branch 3: upper boundary
        have hule : prob.u ≤ posCount x :=
          le_posCount_of_pos_orderStatEReal prob.hu_le
            ((EReal.coe_lt_coe_iff.mpr hb_pos).trans_le h3b)
        rw [clampedTopK_eq_topK_of_le_posCount x prob.hl_le hule] at hjΔ'
        have hbj : b ≤ x j := (ge_orderStatEReal_iff_forall_topK prob.hu_le).mp h3b j hjΔ'
        refine Or.inl (Set.mem_biUnion (Finset.mem_compl.mpr hjA) ⟨hlt, ?_⟩)
        rwa [stoppedValue_of_eq hn']
    have hM_pos : (0 : ℝ) < (prob.M : ℝ) := by exact_mod_cast prob.pos_M
    have hMl_pos : (0 : ℝ) < ((prob.M - prob.l : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hlM
    have hcoeff : (Aᶜ.card : ℝ) / (prob.M : ℝ) +
        (A.card : ℝ) * (Aᶜ.card : ℝ) / (((prob.M - prob.l : ℕ) : ℝ) * (prob.M : ℝ)) ≤ 1 := by
      rw [hAc_card, Nat.cast_sub hlM.le]
      have hMl_pos' : (0 : ℝ) < (prob.M : ℝ) - (prob.l : ℝ) := by
        rwa [Nat.cast_sub hlM.le] at hMl_pos
      have hAl : (prob.l : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.1
      have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hnum : ((prob.M : ℝ) - (A.card : ℝ)) * ((prob.M : ℝ) - (prob.l : ℝ)) +
          (A.card : ℝ) * ((prob.M : ℝ) - (A.card : ℝ)) ≤
          ((prob.M : ℝ) - (prob.l : ℝ)) * (prob.M : ℝ) := by nlinarith
      rw [div_add_div _ _ hM_pos.ne' (mul_ne_zero hMl_pos'.ne' hM_pos.ne'),
        div_le_one (mul_pos hM_pos (mul_pos hMl_pos' hM_pos))]
      nlinarith
    calc (S.meas A).real {ω | T ω < ⊤ ∧ (stoppedValue Δ T ω \ A).Nonempty}
        ≤ (S.meas A).real ((⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ b ≤ stoppedValue (localLLR prob S R j) T ω}) ∪
            (⋃ i ∈ A, ⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω})) :=
          measureReal_mono hsub
      _ ≤ (S.meas A).real (⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ b ≤ stoppedValue (localLLR prob S R j) T ω}) +
          (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          measureReal_union_le' _ _
      _ ≤ (∑ j ∈ Aᶜ, (S.meas A).real
              {ω | T ω < ⊤ ∧ b ≤ stoppedValue (localLLR prob S R j) T ω}) +
          (∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real
              {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          add_le_add (measureReal_biUnion_finset_le' Aᶜ _)
            ((measureReal_biUnion_finset_le' A _).trans
              (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le' Aᶜ _))
      _ ≤ (∑ _j ∈ Aᶜ, Real.exp (-b)) + (∑ _i ∈ A, ∑ _j ∈ Aᶜ, Real.exp (-c)) :=
          add_le_add
            (Finset.sum_le_sum fun j hj ↦
              measureReal_stoppedValue_localLLR_ge_le_exp_neg prob S hR hA
                (Finset.mem_compl.mp hj) hT.1 b)
            (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              measureReal_stoppedValue_pairLLR_ge_le_exp_neg prob S hR hA hi
                (Finset.mem_compl.mp hj) hT.1 c)
      _ = α * ((Aᶜ.card : ℝ) / (prob.M : ℝ) +
            (A.card : ℝ) * (Aᶜ.card : ℝ) / (((prob.M - prob.l : ℕ) : ℝ) * (prob.M : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hexpB, hexpC]; ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hcoeff hα0.le
      _ = α := mul_one α
  · -- Missed detection bound: `P_A(T < ⊤, (A \ Δ_T).Nonempty) ≤ β`
    have hsub : {ω | T ω < ⊤ ∧ (A \ stoppedValue Δ T ω).Nonempty} ⊆
        (⋃ i ∈ A, {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a}) ∪
        (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | T ω < ⊤ ∧ d ≤ stoppedValue (pairLLR prob S R j i) T ω}) := by
      rintro ω ⟨hlt, i, hi⟩
      obtain ⟨hiA, hiΔ⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨n, _, hn, hcond⟩ := firstHit_lt_top_imp hlt
      have hn' : T ω = (n : WithTop ℕ) := hn
      let x : Fin prob.M → ℝ := fun k ↦ localLLR prob S R k n ω
      rw [stoppedValue_of_eq hn'] at hiΔ
      dsimp only [Δ] at hiΔ
      rw [paperDecisionRule_def] at hiΔ
      have hiΔ' : i ∉ clampedTopK x prob.l prob.u := by simpa [x] using hiΔ
      rw [giStopCond_def] at hcond
      rcases hcond with ⟨h1a, _⟩ | ⟨h2l, h2u, h2all⟩ | ⟨h3b, h3d⟩
      · -- Branch 1: lower boundary
        have hple : posCount x ≤ prob.l :=
          posCount_le_of_orderStatEReal_succ_le_zero hlM.le
            (h1a.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
        rw [clampedTopK_eq_topK_of_posCount_le x hple prob.hl_le] at hiΔ'
        have hai : x i ≤ -a := (orderStatEReal_succ_le_iff_forall_compl_topK hlM.le).mp h1a i hiΔ'
        refine Or.inl (Set.mem_biUnion hiA ⟨hlt, ?_⟩)
        rwa [stoppedValue_of_eq hn']
      · -- Branch 2: interior intersection
        rw [clampedTopK_eq_filter_pos_of_mem x h2l h2u, Finset.mem_filter] at hiΔ'
        have hxi_le : x i ≤ 0 := not_lt.mp fun hpos ↦ hiΔ' ⟨Finset.mem_univ i, hpos⟩
        have hai : x i ≤ -a := (h2all i).resolve_right (by linarith)
        refine Or.inl (Set.mem_biUnion hiA ⟨hlt, ?_⟩)
        rwa [stoppedValue_of_eq hn']
      · -- Branch 3: upper boundary
        have hule : prob.u ≤ posCount x :=
          le_posCount_of_pos_orderStatEReal prob.hu_le
            ((EReal.coe_lt_coe_iff.mpr hb_pos).trans_le h3b)
        rw [clampedTopK_eq_topK_of_le_posCount x prob.hl_le hule] at hiΔ'
        have hcard_le : A.card ≤ (topK x prob.u).card := by
          rw [card_topK x prob.hu_le]; exact hA.2
        obtain ⟨j, hjTop, hjA⟩ := exists_mem_notMem_of_card_le' hcard_le hiA hiΔ'
        have hall := (ereal_gap_ge_iff_forall prob.hu_le).mp h3d
        refine Or.inr (Set.mem_biUnion hiA (Set.mem_biUnion (Finset.mem_compl.mpr hjA) ⟨hlt, ?_⟩))
        rw [stoppedValue_of_eq hn', pairLLR_def]
        exact hall j hjTop i hiΔ'
    have hM_pos : (0 : ℝ) < (prob.M : ℝ) := by exact_mod_cast prob.pos_M
    have hu_pos : (0 : ℝ) < (prob.u : ℝ) := by exact_mod_cast hu1
    have hcoeff : (A.card : ℝ) / (prob.M : ℝ) +
        (A.card : ℝ) * (Aᶜ.card : ℝ) / ((prob.u : ℝ) * (prob.M : ℝ)) ≤ 1 := by
      rw [hAc_card]
      have hAu : (A.card : ℝ) ≤ (prob.u : ℝ) := by exact_mod_cast hA.2
      have hAc_nn : (0 : ℝ) ≤ (prob.M : ℝ) - (A.card : ℝ) := by
        have hle : (A.card : ℝ) ≤ (prob.M : ℝ) := by exact_mod_cast hAM
        linarith
      have hnum : (A.card : ℝ) * (prob.u : ℝ) +
          (A.card : ℝ) * ((prob.M : ℝ) - (A.card : ℝ)) ≤ (prob.u : ℝ) * (prob.M : ℝ) := by
        nlinarith
      rw [div_add_div _ _ hM_pos.ne' (mul_ne_zero hu_pos.ne' hM_pos.ne'),
        div_le_one (mul_pos hM_pos (mul_pos hu_pos hM_pos))]
      nlinarith
    calc (S.meas A).real {ω | T ω < ⊤ ∧ (A \ stoppedValue Δ T ω).Nonempty}
        ≤ (S.meas A).real ((⋃ i ∈ A,
              {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a}) ∪
            (⋃ i ∈ A, ⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ d ≤ stoppedValue (pairLLR prob S R j i) T ω})) :=
          measureReal_mono hsub
      _ ≤ (S.meas A).real (⋃ i ∈ A,
              {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a}) +
          (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ,
              {ω | T ω < ⊤ ∧ d ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          measureReal_union_le' _ _
      _ ≤ (∑ i ∈ A, (S.meas A).real
              {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a}) +
          (∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real
              {ω | T ω < ⊤ ∧ d ≤ stoppedValue (pairLLR prob S R j i) T ω}) :=
          add_le_add (measureReal_biUnion_finset_le' A _)
            ((measureReal_biUnion_finset_le' A _).trans
              (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le' Aᶜ _))
      _ ≤ (∑ _i ∈ A, Real.exp (-a)) + (∑ _i ∈ A, ∑ _j ∈ Aᶜ, Real.exp (-d)) :=
          add_le_add
            (Finset.sum_le_sum fun i hi ↦
              measureReal_stoppedValue_localLLR_le_neg_le_exp_neg prob S hR hA hi hT.1 a)
            (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              measureReal_stoppedValue_pairLLR_ge_le_exp_neg prob S hR hA hi
                (Finset.mem_compl.mp hj) hT.1 d)
      _ = β * ((A.card : ℝ) / (prob.M : ℝ) +
            (A.card : ℝ) * (Aᶜ.card : ℝ) / ((prob.u : ℝ) * (prob.M : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hexpA, hexpD]; ring
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left hcoeff hβ0.le
      _ = β := mul_one β

/-- Unified Proposition 3.1: for every sampling rule `R` and `α, β ∈ (0, 1)`, the policy
`(R, paperStoppingRule prob S R α β, paperDecisionRule prob S R)` satisfies the familywise error
constraints `(α, β)`. -/
theorem satisfiesErrorConstraints_paperStoppingRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    SatisfiesErrorConstraints prob S (paperStoppingRule prob S R α β)
      (paperDecisionRule prob S R) α β := by
  by_cases hlu : prob.l = prob.u
  · rw [paperStoppingRule_of_eq prob S R hlu]
    exact satisfiesErrorConstraints_gapStoppingRule prob S hR hlu hα0 hβ0
      ((min_le_left α β).trans_lt hα1)
  · have hlt : prob.l < prob.u := lt_of_le_of_ne prob.hl_le hlu
    rw [paperStoppingRule_of_lt prob S R hlt]
    exact satisfiesErrorConstraints_giStoppingRule prob S hR hlt hα0 hα1 hβ0 hβ1

end Proposition31

/-! ### Tail-event inclusion lemmas for asymptotic upper-bound analysis -/

section TailInclusions

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma ereal_gap_nonneg {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hkM : k ≤ M) :
    (0 : EReal) ≤ orderStatEReal x k - orderStatEReal x (k + 1) := by
  rw [← EReal.coe_zero, ereal_gap_ge_iff_forall hkM]
  intro i hi j hj
  linarith [le_of_mem_topK_of_notMem hi hj]

private lemma orderStatEReal_succ_le_of_forall_compl {M : ℕ} {x : Fin M → ℝ}
    {A : Finset (Fin M)} {k : ℕ} {t : ℝ} (hcard : A.card = k) (hkM : k ≤ M)
    (h : ∀ j ∉ A, x j ≤ t) : orderStatEReal x (k + 1) ≤ (t : EReal) := by
  rcases hkM.lt_or_eq with hklt | rfl
  · rw [orderStatEReal_of_mem x (by omega) (Nat.succ_le_of_lt hklt), EReal.coe_le_coe_iff]
    by_contra! hlt
    have hsub : topK x (k + 1) ⊆ A := fun i hi ↦ by_contra fun hiA ↦ by
      have hle := orderStat_le_of_mem_topK (by omega) (Nat.succ_le_of_lt hklt) hi
      linarith [h i hiA]
    have hcard_le := Finset.card_le_card hsub
    rw [card_topK x (Nat.succ_le_of_lt hklt), hcard] at hcard_le
    omega
  · simp

private lemma ge_orderStatEReal_of_forall_mem {M : ℕ} {x : Fin M → ℝ}
    {A : Finset (Fin M)} {k : ℕ} {t : ℝ} (hcard : A.card = k) (hkM : k ≤ M)
    (h : ∀ i ∈ A, t ≤ x i) : (t : EReal) ≤ orderStatEReal x k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [orderStatEReal_of_mem x (by omega) hkM, EReal.coe_le_coe_iff]
    by_contra! hlt
    have hsub : A ⊆ topK x (k - 1) := fun i hi ↦ by_contra fun hiTop ↦ by
      have hle := le_orderStat_of_notMem_topK (by omega : k - 1 < M) hiTop
      linarith [h i hi]
    have hcard_le := Finset.card_le_card hsub
    rw [card_topK x (by omega : k - 1 ≤ M), hcard] at hcard_le
    omega

/-- Gap stopping rule tail inclusion: when `l = u` and `A ∈ 𝒫_{l, u}`, if `1 ≤ n < T_gap`, then
some `i ∈ A` and `j ∉ A` satisfy `Λ_{ij}^R(n) < c`. -/
theorem gapStoppingRule_gt_imp_exists_pairLLR_lt (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M)) {c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hgt : (n : WithTop ℕ) < gapStoppingRule prob S R c ω) (hlu : prob.l = prob.u)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) :
    ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < c := by
  have hnot : ¬ gapStopCond prob S R c n ω :=
    (firstHit_gt_iff (gapStopCond prob S R c) ω n).mp hgt n hn le_rfl
  by_cases hc : 0 < c
  · by_contra! h
    apply hnot
    rw [gapStopCond_def]
    have hcard : A.card = prob.l := le_antisymm (hlu ▸ hA.2) hA.1
    exact (ereal_gap_ge_of_set_sep hcard (fun i hi j hj ↦ by
      simpa [pairLLR_def] using h i hi j hj) hc).2
  · exfalso; apply hnot
    rw [gapStopCond_def]
    exact (EReal.coe_le_coe_iff.mpr (not_lt.mp hc)).trans
      (ereal_gap_nonneg _ (prob.hl_le.trans prob.hu_le))

/-- Gap-intersection tail inclusion for any admissible `A` (`0 < a`, `0 < b`): if `1 ≤ n < T_gi`,
then either some `i ∈ A` has `Λ_i^R(n) < b` or some `j ∉ A` has `-a < Λ_j^R(n)`. -/
theorem giStoppingRule_gt_imp_of_mem (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) :
    (∃ i ∈ A, localLLR prob S R i n ω < b) ∨ (∃ j ∉ A, -a < localLLR prob S R j n ω) := by
  have hnot : ¬ giStopCond prob S R a b c d n ω :=
    (firstHit_gt_iff (giStopCond prob S R a b c d) ω n).mp hgt n hn le_rfl
  by_contra! h
  rcases h with ⟨hA_ge, hAc_le⟩
  apply hnot
  let x : Fin prob.M → ℝ := fun k ↦ localLLR prob S R k n ω
  have hfilt : (Finset.univ.filter fun k : Fin prob.M ↦ 0 < x k) = A := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ by_contra fun hkA ↦ hk.not_ge ((hAc_le k hkA).trans (by linarith)),
           fun hkA ↦ hb.trans_le (hA_ge k hkA)⟩
  have hpc : posCount x = A.card := by rw [posCount_def, hfilt]
  rw [giStopCond_def]
  refine Or.inr (Or.inl ⟨hpc ▸ hA.1, hpc ▸ hA.2, fun k ↦ ?_⟩)
  by_cases hk : k ∈ A
  · exact Or.inr (hA_ge k hk)
  · exact Or.inl (hAc_le k hk)

/-- Gap-intersection interior tail inclusion (`l < |A| < u`, `0 < a`, `0 < b`): if `1 ≤ n < T_gi`,
then either some `i ∈ A` has `Λ_i^R(n) < b` or some `j ∉ A` has `-a < Λ_j^R(n)`. -/
theorem giStoppingRule_gt_imp_of_lt_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    {A : Finset (Fin prob.M)} (hl : prob.l < A.card) (hu : A.card < prob.u) :
    (∃ i ∈ A, localLLR prob S R i n ω < b) ∨ (∃ j ∉ A, -a < localLLR prob S R j n ω) :=
  giStoppingRule_gt_imp_of_mem prob S R ha hb hn hgt ⟨hl.le, hu.le⟩

/-- Gap-intersection lower-boundary tail inclusion (`|A| = l`): if `1 ≤ n < T_gi`, then either some
`j ∉ A` has `-a < Λ_j^R(n)` or some `i ∈ A` and `j ∉ A` satisfy `Λ_{ij}^R(n) < c`. -/
theorem giStoppingRule_gt_imp_of_card_eq_l (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    {A : Finset (Fin prob.M)} (hcard : A.card = prob.l) :
    (∃ j ∉ A, -a < localLLR prob S R j n ω) ∨
      (∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < c) := by
  have hnot : ¬ giStopCond prob S R a b c d n ω :=
    (firstHit_gt_iff (giStopCond prob S R a b c d) ω n).mp hgt n hn le_rfl
  by_contra! h
  rcases h with ⟨hAc_le, hsep⟩
  apply hnot
  rw [giStopCond_def]
  have hlM : prob.l ≤ prob.M := prob.hl_le.trans prob.hu_le
  refine Or.inl ⟨orderStatEReal_succ_le_of_forall_compl hcard hlM hAc_le, ?_⟩
  by_cases hc : 0 < c
  · exact (ereal_gap_ge_of_set_sep hcard (fun i hi j hj ↦ by
      simpa [pairLLR_def] using hsep i hi j hj) hc).2
  · exact (EReal.coe_le_coe_iff.mpr (not_lt.mp hc)).trans (ereal_gap_nonneg _ hlM)

/-- Specialization of `giStoppingRule_gt_imp_of_card_eq_l` when `l = 0` (so `A = ∅`):
if `1 ≤ n < T_gi`, then some `j ∉ A` has `-a < Λ_j^R(n)`. -/
theorem giStoppingRule_gt_imp_of_card_eq_zero (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    (hl0 : prob.l = 0) {A : Finset (Fin prob.M)} (hcard : A.card = 0) :
    ∃ j ∉ A, -a < localLLR prob S R j n ω := by
  rcases giStoppingRule_gt_imp_of_card_eq_l prob S R hn hgt (hcard.trans hl0.symm) with
    h | ⟨i, hi, _⟩
  · exact h
  · exact absurd hi (by rw [Finset.card_eq_zero.mp hcard]; simp)

/-- Gap-intersection upper-boundary tail inclusion (`|A| = u`): if `1 ≤ n < T_gi`, then either some
`i ∈ A` has `Λ_i^R(n) < b` or some `i ∈ A` and `j ∉ A` satisfy `Λ_{ij}^R(n) < d`. -/
theorem giStoppingRule_gt_imp_of_card_eq_u (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    {A : Finset (Fin prob.M)} (hcard : A.card = prob.u) :
    (∃ i ∈ A, localLLR prob S R i n ω < b) ∨
      (∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < d) := by
  have hnot : ¬ giStopCond prob S R a b c d n ω :=
    (firstHit_gt_iff (giStopCond prob S R a b c d) ω n).mp hgt n hn le_rfl
  by_contra! h
  rcases h with ⟨hA_ge, hsep⟩
  apply hnot
  rw [giStopCond_def]
  refine Or.inr (Or.inr ⟨ge_orderStatEReal_of_forall_mem hcard prob.hu_le hA_ge, ?_⟩)
  by_cases hd : 0 < d
  · exact (ereal_gap_ge_of_set_sep hcard (fun i hi j hj ↦ by
      simpa [pairLLR_def] using hsep i hi j hj) hd).2
  · exact (EReal.coe_le_coe_iff.mpr (not_lt.mp hd)).trans (ereal_gap_nonneg _ prob.hu_le)

/-- Specialization of `giStoppingRule_gt_imp_of_card_eq_u` when `u = M` (so `A = Finset.univ`):
if `1 ≤ n < T_gi`, then some `i ∈ A` has `Λ_i^R(n) < b`. -/
theorem giStoppingRule_gt_imp_of_card_eq_M (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {a b c d : ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgt : (n : WithTop ℕ) < giStoppingRule prob S R a b c d ω)
    (huM : prob.u = prob.M) {A : Finset (Fin prob.M)} (hcard : A.card = prob.M) :
    ∃ i ∈ A, localLLR prob S R i n ω < b := by
  rcases giStoppingRule_gt_imp_of_card_eq_u prob S R hn hgt (hcard.trans huM.symm) with
    h | ⟨_, _, j, hj, _⟩
  · exact h
  · have hAuniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (hcard.trans (Fintype.card_fin prob.M).symm)
    exact absurd (hAuniv ▸ Finset.mem_univ j) hj

end TailInclusions

/-! ### Exponential consistency (`\eqref{sigmaA}`, Section 3.3) -/

section ExponentialConsistency

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Random time `\sigma_A^R = inf {n ≥ 1 : \Delta_m^R = A for all m ≥ n}` from which
`paperDecisionRule` permanently identifies `A` (`\eqref{sigmaA}`). -/
noncomputable def consistencyTime (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
    ∀ m : ℕ, n ≤ m → paperDecisionRule prob S R m ω = A}

/-- Definitional unfolding of `consistencyTime`. -/
theorem consistencyTime_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) (ω : Ω) :
    consistencyTime prob S R A ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
        ∀ m : ℕ, n ≤ m → paperDecisionRule prob S R m ω = A} := by rfl

/-- `consistencyTime` is always at least `1`. -/
theorem one_le_consistencyTime (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) (ω : Ω) :
    (1 : WithTop ℕ) ≤ consistencyTime prob S R A ω :=
  one_le_firstHit (fun n ω' ↦ ∀ m : ℕ, n ≤ m → paperDecisionRule prob S R m ω' = A) ω

/-- For `n ≥ 1`, `consistencyTime prob S R A ω ≤ n` iff `paperDecisionRule` agrees with `A`
from time `n` onwards. -/
theorem consistencyTime_le_iff (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    consistencyTime prob S R A ω ≤ (n : WithTop ℕ) ↔
      ∀ m : ℕ, n ≤ m → paperDecisionRule prob S R m ω = A := by
  change firstHit (fun k ω' ↦ ∀ m : ℕ, k ≤ m → paperDecisionRule prob S R m ω' = A) ω ≤
      (n : WithTop ℕ) ↔ _
  rw [firstHit_le_iff]
  exact ⟨fun ⟨k, _, hkn, hk⟩ m hm ↦ hk m (hkn.trans hm), fun h ↦ ⟨n, hn, le_rfl, h⟩⟩

/-- For `n ≥ 1`, `n < consistencyTime prob S R A ω` iff `paperDecisionRule` differs from `A` at
some time `m ≥ n`. -/
theorem consistencyTime_gt_iff (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (n : WithTop ℕ) < consistencyTime prob S R A ω ↔
      ∃ m : ℕ, n ≤ m ∧ paperDecisionRule prob S R m ω ≠ A := by
  rw [← not_le, consistencyTime_le_iff prob S R A hn ω]
  push Not; rfl

/-- For `n ≥ 1` and a valid sampling rule `R`, the tail event `{ω | n < σ_A^R(ω)}` is measurable. -/
theorem measurableSet_consistencyTime_gt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (A : Finset (Fin prob.M)) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω} := by
  have heq : {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω} =
      ⋃ (m : ℕ) (_ : n ≤ m), {ω | paperDecisionRule prob S R m ω ≠ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, consistencyTime_gt_iff prob S R A hn, Set.mem_iUnion,
      exists_prop]
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hm := (measurable_paperDecisionRule prob S R m).mono (samplingSigma_le prob S hR m) le_rfl
  exact hm (MeasurableSet.of_discrete (s := {B : Finset (Fin prob.M) | B ≠ A}))

/-- A sampling rule `R` is exponentially consistent under `P_A` if `n ↦ P_A(σ_A^R > n)` is
exponentially decaying. -/
def IsExpConsistentUnder (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) : Prop :=
  IsExpDecaying fun n ↦ (S.meas A).real {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω}

/-- Definitional unfolding of `IsExpConsistentUnder`. -/
theorem isExpConsistentUnder_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) :
    IsExpConsistentUnder prob S R A =
      IsExpDecaying fun n ↦ (S.meas A).real {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω} :=
  by rfl

/-- A sampling rule `R` is exponentially consistent if it is exponentially consistent under `P_A`
for every admissible subset `A ∈ 𝒫_{l, u}`. -/
def IsExpConsistent (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) : Prop :=
  ∀ A ∈ prob.admissibleSets, IsExpConsistentUnder prob S R A

/-- Definitional unfolding of `IsExpConsistent`. -/
theorem isExpConsistent_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) :
    IsExpConsistent prob S R = ∀ A ∈ prob.admissibleSets, IsExpConsistentUnder prob S R A := by rfl

end ExponentialConsistency

end Papers.arxiv_2111_09989
