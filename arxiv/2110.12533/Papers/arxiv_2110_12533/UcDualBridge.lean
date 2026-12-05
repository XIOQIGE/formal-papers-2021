module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2110_12533.Model
public import Papers.arxiv_2110_12533.UnitCommitmentModel

/-!
# Unit Commitment Lagrangian Dual Bridge to Cutting-Plane Optimization

Connects the unit commitment (UC) Lagrangian relaxation dual from `UnitCommitmentModel` to the
incremental regularized cutting-plane optimization framework in `Model`.

## Main declarations

All declarations live in `Papers.arxiv_2110_12533.UnitCommitment`:

- **Lagrangian dual component family and subgradient bound**:
  `ucDualComponents`, `ucDualComponents_def`, `ucDualComponents_zero`, `ucDualComponents_succ`,
  `totalObj_ucDualComponents`, `ucDualSubgradBound`, `ucDualSubgradBound_def`,
  `ucDualSubgradBound_pos`.
- **Verification of cutting-plane regularity, weak duality, and trajectory existence**:
  `ucDual_convexOn`, `ucDual_subdifferential_norm_le`, `ucDual_weak_duality_totalObj`,
  `exists_ucDual_cuttingPlane_seq`.
- **Exact dual optimum on `ucSampleProblem`**:
  `ucSampleDualOpt`, `ucSampleDualOpt_def`, `ucSampleDualOpt_mem_dualOrthant`,
  `totalObj_ucDualComponents_ucSampleProblem_le`, `totalObj_ucDualComponents_ucSampleDualOpt`,
  `ucSampleDualOpt_mem_optimalSet`, `nonempty_optimalSet_ucSampleProblem`.

## Source correspondence

Read against `body.tex` (Section 2,
`\label{assumption_cp_on_convex_setup}`, `\label{algo_incremental_cp_on_convex}`, and Section 3,
`\label{sec_numerical_experiments}`) and `appendix.tex`
(Appendix A) of `arXiv:2110.12533v1`.
-/

@[expose] public section

open Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2110_12533.UnitCommitment

open Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

/-! ### Lagrangian dual component family for cutting-plane optimization -/

section DualComponents

/-- Component decomposition `(f₀, f₁, ..., f_{nG})` of the UC Lagrangian dual objective to be
minimized over `dualOrthant nT`: component `0` is `-ucDemandDualComponent prob`, and component
`g.succ` is `ucNegDualComponent nT (prob.gen g)`. -/
noncomputable def ucDualComponents {nG nT : ℕ} (prob : UcProblem nG nT) :
    Fin (nG + 1) → EuclideanSpace ℝ (Fin (nT + nT)) → ℝ :=
  Fin.cases (fun lam ↦ -ucDemandDualComponent prob lam)
    (fun g lam ↦ ucNegDualComponent nT (prob.gen g) lam)

/-- Definitional unfolding of `ucDualComponents`. -/
theorem ucDualComponents_def {nG nT : ℕ} (prob : UcProblem nG nT) :
    ucDualComponents prob =
      Fin.cases (fun lam ↦ -ucDemandDualComponent prob lam)
        (fun g lam ↦ ucNegDualComponent nT (prob.gen g) lam) := rfl

/-- Evaluation of `ucDualComponents prob` at index `0`. -/
@[simp, grind =]
theorem ucDualComponents_zero {nG nT : ℕ} (prob : UcProblem nG nT)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    ucDualComponents prob 0 lam = -ucDemandDualComponent prob lam := by
  simp [ucDualComponents_def]

/-- Evaluation of `ucDualComponents prob` at successor index `g.succ`. -/
@[simp, grind =]
theorem ucDualComponents_succ {nG nT : ℕ} (prob : UcProblem nG nT) (g : Fin nG)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    ucDualComponents prob g.succ lam = ucNegDualComponent nT (prob.gen g) lam := by
  simp [ucDualComponents_def]

/-- Total composite objective `totalObj (ucDualComponents prob) lam` equals the negated UC
Lagrangian dual objective. -/
theorem totalObj_ucDualComponents {nG nT : ℕ} (prob : UcProblem nG nT)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    totalObj (ucDualComponents prob) lam =
      -(ucDemandDualComponent prob lam -
        ∑ g : Fin nG, ucNegDualComponent nT (prob.gen g) lam) := by
  rw [totalObj_apply, Fin.sum_univ_succ]
  simp only [ucDualComponents_zero, ucDualComponents_succ]
  ring

/-- Strictly positive uniform upper bound on subgradient norms across all components of
`ucDualComponents prob`. -/
noncomputable def ucDualSubgradBound {nG nT : ℕ} (prob : UcProblem nG nT) : ℝ :=
  1 + Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) +
    ∑ g : Fin nG, ucSubgradBound nT (prob.gen g)

/-- Definitional unfolding of `ucDualSubgradBound`. -/
theorem ucDualSubgradBound_def {nG nT : ℕ} (prob : UcProblem nG nT) :
    ucDualSubgradBound prob =
      1 + Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) +
        ∑ g : Fin nG, ucSubgradBound nT (prob.gen g) := rfl

/-- Positivity of `ucDualSubgradBound prob`. -/
theorem ucDualSubgradBound_pos {nG nT : ℕ} (prob : UcProblem nG nT) :
    0 < ucDualSubgradBound prob := by
  rw [ucDualSubgradBound_def]
  have hsqrt : 0 ≤ Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) :=
    Real.sqrt_nonneg _
  have hsum : 0 ≤ ∑ g : Fin nG, ucSubgradBound nT (prob.gen g) :=
    Finset.sum_nonneg fun g _ ↦ ucSubgradBound_nonneg nT (prob.gen g)
  linarith

end DualComponents

/-! ### Verification of cutting-plane regularity and weak duality -/

section CuttingPlaneBridge

/-- Global convexity on `Set.univ` of every UC dual component when each single-generator feasible
set is nonempty. -/
theorem ucDual_convexOn {nG nT : ℕ} (prob : UcProblem nG nT)
    (hgen : ∀ g : Fin nG, (ucGenFeasibleVec (nT := nT) (prob.gen g)).Nonempty) :
    ∀ i : Fin (nG + 1), ConvexOn ℝ Set.univ (ucDualComponents prob i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · rw [show ucDualComponents prob 0 = fun lam ↦ -ucDemandDualComponent prob lam from
      funext (ucDualComponents_zero prob)]
    exact convexOn_neg_ucDemandDualComponent prob
  · intro g
    rw [show ucDualComponents prob g.succ = ucNegDualComponent nT (prob.gen g) from
      funext (ucDualComponents_succ prob g)]
    exact convexOn_ucNegDualComponent (hgen g)

/-- Uniform subgradient norm bound `ucDualSubgradBound prob` for all components of
`ucDualComponents prob`. -/
theorem ucDual_subdifferential_norm_le {nG nT : ℕ} (prob : UcProblem nG nT)
    (hgen : ∀ g : Fin nG, (ucGenFeasibleVec (nT := nT) (prob.gen g)).Nonempty)
    (i : Fin (nG + 1)) (lam v : EuclideanSpace ℝ (Fin (nT + nT)))
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (nT + nT))))
      (fun z ↦ (ucDualComponents prob i z : EReal)) lam) :
    ‖v‖ ≤ ucDualSubgradBound prob := by
  rw [ucDualSubgradBound_def]
  have hsqrt : 0 ≤ Real.sqrt (∑ t : Fin nT, (prob.demand t ^ 2 + prob.reserve t ^ 2)) :=
    Real.sqrt_nonneg _
  have hsum : 0 ≤ ∑ g : Fin nG, ucSubgradBound nT (prob.gen g) :=
    Finset.sum_nonneg fun g _ ↦ ucSubgradBound_nonneg nT (prob.gen g)
  induction i using Fin.cases with
  | zero =>
    simp_rw [ucDualComponents_zero] at hv
    have hv' := neg_ucDemandDualComponent_subdifferential_norm_le prob hv
    linarith
  | succ g =>
    simp_rw [ucDualComponents_succ] at hv
    have hv' := ucNegDualComponent_subdifferential_norm_le (hgen g) hv
    have hg_le : ucSubgradBound nT (prob.gen g) ≤ ∑ g' : Fin nG, ucSubgradBound nT (prob.gen g') :=
      Finset.single_le_sum (fun g' _ ↦ ucSubgradBound_nonneg nT (prob.gen g')) (Finset.mem_univ g)
    linarith

/-- Weak duality restated for `totalObj (ucDualComponents prob)`: for `lam ∈ dualOrthant nT` and
primal feasible `plan`, `-totalObj (ucDualComponents prob) lam ≤ ucTotalCost prob plan`. -/
theorem ucDual_weak_duality_totalObj {nG nT : ℕ} (prob : UcProblem nG nT)
    {lam : EuclideanSpace ℝ (Fin (nT + nT))} (hlam : lam ∈ dualOrthant nT)
    {plan : Fin nG → UcGenPlan nT} (hfeas : IsUcFeasible prob plan) :
    -totalObj (ucDualComponents prob) lam ≤ ucTotalCost prob plan := by
  rw [totalObj_ucDualComponents, neg_neg]
  exact ucDual_weak_duality prob hlam hfeas

/-- Existence of an incremental regularized cutting-plane trajectory on `(dualOrthant nT,
ucDualComponents prob)`, together with weak duality along every iterate. -/
theorem exists_ucDual_cuttingPlane_seq {nG nT : ℕ} (prob : UcProblem nG nT)
    (hgen : ∀ g : Fin nG, (ucGenFeasibleVec (nT := nT) (prob.gen g)).Nonempty)
    {lam₀ : EuclideanSpace ℝ (Fin (nT + nT))} (hlam₀ : lam₀ ∈ dualOrthant nT)
    (W : ℕ) {t : ℕ → ℝ} (ht : ∀ k : ℕ, 0 < t k) (I : ℕ → Finset (Fin (nG + 1))) :
    ∃ (lamSeq : ℕ → EuclideanSpace ℝ (Fin (nT + nT)))
      (gSeq : ℕ → Fin (nG + 1) → EuclideanSpace ℝ (Fin (nT + nT))),
      lamSeq 0 = lam₀ ∧
        IsIncrementalCuttingPlaneSeq (ucDualComponents prob) (dualOrthant nT) W t I lamSeq gSeq ∧
        ∀ k : ℕ, ∀ plan : Fin nG → UcGenPlan nT, IsUcFeasible prob plan →
          -totalObj (ucDualComponents prob) (lamSeq k) ≤ ucTotalCost prob plan := by
  obtain ⟨lamSeq, gSeq, h0, hseq⟩ :=
    exists_isIncrementalCuttingPlaneSeq_euclidean (ucDualComponents prob)
      (ucDual_convexOn prob hgen) (isClosed_dualOrthant nT) (convex_dualOrthant nT) hlam₀ W ht I
  refine ⟨lamSeq, gSeq, h0, hseq, fun k plan hfeas ↦ ?_⟩
  have hk_mem : lamSeq k ∈ dualOrthant nT :=
    mem_of_isIncrementalCuttingPlaneSeq (isClosed_dualOrthant nT) (convex_dualOrthant nT) ht hseq k
  exact ucDual_weak_duality_totalObj prob hk_mem hfeas

end CuttingPlaneBridge

/-! ### Exact dual optimum for `ucSampleProblem` -/

section SampleDualOptimum

/-- Explicit optimal dual multiplier vector `(2, 9, 0, 5 / 3)` in `EuclideanSpace ℝ (Fin 4)` for
`ucSampleProblem`. -/
noncomputable def ucSampleDualOpt : EuclideanSpace ℝ (Fin (2 + 2)) :=
  WithLp.toLp 2
    (Fin.addCases (fun t : Fin 2 ↦ if t = 0 then (2 : ℝ) else 9)
      (fun t : Fin 2 ↦ if t = 0 then (0 : ℝ) else 5 / 3))

/-- Definitional unfolding of `ucSampleDualOpt`. -/
theorem ucSampleDualOpt_def :
    ucSampleDualOpt =
      WithLp.toLp 2
        (Fin.addCases (fun t : Fin 2 ↦ if t = 0 then (2 : ℝ) else 9)
          (fun t : Fin 2 ↦ if t = 0 then (0 : ℝ) else 5 / 3)) := rfl

private lemma ucSampleDualOpt_castAdd (t : Fin 2) :
    ucSampleDualOpt (Fin.castAdd 2 t) = if t = 0 then (2 : ℝ) else 9 := by
  rw [ucSampleDualOpt_def, PiLp.toLp_apply, Fin.addCases_left]

private lemma ucSampleDualOpt_natAdd (t : Fin 2) :
    ucSampleDualOpt (Fin.natAdd 2 t) = if t = 0 then (0 : ℝ) else 5 / 3 := by
  rw [ucSampleDualOpt_def, PiLp.toLp_apply, Fin.addCases_right]

/-- The explicit dual optimum `ucSampleDualOpt` lies in `dualOrthant 2`. -/
theorem ucSampleDualOpt_mem_dualOrthant : ucSampleDualOpt ∈ dualOrthant 2 := by
  rw [mem_dualOrthant_iff]
  intro j
  refine Fin.addCases (motive := fun k ↦ 0 ≤ ucSampleDualOpt k) (fun t ↦ ?_) (fun t ↦ ?_) j
  · rw [ucSampleDualOpt_castAdd]
    fin_cases t <;> norm_num
  · rw [ucSampleDualOpt_natAdd]
    fin_cases t <;> norm_num

private lemma ucSampleProblem_fields :
    ucSampleProblem.gen 0 = ucSampleGen0 ∧ ucSampleProblem.gen 1 = ucSampleGen1 ∧
    ucSampleProblem.demand 0 = 3 ∧ ucSampleProblem.demand 1 = 6 ∧
    ucSampleProblem.reserve 0 = 1 ∧ ucSampleProblem.reserve 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma ucSampleGen0_fields : ucSampleGen0.cNl = 10 ∧ ucSampleGen0.cMr = 2 ∧
    ucSampleGen0.cUp = 5 ∧ ucSampleGen0.pMin = 1 ∧ ucSampleGen0.pMax = 4 ∧
    ucSampleGen0.pRu = 3 ∧ ucSampleGen0.pRd = 3 ∧ ucSampleGen0.pSu = 2 ∧
    ucSampleGen0.pSd = 2 ∧ ucSampleGen0.tUp = 1 ∧ ucSampleGen0.tDn = 1 ∧
    ucSampleGen0.initOn = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma ucSampleGen1_fields : ucSampleGen1.cNl = 15 ∧ ucSampleGen1.cMr = 3 ∧
    ucSampleGen1.cUp = 8 ∧ ucSampleGen1.pMin = 2 ∧ ucSampleGen1.pMax = 6 ∧
    ucSampleGen1.pRu = 4 ∧ ucSampleGen1.pRd = 4 ∧ ucSampleGen1.pSu = 3 ∧
    ucSampleGen1.pSd = 3 ∧ ucSampleGen1.tUp = 1 ∧ ucSampleGen1.tDn = 1 ∧
    ucSampleGen1.initOn = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sampleGen0PlanA : UcGenPlan 2 where
  on := fun _ ↦ 1
  startup := fun t ↦ if t = 0 then 1 else 0
  shutdown := 0
  power := fun t ↦ if t = 0 then 1 else 4

private def sampleGen0PlanB : UcGenPlan 2 where
  on := fun _ ↦ 1
  startup := fun t ↦ if t = 0 then 1 else 0
  shutdown := 0
  power := fun _ ↦ 4

private def sampleGen1PlanB : UcGenPlan 2 where
  on := fun t ↦ if t = 0 then 0 else 1
  startup := fun t ↦ if t = 0 then 0 else 1
  shutdown := 0
  power := fun t ↦ if t = 0 then 0 else 3

private lemma isGenFeasible_two {spec : GeneratorSpec} {plan : UcGenPlan 2}
    (htUp : spec.tUp = 1) (htDn : spec.tDn = 1) (hinit : spec.initOn = 0)
    (hOn : ∀ t : Fin 2, plan.on t = 0 ∨ plan.on t = 1)
    (hSt : ∀ t : Fin 2, plan.startup t = 0 ∨ plan.startup t = 1)
    (hSh : ∀ t : Fin 2, plan.shutdown t = 0 ∨ plan.shutdown t = 1)
    (hPow : ∀ t : Fin 2, 0 ≤ plan.power t)
    (hMin : ∀ t : Fin 2, spec.pMin * plan.on t ≤ plan.power t)
    (hMax : ∀ t : Fin 2, plan.power t ≤ spec.pMax * plan.on t)
    (hRU : plan.power 1 - plan.power 0 ≤ spec.pRu * plan.on 0 + spec.pSu * plan.startup 1)
    (hRD : plan.power 0 - plan.power 1 ≤ spec.pRd * plan.on 1 + spec.pSd * plan.shutdown 1)
    (hUp : ∀ t : Fin 2, plan.startup t ≤ plan.on t)
    (hDn : ∀ t : Fin 2, plan.shutdown t ≤ 1 - plan.on t)
    (hEx : ∀ t : Fin 2, plan.startup t + plan.shutdown t ≤ 1)
    (hT0 : plan.on 0 = plan.startup 0 - plan.shutdown 0)
    (hT1 : plan.on 1 - plan.on 0 = plan.startup 1 - plan.shutdown 1) :
    IsGenFeasible spec plan := by
  rw [isGenFeasible_iff]
  refine ⟨hOn, hSt, hSh, hPow, hMin, hMax, fun t h ↦ ?_, fun t h ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, hEx, fun _ ↦ ?_, fun t h ↦ ?_⟩
  · fin_cases t <;> [exact hRU; exact absurd h (by decide)]
  · fin_cases t <;> [exact hRD; exact absurd h (by decide)]
  · rw [htUp, windowSum_one_len]; exact hUp t
  · rw [htDn, windowSum_one_len]; exact hDn t
  · simpa [hinit] using hT0
  · fin_cases t <;> [exact hT1; exact absurd h (by decide)]

private lemma sampleGen0PlanA_isGenFeasible : IsGenFeasible ucSampleGen0 sampleGen0PlanA := by
  rcases ucSampleGen0_fields with ⟨_, _, _, hMin, hMax, hRu, hRd, hSu, _, htUp, htDn, hinit⟩
  apply isGenFeasible_two htUp htDn hinit
  all_goals try (intro t; fin_cases t)
  all_goals norm_num [sampleGen0PlanA, hMin, hMax, hRu, hRd, hSu]

private lemma sampleGen0PlanB_isGenFeasible : IsGenFeasible ucSampleGen0 sampleGen0PlanB := by
  rcases ucSampleGen0_fields with ⟨_, _, _, hMin, hMax, hRu, hRd, hSu, _, htUp, htDn, hinit⟩
  apply isGenFeasible_two htUp htDn hinit
  all_goals try (intro t; fin_cases t)
  all_goals norm_num [sampleGen0PlanB, hMin, hMax, hRu, hRd, hSu]

private lemma sampleGen1PlanB_isGenFeasible : IsGenFeasible ucSampleGen1 sampleGen1PlanB := by
  rcases ucSampleGen1_fields with ⟨_, _, _, hMin, hMax, hRu, hRd, hSu, _, htUp, htDn, hinit⟩
  apply isGenFeasible_two htUp htDn hinit
  all_goals try (intro t; fin_cases t)
  all_goals norm_num [sampleGen1PlanB, hMin, hMax, hRu, hRd, hSu]

private lemma continuous_neg_ucGenLagrangianCost {nT : ℕ} (spec : GeneratorSpec)
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) :
    Continuous (fun p : UcGenVec nT ↦ -ucGenLagrangianCost spec lam p) := by
  simp only [ucGenLagrangianCost_def]; fun_prop

private lemma le_ucNegDualComponent_of_isGenFeasible {nT : ℕ} {spec : GeneratorSpec}
    (lam : EuclideanSpace ℝ (Fin (nT + nT))) {plan : UcGenPlan nT}
    (hfeas : IsGenFeasible spec plan) :
    -ucGenLagrangianCost spec lam (ucGenPlanEquivProd nT plan) ≤
      ucNegDualComponent nT spec lam := by
  rw [ucNegDualComponent_def]
  exact Optimization.le_supEnvelope (Φ := fun p z ↦ -ucGenLagrangianCost spec z p)
    (isCompact_ucGenFeasibleVec spec)
    (continuous_neg_ucGenLagrangianCost spec lam).continuousOn
    ((mem_ucGenFeasibleVec_iff (p := ucGenPlanEquivProd nT plan)).2 hfeas)

private lemma neg_ucGenLagrangianCost_sampleGen0PlanA (lam : EuclideanSpace ℝ (Fin (2 + 2))) :
    -ucGenLagrangianCost ucSampleGen0 lam (ucGenPlanEquivProd 2 sampleGen0PlanA) =
      -35 + lam (Fin.castAdd 2 0) + 4 * lam (Fin.castAdd 2 1) + 3 * lam (Fin.natAdd 2 0) := by
  rw [ucGenLagrangianCost_def, Fin.sum_univ_two]
  simp [ucGenPlanEquivProd_apply, sampleGen0PlanA, ucSampleGen0_fields]; ring

private lemma neg_ucGenLagrangianCost_sampleGen0PlanB (lam : EuclideanSpace ℝ (Fin (2 + 2))) :
    -ucGenLagrangianCost ucSampleGen0 lam (ucGenPlanEquivProd 2 sampleGen0PlanB) =
      -41 + 4 * lam (Fin.castAdd 2 0) + 4 * lam (Fin.castAdd 2 1) := by
  rw [ucGenLagrangianCost_def, Fin.sum_univ_two]
  simp [ucGenPlanEquivProd_apply, sampleGen0PlanB, ucSampleGen0_fields]; ring

private lemma neg_ucGenLagrangianCost_zeroPlan_gen1 (lam : EuclideanSpace ℝ (Fin (2 + 2))) :
    -ucGenLagrangianCost ucSampleGen1 lam (ucGenPlanEquivProd 2 (zeroPlan 2)) = 0 := by
  rw [ucGenLagrangianCost_def, Fin.sum_univ_two]; simp [ucGenPlanEquivProd_apply]

private lemma neg_ucGenLagrangianCost_sampleGen1PlanB (lam : EuclideanSpace ℝ (Fin (2 + 2))) :
    -ucGenLagrangianCost ucSampleGen1 lam (ucGenPlanEquivProd 2 sampleGen1PlanB) =
      -32 + 3 * lam (Fin.castAdd 2 1) + 3 * lam (Fin.natAdd 2 1) := by
  rw [ucGenLagrangianCost_def, Fin.sum_univ_two]
  simp [ucGenPlanEquivProd_apply, sampleGen1PlanB, ucSampleGen1_fields]; ring

/-- Global lower bound `-(181 / 3) ≤ totalObj (ucDualComponents ucSampleProblem) lam` for every
`lam : EuclideanSpace ℝ (Fin (2 + 2))` (and in particular on `dualOrthant 2`), obtained via the
convex combination of the four active feasible schedules. -/
theorem totalObj_ucDualComponents_ucSampleProblem_le (lam : EuclideanSpace ℝ (Fin (2 + 2))) :
    -(181 / 3 : ℝ) ≤ totalObj (ucDualComponents ucSampleProblem) lam := by
  have h0a := le_ucNegDualComponent_of_isGenFeasible lam sampleGen0PlanA_isGenFeasible
  have h0b := le_ucNegDualComponent_of_isGenFeasible lam sampleGen0PlanB_isGenFeasible
  have h1a := le_ucNegDualComponent_of_isGenFeasible lam
    (zeroPlan_isGenFeasible ucSampleGen1_fields.2.2.2.2.2.2.2.2.2.2.2)
  have h1b := le_ucNegDualComponent_of_isGenFeasible lam sampleGen1PlanB_isGenFeasible
  rw [neg_ucGenLagrangianCost_sampleGen0PlanA] at h0a
  rw [neg_ucGenLagrangianCost_sampleGen0PlanB] at h0b
  rw [neg_ucGenLagrangianCost_zeroPlan_gen1] at h1a
  rw [neg_ucGenLagrangianCost_sampleGen1PlanB] at h1b
  have hdem : ucDemandDualComponent ucSampleProblem lam =
      3 * lam (Fin.castAdd 2 0) + 6 * lam (Fin.castAdd 2 1) +
        lam (Fin.natAdd 2 0) + 2 * lam (Fin.natAdd 2 1) := by
    rw [ucDemandDualComponent_def, Fin.sum_univ_two, ucSampleProblem_fields.2.2.1,
      ucSampleProblem_fields.2.2.2.1, ucSampleProblem_fields.2.2.2.2.1,
      ucSampleProblem_fields.2.2.2.2.2]
    ring
  rw [totalObj_ucDualComponents, Fin.sum_univ_two, ucSampleProblem_fields.1,
    ucSampleProblem_fields.2.1, hdem]
  linarith

private lemma ucGenFeasibleVec_two_elim {spec : GeneratorSpec} {p : UcGenVec 2}
    (hp : p ∈ ucGenFeasibleVec (nT := 2) spec) :
    (p.1 0 = 0 ∨ p.1 0 = 1) ∧ (p.1 1 = 0 ∨ p.1 1 = 1) ∧
    (p.2.1 1 = 0 ∨ p.2.1 1 = 1) ∧
    (0 ≤ p.2.1 0 ∧ 0 ≤ p.2.1 1 ∧ 0 ≤ p.2.2.1 0 ∧ 0 ≤ p.2.2.1 1) ∧
    (0 ≤ p.2.2.2 0 ∧ p.2.2.2 0 ≤ spec.pMax * p.1 0 ∧ p.2.2.2 1 ≤ spec.pMax * p.1 1) ∧
    (p.2.2.2 1 - p.2.2.2 0 ≤ spec.pRu * p.1 0 + spec.pSu * p.2.1 1) ∧
    (p.1 0 - spec.initOn = p.2.1 0 - p.2.2.1 0) ∧
    (p.1 1 - p.1 0 = p.2.1 1 - p.2.2.1 1) := by
  rw [mem_ucGenFeasibleVec_iff, isGenFeasible_iff, ucGenPlanEquivProd_symm_apply] at hp
  rcases hp with ⟨hOn, hSt, hSh, hPow0, _, hPowMax, hRU, _, _, _, _, hT0, hT1⟩
  dsimp only at hOn hSt hSh hPow0 hPowMax hRU hT0 hT1
  refine ⟨hOn 0, hOn 1, hSt 1,
    ⟨by rcases hSt 0 with h | h <;> linarith, by rcases hSt 1 with h | h <;> linarith,
      by rcases hSh 0 with h | h <;> linarith, by rcases hSh 1 with h | h <;> linarith⟩,
    ⟨hPow0 0, hPowMax 0, hPowMax 1⟩, hRU 0 (by decide), hT0 (by decide), hT1 0 (by decide)⟩

private lemma ucNegDualComponent_ucSampleGen0_le :
    ucNegDualComponent 2 ucSampleGen0 ucSampleDualOpt ≤ 3 := by
  rw [ucNegDualComponent_def]
  refine (Optimization.supEnvelope_le_iff
    ⟨ucGenPlanEquivProd 2 sampleGen0PlanA, sampleGen0PlanA_isGenFeasible⟩
    (isCompact_ucGenFeasibleVec ucSampleGen0)
    (continuous_neg_ucGenLagrangianCost ucSampleGen0 ucSampleDualOpt).continuousOn).2 ?_
  intro p hp
  rcases ucGenFeasibleVec_two_elim hp with
    ⟨hOn0, hOn1, hSt1, ⟨hSt0, hSt1_nn, hSh0, hSh1⟩, ⟨hP0_nn, hP0_max, hP1_max⟩, hRU01, hT0, hT1⟩
  have hval : -ucGenLagrangianCost ucSampleGen0 ucSampleDualOpt p =
      -10 * p.1 0 - 5 * p.2.1 0 + (16 / 3 : ℝ) * p.2.2.2 1 -
        (10 / 3 : ℝ) * p.1 1 - 5 * p.2.1 1 := by
    rw [ucGenLagrangianCost_def, Fin.sum_univ_two, ucSampleDualOpt_castAdd,
      ucSampleDualOpt_castAdd, ucSampleDualOpt_natAdd, ucSampleDualOpt_natAdd]
    simp only [ucSampleGen0_fields]; norm_num; ring
  simp only [ucSampleGen0_fields] at hP0_max hP1_max hRU01 hT0
  rw [hval]
  rcases hOn0 with h0 | h0 <;> rcases hOn1 with h1 | h1
  · rw [h0] at hP0_max; rw [h1] at hP1_max; linarith
  · rw [h0] at hP0_max hRU01 hT1; rw [h1] at hP1_max hT1
    have hst1_1 : p.2.1 1 = 1 := by rcases hSt1 with hs | hs <;> linarith
    linarith
  · rw [h0] at hT0; rw [h1] at hP1_max; linarith
  · rw [h0] at hT0; rw [h1] at hP1_max; linarith

private lemma ucNegDualComponent_ucSampleGen1_le :
    ucNegDualComponent 2 ucSampleGen1 ucSampleDualOpt ≤ 0 := by
  rw [ucNegDualComponent_def]
  refine (Optimization.supEnvelope_le_iff
    (nonempty_ucGenFeasibleVec_of_initOn_zero ucSampleGen1_fields.2.2.2.2.2.2.2.2.2.2.2)
    (isCompact_ucGenFeasibleVec ucSampleGen1)
    (continuous_neg_ucGenLagrangianCost ucSampleGen1 ucSampleDualOpt).continuousOn).2 ?_
  intro p hp
  rcases ucGenFeasibleVec_two_elim hp with
    ⟨hOn0, hOn1, hSt1, ⟨hSt0, hSt1_nn, hSh0, hSh1⟩, ⟨hP0_nn, hP0_max, hP1_max⟩, hRU01, hT0, hT1⟩
  have hval : -ucGenLagrangianCost ucSampleGen1 ucSampleDualOpt p =
      -15 * p.1 0 - p.2.2.2 0 - 8 * p.2.1 0 + (13 / 3 : ℝ) * p.2.2.2 1 -
        5 * p.1 1 - 8 * p.2.1 1 := by
    rw [ucGenLagrangianCost_def, Fin.sum_univ_two, ucSampleDualOpt_castAdd,
      ucSampleDualOpt_castAdd, ucSampleDualOpt_natAdd, ucSampleDualOpt_natAdd]
    simp only [ucSampleGen1_fields]; norm_num; ring
  simp only [ucSampleGen1_fields] at hP0_max hP1_max hRU01 hT0
  rw [hval]
  rcases hOn0 with h0 | h0 <;> rcases hOn1 with h1 | h1
  · rw [h0] at hP0_max; rw [h1] at hP1_max; linarith
  · rw [h0] at hP0_max hRU01 hT1; rw [h1] at hP1_max hT1
    have hst1_1 : p.2.1 1 = 1 := by rcases hSt1 with hs | hs <;> linarith
    linarith
  · rw [h0] at hT0; rw [h1] at hP1_max; linarith
  · rw [h0] at hT0; rw [h1] at hP1_max; linarith

/-- Exact evaluation of the composite dual objective at `ucSampleDualOpt`:
`totalObj (ucDualComponents ucSampleProblem) ucSampleDualOpt = -(181 / 3)`. -/
theorem totalObj_ucDualComponents_ucSampleDualOpt :
    totalObj (ucDualComponents ucSampleProblem) ucSampleDualOpt = -(181 / 3 : ℝ) := by
  have h0_ge := le_ucNegDualComponent_of_isGenFeasible ucSampleDualOpt sampleGen0PlanB_isGenFeasible
  rw [neg_ucGenLagrangianCost_sampleGen0PlanB, ucSampleDualOpt_castAdd, ucSampleDualOpt_castAdd]
    at h0_ge
  norm_num at h0_ge
  have h0_eq : ucNegDualComponent 2 ucSampleGen0 ucSampleDualOpt = 3 :=
    le_antisymm ucNegDualComponent_ucSampleGen0_le h0_ge
  have h1_ge := le_ucNegDualComponent_of_isGenFeasible ucSampleDualOpt
    (zeroPlan_isGenFeasible ucSampleGen1_fields.2.2.2.2.2.2.2.2.2.2.2)
  rw [neg_ucGenLagrangianCost_zeroPlan_gen1] at h1_ge
  have h1_eq : ucNegDualComponent 2 ucSampleGen1 ucSampleDualOpt = 0 :=
    le_antisymm ucNegDualComponent_ucSampleGen1_le h1_ge
  have hdem : ucDemandDualComponent ucSampleProblem ucSampleDualOpt = (190 / 3 : ℝ) := by
    rw [ucDemandDualComponent_def, Fin.sum_univ_two, ucSampleProblem_fields.2.2.1,
      ucSampleProblem_fields.2.2.2.1, ucSampleProblem_fields.2.2.2.2.1,
      ucSampleProblem_fields.2.2.2.2.2, ucSampleDualOpt_castAdd, ucSampleDualOpt_castAdd,
      ucSampleDualOpt_natAdd, ucSampleDualOpt_natAdd]
    norm_num
  rw [totalObj_ucDualComponents, Fin.sum_univ_two, ucSampleProblem_fields.1,
    ucSampleProblem_fields.2.1, hdem, h0_eq, h1_eq]
  norm_num

/-- `ucSampleDualOpt` belongs to the optimal dual solution set of `ucSampleProblem`. -/
theorem ucSampleDualOpt_mem_optimalSet :
    ucSampleDualOpt ∈ optimalSet (dualOrthant 2) (ucDualComponents ucSampleProblem) := by
  rw [mem_optimalSet_iff_isMinOn]
  refine ⟨ucSampleDualOpt_mem_dualOrthant, fun lam _ ↦ ?_⟩
  rw [totalObj_ucDualComponents_ucSampleDualOpt]
  exact totalObj_ucDualComponents_ucSampleProblem_le lam

/-- The optimal dual solution set of `ucSampleProblem` over `dualOrthant 2` is nonempty. -/
theorem nonempty_optimalSet_ucSampleProblem :
    (optimalSet (dualOrthant 2) (ucDualComponents ucSampleProblem)).Nonempty :=
  ⟨ucSampleDualOpt, ucSampleDualOpt_mem_optimalSet⟩

end SampleDualOptimum

end Papers.arxiv_2110_12533.UnitCommitment

end
