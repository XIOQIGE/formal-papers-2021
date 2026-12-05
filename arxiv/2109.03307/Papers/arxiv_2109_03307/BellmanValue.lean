module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.MDPFoundations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stopping-Time Cost Evaluation and Policy Value Iteration

This module formalizes Section VI (part 1) of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
the reward and stopped-cost functionals, stopping-time Green-operator evaluation (Proposition 1),
and policy evaluation/Bellman/Dirichlet equations and linear value iteration.

## Main declarations

* `Papers.arxiv_2109_03307.rewardProcess`, `Papers.arxiv_2109_03307.stoppedCost`,
  `Papers.arxiv_2109_03307.stageCostVec`,
  `Papers.arxiv_2109_03307.prop_relationGreenAndValue`,
  `Papers.arxiv_2109_03307.stoppedCost_eq_of_dirichlet`,
  `Papers.arxiv_2109_03307.policyValueIter`,
  `Papers.arxiv_2109_03307.tendsto_policyValueIter`

## Source correspondence

* `\label{Sec.DynamicProgramingStoppingTime}` — `rewardProcess`, `stoppedCost`, `stageCostVec`.
* `\label{Eq.RewardProcess}` — `rewardProcess`, `rewardProcess_apply`.
* `\label{Eq.OptimisationFunction}` — `stoppedCost`.
* `\label{RelationGreenAndValue}` — `stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn`,
  `prop_relationGreenAndValue`.
* `\label{Eq.BellmanPolicy}` — `stoppedCost_restrict_eq_add_mdpTabooMatrix_mulVec`,
  `mdpLaplacian_mulVec_stoppedCost_restrict`.
* `\label{Eq.ResultDirichletProblem}` — `stoppedCost_eq_of_dirichlet`.
* `\label{Eq.IterativeValue}` — `policyValueIter`, `policyValueIter_eq_sum_pow`,
  `tendsto_policyValueIter`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

private theorem sum_subtype_eq_sum_of_eq_zero {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) (hg : ∀ x ∉ S, g x = 0) : ∑ s : S, g s.1 = ∑ x : α, g x := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (· ∈ S) Finset.univ)
    (fun x _ hx ↦ hg x (by simpa using hx))]
  exact Finset.sum_bij (fun (s : S) _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)


/-! ### Section VI: Dynamic Programming with Stopping Time -/

/-- State-action reward process `ρ_t(ω) = ρ(U_t, X_t)` (`\label{Eq.RewardProcess}`). -/
def rewardProcess {X U : Type*} (ρ : U → X → ℝ) (t : ℕ) (ω : ℕ → X × U) : ℝ :=
  ρ (ω t).2 (ω t).1
theorem rewardProcess_def {X U : Type*} (ρ : U → X → ℝ) (t : ℕ) (ω : ℕ → X × U) :
    rewardProcess ρ t ω = ρ (ω t).2 (ω t).1 := by rfl
@[simp, grind =] theorem rewardProcess_apply {X U : Type*} (ρ : U → X → ℝ) (t : ℕ)
    (ω : ℕ → X × U) : rewardProcess ρ t ω = ρ (ω t).2 (ω t).1 := by rfl

/-- Expected cumulative cost `V_π(i) = 𝔼_π[∑_{t=0}^τ ρ_t | X_0 = i]` stopped at `τ = firstHitTime E`
(`\label{Eq.OptimisationFunction}`). -/
def stoppedCost {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) (π : Policy X U) (i : X) : ℝ :=
  ∫ ω, (∑' t : ℕ, if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then
    rewardProcess ρ t ω else 0) ∂mdpPointLaw P_c π i
theorem stoppedCost_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) (π : Policy X U) (i : X) :
    stoppedCost P_c ρ E π i = ∫ ω, (∑' t : ℕ, if (t : WithTop ℕ) ≤
      firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0)
      ∂mdpPointLaw P_c π i := by rfl

/-- Stage expected cost vector `R_π(i) = ∑_u π_{iu} ρ(u, i)` restricted to `H`
(`\label{RelationGreenAndValue}`). -/
def stageCostVec {X U : Type*} [Fintype U] (ρ : U → X → ℝ) (H : Set X) (π : Policy X U)
    (i : H) : ℝ := ∑ u : U, policyMatrix π i.1 u * ρ u i.1
theorem stageCostVec_def {X U : Type*} [Fintype U] (ρ : U → X → ℝ) (H : Set X) (π : Policy X U) :
    stageCostVec ρ H π = fun i ↦ ∑ u : U, policyMatrix π i.1 u * ρ u i.1 := by rfl
@[simp, grind =] theorem stageCostVec_apply {X U : Type*} [Fintype U] (ρ : U → X → ℝ) (H : Set X)
    (π : Policy X U) (i : H) : stageCostVec ρ H π i = ∑ u : U, policyMatrix π i.1 u * ρ u i.1 := by
  rfl
theorem stageCostVec_nonneg {X U : Type*} [Fintype U] {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (H : Set X) (π : Policy X U) : 0 ≤ stageCostVec ρ H π := fun i ↦
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (policyMatrix_nonneg π i.1 u) (hρ u i.1)

theorem stageCostVec_eq_matrixDiag {X U : Type*} [Fintype U] (ρ : U → X → ℝ) (H : Set X)
    (π : Policy X U) (i : H) :
    stageCostVec ρ H π i = matrixDiag (policyMatrix π * Matrix.of ρ) i.1 := by
  rw [stageCostVec_apply, matrixDiag_apply, Matrix.mul_apply]; rfl

private theorem stoppedCost_integrand_eq_lt {X U : Type*} {ρ : U → X → ℝ} {E : Set X}
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (ω : ℕ → X × U) (t : ℕ) :
    (if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0) =
      if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0 := by
  by_cases hlt : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
  · simp [hlt, hlt.le]
  · by_cases hle : (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1)
    · have heq : firstHitTime E (fun n ↦ (ω n).1) = (t : WithTop ℕ) :=
        le_antisymm (not_lt.1 hlt) hle
      have hmem : (ω t).1 ∈ E := by
        have hm := stoppedValue_firstHitTime_mem (A := E) (ω := fun n ↦ (ω n).1)
          (by rw [heq]; exact WithTop.coe_ne_top)
        rwa [stoppedValue_of_eq heq] at hm
      simp [hle, hlt, rewardProcess_apply, hρE _ _ hmem]
    · simp [hle, hlt]

private theorem mdpPointLaw_ae_fst_zero {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Countable U] (P_c : X → U → PMF X) (π : Policy X U) (i : X) :
    ∀ᵐ ω ∂mdpPointLaw P_c π i, (ω 0).1 = i := by
  have hnull : mdpPointLaw P_c π i {ω | (ω 0).1 ≠ i} = 0 := by
    have hm : Measurable (fun ω : ℕ → X × U ↦ fun t ↦ (ω t).1) := by fun_prop
    have hpre : {ω : ℕ → X × U | (ω 0).1 ≠ i} =
        (fun ω t ↦ (ω t).1) ⁻¹' {w : ℕ → X | w 0 ≠ i} := rfl
    have hm0 : MeasurableSet {w : ℕ → X | w 0 ≠ i} :=
      ((measurableSet_singleton i).preimage (measurable_pi_apply 0)).compl
    rw [hpre, ← Measure.map_apply hm hm0, mdpPointLaw_map_fst_eq_chainPointLaw, chainPointLaw_def,
      chainLaw_def]
    exact ae_iff.1 (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (Kernel.ofPMF (inducedTransition P_c π)) i)
  exact ae_iff.2 (by simpa using hnull)

theorem stoppedCost_eq_zero_of_mem {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} {E : Set X} (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0)
    (π : Policy X U) {e : X} (he : e ∈ E) : stoppedCost P_c ρ E π e = 0 := by
  rw [stoppedCost_def]
  refine integral_eq_zero_of_ae ((mdpPointLaw_ae_fst_zero P_c π e).mono fun ω h0 ↦ ?_)
  have hhit : firstHitTime E (fun n ↦ (ω n).1) = 0 :=
    firstHitTime_eq_zero_of_mem (by simpa using h0.symm ▸ he)
  simp_rw [stoppedCost_integrand_eq_lt hρE, hhit]
  simp

private theorem measurableSet_lt_firstHitTime_fst {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace U] (E : Set X) (t : ℕ) :
    MeasurableSet[pathFiltration (X × U) t]
      {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} := by
  have heq : {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} =
      ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X × U ↦ ω s) ⁻¹' {xu : X × U | xu.1 ∈ Eᶜ} := by
    ext ω; simp [lt_firstHitTime_iff, Finset.mem_Iic]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s hs ↦
    (pathFiltration (X × U)).mono (Finset.mem_Iic.1 hs) _
      ((adapted_coord (X × U) s) ((DiscreteMeasurableSpace.forall_measurableSet Eᶜ).preimage
        measurable_fst))

private theorem mdpPointLaw_inter_lt_firstHitTime_pair {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Countable U] (P_c : X → U → PMF X) (π : Policy X U) (E : Set X) (i : X) (t : ℕ)
    (j : X) (u : U) :
    mdpPointLaw P_c π i
        ({ω | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} ∩ {ω | ω t = (j, u)}) =
      chainPointLaw (inducedTransition P_c π) i
        {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} * π j u := by
  let A : ℕ → Set (ℕ → X × U) := fun s ↦ {ω | (s : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}
  have hmap := mdpPointLaw_map_fst_eq_chainPointLaw P_c π i
  have hm_lt : ∀ s : ℕ, MeasurableSet {w : ℕ → X | (s : WithTop ℕ) < firstHitTime E w ∧ w s = j} :=
    fun s ↦ ((pathFiltration X).le s _ ((isStoppingTime_firstHitTime E).measurableSet_gt s)).inter
      ((measurableSet_singleton j).preimage (measurable_pi_apply s))
  by_cases hj : j ∈ E
  · have hL : A t ∩ {ω | ω t = (j, u)} = ∅ := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, lt_firstHitTime_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact h1 t le_rfl (by simpa [h2] using hj)
    have hR : {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, lt_firstHitTime_iff, Set.mem_empty_iff_false, iff_false,
        not_and]; intro h1 h2; exact h1 t le_rfl (h2.symm ▸ hj)
    simp only [A] at hL; rw [hL, hR]; simp
  · cases t with
    | zero =>
      have hL : A 0 ∩ {ω | ω 0 = (j, u)} = {ω | ω 0 = (j, u)} := by
        ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [← Nat.cast_zero, lt_firstHitTime_iff]
        intro s hs; rw [Nat.le_zero.1 hs]; simp [h, hj]
      have hR : {w : ℕ → X | ((0 : ℕ) : WithTop ℕ) < firstHitTime E w ∧ w 0 = j} =
          {w | w 0 = j} := by
        ext w; simp only [Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [lt_firstHitTime_iff]
        intro s hs; rw [Nat.le_zero.1 hs, h]; exact hj
      simp only [A] at hL; rw [hL, hR, mdpPointLaw_def, mdpPathLaw_def, chainLaw_eval_zero,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mdpInitPMF_apply,
        chainPointLaw_def, chainLaw_eval_zero, Measure.dirac_apply' i (measurableSet_singleton j)]
      classical
      rw [PMF.pure_apply, Set.indicator_apply]; simp [eq_comm]
    | succ m =>
      have hstep : ∀ v : U,
          mdpPointLaw P_c π i (A (m + 1) ∩ {ω | ω (m + 1) = (j, v)}) =
            (∑' xu : X × U, mdpPointLaw P_c π i (A m ∩ {ω | ω m = xu}) *
              P_c xu.1 xu.2 j) * π j v := fun v ↦ by
        have hm' : A (m + 1) ∩ {ω | ω (m + 1) = (j, v)} = A m ∩ {ω | ω (m + 1) = (j, v)} := by
          ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, lt_firstHitTime_iff,
            Nat.le_succ_iff]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s (Or.inl hs), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
          rcases hs with hs | rfl
          · exact h1 s hs
          · simp [h2, hj]
        rw [hm', mdpPointLaw_def, mdpPathLaw_def,
          chainLaw_inter_eval_succ _ _ (measurableSet_lt_firstHitTime_fst E m) (j, v)]
        dsimp only [A]
        simp_rw [← mdpPathLaw_def, ← mdpPointLaw_def, mdpStepPMF_apply, ← mul_assoc,
          ENNReal.tsum_mul_right]
      have hunion : A (m + 1) ∩ {ω | (ω (m + 1)).1 = j} =
          ⋃ v : U, A (m + 1) ∩ {ω | ω (m + 1) = (j, v)} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(ω (m + 1)).2, h1, Prod.ext h2 rfl⟩,
          fun ⟨v, h1, h2⟩ ↦ ⟨h1, congrArg Prod.fst h2⟩⟩
      have hdisj : Pairwise (Disjoint on fun v : U ↦ A (m + 1) ∩ {ω | ω (m + 1) = (j, v)}) := by
        intro v₁ v₂ hne; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne ?_
        exact congrArg Prod.snd (h₁.2.symm.trans h₂.2)
      have hmeas : ∀ v : U, MeasurableSet (A (m + 1) ∩ {ω | ω (m + 1) = (j, v)}) := fun v ↦
        ((pathFiltration (X × U)).le (m + 1) _ (measurableSet_lt_firstHitTime_fst E (m + 1))).inter
          ((measurableSet_singleton (j, v)).preimage (measurable_pi_apply (m + 1)))
      have hsum : mdpPointLaw P_c π i (A (m + 1) ∩ {ω | (ω (m + 1)).1 = j}) =
          ∑' xu : X × U, mdpPointLaw P_c π i (A m ∩ {ω | ω m = xu}) * P_c xu.1 xu.2 j := by
        rw [hunion, measure_iUnion hdisj hmeas]
        simp_rw [hstep, ENNReal.tsum_mul_left, (π j).tsum_coe, mul_one]
      have hm_fst : Measurable (fun ω : ℕ → X × U ↦ fun t ↦ (ω t).1) := by fun_prop
      have hpre : A (m + 1) ∩ {ω | (ω (m + 1)).1 = j} =
          (fun ω t ↦ (ω t).1) ⁻¹'
            {w : ℕ → X | ((m + 1 : ℕ) : WithTop ℕ) < firstHitTime E w ∧ w (m + 1) = j} := by
        ext ω; rfl
      rw [← hsum, hpre, ← Measure.map_apply hm_fst (hm_lt (m + 1)), hmap] at hstep
      exact hstep u

/-- Direct Green-operator representation of `stoppedCost` under `IsTabooTransientOn`. -/
theorem stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) = mdpGreenOp P_c Eᶜ π *ᵥ stageCostVec ρ Eᶜ π := by
  cases nonempty_fintype X
  let P := inducedTransition P_c π
  let rπ : X → ℝ := fun j ↦ ∑ u : U, policyMatrix π j u * ρ u j
  have hrπ_E : ∀ e ∈ E, rπ e = 0 := fun e he ↦
    Finset.sum_eq_zero fun u _ ↦ by simp [hρE u e he]
  have hint_step : ∀ (i : X) (t : ℕ) (g : X → U → ℝ),
      Integrable (fun ω : ℕ → X × U ↦
        if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
          g (ω t).1 (ω t).2 else 0) (mdpPointLaw P_c π i) ∧
      (∫ ω, (if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
          g (ω t).1 (ω t).2 else 0) ∂mdpPointLaw P_c π i) =
        ∑ p : X × U, (chainPointLaw P i).real
          {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} * (π p.1 p.2).toReal * g p.1 p.2 :=
    fun i t g ↦ by
      let B : X × U → Set (ℕ → X × U) := fun p ↦
        {ω | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} ∩ {ω | ω t = p}
      have hBm : ∀ p : X × U, MeasurableSet (B p) := fun p ↦
        ((pathFiltration (X × U)).le t _ (measurableSet_lt_firstHitTime_fst E t)).inter
          ((measurableSet_singleton p).preimage (measurable_pi_apply t))
      have hfun : (fun ω : ℕ → X × U ↦
            if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
              g (ω t).1 (ω t).2 else 0) =
          fun ω ↦ ∑ p : X × U, (B p).indicator (fun _ ↦ g p.1 p.2) ω := by
        ext ω
        by_cases ht : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
        · simp only [ht, ↓reduceIte]
          symm
          rw [Finset.sum_eq_single (ω t)
            (fun p _ hp ↦ Set.indicator_of_notMem (fun (h : ω ∈ B p) ↦ by
              dsimp only [B] at h; exact hp h.2.symm) _)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          rw [Set.indicator_of_mem (show ω ∈ B (ω t) from ⟨ht, rfl⟩)]
        · simp only [ht, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (fun (h : ω ∈ B p) ↦ by
            dsimp only [B] at h; exact ht h.1) _
      rw [hfun]
      refine ⟨integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_const (g p.1 p.2)).indicator (hBm p), ?_⟩
      rw [integral_finsetSum Finset.univ fun p _ ↦ (integrable_const (g p.1 p.2)).indicator (hBm p)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_indicator_const (g p.1 p.2) (hBm p), smul_eq_mul, measureReal_def,
        mdpPointLaw_inter_lt_firstHitTime_pair P_c π E i t p.1 p.2, ENNReal.toReal_mul,
        ← measureReal_def]
  ext i
  rw [stoppedCost_def]
  simp_rw [stoppedCost_integrand_eq_lt hρE]
  have hsum_P : Summable fun t : ℕ ↦
      (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w} := by
    rw [chainPointLaw_def, ← PMF.toMeasure_pure]
    exact summable_prob_lt_firstHitTime (PMF.pure i.1) hT
  have hF_int : ∀ t : ℕ, Integrable (fun ω : ℕ → X × U ↦
      if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
        rewardProcess ρ t ω else 0) (mdpPointLaw P_c π i.1) := fun t ↦
    (hint_step i.1 t (fun x u ↦ ρ u x)).1
  have hF_norm : Summable fun t : ℕ ↦ ∫ ω, ‖if (t : WithTop ℕ) < firstHitTime E
      (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0‖ ∂mdpPointLaw P_c π i.1 := by
    let C : ℝ := ∑ p : X × U, |ρ p.2 p.1|
    have hnorm_eq : ∀ t : ℕ, (∫ ω, ‖if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
        rewardProcess ρ t ω else 0‖ ∂mdpPointLaw P_c π i.1) =
        ∑ p : X × U, (chainPointLaw P i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} * (π p.1 p.2).toReal * |ρ p.2 p.1| :=
      fun t ↦ by
        rw [show (fun ω : ℕ → X × U ↦ ‖if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
            rewardProcess ρ t ω else 0‖) =
          fun ω ↦ if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
            |ρ (ω t).2 (ω t).1| else 0 by
          ext ω; by_cases ht : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) <;> simp [ht]]
        exact (hint_step i.1 t (fun x u ↦ |ρ u x|)).2
    simp_rw [hnorm_eq]
    refine Summable.of_nonneg_of_le (fun t ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg) (abs_nonneg _))
      (fun t ↦ ?_) (hsum_P.mul_right C)
    calc
      ∑ p : X × U, (chainPointLaw P i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} * (π p.1 p.2).toReal * |ρ p.2 p.1|
          ≤ ∑ p : X × U, (chainPointLaw P i.1).real
              {w | (t : WithTop ℕ) < firstHitTime E w} * 1 * |ρ p.2 p.1| := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            refine mul_le_mul_of_nonneg_right (mul_le_mul (measureReal_mono fun _ h ↦ h.1)
              (by rw [← policyMatrix_apply]; exact policyMatrix_le_one π p.1 p.2)
              ENNReal.toReal_nonneg measureReal_nonneg) (abs_nonneg _)
      _ = (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w} * C := by
            dsimp only [C]; simp_rw [mul_one, ← Finset.mul_sum]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm]
  have hstep_r : ∀ t : ℕ, (∫ ω, (if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
      rewardProcess ρ t ω else 0) ∂mdpPointLaw P_c π i.1) =
      ∑ j : X, (chainPointLaw P i.1).real
        {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} * rπ j := fun t ↦ by
    change (∫ ω, (if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
      ρ (ω t).2 (ω t).1 else 0) ∂mdpPointLaw P_c π i.1) = _
    rw [(hint_step i.1 t (fun x u ↦ ρ u x)).2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; dsimp only [rπ]; simp_rw [policyMatrix_apply]
  simp_rw [hstep_r]
  have hsum_j : ∀ j : X, Summable fun t : ℕ ↦
      (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} * rπ j :=
    fun j ↦ (hsum_P.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun (t : ℕ) ↦ measureReal_mono
        (s₁ := {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j})
        (fun _ hw ↦ hw.1) (measure_ne_top _ _))).mul_right (rπ j)
  rw [Summable.tsum_finsetSum (fun j _ ↦ hsum_j j)]
  have hdot : (∑ j : X, ∑' t : ℕ, (chainPointLaw P i.1).real
      {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} * rπ j) =
      occupationVec (PMF.pure i.1) P (firstHitTime E) ⬝ᵥ rπ := by
    simp only [dotProduct, occupationVec_apply, PMF.toMeasure_pure, chainLaw_dirac]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
  rw [hdot, occupationVec_firstHitTime_dotProduct_of_eq_zero_on (PMF.pure i.1) hT hrπ_E,
    mdpGreenOp_def]
  simp only [dotProduct]
  refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)).trans ?_
  · rw [PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hk (Subtype.ext h)))]; simp
  · have hr_eq : (fun j : ↥Eᶜ ↦ rπ j.1) = stageCostVec ρ Eᶜ π := rfl
    rw [PMF.pure_apply, hr_eq]
    simp

/-- **Proposition 1** (`\label{RelationGreenAndValue}`): under transience of `π` on `H = Eᶜ` and
zero target cost `ρ(u, e) = 0` on `E`, `V_π|_H = G(π) R_π` and `V_π = 0` on `E`. -/
theorem prop_relationGreenAndValue {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) = mdpGreenOp P_c Eᶜ π *ᵥ stageCostVec ρ Eᶜ π ∧
      ∀ e ∈ E, stoppedCost P_c ρ E π e = 0 :=
  ⟨stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π hT.isTabooTransientOn hρE,
    fun _ he ↦ stoppedCost_eq_zero_of_mem P_c hρE π he⟩

section PolicyBellmanAndIteration

/-- Policy value iteration `V^{n+1} = R_π + Q(π) *ᵥ V^n` (`\label{Eq.IterativeValue}`). -/
def policyValueIter {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ) (H : Set X)
    [Fintype H] (π : Policy X U) (V₀ : H → ℝ) (n : ℕ) : H → ℝ :=
  (fun V ↦ stageCostVec ρ H π + mdpTabooMatrix P_c H π *ᵥ V)^[n] V₀
theorem policyValueIter_def {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (H : Set X) [Fintype H] (π : Policy X U) (V₀ : H → ℝ) (n : ℕ) :
    policyValueIter P_c ρ H π V₀ n =
      (fun V ↦ stageCostVec ρ H π + mdpTabooMatrix P_c H π *ᵥ V)^[n] V₀ := by rfl
@[simp, grind =] theorem policyValueIter_zero {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    (ρ : U → X → ℝ) (H : Set X) [Fintype H] (π : Policy X U) (V₀ : H → ℝ) :
    policyValueIter P_c ρ H π V₀ 0 = V₀ := by rfl
@[simp, grind =] theorem policyValueIter_succ {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    (ρ : U → X → ℝ) (H : Set X) [Fintype H] (π : Policy X U) (V₀ : H → ℝ) (n : ℕ) :
    policyValueIter P_c ρ H π V₀ (n + 1) =
      stageCostVec ρ H π + mdpTabooMatrix P_c H π *ᵥ policyValueIter P_c ρ H π V₀ n := by
  rw [policyValueIter_def, Function.iterate_succ_apply']; rfl

theorem policyValueIter_eq_sum_pow {X U : Type*} [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (H : Set X) [Fintype H] (π : Policy X U)
    (V₀ : H → ℝ) (n : ℕ) :
    policyValueIter P_c ρ H π V₀ n =
      (∑ k ∈ Finset.range n, (mdpTabooMatrix P_c H π ^ k) *ᵥ stageCostVec ρ H π) +
        (mdpTabooMatrix P_c H π ^ n) *ᵥ V₀ := by
  rw [mdpTabooMatrix_def]
  exact eq_sum_tabooMatrix_pow_of_rec (policyValueIter_zero P_c ρ H π V₀)
    (fun m ↦ by rw [← mdpTabooMatrix_def]; exact policyValueIter_succ P_c ρ H π V₀ m) n

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U]

/-- Policy Bellman equation `V_π|_H = R_π + Q(π) V_π|_H` (`\label{Eq.BellmanPolicy}`). -/
theorem stoppedCost_restrict_eq_add_mdpTabooMatrix_mulVec [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) =
      stageCostVec ρ Eᶜ π +
        mdpTabooMatrix P_c Eᶜ π *ᵥ (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) := by
  classical
  cases nonempty_fintype X
  exact (eq_add_mdpTabooMatrix_mulVec_iff hT).2
    (stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π hT hρE)

/-- Poisson/Laplacian equation `Δ(π) V_π|_H = R_π` (`\label{Eq.BellmanPolicy}`). -/
theorem mdpLaplacian_mulVec_stoppedCost_restrict [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    mdpLaplacian P_c Eᶜ π *ᵥ (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) = stageCostVec ρ Eᶜ π := by
  cases nonempty_fintype X
  exact (mdpLaplacian_mulVec_eq_iff hT).2
    (stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π hT hρE)

theorem stoppedCost_superharmonic [DecidableEq X] [Finite U]
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    0 ≤ mdpLaplacian P_c Eᶜ π *ᵥ (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1) := by
  cases nonempty_fintype U
  rw [mdpLaplacian_mulVec_stoppedCost_restrict P_c ρ E π hT hρE]
  exact stageCostVec_nonneg hρ Eᶜ π

/-- Dirichlet uniqueness (`\label{Eq.ResultDirichletProblem}`): any function `W` solving
`Δ(π) W|_H = R_π` with boundary condition `W|_E = 0` equals `stoppedCost P_c ρ E π` on `X`. -/
theorem stoppedCost_eq_of_dirichlet [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ] (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) {W : X → ℝ}
    (hbd : ∀ e ∈ E, W e = 0)
    (hlap : mdpLaplacian P_c Eᶜ π *ᵥ (fun i : ↥Eᶜ ↦ W i.1) = stageCostVec ρ Eᶜ π) :
    W = stoppedCost P_c ρ E π := by
  cases nonempty_fintype X
  ext i
  by_cases hi : i ∈ E
  · rw [hbd i hi, stoppedCost_eq_zero_of_mem P_c hρE π hi]
  · have hH : (fun j : ↥Eᶜ ↦ W j.1) = fun j : ↥Eᶜ ↦ stoppedCost P_c ρ E π j.1 := by
      rw [(mdpLaplacian_mulVec_eq_iff hT).1 hlap,
        stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π hT hρE]
    exact congrFun hH ⟨i, hi⟩

theorem tendsto_policyValueIter [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (π : Policy X U) (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (V₀ : ↥Eᶜ → ℝ) :
    Tendsto (policyValueIter P_c ρ Eᶜ π V₀) atTop
      (𝓝 (fun i : ↥Eᶜ ↦ stoppedCost P_c ρ E π i.1)) := by
  classical
  cases nonempty_fintype X
  rw [stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π hT hρE]
  exact tendsto_mdpGreenOp_mulVec_of_rec hT (policyValueIter_zero P_c ρ Eᶜ π V₀)
    (fun m ↦ policyValueIter_succ P_c ρ Eᶜ π V₀ m)

end PolicyBellmanAndIteration

end Papers.arxiv_2109_03307
