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

public import Papers.arxiv_2109_03307.BellmanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countable-Space Policy Evaluation and Green Series (Proposition 1)

This module generalizes the stage-cost vector, Proposition 1 Green-series representation, and
policy Bellman equation from Section VI of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), to arbitrary countable state and action spaces
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03307.stageCostKernel`,
  `Papers.arxiv_2109_03307.stageCostKernel_eq_stageCostVec`
* `Papers.arxiv_2109_03307.summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime`
* `Papers.arxiv_2109_03307.stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt`
* `Papers.arxiv_2109_03307.stoppedCost_restrict_eq_add_tsum_countable`
* `Papers.arxiv_2109_03307.prop_relationGreenAndValue_countable`

## Source correspondence

* `\label{RelationGreenAndValue}` — `stageCostKernel`,
  `summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime`,
  `stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt`,
  `prop_relationGreenAndValue_countable`.
* `\label{Eq.BellmanPolicy}` — `stoppedCost_restrict_eq_add_tsum_countable`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Countable Stage Cost and Green Series Evaluation -/

section CountableStageCost

/-- Countable-action expected stage cost `R_π(i) = ∑' u, (π i u).toReal * ρ u i.1` on `H`. -/
def stageCostKernel {X U : Type*} (ρ : U → X → ℝ) (H : Set X) (π : Policy X U) (i : H) : ℝ :=
  ∑' u : U, (π i.1 u).toReal * ρ u i.1

theorem stageCostKernel_def {X U : Type*} (ρ : U → X → ℝ) (H : Set X) (π : Policy X U) :
    stageCostKernel ρ H π = fun i ↦ ∑' u : U, (π i.1 u).toReal * ρ u i.1 := by rfl

@[simp, grind =] theorem stageCostKernel_apply {X U : Type*} (ρ : U → X → ℝ) (H : Set X)
    (π : Policy X U) (i : H) :
    stageCostKernel ρ H π i = ∑' u : U, (π i.1 u).toReal * ρ u i.1 := by rfl

theorem stageCostKernel_nonneg {X U : Type*} {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (H : Set X) (π : Policy X U) (i : H) : 0 ≤ stageCostKernel ρ H π i :=
  tsum_nonneg fun u ↦ mul_nonneg ENNReal.toReal_nonneg (hρ u i.1)

theorem stageCostKernel_eq_stageCostVec {X U : Type*} [Fintype U] (ρ : U → X → ℝ)
    (H : Set X) (π : Policy X U) (i : H) :
    stageCostKernel ρ H π i = stageCostVec ρ H π i := by
  rw [stageCostKernel_apply, stageCostVec_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [policyMatrix_apply]

end CountableStageCost

section CountableRelationGreenAndValue

private theorem stoppedCost_integrand_eq_lt_cb {X U : Type*} {ρ : U → X → ℝ} {E : Set X}
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (ω : ℕ → X × U) (t : ℕ) :
    (if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0) =
      if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0 := by
  by_cases hlt : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
  · simp only [hlt, hlt.le, ↓reduceIte]
  · by_cases hle : (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1)
    · have heq : firstHitTime E (fun n ↦ (ω n).1) = (t : WithTop ℕ) :=
        le_antisymm (not_lt.1 hlt) hle
      have hmem : (ω t).1 ∈ E := by
        have hm := stoppedValue_firstHitTime_mem (A := E) (ω := fun n ↦ (ω n).1)
          (by rw [heq]; exact WithTop.coe_ne_top)
        rwa [stoppedValue_of_eq heq] at hm
      simp only [hle, hlt, ↓reduceIte, rewardProcess_apply, hρE _ _ hmem]
    · simp only [hle, hlt, ↓reduceIte]

private theorem measurableSet_lt_firstHitTime_fst_cb {X U : Type*} [MeasurableSpace X]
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

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

private theorem mdpPointLaw_inter_lt_firstHitTime_pair_cb (P_c : X → U → PMF X) (π : Policy X U)
    (E : Set X) (i : X) (t : ℕ) (j : X) (u : U) :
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
          chainLaw_inter_eval_succ _ _ (measurableSet_lt_firstHitTime_fst_cb E m) (j, v)]
        dsimp only [A]
        simp_rw [← mdpPathLaw_def, ← mdpPointLaw_def, mdpStepPMF_apply, ← mul_assoc,
          ENNReal.tsum_mul_right]
      have hunion : A (m + 1) ∩ {ω | (ω (m + 1)).1 = j} =
          ⋃ v : U, A (m + 1) ∩ {ω | ω (m + 1) = (j, v)} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(ω (m + 1)).2, h1, Prod.ext h2 rfl⟩,
          fun ⟨v, h1, h2⟩ ↦ ⟨h1, congrArg Prod.fst h2⟩⟩
      have hdisj : Pairwise
          (Disjoint on fun v : U ↦ A (m + 1) ∩ {ω | ω (m + 1) = (j, v)}) := by
        intro v₁ v₂ hne; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne ?_
        exact congrArg Prod.snd (h₁.2.symm.trans h₂.2)
      have hmeas : ∀ v : U, MeasurableSet (A (m + 1) ∩ {ω | ω (m + 1) = (j, v)}) := fun v ↦
        ((pathFiltration (X × U)).le (m + 1) _
          (measurableSet_lt_firstHitTime_fst_cb E (m + 1))).inter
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

private theorem ennreal_hasSum_toReal_bv {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private lemma real_prob_lt_firstHitTime_eq_tsum_tabooKernelPow (P : X → PMF X) (E : Set X)
    (i : ↥Eᶜ) (t : ℕ) :
    (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w} =
        ∑' j : ↥Eᶜ, tabooKernelPow P Eᶜ t i j ∧
      Summable fun j : ↥Eᶜ ↦ tabooKernelPow P Eᶜ t i j := by
  let S : ↥Eᶜ → Set (ℕ → X) := fun j ↦ {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j.1}
  have hdisj : Pairwise (Disjoint on S) := fun a b hab ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
  have hmeas : ∀ j : ↥Eᶜ, MeasurableSet (S j) := fun j ↦
    ((pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)).inter
      ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
  have hun : {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w} = ⋃ j : ↥Eᶜ, S j := by
    ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hne : ∑' j : ↥Eᶜ, chainPointLaw P i.1 (S j) ≠ ⊤ := by
    rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
  have hhas := ennreal_hasSum_toReal_bv hne
  have hterm : ∀ j : ↥Eᶜ, (chainPointLaw P i.1 (S j)).toReal = tabooKernelPow P Eᶜ t i j :=
    fun j ↦ by
      rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
      simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
      exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
  simp_rw [hterm] at hhas
  refine ⟨?_, hhas.summable⟩
  rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]

private lemma isTabooTransientOn_of_summable_prob_lt (P : X → PMF X) {E : Set X}
    (hsum : ∀ i : ↥Eᶜ,
      Summable fun t : ℕ ↦ (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w}) :
    IsTabooTransientOn P Eᶜ := by
  rw [isTabooTransientOn_iff]; intro i hi
  have hlim : Tendsto
      (fun t : ℕ ↦ (chainPointLaw P i).real {w | (t : WithTop ℕ) < firstHitTime E w})
      atTop (𝓝 0) := (hsum ⟨i, hi⟩).tendsto_atTop_zero
  have hle : ∀ t : ℕ, (chainPointLaw P i).real {w | ∀ s : ℕ, w s ∈ Eᶜ} ≤
      (chainPointLaw P i).real {w | (t : WithTop ℕ) < firstHitTime E w} := fun t ↦
    measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s
  have h0 : (chainPointLaw P i).real {w | ∀ s : ℕ, w s ∈ Eᶜ} = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

omit [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U] in
/-- On arbitrary countable state and action spaces, row-summability of the Green kernel
`mdpGreenKernel P_c Eᶜ π i` (under taboo transience) is equivalent to finite expected exit time
`∑' t, ℙ^i[t < τ_E] < ∞`. -/
theorem summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime
    (P_c : X → U → PMF X) {E : Set X} (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ) (i : ↥Eᶜ) :
    Summable (mdpGreenKernel P_c Eᶜ π i) ↔
      Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w} := by
  let P := inducedTransition P_c π
  have hnn : ∀ p : ↥Eᶜ × ℕ, 0 ≤ tabooKernelPow P Eᶜ p.2 i p.1 :=
    fun _ ↦ tabooKernelPow_nonneg _ _ _ _ _
  have heq_fn : (fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w}) =
      fun t : ℕ ↦ ∑' j : ↥Eᶜ, tabooKernelPow P Eᶜ t i j :=
    funext fun t ↦ (real_prob_lt_firstHitTime_eq_tsum_tabooKernelPow P E i t).1
  have hG_eq : mdpGreenKernel P_c Eᶜ π i =
      fun j : ↥Eᶜ ↦ ∑' t : ℕ, tabooKernelPow P Eᶜ t i j := by
    ext j; rw [mdpGreenKernel_def, greenKernel_def]
  rw [heq_fn, hG_eq]
  constructor
  · intro hG
    have hprod : Summable fun p : ↥Eᶜ × ℕ ↦ tabooKernelPow P Eᶜ p.2 i p.1 :=
      (summable_prod_of_nonneg hnn).2
        ⟨fun j ↦ hT.summable_tabooKernelPow i j, hG⟩
    exact ((summable_prod_of_nonneg fun _ : ℕ × ↥Eᶜ ↦
      tabooKernelPow_nonneg _ _ _ _ _).1 hprod.prod_symm).2
  · intro hsum_t
    have hprod_t : Summable fun p : ℕ × ↥Eᶜ ↦ tabooKernelPow P Eᶜ p.1 i p.2 :=
      (summable_prod_of_nonneg fun _ ↦ tabooKernelPow_nonneg _ _ _ _ _).2
        ⟨fun t ↦ (real_prob_lt_firstHitTime_eq_tsum_tabooKernelPow P E i t).2, hsum_t⟩
    have hprod : Summable fun p : ↥Eᶜ × ℕ ↦ tabooKernelPow P Eᶜ p.2 i p.1 := hprod_t.prod_symm
    exact ((summable_prod_of_nonneg hnn).1 hprod).2

/-- Countable-state / countable-action Green representation of `stoppedCost` under bounded
stage costs and finite expected exit time `Summable (fun t ↦ ℙ^i[t < τ_E])`. -/
theorem stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hbd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C)
    {E : Set X} (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (π : Policy X U)
    (hsum_lt : ∀ i : ↥Eᶜ,
      Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w})
    (i : ↥Eᶜ) :
    stoppedCost P_c ρ E π i.1 =
      ∑' j : ↥Eᶜ, mdpGreenKernel P_c Eᶜ π i j * stageCostKernel ρ Eᶜ π j := by
  classical
  let P := inducedTransition P_c π
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ u x, |ρ u x| ≤ C := fun u x ↦ (hC₀ u x).trans (le_max_left C₀ 0)
  have hT := isTabooTransientOn_of_summable_prob_lt P hsum_lt
  let F : ℕ → (ℕ → X × U) → ℝ := fun t ω ↦
    if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0
  have hstep : ∀ t : ℕ, Integrable (F t) (mdpPointLaw P_c π i.1) ∧
      (∫ ω, F t ω ∂mdpPointLaw P_c π i.1) =
        ∑' j : ↥Eᶜ, tabooKernelPow P Eᶜ t i j * stageCostKernel ρ Eᶜ π j := fun t ↦ by
    let A : Set (ℕ → X × U) := {ω | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}
    have hAm : MeasurableSet A :=
      (pathFiltration (X × U)).le t _ (measurableSet_lt_firstHitTime_fst_cb E t)
    have hF_eq_ind : F t = A.indicator (fun ω ↦ ρ (ω t).2 (ω t).1) := by
      ext ω; by_cases ht : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
      · have hmem : ω ∈ A := ht
        rw [Set.indicator_of_mem hmem]; dsimp only [F]
        simp only [ht, ↓reduceIte, rewardProcess_apply]
      · have hnot : ω ∉ A := ht
        rw [Set.indicator_of_notMem hnot]; dsimp only [F]; simp only [ht, ↓reduceIte]
    have hF_meas : Measurable (F t) := by
      rw [hF_eq_ind]
      exact ((measurable_of_countable fun xu : X × U ↦ ρ xu.2 xu.1).comp
        (measurable_pi_apply t)).indicator hAm
    have hF_int : Integrable (F t) (mdpPointLaw P_c π i.1) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
        dsimp only [F]; split_ifs
        · simp only [Real.norm_eq_abs, rewardProcess_apply]; exact hC _ _
        · simp [hC0])
    let B : X × U → Set (ℕ → X × U) := fun p ↦ A ∩ {ω | ω t = p}
    have hBm : ∀ p : X × U, MeasurableSet (B p) := fun p ↦
      hAm.inter ((measurableSet_singleton p).preimage (measurable_pi_apply t))
    have hdisj : Pairwise (Disjoint on B) := fun a b hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
    have hun : A = ⋃ p : X × U, B p := by ext ω; simp [A, B]
    have hint_eq : (∫ ω, F t ω ∂mdpPointLaw P_c π i.1) =
        ∑' p : X × U, (chainPointLaw P i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} *
            (π p.1 p.2).toReal * ρ p.2 p.1 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun ω hω ↦ by
          have hnot : ¬ ((t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)) := hω
          dsimp only [F]; simp only [hnot, ↓reduceIte],
        hun, integral_iUnion hBm hdisj hF_int.integrableOn]
      refine tsum_congr fun p ↦ ?_
      rw [setIntegral_congr_fun (hBm p) (g := fun _ ↦ ρ p.2 p.1) fun ω hω ↦ by
          have hmem : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) := hω.1
          have hwt : ω t = p := hω.2
          dsimp only [F]; simp only [hmem, ↓reduceIte, rewardProcess_apply]; rw [hwt],
        setIntegral_const, smul_eq_mul, measureReal_def,
        mdpPointLaw_inter_lt_firstHitTime_pair_cb P_c π E i.1 t p.1 p.2, ENNReal.toReal_mul,
        ← measureReal_def]
    have hprob_nn : ∀ j : X, Summable fun u : U ↦
        (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} *
          (π j u).toReal := fun j ↦ by
      simp_rw [← policyMatrix_apply]
      exact (summable_policyMatrix_row π j).mul_left _
    have hprod_nn : Summable fun p : X × U ↦
        (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} *
          (π p.1 p.2).toReal * C := by
      have hdisj_j : Pairwise
          (Disjoint on fun j : X ↦ {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j}) :=
        fun a b hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
      have hmeas_j : ∀ j : X,
          MeasurableSet {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} := fun j ↦
        ((pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)).inter
          ((measurableSet_singleton j).preimage (measurable_pi_apply t))
      have hne_j : ∑' j : X, chainPointLaw P i.1
          {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} ≠ ⊤ := by
        rw [← measure_iUnion hdisj_j hmeas_j]; exact measure_ne_top _ _
      have hsum_j : Summable fun j : X ↦
          (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j} :=
        (ennreal_hasSum_toReal_bv hne_j).summable
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg measureReal_nonneg
        ENNReal.toReal_nonneg) hC0).2 ⟨fun j ↦ (hprob_nn j).mul_right C, ?_⟩
      refine (hsum_j.mul_right C).congr fun j ↦ ?_
      simp_rw [tsum_mul_right, tsum_mul_left]
      have hs1 : ∑' u : U, (π j u).toReal = 1 := by
        simp_rw [← policyMatrix_apply]; exact sum_policyMatrix_row_tsum π j
      rw [hs1, mul_one]
    have hprod : Summable fun p : X × U ↦
        (chainPointLaw P i.1).real {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = p.1} *
          (π p.1 p.2).toReal * ρ p.2 p.1 :=
      Summable.of_norm_bounded hprod_nn fun p ↦ by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
          Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC p.2 p.1)
          (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)
    refine ⟨hF_int, hint_eq.trans ?_⟩
    rw [hprod.tsum_prod]
    refine (tsum_subtype_eq_of_support_subset (s := Eᶜ) ?_).symm.trans (tsum_congr fun j ↦ ?_)
    · rintro j hj_mem; by_contra hjH
      simp only [Function.mem_support, ne_eq] at hj_mem
      have hjE : j ∈ E := Set.notMem_compl_iff.1 hjH
      exact hj_mem (by simp [hρE _ j hjE])
    · have ht_sub : {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j.1} =
          {w | (∀ s < t, w s ∈ Eᶜ) ∧ w t = j.1} := by
        ext w; simp only [Set.mem_ofPred_eq, lt_firstHitTime_iff, Set.mem_compl_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
        exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
      simp_rw [ht_sub, ← tabooKernelPow_def, mul_assoc, tsum_mul_left, stageCostKernel_apply]
  have hF_norm : Summable fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂mdpPointLaw P_c π i.1 := by
    refine ((hsum_lt i).mul_right C).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun t ↦ ?_
    have hAm : MeasurableSet
        {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} :=
      (pathFiltration (X × U)).le t _ (measurableSet_lt_firstHitTime_fst_cb E t)
    have hbound : ∀ ω : ℕ → X × U, ‖F t ω‖ ≤
        ({ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}).indicator
          (fun _ ↦ C) ω := fun ω ↦ by
      dsimp only [F]; by_cases ht : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
      · have hmem : ω ∈ {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} := ht
        simp only [ht, ↓reduceIte, Set.indicator_of_mem hmem, Real.norm_eq_abs, rewardProcess_apply]
        exact hC _ _
      · have hnot : ω ∉ {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} := ht
        simp only [ht, ↓reduceIte, Set.indicator_of_notMem hnot, norm_zero, le_rfl]
    calc
      ∫ ω, ‖F t ω‖ ∂mdpPointLaw P_c π i.1
          ≤ ∫ ω, ({ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}).indicator
              (fun _ ↦ C) ω ∂mdpPointLaw P_c π i.1 :=
            integral_mono (hstep t).1.norm ((integrable_const C).indicator hAm) hbound
      _ = (mdpPointLaw P_c π i.1).real
            {ω | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} * C := by
          rw [integral_indicator hAm, setIntegral_const, smul_eq_mul]
      _ = (chainPointLaw (inducedTransition P_c π) i.1).real
            {w | (t : WithTop ℕ) < firstHitTime E w} * C := by
          have hm_fst : Measurable (fun ω : ℕ → X × U ↦ fun n ↦ (ω n).1) := by fun_prop
          have hm_w : MeasurableSet {w : ℕ → X | (t : WithTop ℕ) < firstHitTime E w} :=
            (pathFiltration X).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)
          rw [measureReal_def,
            show {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} =
              (fun ω n ↦ (ω n).1) ⁻¹' {w | (t : WithTop ℕ) < firstHitTime E w} from rfl,
            ← Measure.map_apply hm_fst hm_w, mdpPointLaw_map_fst_eq_chainPointLaw,
            ← measureReal_def]
  rw [stoppedCost_def]
  simp_rw [stoppedCost_integrand_eq_lt_cb hρE]
  rw [← integral_tsum_of_summable_integral_norm (fun t ↦ (hstep t).1) hF_norm]
  simp_rw [(hstep _).2]
  have hprod_pos : Summable fun p : ℕ × ↥Eᶜ ↦ tabooKernelPow P Eᶜ p.1 i p.2 * C :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) hC0).2
      ⟨fun t ↦ (real_prob_lt_firstHitTime_eq_tsum_tabooKernelPow P E i t).2.mul_right C,
        ((hsum_lt i).mul_right C).congr fun t ↦ by
          rw [tsum_mul_right, (real_prob_lt_firstHitTime_eq_tsum_tabooKernelPow P E i t).1]⟩
  have hprod_R : Summable fun p : ℕ × ↥Eᶜ ↦
      tabooKernelPow P Eᶜ p.1 i p.2 * stageCostKernel ρ Eᶜ π p.2 :=
    Summable.of_norm_bounded hprod_pos fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (tabooKernelPow_nonneg _ _ _ _ _)
      have hdom : Summable fun u : U ↦ (π p.2.1 u).toReal * C := by
        simp_rw [← policyMatrix_apply]; exact (summable_policyMatrix_row π p.2.1).mul_right C
      have hterm : Summable fun u : U ↦ (π p.2.1 u).toReal * ρ u p.2.1 :=
        Summable.of_norm_bounded hdom fun u ↦ by
          rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC u p.2.1) ENNReal.toReal_nonneg
      calc
        |stageCostKernel ρ Eᶜ π p.2|
            ≤ ∑' u : U, ‖(π p.2.1 u).toReal * ρ u p.2.1‖ := norm_tsum_le_tsum_norm hterm.norm
        _ ≤ ∑' u : U, (π p.2.1 u).toReal * C := by
            refine hterm.norm.tsum_le_tsum (fun u ↦ ?_) hdom
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hC u p.2.1) ENNReal.toReal_nonneg
        _ = C := by
            have hs1 : ∑' u : U, (π p.2.1 u).toReal = 1 := by
              simp_rw [← policyMatrix_apply]; exact sum_policyMatrix_row_tsum π p.2.1
            rw [tsum_mul_right, hs1, one_mul]
  rw [← hprod_R.tsum_comm' (hprod_R.prod_factor) (hprod_R.prod_symm.prod_factor)]
  exact tsum_congr fun j ↦ by
    dsimp only; rw [tsum_mul_right, mdpGreenKernel_def, greenKernel_def]

/-- Countable-state Bellman equation `V_π|_H = R_π + ∑' j, Q(i, j) V_π(j)` under taboo
transience, row-summable Green kernel, and bounded stage costs (`\label{Eq.BellmanPolicy}`). -/
theorem stoppedCost_restrict_eq_add_tsum_countable
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hbd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C)
    {E : Set X} (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hsumG : ∀ i : ↥Eᶜ, Summable (mdpGreenKernel P_c Eᶜ π i)) (i : ↥Eᶜ) :
    stoppedCost P_c ρ E π i.1 =
      stageCostKernel ρ Eᶜ π i +
        ∑' j : ↥Eᶜ, mdpTabooMatrix P_c Eᶜ π i j * stoppedCost P_c ρ E π j.1 := by
  classical
  let P := inducedTransition P_c π
  have hsum_lt : ∀ x : ↥Eᶜ,
      Summable fun t : ℕ ↦ (chainPointLaw P x.1).real {w | (t : WithTop ℕ) < firstHitTime E w} :=
    fun x ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π hT x).1 (hsumG x)
  have hV : ∀ x : ↥Eᶜ, stoppedCost P_c ρ E π x.1 =
      ∑' m : ↥Eᶜ, mdpGreenKernel P_c Eᶜ π x m * stageCostKernel ρ Eᶜ π m :=
    fun x ↦ stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hbd hρE π hsum_lt x
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ u x, |ρ u x| ≤ C := fun u x ↦ (hC₀ u x).trans (le_max_left C₀ 0)
  have hR_le : ∀ m : ↥Eᶜ, |stageCostKernel ρ Eᶜ π m| ≤ C := fun m ↦ by
    have hdom : Summable fun u : U ↦ (π m.1 u).toReal * C := by
      simpa [policyMatrix_apply] using (summable_policyMatrix_row π m.1).mul_right C
    have hterm : Summable fun u : U ↦ (π m.1 u).toReal * ρ u m.1 :=
      Summable.of_norm_bounded hdom fun u ↦ by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC u m.1) ENNReal.toReal_nonneg
    calc
      |stageCostKernel ρ Eᶜ π m|
          ≤ ∑' u : U, ‖(π m.1 u).toReal * ρ u m.1‖ := norm_tsum_le_tsum_norm hterm.norm
      _ ≤ ∑' u : U, (π m.1 u).toReal * C := by
          refine hterm.norm.tsum_le_tsum (fun u ↦ ?_) hdom
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hC u m.1) ENNReal.toReal_nonneg
      _ = C := by
          have hs1 : ∑' u : U, (π m.1 u).toReal = 1 := by
            simpa [policyMatrix_apply] using sum_policyMatrix_row_tsum π m.1
          rw [tsum_mul_right, hs1, one_mul]
  have hcol_QG : ∀ m : ↥Eᶜ, Summable fun j : ↥Eᶜ ↦
      mdpTabooMatrix P_c Eᶜ π i j * mdpGreenKernel P_c Eᶜ π j m := fun m ↦ by
    obtain ⟨B, _, hB⟩ := hT.exists_bound_tabooKernelPow_sum m
    refine ((summable_mdpTabooMatrix_row P_c Eᶜ π i).mul_right B).of_nonneg_of_le
      (fun j ↦ mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _) (mdpGreenKernel_nonneg _ _ _ _ _))
      fun j ↦ mul_le_mul_of_nonneg_left ?_ (mdpTabooMatrix_nonneg _ _ _ _ _)
    rw [mdpGreenKernel_def, greenKernel_def]
    exact (hT.summable_tabooKernelPow j m).tsum_le_of_sum_range_le (hB j)
  have hQG_le : ∀ m : ↥Eᶜ,
      (∑' j : ↥Eᶜ, mdpTabooMatrix P_c Eᶜ π i j * mdpGreenKernel P_c Eᶜ π j m) ≤
        mdpGreenKernel P_c Eᶜ π i m := fun m ↦ by
    have hleft := mdpGreenKernel_eq_one_add_tsum_left hT i m
    have hite : (0 : ℝ) ≤ if i = m then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hprod_QG_swap : Summable fun p : ↥Eᶜ × ↥Eᶜ ↦
      mdpTabooMatrix P_c Eᶜ π i p.2 * mdpGreenKernel P_c Eᶜ π p.2 p.1 :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _)
      (mdpGreenKernel_nonneg _ _ _ _ _)).2 ⟨hcol_QG, (hsumG i).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _)
        (mdpGreenKernel_nonneg _ _ _ _ _))
      hQG_le⟩
  have hprod_QG : Summable fun p : ↥Eᶜ × ↥Eᶜ ↦
      mdpTabooMatrix P_c Eᶜ π i p.1 * mdpGreenKernel P_c Eᶜ π p.1 p.2 :=
    hprod_QG_swap.prod_symm
  have hprod_QGR : Summable fun p : ↥Eᶜ × ↥Eᶜ ↦
      mdpTabooMatrix P_c Eᶜ π i p.1 *
        (mdpGreenKernel P_c Eᶜ π p.1 p.2 * stageCostKernel ρ Eᶜ π p.2) :=
    Summable.of_norm_bounded (hprod_QG.mul_right C) fun p ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _),
        Real.norm_of_nonneg (mdpGreenKernel_nonneg _ _ _ _ _), Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hR_le p.2)
        (mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _) (mdpGreenKernel_nonneg _ _ _ _ _))
  have hsum_V_all : ∀ x : ↥Eᶜ, Summable fun m : ↥Eᶜ ↦
      mdpGreenKernel P_c Eᶜ π x m * stageCostKernel ρ Eᶜ π m := fun x ↦
    Summable.of_norm_bounded ((hsumG x).mul_right C) fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (mdpGreenKernel_nonneg _ _ _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hR_le m) (mdpGreenKernel_nonneg _ _ _ _ _)
  rw [hV i]
  have hG_split : (fun m : ↥Eᶜ ↦ mdpGreenKernel P_c Eᶜ π i m * stageCostKernel ρ Eᶜ π m) =
      fun m ↦ (if i = m then stageCostKernel ρ Eᶜ π m else 0) +
        (∑' j : ↥Eᶜ, mdpTabooMatrix P_c Eᶜ π i j * mdpGreenKernel P_c Eᶜ π j m) *
          stageCostKernel ρ Eᶜ π m := by
    ext m; rw [mdpGreenKernel_eq_one_add_tsum_left hT i m, add_mul]; congr 1
    split_ifs <;> simp
  have hsum_ite : Summable fun m : ↥Eᶜ ↦ if i = m then stageCostKernel ρ Eᶜ π m else 0 :=
    summable_of_ne_finset_zero (s := {i}) fun m hm ↦ by
      simp [show i ≠ m from Ne.symm (Finset.mem_singleton.not.1 hm)]
  have hsum_rest : Summable fun m : ↥Eᶜ ↦
      (∑' j : ↥Eᶜ, mdpTabooMatrix P_c Eᶜ π i j * mdpGreenKernel P_c Eᶜ π j m) *
        stageCostKernel ρ Eᶜ π m :=
    Summable.of_norm_bounded ((hsumG i).mul_right C) fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg
        (mdpTabooMatrix_nonneg _ _ _ _ _) (mdpGreenKernel_nonneg _ _ _ _ _)), Real.norm_eq_abs]
      exact mul_le_mul (hQG_le m) (hR_le m) (abs_nonneg _) (mdpGreenKernel_nonneg _ _ _ _ _)
  rw [tsum_congr fun m ↦ congrFun hG_split m, hsum_ite.tsum_add hsum_rest]
  congr 1
  · rw [tsum_eq_single i (fun m hm ↦ by simp [hm.symm])]; simp
  · have h1 : ∀ j : ↥Eᶜ, Summable fun m : ↥Eᶜ ↦
        mdpTabooMatrix P_c Eᶜ π i j *
          (mdpGreenKernel P_c Eᶜ π j m * stageCostKernel ρ Eᶜ π m) :=
      fun j ↦ (hsum_V_all j).mul_left _
    have h2 : ∀ m : ↥Eᶜ, Summable fun j : ↥Eᶜ ↦
        mdpTabooMatrix P_c Eᶜ π i j *
          (mdpGreenKernel P_c Eᶜ π j m * stageCostKernel ρ Eᶜ π m) :=
      fun m ↦ ((hcol_QG m).mul_right (stageCostKernel ρ Eᶜ π m)).congr fun j ↦ mul_assoc _ _ _
    simp_rw [← tsum_mul_right, mul_assoc]
    rw [hprod_QGR.tsum_comm' h1 h2]
    simp_rw [tsum_mul_left, hV]

/-- **Proposition 1 on arbitrary countable state and action spaces**
(`\label{RelationGreenAndValue}`): under taboo transience of `π` on `H = Eᶜ`, row-summability of
`mdpGreenKernel P_c Eᶜ π`, bounded stage costs `|ρ| ≤ C`, and `ρ(u, e) = 0` on `E`, `stoppedCost`
satisfies the Green series representation `V_π(i) = ∑' j, G(i, j) R_π(j)`, the Bellman series
identity `V_π(i) = R_π(i) + ∑' j, Q(i, j) V_π(j)`, and `V_π = 0` on `E`. -/
theorem prop_relationGreenAndValue_countable
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hbd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C)
    {E : Set X} (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hsumG : ∀ i : ↥Eᶜ, Summable (mdpGreenKernel P_c Eᶜ π i)) :
    (∀ i : ↥Eᶜ, stoppedCost P_c ρ E π i.1 =
      ∑' j : ↥Eᶜ, mdpGreenKernel P_c Eᶜ π i j * stageCostKernel ρ Eᶜ π j) ∧
    (∀ i : ↥Eᶜ, stoppedCost P_c ρ E π i.1 = stageCostKernel ρ Eᶜ π i +
      ∑' j : ↥Eᶜ, mdpTabooMatrix P_c Eᶜ π i j * stoppedCost P_c ρ E π j.1) ∧
    (∀ e ∈ E, stoppedCost P_c ρ E π e = 0) :=
  ⟨fun i ↦ stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hbd hρE π
      (fun x ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π hT x).1
        (hsumG x)) i,
    fun i ↦ stoppedCost_restrict_eq_add_tsum_countable P_c hbd hρE π hT hsumG i,
    fun _ he ↦ stoppedCost_eq_zero_of_mem P_c hρE π he⟩

end CountableRelationGreenAndValue

end Papers.arxiv_2109_03307
