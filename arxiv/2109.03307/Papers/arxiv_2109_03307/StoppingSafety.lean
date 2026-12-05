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

public import Papers.arxiv_2109_03307.BellmanOptimality
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reach-Avoid Safety Dynamic Programming, Exterior Dirichlet Problem, and Lemma 3

This module formalizes Section VII of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
reach-avoid safety `safetyFun`, one-step forbidden exit `forbiddenStepVec`, exterior Dirichlet
generator characterization and uniqueness (`safetyFun_dirichlet_generator_eq_zero*`,
`safetyFun_eq_of_dirichlet*`), finite and countable Lemma 3 (`lemma_matrixSafety`,
`lemma_matrixSafety_countable`, `tendsto_safetyIter_countable_of_bounded`), subset safety
`subsetSafety`, and minimal safety Bellman optimality (`minSafetyFun_bellman`).

## Main declarations

* `Papers.«arxiv-2109.03307».safetyFun`, `Papers.«arxiv-2109.03307».forbiddenStepVec`,
  `Papers.«arxiv-2109.03307».safetyFun_eq_hittingVec_tsum_indicator`
* `Papers.«arxiv-2109.03307».safetyFun_dirichlet_generator_eq_zero`,
  `Papers.«arxiv-2109.03307».safetyFun_dirichlet_generator_eq_zero_countable`,
  `Papers.«arxiv-2109.03307».safetyFun_eq_of_dirichlet`,
  `Papers.«arxiv-2109.03307».safetyFun_eq_of_dirichlet_countable`
* `Papers.«arxiv-2109.03307».lemma_matrixSafety`,
  `Papers.«arxiv-2109.03307».lemma_matrixSafety_countable`,
  `Papers.«arxiv-2109.03307».safetyStepCountable`,
  `Papers.«arxiv-2109.03307».tendsto_safetyIter_countable_of_bounded`
* `Papers.«arxiv-2109.03307».subsetSafety`, `Papers.«arxiv-2109.03307».subsetSafety_le_iff`,
  `Papers.«arxiv-2109.03307».subsetSafety_le_iff_countable`
* `Papers.«arxiv-2109.03307».minSafetyFun`, `Papers.«arxiv-2109.03307».safetyBellmanOp`,
  `Papers.«arxiv-2109.03307».minSafetyFun_bellman`

## Source correspondence

* `\label{Section.Safety}` — `safetyFun`, `forbiddenStepVec`, `subsetSafety`, `minSafetyFun`.
* `\label{Eq.MeasureDirichlet}`, `\label{Dirichlet_pb}` —
  `safetyFun_dirichlet_generator_eq_zero`, `safetyFun_dirichlet_generator_eq_zero_countable`,
  `safetyFun_eq_of_dirichlet`, `safetyFun_eq_of_dirichlet_countable`.
* `\label{Lemma.MatrixSafety}`, `\label{Eq.RHSsafety}`, `\label{Eq.SafetyEquation}`,
  `\label{Eq.FixedPointSafety}`, `\label{Eq.SafetyAsDynamicSystem}` —
  `forbiddenStepVec`, `lemma_matrixSafety`, `lemma_matrixSafety_of_isTabooTransientOn`,
  `lemma_matrixSafety_countable`, `lemma_matrixSafety_countable_of_isTabooTransientOn`,
  `tendsto_safetyIter_countable_of_bounded`.
* `\label{Eq.IterativeBellaman0}` — `safetyBellmanOp`, `minSafetyFun_bellman`.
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

/-! ### Section VII: Safety as Dynamic Programming -/

section SafetyDP

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Reach-avoid safety function `S_π(i) = ℙ_π^i[τ_{U_forb} < τ_E]` (`\label{Section.Safety}`). -/
def safetyFun (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) : ℝ :=
  (mdpPointLaw P_c π i).real
    {ω | firstHitTime U_forb (fun n ↦ (ω n).1) < firstHitTime E (fun n ↦ (ω n).1)}

theorem safetyFun_def (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i = (mdpPointLaw P_c π i).real
      {ω | firstHitTime U_forb (fun n ↦ (ω n).1) < firstHitTime E (fun n ↦ (ω n).1)} := by rfl

theorem safetyFun_nonneg (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    0 ≤ safetyFun P_c U_forb E π i := by rw [safetyFun_def]; exact measureReal_nonneg

theorem safetyFun_le_one (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i ≤ 1 := by rw [safetyFun_def]; exact measureReal_le_one

private theorem measurableSet_firstHitTime_lt {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (U_forb E : Set α) :
    MeasurableSet {w : ℕ → α | firstHitTime U_forb w < firstHitTime E w} := by
  have heq : {w : ℕ → α | firstHitTime U_forb w < firstHitTime E w} =
      ⋃ t : ℕ, {w | firstHitTime U_forb w = (t : WithTop ℕ)} ∩
        {w | (t : WithTop ℕ) < firstHitTime E w} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨t, h1, h2⟩ ↦ h1 ▸ h2⟩
    lift firstHitTime U_forb w to ℕ using ne_top_of_lt hlt with t ht
    exact ⟨t, rfl, hlt⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    ((pathFiltration α).le t _
      ((isStoppingTime_firstHitTime U_forb).measurableSet_eq_of_countable t)).inter
      ((pathFiltration α).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t))

theorem safetyFun_eq_chainPointLaw_real (P_c : X → U → PMF X) (U_forb E : Set X)
    (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i = (chainPointLaw (inducedTransition P_c π) i).real
      {w | firstHitTime U_forb w < firstHitTime E w} := by
  have hm : Measurable (fun ω : ℕ → X × U ↦ fun n ↦ (ω n).1) := by fun_prop
  have hpre : {ω : ℕ → X × U |
      firstHitTime U_forb (fun n ↦ (ω n).1) < firstHitTime E (fun n ↦ (ω n).1)} =
      (fun ω n ↦ (ω n).1) ⁻¹' {w | firstHitTime U_forb w < firstHitTime E w} := rfl
  rw [safetyFun_def, measureReal_def, hpre,
    ← Measure.map_apply hm (measurableSet_firstHitTime_lt U_forb E),
    mdpPointLaw_map_fst_eq_chainPointLaw, ← measureReal_def]

theorem safetyFun_eq_one_of_mem_forbidden (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U) {i : X} (hi : i ∈ U_forb) :
    safetyFun P_c U_forb E π i = 1 := by
  rw [safetyFun_eq_chainPointLaw_real]
  have hae : ∀ᵐ w ∂chainPointLaw (inducedTransition P_c π) i, w 0 = i := by
    rw [chainPointLaw_def, chainLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (Kernel.ofPMF (inducedTransition P_c π)) i
  have h1 : chainPointLaw (inducedTransition P_c π) i
      {w | firstHitTime U_forb w < firstHitTime E w} = 1 := by
    have hsub : {w : ℕ → X | firstHitTime U_forb w < firstHitTime E w}ᶜ ⊆ {w | w 0 ≠ i} := by
      intro w hw h0
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
      have h0' : firstHitTime U_forb w = 0 := firstHitTime_eq_zero_of_mem (h0.symm ▸ hi)
      rw [h0'] at hw
      have hpos : (0 : WithTop ℕ) < firstHitTime E w := by
        rw [← Nat.cast_zero, lt_firstHitTime_iff]
        intro s hs; rw [Nat.le_zero.1 hs, h0]; exact hUE.notMem_of_mem_left hi
      exact not_lt_of_ge hw hpos
    have hcomp : chainPointLaw (inducedTransition P_c π) i
        {w | firstHitTime U_forb w < firstHitTime E w}ᶜ = 0 :=
      measure_mono_null hsub (ae_iff.1 hae)
    have hc := measure_add_measure_compl (measurableSet_firstHitTime_lt U_forb E)
      (μ := chainPointLaw (inducedTransition P_c π) i)
    rw [hcomp, add_zero, measure_univ] at hc
    exact hc
  simp [measureReal_def, h1]

theorem safetyFun_eq_zero_of_mem_target (P_c : X → U → PMF X) (U_forb : Set X) {E : Set X}
    (π : Policy X U) {i : X} (hi : i ∈ E) : safetyFun P_c U_forb E π i = 0 := by
  rw [safetyFun_eq_chainPointLaw_real]
  have hae : ∀ᵐ w ∂chainPointLaw (inducedTransition P_c π) i, w 0 = i := by
    rw [chainPointLaw_def, chainLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (Kernel.ofPMF (inducedTransition P_c π)) i
  have h0 : chainPointLaw (inducedTransition P_c π) i
      {w | firstHitTime U_forb w < firstHitTime E w} = 0 := by
    have hsub : {w : ℕ → X | firstHitTime U_forb w < firstHitTime E w} ⊆ {w | w 0 ≠ i} := by
      intro w hw h0
      simp only [Set.mem_ofPred_eq] at hw
      rw [firstHitTime_eq_zero_of_mem (A := E) (h0.symm ▸ hi)] at hw
      exact not_lt_of_ge bot_le hw
    exact measure_mono_null hsub (ae_iff.1 hae)
  simp [measureReal_def, h0]

theorem safetyFun_eq_hittingVec_dotProduct [Fintype X] (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i =
      hittingVec (PMF.pure i) (inducedTransition P_c π) (firstHitTime (U_forb ∪ E)) ⬝ᵥ
        U_forb.indicator 1 := by
  rw [safetyFun_eq_chainPointLaw_real, ← chainLaw_dirac, ← PMF.toMeasure_pure]
  exact (hittingVec_firstHitTime_union_dotProduct_indicator (PMF.pure i)
    (inducedTransition P_c π) hUE).symm

theorem safetyFun_eq_hittingVec_tsum_indicator (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i =
      ∑' j : X, hittingVec (PMF.pure i) (inducedTransition P_c π)
        (firstHitTime (U_forb ∪ E)) j * U_forb.indicator 1 j := by
  rw [safetyFun_eq_chainPointLaw_real, ← chainLaw_dirac, ← PMF.toMeasure_pure]
  exact (hittingVec_firstHitTime_union_tsum_indicator (PMF.pure i)
    (inducedTransition P_c π) hUE).symm

end SafetyDP

/-- One-step forbidden-set exit vector `K_π(i) = ∑' u, π_{iu} ∑' k ∈ U_forb, P_c(i, u, k)`
on `H` (`\label{Eq.RHSsafety}`). -/
def forbiddenStepVec {X U : Type*} (P_c : X → U → PMF X) (U_forb H : Set X)
    (π : Policy X U) (i : H) : ℝ :=
  ∑' u : U, policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal
theorem forbiddenStepVec_def {X U : Type*} (P_c : X → U → PMF X) (U_forb H : Set X)
    (π : Policy X U) :
    forbiddenStepVec P_c U_forb H π =
      fun i ↦ ∑' u : U, policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal := by rfl
@[simp, grind =] theorem forbiddenStepVec_apply {X U : Type*} (P_c : X → U → PMF X)
    (U_forb H : Set X) (π : Policy X U) (i : H) :
    forbiddenStepVec P_c U_forb H π i =
      ∑' u : U, policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal := by rfl

theorem forbiddenStepVec_def_sum {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype U_forb] (π : Policy X U) :
    forbiddenStepVec P_c U_forb H π =
      fun i ↦ ∑ u : U, policyMatrix π i.1 u * ∑ k : U_forb, (P_c i.1 u k.1).toReal := by
  ext i; simp_rw [forbiddenStepVec_apply, tsum_fintype]

theorem forbiddenStepVec_eq_sum {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype U_forb] (π : Policy X U) (i : H) :
    forbiddenStepVec P_c U_forb H π i =
      ∑ u : U, policyMatrix π i.1 u * ∑ k : U_forb, (P_c i.1 u k.1).toReal := by
  simp_rw [forbiddenStepVec_apply, tsum_fintype]

theorem forbiddenStepVec_nonneg {X U : Type*} (P_c : X → U → PMF X) (U_forb H : Set X)
    (π : Policy X U) (i : H) : 0 ≤ forbiddenStepVec P_c U_forb H π i :=
  tsum_nonneg fun _ ↦ mul_nonneg (policyMatrix_nonneg _ _ _)
    (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)

theorem forbiddenStepVec_eq_tsum_inducedTransition {X U : Type*} (P_c : X → U → PMF X)
    (U_forb H : Set X) (π : Policy X U) (i : H) :
    forbiddenStepVec P_c U_forb H π i =
      ∑' k : U_forb, (inducedTransition P_c π i.1 k.1).toReal := by
  have hrow_k : ∀ u : U, Summable fun k : U_forb ↦ policyMatrix π i.1 u * (P_c i.1 u k.1).toReal :=
    fun u ↦ ((summable_controlTransition_row P_c i.1 u).comp_injective
      Subtype.coe_injective).mul_left _
  have hle_u : ∀ u : U, (∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤ 1 := fun u ↦
    ((summable_controlTransition_row P_c i.1 u).comp_injective
      Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
      (summable_controlTransition_row P_c i.1 u) |>.trans_eq
      (sum_controlTransition_row_tsum P_c i.1 u)
  have hcol_u : ∀ k : U_forb, Summable fun u : U ↦
      policyMatrix π i.1 u * (P_c i.1 u k.1).toReal := fun k ↦ by
    simpa [policyMatrix_apply] using summable_inducedTransition_mul P_c π i.1 k.1
  have hprod : Summable fun p : U × U_forb ↦
      policyMatrix π i.1 p.1 * (P_c i.1 p.1 p.2.1).toReal :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg (policyMatrix_nonneg _ _ _) ENNReal.toReal_nonneg).2
      ⟨hrow_k, (summable_policyMatrix_row π i.1).of_nonneg_of_le
        (fun u ↦ tsum_nonneg fun _ ↦ mul_nonneg (policyMatrix_nonneg _ _ _) ENNReal.toReal_nonneg)
        fun u ↦ by
          dsimp only; rw [tsum_mul_left]
          exact mul_le_of_le_one_right (policyMatrix_nonneg _ _ _) (hle_u u)⟩
  rw [forbiddenStepVec_apply]
  calc
    ∑' u : U, policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal
        = ∑' u : U, ∑' k : U_forb, policyMatrix π i.1 u * (P_c i.1 u k.1).toReal :=
          tsum_congr fun u ↦ (((summable_controlTransition_row P_c i.1 u).comp_injective
            Subtype.coe_injective).tsum_mul_left (policyMatrix π i.1 u)).symm
    _ = ∑' p : U × U_forb, policyMatrix π i.1 p.1 * (P_c i.1 p.1 p.2.1).toReal :=
          (hprod.tsum_prod' hrow_k).symm
    _ = ∑' q : U_forb × U, policyMatrix π i.1 q.2 * (P_c i.1 q.2 q.1.1).toReal :=
          (Equiv.prodComm U U_forb).tsum_eq
            (fun q : U_forb × U ↦ policyMatrix π i.1 q.2 * (P_c i.1 q.2 q.1.1).toReal)
    _ = ∑' k : U_forb, ∑' u : U, policyMatrix π i.1 u * (P_c i.1 u k.1).toReal :=
          hprod.prod_symm.tsum_prod' hcol_u
    _ = ∑' k : U_forb, (inducedTransition P_c π i.1 k.1).toReal :=
          tsum_congr fun k ↦ by
            rw [inducedTransition_toReal_eq_tsum]; simp only [policyMatrix_apply]

theorem forbiddenStepVec_eq_sum_inducedTransition {X U : Type*} (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype U_forb] (π : Policy X U) (i : H) :
    forbiddenStepVec P_c U_forb H π i = ∑ k : U_forb, (inducedTransition P_c π i.1 k.1).toReal := by
  rw [forbiddenStepVec_eq_tsum_inducedTransition, tsum_fintype]

theorem forbiddenStepVec_le_one {X U : Type*} (P_c : X → U → PMF X)
    (U_forb H : Set X) (π : Policy X U) (i : H) :
    forbiddenStepVec P_c U_forb H π i ≤ 1 := by
  have hle_u : ∀ u : U, (∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤ 1 := fun u ↦
    ((summable_controlTransition_row P_c i.1 u).comp_injective
      Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
      (summable_controlTransition_row P_c i.1 u) |>.trans_eq
      (sum_controlTransition_row_tsum P_c i.1 u)
  have hsum_u : Summable fun u : U ↦
      policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal :=
    (summable_policyMatrix_row π i.1).of_nonneg_of_le
      (fun u ↦ mul_nonneg (policyMatrix_nonneg _ _ _) (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
      fun u ↦ mul_le_of_le_one_right (policyMatrix_nonneg _ _ _) (hle_u u)
  rw [forbiddenStepVec_apply]
  exact (hsum_u.tsum_le_tsum (fun u ↦ mul_le_of_le_one_right (policyMatrix_nonneg _ _ _) (hle_u u))
    (summable_policyMatrix_row π i.1)).trans_eq (sum_policyMatrix_row_tsum π i.1)

theorem forbiddenStepVec_eq_submatrix_mulVec {X U : Type*} (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype U_forb] (π : Policy X U) :
    forbiddenStepVec P_c U_forb H π =
      (Matrix.of fun (i : H) (k : U_forb) ↦ mdpTransitionMatrix P_c π i.1 k.1) *ᵥ
        onesVec U_forb := by
  ext i; rw [forbiddenStepVec_eq_sum_inducedTransition]
  simp [Matrix.mulVec, dotProduct, onesVec_apply]

section SafetyDirichletAndMatrix

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

private theorem safetyFun_restrict_eq_greenOp_sum
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ] [Fintype U_forb]
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    (fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
      mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ
        fun i : ↥(U_forb ∪ E)ᶜ ↦ ∑ k : U_forb, (inducedTransition P_c π i.1 k.1).toReal := by
  cases nonempty_fintype X
  let P := inducedTransition P_c π
  let H := (U_forb ∪ E)ᶜ
  let τ := firstHitTime (U_forb ∪ E)
  ext i
  rw [safetyFun_eq_hittingVec_dotProduct P_c hUE π i.1, dotProduct]
  have hhit_sub : (∑ x : X, hittingVec (PMF.pure i.1) P τ x * U_forb.indicator 1 x) =
      ∑ k : U_forb, hittingVec (PMF.pure i.1) P τ k.1 := by
    rw [← sum_subtype_eq_sum_of_eq_zero U_forb
      (fun x ↦ hittingVec (PMF.pure i.1) P τ x * U_forb.indicator 1 x)
      (fun x hx ↦ by simp [Set.indicator_of_notMem hx])]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hhit_sub]
  have hev := evolution_equation_vec (PMF.pure i.1) P (isStoppingTime_firstHitTime (U_forb ∪ E))
    (summable_prob_lt_firstHitTime (PMF.pure i.1) hT)
  have hterm : ∀ k : U_forb, hittingVec (PMF.pure i.1) P τ k.1 =
      ∑ m : H, mdpGreenOp P_c H π i m * (P m.1 k.1).toReal := fun k ↦ by
    have hk := congrFun hev k.1
    have hne : i.1 ≠ k.1 := fun h ↦ i.2 (h ▸ Set.mem_union_left E k.2)
    have hp0 : ((PMF.pure i.1) k.1).toReal = 0 := by
      rw [PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hne h.symm))]; simp
    rw [hk, Pi.add_apply, hp0, zero_add, Matrix.vecMul, dotProduct]
    rw [← sum_subtype_eq_sum_of_eq_zero H
      (fun m ↦ occupationVec (PMF.pure i.1) P τ m * generatorMatrix P m k.1)
      (fun m hm ↦ by
        simp only [H, Set.mem_compl_iff, not_not] at hm
        rw [occupationVec_firstHitTime_eq_zero_of_mem (PMF.pure i.1) P hm, zero_mul])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_ne : m.1 ≠ k.1 := fun h ↦ m.2 (h ▸ Set.mem_union_left E k.2)
    have hocc : occupationVec (PMF.pure i.1) P τ m.1 = mdpGreenOp P_c H π i m := by
      rw [mdpGreenOp_def]; exact occupationVec_firstHitTime_eq_greenOp P (U_forb ∪ E) i m
    rw [hocc, generatorMatrix_apply, ite_eq_right (fun h ↦ False.elim (hm_ne h)), sub_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm, Matrix.mulVec]
  dsimp only [P, H]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Finset.mul_sum]

/-- **Lemma 3** (taboo-transient version, `\label{Lemma.MatrixSafety}`):
Green-operator formula, fixed-point equation, and linear iterative convergence for `safetyFun`. -/
theorem lemma_matrixSafety_of_isTabooTransientOn
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
        mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) ∧
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
        mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ
          (fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (fun S ↦ mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ S +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π)^[n] S₀) atTop
        (𝓝 fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1)) := by
  cases nonempty_fintype X
  let _ := Fintype.ofFinite U_forb
  have h1 : (fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
      mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π := by
    rw [safetyFun_restrict_eq_greenOp_sum P_c hUE π hT]
    congr 1; ext i; exact (forbiddenStepVec_eq_sum_inducedTransition P_c U_forb _ π i).symm
  refine ⟨h1, ?_, fun S₀ ↦ ?_⟩
  · rw [add_comm]; exact (eq_add_mdpTabooMatrix_mulVec_iff hT).2 h1
  · rw [h1]
    have hstep : ∀ n : ℕ,
        ((fun S ↦ mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ S +
          forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π)^[n + 1] S₀) =
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π +
          mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ
            ((fun S ↦ mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ S +
              forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π)^[n] S₀) := fun n ↦ by
      rw [Function.iterate_succ_apply', add_comm]
    exact tendsto_mdpGreenOp_mulVec_of_rec hT rfl hstep

/-- **Lemma 3** (`\label{Lemma.MatrixSafety}`, `\label{Eq.SafetyEquation}`,
`\label{Eq.FixedPointSafety}`, `\label{Eq.SafetyAsDynamicSystem}`). -/
theorem lemma_matrixSafety
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : IsTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
        mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) ∧
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) =
        mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ
          (fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (fun S ↦ mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ S +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π)^[n] S₀) atTop
        (𝓝 fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1)) :=
  lemma_matrixSafety_of_isTabooTransientOn P_c hUE π hT.isTabooTransientOn

end SafetyDirichletAndMatrix

/-- Countable-space affine safety operator `S ↦ K_π + ∑' j, Q(π)(·, j) S(j)`. -/
def safetyStepCountable {X U : Type*} (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U)
    (S : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i +
    ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j * S j

/-- Unfolding identity for `safetyStepCountable`. -/
theorem safetyStepCountable_def {X U : Type*} (P_c : X → U → PMF X) (U_forb E : Set X)
    (π : Policy X U) (S : ↥(U_forb ∪ E)ᶜ → ℝ) :
    safetyStepCountable P_c U_forb E π S = fun i ↦
      forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i +
        ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j * S j := by rfl

/-- Coordinate evaluation of `safetyStepCountable`. -/
@[simp, grind =] theorem safetyStepCountable_apply {X U : Type*} (P_c : X → U → PMF X)
    (U_forb E : Set X) (π : Policy X U) (S : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyStepCountable P_c U_forb E π S i =
      forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i +
        ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j * S j := by rfl

section CountableSafetyMatrixAndDirichlet

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Countable Green-kernel representation of `safetyFun` on `H = (U_forb ∪ E)ᶜ`
(`\label{Lemma.MatrixSafety}`, part 1). -/
theorem safetyFun_eq_tsum_mdpGreenKernel (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 =
      ∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m := by
  rw [safetyFun_eq_chainPointLaw_real,
    reachAvoid_eq_tsum_greenKernel (inducedTransition P_c π) hUE i]
  exact tsum_congr fun m ↦ by
    rw [mdpGreenKernel_def, forbiddenStepVec_eq_tsum_inducedTransition]

/-- Countable one-step Markov / Bellman recursion `S_π|_H = Q(π) S_π|_H + K_π`
(`\label{Lemma.MatrixSafety}`, part 2). -/
theorem safetyFun_restrict_eq_add_tsum_countable (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 =
      (∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j *
        safetyFun P_c U_forb E π j.1) +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i := by
  rw [safetyFun_eq_chainPointLaw_real,
    reachAvoid_eq_add_tsum_taboo (inducedTransition P_c π) hUE i]
  congr 1
  · exact tsum_congr fun j ↦ by rw [mdpTabooMatrix_apply, safetyFun_eq_chainPointLaw_real]
  · exact (forbiddenStepVec_eq_tsum_inducedTransition P_c U_forb (U_forb ∪ E)ᶜ π i).symm

private lemma ennreal_hasSum_toReal_ss {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private lemma summable_pmf_toReal_ss {α : Type*} (p : PMF α) :
    Summable fun x : α ↦ (p x).toReal :=
  (ennreal_hasSum_toReal_ss (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)).summable

private lemma summable_tsum_tabooKernelPow (P : X → PMF X) (H : Set X) (t : ℕ) (i : H) :
    Summable (fun j : H ↦ tabooKernelPow P H t i j) ∧
      ∑' j : H, tabooKernelPow P H t i j =
        (chainPointLaw P i.1).real {w | ∀ s ≤ t, w s ∈ H} := by
  classical
  let E : H → Set (ℕ → X) := fun j ↦ {w | (∀ s < t, w s ∈ H) ∧ w t = j.1}
  have hdisj : Pairwise (Disjoint on E) := fun _ _ hj ↦
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ hj (Subtype.ext (h₁.2.symm.trans h₂.2))
  have hmeas : ∀ j : H, MeasurableSet (E j) := fun j ↦ by
    have heq : E j = (⋂ s ∈ Finset.range t, (fun w : ℕ → X ↦ w s) ⁻¹' H) ∩
        (fun w ↦ w t) ⁻¹' {j.1} := by ext w; simp [E, Finset.mem_range]
    rw [heq]
    exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range t)) fun s _ ↦
      (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply s)).inter
      ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
  have hun : (⋃ j : H, E j) = {w : ℕ → X | ∀ s ≤ t, w s ∈ H} := by
    ext w; simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hlt, hjt⟩ s hs ↦ ?_, fun h ↦ ⟨⟨w t, h t le_rfl⟩, fun s hs ↦ h s hs.le, rfl⟩⟩
    exact hs.eq_or_lt.elim (fun | rfl => hjt.symm ▸ j.2) (hlt s)
  have hne : ∑' j : H, chainPointLaw P i.1 (E j) ≠ ⊤ := by
    rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
  have hhs := ennreal_hasSum_toReal_ss hne
  rw [← measure_iUnion hdisj hmeas, hun] at hhs
  have hconv : (fun j : H ↦ (chainPointLaw P i.1 (E j)).toReal) = tabooKernelPow P H t i := by
    ext j; rw [← measureReal_def, tabooKernelPow_def]
  rw [hconv] at hhs
  exact ⟨hhs.summable, hhs.tsum_eq.trans (measureReal_def _ _).symm⟩

private lemma tabooKernelPow_tsum_left_mul_bounded (P : X → PMF X) (H : Set X) (k : ℕ) (i : H)
    {f : H → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hf : ∀ j : H, |f j| ≤ B) :
    ∑' m : H, (P i.1 m.1).toReal * ∑' j : H, tabooKernelPow P H k m j * f j =
      ∑' j : H, tabooKernelPow P H (k + 1) i j * f j := by
  have hm_sum : Summable fun m : H ↦ (P i.1 m.1).toReal :=
    (summable_pmf_toReal_ss (P i.1)).comp_injective Subtype.coe_injective
  have hrow_B : ∀ m : H, Summable fun j : H ↦ (P i.1 m.1).toReal * (tabooKernelPow P H k m j * B) :=
    fun m ↦ ((summable_tsum_tabooKernelPow P H k m).1.mul_right B).mul_left _
  have hprod_B : Summable fun p : H × H ↦
      (P i.1 p.1.1).toReal * (tabooKernelPow P H k p.1 p.2 * B) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) hB0)).2
      ⟨hrow_B, (hm_sum.mul_right B).of_nonneg_of_le
        (fun m ↦ tsum_nonneg fun j ↦
          mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _) hB0))
        fun m ↦ by
          dsimp only
          rw [tsum_mul_left, tsum_mul_right, (summable_tsum_tabooKernelPow P H k m).2]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB0 measureReal_le_one)
            ENNReal.toReal_nonneg⟩
  have hprod : Summable fun p : H × H ↦
      (P i.1 p.1.1).toReal * (tabooKernelPow P H k p.1 p.2 * f p.2) :=
    Summable.of_norm_bounded hprod_B fun p ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hf p.2) (tabooKernelPow_nonneg _ _ _ _ _))
        ENNReal.toReal_nonneg
  have hrow_f : ∀ m : H, Summable fun j : H ↦ tabooKernelPow P H k m j * f j := fun m ↦
    Summable.of_norm_bounded ((summable_tsum_tabooKernelPow P H k m).1.mul_right B) fun j ↦ by
      rw [norm_mul, Real.norm_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf j) (tabooKernelPow_nonneg _ _ _ _ _)
  calc
    ∑' m : H, (P i.1 m.1).toReal * ∑' j : H, tabooKernelPow P H k m j * f j
        = ∑' m : H, ∑' j : H, (P i.1 m.1).toReal * (tabooKernelPow P H k m j * f j) :=
          tsum_congr fun m ↦ ((hrow_f m).tsum_mul_left (P i.1 m.1).toReal).symm
    _ = ∑' p : H × H, (P i.1 p.1.1).toReal * (tabooKernelPow P H k p.1 p.2 * f p.2) :=
          (hprod.tsum_prod' hprod.prod_factor).symm
    _ = ∑' q : H × H, (P i.1 q.2.1).toReal * (tabooKernelPow P H k q.2 q.1 * f q.1) :=
          (Equiv.prodComm H H).tsum_eq
            (fun q : H × H ↦ (P i.1 q.2.1).toReal * (tabooKernelPow P H k q.2 q.1 * f q.1))
    _ = ∑' j : H, ∑' m : H, (P i.1 m.1).toReal * (tabooKernelPow P H k m j * f j) :=
          hprod.prod_symm.tsum_prod' hprod.prod_symm.prod_factor
    _ = ∑' j : H, tabooKernelPow P H (k + 1) i j * f j := by
          refine tsum_congr fun j ↦ ?_
          simp_rw [← mul_assoc]
          rw [tsum_mul_right, tabooKernelPow_succ_left]

omit [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U] in
private lemma safetyStepCountable_iterate_eq (P_c : X → U → PMF X) (U_forb E : Set X)
    (π : Policy X U) {S₀ : ↥(U_forb ∪ E)ᶜ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j : ↥(U_forb ∪ E)ᶜ, |S₀ j| ≤ C) (n : ℕ) :
    (∀ j : ↥(U_forb ∪ E)ᶜ, |(safetyStepCountable P_c U_forb E π)^[n] S₀ j| ≤ n + C) ∧
      ∀ x : ↥(U_forb ∪ E)ᶜ, (safetyStepCountable P_c U_forb E π)^[n] S₀ x =
        (∑ k ∈ Finset.range n,
          ∑' j : ↥(U_forb ∪ E)ᶜ, tabooKernelPow (inducedTransition P_c π) (U_forb ∪ E)ᶜ k x j *
            forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j) +
        ∑' j : ↥(U_forb ∪ E)ᶜ,
          tabooKernelPow (inducedTransition P_c π) (U_forb ∪ E)ᶜ n x j * S₀ j := by
  classical
  let H := (U_forb ∪ E)ᶜ
  let P := inducedTransition P_c π
  let K := forbiddenStepVec P_c U_forb H π
  have hK_bd : ∀ j : H, |K j| ≤ 1 := fun j ↦
    abs_le.2 ⟨by linarith [forbiddenStepVec_nonneg P_c U_forb H π j],
      forbiddenStepVec_le_one P_c U_forb H π j⟩
  induction n with
  | zero =>
    refine ⟨fun j ↦ by simpa using hC j, fun x ↦ ?_⟩
    simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [tsum_eq_single x fun j hj ↦ by rw [tabooKernelPow_zero, ite_eq_right hj.symm, zero_mul],
      tabooKernelPow_zero, ite_eq_left rfl, one_mul]
  | succ n ih =>
    have hbd_n : ∀ j : H, |(safetyStepCountable P_c U_forb E π)^[n] S₀ j| ≤ n + C := ih.1
    have hB0 : (0 : ℝ) ≤ n + C := by positivity
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [Function.iterate_succ_apply', safetyStepCountable]
      have hsum_j : Summable fun j : H ↦ mdpTabooMatrix P_c H π x j *
          (safetyStepCountable P_c U_forb E π)^[n] S₀ j :=
        Summable.of_norm_bounded ((summable_mdpTabooMatrix_row P_c H π x).mul_right (n + C))
          fun j ↦ by
            rw [norm_mul, Real.norm_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hbd_n j) (mdpTabooMatrix_nonneg _ _ _ _ _)
      have hle_sum : |∑' j : H, mdpTabooMatrix P_c H π x j *
          (safetyStepCountable P_c U_forb E π)^[n] S₀ j| ≤ n + C := by
        refine (norm_tsum_le_tsum_norm hsum_j.norm).trans ?_
        have h1 := hsum_j.norm.tsum_le_tsum (fun j ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _)]
          exact mul_le_mul_of_nonneg_left (hbd_n j) (mdpTabooMatrix_nonneg _ _ _ _ _))
          ((summable_mdpTabooMatrix_row P_c H π x).mul_right (n + C))
        rw [tsum_mul_right] at h1
        exact h1.trans (mul_le_of_le_one_left hB0 (tsum_mdpTabooMatrix_row_le_one P_c H π x))
      have hK1 : |K x| ≤ 1 := hK_bd x
      push_cast
      exact (abs_add_le _ _).trans (by linarith [hK1, hle_sum])
    · rw [Function.iterate_succ_apply', safetyStepCountable]
      have hterm : ∀ m : H, mdpTabooMatrix P_c H π x m *
          ((safetyStepCountable P_c U_forb E π)^[n] S₀ m) =
          (∑ k ∈ Finset.range n, (P x.1 m.1).toReal *
            ∑' j : H, tabooKernelPow P H k m j * K j) +
          (P x.1 m.1).toReal * ∑' j : H, tabooKernelPow P H n m j * S₀ j := fun m ↦ by
        rw [ih.2 m, mdpTabooMatrix_apply, mul_add, Finset.mul_sum]
      have hm_sum : Summable fun m : H ↦ (P x.1 m.1).toReal :=
        (summable_pmf_toReal_ss (P x.1)).comp_injective Subtype.coe_injective
      have hs_k : ∀ k : ℕ, Summable fun m : H ↦
          (P x.1 m.1).toReal * ∑' j : H, tabooKernelPow P H k m j * K j := fun k ↦
        hm_sum.of_nonneg_of_le
          (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun j ↦
            mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
              (forbiddenStepVec_nonneg P_c U_forb H π j)))
          fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
            have hsj : Summable fun j : H ↦ tabooKernelPow P H k m j * K j :=
              (summable_tsum_tabooKernelPow P H k m).1.of_nonneg_of_le
                (fun j ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
                  (forbiddenStepVec_nonneg P_c U_forb H π j))
                (fun j ↦ mul_le_of_le_one_right (tabooKernelPow_nonneg _ _ _ _ _)
                  (forbiddenStepVec_le_one P_c U_forb H π j))
            have hle1 : ∑' j : H, tabooKernelPow P H k m j * K j ≤
                ∑' j : H, tabooKernelPow P H k m j :=
              hsj.tsum_le_tsum (fun j ↦ mul_le_of_le_one_right (tabooKernelPow_nonneg _ _ _ _ _)
                (forbiddenStepVec_le_one P_c U_forb H π j))
                (summable_tsum_tabooKernelPow P H k m).1
            exact hle1.trans (by
              rw [(summable_tsum_tabooKernelPow P H k m).2]; exact measureReal_le_one))
      have hs_fin : Summable fun m : H ↦
          ∑ k ∈ Finset.range n, (P x.1 m.1).toReal * ∑' j : H, tabooKernelPow P H k m j * K j :=
        summable_sum fun k _ ↦ hs_k k
      have hs_rem : Summable fun m : H ↦
          (P x.1 m.1).toReal * ∑' j : H, tabooKernelPow P H n m j * S₀ j :=
        Summable.of_norm_bounded (hm_sum.mul_right C) fun m ↦ by
          rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hrem_m : Summable fun j : H ↦ tabooKernelPow P H n m j * S₀ j :=
            Summable.of_norm_bounded ((summable_tsum_tabooKernelPow P H n m).1.mul_right C)
              fun j ↦ by
                rw [norm_mul, Real.norm_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _),
                  Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hC j) (tabooKernelPow_nonneg _ _ _ _ _)
          refine (norm_tsum_le_tsum_norm hrem_m.norm).trans ?_
          have hleC := hrem_m.norm.tsum_le_tsum (fun j ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _)]
            exact mul_le_mul_of_nonneg_left (hC j) (tabooKernelPow_nonneg _ _ _ _ _))
            ((summable_tsum_tabooKernelPow P H n m).1.mul_right C)
          rw [tsum_mul_right, (summable_tsum_tabooKernelPow P H n m).2] at hleC
          exact hleC.trans (mul_le_of_le_one_left hC0 measureReal_le_one)
      rw [tsum_congr hterm, hs_fin.tsum_add hs_rem, Summable.tsum_finsetSum fun k _ ↦ hs_k k]
      simp_rw [tabooKernelPow_tsum_left_mul_bounded P H _ x zero_le_one hK_bd,
        tabooKernelPow_tsum_left_mul_bounded P H n x hC0 hC]
      have hK_eq : forbiddenStepVec P_c U_forb H π x =
          ∑' j : H, tabooKernelPow P H 0 x j * K j := by
        symm
        rw [tsum_eq_single x fun j hj ↦ by
            rw [tabooKernelPow_zero, ite_eq_right hj.symm, zero_mul],
          tabooKernelPow_zero, ite_eq_left rfl, one_mul]
      rw [← add_assoc, hK_eq,
        Finset.sum_range_succ' (fun k ↦ ∑' j : H, tabooKernelPow P H k x j * K j),
        add_comm (∑' j : H, tabooKernelPow P H 0 x j * K j)]

/-- Coordinatewise convergence of safety iteration `safetyStepCountable^[n] S₀` for every
uniformly bounded initial function `S₀` on arbitrary countable `[Countable X] [Countable U]` under
taboo transience (`\label{Lemma.MatrixSafety}`, part 3 for bounded `S₀`). -/
theorem tendsto_safetyIter_countable_of_bounded (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    {S₀ : ↥(U_forb ∪ E)ᶜ → ℝ} (hbd : ∃ C : ℝ, ∀ j : ↥(U_forb ∪ E)ᶜ, |S₀ j| ≤ C)
    (i : ↥(U_forb ∪ E)ᶜ) :
    Tendsto (fun n ↦ (safetyStepCountable P_c U_forb E π)^[n] S₀ i) atTop
      (𝓝 (safetyFun P_c U_forb E π i.1)) := by
  classical
  let P := inducedTransition P_c π
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ j : ↥(U_forb ∪ E)ᶜ, |S₀ j| ≤ C := fun j ↦ (hC₀ j).trans (le_max_left C₀ 0)
  have hexp_i : ∀ n : ℕ, (safetyStepCountable P_c U_forb E π)^[n] S₀ i =
      (∑ k ∈ Finset.range n,
        ∑' j : ↥(U_forb ∪ E)ᶜ, tabooKernelPow P (U_forb ∪ E)ᶜ k i j *
          forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j) +
      ∑' j : ↥(U_forb ∪ E)ᶜ, tabooKernelPow P (U_forb ∪ E)ᶜ n i j * S₀ j := fun n ↦
    (safetyStepCountable_iterate_eq P_c U_forb E π hC0 hC n).2 i
  simp_rw [hexp_i]
  have hcol_K : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      ∑' t : ℕ, tabooKernelPow P (U_forb ∪ E)ᶜ t i j *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j := by
    refine (summable_greenKernel_mul_subtype P U_forb E i).congr fun j ↦ ?_
    rw [tsum_mul_right, ← greenKernel_def, forbiddenStepVec_eq_tsum_inducedTransition]
  have hrow_K : ∀ j : ↥(U_forb ∪ E)ᶜ, Summable fun t : ℕ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ t i j *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j := fun j ↦
    (hT.summable_tabooKernelPow i j).mul_right _
  have hprod_K : Summable fun p : ↥(U_forb ∪ E)ᶜ × ℕ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ p.2 i p.1 *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π p.1 :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
      (forbiddenStepVec_nonneg P_c U_forb (U_forb ∪ E)ᶜ π p.1)).2 ⟨hrow_K, hcol_K⟩
  have hprod_K_swap : Summable fun p : ℕ × ↥(U_forb ∪ E)ᶜ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ p.1 i p.2 *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π p.2 :=
    hprod_K.prod_symm
  have hrow_t : ∀ t : ℕ, Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      tabooKernelPow P (U_forb ∪ E)ᶜ t i j *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j :=
    fun t ↦ hprod_K_swap.prod_factor t
  have hsum_k : HasSum (fun k : ℕ ↦ ∑' j : ↥(U_forb ∪ E)ᶜ,
      tabooKernelPow P (U_forb ∪ E)ᶜ k i j * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j)
      (safetyFun P_c U_forb E π i.1) := by
    rw [safetyFun_eq_tsum_mdpGreenKernel P_c hUE π i]
    have hsum_val : (∑' k : ℕ, ∑' j : ↥(U_forb ∪ E)ᶜ,
          tabooKernelPow P (U_forb ∪ E)ᶜ k i j *
            forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j) =
        ∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
          forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j := by
      calc
        ∑' k : ℕ, ∑' j : ↥(U_forb ∪ E)ᶜ, tabooKernelPow P (U_forb ∪ E)ᶜ k i j *
            forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j
            = ∑' p : ℕ × ↥(U_forb ∪ E)ᶜ, tabooKernelPow P (U_forb ∪ E)ᶜ p.1 i p.2 *
                forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π p.2 :=
              (hprod_K_swap.tsum_prod' hrow_t).symm
        _ = ∑' q : ↥(U_forb ∪ E)ᶜ × ℕ, tabooKernelPow P (U_forb ∪ E)ᶜ q.2 i q.1 *
                forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π q.1 :=
              (Equiv.prodComm ℕ ↥(U_forb ∪ E)ᶜ).tsum_eq
                (fun q : ↥(U_forb ∪ E)ᶜ × ℕ ↦ tabooKernelPow P (U_forb ∪ E)ᶜ q.2 i q.1 *
                  forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π q.1)
        _ = ∑' j : ↥(U_forb ∪ E)ᶜ, ∑' t : ℕ, tabooKernelPow P (U_forb ∪ E)ᶜ t i j *
                forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j :=
              hprod_K.tsum_prod' hrow_K
        _ = ∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
                forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j :=
              tsum_congr fun j ↦ by
                rw [tsum_mul_right, mdpGreenKernel_def, greenKernel_def]
    rw [← hsum_val]
    exact ((summable_prod_of_nonneg fun p ↦ mul_nonneg (tabooKernelPow_nonneg _ _ _ _ _)
      (forbiddenStepVec_nonneg P_c U_forb (U_forb ∪ E)ᶜ π p.2)).1 hprod_K_swap).2.hasSum
  have h1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ∑' j : ↥(U_forb ∪ E)ᶜ,
      tabooKernelPow P (U_forb ∪ E)ᶜ k i j * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j)
      atTop (𝓝 (safetyFun P_c U_forb E π i.1)) := hsum_k.tendsto_sum_nat
  have h2 : Tendsto (fun n ↦ ∑' j : ↥(U_forb ∪ E)ᶜ,
      tabooKernelPow P (U_forb ∪ E)ᶜ n i j * S₀ j) atTop (𝓝 0) := by
    let A : ℕ → Set (ℕ → X) := fun t ↦ {w | ∀ s ≤ t, w s ∈ (U_forb ∪ E)ᶜ}
    have hmeas : ∀ t : ℕ, NullMeasurableSet (A t) (chainPointLaw P i.1) := fun t ↦ by
      have hm_eq : A t = ⋂ s ∈ Finset.Iic t, (fun w : ℕ → X ↦ w s) ⁻¹' (U_forb ∪ E)ᶜ := by
        ext w; simp [A, Finset.mem_Iic]
      rw [hm_eq]
      exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s _ ↦
        (DiscreteMeasurableSpace.forall_measurableSet (U_forb ∪ E)ᶜ).preimage
          (measurable_pi_apply s)).nullMeasurableSet
    have htend_meas := tendsto_measure_iInter_atTop hmeas
      (fun _ _ ht _ hw s hs ↦ hw s (hs.trans ht)) ⟨0, measure_ne_top _ _⟩
    rw [show (⋂ t : ℕ, A t) = {w : ℕ → X | ∀ t : ℕ, w t ∈ (U_forb ∪ E)ᶜ} by
      ext w; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h t ↦ h t t le_rfl, fun h _ s _ ↦ h s⟩, (isTabooTransientOn_iff _ _).1 hT i.1 i.2]
      at htend_meas
    have htend_prob : Tendsto (fun n ↦ ∑' j : ↥(U_forb ∪ E)ᶜ,
        tabooKernelPow P (U_forb ∪ E)ᶜ n i j) atTop (𝓝 0) := by
      have htend_prob' : Tendsto (fun n ↦ (chainPointLaw P i.1 (A n)).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
      exact htend_prob'.congr fun n ↦ by
        rw [(summable_tsum_tabooKernelPow P (U_forb ∪ E)ᶜ n i).2, measureReal_def]
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using htend_prob.mul_const C)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hrem_n : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
        tabooKernelPow P (U_forb ∪ E)ᶜ n i j * S₀ j :=
      Summable.of_norm_bounded ((summable_tsum_tabooKernelPow P (U_forb ∪ E)ᶜ n i).1.mul_right C)
        fun j ↦ by
          rw [norm_mul, Real.norm_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC j) (tabooKernelPow_nonneg _ _ _ _ _)
    refine (norm_tsum_le_tsum_norm hrem_n.norm).trans ?_
    have hleC := hrem_n.norm.tsum_le_tsum (fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tabooKernelPow_nonneg _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (hC j) (tabooKernelPow_nonneg _ _ _ _ _))
      ((summable_tsum_tabooKernelPow P (U_forb ∪ E)ᶜ n i).1.mul_right C)
    rwa [tsum_mul_right] at hleC
  simpa using h1.add h2

/-- **Lemma 3 on arbitrary countable state and action spaces** (`\label{Lemma.MatrixSafety}`):
under `IsTabooTransientOn`, `safetyFun` satisfies parts 1–2 (`S_π|_H = G(π) K_π` and
`S_π|_H = Q(π) S_π|_H + K_π`), and part 3 holds for every uniformly bounded initial vector `S₀`. -/
theorem lemma_matrixSafety_countable_of_isTabooTransientOn (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    (∀ i : ↥(U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i.1 =
      ∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) ∧
    (∀ i : ↥(U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i.1 =
      (∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j *
        safetyFun P_c U_forb E π j.1) +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ, (∃ C : ℝ, ∀ j, |S₀ j| ≤ C) →
      ∀ i : ↥(U_forb ∪ E)ᶜ, Tendsto (fun n ↦ (safetyStepCountable P_c U_forb E π)^[n] S₀ i)
        atTop (𝓝 (safetyFun P_c U_forb E π i.1))) :=
  ⟨fun i ↦ safetyFun_eq_tsum_mdpGreenKernel P_c hUE π i,
    fun i ↦ safetyFun_restrict_eq_add_tsum_countable P_c hUE π i,
    fun _ hbd i ↦ tendsto_safetyIter_countable_of_bounded P_c hUE π hT hbd i⟩

/-- **Lemma 3 on arbitrary countable state and action spaces** under `IsTransientOn`
(`\label{Lemma.MatrixSafety}`). -/
theorem lemma_matrixSafety_countable (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    (∀ i : ↥(U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i.1 =
      ∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) ∧
    (∀ i : ↥(U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i.1 =
      (∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j *
        safetyFun P_c U_forb E π j.1) +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ, (∃ C : ℝ, ∀ j, |S₀ j| ≤ C) →
      ∀ i : ↥(U_forb ∪ E)ᶜ, Tendsto (fun n ↦ (safetyStepCountable P_c U_forb E π)^[n] S₀ i)
        atTop (𝓝 (safetyFun P_c U_forb E π i.1))) :=
  lemma_matrixSafety_countable_of_isTabooTransientOn P_c hUE π hT.isTabooTransientOn

/-- Countable exterior Dirichlet equation (`\label{Dirichlet_pb}`):
`∑' m, L(π)(j, m) S_π(m) = 0` for every `j ∉ U_forb ∪ E`. -/
theorem safetyFun_dirichlet_generator_eq_zero_countable [DecidableEq X]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    {j : X} (hj : j ∉ U_forb ∪ E) :
    ∑' m : X, generatorMatrix (inducedTransition P_c π) j m *
      safetyFun P_c U_forb E π m = 0 := by
  let P := inducedTransition P_c π
  let H := (U_forb ∪ E)ᶜ
  let f : X → ℝ := fun m ↦ (P j m).toReal * safetyFun P_c U_forb E π m
  have hf_nn : ∀ m : X, 0 ≤ f m :=
    fun m ↦ mul_nonneg ENNReal.toReal_nonneg (safetyFun_nonneg P_c U_forb E π m)
  have hf_sum : Summable f :=
    ((summable_mdpTransitionMatrix_row P_c π j).of_nonneg_of_le hf_nn fun m ↦ by
      rw [mdpTransitionMatrix_apply_toReal]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (safetyFun_le_one P_c U_forb E π m))
  have hite_sum : Summable fun m : X ↦
      (if j = m then (1 : ℝ) else 0) * safetyFun P_c U_forb E π m :=
    summable_of_ne_finset_zero (s := {j}) fun m hm ↦ by
      rw [ite_eq_right (fun h ↦ Finset.mem_singleton.not.1 hm h.symm), zero_mul]
  have hj_single : (∑' m : X, (if j = m then (1 : ℝ) else 0) * safetyFun P_c U_forb E π m) =
      safetyFun P_c U_forb E π j := by
    rw [tsum_eq_single j fun m hm ↦ by rw [ite_eq_right (fun h ↦ hm h.symm), zero_mul],
      ite_eq_left rfl, one_mul]
  have hsub : (fun m : X ↦ generatorMatrix P j m * safetyFun P_c U_forb E π m) =
      fun m ↦ f m - (if j = m then (1 : ℝ) else 0) * safetyFun P_c U_forb E π m := by
    ext m; rw [generatorMatrix_apply, sub_mul]
  rw [tsum_congr fun m ↦ congrFun hsub m, hf_sum.tsum_sub hite_sum, hj_single]
  classical
  have hpart : f = fun m ↦ H.indicator f m + U_forb.indicator f m := by
    ext m; by_cases hmH : m ∈ H
    · have hmU : m ∉ U_forb := fun h ↦ hmH (Set.mem_union_left E h)
      rw [Set.indicator_of_mem hmH, Set.indicator_of_notMem hmU, add_zero]
    · simp only [H, Set.mem_compl_iff, not_not, Set.mem_union] at hmH
      rcases hmH with hmU | hmE
      · simp [H, hmU]
      · simp [H, hmE, hUE.notMem_of_mem_right hmE, f,
          safetyFun_eq_zero_of_mem_target P_c U_forb π hmE]
  have hsum_H : Summable (H.indicator f) :=
    hf_sum.of_nonneg_of_le (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) m) fun m ↦ by
      by_cases hm : m ∈ H <;> [rw [Set.indicator_of_mem hm];
        (rw [Set.indicator_of_notMem hm]; exact hf_nn m)]
  have hsum_U : Summable (U_forb.indicator f) :=
    hf_sum.of_nonneg_of_le (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) m) fun m ↦ by
      by_cases hm : m ∈ U_forb <;> [rw [Set.indicator_of_mem hm];
        (rw [Set.indicator_of_notMem hm]; exact hf_nn m)]
  have hpart_sum : ∑' m : X, f m = (∑' m : H, f m.1) + ∑' k : U_forb, f k.1 := by
    rw [tsum_congr fun m ↦ congrFun hpart m, hsum_H.tsum_add hsum_U,
      ← _root_.tsum_subtype H f, ← _root_.tsum_subtype U_forb f]
  have hU_eq : (∑' k : U_forb, f k.1) = forbiddenStepVec P_c U_forb H π ⟨j, hj⟩ := by
    rw [forbiddenStepVec_eq_tsum_inducedTransition]
    exact tsum_congr fun k ↦ by
      simp [f, P, safetyFun_eq_one_of_mem_forbidden P_c hUE π k.2]
  have hH_eq : (∑' m : H, f m.1) =
      ∑' m : H, mdpTabooMatrix P_c H π ⟨j, hj⟩ m * safetyFun P_c U_forb E π m.1 :=
    tsum_congr fun m ↦ by rw [mdpTabooMatrix_apply]
  rw [hpart_sum, hH_eq, hU_eq, ← safetyFun_restrict_eq_add_tsum_countable P_c hUE π ⟨j, hj⟩]
  exact sub_self _

/-- Countable exterior Dirichlet uniqueness (`\label{Dirichlet_pb}`) for bounded `s : X → ℝ` under
finite expected exit time `Summable (fun t ↦ ℙ^i[t < τ_{U_forb ∪ E}])`. -/
theorem safetyFun_eq_of_dirichlet_countable [DecidableEq X]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    (i : X)
    (hsum : Summable fun t : ℕ ↦
      (chainPointLaw (inducedTransition P_c π) i).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w})
    {s : X → ℝ} (hbd : ∃ C : ℝ, ∀ x : X, |s x| ≤ C)
    (hs_forb : ∀ k ∈ U_forb, s k = 1) (hs_targ : ∀ k ∈ E, s k = 0)
    (hs_harm : ∀ j ∉ U_forb ∪ E,
      ∑' m : X, generatorMatrix (inducedTransition P_c π) j m * s m = 0) :
    s i = safetyFun P_c U_forb E π i := by
  let P := inducedTransition P_c π
  let τ := firstHitTime (U_forb ∪ E)
  have hsum' : Summable fun t : ℕ ↦
      (chainLaw (PMF.pure i).toMeasure P).real {w | (t : WithTop ℕ) < τ w} := by
    simpa only [PMF.toMeasure_pure, chainLaw_dirac, ← chainPointLaw_def] using hsum
  have hev := evolution_equation_tsum_pairing (PMF.pure i) P
    (isStoppingTime_firstHitTime (U_forb ∪ E)) hsum' hbd
  have hL : (∑' j : X, hittingVec (PMF.pure i) P τ j * s j) = safetyFun P_c U_forb E π i := by
    rw [safetyFun_eq_hittingVec_tsum_indicator P_c hUE π i]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j ∈ U_forb ∪ E
    · rcases hj with hjU | hjE
      · simp only [hs_forb j hjU, Set.indicator_of_mem hjU, Pi.one_apply, mul_one]; rfl
      · simp only [hs_targ j hjE, Set.indicator_of_notMem (hUE.notMem_of_mem_right hjE), mul_zero]
    · rw [hittingVec_firstHitTime_eq_zero_of_notMem (PMF.pure i) P hj, zero_mul, zero_mul]
  have hR1 : (∑' j : X, ((PMF.pure i) j).toReal * s j) = s i := by
    rw [tsum_eq_single i fun j hj ↦ by simp [PMF.pure_apply, hj]]
    simp [PMF.pure_apply]
  have hR2 : (∑' m : X, occupationVec (PMF.pure i) P τ m * ∑' j : X, generatorMatrix P m j * s j) =
      0 := by
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    by_cases hm : m ∈ U_forb ∪ E
    · rw [occupationVec_firstHitTime_eq_zero_of_mem (PMF.pure i) P hm, zero_mul]
    · rw [hs_harm m hm, mul_zero]
  rw [hL, hR1, hR2, add_zero] at hev
  exact hev.symm

end CountableSafetyMatrixAndDirichlet

section SafetyDirichletGenerator

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X] [DecidableEq X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Exterior Dirichlet equation (`\label{Dirichlet_pb}`):
`(L(π) S_π)(j) = 0` for every `j ∉ U_forb ∪ E`. -/
theorem safetyFun_dirichlet_generator_eq_zero
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    {j : X} (hj : j ∉ U_forb ∪ E) :
    (generatorMatrix (inducedTransition P_c π) *ᵥ safetyFun P_c U_forb E π) j = 0 := by
  classical
  let P := inducedTransition P_c π
  let H := (U_forb ∪ E)ᶜ
  have hS := safetyFun_restrict_eq_greenOp_sum P_c hUE π hT
  have hlap := (mdpLaplacian_mulVec_eq_iff hT).2 hS
  have hj_eq := congrFun hlap ⟨j, hj⟩
  rw [mdpLaplacian_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct] at hj_eq
  have hsplit : ∑ m : X, (P j m).toReal * safetyFun P_c U_forb E π m =
      (∑ m : H, (P j m.1).toReal * safetyFun P_c U_forb E π m.1) +
        ∑ k : U_forb, (P j k.1).toReal := by
    have hsum_if : ∑ m : X, (P j m).toReal * safetyFun P_c U_forb E π m =
        (∑ m : X, if m ∈ H then (P j m).toReal * safetyFun P_c U_forb E π m else 0) +
          ∑ m : X, if m ∈ U_forb then (P j m).toReal else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmH : m ∈ H
      · have hmU : m ∉ U_forb := fun h ↦ hmH (Set.mem_union_left E h)
        simp [hmH, hmU]
      · simp only [H, Set.mem_compl_iff, not_not, Set.mem_union] at hmH
        rcases hmH with hmU | hmE
        · simp [H, hmU, safetyFun_eq_one_of_mem_forbidden P_c hUE π hmU]
        · have hmU : m ∉ U_forb := hUE.notMem_of_mem_right hmE
          simp [H, hmU, hmE, safetyFun_eq_zero_of_mem_target P_c U_forb π hmE]
    rw [hsum_if]
    congr 1
    · rw [← sum_subtype_eq_sum_of_eq_zero H
        (fun m ↦ if m ∈ H then (P j m).toReal * safetyFun P_c U_forb E π m else 0)
        (fun _ hm ↦ by simp only [hm, ↓reduceIte])]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [m.2, ↓reduceIte]
    · rw [← sum_subtype_eq_sum_of_eq_zero U_forb
        (fun m ↦ if m ∈ U_forb then (P j m).toReal else 0)
        (fun _ hm ↦ by simp only [hm, ↓reduceIte])]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [k.2, ↓reduceIte]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [generatorMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit]
  have hQ : ∑ m : H, mdpTabooMatrix P_c H π ⟨j, hj⟩ m * safetyFun P_c U_forb E π m.1 =
      ∑ m : H, (P j m.1).toReal * safetyFun P_c U_forb E π m.1 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mdpTabooMatrix_apply]
  linarith [hQ ▸ hj_eq]

/-- Exterior Dirichlet uniqueness (`\label{Dirichlet_pb}`): any `s : X → ℝ` with `s = 1` on
`U_forb`, `s = 0` on `E`, and `(L(π) *ᵥ s) j = 0` on `(U_forb ∪ E)ᶜ` equals `safetyFun`. -/
theorem safetyFun_eq_of_dirichlet
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    {s : X → ℝ} (hs_forb : ∀ k ∈ U_forb, s k = 1) (hs_targ : ∀ k ∈ E, s k = 0)
    (hs_harm : ∀ j ∉ U_forb ∪ E, (generatorMatrix (inducedTransition P_c π) *ᵥ s) j = 0) :
    s = safetyFun P_c U_forb E π := by
  let P := inducedTransition P_c π
  let τ := firstHitTime (U_forb ∪ E)
  ext i
  have hev := evolution_equation_dotProduct (PMF.pure i) P
    (isStoppingTime_firstHitTime (U_forb ∪ E))
    (summable_prob_lt_firstHitTime (PMF.pure i) hT) s
  have hL : hittingVec (PMF.pure i) P τ ⬝ᵥ s = safetyFun P_c U_forb E π i := by
    rw [safetyFun_eq_hittingVec_dotProduct P_c hUE π i]
    dsimp only [P, τ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ U_forb ∪ E
    · rcases hk with hkU | hkE
      · simp [hs_forb k hkU, Set.indicator_of_mem hkU]
      · simp [hs_targ k hkE, Set.indicator_of_notMem (hUE.notMem_of_mem_right hkE)]
    · rw [hittingVec_firstHitTime_eq_zero_of_notMem (PMF.pure i) P hk, zero_mul, zero_mul]
  have hR1 : (fun k ↦ ((PMF.pure i) k).toReal) ⬝ᵥ s = s i := by
    rw [dotProduct]
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)).trans ?_
    · simp [PMF.pure_apply, hk]
    · simp [PMF.pure_apply]
  have hR2 : occupationVec (PMF.pure i) P τ ⬝ᵥ (generatorMatrix P *ᵥ s) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ U_forb ∪ E
    · rw [occupationVec_firstHitTime_eq_zero_of_mem (PMF.pure i) P hk, zero_mul]
    · rw [hs_harm k hk, mul_zero]
  linarith

end SafetyDirichletGenerator

/-- Subset safety `\sup_{j ∈ A} S_π(j)` on a nonempty finite subset `A ⊆ (U_forb ∪ E)ᶜ`. -/
def subsetSafety {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) : ℝ :=
  A.sup' hA fun j ↦ safetyFun P_c U_forb E π j.1
theorem subsetSafety_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) :
    subsetSafety P_c U_forb E π A hA = A.sup' hA fun j ↦ safetyFun P_c U_forb E π j.1 := by rfl

theorem subsetSafety_nonneg {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) : 0 ≤ subsetSafety P_c U_forb E π A hA := by
  obtain ⟨j, hj⟩ := hA
  exact (safetyFun_nonneg P_c U_forb E π j.1).trans
    (Finset.le_sup' (fun k : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π k.1) hj)

theorem subsetSafety_le_one {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) : subsetSafety P_c U_forb E π A hA ≤ 1 :=
  Finset.sup'_le hA _ fun j _ ↦ safetyFun_le_one P_c U_forb E π j.1

theorem subsetSafety_le_iff {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] [DecidableEq X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) (p : ℝ) :
    subsetSafety P_c U_forb E π A hA ≤ p ↔
      ∀ j ∈ A, (mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) j ≤ p := by
  have hS := (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π hT).1
  rw [subsetSafety_def, Finset.sup'_le_iff]
  exact forall₂_congr fun j _ ↦ by rw [congrFun hS j]

/-- Countable-space Green-kernel characterization of `subsetSafety ≤ p`. -/
theorem subsetSafety_le_iff_countable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    (A : Finset ↥(U_forb ∪ E)ᶜ) (hA : A.Nonempty) (p : ℝ) :
    subsetSafety P_c U_forb E π A hA ≤ p ↔
      ∀ j ∈ A, (∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π j m *
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) ≤ p := by
  rw [subsetSafety_def, Finset.sup'_le_iff]
  exact forall₂_congr fun j _ ↦ by rw [safetyFun_eq_tsum_mdpGreenKernel P_c hUE π j]

/-- Minimal safety function `S^*(i) = \inf_π S_π(i)` (`\label{Section.Safety}`). -/
def minSafetyFun {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (i : X) : ℝ :=
  ⨅ π : Policy X U, safetyFun P_c U_forb E π i
theorem minSafetyFun_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (U_forb E : Set X) (i : X) :
    minSafetyFun P_c U_forb E i = ⨅ π : Policy X U, safetyFun P_c U_forb E π i := by rfl

/-- Safety Bellman operator `T_safe(S)(i) = \inf_π (K_π(i) + (Q(π) *ᵥ S)(i))`
(`\label{Eq.IterativeBellaman0}`). -/
def safetyBellmanOp {X U : Type*} (P_c : X → U → PMF X) (U_forb H : Set X)
    [Fintype H] (S : H → ℝ) (i : H) : ℝ :=
  ⨅ π : Policy X U, (forbiddenStepVec P_c U_forb H π + mdpTabooMatrix P_c H π *ᵥ S) i
theorem safetyBellmanOp_def {X U : Type*} (P_c : X → U → PMF X) (U_forb H : Set X)
    [Fintype H] (S : H → ℝ) (i : H) :
    safetyBellmanOp P_c U_forb H S i =
      ⨅ π : Policy X U, (forbiddenStepVec P_c U_forb H π + mdpTabooMatrix P_c H π *ᵥ S) i := by rfl

theorem minSafetyFun_eq_one_of_mem_forbidden {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Countable U] [Nonempty U] (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    {i : X} (hi : i ∈ U_forb) : minSafetyFun P_c U_forb E i = 1 := by
  rw [minSafetyFun_def]
  simp_rw [safetyFun_eq_one_of_mem_forbidden P_c hUE _ hi]
  exact ciInf_const

theorem minSafetyFun_eq_zero_of_mem_target {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Countable U] [Nonempty U] (P_c : X → U → PMF X) (U_forb : Set X) {E : Set X}
    {i : X} (hi : i ∈ E) : minSafetyFun P_c U_forb E i = 0 := by
  rw [minSafetyFun_def]
  simp_rw [safetyFun_eq_zero_of_mem_target P_c U_forb _ hi]
  exact ciInf_const

private theorem rectBellmanOp_univ_eq_safetyBellmanOp {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (U_forb H : Set X) [Fintype U_forb] [Fintype H] (S : H → ℝ) :
    rectBellmanOp P_c (fun u j ↦ ∑ k : U_forb, (P_c j.1 u k.1).toReal)
      (fun _ : H ↦ Set.univ) S = safetyBellmanOp P_c U_forb H S := by
  ext i; rw [rectBellmanOp_def, safetyBellmanOp_def]
  let e : ↥(rectPolicySet (X := X) (U := U) (H := H) (fun _ ↦ Set.univ)) ≃ Policy X U :=
    ⟨Subtype.val, fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact e.iInf_congr fun π ↦ by dsimp [e]; simp [policyMatrix_apply]

/-- Minimal safety Bellman optimality, pure attainment, value-iteration convergence
(`\label{Eq.IterativeBellaman0}`), and LP greatest-subsolution theorem. -/
theorem minSafetyFun_bellman_of_isTabooTransientOn {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Finite U] [Nonempty U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) =
        safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ
          (fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) ∧
      ∀ S : ↥(U_forb ∪ E)ᶜ → ℝ, S = safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ S →
        S = fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) ∧
    (∃ d : X → U, ∀ i : X, safetyFun P_c U_forb E (purePolicy d) i = minSafetyFun P_c U_forb E i) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ)^[n] S₀) atTop
        (𝓝 fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1)) ∧
    IsGreatest {S : ↥(U_forb ∪ E)ᶜ → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ S ≤ forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π}
      (fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) := by
  cases nonempty_fintype X
  cases nonempty_fintype U
  cases nonempty_fintype U_forb
  let H := (U_forb ∪ E)ᶜ
  let r : U → H → ℝ := fun u j ↦ ∑ k : U_forb, (P_c j.1 u k.1).toReal
  have hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H :=
    fun d ↦ hT (purePolicy d)
  have hSne : ∀ _ : H, (Set.univ : Set (PMF U)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hScl : ∀ _ : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' Set.univ) :=
    fun _ ↦ isClosed_image_pmf_univ U
  have hspec := rectBellmanOp_spec P_c r hSne hScl hd
  let e : ↥(rectPolicySet (X := X) (U := U) (H := H) (fun _ ↦ Set.univ)) ≃ Policy X U :=
    ⟨Subtype.val, fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmin_eq : (fun i : H ↦ minSafetyFun P_c U_forb E i.1) =
      fun i : H ↦ ⨅ π : ↥(rectPolicySet (H := H) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i := by
    ext i; rw [minSafetyFun_def]
    refine (e.iInf_congr fun π ↦ ?_).symm
    dsimp [e]
    have hπ := (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π.1 (hT π.1)).1
    simpa [forbiddenStepVec_def_sum, policyMatrix_apply, r] using congrFun hπ i
  have hbell_eq : rectBellmanOp P_c r (fun _ ↦ Set.univ) = safetyBellmanOp P_c U_forb H :=
    funext fun S ↦ rectBellmanOp_univ_eq_safetyBellmanOp P_c U_forb H S
  have hset_eq : {S : H → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c H π *ᵥ S ≤ forbiddenStepVec P_c U_forb H π} =
      {S : H → ℝ | ∀ π ∈ rectPolicySet (H := H) (fun _ ↦ Set.univ),
        mdpLaplacian P_c H π *ᵥ S ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j} := by
    ext S; simp only [Set.mem_ofPred_eq, mem_rectPolicySet_iff, Set.mem_univ, implies_true,
      forall_const]
    exact forall_congr' fun π ↦ by simp [forbiddenStepVec_def_sum, policyMatrix_apply, r]
  refine ⟨⟨?_, fun S hS ↦ ?_⟩, ?_, fun S₀ ↦ ?_, ?_⟩
  · rw [hmin_eq, ← hbell_eq]; exact hspec.1.1
  · rw [hmin_eq]; exact hspec.1.2 S (by rwa [hbell_eq])
  · obtain ⟨d, hd_att⟩ := exists_pure_policy_attain_rectBellmanOp_univ P_c r hd
    refine ⟨d, fun i ↦ ?_⟩
    by_cases hi : i ∈ U_forb ∪ E
    · rcases hi with hiU | hiE
      · rw [safetyFun_eq_one_of_mem_forbidden P_c hUE _ hiU,
          minSafetyFun_eq_one_of_mem_forbidden P_c hUE hiU]
      · rw [safetyFun_eq_zero_of_mem_target P_c U_forb _ hiE,
          minSafetyFun_eq_zero_of_mem_target P_c U_forb hiE]
    · have h1 := congrFun (lemma_matrixSafety_of_isTabooTransientOn P_c hUE (purePolicy d)
        (hT (purePolicy d))).1 ⟨i, hi⟩
      have h2 := congrFun (hmin_eq.trans hd_att) ⟨i, hi⟩
      exact h1.trans (by simpa [forbiddenStepVec_def_sum, r] using h2.symm)
  · rw [hmin_eq, ← hbell_eq]; exact hspec.2.2.1 S₀
  · rw [hmin_eq, hset_eq]; exact hspec.2.2.2

theorem minSafetyFun_bellman {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Finite U] [Nonempty U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : ∀ π : Policy X U, IsTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) =
        safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ
          (fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) ∧
      ∀ S : ↥(U_forb ∪ E)ᶜ → ℝ, S = safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ S →
        S = fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) ∧
    (∃ d : X → U, ∀ i : X, safetyFun P_c U_forb E (purePolicy d) i = minSafetyFun P_c U_forb E i) ∧
    (∀ S₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (safetyBellmanOp P_c U_forb (U_forb ∪ E)ᶜ)^[n] S₀) atTop
        (𝓝 fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1)) ∧
    IsGreatest {S : ↥(U_forb ∪ E)ᶜ → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ S ≤ forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π}
      (fun i : ↥(U_forb ∪ E)ᶜ ↦ minSafetyFun P_c U_forb E i.1) :=
  minSafetyFun_bellman_of_isTabooTransientOn P_c hUE (fun π ↦ (hT π).isTabooTransientOn)

end Papers.arxiv_2109_03307
