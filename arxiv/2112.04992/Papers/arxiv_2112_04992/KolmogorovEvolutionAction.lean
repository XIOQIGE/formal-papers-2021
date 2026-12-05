module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.KolmogorovEvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Action of the Kolmogorov Operator on Evolved Observables and Proposition 3.1

Formalization of the action of $L$, uniform estimate `\label{JJ13}`, pointwise backward Kolmogorov
ODE `\label{Di9}`, and Proposition 3.1 in Jasińska–Kozitsky
(`arXiv:2112.04992v1`, Section 3.1–3.2, lines 1057–1200):

- **Action of `L`, uniform bound, and pointwise ODE**:
  `kolmogorovOp_evolvedObs`, `abs_kolmogorovOp_evolvedObs_le`, `kolmogorovOpEvolvedObsBorel`,
  `kolmogorovOpShiftedEvolvedObsBorel`, `hasDerivWithinAt_evolvedObs_eval`,
  `hasDerivWithinAt_shiftedEvolvedObs_eval`.
- **Proposition 3.1**:
  `abs_evolvedObs_sub_le`, `norm_evolvedObs_sub_le`, `norm_shiftedEvolvedObs_sub_le`,
  `continuous_evolvedObs_norm`, `continuous_shiftedEvolvedObs_norm`,
  `tendsto_shiftedEvolvedObs_nhds`, `continuous_evolvedPotentialObs_norm`.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

section PrivateHelpers

private lemma one_sub_exp_neg_le_self {b : ℝ} : 1 - Real.exp (-b) ≤ b := by
  linarith [Real.add_one_le_exp (-b)]

private lemma real_mul_exp_neg_le_inv_exp_one (u : ℝ) : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le).trans_eq (by
    rw [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg, one_div])

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (real_mul_exp_neg_le_inv_exp_one u).trans
    (div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (Real.exp_pos _).le)

private lemma markedSum_const_mul {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} (γ : MarkedConfig V σ) (c : ℝ) (h : X → ℝ≥0 → ℝ) :
    markedSum γ (fun x α ↦ c * h x α) = c * markedSum γ h := by
  rw [markedSum_def, markedSum_def, ← tsum_mul_left]; congr 1; ext x
  exact Multiset.sum_map_mul_left

private lemma markedSum_le_of_support_subset_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ) {h₁ h₂ : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs₁ : ∀ x ∉ K, ∀ α, h₁ x α = 0)
    (hs₂ : ∀ x ∉ K, ∀ α, h₂ x α = 0) (hle : ∀ x α, h₁ x α ≤ h₂ x α) :
    markedSum γ h₁ ≤ markedSum γ h₂ := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hs₁,
    markedSum_eq_sum_of_support_subset_compact γ hK hs₂]
  exact Finset.sum_le_sum fun x _ ↦ Multiset.sum_map_le_sum_map _ _ fun α _ ↦ hle x α

private lemma abs_markedSum_le_of_support_subset_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ) {h : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs : ∀ x ∉ K, ∀ α, h x α = 0) :
    |markedSum γ h| ≤ markedSum γ (fun x α ↦ |h x α|) := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hs,
    markedSum_eq_sum_of_support_subset_compact γ hK fun x hx α ↦ by rw [hs x hx α, abs_zero]]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
    Multiset.abs_sum_le_sum_abs.trans_eq (by rw [Multiset.map_map]; rfl))

private lemma markedSum_sub_of_support_subset_compact {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ) {h₁ h₂ : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs₁ : ∀ x ∉ K, ∀ α, h₁ x α = 0)
    (hs₂ : ∀ x ∉ K, ∀ α, h₂ x α = 0) :
    markedSum γ h₁ - markedSum γ h₂ = markedSum γ (fun x α ↦ h₁ x α - h₂ x α) := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hs₁,
    markedSum_eq_sum_of_support_subset_compact γ hK hs₂,
    markedSum_eq_sum_of_support_subset_compact γ hK (fun x hx α ↦ by
      rw [hs₁ x hx α, hs₂ x hx α, sub_zero]), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Multiset.sum_map_sub]

private lemma ageDeriv_evolvedPotential_eq_zero_of_not_mem {X : Type*} [TopologicalSpace X]
    {v : SpatialTestSeq X} {σ : AgeExponentSeq} {m : X → ℝ≥0 → ℝ} {θ : TestPotentialIdx}
    {t : ℝ≥0} {K : Set X} (hsupp : ∀ x ∉ K, ∀ α, evolvedPotential v σ m θ t x α = 0)
    {x : X} (hx : x ∉ K) (α : ℝ≥0) : ageDeriv (evolvedPotential v σ m θ t x) α = 0 := by
  rw [ageDeriv_def, show (fun u : ℝ ↦ evolvedPotential v σ m θ t x (Real.toNNReal u)) = fun _ ↦ 0
    from funext fun u ↦ hsupp x hx (Real.toNNReal u)]; simp

private lemma departure_mul_exp_evolvedPotential_le {X : Type*} [TopologicalSpace X]
    {v : SpatialTestSeq X} {σ : AgeExponentSeq} {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    {θ : TestPotentialIdx} (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    m x α * (Real.exp (evolvedPotential v σ m θ t x α) - 1) ≤
      (departureUpperBound hm * Real.exp (potentialTermCount θ)) *
        evolvedPotential v σ m θ t x α := by
  have hg_nn := evolvedPotential_nonneg v σ hm θ t x α
  have hexp : Real.exp (evolvedPotential v σ m θ t x α) - 1 ≤
      Real.exp (potentialTermCount θ) * evolvedPotential v σ m θ t x α := by
    rw [show Real.exp (evolvedPotential v σ m θ t x α) - 1 = Real.exp (evolvedPotential v σ m θ t x
        α) * (1 - Real.exp (-evolvedPotential v σ m θ t x α)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    exact mul_le_mul (Real.exp_le_exp.mpr (evolvedPotential_le_potentialTermCount v σ hm θ t x α))
      one_sub_exp_neg_le_self (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg_nn)))
      (Real.exp_pos _).le
  exact (mul_le_mul (le_departureUpperBound hm x α) hexp
    (sub_nonneg.mpr (Real.one_le_exp hg_nn)) (departureUpperBound_pos hm).le).trans_eq (by ring)

end PrivateHelpers

/-! ### Action of `L`, uniform estimate, and pointwise ODE -/

section KolmogorovActionHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma continuous_ageDeriv_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) :
    Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦ ageDeriv (evolvedPotential v σ m θ q.1 q.2.1) q.2.2 := by
  rw [show (fun q : ℝ≥0 × X × ℝ≥0 ↦ ageDeriv (evolvedPotential v σ m θ q.1 q.2.1) q.2.2) =
      fun q ↦ -(ageDeriv (testPotentialTheta v σ θ q.2.1) (q.2.2 + q.1) *
          survivalFactor m q.1 q.2.1 q.2.2 +
          (m q.2.1 q.2.2 - m q.2.1 (q.2.2 + q.1)) * evolvedTheta v σ m θ q.1 q.2.1 q.2.2) /
        (1 + evolvedTheta v σ m θ q.1 q.2.1 q.2.2) by
    ext q; rw [ageDeriv_evolvedPotential v σ hm θ, ageDeriv_evolvedTheta v σ hm θ]]
  let q1 : ℝ≥0 × X × ℝ≥0 → X × ℝ≥0 := fun q ↦ (q.2.1, q.2.2)
  let q2 : ℝ≥0 × X × ℝ≥0 → X × ℝ≥0 := fun q ↦ (q.2.1, q.2.2 + q.1)
  have hq1 : Continuous q1 := (continuous_fst.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_snd)
  have hq2 : Continuous q2 := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).add continuous_fst)
  have hp1 : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦ (q.2.1, CompactAge.ofNNReal (q.2.2 + q.1)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_ofNNReal_compactAge.comp ((continuous_snd.comp continuous_snd).add
        continuous_fst))
  have h_th' : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦
      ageDeriv (testPotentialTheta v σ θ q.2.1) (q.2.2 + q.1) := by
    simp_rw [ageDeriv_testPotentialTheta]
    exact ((continuous_ageDeriv_testPotentialG_compactAge v σ θ).comp hp1).neg.mul
      (Real.continuous_exp.comp ((continuous_testPotentialG_compactAge v σ θ).comp hp1).neg)
  have h_q : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦ survivalFactor m q.1 q.2.1 q.2.2 := by
    simp_rw [survivalFactor_def]
    exact Real.continuous_exp.comp (((continuous_cumHazard hm).comp hq1).sub
      ((continuous_cumHazard hm).comp hq2))
  exact (((h_th'.mul h_q).add (((hm.continuous.comp hq1).sub
    (hm.continuous.comp hq2)).mul (continuous_evolvedTheta v σ hm θ))).neg).div
    (continuous_const.add (continuous_evolvedTheta v σ hm θ))
    fun q ↦ (one_add_evolvedTheta_pos v σ hm θ q.1 q.2.1 q.2.2).ne'

private lemma hasDerivWithinAt_evolvedPotential_time (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedPotential v σ m θ (Real.toNNReal u) x α)
      (ageDeriv (evolvedPotential v σ m θ t x) α -
        m x α * (Real.exp (evolvedPotential v σ m θ t x α) - 1))
      (Set.Ici 0) (t : ℝ) := by
  have h1 := (hasDerivWithinAt_evolvedTheta_time v σ hm θ t x α).const_add 1
  have hne : 1 + evolvedTheta v σ m θ (Real.toNNReal (t : ℝ)) x α ≠ 0 := by
    simpa [Real.toNNReal_coe] using (one_add_evolvedTheta_pos v σ hm θ t x α).ne'
  convert (h1.log hne).neg using 1
  · ext u; simp [evolvedPotential_def]
  · simp only [Real.toNNReal_coe]
    have hid1 := (exp_neg_evolvedPotential v σ hm θ t x α).symm
    have hid2 : Real.exp (evolvedPotential v σ m θ t x α) *
        Real.exp (-evolvedPotential v σ m θ t x α) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [ageDeriv_evolvedPotential v σ hm θ t x α, hid1,
      show evolvedTheta v σ m θ t x α = Real.exp (-evolvedPotential v σ m θ t x α) - 1 by
        linarith [hid1]]
    field_simp [(Real.exp_pos _).ne']; linear_combination -m x α * hid2

private lemma hasDerivWithinAt_multiset_sum {α : Type*} (c : Multiset α) (f : α → ℝ → ℝ)
    (f' : α → ℝ) {s : Set ℝ} {t₀ : ℝ} (hf : ∀ a, HasDerivWithinAt (f a) (f' a) s t₀) :
    HasDerivWithinAt (fun u : ℝ ↦ (c.map fun a ↦ f a u).sum) ((c.map f').sum) s t₀ := by
  induction c using Multiset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t₀ s (0 : ℝ)
  | cons a c ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hf a).add ih

private lemma hasDerivWithinAt_markedSum_evolvedPotential {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx)
    (t : ℝ≥0) (γ : MarkedConfig V σ) :
    HasDerivWithinAt (fun u : ℝ ↦
        markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal u)))
      ((markedSum γ fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α) -
        markedSum γ fun x α ↦
          m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1))
      (Set.Ici 0) (t : ℝ) := by
  obtain ⟨K, hK, hsuppG⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hsupp_g : ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α,
      evolvedPotential V.toSpatialTestSeq σ m θ r x α = 0 := fun r x hx α ↦
    le_antisymm ((evolvedPotential_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ r x α).trans
      (le_of_eq (hsuppG x hx 0))) (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ r x α)
  have hsupp_g' : ∀ x ∉ K, ∀ α, ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α = 0 :=
    fun x hx α ↦ ageDeriv_evolvedPotential_eq_zero_of_not_mem (hsupp_g t) hx α
  have hsupp_m : ∀ x ∉ K, ∀ α,
      m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1) = 0 :=
    fun x hx α ↦ by rw [hsupp_g t x hx α, Real.exp_zero, sub_self, mul_zero]
  have hfun : (fun u : ℝ ↦
        markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal u))) =
      fun u ↦ ∑ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map
        (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal u) x)).sum :=
    funext fun u ↦ markedSum_eq_sum_of_support_subset_compact γ hK (hsupp_g (Real.toNNReal u))
  have hsum := HasDerivWithinAt.fun_sum (u := (γ.locallyFinite hK).toFinset) fun x _ ↦
    hasDerivWithinAt_multiset_sum (γ.marks x).ages
      (fun α u ↦ evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal u) x α)
      (fun α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α -
        m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1))
      fun α ↦ hasDerivWithinAt_evolvedPotential_time V.toSpatialTestSeq σ hm θ t x α
  rw [← hfun] at hsum; convert hsum using 1
  rw [markedSum_sub_of_support_subset_compact γ hK hsupp_g' hsupp_m,
    markedSum_eq_sum_of_support_subset_compact γ hK fun x hx α ↦ by
      rw [hsupp_g' x hx α, hsupp_m x hx α, sub_zero]]

end KolmogorovActionHelpers

section KolmogorovActionAndODE

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (θ : TestPotentialIdx)

private lemma evolvedObs_coe_eq (t : ℝ≥0) :
    (evolvedObs V σ hm χ θ t : MarkedConfig V σ → ℝ) =
      Real.exp (arrivalExponent V σ m χ θ t) •
        fun η ↦ Real.exp (-markedSum η (evolvedPotential V.toSpatialTestSeq σ m θ t)) := by
  ext η; simp [evolvedObs_apply, evolvedObsFun_def]

private lemma shiftedEvolvedObs_coe_eq (s t : ℝ≥0) :
    (shiftedEvolvedObs V σ hm χ θ s t : MarkedConfig V σ → ℝ) =
      Real.exp (-arrivalExponent V σ m χ θ s) • evolvedObs V σ hm χ θ (t + s) := by
  ext η; simp [shiftedEvolvedObs_apply]

/-- Action of `kolmogorovL₁` on `evolvedObs V σ hm χ θ t`. -/
theorem kolmogorovL₁_evolvedObs (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (evolvedObs V σ hm χ θ t) γ =
      (-markedSum γ fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α) *
        evolvedObs V σ hm χ θ t γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  conv_lhs => rw [evolvedObs_coe_eq V σ hm χ θ t]
  rw [kolmogorovL₁_smul, kolmogorovL₁_exp_neg_markedSum hK hsupp (fun x α ↦
    (hasDerivWithinAt_evolvedPotential_age V.toSpatialTestSeq σ hm θ t x α).differentiableWithinAt)
    γ, evolvedObs_apply, evolvedObsFun_def]; ring

/-- Action of `kolmogorovL₂` on `evolvedObs V σ hm χ θ t`. -/
theorem kolmogorovL₂_evolvedObs (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ =
      (markedSum γ fun x α ↦
          m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1)) *
        evolvedObs V σ hm χ θ t γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  conv_lhs => rw [evolvedObs_coe_eq V σ hm χ θ t]
  rw [kolmogorovL₂_smul, kolmogorovL₂_exp_neg_markedSum m hK hsupp γ, evolvedObs_apply,
    evolvedObsFun_def]; ring

/-- Action of `kolmogorovL₃` on `evolvedObs V σ hm χ θ t`. -/
theorem kolmogorovL₃_evolvedObs (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (evolvedObs V σ hm χ θ t) γ =
      arrivalRate V σ m χ θ t * evolvedObs V σ hm χ θ t γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  conv_lhs => rw [evolvedObs_coe_eq V σ hm χ θ t]
  rw [kolmogorovL₃_smul, kolmogorovL₃_exp_neg_markedSum χ hK hsupp γ, arrivalRate_def]
  have hint : (∫ x, (Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ t x 0) - 1) ∂χ) =
      ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ t x 0 ∂χ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ t x 0, add_sub_cancel_left])
  rw [hint, evolvedObs_apply, evolvedObsFun_def]; ring

/-- Action of `kolmogorovOp` on `evolvedObs V σ hm χ θ t`. -/
theorem kolmogorovOp_evolvedObs (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (evolvedObs V σ hm χ θ t) γ =
      ((-markedSum γ fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α) +
        (markedSum γ fun x α ↦
          m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1)) +
        arrivalRate V σ m χ θ t) * evolvedObs V σ hm χ θ t γ := by
  rw [kolmogorovOp_def, kolmogorovL₁_evolvedObs, kolmogorovL₂_evolvedObs,
    kolmogorovL₃_evolvedObs]; ring

/-- Action of `kolmogorovL₁` on `shiftedEvolvedObs V σ hm χ θ s t`. -/
theorem kolmogorovL₁_shiftedEvolvedObs (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s t) γ =
      (-markedSum γ fun x α ↦
          ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (t + s) x) α) *
        shiftedEvolvedObs V σ hm χ θ s t γ := by
  conv_lhs => rw [shiftedEvolvedObs_coe_eq V σ hm χ θ s t]
  rw [kolmogorovL₁_smul, kolmogorovL₁_evolvedObs, shiftedEvolvedObs_apply]; ring

/-- Action of `kolmogorovL₂` on `shiftedEvolvedObs V σ hm χ θ s t`. -/
theorem kolmogorovL₂_shiftedEvolvedObs (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s t) γ =
      (markedSum γ fun x α ↦
          m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ (t + s) x α) - 1)) *
        shiftedEvolvedObs V σ hm χ θ s t γ := by
  conv_lhs => rw [shiftedEvolvedObs_coe_eq V σ hm χ θ s t]
  rw [kolmogorovL₂_smul, kolmogorovL₂_evolvedObs, shiftedEvolvedObs_apply]; ring

/-- Action of `kolmogorovL₃` on `shiftedEvolvedObs V σ hm χ θ s t`. -/
theorem kolmogorovL₃_shiftedEvolvedObs (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s t) γ =
      arrivalRate V σ m χ θ (t + s) * shiftedEvolvedObs V σ hm χ θ s t γ := by
  conv_lhs => rw [shiftedEvolvedObs_coe_eq V σ hm χ θ s t]
  rw [kolmogorovL₃_smul, kolmogorovL₃_evolvedObs, shiftedEvolvedObs_apply]; ring

/-- Action of `kolmogorovOp` on `shiftedEvolvedObs V σ hm χ θ s t`. -/
theorem kolmogorovOp_shiftedEvolvedObs (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s t) γ =
      Real.exp (-arrivalExponent V σ m χ θ s) *
        kolmogorovOp m χ (evolvedObs V σ hm χ θ (t + s)) γ := by
  conv_lhs => rw [shiftedEvolvedObs_coe_eq V σ hm χ θ s t]; rw [kolmogorovOp_smul]

/-- Uniform estimate $|(L_1 F_t^\theta)(\hat{\gamma})| \le (\bar{\sigma} c + 2 m_*) e^{J_\theta}$.
-/
theorem abs_kolmogorovL₁_evolvedObs_le (t : ℝ≥0) (γ : MarkedConfig V σ) :
    |kolmogorovL₁ (evolvedObs V σ hm χ θ t) γ| ≤
      (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) *
        Real.exp (potentialTermCount θ) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  let g := evolvedPotential V.toSpatialTestSeq σ m θ t
  let C : ℝ := (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) *
    Real.exp (potentialTermCount θ)
  have hC_nn : 0 ≤ C := by
    have := upper_pos σ; have := markTestUDerivConst_pos; have := departureUpperBound_pos hm
    dsimp [C]; positivity
  have hsum_le : |markedSum γ fun x α ↦ ageDeriv (g x) α| ≤ C * markedSum γ g := by
    refine (abs_markedSum_le_of_support_subset_compact γ hK fun x hx α ↦
      ageDeriv_evolvedPotential_eq_zero_of_not_mem hsupp hx α).trans ?_
    rw [← markedSum_const_mul]
    exact markedSum_le_of_support_subset_compact γ hK
      (fun x hx α ↦ by rw [ageDeriv_evolvedPotential_eq_zero_of_not_mem hsupp hx α, abs_zero])
      (fun x hx α ↦ by rw [show g x α = 0 from hsupp x hx α, mul_zero]) fun x α ↦
        (abs_ageDeriv_evolvedPotential_le V.toSpatialTestSeq σ hm θ t x α).trans_eq (by
          dsimp [C]; ring)
  rw [kolmogorovL₁_evolvedObs, abs_mul, abs_neg,
    abs_of_pos (evolvedObs_pos V σ hm χ θ t γ), evolvedObs_apply, evolvedObsFun_def]
  have h1 : Real.exp (arrivalExponent V σ m χ θ t) * Real.exp (-markedSum γ g) ≤
      Real.exp (-markedSum γ g) := mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (arrivalExponent_nonpos V σ m χ θ t))
  exact (mul_le_mul hsum_le h1 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    (mul_nonneg hC_nn (markedSum_nonneg γ (evolvedPotential_nonneg _ σ hm θ t)))).trans
    ((show C * markedSum γ g * Real.exp (-markedSum γ g) = C * (markedSum γ g *
      Real.exp (-markedSum γ g)) by ring) ▸ (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one _)
        hC_nn).trans_eq (mul_one C))

/-- Nonnegativity of `kolmogorovL₂ m (evolvedObs V σ hm χ θ t)`. -/
theorem kolmogorovL₂_evolvedObs_nonneg (t : ℝ≥0) (γ : MarkedConfig V σ) :
    0 ≤ kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ := by
  rw [kolmogorovL₂_evolvedObs]
  exact mul_nonneg (markedSum_nonneg γ fun x α ↦ mul_nonneg (hm.nonneg x α) (sub_nonneg.mpr
    (Real.one_le_exp (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ t x α))))
    (evolvedObs_pos V σ hm χ θ t γ).le

/-- Uniform upper bound $(L_2 F_t^\theta)(\hat{\gamma}) \le m_* e^{J_\theta - 1}$. -/
theorem kolmogorovL₂_evolvedObs_le (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ ≤
      departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  let g := evolvedPotential V.toSpatialTestSeq σ m θ t
  let mStar := departureUpperBound hm; let J : ℝ := (potentialTermCount θ : ℝ)
  let β := markedSum γ fun x α ↦ m x α * (Real.exp (g x α) - 1)
  have hmStar_pos : 0 < mStar := departureUpperBound_pos hm
  have hc_pos : 0 < mStar * Real.exp J := mul_pos hmStar_pos (Real.exp_pos J)
  have hβ_le : β ≤ (mStar * Real.exp J) * markedSum γ g := by
    rw [← markedSum_const_mul]
    exact markedSum_le_of_support_subset_compact γ hK (fun x hx α ↦ by simp [g, hsupp x hx α])
      (fun x hx α ↦ by simp [g, hsupp x hx α]) (departure_mul_exp_evolvedPotential_le hm t)
  let τ : ℝ := (mStar * Real.exp J)⁻¹
  have hτβ : τ * β ≤ markedSum γ g :=
    (mul_le_mul_of_nonneg_left hβ_le (inv_pos.mpr hc_pos).le).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
  have hβ_nn : 0 ≤ β := markedSum_nonneg γ fun x α ↦ mul_nonneg (hm.nonneg x α)
    (sub_nonneg.mpr (Real.one_le_exp (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ t x α)))
  rw [kolmogorovL₂_evolvedObs, evolvedObs_apply, evolvedObsFun_def]
  calc β * (Real.exp (arrivalExponent V σ m χ θ t) * Real.exp (-markedSum γ g))
      ≤ β * Real.exp (-markedSum γ g) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (arrivalExponent_nonpos V σ m χ θ t))) hβ_nn
    _ ≤ β * Real.exp (-(τ * β)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hτβ)) hβ_nn
    _ = (mStar * Real.exp J) * ((τ * β) * Real.exp (-(τ * β))) := by dsimp [τ]; field_simp
    _ ≤ (mStar * Real.exp J) * (1 / Real.exp 1) :=
        mul_le_mul_of_nonneg_left (real_mul_exp_neg_le_inv_exp_one _) hc_pos.le
    _ = mStar * Real.exp (J - 1) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, one_div]; ring

/-- Uniform bound on `kolmogorovL₃ χ (evolvedObs V σ hm χ θ t)`. -/
theorem abs_kolmogorovL₃_evolvedObs_le [IsLocallyFiniteMeasure χ] (t : ℝ≥0)
    (γ : MarkedConfig V σ) :
    |kolmogorovL₃ χ (evolvedObs V σ hm χ θ t) γ| ≤
      ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ := by
  rw [kolmogorovL₃_evolvedObs, abs_mul, abs_of_pos (evolvedObs_pos V σ hm χ θ t γ)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (evolvedObs_le_one V σ hm χ θ t γ)).trans
    (abs_arrivalRate_le V σ hm χ θ t)

/-- Uniform estimate $|(L F_t^\theta)(\hat{\gamma})| \le \ell_\theta$. -/
theorem abs_kolmogorovOp_evolvedObs_le [IsLocallyFiniteMeasure χ] (t : ℝ≥0)
    (γ : MarkedConfig V σ) :
    |kolmogorovOp m χ (evolvedObs V σ hm χ θ t) γ| ≤ kolmogorovEvolvedOpBound V σ hm χ θ := by
  rw [kolmogorovOp_def, kolmogorovEvolvedOpBound_def]
  have h1 := abs_kolmogorovL₁_evolvedObs_le V σ hm χ θ t γ
  have h2 : |kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ| ≤
      departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) := by
    rw [abs_of_nonneg (kolmogorovL₂_evolvedObs_nonneg V σ hm χ θ t γ)]
    exact kolmogorovL₂_evolvedObs_le V σ hm χ θ t γ
  have h3 := abs_kolmogorovL₃_evolvedObs_le V σ hm χ θ t γ
  linarith [abs_add_le (kolmogorovL₁ (evolvedObs V σ hm χ θ t) γ +
      kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ) (kolmogorovL₃ χ (evolvedObs V σ hm χ θ t) γ),
    abs_add_le (kolmogorovL₁ (evolvedObs V σ hm χ θ t) γ)
      (kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ)]

/-- Borel measurability of `kolmogorovL₁ (evolvedObs V σ hm χ θ t)`. -/
theorem measurable_kolmogorovL₁_evolvedObs (t : ℝ≥0) :
    Measurable (kolmogorovL₁ (evolvedObs V σ hm χ θ t)) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  let φ : X → ℝ≥0 → ℝ := fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α
  have hc : Continuous (Function.uncurry φ) :=
    (continuous_ageDeriv_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
      (continuous_const.prodMk continuous_id)
  rw [show kolmogorovL₁ (evolvedObs V σ hm χ θ t) =
      fun γ ↦ (-markedSum γ φ) * evolvedObs V σ hm χ θ t γ from
    funext (kolmogorovL₁_evolvedObs V σ hm χ θ t)]
  exact (measurable_markedSum V σ hc.measurable hK
    (fun x hx α ↦ ageDeriv_evolvedPotential_eq_zero_of_not_mem hsupp hx α)).neg.mul
    (evolvedObs V σ hm χ θ t).measurable

/-- Borel measurability of `kolmogorovL₂ m (evolvedObs V σ hm χ θ t)`. -/
theorem measurable_kolmogorovL₂_evolvedObs (t : ℝ≥0) :
    Measurable (kolmogorovL₂ m (evolvedObs V σ hm χ θ t)) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  let ψ : X → ℝ≥0 → ℝ := fun x α ↦
    m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1)
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    hm.continuous.mul ((Real.continuous_exp.comp
      ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
        (continuous_const.prodMk continuous_id))).sub continuous_const)
  rw [show kolmogorovL₂ m (evolvedObs V σ hm χ θ t) =
      fun γ ↦ markedSum γ ψ * evolvedObs V σ hm χ θ t γ from
    funext (kolmogorovL₂_evolvedObs V σ hm χ θ t)]
  exact (measurable_markedSum V σ hψ_cont.measurable hK fun x hx α ↦ by
    dsimp only [ψ]; rw [hsupp x hx α, Real.exp_zero, sub_self, mul_zero]).mul
    (evolvedObs V σ hm χ θ t).measurable

/-- Borel measurability of `kolmogorovL₃ χ (evolvedObs V σ hm χ θ t)`. -/
theorem measurable_kolmogorovL₃_evolvedObs (t : ℝ≥0) :
    Measurable (kolmogorovL₃ χ (evolvedObs V σ hm χ θ t)) := by
  rw [show kolmogorovL₃ χ (evolvedObs V σ hm χ θ t) =
      fun γ ↦ arrivalRate V σ m χ θ t * evolvedObs V σ hm χ θ t γ from
    funext (kolmogorovL₃_evolvedObs V σ hm χ θ t)]
  exact measurable_const.mul (evolvedObs V σ hm χ θ t).measurable

/-- Borel measurability of `kolmogorovOp m χ (evolvedObs V σ hm χ θ t)`. -/
theorem measurable_kolmogorovOp_evolvedObs (t : ℝ≥0) :
    Measurable (kolmogorovOp m χ (evolvedObs V σ hm χ θ t)) := by
  rw [show kolmogorovOp m χ (evolvedObs V σ hm χ θ t) = fun γ ↦
      kolmogorovL₁ (evolvedObs V σ hm χ θ t) γ + kolmogorovL₂ m (evolvedObs V σ hm χ θ t) γ +
        kolmogorovL₃ χ (evolvedObs V σ hm χ θ t) γ from
    funext (kolmogorovOp_def m χ (evolvedObs V σ hm χ θ t))]
  exact ((measurable_kolmogorovL₁_evolvedObs V σ hm χ θ t).add
    (measurable_kolmogorovL₂_evolvedObs V σ hm χ θ t)).add
    (measurable_kolmogorovL₃_evolvedObs V σ hm χ θ t)

/-- `kolmogorovOp m χ (evolvedObs V σ hm χ θ t)` in `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def kolmogorovOpEvolvedObsBorel [IsFiniteMeasureOnCompacts χ] (t : ℝ≥0) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  BoundedBorelMap.ofFunction (kolmogorovOp m χ (evolvedObs V σ hm χ θ t))
    (measurable_kolmogorovOp_evolvedObs V σ hm χ θ t)
    ⟨kolmogorovEvolvedOpBound V σ hm χ θ, kolmogorovEvolvedOpBound_nonneg V σ hm χ θ, fun γ ↦ by
      rw [Real.norm_eq_abs]; exact abs_kolmogorovOp_evolvedObs_le V σ hm χ θ t γ⟩

/-- Definitional unfolding of `kolmogorovOpEvolvedObsBorel`. -/
theorem kolmogorovOpEvolvedObsBorel_def [IsFiniteMeasureOnCompacts χ] (t : ℝ≥0) :
    kolmogorovOpEvolvedObsBorel V σ hm χ θ t =
      BoundedBorelMap.ofFunction (kolmogorovOp m χ (evolvedObs V σ hm χ θ t))
        (measurable_kolmogorovOp_evolvedObs V σ hm χ θ t)
        ⟨kolmogorovEvolvedOpBound V σ hm χ θ, kolmogorovEvolvedOpBound_nonneg V σ hm χ θ,
          fun γ ↦ by
            rw [Real.norm_eq_abs]; exact abs_kolmogorovOp_evolvedObs_le V σ hm χ θ t γ⟩ := by rfl

/-- Evaluation of `kolmogorovOpEvolvedObsBorel`. -/
@[simp, grind =] theorem kolmogorovOpEvolvedObsBorel_apply [IsFiniteMeasureOnCompacts χ]
    (t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovOpEvolvedObsBorel V σ hm χ θ t γ =
      kolmogorovOp m χ (evolvedObs V σ hm χ θ t) γ := by
  rw [kolmogorovOpEvolvedObsBorel_def, BoundedBorelMap.ofFunction_apply]

/-- `kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s t)` in `BoundedBorelMap`. -/
def kolmogorovOpShiftedEvolvedObsBorel [IsFiniteMeasureOnCompacts χ] (s t : ℝ≥0) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  Real.exp (-arrivalExponent V σ m χ θ s) • kolmogorovOpEvolvedObsBorel V σ hm χ θ (t + s)

/-- Definitional unfolding of `kolmogorovOpShiftedEvolvedObsBorel`. -/
theorem kolmogorovOpShiftedEvolvedObsBorel_def [IsFiniteMeasureOnCompacts χ] (s t : ℝ≥0) :
    kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t =
      Real.exp (-arrivalExponent V σ m χ θ s) •
        kolmogorovOpEvolvedObsBorel V σ hm χ θ (t + s) := by rfl

/-- Evaluation of `kolmogorovOpShiftedEvolvedObsBorel`. -/
@[simp, grind =] theorem kolmogorovOpShiftedEvolvedObsBorel_apply [IsFiniteMeasureOnCompacts χ]
    (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t γ =
      kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s t) γ := by
  rw [kolmogorovOpShiftedEvolvedObsBorel_def, BoundedBorelMap.smul_apply, smul_eq_mul,
    kolmogorovOpEvolvedObsBorel_apply, kolmogorovOp_shiftedEvolvedObs]

/-- Pointwise backward Kolmogorov ODE $\partial_t F_t^\theta(\hat{\gamma}) =
(L F_t^\theta)(\hat{\gamma})$. -/
theorem hasDerivWithinAt_evolvedObs_eval [IsFiniteMeasureOnCompacts χ] (t : ℝ≥0)
    (γ : MarkedConfig V σ) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedObs V σ hm χ θ (Real.toNNReal u) γ)
      (kolmogorovOp m χ (evolvedObs V σ hm χ θ t) γ) (Set.Ici 0) (t : ℝ) := by
  have hA : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (arrivalExponent V σ m χ θ (Real.toNNReal u)))
      (Real.exp (arrivalExponent V σ m χ θ t) * arrivalRate V σ m χ θ t) (Set.Ici 0) (t : ℝ) := by
    simpa [Real.toNNReal_coe] using (hasDerivWithinAt_arrivalExponent V σ hm χ θ t).exp
  have hB : HasDerivWithinAt (fun u : ℝ ↦
        Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal u))))
      (Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) *
        (-((markedSum γ fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ t x) α) -
          markedSum γ fun x α ↦
            m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ t x α) - 1))))
      (Set.Ici 0) (t : ℝ) := by
    simpa [Real.toNNReal_coe] using (hasDerivWithinAt_markedSum_evolvedPotential hm θ t γ).neg.exp
  convert hA.mul hB using 1
  · ext u; simp [evolvedObs_apply, evolvedObsFun_def]
  · simp only [Real.toNNReal_coe]; rw [kolmogorovOp_evolvedObs, evolvedObs_apply, evolvedObsFun_def]
    ring

/-- Pointwise backward Kolmogorov ODE $\partial_t F_t^{\theta_s}(\hat{\gamma}) =
(L F_t^{\theta_s})(\hat{\gamma})$. -/
theorem hasDerivWithinAt_shiftedEvolvedObs_eval [IsFiniteMeasureOnCompacts χ] (s t : ℝ≥0)
    (γ : MarkedConfig V σ) :
    HasDerivWithinAt (fun u : ℝ ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u) γ)
      (kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s t) γ) (Set.Ici 0) (t : ℝ) := by
  have hbase := hasDerivWithinAt_evolvedObs_eval V σ hm χ θ (t + s) γ
  rw [NNReal.coe_add] at hbase
  have hshift : HasDerivWithinAt (fun u : ℝ ↦ u + (s : ℝ)) 1 (Set.Ici 0) (t : ℝ) := by
    convert (hasDerivWithinAt_id (t : ℝ) (Set.Ici (0 : ℝ))).add_const (s : ℝ) using 1; ext u; simp
  have hcomp := hbase.comp (t : ℝ) hshift fun u (hu : 0 ≤ u) ↦ add_nonneg hu s.coe_nonneg
  rw [mul_one] at hcomp
  refine ((hcomp.const_mul (Real.exp (-arrivalExponent V σ m χ θ s))).congr
    (fun u (hu : 0 ≤ u) ↦ ?_) ?_).congr_deriv ?_
  · dsimp [Function.comp]; rw [shiftedEvolvedObs_apply]; congr 3
    exact NNReal.eq (by simp [NNReal.coe_add, Real.coe_toNNReal _ hu, add_nonneg hu s.coe_nonneg])
  · dsimp [Function.comp]; rw [shiftedEvolvedObs_apply]; congr 3
    exact NNReal.eq (by simp [NNReal.coe_add])
  · rw [kolmogorovOp_shiftedEvolvedObs]

end KolmogorovActionAndODE

/-! ### Proposition 3.1: norm Lipschitz bound and continuity -/

section Proposition3_1

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
  (θ : TestPotentialIdx)

/-- Pointwise Lipschitz bound $|F_t^\theta(\hat{\gamma}) - F_s^\theta(\hat{\gamma})| \le
|t - s| \ell_\theta$. -/
theorem abs_evolvedObs_sub_le (t s : ℝ≥0) (γ : MarkedConfig V σ) :
    |evolvedObs V σ hm χ θ t γ - evolvedObs V σ hm χ θ s γ| ≤
      |(t : ℝ) - (s : ℝ)| * kolmogorovEvolvedOpBound V σ hm χ θ := by
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ evolvedObs V σ hm χ θ (Real.toNNReal r) γ)
        (kolmogorovOp m χ (evolvedObs V σ hm χ θ (Real.toNNReal u)) γ) (Set.Ici 0) u :=
    fun u (hu : 0 ≤ u) ↦ by
      have h := hasDerivWithinAt_evolvedObs_eval V σ hm χ θ (Real.toNNReal u) γ
      rwa [Real.coe_toNNReal u hu] at h
  have hmvt : |evolvedObs V σ hm χ θ t γ - evolvedObs V σ hm χ θ s γ| ≤
      kolmogorovEvolvedOpBound V σ hm χ θ * |(t : ℝ) - (s : ℝ)| := by
    simpa [Real.norm_eq_abs, Real.toNNReal_coe] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
        (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_kolmogorovOp_evolvedObs_le V σ hm χ θ _ γ)
        s.coe_nonneg t.coe_nonneg
  exact hmvt.trans_eq (mul_comm _ _)

/-- Uniform-norm Lipschitz bound $\|F_t^\theta - F_s^\theta\| \le |t - s| \ell_\theta$. -/
theorem norm_evolvedObs_sub_le (t s : ℝ≥0) :
    ‖evolvedObs V σ hm χ θ t - evolvedObs V σ hm χ θ s‖ ≤
      |(t : ℝ) - (s : ℝ)| * kolmogorovEvolvedOpBound V σ hm χ θ :=
  (BoundedBorelMap.norm_le (mul_nonneg (abs_nonneg _)
    (kolmogorovEvolvedOpBound_nonneg V σ hm χ θ))).mpr fun γ ↦ by
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]; exact abs_evolvedObs_sub_le V σ hm χ θ t s γ

/-- Uniform-norm estimate $\|F_t^{\theta_s} - F^{\theta_s}\| \le t \ell_\theta e^{-\eta(s)}$. -/
theorem norm_shiftedEvolvedObs_sub_le (s t : ℝ≥0) :
    ‖shiftedEvolvedObs V σ hm χ θ s t - shiftedEvolvedObs V σ hm χ θ s 0‖ ≤
      (t : ℝ) * kolmogorovEvolvedOpBound V σ hm χ θ *
        Real.exp (-arrivalExponent V σ m χ θ s) := by
  rw [shiftedEvolvedObs_def, shiftedEvolvedObs_def, zero_add, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos (-arrivalExponent V σ m χ θ s)).le]
  have h1 := mul_le_mul_of_nonneg_left (norm_evolvedObs_sub_le V σ hm χ θ (t + s) s)
    (Real.exp_pos (-arrivalExponent V σ m χ θ s)).le
  rw [NNReal.coe_add, show (t : ℝ) + (s : ℝ) - (s : ℝ) = (t : ℝ) by ring,
    abs_of_nonneg t.coe_nonneg] at h1
  exact h1.trans_eq (by ring)

/-- Norm continuity of `t ↦ evolvedObs V σ hm χ θ t` in `BoundedBorelMap`. -/
theorem continuous_evolvedObs_norm : Continuous (evolvedObs V σ hm χ θ) := by
  rw [Metric.continuous_iff]; intro s ε hε
  let L : ℝ := kolmogorovEvolvedOpBound V σ hm χ θ
  have hL_pos : 0 < L := kolmogorovEvolvedOpBound_pos V σ hm χ θ
  refine ⟨ε / L, div_pos hε hL_pos, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]; rw [NNReal.dist_eq] at ht
  exact (norm_evolvedObs_sub_le V σ hm χ θ t s).trans_lt
    ((mul_lt_mul_of_pos_right ht hL_pos).trans_eq (div_mul_cancel₀ ε hL_pos.ne'))

/-- Norm continuity of `t ↦ shiftedEvolvedObs V σ hm χ θ s t` in `BoundedBorelMap`. -/
theorem continuous_shiftedEvolvedObs_norm (s : ℝ≥0) :
    Continuous (shiftedEvolvedObs V σ hm χ θ s) := by
  rw [show shiftedEvolvedObs V σ hm χ θ s = fun t ↦
      Real.exp (-arrivalExponent V σ m χ θ s) • evolvedObs V σ hm χ θ (t + s) from
    funext (shiftedEvolvedObs_def V σ hm χ θ s)]
  exact (continuous_const (y := Real.exp (-arrivalExponent V σ m χ θ s))).smul
    ((continuous_evolvedObs_norm V σ hm χ θ).comp (continuous_id.add continuous_const))

/-- Proposition 3.1: $F_t^{\theta_s} \to F^{\theta_s}$ as $t \to 0$ in norm. -/
theorem tendsto_shiftedEvolvedObs_nhds (s : ℝ≥0) :
    Filter.Tendsto (shiftedEvolvedObs V σ hm χ θ s) (𝓝 0)
      (𝓝 (shiftedEvolvedObs V σ hm χ θ s 0)) :=
  (continuous_shiftedEvolvedObs_norm V σ hm χ θ s).continuousAt

/-- Norm continuity of $s \mapsto F^{\theta_s}$ in `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
theorem continuous_evolvedPotentialObs_norm :
    Continuous fun s : ℝ≥0 ↦ shiftedEvolvedObs V σ hm χ θ s 0 := by
  rw [show (fun s : ℝ≥0 ↦ shiftedEvolvedObs V σ hm χ θ s 0) = fun s ↦
      Real.exp (-arrivalExponent V σ m χ θ s) • evolvedObs V σ hm χ θ s from by
    ext s γ; simp [shiftedEvolvedObs_apply]]
  exact (Real.continuous_exp.comp (continuous_arrivalExponent V σ hm χ θ).neg).smul
    (continuous_evolvedObs_norm V σ hm χ θ)

end Proposition3_1

end

end Papers.arxiv_2112_04992
