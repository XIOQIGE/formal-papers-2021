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

public import Papers.arxiv_2112_04992.KolmogorovEvolutionAction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Norm Regularity of `L F_t^θ` (Proposition 3.2) and Banach-Space Kolmogorov ODE

Formalization of Proposition 3.2 and the norm-differentiable Kolmogorov
equation in `BoundedBorelMap (MarkedConfig V σ) ℝ` (`arXiv:2112.04992v1`, Section 3.2,
lines 1201–1540):

- **Uniform age-derivative modulus & Proposition 3.2**:
  `exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le_uniform`,
  `exists_delta_norm_kolmogorovOpEvolvedObsBorel_sub_lt`,
  `continuous_kolmogorovOpEvolvedObsBorel`,
  `continuous_kolmogorovOpShiftedEvolvedObsBorel`,
  `tendsto_kolmogorovOp_shiftedEvolvedObs`,
  `continuous_kolmogorovOp_evolvedPotentialObsBorel`.
- **Banach-space Bochner integral identity and ODE**:
  `evolvedObs_sub_zero_eq_intervalIntegral`, `hasDerivWithinAt_evolvedObs_norm`,
  `hasDerivWithinAt_shiftedEvolvedObs_norm`.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

section PrivateHelpers

private lemma one_sub_exp_neg_le_self {b : ℝ} : 1 - Real.exp (-b) ≤ b := by
  linarith [Real.add_one_le_exp (-b)]

private lemma abs_exp_sub_le_of_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hle : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)), abs_of_nonneg (sub_nonneg.mpr hle),
    show Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (-(a - b))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul (Real.exp_le_exp.mpr ha) one_sub_exp_neg_le_self
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos M).le

private lemma abs_exp_neg_sub_le_of_le {a b h : ℝ} (ha : h ≤ a) (hb : h ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-h) * |a - b| :=
  (abs_exp_sub_le_of_le (neg_le_neg ha) (neg_le_neg hb)).trans_eq
    (by rw [neg_sub_neg, abs_sub_comm])

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  simpa using abs_exp_neg_sub_le_of_le ha hb

private lemma real_mul_exp_neg_le_inv_exp_one (u : ℝ) : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le).trans_eq (by
    rw [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg, one_div])

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 :=
  (real_mul_exp_neg_le_inv_exp_one u).trans
    (div_le_one_of_le₀ (Real.one_le_exp zero_le_one) (Real.exp_pos _).le)

private lemma mul_exp_neg_mul_le {c u : ℝ} (hc : 0 < c) : u * Real.exp (-(c * u)) ≤ 1 / c := by
  have h1 := mul_exp_neg_le_one (c * u); rw [le_div_iff₀ hc]; linarith

private lemma sq_mul_exp_neg_mul_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-(c * u)) ≤ 4 / c ^ 2 := by
  have hsq : ∀ v : ℝ, 0 ≤ v → v ^ 2 * Real.exp (-v) ≤ 4 := fun v hv ↦ by
    have h1 : v / 2 ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
    have h2 : (v / 2) ^ 2 ≤ Real.exp v := (pow_le_pow_left₀ (div_nonneg hv zero_le_two) h1 2)
      |>.trans_eq (by rw [sq, ← Real.exp_add, add_halves])
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-v)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_pow] at h3; linarith
  rw [le_div_iff₀ (sq_pos_of_pos hc)]
  exact (show u ^ 2 * Real.exp (-(c * u)) * c ^ 2 = (c * u) ^ 2 * Real.exp (-(c * u)) by ring) ▸
    hsq (c * u) (mul_nonneg hc.le hu)

private lemma abs_departure_sub_le {X : Type*} [TopologicalSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (x : X) (α β : ℝ≥0) :
    |m x α - m x β| ≤ 2 * departureUpperBound hm := by
  have hsub := abs_sub (m x α) (m x β)
  rw [abs_of_nonneg (hm.nonneg x α), abs_of_nonneg (hm.nonneg x β)] at hsub
  linarith [le_departureUpperBound hm x α, le_departureUpperBound hm x β]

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

private lemma abs_markedSum_sub_le_const_mul_sum {X : Type*} [TopologicalSpace X]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} (γ : MarkedConfig V σ) {h₁ h₂ w : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs₁ : ∀ x ∉ K, ∀ α, h₁ x α = 0)
    (hs₂ : ∀ x ∉ K, ∀ α, h₂ x α = 0) (hsw : ∀ x ∉ K, ∀ α, w x α = 0) (C : ℝ)
    (hle : ∀ x α, |h₁ x α - h₂ x α| ≤ C * w x α) :
    |markedSum γ h₁ - markedSum γ h₂| ≤ C * markedSum γ w := by
  rw [markedSum_sub_of_support_subset_compact γ hK hs₁ hs₂]
  refine (abs_markedSum_le_of_support_subset_compact γ hK fun x hx α ↦ by
    rw [hs₁ x hx α, hs₂ x hx α, sub_zero]).trans ?_
  rw [← markedSum_const_mul]
  exact markedSum_le_of_support_subset_compact γ hK
    (fun x hx α ↦ by rw [hs₁ x hx α, hs₂ x hx α, sub_zero, abs_zero])
    (fun x hx α ↦ by rw [hsw x hx α, mul_zero]) hle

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

private lemma abs_evolvedTheta_le_testPotentialG_zero {X : Type*} [TopologicalSpace X]
    (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) (t : ℝ≥0) (x : X) (α : ℝ≥0) :
    |evolvedTheta v σ m θ t x α| ≤ testPotentialG v σ θ x 0 := by
  rw [abs_of_nonpos (evolvedTheta_nonpos v σ m θ t x α),
    show -evolvedTheta v σ m θ t x α = 1 - Real.exp (-evolvedPotential v σ m θ t x α) by
      linarith [exp_neg_evolvedPotential v σ hm θ t x α]]
  exact one_sub_exp_neg_le_self.trans (evolvedPotential_le_testPotentialG_zero v σ hm θ t x α)

end PrivateHelpers

/-! ### Proposition 3.2, norm continuity of `L F_t^θ`, and Banach-space ODE -/

section UniformModulus

variable {X : Type*} [TopologicalSpace X]

private lemma abs_testPotentialG_sub_le (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α β : ℝ≥0) :
    |testPotentialG v σ θ x α - testPotentialG v σ θ x β| ≤
      σ.upper * markTestUDerivConst * testPotentialG v σ θ x 0 * |(α : ℝ) - (β : ℝ)| := by
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt
      (fun r : ℝ ↦ testPotentialG v σ θ x (Real.toNNReal r))
      (ageDeriv (testPotentialG v σ θ x) (Real.toNNReal u)) (Set.Ici 0) u := fun u hu ↦ by
    have h := hasDerivWithinAt_testPotentialG v σ θ x (Real.toNNReal u)
    rwa [← ageDeriv_testPotentialG, Real.coe_toNNReal u hu] at h
  have hb : ∀ u ∈ Set.Ici (0 : ℝ), ‖ageDeriv (testPotentialG v σ θ x) (Real.toNNReal u)‖ ≤
      σ.upper * markTestUDerivConst * testPotentialG v σ θ x 0 := fun u _ ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_ageDeriv_testPotentialG_le v σ θ x _).trans (mul_le_mul_of_nonneg_left
      (testPotentialG_le_zero v σ θ x _) (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le))
  simpa [Real.norm_eq_abs, Real.toNNReal_coe] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici (0 : ℝ))
      β.coe_nonneg α.coe_nonneg

/-- `s`-uniform vanishing modulus for `|ageDeriv (θ_{t+s} x) α - ageDeriv (θ_s x) α|` as
`t → 0`. -/
theorem exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le_uniform (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) :
    ∃ ω : ℝ≥0 → ℝ, (∀ t : ℝ≥0, 0 ≤ ω t) ∧ ω 0 = 0 ∧ Filter.Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ (t s : ℝ≥0) (x : X) (α : ℝ≥0),
        |ageDeriv (evolvedTheta v σ m θ (t + s) x) α - ageDeriv (evolvedTheta v σ m θ s x) α| ≤
          ω t * testPotentialG v σ θ x 0 := by
  obtain ⟨_, _, _, κ, hκ_nn, hκ_lim, hκ_bound⟩ := (isDepartureRate_iff m).mp hm
  obtain ⟨CW, _, hCW_lip⟩ := exists_markTestW_ageDeriv_lipschitz σ
  let mStar := departureUpperBound hm; let sc := σ.upper * markTestUDerivConst
  have hmStar_nn : 0 ≤ mStar := (departureUpperBound_pos hm).le
  have hsc_nn : 0 ≤ sc := mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
  let modM : ℝ≥0 → ℝ := fun t ↦ if t = 0 then 0 else if t < 1 then κ (t : ℝ) else 2 * mStar
  have hmodM_nn : ∀ t : ℝ≥0, 0 ≤ modM t := fun t ↦ by
    by_cases ht0 : t = 0 <;> [simp [modM, ht0]; by_cases ht1 : t < 1]
    · simp only [modM, ht0, ht1, ↓reduceIte]
      exact hκ_nn (t : ℝ) ⟨t.coe_nonneg, (show (t : ℝ) < 1 from ht1).le⟩
    · simp only [modM, ht0, ht1, ↓reduceIte]; positivity
  have hmodM_lim : Filter.Tendsto modM (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hκ_lim ε hε
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {t} ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · simp [modM, ht0, hε]
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have ht_lt : (t : ℝ) < min δ₀ 1 := by simpa [NNReal.dist_eq, abs_of_pos ht_pos] using ht
      have ht1 : t < 1 := by exact_mod_cast lt_of_lt_of_le ht_lt (min_le_right _ _)
      have htδ : dist (t : ℝ) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact lt_of_lt_of_le ht_lt (min_le_left _ _)
      simpa [modM, ht0, ht1] using hδ₀_spec ht_pos htδ
  have hmodM_bound : ∀ (t : ℝ≥0) (x : X) (β : ℝ≥0), |m x β - m x (β + t)| ≤ modM t := by
    intro t x β; by_cases ht0 : t = 0 <;> [simp [modM, ht0]; by_cases ht1 : t < 1]
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have hdiff : |(β : ℝ) - ((β + t : ℝ≥0) : ℝ)| = (t : ℝ) := by
        rw [NNReal.coe_add, show (β : ℝ) - ((β : ℝ) + (t : ℝ)) = -(t : ℝ) by ring, abs_neg,
          abs_of_pos ht_pos]
      simpa [modM, ht0, ht1, hdiff] using
        hκ_bound x β (β + t) ⟨by rw [hdiff]; exact ht_pos, by rw [hdiff]; exact ht1⟩
    · simp only [modM, ht0, ht1, ↓reduceIte]; exact abs_departure_sub_le hm x β (β + t)
  let C_lin : ℝ :=
    sc * mStar + CW + sc ^ 2 * (potentialTermCount θ : ℝ) + 2 * mStar * (mStar + sc)
  let ω : ℝ≥0 → ℝ := fun t ↦ C_lin * (t : ℝ) + modM t
  refine ⟨ω, fun t ↦ add_nonneg (mul_nonneg (by dsimp [C_lin]; positivity) t.coe_nonneg)
    (hmodM_nn t), by simp [ω, modM], by simpa [ω] using
      (((continuous_const.mul NNReal.continuous_coe).tendsto (0 : ℝ≥0)).add hmodM_lim),
    fun t s x α ↦ ?_⟩
  let g := testPotentialG v σ θ x; let thG := testPotentialTheta v σ θ x
  rw [show ageDeriv (evolvedTheta v σ m θ (t + s) x) α - ageDeriv (evolvedTheta v σ m θ s x) α =
      ageDeriv thG (α + (t + s)) * (survivalFactor m (t + s) x α - survivalFactor m s x α) +
      (ageDeriv thG (α + (t + s)) - ageDeriv thG (α + s)) * survivalFactor m s x α +
      (m x (α + s) - m x (α + (t + s))) * evolvedTheta v σ m θ (t + s) x α +
      (m x α - m x (α + s)) * (evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α) by
    rw [ageDeriv_evolvedTheta v σ hm θ (t + s) x α, ageDeriv_evolvedTheta v σ hm θ s x α]; ring]
  have hdiff_age : |((α + (t + s) : ℝ≥0) : ℝ) - ((α + s : ℝ≥0) : ℝ)| = (t : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add,
      show (α : ℝ) + ((t : ℝ) + (s : ℝ)) - ((α : ℝ) + (s : ℝ)) = (t : ℝ) by ring,
      abs_of_nonneg t.coe_nonneg]
  have hδ1 : |ageDeriv thG (α + (t + s)) * (survivalFactor m (t + s) x α - survivalFactor m s x α)|
      ≤ (sc * mStar * (t : ℝ)) * g 0 := by
    have hθ' : |ageDeriv thG (α + (t + s))| ≤ sc * g 0 := by
      rw [ageDeriv_testPotentialTheta, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x _)))).trans
        ((abs_ageDeriv_testPotentialG_le v σ θ x _).trans
          (mul_le_mul_of_nonneg_left (testPotentialG_le_zero v σ θ x _) hsc_nn))
    rw [abs_mul]
    exact (mul_le_mul hθ' (abs_survivalFactor_sub_le hm t s x α) (abs_nonneg _)
      (mul_nonneg hsc_nn (testPotentialG_nonneg v σ θ x 0))).trans_eq (by ring)
  have hg'_diff : |ageDeriv g (α + (t + s)) - ageDeriv g (α + s)| ≤ (CW * (t : ℝ)) * g 0 := by
    rw [show ageDeriv g (α + (t + s)) = ageDeriv (testPotentialG v σ θ x) (α + (t + s)) from rfl,
      show ageDeriv g (α + s) = ageDeriv (testPotentialG v σ θ x) (α + s) from rfl,
      ageDeriv_testPotentialG, ageDeriv_testPotentialG, ← Multiset.sum_map_sub,
      show g 0 = testPotentialG v σ θ x 0 from rfl, testPotentialG_def, ← Multiset.sum_map_mul_left]
    refine (Multiset.abs_sum_le_sum_abs.trans_eq (by rw [Multiset.map_map])).trans
      (Multiset.sum_map_le_sum_map _ _ fun p _ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← mul_sub, abs_mul, abs_of_nonneg (v.seq_nonneg p.1 x), compoundTestG_zero]
    have hlip := hCW_lip p.2.1 p.2.2 (α + (t + s)) (α + s); rw [hdiff_age] at hlip
    exact (mul_le_mul_of_nonneg_left hlip (v.seq_nonneg p.1 x)).trans_eq (by ring)
  have hδ2 : |(ageDeriv thG (α + (t + s)) - ageDeriv thG (α + s)) * survivalFactor m s x α| ≤
      ((CW + sc ^ 2 * (potentialTermCount θ : ℝ)) * (t : ℝ)) * g 0 := by
    rw [abs_mul, abs_of_pos (survivalFactor_pos m s x α)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (survivalFactor_le_one hm s x α)).trans ?_
    rw [show ageDeriv thG (α + (t + s)) - ageDeriv thG (α + s) =
        -(ageDeriv g (α + (t + s)) - ageDeriv g (α + s)) * Real.exp (-g (α + (t + s))) -
          ageDeriv g (α + s) * (Real.exp (-g (α + (t + s))) - Real.exp (-g (α + s))) by
      simp only [thG, g, ageDeriv_testPotentialTheta]; ring]
    have h21 : |-(ageDeriv g (α + (t + s)) - ageDeriv g (α + s)) * Real.exp (-g (α + (t + s)))| ≤
        (CW * (t : ℝ)) * g 0 := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x _)))).trans hg'_diff
    have h22 : |ageDeriv g (α + s) * (Real.exp (-g (α + (t + s))) - Real.exp (-g (α + s)))| ≤
        (sc ^ 2 * (potentialTermCount θ : ℝ) * (t : ℝ)) * g 0 := by
      rw [abs_mul]
      have hg_sub := abs_testPotentialG_sub_le v σ θ x (α + (t + s)) (α + s)
      rw [hdiff_age] at hg_sub
      exact (mul_le_mul (abs_ageDeriv_testPotentialG_le_termCount v σ θ x (α + s))
        ((abs_exp_neg_sub_le (testPotentialG_nonneg v σ θ x _)
          (testPotentialG_nonneg v σ θ x _)).trans hg_sub) (abs_nonneg _)
        (mul_nonneg hsc_nn (Nat.cast_nonneg _))).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add h21 h22).trans_eq (by ring))
  have hδ3 : |(m x (α + s) - m x (α + (t + s))) * evolvedTheta v σ m θ (t + s) x α| ≤
      modM t * g 0 := by
    rw [abs_mul, show α + (t + s) = (α + s) + t by ac_rfl]
    exact mul_le_mul (hmodM_bound t x (α + s))
      (abs_evolvedTheta_le_testPotentialG_zero v σ hm θ _ x α) (abs_nonneg _) (hmodM_nn t)
  have hδ4 : |(m x α - m x (α + s)) *
      (evolvedTheta v σ m θ (t + s) x α - evolvedTheta v σ m θ s x α)| ≤
        (2 * mStar * (mStar + sc) * (t : ℝ)) * g 0 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_departure_sub_le hm x α (α + s))
      (abs_evolvedTheta_sub_le v σ hm θ t s x α) (abs_nonneg _)
      (mul_nonneg zero_le_two hmStar_nn)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _
    _).trans (add_le_add hδ1 hδ2)) hδ3)) hδ4).trans_eq (by dsimp [ω, C_lin, mStar, sc, g]; ring))

private lemma abs_arrivalRate_add_sub_le [MeasurableSpace X] [OpensMeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsLocallyFiniteMeasure χ] (θ : TestPotentialIdx) (t s : ℝ≥0) :
    |arrivalRate V σ m χ θ (t + s) - arrivalRate V σ m χ θ s| ≤
      (departureUpperBound hm + σ.upper * markTestUDerivConst) * (t : ℝ) *
        ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ := by
  rw [arrivalRate_def, arrivalRate_def, ← integral_sub
    (integrable_evolvedTheta χ V.toSpatialTestSeq σ hm θ (t + s) 0)
    (integrable_evolvedTheta χ V.toSpatialTestSeq σ hm θ s 0)]
  have hnorm : |∫ x, (evolvedTheta V.toSpatialTestSeq σ m θ (t + s) x 0 -
        evolvedTheta V.toSpatialTestSeq σ m θ s x 0) ∂χ| ≤
      ∫ x, |evolvedTheta V.toSpatialTestSeq σ m θ (t + s) x 0 -
        evolvedTheta V.toSpatialTestSeq σ m θ s x 0| ∂χ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ evolvedTheta V.toSpatialTestSeq σ m θ (t + s) x 0 -
        evolvedTheta V.toSpatialTestSeq σ m θ s x 0)
  have hint := ((integrable_evolvedTheta χ V.toSpatialTestSeq σ hm θ (t + s) 0).sub
    (integrable_evolvedTheta χ V.toSpatialTestSeq σ hm θ s 0)).norm
  exact hnorm.trans ((integral_mono hint
    ((integrable_testPotentialG χ V.toSpatialTestSeq σ θ 0).const_mul _)
    fun x ↦ abs_evolvedTheta_sub_le V.toSpatialTestSeq σ hm θ t s x 0).trans_eq
    (integral_const_mul _ _))

end UniformModulus

section Proposition3_2

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
  (θ : TestPotentialIdx)

private lemma exists_uniform_op_modulus (T : ℝ≥0) :
    ∃ (C D : ℝ) (ω : ℝ≥0 → ℝ), 0 ≤ C ∧ 0 ≤ D ∧ (∀ t : ℝ≥0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
      Filter.Tendsto ω (𝓝 0) (𝓝 0) ∧ ∀ (t s : ℝ≥0) (γ : MarkedConfig V σ), s ≤ T → t + s ≤ T →
        |kolmogorovOp m χ (evolvedObs V σ hm χ θ (t + s)) γ -
          kolmogorovOp m χ (evolvedObs V σ hm χ θ s) γ| ≤ C * (t : ℝ) + D * ω t := by
  let v := V.toSpatialTestSeq; let g := evolvedPotential v σ m θ
  let g₀ : X → ℝ := fun x ↦ testPotentialG v σ θ x 0
  obtain ⟨ω, hω_nn, hω0, hω_lim, hω_bd⟩ :=
    exists_tendsto_zero_ageDeriv_evolvedTheta_sub_le_uniform v σ hm θ
  let mStar := departureUpperBound hm; let sc := σ.upper * markTestUDerivConst
  let J : ℝ := (potentialTermCount θ : ℝ); let Iχ : ℝ := ∫ x, g₀ x ∂χ
  let C_g : ℝ := Real.exp J * (mStar + sc)
  let cT : ℝ := Real.exp (-mStar * (T : ℝ)) *
    (Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3) / (2 * J))
  have hmStar_pos : 0 < mStar := departureUpperBound_pos hm
  have hsc_nn : 0 ≤ sc := mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
  have hIχ_nn : 0 ≤ Iχ := integral_nonneg fun x ↦ testPotentialG_nonneg v σ θ x 0
  have hJ_pos : 0 < J := Nat.cast_pos.mpr (potentialTermCount_pos θ)
  have hcT_pos : 0 < cT := by dsimp [cT]; positivity
  have hCg_nn : 0 ≤ C_g := by dsimp [C_g]; positivity
  let C_L3 : ℝ := (mStar + sc) * Iχ + Iχ * kolmogorovEvolvedOpBound V σ hm χ θ
  let C_L2 : ℝ := mStar * Real.exp J * Iχ + 4 * mStar * Real.exp J * C_g / cT ^ 2 +
    mStar * Real.exp J * C_g / cT
  let C_L1 : ℝ := (sc + 2 * mStar) * Real.exp J * Iχ +
    4 * (sc + 2 * mStar) * Real.exp J * C_g / cT ^ 2 +
    (sc + 2 * mStar) * J * Real.exp J * C_g / cT
  let C : ℝ := C_L3 + C_L2 + C_L1; let D : ℝ := Real.exp J / cT
  have hCL3_nn : 0 ≤ C_L3 := by
    have := kolmogorovEvolvedOpBound_nonneg V σ hm χ θ; dsimp [C_L3]; positivity
  have hCL2_nn : 0 ≤ C_L2 := by dsimp [C_L2]; positivity
  have hCL1_nn : 0 ≤ C_L1 := by dsimp [C_L1]; positivity
  refine ⟨C, D, ω, by dsimp [C]; positivity, by dsimp [D]; positivity,
    hω_nn, hω0, hω_lim, fun t s γ hs hts ↦ ?_⟩
  obtain ⟨K, hK, hsuppG⟩ := exists_isCompact_support_testPotentialG v σ θ
  have hsupp_g : ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α, g r x α = 0 := fun r x hx α ↦
    le_antisymm ((evolvedPotential_le_testPotentialG_zero v σ hm θ r x α).trans
      (le_of_eq (hsuppG x hx 0))) (evolvedPotential_nonneg v σ hm θ r x α)
  have hsupp_g' : ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α, ageDeriv (g r x) α = 0 :=
    fun r x hx α ↦ ageDeriv_evolvedPotential_eq_zero_of_not_mem (hsupp_g r) hx α
  have hsupp_zero : ∀ x ∉ K, ∀ (_ : ℝ≥0), g₀ x = 0 := fun x hx _ ↦ hsuppG x hx 0
  let g₁ := g (t + s); let g₀r := g s
  let θ₁ := evolvedTheta v σ m θ (t + s); let θ₀ := evolvedTheta v σ m θ s
  let Ψ₀ : ℝ := markedSum γ fun x _ ↦ g₀ x
  have hΨ₀_nn : 0 ≤ Ψ₀ := markedSum_nonneg γ fun x _ ↦ testPotentialG_nonneg v σ θ x 0
  have hcT_le : ∀ {r : ℝ≥0}, r ≤ T → ∀ x α, cT * g₀ x ≤ g r x α := fun {r} hr x α ↦ by
    have h0_nn := testPotentialG_nonneg v σ θ x 0
    have hexp_le : Real.exp (-mStar * (T : ℝ)) ≤ Real.exp (-mStar * (r : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hr) (by linarith))
    have hmul : cT * g₀ x ≤ Real.exp (-mStar * (r : ℝ)) *
        ((Real.exp (-σ.upper * (2 : ℝ) ^ ((2 : ℝ) / 3) / 3) / (2 * J)) * g₀ x) := by
      simpa [cT, mul_assoc] using mul_le_mul_of_nonneg_right hexp_le (by positivity)
    exact hmul.trans (by
      simpa [J, mStar, g, g₀, mul_assoc] using evolvedPotential_ge_zero_mul v σ hm θ r x α)
  have hcT_sum : ∀ {r : ℝ≥0}, r ≤ T → cT * Ψ₀ ≤ markedSum γ (g r) := fun {r} hr ↦ by
    rw [← markedSum_const_mul]
    exact markedSum_le_of_support_subset_compact γ hK (fun x hx _ ↦ by simp [hsupp_zero x hx 0])
      (hsupp_g r) (hcT_le hr)
  have h_le_Ψ₀ : ∀ {r : ℝ≥0}, markedSum γ (g r) ≤ Ψ₀ := fun {r} ↦
    markedSum_le_of_support_subset_compact γ hK (hsupp_g r) hsupp_zero
      fun x α ↦ evolvedPotential_le_testPotentialG_zero v σ hm θ r x α
  have hg_sub_sum : |markedSum γ g₁ - markedSum γ g₀r| ≤ C_g * (t : ℝ) * Ψ₀ := by
    simpa [mul_assoc] using abs_markedSum_sub_le_const_mul_sum γ hK (hsupp_g (t + s)) (hsupp_g s)
      hsupp_zero (C_g * (t : ℝ)) fun x α ↦ abs_evolvedPotential_sub_le v σ hm θ t s x α
  let F₁ := evolvedObs V σ hm χ θ (t + s); let F₀ := evolvedObs V σ hm χ θ s
  let G₁ := Real.exp (-markedSum γ g₁); let G₀ := Real.exp (-markedSum γ g₀r)
  have hG₁_pos : 0 < G₁ := Real.exp_pos _; have hG₀_pos : 0 < G₀ := Real.exp_pos _
  have hG_sub : |G₁ - G₀| ≤ C_g * (t : ℝ) * Ψ₀ * Real.exp (-(cT * Ψ₀)) :=
    ((abs_exp_neg_sub_le_of_le (hcT_sum hts) (hcT_sum hs)).trans
      (mul_le_mul_of_nonneg_left hg_sub_sum (Real.exp_pos _).le)).trans_eq (by ring)
  have hF_sub : |F₁ γ - F₀ γ| ≤ Iχ * (t : ℝ) * G₁ + |G₁ - G₀| := by
    let E₁ := Real.exp (arrivalExponent V σ m χ θ (t + s))
    let E₀ := Real.exp (arrivalExponent V σ m χ θ s)
    have hE_sub : |E₁ - E₀| ≤ Iχ * (t : ℝ) :=
      (abs_exp_sub_le_of_le (arrivalExponent_nonpos V σ m χ θ (t + s))
        (arrivalExponent_nonpos V σ m χ θ s)).trans (by
        simpa [Real.exp_zero, mul_comm, Iχ, g₀, v] using abs_arrivalExponent_sub_le V σ hm χ θ t s)
    rw [show F₁ γ - F₀ γ = (E₁ - E₀) * G₁ + E₀ * (G₁ - G₀) by
      simp only [F₁, F₀, evolvedObs_apply, evolvedObsFun_def, E₁, E₀, G₁, G₀, g₁, g₀r, g, v]; ring]
    have h_abs := abs_add_le ((E₁ - E₀) * G₁) (E₀ * (G₁ - G₀))
    rw [abs_mul, abs_mul, abs_of_pos hG₁_pos, abs_of_pos (Real.exp_pos _)] at h_abs
    have hE₀_le : E₀ * |G₁ - G₀| ≤ |G₁ - G₀| := by
      simpa using mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (arrivalExponent_nonpos V σ m χ θ s)) (abs_nonneg (G₁ - G₀))
    exact h_abs.trans (add_le_add (mul_le_mul_of_nonneg_right hE_sub hG₁_pos.le) hE₀_le)
  have hF₀_le : F₀ γ ≤ Real.exp (-(cT * Ψ₀)) := by
    rw [show F₀ γ = Real.exp (arrivalExponent V σ m χ θ s) * G₀ by
      simp [F₀, evolvedObs_apply, evolvedObsFun_def, G₀, g₀r, g, v]]
    exact (mul_le_of_le_one_left hG₀_pos.le (Real.exp_le_one_iff.mpr
      (arrivalExponent_nonpos V σ m χ θ s))).trans (Real.exp_le_exp.mpr (neg_le_neg (hcT_sum hs)))
  have hprod : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → A ≤ B * markedSum γ g₁ → A ≤ B * Ψ₀ →
      A * |F₁ γ - F₀ γ| ≤ (B * Iχ + 4 * B * C_g / cT ^ 2) * (t : ℝ) :=
    fun {A B} hA_nn hB_nn hAg hAΨ ↦ by
      have hp1 : A * (Iχ * (t : ℝ) * G₁) ≤ B * Iχ * (t : ℝ) :=
        (mul_le_mul_of_nonneg_right hAg
          (mul_nonneg (mul_nonneg hIχ_nn t.coe_nonneg) hG₁_pos.le)).trans
          ((show (B * markedSum γ g₁) * (Iχ * (t : ℝ) * G₁) =
            B * Iχ * (t : ℝ) * (markedSum γ g₁ * G₁) by ring) ▸
            (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one _)
              (mul_nonneg (mul_nonneg hB_nn hIχ_nn) t.coe_nonneg)).trans_eq (mul_one _))
      have hp2 : A * |G₁ - G₀| ≤ (4 * B * C_g / cT ^ 2) * (t : ℝ) :=
        (mul_le_mul hAΨ hG_sub (abs_nonneg _) (mul_nonneg hB_nn hΨ₀_nn)).trans
          ((show (B * Ψ₀) * (C_g * (t : ℝ) * Ψ₀ * Real.exp (-(cT * Ψ₀))) =
            B * C_g * (t : ℝ) * (Ψ₀ ^ 2 * Real.exp (-(cT * Ψ₀))) by ring) ▸
            (mul_le_mul_of_nonneg_left (sq_mul_exp_neg_mul_le hcT_pos hΨ₀_nn)
              (by positivity)).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left hF_sub hA_nn).trans
        ((mul_add A _ _ ▸ add_le_add hp1 hp2).trans_eq (by ring))
  have hL3 : |kolmogorovL₃ χ F₁ γ - kolmogorovL₃ χ F₀ γ| ≤ C_L3 * (t : ℝ) := by
    rw [kolmogorovL₃_evolvedObs, kolmogorovL₃_evolvedObs,
      show arrivalRate V σ m χ θ (t + s) * F₁ γ - arrivalRate V σ m χ θ s * F₀ γ =
        (arrivalRate V σ m χ θ (t + s) - arrivalRate V σ m χ θ s) * F₁ γ +
          arrivalRate V σ m χ θ s * (F₁ γ - F₀ γ) by ring]
    have h3a : |(arrivalRate V σ m χ θ (t + s) - arrivalRate V σ m χ θ s) * F₁ γ| ≤
        (mStar + sc) * Iχ * (t : ℝ) := by
      rw [abs_mul, abs_of_pos (evolvedObs_pos V σ hm χ θ (t + s) γ)]
      exact ((mul_le_of_le_one_right (abs_nonneg _)
        (evolvedObs_le_one V σ hm χ θ (t + s) γ)).trans
        (abs_arrivalRate_add_sub_le V σ hm χ θ t s)).trans_eq
        (by dsimp [mStar, sc, Iχ, g₀, v]; ring)
    have h3b : |arrivalRate V σ m χ θ s * (F₁ γ - F₀ γ)| ≤
        Iχ * kolmogorovEvolvedOpBound V σ hm χ θ * (t : ℝ) := by
      rw [abs_mul]
      have hF_lip := abs_evolvedObs_sub_le V σ hm χ θ (t + s) s γ
      rw [NNReal.coe_add, show (t : ℝ) + (s : ℝ) - (s : ℝ) = (t : ℝ) by ring,
        abs_of_nonneg t.coe_nonneg] at hF_lip
      exact (mul_le_mul (abs_arrivalRate_le V σ hm χ θ s) hF_lip (abs_nonneg _) hIχ_nn).trans_eq
        (by dsimp [Iχ, g₀, v]; ring)
    exact (abs_add_le _ _).trans ((add_le_add h3a h3b).trans_eq (by dsimp [C_L3]; ring))
  have hL2 : |kolmogorovL₂ m F₁ γ - kolmogorovL₂ m F₀ γ| ≤ C_L2 * (t : ℝ) := by
    let S₁ := markedSum γ fun x α ↦ m x α * (Real.exp (g₁ x α) - 1)
    let S₀ := markedSum γ fun x α ↦ m x α * (Real.exp (g₀r x α) - 1)
    have hS₁_supp : ∀ x ∉ K, ∀ α, m x α * (Real.exp (g₁ x α) - 1) = 0 := fun x hx α ↦ by
      simp [g₁, hsupp_g (t + s) x hx α]
    have hS₀_supp : ∀ x ∉ K, ∀ α, m x α * (Real.exp (g₀r x α) - 1) = 0 := fun x hx α ↦ by
      simp [g₀r, hsupp_g s x hx α]
    have hS₁_nn : 0 ≤ S₁ := markedSum_nonneg γ fun x α ↦ mul_nonneg (hm.nonneg x α)
      (sub_nonneg.mpr (Real.one_le_exp (evolvedPotential_nonneg v σ hm θ (t + s) x α)))
    have hS₁_le_g : S₁ ≤ mStar * Real.exp J * markedSum γ g₁ := by
      rw [← markedSum_const_mul]
      exact markedSum_le_of_support_subset_compact γ hK hS₁_supp
        (fun x hx α ↦ by simp [g₁, hsupp_g (t + s) x hx α])
        (departure_mul_exp_evolvedPotential_le hm (t + s))
    have h2a : |S₁ * (F₁ γ - F₀ γ)| ≤
        (mStar * Real.exp J * Iχ + 4 * mStar * Real.exp J * C_g / cT ^ 2) * (t : ℝ) := by
      rw [abs_mul, abs_of_nonneg hS₁_nn]
      exact (hprod hS₁_nn (by positivity) hS₁_le_g
        (hS₁_le_g.trans (mul_le_mul_of_nonneg_left h_le_Ψ₀ (by positivity)))).trans_eq (by ring)
    have h2b : |(S₁ - S₀) * F₀ γ| ≤ (mStar * Real.exp J * C_g / cT) * (t : ℝ) := by
      have hdiff_S : |S₁ - S₀| ≤ mStar * Real.exp J * C_g * (t : ℝ) * Ψ₀ := by
        simpa [mul_assoc] using abs_markedSum_sub_le_const_mul_sum γ hK hS₁_supp hS₀_supp
          hsupp_zero (mStar * Real.exp J * C_g * (t : ℝ)) fun x α ↦ by
            rw [show m x α * (Real.exp (g₁ x α) - 1) - m x α * (Real.exp (g₀r x α) - 1) =
                m x α * (Real.exp (g₁ x α) - Real.exp (g₀r x α)) by ring,
              abs_mul, abs_of_nonneg (hm.nonneg x α)]
            exact (mul_le_mul (le_departureUpperBound hm x α) (abs_exp_sub_le_of_le
              (evolvedPotential_le_potentialTermCount v σ hm θ (t + s) x α)
              (evolvedPotential_le_potentialTermCount v σ hm θ s x α))
              (abs_nonneg _) hmStar_pos.le).trans ((mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_evolvedPotential_sub_le v σ hm θ t s x α)
                (Real.exp_pos _).le) hmStar_pos.le).trans_eq (by dsimp [C_g, mStar, sc, J]; ring))
      rw [abs_mul, abs_of_pos (evolvedObs_pos V σ hm χ θ s γ)]
      exact (mul_le_mul hdiff_S hF₀_le (evolvedObs_pos V σ hm χ θ s γ).le (by positivity)).trans
        ((show mStar * Real.exp J * C_g * (t : ℝ) * Ψ₀ * Real.exp (-(cT * Ψ₀)) =
          mStar * Real.exp J * C_g * (t : ℝ) * (Ψ₀ * Real.exp (-(cT * Ψ₀))) by ring) ▸
          (mul_le_mul_of_nonneg_left (mul_exp_neg_mul_le hcT_pos) (by positivity)).trans_eq
            (by ring))
    rw [kolmogorovL₂_evolvedObs, kolmogorovL₂_evolvedObs,
      show S₁ * F₁ γ - S₀ * F₀ γ = S₁ * (F₁ γ - F₀ γ) + (S₁ - S₀) * F₀ γ by ring]
    exact (abs_add_le _ _).trans ((add_le_add h2a h2b).trans_eq (by dsimp [C_L2]; ring))
  have hL1 : |kolmogorovL₁ F₁ γ - kolmogorovL₁ F₀ γ| ≤ C_L1 * (t : ℝ) + D * ω t := by
    let D₁ := markedSum γ fun x α ↦ ageDeriv (g₁ x) α
    let D₀ := markedSum γ fun x α ↦ ageDeriv (g₀r x) α
    let M_D := markedSum γ fun x α ↦ |ageDeriv (g₁ x) α|
    have hM_D_nn : 0 ≤ M_D := markedSum_nonneg γ fun _ _ ↦ abs_nonneg _
    have hM_le_g : M_D ≤ (sc + 2 * mStar) * Real.exp J * markedSum γ g₁ := by
      rw [← markedSum_const_mul]
      exact markedSum_le_of_support_subset_compact γ hK
        (fun x hx α ↦ by rw [hsupp_g' (t + s) x hx α, abs_zero])
        (fun x hx α ↦ by simp only [g₁, hsupp_g (t + s) x hx α, mul_zero]) fun x α ↦
          (abs_ageDeriv_evolvedPotential_le v σ hm θ (t + s) x α).trans_eq (by
            dsimp [sc, mStar, J]; ring)
    have h1a : |(-D₁) * (F₁ γ - F₀ γ)| ≤ ((sc + 2 * mStar) * Real.exp J * Iχ +
          4 * (sc + 2 * mStar) * Real.exp J * C_g / cT ^ 2) * (t : ℝ) := by
      rw [abs_mul, abs_neg]
      refine (mul_le_mul_of_nonneg_right
        (abs_markedSum_le_of_support_subset_compact γ hK (hsupp_g' (t + s))) (abs_nonneg _)).trans
        ((hprod hM_D_nn (by positivity) hM_le_g (hM_le_g.trans
          (mul_le_mul_of_nonneg_left h_le_Ψ₀ (by positivity)))).trans_eq (by ring))
    have h1b : |-(D₁ - D₀) * F₀ γ| ≤
        ((sc + 2 * mStar) * J * Real.exp J * C_g / cT) * (t : ℝ) + D * ω t := by
      let B_1b : ℝ := Real.exp J * ω t + (sc + 2 * mStar) * J * Real.exp J * C_g * (t : ℝ)
      have hB_nn : 0 ≤ B_1b := add_nonneg (mul_nonneg (Real.exp_pos _).le (hω_nn t)) (by positivity)
      have hdiff_D : |D₁ - D₀| ≤ B_1b * Ψ₀ := by
        refine abs_markedSum_sub_le_const_mul_sum γ hK (hsupp_g' (t + s)) (hsupp_g' s) hsupp_zero
          B_1b fun x α ↦ ?_
        have hge_eq : ∀ r : ℝ≥0, ageDeriv (g r x) α =
            -ageDeriv (evolvedTheta v σ m θ r x) α * Real.exp (g r x α) := fun r ↦ by
          rw [ageDeriv_evolvedPotential v σ hm θ r x α,
            ← exp_neg_evolvedPotential v σ hm θ r x α, neg_div, div_eq_mul_inv,
            ← Real.exp_neg, neg_neg]; ring
        have hθ'_le : |ageDeriv (θ₀ x) α| ≤ (sc + 2 * mStar) * J := by
          rw [show θ₀ = evolvedTheta v σ m θ s from rfl, ageDeriv_evolvedTheta v σ hm θ s x α]
          have hq1 : |ageDeriv (testPotentialTheta v σ θ x) (α + s) *
              survivalFactor m s x α| ≤ sc * J := by
            rw [abs_mul, abs_of_pos (survivalFactor_pos m s x α), ageDeriv_testPotentialTheta,
              abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
            have h_g := abs_ageDeriv_testPotentialG_le_termCount v σ θ x (α + s)
            have h_exp : Real.exp (-testPotentialG v σ θ x (α + s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (testPotentialG_nonneg v σ θ x (α + s)))
            calc |ageDeriv (testPotentialG v σ θ x) (α + s)| *
                  Real.exp (-testPotentialG v σ θ x (α + s)) * survivalFactor m s x α
              _ ≤ |ageDeriv (testPotentialG v σ θ x) (α + s)| *
                  Real.exp (-testPotentialG v σ θ x (α + s)) :=
                mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
                  (survivalFactor_le_one hm s x α)
              _ ≤ |ageDeriv (testPotentialG v σ θ x) (α + s)| :=
                mul_le_of_le_one_right (abs_nonneg _) h_exp
              _ ≤ sc * J := h_g
          have hq2 : |(m x α - m x (α + s)) * evolvedTheta v σ m θ s x α| ≤ 2 * mStar * J := by
            rw [abs_mul]
            exact mul_le_mul (abs_departure_sub_le hm x α (α + s))
              ((abs_evolvedTheta_le_testPotentialG_zero v σ hm θ s x α).trans
                (testPotentialG_le_potentialTermCount v σ θ x 0)) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by linarith)
        have hd_t1 : |-(ageDeriv (θ₁ x) α - ageDeriv (θ₀ x) α) * Real.exp (g₁ x α)| ≤
            Real.exp J * ω t * g₀ x := by
          rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (g₁ x α))]
          exact (mul_le_mul (hω_bd t s x α) (Real.exp_le_exp.mpr
            (evolvedPotential_le_potentialTermCount v σ hm θ (t + s) x α))
            (Real.exp_pos _).le (mul_nonneg (hω_nn t)
            (testPotentialG_nonneg v σ θ x 0))).trans_eq (by ring)
        have hd_t2 : |ageDeriv (θ₀ x) α * (Real.exp (g₁ x α) - Real.exp (g₀r x α))| ≤
            (sc + 2 * mStar) * J * Real.exp J * C_g * (t : ℝ) * g₀ x := by
          rw [abs_mul]
          have hexp_diff := (abs_exp_sub_le_of_le
            (evolvedPotential_le_potentialTermCount v σ hm θ (t + s) x α)
            (evolvedPotential_le_potentialTermCount v σ hm θ s x α)).trans
            (mul_le_mul_of_nonneg_left (abs_evolvedPotential_sub_le v σ hm θ t s x α)
              (Real.exp_pos _).le)
          exact (mul_le_mul hθ'_le hexp_diff (abs_nonneg _) (by positivity)).trans_eq
            (by dsimp [C_g, mStar, sc, J, g₀]; ring)
        rw [show ageDeriv (g₁ x) α - ageDeriv (g₀r x) α =
            -(ageDeriv (θ₁ x) α - ageDeriv (θ₀ x) α) * Real.exp (g₁ x α) -
              ageDeriv (θ₀ x) α * (Real.exp (g₁ x α) - Real.exp (g₀r x α)) by
          rw [hge_eq (t + s), hge_eq s]; ring]
        exact (abs_sub _ _).trans ((add_le_add hd_t1 hd_t2).trans_eq (by dsimp [B_1b]; ring))
      rw [abs_mul, abs_neg, abs_of_pos (evolvedObs_pos V σ hm χ θ s γ)]
      exact (mul_le_mul hdiff_D hF₀_le (evolvedObs_pos V σ hm χ θ s γ).le
        (mul_nonneg hB_nn hΨ₀_nn)).trans
        ((show B_1b * Ψ₀ * Real.exp (-(cT * Ψ₀)) = B_1b * (Ψ₀ * Real.exp (-(cT * Ψ₀))) by ring) ▸
          (mul_le_mul_of_nonneg_left (mul_exp_neg_mul_le hcT_pos) hB_nn).trans_eq
            (by dsimp [B_1b, D]; ring))
    rw [kolmogorovL₁_evolvedObs, kolmogorovL₁_evolvedObs,
      show (-D₁) * F₁ γ - (-D₀) * F₀ γ = (-D₁) * (F₁ γ - F₀ γ) + -(D₁ - D₀) * F₀ γ by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1a h1b).trans_eq (by dsimp [C_L1]; ring))
  rw [kolmogorovOp_def, kolmogorovOp_def,
    show kolmogorovL₁ F₁ γ + kolmogorovL₂ m F₁ γ + kolmogorovL₃ χ F₁ γ -
        (kolmogorovL₁ F₀ γ + kolmogorovL₂ m F₀ γ + kolmogorovL₃ χ F₀ γ) =
      (kolmogorovL₃ χ F₁ γ - kolmogorovL₃ χ F₀ γ) +
        (kolmogorovL₂ m F₁ γ - kolmogorovL₂ m F₀ γ) +
        (kolmogorovL₁ F₁ γ - kolmogorovL₁ F₀ γ) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hL3 hL2) hL1).trans_eq (by dsimp [C]; ring))

/-- Uniform continuity of `t ↦ kolmogorovOpEvolvedObsBorel V σ hm χ θ t` on `[0, T]` in norm. -/
theorem exists_delta_norm_kolmogorovOpEvolvedObsBorel_sub_lt (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t₁ t₂ : ℝ≥0, t₁ ≤ T → t₂ ≤ T → |(t₁ : ℝ) - (t₂ : ℝ)| < δ →
      ‖kolmogorovOpEvolvedObsBorel V σ hm χ θ t₁ -
          kolmogorovOpEvolvedObsBorel V σ hm χ θ t₂‖ < ε := by
  obtain ⟨C, D, ω, hC, hD, hω_nn, hω0, hω_lim, hbd⟩ := exists_uniform_op_modulus V σ hm χ θ T
  let B : ℝ≥0 → ℝ := fun t ↦ C * (t : ℝ) + D * ω t
  have hB_nn : ∀ t : ℝ≥0, 0 ≤ B t := fun t ↦ add_nonneg (mul_nonneg hC t.coe_nonneg)
    (mul_nonneg hD (hω_nn t))
  have hB_lim : Filter.Tendsto B (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
    have h1 := (((continuous_const (y := C)).mul NNReal.continuous_coe).tendsto (0 : ℝ≥0))
    simpa [B] using h1.add (tendsto_const_nhds.mul hω_lim)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhds_nhds.mp hB_lim ε hε
  refine ⟨δ, hδ, fun t₁ t₂ ht₁ ht₂ hdist ↦ ?_⟩
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [norm_sub_rev]; exact this t₂ t₁ ht₂ ht₁ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  let t : ℝ≥0 := t₂ - t₁; have hts : t + t₁ = t₂ := tsub_add_cancel_of_le hle
  have hle' : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  have ht_dist : dist t 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_sub hle,
      abs_of_nonneg (sub_nonneg.mpr hle')]
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle')] at hdist
  have hB_lt : B t < ε := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn t)] using hδ_spec ht_dist
  refine ((BoundedBorelMap.norm_le (hB_nn t)).mpr fun γ ↦ ?_).trans_lt hB_lt
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, kolmogorovOpEvolvedObsBorel_apply,
    kolmogorovOpEvolvedObsBorel_apply, abs_sub_comm, ← hts]
  exact hbd t t₁ γ ht₁ (hts.symm ▸ ht₂)

/-- Norm continuity of `t ↦ kolmogorovOpEvolvedObsBorel V σ hm χ θ t` on `ℝ≥0`. -/
theorem continuous_kolmogorovOpEvolvedObsBorel :
    Continuous (kolmogorovOpEvolvedObsBorel V σ hm χ θ) := by
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨δ, hδ, hspec⟩ :=
    exists_delta_norm_kolmogorovOpEvolvedObsBorel_sub_lt V σ hm χ θ (t₀ + 1) hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
  rw [NNReal.dist_eq] at ht
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |(t : ℝ) - (t₀ : ℝ)| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    exact_mod_cast (by linarith [(abs_lt.mp h1).2] : (t : ℝ) ≤ (t₀ : ℝ) + 1)
  rw [dist_eq_norm]
  exact hspec t t₀ ht_le le_self_add (lt_of_lt_of_le ht (min_le_left _ _))

/-- Norm continuity of `t ↦ kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t` on `ℝ≥0`. -/
theorem continuous_kolmogorovOpShiftedEvolvedObsBorel (s : ℝ≥0) :
    Continuous (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s) := by
  rw [show kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s = fun t ↦
      Real.exp (-arrivalExponent V σ m χ θ s) • kolmogorovOpEvolvedObsBorel V σ hm χ θ (t + s) from
    funext (kolmogorovOpShiftedEvolvedObsBorel_def V σ hm χ θ s)]
  exact (continuous_const (y := Real.exp (-arrivalExponent V σ m χ θ s))).smul
    ((continuous_kolmogorovOpEvolvedObsBorel V σ hm χ θ).comp (continuous_id.add continuous_const))

/-- Proposition 3.2: $L F_t^{\theta_s} \to L F^{\theta_s}$ as $t \to 0$ in norm.
-/
theorem tendsto_kolmogorovOp_shiftedEvolvedObs (s : ℝ≥0) :
    Filter.Tendsto (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s) (𝓝 0)
      (𝓝 (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0)) :=
  (continuous_kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s).continuousAt

/-- Norm continuity of $s \mapsto L F^{\theta_s}$ in `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
theorem continuous_kolmogorovOp_evolvedPotentialObsBorel :
    Continuous fun s : ℝ≥0 ↦ kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 := by
  rw [show (fun s : ℝ≥0 ↦ kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0) = fun s ↦
      Real.exp (-arrivalExponent V σ m χ θ s) • kolmogorovOpEvolvedObsBorel V σ hm χ θ s from by
    ext s γ; simp [kolmogorovOpShiftedEvolvedObsBorel_def]]
  exact (Real.continuous_exp.comp (continuous_arrivalExponent V σ hm χ θ).neg).smul
    (continuous_kolmogorovOpEvolvedObsBorel V σ hm χ θ)

/-- Bochner integral identity $F_t^\theta - F^\theta = \int_0^t L F_u^\theta\, du$ in
`BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
theorem evolvedObs_sub_zero_eq_intervalIntegral (t : ℝ≥0) :
    evolvedObs V σ hm χ θ t - evolvedObs V σ hm χ θ 0 =
      ∫ u in (0 : ℝ)..(t : ℝ), kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u) := by
  have : SecondCountableTopologyEither ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    ⟨Or.inl inferInstance⟩
  have hc : Continuous fun u : ℝ ↦ kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u) :=
    (continuous_kolmogorovOpEvolvedObsBorel V σ hm χ θ).comp continuous_real_toNNReal
  ext γ
  have hcomm := (BoundedBorelMap.evalCLM (X := MarkedConfig V σ) (E := ℝ)
    γ).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (t : ℝ))
  rw [BoundedBorelMap.sub_apply,
    ← BoundedBorelMap.evalCLM_apply γ (∫ u in (0 : ℝ)..(t : ℝ),
      kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u)), ← hcomm]
  simp only [BoundedBorelMap.evalCLM_apply]
  have hcont_f : ContinuousOn
      (fun u : ℝ ↦ evolvedObs V σ hm χ θ (Real.toNNReal u) γ) (Set.Icc 0 (t : ℝ)) :=
    (((BoundedBorelMap.evalCLM (X := MarkedConfig V σ) (E := ℝ) γ).continuous.comp
      ((continuous_evolvedObs_norm V σ hm χ θ).comp continuous_real_toNNReal)).congr
      fun u ↦ BoundedBorelMap.evalCLM_apply γ _).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (t : ℝ),
      HasDerivAt (fun r : ℝ ↦ evolvedObs V σ hm χ θ (Real.toNNReal r) γ)
        (kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u) γ) u := fun u hu ↦ by
    have h1 := hasDerivWithinAt_evolvedObs_eval V σ hm χ θ (Real.toNNReal u) γ
    rw [Real.coe_toNNReal u hu.1.le, ← kolmogorovOpEvolvedObsBorel_apply] at h1
    exact h1.hasDerivAt (Ici_mem_nhds hu.1)
  have hint : IntervalIntegrable (fun u : ℝ ↦
      kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u) γ) volume 0 (t : ℝ) :=
    (((BoundedBorelMap.evalCLM (X := MarkedConfig V σ) (E := ℝ) γ).continuous.comp hc).congr
      fun u ↦ BoundedBorelMap.evalCLM_apply γ _).intervalIntegrable 0 (t : ℝ)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    hcont_f hderiv hint).symm

/-- Right-differentiability of `t ↦ evolvedObs V σ hm χ θ t` in `BoundedBorelMap`. -/
theorem hasDerivWithinAt_evolvedObs_norm (t : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ evolvedObs V σ hm χ θ (Real.toNNReal u))
      (kolmogorovOpEvolvedObsBorel V σ hm χ θ t) (Set.Ici 0) (t : ℝ) := by
  have : SecondCountableTopologyEither ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    ⟨Or.inl inferInstance⟩
  have hc : Continuous fun u : ℝ ↦ kolmogorovOpEvolvedObsBorel V σ hm χ θ (Real.toNNReal u) :=
    (continuous_kolmogorovOpEvolvedObsBorel V σ hm χ θ).comp continuous_real_toNNReal
  have hftc := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (t : ℝ))
    (hc.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ))) hc.continuousAt
  rw [Real.toNNReal_coe] at hftc
  refine (hftc.const_add (evolvedObs V σ hm χ θ 0)).hasDerivWithinAt.congr
    (fun u (hu : 0 ≤ u) ↦ ?_) ?_
  · have hsub := evolvedObs_sub_zero_eq_intervalIntegral V σ hm χ θ (Real.toNNReal u)
    rw [Real.coe_toNNReal u hu] at hsub; rw [← hsub]; abel
  · have hsub := evolvedObs_sub_zero_eq_intervalIntegral V σ hm χ θ t
    rw [Real.toNNReal_coe, ← hsub]; abel

/-- Right-differentiability of `t ↦ shiftedEvolvedObs V σ hm χ θ s t` in `BoundedBorelMap`. -/
theorem hasDerivWithinAt_shiftedEvolvedObs_norm (s t : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u))
      (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t) (Set.Ici 0) (t : ℝ) := by
  have hbase := hasDerivWithinAt_evolvedObs_norm V σ hm χ θ (t + s)
  rw [NNReal.coe_add] at hbase
  have hshift : HasDerivWithinAt (fun u : ℝ ↦ u + (s : ℝ)) 1 (Set.Ici 0) (t : ℝ) := by
    convert (hasDerivWithinAt_id (t : ℝ) (Set.Ici (0 : ℝ))).add_const (s : ℝ) using 1; ext u; simp
  have hcomp := hbase.scomp (t : ℝ) hshift fun u (hu : 0 ≤ u) ↦ add_nonneg hu s.coe_nonneg
  rw [one_smul] at hcomp
  refine ((hcomp.const_smul (Real.exp (-arrivalExponent V σ m χ θ s))).congr
    (fun u (hu : 0 ≤ u) ↦ ?_) ?_).congr_deriv
    (kolmogorovOpShiftedEvolvedObsBorel_def V σ hm χ θ s t).symm
  · dsimp [Function.comp]; rw [shiftedEvolvedObs_def]; congr 2
    exact NNReal.eq (by simp [NNReal.coe_add, Real.coe_toNNReal _ hu, add_nonneg hu s.coe_nonneg])
  · dsimp [Function.comp]; rw [shiftedEvolvedObs_def]; congr 2
    exact NNReal.eq (by simp [NNReal.coe_add])

end Proposition3_2

end

end Papers.arxiv_2112_04992
