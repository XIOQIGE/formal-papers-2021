module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.KantorovichRubinstein
public import Papers.arxiv_2104_11205.Preorders
public import Mathlib.Algebra.Order.Monoid.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Section 4.1–4.3: Lipschitz Preorders, Stochastic Orders, and Representation Theorems

Formalizes Sections 4.1–4.3 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205`, lines 748–1116) under standard Lean axioms:

- **Section 4.1** (Definition 4.1, eq. (14), Proposition 4.2): `IsLipschitzPreorder`,
  `IsLipschitzMultiUtility.isLipschitzPreorder`, `liputilities`, and
  `isW1ContinuousPreorder_of_isLipschitzMultiUtility`.
- **Section 4.2** (`main.tex:862-941`): univariate stochastic dominance `univariateStochDom`,
  piecewise-linear ramps `rampUtility`, `univariateStochDom_iff_forall_rampUtility`,
  ordered abelian group stochastic dominance `groupStochDom`,
  `monotone_infDist_of_isLowerSet`, `lowerDistUtility`,
  `groupStochDom_iff_forall_lowerDistUtility` (via layer-cake integration on `[0, 1]` without
  external stochastic-order axioms), and affinity/Lipschitzness of both stochastic orders.
- **Section 4.3** (Lemma 4.5, eq. (16), Theorem 4.6, eq. (17),
  Corollary 4.7, eq. (20)): `coneOfPreorder`, convexity/order-characterization/closedness
  of `coneOfPreorder`, the expected Lipschitz multi-utility theorem
  `expected_lipschitz_multi_utility_iff` (and `expected_lipschitz_multi_utility_lipZero_iff`),
  $W_1$-continuity `isW1ContinuousPreorder_of_isLipschitz_affine`, and the expected Lipschitz
  utility corollary `expected_lipschitz_utility_iff` (and
  `expected_lipschitz_utility_lipZero_iff`).
- **Source discrepancies**: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Section 4.1: Lipschitz preorders and multi-utility sufficiency -/

section LipschitzPreorder

section Defs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A relation `r` on `TauCeti.WassersteinSpace 1 X` satisfies the Lipschitz condition if whenever
`r q p` fails, there exists `K > 0` such that `r (mix q q' ht0 ht1) (mix p p' ht0 ht1)` fails
for all `p', q'` and `0 ≤ t < K / (K + w1Dist p' q')`. -/
def IsLipschitzPreorder
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) : Prop :=
  ∀ p q : TauCeti.WassersteinSpace 1 X, ¬ r q p →
    ∃ K : ℝ, 0 < K ∧ ∀ (p' q' : TauCeti.WassersteinSpace 1 X) {t : ℝ}
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      t < K / (K + w1Dist p' q') → ¬ r (mix q q' ht0 ht1) (mix p p' ht0 ht1)

theorem isLipschitzPreorder_def
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsLipschitzPreorder r =
      (∀ p q : TauCeti.WassersteinSpace 1 X, ¬ r q p →
        ∃ K : ℝ, 0 < K ∧ ∀ (p' q' : TauCeti.WassersteinSpace 1 X) {t : ℝ}
          (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          t < K / (K + w1Dist p' q') → ¬ r (mix q q' ht0 ht1) (mix p p' ht0 ht1)) := by
  rw [IsLipschitzPreorder]

@[simp]
theorem isLipschitzPreorder_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    IsLipschitzPreorder r ↔
      ∀ p q : TauCeti.WassersteinSpace 1 X, ¬ r q p →
        ∃ K : ℝ, 0 < K ∧ ∀ (p' q' : TauCeti.WassersteinSpace 1 X) {t : ℝ}
          (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          t < K / (K + w1Dist p' q') → ¬ r (mix q q' ht0 ht1) (mix p p' ht0 ht1) := by
  rw [IsLipschitzPreorder]

end Defs

section Prop4_2

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every relation admitting a Lipschitz Bernoulli multi-utility is a Lipschitz preorder. -/
theorem IsLipschitzMultiUtility.isLipschitzPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsLipschitzMultiUtility r 𝒰) : IsLipschitzPreorder r := by
  rw [isLipschitzMultiUtility_iff] at h𝒰
  obtain ⟨hlip, hrep⟩ := h𝒰
  rw [isLipschitzPreorder_iff]
  intro p q hnqp
  rw [hrep q p] at hnqp
  push Not at hnqp
  obtain ⟨u, hu𝒰, hu_lt⟩ := hnqp
  obtain ⟨L, hL⟩ := hlip u hu𝒰
  have hL_pos : 0 < (L : ℝ) := by
    by_contra hL0
    have hL_zero : L = 0 := by
      have : (L : ℝ) ≤ 0 := le_of_not_gt hL0
      exact NNReal.coe_eq_zero.1 (le_antisymm this L.coe_nonneg)
    subst hL_zero
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (deltaOneMeasure p)
    have hconst : u = fun _ ↦ u x₀ := funext fun x ↦ by
      have hd := hL.dist_le_mul x x₀
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
      exact hd
    rw [hconst, integral_const, integral_const, probReal_univ, probReal_univ] at hu_lt
    exact lt_irrefl _ hu_lt
  let v : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * u x
  have hv_lip : LipschitzWith 1 v := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hL_pos)]
    simpa [Real.dist_eq] using
      (mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (inv_pos.2 hL_pos).le).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul])
  let V (m : TauCeti.WassersteinSpace 1 X) : ℝ := ∫ x, v x ∂(deltaOneMeasure m)
  have hV_eq (m : TauCeti.WassersteinSpace 1 X) :
      V m = (L : ℝ)⁻¹ * ∫ x, u x ∂(deltaOneMeasure m) := by
    simpa [V, v] using integral_const_mul (L : ℝ)⁻¹ u (μ := deltaOneMeasure m)
  have hV_lt : V q < V p := by
    rw [hV_eq q, hV_eq p]
    exact mul_lt_mul_of_pos_left hu_lt (inv_pos.2 hL_pos)
  refine ⟨V p - V q, sub_pos.2 hV_lt, fun p' q' t ht0 ht1 htlt hmix ↦ ?_⟩
  have hU_mix := (hrep (mix q q' ht0 ht1) (mix p p' ht0 ht1)).1 hmix u hu𝒰
  have hV_mix : V (mix p p' ht0 ht1) ≤ V (mix q q' ht0 ht1) := by
    rw [hV_eq, hV_eq]
    exact mul_le_mul_of_nonneg_left hU_mix (inv_pos.2 hL_pos).le
  have hV_diff : V q' - V p' ≤ w1Dist p' q' := by
    have hbd := abs_integral_sub_le_w1Dist p' q' hv_lip
    have hbd' : |V q' - V p'| ≤ w1Dist p' q' := by
      simpa [V, abs_sub_comm] using hbd
    exact (le_abs_self _).trans hbd'
  have hKW_pos : 0 < (V p - V q) + w1Dist p' q' :=
    add_pos_of_pos_of_nonneg (sub_pos.2 hV_lt) (w1Dist_nonneg p' q')
  have ht_mul : t * ((V p - V q) + w1Dist p' q') < V p - V q :=
    (lt_div_iff₀ hKW_pos).1 htlt
  have hVp_int := integrable_of_lipschitzWith p hv_lip
  have hVp'_int := integrable_of_lipschitzWith p' hv_lip
  have hVq_int := integrable_of_lipschitzWith q hv_lip
  have hVq'_int := integrable_of_lipschitzWith q' hv_lip
  have hVq_mix : V (mix q q' ht0 ht1) = (1 - t) * V q + t * V q' :=
    integral_mix q q' ht0 ht1 hVq_int hVq'_int
  have hVp_mix : V (mix p p' ht0 ht1) = (1 - t) * V p + t * V p' :=
    integral_mix p p' ht0 ht1 hVp_int hVp'_int
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have h_ineq :
      V (mix q q' ht0 ht1) ≤
        (1 - t) * V q + t * (V p' + w1Dist p' q') := by
    rw [hVq_mix]
    gcongr
    linarith
  have h_strict : V (mix q q' ht0 ht1) < V (mix p p' ht0 ht1) := by
    rw [hVp_mix]
    nlinarith
  linarith

/-- Any preorder represented by a Lipschitz Bernoulli multi-utility is a Lipschitz affine
preorder. -/
theorem liputilities
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsLipschitzMultiUtility r 𝒰) :
    IsPreorder (TauCeti.WassersteinSpace 1 X) r ∧ IsAffinePreorder r ∧ IsLipschitzPreorder r :=
  ⟨h𝒰.isPreorder, h𝒰.isAffinePreorder, h𝒰.isLipschitzPreorder⟩

/-- Any preorder represented by a Lipschitz Bernoulli multi-utility is $W_1$-continuous. -/
theorem isW1ContinuousPreorder_of_isLipschitzMultiUtility
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop} {𝒰 : Set (X → ℝ)}
    (h𝒰 : IsLipschitzMultiUtility r 𝒰) : IsW1ContinuousPreorder r := by
  rw [isLipschitzMultiUtility_iff] at h𝒰
  obtain ⟨hlip, hrep⟩ := h𝒰
  rw [isW1ContinuousPreorder_iff_seq_closed_w1Dist]
  intro ps qs p q hpsqs htp htq
  rw [hrep p q]
  intro u hu𝒰
  obtain ⟨L, hL⟩ := hlip u hu𝒰
  have hlim_p : Tendsto (fun n ↦ ∫ x, u x ∂(deltaOneMeasure (ps n))) atTop
      (𝓝 (∫ x, u x ∂(deltaOneMeasure p))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL1 : 0 < (L : ℝ) + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htp (ε / ((L : ℝ) + 1)) (div_pos hε hL1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hwn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w1Dist_nonneg _ _)] at hwn
    have hbd := abs_integral_sub_le_mul_w1Dist (ps n) p hL
    have hlt : (L : ℝ) * w1Dist (ps n) p < ε := by
      calc (L : ℝ) * w1Dist (ps n) p
          ≤ ((L : ℝ) + 1) * w1Dist (ps n) p :=
            mul_le_mul_of_nonneg_right (by linarith) (w1Dist_nonneg _ _)
        _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left hwn hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
    exact hbd.trans_lt hlt
  have hlim_q : Tendsto (fun n ↦ ∫ x, u x ∂(deltaOneMeasure (qs n))) atTop
      (𝓝 (∫ x, u x ∂(deltaOneMeasure q))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hL1 : 0 < (L : ℝ) + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htq (ε / ((L : ℝ) + 1)) (div_pos hε hL1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hwn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w1Dist_nonneg _ _)] at hwn
    have hbd := abs_integral_sub_le_mul_w1Dist (qs n) q hL
    have hlt : (L : ℝ) * w1Dist (qs n) q < ε := by
      calc (L : ℝ) * w1Dist (qs n) q
          ≤ ((L : ℝ) + 1) * w1Dist (qs n) q :=
            mul_le_mul_of_nonneg_right (by linarith) (w1Dist_nonneg _ _)
        _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left hwn hL1
        _ = ε := mul_div_cancel₀ ε hL1.ne'
    exact hbd.trans_lt hlt
  exact le_of_tendsto_of_tendsto hlim_q hlim_p
    (Eventually.of_forall fun n ↦ (hrep (ps n) (qs n)).1 (hpsqs n) u hu𝒰)

end Prop4_2

end LipschitzPreorder

/-! ### 2. Section 4.2: Stochastic orders are Lipschitz -/

section StochasticOrders

section LayerCakeHelper

private theorem integral_unit_eq_one_sub_measureReal_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ = 1 - ∫ t in Set.Ioo (0 : ℝ) 1, μ.real {x | f x ≤ t} := by
  have hlayer : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < f x} :=
    lintegral_eq_lintegral_meas_lt μ (.of_forall hf0) hf.aemeasurable
  have hIoo_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < f x}) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, μ {x | t < f x} := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext t
    by_cases ht0 : 0 < t
    · by_cases ht1 : t < 1
      · simp [ht0, ht1]
      · have hnot : ∀ x, ¬ t < f x := fun x ↦ not_lt.2 ((hf1 x).trans (not_lt.1 ht1))
        have hmt : {x | t < f x} = ∅ := eq_empty_iff_forall_notMem.2 hnot
        simp [ht0, ht1, hmt]
    · simp [ht0]
  have hanti : Antitone fun t : ℝ ↦ μ.real {x | t < f x} := fun t₁ t₂ ht ↦
    measureReal_mono fun x hx ↦ lt_of_le_of_lt ht hx
  have hm_meas : Measurable fun t : ℝ ↦ μ {x | t < f x} := by
    have hfun : (fun t : ℝ ↦ μ {x | t < f x}) =
        fun t : ℝ ↦ ENNReal.ofReal (μ.real {x | t < f x}) :=
      funext fun t ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [hfun]
    exact ENNReal.measurable_ofReal.comp hanti.measurable
  have hfin : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ {x | t < f x} < ∞ :=
    .of_forall fun t ↦ measure_lt_top μ _
  have hboch :
      ∫ x, f x ∂μ = ∫ t in Set.Ioo (0 : ℝ) 1, μ.real {x | t < f x} := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable, hlayer,
      hIoo_eq, ← integral_toReal hm_meas.aemeasurable hfin]
    simp_rw [measureReal_def]
  have hcompl (t : ℝ) : μ.real {x | t < f x} = 1 - μ.real {x | f x ≤ t} := by
    have hset : {x | t < f x} = {x | f x ≤ t}ᶜ := by ext x; simp [not_le]
    rw [hset, measureReal_def, measure_compl (measurableSet_le hf measurable_const)
      (measure_ne_top _ _), measure_univ, ENNReal.toReal_sub_of_le (prob_le_one)
      ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  have hmono_le : Monotone fun t : ℝ ↦ μ.real {x | f x ≤ t} := fun t₁ t₂ ht ↦
    measureReal_mono fun x hx ↦ le_trans hx ht
  have hint_le : IntegrableOn (fun t : ℝ ↦ μ.real {x | f x ≤ t}) (Set.Ioo (0 : ℝ) 1) := by
    have hvol : volume (Set.Ioo (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioo]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hvol.ne))
      hmono_le.measurable.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _) |>.trans_eq (by simp [measureReal_def])
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    have hvol : volume (Set.Ioo (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioo]
    exact integrableOn_const (hs := hvol.ne)
  rw [hboch]
  simp_rw [hcompl]
  rw [integral_sub hint_one hint_le, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

private theorem integral_unit_le_of_measure_sublevel_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hsub : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ {x | f x ≤ t} ≤ ν {x | f x ≤ t}) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  rw [integral_unit_eq_one_sub_measureReal_le ν hf hf0 hf1,
    integral_unit_eq_one_sub_measureReal_le μ hf hf0 hf1]
  have hmono_μ : Monotone fun t : ℝ ↦ μ.real {x | f x ≤ t} := fun t₁ t₂ ht ↦
    measureReal_mono fun x hx ↦ le_trans hx ht
  have hmono_ν : Monotone fun t : ℝ ↦ ν.real {x | f x ≤ t} := fun t₁ t₂ ht ↦
    measureReal_mono fun x hx ↦ le_trans hx ht
  have hvol : volume (Set.Ioo (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioo]
  have hint_μ : IntegrableOn (fun t : ℝ ↦ μ.real {x | f x ≤ t}) (Set.Ioo (0 : ℝ) 1) :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hvol.ne))
      hmono_μ.measurable.aestronglyMeasurable (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) |>.trans_eq (by simp [measureReal_def]))
  have hint_ν : IntegrableOn (fun t : ℝ ↦ ν.real {x | f x ≤ t}) (Set.Ioo (0 : ℝ) 1) :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hvol.ne))
      hmono_ν.measurable.aestronglyMeasurable (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _) |>.trans_eq (by simp [measureReal_def]))
  have hle : ∫ t in Set.Ioo (0 : ℝ) 1, μ.real {x | f x ≤ t} ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, ν.real {x | f x ≤ t} :=
    setIntegral_mono_on hint_μ hint_ν measurableSet_Ioo fun t ht ↦
      ENNReal.toReal_mono (measure_ne_top ν _) (hsub t ht)
  linarith

private theorem abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

private theorem abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

end LayerCakeHelper

section UnivariateStochasticOrder

/-- First-order (univariate) stochastic dominance on `TauCeti.WassersteinSpace 1 ℝ`:
`p ≽_st q` iff `p((-∞, a]) ≤ q((-∞, a])` for all `a : ℝ`. -/
def univariateStochDom (p q : TauCeti.WassersteinSpace 1 ℝ) : Prop :=
  ∀ a : ℝ, (deltaOneMeasure p) (Set.Iic a) ≤ (deltaOneMeasure q) (Set.Iic a)

theorem univariateStochDom_def (p q : TauCeti.WassersteinSpace 1 ℝ) :
    univariateStochDom p q =
      (∀ a : ℝ, (deltaOneMeasure p) (Set.Iic a) ≤ (deltaOneMeasure q) (Set.Iic a)) := by
  rw [univariateStochDom]

@[simp]
theorem univariateStochDom_iff (p q : TauCeti.WassersteinSpace 1 ℝ) :
    univariateStochDom p q ↔
      ∀ a : ℝ, (deltaOneMeasure p) (Set.Iic a) ≤ (deltaOneMeasure q) (Set.Iic a) := by
  rw [univariateStochDom]

theorem univariateStochDom_refl (p : TauCeti.WassersteinSpace 1 ℝ) : univariateStochDom p p :=
  fun _ ↦ le_rfl

theorem univariateStochDom_trans {p q r : TauCeti.WassersteinSpace 1 ℝ}
    (hpq : univariateStochDom p q) (hqr : univariateStochDom q r) : univariateStochDom p r :=
  fun a ↦ le_trans (hpq a) (hqr a)

theorem univariateStochDom_antisymm {p q : TauCeti.WassersteinSpace 1 ℝ}
    (hpq : univariateStochDom p q) (hqp : univariateStochDom q p) : p = q := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.ext_of_Iic (deltaOneMeasure p) (deltaOneMeasure q) fun a ↦
    le_antisymm (hpq a) (hqp a)

/-- `univariateStochDom` is a preorder on `TauCeti.WassersteinSpace 1 ℝ`. -/
theorem univariateStochDom_isPreorder :
    IsPreorder (TauCeti.WassersteinSpace 1 ℝ) univariateStochDom where
  refl := univariateStochDom_refl
  trans _ _ _ := univariateStochDom_trans

/-- `univariateStochDom` is a partial order on `TauCeti.WassersteinSpace 1 ℝ`. -/
theorem univariateStochDom_isPartialOrder :
    IsPartialOrder (TauCeti.WassersteinSpace 1 ℝ) univariateStochDom where
  refl := univariateStochDom_refl
  trans _ _ _ := univariateStochDom_trans
  antisymm _ _ := univariateStochDom_antisymm

/-- Piecewise-linear Lipschitz ramp utility `0` on `(-∞, a]`, `1` on `[a + 1/(n+1), ∞)`,
and linear on `[a, a + 1/(n+1)]`. -/
def rampUtility (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 (((n : ℝ) + 1) * (x - a)))

theorem rampUtility_def (a : ℝ) (n : ℕ) (x : ℝ) :
    rampUtility a n x = min 1 (max 0 (((n : ℝ) + 1) * (x - a))) := by
  rw [rampUtility]

@[simp]
theorem rampUtility_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    rampUtility a n x = min 1 (max 0 (((n : ℝ) + 1) * (x - a))) := by
  rw [rampUtility]

theorem rampUtility_nonneg (a : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ rampUtility a n x :=
  le_min zero_le_one (le_max_left _ _)

theorem rampUtility_le_one (a : ℝ) (n : ℕ) (x : ℝ) : rampUtility a n x ≤ 1 :=
  min_le_left _ _

/-- `rampUtility a n` is `(n + 1)`-Lipschitz. -/
theorem lipschitzWith_rampUtility (a : ℝ) (n : ℕ) :
    LipschitzWith (n + 1 : ℕ) (rampUtility a n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
  have h1 : |min 1 (max 0 (((n : ℝ) + 1) * (x - a))) -
      min 1 (max 0 (((n : ℝ) + 1) * (y - a)))| ≤
      |max 0 (((n : ℝ) + 1) * (x - a)) - max 0 (((n : ℝ) + 1) * (y - a))| := by
    rw [min_comm 1, min_comm 1]
    exact abs_min_sub_min_le _ _ _
  have h2 : |max 0 (((n : ℝ) + 1) * (x - a)) - max 0 (((n : ℝ) + 1) * (y - a))| ≤
      |((n : ℝ) + 1) * (x - a) - ((n : ℝ) + 1) * (y - a)| :=
    abs_max_sub_max_le _ _ _
  have h3 : |((n : ℝ) + 1) * (x - a) - ((n : ℝ) + 1) * (y - a)| =
      ((n : ℝ) + 1) * dist x y := by
    rw [← mul_sub, show (x - a) - (y - a) = x - y by ring, abs_mul,
      abs_of_pos (by positivity), Real.dist_eq]
  exact (h1.trans h2).trans_eq h3

theorem sublevel_rampUtility_eq (a : ℝ) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    {x : ℝ | rampUtility a n x ≤ t} = Set.Iic (a + t / ((n : ℝ) + 1)) := by
  ext x
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Set.mem_ofPred_eq, rampUtility_apply, min_le_iff, max_le_iff, mem_Iic]
  constructor
  · rintro (h | ⟨_, hx⟩)
    · exact absurd h (not_le_of_gt ht1)
    · rw [← sub_le_iff_le_add']
      exact (le_div_iff₀' hn).2 hx
  · intro hx
    refine Or.inr ⟨ht0, ?_⟩
    rw [← sub_le_iff_le_add'] at hx
    exact (le_div_iff₀' hn).1 hx

/-- Layer-cake identity for the expected value of `rampUtility a n`. -/
theorem integral_rampUtility_eq (p : TauCeti.WassersteinSpace 1 ℝ) (a : ℝ) (n : ℕ) :
    ∫ x, rampUtility a n x ∂(deltaOneMeasure p) =
      1 - ∫ t in Set.Ioo (0 : ℝ) 1,
        (deltaOneMeasure p).real (Set.Iic (a + t / ((n : ℝ) + 1))) := by
  have hm : Measurable (rampUtility a n) := (lipschitzWith_rampUtility a n).continuous.measurable
  rw [integral_unit_eq_one_sub_measureReal_le (deltaOneMeasure p) hm
    (rampUtility_nonneg a n) (rampUtility_le_one a n)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [sublevel_rampUtility_eq a n ht.1.le ht.2]

/-- Characterization of univariate stochastic dominance via `rampUtility`. -/
theorem univariateStochDom_iff_forall_rampUtility (p q : TauCeti.WassersteinSpace 1 ℝ) :
    univariateStochDom p q ↔
      ∀ (a : ℝ) (n : ℕ),
        ∫ x, rampUtility a n x ∂(deltaOneMeasure p) ≥
          ∫ x, rampUtility a n x ∂(deltaOneMeasure q) := by
  constructor
  · intro hpq a n
    refine integral_unit_le_of_measure_sublevel_le
      (lipschitzWith_rampUtility a n).continuous.measurable
      (rampUtility_nonneg a n) (rampUtility_le_one a n) fun t ht ↦ ?_
    rw [sublevel_rampUtility_eq a n ht.1.le ht.2]
    exact hpq _
  · intro hint a
    let g : ℝ → ℝ := (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))
    have hlim (x : ℝ) : Tendsto (fun n : ℕ ↦ rampUtility a n x) atTop (𝓝 (g x)) := by
      by_cases hx : a < x
      · have hxa : 0 < x - a := sub_pos.2 hx
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
        have hev : ∀ᶠ n : ℕ in atTop, rampUtility a n x = 1 :=
          eventually_atTop.2 ⟨N, fun n hn ↦ by
            have hle : 1 ≤ ((n : ℝ) + 1) * (x - a) := by
              have h1 : 1 / (x - a) < (n : ℝ) + 1 :=
                lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
              exact ((div_lt_iff₀ hxa).1 h1).le
            simp [rampUtility_apply, le_trans zero_le_one hle, hle]⟩
        have hgx : g x = 1 := indicator_of_mem (mem_Ioi.2 hx) _
        rw [hgx]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hxle : x - a ≤ 0 := sub_nonpos.2 (not_lt.1 hx)
        have hconst (n : ℕ) : rampUtility a n x = 0 := by
          have h0 : ((n : ℝ) + 1) * (x - a) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hxle
          simp [rampUtility_apply, h0]
        have hgx : g x = 0 := indicator_of_notMem (mt mem_Ioi.1 hx) _
        rw [hgx]
        simp_rw [hconst]
        exact tendsto_const_nhds
    have hmeas (n : ℕ) : AEStronglyMeasurable (rampUtility a n) (deltaOneMeasure p) :=
      (lipschitzWith_rampUtility a n).continuous.aestronglyMeasurable
    have hmeas_q (n : ℕ) : AEStronglyMeasurable (rampUtility a n) (deltaOneMeasure q) :=
      (lipschitzWith_rampUtility a n).continuous.aestronglyMeasurable
    have hbd (r : TauCeti.WassersteinSpace 1 ℝ) (n : ℕ) :
        ∀ᵐ x ∂(deltaOneMeasure r), ‖rampUtility a n x‖ ≤ (1 : ℝ) :=
      .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rampUtility_nonneg a n x)]
        exact rampUtility_le_one a n x
    have htp : Tendsto (fun n ↦ ∫ x, rampUtility a n x ∂(deltaOneMeasure p)) atTop
        (𝓝 (∫ x, g x ∂(deltaOneMeasure p))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hmeas (integrable_const 1)
        (hbd p) (.of_forall hlim)
    have htq : Tendsto (fun n ↦ ∫ x, rampUtility a n x ∂(deltaOneMeasure q)) atTop
        (𝓝 (∫ x, g x ∂(deltaOneMeasure q))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hmeas_q (integrable_const 1)
        (hbd q) (.of_forall hlim)
    have hge : ∫ x, g x ∂(deltaOneMeasure q) ≤ ∫ x, g x ∂(deltaOneMeasure p) :=
      le_of_tendsto_of_tendsto htq htp (Eventually.of_forall fun n ↦ hint a n)
    have hg_eval (r : TauCeti.WassersteinSpace 1 ℝ) :
        ∫ x, g x ∂(deltaOneMeasure r) = 1 - (deltaOneMeasure r).real (Set.Iic a) := by
      have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by ext x; simp
      rw [show g = (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) from rfl,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        hcompl, measureReal_def, measure_compl measurableSet_Iic (measure_ne_top _ _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one, measureReal_def]
    rw [hg_eval p, hg_eval q] at hge
    have hreal : (deltaOneMeasure p).real (Set.Iic a) ≤ (deltaOneMeasure q).real (Set.Iic a) := by
      linarith
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

/-- The family of Lipschitz ramp utilities `{rampUtility a n | a : ℝ, n : ℕ}`. -/
def rampUtilityFamily : Set (ℝ → ℝ) :=
  {u : ℝ → ℝ | ∃ (a : ℝ) (n : ℕ), u = rampUtility a n}

theorem rampUtilityFamily_def :
    rampUtilityFamily = {u : ℝ → ℝ | ∃ (a : ℝ) (n : ℕ), u = rampUtility a n} := by
  rw [rampUtilityFamily]

@[simp]
theorem mem_rampUtilityFamily_iff (u : ℝ → ℝ) :
    u ∈ rampUtilityFamily ↔ ∃ (a : ℝ) (n : ℕ), u = rampUtility a n := by
  rw [rampUtilityFamily]
  rfl

theorem isLipschitzMultiUtility_rampUtilityFamily :
    IsLipschitzMultiUtility univariateStochDom rampUtilityFamily := by
  rw [isLipschitzMultiUtility_iff]
  refine ⟨?_, fun p q ↦ ?_⟩
  · rintro _ ⟨a, n, rfl⟩
    exact ⟨((n + 1 : ℕ) : ℝ≥0), lipschitzWith_rampUtility a n⟩
  · rw [univariateStochDom_iff_forall_rampUtility]
    constructor
    · intro h u hu
      rcases hu with ⟨a, n, rfl⟩
      exact h a n
    · intro h a n
      exact h _ ⟨a, n, rfl⟩

/-- Univariate stochastic dominance is affine on `TauCeti.WassersteinSpace 1 ℝ`. -/
theorem isAffinePreorder_univariateStochDom : IsAffinePreorder univariateStochDom :=
  (liputilities isLipschitzMultiUtility_rampUtilityFamily).2.1

/-- Univariate stochastic dominance is Lipschitz on `TauCeti.WassersteinSpace 1 ℝ`. -/
theorem isLipschitzPreorder_univariateStochDom : IsLipschitzPreorder univariateStochDom :=
  (liputilities isLipschitzMultiUtility_rampUtilityFamily).2.2

end UnivariateStochasticOrder

section GroupStochasticOrder

/-- Stochastic dominance induced by a partial order on a metric space: `p ≽_st q` iff
`p(S) ≤ q(S)` for every closed lower subset `S`. -/
def groupStochDom {X : Type*} [PartialOrder X] [MetricSpace X] [MeasurableSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) : Prop :=
  ∀ S : Set X, IsClosed S → IsLowerSet S → (deltaOneMeasure p) S ≤ (deltaOneMeasure q) S

theorem groupStochDom_def {X : Type*} [PartialOrder X] [MetricSpace X] [MeasurableSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) :
    groupStochDom p q =
      (∀ S : Set X, IsClosed S → IsLowerSet S →
        (deltaOneMeasure p) S ≤ (deltaOneMeasure q) S) := by
  rw [groupStochDom]

@[simp]
theorem groupStochDom_iff {X : Type*} [PartialOrder X] [MetricSpace X] [MeasurableSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) :
    groupStochDom p q ↔
      ∀ S : Set X, IsClosed S → IsLowerSet S →
        (deltaOneMeasure p) S ≤ (deltaOneMeasure q) S := by
  rw [groupStochDom]

theorem groupStochDom_refl {X : Type*} [PartialOrder X] [MetricSpace X] [MeasurableSpace X]
    (p : TauCeti.WassersteinSpace 1 X) : groupStochDom p p :=
  fun _ _ _ ↦ le_rfl

theorem groupStochDom_trans {X : Type*} [PartialOrder X] [MetricSpace X] [MeasurableSpace X]
    {p q r : TauCeti.WassersteinSpace 1 X}
    (hpq : groupStochDom p q) (hqr : groupStochDom q r) : groupStochDom p r :=
  fun S hSc hSl ↦ le_trans (hpq S hSc hSl) (hqr S hSc hSl)

/-- `groupStochDom` is a preorder on `TauCeti.WassersteinSpace 1 X`. -/
theorem groupStochDom_isPreorder {X : Type*} [PartialOrder X] [MetricSpace X]
    [MeasurableSpace X] : IsPreorder (TauCeti.WassersteinSpace 1 X) groupStochDom where
  refl := groupStochDom_refl
  trans _ _ _ := groupStochDom_trans

/-- On an ordered abelian group with a translation-invariant metric, the distance function
`x ↦ Metric.infDist x S` to any lower set `S` is monotone. -/
theorem monotone_infDist_of_isLowerSet {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y)
    {S : Set X} (hS : IsLowerSet S) : Monotone (fun x : X ↦ Metric.infDist x S) := by
  intro y x hyx
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [Metric.infDist_empty]
  · refine (Metric.le_infDist hSne).2 fun z hz ↦ ?_
    have hzx : z - x + y ≤ z := by
      have h1 : y + (z - x) ≤ x + (z - x) := add_le_add_left hyx (z - x)
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
    have hmem : z - x + y ∈ S := hS hzx hz
    have hdist_eq : dist y (z - x + y) = dist x z := by
      have h := hdist (x - y) y (z - x + y)
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h.symm
    exact hdist_eq ▸ Metric.infDist_le_dist_of_mem hmem

/-- Lipschitz distance-cutoff utility `min (((n : ℝ) + 1) * infDist x S) 1`. -/
def lowerDistUtility {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) (x : X) : ℝ :=
  min (((n : ℝ) + 1) * Metric.infDist x S) 1

theorem lowerDistUtility_def {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) (x : X) :
    lowerDistUtility S n x = min (((n : ℝ) + 1) * Metric.infDist x S) 1 := by
  rw [lowerDistUtility]

@[simp]
theorem lowerDistUtility_apply {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) (x : X) :
    lowerDistUtility S n x = min (((n : ℝ) + 1) * Metric.infDist x S) 1 := by
  rw [lowerDistUtility]

theorem lowerDistUtility_nonneg {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) (x : X) :
    0 ≤ lowerDistUtility S n x :=
  le_min (mul_nonneg (by positivity) Metric.infDist_nonneg) zero_le_one

theorem lowerDistUtility_le_one {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) (x : X) :
    lowerDistUtility S n x ≤ 1 :=
  min_le_right _ _

/-- `lowerDistUtility S n` is `(n + 1)`-Lipschitz. -/
theorem lipschitzWith_lowerDistUtility {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ) :
    LipschitzWith (n + 1 : ℕ) (lowerDistUtility S n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
  have h1 : |min (((n : ℝ) + 1) * Metric.infDist x S) 1 -
      min (((n : ℝ) + 1) * Metric.infDist y S) 1| ≤
      |((n : ℝ) + 1) * Metric.infDist x S - ((n : ℝ) + 1) * Metric.infDist y S| :=
    abs_min_sub_min_le _ _ _
  have hdist := (Metric.lipschitz_infDist_pt S).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
  have h2 : |((n : ℝ) + 1) * Metric.infDist x S - ((n : ℝ) + 1) * Metric.infDist y S| =
      ((n : ℝ) + 1) * |Metric.infDist x S - Metric.infDist y S| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hdist (by positivity))

theorem monotone_lowerDistUtility {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y)
    {S : Set X} (hS : IsLowerSet S) (n : ℕ) : Monotone (lowerDistUtility S n) := by
  intro y x hyx
  have hinf := monotone_infDist_of_isLowerSet hdist hS hyx
  exact min_le_min (mul_le_mul_of_nonneg_left hinf (by positivity)) le_rfl

theorem sublevel_lowerDistUtility_eq {X : Type*} [MetricSpace X] (S : Set X) (n : ℕ)
    {t : ℝ} (ht1 : t < 1) :
    {x : X | lowerDistUtility S n x ≤ t} = {x : X | Metric.infDist x S ≤ t / ((n : ℝ) + 1)} := by
  ext x
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Set.mem_ofPred_eq, lowerDistUtility_apply, min_le_iff]
  constructor
  · rintro (h | h)
    · exact (le_div_iff₀' hn).2 h
    · exact absurd h (not_le_of_gt ht1)
  · intro h
    exact Or.inl ((le_div_iff₀' hn).1 h)

theorem isClosed_sublevel_lowerDistUtility {X : Type*} [MetricSpace X]
    (S : Set X) (n : ℕ) (t : ℝ) : IsClosed {x : X | lowerDistUtility S n x ≤ t} :=
  isClosed_Iic.preimage (lipschitzWith_lowerDistUtility S n).continuous

theorem isLowerSet_sublevel_lowerDistUtility {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y)
    {S : Set X} (hS : IsLowerSet S) (n : ℕ) (t : ℝ) :
    IsLowerSet {x : X | lowerDistUtility S n x ≤ t} := by
  intro x y hyx hx
  exact (monotone_lowerDistUtility hdist hS n hyx).trans hx

/-- Layer-cake identity for `lowerDistUtility S n`. -/
theorem integral_lowerDistUtility_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : TauCeti.WassersteinSpace 1 X) (S : Set X) (n : ℕ) :
    ∫ x, lowerDistUtility S n x ∂(deltaOneMeasure p) =
      1 - ∫ t in Set.Ioo (0 : ℝ) 1,
        (deltaOneMeasure p).real {x | lowerDistUtility S n x ≤ t} :=
  integral_unit_eq_one_sub_measureReal_le (deltaOneMeasure p)
    (lipschitzWith_lowerDistUtility S n).continuous.measurable
    (lowerDistUtility_nonneg S n) (lowerDistUtility_le_one S n)

/-- Characterization of ordered-group stochastic dominance via Lipschitz distance cutoffs
`lowerDistUtility`, proved via layer-cake integration on `[0, 1]` and dominated convergence. -/
theorem groupStochDom_iff_forall_lowerDistUtility {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y)
    (p q : TauCeti.WassersteinSpace 1 X) :
    groupStochDom p q ↔
      ∀ S : Set X, IsClosed S → IsLowerSet S → ∀ n : ℕ,
        ∫ x, lowerDistUtility S n x ∂(deltaOneMeasure p) ≥
          ∫ x, lowerDistUtility S n x ∂(deltaOneMeasure q) := by
  constructor
  · intro hpq S _ hSl n
    refine integral_unit_le_of_measure_sublevel_le
      (lipschitzWith_lowerDistUtility S n).continuous.measurable
      (lowerDistUtility_nonneg S n) (lowerDistUtility_le_one S n) fun t _ ↦ ?_
    exact hpq {x | lowerDistUtility S n x ≤ t}
      (isClosed_sublevel_lowerDistUtility S n t)
      (isLowerSet_sublevel_lowerDistUtility hdist hSl n t)
  · intro hint S hSc hSl
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · let g : X → ℝ := Sᶜ.indicator (fun _ ↦ (1 : ℝ))
      have hlim (x : X) : Tendsto (fun n : ℕ ↦ lowerDistUtility S n x) atTop (𝓝 (g x)) := by
        by_cases hx : x ∈ S
        · have h0 : Metric.infDist x S = 0 := Metric.infDist_zero_of_mem hx
          have hgx : g x = 0 := by simp [g, hx]
          rw [hgx]
          simp only [lowerDistUtility_apply, h0, mul_zero, min_eq_left zero_le_one]
          exact tendsto_const_nhds
        · have hpos : 0 < Metric.infDist x S :=
            lt_of_le_of_ne Metric.infDist_nonneg
              (Ne.symm ((hSc.mem_iff_infDist_zero hSne).not.1 hx))
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x S)
          have hev : ∀ᶠ n : ℕ in atTop, lowerDistUtility S n x = 1 :=
            eventually_atTop.2 ⟨N, fun n hn ↦ by
              have hle : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x S := by
                have h1 : 1 / Metric.infDist x S < (n : ℝ) + 1 :=
                  lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
                exact ((div_lt_iff₀ hpos).1 h1).le
              simp [lowerDistUtility_apply, hle]⟩
          have hgx : g x = 1 := by simp [g, hx]
          rw [hgx]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hmeas (n : ℕ) : AEStronglyMeasurable (lowerDistUtility S n) (deltaOneMeasure p) :=
        (lipschitzWith_lowerDistUtility S n).continuous.aestronglyMeasurable
      have hmeas_q (n : ℕ) : AEStronglyMeasurable (lowerDistUtility S n) (deltaOneMeasure q) :=
        (lipschitzWith_lowerDistUtility S n).continuous.aestronglyMeasurable
      have hbd (r : TauCeti.WassersteinSpace 1 X) (n : ℕ) :
          ∀ᵐ x ∂(deltaOneMeasure r), ‖lowerDistUtility S n x‖ ≤ (1 : ℝ) :=
        .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lowerDistUtility_nonneg S n x)]
          exact lowerDistUtility_le_one S n x
      have htp : Tendsto (fun n ↦ ∫ x, lowerDistUtility S n x ∂(deltaOneMeasure p)) atTop
          (𝓝 (∫ x, g x ∂(deltaOneMeasure p))) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hmeas (integrable_const 1)
          (hbd p) (.of_forall hlim)
      have htq : Tendsto (fun n ↦ ∫ x, lowerDistUtility S n x ∂(deltaOneMeasure q)) atTop
          (𝓝 (∫ x, g x ∂(deltaOneMeasure q))) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hmeas_q (integrable_const 1)
          (hbd q) (.of_forall hlim)
      have hge : ∫ x, g x ∂(deltaOneMeasure q) ≤ ∫ x, g x ∂(deltaOneMeasure p) :=
        le_of_tendsto_of_tendsto htq htp (Eventually.of_forall fun n ↦ hint S hSc hSl n)
      have hg_eval (r : TauCeti.WassersteinSpace 1 X) :
          ∫ x, g x ∂(deltaOneMeasure r) = 1 - (deltaOneMeasure r).real S := by
        rw [show g = Sᶜ.indicator (fun _ ↦ (1 : ℝ)) from rfl,
          integral_indicator hSc.isOpen_compl.measurableSet, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, measure_compl hSc.measurableSet (measure_ne_top _ _),
          measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one, measureReal_def]
      rw [hg_eval p, hg_eval q] at hge
      have hreal : (deltaOneMeasure p).real S ≤ (deltaOneMeasure q).real S := by linarith
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

/-- The family of Lipschitz distance-cutoff utilities `{lowerDistUtility S n}` over all closed
lower subsets `S` and `n : ℕ`. -/
def lowerDistFamily (X : Type*) [PartialOrder X] [MetricSpace X] : Set (X → ℝ) :=
  {u : X → ℝ | ∃ (S : Set X) (n : ℕ), IsClosed S ∧ IsLowerSet S ∧ u = lowerDistUtility S n}

theorem lowerDistFamily_def (X : Type*) [PartialOrder X] [MetricSpace X] :
    lowerDistFamily X =
      {u : X → ℝ | ∃ (S : Set X) (n : ℕ),
        IsClosed S ∧ IsLowerSet S ∧ u = lowerDistUtility S n} := by
  rw [lowerDistFamily]

@[simp]
theorem mem_lowerDistFamily_iff {X : Type*} [PartialOrder X] [MetricSpace X] (u : X → ℝ) :
    u ∈ lowerDistFamily X ↔
      ∃ (S : Set X) (n : ℕ), IsClosed S ∧ IsLowerSet S ∧ u = lowerDistUtility S n := by
  rw [lowerDistFamily]
  rfl

theorem isLipschitzMultiUtility_lowerDistFamily {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y) :
    IsLipschitzMultiUtility (groupStochDom (X := X)) (lowerDistFamily X) := by
  rw [isLipschitzMultiUtility_iff]
  refine ⟨?_, fun p q ↦ ?_⟩
  · rintro _ ⟨S, n, -, -, rfl⟩
    exact ⟨((n + 1 : ℕ) : ℝ≥0), lipschitzWith_lowerDistUtility S n⟩
  · rw [groupStochDom_iff_forall_lowerDistUtility hdist]
    constructor
    · intro h u hu
      rcases hu with ⟨S, n, hSc, hSl, rfl⟩
      exact h S hSc hSl n
    · intro h S hSc hSl n
      exact h _ ⟨S, n, hSc, hSl, rfl⟩

/-- Ordered-group stochastic dominance is affine on `TauCeti.WassersteinSpace 1 X`. -/
theorem isAffinePreorder_groupStochDom {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y) :
    IsAffinePreorder (groupStochDom (X := X)) :=
  (isLipschitzMultiUtility_lowerDistFamily hdist).isAffinePreorder

/-- Ordered-group stochastic dominance is Lipschitz on `TauCeti.WassersteinSpace 1 X`. -/
theorem isLipschitzPreorder_groupStochDom {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (hdist : ∀ z x y : X, dist (x + z) (y + z) = dist x y) :
    IsLipschitzPreorder (groupStochDom (X := X)) :=
  (isLipschitzMultiUtility_lowerDistFamily hdist).isLipschitzPreorder

end GroupStochasticOrder

end StochasticOrders

/-! ### 3. Section 4.3: Main Lemma, Main Theorem, and Corollary -/

section MainTheorem

section Cone

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Positive cone in `KRSpace X` generated by pairs `(p, q)` satisfying `r p q`. -/
def coneOfPreorder (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    Set (KRSpace X) :=
  {μ : KRSpace X | ∃ (α : ℝ), 0 ≤ α ∧ ∃ p q, r p q ∧ μ = α • pDiffKR p q}

theorem coneOfPreorder_def
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) :
    coneOfPreorder r =
      {μ : KRSpace X | ∃ (α : ℝ), 0 ≤ α ∧ ∃ p q, r p q ∧ μ = α • pDiffKR p q} := by
  rw [coneOfPreorder]

@[simp]
theorem mem_coneOfPreorder_iff
    (r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop) (μ : KRSpace X) :
    μ ∈ coneOfPreorder r ↔ ∃ (α : ℝ), 0 ≤ α ∧ ∃ p q, r p q ∧ μ = α • pDiffKR p q := by
  rw [coneOfPreorder]
  rfl

private theorem pDiffKR_mix (p₁ p₂ q₁ q₂ : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pDiffKR (mix p₁ p₂ ht0 ht1) (mix q₁ q₂ ht0 ht1) =
      (1 - t) • pDiffKR p₁ q₁ + t • pDiffKR p₂ q₂ := by
  apply KRSpace.toSignedMeasure_injective
  ext s hs
  simp only [toSignedMeasure_pDiffKR, toSignedMeasure_add, toSignedMeasure_smul,
    sub_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable hs]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hmix_real (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
      (deltaOneMeasure (mix m₁ m₂ ht0 ht1)).real s =
        (1 - t) * (deltaOneMeasure m₁).real s + t * (deltaOneMeasure m₂).real s := by
    rw [measureReal_def, deltaOneMeasure_mix, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t,
      ENNReal.toReal_ofReal ht0, measureReal_def, measureReal_def]
  rw [hmix_real p₁ p₂, hmix_real q₁ q₂]
  ring

theorem zero_mem_coneOfPreorder [Nonempty X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) :
    (0 : KRSpace X) ∈ coneOfPreorder r := by
  obtain ⟨e⟩ := ‹Nonempty X›
  exact ⟨0, le_rfl, diracDeltaOne e, diracDeltaOne e, hpre.refl _, by simp⟩

theorem smul_mem_coneOfPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {c : ℝ} (hc : 0 ≤ c) {μ : KRSpace X} (hμ : μ ∈ coneOfPreorder r) :
    c • μ ∈ coneOfPreorder r := by
  rw [mem_coneOfPreorder_iff] at hμ ⊢
  obtain ⟨α, hα, p, q, hpq, rfl⟩ := hμ
  exact ⟨c * α, mul_nonneg hc hα, p, q, hpq, by rw [smul_smul]⟩

theorem pDiffKR_mem_coneOfPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    {p q : TauCeti.WassersteinSpace 1 X} (hpq : r p q) :
    pDiffKR p q ∈ coneOfPreorder r :=
  ⟨1, zero_le_one, p, q, hpq, by simp⟩

theorem add_mem_coneOfPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hwa : IsWeaklyAffine r)
    {μ₁ μ₂ : KRSpace X} (h₁ : μ₁ ∈ coneOfPreorder r) (h₂ : μ₂ ∈ coneOfPreorder r) :
    μ₁ + μ₂ ∈ coneOfPreorder r := by
  rw [mem_coneOfPreorder_iff] at h₁ h₂
  obtain ⟨α₁, hα₁, p₁, q₁, hp₁q₁, rfl⟩ := h₁
  obtain ⟨α₂, hα₂, p₂, q₂, hp₂q₂, rfl⟩ := h₂
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
  · rw [zero_smul, zero_add]
    exact ⟨α₂, hα₂, p₂, q₂, hp₂q₂, rfl⟩
  rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
  · rw [zero_smul, add_zero]
    exact ⟨α₁, hα₁, p₁, q₁, hp₁q₁, rfl⟩
  have hα_pos : 0 < α₁ + α₂ := add_pos hα₁_pos hα₂_pos
  set t : ℝ := α₂ / (α₁ + α₂)
  have ht0 : 0 ≤ t := div_nonneg hα₂ hα_pos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hα_pos.le
  have h1t : 1 - t = α₁ / (α₁ + α₂) := by dsimp [t]; field_simp [hα_pos.ne']; ring
  have hmix : r (mix p₁ p₂ ht0 ht1) (mix q₁ q₂ ht0 ht1) :=
    hwa.mix_both hpre ht0 ht1 hp₁q₁ hp₂q₂
  refine ⟨α₁ + α₂, hα_pos.le, mix p₁ p₂ ht0 ht1, mix q₁ q₂ ht0 ht1, hmix, ?_⟩
  rw [pDiffKR_mix, smul_add, smul_smul, smul_smul, h1t]
  have ha1 : (α₁ + α₂) * (α₁ / (α₁ + α₂)) = α₁ := mul_div_cancel₀ α₁ hα_pos.ne'
  have ha2 : (α₁ + α₂) * t = α₂ := by dsimp [t]; exact mul_div_cancel₀ α₂ hα_pos.ne'
  rw [ha1, ha2]

/-- Convexity of `coneOfPreorder r` for any weakly affine preorder `r`. -/
theorem convex_coneOfPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (hwa : IsWeaklyAffine r) :
    Convex ℝ (coneOfPreorder r) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb _
  exact add_mem_coneOfPreorder hpre hwa
    (smul_mem_coneOfPreorder ha h₁) (smul_mem_coneOfPreorder hb h₂)

/-- Membership `pDiffKR p q ∈ coneOfPreorder r` characterizes `r p q` when `r` is an affine
preorder. -/
theorem pDiffKR_mem_coneOfPreorder_iff
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (haff : IsAffinePreorder r)
    (p q : TauCeti.WassersteinSpace 1 X) :
    r p q ↔ pDiffKR p q ∈ coneOfPreorder r := by
  refine ⟨pDiffKR_mem_coneOfPreorder, ?_⟩
  rintro ⟨α, hα, p', q', hp'q', heq⟩
  set t : ℝ := α / (α + 1)
  have hα1 : 0 < α + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg hα hα1.le
  have ht1 : t < 1 := (div_lt_one hα1).2 (by linarith)
  have h1t : 1 - t = 1 / (α + 1) := by dsimp [t]; field_simp [hα1.ne']; ring
  have hmix_eq : mix p q' ht0 ht1.le = mix q p' ht0 ht1.le := by
    ext : 1
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have hdiff := congrArg (fun μ : KRSpace X ↦ μ.toSignedMeasure s) heq
    simp only [toSignedMeasure_pDiffKR, toSignedMeasure_smul, sub_apply, smul_apply,
      smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs] at hdiff
    have hmix_eval (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
        (deltaOneMeasure (mix m₁ m₂ ht0 ht1.le)) s =
          ENNReal.ofReal (1 - t) * (deltaOneMeasure m₁) s +
            ENNReal.ofReal t * (deltaOneMeasure m₂) s := by
      simp [deltaOneMeasure_mix]
    change (deltaOneMeasure (mix p q' ht0 ht1.le)) s =
      (deltaOneMeasure (mix q p' ht0 ht1.le)) s
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    have hreal_mix (m₁ m₂ : TauCeti.WassersteinSpace 1 X) :
        ((deltaOneMeasure (mix m₁ m₂ ht0 ht1.le)) s).toReal =
          (1 - t) * (deltaOneMeasure m₁).real s + t * (deltaOneMeasure m₂).real s := by
      rw [hmix_eval, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ht1.le),
        ENNReal.toReal_ofReal ht0, measureReal_def, measureReal_def]
    rw [hreal_mix, hreal_mix]
    have hαt : (1 - t) * α = t := by
      rw [h1t]; dsimp [t]; field_simp [hα1.ne']
    have hscaled :
        (1 - t) * ((deltaOneMeasure p).real s - (deltaOneMeasure q).real s) =
          t * ((deltaOneMeasure p').real s - (deltaOneMeasure q').real s) := by
      rw [hdiff, ← mul_assoc, hαt]
    linarith
  have hleft := haff.isWeaklyAffine.mix_left hpre (p := p') (q := q') (z := p) ht0 ht1.le hp'q'
  rw [hmix_eq] at hleft
  exact ((isAffinePreorder_iff r).1 haff p q p' ht0 ht1).2 hleft

end Cone

section MainResults

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] in
private theorem exists_pos_smul_pDiffKR_of_ne_zero {μ : KRSpace X} (hμ : μ ≠ 0) :
    ∃ (α : ℝ) (p q : WassersteinSpace 1 X), 0 < α ∧ μ = α • pDiffKR p q := by
  obtain ⟨α, p, q, hα, heq⟩ := (eq_zero_or_exists_nonneg_smul_pDiffKR μ).resolve_left hμ
  refine ⟨α, p, q, lt_of_le_of_ne hα ?_, heq⟩
  rintro rfl
  exact hμ (by simpa using heq)

/-- Closedness of `coneOfPreorder r` for any Lipschitz affine preorder `r`. -/
theorem isClosed_coneOfPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (haff : IsAffinePreorder r) (hlip : IsLipschitzPreorder r) :
    IsClosed (coneOfPreorder r) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have hC : coneOfPreorder r = ∅ := by
      ext μ
      simp only [mem_coneOfPreorder_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro _ _ p
      exact (nonempty_of_isProbabilityMeasure (deltaOneMeasure p)).elim isEmptyElim
    rw [hC]
    exact isClosed_empty
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro σ hσ_not
    have h0_mem : (0 : KRSpace X) ∈ coneOfPreorder r := zero_mem_coneOfPreorder hpre
    have hσ_ne : σ ≠ 0 := by rintro rfl; exact hσ_not h0_mem
    obtain ⟨α, q, p, hα_pos, hσ_eq⟩ := exists_pos_smul_pDiffKR_of_ne_zero hσ_ne
    have hnqp : ¬ r q p := fun hqp ↦
      hσ_not ⟨α, hα_pos.le, q, p, hqp, hσ_eq⟩
    obtain ⟨K, hK_pos, hK⟩ := hlip p q hnqp
    have hclaim : ∀ (μ : KRSpace X) {θ : ℝ}, 0 ≤ θ → θ < (α * K) / (α * K + ‖μ‖) →
        (1 - θ) • σ + θ • μ ∉ coneOfPreorder r := by
      intro μ θ hθ0 hθ_lt hmem
      have hαK_pos : 0 < α * K := mul_pos hα_pos hK_pos
      have hden_pos : 0 < α * K + ‖μ‖ := add_pos_of_pos_of_nonneg hαK_pos (norm_nonneg μ)
      have hθ1 : θ < 1 := lt_of_lt_of_le hθ_lt
        (div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg μ)) hden_pos.le)
      by_cases hμ : μ = 0
      · subst hμ
        rw [smul_zero, add_zero] at hmem
        have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
        have hσ_mem := smul_mem_coneOfPreorder (inv_pos.2 h1θ).le hmem
        rw [inv_smul_smul₀ h1θ.ne'] at hσ_mem
        exact hσ_not hσ_mem
      · obtain ⟨β, q', p', hβ_pos, hμ_eq⟩ := exists_pos_smul_pDiffKR_of_ne_zero hμ
        have hμ_norm : ‖μ‖ = β * w1Dist p' q' := by
          rw [hμ_eq, norm_smul_pDiffKR hβ_pos.le, w1Dist_comm]
        let c : ℝ := (1 - θ) * α + θ * β
        have hc_pos : 0 < c := by positivity
        let lam : ℝ := (θ * β) / c
        have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg hθ0 hβ_pos.le) hc_pos.le
        have hlam1 : lam < 1 :=
          (div_lt_one hc_pos).2 (by dsimp [c]; linarith [mul_pos (sub_pos.2 hθ1) hα_pos])
        have h1lam : 1 - lam = ((1 - θ) * α) / c := by
          dsimp [lam, c]; field_simp [hc_pos.ne']; ring
        have hcomb : (1 - θ) • σ + θ • μ =
            c • pDiffKR (mix q q' hlam0 hlam1.le) (mix p p' hlam0 hlam1.le) := by
          rw [pDiffKR_mix, smul_add, smul_smul, smul_smul, h1lam,
            mul_div_cancel₀ _ hc_pos.ne',
            show c * lam = θ * β from mul_div_cancel₀ _ hc_pos.ne',
            hσ_eq, hμ_eq, smul_smul, smul_smul]
        have hlam_lt : lam < K / (K + w1Dist p' q') := by
          have hKW : 0 < K + w1Dist p' q' := add_pos_of_pos_of_nonneg hK_pos (w1Dist_nonneg p' q')
          rw [div_lt_div_iff₀ hc_pos hKW]
          have hθ_mul : θ * (α * K + ‖μ‖) < α * K := (lt_div_iff₀ hden_pos).1 hθ_lt
          rw [hμ_norm] at hθ_mul
          dsimp [c]
          nlinarith
        have hnmix := hK p' q' hlam0 hlam1.le hlam_lt
        rw [hcomb] at hmem
        have hpDiff_mem := smul_mem_coneOfPreorder (inv_pos.2 hc_pos).le hmem
        rw [inv_smul_smul₀ hc_pos.ne'] at hpDiff_mem
        exact hnmix ((pDiffKR_mem_coneOfPreorder_iff hpre haff _ _).2 hpDiff_mem)
    refine ⟨α * K, mul_pos hα_pos hK_pos, fun τ hτ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hτ
    by_cases hτσ : τ = σ
    · subst hτσ; exact hσ_not
    · set γ : ℝ := ‖τ - σ‖
      have hγ_pos : 0 < γ := norm_pos_iff.2 (sub_ne_zero.2 hτσ)
      let μ' : KRSpace X := γ⁻¹ • (τ - σ)
      have hμ'_norm : ‖μ'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hγ_pos),
          inv_mul_cancel₀ hγ_pos.ne']
      have hαK_sub : 0 < α * K - γ := sub_pos.2 hτ
      obtain ⟨N, hN⟩ := exists_nat_gt ((γ * (α * K + ‖σ‖)) / (α * K - γ) + 1)
      have hN_pos : (0 : ℝ) < N := by
        have h0 : 0 ≤ (γ * (α * K + ‖σ‖)) / (α * K - γ) := by positivity
        linarith
      let μN : KRSpace X := σ + (N : ℝ) • μ'
      let θ : ℝ := γ / (N : ℝ)
      have hθ0 : 0 ≤ θ := div_nonneg hγ_pos.le hN_pos.le
      have hμN_norm : ‖μN‖ ≤ ‖σ‖ + (N : ℝ) := by
        calc ‖σ + (N : ℝ) • μ'‖ ≤ ‖σ‖ + ‖(N : ℝ) • μ'‖ := norm_add_le _ _
          _ = ‖σ‖ + (N : ℝ) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN_pos, hμ'_norm, mul_one]
      have hθ_lt : θ < (α * K) / (α * K + ‖μN‖) := by
        have hden : 0 < α * K + ‖μN‖ :=
          add_pos_of_pos_of_nonneg (mul_pos hα_pos hK_pos) (norm_nonneg μN)
        rw [lt_div_iff₀ hden]
        have hN_mul : γ * (α * K + ‖σ‖) < (N : ℝ) * (α * K - γ) := by
          have hlt : (γ * (α * K + ‖σ‖)) / (α * K - γ) < (N : ℝ) := by linarith
          exact (div_lt_iff₀ hαK_sub).1 hlt
        calc θ * (α * K + ‖μN‖)
            ≤ θ * (α * K + (‖σ‖ + (N : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hθ0
          _ = (γ * (α * K + ‖σ‖)) / (N : ℝ) + γ := by
              dsimp [θ]; field_simp [hN_pos.ne']; ring
          _ < α * K := by
              have hdiv : (γ * (α * K + ‖σ‖)) / (N : ℝ) < α * K - γ :=
                (div_lt_iff₀ hN_pos).2 (by linarith)
              linarith
      have hτ_eq : (1 - θ) • σ + θ • μN = τ := by
        dsimp [μN, θ, μ']
        rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul]
        rw [show (γ / (N : ℝ)) * (N : ℝ) = γ by exact div_mul_cancel₀ γ hN_pos.ne']
        rw [mul_inv_cancel₀ hγ_pos.ne', one_smul]
        abel
      rw [← hτ_eq]
      exact hclaim μN hθ0 hθ_lt

/-- **Expected Lipschitz multi-utility theorem** (pointed `LipZero X e` form):
a preorder `r` on `TauCeti.WassersteinSpace 1 X` is Lipschitz and affine iff it admits a
`OptimalTransport.LipZero X e` Bernoulli multi-utility. -/
theorem expected_lipschitz_multi_utility_lipZero_iff (e : X)
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ 𝒰 : Set (OptimalTransport.LipZero X e), IsLipZeroMultiUtility r 𝒰 := by
  constructor
  · rintro ⟨hlip, haff⟩
    have hconv : Convex ℝ (coneOfPreorder r) := convex_coneOfPreorder hpre haff.isWeaklyAffine
    have hcl : IsClosed (coneOfPreorder r) := isClosed_coneOfPreorder hpre haff hlip
    have hsep : ∀ p q : TauCeti.WassersteinSpace 1 X, ¬ r q p →
        ∃ u : OptimalTransport.LipZero X e,
          (∫ x, u x ∂(deltaOneMeasure p) > ∫ x, u x ∂(deltaOneMeasure q)) ∧
          ∀ p' q' : TauCeti.WassersteinSpace 1 X, r p' q' →
            ∫ x, u x ∂(deltaOneMeasure p') ≥ ∫ x, u x ∂(deltaOneMeasure q') := by
      intro p q hnqp
      have : Nonempty X := nonempty_of_isProbabilityMeasure (deltaOneMeasure p)
      have hnot_mem : pDiffKR q p ∉ coneOfPreorder r := by
        rwa [← pDiffKR_mem_coneOfPreorder_iff hpre haff]
      obtain ⟨Ψ, c, hΨ_lt, hΨ_gt⟩ := geometric_hahn_banach_closed_point hconv hcl hnot_mem
      let Φ : StrongDual ℝ (KRSpace X) := -Ψ
      have hc0 : 0 < c := by
        have h0 := hΨ_lt 0 (zero_mem_coneOfPreorder hpre)
        rwa [map_zero] at h0
      have hΦ_neg : Φ (pDiffKR q p) < 0 := by
        change -(Ψ (pDiffKR q p)) < 0
        linarith
      have hΦ_cone : ∀ μ ∈ coneOfPreorder r, 0 ≤ Φ μ := by
        intro μ hμ
        change 0 ≤ -(Ψ μ)
        have hle (n : ℕ) (hn : 1 ≤ n) : Ψ μ ≤ c / (n : ℝ) := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          have hnμ : (n : ℝ) • μ ∈ coneOfPreorder r :=
            smul_mem_coneOfPreorder hn_pos.le hμ
          have hcn := hΨ_lt ((n : ℝ) • μ) hnμ
          rw [map_smul, smul_eq_mul] at hcn
          rw [le_div_iff₀' hn_pos]
          linarith
        have hlim : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hnonpos : Ψ μ ≤ 0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hlim
            (eventually_atTop.2 ⟨1, fun n hn ↦ hle n hn⟩)
        linarith
      obtain ⟨u, -, hu⟩ := exists_lipZero_of_strongDual e Φ
      refine ⟨u, ?_, ?_⟩
      · have heq := hu (pDiffKR q p)
        rw [krIntegral_pDiffKR_lipZero] at heq
        linarith
      · intro p' q' hp'q'
        have heq := hu (pDiffKR p' q')
        rw [krIntegral_pDiffKR_lipZero] at heq
        have hnonneg := hΦ_cone (pDiffKR p' q') (pDiffKR_mem_coneOfPreorder hp'q')
        linarith
    let 𝒰 : Set (OptimalTransport.LipZero X e) :=
      {u | ∃ p q : TauCeti.WassersteinSpace 1 X, ∃ h : ¬ r q p,
        u = (hsep p q h).choose}
    refine ⟨𝒰, ?_⟩
    rw [isLipZeroMultiUtility_iff]
    intro p q
    constructor
    · intro hpq u hu𝒰
      rcases hu𝒰 with ⟨p₀, q₀, hnq₀, rfl⟩
      exact (hsep p₀ q₀ hnq₀).choose_spec.2 p q hpq
    · intro h_all
      by_contra hnpq
      have hmem : (hsep q p hnpq).choose ∈ 𝒰 := ⟨q, p, hnpq, rfl⟩
      have hgt := (hsep q p hnpq).choose_spec.1
      have hge := h_all _ hmem
      linarith
  · rintro ⟨𝒰, h𝒰⟩
    rw [isLipZeroMultiUtility_iff_isLipschitzMultiUtility] at h𝒰
    exact ⟨h𝒰.isLipschitzPreorder, h𝒰.isAffinePreorder⟩

/-- **Expected Lipschitz multi-utility theorem**: a preorder `r` on
`TauCeti.WassersteinSpace 1 X` is Lipschitz and affine iff it admits a Lipschitz Bernoulli
multi-utility `𝒰 : Set (X → ℝ)`. -/
theorem expected_lipschitz_multi_utility_iff
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ 𝒰 : Set (X → ℝ), IsLipschitzMultiUtility r 𝒰 := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨e⟩⟩
  · refine ⟨fun _ ↦ ⟨∅, ?_⟩, fun ⟨𝒰, h𝒰⟩ ↦ ⟨h𝒰.isLipschitzPreorder, h𝒰.isAffinePreorder⟩⟩
    rw [isLipschitzMultiUtility_iff]
    refine ⟨fun _ h ↦ False.elim h, fun p ↦ ?_⟩
    exact (nonempty_of_isProbabilityMeasure (deltaOneMeasure p)).elim isEmptyElim
  · constructor
    · intro h
      obtain ⟨𝒰, h𝒰⟩ := (expected_lipschitz_multi_utility_lipZero_iff e hpre).1 h
      rw [isLipZeroMultiUtility_iff_isLipschitzMultiUtility] at h𝒰
      exact ⟨_, h𝒰⟩
    · rintro ⟨𝒰, h𝒰⟩
      exact ⟨h𝒰.isLipschitzPreorder, h𝒰.isAffinePreorder⟩

/-- Every Lipschitz affine preorder on `TauCeti.WassersteinSpace 1 X` is $W_1$-continuous. -/
theorem isW1ContinuousPreorder_of_isLipschitz_affine
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (hlip : IsLipschitzPreorder r) (haff : IsAffinePreorder r) :
    IsW1ContinuousPreorder r := by
  obtain ⟨𝒰, h𝒰⟩ := (expected_lipschitz_multi_utility_iff hpre).1 ⟨hlip, haff⟩
  exact isW1ContinuousPreorder_of_isLipschitzMultiUtility h𝒰

/-- **Expected Lipschitz utility theorem** (pointed `LipZero X e` form):
a total preorder `r` on `TauCeti.WassersteinSpace 1 X` is Lipschitz and affine iff it is
represented by a single `OptimalTransport.LipZero X e` Bernoulli utility function. -/
theorem expected_lipschitz_utility_lipZero_iff (e : X)
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (htot : Std.Total r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ u : OptimalTransport.LipZero X e,
        ∀ p q : TauCeti.WassersteinSpace 1 X,
          r p q ↔ ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  constructor
  · intro h
    obtain ⟨𝒰, h𝒰⟩ := (expected_lipschitz_multi_utility_lipZero_iff e hpre).1 h
    rw [isLipZeroMultiUtility_iff] at h𝒰
    by_cases hall_zero : ∀ u ∈ 𝒰, u = 0
    · refine ⟨0, fun p q ↦ ?_⟩
      simp only [OptimalTransport.LipZero.zero_apply, integral_zero, ge_iff_le, le_refl, iff_true]
      rw [h𝒰 p q]
      intro u hu
      rw [hall_zero u hu]
      simp
    · push Not at hall_zero
      obtain ⟨u, hu𝒰, hu_ne⟩ := hall_zero
      refine ⟨u, fun p q ↦ ⟨fun hpq ↦ (h𝒰 p q).1 hpq u hu𝒰, fun hge ↦ ?_⟩⟩
      by_contra hnpq
      have hqp : r q p := (htot.total p q).resolve_left hnpq
      let U (m : TauCeti.WassersteinSpace 1 X) : ℝ := ∫ x, u x ∂(deltaOneMeasure m)
      have hUq_ge : U q ≥ U p := (h𝒰 q p).1 hqp u hu𝒰
      have hU_eq : U q = U p := le_antisymm hge hUq_ge
      have hne_pt : ∃ x : X, u x ≠ 0 := by
        by_contra hx0
        push Not at hx0
        exact hu_ne (DFunLike.ext u 0 hx0)
      obtain ⟨x₀, hx₀⟩ := hne_pt
      have hUr_ne : ∃ w : TauCeti.WassersteinSpace 1 X, U w ≠ U q := by
        by_cases hq0 : U q = 0
        · refine ⟨diracDeltaOne x₀, ?_⟩
          simpa [U, integral_diracDeltaOne, hq0] using hx₀
        · refine ⟨diracDeltaOne e, ?_⟩
          simpa [U, integral_diracDeltaOne] using Ne.symm hq0
      obtain ⟨w, hw_ne⟩ := hUr_ne
      obtain ⟨K, hK_pos, hK⟩ := h.1 q p hnpq
      have hu_int (m : TauCeti.WassersteinSpace 1 X) :
          Integrable (fun x ↦ u x) (deltaOneMeasure m) :=
        integrable_of_lipschitzWith m u.lipschitzWith_lipschitzConst
      rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
      · let B : ℝ := K / (K + w1Dist w p)
        have hB_pos : 0 < B :=
          div_pos hK_pos (add_pos_of_pos_of_nonneg hK_pos (w1Dist_nonneg w p))
        let t : ℝ := min (1 / 2) (B / 2)
        have ht0 : 0 ≤ t := (lt_min (by norm_num) (half_pos hB_pos)).le
        have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hB_pos)
        have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have ht_lt : t < B := (min_le_right _ _).trans_lt (half_lt_self hB_pos)
        have hmix_not := hK w p ht0 ht1 ht_lt
        rw [mix_self] at hmix_not
        have hmix_ge : r (mix q w ht0 ht1) p := (htot.total _ _).resolve_left hmix_not
        have hUmix_ge : U (mix q w ht0 ht1) ≥ U p := (h𝒰 _ p).1 hmix_ge u hu𝒰
        have hUmix_lt : U (mix q w ht0 ht1) < U p := by
          change ∫ x, u x ∂(deltaOneMeasure (mix q w ht0 ht1)) < U p
          rw [integral_mix q w ht0 ht1 (hu_int q) (hu_int w)]
          change (1 - t) * U q + t * U w < U p
          nlinarith
        linarith
      · let B : ℝ := K / (K + w1Dist q w)
        have hB_pos : 0 < B :=
          div_pos hK_pos (add_pos_of_pos_of_nonneg hK_pos (w1Dist_nonneg q w))
        let t : ℝ := min (1 / 2) (B / 2)
        have ht0 : 0 ≤ t := (lt_min (by norm_num) (half_pos hB_pos)).le
        have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hB_pos)
        have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have ht_lt : t < B := (min_le_right _ _).trans_lt (half_lt_self hB_pos)
        have hmix_not := hK q w ht0 ht1 ht_lt
        rw [mix_self] at hmix_not
        have hmix_ge : r q (mix p w ht0 ht1) := (htot.total _ _).resolve_right hmix_not
        have hUmix_le : U q ≥ U (mix p w ht0 ht1) := (h𝒰 q _).1 hmix_ge u hu𝒰
        have hUmix_gt : U (mix p w ht0 ht1) > U q := by
          change ∫ x, u x ∂(deltaOneMeasure (mix p w ht0 ht1)) > U q
          rw [integral_mix p w ht0 ht1 (hu_int p) (hu_int w)]
          change (1 - t) * U p + t * U w > U q
          nlinarith
        linarith
  · rintro ⟨u, hu⟩
    have hmu : IsLipZeroMultiUtility r {u} := by
      rw [isLipZeroMultiUtility_iff]
      intro p q
      simpa using hu p q
    exact (expected_lipschitz_multi_utility_lipZero_iff e hpre).2 ⟨{u}, hmu⟩

/-- **Expected Lipschitz utility theorem**: a total preorder `r` on
`TauCeti.WassersteinSpace 1 X` is Lipschitz and affine iff it is represented by a single
Lipschitz Bernoulli utility function `u : X → ℝ`. -/
theorem expected_lipschitz_utility_iff
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (htot : Std.Total r) :
    (IsLipschitzPreorder r ∧ IsAffinePreorder r) ↔
      ∃ (K : ℝ≥0) (u : X → ℝ), LipschitzWith K u ∧
        ∀ p q : TauCeti.WassersteinSpace 1 X,
          r p q ↔ ∫ x, u x ∂(deltaOneMeasure p) ≥ ∫ x, u x ∂(deltaOneMeasure q) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨e⟩⟩
  · refine ⟨fun _ ↦ ⟨0, fun _ ↦ 0, LipschitzWith.const 0, fun p ↦ ?_⟩,
        fun ⟨K, u, hlip, hrep⟩ ↦ ?_⟩
    · exact (nonempty_of_isProbabilityMeasure (deltaOneMeasure p)).elim isEmptyElim
    · have hmu : IsLipschitzMultiUtility r {u} := by
        rw [isLipschitzMultiUtility_iff]
        refine ⟨fun v hv ↦ ?_, fun p q ↦ ?_⟩
        · rw [mem_singleton_iff.1 hv]; exact ⟨K, hlip⟩
        · simpa using hrep p q
      exact ⟨hmu.isLipschitzPreorder, hmu.isAffinePreorder⟩
  · constructor
    · intro h
      obtain ⟨u, hu⟩ := (expected_lipschitz_utility_lipZero_iff e hpre htot).1 h
      exact ⟨‖u‖₊, u, u.lipschitzWith_lipschitzConst, hu⟩
    · rintro ⟨K, u, hlip, hrep⟩
      have hmu : IsLipschitzMultiUtility r {u} := by
        rw [isLipschitzMultiUtility_iff]
        refine ⟨fun v hv ↦ ?_, fun p q ↦ ?_⟩
        · rw [mem_singleton_iff.1 hv]; exact ⟨K, hlip⟩
        · simpa using hrep p q
      exact ⟨hmu.isLipschitzPreorder, hmu.isAffinePreorder⟩

end MainResults

end MainTheorem

attribute [nolint defsWithUnderscore]
  IsLipschitzPreorder coneOfPreorder groupStochDom lowerDistFamily lowerDistUtility rampUtility
  rampUtilityFamily univariateStochDom

end Papers.arxiv_2104_11205
