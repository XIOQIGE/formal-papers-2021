module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.OneLimit
public import Papers.arxiv_2107_02683.NormalLimit
public import Papers.arxiv_2107_02683.PowerLawTails
public import TauCeti.Probability.Distributions.Pareto.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Concrete Clique Checks, Source Discrepancy Counterexamples, and Non-Vacuity Witnesses

Concrete invariant evaluations on `completeGraph (Fin 3)` (`K_3`), machine-checked counterexamples
for `arXiv:2107.02683`, and non-degenerate Pareto-`K_3` joint witnesses inhabiting both the
normal and infinite-variance `α`-stable regimes, proved under standard Lean axioms.

## Main declarations

- `copyConst_completeGraph_fin_three`, `ncard_edgeSet_completeGraph_fin_three`,
  `condExpCopyCount_completeGraph_fin_three`
- `not_tendstoInDistribution_add_of_tendsto_abs_atTop`,
  `exists_counterexample_alpha_one_log_centering`
- `exists_pareto_clique_three_normal_witness`, `exists_pareto_clique_three_stable_witness`,
  `exists_pareto_clique_three_model_witness`

## Source correspondence and errata

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 1.2, and
machine-checks the counterexamples documented in `README.md#formalization-notes` for the
`α = 1` centering `B_m` in Theorem 2 and Corollary 1(ii).
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Concrete Graph Invariant Checks (`K_3`) -/

section CliqueThreeInvariants

private def isoCompleteGraphEquivPerm (k : ℕ) :
    (completeGraph (Fin k) ≃g completeGraph (Fin k)) ≃ Equiv.Perm (Fin k) :=
  Equiv.mk (fun e ↦ e.toEquiv)
    (fun σ ↦ { toEquiv := σ, map_rel_iff' := by simp [σ.injective.eq_iff] })
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The unlabeled copy constant `a_{K_k}` of any complete graph `completeGraph (Fin k)` is `1`. -/
theorem copyConst_completeGraph (k : ℕ) : copyConst (completeGraph (Fin k)) = 1 := by
  have hcard : Nat.card (completeGraph (Fin k) ≃g completeGraph (Fin k)) = k.factorial := by
    rw [Nat.card_congr (isoCompleteGraphEquivPerm k), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  have hmul := copyConst_mul_card_aut (completeGraph (Fin k))
  rw [hcard, Fintype.card_fin] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (hmul.trans (one_mul _).symm)

/-- The unlabeled copy constant `a_{K_3}` of the triangle `K_3` is `1`. -/
@[simp]
theorem copyConst_completeGraph_fin_three : copyConst (completeGraph (Fin 3)) = 1 :=
  copyConst_completeGraph 3

/-- The triangle `K_3` has `3` edges. -/
theorem ncard_edgeSet_completeGraph_fin_three : (completeGraph (Fin 3)).edgeSet.ncard = 3 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide

/-- On the triangle `K_3`, the conditional expectation `N_{K_3}^*` equals `C(X, 3) Q^3`. -/
theorem condExpCopyCount_completeGraph_fin_three {Ω₀ : Type*}
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    condExpCopyCount (completeGraph (Fin 3)) X Q ω₀ =
      ((X ω₀).choose 3 : ℝ) * (Q ω₀ : ℝ) ^ 3 := by
  rw [condExpCopyCount_def, copyConst_completeGraph_fin_three,
    ncard_edgeSet_completeGraph_fin_three, Fintype.card_fin, Nat.cast_one, one_mul]

end CliqueThreeInvariants

/-! ### 2. Asymptotic Power-Law Tail Transfer and Tightness Helpers -/

section TailAndTightnessHelpers

private lemma tendsto_rpow_add_div_self {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (d : ℝ) :
    Tendsto (fun t : ℝ ↦ (a * t ^ β + d) / (a * t ^ β)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ 1 + d / (a * t ^ β)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hβ).const_mul_atTop ha))
  rw [add_zero] at h0
  exact h0.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
    dsimp only
    have hpos : 0 < a * t ^ β := mul_pos ha (Real.rpow_pos_of_pos ht _)
    field_simp [hpos.ne']

private lemma tendsto_rpow_mul_of_asymp_threshold {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {γ b a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (htail : Tendsto (fun y : ℝ ↦ y ^ γ * μ.real {ω | y < f ω}) atTop (𝓝 b))
    {u : ℝ → ℝ} (hu : Tendsto (fun t : ℝ ↦ u t / (a * t ^ β)) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ ↦ t ^ (β * γ) * μ.real {ω | u t < f ω}) atTop (𝓝 (b * a ^ (-γ))) := by
  have hu_atTop : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop hβ).const_mul_atTop (show 0 < a / 2 by positivity))
    filter_upwards [hu.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with t ht ht0
    linarith [(lt_div_iff₀ (mul_pos ha (Real.rpow_pos_of_pos ht0 β))).mp ht]
  have hu_inv : Tendsto (fun t ↦ a * t ^ β / u t) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hu.inv₀ one_ne_zero
  have hrat : Tendsto (fun t : ℝ ↦ (a * t ^ β / u t) ^ γ) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp hu_inv
  have hprod : Tendsto (fun t : ℝ ↦ a ^ (-γ) *
      ((a * t ^ β / u t) ^ γ * (u t ^ γ * μ.real {ω | u t < f ω}))) atTop (𝓝 (b * a ^ (-γ))) := by
    simpa [mul_comm] using
      (tendsto_const_nhds (x := a ^ (-γ))).mul (hrat.mul (htail.comp hu_atTop))
  refine hprod.congr' ?_
  filter_upwards [hu_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with t hut ht0
  have hcoef : a ^ (-γ) * ((a * t ^ β / u t) ^ γ * u t ^ γ) = t ^ (β * γ) := by
    rw [Real.div_rpow (mul_pos ha (Real.rpow_pos_of_pos ht0 β)).le hut.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hut γ).ne',
      Real.mul_rpow ha.le (Real.rpow_nonneg ht0.le β), ← mul_assoc, ← Real.rpow_add ha,
      neg_add_cancel, Real.rpow_zero, one_mul, ← Real.rpow_mul ht0.le]
  rw [← mul_assoc ((a * t ^ β / u t) ^ γ), ← mul_assoc (a ^ (-γ)), hcoef]

private lemma tendsto_rpow_mul_of_asymp_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {γ b a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (htail : Tendsto (fun y : ℝ ↦ y ^ γ * μ.real {ω | y < f ω}) atTop (𝓝 b)) (S : ℝ → Set Ω)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : Tendsto (fun t : ℝ ↦ u₁ t / (a * t ^ β)) atTop (𝓝 1))
    (hu₂ : Tendsto (fun t : ℝ ↦ u₂ t / (a * t ^ β)) atTop (𝓝 1))
    (hsub : ∀ᶠ t in atTop, {ω | u₁ t < f ω} ⊆ S t ∧ S t ⊆ {ω | u₂ t < f ω}) :
    Tendsto (fun t : ℝ ↦ t ^ (β * γ) * μ.real (S t)) atTop (𝓝 (b * a ^ (-γ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_rpow_mul_of_asymp_threshold ha hβ htail hu₁)
    (tendsto_rpow_mul_of_asymp_threshold ha hβ htail hu₂) ?_ ?_
  · filter_upwards [hsub, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact mul_le_mul_of_nonneg_left (measureReal_mono ht.1) (Real.rpow_nonneg ht0 _)
  · filter_upwards [hsub, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact mul_le_mul_of_nonneg_left (measureReal_mono ht.2) (Real.rpow_nonneg ht0 _)

/-- Tightness obstruction for weak convergence on `ℝ`: if `U_k → Z₁` in distribution and
`|d_k| → ∞`, then `U_k + d_k` cannot converge in distribution to any real random variable `Z₂`. -/
theorem not_tendstoInDistribution_add_of_tendsto_abs_atTop
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {U : (k : ℕ) → Ω k → ℝ} {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ} {d : ℕ → ℝ}
    (hU : TendstoInDistribution U atTop Z₁ P P₁) (hd : Tendsto (fun k ↦ |d k|) atTop atTop) :
    ¬ TendstoInDistribution (fun k ω ↦ U k ω + d k) atTop Z₂ P P₂ := by
  intro hUd
  let μ₁ : Measure ℝ := P₁.map Z₁
  let μ₂ : Measure ℝ := P₂.map Z₂
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable_limit).mpr inferInstance
  have _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hUd.aemeasurable_limit).mpr inferInstance
  have hcover (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      ∃ N : ℕ, (2 / 3 : ℝ) < μ.real (Set.Icc (-(N : ℝ)) (N : ℝ)) := by
    have hunion : (⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      exact ⟨⌈|x|⌉₊, by linarith [neg_abs_le x, Nat.le_ceil |x|],
        (le_abs_self x).trans (Nat.le_ceil |x|)⟩
    have hmono : Monotone (fun N : ℕ ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) := fun a b hab x hx ↦
      ⟨by linarith [hx.1, show (a : ℝ) ≤ b from Nat.cast_le.mpr hab],
       by linarith [hx.2, show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]⟩
    have htend : Tendsto (fun N : ℕ ↦ μ (Set.Icc (-(N : ℝ)) (N : ℝ))) atTop (𝓝 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ) hmono; rwa [hunion, measure_univ] at h
    have hreal : Tendsto (fun N : ℕ ↦ μ.real (Set.Icc (-(N : ℝ)) (N : ℝ))) atTop (𝓝 1) :=
      (((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend).congr
        fun _ ↦ rfl).trans (by simp)
    exact (hreal.eventually (lt_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))).exists
  obtain ⟨N₁, hN₁⟩ := hcover μ₁
  obtain ⟨N₂, hN₂⟩ := hcover μ₂
  let M : ℝ := ((max (max N₁ N₂) 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))
  have hIcc_mono (N : ℕ) (hN : N ≤ max (max N₁ N₂) 1) :
      Set.Icc (-(N : ℝ)) (N : ℝ) ⊆ Set.Icc (-M) M := fun x hx ↦
    ⟨by linarith [hx.1, show (N : ℝ) ≤ M from Nat.cast_le.mpr hN],
     by linarith [hx.2, show (N : ℝ) ≤ M from Nat.cast_le.mpr hN]⟩
  have hμ₁_gt := hN₁.trans_le (measureReal_mono
    (hIcc_mono N₁ ((le_max_left N₁ N₂).trans (le_max_left _ 1))))
  have hμ₂_gt := hN₂.trans_le (measureReal_mono
    (hIcc_mono N₂ ((le_max_right N₁ N₂).trans (le_max_left _ 1))))
  let φ : ℝ → ℝ := fun x ↦ max 0 (min 1 (2 - |x| / M))
  have hφ_nn (x : ℝ) : 0 ≤ φ x := le_max_left 0 _
  have hφ_le1 (x : ℝ) : φ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hφ_one {x : ℝ} (hx : x ∈ Set.Icc (-M) M) : φ x = 1 := by
    dsimp only [φ]; rw [min_eq_left (by linarith [(div_le_one hM_pos).mpr (abs_le.mpr hx)])]
    exact max_eq_right zero_le_one
  have hφ_zero {x : ℝ} (hx : 2 * M ≤ |x|) : φ x = 0 := by
    have hdiv : 2 ≤ |x| / M := (le_div_iff₀ hM_pos).mpr (by linarith)
    dsimp only [φ]; rw [min_eq_right (by linarith)]; exact max_eq_left (by linarith)
  have hφ_bdd : ∃ C, ∀ x y, dist (φ x) (φ y) ≤ C := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hφ_nn x, hφ_le1 y], by linarith [hφ_le1 x, hφ_nn y]⟩⟩
  have hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ := by
    refine ⟨NNReal.mk M⁻¹ (inv_nonneg.mpr hM_pos.le),
      lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [NNReal.coe_mk, Real.dist_eq, Real.dist_eq]
    have h1 : |φ x - φ y| ≤ |min 1 (2 - |x| / M) - min 1 (2 - |y| / M)| := by
      dsimp only [φ]
      simpa using abs_max_sub_max_le_max 0 (min 1 (2 - |x| / M)) 0 (min 1 (2 - |y| / M))
    have h2 : |min 1 (2 - |x| / M) - min 1 (2 - |y| / M)| ≤ |(2 - |x| / M) - (2 - |y| / M)| := by
      simpa using abs_min_sub_min_le_max 1 (2 - |x| / M) 1 (2 - |y| / M)
    have h3 : |(2 - |x| / M) - (2 - |y| / M)| = M⁻¹ * |(|x| - |y|)| := by
      rw [show (2 - |x| / M) - (2 - |y| / M) = -((|x| - |y|) / M) by ring, abs_neg,
        abs_div, abs_of_pos hM_pos, div_eq_inv_mul]
    exact h1.trans (h2.trans (h3.le.trans
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (inv_nonneg.mpr hM_pos.le))))
  have hφ_cont : Continuous φ := let ⟨_, hL⟩ := hφ_lip; hL.continuous
  have hlim₁ : Tendsto (fun k ↦ ∫ x, φ x ∂((P k).map (U k))) atTop (𝓝 (∫ x, φ x ∂μ₁)) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      (tendsto_iff_forall_lipschitz_integral_tendsto.mp hU.tendsto) φ hφ_bdd hφ_lip
  have hlim₂ : Tendsto (fun k ↦ ∫ x, φ x ∂((P k).map (fun ω ↦ U k ω + d k))) atTop
      (𝓝 (∫ x, φ x ∂μ₂)) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      (tendsto_iff_forall_lipschitz_integral_tendsto.mp hUd.tendsto) φ hφ_bdd hφ_lip
  have hint_gt (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hgt : (2 / 3 : ℝ) < μ.real (Set.Icc (-M) M)) : (2 / 3 : ℝ) < ∫ x, φ x ∂μ := by
    have hφ_int : Integrable φ μ := Integrable.of_bound hφ_cont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hφ_nn x)]; exact hφ_le1 x)
    refine hgt.trans_le ?_
    rw [show μ.real (Set.Icc (-M) M) = ∫ x, (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ)) x ∂μ by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]]
    exact integral_mono ((integrable_const 1).indicator measurableSet_Icc) hφ_int fun x ↦ by
      rw [Set.indicator_apply]; split_ifs with hx; · exact (hφ_one hx).ge
      · exact hφ_nn x
  have hsum_le : ∀ᶠ k in atTop,
      (∫ x, φ x ∂((P k).map (U k))) + ∫ x, φ x ∂((P k).map (fun ω ↦ U k ω + d k)) ≤ 1 := by
    filter_upwards [hd.eventually_ge_atTop (4 * M)] with k hk
    have hmU := hU.forall_aemeasurable k
    have hmUd := hUd.forall_aemeasurable k
    rw [integral_map hmU hφ_cont.aestronglyMeasurable,
      integral_map hmUd hφ_cont.aestronglyMeasurable]
    have hint_c {V : Ω k → ℝ} (hmV : AEMeasurable V (P k)) : Integrable (fun ω ↦ φ (V ω)) (P k) :=
      Integrable.of_bound (hφ_cont.measurable.comp_aemeasurable hmV).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
    rw [← integral_add (hint_c hmU) (hint_c hmUd),
      show (1 : ℝ) = ∫ _, (1 : ℝ) ∂(P k) by rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono ((hint_c hmU).add (hint_c hmUd)) (integrable_const 1) fun ω ↦ ?_
    by_cases h1 : 2 * M ≤ |U k ω|
    · rw [hφ_zero h1, zero_add]; exact hφ_le1 _
    · have htri := abs_sub (U k ω + d k) (U k ω)
      rw [add_sub_cancel_left] at htri
      rw [hφ_zero (by linarith : 2 * M ≤ |U k ω + d k|), add_zero]; exact hφ_le1 _
  linarith [hint_gt μ₁ hμ₁_gt, hint_gt μ₂ hμ₂_gt, le_of_tendsto (hlim₁.add hlim₂) hsum_le]

end TailAndTightnessHelpers

/-! ### 4. Counterexample for `α = 1` Logarithmic Centering `B_m` -/

section AlphaOneCenteringCounterexample

local instance instIsProbParetoOneOne : IsProbabilityMeasure (paretoMeasure 1 1) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one

/-- Second-order logarithmically perturbed scale `ψ(ω) = max(ω, 3) · (1 + 1 / log max(ω, 3))`. -/
noncomputable def alphaOnePerturb (ω : ℝ) : ℝ := max ω 3 * (1 + (Real.log (max ω 3))⁻¹)

theorem alphaOnePerturb_def :
    alphaOnePerturb = fun ω : ℝ ↦ max ω 3 * (1 + (Real.log (max ω 3))⁻¹) := by rfl

@[simp]
theorem alphaOnePerturb_apply (ω : ℝ) :
    alphaOnePerturb ω = max ω 3 * (1 + (Real.log (max ω 3))⁻¹) := by rfl

/-- Integer community size `X(ω) = ⌈(6 ψ(ω))^{1/3}⌉ + 2` on `(ℝ, paretoMeasure 1 1)`. -/
noncomputable def alphaOneLayerSize (ω : ℝ) : ℕ := ⌈(6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)⌉₊ + 2

theorem alphaOneLayerSize_def :
    alphaOneLayerSize = fun ω : ℝ ↦ ⌈(6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)⌉₊ + 2 := by rfl

@[simp]
theorem alphaOneLayerSize_apply (ω : ℝ) :
    alphaOneLayerSize ω = ⌈(6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)⌉₊ + 2 := by rfl

/-- Constant edge probability `Q ≡ 1` on `ℝ` for the `α = 1` counterexample. -/
def alphaOneLayerStrength : ℝ → unitInterval := fun _ ↦ 1

theorem alphaOneLayerStrength_def : alphaOneLayerStrength = fun _ ↦ 1 := by rfl

@[simp]
theorem alphaOneLayerStrength_apply (ω : ℝ) : alphaOneLayerStrength ω = 1 := by rfl

private lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma one_lt_log_max_three (ω : ℝ) : 1 < Real.log (max ω 3) :=
  one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (le_max_right ω 3))

private lemma alphaOnePerturb_bounds (ω : ℝ) :
    max ω 3 ≤ alphaOnePerturb ω ∧ alphaOnePerturb ω ≤ 2 * max ω 3 := by
  have hlog := one_lt_log_max_three ω
  have hinv_pos : 0 < (Real.log (max ω 3))⁻¹ := inv_pos.mpr (zero_lt_one.trans hlog)
  have hinv_lt : (Real.log (max ω 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlog
  have hm_pos : 0 < max ω 3 := lt_of_lt_of_le (by norm_num) (le_max_right ω 3)
  rw [alphaOnePerturb_apply]; exact ⟨by nlinarith, by nlinarith⟩

private lemma continuous_alphaOnePerturb : Continuous alphaOnePerturb := by
  rw [alphaOnePerturb_def]
  have hm : Continuous (fun ω : ℝ ↦ max ω 3) := continuous_id.max continuous_const
  exact hm.mul (continuous_const.add (Continuous.inv₀
    (Real.continuousOn_log.comp_continuous hm fun ω ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right ω 3)).ne')
    fun ω ↦ (zero_lt_one.trans (one_lt_log_max_three ω)).ne'))

@[fun_prop]
private lemma measurable_alphaOneLayerSize : Measurable alphaOneLayerSize := by
  rw [alphaOneLayerSize_def]
  exact (Nat.measurable_ceil.comp
    ((continuous_const.mul continuous_alphaOnePerturb).rpow_const
      fun _ ↦ Or.inr (by positivity)).measurable).add measurable_const

private lemma cube_root_six_perturb_le (ω : ℝ) :
    (6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3) ≤ 3 * (max ω 3) ^ ((1 : ℝ) / 3) := by
  have hψ := alphaOnePerturb_bounds ω
  have hm_nn : (0 : ℝ) ≤ max ω 3 := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_right ω 3)
  have hψ_nn : 0 ≤ 6 * alphaOnePerturb ω := mul_nonneg (by norm_num) (hm_nn.trans hψ.1)
  have h27 : (27 * max ω 3) ^ ((1 : ℝ) / 3) = 3 * (max ω 3) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) hm_nn,
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (Real.rpow_le_rpow hψ_nn (by linarith [hψ.2]) (by positivity)).trans_eq h27

private lemma alphaOneLayerSize_cast_le (ω : ℝ) :
    (alphaOneLayerSize ω : ℝ) ≤ 6 * (max ω 3) ^ ((1 : ℝ) / 3) := by
  let r : ℝ := (6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)
  have hm3 : (3 : ℝ) ≤ max ω 3 := le_max_right ω 3
  have hψ_nn : 0 ≤ 6 * alphaOnePerturb ω :=
    mul_nonneg (by norm_num) ((by linarith : (0 : ℝ) ≤ max ω 3).trans (alphaOnePerturb_bounds ω).1)
  have hceil_lt : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hψ_nn _)
  have hcast : (alphaOneLayerSize ω : ℝ) = (⌈r⌉₊ : ℝ) + 2 := by simp [alphaOneLayerSize_apply, r]
  linarith [cube_root_six_perturb_le ω, Real.one_le_rpow (by linarith : (1 : ℝ) ≤ max ω 3)
    (by positivity : (0 : ℝ) ≤ 1 / 3)]

private lemma six_mul_choose_three (n : ℕ) :
    6 * ((n + 2).choose 3 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) := by
  have hnat := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  have hdesc : (n + 2).descFactorial 3 = (n + 2) * (n + 1) * n := by
    simp [Nat.descFactorial_succ]; ring
  rw [hdesc, show (3 : ℕ).factorial = 6 by decide] at hnat; exact_mod_cast hnat.symm

private lemma six_mul_choose_three_le_cube (x : ℕ) : 6 * (x.choose 3 : ℝ) ≤ (x : ℝ) ^ 3 := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose x 3
  have h2 := Nat.descFactorial_le_pow x 3
  rw [show (3 : ℕ).factorial = 6 by decide] at h1
  exact_mod_cast (show 6 * x.choose 3 ≤ x ^ 3 by linarith)

private lemma condExpCopyCount_alphaOne_bounds (ω : ℝ) :
    alphaOnePerturb ω ≤
        condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength ω ∧
      condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength ω ≤
        alphaOnePerturb ω + 99 * (max ω 3) ^ ((2 : ℝ) / 3) := by
  rw [condExpCopyCount_completeGraph_fin_three, alphaOneLayerStrength_apply]
  simp only [Set.Icc.coe_one, one_pow, mul_one]
  let r : ℝ := (6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)
  let c : ℕ := ⌈r⌉₊
  have hψ_ge3 : 3 ≤ alphaOnePerturb ω := (le_max_right ω 3).trans (alphaOnePerturb_bounds ω).1
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow (by linarith) (by positivity)
  have hr_cube : r ^ 3 = 6 * alphaOnePerturb ω := by
    dsimp only [r]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  rw [show alphaOneLayerSize ω = c + 2 by simp [alphaOneLayerSize_apply, c, r]]
  have hchoose_id := six_mul_choose_three c
  have hc_ge : r ≤ (c : ℝ) := Nat.le_ceil r
  have hc_le : (c : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hr_ge1)).le
  have hlow6 : 6 * alphaOnePerturb ω ≤ 6 * ((c + 2).choose 3 : ℝ) := by
    rw [← hr_cube, hchoose_id]
    nlinarith [pow_le_pow_left₀ (zero_le_one.trans hr_ge1) hc_ge 3, zero_le_one.trans hr_ge1]
  have hup6 : 6 * ((c + 2).choose 3 : ℝ) ≤ 6 * alphaOnePerturb ω + 66 * r ^ 2 := by
    rw [hchoose_id, ← hr_cube]
    have h12 : ((c : ℝ) + 2) * ((c : ℝ) + 1) ≤ (r + 3) * (r + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have hprod_le : ((c : ℝ) + 2) * ((c : ℝ) + 1) * (c : ℝ) ≤ (r + 3) ^ 3 :=
      (mul_le_mul h12 hc_le (Nat.cast_nonneg c) (by nlinarith)).trans (by nlinarith [hr_ge1])
    nlinarith [hr_ge1, sq_nonneg (r - 1)]
  have hr_sq_le : r ^ 2 ≤ 9 * (max ω 3) ^ ((2 : ℝ) / 3) := by
    have hm3 : (3 : ℝ) ≤ max ω 3 := le_max_right ω 3
    calc r ^ 2 ≤ (3 * (max ω 3) ^ ((1 : ℝ) / 3)) ^ 2 :=
          pow_le_pow_left₀ (zero_le_one.trans hr_ge1) (cube_root_six_perturb_le ω) 2
      _ = 9 * ((max ω 3) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by ring
      _ = 9 * (max ω 3) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast ((max ω 3) ^ _) 2, ← Real.rpow_mul (by positivity)]; norm_num
  exact ⟨by linarith, by nlinarith⟩

/-- Under `paretoMeasure 1 1`, `alphaOneLayerSize ^ p` is integrable for every `0 ≤ p < 3`. -/
theorem integrable_rpow_alphaOneLayerSize {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p < 3) :
    Integrable (fun ω ↦ (alphaOneLayerSize ω : ℝ) ^ p) (paretoMeasure 1 1) := by
  have hint_id : Integrable (fun ω : ℝ ↦ ω ^ (p / 3)) (paretoMeasure 1 1) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one zero_lt_one (p / 3)).mpr
      (by linarith)
  have hm : AEStronglyMeasurable (fun ω ↦ (alphaOneLayerSize ω : ℝ) ^ p) (paretoMeasure 1 1) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp measurable_alphaOneLayerSize).pow_const
      p).aestronglyMeasurable
  refine Integrable.mono' (hint_id.const_mul ((18 : ℝ) ^ p)) hm ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p)]
  have h1 : (alphaOneLayerSize ω : ℝ) ≤ 18 * ω ^ ((1 : ℝ) / 3) := by
    calc (alphaOneLayerSize ω : ℝ) ≤ 6 * (max ω 3) ^ ((1 : ℝ) / 3) := alphaOneLayerSize_cast_le ω
      _ ≤ 6 * (3 * ω) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (max_le (by linarith) (by linarith)) (by positivity))
          (by norm_num)
      _ ≤ 6 * (3 * ω ^ ((1 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
            (Real.rpow_one 3)
      _ = 18 * ω ^ ((1 : ℝ) / 3) := by ring
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hp0).trans_eq (by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), show (1 : ℝ) / 3 * p = p / 3 by ring])

/-- Under `paretoMeasure 1 1`, `t · P₀(N_{K_3}^* > t) → 1`. -/
theorem tendsto_mul_tail_condExpCopyCount_alphaOne :
    Tendsto (fun t : ℝ ↦ t * (paretoMeasure 1 1).real
      {ω | t < condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength ω})
      atTop (𝓝 1) := by
  let Nstar := condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength
  have hpareto_Ioi : Tendsto (fun t : ℝ ↦ t * (paretoMeasure 1 1).real (Set.Ioi t))
      atTop (𝓝 1) := by
    simpa [Real.rpow_one] using ProbabilityTheory.SmallShape.tendsto_rpow_mul_Ioi_of_Ici
      (tendsto_rpow_mul_paretoMeasure_Ici zero_lt_one)
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [hpareto_Ioi.eventually (lt_mem_nhds hl), eventually_ge_atTop (0 : ℝ)]
      with t ht ht0
    exact ht.trans_le (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ lt_of_lt_of_le hω
      ((le_max_left ω 3).trans ((alphaOnePerturb_bounds ω).1.trans
        (condExpCopyCount_alphaOne_bounds ω).1))) ht0)
  · let c : ℝ := (1 + u⁻¹) / 2
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hc_lt1 : c < 1 := by dsimp [c]; linarith [inv_lt_one_of_one_lt₀ hu]
    have hinv_c_lt_u : c⁻¹ < u := ((inv_lt_inv₀ hc_pos (inv_pos.mpr hu_pos)).mpr
      (by dsimp [c]; linarith [inv_lt_one_of_one_lt₀ hu])).trans_eq (inv_inv u)
    have hδ : 0 < (1 - c) / 4 := by linarith
    have hlog_inv : Tendsto (fun K : ℝ ↦ (Real.log K)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hrpow_neg : Tendsto (fun K : ℝ ↦ 99 * K ^ (-((1 : ℝ) / 3))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (99 : ℝ))).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <| Filter.Eventually.and
      (hlog_inv.eventually (gt_mem_nhds hδ)) (hrpow_neg.eventually (gt_mem_nhds hδ))
    let K : ℝ := max K₀ 3
    obtain ⟨hK_log, hK_rpow⟩ := hK₀ K (le_max_left K₀ 3)
    have hK3 : 3 ≤ K := le_max_right K₀ 3
    have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK3
    have hscaled : Tendsto (fun t : ℝ ↦ c⁻¹ * ((c * t) * (paretoMeasure 1 1).real
        (Set.Ioi (c * t)))) atTop (𝓝 c⁻¹) := by
      simpa using (tendsto_const_nhds (x := c⁻¹)).mul
        (hpareto_Ioi.comp (tendsto_id.const_mul_atTop hc_pos))
    filter_upwards [hscaled.eventually (gt_mem_nhds hinv_c_lt_u),
      eventually_gt_atTop (101 * K)] with t ht_sc htK
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) htK.le
    have hsub : {ω : ℝ | t < Nstar ω} ⊆ Set.Ioi (c * t) := by
      intro ω hω; by_contra hle
      have hω_ct : ω ≤ c * t := not_lt.mp hle
      have hbd := (condExpCopyCount_alphaOne_bounds ω).2
      by_cases hωK : ω ≤ K
      · have hmK : max ω 3 ≤ K := max_le hωK hK3
        have hψK : alphaOnePerturb ω ≤ 2 * K := (alphaOnePerturb_bounds ω).2.trans (by linarith)
        have hrK : (max ω 3) ^ ((2 : ℝ) / 3) ≤ K :=
          (Real.rpow_le_rpow (by positivity) hmK (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
              (Real.rpow_one K))
        linarith [show t < Nstar ω from hω]
      · have hK_lt_ω : K < ω := lt_of_not_ge hωK
        have hω_pos : 0 < ω := hK_pos.trans hK_lt_ω
        have hm_eq : max ω 3 = ω := max_eq_left (hK3.trans hK_lt_ω.le)
        have hlog_ω : (Real.log ω)⁻¹ < (1 - c) / 4 :=
          ((inv_lt_inv₀ (zero_lt_one.trans (one_lt_log_three.trans_le
              (Real.log_le_log (by norm_num) (hK3.trans hK_lt_ω.le))))
            (zero_lt_one.trans (one_lt_log_three.trans_le
              (Real.log_le_log (by norm_num) hK3)))).mpr
            (Real.log_lt_log hK_pos hK_lt_ω)).trans hK_log
        have hrpow_ω : 99 * ω ^ ((2 : ℝ) / 3) ≤ ω * ((1 - c) / 4) := by
          have hinv_le : ω ^ (-((1 : ℝ) / 3)) ≤ K ^ (-((1 : ℝ) / 3)) := by
            rw [Real.rpow_neg hω_pos.le, Real.rpow_neg hK_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos _)
              (Real.rpow_le_rpow hK_pos.le hK_lt_ω.le (by positivity))
          rw [show ω ^ ((2 : ℝ) / 3) = ω * ω ^ (-((1 : ℝ) / 3)) by
            rw [show ω * ω ^ (-((1 : ℝ) / 3)) = ω ^ (1 : ℝ) * ω ^ (-((1 : ℝ) / 3)) by
              rw [Real.rpow_one], ← Real.rpow_add hω_pos]; norm_num]; nlinarith
        have hψ_ω : alphaOnePerturb ω ≤ ω * (1 + (1 - c) / 4) := by
          rw [alphaOnePerturb_apply, hm_eq]; nlinarith
        have hN_ω : Nstar ω ≤ c * t * (1 + (1 - c) / 2) := by
          rw [hm_eq] at hbd
          exact (by linarith : Nstar ω ≤ ω * (1 + (1 - c) / 2)).trans
            (mul_le_mul_of_nonneg_right hω_ct (by linarith))
        have hct_lt : c * (1 + (1 - c) / 2) < 1 := by
          have : 1 - c * (1 + (1 - c) / 2) = (1 - c) * (1 - c / 2) := by ring
          nlinarith
        linarith [hN_ω.trans_lt (by nlinarith : c * t * (1 + (1 - c) / 2) < t),
          show t < Nstar ω from hω]
    have h1 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := paretoMeasure 1 1) hsub) ht_pos.le
    have heq : c⁻¹ * ((c * t) * (paretoMeasure 1 1).real (Set.Ioi (c * t))) =
        t * (paretoMeasure 1 1).real (Set.Ioi (c * t)) := by field_simp [hc_pos.ne']
    exact h1.trans_lt (heq ▸ ht_sc)

/-- Under `paretoMeasure 1 1`, `t ^ 3 · P₀(X > t) → 6`. -/
theorem tendsto_cube_mul_tail_alphaOneLayerSize :
    Tendsto (fun t : ℝ ↦ t ^ (3 : ℝ) * (paretoMeasure 1 1).real
      {ω | t < (alphaOneLayerSize ω : ℝ)}) atTop (𝓝 6) := by
  have htail : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * (paretoMeasure 1 1).real
      {ω | y < condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength ω})
      atTop (𝓝 1) := by simpa only [Real.rpow_one] using tendsto_mul_tail_condExpCopyCount_alphaOne
  have hu₂ : Tendsto (fun t : ℝ ↦ ((t - 2) ^ 3 / 6) / ((1 / 6 : ℝ) * t ^ (3 : ℝ)))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ ↦ 1 - 2 / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hsub
    refine (by simpa using hsub.pow 3 : Tendsto (fun t : ℝ ↦ (1 - 2 / t) ^ 3) atTop (𝓝 1)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only; rw [Real.rpow_ofNat]; field_simp [ht.ne']
  have hres := tendsto_rpow_mul_of_asymp_sandwich (a := 1 / 6) (β := 3) (by norm_num) (by norm_num)
    htail (fun t ↦ {ω | t < (alphaOneLayerSize ω : ℝ)})
    (tendsto_rpow_add_div_self (by norm_num) (by norm_num) 0) hu₂ ?_
  · have h6 : (1 : ℝ) * (1 / 6 : ℝ) ^ (-(1 : ℝ)) = 6 := by
      rw [one_mul, Real.rpow_neg (by positivity), Real.rpow_one]; norm_num
    rwa [mul_one, h6] at hres
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht2
    have ht_sub : 0 < t - 2 := by linarith
    refine ⟨fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
    · have hω' : (1 / 6 : ℝ) * t ^ (3 : ℝ) + 0 < condExpCopyCount (completeGraph (Fin 3))
          alphaOneLayerSize alphaOneLayerStrength ω := hω
      rw [add_zero, Real.rpow_ofNat, condExpCopyCount_completeGraph_fin_three,
        alphaOneLayerStrength_apply] at hω'
      simp only [Set.Icc.coe_one, one_pow, mul_one] at hω'
      have hch := six_mul_choose_three_le_cube (alphaOneLayerSize ω)
      change t < (alphaOneLayerSize ω : ℝ)
      by_contra hge; linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) (not_lt.mp hge) 3]
    · have hω' : t < (alphaOneLayerSize ω : ℝ) := hω
      let c : ℕ := ⌈(6 * alphaOnePerturb ω) ^ ((1 : ℝ) / 3)⌉₊
      have htc : t - 2 < (c : ℝ) := by
        have : (alphaOneLayerSize ω : ℝ) = (c : ℝ) + 2 := by simp [alphaOneLayerSize_apply, c]
        linarith
      have hcube : (t - 2) ^ 3 < 6 * ((c + 2).choose 3 : ℝ) := by
        rw [six_mul_choose_three c]
        nlinarith [pow_lt_pow_left₀ htc ht_sub.le (by decide : 3 ≠ 0), Nat.cast_nonneg (α := ℝ) c]
      change (t - 2) ^ 3 / 6 < condExpCopyCount (completeGraph (Fin 3))
        alphaOneLayerSize alphaOneLayerStrength ω
      rw [condExpCopyCount_completeGraph_fin_three, alphaOneLayerStrength_apply,
        show alphaOneLayerSize ω = c + 2 by simp [alphaOneLayerSize_apply, c]]
      simp only [Set.Icc.coe_one, one_pow, mul_one]; linarith

private lemma setIntegral_Ioc_pareto_add_div_log {S : ℝ} (hS : 3 ≤ S) :
    ∫ ω in Set.Ioc 3 S, (ω + ω / Real.log ω) ∂(paretoMeasure 1 1) =
      (Real.log S + Real.log (Real.log S)) - (Real.log 3 + Real.log (Real.log 3)) := by
  rw [← integral_indicator measurableSet_Ioc,
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one zero_le_one]
  have hae : (fun x : ℝ ↦ paretoPDFReal 1 1 x •
      (Set.Ioc 3 S).indicator (fun y ↦ y + y / Real.log y) x) =
      (Set.Ioc 3 S).indicator (fun x ↦ x⁻¹ + x⁻¹ / Real.log x) := by
    ext x; rw [smul_eq_mul]; by_cases hx : x ∈ Set.Ioc 3 S
    · have hx_pos : 0 < x := by linarith [hx.1]
      have hpdf : paretoPDFReal 1 1 x = x ^ (-2 : ℝ) := by
        have h1 : ENNReal.ofReal (paretoPDFReal 1 1 x) = paretoPDF 1 1 x := rfl
        rw [paretoPDF_of_le (by linarith [hx.1] : (1 : ℝ) ≤ x)] at h1
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_ofReal (paretoPDFReal_nonneg zero_le_one zero_le_one x),
          ENNReal.toReal_ofReal (by positivity)] at h2
        simpa [show (-(1 + 1) : ℝ) = -2 by norm_num] using h2
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hpdf,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      field_simp [hx_pos.ne']
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [hae, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hS]
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹ + x⁻¹ / Real.log x) (Set.uIcc 3 S) := by
    rw [Set.uIcc_of_le hS]
    have hx_ne : ∀ x ∈ Set.Icc (3 : ℝ) S, x ≠ 0 := fun x hx ↦ by linarith [hx.1]
    exact (continuousOn_id.inv₀ hx_ne).add ((continuousOn_id.inv₀ hx_ne).div
      (Real.continuousOn_log.mono fun x hx ↦ hx_ne x hx) fun x hx ↦
        (zero_lt_one.trans (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hx.1))).ne')
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ Real.log x + Real.log (Real.log x)) (fun x hx ↦ ?_) hcont.intervalIntegrable
  rw [Set.uIcc_of_le hS] at hx
  exact (Real.hasDerivAt_log (by linarith [hx.1])).add
    (Real.hasDerivAt_log_log (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.1]))

private noncomputable abbrev alphaOneNstar : ℝ → ℝ :=
  condExpCopyCount (completeGraph (Fin 3)) alphaOneLayerSize alphaOneLayerStrength

private noncomputable abbrev alphaOneLaw : Measure ℝ := (paretoMeasure 1 1).map alphaOneNstar

private lemma truncatedMean_alphaOne_bounds {R : ℝ} (hR : 400 ≤ R) :
    Real.log (R / 101) + Real.log (Real.log (R / 101)) - (Real.log 3 + Real.log (Real.log 3)) ≤
      truncatedMean alphaOneLaw R ∧
    truncatedMean alphaOneLaw R ≤ Real.log R + Real.log (Real.log R) + 602 := by
  have hmN : Measurable alphaOneNstar := measurable_condExpCopyCount (completeGraph (Fin 3))
    (measurable_alphaOneLayerSize.prodMk measurable_const)
  have hN_nn (ω : ℝ) : 0 ≤ alphaOneNstar ω := by
    linarith [(condExpCopyCount_alphaOne_bounds ω).1,
      (alphaOnePerturb_bounds ω).1, le_max_right ω 3]
  have htrunc_eq : truncatedMean alphaOneLaw R =
      ∫ ω, ({ω : ℝ | alphaOneNstar ω ≤ R}.indicator alphaOneNstar ω) ∂(paretoMeasure 1 1) := by
    have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
      measurableSet_le continuous_abs.measurable measurable_const
    rw [truncatedMean_def, ← integral_indicator hS,
      show ({x : ℝ | |x| ≤ R}.indicator fun x ↦ x) = {x : ℝ | |x| ≤ R}.indicator id from rfl,
      integral_map hmN.aemeasurable (measurable_id.indicator hS).aestronglyMeasurable]
    congr 1 with ω; by_cases hle : alphaOneNstar ω ≤ R
    · have habs : alphaOneNstar ω ∈ {x : ℝ | |x| ≤ R} := by
        change |alphaOneNstar ω| ≤ R; rwa [abs_of_nonneg (hN_nn ω)]
      rw [Set.indicator_of_mem habs, Set.indicator_of_mem hle]; rfl
    · have habs : alphaOneNstar ω ∉ {x : ℝ | |x| ≤ R} := by
        change ¬ |alphaOneNstar ω| ≤ R; rwa [abs_of_nonneg (hN_nn ω)]
      rw [Set.indicator_of_notMem habs, Set.indicator_of_notMem hle]
  rw [htrunc_eq]
  have hint_ind : Integrable ({ω : ℝ | alphaOneNstar ω ≤ R}.indicator alphaOneNstar)
      (paretoMeasure 1 1) :=
    Integrable.of_bound (hmN.indicator (measurableSet_le hmN measurable_const)).aestronglyMeasurable
      R (ae_of_all _ fun ω ↦ by
        rw [Set.indicator_apply]; split_ifs with h
        · rw [Real.norm_of_nonneg (hN_nn ω)]; exact h
        · simp; linarith)
  have hint_Ioc {S : ℝ} (hS : 3 ≤ S) :
      Integrable ((Set.Ioc 3 S).indicator (fun ω ↦ ω + ω / Real.log ω)) (paretoMeasure 1 1) :=
    Integrable.of_bound (((measurable_id.add (measurable_id.div Real.measurable_log)).indicator
      measurableSet_Ioc).aestronglyMeasurable) (2 * S) (ae_of_all _ fun ω ↦ by
        by_cases h : ω ∈ Set.Ioc 3 S
        · have hlog1 := one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h.1.le)
          have hω_pos : 0 < ω := by linarith [h.1]
          rw [Set.indicator_of_mem h, Real.norm_of_nonneg
            (add_nonneg hω_pos.le (div_nonneg hω_pos.le (zero_lt_one.trans hlog1).le))]
          linarith [h.2, div_le_self hω_pos.le hlog1.le]
        · rw [Set.indicator_of_notMem h, norm_zero]; linarith)
  constructor
  · have hS3 : (3 : ℝ) ≤ R / 101 := by linarith
    rw [← setIntegral_Ioc_pareto_add_div_log hS3, ← integral_indicator measurableSet_Ioc]
    refine integral_mono (hint_Ioc hS3) hint_ind fun ω ↦ ?_
    by_cases hω : ω ∈ Set.Ioc 3 (R / 101)
    · have hm_eq : max ω 3 = ω := max_eq_left hω.1.le
      have hbd := condExpCopyCount_alphaOne_bounds ω
      have hψ_eq : alphaOnePerturb ω = ω + ω / Real.log ω := by
        rw [alphaOnePerturb_apply, hm_eq, div_eq_mul_inv]; ring
      have hr_le_ω : ω ^ ((2 : ℝ) / 3) ≤ ω := (Real.rpow_le_rpow_of_exponent_le
        (by linarith [hω.1]) (by norm_num)).trans_eq (Real.rpow_one ω)
      have hN_le_R : alphaOneNstar ω ≤ R := by
        have hψ_le : alphaOnePerturb ω ≤ 2 * ω := by
          have h := (alphaOnePerturb_bounds ω).2; rwa [hm_eq] at h
        have h99 : 99 * (max ω 3) ^ ((2 : ℝ) / 3) ≤ 99 * ω := by rw [hm_eq]; linarith
        linarith [hbd.2, hω.2]
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hN_le_R, ← hψ_eq]; exact hbd.1
    · rw [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun x _ ↦ hN_nn x) ω
  · have hR3 : (3 : ℝ) ≤ R := by linarith
    let g₁ : ℝ → ℝ := (Set.Ioc 3 R).indicator (fun x ↦ x + x / Real.log x)
    let g₂ : ℝ → ℝ := fun ω ↦ 99 * ω ^ ((2 : ℝ) / 3)
    have hint_rpow : Integrable g₂ (paretoMeasure 1 1) :=
      ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one zero_lt_one
        ((2 : ℝ) / 3)).mpr (by norm_num)).const_mul 99
    have hint01 : Integrable (fun ω ↦ (305 : ℝ) + g₁ ω) (paretoMeasure 1 1) :=
      (integrable_const 305).add (hint_Ioc hR3)
    have hmono : ∫ ω, ({ω : ℝ | alphaOneNstar ω ≤ R}.indicator alphaOneNstar ω)
        ∂(paretoMeasure 1 1) ≤ ∫ ω, ((305 + g₁ ω) + g₂ ω) ∂(paretoMeasure 1 1) := by
      refine integral_mono_ae hint_ind (hint01.add hint_rpow) ?_
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1] with ω hω1
      have hω_nn : 0 ≤ ω ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (zero_le_one.trans hω1) _
      by_cases hle : alphaOneNstar ω ≤ R
      · rw [Set.indicator_of_mem hle]
        have hbd := condExpCopyCount_alphaOne_bounds ω
        have hω_le_R : ω ≤ R :=
          (le_max_left ω 3).trans ((alphaOnePerturb_bounds ω).1.trans (hbd.1.trans hle))
        by_cases hω3 : ω ≤ 3
        · have hm3 : max ω 3 = 3 := max_eq_right hω3
          have hψ3 : alphaOnePerturb ω ≤ 6 := by
            have := (alphaOnePerturb_bounds ω).2; rw [hm3] at this; linarith
          have hr3 : (max ω 3) ^ ((2 : ℝ) / 3) ≤ 3 := by
            rw [hm3]; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
              (Real.rpow_one 3)
          dsimp only [g₁, g₂]
          rw [Set.indicator_of_notMem (fun h : ω ∈ Set.Ioc 3 R ↦ not_lt_of_ge hω3 h.1)]
          linarith [hbd.2]
        · have hmem : ω ∈ Set.Ioc 3 R := ⟨lt_of_not_ge hω3, hω_le_R⟩
          have hm_eq : max ω 3 = ω := max_eq_left hmem.1.le
          have hψ_eq : alphaOnePerturb ω = ω + ω / Real.log ω := by
            rw [alphaOnePerturb_apply, hm_eq, div_eq_mul_inv]; ring
          dsimp only [g₁, g₂]; rw [Set.indicator_of_mem hmem]
          have hbd2 := hbd.2; rw [hm_eq, hψ_eq] at hbd2; linarith
      · rw [Set.indicator_of_notMem hle]
        have hind_nn : 0 ≤ g₁ ω := Set.indicator_nonneg (fun x hx ↦ by
          have hlog_pos := zero_lt_one.trans (one_lt_log_three.trans_le
            (Real.log_le_log (by norm_num) hx.1.le))
          have hx_pos : 0 < x := by linarith [hx.1]
          positivity) ω
        dsimp only [g₂]; linarith
    have hrpow_val : ∫ ω : ℝ, g₂ ω ∂(paretoMeasure 1 1) = 297 := by
      dsimp only [g₂]; rw [integral_const_mul, TauCeti.Probability.integral_rpow_paretoMeasure
        zero_lt_one zero_lt_one (by norm_num : (2 : ℝ) / 3 < 1)]; norm_num
    have hg₁ : ∫ ω, g₁ ω ∂(paretoMeasure 1 1) =
        (Real.log R + Real.log (Real.log R)) - (Real.log 3 + Real.log (Real.log 3)) :=
      (integral_indicator measurableSet_Ioc).trans (setIntegral_Ioc_pareto_add_div_log hR3)
    rw [integral_add hint01 hint_rpow, integral_add (integrable_const 305) (hint_Ioc hR3),
      integral_const, probReal_univ, one_smul, hrpow_val, hg₁] at hmono
    linarith [zero_lt_one.trans one_lt_log_three, Real.log_pos one_lt_log_three]

private lemma tendsto_abs_truncatedMean_alphaOne_sub_mul_log_atTop (c : ℝ) :
    Tendsto (fun R : ℝ ↦ |truncatedMean alphaOneLaw R - c * Real.log R|) atTop atTop := by
  by_cases hc : c ≤ 1
  · let C₀ : ℝ := Real.log 101 + Real.log 3 + Real.log (Real.log 3)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C₀)
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 101)))))
    filter_upwards [eventually_ge_atTop (400 : ℝ)] with R hR
    have hlo := (truncatedMean_alphaOne_bounds hR).1
    have hlog_div := Real.log_div (by linarith : R ≠ 0) (by norm_num : (101 : ℝ) ≠ 0)
    have h1mc : 0 ≤ (1 - c) * Real.log R := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    exact (by dsimp [C₀]; linarith : Real.log (Real.log (R / 101)) + (-C₀) ≤ _).trans
      (le_abs_self _)
  · let δ : ℝ := (c - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (Real.log δ + 1 - 602)
      (Real.tendsto_log_atTop.const_mul_atTop hδ))
    filter_upwards [eventually_ge_atTop (400 : ℝ)] with R hR
    have hhi := (truncatedMean_alphaOne_bounds hR).2
    have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
    have hlog_ineq := Real.log_le_sub_one_of_pos (mul_pos hδ hlogR_pos)
    rw [Real.log_mul hδ.ne' hlogR_pos.ne'] at hlog_ineq
    have hdiff : δ * Real.log R + (Real.log δ + 1 - 602) ≤
        c * Real.log R - truncatedMean alphaOneLaw R := by dsimp only [δ] at hlog_ineq ⊢; linarith
    rw [← abs_sub_comm]; exact hdiff.trans (le_abs_self _)

private lemma tendsto_abs_truncatedMean_alphaOne_sub_mul_log_div_atTop (c : ℝ) :
    Tendsto (fun R : ℝ ↦ |truncatedMean alphaOneLaw R - c * Real.log R / R|) atTop atTop := by
  let C₀ : ℝ := Real.log 101 + Real.log 3 + Real.log (Real.log 3)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-C₀)
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [eventually_ge_atTop (max 400 (2 * |c| + 1))] with R hR
  have hR400 : 400 ≤ R := (le_max_left _ _).trans hR
  have hRc : 2 * |c| + 1 ≤ R := (le_max_right _ _).trans hR
  have hlo := (truncatedMean_alphaOne_bounds hR400).1
  have hlog_div := Real.log_div (by linarith : R ≠ 0) (by norm_num : (101 : ℝ) ≠ 0)
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hloglog_nn : 0 ≤ Real.log (Real.log (R / 101)) := Real.log_nonneg
    ((one_lt_log_three.trans_le
      (Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ R / 101))).le)
  have hdiv_le : c * Real.log R / R ≤ (1 / 2 : ℝ) * Real.log R := by
    have h2 : c / R ≤ 1 / 2 := (div_le_iff₀ (by linarith : 0 < R)).mpr
      (by linarith [le_abs_self c, abs_nonneg c])
    calc c * Real.log R / R = (c / R) * Real.log R := by ring
      _ ≤ (1 / 2) * Real.log R := mul_le_mul_of_nonneg_right h2 hlogR_pos.le
  exact (by dsimp [C₀]; linarith : (1 / 2 : ℝ) * Real.log R + (-C₀) ≤ _).trans (le_abs_self _)

private lemma tendstoInDistribution_superposition_alphaOne_of_layerSample
    {Ω' : Type*} [MeasurableSpace Ω'] (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (P' : Measure Ω') [IsProbabilityMeasure P'] {f : LayerSample ℝ → ℝ} (hf : Measurable f)
    {Z : Ω' → ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map f).real (Set.Ici y)) atTop (𝓝 1))
    (hLeft : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map f).real (Set.Iic (-y))) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution
      (fun k (ω : SuperpositionSpace ℝ (k + 3)) ↦ ((∑ i ∈ Finset.range (k + 3), f (ω.1 i)) -
        ((k + 3 : ℕ) : ℝ) * truncatedMean ((layerMeasure P₀).map f) ((k + 3 : ℕ) : ℝ)) /
        ((k + 3 : ℕ) : ℝ))
      atTop Z (fun k ↦ superpositionMeasure P₀ (k + 3)) P' := by
  let μ : Measure ℝ := (layerMeasure P₀).map f
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let P_inf : Measure (ℕ → LayerSample ℝ) := Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀
  let Y : ℕ → (ℕ → LayerSample ℝ) → ℝ := fun i x ↦ f (x i)
  have hInd : iIndepFun Y P_inf := iIndepFun_infinitePi (P := fun _ ↦ layerMeasure P₀) fun _ ↦ hf
  have hLaw (i : ℕ) : HasLaw (Y i) μ P_inf := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ layerMeasure P₀) i
    refine ⟨(hf.comp hmp.measurable).aemeasurable, ?_⟩
    change P_inf.map (f ∘ Function.eval i) = μ; rw [← Measure.map_map hf hmp.measurable, hmp.map_eq]
  have hZ1 : HasLaw Z (stableAttrOneMeasure 1 1 (1 * (1 - Real.eulerMascheroniConstant))) P' := by
    simpa only [one_mul] using hZ
  have hclt := tendstoInDistribution_stable_one_of_right_tail zero_lt_one hInd hLaw hRight hLeft hZ1
  have hm_atTop : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
    (Filter.tendsto_add_atTop_iff_nat 3).mpr tendsto_id
  refine TendstoInDistribution.of_tendsto_charFun
    (fun k ↦ (((Finset.measurable_sum _ fun i _ ↦
      hf.comp ((measurable_pi_apply i).comp measurable_fst)).sub measurable_const).div_const
        _).aemeasurable) hZ.aemeasurable fun t ↦ ?_
  refine (((tendstoInDistribution_iff_tendsto_charFun
    hclt.forall_aemeasurable hZ.aemeasurable).mp hclt t).comp hm_atTop).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; congr 1
  let g : (ℕ → LayerSample ℝ) → ℝ := fun x ↦ ((k + 3 : ℕ) : ℝ)⁻¹ *
    (∑ i ∈ Finset.range (k + 3), Y i x - ((k + 3 : ℕ) : ℝ) * truncatedMean μ ((k + 3 : ℕ) : ℝ))
  have hmg : Measurable g := measurable_const.mul
    ((Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)).sub measurable_const)
  have hcomp : (fun ω : SuperpositionSpace ℝ (k + 3) ↦
      ((∑ i ∈ Finset.range (k + 3), f (ω.1 i)) -
        ((k + 3 : ℕ) : ℝ) * truncatedMean μ ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ)) =
      g ∘ Prod.fst := by
    ext ω; simp only [Function.comp_apply, g, Y, div_eq_inv_mul]
  have hfst : (superpositionMeasure P₀ (k + 3)).map Prod.fst = P_inf := by
    rw [superpositionMeasure_def]; exact measurePreserving_fst.map_eq
  rw [hcomp, ← Measure.map_map hmg measurable_fst, hfst]

private lemma tendstoInDistribution_alphaOne_truncatedMean
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant)) P') :
    TendstoInDistribution (fun k ω ↦ (sumCondExpCopyCount (completeGraph (Fin 3))
        alphaOneLayerSize alphaOneLayerStrength (k + 3) ω -
      ((k + 3 : ℕ) : ℝ) * truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
      atTop Z (fun k ↦ superpositionMeasure (paretoMeasure 1 1) (k + 3)) P' ∧
    TendstoInDistribution (fun k ω ↦ ((superpositionCopyCount (completeGraph (Fin 3))
        alphaOneLayerSize alphaOneLayerStrength (k + 3) (k + 3) ω : ℝ) -
      ((k + 3 : ℕ) : ℝ) * truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
      atTop Z (fun k ↦ superpositionMeasure (paretoMeasure 1 1) (k + 3)) P' := by
  let P₀ : Measure ℝ := paretoMeasure 1 1; let F := completeGraph (Fin 3)
  let X := alphaOneLayerSize; let Q := alphaOneLayerStrength
  have hXQ : Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) :=
    measurable_alphaOneLayerSize.prodMk measurable_const
  have hm_Nstar : Measurable alphaOneNstar := measurable_condExpCopyCount F hXQ
  let fStar : LayerSample ℝ → ℝ := fun s ↦ alphaOneNstar s.1
  have hm_fStar : Measurable fStar := hm_Nstar.comp measurable_fst
  have hmap_fStar : (layerMeasure P₀).map fStar = alphaOneLaw := by
    change (layerMeasure P₀).map (alphaOneNstar ∘ Prod.fst) = P₀.map alphaOneNstar
    rw [layerMeasure_def, ← Measure.map_map hm_Nstar measurable_fst, measurePreserving_fst.map_eq]
  have hRightS : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map fStar).real (Set.Ici y))
      atTop (𝓝 1) := by
    rw [hmap_fStar]
    have h1 : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * alphaOneLaw.real (Set.Ioi y)) atTop (𝓝 1) :=
      tendsto_mul_tail_condExpCopyCount_alphaOne.congr fun y ↦ by
        rw [Real.rpow_one, map_measureReal_apply hm_Nstar measurableSet_Ioi]; rfl
    have _ : IsProbabilityMeasure alphaOneLaw :=
      (Measure.isProbabilityMeasure_map_iff hm_Nstar.aemeasurable).mpr inferInstance
    simpa only [Real.rpow_one] using tendsto_rpow_mul_Ici_of_Ioi h1
  have hLeftS : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map fStar).real (Set.Iic (-y)))
      atTop (𝓝 0) := by
    rw [hmap_fStar]
    refine tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun y _ ↦ ?_
    have hemp : alphaOneNstar ⁻¹' Set.Iic (-y) = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      linarith [(condExpCopyCount_alphaOne_bounds ω).1,
        (alphaOnePerturb_bounds ω).1, le_max_right ω 3]
    dsimp only
    rw [map_measureReal_apply hm_Nstar measurableSet_Iic, hemp, measureReal_empty, mul_zero]
  have hS_star : TendstoInDistribution (fun k ω ↦ (sumCondExpCopyCount F X Q (k + 3) ω -
      ((k + 3 : ℕ) : ℝ) * truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
      atTop Z (fun k ↦ superpositionMeasure P₀ (k + 3)) P' := by
    have h := tendstoInDistribution_superposition_alphaOne_of_layerSample P₀ P' hm_fStar
      hRightS hLeftS hZ
    rwa [hmap_fStar] at h
  refine ⟨hS_star, ?_⟩
  let fNF : LayerSample ℝ → ℝ := fun s ↦ (singleCopyCount F X Q s : ℝ)
  have hm_fNF : Measurable fNF :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hF2 : F.IsVertexConnected 2 := isVertexConnected_two_completeGraph le_rfl
  have hconn : F.Connected := hF2.connected (by decide)
  have hRightW : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map fNF).real (Set.Ici y))
      atTop (𝓝 1) := by
    have htail1 : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * P₀.real {ω₀ | y < alphaOneNstar ω₀})
        atTop (𝓝 1) := by
      simpa only [Real.rpow_one] using tendsto_mul_tail_condExpCopyCount_alphaOne
    simpa only [Real.rpow_one] using tendsto_rpow_mul_singleCopyCount_Ici P₀ F (by simp)
      SimpleGraph.isDensityBalanced_completeGraph_fin_three hconn hXQ
      zero_lt_one zero_lt_one one_lt_two htail1
  have hLeftW : Tendsto (fun y : ℝ ↦ y * ((layerMeasure P₀).map fNF).real (Set.Iic (-y)))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_singleCopyCount_Iic_neg P₀ F hXQ 1
  have hSF : TendstoInDistribution (fun k ω ↦ ((sumLayerCopyCount F X Q (k + 3) ω : ℝ) -
      ((k + 3 : ℕ) : ℝ) * truncatedMean ((layerMeasure P₀).map fNF) ((k + 3 : ℕ) : ℝ)) /
      ((k + 3 : ℕ) : ℝ)) atTop Z (fun k ↦ superpositionMeasure P₀ (k + 3)) P' := by
    convert tendstoInDistribution_superposition_alphaOne_of_layerSample P₀ P' hm_fNF
      hRightW hLeftW hZ using 1
    ext k ω; simp [sumLayerCopyCount_def, layerCopyCount_def, fNF]
  have hm_atTop : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
    (Filter.tendsto_add_atTop_iff_nat 3).mpr tendsto_id
  have hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ :=
    (integrable_rpow_alphaOneLayerSize zero_le_one (by norm_num)).congr
      (ae_of_all _ fun _ ↦ Real.rpow_one _)
  have hdiv : Tendsto (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ (div_self (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0)).symm
  have hpoly : Tendsto (fun k ↦ ((k + 3 : ℕ) : ℝ) ^ ((Fintype.card (Fin 3) : ℝ) - 1) *
      expectedPolyColorings F X Q (k + 3) (k + 3) P₀) atTop (𝓝 0) := by
    simpa [Fintype.card_fin] using tendsto_expectedPolyColorings_completeGraph (k := 3) le_rfl
      P₀ hXQ hm_atTop (isBigO_of_tendsto_div hm_atTop hdiv) zero_lt_one (fun r hr ↦ by
        simp only [Q, alphaOneLayerStrength_apply, Set.Icc.coe_one, one_pow, mul_one]
        exact integrable_rpow_alphaOneLayerSize
          (by fin_cases hr <;> norm_num) (by fin_cases hr <;> norm_num))
  have hcouple := fun ε (hε : 0 < ε) ↦ tendstoInMeasure_div_rpow_superposition_sub_sum P₀ hF2 hXQ
    hXint hm_atTop zero_lt_one hdiv zero_lt_one hpoly hε
  have htrunc_diff :=
    (tendsto_truncatedMean_singleCopyCount_sub_condExpCopyCount_zero P₀ F (by simp)
      SimpleGraph.isDensityBalanced_completeGraph_fin_three hconn hXQ zero_lt_one
      tendsto_mul_tail_condExpCopyCount_alphaOne).comp (tendsto_natCast_atTop_atTop.comp hm_atTop)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hSF (fun k ↦ by
    have hfn : (fun ω : SuperpositionSpace ℝ (k + 3) ↦
        (superpositionCopyCount F X Q (k + 3) (k + 3) ω : ℝ)) =
      (fun G : SimpleGraph (Fin (k + 3)) ↦ (G.copyCount F : ℝ)) ∘
        superpositionGraph X Q (k + 3) (k + 3) :=
      funext fun _ ↦ by simp [superpositionCopyCount_def]
    have hm_sup : Measurable (fun ω : SuperpositionSpace ℝ (k + 3) ↦
        (superpositionCopyCount F X Q (k + 3) (k + 3) ω : ℝ)) := by
      rw [hfn]; exact (measurable_of_countable _).comp (measurable_superpositionGraph hXQ _ _)
    exact ((hm_sup.sub measurable_const).div_const _).aemeasurable) fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have ht_small : ∀ᶠ k : ℕ in atTop, |truncatedMean ((layerMeasure P₀).map fNF) ((k + 3 : ℕ) : ℝ) -
      truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ)| < ε / 2 := by
    filter_upwards [htrunc_diff.eventually (Metric.ball_mem_nhds 0 hε2)] with k hk
    simpa [Function.comp_apply, Real.dist_eq, fNF] using hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcouple (ε / 2) hε2)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [ht_small] with k hk; refine measureReal_mono fun ω hω ↦ ?_
  let mk : ℝ := ((k + 3 : ℕ) : ℝ); let Slay : ℝ := (sumLayerCopyCount F X Q (k + 3) ω : ℝ)
  let Nsup : ℝ := (superpositionCopyCount F X Q (k + 3) (k + 3) ω : ℝ)
  let Δc : ℝ := truncatedMean ((layerMeasure P₀).map fNF) mk - truncatedMean alphaOneLaw mk
  have hmk_pos : 0 < mk := by positivity
  have hdecomp : ((Nsup - mk * truncatedMean alphaOneLaw mk) / mk) -
      ((Slay - mk * truncatedMean ((layerMeasure P₀).map fNF) mk) / mk) =
      ((Nsup - Slay) / mk) + Δc := by dsimp [Δc]; field_simp [hmk_pos.ne']; ring
  have hdist_ge : ε ≤ dist ((Nsup - mk * truncatedMean alphaOneLaw mk) / mk)
      ((Slay - mk * truncatedMean ((layerMeasure P₀).map fNF) mk) / mk) := hω
  rw [Real.dist_eq, hdecomp] at hdist_ge
  have htri := abs_add_le ((Nsup - Slay) / mk) Δc
  change ε / 2 ≤ |(Nsup - Slay) / mk ^ (1 : ℝ)|
  rw [Real.rpow_one]; linarith [show |Δc| < ε / 2 from hk]

/-- **Counterexample to `α = 1` logarithmic centering `B_m` in Theorem 2 and Corollary 1(ii)**:
on `F = completeGraph (Fin 3)`, `P₀ = paretoMeasure 1 1`, `X = alphaOneLayerSize`, `Q ≡ 1`, every
standing and stated hypothesis holds at `α = 1, a = 1, γ = 3, b = 6`, canonical truncated-mean
centering `B_m = m · truncatedMean(Law N_F^*, m)` converges to `G_{1, 1}`, and for every `c : ℝ` and
target `Z'`, neither `B_m = c log m` nor `B_m = m c log m` converges on `S_F^*` or `𝒩_F`. -/
theorem exists_counterexample_alpha_one_log_centering :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℝ → ℕ) (Q : ℝ → unitInterval),
      (completeGraph (Fin 3)).IsVertexConnected 2 ∧ (completeGraph (Fin 3)).IsDensityBalanced ∧
      3 ≤ Fintype.card (Fin 3) ∧ Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) ∧ IndepFun X Q P₀ ∧
      0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ∧ Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ ∧
      Tendsto (fun t : ℝ ↦ t * P₀.real
        {ω₀ | t < condExpCopyCount (completeGraph (Fin 3)) X Q ω₀}) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ t ^ (3 : ℝ) * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 6) ∧
      (∀ s ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
        Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (1 + (s : ℝ) *
          (1 - 1 / (1 * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ)))) * (Q ω₀ : ℝ) ^ s) P₀) ∧
      1 + ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) *
          (1 - 1 / (1 * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ))) < 3 ∧
      (∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
        HasLaw Z (stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant)) P' →
        TendstoInDistribution (fun k ω ↦
          ((superpositionCopyCount (completeGraph (Fin 3)) X Q (k + 3) (k + 3) ω : ℝ) -
            ((k + 3 : ℕ) : ℝ) *
              truncatedMean (P₀.map (condExpCopyCount (completeGraph (Fin 3)) X Q))
                ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
          atTop Z (fun k ↦ superpositionMeasure P₀ (k + 3)) P') ∧
      ∀ (c : ℝ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z' : Ω' → ℝ),
        ¬ TendstoInDistribution (fun k ω ↦ (sumCondExpCopyCount (completeGraph (Fin 3)) X Q (k + 3)
            ω - c * Real.log ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
          atTop Z' (fun k ↦ superpositionMeasure P₀ (k + 3)) P' ∧
        ¬ TendstoInDistribution (fun k ω ↦ (sumCondExpCopyCount (completeGraph (Fin 3)) X Q (k + 3)
            ω - ((k + 3 : ℕ) : ℝ) * (c * Real.log ((k + 3 : ℕ) : ℝ))) / ((k + 3 : ℕ) : ℝ))
          atTop Z' (fun k ↦ superpositionMeasure P₀ (k + 3)) P' ∧
        ¬ TendstoInDistribution (fun k ω ↦ ((superpositionCopyCount (completeGraph (Fin 3)) X Q
            (k + 3) (k + 3) ω : ℝ) - c * Real.log ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ))
          atTop Z' (fun k ↦ superpositionMeasure P₀ (k + 3)) P' ∧
        ¬ TendstoInDistribution (fun k ω ↦ ((superpositionCopyCount (completeGraph (Fin 3)) X Q
            (k + 3) (k + 3) ω : ℝ) - ((k + 3 : ℕ) : ℝ) * (c * Real.log ((k + 3 : ℕ) : ℝ))) /
            ((k + 3 : ℕ) : ℝ))
          atTop Z' (fun k ↦ superpositionMeasure P₀ (k + 3)) P' := by
  refine ⟨paretoMeasure 1 1, inferInstance, alphaOneLayerSize, alphaOneLayerStrength,
    isVertexConnected_two_completeGraph le_rfl,
    SimpleGraph.isDensityBalanced_completeGraph_fin_three,
    by simp, measurable_alphaOneLayerSize.prodMk measurable_const,
    by rw [alphaOneLayerStrength_def]; exact indepFun_const_right alphaOneLayerSize 1, ?_,
    (integrable_rpow_alphaOneLayerSize zero_le_one (by norm_num)).congr
      (ae_of_all _ fun _ ↦ Real.rpow_one _),
    tendsto_mul_tail_condExpCopyCount_alphaOne, tendsto_cube_mul_tail_alphaOneLayerSize,
    ?_, ?_, ?_, ?_⟩
  · have hset : {ω₀ : ℝ | (0 : ℝ) < (alphaOneLayerStrength ω₀ : ℝ)} = Set.univ := by ext ω₀; simp
    rw [hset, probReal_univ]; exact zero_lt_one
  · intro s hs
    simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three,
      alphaOneLayerStrength_apply, Set.Icc.coe_one, one_pow, mul_one] at hs ⊢
    exact integrable_rpow_alphaOneLayerSize
      (by fin_cases hs <;> norm_num) (by fin_cases hs <;> norm_num)
  · simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three]; norm_num
  · intro Ω' _ P' _ Z hZ; exact (tendstoInDistribution_alphaOne_truncatedMean P' hZ).2
  · intro c Ω' _ P' _ Z'
    let P_lim : Measure ℝ := stableAttrOneMeasure 1 1 (1 - Real.eulerMascheroniConstant)
    have _ : IsProbabilityMeasure P_lim :=
      isProbabilityMeasure_stableAttrOneMeasure (by norm_num) 1 _
    obtain ⟨hS_pos, hN_pos⟩ := tendstoInDistribution_alphaOne_truncatedMean P_lim
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hm_atTop : Tendsto (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((Filter.tendsto_add_atTop_iff_nat 3).mpr tendsto_id)
    have hd_lit := (tendsto_abs_truncatedMean_alphaOne_sub_mul_log_div_atTop c).comp hm_atTop
    have hd_mul : Tendsto (fun k : ℕ ↦ |truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ) -
        ((k + 3 : ℕ) : ℝ) * (c * Real.log ((k + 3 : ℕ) : ℝ)) / ((k + 3 : ℕ) : ℝ)|) atTop atTop :=
      ((tendsto_abs_truncatedMean_alphaOne_sub_mul_log_atTop c).comp hm_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [mul_div_cancel_left₀ _ (by positivity)]
    have hsplit (A : (k : ℕ) → SuperpositionSpace ℝ (k + 3) → ℝ) (b : ℕ → ℝ) :
        (fun k ω ↦ (A k ω - b k) / ((k + 3 : ℕ) : ℝ)) = fun k ω ↦
          (A k ω - ((k + 3 : ℕ) : ℝ) * truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ)) /
            ((k + 3 : ℕ) : ℝ) + (truncatedMean alphaOneLaw ((k + 3 : ℕ) : ℝ) -
              b k / ((k + 3 : ℕ) : ℝ)) := by
      ext k ω; have hk : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]; ring
    rw [hsplit _ (fun k ↦ c * Real.log ((k + 3 : ℕ) : ℝ)),
      hsplit _ (fun k ↦ ((k + 3 : ℕ) : ℝ) * (c * Real.log ((k + 3 : ℕ) : ℝ))),
      hsplit _ (fun k ↦ c * Real.log ((k + 3 : ℕ) : ℝ)),
      hsplit _ (fun k ↦ ((k + 3 : ℕ) : ℝ) * (c * Real.log ((k + 3 : ℕ) : ℝ)))]
    exact ⟨not_tendstoInDistribution_add_of_tendsto_abs_atTop hS_pos hd_lit,
      not_tendstoInDistribution_add_of_tendsto_abs_atTop hS_pos hd_mul,
      not_tendstoInDistribution_add_of_tendsto_abs_atTop hN_pos hd_lit,
      not_tendstoInDistribution_add_of_tendsto_abs_atTop hN_pos hd_mul⟩

end AlphaOneCenteringCounterexample

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses (`K_3`) -/

section ParetoCliqueThreeWitnesses

/-- Unbounded integer community size `X(ω) = ⌊max(ω, 1)⌋ + 2` on `ℝ`. -/
noncomputable def paretoCliqueLayerSize (ω : ℝ) : ℕ := ⌊max ω 1⌋₊ + 2

theorem paretoCliqueLayerSize_def : paretoCliqueLayerSize = fun ω : ℝ ↦ ⌊max ω 1⌋₊ + 2 := by rfl

@[simp]
theorem paretoCliqueLayerSize_apply (ω : ℝ) : paretoCliqueLayerSize ω = ⌊max ω 1⌋₊ + 2 := by rfl

/-- Constant interior edge density `Q ≡ 1 / 2` on `ℝ`. -/
noncomputable def halfLayerStrength : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩

theorem halfLayerStrength_def :
    halfLayerStrength = fun _ : ℝ ↦ (⟨1 / 2, by norm_num⟩ : unitInterval) := by rfl

@[simp]
theorem halfLayerStrength_apply (ω : ℝ) : (halfLayerStrength ω : ℝ) = 1 / 2 := by rfl

@[fun_prop]
private lemma measurable_paretoCliqueLayerSize : Measurable paretoCliqueLayerSize := by
  rw [paretoCliqueLayerSize_def]
  exact (Nat.measurable_floor.comp (continuous_id.max continuous_const).measurable).add
    measurable_const

private lemma integrable_rpow_paretoCliqueLayerSize {γ p : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ p) (hpγ : p < γ) :
    Integrable (fun ω ↦ (paretoCliqueLayerSize ω : ℝ) ^ p) (paretoMeasure 1 γ) := by
  have hint_id : Integrable (fun ω : ℝ ↦ ω ^ p) (paretoMeasure 1 γ) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hγ p).mpr hpγ
  have hm : AEStronglyMeasurable (fun ω ↦ (paretoCliqueLayerSize ω : ℝ) ^ p) (paretoMeasure 1 γ) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      measurable_paretoCliqueLayerSize).pow_const p).aestronglyMeasurable
  refine Integrable.mono' (hint_id.const_mul ((3 : ℝ) ^ p)) hm ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 γ] with ω hω1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p)]
  have hfl : (⌊max ω 1⌋₊ : ℝ) ≤ ω := by
    rw [max_eq_left hω1]; exact Nat.floor_le (zero_le_one.trans hω1)
  have hle : (paretoCliqueLayerSize ω : ℝ) ≤ 3 * ω := by
    simp only [paretoCliqueLayerSize_apply, Nat.cast_add, Nat.cast_ofNat]; linarith
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hp0).trans_eq
    (Real.mul_rpow (by norm_num) (zero_le_one.trans hω1))

/-- For every `γ > 0`, `paretoCliqueLayerSize` is unbounded under `paretoMeasure 1 γ`. -/
theorem measureReal_gt_paretoCliqueLayerSize_pos {γ : ℝ} (hγ : 0 < γ) (M : ℕ) :
    0 < (paretoMeasure 1 γ).real {ω | M < paretoCliqueLayerSize ω} := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 γ) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hγ
  have hsub : Set.Ioi ((M : ℝ) + 1) ⊆ {ω : ℝ | M < paretoCliqueLayerSize ω} := by
    intro ω (hω : (M : ℝ) + 1 < ω)
    have h1 : 1 ≤ ω := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hfl : M ≤ ⌊max ω 1⌋₊ := by rw [max_eq_left h1]; exact Nat.le_floor (by linarith)
    change M < ⌊max ω 1⌋₊ + 2; omega
  have hm1 : 1 ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hIoi_pos : 0 < (paretoMeasure 1 γ).real (Set.Ioi ((M : ℝ) + 1)) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hγ ((M : ℝ) + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hm1)), sub_sub_cancel]
    exact Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) γ
  exact hIoi_pos.trans_le (measureReal_mono hsub)

private lemma copyCount_completeGraph_three_eq_zero_of_not_adj
    {G : SimpleGraph (Fin 3)} (h : ¬ G.Adj 0 1) : G.copyCount (completeGraph (Fin 3)) = 0 := by
  by_contra hne
  obtain ⟨f⟩ := (SimpleGraph.copyCount_pos).mp (Nat.pos_of_ne_zero hne)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective f.injective
  obtain ⟨i, hi⟩ := hsurj 0
  obtain ⟨j, hj⟩ := hsurj 1
  have hij : i ≠ j := fun heq ↦ absurd (hi.symm.trans (heq ▸ hj)) (by decide)
  have hadj : G.Adj (f i) (f j) := f.toHom.map_adj (by simp [hij])
  rw [hi, hj] at hadj; exact h hadj

/-- Strictly positive variance `0 < Var[N_{K_3}]` for the unbounded Pareto-`7` normal witness. -/
theorem variance_pos_paretoClique_normal :
    0 < Var[fun ω ↦ (singleCopyCount (completeGraph (Fin 3))
      paretoCliqueLayerSize halfLayerStrength ω : ℝ); layerMeasure (paretoMeasure 1 7)] := by
  let P₀ : Measure ℝ := paretoMeasure 1 7
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let F := completeGraph (Fin 3)
  let X := paretoCliqueLayerSize
  let Q := halfLayerStrength
  have hXQ : Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) :=
    measurable_paretoCliqueLayerSize.prodMk measurable_const
  let f : LayerSample ℝ → ℝ := fun ω ↦ (singleCopyCount F X Q ω : ℝ)
  have hmf : Measurable f :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hmem2 : MemLp f 2 (layerMeasure P₀) := by
    rw [memLp_two_singleCopyCount_iff_integrable_pow P₀
      SimpleGraph.isDensityBalanced_completeGraph_fin_three hXQ]
    exact ((integrable_rpow_paretoCliqueLayerSize (γ := 7) (p := 6) (by norm_num) (by norm_num)
      (by norm_num)).mul_const ((1 / 2 : ℝ) ^ (2 * F.edgeSet.ncard))).congr
        (ae_of_all _ fun _ ↦ by simp [F, X, Q])
  have hmean_ge : (1 / 8 : ℝ) ≤ ∫ ω, f ω ∂(layerMeasure P₀) := by
    change (1 / 8 : ℝ) ≤ ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)
    rw [integral_singleCopyCount_eq_integral_condExpCopyCount P₀ F hXQ,
      show (1 / 8 : ℝ) = ∫ _, (1 / 8 : ℝ) ∂P₀ by rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono (integrable_const _)
      ((integrable_singleCopyCount_iff P₀ F hXQ).mp (hmem2.integrable one_le_two)) fun ω₀ ↦ ?_
    rw [condExpCopyCount_completeGraph_fin_three, halfLayerStrength_apply]
    have hx3 : 3 ≤ paretoCliqueLayerSize ω₀ := by
      rw [paretoCliqueLayerSize_apply]
      have : 1 ≤ ⌊max ω₀ 1⌋₊ := Nat.le_floor (by simp)
      omega
    have hch1 : (1 : ℝ) ≤ ((paretoCliqueLayerSize ω₀).choose 3 : ℝ) := by
      exact_mod_cast Nat.choose_pos hx3
    nlinarith
  let B₀ : Set (LayerSample ℝ) :=
    Set.Ioc 1 (3 / 2) ×ˢ {u : Sym2 ℕ → ℝ | (1 / 2 : ℝ) ≤ u s(0, 1)}
  have hmB₀ : MeasurableSet B₀ :=
    measurableSet_Ioc.prod (measurableSet_le measurable_const (measurable_pi_apply s(0, 1)))
  have hf_zero_on : ∀ ω ∈ B₀, f ω = 0 := by
    rintro ⟨ω₀, u⟩ ⟨hω₀, hu⟩
    have hx3 : X ω₀ = 3 := by
      have hm : max ω₀ 1 = ω₀ := max_eq_left hω₀.1.le
      have hfl_lt : ⌊ω₀⌋₊ < 2 :=
        (Nat.floor_lt (by linarith [hω₀.1])).mpr (by norm_num; linarith [hω₀.2])
      have hfl_ge : 1 ≤ ⌊ω₀⌋₊ := Nat.le_floor (by simpa using hω₀.1.le)
      change ⌊max ω₀ 1⌋₊ + 2 = 3; rw [hm]; omega
    have hu_ge : (1 / 2 : ℝ) ≤ u s(0, 1) := hu
    change ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) = 0; rw [hx3]
    refine mod_cast copyCount_completeGraph_three_eq_zero_of_not_adj ?_
    rw [bernoulliGraphAt_adj]; rintro ⟨_, hlt⟩
    change u s(0, 1) < (halfLayerStrength ω₀ : ℝ) at hlt
    rw [halfLayerStrength_apply] at hlt; linarith
  have hB₀_pos : 0 < (layerMeasure P₀).real B₀ := by
    have h1 : 0 < P₀.real (Set.Ioc 1 (3 / 2)) := by
      rw [P₀.measureReal_Ioc_eq_cdf_sub (by norm_num : (1 : ℝ) ≤ 3 / 2),
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) (3 / 2),
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) 1,
        ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]; norm_num
    let qhalf : unitInterval := ⟨1 / 2, by norm_num⟩
    have h2 : 0 < (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue).real
        {u : Sym2 ℕ → ℝ | (1 / 2 : ℝ) ≤ u s(0, 1)} := by
      have hpre : {u : Sym2 ℕ → ℝ | (1 / 2 : ℝ) ≤ u s(0, 1)} =
          (fun u : Sym2 ℕ → ℝ ↦ u s(0, 1)) ⁻¹' (Set.Iio (qhalf : ℝ))ᶜ := by ext u; simp [qhalf]
      rw [hpre, (measurePreserving_eval_infinitePi (fun _ : Sym2 ℕ ↦ unitLebesgue)
        s(0, 1)).measureReal_preimage measurableSet_Iio.compl.nullMeasurableSet,
        probReal_compl_eq_one_sub measurableSet_Iio, unitLebesgue_real_Iio]; simp [qhalf]; norm_num
    rw [Measure.real, layerMeasure_def, Measure.prod_prod, ENNReal.toReal_mul]; exact mul_pos h1 h2
  rw [variance_eq_integral hmf.aemeasurable]
  let μf : ℝ := ∫ ω', f ω' ∂(layerMeasure P₀)
  have hint_sq : Integrable (fun ω ↦ (f ω - μf) ^ 2) (layerMeasure P₀) :=
    (hmem2.sub (memLp_const μf)).integrable_sq
  have hlo : ∫ _ in B₀, (1 / 64 : ℝ) ∂(layerMeasure P₀) ≤
      ∫ ω in B₀, (f ω - μf) ^ 2 ∂(layerMeasure P₀) :=
    setIntegral_mono_on integrableOn_const hint_sq.integrableOn hmB₀ fun ω hω ↦ by
      rw [hf_zero_on ω hω, zero_sub, neg_sq]; nlinarith [show (1 / 8 : ℝ) ≤ μf from hmean_ge]
  rw [setIntegral_const, smul_eq_mul] at hlo
  exact (mul_pos hB₀_pos (by norm_num : (0 : ℝ) < 1 / 64)).trans_le (hlo.trans
    (setIntegral_le_integral (s := B₀) hint_sq (ae_of_all _ fun ω ↦ sq_nonneg (f ω - μf))))

/-- **Intended-domain non-vacuity witness for the normal regime (`K_3`, Pareto-`7`)**. -/
theorem exists_pareto_clique_three_normal_witness :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℝ → ℕ) (Q : ℝ → unitInterval),
      (completeGraph (Fin 3)).IsVertexConnected 2 ∧ Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) ∧
      IndepFun X Q P₀ ∧ 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ∧
      (∀ M : ℕ, 0 < P₀.real {ω₀ | M < X ω₀}) ∧
      Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card (Fin 3))) P₀ ∧
      0 < Var[fun ω ↦ (singleCopyCount (completeGraph (Fin 3)) X Q ω : ℝ); layerMeasure P₀] ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 1) P' →
        TendstoInDistribution (fun k ω ↦
          ((superpositionCopyCount (completeGraph (Fin 3)) X Q (k + 3) (k + 3) ω : ℝ) -
            ∫ ω', (superpositionCopyCount (completeGraph (Fin 3)) X Q (k + 3) (k + 3) ω' : ℝ)
              ∂(superpositionMeasure P₀ (k + 3))) /
            (Real.sqrt Var[fun ω ↦
              (singleCopyCount (completeGraph (Fin 3)) X Q ω : ℝ); layerMeasure P₀] *
              Real.sqrt ((k + 3 : ℕ) : ℝ)))
          atTop Z (fun k ↦ superpositionMeasure P₀ (k + 3)) P' := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 7) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hXQ : Measurable (fun ω₀ ↦ (paretoCliqueLayerSize ω₀, halfLayerStrength ω₀)) :=
    measurable_paretoCliqueLayerSize.prodMk measurable_const
  refine ⟨paretoMeasure 1 7, inferInstance, paretoCliqueLayerSize, halfLayerStrength,
    isVertexConnected_two_completeGraph le_rfl, hXQ,
    by rw [halfLayerStrength_def]; exact indepFun_const_right paretoCliqueLayerSize _, ?_,
    measureReal_gt_paretoCliqueLayerSize_pos (by norm_num),
    (integrable_rpow_paretoCliqueLayerSize (γ := 7) (p := 6) (by norm_num) (by norm_num)
      (by norm_num)).congr (ae_of_all _ fun _ ↦ by simp),
    variance_pos_paretoClique_normal, ?_⟩
  · have hset : {ω₀ : ℝ | (0 : ℝ) < (halfLayerStrength ω₀ : ℝ)} = Set.univ := by ext ω₀; simp
    rw [hset, probReal_univ]; exact zero_lt_one
  · intro Ω' _ P' _ Z hZ
    have hn : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
      (Filter.tendsto_add_atTop_iff_nat 3).mpr tendsto_id
    have hdiv : Tendsto (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦ (div_self (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0)).symm
    exact normal_limit_B (paretoMeasure 1 7) P' (isVertexConnected_two_completeGraph le_rfl) hXQ
      ((integrable_rpow_paretoCliqueLayerSize (γ := 7) (p := 1) (by norm_num) zero_le_one
        (by norm_num)).congr (ae_of_all _ fun _ ↦ Real.rpow_one _))
      variance_pos_paretoClique_normal hn zero_lt_one hdiv (fun s hs ↦ by
        simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three,
          halfLayerStrength_apply] at hs ⊢
        exact (integrable_rpow_paretoCliqueLayerSize (by norm_num)
          (by fin_cases hs <;> norm_num) (by fin_cases hs <;> norm_num)).mul_const _) hZ

/-- **Intended-domain non-vacuity witness for the infinite-variance `α`-stable regime
(`K_3`, Pareto-`4`, `α = 4 / 3`)**. -/
theorem exists_pareto_clique_three_stable_witness :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℝ → ℕ) (Q : ℝ → unitInterval),
      (completeGraph (Fin 3)).IsVertexConnected 2 ∧ (completeGraph (Fin 3)).IsDensityBalanced ∧
      Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) ∧ IndepFun X Q P₀ ∧
      0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ∧ Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ ∧
      ¬ MemLp (fun ω ↦ (singleCopyCount (completeGraph (Fin 3)) X Q ω : ℝ)) 2 (layerMeasure P₀) ∧
      Tendsto (fun t : ℝ ↦ t ^ (4 : ℝ) * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ t ^ ((4 : ℝ) / 3) * P₀.real
        {ω₀ | t < condExpCopyCount (completeGraph (Fin 3)) X Q ω₀}) atTop
        (𝓝 ((1 / 6 : ℝ) ^ ((4 : ℝ) / 3) * (1 / 2 : ℝ) ^ (4 : ℝ))) ∧
      (∀ s ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
        Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (1 + (s : ℝ) *
          (1 - 1 / (((4 : ℝ) / 3) * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ)))) *
            (Q ω₀ : ℝ) ^ s) P₀) ∧
      1 + ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) *
          (1 - 1 / (((4 : ℝ) / 3) * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ))) < 4 := by
  let P₀ : Measure ℝ := paretoMeasure 1 4
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hXQ : Measurable (fun ω₀ ↦ (paretoCliqueLayerSize ω₀, halfLayerStrength ω₀)) :=
    measurable_paretoCliqueLayerSize.prodMk measurable_const
  have hpareto4 : Tendsto (fun y : ℝ ↦ y ^ (4 : ℝ) * P₀.real {ω | y < ω}) atTop (𝓝 1) :=
    ProbabilityTheory.SmallShape.tendsto_rpow_mul_Ioi_of_Ici
      (tendsto_rpow_mul_paretoMeasure_Ici (by norm_num : (0 : ℝ) < 4))
  refine ⟨P₀, inferInstance, paretoCliqueLayerSize, halfLayerStrength,
    isVertexConnected_two_completeGraph le_rfl,
    SimpleGraph.isDensityBalanced_completeGraph_fin_three,
    hXQ, by rw [halfLayerStrength_def]; exact indepFun_const_right paretoCliqueLayerSize _, ?_,
    (integrable_rpow_paretoCliqueLayerSize (γ := 4) (p := 1) (by norm_num) zero_le_one
      (by norm_num)).congr (ae_of_all _ fun _ ↦ Real.rpow_one _), ?_, ?_, ?_, ?_, ?_⟩
  · have hset : {ω₀ : ℝ | (0 : ℝ) < (halfLayerStrength ω₀ : ℝ)} = Set.univ := by ext ω₀; simp
    rw [hset, probReal_univ]; exact zero_lt_one
  · intro hmem
    rw [memLp_two_singleCopyCount_iff_integrable_pow P₀
      SimpleGraph.isDensityBalanced_completeGraph_fin_three hXQ] at hmem
    have hint_id6 : Integrable (fun ω : ℝ ↦ ω ^ (6 : ℝ)) P₀ := by
      refine Integrable.mono' (hmem.const_mul 64)
        (measurable_id.pow_const (6 : ℝ)).aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 4] with ω hω1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hω1) 6)]
      have hω_le : ω ≤ (paretoCliqueLayerSize ω : ℝ) := by
        simp only [paretoCliqueLayerSize_apply, max_eq_left hω1, Nat.cast_add, Nat.cast_ofNat]
        linarith [Nat.lt_floor_add_one ω]
      have hp6 : ω ^ (6 : ℝ) ≤ (paretoCliqueLayerSize ω : ℝ) ^ (6 : ℕ) := by
        rw [Real.rpow_ofNat]; exact pow_le_pow_left₀ (zero_le_one.trans hω1) hω_le 6
      simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three, halfLayerStrength_apply]
      nlinarith
    have hlt4 := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one
      (by norm_num : (0 : ℝ) < 4) 6).mp hint_id6
    norm_num at hlt4
  · have hres := tendsto_rpow_mul_of_asymp_sandwich zero_lt_one zero_lt_one hpareto4
      (fun t ↦ {ω | t < (paretoCliqueLayerSize ω : ℝ)})
      (tendsto_rpow_add_div_self zero_lt_one zero_lt_one 0)
      (tendsto_rpow_add_div_self zero_lt_one zero_lt_one (-2)) ?_
    · simpa using hres
    · filter_upwards [eventually_gt_atTop (4 : ℝ)] with t ht4
      refine ⟨fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
      · have hω0 : t < ω := by
          have h1 : 1 * t ^ (1 : ℝ) + 0 < ω := hω
          rwa [Real.rpow_one, one_mul, add_zero] at h1
        have hm : max ω 1 = ω := max_eq_left (by linarith)
        change t < (paretoCliqueLayerSize ω : ℝ)
        simp only [paretoCliqueLayerSize_apply, hm, Nat.cast_add, Nat.cast_ofNat]
        linarith [Nat.lt_floor_add_one ω]
      · have hω' : t < (⌊max ω 1⌋₊ : ℝ) + 2 := by simpa [paretoCliqueLayerSize_apply] using hω
        have hfl := Nat.floor_le (zero_le_one.trans (le_max_right ω 1))
        have hm1_gt1 : 1 < max ω 1 := by linarith
        have hm : max ω 1 = ω := max_eq_left (by
          by_contra hc; rw [max_eq_right (le_of_not_ge hc)] at hm1_gt1; linarith)
        rw [hm] at hω' hfl; change 1 * t ^ (1 : ℝ) + (-2) < ω
        rw [Real.rpow_one, one_mul]; linarith
  · let a : ℝ := (48 : ℝ) ^ ((1 : ℝ) / 3)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have hs_eq : ∀ t : ℝ, 0 ≤ t → a * t ^ ((1 : ℝ) / 3) = (48 * t) ^ ((1 : ℝ) / 3) := fun t ht ↦
      (Real.mul_rpow (by norm_num) ht).symm
    have hres := tendsto_rpow_mul_of_asymp_sandwich ha_pos (by positivity : (0 : ℝ) < 1 / 3)
      hpareto4 (fun t ↦ {ω | t < condExpCopyCount (completeGraph (Fin 3))
        paretoCliqueLayerSize halfLayerStrength ω})
      (tendsto_rpow_add_div_self ha_pos (by positivity) 1)
      (tendsto_rpow_add_div_self ha_pos (by positivity) (-2)) ?_
    · have hlim_eq : 1 * a ^ (-(4 : ℝ)) = (1 / 6 : ℝ) ^ ((4 : ℝ) / 3) * (1 / 2 : ℝ) ^ (4 : ℝ) := by
        dsimp [a]
        have h2 : (1 / 2 : ℝ) ^ (4 : ℝ) = (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
            ← Real.rpow_mul (by positivity)]; norm_num
        rw [one_mul, ← Real.rpow_mul (by norm_num),
          show (1 : ℝ) / 3 * -(4 : ℝ) = -((4 : ℝ) / 3) by ring, h2,
          ← Real.mul_rpow (by positivity) (by positivity),
          show (1 / 6 : ℝ) * (1 / 8 : ℝ) = (48 : ℝ)⁻¹ by norm_num,
          Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      rwa [show (1 : ℝ) / 3 * 4 = 4 / 3 by ring, hlim_eq] at hres
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht2
      let s : ℝ := a * t ^ ((1 : ℝ) / 3)
      have ht0 : 0 < t := by linarith
      have hs_cube : s ^ 3 = 48 * t := by
        dsimp [s]; rw [hs_eq t ht0.le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      have hs_gt3 : 3 < s := by
        by_contra hle
        have hp := pow_le_pow_left₀ (mul_nonneg ha_pos.le (Real.rpow_nonneg ht0.le _))
          (not_lt.mp hle) 3
        rw [hs_cube] at hp; norm_num at hp; linarith
      refine ⟨fun ω (hω : s + 1 < ω) ↦ ?_, fun ω hω ↦ ?_⟩
      · let c : ℕ := ⌊max ω 1⌋₊
        have hω1 : 1 ≤ ω := by linarith
        have hc_gt : s < (c : ℝ) := by
          dsimp [c]; rw [max_eq_left hω1]; linarith [Nat.lt_floor_add_one ω]
        have hch : 48 * t < 6 * ((c + 2).choose 3 : ℝ) := by
          rw [six_mul_choose_three c, ← hs_cube]
          nlinarith [pow_lt_pow_left₀ hc_gt (by linarith : 0 ≤ s) (by decide : 3 ≠ 0),
            Nat.cast_nonneg (α := ℝ) c]
        change t < condExpCopyCount (completeGraph (Fin 3))
          paretoCliqueLayerSize halfLayerStrength ω
        rw [condExpCopyCount_completeGraph_fin_three, halfLayerStrength_apply,
          show paretoCliqueLayerSize ω = c + 2 from rfl]; linarith
      · have hω' : t < condExpCopyCount (completeGraph (Fin 3))
            paretoCliqueLayerSize halfLayerStrength ω := hω
        rw [condExpCopyCount_completeGraph_fin_three, halfLayerStrength_apply] at hω'
        let x : ℕ := paretoCliqueLayerSize ω
        have hx_cube : s ^ 3 < (x : ℝ) ^ 3 := by
          have hch := six_mul_choose_three_le_cube x
          change t < (x.choose 3 : ℝ) * (1 / 2 : ℝ) ^ 3 at hω'; linarith
        have hs_lt_x : s < (x : ℝ) := by
          by_contra hge; linarith [pow_le_pow_left₀ (Nat.cast_nonneg x) (not_lt.mp hge) 3]
        have hs2_lt_fl : s - 2 < (⌊max ω 1⌋₊ : ℝ) := by
          simp only [x, paretoCliqueLayerSize_apply, Nat.cast_add, Nat.cast_ofNat] at hs_lt_x
          linarith
        have hfl_le := Nat.floor_le (zero_le_one.trans (le_max_right ω 1))
        have hm1_gt1 : 1 < max ω 1 := by linarith
        have hm : max ω 1 = ω := max_eq_left (by
          by_contra hc; rw [max_eq_right (le_of_not_ge hc)] at hm1_gt1; linarith)
        rw [hm] at hs2_lt_fl hfl_le; change s + (-2) < ω; linarith
  · intro s hs
    simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three,
      halfLayerStrength_apply] at hs ⊢
    exact (integrable_rpow_paretoCliqueLayerSize (by norm_num)
      (by fin_cases hs <;> norm_num) (by fin_cases hs <;> norm_num)).mul_const _
  · simp only [Fintype.card_fin, ncard_edgeSet_completeGraph_fin_three]; norm_num

/-- **Joint Pareto-`K_3` non-vacuity witness** combining non-degenerate unbounded community-size
instances for both the normal regime (`γ = 7`, `0 < Var[N_{K_3}]`) and the infinite-variance
`α`-stable regime (`γ = 4`, `α = 4 / 3`, `¬ MemLp N_{K_3} 2`). -/
theorem exists_pareto_clique_three_model_witness :
    (∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℝ → ℕ) (Q : ℝ → unitInterval),
      (completeGraph (Fin 3)).IsVertexConnected 2 ∧ Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) ∧
      IndepFun X Q P₀ ∧ 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ∧
      (∀ M : ℕ, 0 < P₀.real {ω₀ | M < X ω₀}) ∧
      Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * Fintype.card (Fin 3))) P₀ ∧
      0 < Var[fun ω ↦ (singleCopyCount (completeGraph (Fin 3)) X Q ω : ℝ); layerMeasure P₀]) ∧
    (∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℝ → ℕ) (Q : ℝ → unitInterval),
      (completeGraph (Fin 3)).IsVertexConnected 2 ∧ (completeGraph (Fin 3)).IsDensityBalanced ∧
      Measurable (fun ω₀ ↦ (X ω₀, Q ω₀)) ∧ IndepFun X Q P₀ ∧
      0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)} ∧ Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀ ∧
      ¬ MemLp (fun ω ↦ (singleCopyCount (completeGraph (Fin 3)) X Q ω : ℝ)) 2 (layerMeasure P₀) ∧
      Tendsto (fun t : ℝ ↦ t ^ (4 : ℝ) * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ t ^ ((4 : ℝ) / 3) * P₀.real
        {ω₀ | t < condExpCopyCount (completeGraph (Fin 3)) X Q ω₀}) atTop
        (𝓝 ((1 / 6 : ℝ) ^ ((4 : ℝ) / 3) * (1 / 2 : ℝ) ^ (4 : ℝ))) ∧
      (∀ s ∈ Finset.Icc 1 (Fintype.card (Fin 3) - 1),
        Integrable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (1 + (s : ℝ) *
          (1 - 1 / (((4 : ℝ) / 3) * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ)))) *
            (Q ω₀ : ℝ) ^ s) P₀) ∧
      1 + ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) *
          (1 - 1 / (((4 : ℝ) / 3) * ((completeGraph (Fin 3)).edgeSet.ncard : ℝ))) < 4) := by
  obtain ⟨P₁, hP₁, X₁, Q₁, hF₁, hm₁, hind₁, hQ₁, hunb₁, hint₁, hvar₁, _⟩ :=
    exists_pareto_clique_three_normal_witness
  exact ⟨⟨P₁, hP₁, X₁, Q₁, hF₁, hm₁, hind₁, hQ₁, hunb₁, hint₁, hvar₁⟩,
    exists_pareto_clique_three_stable_witness⟩

end ParetoCliqueThreeWitnesses

end Papers.arxiv_2107_02683
