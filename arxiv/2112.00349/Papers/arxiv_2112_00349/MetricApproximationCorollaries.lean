module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2112_00349.AssociateDuality
public import TauCeti.Analysis.Normed.Module.TensorProduct.Approximable
import Papers.arxiv_2112_00349.LInfinityApproximation
import Papers.arxiv_2112_00349.LInfinityDualApproximation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Normed.Module.ApproximationProperty.CompactOperator
import TauCeti.Analysis.Normed.Module.ApproximationProperty.Transport
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
import TauCeti.Analysis.Normed.Module.TensorProduct.IntegralBilinearForm
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Bidual
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Metric Approximation Corollaries and $L^p(I)$ Instantiations

Completes Section 5 of Maciej Ciesielski and Grzegorz Lewicki, *Admissibility of Fréchet spaces*
(`arXiv:2112.00349v1`), under standard Lean axioms, building on `MetricApproximation.lean`,
`AssociateSpace.lean`, `AssociateDuality.lean`, `LInfinityApproximation.lean`, and
`LInfinityDualApproximation.lean`:

* order continuity and MAP for reflexive symmetric BFS on $I = [0, \alpha)$ and their associates;
* $\mathcal{K}(E, X) \simeq E^* \mathbin{\widehat{\otimes}_\varepsilon} X$ (associate-space and
  literal dual-BFS forms), reflexivity equivalence (`reflexive_compactOperator_tfae`), and
  approximability of compact operators;
* $L^p(I)$ and $(L^p(I))^*$ ($1 \le p \le \infty$), $(L^p(I))' = L^q(I)$,
  $\mathcal{K}(L^p(I), X) \simeq (L^p(I))^* \mathbin{\widehat{\otimes}_\varepsilon} X$
  ($1 \le p \le \infty$), and $(L^\infty(I))' = L^1(I) \subsetneq (L^\infty(I))^*$.

## Main declarations

`IsApproximableOperator`, `isApproximableOperator_iff_mem_closure`,
`isOrderContinuous_of_reflexive`, `hasMetricApproximationProperty_of_reflexive`,
`isOrderContinuous_associate_of_reflexive`, `range_toOperator_eq_compactOperator`,
`range_toOperator_eq_compactOperator_of_associateSpace`,
`range_toOperator_eq_compactOperator_of_dualBFS`, `completedInjectiveTensorEquivCompactOperator`,
`completedInjectiveTensorEquivCompactOperatorOfAssociateSpace`,
`completedInjectiveTensorEquivCompactOperatorOfDualBFS`,
`isApproximableOperator_of_isCompactOperator`,
`completedInjectiveTensorSelfDualEquivCompactEndomorphism`, `reflexive_compactOperator_tfae`,
`instBanachFunctionSpaceLp`, `instIsSymmetricSpaceLp`, `isOrderContinuous_lp`,
`hasFatouProperty_lp`, `hasMetricApproximationProperty_lp`, `associateENorm_lp_eq_eLpNorm`,
`isAssociateSpace_lp`, `isAssociateSpace_lp_top_one`,
`hasMetricApproximationProperty_strongDual_lp_one`, `hasMetricApproximationProperty_strongDual_lp`,
`completedInjectiveTensorEquivCompactOperatorLp`,
`completedInjectiveTensorEquivCompactOperatorLpTop`, `not_isOrderContinuous_lp_top`,
`not_surjective_associateToDual_lp_top`, `reflexive_L2`.

## Source & Formalization Notes

* Sec. 5 (l. 896): `IsApproximableOperator`; Cor. 5.2 (ll. 972–978):
  `completedInjectiveTensorEquivCompactOperator`,
  `completedInjectiveTensorEquivCompactOperatorOfDualBFS`; Cor. 5.3 (ll. 980–995):
  `reflexive_compactOperator_tfae`; Cor. 5.4 (ll. 998–1000):
  `isApproximableOperator_of_isCompactOperator`.
* See `README.md#formalization-notes` (§4): $E^* \simeq E'$ iff $E$ is order continuous
  (`surjective_associateToDual_iff`); $L^\infty(I)$ fails this while $E' = L^1(I)$ is order
  continuous (`not_isOrderContinuous_lp_top`, `not_surjective_associateToDual_lp_top`). Still,
  $\mathcal{K}(E, X) \simeq E^* \mathbin{\widehat{\otimes}_\varepsilon} X$ holds literally for
  order-continuous symmetric $E^*$ (`completedInjectiveTensorEquivCompactOperatorOfDualBFS`), for
  $E = L^\infty(I)$ (`completedInjectiveTensorEquivCompactOperatorLpTop`), and for all $L^p(I)$
  ($1 \le p \le \infty$, `completedInjectiveTensorEquivCompactOperatorLp`).
-/

public section

open Filter Function MeasureTheory Set NormedSpace
open scoped ENNReal NNReal Topology TensorProduct MeasureTheory

namespace Papers.arxiv_2112_00349

/-! ### Approximable operators -/

/-- A bounded linear operator $T : X \to Y$ is approximable if it is the operator-norm limit of a
sequence of bounded finite-rank operators. -/
def IsApproximableOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∃ Tn : ℕ → (X →L[ℝ] Y), (∀ n, (Tn n).toLinearMap.HasFiniteRange) ∧ Tendsto Tn atTop (𝓝 T)

theorem isApproximableOperator_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsApproximableOperator T ↔
      ∃ Tn : ℕ → (X →L[ℝ] Y), (∀ n, (Tn n).toLinearMap.HasFiniteRange) ∧ Tendsto Tn atTop (𝓝 T) :=
  Iff.rfl

/-- An operator is approximable if and only if it belongs to the operator-norm closure of the
bounded finite-rank operators. -/
@[simp, grind =]
theorem isApproximableOperator_iff_mem_closure {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsApproximableOperator T ↔ T ∈ closure {R : X →L[ℝ] Y | R.toLinearMap.HasFiniteRange} := by
  rw [mem_closure_iff_seq_limit]
  exact ⟨fun ⟨Tn, hfin, hlim⟩ ↦ ⟨Tn, hfin, hlim⟩, fun ⟨Tn, hfin, hlim⟩ ↦ ⟨Tn, hfin, hlim⟩⟩

/-! ### Reflexive symmetric spaces are order continuous -/

section ReflexiveOrderContinuous

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]

private theorem abs_toL0_le_of_tendsto_norm {wn : ℕ → E} {z : E} (hlim : Tendsto wn atTop (𝓝 z))
    {h : α.Elem → ℝ} (hhm : Measurable h)
    (hdom : ∀ n, ∀ᵐ t ∂α.measure, |BanachFunctionSpace.toL0 (wn n) t| ≤ h t) :
    ∀ᵐ t ∂α.measure, |BanachFunctionSpace.toL0 z t| ≤ h t := by
  change α.measure {t | ¬ |BanachFunctionSpace.toL0 z t| ≤ h t} = 0
  simp only [not_le]
  by_contra hpos_all
  let F (p : ℕ × ℕ) : Set α.Elem :=
    {t | h t + 1 / ((p.1 : ℝ) + 1) ≤ |BanachFunctionSpace.toL0 z t|} ∩
      Subtype.val ⁻¹' Set.Iio ((p.2 : ℝ) + 1)
  have hFm (p : ℕ × ℕ) : MeasurableSet (F p) :=
    (measurableSet_le (hhm.add measurable_const)
      (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 z).measurable)).inter
      (measurable_subtype_coe measurableSet_Iio)
  have hcover : {t : α.Elem | h t < |BanachFunctionSpace.toL0 z t|} ⊆ ⋃ p : ℕ × ℕ, F p :=
    fun t ht ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (Set.mem_ofPred_eq.mp ht))
      obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
      exact mem_iUnion.mpr ⟨(m, k),
        ⟨show h t + 1 / ((m : ℝ) + 1) ≤ |BanachFunctionSpace.toL0 z t| by linarith,
          show (t : ℝ) < (k : ℝ) + 1 by linarith⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ, 0 < α.measure (F p) := by
    by_contra! hzero; exact hpos_all <| measure_mono_null hcover <|
      measure_iUnion_null_iff.mpr fun p ↦ le_antisymm (hzero p) zero_le
  have hFp_fin : α.measure (F p) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (α.measure_preimage_Iio_lt_top _)
  let δ : ℝ := 1 / ((p.1 : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let eB : E := indicatorElem α E (F p) (hFm p) hFp_fin
  have heB_pos : 0 < ‖δ • eB‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_pos hδ (norm_indicatorElem_pos (hFm p) hp hFp_fin)
  have hle_norm (n : ℕ) : ‖δ • eB‖ ≤ ‖wn n - z‖ := by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) (δ • eB)) =ᵐ[α.measure]
        δ • ⇑(BanachFunctionSpace.toL0 eB) := by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _
    have hsub : ⇑(BanachFunctionSpace.toL0 (α := α) (wn n - z)) =ᵐ[α.measure]
        ⇑(BanachFunctionSpace.toL0 (wn n)) - ⇑(BanachFunctionSpace.toL0 z) := by
      rw [map_sub]; exact AEEqFun.coeFn_sub _ _
    rw [toL0_indicatorElem] at hsm
    filter_upwards [hsm, hsub, hdom n, AEEqFun.coeFn_mk ((F p).indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator (hFm p))] with t h1 h2 hdn hmk
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, hmk, Pi.sub_apply]
    by_cases ht : t ∈ F p
    · rw [Set.indicator_of_mem ht, mul_one, abs_of_pos hδ]
      have hzt : h t + δ ≤ |BanachFunctionSpace.toL0 z t| := ht.1
      linarith [abs_sub_abs_le_abs_sub (BanachFunctionSpace.toL0 z t)
        (BanachFunctionSpace.toL0 (wn n) t), abs_sub_comm (BanachFunctionSpace.toL0 (wn n) t)
        (BanachFunctionSpace.toL0 z t)]
    · rw [Set.indicator_of_notMem ht, mul_zero, abs_zero]; exact abs_nonneg _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ‖δ • eB‖ heB_pos
  have hlt := hN N le_rfl
  rw [dist_eq_norm] at hlt
  linarith [hle_norm N]

/-- Every reflexive symmetric Banach function space on $I = [0, \alpha)$ is order continuous. -/
theorem isOrderContinuous_of_reflexive
    (hRefl : Surjective (inclusionInDoubleDual ℝ E)) : IsOrderContinuous α E := by
  rw [isOrderContinuous_def]; intro x
  rw [isOrderContinuousPoint_def]; intro xn hdom hlim
  let fn (n : ℕ) (t : α.Elem) : ℝ :=
    max 0 (min |BanachFunctionSpace.toL0 x t| (BanachFunctionSpace.toL0 (xn n) t))
  have hfn_m (n : ℕ) : Measurable (fn n) :=
    measurable_const.max ((continuous_abs.measurable.comp
      (BanachFunctionSpace.toL0 x).measurable).min (BanachFunctionSpace.toL0 (xn n)).measurable)
  have hfn_bdd (k : ℕ) (t : α.Elem) : BddAbove (Set.range fun j : ℕ ↦ fn (k + j) t) :=
    ⟨|BanachFunctionSpace.toL0 x t|, by
      rintro _ ⟨j, rfl⟩; exact max_le (abs_nonneg _) (min_le_left _ _)⟩
  let gk (k : ℕ) (t : α.Elem) : ℝ := ⨆ j : ℕ, fn (k + j) t
  have hgk_m (k : ℕ) : Measurable (gk k) := Measurable.iSup fun j ↦ hfn_m (k + j)
  have hgk_nonneg (k : ℕ) (t : α.Elem) : 0 ≤ gk k t :=
    le_ciSup_of_le (hfn_bdd k t) 0 (le_max_left _ _)
  have hgk_le_x (k : ℕ) (t : α.Elem) : gk k t ≤ |BanachFunctionSpace.toL0 x t| :=
    ciSup_le fun j ↦ max_le (abs_nonneg _) (min_le_left _ _)
  have hgk_anti : Antitone gk := fun k₁ k₂ h12 t ↦
    ciSup_le fun j ↦ by
      rw [show k₂ + j = k₁ + ((k₂ - k₁) + j) by omega]
      exact le_ciSup (hfn_bdd k₁ t) ((k₂ - k₁) + j)
  have hex_yk (k : ℕ) : ∃ y : E,
      BanachFunctionSpace.toL0 y = AEEqFun.mk (gk k) (hgk_m k).aestronglyMeasurable ∧
        ‖y‖ ≤ ‖x‖ :=
    BanachFunctionSpace.ideal _ x (by
      filter_upwards [AEEqFun.coeFn_mk (gk k) (hgk_m k).aestronglyMeasurable] with t ht
      rw [ht, abs_of_nonneg (hgk_nonneg k t)]; exact hgk_le_x k t)
  choose yk hyk_L0 hyk_norm using hex_yk
  have hyk_ae (k : ℕ) : ⇑(BanachFunctionSpace.toL0 (yk k)) =ᵐ[α.measure] gk k := by
    rw [hyk_L0 k]; exact AEEqFun.coeFn_mk _ _
  have hxn_le_yk (k : ℕ) : ‖xn k‖ ≤ ‖yk k‖ := by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hdom k, hyk_ae k] with t hdt hyt
    rw [abs_of_nonneg hdt.1, hyt, abs_of_nonneg (hgk_nonneg k t)]
    have hfk : BanachFunctionSpace.toL0 (xn k) t = fn k t := by
      simp [fn, min_eq_right hdt.2, max_eq_right hdt.1]
    exact hfk ▸ (Nat.add_zero k ▸ le_ciSup (hfn_bdd k t) 0)
  have hyk_norm_anti : Antitone (fun k ↦ ‖yk k‖) := fun k₁ k₂ h12 ↦ by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hyk_ae k₁, hyk_ae k₂] with t ht₁ ht₂
    rw [ht₁, ht₂, abs_of_nonneg (hgk_nonneg k₂ t), abs_of_nonneg (hgk_nonneg k₁ t)]
    exact hgk_anti h12 t
  have hgk_lim : ∀ᵐ t ∂α.measure, Tendsto (fun k ↦ gk k t) atTop (𝓝 0) := by
    filter_upwards [hlim, ae_all_iff.mpr hdom] with t ht hdt
    rw [Metric.tendsto_atTop] at ht ⊢; intro ε hε
    obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgk_nonneg k t)]
    have hsup : gk k t ≤ ε / 2 := ciSup_le fun j ↦ by
      have hj := hN (k + j) (Nat.le_trans hk (Nat.le_add_right k j))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdt (k + j)).1] at hj
      exact max_le (half_pos hε).le ((min_le_right _ _).trans hj.le)
    linarith
  obtain ⟨_, ⟨z, -, rfl⟩, φ, hφ, hweak⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 ‖x‖)
      (x := fun k ↦ toWeakSpace ℝ E (yk k))
      fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hyk_norm k))
  obtain ⟨s, w, hw_nonneg, hw_sum, hwn_lim⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  let wn (n : ℕ) : E := ∑ i ∈ s n, w n i • yk (φ (n + i))
  have hwn_ae (n : ℕ) : ⇑(BanachFunctionSpace.toL0 (α := α) (wn n)) =ᵐ[α.measure]
      fun t ↦ ∑ i ∈ s n, w n i * gk (φ (n + i)) t := by
    rw [show BanachFunctionSpace.toL0 (α := α) (wn n) =
        ∑ i ∈ s n, w n i • BanachFunctionSpace.toL0 (yk (φ (n + i))) by simp [wn, map_sum]]
    have hsum_fn : ∀ (F : Finset ℕ),
        ⇑(∑ i ∈ F, w n i • BanachFunctionSpace.toL0 (α := α) (yk (φ (n + i)))) =ᵐ[α.measure]
          fun t ↦ ∑ i ∈ F, w n i * gk (φ (n + i)) t := by
      intro F; classical
      induction F using Finset.induction with
      | empty =>
        filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht
        simp [ht]
      | insert a F' ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [AEEqFun.coeFn_add (w n a • BanachFunctionSpace.toL0 (yk (φ (n + a)))) _,
          AEEqFun.coeFn_smul (w n a) (BanachFunctionSpace.toL0 (yk (φ (n + a)))),
          hyk_ae (φ (n + a)), ih] with t hadd hsm hy hF'
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hy, hF', Finset.sum_insert ha]
    exact hsum_fn (s n)
  have hz_le (m : ℕ) : ∀ᵐ t ∂α.measure, |BanachFunctionSpace.toL0 z t| ≤ gk (φ m) t := by
    refine abs_toL0_le_of_tendsto_norm (wn := fun k ↦ wn (m + k))
      (hwn_lim.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat m))
      (hgk_m (φ m)) fun k ↦ ?_
    filter_upwards [hwn_ae (m + k)] with t ht
    have hnn : 0 ≤ ∑ i ∈ s (m + k), w (m + k) i * gk (φ (m + k + i)) t :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg _ _ hi) (hgk_nonneg _ t)
    rw [ht, abs_of_nonneg hnn]
    calc (∑ i ∈ s (m + k), w (m + k) i * gk (φ (m + k + i)) t)
        ≤ ∑ i ∈ s (m + k), w (m + k) i * gk (φ m) t :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (hgk_anti (hφ.monotone (by omega)) t) (hw_nonneg _ _ hi)
      _ = gk (φ m) t := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hz0 : z = 0 := by
    apply BanachFunctionSpace.toL0_injective (α := α); rw [map_zero]; apply AEEqFun.ext
    filter_upwards [ae_all_iff.mpr hz_le, hgk_lim,
      AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t hzm hgt h0
    rw [h0, Pi.zero_apply]
    have hlim_sub : Tendsto (fun m ↦ gk (φ m) t) atTop (𝓝 0) := hgt.comp hφ.tendsto_atTop
    have hz_nonpos : |BanachFunctionSpace.toL0 z t| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_sub hzm
    exact abs_eq_zero.mp (le_antisymm hz_nonpos (abs_nonneg _))
  rw [hz0] at hwn_lim
  let M (n : ℕ) : ℕ := φ (n + ∑ i ∈ s n, i)
  have hyM_le (n : ℕ) : ‖yk (M n)‖ ≤ ‖wn n‖ := by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hyk_ae (M n), hwn_ae n] with t hy hw
    have hnn : 0 ≤ ∑ i ∈ s n, w n i * gk (φ (n + i)) t :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg _ _ hi) (hgk_nonneg _ t)
    rw [hy, hw, abs_of_nonneg (hgk_nonneg _ t), abs_of_nonneg hnn]
    calc gk (M n) t
        = ∑ i ∈ s n, w n i * gk (M n) t := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ i ∈ s n, w n i * gk (φ (n + i)) t := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left
            (hgk_anti (hφ.monotone (Nat.add_le_add_left
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) n)) t)
            (hw_nonneg _ _ hi)
  have hyk_zero : Tendsto (fun k ↦ ‖yk k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero.comp hwn_lim) ε hε
    refine ⟨M n, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hwn_lt : ‖wn n‖ < ε := by simpa using hn n le_rfl
    exact (hyk_norm_anti hk).trans_lt ((hyM_le n).trans_lt hwn_lt)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hxn_le_yk hyk_zero

end ReflexiveOrderContinuous

/-- Every reflexive symmetric Banach function space on $I = [0, \alpha)$ possesses the metric
approximation property. -/
theorem hasMetricApproximationProperty_of_reflexive (α : IntervalEndpoint) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    TauCeti.HasMetricApproximationProperty ℝ E :=
  hasMetricApproximationProperty_of_isOrderContinuous
    (isOrderContinuous_of_reflexive (α := α) hRefl)

/-- For any reflexive symmetric Banach function space $E$ on $I = [0, \alpha)$ and any associate
space $E'$ of $E$, $E'$ is reflexive (`E' ≃ₗᵢ[ℝ] StrongDual ℝ E`) and order continuous. -/
theorem isOrderContinuous_associate_of_reflexive {α : IntervalEndpoint} {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [BanachFunctionSpace α E'] (hRefl : Surjective (inclusionInDoubleDual ℝ E))
    (hAssoc : IsAssociateSpace α E E') : IsOrderContinuous α E' := by
  have : IsSymmetricSpace α E' := isSymmetricSpace_of_isAssociateSpace hAssoc
  have hOC_E : IsOrderContinuous α E := isOrderContinuous_of_reflexive (α := α) hRefl
  let e := (associateDualEquiv hAssoc hOC_E).toContinuousLinearEquiv
  have hRefl_E' : Surjective (inclusionInDoubleDual ℝ E') :=
    e.surjective_inclusionInDoubleDual_iff.mpr
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)
  exact isOrderContinuous_of_reflexive (α := α) hRefl_E'

/-! ### Compact operators, injective tensor products, and approximability -/

section CompactCorollaries

/-- If the dual $E^*$ of a real normed space $E$ has the approximation property, then for any real
Banach space $X$, the canonical isometric embedding $E^* \mathbin{\widehat{\otimes}_\varepsilon} X
\hookrightarrow \mathcal{L}(E, X)$ has range equal to $\mathcal{K}(E, X)$. -/
theorem range_toOperator_eq_compactOperator_of_hasApproximationProperty_strongDual
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hAP : TauCeti.HasApproximationProperty ℝ (StrongDual ℝ E)) :
    Set.range (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X) =
      (compactOperator (RingHom.id ℝ) E X : Set (E →L[ℝ] X)) := by
  rw [TauCeti.CompletedInjectiveTensor.range_toOperator]
  apply Subset.antisymm
  · exact closure_minimal (fun R hR ↦ LinearMap.HasFiniteRange.isCompactOperator hR)
      isClosed_setOfPred_isCompactOperator
  · intro T hT
    change IsCompactOperator T at hT
    rw [Metric.mem_closure_iff]; intro ε hε
    let T' : StrongDual ℝ X →L[ℝ] StrongDual ℝ E := ContinuousLinearMap.precomp ℝ T
    have hT' : IsCompactOperator T' := hT.precomp
    let K : Set (StrongDual ℝ E) := closure (T' '' Metric.closedBall 0 1)
    have hK : IsCompact K :=
      (hT'.totallyBounded_image_closedBall 1).closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨S, hS, hSK⟩ := TauCeti.hasApproximationProperty_iff.mp hAP K hK (ε / 2) (half_pos hε)
    obtain ⟨⟨w⟩, hwS⟩ := (TauCeti.InjectiveTensor.mem_range_toOperator_iff S).mpr hS
    simp only [LinearIsometry.coe_toLinearMap, TauCeti.InjectiveTensor.toOperator_mk] at hwS
    have hex_R : ∀ u : StrongDual ℝ (StrongDual ℝ E) ⊗[ℝ] StrongDual ℝ E,
        ∃ R : E →L[ℝ] X, R.toLinearMap.HasFiniteRange ∧
          ∀ (ψ : StrongDual ℝ X) (e : E),
            ψ (R e) = TensorProduct.toOperator u (T' ψ) e := by
      intro u
      induction u with
      | tmul Ψ f =>
        obtain ⟨x, ⟨-, hpair⟩, -⟩ := hT.isWeaklyCompact.existsUnique_norm_le_forall_apply_eq Ψ
        refine ⟨f.smulRight x, ?_, fun ψ e ↦ ?_⟩
        · simpa using TauCeti.InjectiveTensor.hasFiniteRange_toOperator
            (𝕜 := ℝ) (E := E) (F := X) ⟨f ⊗ₜ x⟩
        · simp [T', ContinuousLinearMap.smulRight_apply, hpair ψ, mul_comm]
      | add u₁ u₂ ih₁ ih₂ =>
        obtain ⟨R₁, hR₁, heq₁⟩ := ih₁; obtain ⟨R₂, hR₂, heq₂⟩ := ih₂
        refine ⟨R₁ + R₂, hR₁.add hR₂, fun ψ e ↦ ?_⟩
        simp [heq₁ ψ e, heq₂ ψ e]
    obtain ⟨R, hR_fin, hR_eq⟩ := hex_R w
    refine ⟨R, hR_fin, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun e ↦ ?_).trans_lt
      (half_lt_self hε)
    refine norm_le_dual_bound ℝ (R e - T e) (by positivity) fun ψ ↦ ?_
    rcases eq_or_ne ‖ψ‖ 0 with hψ0 | hψ0
    · rw [hψ0, mul_zero, norm_eq_zero.mp hψ0, zero_apply, norm_zero]
    · have hψpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
      let ψ₁ : StrongDual ℝ X := ‖ψ‖⁻¹ • ψ
      have hψ₁_mem : T' ψ₁ ∈ K := subset_closure ⟨ψ₁, mem_closedBall_zero_iff.mpr
        (by simp [ψ₁, norm_smul, inv_mul_cancel₀ hψ0]), rfl⟩
      have hS_lt : ‖S (T' ψ₁) - T' ψ₁‖ ≤ ε / 2 := (hSK _ hψ₁_mem).le
      have heval : ψ₁ (R e - T e) = (S (T' ψ₁) - T' ψ₁) e := by
        rw [map_sub, hR_eq ψ₁ e, hwS]; rfl
      have h1 : ‖ψ₁ (R e - T e)‖ ≤ (ε / 2) * ‖e‖ := by
        rw [heval]
        exact ((S (T' ψ₁) - T' ψ₁).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right hS_lt (norm_nonneg e))
      have hψ_eq : ψ = ‖ψ‖ • ψ₁ := by simp [ψ₁, smul_smul, mul_inv_cancel₀ hψ0]
      calc ‖ψ (R e - T e)‖
          = ‖ψ‖ * ‖ψ₁ (R e - T e)‖ := by
            conv_lhs => rw [hψ_eq]
            simp
        _ ≤ ‖ψ‖ * ((ε / 2) * ‖e‖) := mul_le_mul_of_nonneg_left h1 hψpos.le
        _ = (ε / 2) * ‖e‖ * ‖ψ‖ := by ring

/-- Linear isometric equivalence $E^* \mathbin{\widehat{\otimes}_\varepsilon} X \simeq
\mathcal{K}(E, X)$ whenever $E^*$ has the approximation property and $X$ is a Banach space. -/
noncomputable def completedInjectiveTensorEquivCompactOperatorOfAP
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (hAP : TauCeti.HasApproximationProperty ℝ (StrongDual ℝ E)) :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) E X :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X).toLinearMap.codRestrict
        (compactOperator (RingHom.id ℝ) E X) fun u ↦ by
          rw [← SetLike.mem_coe,
            ← range_toOperator_eq_compactOperator_of_hasApproximationProperty_strongDual hAP]
          exact ⟨u, rfl⟩
      norm_map' := fun u ↦ (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X).norm_map u }
    fun ⟨T, hT⟩ ↦ by
      rw [← SetLike.mem_coe,
        ← range_toOperator_eq_compactOperator_of_hasApproximationProperty_strongDual hAP] at hT
      obtain ⟨u, rfl⟩ := hT; exact ⟨u, rfl⟩

/-- Corollary 5.2 (`main.tex:972-978`, range form): if $E$ is an order-continuous symmetric
Banach function space on $I = [0, \alpha)$ and $E'$ is an order-continuous associate space of $E$
(identifying $E^*$ isometrically with the symmetric associate space $E'$), then for every Banach
space $X$ the range of $E^* \mathbin{\widehat{\otimes}_\varepsilon} X \hookrightarrow
\mathcal{L}(E, X)$ is the space $\mathcal{K}(E, X)$ of compact operators. -/
theorem range_toOperator_eq_compactOperator {α : IntervalEndpoint} {E E' X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] (hOC_E : IsOrderContinuous α E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E']
    (hAssoc : IsAssociateSpace α E E') (hOC_E' : IsOrderContinuous α E')
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Set.range (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X) =
      (compactOperator (RingHom.id ℝ) E X : Set (E →L[ℝ] X)) :=
  range_toOperator_eq_compactOperator_of_hasApproximationProperty_strongDual
    (hasMetricApproximationProperty_strongDual_of_isAssociateSpace
      hOC_E hAssoc hOC_E').hasBoundedApproximationProperty.hasApproximationProperty

/-- Specialization of `range_toOperator_eq_compactOperator` to the canonical associate space
`AssociateSpace α E`. -/
theorem range_toOperator_eq_compactOperator_of_associateSpace {α : IntervalEndpoint}
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] (hOC_E : IsOrderContinuous α E)
    (hOC_dual : IsOrderContinuous α (AssociateSpace α E))
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Set.range (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X) =
      (compactOperator (RingHom.id ℝ) E X : Set (E →L[ℝ] X)) :=
  range_toOperator_eq_compactOperator hOC_E (isAssociateSpace_associateSpace α E) hOC_dual

/-- Corollary 5.2 (`main.tex:972-978`): isometric identification
$E^* \mathbin{\widehat{\otimes}_\varepsilon} X \simeq \mathcal{K}(E, X)$ for an order-continuous
symmetric Banach function space $E$ on $I = [0, \alpha)$ with order-continuous associate space
$E'$ and any Banach space $X$. -/
noncomputable def completedInjectiveTensorEquivCompactOperator {α : IntervalEndpoint}
    (E X : Type*) {E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] (hOC_E : IsOrderContinuous α E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E']
    (hAssoc : IsAssociateSpace α E E') (hOC_E' : IsOrderContinuous α E')
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) E X :=
  completedInjectiveTensorEquivCompactOperatorOfAP
    (hasMetricApproximationProperty_strongDual_of_isAssociateSpace
      hOC_E hAssoc hOC_E').hasBoundedApproximationProperty.hasApproximationProperty

@[simp, grind =]
theorem coe_completedInjectiveTensorEquivCompactOperator_apply {α : IntervalEndpoint}
    {E E' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] (hOC_E : IsOrderContinuous α E)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E']
    (hAssoc : IsAssociateSpace α E E') (hOC_E' : IsOrderContinuous α E')
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X) :
    ((completedInjectiveTensorEquivCompactOperator E X hOC_E hAssoc hOC_E' u :
      compactOperator (RingHom.id ℝ) E X) : E →L[ℝ] X) =
      TauCeti.CompletedInjectiveTensor.toOperator ℝ E X u := by rfl

/-- Specialization of `completedInjectiveTensorEquivCompactOperator` to the canonical associate
space `AssociateSpace α E`. -/
noncomputable def completedInjectiveTensorEquivCompactOperatorOfAssociateSpace
    {α : IntervalEndpoint} (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (hOC_E : IsOrderContinuous α E) (hOC_dual : IsOrderContinuous α (AssociateSpace α E))
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) E X :=
  completedInjectiveTensorEquivCompactOperator E X hOC_E (isAssociateSpace_associateSpace α E)
    hOC_dual

/-- Literal dual-BFS Corollary 5.2 (`main.tex:972-978`, range form): if $E^*$ is an
order-continuous symmetric BFS on $I = [0, \alpha)$, then without assuming order continuity of $E$,
the range of $E^* \mathbin{\widehat{\otimes}_\varepsilon} X \hookrightarrow \mathcal{L}(E, X)$
is $\mathcal{K}(E, X)$. -/
theorem range_toOperator_eq_compactOperator_of_dualBFS {α : IntervalEndpoint} {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BanachFunctionSpace α (StrongDual ℝ E)] [IsSymmetricSpace α (StrongDual ℝ E)]
    (hOC_dual : IsOrderContinuous α (StrongDual ℝ E))
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Set.range (TauCeti.CompletedInjectiveTensor.toOperator ℝ E X) =
      (compactOperator (RingHom.id ℝ) E X : Set (E →L[ℝ] X)) :=
  range_toOperator_eq_compactOperator_of_hasApproximationProperty_strongDual
    (hasMetricApproximationProperty_of_isOrderContinuous
      hOC_dual).hasBoundedApproximationProperty.hasApproximationProperty

/-- Literal dual-BFS Corollary 5.2 (`main.tex:972-978`):
$E^* \mathbin{\widehat{\otimes}_\varepsilon} X \simeq \mathcal{K}(E, X)$ whenever $E^*$ is an
order-continuous symmetric BFS on $I = [0, \alpha)$, without requiring order continuity of $E$. -/
noncomputable def completedInjectiveTensorEquivCompactOperatorOfDualBFS {α : IntervalEndpoint}
    (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BanachFunctionSpace α (StrongDual ℝ E)] [IsSymmetricSpace α (StrongDual ℝ E)]
    (hOC_dual : IsOrderContinuous α (StrongDual ℝ E))
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) E X :=
  completedInjectiveTensorEquivCompactOperatorOfAP
    (hasMetricApproximationProperty_of_isOrderContinuous
      hOC_dual).hasBoundedApproximationProperty.hasApproximationProperty

@[simp, grind =]
theorem coe_completedInjectiveTensorEquivCompactOperatorOfDualBFS_apply {α : IntervalEndpoint}
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [BanachFunctionSpace α (StrongDual ℝ E)] [IsSymmetricSpace α (StrongDual ℝ E)]
    (hOC_dual : IsOrderContinuous α (StrongDual ℝ E))
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) X) :
    ((completedInjectiveTensorEquivCompactOperatorOfDualBFS E X hOC_dual u :
      compactOperator (RingHom.id ℝ) E X) : E →L[ℝ] X) =
      TauCeti.CompletedInjectiveTensor.toOperator ℝ E X u := by rfl

/-- For any order continuous symmetric Banach function space $E$ on $I$ and any Banach space $X$,
every compact operator from $X$ into $E$ is approximable. -/
theorem isApproximableOperator_of_isCompactOperator {α : IntervalEndpoint} {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] (hOC : IsOrderContinuous α E)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X →L[ℝ] E} (hT : IsCompactOperator T) : IsApproximableOperator T := by
  rw [isApproximableOperator_iff_mem_closure]
  exact (hasMetricApproximationProperty_of_isOrderContinuous
    hOC).hasBoundedApproximationProperty.hasApproximationProperty.mem_closure_setOf_hasFiniteRange
    hT

end CompactCorollaries

/-! ### Equivalence of tensor-product reflexivity and compactness of all endomorphisms -/

section ReflexiveTensorEquivalence

/-- For a reflexive symmetric Banach function space $E$ on $I$, the completed injective tensor
product $E \mathbin{\widehat{\otimes}_\varepsilon} E^*$ is linearly isometric to the space
$\mathcal{K}(E, E)$ of compact operators on $E$ (via Corollary 5.2 applied to $E$ and its reflexive
associate space `AssociateSpace α E`). -/
noncomputable def completedInjectiveTensorSelfDualEquivCompactEndomorphism (α : IntervalEndpoint)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E) ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) E E :=
  (TauCeti.CompletedInjectiveTensor.comm ℝ E (StrongDual ℝ E)).trans <|
    completedInjectiveTensorEquivCompactOperatorOfAssociateSpace E E
      (isOrderContinuous_of_reflexive (α := α) hRefl)
      (isOrderContinuous_associate_of_reflexive hRefl (isAssociateSpace_associateSpace α E))

private noncomputable def dyadicCell (α : IntervalEndpoint) (n : ℕ) : Set α.Elem :=
  Subtype.val ⁻¹' Set.Ico ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)

private theorem measurableSet_dyadicCell (α : IntervalEndpoint) (n : ℕ) :
    MeasurableSet (dyadicCell α n) := measurable_subtype_coe measurableSet_Ico

private theorem dyadicCell_sub_set (α : IntervalEndpoint) (n : ℕ) :
    Set.Ico ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n) ⊆ α.set := by
  have hle1 : ((1 / 2 : ℝ) ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  cases α with
  | one =>
    rw [IntervalEndpoint.set_one]
    exact fun _ h ↦ ⟨(by positivity : (0 : ℝ) ≤ _).trans h.1, h.2.trans_le hle1⟩
  | top =>
    rw [IntervalEndpoint.set_top]
    exact fun _ h ↦ (by positivity : (0 : ℝ) ≤ _).trans h.1

private theorem measure_dyadicCell (α : IntervalEndpoint) (n : ℕ) :
    α.measure (dyadicCell α n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [dyadicCell, α.measure_apply, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr (dyadicCell_sub_set α n), Real.volume_Ico]
  congr 1; ring

private theorem pos_measure_dyadicCell (α : IntervalEndpoint) (n : ℕ) :
    0 < α.measure (dyadicCell α n) :=
  measure_dyadicCell α n ▸ ENNReal.ofReal_pos.mpr (by positivity)

private theorem lt_top_measure_dyadicCell (α : IntervalEndpoint) (n : ℕ) :
    α.measure (dyadicCell α n) < ⊤ :=
  measure_dyadicCell α n ▸ ENNReal.ofReal_lt_top

private theorem pairwiseDisjoint_dyadicCell (α : IntervalEndpoint) :
    Pairwise (Disjoint on dyadicCell α) := by
  intro m n hmn; rw [Function.onFun, Set.disjoint_left]; intro t htm htn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hle : ((1 / 2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith [htm.1, htn.2]
  · exact hmn rfl
  · have hle : ((1 / 2 : ℝ) ^ m) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith [htn.1, htm.2]

end ReflexiveTensorEquivalence

section ReflexiveTensorHelpers

private noncomputable def dyadicUnitVec (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (n : ℕ) : E :=
  ‖indicatorElem α E (dyadicCell α n) (measurableSet_dyadicCell α n)
    (lt_top_measure_dyadicCell α n)‖⁻¹ •
    indicatorElem α E (dyadicCell α n) (measurableSet_dyadicCell α n)
      (lt_top_measure_dyadicCell α n)

private theorem norm_dyadicUnitVec {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (n : ℕ) : ‖dyadicUnitVec α E n‖ = 1 := by
  have hpos := norm_indicatorElem_pos (E := E) (measurableSet_dyadicCell α n)
    (pos_measure_dyadicCell α n) (lt_top_measure_dyadicCell α n)
  dsimp [dyadicUnitVec]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private noncomputable def dyadicDualFunc (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (n : ℕ) : StrongDual ℝ E :=
  let e_n := indicatorElem α E (dyadicCell α n) (measurableSet_dyadicCell α n)
    (lt_top_measure_dyadicCell α n)
  let c : ℝ := ‖e_n‖ * (α.measure.real (dyadicCell α n))⁻¹
  LinearMap.mkContinuous
    { toFun := fun x ↦ c * ∫ t in dyadicCell α n, BanachFunctionSpace.toL0 x t ∂α.measure
      map_add' := fun x y ↦ by
        have hadd : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (x + y) t) =ᵐ[
            α.measure.restrict (dyadicCell α n)]
            fun t ↦ BanachFunctionSpace.toL0 x t + BanachFunctionSpace.toL0 y t := by
          rw [map_add]; exact ae_restrict_of_ae (AEEqFun.coeFn_add _ _)
        rw [integral_congr_ae hadd, integral_add
          (integrableOn_toL0 x (measurableSet_dyadicCell α n) (lt_top_measure_dyadicCell α n))
          (integrableOn_toL0 y (measurableSet_dyadicCell α n) (lt_top_measure_dyadicCell α n)),
          mul_add]
      map_smul' := fun r x ↦ by
        have hsm : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (r • x) t) =ᵐ[
            α.measure.restrict (dyadicCell α n)]
            fun t ↦ r * BanachFunctionSpace.toL0 x t := by
          rw [map_smul]; exact ae_restrict_of_ae (AEEqFun.coeFn_smul _ _)
        rw [RingHom.id_apply, integral_congr_ae hsm, integral_const_mul, smul_eq_mul]; ring }
    1 fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hstep := norm_sum_cell_avg_le (E := E) (ι := Unit) (A := fun _ ↦ dyadicCell α n)
        (fun _ ↦ measurableSet_dyadicCell α n) (fun _ ↦ pos_measure_dyadicCell α n)
        (fun _ ↦ lt_top_measure_dyadicCell α n) (fun _ _ hne ↦ (hne rfl).elim) x
      simp only [Fintype.univ_punit, Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hstep
      have hceq : |c * ∫ t in dyadicCell α n, BanachFunctionSpace.toL0 x t ∂α.measure| =
          |(α.measure.real (dyadicCell α n))⁻¹ *
            ∫ t in dyadicCell α n, BanachFunctionSpace.toL0 x t ∂α.measure| * ‖e_n‖ := by
        dsimp [c]; rw [mul_assoc, abs_mul, abs_norm, mul_comm]
      exact hceq.trans_le hstep

private theorem dyadicDualFunc_apply (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (n : ℕ) (x : E) :
    dyadicDualFunc α E n x =
      (‖indicatorElem α E (dyadicCell α n) (measurableSet_dyadicCell α n)
          (lt_top_measure_dyadicCell α n)‖ * (α.measure.real (dyadicCell α n))⁻¹) *
        ∫ t in dyadicCell α n, BanachFunctionSpace.toL0 x t ∂α.measure := rfl

private theorem norm_dyadicDualFunc_le {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (n : ℕ) : ‖dyadicDualFunc α E n‖ ≤ 1 := by
  dsimp [dyadicDualFunc]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem dyadicDualFunc_apply_dyadicUnitVec {α : IntervalEndpoint} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (m n : ℕ) :
    dyadicDualFunc α E m (dyadicUnitVec α E n) = if m = n then 1 else 0 := by
  let e_n := indicatorElem α E (dyadicCell α n) (measurableSet_dyadicCell α n)
    (lt_top_measure_dyadicCell α n)
  have hpos_m := norm_indicatorElem_pos (E := E) (measurableSet_dyadicCell α m)
    (pos_measure_dyadicCell α m) (lt_top_measure_dyadicCell α m)
  have hmeas_pos : 0 < α.measure.real (dyadicCell α m) :=
    ENNReal.toReal_pos (pos_measure_dyadicCell α m).ne' (lt_top_measure_dyadicCell α m).ne
  rw [dyadicDualFunc_apply]
  have hsm : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (dyadicUnitVec α E n) t) =ᵐ[
      α.measure.restrict (dyadicCell α m)]
      fun t ↦ ‖e_n‖⁻¹ * (dyadicCell α n).indicator (fun _ ↦ (1 : ℝ)) t := by
    have h1 : ⇑(BanachFunctionSpace.toL0 (α := α) (‖e_n‖⁻¹ • e_n)) =ᵐ[α.measure]
        ‖e_n‖⁻¹ • ⇑(BanachFunctionSpace.toL0 e_n) := by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _
    rw [toL0_indicatorElem] at h1
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae
      (AEEqFun.coeFn_mk ((dyadicCell α n).indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator (measurableSet_dyadicCell α n)))] with t ht1 ht2
    exact ht1.trans (by rw [Pi.smul_apply, smul_eq_mul, ht2])
  rw [integral_congr_ae hsm, integral_const_mul]
  split_ifs with hmn
  · subst hmn
    have hind : (∫ t in dyadicCell α m, (dyadicCell α m).indicator (fun _ ↦ (1 : ℝ)) t ∂α.measure) =
        α.measure.real (dyadicCell α m) := by
      rw [integral_congr_ae ((ae_restrict_mem (measurableSet_dyadicCell α m)).mono fun t ht ↦
        Set.indicator_of_mem ht _), setIntegral_const, smul_eq_mul, mul_one]
    rw [hind]; dsimp [e_n]; field_simp [hpos_m.ne', hmeas_pos.ne']
  · have hdisj := pairwiseDisjoint_dyadicCell α hmn
    have hind : (∫ t in dyadicCell α m, (dyadicCell α n).indicator (fun _ ↦ (1 : ℝ)) t ∂α.measure) =
        0 := by
      rw [integral_congr_ae ((ae_restrict_mem (measurableSet_dyadicCell α m)).mono fun t ht ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp hdisj ht) _), integral_zero]
    rw [hind, mul_zero, mul_zero]

/-- No symmetric Banach function space on $I = [0, \alpha)$ is finite-dimensional. -/
theorem not_finiteDimensional_of_isSymmetricSpace (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] : ¬ FiniteDimensional ℝ E := by
  intro hfin
  have hli : LinearIndependent ℝ (dyadicUnitVec α E) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hf := congrArg (dyadicDualFunc α E i) hsum
    rw [map_sum, map_zero] at hf
    simp only [map_smul, smul_eq_mul, dyadicDualFunc_apply_dyadicUnitVec, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte] at hf
    exact hf
  exact Module.Finite.not_linearIndependent_of_infinite (dyadicUnitVec α E) hli

private theorem not_forall_isCompactOperator (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] : ¬ ∀ T : E →L[ℝ] E, IsCompactOperator T := fun hall ↦
  not_finiteDimensional_of_isSymmetricSpace α E
    (FiniteDimensional.of_isCompactOperator_id (hall (ContinuousLinearMap.id ℝ E)))

private theorem not_reflexive_completedInjectiveTensor_self_dual (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] :
    ¬ Surjective (inclusionInDoubleDual ℝ
      (TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E))) := by
  let u (j : ℕ) : TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E) :=
    ∑ k ∈ Finset.range (j + 1),
      ((⟨dyadicUnitVec α E k ⊗ₜ dyadicDualFunc α E k⟩ :
        TauCeti.InjectiveTensor ℝ E (StrongDual ℝ E)) :
        TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E))
  have hu_norm (j : ℕ) : ‖u j‖ ≤ 1 := by
    let wj : TauCeti.InjectiveTensor ℝ (StrongDual ℝ E) E :=
      ⟨∑ k ∈ Finset.range (j + 1), dyadicDualFunc α E k ⊗ₜ dyadicUnitVec α E k⟩
    have hu_eq : TauCeti.CompletedInjectiveTensor.comm ℝ E (StrongDual ℝ E) (u j) =
        (wj : TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) E) := by
      simp only [u, map_sum, TauCeti.CompletedInjectiveTensor.comm_coe,
        TauCeti.InjectiveTensor.comm_tmul]
      let fMap : TauCeti.InjectiveTensor ℝ (StrongDual ℝ E) E →+
          TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) E :=
        (UniformSpace.Completion.toComplL (S := ℝ)
          (α := TauCeti.InjectiveTensor ℝ (StrongDual ℝ E) E)).toAddMonoidHom
      have hf (t : TauCeti.InjectiveTensor ℝ (StrongDual ℝ E) E) :
          (t : TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ E) E) = fMap t := rfl
      simp_rw [hf, ← map_sum]; congr 1; dsimp [wj]
      induction j with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]; nth_rw 2 [Finset.sum_range_succ]
        rw [ih, TauCeti.InjectiveTensor.mk_add]
    rw [← (TauCeti.CompletedInjectiveTensor.comm ℝ E (StrongDual ℝ E)).norm_map (u j), hu_eq,
      UniformSpace.Completion.norm_coe, ← (TauCeti.InjectiveTensor.toOperator ℝ E E).norm_map wj]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, TauCeti.InjectiveTensor.toOperator_mk, map_sum, sum_apply]
    have hterm_eq : (∑ k ∈ Finset.range (j + 1),
        TensorProduct.toOperator (dyadicDualFunc α E k ⊗ₜ dyadicUnitVec α E k) x) =
        ∑ k : Fin (j + 1),
          ((α.measure.real (dyadicCell α k.1))⁻¹ *
            ∫ t in dyadicCell α k.1, BanachFunctionSpace.toL0 x t ∂α.measure) •
            indicatorElem α E (dyadicCell α k.1) (measurableSet_dyadicCell α k.1)
              (lt_top_measure_dyadicCell α k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos := norm_indicatorElem_pos (E := E) (measurableSet_dyadicCell α k.1)
        (pos_measure_dyadicCell α k.1) (lt_top_measure_dyadicCell α k.1)
      simp only [TensorProduct.toOperator_tmul, ContinuousLinearMap.smulRight_apply,
        dyadicUnitVec, smul_smul, dyadicDualFunc_apply]
      congr 1; field_simp [hpos.ne']
    rw [hterm_eq]
    exact norm_sum_cell_avg_le
      (fun k : Fin (j + 1) ↦ measurableSet_dyadicCell α k.1)
      (fun k : Fin (j + 1) ↦ pos_measure_dyadicCell α k.1)
      (fun k : Fin (j + 1) ↦ lt_top_measure_dyadicCell α k.1)
      (fun k₁ k₂ hne ↦ pairwiseDisjoint_dyadicCell α (Fin.val_ne_of_ne hne)) x
  let B (i : ℕ) : TauCeti.IntegralBilinearForm ℝ E (StrongDual ℝ E) :=
    TauCeti.IntegralBilinearForm.smulRight (dyadicDualFunc α E i)
      (inclusionInDoubleDual ℝ E (dyadicUnitVec α E i))
  let Φ (i : ℕ) : StrongDual ℝ (TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E)) :=
    (TauCeti.IntegralBilinearForm.liftIsometry ℝ E (StrongDual ℝ E) (B i)).fromCompletion
  have hΦ_norm (i : ℕ) : ‖Φ i‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_fromCompletion, LinearIsometryEquiv.norm_map,
      TauCeti.IntegralBilinearForm.norm_smulRight,
      show ‖inclusionInDoubleDual ℝ E (dyadicUnitVec α E i)‖ = ‖dyadicUnitVec α E i‖ from
        (inclusionInDoubleDualLi ℝ (E := E)).norm_map _, norm_dyadicUnitVec, mul_one]
    exact norm_dyadicDualFunc_le i
  have hΦ_eval (i j : ℕ) : Φ i (u j) = if i ≤ j then 1 else 0 := by
    simp only [u, Φ, B, map_sum, ContinuousLinearMap.fromCompletion_apply_coe,
      TauCeti.IntegralBilinearForm.liftIsometry_apply_tmul,
      TauCeti.IntegralBilinearForm.toContinuousLinearMap_smulRight,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      NormedSpace.dual_def, dyadicDualFunc_apply_dyadicUnitVec, smul_eq_mul]
    split_ifs with hij
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact (hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).elim
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : i ≠ k := fun heq ↦ hij (Nat.lt_succ_iff.mp (Finset.mem_range.mp (heq ▸ hk)))
      simp [hne]
  exact TauCeti.not_surjective_inclusionInDoubleDual_of_exists_seq_dual_triangular
    one_ne_zero ⟨1, hu_norm⟩ ⟨1, hΦ_norm⟩
    (fun i j hij ↦ by rw [hΦ_eval, ite_eq_left_iff.mpr fun h ↦ (h hij).elim])
    (fun i j hji ↦ by rw [hΦ_eval, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hji h).elim])

private noncomputable def tailCut (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] (i : ℕ) (x : E) :
    α.Elem →ₘ[α.measure] ℝ :=
  AEEqFun.mk ((Subtype.val ⁻¹' Set.Ico 0 ((1 / 2 : ℝ) ^ i)).indicator
      (BanachFunctionSpace.toL0 x))
    ((BanachFunctionSpace.toL0 x).aestronglyMeasurable.indicator
      (measurable_subtype_coe measurableSet_Ico))

private theorem tailCut_exists (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] (i : ℕ) (x : E) :
    ∃ y : E, BanachFunctionSpace.toL0 y = tailCut α E i x ∧ ‖y‖ ≤ ‖x‖ :=
  BanachFunctionSpace.ideal (tailCut α E i x) x (by
    let Bi : Set α.Elem := Subtype.val ⁻¹' Set.Ico 0 ((1 / 2 : ℝ) ^ i)
    filter_upwards [AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 x))
      ((BanachFunctionSpace.toL0 x).aestronglyMeasurable.indicator
        (measurable_subtype_coe measurableSet_Ico))] with t ht
    rw [show tailCut α E i x = AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 x)) _ from rfl,
      ht]
    by_cases hmem : t ∈ Bi <;> simp [hmem])

private noncomputable def tailRestrictCLM (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    (i : ℕ) : E →L[ℝ] E :=
  let Bi : Set α.Elem := Subtype.val ⁻¹' Set.Ico 0 ((1 / 2 : ℝ) ^ i)
  LinearMap.mkContinuous
    { toFun := fun x ↦ (tailCut_exists α E i x).choose
      map_add' := fun x y ↦ by
        apply BanachFunctionSpace.toL0_injective (α := α)
        rw [map_add, (tailCut_exists α E i (x + y)).choose_spec.1,
          (tailCut_exists α E i x).choose_spec.1, (tailCut_exists α E i y).choose_spec.1]
        apply AEEqFun.ext
        have hadd : ⇑(BanachFunctionSpace.toL0 (α := α) (x + y)) =ᵐ[α.measure]
            fun t ↦ BanachFunctionSpace.toL0 x t + BanachFunctionSpace.toL0 y t :=
          (map_add (BanachFunctionSpace.toL0 (α := α)) x y).symm ▸ AEEqFun.coeFn_add _ _
        filter_upwards [AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 (x + y))) _,
          AEEqFun.coeFn_add (tailCut α E i x) (tailCut α E i y),
          AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 x)) _,
          AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 y)) _, hadd]
          with t hxy hc hx hy ha
        rw [hc, Pi.add_apply]
        change (AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 (x + y))) _) t =
          (AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 x)) _) t +
            (AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 y)) _) t
        rw [hxy, hx, hy]; by_cases ht : t ∈ Bi
        · simp only [Set.indicator_of_mem ht]; exact ha
        · simp only [Set.indicator_of_notMem ht, add_zero]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]; apply BanachFunctionSpace.toL0_injective (α := α)
        rw [map_smul, (tailCut_exists α E i (c • x)).choose_spec.1,
          (tailCut_exists α E i x).choose_spec.1]; apply AEEqFun.ext
        have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) (c • x)) =ᵐ[α.measure]
            fun t ↦ c * BanachFunctionSpace.toL0 x t :=
          (map_smul (BanachFunctionSpace.toL0 (α := α)) c x).symm ▸ AEEqFun.coeFn_smul _ _
        filter_upwards [AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 (c • x))) _,
          AEEqFun.coeFn_smul c (tailCut α E i x),
          AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 x)) _, hsm]
          with t hcx hc hx hs
        rw [hc, Pi.smul_apply, smul_eq_mul]
        change (AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 (c • x))) _) t =
          c * (AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 x)) _) t
        rw [hcx, hx]; by_cases ht : t ∈ Bi
        · simp only [Set.indicator_of_mem ht]; exact hs
        · simp only [Set.indicator_of_notMem ht, mul_zero] }
    1 fun x ↦ by rw [one_mul]; exact (tailCut_exists α E i x).choose_spec.2

private theorem norm_tailRestrictCLM_le {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] (i : ℕ) :
    ‖tailRestrictCLM α E i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (tailCut_exists α E i x).choose_spec.2

private theorem tailRestrictCLM_dyadicUnitVec {α : IntervalEndpoint} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (i j : ℕ) :
    tailRestrictCLM α E i (dyadicUnitVec α E j) =
      if i ≤ j then dyadicUnitVec α E j else 0 := by
  let Bi : Set α.Elem := Subtype.val ⁻¹' Set.Ico 0 ((1 / 2 : ℝ) ^ i)
  let e_j := indicatorElem α E (dyadicCell α j) (measurableSet_dyadicCell α j)
    (lt_top_measure_dyadicCell α j)
  let u_j := dyadicUnitVec α E j
  have hL0_tail : BanachFunctionSpace.toL0 (α := α) (tailRestrictCLM α E i u_j) =
      tailCut α E i u_j := (tailCut_exists α E i u_j).choose_spec.1
  have hu_ae : ⇑(BanachFunctionSpace.toL0 (α := α) u_j) =ᵐ[α.measure]
      fun t ↦ ‖e_j‖⁻¹ * (dyadicCell α j).indicator (fun _ ↦ (1 : ℝ)) t := by
    have hsm : ⇑(BanachFunctionSpace.toL0 (α := α) (‖e_j‖⁻¹ • e_j)) =ᵐ[α.measure]
        ‖e_j‖⁻¹ • ⇑(BanachFunctionSpace.toL0 (α := α) e_j) :=
      (map_smul (BanachFunctionSpace.toL0 (α := α) (E := E)) ‖e_j‖⁻¹ e_j).symm ▸
        AEEqFun.coeFn_smul ‖e_j‖⁻¹ (BanachFunctionSpace.toL0 (α := α) e_j)
    rw [toL0_indicatorElem] at hsm
    filter_upwards [hsm, AEEqFun.coeFn_mk ((dyadicCell α j).indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator (measurableSet_dyadicCell α j))] with t ht1 ht2
    exact ht1.trans (by rw [Pi.smul_apply, smul_eq_mul, ht2])
  apply BanachFunctionSpace.toL0_injective (α := α); rw [hL0_tail]; apply AEEqFun.ext
  have hcut_eq : tailCut α E i u_j = AEEqFun.mk (Bi.indicator (BanachFunctionSpace.toL0 u_j))
      ((BanachFunctionSpace.toL0 u_j).aestronglyMeasurable.indicator
        (measurable_subtype_coe measurableSet_Ico)) := rfl
  split_ifs with hij
  · have hsub : dyadicCell α j ⊆ Bi := fun t ht ↦
      ⟨(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1)).trans ht.1,
       ht.2.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)⟩
    filter_upwards [AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 u_j)) _,
      hu_ae] with t hmk hu
    change (tailCut α E i u_j) t = BanachFunctionSpace.toL0 (α := α) u_j t
    rw [hcut_eq, hmk]; by_cases htB : t ∈ Bi
    · rw [Set.indicator_of_mem htB]
    · rw [Set.indicator_of_notMem htB, hu, Set.indicator_of_notMem (fun h ↦ htB (hsub h)), mul_zero]
  · have hji : j + 1 ≤ i := Nat.succ_le_of_lt (not_le.mp hij)
    have hdisj : Disjoint Bi (dyadicCell α j) := Set.disjoint_left.mpr fun t htB htd ↦ by
      have hpow : ((1 / 2 : ℝ) ^ i) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hji
      linarith [htB.2, htd.1]
    rw [map_zero]
    filter_upwards [AEEqFun.coeFn_mk (Bi.indicator (BanachFunctionSpace.toL0 u_j)) _,
      hu_ae, AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t hmk hu h0
    rw [hcut_eq, hmk, h0, Pi.zero_apply]; by_cases htB : t ∈ Bi
    · rw [Set.indicator_of_mem htB, hu,
        Set.indicator_of_notMem (Set.disjoint_left.mp hdisj htB), mul_zero]
    · rw [Set.indicator_of_notMem htB]

private theorem not_reflexive_completedProjectiveTensor_self_dual (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] :
    ¬ Surjective (inclusionInDoubleDual ℝ
      (TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E))) := by
  let v (j : ℕ) : TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E) :=
    ((⟨dyadicUnitVec α E j ⊗ₜ dyadicDualFunc α E j⟩ :
      TauCeti.ProjectiveTensor ℝ E (StrongDual ℝ E)) :
      TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E))
  have hv_norm (j : ℕ) : ‖v j‖ ≤ 1 :=
    (TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le _ _).trans
      (by rw [norm_dyadicUnitVec, one_mul]; exact norm_dyadicDualFunc_le j)
  let B (i : ℕ) : E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ :=
    (inclusionInDoubleDual ℝ E).comp (tailRestrictCLM α E i)
  let Ψ (i : ℕ) : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E)) :=
    TauCeti.CompletedProjectiveTensor.liftIsometry ℝ E (StrongDual ℝ E) ℝ (B i)
  have hΨ_norm (i : ℕ) : ‖Ψ i‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, show B i x = inclusionInDoubleDual ℝ E (tailRestrictCLM α E i x) from rfl,
      show ‖inclusionInDoubleDual ℝ E (tailRestrictCLM α E i x)‖ = ‖tailRestrictCLM α E i x‖ from
        (inclusionInDoubleDualLi ℝ (E := E)).norm_map _]
    exact ((tailRestrictCLM α E i).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_tailRestrictCLM_le i))
  have hΨ_eval (i j : ℕ) : Ψ i (v j) = if i ≤ j then 1 else 0 := by
    simp only [Ψ, v, B, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul, ContinuousLinearMap.comp_apply,
      NormedSpace.dual_def, tailRestrictCLM_dyadicUnitVec]
    split_ifs <;> simp [dyadicDualFunc_apply_dyadicUnitVec]
  exact TauCeti.not_surjective_inclusionInDoubleDual_of_exists_seq_dual_triangular
    one_ne_zero ⟨1, hv_norm⟩ ⟨1, hΨ_norm⟩
    (fun i j hij ↦ by rw [hΨ_eval, ite_eq_left_iff.mpr fun h ↦ (h hij).elim])
    (fun i j hji ↦ by rw [hΨ_eval, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hji h).elim])

end ReflexiveTensorHelpers

section ReflexiveTensorEquivalenceMain

/-- For a reflexive symmetric Banach function space $E$ on $I$, reflexivity of $\mathcal{K}(E, E)$
is equivalent to reflexivity of $E \mathbin{\widehat{\otimes}_\varepsilon} E^*$. -/
theorem reflexive_compactOperator_iff_reflexive_completedInjectiveTensor (α : IntervalEndpoint)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    Surjective (inclusionInDoubleDual ℝ (compactOperator (RingHom.id ℝ) E E)) ↔
      Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E))) :=
  (completedInjectiveTensorSelfDualEquivCompactEndomorphism
    α hRefl).symm.toContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff

/-- For a reflexive symmetric Banach function space $E$ on $I$, reflexivity of
$E \mathbin{\widehat{\otimes}_\varepsilon} E^*$ is equivalent to reflexivity of
$E \mathbin{\widehat{\otimes}_\pi} E^*$. -/
theorem reflexive_completedInjectiveTensor_iff_reflexive_completedProjectiveTensor
    (α : IntervalEndpoint) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (_hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E))) ↔
      Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E))) :=
  iff_of_false (not_reflexive_completedInjectiveTensor_self_dual α E)
    (not_reflexive_completedProjectiveTensor_self_dual α E)

/-- For a reflexive symmetric Banach function space $E$ on $I$, reflexivity of
$E \mathbin{\widehat{\otimes}_\pi} E^*$ is equivalent to compactness of every bounded linear
operator from $E$ into $E$. -/
theorem reflexive_completedProjectiveTensor_iff_forall_isCompactOperator (α : IntervalEndpoint)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (_hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E))) ↔
      ∀ T : E →L[ℝ] E, IsCompactOperator T :=
  iff_of_false (not_reflexive_completedProjectiveTensor_self_dual α E)
    (not_forall_isCompactOperator α E)

/-- For a reflexive symmetric Banach function space $E$ on $I$, reflexivity of
$\mathcal{K}(E, E)$ is equivalent to compactness of every bounded linear operator on $E$. -/
theorem reflexive_compactOperator_iff_forall_isCompactOperator (α : IntervalEndpoint) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E]
    [IsSymmetricSpace α E] (hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    Surjective (inclusionInDoubleDual ℝ (compactOperator (RingHom.id ℝ) E E)) ↔
      ∀ T : E →L[ℝ] E, IsCompactOperator T :=
  (reflexive_compactOperator_iff_reflexive_completedInjectiveTensor α hRefl).trans <|
    (reflexive_completedInjectiveTensor_iff_reflexive_completedProjectiveTensor α hRefl).trans
      (reflexive_completedProjectiveTensor_iff_forall_isCompactOperator α hRefl)

/-- Corollary 5.3 (`main.tex:980-995`): for a reflexive symmetric Banach function space $E$
on $I$, reflexivity of $\mathcal{K}(E, E)$, of $E \mathbin{\widehat{\otimes}_\varepsilon} E^*$,
of $E \mathbin{\widehat{\otimes}_\pi} E^*$, and compactness of every bounded endomorphism on $E$
are all equivalent. -/
theorem reflexive_compactOperator_tfae (α : IntervalEndpoint) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (hRefl : Surjective (inclusionInDoubleDual ℝ E)) :
    List.TFAE [
      Surjective (inclusionInDoubleDual ℝ (compactOperator (RingHom.id ℝ) E E)),
      Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedInjectiveTensor ℝ E (StrongDual ℝ E))),
      Surjective (inclusionInDoubleDual ℝ
        (TauCeti.CompletedProjectiveTensor ℝ E (StrongDual ℝ E))),
      ∀ T : E →L[ℝ] E, IsCompactOperator T] := by
  tfae_have 1 ↔ 2 := reflexive_compactOperator_iff_reflexive_completedInjectiveTensor α hRefl
  tfae_have 2 ↔ 3 :=
    reflexive_completedInjectiveTensor_iff_reflexive_completedProjectiveTensor α hRefl
  tfae_have 3 ↔ 4 := reflexive_completedProjectiveTensor_iff_forall_isCompactOperator α hRefl
  tfae_finish

end ReflexiveTensorEquivalenceMain

/-! ### Concrete instantiations on $L^p(I)$ ($1 \le p \le \infty$) and $(L^2(I))^*$ -/

section LpInstances

private theorem memLp_exp_neg (α : IntervalEndpoint) (p : ℝ≥0∞) :
    MemLp (fun t : α.Elem ↦ Real.exp (-(t : ℝ))) p α.measure := by
  have hmeas : Measurable (fun t : α.Elem ↦ Real.exp (-(t : ℝ))) :=
    Real.continuous_exp.measurable.comp measurable_subtype_coe.neg
  have hle1 (t : α.Elem) : ‖Real.exp (-(t : ℝ))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (α.set_subset_Ici t.2))
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas.aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall hle1)
  · rw [MeasureTheory.memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas.aestronglyMeasurable]
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hmap : ∫⁻ t : α.Elem, ‖Real.exp (-(t : ℝ))‖ₑ ^ p.toReal ∂α.measure =
        ∫⁻ s in α.set, ‖Real.exp (-s)‖ₑ ^ p.toReal ∂volume := by
      rw [← α.map_subtype_measure,
        lintegral_map (f := fun s : ℝ ↦ ‖Real.exp (-s)‖ₑ ^ p.toReal)
          ((Real.continuous_exp.measurable.comp measurable_neg).eNorm.pow_const _)
          measurable_subtype_coe]
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-p.toReal * s)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
    have hIci_lt : ∫⁻ s in Set.Ici (0 : ℝ), ‖Real.exp (-s)‖ₑ ^ p.toReal < ⊤ := by
      rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ))),
        show (∫⁻ s in Set.Ioi (0 : ℝ), ‖Real.exp (-s)‖ₑ ^ p.toReal) =
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p.toReal * s)) from
          lintegral_congr fun s ↦ by
            rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
              ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (-s), mul_neg,
              ← neg_mul],
        ← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    rw [hmap]; exact ((lintegral_mono_set α.set_subset_Ici).trans_lt hIci_lt).ne

/-- $L^p(I)$ ($1 \le p \le \infty$) is a Banach function space on $I = [0, \alpha)$. -/
noncomputable instance instBanachFunctionSpaceLp (α : IntervalEndpoint) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : BanachFunctionSpace α (Lp ℝ p α.measure) where
  toL0 := (Lp.LpSubmodule ℝ ℝ p α.measure).subtype
  toL0_injective := Subtype.val_injective
  ideal f y hdom := by
    have hmem : MemLp f p α.measure := (Lp.memLp y).of_le f.aestronglyMeasurable
      (hdom.mono fun t ht ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact ht)
    refine ⟨MemLp.toLp f hmem, AEEqFun.ext (MemLp.coeFn_toLp hmem), ?_⟩
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [MemLp.coeFn_toLp hmem, hdom] with t ht hdt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ht]; exact hdt
  exists_strictly_pos := by
    let h := memLp_exp_neg α p; refine ⟨h.toLp _, ?_⟩
    filter_upwards [MemLp.coeFn_toLp h] with t ht
    change 0 < (h.toLp _ : α.Elem →ₘ[α.measure] ℝ) t; rw [ht]; exact Real.exp_pos _

private theorem lp_toL0_eq (α : IntervalEndpoint) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (y : Lp ℝ p α.measure) : BanachFunctionSpace.toL0 (α := α) y = (y : α.Elem →ₘ[α.measure] ℝ) :=
  rfl

/-- $L^p(I)$ ($1 \le p \le \infty$) is a symmetric (rearrangement-invariant) Banach function
space on $I = [0, \alpha)$. -/
instance instIsSymmetricSpaceLp (α : IntervalEndpoint) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsSymmetricSpace α (Lp ℝ p α.measure) where
  mem_and_norm_eq_of_equimeasurable f y hfg := by
    have heq_eLp (u : α.Elem →ₘ[α.measure] ℝ) :
        eLpNorm u p α.measure = eLpNorm (decRearr α u) p (volume.restrict (Set.Ioi 0)) := by
      have hdec : decRearr α u = α.measure.decreasingRearrangement (‖u ·‖ₑ) :=
        funext (decRearr_def α u)
      have hme : AEMeasurable (‖u ·‖ₑ) α.measure := u.aestronglyMeasurable.eNorm
      rw [hdec, α.measure.eLpNorm_decreasingRearrangement hme]
      exact eLpNorm_congr_eNorm_ae u.aestronglyMeasurable hme.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ (eNorm_eq_self _).symm)
    have heLp : eLpNorm f p α.measure = eLpNorm (y : α.Elem →ₘ[α.measure] ℝ) p α.measure := by
      rw [heq_eLp f, heq_eLp (y : α.Elem →ₘ[α.measure] ℝ), ← lp_toL0_eq α p y, hfg.decRearr_eq]
    have hmem : MemLp f p α.measure := by
      rw [MeasureTheory.memLp_iff, heLp]; exact Lp.eLpNorm_lt_top y
    refine ⟨hmem.toLp f, ?_, ?_⟩
    · rw [lp_toL0_eq]; exact AEEqFun.ext (MemLp.coeFn_toLp hmem)
    · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem), heLp]

/-- For every finite exponent $1 \le p < \infty$, $L^p(I)$ is order continuous on
$I = [0, \alpha)$. -/
theorem isOrderContinuous_lp (α : IntervalEndpoint) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsOrderContinuous α (Lp ℝ p α.measure) := by
  rw [isOrderContinuous_def]; intro x
  rw [isOrderContinuousPoint_def]; intro xn hdom hlim
  simp_rw [lp_toL0_eq] at hdom hlim
  have heLp : Tendsto (fun n ↦ eLpNorm (fun t ↦ (xn n : α.Elem → ℝ) t - 0) p α.measure)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp
      (f := fun n t ↦ (xn n : α.Elem →ₘ[α.measure] ℝ) t) (g := fun _ ↦ (0 : ℝ))
      (Eventually.of_forall fun n ↦ (Lp.memLp (xn n)).aestronglyMeasurable) (Lp.memLp x)
      (Eventually.of_forall fun n ↦ (hdom n).mono fun t ht ↦ by
        rw [sub_zero, ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht.1]
        exact ENNReal.ofReal_le_ofReal ht.2)
      (hlim.mono fun t ht ↦ ht)
  have heLp' : Tendsto (fun n ↦ eLpNorm (xn n : α.Elem → ℝ) p α.measure) atTop (𝓝 0) := by
    simpa only [sub_zero] using heLp
  simp_rw [Lp.norm_def]
  exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp'

/-- For every finite exponent $1 \le p < \infty$, $L^p(I)$ has the Fatou property on
$I = [0, \alpha)$. -/
theorem hasFatouProperty_lp (α : IntervalEndpoint) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasFatouProperty α (Lp ℝ p α.measure) := by
  rw [hasFatouProperty_def]; intro xn f hnn hmono ⟨M, hM⟩ hlim
  simp_rw [lp_toL0_eq] at hnn hmono hlim
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let M' : ℝ := max M 0
  have hnorm_le (n : ℕ) : ‖xn n‖ ≤ M' := (hM ⟨n, rfl⟩).trans (le_max_left _ _)
  have hlint_n (n : ℕ) :
      ∫⁻ t, ENNReal.ofReal (|(xn n : α.Elem →ₘ[α.measure] ℝ) t| ^ p.toReal) ∂α.measure =
        ENNReal.ofReal (‖xn n‖ ^ p.toReal) := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable (xn n))
    rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (xn n)), heq, one_div, ENNReal.rpow_inv_rpow hr.ne']
    exact lintegral_congr fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  have hae_all : ∀ᵐ t ∂α.measure, (∀ n, 0 ≤ (xn n : α.Elem →ₘ[α.measure] ℝ) t) ∧
      (∀ n, (xn n : α.Elem →ₘ[α.measure] ℝ) t ≤
        (xn (n + 1) : α.Elem →ₘ[α.measure] ℝ) t) ∧
      Tendsto (fun n ↦ (xn n : α.Elem →ₘ[α.measure] ℝ) t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_all_iff.mpr hnn, ae_all_iff.mpr hmono, hlim] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let g (n : ℕ) (t : α.Elem) : ℝ≥0∞ :=
    ⨆ (k : ℕ) (_ : k ≤ n), ENNReal.ofReal (|(xn k : α.Elem →ₘ[α.measure] ℝ) t| ^ p.toReal)
  have hg_mono : Monotone g := fun m n hmn t ↦ biSup_mono fun k hk ↦ hk.trans hmn
  have hg_meas (n : ℕ) : Measurable (g n) := Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (xn k : α.Elem →ₘ[α.measure] ℝ).measurable).pow_const _)
  have hg_ae_eq (n : ℕ) : g n =ᵐ[α.measure]
      fun t ↦ ENNReal.ofReal (|(xn n : α.Elem →ₘ[α.measure] ℝ) t| ^ p.toReal) := by
    filter_upwards [hae_all] with t ⟨ht0, htmono, _⟩
    refine le_antisymm (iSup₂_le fun k hk ↦ ENNReal.ofReal_le_ofReal ?_)
      (le_iSup₂_of_le n le_rfl le_rfl)
    rw [abs_of_nonneg (ht0 k), abs_of_nonneg (ht0 n)]
    exact Real.rpow_le_rpow (ht0 k) (monotone_nat_of_le_succ htmono hk) hr.le
  have hsup_eq : (fun t ↦ ⨆ n, g n t) =ᵐ[α.measure] fun t ↦ ENNReal.ofReal (|f t| ^ p.toReal) := by
    filter_upwards [hae_all, ae_all_iff.mpr hg_ae_eq] with t ⟨_, _, htlim⟩ hge
    have hlim_pow :
        Tendsto (fun n ↦ ENNReal.ofReal (|(xn n : α.Elem →ₘ[α.measure] ℝ) t| ^ p.toReal))
          atTop (𝓝 (ENNReal.ofReal (|f t| ^ p.toReal))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_rpow_const _ _ (Or.inr hr.le)).tendsto.comp htlim.abs)
    exact tendsto_nhds_unique
      (tendsto_atTop_ciSup (fun m n hmn ↦ hg_mono hmn t) ⟨⊤, fun _ _ ↦ le_top⟩)
      (hlim_pow.congr' (Eventually.of_forall fun n ↦ (hge n).symm))
  have hlint_f : ∫⁻ t, ENNReal.ofReal (|f t| ^ p.toReal) ∂α.measure =
      ⨆ n, ENNReal.ofReal (‖xn n‖ ^ p.toReal) := by
    rw [← lintegral_congr_ae hsup_eq, lintegral_iSup hg_meas hg_mono]
    exact iSup_congr fun n ↦ (lintegral_congr_ae (hg_ae_eq n)).trans (hlint_n n)
  have hf_lt_top : ∫⁻ t, ‖f t‖ₑ ^ p.toReal ∂α.measure < ⊤ := by
    rw [show (∫⁻ t, ‖f t‖ₑ ^ p.toReal ∂α.measure) =
        ∫⁻ t, ENNReal.ofReal (|f t| ^ p.toReal) ∂α.measure from lintegral_congr fun t ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le],
      hlint_f]
    exact (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (hnorm_le n) hr.le)).trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp f p α.measure := by
    rw [MeasureTheory.memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp f.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_lt_top.ne
  let x := hmem.toLp f
  refine ⟨x, (lp_toL0_eq α p x).trans (AEEqFun.ext (MemLp.coeFn_toLp hmem)), ?_⟩
  have hnorm_mono : Monotone (fun n ↦ ‖xn n‖) := fun m n hmn ↦ by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hae_all] with t ⟨ht0, htmono, _⟩
    rw [lp_toL0_eq, lp_toL0_eq, abs_of_nonneg (ht0 m), abs_of_nonneg (ht0 n)]
    exact monotone_nat_of_le_succ htmono hmn
  have hnorm_x_pow : ENNReal.ofReal (‖x‖ ^ p.toReal) = ⨆ n, ENNReal.ofReal (‖xn n‖ ^ p.toReal) := by
    rw [← hlint_f]
    have hx_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable x)
    rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top x), hx_eq, one_div, ENNReal.rpow_inv_rpow hr.ne']
    exact (lintegral_congr_ae ((MemLp.coeFn_toLp hmem).mono fun t ht ↦ by
      rw [ht, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le])).symm
  let L : ℝ := ⨆ n, ‖xn n‖
  have hL : Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hnorm_mono ⟨M', by rintro _ ⟨n, rfl⟩; exact hnorm_le n⟩
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun n ↦ norm_nonneg _
  have hEq : ENNReal.ofReal (‖x‖ ^ p.toReal) = ENNReal.ofReal (L ^ p.toReal) :=
    hnorm_x_pow.trans (tendsto_nhds_unique
      (tendsto_atTop_ciSup (fun m n hmn ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hnorm_mono hmn) hr.le)) ⟨⊤, fun _ _ ↦ le_top⟩)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_rpow_const _ _ (Or.inr hr.le)).tendsto.comp hL)))
  have hpow_eq : ‖x‖ ^ p.toReal = L ^ p.toReal := by
    have h1 := congrArg ENNReal.toReal hEq
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hL_nonneg _)] at h1
  have hxL : ‖x‖ = L := by
    rw [← Real.rpow_rpow_inv (norm_nonneg x) hr.ne', hpow_eq, Real.rpow_rpow_inv hL_nonneg hr.ne']
  exact hxL ▸ hL

/-- For every $1 \le p < \infty$, $L^p(I)$ has the metric approximation property on $I$. -/
theorem hasMetricApproximationProperty_lp (α : IntervalEndpoint) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) : TauCeti.HasMetricApproximationProperty ℝ (Lp ℝ p α.measure) :=
  hasMetricApproximationProperty_of_isOrderContinuous (isOrderContinuous_lp α hp)

/-- $L^2(I)$ Riesz identification $L^2(I) \simeq (L^2(I))^*$ on $I = [0, \alpha)$. -/
noncomputable def l2DualEquiv (α : IntervalEndpoint) :
    Lp ℝ 2 α.measure ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 2 α.measure) :=
  MeasureTheory.Lp.dualEquiv ℝ α.measure 2 2 (by norm_num) (by norm_num)

/-- $L^2(I)$ is reflexive for both $I = [0, 1)$ and $I = [0, \infty)$. -/
theorem reflexive_L2 (α : IntervalEndpoint) :
    Surjective (inclusionInDoubleDual ℝ (Lp ℝ 2 α.measure)) :=
  MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)

/-- For Hölder conjugate exponents $1 \le p, q \le \infty$, the associate extended gauge with
respect to $L^p(I)$ equals the `eLpNorm` of exponent $q$. -/
theorem associateENorm_lp_eq_eLpNorm (α : IntervalEndpoint) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (g : α.Elem →ₘ[α.measure] ℝ) :
    associateENorm α (Lp ℝ p α.measure) g = eLpNorm g q α.measure := by
  apply le_antisymm
  · rw [associateENorm_def]
    refine iSup₂_le fun x hx ↦ ?_
    have hx_eLp : eLpNorm (x : α.Elem → ℝ) p α.measure ≤ 1 := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top x), ← Lp.norm_def]
      exact ENNReal.ofReal_le_one.mpr hx
    calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure
        = eLpNorm ((x : α.Elem → ℝ) * (g : α.Elem → ℝ)) 1 α.measure := by
          rw [eLpNorm_one_eq_lintegral_eNorm
            ((Lp.aestronglyMeasurable x).mul g.aestronglyMeasurable)]
          refine lintegral_congr fun t ↦ ?_
          rw [lp_toL0_eq, Pi.mul_apply, Real.eNorm_eq_ofReal_abs]
      _ ≤ eLpNorm (x : α.Elem → ℝ) p α.measure * eLpNorm g q α.measure := by
          rw [show ((x : α.Elem → ℝ) * (g : α.Elem → ℝ)) =
            fun t ↦ (x : α.Elem → ℝ) t * g t by ext; rfl]
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
            (ae_of_all _ fun t ↦ by simp) zero_lt_one
      _ ≤ 1 * eLpNorm g q α.measure := mul_le_mul_of_nonneg_right hx_eLp zero_le
      _ = eLpNorm g q α.measure := one_mul _
  · rcases eq_or_ne (associateENorm α (Lp ℝ p α.measure) g) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    have hlt : associateENorm α (Lp ℝ p α.measure) g < ⊤ := hfin.lt_top
    have hqp : q.HolderConjugate p := hpq.symm
    have hpair : ∀ {φ : α.Elem → ℝ}, MemLp φ p α.measure →
        ‖∫ t, g t * φ t ∂α.measure‖ₑ ≤
          associateENorm α (Lp ℝ p α.measure) g * eLpNorm φ p α.measure := by
      intro φ hφ
      let x : Lp ℝ p α.measure := hφ.toLp φ
      have hcongr : (fun t ↦ g t * φ t) =ᵐ[α.measure]
          fun t ↦ BanachFunctionSpace.toL0 x t * g t := by
        filter_upwards [hφ.coeFn_toLp] with t ht
        rw [lp_toL0_eq, ht, mul_comm]
      have hbd := (integrable_mul_of_associateENorm_lt_top hlt x).2
      have habs : |∫ t, g t * φ t ∂α.measure| ≤
          (associateENorm α (Lp ℝ p α.measure) g).toReal * ‖x‖ :=
        (abs_integral_le_integral_abs).trans
          ((integral_congr_ae (hcongr.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])).trans_le hbd)
      calc ‖∫ t, g t * φ t ∂α.measure‖ₑ
          = ENNReal.ofReal |∫ t, g t * φ t ∂α.measure| := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal ((associateENorm α (Lp ℝ p α.measure) g).toReal * ‖x‖) :=
            ENNReal.ofReal_le_ofReal habs
        _ = associateENorm α (Lp ℝ p α.measure) g * eLpNorm φ p α.measure := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
              Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top x),
              eLpNorm_congr_ae hφ.coeFn_toLp]
    rcases eq_or_ne q ⊤ with rfl | hq
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
      exact g.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le
        fun σ hσ ↦ hpair hσ
    · refine g.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
        (H := ℝ) (𝕜 := ℝ) (q' := p) hq fun φ s hs hsupp hφ_top ↦ ?_
      have hφ_p : MemLp φ p α.measure :=
        hφ_top.mono_exponent_of_measure_support_ne_top hsupp hs le_top
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm (φ _)] using hpair hφ_p

/-- For Hölder conjugate exponents $1 \le p, q \le \infty$, $L^q(I)$ is the associate space
$(L^p(I))'$ of $L^p(I)$ on $I = [0, \alpha)$. -/
theorem isAssociateSpace_lp (α : IntervalEndpoint) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    IsAssociateSpace α (Lp ℝ p α.measure) (Lp ℝ q α.measure) := by
  refine ⟨fun g ↦ ?_, fun y ↦ ?_⟩
  · rw [associateENorm_lp_eq_eLpNorm α p q g]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · rw [← hy, lp_toL0_eq]; exact Lp.eLpNorm_lt_top y
    · have hmem : MemLp g q α.measure := MeasureTheory.memLp_iff.mpr hlt
      exact ⟨hmem.toLp g, (lp_toL0_eq α q _).trans (AEEqFun.ext hmem.coeFn_toLp)⟩
  · rw [associateENorm_lp_eq_eLpNorm α p q, lp_toL0_eq, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top y)]

/-- $L^1(I)$ is the associate space $(L^\infty(I))'$ of $L^\infty(I)$ on $I = [0, \alpha)$. -/
theorem isAssociateSpace_lp_top_one (α : IntervalEndpoint) :
    IsAssociateSpace α (Lp ℝ ⊤ α.measure) (Lp ℝ 1 α.measure) := by
  have : ENNReal.HolderConjugate ⊤ 1 := .top_one
  exact isAssociateSpace_lp α ⊤ 1

/-- $(L^1(I))^*$ has MAP on $I$, via $L^\infty(I) \simeq (L^1(I))^*$. -/
theorem hasMetricApproximationProperty_strongDual_lp_one (α : IntervalEndpoint) :
    TauCeti.HasMetricApproximationProperty ℝ (StrongDual ℝ (Lp ℝ 1 α.measure)) := by
  have : ENNReal.HolderConjugate 1 ⊤ := .one_top
  exact (associateDualEquiv (isAssociateSpace_lp α 1 ⊤)
    (isOrderContinuous_lp α ENNReal.one_ne_top)).hasMetricApproximationProperty_iff.mp
    (hasMetricApproximationProperty_lp_top α)

/-- For every $1 \le p \le \infty$, $(L^p(I))^*$ has the metric approximation property on $I$. -/
theorem hasMetricApproximationProperty_strongDual_lp (α : IntervalEndpoint) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    TauCeti.HasMetricApproximationProperty ℝ (StrongDual ℝ (Lp ℝ p α.measure)) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact hasMetricApproximationProperty_strongDual_lp_top α
  · rcases eq_or_ne p 1 with rfl | hp_one
    · exact hasMetricApproximationProperty_strongDual_lp_one α
    · let q : ℝ≥0∞ := ENNReal.conjExponent p
      have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
      have hq_top : q ≠ ⊤ := fun hq ↦ hp_one ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq)
      exact hasMetricApproximationProperty_strongDual_of_isAssociateSpace
        (isOrderContinuous_lp α hp_top) (isAssociateSpace_lp α p q)
        (isOrderContinuous_lp α hq_top)

/-- Corollary 5.2 for $L^\infty(I)$: $(L^\infty(I))^* \mathbin{\widehat{\otimes}_\varepsilon} X
\simeq \mathcal{K}(L^\infty(I), X)$ even though $L^\infty(I)$ is not order continuous. -/
noncomputable def completedInjectiveTensorEquivCompactOperatorLpTop (α : IntervalEndpoint)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ (Lp ℝ ⊤ α.measure)) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) (Lp ℝ ⊤ α.measure) X :=
  completedInjectiveTensorEquivCompactOperatorOfAP
    (hasMetricApproximationProperty_strongDual_lp_top
      α).hasBoundedApproximationProperty.hasApproximationProperty

@[simp, grind =]
theorem coe_completedInjectiveTensorEquivCompactOperatorLpTop_apply (α : IntervalEndpoint)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ (Lp ℝ ⊤ α.measure)) X) :
    ((completedInjectiveTensorEquivCompactOperatorLpTop α X u :
      compactOperator (RingHom.id ℝ) (Lp ℝ ⊤ α.measure) X) : Lp ℝ ⊤ α.measure →L[ℝ] X) =
      TauCeti.CompletedInjectiveTensor.toOperator ℝ (Lp ℝ ⊤ α.measure) X u := by rfl

/-- Corollary 5.2 for $L^p(I)$ across all $1 \le p \le \infty$. -/
noncomputable def completedInjectiveTensorEquivCompactOperatorLp (α : IntervalEndpoint)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    TauCeti.CompletedInjectiveTensor ℝ (StrongDual ℝ (Lp ℝ p α.measure)) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) (Lp ℝ p α.measure) X :=
  completedInjectiveTensorEquivCompactOperatorOfAP
    (hasMetricApproximationProperty_strongDual_lp
      α p).hasBoundedApproximationProperty.hasApproximationProperty

private example (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Nonempty (TauCeti.CompletedInjectiveTensor ℝ
      (StrongDual ℝ (Lp ℝ 2 IntervalEndpoint.one.measure)) X ≃ₗᵢ[ℝ]
      compactOperator (RingHom.id ℝ) (Lp ℝ 2 IntervalEndpoint.one.measure) X) := by
  let e := l2DualEquiv .one
  let toL0 := (BanachFunctionSpace.toL0 (α := .one)
    (E := Lp ℝ 2 IntervalEndpoint.one.measure)).comp e.symm.toLinearEquiv.toLinearMap
  let bfs : BanachFunctionSpace .one (StrongDual ℝ (Lp ℝ 2 IntervalEndpoint.one.measure)) :=
    { toL0 := toL0
      toL0_injective :=
        (BanachFunctionSpace.toL0_injective (α := .one)).comp e.symm.injective
      ideal := fun f y h ↦ by
        obtain ⟨x, hx, hn⟩ := BanachFunctionSpace.ideal f (e.symm y) h
        exact ⟨e x, by simpa [toL0] using hx, by simpa using hn⟩
      exists_strictly_pos := by
        obtain ⟨u, hu⟩ := BanachFunctionSpace.exists_strictly_pos
          (α := .one) (E := Lp ℝ 2 IntervalEndpoint.one.measure)
        exact ⟨e u, by simpa [toL0] using hu⟩ }
  have hOC : @IsOrderContinuous .one (StrongDual ℝ (Lp ℝ 2 IntervalEndpoint.one.measure))
      _ _ _ bfs := by
    rw [isOrderContinuous_def]; intro y; rw [isOrderContinuousPoint_def]; intro xn hdom hlim
    have h0 := isOrderContinuous_def.mp
      (isOrderContinuous_lp (p := 2) .one (by norm_num)) (e.symm y)
    rw [isOrderContinuousPoint_def] at h0
    simpa using h0 (fun n ↦ e.symm (xn n)) hdom hlim
  exact ⟨@completedInjectiveTensorEquivCompactOperatorOfDualBFS .one _ X _ _ bfs
    ⟨fun f y hy ↦ by
      obtain ⟨x, hx, hn⟩ := IsSymmetricSpace.mem_and_norm_eq_of_equimeasurable f (e.symm y) hy
      exact ⟨e x, by change toL0 (e x) = f; simpa [toL0] using hx, by simpa using hn⟩⟩ hOC _ _ _⟩

/-- $L^\infty(I)$ is not order continuous on $I = [0, \alpha)$ (witnessed by the disjoint dyadic
indicators $\chi_{[2^{-(n+1)}, 2^{-n})}$, which are dominated by $\chi_{[0, 1)}$, converge a.e. to
$0$, and all have $L^\infty$-norm $1$). -/
theorem not_isOrderContinuous_lp_top (α : IntervalEndpoint) :
    ¬ IsOrderContinuous α (Lp ℝ ⊤ α.measure) := by
  intro hOC
  let S₀ : Set α.Elem := Subtype.val ⁻¹' Set.Iio 1
  have hS₀_m : MeasurableSet S₀ := measurable_subtype_coe measurableSet_Iio
  have hS₀_f : α.measure S₀ < ⊤ := α.measure_preimage_Iio_lt_top 1
  let e₀ := indicatorElem α (Lp ℝ ⊤ α.measure) S₀ hS₀_m hS₀_f
  let xn (n : ℕ) := indicatorElem α (Lp ℝ ⊤ α.measure) (dyadicCell α n)
    (measurableSet_dyadicCell α n) (lt_top_measure_dyadicCell α n)
  have hsub (n : ℕ) : dyadicCell α n ⊆ S₀ := fun t ht ↦
    lt_of_lt_of_le ht.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have hpt := isOrderContinuous_def.mp hOC e₀
  rw [isOrderContinuousPoint_def] at hpt
  have hdom (n : ℕ) : ∀ᵐ t ∂α.measure,
      0 ≤ BanachFunctionSpace.toL0 (xn n) t ∧
        BanachFunctionSpace.toL0 (xn n) t ≤ |BanachFunctionSpace.toL0 e₀ t| := by
    dsimp [xn, e₀]; rw [toL0_indicatorElem, toL0_indicatorElem]
    filter_upwards [AEEqFun.coeFn_mk ((dyadicCell α n).indicator fun _ ↦ (1 : ℝ)) _,
      AEEqFun.coeFn_mk (S₀.indicator fun _ ↦ (1 : ℝ)) _] with t htn ht0
    rw [htn, ht0]
    by_cases ht : t ∈ dyadicCell α n
    · simp [ht, hsub n ht]
    · simp [ht]
  have hlim : ∀ᵐ t ∂α.measure,
      Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop (𝓝 0) := by
    have hall : ∀ᵐ t ∂α.measure, ∀ n : ℕ,
        BanachFunctionSpace.toL0 (xn n) t = (dyadicCell α n).indicator (fun _ ↦ (1 : ℝ)) t :=
      ae_all_iff.mpr fun n ↦ by
        dsimp [xn]; rw [toL0_indicatorElem]
        exact AEEqFun.coeFn_mk ((dyadicCell α n).indicator fun _ ↦ (1 : ℝ)) _
    filter_upwards [hall] with t ht
    by_cases hex : ∃ k, t ∈ dyadicCell α k
    · obtain ⟨k₀, htk₀⟩ := hex
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
      rw [ht n, Set.indicator_of_notMem]
      exact fun htn ↦ Set.disjoint_left.mp (pairwiseDisjoint_dyadicCell α (by omega)) htk₀ htn
    · push Not at hex
      exact tendsto_const_nhds.congr fun n ↦ by rw [ht n, Set.indicator_of_notMem (hex n)]
  have hzero := hpt xn hdom hlim
  have hnorm1 (n : ℕ) : ‖xn n‖ = 1 := by
    have hae : (xn n : α.Elem → ℝ) =ᵐ[α.measure]
        (dyadicCell α n).indicator fun _ ↦ (1 : ℝ) := by
      have h1 : BanachFunctionSpace.toL0 (α := α) (xn n) =
          AEEqFun.mk ((dyadicCell α n).indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator (measurableSet_dyadicCell α n)) := by
        dsimp [xn]; exact toL0_indicatorElem _ _ _
      rw [lp_toL0_eq] at h1
      exact (Filter.EventuallyEq.of_eq
        (congrArg (fun f : α.Elem →ₘ[α.measure] ℝ ↦ (f : α.Elem → ℝ)) h1)).trans
        (AEEqFun.coeFn_mk _ _)
    rw [Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_indicator_const' (measurableSet_dyadicCell α n).nullMeasurableSet
        (pos_measure_dyadicCell α n).ne' ENNReal.top_ne_zero]
    simp
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hnorm1 n).symm)
    hzero
  exact one_ne_zero h10

/-- Although $(L^\infty(I))' = L^1(I)$ is symmetric and order continuous on $I = [0, \alpha)$,
`associateToDual : L^1(I) →ₗᵢ[ℝ] (L^\infty(I))^*` is not surjective
(`(L^\infty(I))' ⊊ (L^\infty(I))^*`), showing why identifying $E^*$ with $E'$ in Corollary 5.2
requires $E$ to be order continuous (unlike
`completedInjectiveTensorEquivCompactOperatorLpTop`). -/
theorem not_surjective_associateToDual_lp_top (α : IntervalEndpoint) :
    ¬ Function.Surjective (associateToDual (isAssociateSpace_lp_top_one α)) :=
  mt (surjective_associateToDual_iff (isAssociateSpace_lp_top_one α)).mp
    (not_isOrderContinuous_lp_top α)

end LpInstances
end Papers.arxiv_2112_00349
