module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_08249.Defs

import PaperLib.Analysis.Variational.BrezisChainRule
import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Analysis.Variational.YosidaDomination
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hilbert Subdifferential Evolution Equations and Maximal-Monotone Demi-Closedness

Infinite-dimensional Hilbert-space subdifferential evolution toolkit for Section 3 of M. Bokalo
and O. Sus, *Optimal Control Problems for Evolutionary Variational Inequalities with Volterra type
Operators* (`arXiv:2105.08249`):

* `Papers.arxiv_2105_08249.ae_mem_of_tendsto_weak_and_strong_maximalMonotone`: demi-closedness
  of a maximally monotone operator on `C([0, T]; H) × L²(0, T; H)`.
* `Papers.arxiv_2105_08249.norm_sq_sub_norm_sq_eq_two_mul_integral_inner`: `H¹(0, T; H)` energy
  identity `‖y t‖² - ‖y₀‖² = 2 ∫₀ᵗ ⟪v s, y s⟫ ds` (no finite-dimensionality assumption).
* `Papers.arxiv_2105_08249.exists_subdiff_evolution_sol`: Brézis's existence theorem and uniform
  energy bounds for `y' + ∂ψ(y) ∋ h`, `y(0) = y₀` via Yosida regularization and Picard iteration.
* `Papers.arxiv_2105_08249.subdiff_evolution_stability`: monotone `L²`-forcing stability bound
  for pairs of solutions sharing the initial datum `y₀`.

## Source correspondence

* Section 3 (Theorem 2, citing Brézis, *Opérateurs Maximaux Monotones*, Theorem 3.6):
  `ae_mem_of_tendsto_weak_and_strong_maximalMonotone`,
  `norm_sq_sub_norm_sq_eq_two_mul_integral_inner`, `exists_subdiff_evolution_sol`,
  `subdiff_evolution_stability`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

/-! ### Shared Measure-Theoretic and Interval-Integral Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H]

private lemma isFiniteMeasure_Ioo (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩

private lemma uIcc_zero_subset {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T :=
  uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact ht)

private lemma integrableOn_Ioo_of_memLp {T : ℝ} {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T))) : IntegrableOn v (Ioo (0 : ℝ) T) :=
  have := isFiniteMeasure_Ioo T
  hv.integrable one_le_two

private lemma intervalIntegrable_of_integrableOn_Ioo {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : IntegrableOn f (Ioo (0 : ℝ) T)) : IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hf.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma intervalIntegrable_of_memLp_Ioo {T : ℝ} (hT : 0 < T) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T))) : IntervalIntegrable v volume 0 T :=
  intervalIntegrable_of_integrableOn_Ioo hT (integrableOn_Ioo_of_memLp hv)

private lemma integral_Ioo_eq_intervalIntegral [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T)
    (f : ℝ → H) : ∫ s in Ioo (0 : ℝ) T, f s = ∫ s in (0 : ℝ)..T, f s := by
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]

private lemma integral_sq_le_Ioo {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 T) (t : Icc (0 : ℝ) T) :
    ∫ s in (0 : ℝ)..(t : ℝ), ‖f s‖ ^ 2 ≤ ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2 := by
  rw [integral_Ioo_eq_intervalIntegral hT]
  exact intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hf

private lemma memLp_comp_projIcc {T : ℝ} (hT : 0 < T) (w : C(Icc (0 : ℝ) T, H)) :
    MemLp (fun t : ℝ ↦ w (projIcc 0 T hT.le t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  have := isFiniteMeasure_Ioo T
  MemLp.of_bound (w.continuous.comp continuous_projIcc).aestronglyMeasurable ‖w‖
    (Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm w _)

private lemma memLp_lipschitz_comp_projIcc {T : ℝ} (hT : 0 < T) {K : ℝ≥0} {A : H → H}
    (hLip : LipschitzWith K A) (w : C(Icc (0 : ℝ) T, H)) :
    MemLp (fun t : ℝ ↦ A (w (projIcc 0 T hT.le t))) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have := isFiniteMeasure_Ioo T
  refine MemLp.of_bound
    (hLip.continuous.comp (w.continuous.comp continuous_projIcc)).aestronglyMeasurable
    (‖A 0‖ + (K : ℝ) * ‖w‖) (Eventually.of_forall fun t ↦ ?_)
  have h1 : ‖A (w (projIcc 0 T hT.le t)) - A 0‖ ≤ (K : ℝ) * ‖w (projIcc 0 T hT.le t)‖ := by
    simpa only [dist_eq_norm, sub_zero] using hLip.dist_le_mul (w (projIcc 0 T hT.le t)) 0
  linarith [norm_le_norm_sub_add (A (w (projIcc 0 T hT.le t))) (A 0),
    mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm w (projIcc 0 T hT.le t))
      (NNReal.coe_nonneg K)]

private lemma norm_sq_Lp_eq_integral [InnerProductSpace ℝ H] {T : ℝ}
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖f‖ ^ 2 = ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

private lemma ae_restrict_Icc_of_ae_Ioo {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), p t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), p t := by
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) hp
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h1

private lemma tendsto_eval_of_tendsto {T : ℝ} {u : ℕ → C(Icc (0 : ℝ) T, H)}
    {y : C(Icc (0 : ℝ) T, H)} (hu : Tendsto u atTop (𝓝 y)) (t : Icc (0 : ℝ) T) :
    Tendsto (fun k ↦ u k t) atTop (𝓝 (y t)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ContinuousMap.norm_coe_le_norm (u k - y) t)
      (tendsto_iff_norm_sub_tendsto_zero.mp hu)

private lemma tendsto_proximal_seq_of_sq_le {T : ℝ} {τSeq : ℕ → ℝ≥0} {C₀ : ℝ}
    (hτ : Tendsto (fun k ↦ (τSeq k : ℝ)) atTop (𝓝 0))
    {ySeq pSeq : ℕ → C(Icc (0 : ℝ) T, H)} {y : C(Icc (0 : ℝ) T, H)}
    (hy : Tendsto ySeq atTop (𝓝 y))
    (hbd : ∀ (k : ℕ) (t : Icc (0 : ℝ) T), ‖ySeq k t - pSeq k t‖ ^ 2 ≤ 2 * (τSeq k : ℝ) * C₀) :
    Tendsto pSeq atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun k ↦ Real.sqrt (2 * (τSeq k : ℝ) * C₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa only [mul_zero, zero_mul] using (hτ.const_mul 2).mul_const C₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [add_zero] using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp hy))
  rw [ContinuousMap.norm_le _ (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro t
  refine (norm_sub_le_norm_sub_add_norm_sub (pSeq k t) (ySeq k t) (y t)).trans <|
    add_le_add ?_ (ContinuousMap.norm_coe_le_norm (ySeq k - y) t)
  rw [norm_sub_rev]; exact Real.le_sqrt_of_sq_le (hbd k t)

private lemma tendsto_inner_of_tendsto_toWeakSpace [InnerProductSpace ℝ H] {u : ℕ → H} {x : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x))) (z : H) :
    Tendsto (fun k ↦ ⟪u k, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ) := by
  simpa only [innerSL_apply_apply, real_inner_comm z] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (innerSL ℝ z)

private lemma sub_integral_eq_of_eq_add_integral [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T)
    {y₀ : H} {v₁ v₂ : ℝ → H} (hv₁ : IntervalIntegrable v₁ volume 0 T)
    (hv₂ : IntervalIntegrable v₂ volume 0 T) {a b : H} {t : Icc (0 : ℝ) T}
    (ha : a = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₁ s) (hb : b = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₂ s) :
    a - b = ∫ s in (0 : ℝ)..(t : ℝ), (v₁ s - v₂ s) := by
  rw [ha, hb, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hv₁.mono_set (uIcc_zero_subset hT t.2)) (hv₂.mono_set (uIcc_zero_subset hT t.2))]

private lemma ac_and_ae_deriv_add_intervalIntegral [NormedSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) (y₀ : H) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AbsolutelyContinuousOnInterval (fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, v r) 0 t ∧
      ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → HasDerivAt (fun r ↦ y₀ + ∫ u in (0 : ℝ)..r, v u) (v s) s := by
  have hv_int := (intervalIntegrable_of_memLp_Ioo hT hv).mono_set (uIcc_zero_subset hT ht)
  refine ⟨((LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hv_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc), ?_⟩
  filter_upwards [hv_int.ae_hasDerivAt_integral] with s hs hmem
  exact (hs (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add y₀

end Helpers

/-! ### Part 1: Demi-Closedness of Maximal Monotone Operators on `C([0, T]; H) × L²(0, T; H)` -/

section MaximalMonotoneDemiclosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integral_inner_sub_nonneg_of_tendsto_weak_and_strong
    {T : ℝ} (hT : 0 < T) {A : H → Set H} (hA : MonotoneOperator.IsSetMonotone A)
    {ySeq : ℕ → C(Icc (0 : ℝ) T, H)} {yLim : C(Icc (0 : ℝ) T, H)}
    (hy : Tendsto ySeq atTop (𝓝 yLim))
    {gSeq : ℕ → Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {gLim : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ _ (gSeq k)) atTop (𝓝 (toWeakSpace ℝ _ gLim)))
    (hmem : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      gSeq k t ∈ A (ySeq k (projIcc 0 T hT.le t)))
    {v vStar : H} (hv : vStar ∈ A v) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    0 ≤ ∫ t in a..b, ⟪gLim t - vStar, yLim (projIcc 0 T hT.le t) - v⟫_ℝ := by
  have := isFiniteMeasure_Ioo T
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hconst : MemLp (fun _ : ℝ ↦ vStar) 2 μ := memLp_const vStar
  let GSeq : ℕ → Lp H 2 μ := fun k ↦ gSeq k - hconst.toLp (fun _ ↦ vStar)
  let GLim : Lp H 2 μ := gLim - hconst.toLp (fun _ ↦ vStar)
  have hG_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (GSeq k)) atTop (𝓝 (toWeakSpace ℝ _ GLim)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
      simpa only [GSeq, GLim, map_sub] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hg f).sub tendsto_const_nhds
  let ψSeq : ℕ → ℝ → H := fun k ↦ (Ioo a b).indicator (fun t ↦ ySeq k (projIcc 0 T hT.le t) - v)
  let ψLim : ℝ → H := (Ioo a b).indicator (fun t ↦ yLim (projIcc 0 T hT.le t) - v)
  have hψSeq (k : ℕ) : MemLp (ψSeq k) 2 μ :=
    ((memLp_comp_projIcc hT (ySeq k)).sub (memLp_const v)).indicator
      measurableSet_Ioo.nullMeasurableSet
  have hψLim : MemLp ψLim 2 μ :=
    ((memLp_comp_projIcc hT yLim).sub (memLp_const v)).indicator
      measurableSet_Ioo.nullMeasurableSet
  have hinner_eq (g : Lp H 2 μ) (w : C(Icc (0 : ℝ) T, H))
      (hψ : MemLp ((Ioo a b).indicator (fun t ↦ w (projIcc 0 T hT.le t) - v)) 2 μ) :
      ⟪g - hconst.toLp (fun _ ↦ vStar), hψ.toLp _⟫_ℝ =
        ∫ t in a..b, ⟪g t - vStar, w (projIcc 0 T hT.le t) - v⟫_ℝ := by
    rw [L2.inner_toLp, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (g := (Ioo a b).indicator (fun r ↦
        ⟪g r - vStar, w (projIcc 0 T hT.le r) - v⟫_ℝ)) (by
        filter_upwards [Lp.coeFn_sub g (hconst.toLp (fun _ ↦ vStar)), hconst.coeFn_toLp] with
          t hsub hc
        rw [hsub, Pi.sub_apply, hc]; by_cases ht : t ∈ Ioo a b <;> simp [ht]),
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha hb)]
  have hnonneg (k : ℕ) : 0 ≤ ⟪GSeq k, (hψSeq k).toLp (ψSeq k)⟫_ℝ := by
    rw [hinner_eq (gSeq k) (ySeq k) (hψSeq k), intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) (hmem k)] with t ht
    rw [real_inner_comm]; exact hA ht hv
  have hψ_tendsto : Tendsto (fun k ↦ (hψSeq k).toLp (ψSeq k)) atTop (𝓝 (hψLim.toLp ψLim)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_le (k : ℕ) :
        ‖(hψSeq k).toLp (ψSeq k) - hψLim.toLp ψLim‖ ^ 2 ≤ T * ‖ySeq k - yLim‖ ^ 2 := by
      rw [norm_sq_Lp_eq_integral, integral_congr_ae (g := fun t ↦ ‖ψSeq k t - ψLim t‖ ^ 2) (by
        filter_upwards [Lp.coeFn_sub ((hψSeq k).toLp (ψSeq k)) (hψLim.toLp ψLim),
          (hψSeq k).coeFn_toLp, hψLim.coeFn_toLp] with t hsub hk hl
        simp only [hsub, Pi.sub_apply, hk, hl])]
      refine (integral_mono_ae (((hψSeq k).sub hψLim).norm.integrable_sq)
        (integrable_const (‖ySeq k - yLim‖ ^ 2)) (Eventually.of_forall fun t ↦ ?_)).trans_eq
        (by simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le])
      by_cases ht : t ∈ Ioo a b
      · simp only [Pi.sub_apply, ψSeq, ψLim, indicator_of_mem ht]
        rw [show (ySeq k (projIcc 0 T hT.le t) - v) - (yLim (projIcc 0 T hT.le t) - v) =
          (ySeq k - yLim) (projIcc 0 T hT.le t) by simp [sub_sub_sub_cancel_right]]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm _ _) 2
      · simp [ψSeq, ψLim, ht]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le
        (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hy).pow 2).const_mul T))
  have hlim : Tendsto (fun k ↦ ⟪GSeq k, (hψSeq k).toLp (ψSeq k)⟫_ℝ) atTop
      (𝓝 ⟪GLim, hψLim.toLp ψLim⟫_ℝ) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hG_weak.isBounded_range_of_toWeakSpace
    have hterm1 : Tendsto (fun k ↦ ⟪GSeq k, (hψSeq k).toLp (ψSeq k) - hψLim.toLp ψLim⟫_ℝ)
        atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun k ↦ max M 0 * ‖(hψSeq k).toLp (ψSeq k) - hψLim.toLp ψLim‖)
        (fun k ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((hM _ (mem_range_self k)).trans (le_max_left M 0)) (norm_nonneg _)))
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ_tendsto).const_mul (max M 0))
    have hadd := hterm1.add (tendsto_inner_of_tendsto_toWeakSpace hG_weak (hψLim.toLp ψLim))
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by rw [← inner_add_right, sub_add_cancel]
  rw [← hinner_eq gLim yLim hψLim]
  exact ge_of_tendsto hlim (Eventually.of_forall hnonneg)

private lemma ae_nonneg_of_intervalIntegral_nonneg {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo (0 : ℝ) T))
    (hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ ∫ t in a..b, φ t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), 0 ≤ φ t := by
  have hint := intervalIntegrable_of_integrableOn_Ioo hT hφ
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
  have hderiv := ht (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht_mem) 0 left_mem_uIcc
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv.hasDerivWithinAt).mono_left
    (nhdsWithin_mono t (s := Ioi t) fun s hs ↦ ⟨mem_univ s, ne_of_gt hs⟩)) ?_
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht_mem.2))
    self_mem_nhdsWithin] with s ⟨hsT, hts⟩
  have hts' : t < s := hts
  rw [slope_def_field, intervalIntegral.integral_interval_sub_left
    (hint.mono_set (uIcc_zero_subset hT ⟨ht_mem.1.le.trans hts'.le, hsT.le⟩))
    (hint.mono_set (uIcc_zero_subset hT (Ioo_subset_Icc_self ht_mem)))]
  exact div_nonneg (hnonneg t s ht_mem.1.le hts'.le hsT.le) (sub_nonneg.mpr hts'.le)

/-- **Demi-closedness of maximally monotone operators on `C([0, T]; H) × L²(0, T; H)`.**
On a separable real Hilbert space `H`, if `A : H → Set H` is maximally monotone, `ySeq → yLim`
uniformly on `[0, T]`, `gSeq ⇀ gLim` weakly in `L²(0, T; H)`, and `gSeq k t ∈ A (ySeq k t)` a.e.
on `(0, T)` for every `k`, then `gLim t ∈ A (yLim t)` for a.e. `t ∈ (0, T)`. -/
theorem ae_mem_of_tendsto_weak_and_strong_maximalMonotone
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {T : ℝ} (hT : 0 < T) {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {ySeq : ℕ → C(Icc (0 : ℝ) T, H)} {yLim : C(Icc (0 : ℝ) T, H)}
    (hy : Tendsto ySeq atTop (𝓝 yLim))
    {gSeq : ℕ → Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {gLim : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ _ (gSeq k)) atTop (𝓝 (toWeakSpace ℝ _ gLim)))
    (hmem : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      gSeq k t ∈ A (ySeq k (projIcc 0 T hT.le t))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      gLim t ∈ A (yLim (projIcc 0 T hT.le t)) := by
  have := isFiniteMeasure_Ioo T
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense ↥(MonotoneOperator.graph A)
  let S : Set (H × H) := Subtype.val '' D
  have hS_sub : S ⊆ MonotoneOperator.graph A := by rintro _ ⟨p, -, rfl⟩; exact p.2
  have hgraph_sub : MonotoneOperator.graph A ⊆ closure S := fun p hp ↦
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨p, hp⟩, hD_dense _, rfl⟩
  have hpair (p : H × H) (hp : p ∈ S) :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        0 ≤ ⟪gLim t - p.2, yLim (projIcc 0 T hT.le t) - p.1⟫_ℝ :=
    ae_nonneg_of_intervalIntegral_nonneg hT
      (((Lp.memLp gLim).sub (memLp_const p.2)).integrable_inner (𝕜 := ℝ)
        ((memLp_comp_projIcc hT yLim).sub (memLp_const p.1)))
      fun a b ha hab hb ↦ integral_inner_sub_nonneg_of_tendsto_weak_and_strong hT
        (MonotoneOperator.isMaximalMonotone_iff.mp hA).1 hy hg hmem (hS_sub hp) ha hab hb
  filter_upwards [(ae_ball_iff (hD_count.image Subtype.val)).mpr hpair] with t ht
  refine (MonotoneOperator.isMaximalMonotone_iff.mp hA).2 _ _ fun v vStar hv ↦ ?_
  have hC_closed : IsClosed
      {q : H × H | 0 ≤ ⟪yLim (projIcc 0 T hT.le t) - q.1, gLim t - q.2⟫_ℝ} :=
    isClosed_Ici.preimage (show Continuous
      (fun q : H × H ↦ ⟪yLim (projIcc 0 T hT.le t) - q.1, gLim t - q.2⟫_ℝ) from
        (continuous_const.sub continuous_fst).inner (continuous_const.sub continuous_snd))
  exact (closure_minimal (fun q hq ↦ by
    change 0 ≤ ⟪yLim (projIcc 0 T hT.le t) - q.1, gLim t - q.2⟫_ℝ
    rw [real_inner_comm]; exact ht q hq) hC_closed)
    (hgraph_sub ((MonotoneOperator.mem_graph_iff (p := (v, vStar))).mpr hv))

end MaximalMonotoneDemiclosedness

/-! ### Part 2: Energy Identity for `H¹(0, T; H)` Integral Curves -/

section EnergyIdentity

/-- **Squared-norm energy identity for `H¹(0, T; H)` integral curves.**
For any real Hilbert space `H` (without finite-dimensionality assumptions), `T > 0`, `y₀ : H`,
and `v ∈ L²(0, T; H)`, the indefinite integral `y t = y₀ + ∫₀ᵗ v s ds` satisfies
`‖y t‖² - ‖y₀‖² = 2 ∫₀ᵗ ⟪v s, y s⟫ ds` for every `t ∈ [0, T]`. -/
theorem norm_sq_sub_norm_sq_eq_two_mul_integral_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) (y₀ : H) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖y₀ + ∫ s in (0 : ℝ)..t, v s‖ ^ 2 - ‖y₀‖ ^ 2 =
      2 * ∫ s in (0 : ℝ)..t, ⟪v s, y₀ + ∫ r in (0 : ℝ)..s, v r⟫_ℝ := by
  obtain ⟨hac, hderiv⟩ := ac_and_ae_deriv_add_intervalIntegral hT y₀ hv ht
  have hftc := hac.integral_fderiv_apply_eq_sub hderiv (contDiff_norm_sq ℝ)
  simp only [intervalIntegral.integral_same, add_zero] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    real_inner_comm]

end EnergyIdentity

/-! ### Part 3: Brézis's Existence Theorem and Stability for `y' + ∂ψ(y) ∋ h` -/

section YosidaHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {ψ : H → EReal}

private lemma exists_yosida_ode_sol (hT : 0 < T) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_nn : ∀ x : H, 0 ≤ ψ x) (hψ_zero : ψ 0 = 0) (y₀ : H)
    (h : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ y : C(Icc (0 : ℝ) T, H),
      ∀ t : Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        (h s - TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s))) := by
  let A : H → H := TauCeti.yosidaApprox ψ τ
  have hLip := TauCeti.lipschitzWith_yosidaApprox hψ_prop hψ_conv hψ_lsc hτ
  have hA0 := TauCeti.yosidaApprox_zero_of_nonneg hψ_prop hψ_conv hψ_lsc hψ_nn hψ_zero hτ
  let K : ℝ := (τ : ℝ)⁻¹
  have hK_nn : 0 ≤ K := inv_nonneg.mpr (NNReal.coe_nonneg τ)
  have hLip_norm (x z : H) : ‖A x - A z‖ ≤ K * ‖x - z‖ := by
    simpa only [dist_eq_norm, NNReal.coe_inv] using hLip.dist_le_mul x z
  have hh_int := intervalIntegrable_of_memLp_Ioo hT (Lp.memLp h)
  have hA_cont (w : C(Icc (0 : ℝ) T, H)) : Continuous (fun s ↦ A (w (projIcc 0 T hT.le s))) :=
    hLip.continuous.comp (w.continuous.comp continuous_projIcc)
  have hrhs_int (w : C(Icc (0 : ℝ) T, H)) :
      IntervalIntegrable (fun s ↦ h s - A (w (projIcc 0 T hT.le s))) volume 0 T :=
    hh_int.sub ((hA_cont w).intervalIntegrable 0 T)
  let F : C(Icc (0 : ℝ) T, H) → C(Icc (0 : ℝ) T, H) := fun w ↦
    ⟨fun t ↦ y₀ + ∫ s in (0 : ℝ)..(t : ℝ), (h s - A (w (projIcc 0 T hT.le s))),
      continuous_const.add ((intervalIntegral.continuousOn_primitive_interval' (hrhs_int w)
        left_mem_uIcc).comp_continuous continuous_subtype_val
        fun t ↦ by rw [uIcc_of_le hT.le]; exact t.2)⟩
  have hF_sub (w₁ w₂ : C(Icc (0 : ℝ) T, H)) (t : Icc (0 : ℝ) T) :
      F w₁ t - F w₂ t = ∫ s in (0 : ℝ)..(t : ℝ),
        (A (w₂ (projIcc 0 T hT.le s)) - A (w₁ (projIcc 0 T hT.le s))) :=
    (sub_integral_eq_of_eq_add_integral hT (hrhs_int w₁) (hrhs_int w₂) rfl rfl).trans
      (intervalIntegral.integral_congr fun _ _ ↦ by abel)
  let wSeq : ℕ → C(Icc (0 : ℝ) T, H) := fun n ↦ F^[n] 0
  let M : ℝ := ‖y₀‖ + ∫ s in (0 : ℝ)..T, ‖h s‖
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg y₀)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
  have hpicard : ∀ (n : ℕ) (t : Icc (0 : ℝ) T),
      ‖wSeq (n + 1) t - wSeq n t‖ ≤ M * (K * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t
      have h1 : wSeq 1 t - wSeq 0 t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), h s := by
        change (y₀ + ∫ s in (0 : ℝ)..(t : ℝ), (h s - A 0)) - 0 = _; simp only [A, hA0, sub_zero]
      rw [h1, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (norm_add_le _ _).trans <| add_le_add le_rfl
        ((intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
          (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hh_int.norm))
    | succ n ih =>
      intro t
      rw [show wSeq (n + 2) t - wSeq (n + 1) t = F (wSeq (n + 1)) t - F (wSeq n) t by
        simp only [wSeq, Function.iterate_succ_apply'], hF_sub]
      let c : ℝ := M * K ^ (n + 1) / (n.factorial : ℝ)
      refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
        (intervalIntegral.integral_mono_on t.2.1
          (((hA_cont (wSeq n)).sub (hA_cont (wSeq (n + 1)))).norm.intervalIntegrable 0 t)
          ((continuous_const.mul (continuous_pow n) :
            Continuous fun s : ℝ ↦ c * s ^ n).intervalIntegrable 0 t)
          fun s hs ↦ ?_).trans_eq ?_
      · have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        have h1 := hLip_norm (wSeq (n + 1) ⟨s, hs_Icc⟩) (wSeq n ⟨s, hs_Icc⟩)
        rw [norm_sub_rev] at h1
        simp only [Pi.sub_apply, Pi.mul_apply, projIcc_of_mem hT.le hs_Icc]
        exact (h1.trans (mul_le_mul_of_nonneg_left (ih ⟨s, hs_Icc⟩) hK_nn)).trans_eq
          (by dsimp only [c]; rw [mul_pow]; ring)
      · simp only [Pi.mul_apply]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hdist (n : ℕ) : dist (wSeq n) (wSeq (n + 1)) ≤ M * (K * T) ^ n / (n.factorial : ℝ) := by
    rw [dist_comm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    exact fun t ↦ (hpicard n t).trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hK_nn t.2.1) (mul_le_mul_of_nonneg_left t.2.2 hK_nn) n)
      hM_nn) (Nat.cast_nonneg _)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist (by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (K * T)).mul_left M))
  let L : ℝ≥0 := τ⁻¹ * Real.toNNReal T
  have hF_lip : LipschitzWith L F := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg (norm_nonneg _))]
    intro t; rw [ContinuousMap.sub_apply, hF_sub]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
      (intervalIntegral.integral_mono_on t.2.1
        (((hA_cont w₂).sub (hA_cont w₁)).norm.intervalIntegrable 0 t)
        intervalIntegrable_const fun s _ ↦ by
          simp only [Pi.sub_apply]
          rw [norm_sub_rev]
          exact (hLip_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (w₁ - w₂) _) hK_nn)).trans ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [show (L : ℝ) = K * T by simp [L, K, Real.coe_toNNReal T hT.le],
      show (t : ℝ) * (K * ‖w₁ - w₂‖) = (K * (t : ℝ)) * ‖w₁ - w₂‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.2.2 hK_nn) (norm_nonneg _)
  have hFy : F y = y := tendsto_nhds_unique ((hF_lip.continuous.tendsto y).comp hy)
    ((hy.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [wSeq, Function.iterate_succ_apply'])
  exact ⟨y, fun t ↦ (DFunLike.congr_fun hFy t).symm⟩

private lemma yosida_ode_energy_bounds (hT : 0 < T) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_nn : ∀ x : H, 0 ≤ ψ x) {y₀ : H} (hy₀ : ψ y₀ ≠ ⊤)
    (h : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) {τ : ℝ≥0} (hτ : 0 < τ)
    {y : C(Icc (0 : ℝ) T, H)} (hy : ∀ t : Icc (0 : ℝ) T,
      y t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        (h s - TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s)))) :
    let C₀ := (ψ y₀).toReal + (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2
    let v : ℝ → H := fun s ↦ h s - TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s))
    MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤ 2 * C₀ ∧
    ∫ s in Ioo (0 : ℝ) T, ‖TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s))‖ ^ 2 ≤
      2 * (∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2) + 4 * C₀ ∧
    (∀ t : Icc (0 : ℝ) T, ψ (TauCeti.proximalMap ψ τ (y t)) ≤ (C₀ : EReal) ∧
      ‖y t - TauCeti.proximalMap ψ τ (y t)‖ ^ 2 ≤ 2 * (τ : ℝ) * C₀) := by
  intro C₀ v
  let A : H → H := TauCeti.yosidaApprox ψ τ
  have hA_memLp := memLp_lipschitz_comp_projIcc hT
    (TauCeti.lipschitzWith_yosidaApprox hψ_prop hψ_conv hψ_lsc hτ) y
  have hv_memLp : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) T)) := (Lp.memLp h).sub hA_memLp
  have hmain (t : Icc (0 : ℝ) T) :
      TauCeti.moreauEnvelope ψ τ (y t) + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖v s‖ ^ 2 ≤ C₀ := by
    obtain ⟨hac, hderiv⟩ := ac_and_ae_deriv_add_intervalIntegral hT y₀ hv_memLp t.2
    have hftc := hac.integral_fderiv_apply_eq_sub hderiv
      (TauCeti.contDiff_one_moreauEnvelope hψ_prop hψ_conv hψ_lsc hτ)
    simp only [intervalIntegral.integral_same, add_zero] at hftc
    rw [show y₀ + ∫ r in (0 : ℝ)..(t : ℝ), v r = y t from (hy t).symm] at hftc
    have hfderiv (x z : H) : fderiv ℝ (TauCeti.moreauEnvelope ψ τ) x z = ⟪A x, z⟫_ℝ := by
      rw [(TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hτ x).hasFDerivAt.fderiv]
      simp only [InnerProductSpace.toDual_apply_apply, A, TauCeti.yosidaApprox_apply]
    have hsub_t := uIcc_zero_subset hT t.2
    have hint_h2 := intervalIntegrable_of_integrableOn_Ioo hT (Lp.memLp h).norm.integrable_sq
    have hint_v2 := intervalIntegrable_of_integrableOn_Ioo hT hv_memLp.norm.integrable_sq
    rw [intervalIntegral.integral_congr (g := fun s ↦ ⟪A (y (projIcc 0 T hT.le s)), v s⟫_ℝ)
        fun s hs ↦ by
          rw [uIcc_of_le t.2.1] at hs
          have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
          dsimp only
          rw [hfderiv, projIcc_of_mem hT.le hs_Icc, ← hy ⟨s, hs_Icc⟩]] at hftc
    have hle_int : ∫ s in (0 : ℝ)..(t : ℝ), ⟪A (y (projIcc 0 T hT.le s)), v s⟫_ℝ ≤
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), ‖h s‖ ^ 2) -
          (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), ‖v s‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint_h2.mono_set hsub_t).const_mul _)
          ((hint_v2.mono_set hsub_t).const_mul _)]
      refine intervalIntegral.integral_mono_on t.2.1 ((intervalIntegrable_of_integrableOn_Ioo hT
        (hA_memLp.integrable_inner (𝕜 := ℝ) hv_memLp)).mono_set hsub_t)
        (((hint_h2.mono_set hsub_t).const_mul _).sub ((hint_v2.mono_set hsub_t).const_mul _))
        fun s _ ↦ ?_
      rw [show A (y (projIcc 0 T hT.le s)) = h s - v s by simp [v, A], inner_sub_left,
        real_inner_self_eq_norm_sq]
      nlinarith [norm_sub_sq_real (h s) (v s), sq_nonneg ‖h s - v s‖]
    dsimp only [C₀]
    linarith [TauCeti.moreauEnvelope_le_toReal hψ_prop hψ_conv hψ_lsc hτ hy₀,
      integral_sq_le_Ioo hT hint_h2 t]
  have hv_bd : ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤ 2 * C₀ := by
    rw [integral_Ioo_eq_intervalIntegral hT]
    linarith [hmain ⟨T, right_mem_Icc.mpr hT.le⟩,
      TauCeti.moreauEnvelope_nonneg_of_nonneg hψ_prop hψ_conv hψ_lsc hψ_nn hτ
        (y ⟨T, right_mem_Icc.mpr hT.le⟩)]
  have hA_bd : ∫ s in Ioo (0 : ℝ) T, ‖TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s))‖ ^ 2 ≤
      2 * (∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2) + 4 * C₀ := by
    have hint_h := (Lp.memLp h).norm.integrable_sq
    have hint_v := hv_memLp.norm.integrable_sq
    have hle := integral_mono_ae hA_memLp.norm.integrable_sq
      ((hint_h.const_mul 2).add (hint_v.const_mul 2)) (Eventually.of_forall fun s ↦ by
        change ‖TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s))‖ ^ 2 ≤
          2 * ‖h s‖ ^ 2 + 2 * ‖v s‖ ^ 2
        rw [show TauCeti.yosidaApprox ψ τ (y (projIcc 0 T hT.le s)) = h s - v s by simp [v]]
        nlinarith [norm_add_sq_real (h s) (v s), norm_sub_sq_real (h s) (v s),
          sq_nonneg ‖h s + v s‖])
    simp only [Pi.add_apply] at hle
    rw [integral_add (hint_h.const_mul 2) (hint_v.const_mul 2), integral_const_mul,
      integral_const_mul] at hle
    linarith
  refine ⟨hv_memLp, hv_bd, hA_bd, fun t ↦ ?_⟩
  have henv_le : TauCeti.moreauEnvelope ψ τ (y t) ≤ C₀ := by
    linarith [hmain t,
      intervalIntegral.integral_nonneg (μ := volume) t.2.1 fun s _ ↦ sq_nonneg ‖v s‖]
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hψ_prop hψ_conv hψ_lsc hτ (y t)] at henv_le
  have hψp_nn : 0 ≤ (ψ (TauCeti.proximalMap ψ τ (y t))).toReal := EReal.toReal_nonneg (hψ_nn _)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hdiv_le : ‖y t - TauCeti.proximalMap ψ τ (y t)‖ ^ 2 / (2 * (τ : ℝ)) ≤ C₀ := by linarith
  refine ⟨?_, ((div_le_iff₀ (mul_pos two_pos hτ_pos)).mp hdiv_le).trans_eq (by ring)⟩
  have hdiv_nn : 0 ≤ ‖y t - TauCeti.proximalMap ψ τ (y t)‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  rw [← EReal.coe_toReal (TauCeti.apply_proximalMap_ne_top hψ_prop hψ_conv hψ_lsc hτ (y t))
    (hψ_prop.ne_bot _), EReal.coe_le_coe_iff]; linarith

private lemma yosida_ode_diff_norm_sq_le (hT : 0 < T) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (y₀ : H) (h : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) {y₁ y₂ : C(Icc (0 : ℝ) T, H)}
    (hy₁ : ∀ t : Icc (0 : ℝ) T, y₁ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      (h s - TauCeti.yosidaApprox ψ τ (y₁ (projIcc 0 T hT.le s))))
    (hy₂ : ∀ t : Icc (0 : ℝ) T, y₂ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      (h s - TauCeti.yosidaApprox ψ σ (y₂ (projIcc 0 T hT.le s))))
    {M_A : ℝ}
    (hA₁ : ∫ s in Ioo (0 : ℝ) T, ‖TauCeti.yosidaApprox ψ τ (y₁ (projIcc 0 T hT.le s))‖ ^ 2 ≤ M_A)
    (hA₂ : ∫ s in Ioo (0 : ℝ) T, ‖TauCeti.yosidaApprox ψ σ (y₂ (projIcc 0 T hT.le s))‖ ^ 2 ≤ M_A)
    (t : Icc (0 : ℝ) T) : ‖y₁ t - y₂ t‖ ^ 2 ≤ (((σ : ℝ) + (τ : ℝ)) / 2) * M_A := by
  let A₁ : ℝ → H := fun s ↦ TauCeti.yosidaApprox ψ τ (y₁ (projIcc 0 T hT.le s))
  let A₂ : ℝ → H := fun s ↦ TauCeti.yosidaApprox ψ σ (y₂ (projIcc 0 T hT.le s))
  have hLip₁ := TauCeti.lipschitzWith_yosidaApprox hψ_prop hψ_conv hψ_lsc hτ
  have hLip₂ := TauCeti.lipschitzWith_yosidaApprox hψ_prop hψ_conv hψ_lsc hσ
  have hcont₁ : Continuous A₁ := hLip₁.continuous.comp (y₁.continuous.comp continuous_projIcc)
  have hcont₂ : Continuous A₂ := hLip₂.continuous.comp (y₂.continuous.comp continuous_projIcc)
  have hh_int := intervalIntegrable_of_memLp_Ioo hT (Lp.memLp h)
  have hdiff_eq (s : Icc (0 : ℝ) T) :
      y₁ s - y₂ s = 0 + ∫ r in (0 : ℝ)..(s : ℝ), (A₂ r - A₁ r) := by
    rw [zero_add, sub_integral_eq_of_eq_add_integral hT
      (hh_int.sub (hcont₁.intervalIntegrable 0 T))
      (hh_int.sub (hcont₂.intervalIntegrable 0 T)) (hy₁ s) (hy₂ s)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by abel
  have hen := norm_sq_sub_norm_sq_eq_two_mul_integral_inner hT (0 : H)
    ((memLp_lipschitz_comp_projIcc hT hLip₂ y₂).sub (memLp_lipschitz_comp_projIcc hT hLip₁ y₁)) t.2
  simp only [Pi.sub_apply] at hen
  rw [← hdiff_eq t, norm_zero, zero_pow two_ne_zero, sub_zero] at hen
  have hsub_t := uIcc_zero_subset hT t.2
  have hint_A₁ : IntervalIntegrable (fun s ↦ ‖A₁ s‖ ^ 2) volume 0 T :=
    (hcont₁.norm.pow 2).intervalIntegrable 0 T
  have hint_A₂ : IntervalIntegrable (fun s ↦ ‖A₂ s‖ ^ 2) volume 0 T :=
    (hcont₂.norm.pow 2).intervalIntegrable 0 T
  have hle_int : ∫ s in (0 : ℝ)..(t : ℝ),
        ⟪A₂ s - A₁ s, 0 + ∫ r in (0 : ℝ)..s, (A₂ r - A₁ r)⟫_ℝ ≤
      ((σ : ℝ) / 4) * (∫ s in (0 : ℝ)..(t : ℝ), ‖A₁ s‖ ^ 2) +
        ((τ : ℝ) / 4) * (∫ s in (0 : ℝ)..(t : ℝ), ‖A₂ s‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hint_A₁.mono_set hsub_t).const_mul _)
        ((hint_A₂.mono_set hsub_t).const_mul _)]
    refine intervalIntegral.integral_mono_on t.2.1
      (((hcont₂.sub hcont₁).inner (continuous_const.add
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a b ↦ (hcont₂.sub hcont₁).intervalIntegrable a b) 0))).intervalIntegrable 0 t)
      (((hint_A₁.mono_set hsub_t).const_mul _).add ((hint_A₂.mono_set hsub_t).const_mul _))
      fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [← hdiff_eq ⟨s, hs_Icc⟩]
    set x := y₁ ⟨s, hs_Icc⟩; set z := y₂ ⟨s, hs_Icc⟩
    set a := TauCeti.yosidaApprox ψ τ x; set b := TauCeti.yosidaApprox ψ σ z
    set p := TauCeti.proximalMap ψ τ x; set q := TauCeti.proximalMap ψ σ z
    rw [show A₁ s = a by simp only [A₁, projIcc_of_mem hT.le hs_Icc, a, x],
      show A₂ s = b by simp only [A₂, projIcc_of_mem hT.le hs_Icc, b, z]]
    have hx : x = p + (τ : ℝ) • a := by
      simp only [a, TauCeti.yosidaApprox_apply, smul_inv_smul₀ (NNReal.coe_pos.mpr hτ).ne', p]; abel
    have hz : z = q + (σ : ℝ) • b := by
      simp only [b, TauCeti.yosidaApprox_apply, smul_inv_smul₀ (NNReal.coe_pos.mpr hσ).ne', q]; abel
    have hmono : 0 ≤ ⟪a - b, p - q⟫_ℝ := by
      rw [real_inner_comm]
      exact MonotoneOperator.isSetMonotone_subdifferential ψ
        (TauCeti.yosidaApprox_mem_subdifferential_proximalMap hψ_prop hψ_conv hψ_lsc hτ x)
        (TauCeti.yosidaApprox_mem_subdifferential_proximalMap hψ_prop hψ_conv hψ_lsc hσ z)
    have hrew : ⟪b - a, x - z⟫_ℝ = -⟪a - b, p - q⟫_ℝ - ⟪a - b, (τ : ℝ) • a - (σ : ℝ) • b⟫_ℝ := by
      rw [show b - a = -(a - b) by abel, inner_neg_left,
        show x - z = (p - q) + ((τ : ℝ) • a - (σ : ℝ) • b) by rw [hx, hz]; abel, inner_add_right]
      ring
    have halg : ⟪a - b, (τ : ℝ) • a - (σ : ℝ) • b⟫_ℝ +
        ((σ : ℝ) / 4) * ‖a‖ ^ 2 + ((τ : ℝ) / 4) * ‖b‖ ^ 2 =
        (τ : ℝ) * ‖a - (1 / 2 : ℝ) • b‖ ^ 2 + (σ : ℝ) * ‖b - (1 / 2 : ℝ) • a‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a,
        norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm b a, norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, mul_pow]; ring
    have hnn_sq : 0 ≤ (τ : ℝ) * ‖a - (1 / 2 : ℝ) • b‖ ^ 2 +
        (σ : ℝ) * ‖b - (1 / 2 : ℝ) • a‖ ^ 2 := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left ((integral_sq_le_Ioo hT hint_A₁ t).trans hA₁)
      (by positivity : (0 : ℝ) ≤ (σ : ℝ) / 4),
    mul_le_mul_of_nonneg_left ((integral_sq_le_Ioo hT hint_A₂ t).trans hA₂)
      (by positivity : (0 : ℝ) ≤ (τ : ℝ) / 4)]

private lemma inner_toLp_indicator_const_eq (u : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (t : Icc (0 : ℝ) T) (z : H)
    (hχ : MemLp ((Ioo (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ z)) 2
      (volume.restrict (Ioo (0 : ℝ) T))) :
    ⟪u, hχ.toLp _⟫_ℝ = ⟪∫ s in (0 : ℝ)..(t : ℝ), u s, z⟫_ℝ := by
  rw [L2.inner_toLp, integral_congr_ae (g := (Ioo (0 : ℝ) (t : ℝ)).indicator (fun r ↦ ⟪u r, z⟫_ℝ))
      (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioo (0 : ℝ) (t : ℝ) <;> simp [hs]),
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl t.2.2),
    integral_inner_left ((integrableOn_Ioo_of_memLp (Lp.memLp u)).mono_set
      (Ioo_subset_Ioo le_rfl t.2.2)) z,
    intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]

end YosidaHelpers

section SubdifferentialEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Brézis's existence and energy-estimate theorem for Hilbert subdifferential evolutions.**
On a separable real Hilbert space `H`, for any proper, epigraph-convex, lower semicontinuous,
nonnegative potential `ψ : H → EReal` with `ψ 0 = 0`, initial state `y₀` in the effective domain
`ψ y₀ ≠ ⊤`, and forcing `h ∈ L²(0, T; H)`, there exist `y ∈ C([0, T]; H)` and
`v, g ∈ L²(0, T; H)` such that `y(0) = y₀`, `y(t) = y₀ + ∫₀ᵗ v(s) ds` on `[0, T]`,
`g(t) ∈ ∂ψ(y(t))` and `v(t) + g(t) = h(t)` for a.e. `t ∈ (0, T)`, and the uniform potential and
`L²`-velocity energy estimates hold. -/
theorem exists_subdiff_evolution_sol [TopologicalSpace.SeparableSpace H]
    {T : ℝ} (hT : 0 < T) {ψ : H → EReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_nn : ∀ x : H, 0 ≤ ψ x) (hψ_zero : ψ 0 = 0)
    {y₀ : H} (hy₀ : ψ y₀ ≠ ⊤) (h : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ (y : C(Icc (0 : ℝ) T, H))
      (v : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
      (g : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))),
      y ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧
      (∀ t : Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        g t ∈ TauCeti.subdifferential (innerₗ H) ψ (y (projIcc 0 T hT.le t)) ∧
          v t + g t = h t) ∧
      (∀ t : Icc (0 : ℝ) T,
        ψ (y t) ≤
          (((ψ y₀).toReal + (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2 : ℝ) : EReal)) ∧
      ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤
        2 * (ψ y₀).toReal + ∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2 := by
  have := isFiniteMeasure_Ioo T
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let C₀ : ℝ := (ψ y₀).toReal + (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (EReal.toReal_nonneg (hψ_nn y₀))
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
  let M_A : ℝ := 2 * (∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2) + 4 * C₀
  have hM_A_nn : 0 ≤ M_A := add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)) (by linarith)
  let τSeq : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hτ_pos (n : ℕ) : 0 < τSeq n := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hτ_lim : Tendsto (fun n : ℕ ↦ (τSeq n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp [τSeq, one_div]
  have hex (n : ℕ) :=
    exists_yosida_ode_sol hT hψ_prop hψ_conv hψ_lsc hψ_nn hψ_zero y₀ h (hτ_pos n)
  let ySeq : ℕ → C(Icc (0 : ℝ) T, H) := fun n ↦ (hex n).choose
  have hySeq (n : ℕ) := (hex n).choose_spec
  let vFun : ℕ → ℝ → H :=
    fun n s ↦ h s - TauCeti.yosidaApprox ψ (τSeq n) (ySeq n (projIcc 0 T hT.le s))
  have hbounds (n : ℕ) :=
    yosida_ode_energy_bounds hT hψ_prop hψ_conv hψ_lsc hψ_nn hy₀ h (hτ_pos n) (hySeq n)
  have hy_cauchy : CauchySeq ySeq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hM_pos : 0 < M_A + 1 := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hτ_lim) (ε ^ 2 / (M_A + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (ySeq m) (ySeq n) ≤
        Real.sqrt ((((τSeq n : ℝ) + (τSeq m : ℝ)) / 2) * M_A) := by
      rw [dist_eq_norm, ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
      exact fun t ↦ Real.le_sqrt_of_sq_le (yosida_ode_diff_norm_sq_le hT hψ_prop hψ_conv hψ_lsc
        y₀ h (hτ_pos m) (hτ_pos n) (hySeq m) (hySeq n) (hbounds m).2.2.1 (hbounds n).2.2.1 t)
    have hτm : (τSeq m : ℝ) < ε ^ 2 / (M_A + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (NNReal.coe_nonneg _)] using hN m hm
    have hτn : (τSeq n : ℝ) < ε ^ 2 / (M_A + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (NNReal.coe_nonneg _)] using hN n hn
    refine hdist.trans_lt ((Real.sqrt_lt' hε).mpr ?_)
    have havg_nn : 0 ≤ ((τSeq n : ℝ) + (τSeq m : ℝ)) / 2 := by positivity
    calc (((τSeq n : ℝ) + (τSeq m : ℝ)) / 2) * M_A
        ≤ (((τSeq n : ℝ) + (τSeq m : ℝ)) / 2) * (M_A + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) havg_nn
      _ < (ε ^ 2 / (M_A + 1)) * (M_A + 1) := mul_lt_mul_of_pos_right (by linarith) hM_pos
      _ = ε ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hy0 : y ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ :=
    tendsto_nhds_unique (tendsto_eval_of_tendsto hy_lim ⟨0, left_mem_Icc.mpr hT.le⟩)
      (tendsto_const_nhds.congr fun n ↦ by
        dsimp only [ySeq]
        simpa using (hySeq n ⟨0, left_mem_Icc.mpr hT.le⟩).symm)
  let vLp : ℕ → Lp H 2 μ := fun n ↦ (hbounds n).1.toLp (vFun n)
  have hv_norm_bd (n : ℕ) : ‖vLp n‖ ≤ Real.sqrt (2 * C₀) := Real.le_sqrt_of_sq_le <| by
    rw [norm_sq_Lp_eq_integral, integral_congr_ae ((hbounds n).1.coeFn_toLp.mono fun _ hs ↦ by
      rw [hs])]
    exact (hbounds n).2.1
  obtain ⟨v, hv_norm, φ, hφ_mono, hv_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hv_norm_bd
  let g : Lp H 2 μ := h - v
  have hv_energy : ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤
      2 * (ψ y₀).toReal + ∫ s in Ioo (0 : ℝ) T, ‖h s‖ ^ 2 := by
    rw [← norm_sq_Lp_eq_integral]
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
    rw [Real.sq_sqrt (by linarith)] at hsq; dsimp only [C₀] at hsq; linarith
  have hy_int (t : Icc (0 : ℝ) T) : y t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s := by
    refine eq_add_of_sub_eq' (ext_inner_right ℝ fun z ↦ ?_)
    have hχ : MemLp ((Ioo (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ z)) 2 μ :=
      (memLp_const z).indicator measurableSet_Ioo.nullMeasurableSet
    have hlhs : Tendsto (fun k ↦ ⟪ySeq (φ k) t - y₀, z⟫_ℝ) atTop (𝓝 ⟪y t - y₀, z⟫_ℝ) :=
      Filter.Tendsto.inner (𝕜 := ℝ)
        ((tendsto_eval_of_tendsto (hy_lim.comp hφ_mono.tendsto_atTop) t).sub tendsto_const_nhds)
        (tendsto_const_nhds (x := z))
    have hrhs := tendsto_inner_of_tendsto_toWeakSpace hv_weak (hχ.toLp _)
    rw [inner_toLp_indicator_const_eq v t z hχ] at hrhs
    refine tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ ?_)
    dsimp only [ySeq]
    rw [inner_toLp_indicator_const_eq (vLp (φ k)) t z hχ, hySeq (φ k) t, add_sub_cancel_left]
    refine congrArg (⟪·, z⟫_ℝ) ?_
    simp_rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl t.2.2)
      (hbounds (φ k)).1.coeFn_toLp)
  let pSeq : ℕ → C(Icc (0 : ℝ) T, H) := fun k ↦
    ⟨fun t ↦ TauCeti.proximalMap ψ (τSeq (φ k)) (ySeq (φ k) t),
      (TauCeti.lipschitzWith_proximalMap hψ_prop hψ_conv hψ_lsc
        (hτ_pos (φ k))).continuous.comp (ySeq (φ k)).continuous⟩
  have hp_lim : Tendsto pSeq atTop (𝓝 y) :=
    tendsto_proximal_seq_of_sq_le (hτ_lim.comp hφ_mono.tendsto_atTop)
      (hy_lim.comp hφ_mono.tendsto_atTop) fun k t ↦ ((hbounds (φ k)).2.2.2 t).2
  have hψ_bd (t : Icc (0 : ℝ) T) : ψ (y t) ≤ (C₀ : EReal) :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hψ_lsc (C₀ : EReal)).mem_of_tendsto
      (tendsto_eval_of_tendsto hp_lim t) (Eventually.of_forall fun k ↦ ((hbounds (φ k)).2.2.2 t).1)
  let gLp : ℕ → Lp H 2 μ := fun k ↦ h - vLp (φ k)
  have hg_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (gLp k)) atTop (𝓝 (toWeakSpace ℝ _ g)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
      simpa only [gLp, g, map_sub] using
        tendsto_const_nhds.sub (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak f)
  have hg_mem (k : ℕ) : ∀ᵐ t ∂μ,
      gLp k t ∈ TauCeti.subdifferential (innerₗ H) ψ (pSeq k (projIcc 0 T hT.le t)) := by
    filter_upwards [Lp.coeFn_sub h (vLp (φ k)), (hbounds (φ k)).1.coeFn_toLp] with t hsub hv_eq
    have hg_eq : gLp k t =
        TauCeti.yosidaApprox ψ (τSeq (φ k)) (ySeq (φ k) (projIcc 0 T hT.le t)) := by
      dsimp only [gLp, vLp, vFun, ySeq] at hsub ⊢
      rw [hsub, Pi.sub_apply, hv_eq, sub_sub_cancel]
    rw [hg_eq]
    exact TauCeti.yosidaApprox_mem_subdifferential_proximalMap hψ_prop hψ_conv hψ_lsc
      (hτ_pos (φ k)) _
  have hmax := MonotoneOperator.isMaximalMonotone_subdifferential
    (VariationalAnalysis.isProperPotential_iff.mpr ⟨hψ_prop.ne_bot, hψ_prop.exists_ne_top⟩)
    hψ_conv hψ_lsc
  refine ⟨y, v, g, hy0, hy_int, ?_, hψ_bd, hv_energy⟩
  filter_upwards [ae_mem_of_tendsto_weak_and_strong_maximalMonotone hT hmax hp_lim hg_weak hg_mem,
    Lp.coeFn_add v g] with t h1 hadd
  exact ⟨h1, by rw [← Pi.add_apply, ← hadd]; simp [g]⟩

/-- **Stability estimate for Hilbert subdifferential evolutions.**
For two solutions `(y₁, v₁, g₁)` and `(y₂, v₂, g₂)` of `y' + ∂ψ(y) ∋ hᵢ` with the same initial
datum `y₀`, monotonicity of `∂ψ` yields
`(1 / 2) ‖y₁ t - y₂ t‖² ≤ ∫₀ᵗ ⟪h₁ s - h₂ s, y₁ s - y₂ s⟫ ds` for every `t ∈ [0, T]`. -/
theorem subdiff_evolution_stability {T : ℝ} (hT : 0 < T) {ψ : H → EReal} {y₀ : H}
    {y₁ y₂ : C(Icc (0 : ℝ) T, H)}
    {v₁ v₂ g₁ g₂ h₁ h₂ : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hy₁ : ∀ t : Icc (0 : ℝ) T, y₁ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₁ s)
    (hy₂ : ∀ t : Icc (0 : ℝ) T, y₂ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₂ s)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g₁ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₁ (projIcc 0 T hT.le t)) ∧ v₁ t + g₁ t = h₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g₂ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₂ (projIcc 0 T hT.le t)) ∧ v₂ t + g₂ t = h₂ t)
    (t : Icc (0 : ℝ) T) :
    (1 / 2 : ℝ) * ‖y₁ t - y₂ t‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        ⟪h₁ s - h₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ := by
  have hdiff (s : Icc (0 : ℝ) T) : y₁ s - y₂ s = 0 + ∫ r in (0 : ℝ)..(s : ℝ), (v₁ r - v₂ r) := by
    rw [zero_add]
    exact sub_integral_eq_of_eq_add_integral hT (intervalIntegrable_of_memLp_Ioo hT (Lp.memLp v₁))
      (intervalIntegrable_of_memLp_Ioo hT (Lp.memLp v₂)) (hy₁ s) (hy₂ s)
  have hen := norm_sq_sub_norm_sq_eq_two_mul_integral_inner hT (0 : H)
    ((Lp.memLp v₁).sub (Lp.memLp v₂)) t.2
  simp only [Pi.sub_apply] at hen
  rw [← hdiff t, norm_zero, zero_pow two_ne_zero, sub_zero,
    intervalIntegral.integral_congr (g := fun s ↦
      ⟪v₁ s - v₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ) fun s hs ↦ by
      rw [uIcc_of_le t.2.1] at hs
      have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
      dsimp only
      rw [projIcc_of_mem hT.le hs_Icc, hdiff ⟨s, hs_Icc⟩]] at hen
  have hsub_t := uIcc_zero_subset hT t.2
  have hdy := (memLp_comp_projIcc hT y₁).sub (memLp_comp_projIcc hT y₂)
  have hmono : ∫ s in (0 : ℝ)..(t : ℝ),
        ⟪v₁ s - v₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ ≤
      ∫ s in (0 : ℝ)..(t : ℝ),
        ⟪h₁ s - h₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ := by
    refine intervalIntegral.integral_mono_ae_restrict t.2.1
      ((intervalIntegrable_of_integrableOn_Ioo hT
        (((Lp.memLp v₁).sub (Lp.memLp v₂)).integrable_inner (𝕜 := ℝ) hdy)).mono_set hsub_t)
      ((intervalIntegrable_of_integrableOn_Ioo hT
        (((Lp.memLp h₁).sub (Lp.memLp h₂)).integrable_inner (𝕜 := ℝ) hdy)).mono_set hsub_t) ?_
    filter_upwards [ae_restrict_Icc_of_ae_Ioo le_rfl t.2.2 heq₁,
      ae_restrict_Icc_of_ae_Ioo le_rfl t.2.2 heq₂] with s hs₁ hs₂
    have hv_eq : v₁ s - v₂ s = (h₁ s - h₂ s) - (g₁ s - g₂ s) := by
      rw [eq_sub_of_add_eq hs₁.2, eq_sub_of_add_eq hs₂.2]; abel
    have hmon : 0 ≤ ⟪g₁ s - g₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ := by
      rw [real_inner_comm]; exact MonotoneOperator.isSetMonotone_subdifferential ψ hs₁.1 hs₂.1
    rw [hv_eq, inner_sub_left]; linarith
  linarith

end SubdifferentialEvolution

end Papers.arxiv_2105_08249
