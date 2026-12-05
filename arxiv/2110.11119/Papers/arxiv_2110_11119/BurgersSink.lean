module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.BurgersFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2110_11119.ColeHopf
import Papers.arxiv_2110_11119.LinearHeatEstimates
import Papers.arxiv_2110_11119.LinearHeatFlow
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

/-!
# Forced Burgers Steady State and Global Sink Convergence

This module formalizes the unique steady state `s₀ = -2 ∂_x e₀ / e₀` of the forced viscous
Burgers dynamical system on `[0, 1]` and global asymptotic convergence of all trajectories to `s₀`
in `L²(0, 1)` and pointwise on `[0, 1]`, proved under standard Lean axioms:

1. **Unique steady state `s₀ = C(e₀) = -2 ∂_x e₀ / e₀`**: `steadyBurgers`, pointwise evaluation
   `steadyBurgersEval`, ground-state normalization identity
   `steadyBurgers_eq_coleTransform_normGround`, flow invariance `burgersFlow_steadyBurgers`, and
   fixed-point uniqueness `eq_steadyBurgers_of_fixed`.
2. **Global sink convergence**: exponential decay of higher Sturm–Liouville modes in `H¹(0, 1)`
   and convergence `tendsto_burgersFlow_steadyBurgers` in `L²(0, 1)` and
   `tendsto_burgersEval_steadyBurgersEval` pointwise on `[0, 1]` as `t → ∞`.

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 5.2 `\label{sssteadyB}` & Eq. `\label{steadyB}`: `steadyBurgers`, `steadyBurgersEval`,
  `steadyBurgers_eq_coleTransform_normGround`, `burgersFlow_steadyBurgers`, and
  `eq_steadyBurgers_of_fixed`.
* Section 6.5 `\label{proofsink}`: `tendsto_burgersFlow_steadyBurgers` and
  `tendsto_burgersEval_steadyBurgersEval`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### Unique Steady State and Global Sink (`\label{sssteadyB}`, `\label{proofsink}`) -/

section SteadyStateAndGlobalSink

private def dIccSink (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Icc (0 : ℝ) 1)

/-- Unique `L²(0, 1)` steady state `s₀ = C(e₀) = -2 ∂_x e₀ / e₀` of the forced Burgers flow
(`main.tex` §5.2 Eq. `\label{steadyB}`). -/
def steadyBurgers (V : ℝ → ℝ) : L2UnitInterval := coleTransform (eigenfuncH1 V 0)

/-- Unfolding identity for `steadyBurgers`. -/
theorem steadyBurgers_def (V : ℝ → ℝ) : steadyBurgers V = coleTransform (eigenfuncH1 V 0) := by
  rw [steadyBurgers]

/-- Pointwise representative `s₀(x) = classicalCole (eigenfunc V 0) x = -2 ∂_x e₀(x) / e₀(x)` of
the Burgers steady state on `[0, 1]` (`main.tex` §5.2 Eq. `\label{steadyB}`). -/
def steadyBurgersEval (V : ℝ → ℝ) (x : ℝ) : ℝ := classicalCole (eigenfunc V 0) x

/-- Unfolding identity for `steadyBurgersEval`. -/
theorem steadyBurgersEval_def (V : ℝ → ℝ) :
    steadyBurgersEval V = classicalCole (eigenfunc V 0) := by
  ext x; rw [steadyBurgersEval]

/-- Pointwise evaluation formula `steadyBurgersEval V x = classicalCole (eigenfunc V 0) x`. -/
@[simp, grind =]
theorem steadyBurgersEval_apply (V : ℝ → ℝ) (x : ℝ) :
    steadyBurgersEval V x = classicalCole (eigenfunc V 0) x := by
  rw [steadyBurgersEval]

/-- Ground-state normalization representation (`main.tex` §5.2 Eq. `\label{steadyB}`):
`steadyBurgers V = coleTransform ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0)`. -/
theorem steadyBurgers_eq_coleTransform_normGround (V : ℝ → ℝ) (hV : IsRegularPosPotential V) :
    steadyBurgers V = coleTransform ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0) := by
  have hm : spatialMean (eigenfuncH1 V 0) ≠ 0 :=
    (spatialMean_pos_of_mem_posH1Set (eigenfuncH1_zero_mem_posH1Set hV)).ne'
  rw [steadyBurgers_def, coleTransform_smul (inv_ne_zero hm) (eigenfuncH1_zero_mem_posH1Set hV)]

private lemma linearHeatFlow_eigenfuncH1_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) :
    linearHeatFlow V hV t (eigenfuncH1 V 0) =
      Real.exp (-eigenval V 0 * t) • eigenfuncH1 V 0 := by
  refine (hasSum_linearHeatFlow hV ht (eigenfuncH1 V 0)).unique ?_
  have h0 : (Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 (eigenfuncH1 V 0)) •
      eigenfuncH1 V 0 = Real.exp (-eigenval V 0 * t) • eigenfuncH1 V 0 := by
    rw [fourierCoeff_eigenfuncH1 hV 0 0]; simp
  rw [← h0]
  exact hasSum_single 0 fun n hn ↦ by
    rw [fourierCoeff_eigenfuncH1 hV n 0, ite_eq_right (fun h ↦ absurd h hn), mul_zero, zero_smul]

/-- Invariance `Φ^t_ℬ(s₀) = s₀` of `steadyBurgers V` for all `t ≥ 0`
(`main.tex` §5.2 `\label{sssteadyB}`). -/
theorem burgersFlow_steadyBurgers (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) :
    burgersFlow V hV t (steadyBurgers V) = steadyBurgers V := by
  rw [steadyBurgers_def, burgersFlow_coleTransform V hV ht (eigenfuncH1_zero_mem_posH1Set hV),
    linearHeatFlow_eigenfuncH1_zero V hV ht,
    coleTransform_smul (Real.exp_pos _).ne' (eigenfuncH1_zero_mem_posH1Set hV)]

private lemma norm_linearHeatFlowL2_sub_zero_mode_le (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ‖linearHeatFlowL2 V hV s (TauCeti.W1p.value (v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0))‖ ≤
      Real.exp (-eigenval V 1 * s) *
        ‖TauCeti.W1p.value (v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0)‖ := by
  set w₀ := v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0
  have hw₀_c0 : fourierCoeffL2 V 0 (TauCeti.W1p.value w₀) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, ← ContinuousLinearMap.comp_apply, ← fourierCoeff_def]
    simp only [w₀, map_sub, map_smul, smul_eq_mul, fourierCoeff_eigenfuncH1 hV 0 0, ite_true,
      mul_one, sub_self]
  have hsq1 : ‖linearHeatFlowL2 V hV s (TauCeti.W1p.value w₀)‖ ^ 2 ≤
      (Real.exp (-eigenval V 1 * s) * ‖TauCeti.W1p.value w₀‖) ^ 2 := by
    have hs1 := hasSum_fourierCoeffL2_sq hV (linearHeatFlowL2 V hV s (TauCeti.W1p.value w₀))
    have hs2 := (hasSum_fourierCoeffL2_sq hV (TauCeti.W1p.value w₀)).mul_left
      (Real.exp (-eigenval V 1 * s) ^ 2)
    rw [← hs1.tsum_eq, mul_pow, ← hs2.tsum_eq]
    refine hs1.summable.tsum_le_tsum (fun n ↦ ?_) hs2.summable
    rw [fourierCoeffL2_linearHeatFlowL2 hV hs _ n]
    rcases n with _ | m
    · simp [hw₀_c0]
    · have hμ_le : eigenval V 1 ≤ eigenval V (m + 1) := monotone_eigenval hV (by omega)
      have hneg : -eigenval V (m + 1) ≤ -eigenval V 1 := neg_le_neg hμ_le
      have hle : Real.exp (-eigenval V (m + 1) * s) ≤ Real.exp (-eigenval V 1 * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hneg hs)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hle 2) (sq_nonneg _)
  nlinarith [norm_nonneg (linearHeatFlowL2 V hV s (TauCeti.W1p.value w₀)),
    mul_nonneg (Real.exp_pos (-eigenval V 1 * s)).le (norm_nonneg (TauCeti.W1p.value w₀))]

private lemma tendsto_exp_mul_linearHeatFlow (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) :
    Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) • linearHeatFlow V hV t v₀) atTop
      (𝓝 (fourierCoeff V 0 v₀ • eigenfuncH1 V 0)) := by
  let w₀ : H1UnitInterval := v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0
  have hdiff_eq : ∀ t : ℝ, 0 ≤ t →
      Real.exp (eigenval V 0 * t) • linearHeatFlow V hV t v₀ -
        fourierCoeff V 0 v₀ • eigenfuncH1 V 0 =
      Real.exp (eigenval V 0 * t) • linearHeatFlow V hV t w₀ := by
    intro t ht
    have hv_decomp : v₀ = w₀ + fourierCoeff V 0 v₀ • eigenfuncH1 V 0 := by simp [w₀]
    have hmap : linearHeatFlow V hV t v₀ =
        linearHeatFlow V hV t w₀ +
          (fourierCoeff V 0 v₀ * Real.exp (-eigenval V 0 * t)) • eigenfuncH1 V 0 := by
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_smul, linearHeatFlow_eigenfuncH1_zero V hV ht, smul_smul]
    rw [hmap, smul_add, smul_smul]
    have hexp1 :
        Real.exp (eigenval V 0 * t) * (fourierCoeff V 0 v₀ * Real.exp (-eigenval V 0 * t)) =
          fourierCoeff V 0 v₀ := by
      calc _ = fourierCoeff V 0 v₀ *
              (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t)) := by ring
        _ = fourierCoeff V 0 v₀ := by
              rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring,
                Real.exp_zero, mul_one]
    rw [hexp1, add_sub_cancel_right]
  let C₁ : ℝ := (2 * Real.exp 1 * min 1 (infPot V))⁻¹ ^ (1 / 2 : ℝ) / Real.sqrt 1
  have hC₁_nn : 0 ≤ C₁ := by have := hV.infPot_pos; dsimp only [C₁]; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
  have hexp_lim : Tendsto (fun t : ℝ ↦
      (C₁ * Real.exp (eigenval V 1) * ‖TauCeti.W1p.value w₀‖) *
        Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h0.const_mul _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.mem_of_superset (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ ?_) hexp_lim
  dsimp only [Set.mem_ofPred_eq]
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hs0 : 0 ≤ t - 1 := sub_nonneg.mpr ht
  rw [hdiff_eq t ht0, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsplit : linearHeatFlow V hV t w₀ =
      linearHeatFlowOfL2 V hV 1 (linearHeatFlowL2 V hV (t - 1) (TauCeti.W1p.value w₀)) := by
    have ht_eq : t = 1 + (t - 1) := by ring
    conv_lhs => rw [ht_eq]
    rw [linearHeatFlow_add hV zero_le_one hs0, ContinuousLinearMap.comp_apply,
      linearHeatFlow_of_pos hV zero_lt_one, value_linearHeatFlow hV hs0]
  have h1 := norm_linearHeatFlowOfL2_le hV zero_lt_one
    (linearHeatFlowL2 V hV (t - 1) (TauCeti.W1p.value w₀))
  rw [← hsplit] at h1
  calc Real.exp (eigenval V 0 * t) * ‖linearHeatFlow V hV t w₀‖
      ≤ Real.exp (eigenval V 0 * t) *
          (C₁ * (Real.exp (-eigenval V 1 * (t - 1)) * ‖TauCeti.W1p.value w₀‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
          (norm_linearHeatFlowL2_sub_zero_mode_le V hV v₀ hs0) hC₁_nn)) (Real.exp_pos _).le
    _ = (C₁ * ‖TauCeti.W1p.value w₀‖) *
          (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 1 * (t - 1))) := by ring
    _ = _ := by
        rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 1 * (t - 1) =
          eigenval V 1 + -(eigenval V 1 - eigenval V 0) * t by ring, Real.exp_add]; ring

/-- Global sink convergence in `L²(0, 1)` (`main.tex` §6.5 `\label{proofsink}`):
for every initial profile `u₀ : L2UnitInterval`, `burgersFlow V hV t u₀ → steadyBurgers V`
in `L²(0, 1)` as `t → ∞`. -/
theorem tendsto_burgersFlow_steadyBurgers (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    Tendsto (fun t ↦ burgersFlow V hV t u₀) atTop (𝓝 (steadyBurgers V)) := by
  let v₀ := hopfTransform u₀
  have hv₀ := hopfTransform_mem_unitMeanPosH1Set u₀
  have hc0 : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀.1
  have hm_e0 : 0 < spatialMean (eigenfuncH1 V 0) :=
    spatialMean_pos_of_mem_posH1Set (eigenfuncH1_zero_mem_posH1Set hV)
  have hden : Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t) atTop
      (𝓝 (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(eigenval V 1 - eigenval V 0) * t) *
        ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖ *
        ‖oneL2 - fourierCoeffL2 V 0 oneL2 • eigenfuncL2 V 0‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h0.mul_const _).mul_const _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
        dsimp only [Set.mem_ofPred_eq, Pi.sub_apply]; rw [Real.norm_eq_abs]
        exact abs_exp_mul_linearHeatMean_sub_le hV ht v₀) hexp
  let f₀ : H1UnitInterval := (spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0
  have hf₀_mem : f₀ ∈ posH1Set :=
    (inv_spatialMean_smul_mem_unitMeanPosH1Set (eigenfuncH1_zero_mem_posH1Set hV)).1
  have hN_lim : Tendsto
      (fun t ↦ (linearHeatMean V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀) atTop (𝓝 f₀) := by
    have hsmul := (hden.inv₀ (mul_ne_zero hc0.ne' hm_e0.ne')).smul
      (tendsto_exp_mul_linearHeatFlow V hV v₀)
    have hlim_eq : (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0))⁻¹ •
        (fourierCoeff V 0 v₀ • eigenfuncH1 V 0) = f₀ := by
      dsimp only [f₀]
      rw [smul_smul, mul_inv, mul_comm (fourierCoeff V 0 v₀)⁻¹, mul_assoc,
        inv_mul_cancel₀ hc0.ne', mul_one]
    rw [hlim_eq] at hsmul
    refine hsmul.congr' (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun _ _ ↦ ?_)
    change _ = _
    rw [smul_smul, mul_inv, mul_comm (Real.exp _)⁻¹, mul_assoc _ (Real.exp _)⁻¹,
      inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hC_cont : ContinuousAt coleTransform f₀ :=
    differentiableOn_coleTransform.continuousOn.continuousAt (isOpen_posH1Set.mem_nhds hf₀_mem)
  rw [steadyBurgers_eq_coleTransform_normGround V hV]
  refine (hC_cont.tendsto.comp hN_lim).congr'
    (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, Function.comp_apply]
  have hg : linearHeatMean V hV v₀ t ≠ 0 := (linearHeatMean_pos_of_mem_posH1Set hV ht hv₀.1).ne'
  rw [burgersFlow_of_nonneg V hV ht u₀,
    coleTransform_smul (inv_ne_zero hg) (linearHeatFlow_mem_posH1Set hV ht hv₀.1)]

/-- Uniqueness of steady states (`main.tex` §5.2 `\label{sssteadyB}`): any `u₀ : L2UnitInterval`
fixed by `burgersFlow V hV t` for all `t ≥ 0` coincides with `steadyBurgers V`. -/
theorem eq_steadyBurgers_of_fixed (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    {u₀ : L2UnitInterval} (hfix : ∀ t : ℝ, 0 ≤ t → burgersFlow V hV t u₀ = u₀) :
    u₀ = steadyBurgers V := by
  have hconst : Tendsto (fun _ : ℝ ↦ u₀) atTop (𝓝 u₀) := tendsto_const_nhds
  have hflow : Tendsto (fun t ↦ burgersFlow V hV t u₀) atTop (𝓝 u₀) :=
    Filter.Tendsto.congr' (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ))
      fun t ht ↦ by change u₀ = burgersFlow V hV t u₀; exact (hfix t ht).symm) hconst
  exact tendsto_nhds_unique hflow (tendsto_burgersFlow_steadyBurgers V hV u₀)

/-- Global pointwise sink convergence (`main.tex` §6.5 `\label{proofsink}`):
for every initial profile `u₀ : L2UnitInterval` and every `x ∈ [0, 1]`,
`burgersEval V hV u₀ t x → steadyBurgersEval V x` as `t → ∞`. -/
theorem tendsto_burgersEval_steadyBurgersEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ burgersEval V hV u₀ t x) atTop (𝓝 (steadyBurgersEval V x)) := by
  let v₀ := hopfTransform u₀
  have hv₀ := hopfTransform_mem_unitMeanPosH1Set u₀
  have hc0 : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀.1
  have he0_pos : 0 < eigenfunc V 0 x := eigenfunc_zero_pos hV hx
  have hden : Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x) atTop
      (𝓝 (fourierCoeff V 0 v₀ * eigenfunc V 0 x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ h1Fun V t *
        ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ by
        dsimp only [Set.mem_ofPred_eq, Pi.sub_apply]; rw [Real.norm_eq_abs]
        exact (abs_exp_mul_linearHeatEval_sub_le hV ht v₀ hx).trans_eq (mul_comm _ _)) ?_
    simpa only [zero_mul] using (tendsto_h1Fun_atTop hV).mul_const
      ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖
  have hnum : Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) *
      dIccSink (fun y ↦ linearHeatEval V hV v₀ t y) x) atTop
      (𝓝 (fourierCoeff V 0 v₀ * dIccSink (eigenfunc V 0) x)) := by
    let w₀ : H1UnitInterval := v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0
    let S₁ : ℝ := ∑' n : ℕ, potConst V * (1 + eigenval V n) * Real.exp (-eigenval V n * 1)
    have hS₁_sum : Summable (fun n : ℕ ↦
        potConst V * (1 + eigenval V n) * Real.exp (-eigenval V n * 1)) := by
      simpa [pow_one, mul_assoc] using
        (summable_one_add_eigenval_pow_mul_exp_burgers V hV 1 zero_lt_one).mul_left (potConst V)
    have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun n ↦
      mul_nonneg (mul_nonneg (potConst_pos V).le (by linarith [eigenval_pos hV n]))
        (Real.exp_pos _).le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
    have hexp_lim : Tendsto (fun t : ℝ ↦
        (S₁ * Real.exp (eigenval V 1) * ‖TauCeti.W1p.value w₀‖) *
          Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using h0.const_mul _
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.mem_of_superset (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ ?_) hexp_lim
    dsimp only [Set.mem_ofPred_eq]
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hs0 : 0 ≤ t - 1 := sub_nonneg.mpr ht
    have hdecomp_d1 : Real.exp (eigenval V 0 * t) *
          dIccSink (fun y ↦ linearHeatEval V hV v₀ t y) x -
        fourierCoeff V 0 v₀ * dIccSink (eigenfunc V 0) x =
        Real.exp (eigenval V 0 * t) * dIccSink (fun y ↦ linearHeatEval V hV w₀ t y) x := by
      have hv_decomp : v₀ = w₀ + fourierCoeff V 0 v₀ • eigenfuncH1 V 0 := by simp [w₀]
      have hlin : ∀ y ∈ Icc (0 : ℝ) 1, linearHeatEval V hV v₀ t y =
          linearHeatEval V hV w₀ t y +
            (fourierCoeff V 0 v₀ * Real.exp (-eigenval V 0 * t)) * eigenfunc V 0 y := by
        intro y _
        refine (hasSum_linearHeatEval hV v₀ ht_pos.le y).unique ?_
        have he0_t : linearHeatEval V hV (eigenfuncH1 V 0) t y =
            Real.exp (-eigenval V 0 * t) * eigenfunc V 0 y := by
          rw [← (hasSum_linearHeatEval hV (eigenfuncH1 V 0) ht_pos.le y).tsum_eq,
            tsum_eq_single 0]
          · simp [fourierCoeff_eigenfuncH1 hV 0 0]
          · intro m hm; rw [fourierCoeff_eigenfuncH1 hV m 0, ite_eq_right (fun h ↦ absurd h hm)]
            ring
        have h0 : HasSum (fun n ↦ fourierCoeff V 0 v₀ *
            (Real.exp (-eigenval V n * t) * fourierCoeff V n (eigenfuncH1 V 0) *
              eigenfunc V n y))
            ((fourierCoeff V 0 v₀ * Real.exp (-eigenval V 0 * t)) * eigenfunc V 0 y) := by
          have hs := (hasSum_linearHeatEval hV (eigenfuncH1 V 0) ht_pos.le y).mul_left
            (fourierCoeff V 0 v₀)
          rw [he0_t, ← mul_assoc] at hs; exact hs
        refine ((hasSum_linearHeatEval hV w₀ ht_pos.le y).add h0).congr_fun fun n ↦ ?_
        conv_lhs => rw [hv_decomp]
        rw [map_add, map_smul, smul_eq_mul]; ring
      have hud := uniqueDiffOn_Icc zero_lt_one
      have hcd1_w : ContDiffOn ℝ 1 (fun y ↦ linearHeatEval V hV w₀ t y) (Icc (0 : ℝ) 1) :=
        (contDiffOn_space_linearHeatEval hV w₀ ht_pos).of_le (by norm_num)
      have hcd1_e0 : ContDiffOn ℝ 1 (eigenfunc V 0) (Icc (0 : ℝ) 1) :=
        (contDiffOn_eigenfunc hV 0).of_le (by norm_num)
      have hd_sum : dIccSink (fun y ↦ linearHeatEval V hV v₀ t y) x =
          dIccSink (fun y ↦ linearHeatEval V hV w₀ t y) x +
            (fourierCoeff V 0 v₀ * Real.exp (-eigenval V 0 * t)) * dIccSink (eigenfunc V 0) x := by
        rw [dIccSink, derivWithin_congr hlin (hlin x hx)]
        exact ((hcd1_w.differentiableOn one_ne_zero x hx).hasDerivWithinAt.add
          ((hcd1_e0.differentiableOn one_ne_zero x hx).hasDerivWithinAt.const_mul _)).derivWithin
          (hud x hx)
      rw [hd_sum]
      calc _ = Real.exp (eigenval V 0 * t) * dIccSink (fun y ↦ linearHeatEval V hV w₀ t y) x +
              (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t) - 1) *
                (fourierCoeff V 0 v₀ * dIccSink (eigenfunc V 0) x) := by ring
        _ = _ := by
              rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring,
                Real.exp_zero]; ring
    let z := linearHeatFlow V hV (t - 1) w₀
    have hz_eq : (fun y ↦ linearHeatEval V hV w₀ t y) = fun y ↦ linearHeatEval V hV z 1 y := by
      ext y
      refine (hasSum_linearHeatEval hV w₀ ht_pos.le y).unique
        ((hasSum_linearHeatEval hV z zero_le_one y).congr_fun fun n ↦ ?_)
      dsimp only [z]
      rw [fourierCoeff_linearHeatFlow hV hs0 w₀ n, ← mul_assoc (Real.exp (-eigenval V n * 1)),
        ← Real.exp_add]
      congr 3; ring
    have hd1_z_le : |dIccSink (fun y ↦ linearHeatEval V hV z 1 y) x| ≤
        S₁ * ‖TauCeti.W1p.value z‖ := by
      rw [dIccSink, derivWithin_linearHeatEval_eq_tsum V hV z zero_lt_one hx, ← tsum_mul_right]
      have hterm_le : ∀ n : ℕ,
          ‖Real.exp (-eigenval V n * 1) * fourierCoeff V n z *
              derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) x‖ ≤
            (potConst V * (1 + eigenval V n) * Real.exp (-eigenval V n * 1)) *
              ‖TauCeti.W1p.value z‖ := fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), fourierCoeff_apply]
        have hc_le : |⟪eigenfuncL2 V n, TauCeti.W1p.value z⟫_ℝ| ≤ ‖TauCeti.W1p.value z‖ :=
          (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (Real.exp_pos _).le)
          (abs_derivWithin_eigenfunc_le hV n hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hab : Summable (fun n ↦
          (potConst V * (1 + eigenval V n) * Real.exp (-eigenval V n * 1)) *
            ‖TauCeti.W1p.value z‖) := hS₁_sum.mul_right _
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          hterm_le hab)).trans ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          hterm_le hab).tsum_le_tsum hterm_le hab)
    have hz_norm : ‖TauCeti.W1p.value z‖ ≤
        Real.exp (-eigenval V 1 * (t - 1)) * ‖TauCeti.W1p.value w₀‖ := by
      dsimp only [z]; rw [value_linearHeatFlow hV hs0]
      exact norm_linearHeatFlowL2_sub_zero_mode_le V hV v₀ hs0
    rw [Real.norm_eq_abs, hdecomp_d1, hz_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (eigenval V 0 * t) * |dIccSink (fun y ↦ linearHeatEval V hV z 1 y) x|
        ≤ Real.exp (eigenval V 0 * t) * (S₁ * ‖TauCeti.W1p.value z‖) :=
          mul_le_mul_of_nonneg_left hd1_z_le (Real.exp_pos _).le
      _ ≤ Real.exp (eigenval V 0 * t) *
            (S₁ * (Real.exp (-eigenval V 1 * (t - 1)) * ‖TauCeti.W1p.value w₀‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_norm hS₁_nn) (Real.exp_pos _).le
      _ = (S₁ * ‖TauCeti.W1p.value w₀‖) *
            (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 1 * (t - 1))) := by ring
      _ = _ := by
          rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 1 * (t - 1) =
            eigenval V 1 + -(eigenval V 1 - eigenval V 0) * t by ring, Real.exp_add]; ring
  have hquot := (hnum.const_mul (-2 : ℝ)).div hden (mul_ne_zero hc0.ne' he0_pos.ne')
  have hlim_eq : (-2 * (fourierCoeff V 0 v₀ * dIccSink (eigenfunc V 0) x)) /
      (fourierCoeff V 0 v₀ * eigenfunc V 0 x) = steadyBurgersEval V x := by
    rw [steadyBurgersEval_apply, classicalCole_apply]
    change (-2 * (fourierCoeff V 0 v₀ * dIccSink (eigenfunc V 0) x)) /
      (fourierCoeff V 0 v₀ * eigenfunc V 0 x) = -2 * dIccSink (eigenfunc V 0) x / eigenfunc V 0 x
    field_simp [hc0.ne', he0_pos.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t _ ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, Pi.div_apply, Pi.mul_apply]
  rw [burgersEval_def, classicalCole_apply]
  change -2 * (Real.exp (eigenval V 0 * t) *
      dIccSink (fun y ↦ linearHeatEval V hV v₀ t y) x) /
    (Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x) =
    -2 * dIccSink (fun y ↦ linearHeatEval V hV v₀ t y) x / linearHeatEval V hV v₀ t x
  field_simp [(Real.exp_pos _).ne']

end SteadyStateAndGlobalSink
end Papers.arxiv_2110_11119
