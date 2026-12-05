module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02191.TruncatedProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Difference Equations, Exact $D^*$ Cancellation, Theorem 2, and Mean Truncation Bounds

Formalizes the difference integral equation, exact $D^*$ cancellation of the interior terms,
Theorem 2 (sharp and verbatim `\eqref{teor2}` bounds), and the repaired mean truncation error
bound from Section 3 of Satin, Razumchik, Zeifman, and Kovalev, *Upper bound on the rate of
convergence and truncation bound for non-homogeneous birth and death processes on $\mathbb{Z}$*
(`srzk_2021_10_15.tex:1081-1269`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.truncErrorForcing`,
  `Papers.arxiv_2110_02191.reducedVec_diff_eq_add_intervalIntegral`,
  `Papers.arxiv_2110_02191.truncWeightedErrorForcing`,
  `Papers.arxiv_2110_02191.fullInvOp_truncWeightedErrorForcing`,
  `Papers.arxiv_2110_02191.norm_truncWeightedErrorForcing_le`: difference integral equation
  (`\eqref{zmz}`--`\eqref{subZ}`) and exact $D^*$ cancellation of the interior terms.
* `Papers.arxiv_2110_02191.trunc_diff_weighted_duhamel_le`,
  `Papers.arxiv_2110_02191.weighted_trunc_diff_norm_le`,
  `Papers.arxiv_2110_02191.theorem2_sharp`, `Papers.arxiv_2110_02191.theorem2`,
  `Papers.arxiv_2110_02191.mean_truncation_bound`: weighted difference bound, sharp and
  verbatim `\eqref{teor2}` bounds, and repaired mean truncation bound.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Difference ODE, exact `D*` cancellation, Theorem 2, and mean bound -/

section DifferenceAndTheorem2

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma intervalIntegral_exp_neg_le {β t : ℝ} (hβ : 0 < β) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) ≤ 1 / β := by
  let F : ℝ → ℝ := fun τ ↦ β⁻¹ * Real.exp (-β * (t - τ))
  have hF : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-β * (t - τ))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -β * (t - x)) β τ := by
      have := ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-β)
      simpa using this
    have hexp := hlin.exp
    have := hexp.const_mul β⁻¹
    simpa [F, mul_comm, inv_mul_cancel_left₀ hβ.ne'] using this
  have hcont : IntervalIntegrable (fun τ ↦ Real.exp (-β * (t - τ))) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, one_div]
  linarith [mul_pos (inv_pos.mpr hβ) (Real.exp_pos (-β * t))]

/-- Truncation error forcing `(B(s) - B*(s)) z*(s)` (`srzk_2021_10_15.tex:1081-1089`). -/
noncomputable def truncErrorForcing (P : BilateralBDP) (N₁ N₂ : ℤ) (s : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if h : N₁ < 0 ∧ 0 < N₂ then
    (P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁) •
        (lp.single 1 ⟨N₁ - 1, by omega⟩ 1 - lp.single 1 ⟨N₁, by omega⟩ 1) +
      (P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
        (lp.single 1 ⟨N₂ + 1, by omega⟩ 1 - lp.single 1 ⟨N₂, by omega⟩ 1)
  else 0

/-- Definitional unfolding of `truncErrorForcing`. -/
theorem truncErrorForcing_def (P : BilateralBDP) (N₁ N₂ : ℤ) (s : ℝ) :
    truncErrorForcing P N₁ N₂ s =
      if h : N₁ < 0 ∧ 0 < N₂ then
        (P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁) •
            (lp.single 1 ⟨N₁ - 1, by omega⟩ 1 - lp.single 1 ⟨N₁, by omega⟩ 1) +
          (P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
            (lp.single 1 ⟨N₂ + 1, by omega⟩ 1 - lp.single 1 ⟨N₂, by omega⟩ 1)
      else 0 := by rfl

/-- Explicit formula for `truncErrorForcing` when `N₁ < 0 < N₂`. -/
theorem truncErrorForcing_eq (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (s : ℝ) :
    truncErrorForcing P N₁ N₂ s =
      (P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁) •
          (lp.single 1 ⟨N₁ - 1, by omega⟩ 1 - lp.single 1 ⟨N₁, by omega⟩ 1) +
        (P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
          (lp.single 1 ⟨N₂ + 1, by omega⟩ 1 - lp.single 1 ⟨N₂, by omega⟩ 1) := by
  rw [truncErrorForcing_def, dite_eq_left ⟨hN₁, hN₂⟩]

/-- Weighted truncation error forcing `h(s)` with exact `D*` cancellation:
`fullInvOp d _ _ (truncWeightedErrorForcing P d N₁ N₂ s) = truncErrorForcing P N₁ N₂ s`. -/
noncomputable def truncWeightedErrorForcing (P : BilateralBDP) (d : IntNonzero → ℝ)
    (N₁ N₂ : ℤ) (s : ℝ) : lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if h : N₁ < 0 ∧ 0 < N₂ then
    (-(d ⟨N₁ - 1, by omega⟩ * P.mu s N₁ *
        bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁)) •
        lp.single 1 ⟨N₁ - 1, by omega⟩ 1 +
      (d ⟨N₂ + 1, by omega⟩ * P.lam s N₂ *
        bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
        lp.single 1 ⟨N₂ + 1, by omega⟩ 1
  else 0

/-- Definitional unfolding of `truncWeightedErrorForcing`. -/
theorem truncWeightedErrorForcing_def (P : BilateralBDP) (d : IntNonzero → ℝ) (N₁ N₂ : ℤ)
    (s : ℝ) :
    truncWeightedErrorForcing P d N₁ N₂ s =
      if h : N₁ < 0 ∧ 0 < N₂ then
        (-(d ⟨N₁ - 1, by omega⟩ * P.mu s N₁ *
            bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁)) •
            lp.single 1 ⟨N₁ - 1, by omega⟩ 1 +
          (d ⟨N₂ + 1, by omega⟩ * P.lam s N₂ *
            bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
            lp.single 1 ⟨N₂ + 1, by omega⟩ 1
      else 0 := by rfl

/-- **Exact $D^*$ cancellation**: applying `fullInvOp d` to the two-term boundary vector
`truncWeightedErrorForcing P d N₁ N₂ s` recovers `truncErrorForcing P N₁ N₂ s` verbatim. -/
theorem fullInvOp_truncWeightedErrorForcing (P : BilateralBDP) (d : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hd_pos : ∀ k, 0 < d k)
    (hd_lo : ∃ c > 0, ∀ k, c ≤ d k) (s : ℝ) :
    fullInvOp d hd_pos hd_lo (truncWeightedErrorForcing P d N₁ N₂ s) =
      truncErrorForcing P N₁ N₂ s := by
  have h1 : (d ⟨N₁ - 1, by omega⟩)⁻¹ *
      (-(d ⟨N₁ - 1, by omega⟩ * P.mu s N₁ *
        bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁)) =
      -(P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁) := by
    field_simp [(hd_pos ⟨N₁ - 1, by omega⟩).ne']
  have h2 : (d ⟨N₂ + 1, by omega⟩)⁻¹ *
      (d ⟨N₂ + 1, by omega⟩ * P.lam s N₂ *
        bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) =
      P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂ := by
    field_simp [(hd_pos ⟨N₂ + 1, by omega⟩).ne']
  have heq1 : lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 ⟨N₁ - 1, by omega⟩
      (-(P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁)) =
      (-(P.mu s N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁)) •
        lp.single 1 ⟨N₁ - 1, by omega⟩ 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have heq2 : lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 ⟨N₂ + 1, by omega⟩
      (P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) =
      (P.lam s N₂ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂) •
        lp.single 1 ⟨N₂ + 1, by omega⟩ 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [truncWeightedErrorForcing_def, truncErrorForcing_eq P hN₁ hN₂ s,
    dite_eq_left ⟨hN₁, hN₂⟩, fullInvOp_apply,
    ← lp.single_smul, ← lp.single_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    map_add, diagInvOp_single, diagInvOp_single, h1, h2, heq1, heq2,
    map_add, map_smul, map_smul,
    semicirculantInvOp_single_lt_negOne (j := ⟨N₁ - 1, by omega⟩) (by dsimp; omega),
    semicirculantInvOp_single_gt_one (j := ⟨N₂ + 1, by omega⟩) (by dsimp; omega)]
  have hnu : nextUp (⟨N₁ - 1, by omega⟩ : IntNonzero) = ⟨N₁, by omega⟩ :=
    Subtype.ext (by rw [nextUp_val_of_lt_negOne (by dsimp; omega)]; dsimp; omega)
  have hnd : nextDown (⟨N₂ + 1, by omega⟩ : IntNonzero) = ⟨N₂, by omega⟩ :=
    Subtype.ext (by rw [nextDown_val_of_gt_posOne (by dsimp; omega)]; dsimp; omega)
  rw [hnu, hnd]
  simp only [neg_smul, smul_sub]
  abel

/-- Sharp norm bound on `truncWeightedErrorForcing P d N₁ N₂ s` for `s ≥ 0`. -/
theorem norm_truncWeightedErrorForcing_le (P : BilateralBDP) (d : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hd_pos : ∀ k, 0 < d k) {s : ℝ} (hs : 0 ≤ s) :
    ‖truncWeightedErrorForcing P d N₁ N₂ s‖ ≤
      d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ * bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₁ +
        d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ *
          bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s N₂ := by
  rw [truncWeightedErrorForcing_def, dite_eq_left ⟨hN₁, hN₂⟩]
  have hp_nn : ∀ i : ℤ, 0 ≤ bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s i := fun i ↦
    bdpProb_nonneg (truncBDP P N₁ N₂) hs (isProbVec_single 0).nonneg i
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg (hd_pos _).le (P.mu_nonneg hs N₁)) (hp_nn N₁)),
    abs_of_nonneg (mul_nonneg (mul_nonneg (hd_pos _).le (P.lam_nonneg hs N₂)) (hp_nn N₂)),
    lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, norm_one, mul_one, mul_one]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.mu_le_bar s hs N₁) (hd_pos _).le) (hp_nn N₁))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.lam_le_bar s hs N₂) (hd_pos _).le) (hp_nn N₂))

private lemma reducedOp_sub_truncBDP_eq (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0)
    (hN₂ : 0 < N₂) {s : ℝ} (hs : 0 ≤ s) :
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) s
    (reducedOp P s - reducedOp (truncBDP P N₁ N₂) s) (reducedVecCLM pStar) =
      truncErrorForcing P N₁ N₂ s := by
  intro pStar
  have hp_prob : IsProbVec pStar := isProbVec_bdpProb (truncBDP P N₁ N₂) hs (isProbVec_single 0)
  have hp_supp : ∀ i ∉ Set.Icc N₁ N₂, pStar i = 0 := fun i hi ↦
    bdpProb_truncBDP_eq_zero_of_not_mem P
      (fun j hj ↦ lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1
        (fun h0 ↦ hj (h0 ▸ ⟨hN₁.le, hN₂.le⟩)))
      hs hi
  have hrec : diffOfReducedVecCLM (reducedVecCLM pStar) = pStar - lp.single 1 (0 : ℤ) 1 := by
    rw [eq_sub_iff_add_eq, ← probOfReducedVec_def,
      probOfReducedVec_reducedVec hp_prob.tsum_eq_one]
  have hgen0 : generatorOp P s (lp.single 1 (0 : ℤ) 1) =
      generatorOp (truncBDP P N₁ N₂) s (lp.single 1 (0 : ℤ) 1) := by
    rw [generatorOp_single_one_eq_of_nonneg P hs 0,
      generatorOp_single_one_eq_of_nonneg (truncBDP P N₁ N₂) hs 0,
      truncBDP_lam_zero P hN₁ hN₂ s, truncBDP_mu_zero P hN₁ hN₂ s]
  rw [sub_apply, reducedOp_def, reducedOp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hrec, map_sub, map_sub, map_sub, map_sub, hgen0, sub_sub_sub_cancel_right, ← map_sub]
  ext k
  rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
    generatorOp_apply_of_nonneg P hs, generatorOp_apply_of_nonneg (truncBDP P N₁ N₂) hs,
    truncErrorForcing_eq P hN₁ hN₂ s, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
    lp.coeFn_sub, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul]
  have hlam : ∀ m : ℤ, (P.lam s m - (truncBDP P N₁ N₂).lam s m) * pStar m =
      if m = N₂ then P.lam s N₂ * pStar N₂ else 0 := fun m ↦ by
    rw [truncBDP_lam]
    by_cases hm : m = N₂
    · rw [hm, ite_eq_left rfl, ite_eq_right (by omega : ¬ (N₁ ≤ N₂ ∧ N₂ < N₂)), sub_zero]
    · rw [ite_eq_right hm]
      by_cases hmm : m ∈ Set.Icc N₁ N₂
      · rw [Set.mem_Icc] at hmm; rw [ite_eq_left ⟨hmm.1, lt_of_le_of_ne hmm.2 hm⟩, sub_self,
          zero_mul]
      · rw [hp_supp m hmm, mul_zero]
  have hmu : ∀ m : ℤ, (P.mu s m - (truncBDP P N₁ N₂).mu s m) * pStar m =
      if m = N₁ then P.mu s N₁ * pStar N₁ else 0 := fun m ↦ by
    rw [truncBDP_mu]
    by_cases hm : m = N₁
    · rw [hm, ite_eq_left rfl, ite_eq_right (by omega : ¬ (N₁ < N₁ ∧ N₁ ≤ N₂)), sub_zero]
    · rw [ite_eq_right hm]
      by_cases hmm : m ∈ Set.Icc N₁ N₂
      · rw [Set.mem_Icc] at hmm; rw [ite_eq_left ⟨lt_of_le_of_ne hmm.1 (Ne.symm hm), hmm.2⟩,
          sub_self, zero_mul]
      · rw [hp_supp m hmm, mul_zero]
  have hdiff : P.lam s (k.1 - 1) * pStar (k.1 - 1) - (P.lam s k.1 + P.mu s k.1) * pStar k.1 +
        P.mu s (k.1 + 1) * pStar (k.1 + 1) -
      ((truncBDP P N₁ N₂).lam s (k.1 - 1) * pStar (k.1 - 1) -
        ((truncBDP P N₁ N₂).lam s k.1 + (truncBDP P N₁ N₂).mu s k.1) * pStar k.1 +
        (truncBDP P N₁ N₂).mu s (k.1 + 1) * pStar (k.1 + 1)) =
      (P.lam s (k.1 - 1) - (truncBDP P N₁ N₂).lam s (k.1 - 1)) * pStar (k.1 - 1) -
        ((P.lam s k.1 - (truncBDP P N₁ N₂).lam s k.1) * pStar k.1 +
          (P.mu s k.1 - (truncBDP P N₁ N₂).mu s k.1) * pStar k.1) +
        (P.mu s (k.1 + 1) - (truncBDP P N₁ N₂).mu s (k.1 + 1)) * pStar (k.1 + 1) := by ring
  rw [hdiff, hlam (k.1 - 1), hlam k.1, hmu k.1, hmu (k.1 + 1)]
  simp only [lp.single_apply, Pi.single_apply, Subtype.ext_iff]
  split_ifs <;> first | omega | ring

/-- **Difference integral equation (`\eqref{zmz}`--`\eqref{subZ}`)**: for `y t := reducedVecCLM
(p t - p* t)` with `p(0) = p*(0) = δ₀`,
`y t = ∫ τ in 0..t, (reducedOp P τ (y τ) + truncErrorForcing P N₁ N₂ τ)` for all `t ≥ 0`. -/
theorem reducedVec_diff_eq_add_intervalIntegral (P : BilateralBDP) {N₁ N₂ : ℤ}
    (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb P (lp.single 1 0 1)
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1)
    let y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun τ ↦ reducedVecCLM (p τ - pStar τ)
    y t = ∫ τ in (0 : ℝ)..t, (reducedOp P τ (y τ) + truncErrorForcing P N₁ N₂ τ) := by
  intro p pStar y
  have hsum0 : ∑' i : ℤ, (lp.single (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1) i = 1 :=
    (isProbVec_single 0).tsum_eq_one
  have hp_eq := reducedVec_eq_add_intervalIntegral P le_rfl ht (left_mem_Icc.mpr ht)
    (p := p) ((continuousOn_bdpProb P _).mono fun _ h ↦ h.1)
    (fun r hr ↦ by
      dsimp only [p]; rw [bdpProb_zero]; exact bdpProb_eq_add_intervalIntegral P hr.1 _)
    (by dsimp only [p]; rw [bdpProb_zero]; exact hsum0) t ⟨ht, le_rfl⟩
  have hpStar_eq := reducedVec_eq_add_intervalIntegral (truncBDP P N₁ N₂) le_rfl ht
    (left_mem_Icc.mpr ht) (p := pStar)
    ((continuousOn_bdpProb (truncBDP P N₁ N₂) _).mono fun _ h ↦ h.1)
    (fun r hr ↦ by
      dsimp only [pStar]
      rw [bdpProb_zero]
      exact bdpProb_eq_add_intervalIntegral (truncBDP P N₁ N₂) hr.1 _)
    (by dsimp only [pStar]; rw [bdpProb_zero]; exact hsum0) t ⟨ht, le_rfl⟩
  have hiv1 : IntervalIntegrable
      (fun τ ↦ reducedOp P τ (reducedVecCLM (p τ)) + forcingVec P τ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (((isStronglyIntegrableLinearOn_reducedOp P le_rfl ht).isCaratheodoryLipschitzOn_apply
        (integrableOn_forcingVec P le_rfl ht)).integrableOn_comp
        (reducedVecCLM.continuous.comp_continuousOn
          ((continuousOn_bdpProb P _).mono fun _ h ↦ h.1)))
  have hiv2 : IntervalIntegrable
      (fun τ ↦ reducedOp (truncBDP P N₁ N₂) τ (reducedVecCLM (pStar τ)) +
        forcingVec (truncBDP P N₁ N₂) τ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (((isStronglyIntegrableLinearOn_reducedOp (truncBDP P N₁ N₂) le_rfl ht)
        |>.isCaratheodoryLipschitzOn_apply
          (integrableOn_forcingVec (truncBDP P N₁ N₂) le_rfl ht)).integrableOn_comp
        (reducedVecCLM.continuous.comp_continuousOn
          ((continuousOn_bdpProb (truncBDP P N₁ N₂) _).mono fun _ h ↦ h.1)))
  have hy_sub : y t = reducedVecCLM (p t) - reducedVecCLM (pStar t) := by
    dsimp only [y]; rw [map_sub]
  have hp0 : p 0 = lp.single 1 0 1 := by dsimp only [p]; exact bdpProb_zero _ _
  have hpStar0 : pStar 0 = lp.single 1 0 1 := by dsimp only [pStar]; exact bdpProb_zero _ _
  rw [hy_sub, hp_eq, hpStar_eq, hp0, hpStar0, reducedVecCLM_single_zero,
    zero_add, zero_add, ← intervalIntegral.integral_sub hiv1 hiv2]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le ht] at hτ
  have hforc : forcingVec (truncBDP P N₁ N₂) τ = forcingVec P τ := by
    rw [forcingVec_of_nonneg _ hτ.1.le, forcingVec_of_nonneg _ hτ.1.le,
      truncBDP_mu_zero P hN₁ hN₂ τ, truncBDP_lam_zero P hN₁ hN₂ τ]
  have hsub := reducedOp_sub_truncBDP_eq P hN₁ hN₂ hτ.1.le
  dsimp only at hsub
  rw [sub_apply] at hsub
  dsimp only [y, p, pStar]
  rw [map_sub, map_sub, hforc, ← hsub]
  abel

private lemma integrableOn_truncWeightedErrorForcing (P : BilateralBDP) (d : IntNonzero → ℝ)
    {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (hd_pos : ∀ k, 0 < d k)
    {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (truncWeightedErrorForcing P d N₁ N₂) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  let PStar := truncBDP P N₁ N₂
  have hcont_coord : ∀ i : ℤ, Continuous (fun x : lp (fun _ : ℤ ↦ ℝ) 1 ↦ x i) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun y z ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
        lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero (y - z) i).continuous
  have hp_cont : ∀ i : ℤ, ContinuousOn
      (fun τ ↦ bdpProb PStar (lp.single 1 0 1) τ i) (Icc a b) := fun i ↦
    (hcont_coord i).comp_continuousOn ((continuousOn_bdpProb PStar (lp.single 1 0 1)).mono hsub)
  have hmeas : AEStronglyMeasurable (truncWeightedErrorForcing P d N₁ N₂)
      (volume.restrict (Icc a b)) :=
    ((((((P.aestronglyMeasurable_mu N₁).mono_set hsub).const_mul
          (d ⟨N₁ - 1, by omega⟩)).mul
        ((hp_cont N₁).aestronglyMeasurable measurableSet_Icc)).neg.smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 ⟨N₁ - 1, by omega⟩ 1)).add
      (((((P.aestronglyMeasurable_lam N₂).mono_set hsub).const_mul
          (d ⟨N₂ + 1, by omega⟩)).mul
        ((hp_cont N₂).aestronglyMeasurable measurableSet_Icc)).smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 ⟨N₂ + 1, by omega⟩ 1))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ _
      dsimp only [truncWeightedErrorForcing, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, PStar]
      rw [dite_eq_left ⟨hN₁, hN₂⟩, mul_assoc])
  let C : ℝ := d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ + d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hτ0 : 0 ≤ τ := ha.trans hτ.1
  have hp_prob := isProbVec_bdpProb PStar hτ0 (isProbVec_single 0)
  have hp1 : bdpProb PStar (lp.single 1 0 1) τ N₁ ≤ 1 := by
    have := lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero
      (bdpProb PStar (lp.single 1 0 1) τ) N₁
    rw [hp_prob.norm_eq_one, Real.norm_eq_abs, abs_of_nonneg (hp_prob.nonneg N₁)] at this
    exact this
  have hp2 : bdpProb PStar (lp.single 1 0 1) τ N₂ ≤ 1 := by
    have := lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero
      (bdpProb PStar (lp.single 1 0 1) τ) N₂
    rw [hp_prob.norm_eq_one, Real.norm_eq_abs, abs_of_nonneg (hp_prob.nonneg N₂)] at this
    exact this
  refine (norm_truncWeightedErrorForcing_le P d hN₁ hN₂ hd_pos hτ0).trans ?_
  have hm1 : 0 ≤ d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ :=
    mul_nonneg (hd_pos _).le ((P.mu_nonneg hτ0 N₁).trans (P.mu_le_bar τ hτ0 N₁))
  have hm2 : 0 ≤ d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ :=
    mul_nonneg (hd_pos _).le ((P.lam_nonneg hτ0 N₂).trans (P.lam_le_bar τ hτ0 N₂))
  nlinarith

/-- **Weighted Duhamel truncation estimate**: provides `u : lp (fun _ : IntNonzero ↦ ℝ) 1`
satisfying `reducedVecCLM (p t - p* t) = fullInvOp d hd_pos hd_lo u`,
`u k = weightedTailSum d (reducedVecCLM (p t - p* t)) k`, and the sharp `‖u‖` bound. -/
theorem trunc_diff_weighted_duhamel_le (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0)
    (hN₂ : 0 < N₂) (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k)
    (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hbdd : ∀ τ ≥ 0, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : ∀ t ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 t)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb P (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t
    ∃ u : lp (fun _ : IntNonzero ↦ ℝ) 1,
      reducedVecCLM (p - pStar) = fullInvOp d hd_pos hd_lo u ∧
      (∀ k : IntNonzero, u k = weightedTailSum d (reducedVecCLM (p - pStar)) k) ∧
      ‖u‖ ≤ (M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) / (βStar * β)) *
        (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / weightPrefixSum dStar ⟨N₁, hN₁.ne⟩ +
          d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / weightPrefixSum dStar ⟨N₂, hN₂.ne'⟩) := by
  intro p pStar
  let y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun τ ↦
    reducedVecCLM (bdpProb P (lp.single 1 0 1) τ - bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) τ)
  let h : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := truncWeightedErrorForcing P d N₁ N₂
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    reducedVecCLM.continuous.comp_continuousOn
      (((continuousOn_bdpProb P _).sub (continuousOn_bdpProb (truncBDP P N₁ N₂) _)).mono
        fun _ hr ↦ hr.1)
  have hy_int : ∀ r ∈ Icc 0 t,
      y r = fullInvOp d hd_pos hd_lo 0 +
        ∫ τ in (0 : ℝ)..r, (reducedOp P τ (y τ) + fullInvOp d hd_pos hd_lo (h τ)) := by
    intro r hr
    rw [map_zero, zero_add]
    have hdiff := reducedVec_diff_eq_add_intervalIntegral P hN₁ hN₂ hr.1
    dsimp only at hdiff
    dsimp only [y]
    rw [hdiff]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ ?_)
    rw [fullInvOp_truncWeightedErrorForcing P d hN₁ hN₂ hd_pos hd_lo τ]
  have hh := integrableOn_truncWeightedErrorForcing P d hN₁ hN₂ hd_pos (a := 0) (b := t) le_rfl
  have hduh := norm_weighted_duhamel_le P d hd_pos hd_lo le_rfl ht
    (fun τ hτ ↦ hbdd τ hτ.1) (hbeta t ht) 0 hh hy_cont hy_int t ⟨ht, le_rfl⟩
  let u : lp (fun _ : IntNonzero ↦ ℝ) 1 :=
    weightedProp P d t 0 0 + ∫ τ in (0 : ℝ)..t, weightedProp P d t τ (h τ)
  refine ⟨u, hduh.1, fun k ↦ ?_, ?_⟩
  · have hrec : y t = fullInvOp d hd_pos hd_lo u := hduh.1
    rw [weightedTailSum_apply]
    dsimp only [y] at hrec
    rw [hrec, fullInvOp_apply, tailSumEntry_semicirculantInvOp, diagInvOp_apply,
      mul_inv_cancel_left₀ (hd_pos k).ne']
  · have hbd := hduh.2
    rw [norm_zero, zero_mul, zero_add] at hbd
    let A₁ := MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)
    let S₁ := weightPrefixSum dStar ⟨N₁, hN₁.ne⟩
    let S₂ := weightPrefixSum dStar ⟨N₂, hN₂.ne'⟩
    let B : ℝ := (A₁ / βStar) *
      (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / S₁ + d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / S₂)
    have hS₁_pos : 0 < S₁ :=
      (hdStar_pos _).trans_le
        (le_weightPrefixSum_of_le_neg (d := dStar) (fun j ↦ (hdStar_pos j).le)
          (k := ⟨N₁, hN₁.ne⟩) (m := ⟨N₁, hN₁.ne⟩) hN₁ le_rfl)
    have hS₂_pos : 0 < S₂ :=
      (hdStar_pos _).trans_le
        (le_weightPrefixSum_of_pos_le (d := dStar) (fun j ↦ (hdStar_pos j).le)
          (k := ⟨N₂, hN₂.ne'⟩) (m := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega) le_rfl)
    have hA₁_nn : 0 ≤ A₁ := mul_nonneg hMStar.le
      (add_nonneg
        (mul_nonneg (hdStar_pos _).le ((P.mu_nonneg le_rfl 0).trans (P.mu_le_bar 0 le_rfl 0)))
        (mul_nonneg (hdStar_pos _).le ((P.lam_nonneg le_rfl 0).trans (P.lam_le_bar 0 le_rfl 0))))
    have hm1_nn : 0 ≤ d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ :=
      mul_nonneg (hd_pos _).le ((P.mu_nonneg le_rfl N₁).trans (P.mu_le_bar 0 le_rfl N₁))
    have hm2_nn : 0 ≤ d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ :=
      mul_nonneg (hd_pos _).le ((P.lam_nonneg le_rfl N₂).trans (P.lam_le_bar 0 le_rfl N₂))
    have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg hA₁_nn hβStar.le)
      (add_nonneg (div_nonneg hm1_nn hS₁_pos.le) (div_nonneg hm2_nn hS₂_pos.le))
    have hh_pt : ∀ τ ∈ Icc 0 t, ‖h τ‖ ≤ B := fun τ hτ ↦ by
      have h1 := norm_truncWeightedErrorForcing_le P d hN₁ hN₂ hd_pos hτ.1
      have hbn := trunc_boundary_neg_le P hN₁ hN₂ dStar hdStar_pos hMStar hβStar hExpStar hτ.1
      rw [← weightPrefixSum_neg dStar (k := ⟨N₁, hN₁.ne⟩) hN₁] at hbn
      have hbp := trunc_boundary_pos_le P hN₁ hN₂ dStar hdStar_pos hMStar hβStar hExpStar hτ.1
      rw [← weightPrefixSum_pos dStar (k := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega)] at hbp
      have hmul1 : d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ *
          bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) τ N₁ ≤
          (A₁ / βStar) * (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / S₁) := by
        calc d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ *
              bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) τ N₁
            ≤ d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ * (A₁ / (βStar * S₁)) :=
              mul_le_mul_of_nonneg_left hbn hm1_nn
          _ = (A₁ / βStar) * (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / S₁) := by ring
      have hmul2 : d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ *
          bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) τ N₂ ≤
          (A₁ / βStar) * (d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / S₂) := by
        calc d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ *
              bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) τ N₂
            ≤ d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ * (A₁ / (βStar * S₂)) :=
              mul_le_mul_of_nonneg_left hbp hm2_nn
          _ = (A₁ / βStar) * (d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / S₂) := by ring
      calc ‖h τ‖ ≤ _ := h1
        _ ≤ (A₁ / βStar) * (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / S₁) +
              (A₁ / βStar) * (d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / S₂) := add_le_add hmul1 hmul2
        _ = B := by dsimp [B]; ring
    have hQ_cont :
        ContinuousOn (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ)) (Icc 0 t) := by
      have hp := intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hbeta t ht))
      rw [uIcc_of_le ht] at hp
      refine Real.continuous_exp.comp_continuousOn
        (((continuousOn_const (c := ∫ ξ in (0 : ℝ)..t, betaStarStar P d ξ)).sub hp).neg.congr
          fun τ hτ ↦ ?_)
      dsimp only [Pi.neg_apply, Pi.sub_apply]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hbeta t ht).mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht ▸ hτ)))
        ((hbeta t ht).mono_set (uIcc_subset_uIcc (uIcc_of_le ht ▸ hτ) right_mem_uIcc))
      linarith
    have hiv1 : IntervalIntegrable
        (fun τ ↦ Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖h τ‖) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      obtain ⟨M_Q, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
      refine (hh.norm.const_mul (max M_Q 0)).mono'
        ((hQ_cont.aestronglyMeasurable measurableSet_Icc).mul hh.norm.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_right ((hMQ τ hτ).trans (le_max_left M_Q 0)) (norm_nonneg _)
    have hiv2 : IntervalIntegrable (fun τ ↦ (M * B) * Real.exp (-β * (t - τ))) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t).const_mul _
    refine hbd.trans ?_
    have hmono := intervalIntegral.integral_mono_on ht hiv1 hiv2 fun τ hτ ↦ by
      calc Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖h τ‖
          ≤ (M * Real.exp (-β * (t - τ))) * B :=
            mul_le_mul (hExp τ t hτ.1 hτ.2) (hh_pt τ hτ) (norm_nonneg _)
              (mul_nonneg hM.le (Real.exp_nonneg _))
        _ = (M * B) * Real.exp (-β * (t - τ)) := by ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc (M * B) * ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ))
        ≤ (M * B) * (1 / β) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_le hβ) (mul_nonneg hM.le hB_nn)
      _ = _ := by dsimp [B, A₁, S₁, S₂]; ring

/-- **Weighted truncation difference norm bound**:
`‖D(z(t) - z*(t))‖₁ ≤ (M M* (d*_{-1} μ̄_0 + d*_1 λ̄_0) / (β* β)) *`
`(d_{N₁-1} μ̄_{N₁} / ∑ d* + d_{N₂+1} λ̄_{N₂} / ∑ d*)`. -/
theorem weighted_trunc_diff_norm_le (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k) (hd_lo : ∃ c > 0, ∀ k, c ≤ d k)
    (hbdd : ∀ τ ≥ 0, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : ∀ t ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 t)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb P (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t
    ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p - pStar)) k| ≤
      (M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) / (βStar * β)) *
        (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ / weightPrefixSum dStar ⟨N₁, hN₁.ne⟩ +
          d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ / weightPrefixSum dStar ⟨N₂, hN₂.ne'⟩) := by
  intro p pStar
  obtain ⟨u, _, hu_eq, hu_le⟩ := trunc_diff_weighted_duhamel_le P hN₁ hN₂ d hd_pos hd_lo hbdd
    hbeta hM hβ hExp dStar hdStar_pos hMStar hβStar hExpStar ht
  have htsum : (∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p - pStar)) k|) = ‖u‖ := by
    rw [lpOne_norm_eq_tsum]
    exact tsum_congr fun k ↦ by rw [hu_eq k]
  rw [htsum]
  exact hu_le

/-- **Sharp Theorem 2** (repaired `\eqref{teor2}`): under `∀ k, c ≤ d k` (`0 < c`), exact `D*`
cancellation gives factor `2 / c` and single boundary weights `d_{N₁-1}`, `d_{N₂+1}`:
`‖p(t) - p*(t)‖₁ ≤ (2 M M* (d*_{-1} μ̄_0 + d*_1 λ̄_0) / (c β* β)) *`
`(d_{N₁-1} μ̄_{N₁} / ∑ d* + d_{N₂+1} λ̄_{N₂} / ∑ d*)`. -/
theorem theorem2_sharp (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k) {c : ℝ} (hc : 0 < c) (hc_le : ∀ k, c ≤ d k)
    (hbdd : ∀ τ ≥ 0, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : ∀ t ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 t)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb P (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t
    ‖p - pStar‖ ≤
      (2 * M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) /
          (c * βStar * β)) *
        (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ /
            (∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
          d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ /
            (∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩)) := by
  intro p pStar
  have hd_lo : ∃ c₀ > 0, ∀ k, c₀ ≤ d k := ⟨c, hc, hc_le⟩
  obtain ⟨u, hu_rec, _, hu_le⟩ := trunc_diff_weighted_duhamel_le P hN₁ hN₂ d hd_pos hd_lo hbdd
    hbeta hM hβ hExp dStar hdStar_pos hMStar hβStar hExpStar ht
  rw [weightPrefixSum_neg dStar (k := ⟨N₁, hN₁.ne⟩) hN₁,
    weightPrefixSum_pos dStar (k := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega)] at hu_le
  have hp_mass : ∑' i : ℤ, p i = ∑' i : ℤ, pStar i := by
    rw [(isProbVec_bdpProb P ht (isProbVec_single 0)).tsum_eq_one,
      (isProbVec_bdpProb (truncBDP P N₁ N₂) ht (isProbVec_single 0)).tsum_eq_one]
  have h1 := norm_diff_le_two_norm_diagInvOp_of_fullInvOp d hd_pos hd_lo hp_mass hu_rec
  have hdiag : ‖diagInvOp d hd_pos hd_lo u‖ ≤ c⁻¹ * ‖u‖ :=
    ((diagInvOp d hd_pos hd_lo).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_diagInvOp_le d hd_pos hd_lo hc hc_le) (norm_nonneg u))
  refine h1.trans ((mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans ?_)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu_le
    (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le))).trans_eq ?_
  ring

/-- **Theorem 2 (`\eqref{teor2}`)**: under `∀ k, min (d negOne) (d posOne) ≤ d k`, letting
`d₀ := min (d negOne) (d posOne)`, for all `t ≥ 0` the verbatim `\eqref{teor2}` bound holds. -/
theorem theorem2 (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k)
    (hd_min : ∀ k, min (d negOne) (d posOne) ≤ d k)
    (hbdd : ∀ τ ≥ 0, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : ∀ t ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 t)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    let d₀ := min (d negOne) (d posOne)
    let p := bdpProb P (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t
    ‖p - pStar‖ ≤
      (4 * M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) /
          (d₀ * βStar * β)) *
        ((∑ j ∈ Finset.Icc (N₁ - 1) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) * P.muBar N₁ /
            (∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
          (∑ j ∈ Finset.Icc 1 (N₂ + 1), if hj : j = 0 then 0 else d ⟨j, hj⟩) * P.lamBar N₂ /
            (∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩)) := by
  intro d₀ p pStar
  have hd₀ : 0 < d₀ := lt_min (hd_pos negOne) (hd_pos posOne)
  have hsharp := theorem2_sharp P hN₁ hN₂ d hd_pos hd₀ hd_min hbdd hbeta hM hβ hExp
    dStar hdStar_pos hMStar hβStar hExpStar ht
  have hd1 : d ⟨N₁ - 1, by omega⟩ ≤
      ∑ j ∈ Finset.Icc (N₁ - 1) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
    have hk := le_weightPrefixSum_of_le_neg (d := d) (fun j ↦ (hd_pos j).le)
      (k := ⟨N₁ - 1, by omega⟩) (m := ⟨N₁ - 1, by omega⟩) (by dsimp; omega) le_rfl
    rw [weightPrefixSum_neg d (k := ⟨N₁ - 1, by omega⟩) (by dsimp; omega)] at hk
    exact hk
  have hd2 : d ⟨N₂ + 1, by omega⟩ ≤
      ∑ j ∈ Finset.Icc 1 (N₂ + 1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
    have hk := le_weightPrefixSum_of_pos_le (d := d) (fun j ↦ (hd_pos j).le)
      (k := ⟨N₂ + 1, by omega⟩) (m := ⟨N₂ + 1, by omega⟩) (by dsimp; omega) le_rfl
    rw [weightPrefixSum_pos d (k := ⟨N₂ + 1, by omega⟩) (by dsimp; omega)] at hk
    exact hk
  have hS₁ : 0 ≤ ∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩ := by
    have hk := weightPrefixSum_nonneg dStar (fun j ↦ (hdStar_pos j).le) ⟨N₁, hN₁.ne⟩
    rw [weightPrefixSum_neg dStar (k := ⟨N₁, hN₁.ne⟩) hN₁] at hk
    exact hk
  have hS₂ : 0 ≤ ∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩ := by
    have hk := weightPrefixSum_nonneg dStar (fun j ↦ (hdStar_pos j).le) ⟨N₂, hN₂.ne'⟩
    rw [weightPrefixSum_pos dStar (k := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega)] at hk
    exact hk
  have hm1 : 0 ≤ P.muBar N₁ := (P.mu_nonneg le_rfl N₁).trans (P.mu_le_bar 0 le_rfl N₁)
  have hl2 : 0 ≤ P.lamBar N₂ := (P.lam_nonneg le_rfl N₂).trans (P.lam_le_bar 0 le_rfl N₂)
  have hA_nn : 0 ≤ M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) :=
    mul_nonneg (mul_nonneg hM.le hMStar.le)
      (add_nonneg
        (mul_nonneg (hdStar_pos _).le ((P.mu_nonneg le_rfl 0).trans (P.mu_le_bar 0 le_rfl 0)))
        (mul_nonneg (hdStar_pos _).le ((P.lam_nonneg le_rfl 0).trans (P.lam_le_bar 0 le_rfl 0))))
  have hpref1 : 2 * M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) /
      (d₀ * βStar * β) ≤
      4 * M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) /
        (d₀ * βStar * β) := by
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hd₀.le hβStar.le) hβ.le)
    nlinarith
  have hbrack : d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ /
        (∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
      d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ /
        (∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩) ≤
      (∑ j ∈ Finset.Icc (N₁ - 1) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) * P.muBar N₁ /
        (∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
      (∑ j ∈ Finset.Icc 1 (N₂ + 1), if hj : j = 0 then 0 else d ⟨j, hj⟩) * P.lamBar N₂ /
        (∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩) :=
    add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd1 hm1) hS₁)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd2 hl2) hS₂)
  refine hsharp.trans (mul_le_mul hpref1 hbrack ?_ ?_)
  · exact add_nonneg (div_nonneg (mul_nonneg (hd_pos _).le hm1) hS₁)
      (div_nonneg (mul_nonneg (hd_pos _).le hl2) hS₂)
  · rw [show 4 * M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) =
        4 * (M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0)) by ring]
    exact div_nonneg (mul_nonneg (by norm_num) hA_nn)
      (mul_nonneg (mul_nonneg hd₀.le hβStar.le) hβ.le)

private def meanShift (k : IntNonzero) : IntNonzero :=
  if 1 ≤ k.1 then nextUp k else nextDown k

private lemma meanShift_injective : Function.Injective meanShift := by
  intro k₁ k₂ h
  dsimp only [meanShift] at h
  by_cases h1 : 1 ≤ k₁.1 <;> by_cases h2 : 1 ≤ k₂.1
  · rw [ite_eq_left h1, ite_eq_left h2] at h; exact nextUp_injective h
  · exfalso
    have hv := congrArg Subtype.val h
    rw [ite_eq_left h1, ite_eq_right h2, nextUp_val_of_pos (by omega),
      nextDown_val_of_neg (by have := k₂.2; omega)] at hv
    have := k₂.2; omega
  · exfalso
    have hv := congrArg Subtype.val h
    rw [ite_eq_right h1, ite_eq_left h2, nextDown_val_of_neg (by have := k₁.2; omega),
      nextUp_val_of_pos (by omega)] at hv
    have := k₁.2; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at h; exact nextDown_injective h

private lemma abs_meanShift_sub_one (k : IntNonzero) :
    |((meanShift k).1 : ℝ)| - 1 = |(k.1 : ℝ)| := by
  dsimp only [meanShift]
  by_cases hk : 1 ≤ k.1
  · rw [ite_eq_left hk, nextUp_val_of_pos (by omega)]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (k.1 : ℝ) + 1),
      abs_of_nonneg (by positivity : 0 ≤ (k.1 : ℝ))]
    ring
  · have hkneg : k.1 < 0 := by have := k.2; omega
    rw [ite_eq_right hk, nextDown_val_of_neg hkneg]
    push_cast
    rw [abs_of_neg (by
        have : (k.1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : k.1 ≤ -1)
        linarith),
      abs_of_neg (by exact_mod_cast hkneg)]
    ring

/-- **Repaired mean truncation bound (`srzk_2021_10_15.tex:1222-1265`)**: if
`∀ j : IntNonzero, (2 * |(j.1 : ℝ)| - 1) / d j ≤ C`, then for all `t ≥ 0` the mean truncation
error series `∑' k ≠ 0, |k| |p_k(t) - p*_k(t)|` converges and satisfies the sharp weighted bound
with leading constant `C`. -/
theorem mean_truncation_bound (P : BilateralBDP) {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k)
    {C : ℝ} (hC : ∀ j : IntNonzero, (2 * |(j.1 : ℝ)| - 1) / d j ≤ C)
    (hbdd : ∀ τ ≥ 0, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : ∀ t ≥ 0, IntervalIntegrable (betaStarStar P d) volume 0 t)
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hExp : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar P d τ) ≤ M * Real.exp (-β * (t - s)))
    (dStar : IntNonzero → ℝ) (hdStar_pos : ∀ k, 0 < dStar k)
    {MStar βStar : ℝ} (hMStar : 0 < MStar) (hβStar : 0 < βStar)
    (hExpStar : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar P dStar N₁ N₂ τ) ≤ MStar * Real.exp (-βStar * (t - s)))
    {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb P (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP P N₁ N₂) (lp.single 1 0 1) t
    Summable (fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1|) ∧
      ∑' k : IntNonzero, |(k.1 : ℝ)| * |p k.1 - pStar k.1| ≤
        C * (M * MStar * (dStar negOne * P.muBar 0 + dStar posOne * P.lamBar 0) /
            (βStar * β)) *
          (d ⟨N₁ - 1, by omega⟩ * P.muBar N₁ /
              (∑ j ∈ Finset.Icc N₁ (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
            d ⟨N₂ + 1, by omega⟩ * P.lamBar N₂ /
              (∑ j ∈ Finset.Icc 1 N₂, if hj : j = 0 then 0 else dStar ⟨j, hj⟩)) := by
  intro p pStar
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ) / d posOne ≤ (2 * |(posOne.1 : ℝ)| - 1) / d posOne := by
      rw [posOne_val]; norm_num
    exact (div_pos one_pos (hd_pos posOne)).trans_le (h1.trans (hC posOne))
  have hd_lo : ∃ c > 0, ∀ k, c ≤ d k := by
    refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun k ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
    have h2 : (1 : ℝ) / d k ≤ (2 * |(k.1 : ℝ)| - 1) / d k :=
      div_le_div_of_nonneg_right (by linarith) (hd_pos k).le
    have hle : (d k)⁻¹ ≤ C := by rw [← one_div]; exact h2.trans (hC k)
    exact (inv_le_comm₀ hC_pos (hd_pos k)).mpr hle
  obtain ⟨u, hu_rec, _, hu_le⟩ := trunc_diff_weighted_duhamel_le P hN₁ hN₂ d hd_pos hd_lo hbdd
    hbeta hM hβ hExp dStar hdStar_pos hMStar hβStar hExpStar ht
  rw [weightPrefixSum_neg dStar (k := ⟨N₁, hN₁.ne⟩) hN₁,
    weightPrefixSum_pos dStar (k := ⟨N₂, hN₂.ne'⟩) (by dsimp; omega)] at hu_le
  let v : lp (fun _ : IntNonzero ↦ ℝ) 1 := diagInvOp d hd_pos hd_lo u
  have hv_eq : reducedVecCLM (p - pStar) = semicirculantInvOp v := by
    rwa [fullInvOp_apply] at hu_rec
  let f₁ : IntNonzero → ℝ := fun j ↦ |(j.1 : ℝ)| * |v j|
  let f₂ : IntNonzero → ℝ := fun j ↦ (|(j.1 : ℝ)| - 1) * |v j|
  have hf₁_nn : ∀ j, 0 ≤ f₁ j := fun j ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hf₂_nn : ∀ j, 0 ≤ f₂ j := fun j ↦ by
    have h1 : (1 : ℝ) ≤ |(j.1 : ℝ)| := by exact_mod_cast Int.one_le_abs j.2
    exact mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg _)
  have hf_sum_le : ∀ j : IntNonzero, f₁ j + f₂ j ≤ C * |u j| := fun j ↦ by
    dsimp only [f₁, f₂]
    have hEq : |(j.1 : ℝ)| * |v j| + (|(j.1 : ℝ)| - 1) * |v j| =
        ((2 * |(j.1 : ℝ)| - 1) / d j) * |u j| := by
      dsimp only [v]; rw [diagInvOp_apply, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos j))]
      field_simp [(hd_pos j).ne']; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)
  have hu_abs : Summable fun j : IntNonzero ↦ |u j| := lpOne_summable_abs u
  have hCu_abs : Summable fun j : IntNonzero ↦ C * |u j| := hu_abs.mul_left C
  have hf_add_sum : Summable fun j : IntNonzero ↦ f₁ j + f₂ j :=
    hCu_abs.of_nonneg_of_le (fun j ↦ add_nonneg (hf₁_nn j) (hf₂_nn j)) hf_sum_le
  have hf₁_sum : Summable f₁ :=
    hf_add_sum.of_nonneg_of_le hf₁_nn fun j ↦ le_add_of_nonneg_right (hf₂_nn j)
  have hf₂_sum : Summable f₂ :=
    hf_add_sum.of_nonneg_of_le hf₂_nn fun j ↦ le_add_of_nonneg_left (hf₁_nn j)
  have hf₂_shift_sum : Summable (f₂ ∘ meanShift) := hf₂_sum.comp_injective meanShift_injective
  have hpt : ∀ k : IntNonzero,
      |(k.1 : ℝ)| * |p k.1 - pStar k.1| ≤ f₁ k + f₂ (meanShift k) := fun k ↦ by
    have hyk : p k.1 - pStar k.1 = semicirculantInvOp v k := by
      have hk := congrArg (fun z : lp (fun _ : IntNonzero ↦ ℝ) 1 ↦ z k) hv_eq
      simpa only [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply] using hk
    rw [hyk, semicirculantInvOp_apply]
    have htri : |if 1 ≤ k.1 then v k - v (nextUp k) else -v k + v (nextDown k)| ≤
        |v k| + |v (meanShift k)| := by
      dsimp only [meanShift]
      by_cases hk : 1 ≤ k.1
      · rw [ite_eq_left hk, ite_eq_left hk]; exact abs_sub _ _
      · rw [ite_eq_right hk, ite_eq_right hk]
        simpa [abs_neg] using abs_add_le (-v k) (v (nextDown k))
    have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg (k.1 : ℝ))
    refine hmul.trans_eq ?_
    dsimp only [f₁, f₂]
    rw [mul_add]
    congr 2
    exact (abs_meanShift_sub_one k).symm
  have hmain_sum : Summable fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1| :=
    (hf₁_sum.add hf₂_shift_sum).of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpt
  refine ⟨hmain_sum, ?_⟩
  have h1 : (∑' k : IntNonzero, |(k.1 : ℝ)| * |p k.1 - pStar k.1|) ≤
      (∑' k : IntNonzero, f₁ k) + ∑' k : IntNonzero, f₂ (meanShift k) :=
    (hmain_sum.tsum_le_tsum hpt (hf₁_sum.add hf₂_shift_sum)).trans_eq
      (hf₁_sum.tsum_add hf₂_shift_sum)
  have h2 : (∑' k : IntNonzero, f₂ (meanShift k)) ≤ ∑' j : IntNonzero, f₂ j :=
    tsum_comp_le_tsum_of_inj hf₂_sum hf₂_nn meanShift_injective
  have h3 : (∑' j : IntNonzero, (f₁ j + f₂ j)) ≤ C * ‖u‖ := by
    rw [lpOne_norm_eq_tsum, ← tsum_mul_left]
    exact hf_add_sum.tsum_le_tsum hf_sum_le hCu_abs
  have h4 : (∑' k : IntNonzero, |(k.1 : ℝ)| * |p k.1 - pStar k.1|) ≤ C * ‖u‖ := by
    have hadd := hf₁_sum.tsum_add hf₂_sum
    linarith
  refine h4.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu_le hC_pos.le

end DifferenceAndTheorem2

end Papers.arxiv_2110_02191
