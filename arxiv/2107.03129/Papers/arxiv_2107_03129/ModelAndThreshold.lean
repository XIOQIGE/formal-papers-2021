module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2107_03129.FeasibilityLyapunov

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SIRTR Model Error, Accurate-Gradient Acceptance, and Radius Lattice (`v3`)

Global subsampled gradient Lipschitz smoothness (`Assumption 3.3`), linear model error bound
`(3.44)` on true iterations, accurate-gradient acceptance thresholds on `ℐ₁` and `ℐ₂`
(`Lemma 3.10`), unified `δ†` acceptance (`Lemma 3.11`), and deterministic radius-lattice
quantization and walk bounds for `Lemma 3.12(i)–(ii)` of `arXiv:2107.03129v3`
(Bellavia, Krejić, Morini, Rebegoldi, 2022), proved under standard Lean axioms.

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Assumption 3.3` (``, `L832–835`), `L914`: `hasLipschitzGrad_subsampleObj`,
  `hasLipschitzGrad_fullObj`.
* `(3.44)` (``, `L916–927`): `modelestimate_of_isTrueIter`.
* `Lemma 3.10` (``, `(3.41)` ``, `(3.42)`
  ``, `L888–980`): `succ_of_mem_idxI1_isTrueIter_le`,
  `succ_of_mem_idxI2_isTrueIter_le`.
* `Lemma 3.11` (``, `(3.49)` ``, `L989–1005`):
  `succ_of_isTrueIter_le_deltaDagger`, `succ_of_isTrueIter_lt_deltaDagger`.
* `Lemma 3.12(i)–(ii)` (``, `(3.52)` ``, `(3.55)`
  ``, `(3.56)` ``, `L1017–1059`):
  `exists_xi_pow_delta_epsilon`, `exists_xi_pow_delta_epsilon_lt`, `radius_eq_zpow_mul`,
  `radius_eq_mul_exp_log`, `radius_le_exp_log_mul`, `radius_succ_ge_of_gt_delta_epsilon`,
  `radius_succ_ge_branch`, `radius_succ_ge_min_walk`.

## Formalization notes

None.
-/

open scoped InnerProductSpace

namespace Papers.arxiv_2107_03129

public section

/-! ### Global smoothness of subsampled and full objectives -/

section SubsampledSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Any nonempty subsampled objective `f_I` has globally `2L`-Lipschitz gradient, where
`L = halfMaxLip L_comp`. -/
theorem hasLipschitzGrad_subsampleObj {N : ℕ} [NeZero N] {φ : Fin N → E → ℝ}
    {L_comp : Fin N → ℝ} (hc : HasComponentLipschitzGrad φ L_comp)
    {I : Finset (Fin N)} (hI : I.Nonempty) :
    TauCeti.HasLipschitzGrad (2 * halfMaxLip L_comp) (subsampleObj φ I)
      (gradient (subsampleObj φ I)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  have hdiff_comp : ∀ i : Fin N, Differentiable ℝ (φ i) :=
    fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hc i)
  have hL : 0 ≤ 2 * halfMaxLip L_comp := mul_nonneg zero_le_two (halfMaxLip_nonneg hc)
  have hdiff : Differentiable ℝ (subsampleObj φ I) := fun x ↦ by
    rw [subsampleObj_def]
    exact (DifferentiableAt.fun_sum fun i _ ↦ hdiff_comp i x).const_mul (I.card : ℝ)⁻¹
  refine ⟨hL, hdiff, fun x y ↦ ?_⟩
  rw [gradient_subsampleObj φ I (fun i _ ↦ hdiff_comp i x),
    gradient_subsampleObj φ I (fun i _ ↦ hdiff_comp i y),
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcard_pos : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  calc (I.card : ℝ)⁻¹ * ‖∑ i ∈ I, (gradient (φ i) x - gradient (φ i) y)‖
      ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, ‖gradient (φ i) x - gradient (φ i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, L_comp i * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hc i).lipschitz x y)
          (by positivity)
    _ ≤ (I.card : ℝ)⁻¹ * ∑ _i ∈ I, (2 * halfMaxLip L_comp * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (le_two_mul_halfMaxLip L_comp i) (norm_nonneg _))
          (by positivity)
    _ = 2 * halfMaxLip L_comp * ‖x - y‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- The full finite-sum objective `f_N` has globally `2L`-Lipschitz gradient, where
`L = halfMaxLip L_comp`. -/
theorem hasLipschitzGrad_fullObj {N : ℕ} [NeZero N] {φ : Fin N → E → ℝ}
    {L_comp : Fin N → ℝ} (hc : HasComponentLipschitzGrad φ L_comp) :
    TauCeti.HasLipschitzGrad (2 * halfMaxLip L_comp) (fullObj φ) (gradient (fullObj φ)) := by
  rw [fullObj_eq_subsampleObj_univ]
  exact hasLipschitzGrad_subsampleObj hc Finset.univ_nonempty

end SubsampledSmoothness

/-! ### Linear model error bound on true iterations -/

section ModelEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General linear-model error bound for any nonempty subsampled objective `f_I`. -/
theorem abs_linearModel_sub_subsampleObj_le {N : ℕ} [NeZero N] {φ : Fin N → E → ℝ}
    {L_comp : Fin N → ℝ} (hc : HasComponentLipschitzGrad φ L_comp)
    {I : Finset (Fin N)} (hI : I.Nonempty) (x g p : E) :
    |linearModel (subsampleObj φ I x) g p - subsampleObj φ I (x + p)| ≤
      (‖g - gradient (subsampleObj φ I) x‖ + halfMaxLip L_comp * ‖p‖) * ‖p‖ := by
  set f : E → ℝ := subsampleObj φ I
  have hquad := (hasLipschitzGrad_subsampleObj hc hI).abs_sub_sub_inner_le x (x + p)
  rw [add_sub_cancel_left] at hquad
  have hquad' : |f (x + p) - f x - ⟪gradient f x, p⟫_ℝ| ≤ halfMaxLip L_comp * ‖p‖ ^ 2 := by
    linarith
  have hsplit : linearModel (f x) g p - f (x + p) =
      -(f (x + p) - f x - ⟪gradient f x, p⟫_ℝ) + ⟪g - gradient f x, p⟫_ℝ := by
    rw [linearModel_apply, inner_sub_left]
    ring
  calc |linearModel (f x) g p - f (x + p)|
      ≤ |-(f (x + p) - f x - ⟪gradient f x, p⟫_ℝ)| + |⟪g - gradient f x, p⟫_ℝ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ halfMaxLip L_comp * ‖p‖ ^ 2 + ‖g - gradient f x‖ * ‖p‖ := by
        rw [abs_neg]; exact add_le_add hquad' (abs_real_inner_le_norm _ _)
    _ = (‖g - gradient f x‖ + halfMaxLip L_comp * ‖p‖) * ‖p‖ := by ring

/-- Quadratic linear-model error estimate `(3.44)` (``) on a true
iteration: `|m_k(p_k) - f_{N_{k+1}^t}(x_k + p_k)| ≤ (2ν + L) δ_k^2`. -/
theorem modelestimate_of_isTrueIter {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {L_comp : Fin N → ℝ} {ν : ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hν : 0 ≤ ν) (htrue : isTrueIter alg tr ν k) :
    |linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
        (trStep (tr.radius k) (tr.grad k)) -
        subsampleObj alg.φ (tr.trialSample k) (tr.x k + trStep (tr.radius k) (tr.grad k))| ≤
      (2 * ν + halfMaxLip L_comp) * (tr.radius k) ^ 2 := by
  have hraw := abs_linearModel_sub_subsampleObj_le hc (htr.trialSample_nonempty k)
    (tr.x k) (tr.grad k) (trStep (tr.radius k) (tr.grad k))
  have hΔ : 0 ≤ tr.radius k := (htr.radius_pos hw k).le
  have hp : ‖trStep (tr.radius k) (tr.grad k)‖ ≤ tr.radius k := norm_trStep_le hΔ (tr.grad k)
  have h1 : ‖tr.grad k - gradient (fullObj alg.φ) (tr.x k)‖ ≤ ν * tr.radius k := by
    rw [norm_sub_rev]; exact htrue.1
  have hgrad : ‖tr.grad k - gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖ ≤
      2 * ν * tr.radius k := by
    calc ‖tr.grad k - gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖
        ≤ ‖tr.grad k - gradient (fullObj alg.φ) (tr.x k)‖ +
            ‖gradient (fullObj alg.φ) (tr.x k) -
              gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ν * tr.radius k + ν * tr.radius k := add_le_add h1 htrue.2
      _ = 2 * ν * tr.radius k := by ring
  have hL : 0 ≤ halfMaxLip L_comp := halfMaxLip_nonneg hc
  have hsum : 0 ≤ 2 * ν * tr.radius k + halfMaxLip L_comp * tr.radius k :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hν) hΔ) (mul_nonneg hL hΔ)
  calc |linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
          (trStep (tr.radius k) (tr.grad k)) -
          subsampleObj alg.φ (tr.trialSample k) (tr.x k + trStep (tr.radius k) (tr.grad k))|
      ≤ (‖tr.grad k - gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖ +
          halfMaxLip L_comp * ‖trStep (tr.radius k) (tr.grad k)‖) *
          ‖trStep (tr.radius k) (tr.grad k)‖ := hraw
    _ ≤ (2 * ν * tr.radius k + halfMaxLip L_comp * tr.radius k) *
          ‖trStep (tr.radius k) (tr.grad k)‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hgrad (mul_le_mul_of_nonneg_left hp hL))
          (norm_nonneg _)
    _ ≤ (2 * ν * tr.radius k + halfMaxLip L_comp * tr.radius k) * tr.radius k :=
        mul_le_mul_of_nonneg_left hp hsum
    _ = (2 * ν + halfMaxLip L_comp) * (tr.radius k) ^ 2 := by ring

end ModelEstimate

/-! ### Acceptance thresholds on true iterations (Lemmas 3.10 and 3.11) -/

section AcceptanceThresholds

/-- Exact identification `ε / xiMin ν η₂ η₃ η₁ L = deltaDagger ε ν η₂ η₃ η₁ L` for `0 ≤ ε`. -/
theorem div_xiMin_eq_deltaDagger {ε ν η₂ η₃ η₁ L : ℝ} (hε : 0 ≤ ε) (hν : 0 < ν)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hη₁ : η₁ < 1) (hL : 0 ≤ L) :
    ε / xiMin ν η₂ η₃ η₁ L = deltaDagger ε ν η₂ η₃ η₁ L := by
  have h1 : 0 < 2 * ν := by linarith
  have h2 : 0 < 2 * η₂ := by linarith
  have h3 : 0 < 2 * η₃ := by linarith
  have h4 : 0 < 2 * (2 * ν + L) / (1 - η₁) := div_pos (by linarith) (sub_pos.2 hη₁)
  have hdiv_max : ∀ {a b : ℝ}, 0 < a → 0 < b → ε / max a b = min (ε / a) (ε / b) := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_right (div_le_div_of_nonneg_left hε ha hab)]
    · rw [max_eq_left hba, min_eq_left (div_le_div_of_nonneg_left hε hb hba)]
  rw [xiMin_def, deltaDagger_def, hdiv_max h1 (lt_max_of_lt_left h2),
    hdiv_max h2 (lt_max_of_lt_left h3), hdiv_max h3 h4,
    show ε / (2 * (2 * ν + L) / (1 - η₁)) = ε * (1 - η₁) / (2 * (2 * ν + L)) by
      rw [div_div_eq_mul_div]]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma eta3_aux_pos {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {fLow fUp hHigh gMax ν : ℝ} {L_comp : Fin N → ℝ}
    (hw : alg.WellPosed) (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax) (hν : 0 ≤ ν) :
    let θL := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
    0 < θL ∧ θL < 1 ∧
      0 < eta3 alg.ΔMax gMax alg.θ₀ θL alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp) := by
  have hhHigh_pos : 0 < hHigh :=
    lt_of_lt_of_le hw.h_measure.h_one_pos (hhHigh 1 zero_lt_one hw.h_measure.one_le)
  have hθL_pos := thetaLow_pos hw.θ₀_pos hw.η_lt_one hw.r_lt_one hw.hLow_pos hhHigh_pos
    (kappaPhi_nonneg fLow fUp)
  have hθL_lt : thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp) < 1 :=
    (min_le_left _ _).trans_lt hw.θ₀_lt_one
  exact ⟨hθL_pos, hθL_lt, eta3_pos hw.ΔMax_pos hg.pos hw.θ₀_pos hθL_lt hw.η_pos
    hw.η_lt_one hw.r_lt_one hw.hLow_pos hw.μ_pos hν (halfMaxLip_nonneg hc)⟩

/-- Sufficient-decrease acceptance on `ℐ₁` when iteration `k` is true (`Lemma 3.10(i)`,
``, `(3.41)` ``). -/
theorem succ_of_mem_idxI1_isTrueIter_le {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {Ω : Set E} {fLow fUp hHigh gMax ν : ℝ}
    {L_comp : Fin N → ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax)
    (hν : 0 ≤ ν) (hk : k ∈ idxI1 tr) (htrue : isTrueIter alg tr ν k)
    (hrad : tr.radius k ≤
      min (‖tr.grad k‖ / eta3 alg.ΔMax gMax alg.θ₀
          (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
          alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
        (‖tr.grad k‖ / alg.η₂)) :
    tr.succ k = true := by
  set θL := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
  set L := halfMaxLip L_comp
  set η₃ := eta3 alg.ΔMax gMax alg.θ₀ θL alg.η alg.r alg.hLow alg.μ ν L
  obtain ⟨_, hθL_lt, hη₃_pos⟩ := eta3_aux_pos (fLow := fLow) (fUp := fUp) hw hhHigh hc hg hν
  have hrad_η₃ : tr.radius k * η₃ ≤ ‖tr.grad k‖ :=
    (le_div_iff₀ hη₃_pos).1 (hrad.trans (min_le_left _ _))
  have hrad_η₂ : alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ := by
    rw [mul_comm]; exact (le_div_iff₀ hw.η₂_pos).1 (hrad.trans (min_le_right _ _))
  have heq := aredRed_sub_eta_predRed_eq alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k)
    (tr.nTilde k) (tr.grad k) (tr.radius k) (tr.theta (k + 1)) alg.η
  have hpred := (theta_pos_and_le_theta0 hw htr k).2.2.2
  have hhLow : alg.hLow ≤ alg.h (tr.sample k).card :=
    hw.hLow_le (htr.sample_card_pos hw k) (sample_card_lt_of_mem_idxI1 htr hk)
  have hfeas := feas_bis htr k
  have hdiff_ge : (1 - alg.r) * alg.hLow ≤ alg.h (tr.sample k).card - alg.h (tr.nTilde k) := by
    have := mul_le_mul_of_nonneg_left hhLow (sub_pos.2 hw.r_lt_one).le; linarith
  have hΔ_pos := htr.radius_pos hw k
  have hΔg_pos : 0 < alg.ΔMax * gMax := mul_pos hw.ΔMax_pos hg.pos
  have hfrac_le : (tr.radius k * ‖tr.grad k‖) / (alg.ΔMax * gMax) ≤ 1 :=
    (div_le_one hΔg_pos).2
      (mul_le_mul (htr.radius_le_ΔMax hw k) (hg.norm_le k) (norm_nonneg _) hw.ΔMax_pos.le)
  have hconst_pos : 0 < alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow :=
    mul_pos (mul_pos (mul_pos hw.η_pos (sub_pos.2 hw.η_lt_one)) (sub_pos.2 hw.r_lt_one))
      hw.hLow_pos
  have hpred_term :
      alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow * (tr.radius k * ‖tr.grad k‖) /
          (alg.ΔMax * gMax) ≤
        (1 - alg.η) * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
          (tr.grad k) (tr.radius k) (tr.theta (k + 1)) := by
    have h1 : alg.η * (1 - alg.r) * alg.hLow ≤
        alg.η * (alg.h (tr.sample k).card - alg.h (tr.nTilde k)) := by
      have := mul_le_mul_of_nonneg_left hdiff_ge hw.η_pos.le; linarith
    have h2 : alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow ≤
        (1 - alg.η) * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
          (tr.grad k) (tr.radius k) (tr.theta (k + 1)) := by
      have := mul_le_mul_of_nonneg_left (h1.trans hpred) (sub_pos.2 hw.η_lt_one).le; linarith
    have h3 := mul_le_of_le_one_right hconst_pos.le hfrac_le
    linarith [show alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow *
        ((tr.radius k * ‖tr.grad k‖) / (alg.ΔMax * gMax)) =
        alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow * (tr.radius k * ‖tr.grad k‖) /
          (alg.ΔMax * gMax) by ring]
  have hθ1 := theta_pos_and_le_theta0 hw htr (k + 1)
  have hθ1_lt : tr.theta (k + 1) < 1 := theta_lt_one hw htr (k + 1)
  have hθ1_low : θL ≤ tr.theta (k + 1) := thetaLow_le_theta hw htr hb hhHigh (k + 1)
  have hL_nonneg : 0 ≤ L := halfMaxLip_nonneg hc
  have hmod := modelestimate_of_isTrueIter hw htr hc hν htrue
  have hmod_term :
      -(alg.θ₀ * (2 * ν + L) * (tr.radius k) ^ 2) ≤
        tr.theta (k + 1) *
          (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
            (trStep (tr.radius k) (tr.grad k)) -
            subsampleObj alg.φ (tr.trialSample k) (tr.x k + trStep (tr.radius k) (tr.grad k))) := by
    have hneg_d := (neg_le_neg hmod).trans (neg_abs_le _)
    have h1 := mul_le_mul_of_nonneg_left hneg_d hθ1.1.le
    have h2 := mul_le_mul_of_nonneg_right hθ1.2.1
      (mul_nonneg (by linarith : 0 ≤ 2 * ν + halfMaxLip L_comp) (sq_nonneg (tr.radius k)))
    linarith
  have hinfeas_term :
      -((1 - θL) * alg.μ * (tr.radius k) ^ 2) ≤
        (1 - tr.theta (k + 1)) * (alg.h (tr.nTilde k) - alg.h (tr.trialSample k).card) := by
    have h1θ_pos : 0 < 1 - tr.theta (k + 1) := sub_pos.2 hθ1_lt
    rcases le_or_gt (tr.trialSample k).card (tr.nTilde k) with hle | hgt
    · have hhn : 0 ≤ alg.h (tr.trialSample k).card - alg.h (tr.nTilde k) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self]
        · have hnT_le := (htr.sample_card_le_nTilde k).2
          linarith [hw.h_measure.strictAntiOn
            ⟨htr.trialSample_card_pos k, le_trans hle hnT_le⟩
            ⟨le_trans (htr.trialSample_card_pos k) hle, hnT_le⟩ hlt]
      have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 - tr.theta (k + 1) ≤ 1 - θL) hhn
      have h2 := mul_le_mul_of_nonneg_left (htr.step2_slack hw k) (sub_pos.2 hθL_lt).le
      linarith
    · have hnT := htr.sample_card_le_nTilde k
      have hanti := hw.h_measure.strictAntiOn
        ⟨le_trans (htr.sample_card_pos hw k) hnT.1, hnT.2⟩
        ⟨htr.trialSample_card_pos k, IsSIRTRTrajectory.trialSample_card_le tr k⟩ hgt
      have h1 := mul_nonneg h1θ_pos.le (by linarith :
        0 ≤ alg.h (tr.nTilde k) - alg.h (tr.trialSample k).card)
      have h2 := mul_nonneg (mul_nonneg (sub_pos.2 hθL_lt).le hw.μ_pos.le) (sq_nonneg (tr.radius k))
      linarith
  have hquad_nonneg :
      0 ≤ alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow * (tr.radius k * ‖tr.grad k‖) /
            (alg.ΔMax * gMax) -
          (alg.θ₀ * (2 * ν + L) + (1 - θL) * alg.μ) * (tr.radius k) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrad_η₃ hΔ_pos.le
    have hrew : tr.radius k * (tr.radius k * η₃) =
        ((tr.radius k) ^ 2 * (alg.ΔMax * gMax * (alg.θ₀ * (2 * ν + L) + (1 - θL) * alg.μ))) /
          (alg.η * (1 - alg.η) * (1 - alg.r) * alg.hLow) := by
      simp only [η₃, eta3_def]; ring
    rw [hrew, div_le_iff₀ hconst_pos] at hmul
    rw [sub_nonneg, le_div_iff₀ hΔg_pos]
    linarith
  exact (htr.succ_iff k).2 ⟨by linarith, hrad_η₂⟩

/-- Sufficient-decrease acceptance on `ℐ₂` when iteration `k` is true (`Lemma 3.10(ii)`,
``, `(3.42)` ``). -/
theorem succ_of_mem_idxI2_isTrueIter_le {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {L_comp : Fin N → ℝ} {ν : ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hc : HasComponentLipschitzGrad alg.φ L_comp)
    (hν : 0 ≤ ν) (hpos : 0 < 2 * ν + halfMaxLip L_comp)
    (hk : k ∈ idxI2 tr) (htrue : isTrueIter alg tr ν k)
    (hrad : tr.radius k ≤
      min ((1 - alg.η) * ‖tr.grad k‖ / (2 * ν + halfMaxLip L_comp)) (‖tr.grad k‖ / alg.η₂)) :
    tr.succ k = true := by
  have hNk := sample_card_eq_N_of_mem_idxI2 hw htr hk
  have hnT := nTilde_eq_N_of_mem_idxI2 hw htr hk
  have hNt := trialSample_card_eq_N_of_mem_idxI2 hw htr hk
  have hrad_lip := (le_div_iff₀ hpos).1 (hrad.trans (min_le_left _ _))
  have hrad_η₂ : alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ := by
    rw [mul_comm]; exact (le_div_iff₀ hw.η₂_pos).1 (hrad.trans (min_le_right _ _))
  have hpred_eq :
      predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
          (tr.grad k) (tr.radius k) (tr.theta (k + 1)) =
        tr.theta (k + 1) * (tr.radius k * ‖tr.grad k‖) := by
    rw [predRed_def, hNk, hnT, sub_self, mul_zero, add_zero,
      sample_eq_univ_of_card_eq hNk, trialSample_eq_univ_of_card_eq hNt,
      linearModel_apply, inner_grad_trStep]
    ring
  have hdiff0 : alg.h (tr.nTilde k) - alg.h (tr.trialSample k).card = 0 := by
    rw [hnT, hNt, sub_self]
  have heq := aredRed_sub_eta_predRed_eq alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k)
    (tr.nTilde k) (tr.grad k) (tr.radius k) (tr.theta (k + 1)) alg.η
  rw [hdiff0, mul_zero, add_zero] at heq
  have hmod := modelestimate_of_isTrueIter hw htr hc hν htrue
  have hneg_mod := (neg_le_neg hmod).trans (neg_abs_le _)
  have hsq_le : (2 * ν + halfMaxLip L_comp) * (tr.radius k) ^ 2 ≤
      (1 - alg.η) * (tr.radius k * ‖tr.grad k‖) := by
    have := mul_le_mul_of_nonneg_left hrad_lip (htr.radius_pos hw k).le; linarith
  have hθ1_pos : 0 < tr.theta (k + 1) := (theta_pos_and_le_theta0 hw htr (k + 1)).1
  have hmul_nonneg := mul_nonneg hθ1_pos.le (by linarith :
    0 ≤ (1 - alg.η) * (tr.radius k * ‖tr.grad k‖) +
      (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
        (trStep (tr.radius k) (tr.grad k)) -
        subsampleObj alg.φ (tr.trialSample k) (tr.x k + trStep (tr.radius k) (tr.grad k))))
  have hdiff_nonneg :
      0 ≤ aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
          (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) -
        alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
          (tr.grad k) (tr.radius k) (tr.theta (k + 1)) := by
    rw [heq, hpred_eq]
    have hmul_eq :
        (1 - alg.η) * (tr.theta (k + 1) * (tr.radius k * ‖tr.grad k‖)) +
            tr.theta (k + 1) *
              (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
                (trStep (tr.radius k) (tr.grad k)) -
                subsampleObj alg.φ (tr.trialSample k)
                  (tr.x k + trStep (tr.radius k) (tr.grad k))) =
          tr.theta (k + 1) * ((1 - alg.η) * (tr.radius k * ‖tr.grad k‖) +
            (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k)) (tr.grad k)
              (trStep (tr.radius k) (tr.grad k)) -
              subsampleObj alg.φ (tr.trialSample k)
                (tr.x k + trStep (tr.radius k) (tr.grad k)))) := by ring
    linarith
  exact (htr.succ_iff k).2 ⟨by linarith, hrad_η₂⟩

/-- Unified acceptance on true iterations below `deltaDagger` (sharp `≤` version used in
`Lemma 3.12(ii)`, `L1058`). -/
theorem succ_of_isTrueIter_le_deltaDagger {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {Ω : Set E} {fLow fUp hHigh gMax ε ν : ℝ}
    {L_comp : Fin N → ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax)
    (hε : 0 < ε) (hν : 0 < ν) (hgrad : ε < ‖gradient (fullObj alg.φ) (tr.x k)‖)
    (htrue : isTrueIter alg tr ν k)
    (hrad : tr.radius k ≤ deltaDagger ε ν alg.η₂
      (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
        alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp)) :
    tr.succ k = true := by
  set θL := thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp)
  set L := halfMaxLip L_comp
  set η₃ := eta3 alg.ΔMax gMax alg.θ₀ θL alg.η alg.r alg.hLow alg.μ ν L
  obtain ⟨_, _, hη₃_pos⟩ := eta3_aux_pos (fLow := fLow) (fUp := fUp) hw hhHigh hc hg hν.le
  have hL_nonneg : 0 ≤ L := halfMaxLip_nonneg hc
  rw [← div_xiMin_eq_deltaDagger hε.le hν hw.η₂_pos hη₃_pos hw.η_lt_one hL_nonneg] at hrad
  set M : ℝ := xiMin ν alg.η₂ η₃ alg.η L
  have hradM : tr.radius k * M ≤ ε := (le_div_iff₀ (xiMin_pos hν)).1 hrad
  have hΔ_nonneg : 0 ≤ tr.radius k := (htr.radius_pos hw k).le
  have hbound : ∀ (c : ℝ), c ≤ xiMin ν alg.η₂ η₃ alg.η L → c * tr.radius k ≤ ε := fun c hle ↦
    (mul_le_mul_of_nonneg_right hle hΔ_nonneg).trans (by linarith)
  have h1 := hbound (2 * ν) (by rw [xiMin_def]; exact le_max_left _ _)
  have h2 := hbound (2 * alg.η₂)
    (by rw [xiMin_def]; exact (le_max_left _ _).trans (le_max_right _ _))
  have h3 := hbound (2 * η₃) (by
    rw [xiMin_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h4 := hbound (2 * (2 * ν + L) / (1 - alg.η)) (by
    rw [xiMin_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hdiff_le : ‖gradient (fullObj alg.φ) (tr.x k) - tr.grad k‖ ≤ ε / 2 :=
    htrue.1.trans (by linarith)
  have hg_ge : ε / 2 ≤ ‖tr.grad k‖ := by
    linarith [norm_sub_norm_le (gradient (fullObj alg.φ) (tr.x k)) (tr.grad k)]
  have hdiv_η₂ : tr.radius k ≤ ‖tr.grad k‖ / alg.η₂ := (le_div_iff₀ hw.η₂_pos).2 (by linarith)
  have hdiv_η₃ : tr.radius k ≤ ‖tr.grad k‖ / η₃ := (le_div_iff₀ hη₃_pos).2 (by linarith)
  have hpos_lip : 0 < 2 * ν + L := by linarith
  have hdiv_lip : tr.radius k ≤ (1 - alg.η) * ‖tr.grad k‖ / (2 * ν + L) := by
    rw [le_div_iff₀ hpos_lip]
    have h4' : (2 * (2 * ν + L) * tr.radius k) / (1 - alg.η) ≤ ε := by
      have hrew : (2 * (2 * ν + L) / (1 - alg.η)) * tr.radius k =
          (2 * (2 * ν + L) * tr.radius k) / (1 - alg.η) := by ring
      rwa [← hrew]
    rw [div_le_iff₀ (sub_pos.2 hw.η_lt_one)] at h4'
    have h1η := mul_le_mul_of_nonneg_left hg_ge (sub_pos.2 hw.η_lt_one).le
    linarith
  rcases mem_idxI1_or_idxI2 htr k with hk1 | hk2
  · exact succ_of_mem_idxI1_isTrueIter_le hw htr hb hhHigh hc hg hν.le hk1 htrue
      (le_min hdiv_η₃ hdiv_η₂)
  · exact succ_of_mem_idxI2_isTrueIter_le hw htr hc hν.le hpos_lip hk2 htrue
      (le_min hdiv_lip hdiv_η₂)

/-- `Lemma 3.11` (``, `(3.49)` ``, `L989–1005`): if `ε < ‖∇f_N(x_k)‖`,
iteration `k` is true, and `δ_k < δ†`, then iteration `k` is successful. -/
theorem succ_of_isTrueIter_lt_deltaDagger {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {Ω : Set E} {fLow fUp hHigh gMax ε ν : ℝ}
    {L_comp : Fin N → ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax)
    (hε : 0 < ε) (hν : 0 < ν) (hgrad : ε < ‖gradient (fullObj alg.φ) (tr.x k)‖)
    (htrue : isTrueIter alg tr ν k)
    (hrad : tr.radius k < deltaDagger ε ν alg.η₂
      (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
        alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp)) :
    tr.succ k = true :=
  succ_of_isTrueIter_le_deltaDagger hw htr hb hhHigh hc hg hε hν hgrad htrue hrad.le

end AcceptanceThresholds

/-! ### Grid quantization and deterministic radius-lattice bounds (`Lemma 3.12(i)–(ii)`) -/

section RealGrid

/-- Strict grid quantization (`L1019`, `L1047–1050`): whenever `ε / M < Δ₀` with `1 < γ`,
there exist `ξ ≥ M` and `jε < 0` such that `ε / ξ = γ ^ jε * Δ₀`. -/
theorem exists_xi_pow_delta_epsilon_lt {ε Δ₀ γ M : ℝ}
    (hε : 0 < ε) (hΔ₀ : 0 < Δ₀) (hγ : 1 < γ) (hM : 0 < M) (hlt : ε / M < Δ₀) :
    ∃ (ξ : ℝ) (jε : ℤ), M ≤ ξ ∧ jε < 0 ∧ ε / ξ = γ ^ jε * Δ₀ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M * Δ₀ / ε) hγ
  have h1lt : 1 < M * Δ₀ / ε := by
    rw [one_lt_div hε, mul_comm]; exact (div_lt_iff₀ hM).1 hlt
  have hγn_gt : 1 < γ ^ n := h1lt.trans hn
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hγn_gt
    · exact hpos
  refine ⟨(ε / Δ₀) * γ ^ n, -(n : ℤ), ?_, neg_lt_zero.2 (Int.natCast_pos.2 hn_pos), ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hn.le (div_pos hε hΔ₀).le
    have hEq : (ε / Δ₀) * (M * Δ₀ / ε) = M := by field_simp [hε.ne', hΔ₀.ne']
    rwa [hEq] at hmul
  · have hγn : γ ^ n ≠ 0 := (pow_pos (zero_lt_one.trans hγ) n).ne'
    rw [zpow_neg, zpow_natCast]
    field_simp [hε.ne', hΔ₀.ne', hγn]

/-- Grid quantization (`L1047–1050`): whenever `ε / M ≤ Δ₀` with `1 < γ`, there exist `ξ ≥ M`
and `jε ≤ 0` such that `ε / ξ = γ ^ jε * Δ₀`. -/
theorem exists_xi_pow_delta_epsilon {ε Δ₀ γ M : ℝ}
    (hε : 0 < ε) (hΔ₀ : 0 < Δ₀) (hγ : 1 < γ) (hM : 0 < M) (hle : ε / M ≤ Δ₀) :
    ∃ (ξ : ℝ) (jε : ℤ), M ≤ ξ ∧ jε ≤ 0 ∧ ε / ξ = γ ^ jε * Δ₀ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨M, 0, le_rfl, le_rfl, by simpa only [zpow_zero, one_mul] using heq⟩
  · obtain ⟨ξ, jε, hξ, hjε, hEq⟩ := exists_xi_pow_delta_epsilon_lt hε hΔ₀ hγ hM hlt
    exact ⟨ξ, jε, hξ, hjε.le, hEq⟩

private lemma zpow_eq_exp_log_mul {γ : ℝ} (hγ : 0 < γ) (i : ℤ) :
    γ ^ i = Real.exp (Real.log γ * (i : ℝ)) := by
  rw [← Real.rpow_intCast γ i, Real.rpow_def_of_pos hγ]

end RealGrid

section RadiusLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma radius_eq_zpow_mul_Δ₀ {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {jMax : ℤ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (k : ℕ) :
    ∃ m : ℤ, tr.radius k = alg.γ ^ m * alg.Δ₀ := by
  induction k with
  | zero => exact ⟨0, by rw [htr.radius_zero, zpow_zero, one_mul]⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    have hγ : alg.γ ≠ 0 := hw.γ_pos.ne'
    cases hs : tr.succ k
    · exact ⟨m - 1, by
        rw [(htr.step5_unsucc hs).2.2, hm, div_eq_mul_inv, mul_right_comm, ← zpow_sub_one₀ hγ]⟩
    · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply, hm, hMax,
        show alg.γ * (alg.γ ^ m * alg.Δ₀) = alg.γ ^ (m + 1) * alg.Δ₀ by
          rw [← mul_assoc, mul_comm alg.γ (alg.γ ^ m), ← zpow_add_one₀ hγ]]
      rcases le_total (m + 1) jMax with hle | hge
      · exact ⟨m + 1, min_eq_left
          (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hw.one_lt_γ.le hle) hw.Δ₀_pos.le)⟩
      · exact ⟨jMax, min_eq_right
          (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hw.one_lt_γ.le hge) hw.Δ₀_pos.le)⟩

/-- Radius lattice membership (`L1051`): every trust-region radius `δ_k` is an integer power of
`γ` times `δ_ε`. -/
theorem radius_eq_zpow_mul {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {jMax jε : ℤ} {δε : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hδε : δε = alg.γ ^ jε * alg.Δ₀) (k : ℕ) :
    ∃ i : ℤ, tr.radius k = alg.γ ^ i * δε := by
  obtain ⟨m, hm⟩ := radius_eq_zpow_mul_Δ₀ hw htr hMax k
  exact ⟨m - jε, by rw [hm, hδε, ← mul_assoc, ← zpow_add₀ hw.γ_pos.ne', sub_add_cancel]⟩

/-- Exponential-logarithmic form of `radius_eq_zpow_mul`: `δ_k = δ_ε * exp (log γ * i)`. -/
theorem radius_eq_mul_exp_log {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {jMax jε : ℤ} {δε : ℝ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hδε : δε = alg.γ ^ jε * alg.Δ₀) (k : ℕ) :
    ∃ i : ℤ, tr.radius k = δε * Real.exp (Real.log alg.γ * (i : ℝ)) := by
  obtain ⟨i, hi⟩ := radius_eq_zpow_mul hw htr hMax hδε k
  exact ⟨i, by rw [hi, mul_comm, zpow_eq_exp_log_mul hw.γ_pos i]⟩

/-- Uniform radius upper bound in logarithmic-exponential form (`Lemma 3.12(i)`, `L1025, L1043`):
`δ_k ≤ δ_0 * exp (log γ * j_max)`. -/
theorem radius_le_exp_log_mul {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {jMax : ℤ} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (k : ℕ) :
    tr.radius k ≤ alg.Δ₀ * Real.exp (Real.log alg.γ * (jMax : ℝ)) := by
  have hle := htr.radius_le_ΔMax hw k
  rwa [hMax, mul_comm, zpow_eq_exp_log_mul hw.γ_pos jMax] at hle

/-- Lattice preservation above `δ_ε` (`L1057`): if `δ_k = γ^i δ_ε > δ_ε`, then `δ_{k+1} ≥ δ_ε`. -/
theorem radius_succ_ge_of_gt_delta_epsilon {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {i : ℤ} {δε : ℝ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hi : tr.radius k = alg.γ ^ i * δε) (hgt : δε < tr.radius k) :
    δε ≤ tr.radius (k + 1) := by
  have hδε_pos : 0 < δε :=
    pos_of_mul_pos_right (hi ▸ htr.radius_pos hw k) (zpow_pos hw.γ_pos i).le
  have h1lt : 1 < alg.γ ^ i := (lt_mul_iff_one_lt_left hδε_pos).1 (hi ▸ hgt)
  have hi_pos : 0 < i := by
    by_contra hle
    have hle1 : alg.γ ^ i ≤ 1 := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ hw.one_lt_γ.le (not_lt.1 hle)
    linarith
  have hi_ge1 : (1 : ℤ) ≤ i := hi_pos
  have hγ_le : alg.γ ≤ alg.γ ^ i := by
    simpa only [zpow_one] using zpow_le_zpow_right₀ hw.one_lt_γ.le hi_ge1
  have hstep : alg.γ * δε ≤ tr.radius k := by
    rw [hi]; exact mul_le_mul_of_nonneg_right hγ_le hδε_pos.le
  cases hs : tr.succ k
  · rw [(htr.step5_unsucc hs).2.2, le_div_iff₀ hw.γ_pos, mul_comm]; exact hstep
  · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
    refine le_min ?_ (hgt.le.trans (htr.radius_le_ΔMax hw k))
    calc δε ≤ alg.γ * δε := le_mul_of_one_le_left hδε_pos.le hw.one_lt_γ.le
      _ ≤ alg.γ * tr.radius k := mul_le_mul_of_nonneg_left hgt.le hw.γ_pos.le

private lemma radius_div_γ_le_radius_succ {N : ℕ} {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    alg.γ⁻¹ * tr.radius k ≤ tr.radius (k + 1) := by
  have hrad0 := htr.radius_pos hw k
  rw [← div_eq_inv_mul]
  cases hs : tr.succ k
  · rw [(htr.step5_unsucc hs).2.2]
  · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
    exact le_min ((div_le_self hrad0.le hw.one_lt_γ.le).trans
      (le_mul_of_one_le_left hrad0.le hw.one_lt_γ.le))
      ((div_le_self hrad0.le hw.one_lt_γ.le).trans (htr.radius_le_ΔMax hw k))

/-- Deterministic branching inequality `(3.56)` (``, `L1054–1058`) for
`Lemma 3.12(ii)` on iterations before reaching `ε`-stationarity (`‖∇f_N(x_k)‖ > ε`). -/
theorem radius_succ_ge_branch {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {Ω : Set E} {fLow fUp hHigh gMax ε ν δε : ℝ}
    {L_comp : Fin N → ℝ} {jMax jε : ℤ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax)
    (hε : 0 < ε) (hν : 0 < ν) (hgrad : ε < ‖gradient (fullObj alg.φ) (tr.x k)‖)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hδε : δε = alg.γ ^ jε * alg.Δ₀)
    (hδε_le : δε ≤ deltaDagger ε ν alg.η₂
      (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
        alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp)) :
    min δε
      (@ite ℝ (isTrueIter alg tr ν k) (Classical.propDecidable _)
        (min alg.ΔMax (alg.γ * tr.radius k)) (alg.γ⁻¹ * tr.radius k)) ≤ tr.radius (k + 1) := by
  rcases lt_or_ge δε (tr.radius k) with hgt | hle
  · obtain ⟨i, hi⟩ := radius_eq_zpow_mul hw htr hMax hδε k
    exact (min_le_left _ _).trans (radius_succ_ge_of_gt_delta_epsilon hw htr hi hgt)
  · split_ifs with htrue
    · have hsucc := succ_of_isTrueIter_le_deltaDagger hw htr hb hhHigh hc hg hε hν hgrad htrue
        (hle.trans hδε_le)
      rw [(htr.step5_succ hsucc).2.2, nextRadiusSucc_apply, min_comm alg.ΔMax (alg.γ * tr.radius k)]
      exact min_le_right _ _
    · exact (min_le_right _ _).trans (radius_div_γ_le_radius_succ hw htr k)

/-- Deterministic submartingale walk inequality `(3.52)` (``, `L1028, L1054–1058`):
when `‖∇f_N(x_k)‖ > ε`, `δ_ε = γ^{j_ε} δ_0 ≤ δ†` (`j_ε ≤ 0`), and `δ_max = γ^{j_max} δ_0`
(`0 ≤ j_max`), letting `w = 1` on true iterations and `w = -1` otherwise gives
`min (δ_k * exp (log γ * w)) δ_ε ≤ δ_{k+1}`. -/
theorem radius_succ_ge_min_walk {N : ℕ} [NeZero N] {alg : SIRTRAlgorithm E N}
    {tr : SIRTRTrajectory E N} {Ω : Set E} {fLow fUp hHigh gMax ε ν δε : ℝ}
    {L_comp : Fin N → ℝ} {jMax jε : ℤ} {k : ℕ}
    (hw : alg.WellPosed) (htr : IsSIRTRTrajectory alg tr)
    (hb : HasSubsampledBounded alg.φ tr.x Ω fLow fUp)
    (hhHigh : ∀ M, 0 < M → M ≤ N → alg.h M ≤ hHigh)
    (hc : HasComponentLipschitzGrad alg.φ L_comp) (hg : HasBoundedGradNorm tr gMax)
    (hε : 0 < ε) (hν : 0 < ν) (hgrad : ε < ‖gradient (fullObj alg.φ) (tr.x k)‖)
    (hMax : alg.ΔMax = alg.γ ^ jMax * alg.Δ₀) (hjMax : 0 ≤ jMax)
    (hδε : δε = alg.γ ^ jε * alg.Δ₀) (hjε : jε ≤ 0)
    (hδε_le : δε ≤ deltaDagger ε ν alg.η₂
      (eta3 alg.ΔMax gMax alg.θ₀ (thetaLow alg.θ₀ alg.η alg.r alg.hLow hHigh (kappaPhi fLow fUp))
        alg.η alg.r alg.hLow alg.μ ν (halfMaxLip L_comp))
      alg.η (halfMaxLip L_comp)) :
    min (tr.radius k * Real.exp (Real.log alg.γ *
        (@ite ℝ (isTrueIter alg tr ν k) (Classical.propDecidable _) (1 : ℝ) (-1))))
        δε ≤
      tr.radius (k + 1) := by
  have hbranch := radius_succ_ge_branch hw htr hb hhHigh hc hg hε hν hgrad hMax hδε hδε_le
  have hδε_le_ΔMax : δε ≤ alg.ΔMax := by
    rw [hδε, hMax]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ hw.one_lt_γ.le (hjε.trans hjMax)) hw.Δ₀_pos.le
  refine le_trans ?_ hbranch
  by_cases htrue : isTrueIter alg tr ν k
  · simp only [htrue, ↓reduceIte, mul_one, Real.exp_log hw.γ_pos]
    rw [mul_comm (tr.radius k) alg.γ]
    exact le_min (min_le_right _ _)
      (le_min ((min_le_right _ _).trans hδε_le_ΔMax) (min_le_left _ _))
  · simp only [htrue, ↓reduceIte, mul_neg, mul_one, Real.exp_neg, Real.exp_log hw.γ_pos]
    rw [mul_comm (tr.radius k) alg.γ⁻¹, min_comm]

end RadiusLattice

end

end Papers.arxiv_2107_03129
