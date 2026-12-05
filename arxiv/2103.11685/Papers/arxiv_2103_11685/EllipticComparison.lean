module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.ProjectivePhase

import PaperLib.Analysis.ODE.Sturm

/-!
# Riccati Comparison, Repaired Elliptic Cross-Bounds, and Blow-Up Criterion

This module formalizes the Riccati and projective $\lambda$-comparison lemmas, the ordering
$T_+(1, \nu, u_0) \le T_-(K_-, \nu, u_0)$ of elliptic pole times, the repaired cross-bound
version of `\eqref{theta_pm}` ($u_- + \lambda_+ \le Q_c^{-1} \le u_+ + \lambda_-$), and the
repaired cross-bound finite-time blow-up criterion replacing Proposition 2.2
for Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic
model of cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.riccati_le_of_le`, `Papers.arxiv_2103_11685.lambda_le_of_u_le`:
  differential comparison principles for $u' = u^2 + \nu u + k$ and $\lambda' = \lambda u +
  \nu \lambda$.
* `Papers.arxiv_2103_11685.ellipticBlowupAngleTime_le_of_le`: monotonicity
  $T(K, \nu, u_0) \le T(K_-, \nu, u_0)$ for $\nu^2 / 4 < K_- \le K$.
* `Papers.arxiv_2103_11685.repaired_theta_pm_bounds`: repaired elliptic cross-bounds
  $u_-(\theta) + \lambda_+(\theta) \le Q_c(\rho_0, \theta)^{-1} \le u_+(\theta) +
  \lambda_-(\theta)$ on $[0, T]$.
* `Papers.arxiv_2103_11685.first_revolution_blowup_of_cross_bound`: cross-bound finite-time
  blow-up criterion on the first half-turn whenever $u_-(\theta_0) + \lambda_+(\theta_0) > 0$.

## Source correspondence

* Section 3.1 (elliptic regime $0 \le \nu < 2\sqrt{K_-}$):
  - Repaired `\eqref{theta_pm}` -> `Papers.arxiv_2103_11685.repaired_theta_pm_bounds`
  - Repaired Proposition 2.2 ->
    `Papers.arxiv_2103_11685.first_revolution_blowup_of_cross_bound`

## Formalization Notes

See `Papers.arxiv_2103_11685.FirstRevolutionCounterexamples` for counterexamples to the diagonal
printed inequalities `\eqref{theta_pm}` (because $\lambda_0 < 0$ reverses the monotonicity of
$\lambda$) and `Papers.arxiv_2103_11685.BlowupCriterionCounterexamples` for counterexamples to
literal Proposition 2.2 (`\label{utv2.2}`, `\eqref{cond_bl}`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Riccati and projective $\lambda$-comparison lemmas -/

/-- Riccati comparison principle: if $u' = u^2 + \nu u + k_1$ and $v' = v^2 + \nu v + k_2$ on
$[0, b]$ with $u(0) \le v(0)$ and $k_1 \le k_2$, then $u \le v$ on $[0, b]$. -/
theorem riccati_le_of_le {u v k₁ k₂ : ℝ → ℝ} {ν b : ℝ} (_hb : 0 ≤ b)
    (hu_cont : ContinuousOn u (Icc 0 b)) (hv_cont : ContinuousOn v (Icc 0 b))
    (hu_der : ∀ s ∈ Icc 0 b, HasDerivAt u (u s ^ 2 + ν * u s + k₁ s) s)
    (hv_der : ∀ s ∈ Icc 0 b, HasDerivAt v (v s ^ 2 + ν * v s + k₂ s) s)
    (h0 : u 0 ≤ v 0) (hk : ∀ s ∈ Icc 0 b, k₁ s ≤ k₂ s) :
    ∀ s ∈ Icc 0 b, u s ≤ v s := by
  intro θ hθ
  by_contra hlt
  push Not at hlt
  let d : ℝ → ℝ := fun s ↦ u s - v s
  have hd_cont : ContinuousOn d (Icc 0 θ) :=
    (hu_cont.sub hv_cont).mono (Icc_subset_Icc_right hθ.2)
  let S : Set ℝ := {s ∈ Icc 0 θ | d s ≤ 0}
  let a : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, hθ.1⟩, sub_nonpos.2 h0⟩⟩
  have hS_bdd : BddAbove S := ⟨θ, fun _ hs ↦ hs.1.2⟩
  have ha_mem : a ∈ S := by
    refine IsClosed.csSup_mem ?_ hS_ne hS_bdd
    have heq : S = (Icc 0 θ) ∩ d ⁻¹' Iic 0 := by ext x; simp [S]
    rw [heq]
    exact hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ha_le : a ≤ θ := ha_mem.1.2
  have ha_lt : a < θ := lt_of_le_of_ne ha_le fun heq ↦ by linarith [ha_mem.2, heq ▸ hlt]
  have hd_pos : ∀ s ∈ Ioc a θ, 0 < d s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩).not_gt hs.1
  have hbdd : ∃ M : ℝ, ∀ s ∈ Icc a θ, |u s + v s + ν| ≤ M := by
    obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 ha_lt.le⟩
      ((continuous_abs.comp_continuousOn ((hu_cont.add hv_cont).add continuousOn_const)).mono
        (Icc_subset_Icc ha_mem.1.1 hθ.2))
    exact ⟨|u s₀ + v s₀ + ν|, fun s hs ↦ hs₀ hs⟩
  obtain ⟨M, hM⟩ := hbdd
  let w : ℝ → ℝ := fun s ↦ d s * Real.exp (-M * s)
  have hw_der : ∀ s ∈ Icc a θ, HasDerivAt w
      (((u s + v s + ν - M) * d s + (k₁ s - k₂ s)) * Real.exp (-M * s)) s := fun s hs ↦ by
    have hs0 : s ∈ Icc 0 b := ⟨ha_mem.1.1.trans hs.1, hs.2.trans hθ.2⟩
    have hd' : HasDerivAt d ((u s + v s + ν) * d s + (k₁ s - k₂ s)) s :=
      ((hu_der s hs0).sub (hv_der s hs0)).congr_deriv (by dsimp [d]; ring)
    have hexp : HasDerivAt (fun t ↦ Real.exp (-M * t)) (-M * Real.exp (-M * s)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-M)).exp.congr_deriv (by simp [mul_comm])
    exact (hd'.mul hexp).congr_deriv (by ring)
  have hanti : AntitoneOn w (Icc a θ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a θ)
      (fun s hs ↦ (hw_der s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hw_der s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_icc := interior_subset hs
    rw [interior_Icc] at hs
    rw [(hw_der s hs_icc).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hd_s : 0 ≤ d s := (hd_pos s ⟨hs.1, hs.2.le⟩).le
    have hcoeff : u s + v s + ν - M ≤ 0 := by linarith [(abs_le.1 (hM s hs_icc)).2]
    have hk_s : k₁ s - k₂ s ≤ 0 :=
      sub_nonpos.2 (hk s ⟨ha_mem.1.1.trans hs_icc.1, hs_icc.2.trans hθ.2⟩)
    linarith [mul_nonpos_of_nonpos_of_nonneg hcoeff hd_s]
  have hw_le := hanti (left_mem_Icc.2 ha_lt.le) (right_mem_Icc.2 ha_lt.le) ha_lt.le
  have hwa : w a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_mem.2 (Real.exp_pos _).le
  have hwθ : 0 < w θ := mul_pos (hd_pos θ ⟨ha_lt, le_rfl⟩) (Real.exp_pos _)
  linarith

/-- Reversed monotonicity of negative $\lambda$: if $\lambda_i' = \lambda_i u_i + \nu \lambda_i$
with $\lambda_i < 0$ on $[0, b]$, $\lambda_1(0) = \lambda_2(0)$, and $u_1 \le u_2$, then
$\lambda_2 \le \lambda_1$ on $[0, b]$. -/
theorem lambda_le_of_u_le {lam₁ lam₂ u₁ u₂ : ℝ → ℝ} {ν b : ℝ} (hb : 0 ≤ b)
    (hlam₁_neg : ∀ s ∈ Icc 0 b, lam₁ s < 0) (hlam₂_neg : ∀ s ∈ Icc 0 b, lam₂ s < 0)
    (hlam₁_der : ∀ s ∈ Icc 0 b, HasDerivAt lam₁ (lam₁ s * u₁ s + ν * lam₁ s) s)
    (hlam₂_der : ∀ s ∈ Icc 0 b, HasDerivAt lam₂ (lam₂ s * u₂ s + ν * lam₂ s) s)
    (h0 : lam₁ 0 = lam₂ 0) (hu : ∀ s ∈ Icc 0 b, u₁ s ≤ u₂ s) :
    ∀ s ∈ Icc 0 b, lam₂ s ≤ lam₁ s := by
  let q : ℝ → ℝ := fun s ↦ lam₂ s / lam₁ s
  have hq_pos : ∀ s ∈ Icc 0 b, 0 < q s := fun s hs ↦
    div_pos_of_neg_of_neg (hlam₂_neg s hs) (hlam₁_neg s hs)
  have hq_der : ∀ s ∈ Icc 0 b, HasDerivAt q ((u₂ s - u₁ s) * q s) s := fun s hs ↦ by
    have hne : lam₁ s ≠ 0 := (hlam₁_neg s hs).ne
    refine ((hlam₂_der s hs).div (hlam₁_der s hs) hne).congr_deriv ?_
    dsimp [q]
    field_simp [hne]
    ring
  have hmono : MonotoneOn q (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun s hs ↦ (hq_der s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hq_der s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_icc := interior_subset hs
    rw [(hq_der s hs_icc).deriv]
    exact mul_nonneg (sub_nonneg.2 (hu s hs_icc)) (hq_pos s hs_icc).le
  intro θ hθ
  have hq_ge : 1 ≤ q θ := by
    have h1 := hmono (left_mem_Icc.2 hb) hθ hθ.1
    have hq0 : q 0 = 1 := by
      dsimp [q]; rw [h0, div_self (hlam₂_neg 0 (left_mem_Icc.2 hb)).ne]
    linarith
  have hmul := mul_le_mul_of_nonpos_left hq_ge (hlam₁_neg θ hθ).le
  have hq_def : lam₁ θ * q θ = lam₂ θ := mul_div_cancel₀ _ (hlam₁_neg θ hθ).ne
  linarith

/-! ### Repaired elliptic cross-bounds (`\eqref{theta_pm}`) -/

/-- Ordering of blow-up angle times: $T(K, \nu, u_0) \le T(K_-, \nu, u_0)$ whenever
$\nu^2 / 4 < K_- \le K$. -/
theorem ellipticBlowupAngleTime_le_of_le {Km K ν : ℝ} (hKm : ν ^ 2 / 4 < Km) (hKmK : Km ≤ K)
    (u₀ : ℝ) :
    ellipticBlowupAngleTime K ν u₀ ≤ ellipticBlowupAngleTime Km ν u₀ := by
  by_contra hlt
  push Not at hlt
  let T₁ := ellipticBlowupAngleTime Km ν u₀
  have hT₁_pos : 0 < T₁ := ellipticBlowupAngleTime_pos hKm u₀
  have hK : ν ^ 2 / 4 < K := lt_of_lt_of_le hKm hKmK
  have h_le : ∀ θ ∈ Ico 0 T₁, ellipticU Km ν u₀ θ ≤ ellipticU K ν u₀ θ := fun θ hθ ↦ by
    refine riccati_le_of_le hθ.1
      (fun s hs ↦ (hasDerivAt_ellipticU hKm u₀ s
        (cos_ellipticAngle_pos_of_mem_Ico hKm u₀ s
          ⟨hs.1, hs.2.trans_lt hθ.2⟩).ne').continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_ellipticU hK u₀ s
        (cos_ellipticAngle_pos_of_mem_Ico hK u₀ s
          ⟨hs.1, (hs.2.trans_lt hθ.2).trans hlt⟩).ne').continuousAt.continuousWithinAt)
      (fun s hs ↦ hasDerivAt_ellipticU hKm u₀ s
        (cos_ellipticAngle_pos_of_mem_Ico hKm u₀ s ⟨hs.1, hs.2.trans_lt hθ.2⟩).ne')
      (fun s hs ↦ hasDerivAt_ellipticU hK u₀ s
        (cos_ellipticAngle_pos_of_mem_Ico hK u₀ s
          ⟨hs.1, (hs.2.trans_lt hθ.2).trans hlt⟩).ne')
      (by rw [ellipticU_zero hKm, ellipticU_zero hK]) (fun _ _ ↦ hKmK) θ ⟨hθ.1, le_rfl⟩
  have hup_bdd : ContinuousOn (ellipticU K ν u₀) (Icc 0 T₁) := fun s hs ↦
    (hasDerivAt_ellipticU hK u₀ s
      (cos_ellipticAngle_pos_of_mem_Ico hK u₀ s
        ⟨hs.1, hs.2.trans_lt hlt⟩).ne').continuousAt.continuousWithinAt
  obtain ⟨smax, -, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT₁_pos.le⟩ hup_bdd
  let B := ellipticU K ν u₀ smax
  have hω_pos : 0 < ellipticFreq Km ν := ellipticFreq_pos hKm
  have hcos_at_T1 : Real.cos (ellipticAngle Km ν u₀ T₁) = 0 := by
    rw [ellipticAngle_at_blowupTime hKm]; exact Real.cos_pi_div_two
  have hsin_at_T1 : Real.sin (ellipticAngle Km ν u₀ T₁) = 1 := by
    rw [ellipticAngle_at_blowupTime hKm]; exact Real.sin_pi_div_two
  have hcont_ang : Continuous (ellipticAngle Km ν u₀) := by
    rw [ellipticAngle_def]
    exact (continuous_const.mul continuous_id).add continuous_const
  have htend : Tendsto (ellipticU Km ν u₀) (𝓝[<] T₁) atTop := by
    have hfun : ellipticU Km ν u₀ = fun t ↦
        -(ν / 2) + ellipticFreq Km ν *
          (Real.sin (ellipticAngle Km ν u₀ t) * (Real.cos (ellipticAngle Km ν u₀ t))⁻¹) :=
      funext fun t ↦ by rw [ellipticU_apply, Real.tan_eq_sin_div_cos, div_eq_mul_inv (Real.sin _)]
    rw [hfun]
    have hsin_t : Tendsto (fun t ↦ Real.sin (ellipticAngle Km ν u₀ t)) (𝓝[<] T₁) (𝓝 1) := by
      rw [← hsin_at_T1]
      exact (Real.continuous_sin.comp hcont_ang).continuousWithinAt.tendsto
    have hcos_t : Tendsto (fun t ↦ Real.cos (ellipticAngle Km ν u₀ t)) (𝓝[<] T₁) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · rw [← hcos_at_T1]
        exact (Real.continuous_cos.comp hcont_ang).continuousWithinAt.tendsto
      · filter_upwards [Ioo_mem_nhdsLT hT₁_pos] with t ht
        exact cos_ellipticAngle_pos_of_mem_Ico hKm u₀ t ⟨ht.1.le, ht.2⟩
    exact Tendsto.add_atTop tendsto_const_nhds (Tendsto.const_mul_atTop hω_pos
      (Tendsto.pos_mul_atTop zero_lt_one hsin_t (Tendsto.inv_tendsto_nhdsGT_zero hcos_t)))
  obtain ⟨t, _, ht_gt⟩ :=
    ((htend.eventually (eventually_gt_atTop (B + 1))).and (Ico_mem_nhdsLT hT₁_pos)).exists
  have h1 := h_le t ht_gt
  have h2 : ellipticU K ν u₀ t ≤ B := hsmax (Ico_subset_Icc_self ht_gt)
  linarith

/-- **Repaired cross-bound version of `\eqref{theta_pm}` (elliptic $0 \le \nu < 2\sqrt{K_-}$):**
since $\lambda_0 = (1 - \alpha) / \beta < 0$ reverses the monotonicity of $\lambda$ w.r.t. $u$,
the true two-sided comparison is the cross-bound
$u_-(\theta) + \lambda_+(\theta) \le Q_c(\rho_0, \theta)^{-1} \le u_+(\theta) + \lambda_-(\theta)$
whenever $J > 0$ and $Q_c < 0$ on $[0, T]$ with $T < T_+(1, \nu, \alpha/\beta)$. -/
theorem repaired_theta_pm_bounds {ν : ℝ} (hν0 : 0 ≤ ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ : ℝ)
    (hKm : ν < 2 * √(curvatureLower (P₀ ρ₀) (E₀ ρ₀)))
    (hβ : deriv P₀ ρ₀ < 0) (h1α : 0 < 1 - deriv E₀ ρ₀) {T : ℝ} (hT0 : 0 ≤ T)
    (hT1 : T < ellipticBlowupAngleTime 1 ν (deriv E₀ ρ₀ / deriv P₀ ρ₀))
    (hQ_neg : ∀ θ ∈ Icc 0 T, 0 < charJacobian ν P₀ E₀ ρ₀ θ ∧ charQ ν P₀ E₀ ρ₀ θ < 0) :
    ∀ θ ∈ Icc 0 T,
      let Km := curvatureLower (P₀ ρ₀) (E₀ ρ₀)
      let α := deriv E₀ ρ₀
      let β := deriv P₀ ρ₀
      let u₀ := α / β
      ellipticU Km ν u₀ θ ≤ charU ν P₀ E₀ ρ₀ θ ∧
      charU ν P₀ E₀ ρ₀ θ ≤ ellipticU 1 ν u₀ θ ∧
      ellipticLambda 1 ν α β θ ≤ charLambda ν P₀ E₀ ρ₀ θ ∧
      charLambda ν P₀ E₀ ρ₀ θ ≤ ellipticLambda Km ν α β θ ∧
      ellipticU Km ν u₀ θ + ellipticLambda 1 ν α β θ ≤ (charQ ν P₀ E₀ ρ₀ θ)⁻¹ ∧
      (charQ ν P₀ E₀ ρ₀ θ)⁻¹ ≤ ellipticU 1 ν u₀ θ + ellipticLambda Km ν α β θ := by
  intro θ hθ Km α β u₀
  have hKm_lt : ν ^ 2 / 4 < Km := by
    nlinarith [Real.sq_sqrt (curvatureLower_pos (P₀ ρ₀) (E₀ ρ₀)).le]
  have h1_lt : ν ^ 2 / 4 < 1 := lt_of_lt_of_le hKm_lt (curvatureLower_le_one _ _)
  have hT_Km : T < ellipticBlowupAngleTime Km ν u₀ :=
    hT1.trans_le (ellipticBlowupAngleTime_le_of_le hKm_lt (curvatureLower_le_one _ _) u₀)
  have hcos1 : ∀ s ∈ Icc 0 T, 0 < Real.cos (ellipticAngle 1 ν u₀ s) := fun s hs ↦
    cos_ellipticAngle_pos_of_mem_Ico h1_lt u₀ s ⟨hs.1, hs.2.trans_lt hT1⟩
  have hcosKm : ∀ s ∈ Icc 0 T, 0 < Real.cos (ellipticAngle Km ν u₀ s) := fun s hs ↦
    cos_ellipticAngle_pos_of_mem_Ico hKm_lt u₀ s ⟨hs.1, hs.2.trans_lt hT_Km⟩
  have hu_cont : ContinuousOn (charU ν P₀ E₀ ρ₀) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne'
      (hQ_neg s hs).2.ne).continuousAt.continuousWithinAt
  have huKm_cont : ContinuousOn (ellipticU Km ν u₀) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_ellipticU hKm_lt u₀ s (hcosKm s hs).ne').continuousAt.continuousWithinAt
  have hu1_cont : ContinuousOn (ellipticU 1 ν u₀) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_ellipticU h1_lt u₀ s (hcos1 s hs).ne').continuousAt.continuousWithinAt
  have hu0 : charU ν P₀ E₀ ρ₀ 0 = u₀ := by
    rw [charU_apply, charD_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two),
      charQ_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)]
  have hu_lo : ∀ s ∈ Icc 0 T, ellipticU Km ν u₀ s ≤ charU ν P₀ E₀ ρ₀ s :=
    riccati_le_of_le hT0 huKm_cont hu_cont
      (fun s hs ↦ hasDerivAt_ellipticU hKm_lt u₀ s (hcosKm s hs).ne')
      (fun s hs ↦ hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (by rw [ellipticU_zero hKm_lt, hu0])
      (fun s hs ↦ curvatureLower_le_relCurvature_char hν0 P₀ E₀ ρ₀ hs.1)
  have hu_hi : ∀ s ∈ Icc 0 T, charU ν P₀ E₀ ρ₀ s ≤ ellipticU 1 ν u₀ s :=
    riccati_le_of_le hT0 hu_cont hu1_cont
      (fun s hs ↦ hasDerivAt_charU hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (fun s hs ↦ hasDerivAt_ellipticU h1_lt u₀ s (hcos1 s hs).ne')
      (by rw [ellipticU_zero h1_lt, hu0])
      (fun s _ ↦ relCurvature_char_le_one _ _ _ _ _)
  have hlam0_neg : (1 - α) / β < 0 := div_neg_of_pos_of_neg h1α hβ
  have hlam_neg : ∀ s ∈ Icc 0 T, charLambda ν P₀ E₀ ρ₀ s < 0 := fun s hs ↦ by
    rw [charLambda_apply]
    have hD1 : 0 < 1 - charD ν P₀ E₀ ρ₀ s :=
      sub_pos.2 ((charD_lt_one_iff_of_charJacobian_pos (hP₀.of_le one_le_two)
        (hE₀.of_le one_le_two) (hQ_neg s hs).1).2 h1α)
    exact div_neg_of_pos_of_neg hD1 (hQ_neg s hs).2
  have hlam1_neg : ∀ s ∈ Icc 0 T, ellipticLambda 1 ν α β s < 0 := fun s hs ↦ by
    rw [ellipticLambda_eq_div_cos (hcos1 s hs)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam0_neg (Real.exp_pos _))
      (mul_pos (hcos1 s hs) (by positivity))
  have hlamKm_neg : ∀ s ∈ Icc 0 T, ellipticLambda Km ν α β s < 0 := fun s hs ↦ by
    rw [ellipticLambda_eq_div_cos (hcosKm s hs)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam0_neg (Real.exp_pos _))
      (mul_pos (hcosKm s hs) (by positivity))
  have hlam0 : charLambda ν P₀ E₀ ρ₀ 0 = (1 - α) / β := by
    rw [charLambda_apply, charD_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two),
      charQ_zero (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)]
  have hlam_lo : ∀ s ∈ Icc 0 T, ellipticLambda 1 ν α β s ≤ charLambda ν P₀ E₀ ρ₀ s :=
    lambda_le_of_u_le hT0 hlam_neg hlam1_neg
      (fun s hs ↦ hasDerivAt_charLambda hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (fun s hs ↦ hasDerivAt_ellipticLambda h1_lt α β s (hcos1 s hs))
      (by rw [hlam0, ellipticLambda_zero]) hu_hi
  have hlam_hi : ∀ s ∈ Icc 0 T, charLambda ν P₀ E₀ ρ₀ s ≤ ellipticLambda Km ν α β s :=
    lambda_le_of_u_le hT0 hlamKm_neg hlam_neg
      (fun s hs ↦ hasDerivAt_ellipticLambda hKm_lt α β s (hcosKm s hs))
      (fun s hs ↦ hasDerivAt_charLambda hP₀ hE₀ ρ₀ s (hQ_neg s hs).1.ne' (hQ_neg s hs).2.ne)
      (by rw [hlam0, ellipticLambda_zero]) hu_lo
  have hinv := (charLambda_add_charU_eq_inv_charQ (hQ_neg θ hθ).2.ne).symm
  exact ⟨hu_lo θ hθ, hu_hi θ hθ, hlam_lo θ hθ, hlam_hi θ hθ,
    by linarith [hu_lo θ hθ, hlam_lo θ hθ], by linarith [hu_hi θ hθ, hlam_hi θ hθ]⟩

/-! ### Repaired Proposition 2.2: cross-bound finite-time blow-up before half-turn -/

private lemma charPTilde_charETilde_zero_of_both_zero_cmp {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (ht₀P : charPTilde ν P₀ E₀ ρ₀ t₀ = 0) (ht₀E : charETilde ν P₀ E₀ ρ₀ t₀ = 0) :
    ∀ t ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ t = 0 ∧ charETilde ν P₀ E₀ ρ₀ t = 0 := by
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ))
      (fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ) - ν ^ 2 / 4)
      (fun θ ↦ Real.exp (ν * θ / 2) * charPTilde ν P₀ E₀ ρ₀ θ)
      (fun θ ↦ -Real.exp (ν * θ / 2) *
        (charETilde ν P₀ E₀ ρ₀ θ + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ θ)) (Icc a b) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro θ _
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ
    have hlin : (fun t ↦ ν * t / 2) = fun t ↦ (ν / 2) * t := funext fun t ↦ by ring
    have hexp : HasDerivAt (fun t ↦ Real.exp (ν * t / 2))
        (Real.exp (ν * θ / 2) * (ν / 2)) θ := by
      have hl : HasDerivAt (fun t ↦ ν * t / 2) (ν / 2) θ := by
        rw [hlin]; simpa using (hasDerivAt_id θ).const_mul (ν / 2)
      exact hl.exp
    have hPt' : HasDerivAt (fun t ↦ charPTilde ν P₀ E₀ ρ₀ t)
        (-charETilde ν P₀ E₀ ρ₀ θ - ν * charPTilde ν P₀ E₀ ρ₀ θ) θ := hPt
    have hsum : HasDerivAt (fun t ↦ charETilde ν P₀ E₀ ρ₀ t + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ t)
        (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ +
          (ν / 2) * (-charETilde ν P₀ E₀ ρ₀ θ - ν * charPTilde ν P₀ E₀ ρ₀ θ)) θ :=
      hEt.add (hPt'.const_mul (ν / 2))
    refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_one]
      exact ((hexp.mul hPt').congr_deriv (by ring)).hasDerivWithinAt
    · exact ((hexp.neg.mul hsum).congr_deriv (by
        simp only [Pi.neg_apply]; ring)).hasDerivWithinAt
  have hq_cont : ContinuousOn (fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ) - ν ^ 2 / 4) (Icc a b) :=
    ((contDiff_relCurvature.continuous.comp ((contDiff_charP (n := (2 : ℕ∞)) one_le_two ν
      hP₀ hE₀).continuous.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const).continuousOn
  have huniq := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hq_cont hsl
    ht₀ (by simp [ht₀P]) (by simp [ht₀P, ht₀E])
  intro t ht; obtain ⟨h1, h2⟩ := huniq t ht
  have hexp : Real.exp (ν * t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hP : charPTilde ν P₀ E₀ ρ₀ t = 0 := (mul_eq_zero.1 h1).resolve_left hexp
  have hE : charETilde ν P₀ E₀ ρ₀ t = 0 := by
    have h2' := (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hexp); rw [hP] at h2'; linarith
  exact ⟨hP, hE⟩

/-- **Repaired Proposition 2.2 (cross-bound blow-up criterion):** if at some $\rho_0 \in \mathbb{R}$
with $\beta = P_0'(\rho_0) < 0$, $1 - \alpha = 1 - E_0'(\rho_0) > 0$, and $0 \le \nu < 2\sqrt{K_-}$,
the repaired lower cross-bound `ellipticU Km ν u₀ θ₀ + ellipticLambda 1 ν α β θ₀` becomes strictly
positive at some $\theta_0 \in (0, T_+(1, \nu, \alpha/\beta))$, then the characteristic Jacobian
vanishes at some $\theta_* \in (0, \theta_0)$ while $\widetilde{P}(\rho_0, \theta) < 0$ throughout
$[0, \theta_*)$ (before completing even half a turn), and no $C^1$ Eulerian plasma solution exists
on $\mathbb{R} \times [0, \theta_0]$. -/
theorem first_revolution_blowup_of_cross_bound {ν : ℝ} (hν0 : 0 ≤ ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ}
    (hKm : ν < 2 * √(curvatureLower (P₀ ρ₀) (E₀ ρ₀)))
    (hβ : deriv P₀ ρ₀ < 0) (h1α : 0 < 1 - deriv E₀ ρ₀)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 (ellipticBlowupAngleTime 1 ν (deriv E₀ ρ₀ / deriv P₀ ρ₀)))
    (hcross : 0 < ellipticU (curvatureLower (P₀ ρ₀) (E₀ ρ₀)) ν (deriv E₀ ρ₀ / deriv P₀ ρ₀) θ₀ +
      ellipticLambda 1 ν (deriv E₀ ρ₀) (deriv P₀ ρ₀) θ₀) :
    (∃ θs ∈ Ioo 0 θ₀, charJacobian ν P₀ E₀ ρ₀ θs = 0 ∧
      (∀ θ ∈ Ico 0 θs, 0 < charJacobian ν P₀ E₀ ρ₀ θ ∧
        charPTilde ν P₀ E₀ ρ₀ θ < 0 ∧ charQ ν P₀ E₀ ρ₀ θ < 0)) ∧
    ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θ₀) P E := by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let J := charJacobian ν P₀ E₀ ρ₀
  let u₀ := deriv E₀ ρ₀ / deriv P₀ ρ₀
  have hKm_lt : ν ^ 2 / 4 < curvatureLower (P₀ ρ₀) (E₀ ρ₀) := by
    nlinarith [Real.sq_sqrt (curvatureLower_pos (P₀ ρ₀) (E₀ ρ₀)).le]
  have h1_lt : ν ^ 2 / 4 < 1 := lt_of_lt_of_le hKm_lt (curvatureLower_le_one _ _)
  have hPt_cont : Continuous Pt := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hJ_cont : Continuous J := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charJacobian (ν := ν) hP₀ hE₀ ρ₀ t).continuousAt
  have hPt_ne_zero_while_J_pos : ∀ {b : ℝ}, 0 ≤ b → b ≤ θ₀ →
      (∀ s ∈ Icc 0 b, 0 < J s) → ∀ s ∈ Icc 0 b, Pt s < 0 := by
    intro b _ hbθ hJ_pos s hs
    by_contra hPt_nneg; push Not at hPt_nneg
    let SP := {t ∈ Icc 0 b | 0 ≤ Pt t}
    have hSP_ne : SP.Nonempty := ⟨s, hs, hPt_nneg⟩
    have hSP_bdd : BddBelow SP := ⟨0, fun _ h ↦ h.1.1⟩
    let t₁ := sInf SP
    have ht₁_mem : t₁ ∈ SP := IsClosed.csInf_mem (by
      have heq : SP = Icc 0 b ∩ Pt ⁻¹' Ici 0 := by ext y; simp [SP]
      rw [heq]; exact hPt_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      hSP_ne hSP_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
      have hPt0 : Pt 0 < 0 := by dsimp [Pt]; rw [charPTilde_zero]; exact hβ
      have h' := ht₁_mem.2; rw [← h] at h'; linarith
    have ht₁_eq : Pt t₁ = 0 := by
      refine le_antisymm ?_ ht₁_mem.2
      by_contra hpos; push Not at hpos
      obtain ⟨δ, _, hδp⟩ := Metric.eventually_nhds_iff.1
        ((hPt_cont.continuousAt).eventually (isOpen_Ioi.mem_nhds hpos))
      let x := max 0 (t₁ - δ / 2)
      have hx_lt : x < t₁ := max_lt ht₁_pos (by linarith)
      have hx_P : 0 < Pt x := hδp (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx_lt.le)]
        linarith [le_max_right 0 (t₁ - δ / 2)])
      exact (csInf_le hSP_bdd ⟨⟨le_max_left _ _, hx_lt.le.trans ht₁_mem.1.2⟩, hx_P.le⟩).not_gt
        hx_lt
    have hPt_neg_lt : ∀ t ∈ Ico 0 t₁, Pt t < 0 := fun t ht ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le hSP_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hle⟩).not_gt ht.2
    have hEt₁_neg : Et t₁ < 0 := by
      have hPt_der1 := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t₁).1
      have hEt₁_le : Et t₁ ≤ 0 := by
        have hslope : Tendsto (fun t ↦ (Pt t - Pt t₁) / (t - t₁)) (𝓝[<] t₁)
            (𝓝 (-Et t₁ - ν * Pt t₁)) :=
          ((hasDerivAt_iff_tendsto_slope.1 hPt_der1).mono_left
            (nhdsWithin_mono t₁ (show Iio t₁ ⊆ {t₁}ᶜ from fun _ h ↦ h.ne))).congr fun t ↦ by
            simp [slope_def_field, Pt]
        have h_nneg : 0 ≤ -Et t₁ - ν * Pt t₁ := ge_of_tendsto hslope (by
          filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
          change 0 ≤ (Pt t - Pt t₁) / (t - t₁)
          rw [ht₁_eq, sub_zero]
          exact (div_pos_of_neg_of_neg (hPt_neg_lt t ⟨ht.1.le, ht.2⟩) (sub_neg.2 ht.2)).le)
        rw [ht₁_eq, mul_zero, sub_zero] at h_nneg
        linarith
      refine lt_of_le_of_ne hEt₁_le fun hE0 ↦ ?_
      have hzero := charPTilde_charETilde_zero_of_both_zero_cmp hP₀ hE₀
        (right_mem_Icc.2 ht₁_pos.le) ht₁_eq hE0
      have h0 := hzero 0 (left_mem_Icc.2 ht₁_pos.le)
      have hPt0 : Pt 0 < 0 := by dsimp [Pt]; rw [charPTilde_zero]; exact hβ
      linarith [h0.1]
    have hT_t1 : t₁ < ellipticBlowupAngleTime 1 ν u₀ :=
      ht₁_mem.1.2.trans_lt (hbθ.trans_lt hθ₀.2)
    have hup_bdd : ContinuousOn (ellipticU 1 ν u₀) (Icc 0 t₁) := fun t ht ↦
      (hasDerivAt_ellipticU h1_lt u₀ t
        (cos_ellipticAngle_pos_of_mem_Ico h1_lt u₀ t ⟨ht.1, ht.2.trans_lt hT_t1⟩).ne'
        ).continuousAt.continuousWithinAt
    obtain ⟨smax, -, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht₁_pos.le⟩ hup_bdd
    let B := ellipticU 1 ν u₀ smax
    have hEt_t : Tendsto Et (𝓝[<] t₁) (𝓝 (Et t₁)) :=
      (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀
        t₁).2.continuousAt.continuousWithinAt.tendsto
    have hu_bot : Tendsto (charU ν P₀ E₀ ρ₀) (𝓝[<] t₁) atTop := by
      have heq : charU ν P₀ E₀ ρ₀ =ᶠ[𝓝[<] t₁] fun t ↦ (-Et t) * (-Pt t)⁻¹ := by
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
        have ht_icc : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
        rw [charU_eq_charETilde_div_charPTilde (hJ_pos t ht_icc).ne'
          (hPt_neg_lt t ⟨ht.1.le, ht.2⟩).ne]
        change Et t / Pt t = (-Et t) * (-Pt t)⁻¹
        rw [div_eq_mul_inv]; ring
      refine Tendsto.congr' heq.symm (Tendsto.pos_mul_atTop (by linarith) hEt_t.neg
        (Tendsto.inv_tendsto_nhdsGT_zero ?_))
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hneg_t : Tendsto (fun t ↦ -Pt t) (𝓝[<] t₁) (𝓝 (-Pt t₁)) :=
          (continuous_neg.comp hPt_cont).continuousAt.continuousWithinAt.tendsto
        rwa [ht₁_eq, neg_zero] at hneg_t
      · filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
        exact neg_pos.2 (hPt_neg_lt t ⟨ht.1.le, ht.2⟩)
    obtain ⟨t, ht_gt, ht_mem⟩ :=
      ((hu_bot.eventually (eventually_gt_atTop (B + 1))).and (Ioo_mem_nhdsLT ht₁_pos)).exists
    have hQ_neg_t : ∀ r ∈ Icc 0 t, 0 < J r ∧ charQ ν P₀ E₀ ρ₀ r < 0 := fun r hr ↦ by
      refine ⟨hJ_pos r ⟨hr.1, hr.2.trans (ht_mem.2.le.trans ht₁_mem.1.2)⟩, ?_⟩
      rw [charQ_def]; dsimp only
      exact div_neg_of_neg_of_pos (hPt_neg_lt r ⟨hr.1, hr.2.trans_lt ht_mem.2⟩)
        (hJ_pos r ⟨hr.1, hr.2.trans (ht_mem.2.le.trans ht₁_mem.1.2)⟩)
    have hbd := (repaired_theta_pm_bounds hν0 hP₀ hE₀ ρ₀ hKm hβ h1α ht_mem.1.le
      (ht_mem.2.trans hT_t1) hQ_neg_t t (right_mem_Icc.2 ht_mem.1.le)).2.1
    have hB : ellipticU 1 ν u₀ t ≤ B := hsmax ⟨ht_mem.1.le, ht_mem.2.le⟩
    linarith
  have hnotJ : ¬ ∀ θ ∈ Icc 0 θ₀, 0 < J θ := fun hJ_pos ↦ by
    have hPt_neg := hPt_ne_zero_while_J_pos hθ₀.1.le le_rfl hJ_pos
    have hQ_neg : ∀ θ ∈ Icc 0 θ₀, 0 < J θ ∧ charQ ν P₀ E₀ ρ₀ θ < 0 := fun θ hθ ↦ by
      refine ⟨hJ_pos θ hθ, ?_⟩
      rw [charQ_def]; dsimp only
      exact div_neg_of_neg_of_pos (hPt_neg θ hθ) (hJ_pos θ hθ)
    have hbd := (repaired_theta_pm_bounds hν0 hP₀ hE₀ ρ₀ hKm hβ h1α hθ₀.1.le hθ₀.2 hQ_neg
      θ₀ (right_mem_Icc.2 hθ₀.1.le)).2.2.2.2.1
    have hinv_neg : (charQ ν P₀ E₀ ρ₀ θ₀)⁻¹ < 0 :=
      inv_neg''.2 (hQ_neg θ₀ (right_mem_Icc.2 hθ₀.1.le)).2
    linarith
  push Not at hnotJ
  obtain ⟨θ_bad, hθ_bad, hJ_bad⟩ := hnotJ
  let SJ := {θ ∈ Icc 0 θ₀ | J θ ≤ 0}
  have hSJ_ne : SJ.Nonempty := ⟨θ_bad, hθ_bad, hJ_bad⟩
  have hSJ_bdd : BddBelow SJ := ⟨0, fun _ h ↦ h.1.1⟩
  let θs := sInf SJ
  have hθs_mem : θs ∈ SJ := IsClosed.csInf_mem (by
    have heq : SJ = Icc 0 θ₀ ∩ J ⁻¹' Iic 0 := by ext y; simp [SJ]
    rw [heq]; exact hJ_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    hSJ_ne hSJ_bdd
  have hθs_pos : 0 < θs := lt_of_le_of_ne hθs_mem.1.1 fun h ↦ by
    have hJ0 : J 0 = 1 := charJacobian_zero hP₀1 hE₀1 ρ₀
    have h' := hθs_mem.2; rw [← h] at h'; linarith
  have hθs_eq : J θs = 0 := by
    refine le_antisymm hθs_mem.2 ?_
    by_contra hneg; push Not at hneg
    obtain ⟨δ, _, hδp⟩ := Metric.eventually_nhds_iff.1
      (hJ_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hneg))
    let x := max 0 (θs - δ / 2)
    have hx_lt : x < θs := max_lt hθs_pos (by linarith)
    have hx_J : J x < 0 := hδp (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx_lt.le)]
      linarith [le_max_right 0 (θs - δ / 2)])
    exact (csInf_le hSJ_bdd ⟨⟨le_max_left _ _, hx_lt.le.trans hθs_mem.1.2⟩, hx_J.le⟩).not_gt hx_lt
  have hJ_pos_ico : ∀ θ ∈ Ico 0 θs, 0 < J θ := fun θ hθ ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hSJ_bdd ⟨⟨hθ.1, hθ.2.le.trans hθs_mem.1.2⟩, hle⟩).not_gt hθ.2
  have hθs_lt : θs < θ₀ := by
    refine lt_of_le_of_ne hθs_mem.1.2 fun heq ↦ ?_
    have hcont_sum : ContinuousAt
        (fun θ ↦ ellipticU (curvatureLower (P₀ ρ₀) (E₀ ρ₀)) ν u₀ θ +
          ellipticLambda 1 ν (deriv E₀ ρ₀) (deriv P₀ ρ₀) θ) θ₀ := by
      have hT_Km : θ₀ < ellipticBlowupAngleTime (curvatureLower (P₀ ρ₀) (E₀ ρ₀)) ν u₀ :=
        hθ₀.2.trans_le (ellipticBlowupAngleTime_le_of_le hKm_lt (curvatureLower_le_one _ _) u₀)
      exact (hasDerivAt_ellipticU hKm_lt u₀ θ₀
        (cos_ellipticAngle_pos_of_mem_Ico hKm_lt u₀ θ₀ ⟨hθ₀.1.le, hT_Km⟩).ne').continuousAt.add
        (hasDerivAt_ellipticLambda h1_lt (deriv E₀ ρ₀) (deriv P₀ ρ₀) θ₀
          (cos_ellipticAngle_pos_of_mem_Ico h1_lt u₀ θ₀ ⟨hθ₀.1.le, hθ₀.2⟩)).continuousAt
    obtain ⟨θ, h_pos, h_mem⟩ :=
      ((hcont_sum.continuousWithinAt.tendsto.eventually (isOpen_Ioi.mem_nhds hcross)).and
        (Ioo_mem_nhdsLT hθ₀.1)).exists
    have hJ_pos_θ : ∀ r ∈ Icc 0 θ, 0 < J r := fun r hr ↦
      hJ_pos_ico r ⟨hr.1, (hr.2.trans_lt h_mem.2).trans_eq heq.symm⟩
    have hPt_neg_θ := hPt_ne_zero_while_J_pos h_mem.1.le h_mem.2.le hJ_pos_θ
    have hQ_neg_θ : ∀ r ∈ Icc 0 θ, 0 < J r ∧ charQ ν P₀ E₀ ρ₀ r < 0 := fun r hr ↦ by
      refine ⟨hJ_pos_θ r hr, ?_⟩
      rw [charQ_def]; dsimp only
      exact div_neg_of_neg_of_pos (hPt_neg_θ r hr) (hJ_pos_θ r hr)
    have hbd := (repaired_theta_pm_bounds hν0 hP₀ hE₀ ρ₀ hKm hβ h1α h_mem.1.le
      (h_mem.2.trans hθ₀.2) hQ_neg_θ θ (right_mem_Icc.2 h_mem.1.le)).2.2.2.2.1
    have hinv_neg : (charQ ν P₀ E₀ ρ₀ θ)⁻¹ < 0 :=
      inv_neg''.2 (hQ_neg_θ θ (right_mem_Icc.2 h_mem.1.le)).2
    linarith
  have hPt_neg_ico : ∀ θ ∈ Ico 0 θs, Pt θ < 0 := fun θ hθ ↦
    hPt_ne_zero_while_J_pos hθ.1 (hθ.2.le.trans hθs_mem.1.2)
      (fun r hr ↦ hJ_pos_ico r ⟨hr.1, hr.2.trans_lt hθ.2⟩) θ (right_mem_Icc.2 hθ.1)
  have hnoC1 : ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θ₀) P E := by
    rintro ⟨P, E, hsol⟩
    have hsub := not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθs_pos.le hθs_eq
      (Or.inr (by
        have heq := charETilde_sub_charJacobian (ν := ν) hP₀1 hE₀1 ρ₀ θs
        change Et θs - J θs = deriv E₀ ρ₀ - 1 at heq
        change J θs = 0 at hθs_eq
        linarith))
    exact hsub ⟨P, E, hsol.mono (left_mem_Icc.2 hθs_pos.le) (Icc_subset_Icc_right hθs_mem.1.2)⟩
  refine ⟨⟨θs, ⟨hθs_pos, hθs_lt⟩, hθs_eq, fun θ hθ ↦ ?_⟩, hnoC1⟩
  refine ⟨hJ_pos_ico θ hθ, hPt_neg_ico θ hθ, ?_⟩
  rw [charQ_def]; dsimp only
  exact div_neg_of_neg_of_pos (hPt_neg_ico θ hθ) (hJ_pos_ico θ hθ)

end Papers.arxiv_2103_11685

end

end
