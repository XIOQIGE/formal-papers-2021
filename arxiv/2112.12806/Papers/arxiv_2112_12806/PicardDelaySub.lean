module

public import Papers.arxiv_2112_12806.PicardOperator

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Retarded Time Substitution for Continuous Initial Velocities

Bi-Lipschitz invertibility and differentiability of the retarded evaluation time
$u_{ij}(r) = r - \tau_{ij}(r)$ on negative-delay intervals, establishing the change-of-variables
formula needed for Picard contractivity when initial velocities
$v_0 \in \mathbb{V}_{\mathfrak{s}}^0$ are merely continuous on $(-\infty, 0]$.

## Main declarations

* `unitVec_sub_norm_le`: perturbation bound for unit vectors in `EuclideanSpace ℝ (Fin d)`.
* `subDelayOfVel_zero_congr`, `subDelayOfVel_biLip`, `subDelay_denom_bounds`,
  `subDelayOfVel_abs_sub_le`: initial congruence, bi-Lipschitz monotonicity, Doppler denominator
  bounds, and trajectory stability of `subDelayOfVel`.
* `invSubDelay`, `invSubDeriv`, `invSubDelay_mem_Ioo`, `invSubDeriv_bounds`: inverse retarded-time
  map and its explicit Doppler Jacobian.
* `integral_delayed_vel_ic`, `intervalIntegrable_delayed_vel_ic`: change-of-variables identity
  eliminating Lipschitz requirements on $v_0$ over $(-\infty, 0]$.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 3 (`\label{sec:ex}`, L734–834): completes the negative-retarded-time case of the Picard
  contraction estimate in `\label{lem:local}` where $s - \tau_{ij}(s) \le 0$ evaluates continuous
  (non-Lipschitz) initial velocities $v_j^0$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2112_12806

section DelaySubstitution

/-- Perturbation bound `‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖` for nonzero `b`. -/
lemma unitVec_sub_norm_le {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  by_cases ha : a = 0
  · subst ha; simp [norm_smul, hb_pos.ne']
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have he_norm : ‖‖a‖⁻¹ • a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha_pos.ne']
    have hsum : ‖b‖⁻¹ • a + ((‖b‖ - ‖a‖) / ‖b‖) • (‖a‖⁻¹ • a) = ‖a‖⁻¹ • a := by
      rw [smul_smul, ← add_smul]
      exact congrArg (· • a) (by field_simp [ha_pos.ne', hb_pos.ne']; ring)
    have heq : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
        ‖b‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / ‖b‖) • (‖a‖⁻¹ • a) := by
      nth_rw 1 [← hsum]; rw [smul_sub]; abel
    calc
      ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖
          ≤ ‖‖b‖⁻¹ • (a - b)‖ + ‖((‖b‖ - ‖a‖) / ‖b‖) • (‖a‖⁻¹ • a)‖ :=
            heq ▸ norm_add_le _ _
      _ = ‖b‖⁻¹ * ‖a - b‖ + |‖b‖ - ‖a‖| / ‖b‖ := by
          rw [norm_smul, norm_inv, norm_norm, norm_smul, he_norm, mul_one,
            Real.norm_eq_abs, abs_div, abs_of_pos hb_pos]
      _ ≤ ‖b‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖b‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
      _ = 2 * ‖a - b‖ / ‖b‖ := by ring

/-- At `r = 0`, `subDelayOfVel` depends only on the shared initial history `(x₀, v₀)`. -/
lemma subDelayOfVel_zero_congr {N d : ℕ} {c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hmc : m < c) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i j : Fin N) : subDelayOfVel c x₀ v₀ hT ω i j 0 = subDelayOfVel c x₀ v₀ hT κ i j 0 := by
  let τ := delayOfVel c x₀ v₀ hT ω i j 0
  have hτ0 : 0 ≤ τ := delayTime_nonneg _ _ _ _
  have hmul : c * τ = ‖extPos x₀ v₀ hT ω i 0 - extPos x₀ v₀ hT ω j (0 - τ)‖ :=
    mul_delayTime_eq _ hmc fun u hu v hv ↦
      extPos_lip hsm hic hv₀ hω j u (hu.trans hT) v (hv.trans hT)
  rw [extPos_of_nonpos hT hic ω i le_rfl, extPos_of_nonpos hT hic ω j (by linarith)] at hmul
  have hst : stateDelayEq c (extPos x₀ v₀ hT κ j) (extPos x₀ v₀ hT κ i 0) 0 τ := by
    rw [stateDelayEq_iff, extPos_of_nonpos hT hic κ i le_rfl,
      extPos_of_nonpos hT hic κ j (by linarith)]
    exact hmul
  exact congrArg (0 - ·) (eq_delayTime_of_stateDelayEq hmc (fun u hu v hv ↦
    extPos_lip hsm hic hv₀ hκ j u (hu.trans hT) v (hv.trans hT)) hτ0 hst)

/-- Bi-Lipschitz monotonicity bounds on `subDelayOfVel` over `[0, T]`. -/
lemma subDelayOfVel_biLip {N d : ℕ} {c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Icc 0 T) (hr₂ : r₂ ∈ Set.Icc 0 T) (hr12 : r₁ ≤ r₂) :
    ((c - m) / (c + m)) * (r₂ - r₁) ≤
        subDelayOfVel c x₀ v₀ hT ω i j r₂ - subDelayOfVel c x₀ v₀ hT ω i j r₁ ∧
      subDelayOfVel c x₀ v₀ hT ω i j r₂ - subDelayOfVel c x₀ v₀ hT ω i j r₁ ≤
        ((c + m) / (c - m)) * (r₂ - r₁) := by
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hc0 : 0 < c := hm0.trans_lt hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith
  set τ₁ := delayOfVel c x₀ v₀ hT ω i j r₁
  set τ₂ := delayOfVel c x₀ v₀ hT ω i j r₂
  set u₁ := subDelayOfVel c x₀ v₀ hT ω i j r₁
  set u₂ := subDelayOfVel c x₀ v₀ hT ω i j r₂
  have hmul₁ : c * τ₁ = ‖extPos x₀ v₀ hT ω i r₁ - extPos x₀ v₀ hT ω j u₁‖ :=
    mul_delayTime_eq (extPos x₀ v₀ hT ω i r₁) hmc fun u hu w hw ↦
      extPos_lip hsm hic hv₀ hω j u (hu.trans hr₁.2) w (hw.trans hr₁.2)
  have hmul₂ : c * τ₂ = ‖extPos x₀ v₀ hT ω i r₂ - extPos x₀ v₀ hT ω j u₂‖ :=
    mul_delayTime_eq (extPos x₀ v₀ hT ω i r₂) hmc fun u hu w hw ↦
      extPos_lip hsm hic hv₀ hω j u (hu.trans hr₂.2) w (hw.trans hr₂.2)
  have hdiff : c * |τ₂ - τ₁| ≤ m * |u₂ - u₁| + m * (r₂ - r₁) := by
    calc
      c * |τ₂ - τ₁| = |c * τ₂ - c * τ₁| := by rw [← mul_sub, abs_mul, abs_of_pos hc0]
      _ = |‖extPos x₀ v₀ hT ω i r₂ - extPos x₀ v₀ hT ω j u₂‖ -
            ‖extPos x₀ v₀ hT ω i r₁ - extPos x₀ v₀ hT ω j u₁‖| := by rw [hmul₂, hmul₁]
      _ ≤ ‖(extPos x₀ v₀ hT ω i r₂ - extPos x₀ v₀ hT ω i r₁) -
            (extPos x₀ v₀ hT ω j u₂ - extPos x₀ v₀ hT ω j u₁)‖ :=
          (abs_norm_sub_norm_le _ _).trans_eq (by congr 1; abel)
      _ ≤ ‖extPos x₀ v₀ hT ω i r₂ - extPos x₀ v₀ hT ω i r₁‖ +
            ‖extPos x₀ v₀ hT ω j u₂ - extPos x₀ v₀ hT ω j u₁‖ := norm_sub_le _ _
      _ ≤ m * |r₂ - r₁| + m * |u₂ - u₁| := add_le_add
          (extPos_lip hsm hic hv₀ hω i r₂ hr₂.2 r₁ hr₁.2)
          (extPos_lip hsm hic hv₀ hω j u₂ ((sub_delayTime_le c _ _ r₂).trans hr₂.2)
            u₁ ((sub_delayTime_le c _ _ r₁).trans hr₁.2))
      _ = m * |u₂ - u₁| + m * (r₂ - r₁) := by rw [abs_of_nonneg (sub_nonneg.mpr hr12)]; ring
  have hτ_eq : τ₂ - τ₁ = (r₂ - r₁) - (u₂ - u₁) := by
    dsimp only [τ₁, τ₂, u₁, u₂]; rw [subDelayOfVel_def, subDelayOfVel_def]; ring
  have hmono : u₁ ≤ u₂ := by
    by_contra hlt
    rw [abs_of_nonneg (by linarith : 0 ≤ τ₂ - τ₁), hτ_eq,
      abs_of_neg (sub_neg.mpr (lt_of_not_ge hlt))] at hdiff
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hdiff
  have hcm_le : (c - m) * (r₂ - r₁) ≤ (c + m) * (r₂ - r₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr12)
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hcp]
    rcases le_total (u₂ - u₁) (r₂ - r₁) with hle | hge
    · rw [abs_of_nonneg (by linarith : 0 ≤ τ₂ - τ₁), hτ_eq] at hdiff; linarith
    · nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
    rcases le_total (r₂ - r₁) (u₂ - u₁) with hle | hge
    · rw [abs_of_nonpos (by linarith : τ₂ - τ₁ ≤ 0), hτ_eq] at hdiff; linarith
    · nlinarith

private lemma hasFDerivAt_norm_of_ne {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hsq := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp_hasFDerivAt z
    (HasFDerivAt.norm_sq (hasFDerivAt_id z))
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) = (fun r : ℝ ↦ √r) ∘ (fun w ↦ ‖id w‖ ^ 2)
    from funext fun w ↦ by simp [Real.sqrt_sq (norm_nonneg w)]]
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq,
    Real.sqrt_sq (norm_nonneg z)]
  field_simp [hnz]

/-- Separation and Doppler denominator bounds `[c - m, c + m]` when `r > 0` and `u ≤ 0`. -/
lemma subDelay_denom_bounds {N d : ℕ} {c s m T r u : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (hr : r ∈ Set.Icc 0 T) (hr_pos : 0 < r) (hu_eq : subDelayOfVel c x₀ v₀ hT ω i j r = u)
    (hu_nonpos : u ≤ 0) :
    let z := x₀ j u - extPos x₀ v₀ hT ω i r
    let e := ‖z‖⁻¹ • z
    ‖z‖ = c * (r - u) ∧ z ≠ 0 ∧ ‖e‖ = 1 ∧
      (c - m ≤ c + inner ℝ e (v₀ j u) ∧ c + inner ℝ e (v₀ j u) ≤ c + m) ∧
      (c - m ≤ c + inner ℝ e (extVel v₀ hT ω i r) ∧
        c + inner ℝ e (extVel v₀ hT ω i r) ≤ c + m) := by
  intro z e
  have hc0 : 0 < c := (hs0.trans hsm).trans_lt hmc
  have hdel : delayOfVel c x₀ v₀ hT ω i j r = r - u := by
    have h := hu_eq; rw [subDelayOfVel_def] at h; linarith
  have hmul := mul_delayTime_eq (extPos x₀ v₀ hT ω i r) hmc fun a ha b hb ↦
    extPos_lip hsm hic hv₀ hω j a (ha.trans hr.2) b (hb.trans hr.2)
  have hnz : ‖z‖ = c * (r - u) := by
    rw [norm_sub_rev] at hmul; dsimp only [z]
    rw [← extPos_of_nonpos hT hic ω j hu_nonpos, congrArg (extPos x₀ v₀ hT ω j) hu_eq.symm]
    exact hmul.symm.trans (congrArg (c * ·) hdel)
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hnz ▸ mul_pos hc0 (by linarith)).ne'
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  have h1 : |inner ℝ e (v₀ j u)| ≤ m := (abs_real_inner_le_norm e _).trans
    (by rw [he_norm, one_mul]; exact (hv₀.norm_le j hu_nonpos).trans hsm)
  have h2 : |inner ℝ e (extVel v₀ hT ω i r)| ≤ m := (abs_real_inner_le_norm e _).trans
    (by rw [he_norm, one_mul]; exact (extVel_inVelSpace hsm hv₀ hω).norm_le i hr.2)
  exact ⟨hnz, hz_ne, he_norm, ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
    ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩

private lemma hasDerivAt_subDelayOfVel {N d : ℕ} {c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    {r : ℝ} (hr : r ∈ Ioo 0 T) (hu_neg : subDelayOfVel c x₀ v₀ hT ω i j r < 0) :
    let u := subDelayOfVel c x₀ v₀ hT ω i j r
    let z := x₀ j u - extPos x₀ v₀ hT ω i r
    let e := ‖z‖⁻¹ • z
    HasDerivAt (subDelayOfVel c x₀ v₀ hT ω i j)
      ((c + inner ℝ e (extVel v₀ hT ω i r)) / (c + inner ℝ e (v₀ j u))) r := by
  intro u z e
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith
  set u_fn := subDelayOfVel c x₀ v₀ hT ω i j
  set xi := extPos x₀ v₀ hT ω i
  set xj := extPos x₀ v₀ hT ω j
  have hdb := subDelay_denom_bounds hs0 hsm hmc hic hv₀ hω i j
    (Ioo_subset_Icc_self hr) hr.1 rfl hu_neg.le
  have hden_pos : 0 < c + inner ℝ e (v₀ j u) := by linarith [hdb.2.2.2.1.1]
  have hIoo_mem : Ioo 0 T ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
  have hu_lip : ∀ᶠ y in 𝓝 r, |u_fn y - u| ≤ ((c + m) / (c - m)) * |y - r| := by
    filter_upwards [hIoo_mem] with y hy
    rcases le_total y r with hyr | hry
    · have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j
        (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hr) hyr
      have : 0 ≤ ((c - m) / (c + m)) * (r - y) :=
        mul_nonneg (div_nonneg hcm.le hcp.le) (sub_nonneg.mpr hyr)
      rw [abs_sub_comm (u_fn y) u, abs_of_nonneg (sub_nonneg.mpr (by linarith [hb.1])),
        abs_sub_comm y r, abs_of_nonneg (sub_nonneg.mpr hyr)]; exact hb.2
    · have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j
        (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hy) hry
      have : 0 ≤ ((c - m) / (c + m)) * (y - r) :=
        mul_nonneg (div_nonneg hcm.le hcp.le) (sub_nonneg.mpr hry)
      rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [hb.1])), abs_of_nonneg (sub_nonneg.mpr hry)]
      exact hb.2
  have hu_tend : Tendsto u_fn (𝓝 r) (𝓝 u) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    have hpos : 0 < (c + m) / (c - m) := div_pos hcp hcm
    filter_upwards [hu_lip, Metric.ball_mem_nhds r (div_pos hε hpos)] with y hy_lip hy_ball
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball; rw [Real.dist_eq]
    exact hy_lip.trans_lt
      ((mul_lt_mul_of_pos_left hy_ball hpos).trans_eq (mul_div_cancel₀ _ hpos.ne'))
  have hu_neg_ev : ∀ᶠ y in 𝓝 r, u_fn y < 0 := hu_tend.eventually (gt_mem_nhds hu_neg)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun y ↦ x₀ j (u_fn y) - xi y
  have hg_ev : ∀ᶠ y in 𝓝 r, ‖g y‖ = c * (y - u_fn y) := by
    filter_upwards [hIoo_mem, hu_neg_ev] with y hy hy_neg
    have hmul := mul_delayTime_eq (xi y) hmc fun a ha b hb ↦
      extPos_lip hsm hic hv₀ hω j a (ha.trans hy.2.le) b (hb.trans hy.2.le)
    have hsub_eq : y - u_fn y = delayOfVel c x₀ v₀ hT ω i j y := by
      dsimp only [u_fn]; rw [subDelayOfVel_def]; ring
    rw [norm_sub_rev] at hmul; rw [hsub_eq]; dsimp only [g]
    rw [← extPos_of_nonpos hT hic ω j hy_neg.le]; exact hmul.symm
  have hg_tend : Tendsto g (𝓝 r) (𝓝 z) :=
    (((hic.continuousOn_pos j u hu_neg.le).continuousAt
      (Iic_mem_nhds hu_neg)).tendsto.comp hu_tend).sub
      (extPos_hasDerivAt hv₀.continuousOn hω i r).continuousAt.tendsto
  have hg_bigO : (fun y ↦ g y - z) =O[𝓝 r] (fun y ↦ y - r) :=
    Asymptotics.isBigO_iff.mpr ⟨m * ((c + m) / (c - m) + 1), by
      filter_upwards [hIoo_mem, hu_neg_ev, hu_lip] with y hy hy_neg hy_lip
      have hx₀ := (hic.norm_pos_sub_le hv₀ j hy_neg.le hu_neg.le).trans
        (mul_le_mul_of_nonneg_right hsm (abs_nonneg _))
      have hxi := extPos_lip hsm hic hv₀ hω i y hy.2.le r hr.2.le
      rw [show g y - z = (x₀ j (u_fn y) - x₀ j u) - (xi y - xi r) from by dsimp only [g, z]; abel,
        Real.norm_eq_abs]
      calc
        ‖(x₀ j (u_fn y) - x₀ j u) - (xi y - xi r)‖
            ≤ m * |u_fn y - u| + m * |y - r| := (norm_sub_le _ _).trans (add_le_add hx₀ hxi)
        _ ≤ m * ((c + m) / (c - m) + 1) * |y - r| := by
            nlinarith [mul_le_mul_of_nonneg_left hy_lip hm0]⟩
  have hnorm_o : (fun y ↦ ‖g y‖ - ‖z‖ - inner ℝ e (g y - z)) =o[𝓝 r] (fun y ↦ g y - z) := by
    have h := (hasFDerivAt_norm_of_ne hdb.2.1).isLittleO.comp_tendsto hg_tend
    simpa only [Function.comp_def, innerSL_apply_apply] using h
  have h1 := hnorm_o.trans_isBigO hg_bigO
  have hu_bigO : (fun y ↦ u_fn y - u) =O[𝓝 r] (fun y ↦ y - r) :=
    Asymptotics.isBigO_iff.mpr ⟨(c + m) / (c - m), by simpa only [Real.norm_eq_abs] using hu_lip⟩
  have h2_inn := ((innerSL ℝ e).isBigO_comp _ (𝓝 r)).trans_isLittleO
    ((((hic.hasDerivWithinAt_pos j hu_neg.le).hasDerivAt
      (Iic_mem_nhds hu_neg)).isLittleO.comp_tendsto hu_tend).trans_isBigO hu_bigO)
  have h3_inn := ((innerSL ℝ e).isBigO_comp _ (𝓝 r)).trans_isLittleO
    (extPos_hasDerivAt (x₀ := x₀) hv₀.continuousOn hω i r).isLittleO
  have h_diff_ev : (fun y ↦ c * ((y - r) - (u_fn y - u)) -
      inner ℝ e ((x₀ j (u_fn y) - x₀ j u) - (xi y - xi r))) =ᶠ[𝓝 r]
      (fun y ↦ ‖g y‖ - ‖z‖ - inner ℝ e (g y - z)) := by
    filter_upwards [hg_ev] with y hy
    have hnz : ‖z‖ = c * (r - u) := hdb.1
    rw [hy, hnz, show g y - z = (x₀ j (u_fn y) - x₀ j u) - (xi y - xi r) from by
      dsimp only [g, z]; abel]
    ring
  have hlin : (fun y ↦ (c + inner ℝ e (extVel v₀ hT ω i r)) * (y - r) -
      (c + inner ℝ e (v₀ j u)) * (u_fn y - u)) =o[𝓝 r] (fun y ↦ y - r) := by
    refine ((h1.congr' h_diff_ev.symm EventuallyEq.rfl).add h2_inn).sub h3_inn |>.congr'
      (.of_forall fun y ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, innerSL_apply_apply, inner_sub_right, real_inner_smul_right]
    ring
  refine hasDerivAt_iff_isLittleO.mpr ((hlin.const_mul_left (-(c + inner ℝ e (v₀ j u))⁻¹)).congr'
    (.of_forall fun y ↦ ?_) EventuallyEq.rfl)
  simp only [smul_eq_mul]; field_simp [hden_pos.ne']; ring

/-- Inverse map of a strictly increasing retarded-time function `u_fn` on `[0, t₁]`. -/
noncomputable def invSubDelay (t₁ : ℝ) (u_fn : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {r ∈ Set.Icc 0 t₁ | u_fn r ≤ u}

/-- Explicit Doppler Jacobian `(c + ⟪e, v₀ j u⟫) / (c + ⟪e, extVel ... (s_fn u)⟫)`. -/
noncomputable def invSubDeriv {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (ω : VelMap N d T) (i j : Fin N) (s_fn : ℝ → ℝ) (u : ℝ) : ℝ :=
  let z := x₀ j u - extPos x₀ v₀ hT ω i (s_fn u)
  let e := ‖z‖⁻¹ • z
  (c + inner ℝ e (v₀ j u)) / (c + inner ℝ e (extVel v₀ hT ω i (s_fn u)))

/-- Unfolding lemma for `invSubDeriv`. -/
lemma invSubDeriv_def {N d : ℕ} (c : ℝ)
    (x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (ω : VelMap N d T) (i j : Fin N) (s_fn : ℝ → ℝ) (u : ℝ) :
    invSubDeriv c x₀ v₀ hT ω i j s_fn u =
      let z := x₀ j u - extPos x₀ v₀ hT ω i (s_fn u)
      let e := ‖z‖⁻¹ • z
      (c + inner ℝ e (v₀ j u)) / (c + inner ℝ e (extVel v₀ hT ω i (s_fn u))) := by
  rfl

private lemma invSubDelay_apply {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hmc : m < c) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) {u : ℝ}
    (hu : u ∈ Set.Icc (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :
    invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u ∈ Set.Icc 0 t₁ ∧
      subDelayOfVel c x₀ v₀ hT ω i j (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u) = u := by
  set u_fn := subDelayOfVel c x₀ v₀ hT ω i j
  set S : Set ℝ := {r ∈ Set.Icc 0 t₁ | u_fn r ≤ u}
  have hu_cont : ContinuousOn u_fn (Set.Icc 0 t₁) := (continuousOn_delayTime
    (S := Set.Icc 0 T) (T := T) Icc_subset_Iic_self hmc (extPos_lip hsm hic hv₀ hω j)
    ((extPos_continuousOn (x₀ := x₀) hv₀.continuousOn hω i).mono Icc_subset_Iic_self)).1.mono
      (Icc_subset_Icc_right ht₁.2) |> fun hd ↦ continuousOn_id.sub hd
  have hs_mem : sSup S ∈ S :=
    (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨0, ⟨le_rfl, ht₁.1⟩, hu.1⟩ ⟨t₁, fun _ hr ↦ hr.1.2⟩
  refine ⟨hs_mem.1, le_antisymm hs_mem.2 ?_⟩
  by_contra hlt
  have h_lt : u_fn (sSup S) < u := lt_of_not_ge hlt
  have hs_lt_t₁ : sSup S < t₁ := lt_of_le_of_ne hs_mem.1.2 fun heq ↦ by
    have : u_fn (sSup S) < u := h_lt; rw [heq] at this; linarith [hu.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (((hu_cont (sSup S) hs_mem.1).mono (Icc_subset_Icc_left hs_mem.1.1)).eventually
      (gt_mem_nhds h_lt)))
  let r₀ := min (sSup S + δ / 2) t₁
  have hr₀_gt : sSup S < r₀ := lt_min (by linarith) hs_lt_t₁
  exact hr₀_gt.not_ge (le_csSup ⟨t₁, fun _ hr ↦ hr.1.2⟩
    ⟨⟨hs_mem.1.1.trans hr₀_gt.le, min_le_right _ _⟩, (hball (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₀_gt.le)]
      linarith [min_le_left (sSup S + δ / 2) t₁]) ⟨hr₀_gt.le, min_le_right _ _⟩).le⟩)

/-- Interior range and right-inverse property of `invSubDelay` on `(u(0), u(t₁))`. -/
lemma invSubDelay_mem_Ioo {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hmc : m < c) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) {u : ℝ}
    (hu : u ∈ Ioo (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :
    invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u ∈ Ioo 0 t₁ ∧
      subDelayOfVel c x₀ v₀ hT ω i j (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u) = u := by
  obtain ⟨hr, hr_eq⟩ := invSubDelay_apply hsm hmc hic hv₀ hω i j ht₁ (Ioo_subset_Icc_self hu)
  refine ⟨⟨lt_of_le_of_ne hr.1 fun h ↦ ?_, lt_of_le_of_ne hr.2 fun h ↦ ?_⟩, hr_eq⟩
  · have h0 := hr_eq; rw [← h] at h0; linarith [hu.1]
  · have h1 := hr_eq; rw [h] at h1; linarith [hu.2]

private lemma invSubDelay_leftInverse {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Icc 0 t₁) :
    invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) (subDelayOfVel c x₀ v₀ hT ω i j r) = r := by
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith [hs0.trans hsm]
  set u_fn := subDelayOfVel c x₀ v₀ hT ω i j
  have hrT : r ∈ Set.Icc 0 T := Icc_subset_Icc_right ht₁.2 hr
  have h0 := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) hrT hr.1
  have h1 := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j hrT ht₁ hr.2
  have hu_mem : u_fn r ∈ Set.Icc (u_fn 0) (u_fn t₁) :=
    ⟨by nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr hr.1, h0.1],
     by nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr hr.2, h1.1]⟩
  obtain ⟨hs_mem, hs_eq⟩ := invSubDelay_apply hsm hmc hic hv₀ hω i j ht₁ hu_mem
  set r' := invSubDelay t₁ u_fn (u_fn r)
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j
      (Icc_subset_Icc_right ht₁.2 hs_mem) hrT hlt.le
    have : 0 < ((c - m) / (c + m)) * (r - r') := mul_pos (div_pos hcm hcp) (sub_pos.mpr hlt)
    linarith [hb.1]
  · exact heq
  · have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j
      hrT (Icc_subset_Icc_right ht₁.2 hs_mem) hgt.le
    have : 0 < ((c - m) / (c + m)) * (r' - r) := mul_pos (div_pos hcm hcp) (sub_pos.mpr hgt)
    linarith [hb.1]

private lemma invSubDelay_lip {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁))
    (hu₂ : u₂ ∈ Set.Icc (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :
    |invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u₁ -
        invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j) u₂| ≤
      ((c + m) / (c - m)) * |u₁ - u₂| := by
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith [hs0.trans hsm]
  set u_fn := subDelayOfVel c x₀ v₀ hT ω i j
  wlog hle : invSubDelay t₁ u_fn u₁ ≤ invSubDelay t₁ u_fn u₂ generalizing u₁ u₂
  · rw [abs_sub_comm (invSubDelay t₁ u_fn u₁), abs_sub_comm u₁ u₂]
    exact this hu₂ hu₁ (le_of_not_ge hle)
  obtain ⟨hs₁, heq₁⟩ := invSubDelay_apply hsm hmc hic hv₀ hω i j ht₁ hu₁
  obtain ⟨hs₂, heq₂⟩ := invSubDelay_apply hsm hmc hic hv₀ hω i j ht₁ hu₂
  have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j
    (Icc_subset_Icc_right ht₁.2 hs₁) (Icc_subset_Icc_right ht₁.2 hs₂) hle
  rw [heq₁, heq₂] at hb
  have hu_le : u₁ ≤ u₂ := by
    have : 0 ≤ ((c - m) / (c + m)) * (invSubDelay t₁ u_fn u₂ - invSubDelay t₁ u_fn u₁) :=
      mul_nonneg (div_nonneg hcm.le hcp.le) (sub_nonneg.mpr hle)
    linarith [hb.1]
  rw [abs_sub_comm (invSubDelay t₁ u_fn u₁), abs_of_nonneg (sub_nonneg.mpr hle),
    abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hu_le)]
  change invSubDelay t₁ u_fn u₂ - invSubDelay t₁ u_fn u₁ ≤ ((c + m) / (c - m)) * (u₂ - u₁)
  calc
    invSubDelay t₁ u_fn u₂ - invSubDelay t₁ u_fn u₁
        = ((c + m) / (c - m)) *
            (((c - m) / (c + m)) * (invSubDelay t₁ u_fn u₂ - invSubDelay t₁ u_fn u₁)) := by
          field_simp [hcm.ne', hcp.ne']
    _ ≤ ((c + m) / (c - m)) * (u₂ - u₁) :=
        mul_le_mul_of_nonneg_left hb.1 (div_nonneg hcp.le hcm.le)

private lemma invSubDelay_continuousOn {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    ContinuousOn (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j))
      (Set.Icc (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :=
  (LipschitzOnWith.of_dist_le_mul (K := ((c + m) / (c - m)).toNNReal) fun a ha b hb ↦ by
    rw [Real.coe_toNNReal _ (div_nonneg (by linarith [hs0.trans hsm]) (sub_pos.mpr hmc).le),
      Real.dist_eq, Real.dist_eq]
    exact invSubDelay_lip hs0 hsm hmc hic hv₀ hω i j ht₁ ha hb).continuousOn

/-- Nonnegativity and `(c + m) / (c - m)` upper bound on the Doppler Jacobian `invSubDeriv`. -/
lemma invSubDeriv_bounds {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (hu₁_nonpos : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0)
    {u : ℝ}
    (hu : u ∈ Ioo (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :
    let s_fn := invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j)
    0 ≤ invSubDeriv c x₀ v₀ hT ω i j s_fn u ∧
      invSubDeriv c x₀ v₀ hT ω i j s_fn u ≤ (c + m) / (c - m) := by
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith [hs0.trans hsm]
  obtain ⟨hr, hr_eq⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ hu
  have hb := subDelay_denom_bounds hs0 hsm hmc hic hv₀ hω i j
    ⟨hr.1.le, hr.2.le.trans ht₁.2⟩ hr.1 hr_eq (hu.2.le.trans hu₁_nonpos)
  exact ⟨div_nonneg (by linarith [hb.2.2.2.1.1]) (by linarith [hb.2.2.2.2.1]),
    div_le_div₀ hcp.le hb.2.2.2.1.2 hcm hb.2.2.2.2.1⟩

private lemma invSubDelay_hasDerivAt {N d : ℕ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (hu₁_nonpos : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0)
    {u : ℝ}
    (hu : u ∈ Ioo (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁)) :
    let s_fn := invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j)
    HasDerivAt s_fn (invSubDeriv c x₀ v₀ hT ω i j s_fn u) u := by
  intro s_fn
  set u_fn := subDelayOfVel c x₀ v₀ hT ω i j
  obtain ⟨hr_Ioo, hr_eq⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ hu
  have hu_neg : u_fn (s_fn u) < 0 := by
    rw [show u_fn (s_fn u) = u from hr_eq]
    exact hu.2.trans_le hu₁_nonpos
  have hderiv_u := hasDerivAt_subDelayOfVel hs0 hsm hmc hic hv₀ hω i j
    ⟨hr_Ioo.1, hr_Ioo.2.trans_le ht₁.2⟩ hu_neg
  have hb := subDelay_denom_bounds hs0 hsm hmc hic hv₀ hω i j
    ⟨hr_Ioo.1.le, hr_Ioo.2.le.trans ht₁.2⟩ hr_Ioo.1 hr_eq (hu.2.le.trans hu₁_nonpos)
  have hL_pos : 0 < (c + inner ℝ _ (extVel v₀ hT ω i (s_fn u))) / (c + inner ℝ _ (v₀ j u)) :=
    div_pos (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.1.1])
  have hs_cont := ((invSubDelay_continuousOn hs0 hsm hmc hic hv₀ hω i j ht₁) u
    (Ioo_subset_Icc_self hu)).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hleft_inv : ∀ᶠ y in 𝓝 u, u_fn (s_fn y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun y hy ↦
      (invSubDelay_apply hsm hmc hic hv₀ hω i j ht₁ (Ioo_subset_Icc_self hy)).2
  have hderiv_u' : HasDerivAt u_fn ((c + inner ℝ (‖x₀ j u - extPos x₀ v₀ hT ω i (s_fn u)‖⁻¹ •
      (x₀ j u - extPos x₀ v₀ hT ω i (s_fn u))) (extVel v₀ hT ω i (s_fn u))) /
      (c + inner ℝ (‖x₀ j u - extPos x₀ v₀ hT ω i (s_fn u)‖⁻¹ •
      (x₀ j u - extPos x₀ v₀ hT ω i (s_fn u))) (v₀ j u))) (s_fn u) := by
    rw [hr_eq] at hderiv_u; exact hderiv_u
  simpa only [invSubDeriv, inv_div] using
    hderiv_u'.of_local_left_inverse hs_cont hL_pos.ne' hleft_inv

/-- Retarded-time change-of-variables identity on `[0, t₁]` when `subDelayOfVel ... t₁ ≤ 0`. -/
lemma integral_delayed_vel_ic {N d : ℕ} {ψ : ℝ → ℝ} {c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (hu₁_nonpos : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0) :
    let u_fn := subDelayOfVel c x₀ v₀ hT ω i j
    let s_fn := invSubDelay t₁ u_fn
    ∫ r in (0 : ℝ)..t₁,
        ψ ‖extPos x₀ v₀ hT ω j (u_fn r) - extPos x₀ v₀ hT ω i r‖ • v₀ j (u_fn r) =
      ∫ u in (u_fn 0)..(u_fn t₁),
        (ψ (c * (s_fn u - u)) * invSubDeriv c x₀ v₀ hT ω i j s_fn u) • v₀ j u := by
  intro u_fn s_fn
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith [hs0.trans hsm]
  have hu01 : u_fn 0 ≤ u_fn t₁ := by
    have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) ht₁ ht₁.1
    nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr ht₁.1, hb.1]
  have hs_cont : ContinuousOn s_fn (uIcc (u_fn 0) (u_fn t₁)) :=
    uIcc_of_le hu01 ▸ invSubDelay_continuousOn hs0 hsm hmc hic hv₀ hω i j ht₁
  have hs_deriv : ∀ u ∈ Ioo (min (u_fn 0) (u_fn t₁)) (max (u_fn 0) (u_fn t₁)),
      HasDerivAt s_fn (invSubDeriv c x₀ v₀ hT ω i j s_fn u) u := fun u hu ↦ by
    rw [min_eq_left hu01, max_eq_right hu01] at hu
    exact invSubDelay_hasDerivAt hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_nonpos hu
  have hs_nonneg : ∀ u ∈ Ioo (min (u_fn 0) (u_fn t₁)) (max (u_fn 0) (u_fn t₁)),
      0 ≤ invSubDeriv c x₀ v₀ hT ω i j s_fn u := fun u hu ↦ by
    rw [min_eq_left hu01, max_eq_right hu01] at hu
    exact (invSubDeriv_bounds hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_nonpos hu).1
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
    ψ ‖extPos x₀ v₀ hT ω j (u_fn r) - extPos x₀ v₀ hT ω i r‖ • v₀ j (u_fn r)
  have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := u_fn 0)
    (b := u_fn t₁) (f := s_fn) (f' := invSubDeriv c x₀ v₀ hT ω i j s_fn) (g := g)
    hs_cont hs_deriv hs_nonneg
  have h0_inv : s_fn (u_fn 0) = 0 :=
    invSubDelay_leftInverse hs0 hsm hmc hic hv₀ hω i j ht₁ (left_mem_Icc.mpr ht₁.1)
  have ht1_inv : s_fn (u_fn t₁) = t₁ :=
    invSubDelay_leftInverse hs0 hsm hmc hic hv₀ hω i j ht₁ (right_mem_Icc.mpr ht₁.1)
  rw [h0_inv, ht1_inv] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : ∀ᵐ u ∂volume, u ∈ uIoc (u_fn 0) (u_fn t₁) → u ∈ Ioo (u_fn 0) (u_fn t₁) := by
    rw [uIoc_of_le hu01]
    filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ u_fn t₁} = 0)] with u hu hm
    exact ⟨hm.1, lt_of_le_of_ne hm.2 hu⟩
  filter_upwards [hsub] with u hmem hu_ioc
  obtain ⟨hr, hr_eq⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ (hmem hu_ioc)
  have hmul := mul_delayTime_eq (extPos x₀ v₀ hT ω i (s_fn u)) hmc fun a ha b hb ↦
    extPos_lip hsm hic hv₀ hω j a (ha.trans (hr.2.le.trans ht₁.2))
      b (hb.trans (hr.2.le.trans ht₁.2))
  have hdel : delayOfVel c x₀ v₀ hT ω i j (s_fn u) = s_fn u - u := by
    have h := hr_eq; rw [subDelayOfVel_def] at h; linarith
  have hnorm : ‖extPos x₀ v₀ hT ω j u - extPos x₀ v₀ hT ω i (s_fn u)‖ = c * (s_fn u - u) := by
    rw [norm_sub_rev] at hmul; rw [congrArg (extPos x₀ v₀ hT ω j) hr_eq.symm]
    exact hmul.symm.trans (congrArg (c * ·) hdel)
  have hr_eq' : u_fn (s_fn u) = u := hr_eq
  dsimp only [Function.comp_apply, g]
  rw [hr_eq', hnorm, smul_smul, mul_comm (invSubDeriv c x₀ v₀ hT ω i j s_fn u)]

/-- Interval integrability of the Jacobian-transformed delayed initial-velocity integrand. -/
lemma intervalIntegrable_delayed_vel_ic {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (i j : Fin N)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (hu₁_nonpos : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0) :
    let u_fn := subDelayOfVel c x₀ v₀ hT ω i j
    let s_fn := invSubDelay t₁ u_fn
    IntervalIntegrable (fun u ↦ (ψ (c * (s_fn u - u)) *
      invSubDeriv c x₀ v₀ hT ω i j s_fn u) • v₀ j u) volume (u_fn 0) (u_fn t₁) := by
  intro u_fn s_fn
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith
  have hu01 : u_fn 0 ≤ u_fn t₁ := by
    have hb := subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) ht₁ ht₁.1
    nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr ht₁.1, hb.1]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu01, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hs_cont : ContinuousOn s_fn (Ioo (u_fn 0) (u_fn t₁)) :=
    (invSubDelay_continuousOn hs0 hsm hmc hic hv₀ hω i j ht₁).mono Ioo_subset_Icc_self
  have hmaps : MapsTo (fun u ↦ c * (s_fn u - u)) (Ioo (u_fn 0) (u_fn t₁)) (Ici 0) :=
    fun u hu ↦ by
      obtain ⟨hr, _⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ hu
      exact mul_nonneg (hm0.trans hmc.le) (by linarith [hr.1, hu.2, hu₁_nonpos])
  have hψ_cont := hψ.continuousOn.comp (continuousOn_const.mul (hs_cont.sub continuousOn_id)) hmaps
  have hv_cont : ContinuousOn (v₀ j) (Ioo (u_fn 0) (u_fn t₁)) :=
    (hv₀.continuousOn j).mono fun u (hu : u ∈ Ioo (u_fn 0) (u_fn t₁)) ↦ hu.2.le.trans hu₁_nonpos
  have haesm_d : AEStronglyMeasurable (invSubDeriv c x₀ v₀ hT ω i j s_fn)
      (volume.restrict (Ioo (u_fn 0) (u_fn t₁))) :=
    (measurable_deriv s_fn).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        (invSubDelay_hasDerivAt hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_nonpos hu).deriv)
  have haesm : AEStronglyMeasurable
      (fun u ↦ (ψ (c * (s_fn u - u)) * invSubDeriv c x₀ v₀ hT ω i j s_fn u) • v₀ j u)
      (volume.restrict (Ioo (u_fn 0) (u_fn t₁))) :=
    ((hψ_cont.aestronglyMeasurable measurableSet_Ioo).mul haesm_d).smul
      (hv_cont.aestronglyMeasurable measurableSet_Ioo)
  refine (integrableOn_const (C := m * ((c + m) / (c - m)))
    (hs := measure_Ioo_lt_top.ne)).mono' haesm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  obtain ⟨hr, _⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ hu
  have hsd := invSubDeriv_bounds hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_nonpos hu
  have hsu_nn : 0 ≤ c * (s_fn u - u) :=
    mul_nonneg (hm0.trans hmc.le) (by linarith [hr.1, hu.2, hu₁_nonpos])
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hψ.nonneg hsu_nn) hsd.1)]
  calc
    ψ (c * (s_fn u - u)) * invSubDeriv c x₀ v₀ hT ω i j s_fn u * ‖v₀ j u‖
        ≤ (1 * ((c + m) / (c - m))) * m := mul_le_mul
          (mul_le_mul (hψ.le_one hsu_nn) hsd.2 hsd.1 zero_le_one)
          ((hv₀.norm_le j (hu.2.le.trans hu₁_nonpos)).trans hsm) (norm_nonneg _) (by positivity)
    _ = m * ((c + m) / (c - m)) := by ring

/-- Trajectory perturbation bounds on `subDelayOfVel` in both nonpositive and general regimes. -/
lemma subDelayOfVel_abs_sub_le {N d : ℕ} {c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T}
    (hsm : s ≤ m) (hmc : m < c) (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i j : Fin N) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    (subDelayOfVel c x₀ v₀ hT ω i j r ≤ 0 →
      |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| ≤
        r * (c - m)⁻¹ * dist ω κ) ∧
      |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| ≤
        2 * r * (c - m)⁻¹ * dist ω κ := by
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hstab := abs_delayTime_sub_delayTime_le
    (extPos x₀ v₀ hT ω i r) (extPos x₀ v₀ hT κ i r) hmc
    (fun u hu w hw ↦ extPos_lip hsm hic hv₀ hω j u (hu.trans hr.2) w (hw.trans hr.2))
    (fun u hu w hw ↦ extPos_lip hsm hic hv₀ hκ j u (hu.trans hr.2) w (hw.trans hr.2))
  have heq : |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| =
      |delayOfVel c x₀ v₀ hT ω i j r - delayOfVel c x₀ v₀ hT κ i j r| := by
    rw [subDelayOfVel_def, subDelayOfVel_def]
    rw [show (r - delayOfVel c x₀ v₀ hT ω i j r) - (r - delayOfVel c x₀ v₀ hT κ i j r) =
      -(delayOfVel c x₀ v₀ hT ω i j r - delayOfVel c x₀ v₀ hT κ i j r) from by ring, abs_neg]
  have hxi : ‖extPos x₀ v₀ hT ω i r - extPos x₀ v₀ hT κ i r‖ ≤ r * dist ω κ := by
    simpa only [max_eq_left hr.1] using extPos_sub_norm_le hic hv₀.continuousOn hω hκ i hr.2
  have hxj : ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) -
      extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT ω i j r)‖ ≤ r * dist ω κ := by
    have hle_r : subDelayOfVel c x₀ v₀ hT ω i j r ≤ r := sub_delayTime_le c _ _ r
    refine (extPos_sub_norm_le hic hv₀.continuousOn hω hκ j (hle_r.trans hr.2)).trans ?_
    exact mul_le_mul_of_nonneg_right (max_le hle_r hr.1) dist_nonneg
  rw [heq]
  refine ⟨fun hnonpos ↦ ?_, ?_⟩
  · have hnp' : r - delayTime c (extPos x₀ v₀ hT ω j) (extPos x₀ v₀ hT ω i r) r ≤ 0 := hnonpos
    have h0 : ‖extPos x₀ v₀ hT ω j (r - delayTime c (extPos x₀ v₀ hT ω j)
        (extPos x₀ v₀ hT ω i r) r) - extPos x₀ v₀ hT κ j (r - delayTime c
        (extPos x₀ v₀ hT ω j) (extPos x₀ v₀ hT ω i r) r)‖ = 0 := by
      rw [extPos_of_nonpos hT hic ω j hnp', extPos_of_nonpos hT hic κ j hnp', sub_self,
        norm_zero]
    rw [h0, add_zero, div_eq_mul_inv] at hstab
    exact (hstab.trans (mul_le_mul_of_nonneg_right hxi (inv_nonneg.mpr hcm.le))).trans_eq (by ring)
  · rw [div_eq_mul_inv] at hstab
    exact hstab.trans (by
      calc
        (‖extPos x₀ v₀ hT ω i r - extPos x₀ v₀ hT κ i r‖ +
            ‖extPos x₀ v₀ hT ω j (r - delayTime c _ _ r) -
              extPos x₀ v₀ hT κ j (r - delayTime c _ _ r)‖) * (c - m)⁻¹
            ≤ (r * dist ω κ + r * dist ω κ) * (c - m)⁻¹ :=
              mul_le_mul_of_nonneg_right (add_le_add hxi hxj) (inv_nonneg.mpr hcm.le)
        _ = 2 * r * (c - m)⁻¹ * dist ω κ := by ring)

end DelaySubstitution

end Papers.arxiv_2112_12806
