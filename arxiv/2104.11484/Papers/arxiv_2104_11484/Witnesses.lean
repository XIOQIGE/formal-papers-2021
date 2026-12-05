/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongho Chae, In-Jee Jeong, "Preservation of log-Hölder coefficients of the vorticity in the
transport equation", arXiv:2104.11484, https://arxiv.org/abs/2104.11484, DOI:
https://doi.org/10.1016/j.jde.2022.11.017. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2104_11484.Euler3D
public import Papers.arxiv_2104_11484.Transport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rough Euler Witnesses and Curl Sharpness (`arXiv:2104.11484`)

Non-degenerate intended-domain witnesses and sharpness examples accompanying the formalization of
Dongho Chae and In-Jee Jeong, *Preservation of log-Hölder coefficients of the vorticity in the
transport equation* (`arXiv:2104.11484`, J. Differential Equations, 2023):

1. **Rough log-Hölder 2D Euler vorticity witness (`exists_logHolder_euler2D_witness`)**:
   For every $\gamma > 0$, a stationary planar shear flow $u(t, (x_0, x_1)) = (F(x_1), 0)$ on
   `EuclideanSpace ℝ (Fin 2)` with $C^1$ $1$-Lipschitz velocity and rough (non-$C^1$) vorticity
   $\omega(t, (x_0, x_1)) = ((1/2) \log(e^2 + x_1^{-2}))^{-\gamma}$ (set to $0$ on $x_1 = 0$),
   satisfying `IsEuler2DVorticityOn`, `IsLagrangianEuler2DVorticityOn`, dense regular trajectories,
   and exact nontrivial log-Hölder preservation
   $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1 =
   \sup_x [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}$ (strictly positive and finite).
2. **Rough $\beta$-Hölder 2D Euler vorticity witness (`exists_holder_euler2D_witness`)**:
   For every $\beta \in (0, 1)$, a stationary planar shear flow with $C^1$ $1$-Lipschitz velocity
   and rough (non-$C^1$) vorticity $\omega(t, (x_0, x_1)) = |x_1|^\beta / (1 + |x_1|^\beta)$,
   satisfying `IsEuler2DVorticityOn`, `IsLagrangianEuler2DVorticityOn`, and
   $[\omega(\cdot, t)]_{\beta; \varphi(0, t)} = 1 = [\omega_0]_{\beta; 0}$.
3. **Rough log-Hölder 3D Euler vorticity witness (`exists_logHolder_euler3D_witness`)**:
   For every $0 < \gamma < \gamma_1 \le 2\gamma$, a stationary 3D shear flow
   $u(t, (x_0, x_1, x_2)) = (F(x_1), 0, 0)$ with $C^1$ $1$-Lipschitz velocity, jointly continuous
   spatial Jacobian $D_x u$, and rough (non-$C^1$) vorticity
   $\omega(t, x) = (0, 0, ((1/2)\log(e^2 + x_1^{-2}))^{-\gamma})$, satisfying
   `IsEuler3DVorticityOn`, `IsLagrangianEuler3DVorticityOn`, dense regular trajectories, the
   product vortex-stretching domination hypothesis at every $x_0 \in \mathbb{R}^3$, and exact
   nontrivial preservation $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1 =
   \sup_x [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}$.
4. **Sharpness of the curl-to-gradient constant `2` (`norm_spatialCurl_rigidRotation_eq_two`)**:
   The planar rigid rotation $v(x_0, x_1, x_2) = (-x_1, x_0, 0)$ satisfies $\|D v(0)\| = 1$ and
   $\|\nabla \times v(0)\| = 2$.

## Main declarations

* `Papers.arxiv_2104_11484.exists_logHolder_euler2D_witness`
* `Papers.arxiv_2104_11484.exists_holder_euler2D_witness`
* `Papers.arxiv_2104_11484.exists_logHolder_euler3D_witness`
* `Papers.arxiv_2104_11484.norm_spatialCurl_rigidRotation_eq_two`

## Source correspondence

* `main.tex`:
  * Theorem 1.1, Corollary 1.2, Remark 1.1, and Theorem 1.3 intended-domain non-degeneracy
    witnesses: `exists_logHolder_euler2D_witness`, `exists_holder_euler2D_witness`,
    `exists_logHolder_euler3D_witness`.
  * Section 2 curl-to-gradient sharpness: `norm_spatialCurl_rigidRotation_eq_two`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_11484

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Analytic helpers and rough 1D shear profiles -/

section Profiles

private lemma contDiffAt_one_of_eventually_hasDerivAt {f d : ℝ → ℝ} {s : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hs : s ∈ U) (hd : ∀ y ∈ U, HasDerivAt f (d y) y)
    (hcont : ContinuousOn d U) : ContDiffAt ℝ 1 f s := by
  have h1 : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
  rw [h1, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ d y • ContinuousLinearMap.id ℝ ℝ,
    ⟨U, hU.mem_nhds hs, fun y hy ↦ (hd y hy).hasFDerivAt.congr_fderiv (by ext; simp)⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨U, hU.mem_nhds hs, hcont.smul continuousOn_const⟩

private lemma tendsto_mul_log_rpow_zero (γ : ℝ) :
    Tendsto (fun s : ℝ ↦ s * (Real.log (1 / s)) ^ γ) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun y : ℝ ↦ (Real.log y) ^ γ / y ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop γ zero_lt_one).tendsto_div_nhds_zero
  refine (hpow.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_one, one_div, div_inv_eq_mul, mul_comm]

private lemma exists_bound_div_logHolderModulus (γ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo (0 : ℝ) (1 / Real.exp 1), s / logHolderModulus γ s ≤ M := by
  have htend := tendsto_mul_log_rpow_zero γ
  obtain ⟨δ, hδ_pos, hδ_bound⟩ : ∃ δ > 0,
      ∀ s ∈ Ioo (0 : ℝ) δ, s * (Real.log (1 / s)) ^ γ ≤ 1 := by
    have hev := htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun s hs ↦ (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1).le⟩
  set δ' : ℝ := min (δ / 2) (1 / (2 * Real.exp 1))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by positivity)
  have hδ'_lt_δ : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hcont_tail : ContinuousOn (fun s : ℝ ↦ s * (Real.log (1 / s)) ^ γ)
      (Icc δ' (1 / Real.exp 1)) := by
    intro s hs
    have hs_pos : 0 < s := hδ'_pos.trans_le hs.1
    have hlog_ge : 1 ≤ Real.log (1 / s) := by
      rw [one_div, Real.log_inv]
      have hle : Real.log s ≤ -1 := by
        have h1 := Real.log_le_log hs_pos hs.2
        rwa [one_div, Real.log_inv, Real.log_exp] at h1
      linarith
    have hlog_pos : 0 < Real.log (1 / s) := zero_lt_one.trans_le hlog_ge
    refine ContinuousAt.continuousWithinAt ?_
    have hlog_cont : ContinuousAt (fun r ↦ Real.log (1 / r)) s :=
      (Real.continuousAt_log (one_div_pos.mpr hs_pos).ne').comp
        (continuousAt_const.div continuousAt_id hs_pos.ne')
    exact continuousAt_id.mul (hlog_cont.rpow continuousAt_const (Or.inl hlog_pos.ne'))
  obtain ⟨M_tail, hM_tail⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_tail
  refine ⟨max 1 (max M_tail 0), by positivity, fun s hs ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / s) := by
    refine Real.log_pos ?_; rw [one_lt_div hs.1]
    have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact hs.2.trans ((div_lt_one (Real.exp_pos 1)).mpr he)
  have hrew : s / logHolderModulus γ s = s * (Real.log (1 / s)) ^ γ := by
    rw [logHolderModulus_def, Real.rpow_neg hlog_pos.le, div_inv_eq_mul]
  rw [hrew]
  by_cases hlt : s < δ'
  · exact (hδ_bound s ⟨hs.1, hlt.trans hδ'_lt_δ⟩).trans (le_max_left _ _)
  · push Not at hlt
    have hmem : s ∈ Icc δ' (1 / Real.exp 1) := ⟨hlt, hs.2.le⟩
    have h1 : ‖s * (Real.log (1 / s)) ^ γ‖ ≤ M_tail := hM_tail s hmem
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma logHolderCoeff_eq_zero_of_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x₀ : E} (hg : DifferentiableAt ℝ g x₀) (γ : ℝ) :
    logHolderCoeff γ g x₀ = 0 := by
  obtain ⟨C, hC_ev⟩ := hg.hasFDerivAt.isBigO_sub.bound
  rw [Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hC_ev
  have hC_nn : 0 ≤ max C 1 := by positivity
  have hC_pos : 0 < max C 1 := by positivity
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hev := (tendsto_mul_log_rpow_zero γ).eventually
    (Iio_mem_nhds (div_pos (NNReal.coe_pos.mpr hε) hC_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
  set r : ℝ := min δ (min r₁ (1 / 2))
  have hr_pos : 0 < r := lt_min hδ_pos (lt_min hr₁_pos (by norm_num))
  rw [logHolderCoeff_def, modulusCoeff_def]
  refine iInf₂_le_of_le r hr_pos ?_
  refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
  have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
  have hdx_δ : dist x x₀ < δ := (mem_ball.mp hx).trans_le (min_le_left _ _)
  have hdx_r1 : dist x x₀ < r₁ :=
    (mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdx_half : dist x x₀ < 1 / 2 :=
    (mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_pos : 0 < Real.log (1 / dist x x₀) :=
    Real.log_pos ((one_lt_div hdx_pos).mpr (by linarith))
  have hmod_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_pos _
  have hlip : ‖g x - g x₀‖ ≤ max C 1 * dist x x₀ := by
    have h1 := hδ hdx_δ
    rw [dist_eq_norm]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hr1_lt : dist x x₀ * (Real.log (1 / dist x x₀)) ^ γ < (ε : ℝ) / max C 1 :=
    hr₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hdx_pos]; exact hdx_r1) hdx_pos
  have hquot : ‖g x - g x₀‖ / logHolderModulus γ (dist x x₀) ≤ (ε : ℝ) := by
    calc ‖g x - g x₀‖ / logHolderModulus γ (dist x x₀)
      _ ≤ (max C 1 * dist x x₀) / logHolderModulus γ (dist x x₀) :=
          div_le_div_of_nonneg_right hlip hmod_pos.le
      _ = max C 1 * (dist x x₀ * (Real.log (1 / dist x x₀)) ^ γ) := by
          rw [logHolderModulus_def, Real.rpow_neg hlog_pos.le, mul_div_assoc, div_inv_eq_mul]
      _ ≤ max C 1 * ((ε : ℝ) / max C 1) := mul_le_mul_of_nonneg_left hr1_lt.le hC_nn
      _ = (ε : ℝ) := mul_div_cancel₀ _ hC_pos.ne'
  exact (ENNReal.ofReal_le_ofReal hquot).trans_eq (ENNReal.ofReal_coe_nnreal)

private lemma holderCoeff_eq_zero_of_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x₀ : E} (hg : DifferentiableAt ℝ g x₀) {β : ℝ} (hβ1 : β < 1) :
    holderCoeff β g x₀ = 0 := by
  obtain ⟨C, hC_ev⟩ := hg.hasFDerivAt.isBigO_sub.bound
  rw [Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hC_ev
  have hC_nn : 0 ≤ max C 1 := by positivity
  have hC_pos : 0 < max C 1 := by positivity
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have htend : Tendsto (fun s : ℝ ↦ s ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ (1 - β)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - β))) :=
      (Real.continuous_rpow_const (sub_pos.mpr hβ1).le).continuousAt.tendsto
    rw [Real.zero_rpow (sub_pos.mpr hβ1).ne'] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := htend.eventually (Iio_mem_nhds (div_pos (NNReal.coe_pos.mpr hε) hC_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
  set r : ℝ := min δ r₁
  have hr_pos : 0 < r := lt_min hδ_pos hr₁_pos
  rw [holderCoeff_def, modulusCoeff_def]
  refine iInf₂_le_of_le r hr_pos ?_
  refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
  have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
  have hdx_δ : dist x x₀ < δ := (mem_ball.mp hx).trans_le (min_le_left _ _)
  have hdx_r1 : dist x x₀ < r₁ := (mem_ball.mp hx).trans_le (min_le_right _ _)
  have hlip : ‖g x - g x₀‖ ≤ max C 1 * dist x x₀ := by
    have h1 := hδ hdx_δ
    rw [dist_eq_norm]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hr1_lt : (dist x x₀) ^ (1 - β) < (ε : ℝ) / max C 1 :=
    hr₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hdx_pos]; exact hdx_r1) hdx_pos
  have hquot : ‖g x - g x₀‖ / (dist x x₀) ^ β ≤ (ε : ℝ) := by
    calc ‖g x - g x₀‖ / (dist x x₀) ^ β
      _ ≤ (max C 1 * dist x x₀) / (dist x x₀) ^ β :=
          div_le_div_of_nonneg_right hlip (Real.rpow_pos_of_pos hdx_pos β).le
      _ = max C 1 * (dist x x₀) ^ (1 - β) := by
          rw [mul_div_assoc, Real.rpow_sub hdx_pos, Real.rpow_one]
      _ ≤ max C 1 * ((ε : ℝ) / max C 1) := mul_le_mul_of_nonneg_left hr1_lt.le hC_nn
      _ = (ε : ℝ) := mul_div_cancel₀ _ hC_pos.ne'
  exact (ENNReal.ofReal_le_ofReal hquot).trans_eq (ENNReal.ofReal_coe_nnreal)

/-- Smooth-off-zero log-Hölder profile $f_\gamma(s) = ((1/2) \log(e^2 + s^{-2}))^{-\gamma}$ for
$s \neq 0$, $f_\gamma(0) = 0$. -/
private def smoothLogProfile (γ s : ℝ) : ℝ :=
  if s = 0 then 0 else ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2)) ^ (-γ)

private lemma smoothLogProfile_zero (γ : ℝ) : smoothLogProfile γ 0 = 0 := by
  simp [smoothLogProfile]

private lemma half_log_exp2_add_inv_sq_gt_one {s : ℝ} (hs : s ≠ 0) :
    1 < (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2) := by
  have hsq : 0 < 1 / s ^ 2 := by positivity
  have hlt : Real.exp 2 < Real.exp 2 + 1 / s ^ 2 := lt_add_of_pos_right _ hsq
  have hlog : 2 < Real.log (Real.exp 2 + 1 / s ^ 2) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (Real.exp 2 + 1 / s ^ 2) := Real.log_lt_log (Real.exp_pos 2) hlt
  linarith

private lemma smoothLogProfile_nonneg (γ s : ℝ) : 0 ≤ smoothLogProfile γ s := by
  by_cases hs : s = 0
  · simp [smoothLogProfile, hs]
  · simp only [smoothLogProfile, hs, ↓reduceIte]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans (half_log_exp2_add_inv_sq_gt_one hs)) _).le

private lemma smoothLogProfile_le_one {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    smoothLogProfile γ s ≤ 1 := by
  by_cases hs : s = 0
  · simp [smoothLogProfile, hs]
  · simp only [smoothLogProfile, hs, ↓reduceIte]
    have hgt := half_log_exp2_add_inv_sq_gt_one hs
    calc ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2)) ^ (-γ)
      _ ≤ (1 : ℝ) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le (neg_nonpos.mpr hγ.le)
      _ = 1 := Real.one_rpow _

private lemma smoothLogProfile_le_logHolderModulus {γ s : ℝ} (hγ : 0 < γ)
    (hs0 : s ≠ 0) (hs1 : |s| < 1) :
    smoothLogProfile γ s ≤ logHolderModulus γ |s| := by
  simp only [smoothLogProfile, hs0, ↓reduceIte, logHolderModulus_def]
  have habs_pos : 0 < |s| := abs_pos.mpr hs0
  have hlog_pos : 0 < Real.log (1 / |s|) := Real.log_pos ((one_lt_div habs_pos).mpr hs1)
  have hbase_le : Real.log (1 / |s|) ≤ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2) := by
    have hsq : (1 / |s|) ^ 2 ≤ Real.exp 2 + 1 / s ^ 2 := by
      have h1 : (1 / |s|) ^ 2 = 1 / s ^ 2 := by rw [div_pow, one_pow, sq_abs]
      rw [h1]; linarith [Real.exp_pos 2]
    have hlog_le := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  exact Real.rpow_le_rpow_of_nonpos hlog_pos hbase_le (neg_nonpos.mpr hγ.le)

private lemma contDiffAt_smoothLogProfile (γ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 1 (smoothLogProfile γ) s := by
  let d : ℝ → ℝ := fun y ↦
    (-γ) * ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / y ^ 2)) ^ (-γ - 1) *
      ((1 / 2 : ℝ) * ((-2 / y ^ 3) / (Real.exp 2 + 1 / y ^ 2)))
  refine contDiffAt_one_of_eventually_hasDerivAt (U := {0}ᶜ) (d := d) isOpen_compl_singleton hs
    ?_ ?_
  · intro y hy
    have hy_ne : y ≠ 0 := hy
    have hbase_pos : 0 < (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / y ^ 2) :=
      zero_lt_one.trans (half_log_exp2_add_inv_sq_gt_one hy_ne)
    have harg_pos : 0 < Real.exp 2 + 1 / y ^ 2 := by positivity
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp 2 + 1 / z ^ 2) (-2 / y ^ 3) y := by
      have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have hdiv : HasDerivAt (fun z : ℝ ↦ 1 / z ^ 2) (-2 / y ^ 3) y := by
        have h := (hasDerivAt_const y (1 : ℝ)).div hpow (pow_ne_zero 2 hy_ne)
        convert h using 1
        field_simp [hy_ne]
        ring
      have hadd := (hasDerivAt_const y (Real.exp 2)).add hdiv
      convert hadd using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.log (Real.exp 2 + 1 / z ^ 2))
        ((-2 / y ^ 3) / (Real.exp 2 + 1 / y ^ 2)) y := h1.log harg_pos.ne'
    have h3 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / z ^ 2))
        ((1 / 2 : ℝ) * ((-2 / y ^ 3) / (Real.exp 2 + 1 / y ^ 2))) y := h2.const_mul (1 / 2)
    have h4 : HasDerivAt (fun z : ℝ ↦ ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / z ^ 2)) ^ (-γ))
        (d y) y := by
      have h := h3.rpow_const (p := -γ) (Or.inl hbase_pos.ne')
      convert h using 1
      dsimp only [d]
      ring
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    simp [smoothLogProfile, show z ≠ 0 from hz]
  · intro y hy
    have hy_ne : y ≠ 0 := hy
    have hbase_pos : 0 < (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / y ^ 2) :=
      zero_lt_one.trans (half_log_exp2_add_inv_sq_gt_one hy_ne)
    have harg_pos : 0 < Real.exp 2 + 1 / y ^ 2 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    have harg_cont : ContinuousAt (fun z : ℝ ↦ Real.exp 2 + 1 / z ^ 2) y :=
      continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy_ne))
    have hlog_cont : ContinuousAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / z ^ 2)) y :=
      continuousAt_const.mul
        (ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ Real.exp 2 + 1 / z ^ 2)
          (Real.continuousAt_log harg_pos.ne') harg_cont)
    have hpow_cont : ContinuousAt
        (fun z : ℝ ↦ ((1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / z ^ 2)) ^ (-γ - 1)) y :=
      hlog_cont.rpow continuousAt_const (Or.inl hbase_pos.ne')
    have hfrac_cont : ContinuousAt
        (fun z : ℝ ↦ (-2 / z ^ 3) / (Real.exp 2 + 1 / z ^ 2)) y :=
      (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hy_ne)).div
        harg_cont harg_pos.ne'
    exact (continuousAt_const.mul hpow_cont).mul (continuousAt_const.mul hfrac_cont)

private lemma continuous_smoothLogProfile {γ : ℝ} (hγ : 0 < γ) :
    Continuous (smoothLogProfile γ) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, smoothLogProfile_zero]
    have hsq_tend : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ≠ 0) ↦ sq_pos_of_ne_zero hy)
    have hinv_tend : Tendsto (fun y : ℝ ↦ 1 / y ^ 2) (𝓝[≠] (0 : ℝ)) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsq_tend
    have harg_tend : Tendsto (fun y : ℝ ↦ Real.exp 2 + 1 / y ^ 2) (𝓝[≠] (0 : ℝ)) atTop :=
      tendsto_const_nhds.add_atTop hinv_tend
    have hlog_tend :
        Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / y ^ 2))
          (𝓝[≠] (0 : ℝ)) atTop :=
      (Real.tendsto_log_atTop.comp harg_tend).const_mul_atTop (by norm_num)
    have hpow_tend : Tendsto (smoothLogProfile γ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop hγ).comp hlog_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      simp [smoothLogProfile, hy]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.mp hpow_tend ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy
    by_cases hy0 : y = 0
    · simp [hy0, smoothLogProfile_zero, hε]
    · exact hy hy0
  · exact (contDiffAt_smoothLogProfile γ hs).continuousAt

private lemma tendsto_smoothLogProfile_div_logHolderModulus (γ : ℝ) :
    Tendsto (fun s : ℝ ↦ smoothLogProfile γ s / logHolderModulus γ s) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / s)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hnum : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp 2 * s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 + Real.exp 2 * s ^ 2) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (((continuous_id (X := ℝ)).pow 2).tendsto 0)))
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto
      (fun s : ℝ ↦ Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s)))
      (𝓝[>] 0) (𝓝 0) :=
    hnum.div_atTop (hlog.const_mul_atTop two_pos)
  have hbase : Tendsto
      (fun s : ℝ ↦ 1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hrpow : Tendsto
      (fun s : ℝ ↦ (1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s))) ^ (-γ))
      (𝓝[>] 0) (𝓝 1) := by
    have h := hbase.rpow (tendsto_const_nhds (x := -γ)) (Or.inl one_ne_zero)
    simpa only [Real.one_rpow] using h
  refine hrpow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hlog_pos : 0 < Real.log (1 / s) := Real.log_pos ((one_lt_div hs.1).mpr (by linarith [hs.2]))
  have hprod : Real.exp 2 + 1 / s ^ 2 = (1 / s) ^ 2 * (1 + Real.exp 2 * s ^ 2) := by
    field_simp [hs_ne]; ring
  have hlog_eq : (1 / 2 : ℝ) * Real.log (Real.exp 2 + 1 / s ^ 2) =
      Real.log (1 / s) * (1 + Real.log (1 + Real.exp 2 * s ^ 2) / (2 * Real.log (1 / s))) := by
    rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    field_simp [hlog_pos.ne']
  simp only [smoothLogProfile, hs_ne, ↓reduceIte, logHolderModulus_def]
  rw [hlog_eq, Real.mul_rpow hlog_pos.le (by
    have hnn : 0 ≤ Real.log (1 + Real.exp 2 * s ^ 2) :=
      Real.log_nonneg (by nlinarith [Real.exp_pos 2, sq_nonneg s])
    positivity)]
  have hmod_ne : (Real.log (1 / s)) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
  field_simp [hmod_ne]

/-- Smooth-off-zero $\beta$-Hölder profile $h_\beta(s) = |s|^\beta / (1 + |s|^\beta)$. -/
private def smoothHolderProfile (β s : ℝ) : ℝ := |s| ^ β / (1 + |s| ^ β)

private lemma smoothHolderProfile_zero {β : ℝ} (hβ : 0 < β) : smoothHolderProfile β 0 = 0 := by
  simp [smoothHolderProfile, Real.zero_rpow hβ.ne']

private lemma smoothHolderProfile_nonneg (β s : ℝ) : 0 ≤ smoothHolderProfile β s := by
  have h := Real.rpow_nonneg (abs_nonneg s) β
  exact div_nonneg h (by linarith)

private lemma smoothHolderProfile_le_one (β s : ℝ) : smoothHolderProfile β s ≤ 1 := by
  have h := Real.rpow_nonneg (abs_nonneg s) β
  exact (div_le_one (by linarith)).mpr (by linarith)

private lemma continuous_smoothHolderProfile {β : ℝ} (hβ : 0 < β) :
    Continuous (smoothHolderProfile β) := by
  have hpow : Continuous (fun s : ℝ ↦ |s| ^ β) :=
    (Real.continuous_rpow_const hβ.le).comp continuous_abs
  exact hpow.div (continuous_const.add hpow) fun s ↦ by
    have := Real.rpow_nonneg (abs_nonneg s) β; linarith

private lemma contDiffAt_smoothHolderProfile (β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 1 (smoothHolderProfile β) s := by
  let d : ℝ → ℝ := fun y ↦
    (β * |y| ^ (β - 1) * (if 0 < y then (1 : ℝ) else -1)) / (1 + |y| ^ β) ^ 2
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine contDiffAt_one_of_eventually_hasDerivAt (U := Iio 0) (d := d) isOpen_Iio hneg ?_ ?_
    · intro y (hy : y < 0)
      have habs : HasDerivAt (fun z : ℝ ↦ |z|) (-1) y := by
        refine (hasDerivAt_id y).neg.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds hy] with z (hz : z < 0)
        exact abs_of_neg hz
      have hpow := habs.rpow_const (p := β) (Or.inl (abs_pos.mpr hy.ne).ne')
      have hden_pos : 0 < 1 + |y| ^ β := by
        have := Real.rpow_nonneg (abs_nonneg y) β; linarith
      have hdiv := hpow.div ((hasDerivAt_const y (1 : ℝ)).add hpow) hden_pos.ne'
      refine hdiv.congr_deriv ?_
      simp only [d, Pi.add_apply, not_lt.mpr hy.le, ↓reduceIte, zero_add]
      ring
    · intro y (hy : y < 0)
      have hpow_cont : ContinuousOn (fun z : ℝ ↦ |z| ^ β) (Iio 0) := fun z hz ↦
        (continuous_abs.continuousAt.rpow continuousAt_const
          (Or.inl (abs_pos.mpr (ne_of_lt hz)).ne')).continuousWithinAt
      have hpow1_cont : ContinuousOn (fun z : ℝ ↦ |z| ^ (β - 1)) (Iio 0) := fun z hz ↦
        (continuous_abs.continuousAt.rpow continuousAt_const
          (Or.inl (abs_pos.mpr (ne_of_lt hz)).ne')).continuousWithinAt
      have heq : EqOn d (fun z ↦ (β * |z| ^ (β - 1) * (-1)) / (1 + |z| ^ β) ^ 2) (Iio 0) :=
        fun z hz ↦ by simp [d, not_lt.mpr (le_of_lt hz)]
      exact (((continuousOn_const.mul hpow1_cont).mul continuousOn_const).div
        ((continuousOn_const.add hpow_cont).pow 2) (fun z _ ↦ by
          have hnn : 0 ≤ |z| ^ β := Real.rpow_nonneg (abs_nonneg z) β
          exact pow_ne_zero 2 (show (1 : ℝ) + |z| ^ β ≠ 0 by linarith))).congr heq y hy
  · refine contDiffAt_one_of_eventually_hasDerivAt (U := Ioi 0) (d := d) isOpen_Ioi hpos ?_ ?_
    · intro y (hy : 0 < y)
      have habs : HasDerivAt (fun z : ℝ ↦ |z|) 1 y := by
        refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hy] with z (hz : 0 < z)
        exact abs_of_pos hz
      have hpow := habs.rpow_const (p := β) (Or.inl (abs_pos.mpr hy.ne').ne')
      have hden_pos : 0 < 1 + |y| ^ β := by
        have := Real.rpow_nonneg (abs_nonneg y) β; linarith
      have hdiv := hpow.div ((hasDerivAt_const y (1 : ℝ)).add hpow) hden_pos.ne'
      refine hdiv.congr_deriv ?_
      simp only [d, Pi.add_apply, hy, ↓reduceIte, zero_add]
      ring
    · intro y (hy : 0 < y)
      have hpow_cont : ContinuousOn (fun z : ℝ ↦ |z| ^ β) (Ioi 0) := fun z hz ↦
        (continuous_abs.continuousAt.rpow continuousAt_const
          (Or.inl (abs_pos.mpr (ne_of_gt hz)).ne')).continuousWithinAt
      have hpow1_cont : ContinuousOn (fun z : ℝ ↦ |z| ^ (β - 1)) (Ioi 0) := fun z hz ↦
        (continuous_abs.continuousAt.rpow continuousAt_const
          (Or.inl (abs_pos.mpr (ne_of_gt hz)).ne')).continuousWithinAt
      have heq : EqOn d (fun z ↦ (β * |z| ^ (β - 1) * 1) / (1 + |z| ^ β) ^ 2) (Ioi 0) :=
        fun z hz ↦ by simp [d, show 0 < z from hz]
      exact (((continuousOn_const.mul hpow1_cont).mul continuousOn_const).div
        ((continuousOn_const.add hpow_cont).pow 2) (fun z _ ↦ by
          have hnn : 0 ≤ |z| ^ β := Real.rpow_nonneg (abs_nonneg z) β
          exact pow_ne_zero 2 (show (1 : ℝ) + |z| ^ β ≠ 0 by linarith))).congr heq y hy

/-- Antiderivative $F(y) = -\int_0^y f(s)\,ds$ of a continuous bounded shear vorticity profile. -/
private def shearPrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ := -∫ s in (0 : ℝ)..y, f s

private lemma hasDerivAt_shearPrimitive {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (shearPrimitive f) (-f y) y :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).neg

private lemma abs_shearPrimitive_sub_le {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ 1) (y₁ y₂ : ℝ) :
    |shearPrimitive f y₁ - shearPrimitive f y₂| ≤ |y₁ - y₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := shearPrimitive f)
    (fun x _ ↦ (hasDerivAt_shearPrimitive hf x).differentiableAt)
    (fun x _ ↦ by
      rw [(hasDerivAt_shearPrimitive hf x).deriv, norm_neg, Real.norm_of_nonneg (hf_nn x)]
      exact hf_le x)
    (mem_univ y₂) (mem_univ y₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma dense_coord1_ne_zero {n : ℕ} (hn : 1 < n) :
    Dense {x : EuclideanSpace ℝ (Fin n) | x ⟨1, hn⟩ ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : x ⟨1, hn⟩ ≠ 0
  · exact ⟨x, mem_ball_self hε, hx⟩
  · push Not at hx
    let y : EuclideanSpace ℝ (Fin n) := x + EuclideanSpace.single ⟨1, hn⟩ (ε / 2)
    refine ⟨y, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hsub : y - x = EuclideanSpace.single ⟨1, hn⟩ (ε / 2) := by simp [y]
      rw [hsub, PiLp.norm_single, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    · simp [y, hx, (half_pos hε).ne']

end Profiles

/-! ### 2. Stationary 2D Euler shear construction and rough witnesses -/

section RoughEuler2DWitnesses

private lemma stationary_shear2D_data {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ 1) (hf_cd : ∀ s ≠ 0, ContDiffAt ℝ 1 f s) :
    let u : ℝ → E₂ → E₂ := fun _ x ↦ TauCeti.PDE.planarShearVelocity (shearPrimitive f) x
    let ω₀ : E₂ → ℝ := fun x ↦ f (x 1)
    let ωv : ℝ → E₂ → ℝ := fun _ x ↦ f (x 1)
    let S : Set (ℝ × E₂) := {p : ℝ × E₂ | p.2 1 = 0}
    ∃ hu : ODE.IsCaratheodoryLipschitzOn u 0 1 (fun _ ↦ 1),
      (∀ x : E₂, ∀ t ∈ Icc (0 : ℝ) 1, (particleFlow hu x t) 1 = x 1) ∧
      (∀ t : ℝ, ∀ x : E₂, fderiv ℝ (u t) x = (-f (x 1)) •
        ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 0 (1 : ℝ)))) ∧
      ContinuousOn (fun p : ℝ × E₂ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
      IsEuler2DVorticityOn ω₀ 2 S u ωv ∧
      Dense {x : E₂ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} ∧
      IsLagrangianEuler2DVorticityOn ω₀ 1 u hu ωv := by
  intro u ω₀ ωv S
  have hu_lip : ∀ x y : E₂, ‖u 0 x - u 0 y‖ ≤ 1 * ‖x - y‖ := by
    intro x y
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [u, PiLp.sub_apply, TauCeti.PDE.planarShearVelocity_apply_zero,
      TauCeti.PDE.planarShearVelocity_apply_one, sub_self, Real.norm_eq_abs, abs_zero,
      sq_abs, zero_pow two_ne_zero, add_zero]
    have hF := abs_shearPrimitive_sub_le hf_cont hf_nn hf_le (x 1) (y 1)
    have hsq : (shearPrimitive f (x 1) - shearPrimitive f (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      rw [← sq_abs (shearPrimitive f (x 1) - shearPrimitive f (y 1)), ← sq_abs (x 1 - y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hF 2
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hu : ODE.IsCaratheodoryLipschitzOn u 0 1 (fun _ ↦ 1) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨zero_le_one, continuousOn_const.integrableOn_Icc,
      Eventually.of_forall fun _ ↦ zero_le_one,
      fun _ ↦ aestronglyMeasurable_const, continuousOn_const.integrableOn_Icc,
      Eventually.of_forall fun _ x y ↦ hu_lip x y⟩
  have hflow_eq : ∀ x : E₂, ∀ t ∈ Icc (0 : ℝ) 1,
      particleFlow hu x t = x + (t * shearPrimitive f (x 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro x t ht
    let ψ : ℝ → E₂ := fun r ↦ x + (r * shearPrimitive f (x 1)) • EuclideanSpace.single 0 (1 : ℝ)
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
    have hψ_sol : ∀ r ∈ Icc (0 : ℝ) 1, ψ r = x + ∫ s in (0 : ℝ)..r, u s (ψ s) := by
      intro r _
      have hu_ψ : ∀ s : ℝ,
          u s (ψ s) = shearPrimitive f (x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
        intro s
        have hs1 : (ψ s) 1 = x 1 := by simp [ψ]
        ext i; fin_cases i
        · simp [u, TauCeti.PDE.planarShearVelocity_apply_zero, hs1]
        · simp [u, TauCeti.PDE.planarShearVelocity_apply_one]
      rw [intervalIntegral.integral_congr (fun s _ ↦ hu_ψ s), intervalIntegral.integral_const,
        sub_zero, smul_smul]
    exact (hu.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont hψ_sol ht).symm
  have hflow1 : ∀ x : E₂, ∀ t ∈ Icc (0 : ℝ) 1, (particleFlow hu x t) 1 = x 1 := by
    intro x t ht; rw [hflow_eq x t ht]; simp
  have hu_hasFDeriv : ∀ (t : ℝ) (x : E₂),
      HasFDerivAt (u t) ((-f (x 1)) •
        ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 0 (1 : ℝ)))) x := by
    intro t x
    have hproj : HasFDerivAt (fun y : E₂ ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).hasFDerivAt
    have hF_x := (hasDerivAt_shearPrimitive hf_cont (x 1)).comp_hasFDerivAt x hproj
    have hsmul := hF_x.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hfun : (fun y : E₂ ↦ shearPrimitive f (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        u t := by
      ext y i; fin_cases i
      · simp [u, TauCeti.PDE.planarShearVelocity_apply_zero]
      · simp [u, TauCeti.PDE.planarShearVelocity_apply_one]
    change HasFDerivAt (fun y : E₂ ↦ shearPrimitive f (y 1) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) _ x at hsmul
    rw [hfun] at hsmul
    exact hsmul.congr_fderiv (by ext v i; simp)
  have hfderiv_u : ∀ (t : ℝ) (x : E₂), fderiv ℝ (u t) x = (-f (x 1)) •
      ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 (1 : ℝ))) := fun t x ↦ (hu_hasFDeriv t x).fderiv
  have hdu_cont : ContinuousOn (fun p : ℝ × E₂ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) := by
    simp_rw [hfderiv_u]
    exact ((hf_cont.comp ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).continuous.comp
      continuous_snd)).neg.smul continuous_const).continuousOn
  have heuler : IsEuler2DVorticityOn ω₀ 2 S u ωv := by
    have hω_cont : Continuous (Function.uncurry ωv) :=
      hf_cont.comp ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).continuous.comp continuous_snd)
    have hproj_cd : ContDiff ℝ 1 (fun p : ℝ × E₂ ↦ p.2 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ E₂)).contDiff
    refine ⟨⟨by norm_num, fun _ ↦ rfl, hω_cont.continuousOn, ?_, ?_⟩, fun t _ ↦ ⟨?_, fun x ↦ ?_⟩⟩
    · intro p hp
      have hp1 : p.2 1 ≠ 0 := hp.2
      exact ContDiffAt.comp (g := f) (f := fun q : ℝ × E₂ ↦ q.2 1) p
        (hf_cd (p.2 1) hp1) hproj_cd.contDiffAt
    · intro t _ x hnotS
      have hx1 : x 1 ≠ 0 := hnotS
      have hproj_has : HasFDerivAt (fun q : ℝ × E₂ ↦ q.2 1)
          ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ E₂)) (t, x) :=
        ((EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ E₂)).hasFDerivAt
      have hf_diff : DifferentiableAt ℝ f (x 1) := (hf_cd (x 1) hx1).differentiableAt one_ne_zero
      have hcomp := hf_diff.hasDerivAt.comp_hasFDerivAt (t, x) hproj_has
      change (fderiv ℝ (f ∘ fun q : ℝ × E₂ ↦ q.2 1) (t, x)) (1, u t x) = 0
      rw [hcomp.fderiv]
      simp [u, TauCeti.PDE.planarShearVelocity_apply_one]
    · refine ⟨fun x _ ↦ (hu_hasFDeriv t x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
      rw [TauCeti.PDE.pointwiseDiv_apply, hfderiv_u t x]
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
      rw [Matrix.trace, Fin.sum_univ_two]
      simp [Matrix.vecMulVec]
    · rw [TauCeti.PDE.scalarCurl2D_def, hfderiv_u t x]
      simp [ωv]
  have hdense : Dense {x : E₂ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} := by
    refine (dense_coord1_ne_zero (n := 2) (by decide)).mono ?_
    intro x hx s hs hmem
    have : x 1 = 0 := by
      have h1 := hflow1 x s (Ioc_subset_Icc_self hs)
      change (particleFlow hu x s) 1 = 0 at hmem
      linarith
    exact hx this
  exact ⟨hu, hflow1, hfderiv_u, hdu_cont, heuler, hdense,
    heuler.toLagrangian hu (by norm_num : (1 : ℝ) < 2) hdense⟩

/-- **Rough log-Hölder 2D Euler vorticity witness:**
For every $\gamma > 0$, there exists a stationary 2D incompressible Euler shear flow
$(u, \omega)$ with $C^1$ $1$-Lipschitz velocity, jointly continuous spatial Jacobian $D_x u$, and
rough (non-differentiable at $0$) vorticity $\omega_0$ satisfying both the singular-locus PDE
formulation (`IsEuler2DVorticityOn`) with dense regular trajectories and the Lagrangian formulation
(`IsLagrangianEuler2DVorticityOn`), such that
$$[\omega_0]_{(\log(1/s))^{-\gamma}; 0} = 1, \qquad
  [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1, \qquad
  \sup_{x \in \mathbb{R}^2} [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x} = 1$$
for every $t \in [0, 1]$. -/
theorem exists_logHolder_euler2D_witness {γ : ℝ} (hγ : 0 < γ) :
    ∃ (u : ℝ → E₂ → E₂) (L : ℝ → ℝ) (hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L)
      (S : Set (ℝ × E₂)) (ω₀ : E₂ → ℝ) (ωv : ℝ → E₂ → ℝ),
      ContinuousOn (fun p : ℝ × E₂ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
      IsEuler2DVorticityOn ω₀ 2 S u ωv ∧
      Dense {x : E₂ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} ∧
      IsLagrangianEuler2DVorticityOn ω₀ 1 u hu ωv ∧
      ¬ DifferentiableAt ℝ ω₀ 0 ∧
      logHolderCoeff γ ω₀ 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, logHolderCoeff γ (ωv t) (particleFlow hu 0 t) = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (⨆ x : E₂, logHolderCoeff γ (ωv t) x) = 1 := by
  let f := smoothLogProfile γ
  obtain ⟨hu, _, _, hdu_cont, heuler, hdense, hlag⟩ :=
    stationary_shear2D_data (continuous_smoothLogProfile hγ) (smoothLogProfile_nonneg γ)
      (smoothLogProfile_le_one hγ) (fun s hs ↦ contDiffAt_smoothLogProfile γ hs)
  set u : ℝ → E₂ → E₂ := fun _ x ↦ TauCeti.PDE.planarShearVelocity (shearPrimitive f) x
  set ω₀ : E₂ → ℝ := fun x ↦ f (x 1)
  set ωv : ℝ → E₂ → ℝ := fun _ x ↦ f (x 1)
  set S : Set (ℝ × E₂) := {p : ℝ × E₂ | p.2 1 = 0}
  have hcoeff_at_zero_plane : ∀ x₀ : E₂, x₀ 1 = 0 → logHolderCoeff γ ω₀ x₀ = 1 := by
    intro x₀ hx₀
    rw [logHolderCoeff_def, modulusCoeff_def]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (1 / 2) (by norm_num) ?_
      refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
      have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
      have hdx_half : dist x x₀ < 1 / 2 := mem_ball.mp hx
      have hlog_x_pos : 0 < Real.log (1 / dist x x₀) :=
        Real.log_pos ((one_lt_div hdx_pos).mpr (by linarith))
      have hmod_x_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_x_pos _
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ω₀, f]
      rw [hx₀, smoothLogProfile_zero, sub_zero, Real.norm_of_nonneg (smoothLogProfile_nonneg γ _)]
      by_cases hx1 : x 1 = 0
      · simp [hx1, smoothLogProfile_zero]
      · have hx1_le : |x 1| ≤ dist x x₀ := by
          rw [dist_eq_norm]
          have h := PiLp.norm_apply_le (x - x₀) (1 : Fin 2)
          simpa [hx₀, Real.norm_eq_abs] using h
        have hx1_lt : |x 1| < 1 := hx1_le.trans_lt (hdx_half.trans (by norm_num))
        have h1 := smoothLogProfile_le_logHolderModulus hγ hx1 hx1_lt
        have hlog_mono : Real.log (1 / dist x x₀) ≤ Real.log (1 / |x 1|) :=
          Real.log_le_log (one_div_pos.mpr hdx_pos)
            ((div_le_div_iff₀ hdx_pos (abs_pos.mpr hx1)).mpr (by linarith))
        have h2 : logHolderModulus γ |x 1| ≤ logHolderModulus γ (dist x x₀) :=
          Real.rpow_le_rpow_of_nonpos hlog_x_pos hlog_mono (neg_nonpos.mpr hγ.le)
        exact (div_le_one hmod_x_pos).mpr (h1.trans h2)
    · refine le_iInf₂ fun r hr ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have htend := tendsto_smoothLogProfile_div_logHolderModulus γ
      have hev1 := htend.eventually
        (Ioi_mem_nhds (show (1 : ℝ) - ε < 1 by linarith [NNReal.coe_pos.mpr hε]))
      have hev2 := Ioo_mem_nhdsGT (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨s, hs_gt, hs_mem⟩ := (hev1.and hev2).exists
      let x : E₂ := x₀ + EuclideanSpace.single 1 s
      have hdist : dist x x₀ = s := by
        rw [dist_eq_norm]
        have hsub : x - x₀ = EuclideanSpace.single 1 s := by simp [x]
        rw [hsub]; simp [abs_of_pos hs_mem.1]
      have hx_ball : x ∈ ball x₀ r := by
        rw [mem_ball, hdist]; exact hs_mem.2.trans_le (min_le_left _ _)
      have hx_ne : x ≠ x₀ := by
        intro h; rw [h, dist_self] at hdist; linarith [hs_mem.1]
      have hx1 : x 1 = s := by simp [x, hx₀]
      have hle_sup : ENNReal.ofReal (f s / logHolderModulus γ s) ≤
          ⨆ (y : E₂) (_ : y ∈ ball x₀ r) (_ : y ≠ x₀),
            ENNReal.ofReal (‖ω₀ y - ω₀ x₀‖ / logHolderModulus γ (dist y x₀)) := by
        refine le_iSup₂_of_le x hx_ball (le_iSup_of_le hx_ne ?_)
        dsimp only [ω₀, f]
        rw [hx1, hx₀, smoothLogProfile_zero, sub_zero,
          Real.norm_of_nonneg (smoothLogProfile_nonneg γ s), hdist]
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f s / logHolderModulus γ s) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add
          (div_nonneg (smoothLogProfile_nonneg γ s) (by
            have hlog_pos : 0 < Real.log (1 / s) :=
              Real.log_pos ((one_lt_div hs_mem.1).mpr
                (by linarith [hs_mem.2.trans_le (min_le_right _ _)]))
            exact (Real.rpow_pos_of_pos hlog_pos _).le)) (NNReal.coe_nonneg ε),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact h1_le.trans (add_le_add hle_sup le_rfl)
  have hcoeff_zero : logHolderCoeff γ ω₀ 0 = 1 := hcoeff_at_zero_plane 0 (by simp)
  have hcoeff_all : ∀ x₀ : E₂, logHolderCoeff γ ω₀ x₀ ≤ 1 := by
    intro x₀
    by_cases hx₀ : x₀ 1 = 0
    · exact (hcoeff_at_zero_plane x₀ hx₀).le
    · have hdiff : DifferentiableAt ℝ ω₀ x₀ := by
        have hproj : DifferentiableAt ℝ (fun y : E₂ ↦ y 1) x₀ :=
          (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℝ] ℝ).differentiableAt
        exact ((contDiffAt_smoothLogProfile γ hx₀).differentiableAt one_ne_zero).comp x₀ hproj
      rw [logHolderCoeff_eq_zero_of_differentiableAt hdiff γ]
      exact zero_le_one
  have hiSup_zero : (⨆ x : E₂, logHolderCoeff γ ω₀ x) = 1 :=
    le_antisymm (iSup_le hcoeff_all) (hcoeff_zero ▸ le_iSup (fun x ↦ logHolderCoeff γ ω₀ x) 0)
  have hnot_diff : ¬ DifferentiableAt ℝ ω₀ 0 := by
    intro hdiff
    have h0 := logHolderCoeff_eq_zero_of_differentiableAt hdiff γ
    rw [hcoeff_zero] at h0
    exact one_ne_zero h0
  refine ⟨u, fun _ ↦ 1, hu, S, ω₀, ωv, hdu_cont, heuler, hdense, hlag, hnot_diff, hcoeff_zero,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [logHolderCoeff_euler2D_eq hu (by norm_num : (1 : ℝ) < 2) heuler hdense hγ 0 ht, hcoeff_zero]
  · rw [iSup_logHolderCoeff_euler2D_eq hu (by norm_num : (1 : ℝ) < 2) heuler hdense hγ ht,
      hiSup_zero]

/-- **Rough $\beta$-Hölder 2D Euler vorticity witness:**
For every $\beta \in (0, 1)$, there exists a stationary 2D incompressible Euler shear flow
$(u, \omega)$ with $C^1$ $1$-Lipschitz velocity, jointly continuous spatial Jacobian $D_x u$, and
rough (non-differentiable at $0$) vorticity $\omega_0$ satisfying both the singular-locus PDE
formulation (`IsEuler2DVorticityOn`) with dense regular trajectories and the Lagrangian formulation
(`IsLagrangianEuler2DVorticityOn`), such that
$$[\omega_0]_{\beta; 0} = 1 \qquad \text{and} \qquad
  [\omega(\cdot, t)]_{\beta; \varphi(0, t)} = 1$$
for every $t \in [0, 1]$. -/
theorem exists_holder_euler2D_witness {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (u : ℝ → E₂ → E₂) (L : ℝ → ℝ) (hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L)
      (S : Set (ℝ × E₂)) (ω₀ : E₂ → ℝ) (ωv : ℝ → E₂ → ℝ),
      ContinuousOn (fun p : ℝ × E₂ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
      IsEuler2DVorticityOn ω₀ 2 S u ωv ∧
      Dense {x : E₂ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} ∧
      IsLagrangianEuler2DVorticityOn ω₀ 1 u hu ωv ∧
      ¬ DifferentiableAt ℝ ω₀ 0 ∧
      holderCoeff β ω₀ 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, holderCoeff β (ωv t) (particleFlow hu 0 t) = 1 := by
  let f := smoothHolderProfile β
  obtain ⟨hu, hflow1, hfderiv_u, hdu_cont, heuler, hdense, hlag⟩ :=
    stationary_shear2D_data (continuous_smoothHolderProfile hβ0) (smoothHolderProfile_nonneg β)
      (smoothHolderProfile_le_one β) (fun s hs ↦ contDiffAt_smoothHolderProfile β hs)
  set u : ℝ → E₂ → E₂ := fun _ x ↦ TauCeti.PDE.planarShearVelocity (shearPrimitive f) x
  set ω₀ : E₂ → ℝ := fun x ↦ f (x 1)
  set ωv : ℝ → E₂ → ℝ := fun _ x ↦ f (x 1)
  set S : Set (ℝ × E₂) := {p : ℝ × E₂ | p.2 1 = 0}
  have hcoeff_zero : holderCoeff β ω₀ 0 = 1 := by
    rw [holderCoeff_def, modulusCoeff_def]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le 1 zero_lt_one ?_
      refine iSup₂_le fun x _ ↦ iSup_le fun hne ↦ ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ω₀, f]
      rw [PiLp.zero_apply, smoothHolderProfile_zero hβ0, sub_zero,
        Real.norm_of_nonneg (smoothHolderProfile_nonneg β _), dist_zero_right]
      have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      have hx1_le : |x 1| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
      have hpow_le : |x 1| ^ β ≤ ‖x‖ ^ β := Real.rpow_le_rpow (abs_nonneg _) hx1_le hβ0.le
      have hf_le : smoothHolderProfile β (x 1) ≤ |x 1| ^ β := by
        dsimp only [smoothHolderProfile]
        have hden : (1 : ℝ) ≤ 1 + |x 1| ^ β := by linarith [Real.rpow_nonneg (abs_nonneg (x 1)) β]
        exact div_le_self (Real.rpow_nonneg (abs_nonneg (x 1)) β) hden
      exact (div_le_one (Real.rpow_pos_of_pos hnx_pos β)).mpr (hf_le.trans hpow_le)
    · refine le_iInf₂ fun r hr ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have htend : Tendsto (fun s : ℝ ↦ (1 + s ^ β)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        have h0 : Tendsto (fun s : ℝ ↦ s ^ β) (𝓝 0) (𝓝 ((0 : ℝ) ^ β)) :=
          (Real.continuous_rpow_const hβ0.le).continuousAt.tendsto
        rw [Real.zero_rpow hβ0.ne'] at h0
        have h1 : Tendsto (fun s : ℝ ↦ 1 + s ^ β) (𝓝[>] 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds.add (h0.mono_left nhdsWithin_le_nhds))
        simpa using h1.inv₀ one_ne_zero
      have hev1 := htend.eventually
        (Ioi_mem_nhds (show (1 : ℝ) - ε < 1 by linarith [NNReal.coe_pos.mpr hε]))
      have hev2 := Ioo_mem_nhdsGT hr
      obtain ⟨s, hs_gt, hs_mem⟩ := (hev1.and hev2).exists
      have hs_pow_pos : 0 < s ^ β := Real.rpow_pos_of_pos hs_mem.1 β
      have hden_pos : 0 < 1 + s ^ β := by linarith
      let x : E₂ := EuclideanSpace.single 1 s
      have hnx : ‖x‖ = s := by simp [x, abs_of_pos hs_mem.1]
      have hx_ball : x ∈ ball (0 : E₂) r := by
        rw [mem_ball, dist_zero_right, hnx]; exact hs_mem.2
      have hx_ne : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hnx; linarith [hs_mem.1]
      have hquot_eq : ‖ω₀ x - ω₀ 0‖ / (dist x 0) ^ β = (1 + s ^ β)⁻¹ := by
        dsimp only [ω₀, f, smoothHolderProfile]
        have hx1 : x 1 = s := by simp [x]
        rw [hx1, PiLp.zero_apply, abs_zero, Real.zero_rpow hβ0.ne', zero_div, sub_zero,
          dist_zero_right, hnx, abs_of_pos hs_mem.1,
          Real.norm_of_nonneg (div_nonneg hs_pow_pos.le hden_pos.le)]
        field_simp [hs_pow_pos.ne', hden_pos.ne']
      have hle_sup : ENNReal.ofReal ((1 + s ^ β)⁻¹) ≤
          ⨆ (y : E₂) (_ : y ∈ ball (0 : E₂) r) (_ : y ≠ 0),
            ENNReal.ofReal (‖ω₀ y - ω₀ 0‖ / (dist y 0) ^ β) := by
        refine le_iSup₂_of_le x hx_ball (le_iSup_of_le hx_ne ?_)
        rw [hquot_eq]
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + s ^ β)⁻¹) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hden_pos.le) (NNReal.coe_nonneg ε),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact h1_le.trans (add_le_add hle_sup le_rfl)
  have hnot_diff : ¬ DifferentiableAt ℝ ω₀ 0 := by
    intro hdiff
    have h0 := holderCoeff_eq_zero_of_differentiableAt hdiff hβ1
    rw [hcoeff_zero] at h0
    exact one_ne_zero h0
  refine ⟨u, fun _ ↦ 1, hu, S, ω₀, ωv, hdu_cont, heuler, hdense, hlag, hnot_diff, hcoeff_zero,
    fun t ht ↦ ?_⟩
  have hbounds := holderCoeff_euler2D_local_bounds hu (by norm_num : (1 : ℝ) < 2) ht hdu_cont
    heuler hdense hβ0 0
  have hint_zero : (∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu 0 s)‖) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht.1] at hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hfderiv_u s (particleFlow hu 0 s), hflow1 0 s hs1]
    simp [smoothHolderProfile_zero hβ0]
  simp only [hint_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    hcoeff_zero] at hbounds
  exact le_antisymm hbounds.2 hbounds.1

end RoughEuler2DWitnesses

/-! ### 3. Rough log-Hölder 3D Euler vorticity witness -/

section RoughEuler3DWitness

/-- **Rough log-Hölder 3D Euler vorticity witness:**
For every $0 < \gamma < \gamma_1 \le 2\gamma$, there exists a stationary 3D incompressible Euler
shear flow $(u, \omega)$ with $C^1$ $1$-Lipschitz velocity, jointly continuous spatial Jacobian
$D_x u$, and rough (non-differentiable at $0$) vorticity $\omega_0$ satisfying both the
singular-locus PDE formulation (`IsEuler3DVorticityOn`) with dense regular trajectories and the
Lagrangian formulation (`IsLagrangianEuler3DVorticityOn`), as well as the product
vortex-stretching domination hypothesis at every $x_0 \in \mathbb{R}^3$, such that
$$[\omega_0]_{(\log(1/s))^{-\gamma}; 0} = 1, \qquad
  [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1, \qquad
  \sup_{x \in \mathbb{R}^3} [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x} = 1$$
for every $t \in [0, 1]$. -/
theorem exists_logHolder_euler3D_witness {γ γ₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁)
    (hγ₁_le : γ₁ ≤ 2 * γ) :
    ∃ (u : ℝ → E₃ → E₃) (L : ℝ → ℝ) (hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L)
      (S : Set (ℝ × E₃)) (ω₀ : E₃ → E₃) (ω : ℝ → E₃ → E₃),
      ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
      IsEuler3DVorticityOn ω₀ 2 S u ω ∧
      Dense {x : E₃ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} ∧
      IsLagrangianEuler3DVorticityOn ω₀ 1 u hu ω ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x₀ : E₃, ∃ r₀ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 t) ∧
        ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
          (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
            ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
            logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ) ∧
      ¬ DifferentiableAt ℝ ω₀ 0 ∧
      logHolderCoeff γ ω₀ 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, logHolderCoeff γ (ω t) (particleFlow hu 0 t) = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (⨆ x : E₃, logHolderCoeff γ (ω t) x) = 1 := by
  let f := smoothLogProfile γ
  let E01 : E₃ →L[ℝ] E₃ :=
    (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  let u : ℝ → E₃ → E₃ := fun _ x ↦ shearPrimitive f (x 1) • EuclideanSpace.single 0 (1 : ℝ)
  let ω₀ : E₃ → E₃ := fun x ↦ f (x 1) • EuclideanSpace.single 2 (1 : ℝ)
  let ω : ℝ → E₃ → E₃ := fun _ x ↦ f (x 1) • EuclideanSpace.single 2 (1 : ℝ)
  let S : Set (ℝ × E₃) := {p : ℝ × E₃ | p.2 1 = 0}
  let L : ℝ → ℝ := fun _ ↦ 1
  have hf_cont : Continuous f := continuous_smoothLogProfile hγ
  have hE01_apply : ∀ (v : E₃) (i : Fin 3), E01 v i = if i = 0 then v 1 else 0 := fun v i ↦ by
    fin_cases i <;> simp [E01]
  have hE01_le : ‖E01‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hE01_apply, ↓reduceIte, h10, h20, Real.norm_eq_abs, abs_zero, sq_abs,
      zero_pow two_ne_zero, add_zero]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have hu_apply : ∀ (t : ℝ) (x : E₃) (i : Fin 3),
      u t x i = if i = 0 then shearPrimitive f (x 1) else 0 := fun t x i ↦ by
    fin_cases i <;> simp [u]
  have hu_lip : ∀ x y : E₃, ‖u 0 x - u 0 y‖ ≤ 1 * ‖x - y‖ := by
    intro x y
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [PiLp.sub_apply, hu_apply, ↓reduceIte, h10, h20, sub_self, Real.norm_eq_abs,
      abs_zero, sq_abs, zero_pow two_ne_zero, add_zero]
    have hF := abs_shearPrimitive_sub_le hf_cont (smoothLogProfile_nonneg γ)
      (smoothLogProfile_le_one hγ) (x 1) (y 1)
    have hsq : (shearPrimitive f (x 1) - shearPrimitive f (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      rw [← sq_abs (shearPrimitive f (x 1) - shearPrimitive f (y 1)), ← sq_abs (x 1 - y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hF 2
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 2 - y 2)]
  have hu : ODE.IsCaratheodoryLipschitzOn u 0 1 L := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨zero_le_one, continuousOn_const.integrableOn_Icc,
      Eventually.of_forall fun _ ↦ zero_le_one,
      fun _ ↦ aestronglyMeasurable_const, continuousOn_const.integrableOn_Icc,
      Eventually.of_forall fun _ x y ↦ hu_lip x y⟩
  have hflow_eq : ∀ x : E₃, ∀ t ∈ Icc (0 : ℝ) 1,
      particleFlow hu x t = x + (t * shearPrimitive f (x 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro x t ht
    let ψ : ℝ → E₃ := fun r ↦ x + (r * shearPrimitive f (x 1)) • EuclideanSpace.single 0 (1 : ℝ)
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
    have hψ_sol : ∀ r ∈ Icc (0 : ℝ) 1, ψ r = x + ∫ s in (0 : ℝ)..r, u s (ψ s) := by
      intro r _
      have hu_ψ : ∀ s : ℝ,
          u s (ψ s) = shearPrimitive f (x 1) • EuclideanSpace.single 0 (1 : ℝ) := by
        intro s
        have hs1 : (ψ s) 1 = x 1 := by simp [ψ]
        ext i; fin_cases i <;> simp [u, hs1]
      rw [intervalIntegral.integral_congr (fun s _ ↦ hu_ψ s), intervalIntegral.integral_const,
        sub_zero, smul_smul]
    exact (hu.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont hψ_sol ht).symm
  have hflow1 : ∀ x : E₃, ∀ t ∈ Icc (0 : ℝ) 1, (particleFlow hu x t) 1 = x 1 := by
    intro x t ht; rw [hflow_eq x t ht]; simp
  have hu_hasFDeriv : ∀ (τ : ℝ) (x : E₃), HasFDerivAt (u τ) ((-f (x 1)) • E01) x := by
    intro τ x
    have hproj : HasFDerivAt (fun y : E₃ ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).hasFDerivAt
    have hF_x := (hasDerivAt_shearPrimitive hf_cont (x 1)).comp_hasFDerivAt x hproj
    have hsmul := hF_x.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    exact hsmul.congr_fderiv (by ext v i; simp [E01])
  have hfderiv_u : ∀ (τ : ℝ) (x : E₃), fderiv ℝ (u τ) x = (-f (x 1)) • E01 :=
    fun τ x ↦ (hu_hasFDeriv τ x).fderiv
  have hdu_cont : ContinuousOn (fun p : ℝ × E₃ ↦ fderiv ℝ (u p.1) p.2) (Icc 0 1 ×ˢ univ) := by
    simp_rw [hfderiv_u]
    exact ((hf_cont.comp ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).continuous.comp
      continuous_snd)).neg.smul continuous_const).continuousOn
  have heuler : IsEuler3DVorticityOn ω₀ 2 S u ω := by
    have hω_cont : Continuous (Function.uncurry ω) :=
      (hf_cont.comp ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).continuous.comp
        continuous_snd)).smul continuous_const
    have hproj_cd : ContDiff ℝ 1 (fun p : ℝ × E₃ ↦ p.2 1) :=
      ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ E₃)).contDiff
    refine ⟨by norm_num, fun _ ↦ rfl, hω_cont.continuousOn, ?_, fun t _ ↦ ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      have hp1 : p.2 1 ≠ 0 := hp.2
      exact (ContDiffAt.comp (g := f) (f := fun q : ℝ × E₃ ↦ q.2 1) p
        (contDiffAt_smoothLogProfile γ hp1) hproj_cd.contDiffAt).smul
        (contDiffAt_const (c := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    · refine ⟨fun x _ ↦ (hu_hasFDeriv t x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
      rw [TauCeti.PDE.pointwiseDiv_apply, hfderiv_u t x]
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      rw [Matrix.trace, Fin.sum_univ_three]
      simp [LinearMap.toMatrix_apply, hE01_apply]
    · intro x
      have hEntry : ∀ k j : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u t y k) x =
            if k = 0 ∧ j = 1 then -f (x 1) else 0 := fun k j ↦ by
        rw [PaperLib.Analysis.PDE.partialDeriv_apply]
        have hcomp : (fun y : E₃ ↦ u t y k) = (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ) ∘ (u t) := rfl
        rw [hcomp, fderiv_comp x (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ).differentiableAt
          (hu_hasFDeriv t x).differentiableAt, ContinuousLinearMap.fderiv, hfderiv_u t x]
        change ((-f (x 1)) • E01 (EuclideanSpace.single j (1 : ℝ))) k = _
        rw [PiLp.smul_apply, smul_eq_mul, hE01_apply]
        fin_cases k <;> fin_cases j <;> simp
      ext i
      fin_cases i
      · simp [ω, TauCeti.PDE.spatialCurl_apply_zero, hEntry]
      · simp [ω, TauCeti.PDE.spatialCurl_apply_one, hEntry]
      · simp [ω, TauCeti.PDE.spatialCurl_apply_two, hEntry]
    · intro t _ x hnotS
      have hx1 : x 1 ≠ 0 := hnotS
      have hproj_has : HasFDerivAt (fun q : ℝ × E₃ ↦ q.2 1)
          ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ E₃)) (t, x) :=
        ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ E₃)).hasFDerivAt
      have hf_diff : DifferentiableAt ℝ f (x 1) :=
        (contDiffAt_smoothLogProfile γ hx1).differentiableAt one_ne_zero
      have hcomp := (hf_diff.hasDerivAt.comp_hasFDerivAt (t, x) hproj_has).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      change (fderiv ℝ (fun y : ℝ × E₃ ↦
          (f ∘ fun q : ℝ × E₃ ↦ q.2 1) y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (t, x)) (1, u t x) = _
      rw [hcomp.fderiv, TauCeti.PDE.directionalConvection_apply, hfderiv_u t x]
      ext i
      have hu1 : (u t x) 1 = 0 := by simp [hu_apply]
      have hω1 : (ω t x) 1 = 0 := by simp [ω]
      fin_cases i <;> simp [hE01_apply, hu1, hω1]
  have hdense : Dense {x : E₃ | ∀ s ∈ Ioc 0 1, (s, particleFlow hu x s) ∉ S} := by
    refine (dense_coord1_ne_zero (n := 3) (by decide)).mono ?_
    intro x hx s hs hmem
    have : x 1 = 0 := by
      have h1 := hflow1 x s (Ioc_subset_Icc_self hs)
      change (particleFlow hu x s) 1 = 0 at hmem
      linarith
    exact hx this
  have hlag : IsLagrangianEuler3DVorticityOn ω₀ 1 u hu ω :=
    heuler.toLagrangian hu (by norm_num : (1 : ℝ) < 2) hdu_cont hdense
  have hdom_all : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₀ : E₃, ∃ r₀ > 0, ∃ g : ℝ → ℝ,
      IntegrableOn g (Icc 0 t) ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
        (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
          ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ /
          logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤ g τ := by
    intro t ht x₀
    have hφ_bounds : ∀ {r₀ : ℝ}, r₀ ≤ 1 / (2 * Real.exp 1 * Real.exp 1) →
        ∀ τ ∈ Icc (0 : ℝ) t, ∀ x ∈ ball x₀ r₀, x ≠ x₀ →
          0 < dist (particleFlow hu x τ) (particleFlow hu x₀ τ) ∧
          dist (particleFlow hu x τ) (particleFlow hu x₀ τ) < 1 / Real.exp 1 := by
      intro r₀ hr₀ τ hτ x hx hne
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2 hτ
      have hbd := particleFlow_biLipschitz_bounds hu hτ1 x x₀
      have hint_τ : (∫ s in (0 : ℝ)..τ, L s) = τ := by simp [L, intervalIntegral.integral_const]
      constructor
      · rw [dist_eq_norm]
        exact (mul_pos (inv_pos.mpr (Real.exp_pos _)) (norm_sub_pos_iff.mpr hne)).trans_le hbd.1
      · rw [dist_eq_norm]
        rw [mem_ball, dist_eq_norm] at hx
        calc ‖particleFlow hu x τ - particleFlow hu x₀ τ‖
          _ ≤ Real.exp (∫ s in (0 : ℝ)..τ, L s) * ‖x - x₀‖ := hbd.2
          _ ≤ Real.exp 1 * ‖x - x₀‖ := by
              rw [hint_τ]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hτ1.2) (norm_nonneg _)
          _ < Real.exp 1 * r₀ := mul_lt_mul_of_pos_left hx (Real.exp_pos 1)
          _ ≤ Real.exp 1 * (1 / (2 * Real.exp 1 * Real.exp 1)) :=
              mul_le_mul_of_nonneg_left hr₀ (Real.exp_pos 1).le
          _ = 1 / (2 * Real.exp 1) := by field_simp [(Real.exp_pos 1).ne']
          _ < 1 / Real.exp 1 := by
              rw [div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]; linarith [Real.exp_pos 1]
    by_cases hx₀ : x₀ 1 = 0
    · refine ⟨1 / (2 * Real.exp 1 * Real.exp 1), by positivity, fun _ ↦ 1,
        continuousOn_const.integrableOn_Icc,
        (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ x hx hne ↦ ?_)⟩
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2 hτ
      obtain ⟨hφ_pos, hφ_lt⟩ := hφ_bounds le_rfl τ hτ x hx hne
      have hlog_ge_one : 1 ≤ Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) := by
        have hinv_ge : Real.exp 1 ≤ 1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
          rw [le_div_iff₀ hφ_pos]
          have h1 := (lt_div_iff₀ (Real.exp_pos 1)).mp hφ_lt
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
              Real.log_le_log (Real.exp_pos 1) hinv_ge
      have hlog_pos : 0 < Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
        zero_lt_one.trans_le hlog_ge_one
      have hmod1_pos :
          0 < logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
        Real.rpow_pos_of_pos hlog_pos _
      rw [hfderiv_u τ (particleFlow hu x τ), hfderiv_u τ (particleFlow hu x₀ τ),
        hflow1 x τ hτ1, hflow1 x₀ τ hτ1, hx₀]
      dsimp only [f]
      rw [smoothLogProfile_zero, neg_zero, zero_smul, norm_zero, add_zero, sub_zero, norm_smul,
        norm_neg, Real.norm_of_nonneg (smoothLogProfile_nonneg γ _)]
      by_cases hx1 : x 1 = 0
      · simp [hx1, smoothLogProfile_zero]
      · have hx1_le : |x 1| ≤ dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
          rw [dist_eq_norm]
          have h := PiLp.norm_apply_le (particleFlow hu x τ - particleFlow hu x₀ τ) (1 : Fin 3)
          simpa [hflow1 x τ hτ1, hflow1 x₀ τ hτ1, hx₀, Real.norm_eq_abs] using h
        have hφ_lt_one : dist (particleFlow hu x τ) (particleFlow hu x₀ τ) < 1 := by
          have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
          exact hφ_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he)
        have h1 := smoothLogProfile_le_logHolderModulus hγ hx1 (hx1_le.trans_lt hφ_lt_one)
        have hlog_mono : Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) ≤
            Real.log (1 / |x 1|) :=
          Real.log_le_log (one_div_pos.mpr hφ_pos)
            ((div_le_div_iff₀ hφ_pos (abs_pos.mpr hx1)).mpr (by linarith))
        have hf_le_mod : smoothLogProfile γ (x 1) ≤
            logHolderModulus γ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
          h1.trans (Real.rpow_le_rpow_of_nonpos hlog_pos hlog_mono (neg_nonpos.mpr hγ.le))
        have hprod_le :
            (smoothLogProfile γ (x 1) * ‖E01‖) * (smoothLogProfile γ (x 1) * ‖E01‖) ≤
              logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) := by
          have hfE : smoothLogProfile γ (x 1) * ‖E01‖ ≤
              logHolderModulus γ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
            (mul_le_of_le_one_right (smoothLogProfile_nonneg γ _) hE01_le).trans hf_le_mod
          have hsq : (smoothLogProfile γ (x 1) * ‖E01‖) * (smoothLogProfile γ (x 1) * ‖E01‖) ≤
              logHolderModulus γ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) *
              logHolderModulus γ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
            mul_le_mul hfE hfE (mul_nonneg (smoothLogProfile_nonneg γ _) (norm_nonneg _))
              (Real.rpow_pos_of_pos hlog_pos _).le
          refine hsq.trans ?_
          rw [logHolderModulus_def, logHolderModulus_def, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge_one (by linarith)
        exact (div_le_one hmod1_pos).mpr hprod_le
    · have hf_diff_x0 : DifferentiableAt ℝ (smoothLogProfile γ) (x₀ 1) :=
        (contDiffAt_smoothLogProfile γ hx₀).differentiableAt one_ne_zero
      obtain ⟨C, hC_ev⟩ := hf_diff_x0.hasFDerivAt.isBigO_sub.bound
      rw [Metric.eventually_nhds_iff] at hC_ev
      obtain ⟨δ, hδ_pos, hδ⟩ := hC_ev
      obtain ⟨M, hM_nn, hM_spec⟩ := exists_bound_div_logHolderModulus γ₁
      set r₀ : ℝ := min δ (1 / (2 * Real.exp 1 * Real.exp 1))
      have hr₀_pos : 0 < r₀ := lt_min hδ_pos (by positivity)
      refine ⟨r₀, hr₀_pos, fun _ ↦ 2 * max C 0 * M, continuousOn_const.integrableOn_Icc,
        (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ x hx hne ↦ ?_)⟩
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2 hτ
      obtain ⟨hφ_pos, hφ_lt⟩ := hφ_bounds (min_le_right _ _) τ hτ x hx hne
      have hlog_pos : 0 < Real.log (1 / dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) := by
        refine Real.log_pos ?_; rw [one_lt_div hφ_pos]
        have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact hφ_lt.trans ((div_lt_one (Real.exp_pos 1)).mpr he)
      have hmod1_pos :
          0 < logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
        Real.rpow_pos_of_pos hlog_pos _
      have hcoord_δ : dist (x 1) (x₀ 1) < δ := by
        rw [Real.dist_eq]
        have hc : |x 1 - x₀ 1| ≤ dist x x₀ := by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) (1 : Fin 3)
        exact hc.trans_lt ((mem_ball.mp hx).trans_le (min_le_left _ _))
      have hlip : |f (x 1) - f (x₀ 1)| ≤ max C 0 * |x 1 - x₀ 1| := by
        have h1 := hδ hcoord_δ
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hcoord_φ : |x 1 - x₀ 1| ≤ dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
        rw [dist_eq_norm]
        have h := PiLp.norm_apply_le (particleFlow hu x τ - particleFlow hu x₀ τ) (1 : Fin 3)
        simpa [hflow1 x τ hτ1, hflow1 x₀ τ hτ1, Real.norm_eq_abs] using h
      have hsum_le : ‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ +
          ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ ≤ 2 := by
        rw [hfderiv_u τ (particleFlow hu x τ), hfderiv_u τ (particleFlow hu x₀ τ),
          hflow1 x τ hτ1, hflow1 x₀ τ hτ1, norm_smul, norm_smul,
          norm_neg, norm_neg, Real.norm_of_nonneg (smoothLogProfile_nonneg γ _),
          Real.norm_of_nonneg (smoothLogProfile_nonneg γ _)]
        have h1 : f (x 1) * ‖E01‖ ≤ 1 :=
          (mul_le_of_le_one_right (smoothLogProfile_nonneg γ _) hE01_le).trans
            (smoothLogProfile_le_one hγ _)
        have h2 : f (x₀ 1) * ‖E01‖ ≤ 1 :=
          (mul_le_of_le_one_right (smoothLogProfile_nonneg γ _) hE01_le).trans
            (smoothLogProfile_le_one hγ _)
        linarith
      have hdiff_le : ‖fderiv ℝ (u τ) (particleFlow hu x τ) -
          fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ ≤
          max C 0 * dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
        rw [hfderiv_u τ (particleFlow hu x τ), hfderiv_u τ (particleFlow hu x₀ τ),
          hflow1 x τ hτ1, hflow1 x₀ τ hτ1, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have habs_eq : |-f (x 1) - -f (x₀ 1)| = |f (x 1) - f (x₀ 1)| := by
          rw [show -f (x 1) - -f (x₀ 1) = -(f (x 1) - f (x₀ 1)) by ring, abs_neg]
        rw [habs_eq]
        exact (mul_le_of_le_one_right (abs_nonneg _) hE01_le).trans
          (hlip.trans (mul_le_mul_of_nonneg_left hcoord_φ (le_max_right _ _)))
      have hnum_le :
          (‖fderiv ℝ (u τ) (particleFlow hu x τ)‖ + ‖fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖) *
            ‖fderiv ℝ (u τ) (particleFlow hu x τ) - fderiv ℝ (u τ) (particleFlow hu x₀ τ)‖ ≤
            2 * max C 0 * dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by
        calc _ ≤ 2 * (max C 0 * dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
              mul_le_mul hsum_le hdiff_le (norm_nonneg _) zero_le_two
          _ = 2 * max C 0 * dist (particleFlow hu x τ) (particleFlow hu x₀ τ) := by ring
      calc _ ≤ (2 * max C 0 * dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) /
              logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ)) :=
            div_le_div_of_nonneg_right hnum_le hmod1_pos.le
        _ = (2 * max C 0) *
              (dist (particleFlow hu x τ) (particleFlow hu x₀ τ) /
                logHolderModulus γ₁ (dist (particleFlow hu x τ) (particleFlow hu x₀ τ))) :=
            mul_div_assoc _ _ _
        _ ≤ 2 * max C 0 * M :=
            mul_le_mul_of_nonneg_left (hM_spec _ ⟨hφ_pos, hφ_lt⟩) (by positivity)
  have hcoeff_at_zero_plane : ∀ x₀ : E₃, x₀ 1 = 0 → logHolderCoeff γ ω₀ x₀ = 1 := by
    intro x₀ hx₀
    rw [logHolderCoeff_def, modulusCoeff_def]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (1 / 2) (by norm_num) ?_
      refine iSup₂_le fun x hx ↦ iSup_le fun hne ↦ ?_
      have hdx_pos : 0 < dist x x₀ := dist_pos.mpr hne
      have hdx_half : dist x x₀ < 1 / 2 := mem_ball.mp hx
      have hlog_x_pos : 0 < Real.log (1 / dist x x₀) :=
        Real.log_pos ((one_lt_div hdx_pos).mpr (by linarith))
      have hmod_x_pos : 0 < logHolderModulus γ (dist x x₀) := Real.rpow_pos_of_pos hlog_x_pos _
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ω₀, f]
      rw [hx₀, smoothLogProfile_zero, zero_smul, sub_zero, norm_smul,
        Real.norm_of_nonneg (smoothLogProfile_nonneg γ _)]
      have he2 : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by simp
      rw [he2, mul_one]
      by_cases hx1 : x 1 = 0
      · simp [hx1, smoothLogProfile_zero]
      · have hx1_le : |x 1| ≤ dist x x₀ := by
          rw [dist_eq_norm]
          have h := PiLp.norm_apply_le (x - x₀) (1 : Fin 3)
          simpa [hx₀, Real.norm_eq_abs] using h
        have h1 := smoothLogProfile_le_logHolderModulus hγ hx1
          (hx1_le.trans_lt (hdx_half.trans (by norm_num)))
        have hlog_mono : Real.log (1 / dist x x₀) ≤ Real.log (1 / |x 1|) :=
          Real.log_le_log (one_div_pos.mpr hdx_pos)
            ((div_le_div_iff₀ hdx_pos (abs_pos.mpr hx1)).mpr (by linarith))
        have h2 : logHolderModulus γ |x 1| ≤ logHolderModulus γ (dist x x₀) :=
          Real.rpow_le_rpow_of_nonpos hlog_x_pos hlog_mono (neg_nonpos.mpr hγ.le)
        exact (div_le_one hmod_x_pos).mpr (h1.trans h2)
    · refine le_iInf₂ fun r hr ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have htend := tendsto_smoothLogProfile_div_logHolderModulus γ
      have hev1 := htend.eventually
        (Ioi_mem_nhds (show (1 : ℝ) - ε < 1 by linarith [NNReal.coe_pos.mpr hε]))
      have hev2 := Ioo_mem_nhdsGT (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨s, hs_gt, hs_mem⟩ := (hev1.and hev2).exists
      let x : E₃ := x₀ + EuclideanSpace.single 1 s
      have hdist : dist x x₀ = s := by
        rw [dist_eq_norm]
        have hsub : x - x₀ = EuclideanSpace.single 1 s := by simp [x]
        rw [hsub]; simp [abs_of_pos hs_mem.1]
      have hx_ball : x ∈ ball x₀ r := by
        rw [mem_ball, hdist]; exact hs_mem.2.trans_le (min_le_left _ _)
      have hx_ne : x ≠ x₀ := by
        intro h; rw [h, dist_self] at hdist; linarith [hs_mem.1]
      have hx1 : x 1 = s := by simp [x, hx₀]
      have hle_sup : ENNReal.ofReal (f s / logHolderModulus γ s) ≤
          ⨆ (y : E₃) (_ : y ∈ ball x₀ r) (_ : y ≠ x₀),
            ENNReal.ofReal (‖ω₀ y - ω₀ x₀‖ / logHolderModulus γ (dist y x₀)) := by
        refine le_iSup₂_of_le x hx_ball (le_iSup_of_le hx_ne ?_)
        dsimp only [ω₀, f]
        have he2 : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        rw [hx1, hx₀, smoothLogProfile_zero, zero_smul, sub_zero, norm_smul, he2, mul_one,
          Real.norm_of_nonneg (smoothLogProfile_nonneg γ s), hdist]
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f s / logHolderModulus γ s) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add
          (div_nonneg (smoothLogProfile_nonneg γ s) (by
            have hlog_pos : 0 < Real.log (1 / s) :=
              Real.log_pos ((one_lt_div hs_mem.1).mpr
                (by linarith [hs_mem.2.trans_le (min_le_right _ _)]))
            exact (Real.rpow_pos_of_pos hlog_pos _).le)) (NNReal.coe_nonneg ε),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact h1_le.trans (add_le_add hle_sup le_rfl)
  have hcoeff_zero : logHolderCoeff γ ω₀ 0 = 1 := hcoeff_at_zero_plane 0 (by simp)
  have hcoeff_all : ∀ x₀ : E₃, logHolderCoeff γ ω₀ x₀ ≤ 1 := by
    intro x₀
    by_cases hx₀ : x₀ 1 = 0
    · exact (hcoeff_at_zero_plane x₀ hx₀).le
    · have hdiff : DifferentiableAt ℝ ω₀ x₀ := by
        have hproj : DifferentiableAt ℝ (fun y : E₃ ↦ y 1) x₀ :=
          (EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).differentiableAt
        exact (((contDiffAt_smoothLogProfile γ hx₀).differentiableAt one_ne_zero).comp x₀
          hproj).smul (differentiableAt_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      rw [logHolderCoeff_eq_zero_of_differentiableAt hdiff γ]
      exact zero_le_one
  have hiSup_zero : (⨆ x : E₃, logHolderCoeff γ ω₀ x) = 1 :=
    le_antisymm (iSup_le hcoeff_all) (hcoeff_zero ▸ le_iSup (fun x ↦ logHolderCoeff γ ω₀ x) 0)
  have hnot_diff : ¬ DifferentiableAt ℝ ω₀ 0 := by
    intro hdiff
    have h0 := logHolderCoeff_eq_zero_of_differentiableAt hdiff γ
    rw [hcoeff_zero] at h0
    exact one_ne_zero h0
  refine ⟨u, L, hu, S, ω₀, ω, hdu_cont, heuler, hdense, hlag, hdom_all, hnot_diff, hcoeff_zero,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [logHolderCoeff_euler3D_eq hu (by norm_num : (1 : ℝ) < 2) ht hdu_cont heuler hdense
      hγ hγ₁ 0 (hdom_all t ht 0), hcoeff_zero]
  · rw [iSup_logHolderCoeff_euler3D_eq hu (by norm_num : (1 : ℝ) < 2) ht hdu_cont heuler hdense
      hγ hγ₁ (hdom_all t ht), hiSup_zero]

end RoughEuler3DWitness

/-! ### 4. Sharpness of the curl-to-gradient constant `2` -/

section CurlSharpness

/-- The rigid rotation $v(x_0, x_1, x_2) = (-x_1, x_0, 0)$ realizes equality in
`norm_spatialCurl_le_two_mul_norm_fderiv`: $\|D v(0)\| = 1$ and $\|\nabla \times v(0)\| = 2$. -/
theorem norm_spatialCurl_rigidRotation_eq_two :
    let v : E₃ → E₃ := fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
    ‖fderiv ℝ v 0‖ = 1 ∧ ‖TauCeti.PDE.spatialCurl v 0‖ = 2 := by
  intro v
  let A : E₃ →L[ℝ] E₃ :=
    ((EuclideanSpace.proj (0 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))) -
    ((EuclideanSpace.proj (1 : Fin 3) : E₃ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)))
  have hv_eq : v = A := by
    ext x i
    fin_cases i <;> simp [v, A]
  have hfderiv : fderiv ℝ v 0 = A := by rw [hv_eq, A.fderiv]
  constructor
  · rw [hfderiv]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hAx : ∀ i : Fin 3, (A x) i = match i with | 0 => -x 1 | 1 => x 0 | 2 => 0 := by
        intro i; fin_cases i <;> simp [A]
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [hAx, Real.norm_eq_abs, sq_abs, abs_neg, abs_zero, zero_pow two_ne_zero, add_zero]
      nlinarith [sq_nonneg (x 2)]
    · have h1 := A.le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
      have hnorm0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
      have hnormA0 : ‖A (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by
        have hval : A (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
            EuclideanSpace.single 1 (1 : ℝ) := by
          ext i; fin_cases i <;> simp [A]
        rw [hval]; simp
      rw [hnorm0, hnormA0, mul_one] at h1
      exact h1
  · have hcurl : TauCeti.PDE.spatialCurl v 0 = EuclideanSpace.single 2 (2 : ℝ) := by
      have hEntry : ∀ k j : Fin 3,
          PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ v y k) 0 =
            (A (EuclideanSpace.single j 1)) k := by
        intro k j
        rw [PaperLib.Analysis.PDE.partialDeriv_apply]
        have hcomp : (fun y : E₃ ↦ v y k) = (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ) ∘ v := rfl
        rw [hcomp, fderiv_comp 0 (EuclideanSpace.proj k : E₃ →L[ℝ] ℝ).differentiableAt
          (by rw [hv_eq]; exact A.differentiableAt), ContinuousLinearMap.fderiv, hfderiv]
        rfl
      ext i
      fin_cases i
      · simp [TauCeti.PDE.spatialCurl_apply_zero, hEntry, A]
      · simp [TauCeti.PDE.spatialCurl_apply_one, hEntry, A]
      · simp [TauCeti.PDE.spatialCurl_apply_two, hEntry, A]; norm_num
    rw [hcurl, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [EuclideanSpace.single, h02, h12]

end CurlSharpness

end Papers.arxiv_2104_11484
