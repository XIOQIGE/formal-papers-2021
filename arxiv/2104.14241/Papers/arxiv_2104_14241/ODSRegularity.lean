module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong, "Integral
   Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out
   Frequencies", arXiv:2104.14241 (v1), https://arxiv.org/abs/2104.14241, DOI:
   https://doi.org/10.1016/j.automatica.2021.109554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14241.ODSControl
public import Papers.arxiv_2104_14241.ILOSDynamics
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Loop ODS-ILOS Regularity, Existence, Uniqueness, and Isotropic Control

Formalizes the Lipschitz and absolute-continuity regularity of the optimal decision strategy
(ODS) control law for general positive diagonal weights, the closed-form isotropic saturation
law and its unsaturated reduction to unconstrained ILOS tracking, the global existence,
uniqueness, step-out saturation, and absolute continuity of closed-loop ODS-ILOS trajectories
via `TauCeti.flowOfLipschitz`, and genuine-carrier counterexamples to compiled-source statement
discrepancies.

## Main declarations

- **General positive diagonal weight regularity**: `lipschitzWith_odsOptimalControl`,
  `odsILOSFeedback`, `odsILOSFeedback_def`, `lipschitzWith_odsILOSFeedback`,
  `absolutelyContinuousOnInterval_odsILOSFeedback`, `anisotropic_odsILOSFeedback_counterexample`.
- **Isotropic closed-form saturation control law**: `isotropicODSControl`,
  `isotropicODSControl_def`, `prop_trsSol_isotropic`, `norm_isotropicODSControl_le`,
  `lipschitzWith_isotropicODSControl`, `contDiffAt_isotropicODSControl_of_norm_ne`,
  `contDiffAt_isotropicODSILOSFeedback_of_norm_ne`,
  `absolutelyContinuousOnInterval_isotropicODSControl`, `isotropicODSControl_of_norm_lt`.
- **Closed-loop ODS-ILOS vector field & trajectory well-posedness**:
  `lipschitzWith_ilosIntegratorDrift_of_sigma_zero`, `ilosIntegratorDriftClamped`,
  `lipschitzWith_ilosIntegratorDriftClamped`, `lipschitzOnWith_ilosIntegratorDrift`,
  `odsILOSClosedLoopField`, `odsILOSClosedLoopField_def`,
  `lipschitzWith_odsILOSClosedLoopField_of_sigma_zero`, `lipschitzOnWith_odsILOSClosedLoopField`,
  `existsUnique_odsILOSClosedLoop_traj`, `odsILOSClosedLoopField_eq_unconstrained_of_norm_lt`.
- **Compiled-source sign & quartic counterexamples**: `unrepaired_odsVecG_sign_counterexample`,
  `unrepaired_quartic_counterexample`.

## Source correspondence

Corresponds to Section 4.2 (`\label{subsec:ods}`) and closed-loop ODS-ILOS trajectory existence
in `microIFAC.tex` (`arXiv:2104.14241v1`):
- Isotropic saturation formula and regularity properties: `\label{prop:TRSsol}`
  (`\label{eq:solFinal}`) and proof equations `\label{eq:temp11}`–`\label{eq:temp55}`.
- Compiled-source gradient sign and secular quartic statement discrepancies: `\label{eq:ODS2}`,
  `\label{eq:tempn2}`.
-/

public section

namespace Papers.arxiv_2104_14241

open Filter Matrix MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

private lemma ite_fin2_zero {α : Type*} (a b : α) :
    (if (0 : Fin 2) = 0 then a else b) = a := rfl

private lemma ite_fin2_one {α : Type*} (a b : α) :
    (if (1 : Fin 2) = 0 then a else b) = b := rfl

private lemma norm_toLp_fin2_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma shifted_odsMatA_eq_diagonal (q₁ q₂ e11 lam : ℝ) :
    odsMatA e11 (odsDiagQ q₁ q₂) + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then e11 ^ 2 * q₁ + lam else e11 ^ 2 * q₂ + lam := by
  ext i j
  rw [odsMatA_def]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Global Lipschitz Continuity and Absolute Continuity for General Positive Weights -/

/-- Global Lipschitz continuity of `G ↦ odsOptimalControl q₁ q₂ e11 Ω_SO G` on `ℝ²` for **all**
positive diagonal weights `q₁ > 0, q₂ > 0`, with Lipschitz constant `1 / (e11² * min q₁ q₂)`. -/
theorem lipschitzWith_odsOptimalControl {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) :
    LipschitzWith (⟨1 / (e11 ^ 2 * min q₁ q₂), by positivity⟩ : NNReal)
      (fun G : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G.ofLp)) := by
  have hm_pos : 0 < e11 ^ 2 * min q₁ q₂ := mul_pos (sq_pos_of_ne_zero he11) (lt_min hq₁ hq₂)
  refine lipschitzWith_iff_dist_le_mul.mpr fun G₁ G₂ ↦ ?_
  change ‖WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G₁.ofLp) -
      WithLp.toLp 2 (odsOptimalControl q₁ q₂ e11 Ω_SO G₂.ofLp)‖ ≤
    (1 / (e11 ^ 2 * min q₁ q₂)) * ‖G₁ - G₂‖
  set u₁ : Fin 2 → ℝ := odsOptimalControl q₁ q₂ e11 Ω_SO G₁.ofLp
  set u₂ : Fin 2 → ℝ := odsOptimalControl q₁ q₂ e11 Ω_SO G₂.ofLp
  set U₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u₁
  set U₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u₂
  obtain ⟨lam₁, h₁⟩ := odsOptimalControl_exists_isTrBallKKT hq₁ hq₂ he11 hΩ G₁.ofLp
  obtain ⟨lam₂, h₂⟩ := odsOptimalControl_exists_isTrBallKKT hq₁ hq₂ he11 hΩ G₂.ofLp
  have hstat₁ : (odsMatA e11 (odsDiagQ q₁ q₂) + lam₁ • 1).mulVec u₁ = -G₁.ofLp := h₁.stationarity
  have hstat₂ : (odsMatA e11 (odsDiagQ q₁ q₂) + lam₂ • 1).mulVec u₂ = -G₂.ofLp := h₂.stationarity
  rw [shifted_odsMatA_eq_diagonal] at hstat₁ hstat₂
  have h0_1 := congrFun hstat₁ 0
  have h1_1 := congrFun hstat₁ 1
  have h0_2 := congrFun hstat₂ 0
  have h1_2 := congrFun hstat₂ 1
  rw [Matrix.mulVec_diagonal, ite_fin2_zero, Pi.neg_apply] at h0_1 h0_2
  rw [Matrix.mulVec_diagonal, ite_fin2_one, Pi.neg_apply] at h1_1 h1_2
  have hdiff0 : G₂.ofLp 0 - G₁.ofLp 0 =
      e11 ^ 2 * q₁ * (u₁ 0 - u₂ 0) + (lam₁ * u₁ 0 - lam₂ * u₂ 0) := by linarith
  have hdiff1 : G₂.ofLp 1 - G₁.ofLp 1 =
      e11 ^ 2 * q₂ * (u₁ 1 - u₂ 1) + (lam₁ * u₁ 1 - lam₂ * u₂ 1) := by linarith
  have hc₁ : lam₁ * (u₁ 0 ^ 2 + u₁ 1 ^ 2) = lam₁ * Ω_SO ^ 2 := by
    rw [← norm_toLp_fin2_sq]; exact h₁.lam_mul_norm_sq_eq
  have hc₂ : lam₂ * (u₂ 0 ^ 2 + u₂ 1 ^ 2) = lam₂ * Ω_SO ^ 2 := by
    rw [← norm_toLp_fin2_sq]; exact h₂.lam_mul_norm_sq_eq
  have hb₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 ≤ Ω_SO ^ 2 := by
    rw [← norm_toLp_fin2_sq]
    nlinarith [h₁.norm_le, norm_nonneg U₁]
  have hb₂ : u₂ 0 ^ 2 + u₂ 1 ^ 2 ≤ Ω_SO ^ 2 := by
    rw [← norm_toLp_fin2_sq]
    nlinarith [h₂.norm_le, norm_nonneg U₂]
  have hlam_cross₁ : 0 ≤ lam₁ * (u₁ 0 ^ 2 + u₁ 1 ^ 2 - (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1)) := by
    have hsq : 0 ≤ (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 := by positivity
    have hmul : lam₁ * (u₂ 0 ^ 2 + u₂ 1 ^ 2) ≤ lam₁ * Ω_SO ^ 2 :=
      mul_le_mul_of_nonneg_left hb₂ h₁.lam_nonneg
    have hmul_sq : 0 ≤ lam₁ * ((u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2) :=
      mul_nonneg h₁.lam_nonneg hsq
    linarith
  have hlam_cross₂ : 0 ≤ lam₂ * (u₂ 0 ^ 2 + u₂ 1 ^ 2 - (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1)) := by
    have hsq : 0 ≤ (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 := by positivity
    have hmul : lam₂ * (u₁ 0 ^ 2 + u₁ 1 ^ 2) ≤ lam₂ * Ω_SO ^ 2 :=
      mul_le_mul_of_nonneg_left hb₁ h₂.lam_nonneg
    have hmul_sq : 0 ≤ lam₂ * ((u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2) :=
      mul_nonneg h₂.lam_nonneg hsq
    linarith
  have hq_diff₀ :
      e11 ^ 2 * min q₁ q₂ * (u₁ 0 - u₂ 0) ^ 2 ≤ e11 ^ 2 * q₁ * (u₁ 0 - u₂ 0) ^ 2 := by
    have : 0 ≤ e11 ^ 2 * (u₁ 0 - u₂ 0) ^ 2 := by positivity
    have hmin₁ : min q₁ q₂ ≤ q₁ := min_le_left q₁ q₂
    nlinarith
  have hq_diff₁ :
      e11 ^ 2 * min q₁ q₂ * (u₁ 1 - u₂ 1) ^ 2 ≤ e11 ^ 2 * q₂ * (u₁ 1 - u₂ 1) ^ 2 := by
    have : 0 ≤ e11 ^ 2 * (u₁ 1 - u₂ 1) ^ 2 := by positivity
    have hmin₂ : min q₁ q₂ ≤ q₂ := min_le_right q₁ q₂
    nlinarith
  have hvar : (e11 ^ 2 * min q₁ q₂) * ‖U₁ - U₂‖ ^ 2 ≤ ⟪U₁ - U₂, G₂ - G₁⟫ := by
    have hnorm_diff : ‖U₁ - U₂‖ ^ 2 = (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 := by
      change ‖WithLp.toLp 2 (u₁ - u₂)‖ ^ 2 = _
      rw [norm_toLp_fin2_sq]
      rfl
    have hinner :
        ⟪U₁ - U₂, G₂ - G₁⟫ =
          (u₁ 0 - u₂ 0) * (G₂.ofLp 0 - G₁.ofLp 0) +
            (u₁ 1 - u₂ 1) * (G₂.ofLp 1 - G₁.ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [U₁, U₂, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [hnorm_diff, hinner, hdiff0, hdiff1]
    linarith [hlam_cross₁, hlam_cross₂, hq_diff₀, hq_diff₁]
  have hcs : ⟪U₁ - U₂, G₂ - G₁⟫ ≤ ‖U₁ - U₂‖ * ‖G₁ - G₂‖ := by
    rw [norm_sub_rev G₁ G₂]
    exact real_inner_le_norm (U₁ - U₂) (G₂ - G₁)
  have hineq : (e11 ^ 2 * min q₁ q₂) * ‖U₁ - U₂‖ ^ 2 ≤ ‖U₁ - U₂‖ * ‖G₁ - G₂‖ :=
    hvar.trans hcs
  rcases eq_or_lt_of_le (norm_nonneg (U₁ - U₂)) with hzero | hpos
  · rw [← hzero]
    positivity
  · have hmul : ((e11 ^ 2 * min q₁ q₂) * ‖U₁ - U₂‖) * ‖U₁ - U₂‖ ≤ ‖G₁ - G₂‖ * ‖U₁ - U₂‖ := by
      simpa only [sq, mul_assoc, mul_comm ‖U₁ - U₂‖ ‖G₁ - G₂‖] using hineq
    have hstep : (e11 ^ 2 * min q₁ q₂) * ‖U₁ - U₂‖ ≤ ‖G₁ - G₂‖ :=
      le_of_mul_le_mul_right hmul hpos
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hm_pos]
    exact hstep

/-- Closed-loop ODS-ILOS feedback control law `(p, s) ↦ u*(p, s)` in `EuclideanSpace ℝ (Fin 2)`
for diagonal weight parameters `(q₁, q₂)` and constant disturbance velocity `d_μ`. -/
noncomputable def odsILOSFeedback (q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    (odsOptimalControl q₁ q₂ e11 Ω_SO
      (odsVecG e11 (odsDiagQ q₁ q₂) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2)))

/-- Definitional unfolding of `odsILOSFeedback`. -/
lemma odsILOSFeedback_def (q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x =
      WithLp.toLp 2
        (odsOptimalControl q₁ q₂ e11 Ω_SO
          (odsVecG e11 (odsDiagQ q₁ q₂) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2))) := by rfl

private lemma lipschitzWith_crossTrackError (θ_r : ℝ) :
    LipschitzWith 1 (crossTrackError θ_r) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ ?_
  rw [Real.dist_eq, crossTrackError_def, crossTrackError_def, ← inner_sub_right, NNReal.coe_one,
    one_mul]
  calc
    |⟪pathDirPerp θ_r, p - q⟫| ≤ ‖pathDirPerp θ_r‖ * ‖p - q‖ := abs_real_inner_le_norm _ _
    _ = dist p q := by rw [norm_pathDirPerp, one_mul, dist_eq_norm]

private lemma lipschitzWith_ilosRefField (θ_r α_d σ₀ Δ_LOS : ℝ) :
    LipschitzWith (⟨|α_d| * (1 + |σ₀|), by positivity⟩ : NNReal)
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  change ‖ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2 - ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2‖ ≤
    (|α_d| * (1 + |σ₀|)) * dist x y
  rw [ilosRefField_eq_decomp, ilosRefField_eq_decomp]
  have hsub :
      ((α_d * Δ_LOS) • pathDir θ_r +
          (α_d * (-crossTrackError θ_r x.1 - σ₀ * x.2)) • pathDirPerp θ_r) -
        ((α_d * Δ_LOS) • pathDir θ_r +
          (α_d * (-crossTrackError θ_r y.1 - σ₀ * y.2)) • pathDirPerp θ_r) =
      (α_d * (-(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) - σ₀ * (x.2 - y.2))) •
        pathDirPerp θ_r := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  rw [hsub, norm_smul, norm_pathDirPerp, mul_one, Real.norm_eq_abs, abs_mul]
  have hε : |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| ≤ dist x y := by
    have h1 := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_crossTrackError θ_r) x.1 y.1
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    exact h1.trans (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  have hs : |x.2 - y.2| ≤ dist x y := by
    calc
      |x.2 - y.2| = dist x.2 y.2 := (Real.dist_eq x.2 y.2).symm
      _ ≤ dist x y := le_max_right (dist x.1 y.1) (dist x.2 y.2)
  have htri :
      |-(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) - σ₀ * (x.2 - y.2)| ≤
        |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| + |σ₀| * |x.2 - y.2| := by
    calc
      |-(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) - σ₀ * (x.2 - y.2)|
          = |(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) + σ₀ * (x.2 - y.2)| := by
            rw [← abs_neg]; ring_nf
      _ ≤ |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| + |σ₀ * (x.2 - y.2)| :=
            abs_add_le _ _
      _ = |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| + |σ₀| * |x.2 - y.2| := by
            rw [abs_mul]
  have hstep : |-(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) - σ₀ * (x.2 - y.2)| ≤
      (1 + |σ₀|) * dist x y := by
    have : |σ₀| * |x.2 - y.2| ≤ |σ₀| * dist x y := mul_le_mul_of_nonneg_left hs (abs_nonneg σ₀)
    linarith
  calc
    |α_d| * |-(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) - σ₀ * (x.2 - y.2)|
        ≤ |α_d| * ((1 + |σ₀|) * dist x y) := mul_le_mul_of_nonneg_left hstep (abs_nonneg α_d)
    _ = (|α_d| * (1 + |σ₀|)) * dist x y := (mul_assoc _ _ _).symm

private lemma lipschitzWith_odsVecG_diag {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (e11 : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    LipschitzWith (⟨|e11| * max q₁ q₂, by positivity⟩ : NNReal)
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v)) := by
  have hM_nn : 0 ≤ |e11| * max q₁ q₂ := by positivity
  refine lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ ?_
  change ‖WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁) -
      WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂)‖ ≤
    (|e11| * max q₁ q₂) * ‖v₁ - v₂‖
  have hsq :
      ‖WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁) -
          WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂)‖ ^ 2 ≤
        ((|e11| * max q₁ q₂) * ‖v₁ - v₂‖) ^ 2 := by
    change ‖WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁ -
        odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂)‖ ^ 2 ≤ _
    have hnorm_v : ‖v₁ - v₂‖ ^ 2 = (v₁ - v₂).ofLp 0 ^ 2 + (v₁ - v₂).ofLp 1 ^ 2 :=
      norm_toLp_fin2_sq (v₁ - v₂).ofLp
    rw [norm_toLp_fin2_sq, mul_pow, mul_pow, sq_abs, hnorm_v]
    have hc0 :
        (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁ - odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂) 0 =
          -(e11 * q₁ * (v₁ - v₂).ofLp 0) := by
      rw [Pi.sub_apply, odsVecG_def, odsVecG_def, smul_mulVec, smul_mulVec, Pi.smul_apply,
        Pi.smul_apply, odsDiagQ_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
        ite_fin2_zero]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul]
      ring
    have hc1 :
        (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁ - odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂) 1 =
          -(e11 * q₂ * (v₁ - v₂).ofLp 1) := by
      rw [Pi.sub_apply, odsVecG_def, odsVecG_def, smul_mulVec, smul_mulVec, Pi.smul_apply,
        Pi.smul_apply, odsDiagQ_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
        ite_fin2_one]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hc0, hc1, neg_sq, neg_sq]
    have hq1_le : q₁ ^ 2 ≤ (max q₁ q₂) ^ 2 := by nlinarith [le_max_left q₁ q₂]
    have hq2_le : q₂ ^ 2 ≤ (max q₁ q₂) ^ 2 := by nlinarith [le_max_right q₁ q₂]
    have ht0 :
        (e11 * q₁ * (v₁ - v₂).ofLp 0) ^ 2 ≤
          e11 ^ 2 * (max q₁ q₂) ^ 2 * (v₁ - v₂).ofLp 0 ^ 2 := by
      have : 0 ≤ e11 ^ 2 * (v₁ - v₂).ofLp 0 ^ 2 := by positivity
      nlinarith
    have ht1 :
        (e11 * q₂ * (v₁ - v₂).ofLp 1) ^ 2 ≤
          e11 ^ 2 * (max q₁ q₂) ^ 2 * (v₁ - v₂).ofLp 1 ^ 2 := by
      have : 0 ≤ e11 ^ 2 * (v₁ - v₂).ofLp 1 ^ 2 := by positivity
      nlinarith
    linarith
  have hRHS_nn : 0 ≤ (|e11| * max q₁ q₂) * ‖v₁ - v₂‖ := mul_nonneg hM_nn (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₁) -
      WithLp.toLp 2 (odsVecG e11 (odsDiagQ q₁ q₂) d_μ v₂)), hRHS_nn]

/-- Global Lipschitz continuity of the joint feedback law `odsILOSFeedback` on
`EuclideanSpace ℝ (Fin 2) × ℝ` for **all** positive diagonal weights `q₁ > 0, q₂ > 0`. -/
theorem lipschitzWith_odsILOSFeedback {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (θ_r α_d σ₀ Δ_LOS : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : NNReal, LipschitzWith K (odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ) := by
  have h1 := lipschitzWith_odsOptimalControl hq₁ hq₂ he11 hΩ
  have h2 := lipschitzWith_odsVecG_diag hq₁ hq₂ e11 d_μ
  have h3 := lipschitzWith_ilosRefField θ_r α_d σ₀ Δ_LOS
  exact ⟨_, (h1.comp h2).comp h3⟩

/-- Along any `AbsolutelyContinuousOnInterval` state trajectory `t ↦ (p t, s t)`, the feedback
control `t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (p t, s t)` is
`AbsolutelyContinuousOnInterval` for **all** `q₁ > 0, q₂ > 0`, `e11 ≠ 0`, and `Ω_SO > 0`. -/
theorem absolutelyContinuousOnInterval_odsILOSFeedback {q₁ q₂ e11 Ω_SO : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval (fun t ↦ (p t, s t)) a b) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (p t, s t)) a b := by
  obtain ⟨K, hK⟩ := lipschitzWith_odsILOSFeedback hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
  exact hK.comp_absolutelyContinuousOnInterval hγ

/-! ### Isotropic Closed-Form Saturation Control Law -/

/-- Closed-form isotropic ODS saturation control law: linear gain `-Ω₀ • G` inside the
unconstrained ball `‖G‖ < Ω_SO / Ω₀`, and radial projection `-(Ω_SO / ‖G‖) • G` outside. -/
noncomputable def isotropicODSControl (Ω₀ Ω_SO : ℝ) (G : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if ‖WithLp.toLp 2 G‖ < Ω_SO / Ω₀ then -(Ω₀ • G)
  else -((Ω_SO / ‖WithLp.toLp 2 G‖) • G)

/-- Definitional unfolding of `isotropicODSControl`. -/
lemma isotropicODSControl_def (Ω₀ Ω_SO : ℝ) (G : Fin 2 → ℝ) :
    isotropicODSControl Ω₀ Ω_SO G =
      if ‖WithLp.toLp 2 G‖ < Ω_SO / Ω₀ then -(Ω₀ • G)
      else -((Ω_SO / ‖WithLp.toLp 2 G‖) • G) := by rfl

/-- Inside the unsaturated ball `‖G‖ < Ω_SO / Ω₀`, `isotropicODSControl Ω₀ Ω_SO G` reduces to
the linear gain `-(Ω₀ • G)`. -/
theorem isotropicODSControl_of_norm_lt {Ω₀ Ω_SO : ℝ} {G : Fin 2 → ℝ}
    (hlt : ‖WithLp.toLp 2 G‖ < Ω_SO / Ω₀) :
    isotropicODSControl Ω₀ Ω_SO G = -(Ω₀ • G) := by
  rw [isotropicODSControl_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)

/-- When `q₁ = q₂ = 1 / (Ω₀ * e11²)` with `Ω₀ > 0`, `e11 ≠ 0`, and `Ω_SO > 0`, the unique TRS
minimizer `odsOptimalControl` coincides identically with `isotropicODSControl Ω₀ Ω_SO`. -/
theorem prop_trsSol_isotropic {Ω₀ q₁ q₂ e11 Ω_SO : ℝ} (hΩ₀ : 0 < Ω₀) (he11 : e11 ≠ 0)
    (hΩ : 0 < Ω_SO) (hq₁ : q₁ = 1 / (Ω₀ * e11 ^ 2)) (hq₂ : q₂ = 1 / (Ω₀ * e11 ^ 2))
    (G : Fin 2 → ℝ) :
    odsOptimalControl q₁ q₂ e11 Ω_SO G = isotropicODSControl Ω₀ Ω_SO G := by
  have hq₁_pos : 0 < q₁ := by rw [hq₁]; positivity
  have hq₂_pos : 0 < q₂ := by rw [hq₂]; positivity
  have hA := odsMatA_posDef he11 (odsDiagQ_posDef hq₁_pos hq₂_pos)
  have heq_diag : e11 ^ 2 * q₁ = 1 / Ω₀ ∧ e11 ^ 2 * q₂ = 1 / Ω₀ := by
    rw [hq₁, hq₂]
    have he2 : e11 ^ 2 ≠ 0 := pow_ne_zero 2 he11
    constructor <;> field_simp [hΩ₀.ne', he2]
  symm
  rw [isotropicODSControl_def]
  split_ifs with hlt
  · have hnorm_le : ‖WithLp.toLp 2 (-(Ω₀ • G))‖ ≤ Ω_SO := by
      rw [WithLp.toLp_neg, norm_neg, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hΩ₀]
      exact ((lt_div_iff₀' hΩ₀).mp hlt).le
    have hstat : (odsMatA e11 (odsDiagQ q₁ q₂) + (0 : ℝ) • 1).mulVec (-(Ω₀ • G)) = -G := by
      rw [shifted_odsMatA_eq_diagonal, heq_diag.1, heq_diag.2, funext_iff, Fin.forall_fin_two]
      constructor
      · rw [Matrix.mulVec_diagonal, ite_fin2_zero, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp [hΩ₀.ne']; ring
      · rw [Matrix.mulVec_diagonal, ite_fin2_one, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp [hΩ₀.ne']; ring
    have hKKT :
        Optimization.IsTrBallKKT (odsMatA e11 (odsDiagQ q₁ q₂)) G Ω_SO (-(Ω₀ • G)) 0 := by
      rw [Optimization.isTrBallKKT_iff]
      exact ⟨le_rfl, hstat, hnorm_le, by ring⟩
    exact odsOptimalControl_unique hq₁_pos hq₂_pos he11 hΩ hnorm_le
      ((Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ hnorm_le).mpr ⟨0, hKKT⟩)
  · have hge : Ω_SO / Ω₀ ≤ ‖WithLp.toLp 2 G‖ := not_lt.mp hlt
    have hG_pos : 0 < ‖WithLp.toLp 2 G‖ := lt_of_lt_of_le (div_pos hΩ hΩ₀) hge
    let lam : ℝ := ‖WithLp.toLp 2 G‖ / Ω_SO - 1 / Ω₀
    have hlam_nn : 0 ≤ lam := by
      have : 1 / Ω₀ ≤ ‖WithLp.toLp 2 G‖ / Ω_SO := by
        rw [div_le_div_iff₀ hΩ₀ hΩ]
        have := (div_le_iff₀ hΩ₀).mp hge
        linarith
      linarith
    have hnorm_eq : ‖WithLp.toLp 2 (-((Ω_SO / ‖WithLp.toLp 2 G‖) • G))‖ = Ω_SO := by
      rw [WithLp.toLp_neg, norm_neg, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hΩ hG_pos), div_mul_cancel₀ Ω_SO hG_pos.ne']
    have hstat :
        (odsMatA e11 (odsDiagQ q₁ q₂) + lam • 1).mulVec
          (-((Ω_SO / ‖WithLp.toLp 2 G‖) • G)) = -G := by
      rw [shifted_odsMatA_eq_diagonal, heq_diag.1, heq_diag.2, funext_iff, Fin.forall_fin_two]
      have hsum : 1 / Ω₀ + lam = ‖WithLp.toLp 2 G‖ / Ω_SO := by simp [lam]
      constructor
      · rw [Matrix.mulVec_diagonal, ite_fin2_zero, hsum, Pi.neg_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hΩ.ne', hG_pos.ne']
      · rw [Matrix.mulVec_diagonal, ite_fin2_one, hsum, Pi.neg_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hΩ.ne', hG_pos.ne']
    have hKKT :
        Optimization.IsTrBallKKT (odsMatA e11 (odsDiagQ q₁ q₂)) G Ω_SO
          (-((Ω_SO / ‖WithLp.toLp 2 G‖) • G)) lam := by
      rw [Optimization.isTrBallKKT_iff]
      exact ⟨hlam_nn, hstat, hnorm_eq.le, by rw [hnorm_eq, sub_self, mul_zero]⟩
    exact odsOptimalControl_unique hq₁_pos hq₂_pos he11 hΩ hnorm_eq.le
      ((Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT hA G hΩ hnorm_eq.le).mpr
        ⟨lam, hKKT⟩)

/-- Step-out norm bound `‖isotropicODSControl Ω₀ Ω_SO G‖ ≤ Ω_SO` for `Ω₀ > 0` and `Ω_SO > 0`. -/
theorem norm_isotropicODSControl_le {Ω₀ Ω_SO : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω_SO)
    (G : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO G)‖ ≤ Ω_SO := by
  have hq : 0 < 1 / (Ω₀ * (1 : ℝ) ^ 2) := by positivity
  rw [← prop_trsSol_isotropic hΩ₀ one_ne_zero hΩ rfl rfl G]
  exact odsOptimalControl_norm_le hq hq one_ne_zero hΩ G

/-- Global Lipschitz continuity of `isotropicODSControl Ω₀ Ω_SO` with Lipschitz constant `Ω₀`. -/
theorem lipschitzWith_isotropicODSControl {Ω₀ Ω_SO : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω_SO) :
    LipschitzWith (⟨Ω₀, hΩ₀.le⟩ : NNReal)
      (fun G : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO G.ofLp)) := by
  let q : ℝ := 1 / (Ω₀ * (1 : ℝ) ^ 2)
  have hq : 0 < q := by positivity
  have hlip := lipschitzWith_odsOptimalControl hq hq one_ne_zero hΩ
  have hfun :
      (fun G : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO G.ofLp)) =
      (fun G : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (odsOptimalControl q q 1 Ω_SO G.ofLp)) := by
    ext G i
    exact congrFun (prop_trsSol_isotropic hΩ₀ one_ne_zero hΩ rfl rfl G.ofLp).symm i
  have hK : (⟨Ω₀, hΩ₀.le⟩ : NNReal) = ⟨1 / ((1 : ℝ) ^ 2 * min q q), by positivity⟩ := by
    ext
    change Ω₀ = 1 / ((1 : ℝ) ^ 2 * min (1 / (Ω₀ * (1 : ℝ) ^ 2)) (1 / (Ω₀ * (1 : ℝ) ^ 2)))
    rw [min_self]
    field_simp [hΩ₀.ne']
  rw [hfun, hK]
  exact hlip

/-- Smoothness (`C^∞`) of `isotropicODSControl Ω₀ Ω_SO` at every `G` away from the saturation
sphere `{G | ‖G‖ = Ω_SO / Ω₀}`. -/
theorem contDiffAt_isotropicODSControl_of_norm_ne {Ω₀ Ω_SO : ℝ} (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω_SO)
    {G : EuclideanSpace ℝ (Fin 2)} (hG : ‖G‖ ≠ Ω_SO / Ω₀) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun H : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO H.ofLp)) G := by
  rcases lt_or_gt_of_ne hG with hlt | hgt
  · have hev :
        (fun H : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO H.ofLp)) =ᶠ[𝓝 G]
        (fun H : EuclideanSpace ℝ (Fin 2) ↦ -(Ω₀ • H)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with H hH
      rw [isotropicODSControl_def]
      change WithLp.toLp 2 (if ‖H‖ < Ω_SO / Ω₀ then -(Ω₀ • H.ofLp) else _) = -(Ω₀ • H)
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hH)]
      rfl
    exact ((contDiffAt_id).const_smul Ω₀).neg.congr_of_eventuallyEq hev
  · have hG_pos : 0 < ‖G‖ := lt_trans (div_pos hΩ hΩ₀) hgt
    have hG_ne : G ≠ 0 := norm_ne_zero_iff.mp hG_pos.ne'
    have hev :
        (fun H : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO H.ofLp)) =ᶠ[𝓝 G]
        (fun H : EuclideanSpace ℝ (Fin 2) ↦ -((Ω_SO * (‖H‖)⁻¹) • H)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with H hH
      rw [isotropicODSControl_def]
      change WithLp.toLp 2 (if ‖H‖ < Ω_SO / Ω₀ then _ else -((Ω_SO / ‖H‖) • H.ofLp)) = _
      rw [ite_eq_right_iff.mpr fun hlt' ↦ False.elim ((not_lt_of_gt hH) hlt'), div_eq_mul_inv]
      rfl
    have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun H : EuclideanSpace ℝ (Fin 2) ↦ ‖H‖) G :=
      contDiffAt_norm ℝ hG_ne
    have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun H : EuclideanSpace ℝ (Fin 2) ↦ (‖H‖)⁻¹) G :=
      (contDiffAt_inv ℝ hG_pos.ne').comp G hnorm_cd
    have hsc_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun H : EuclideanSpace ℝ (Fin 2) ↦ Ω_SO * (‖H‖)⁻¹) G :=
      (contDiffAt_const (c := Ω_SO)).mul hinv_cd
    exact (hsc_cd.smul contDiffAt_id).neg.congr_of_eventuallyEq hev

/-- Smoothness (`C^∞`) of the joint state-space isotropic control law `(p, s) ↦ u*(p, s)` at every
`(p, s)` outside the saturation level set `{‖G_μ(p, s)‖ = Ω_SO / Ω₀}`. -/
theorem contDiffAt_isotropicODSILOSFeedback_of_norm_ne {Ω₀ Ω_SO : ℝ}
    (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω_SO)
    (e11 θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hx : ‖WithLp.toLp 2 (odsVecG e11
        (odsDiagQ (1 / (Ω₀ * e11 ^ 2)) (1 / (Ω₀ * e11 ^ 2)))
        d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2))‖ ≠ Ω_SO / Ω₀) :
    let q := 1 / (Ω₀ * e11 ^ 2)
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
          (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2))))
      x := by
  intro q
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
    WithLp.toLp 2 (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2))
  have hg_eq : g = fun y ↦
      (e11 * q) •
        (d_μ - ((α_d * Δ_LOS) • pathDir θ_r +
          (α_d * (-⟪pathDirPerp θ_r, y.1⟫ - σ₀ * y.2)) • pathDirPerp θ_r)) := by
    ext y i
    change (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2)) i = _
    rw [odsVecG_def, odsDiagQ_def, ilosRefField_eq_decomp, crossTrackError_def, smul_mulVec,
      Pi.smul_apply, Matrix.mulVec_diagonal]
    simp only [ite_self, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_eq]
    have hinner : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪pathDirPerp θ_r, y.1⟫) :=
      contDiff_const.inner ℝ contDiff_fst
    have hcoef : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦ α_d * (-⟪pathDirPerp θ_r, y.1⟫ - σ₀ * y.2)) :=
      contDiff_const.mul (hinner.neg.sub (contDiff_const.mul contDiff_snd))
    have hperp : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (α_d * (-⟪pathDirPerp θ_r, y.1⟫ - σ₀ * y.2)) • pathDirPerp θ_r) :=
      hcoef.smul contDiff_const
    have hvd_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (α_d * Δ_LOS) • pathDir θ_r +
            (α_d * (-⟪pathDirPerp θ_r, y.1⟫ - σ₀ * y.2)) • pathDirPerp θ_r) :=
      contDiff_const.add hperp
    exact (contDiff_const.sub hvd_cd).const_smul (e11 * q)
  change ContDiffAt ℝ (⊤ : ℕ∞)
    ((fun H : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO H.ofLp)) ∘ g) x
  exact (contDiffAt_isotropicODSControl_of_norm_ne hΩ₀ hΩ hx).comp x hg_cd.contDiffAt

/-- Along any `AbsolutelyContinuousOnInterval` state trajectory `t ↦ (p t, s t)`, the composed
isotropic ODS control law is `AbsolutelyContinuousOnInterval` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_isotropicODSControl
    {Ω₀ e11 Ω_SO : ℝ} (hΩ₀ : 0 < Ω₀) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval (fun t ↦ (p t, s t)) a b) :
    let q := 1 / (Ω₀ * e11 ^ 2)
    AbsolutelyContinuousOnInterval
      (fun t ↦ WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
        (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)))))
      a b := by
  intro q
  have hq : 0 < q := by positivity
  have heq :
      (fun t ↦ WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
        (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t))))) =
      (fun t ↦ odsILOSFeedback q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (p t, s t)) := by
    ext t i
    rw [odsILOSFeedback_def]
    exact congrFun (prop_trsSol_isotropic hΩ₀ he11 hΩ rfl rfl _).symm i
  rw [heq]
  exact absolutelyContinuousOnInterval_odsILOSFeedback hq hq he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ hγ

/-! ### Closed-Loop ODS-ILOS Vector Field and Trajectory Well-Posedness -/

private lemma lipschitzWith_ratUnitOdd {Δ_LOS : ℝ} (hΔ : 0 < Δ_LOS) :
    LipschitzWith (⟨1 / Δ_LOS ^ 2, by positivity⟩ : NNReal)
      (fun u : ℝ ↦ u / (u ^ 2 + Δ_LOS ^ 2)) := by
  have hden_pos : ∀ u : ℝ, 0 < u ^ 2 + Δ_LOS ^ 2 := fun u ↦
    add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hΔ)
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ w / (w ^ 2 + Δ_LOS ^ 2))
        ((Δ_LOS ^ 2 - u ^ 2) / (u ^ 2 + Δ_LOS ^ 2) ^ 2) u := by
    intro u
    have hnum : HasDerivAt (fun w : ℝ ↦ w) 1 u := hasDerivAt_id u
    have hden : HasDerivAt (fun w : ℝ ↦ w ^ 2 + Δ_LOS ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id u).pow 2).add_const (Δ_LOS ^ 2)
    refine (hnum.div hden (hden_pos u).ne').congr_deriv ?_
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs, (hderiv u).deriv,
    abs_div, abs_of_pos (sq_pos_of_pos (hden_pos u))]
  have hnum_le : |Δ_LOS ^ 2 - u ^ 2| ≤ u ^ 2 + Δ_LOS ^ 2 := by
    calc
      |Δ_LOS ^ 2 - u ^ 2| ≤ |Δ_LOS ^ 2| + |u ^ 2| := abs_sub _ _
      _ = u ^ 2 + Δ_LOS ^ 2 := by
            rw [abs_of_pos (sq_pos_of_pos hΔ), abs_of_nonneg (sq_nonneg u), add_comm]
  calc
    |Δ_LOS ^ 2 - u ^ 2| / (u ^ 2 + Δ_LOS ^ 2) ^ 2
        ≤ (u ^ 2 + Δ_LOS ^ 2) / (u ^ 2 + Δ_LOS ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = 1 / (u ^ 2 + Δ_LOS ^ 2) := by
          field_simp [(hden_pos u).ne']
    _ ≤ 1 / Δ_LOS ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hΔ)
            (le_add_of_nonneg_left (sq_nonneg u))

private lemma lipschitzWith_ratUnitEven {Δ_LOS : ℝ} (hΔ : 0 < Δ_LOS) :
    LipschitzWith (⟨1 / Δ_LOS ^ 2, by positivity⟩ : NNReal)
      (fun u : ℝ ↦ Δ_LOS / (u ^ 2 + Δ_LOS ^ 2)) := by
  have hden_pos : ∀ u : ℝ, 0 < u ^ 2 + Δ_LOS ^ 2 := fun u ↦
    add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hΔ)
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ Δ_LOS / (w ^ 2 + Δ_LOS ^ 2))
        (-(2 * Δ_LOS * u) / (u ^ 2 + Δ_LOS ^ 2) ^ 2) u := by
    intro u
    have hden : HasDerivAt (fun w : ℝ ↦ w ^ 2 + Δ_LOS ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id u).pow 2).add_const (Δ_LOS ^ 2)
    refine ((hasDerivAt_const u Δ_LOS).div hden (hden_pos u).ne').congr_deriv ?_
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs, (hderiv u).deriv,
    abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos hΔ, abs_of_pos (sq_pos_of_pos (hden_pos u))]
  have hnum_le : 2 * Δ_LOS * |u| ≤ u ^ 2 + Δ_LOS ^ 2 := by
    have hsq : 0 ≤ (|u| - Δ_LOS) ^ 2 := sq_nonneg _
    have habs_sq : |u| ^ 2 = u ^ 2 := sq_abs u
    linarith
  calc
    (2 * Δ_LOS * |u|) / (u ^ 2 + Δ_LOS ^ 2) ^ 2
        ≤ (u ^ 2 + Δ_LOS ^ 2) / (u ^ 2 + Δ_LOS ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = 1 / (u ^ 2 + Δ_LOS ^ 2) := by
          field_simp [(hden_pos u).ne']
    _ ≤ 1 / Δ_LOS ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hΔ)
            (le_add_of_nonneg_left (sq_nonneg u))

/-- Global Lipschitz continuity of the ILOS integrator drift when `σ₀ = 0` and `0 < Δ_LOS`. -/
theorem lipschitzWith_ilosIntegratorDrift_of_sigma_zero {Δ_LOS : ℝ} (hΔ : 0 < Δ_LOS)
    (k_d θ_r : ℝ) :
    LipschitzWith (⟨|k_d| + 1 / Δ_LOS, by positivity⟩ : NNReal)
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ilosIntegratorDrift 0 Δ_LOS k_d (crossTrackError θ_r x.1) x.2) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [Real.dist_eq, ilosIntegratorDrift_def, ilosIntegratorDrift_def]
  simp only [zero_mul, add_zero]
  have hε : |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| ≤ dist x y := by
    have h1 := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_crossTrackError θ_r) x.1 y.1
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    exact h1.trans (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  have hs : |x.2 - y.2| ≤ dist x y :=
    (Real.dist_eq x.2 y.2).symm.trans_le (le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have hrat := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_ratUnitOdd hΔ)
    (crossTrackError θ_r x.1) (crossTrackError θ_r y.1)
  rw [Real.dist_eq, Real.dist_eq] at hrat
  have hdiff :
      (-k_d * x.2 + Δ_LOS * (crossTrackError θ_r x.1 / (crossTrackError θ_r x.1 ^ 2 + Δ_LOS ^ 2))) -
        (-k_d * y.2 + Δ_LOS * (crossTrackError θ_r y.1 / (crossTrackError θ_r y.1 ^ 2 +
          Δ_LOS ^ 2))) =
      (-k_d) * (x.2 - y.2) +
        Δ_LOS * (crossTrackError θ_r x.1 / (crossTrackError θ_r x.1 ^ 2 + Δ_LOS ^ 2) -
          crossTrackError θ_r y.1 / (crossTrackError θ_r y.1 ^ 2 + Δ_LOS ^ 2)) := by ring
  rw [hdiff]
  calc
    |(-k_d) * (x.2 - y.2) +
        Δ_LOS * (crossTrackError θ_r x.1 / (crossTrackError θ_r x.1 ^ 2 + Δ_LOS ^ 2) -
          crossTrackError θ_r y.1 / (crossTrackError θ_r y.1 ^ 2 + Δ_LOS ^ 2))|
        ≤ |(-k_d) * (x.2 - y.2)| +
          |Δ_LOS * (crossTrackError θ_r x.1 / (crossTrackError θ_r x.1 ^ 2 + Δ_LOS ^ 2) -
            crossTrackError θ_r y.1 / (crossTrackError θ_r y.1 ^ 2 + Δ_LOS ^ 2))| :=
          abs_add_le _ _
    _ = |k_d| * |x.2 - y.2| +
          Δ_LOS * |crossTrackError θ_r x.1 / (crossTrackError θ_r x.1 ^ 2 + Δ_LOS ^ 2) -
            crossTrackError θ_r y.1 / (crossTrackError θ_r y.1 ^ 2 + Δ_LOS ^ 2)| := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_pos hΔ]
    _ ≤ |k_d| * dist x y + Δ_LOS * ((1 / Δ_LOS ^ 2) * dist x y) := by
          gcongr
          exact hrat.trans (mul_le_mul_of_nonneg_left hε (div_nonneg zero_le_one (sq_nonneg Δ_LOS)))
    _ = (|k_d| + 1 / Δ_LOS) * dist x y := by
          field_simp [hΔ.ne']

/-- Radially clamped ILOS integrator drift replacing `s` inside the nonlinear denominator by
`max (-R) (min R s)`, agreeing with `ilosIntegratorDrift` on `{|s| ≤ R}` and globally Lipschitz
for all `σ₀ : ℝ`. -/
noncomputable def ilosIntegratorDriftClamped (σ₀ Δ_LOS k_d R ε s : ℝ) : ℝ :=
  -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * max (-R) (min R s)) ^ 2 + Δ_LOS ^ 2))

/-- Definitional unfolding of `ilosIntegratorDriftClamped`. -/
lemma ilosIntegratorDriftClamped_def (σ₀ Δ_LOS k_d R ε s : ℝ) :
    ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R ε s =
      -k_d * s + Δ_LOS * (ε / ((ε + σ₀ * max (-R) (min R s)) ^ 2 + Δ_LOS ^ 2)) := by rfl

/-- On `{s | |s| ≤ R}`, `ilosIntegratorDriftClamped` coincides with `ilosIntegratorDrift`. -/
lemma ilosIntegratorDriftClamped_eq_of_abs_le {σ₀ Δ_LOS k_d R ε s : ℝ} (hs : |s| ≤ R) :
    ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R ε s = ilosIntegratorDrift σ₀ Δ_LOS k_d ε s := by
  rw [abs_le] at hs
  have hclamp : max (-R) (min R s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  rw [ilosIntegratorDriftClamped_def, ilosIntegratorDrift_def, hclamp]

/-- Global Lipschitz continuity of `ilosIntegratorDriftClamped` on `EuclideanSpace ℝ (Fin 2) × ℝ`
for all `σ₀ : ℝ`, `0 < Δ_LOS`, and `0 ≤ R`. -/
theorem lipschitzWith_ilosIntegratorDriftClamped {Δ_LOS R : ℝ} (hΔ : 0 < Δ_LOS) (hR : 0 ≤ R)
    (σ₀ k_d θ_r : ℝ) :
    ∃ K : NNReal, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r x.1) x.2) := by
  let clamp : ℝ → ℝ := fun s ↦ max (-R) (min R s)
  have hclamp_lip : LipschitzWith 1 clamp := by
    simpa [clamp] using
      (LipschitzWith.const (-R)).max ((LipschitzWith.const R).min LipschitzWith.id)
  have hclamp_bd : ∀ s : ℝ, |clamp s| ≤ R := fun s ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left R s)⟩
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun x ↦
    crossTrackError θ_r x.1 + σ₀ * clamp x.2
  have hu_lip : ∃ Ku : NNReal, LipschitzWith Ku u := by
    refine ⟨⟨1 + |σ₀|, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    have hε : |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| ≤ dist x y := by
      have h1 := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_crossTrackError θ_r) x.1 y.1
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (le_max_left (dist x.1 y.1) (dist x.2 y.2))
    have hc : |clamp x.2 - clamp y.2| ≤ dist x y := by
      have h1 := lipschitzWith_iff_dist_le_mul.mp hclamp_lip x.2 y.2
      rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (le_max_right (dist x.1 y.1) (dist x.2 y.2))
    have hdiff : u x - u y =
        (crossTrackError θ_r x.1 - crossTrackError θ_r y.1) + σ₀ * (clamp x.2 - clamp y.2) := by
      dsimp [u]; ring
    rw [hdiff]
    calc
      |(crossTrackError θ_r x.1 - crossTrackError θ_r y.1) + σ₀ * (clamp x.2 - clamp y.2)|
          ≤ |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| + |σ₀ * (clamp x.2 - clamp y.2)| :=
            abs_add_le _ _
      _ = |crossTrackError θ_r x.1 - crossTrackError θ_r y.1| + |σ₀| * |clamp x.2 - clamp y.2| := by
            rw [abs_mul]
      _ ≤ dist x y + |σ₀| * dist x y := by gcongr
      _ = (1 + |σ₀|) * dist x y := by ring
  obtain ⟨Ku, hKu⟩ := hu_lip
  let g : ℝ → ℝ := fun w ↦ w / (w ^ 2 + Δ_LOS ^ 2)
  let h : ℝ → ℝ := fun w ↦ Δ_LOS / (w ^ 2 + Δ_LOS ^ 2)
  have hh_bd : ∀ w : ℝ, |h w| ≤ 1 / Δ_LOS := fun w ↦ by
    dsimp [h]
    have hden : 0 < w ^ 2 + Δ_LOS ^ 2 := by positivity
    rw [abs_of_pos (div_pos hΔ hden)]
    calc
      Δ_LOS / (w ^ 2 + Δ_LOS ^ 2) ≤ Δ_LOS / Δ_LOS ^ 2 :=
        div_le_div_of_nonneg_left hΔ.le (sq_pos_of_pos hΔ) (le_add_of_nonneg_left (sq_nonneg w))
      _ = 1 / Δ_LOS := by field_simp [hΔ.ne']
  let Ktot : ℝ := |k_d| + Δ_LOS * ((1 / Δ_LOS ^ 2) * Ku) +
    (|σ₀| * R * ((1 / Δ_LOS ^ 2) * Ku) + (1 / Δ_LOS) * |σ₀|)
  refine ⟨⟨Ktot, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  have hid_x : ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r x.1) x.2 =
      -k_d * x.2 + Δ_LOS * g (u x) - (σ₀ * clamp x.2) * h (u x) := by
    rw [ilosIntegratorDriftClamped_def]
    dsimp [g, h, u, clamp]
    have hden : (crossTrackError θ_r x.1 + σ₀ * max (-R) (min R x.2)) ^ 2 + Δ_LOS ^ 2 ≠ 0 := by
      positivity
    field_simp [hden]; ring
  have hid_y : ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r y.1) y.2 =
      -k_d * y.2 + Δ_LOS * g (u y) - (σ₀ * clamp y.2) * h (u y) := by
    rw [ilosIntegratorDriftClamped_def]
    dsimp [g, h, u, clamp]
    have hden : (crossTrackError θ_r y.1 + σ₀ * max (-R) (min R y.2)) ^ 2 + Δ_LOS ^ 2 ≠ 0 := by
      positivity
    field_simp [hden]; ring
  rw [hid_x, hid_y]
  have hs : |x.2 - y.2| ≤ dist x y :=
    (Real.dist_eq x.2 y.2).symm.trans_le (le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have hc : |clamp x.2 - clamp y.2| ≤ dist x y := by
    have h1 := lipschitzWith_iff_dist_le_mul.mp hclamp_lip x.2 y.2
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans (le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have hu_xy : |u x - u y| ≤ Ku * dist x y := by
    simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hKu x y
  have hg_xy : |g (u x) - g (u y)| ≤ (1 / Δ_LOS ^ 2) * Ku * dist x y := by
    have hg_u : |g (u x) - g (u y)| ≤ (1 / Δ_LOS ^ 2) * |u x - u y| := by
      have h1 := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_ratUnitOdd hΔ) (u x) (u y)
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1
    exact hg_u.trans
      ((mul_le_mul_of_nonneg_left hu_xy (div_nonneg zero_le_one (sq_nonneg Δ_LOS))).trans_eq
        (by ring))
  have hh_xy : |h (u x) - h (u y)| ≤ (1 / Δ_LOS ^ 2) * Ku * dist x y := by
    have hh_u : |h (u x) - h (u y)| ≤ (1 / Δ_LOS ^ 2) * |u x - u y| := by
      have h1 := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_ratUnitEven hΔ) (u x) (u y)
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1
    exact hh_u.trans
      ((mul_le_mul_of_nonneg_left hu_xy (div_nonneg zero_le_one (sq_nonneg Δ_LOS))).trans_eq
        (by ring))
  have hprod :
      |(σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y)| ≤
        (|σ₀| * R * ((1 / Δ_LOS ^ 2) * Ku) + (1 / Δ_LOS) * |σ₀|) * dist x y := by
    have hdecomp :
        (σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y) =
          (σ₀ * clamp x.2) * (h (u x) - h (u y)) + h (u y) * (σ₀ * (clamp x.2 - clamp y.2)) := by
      ring
    rw [hdecomp]
    calc
      |(σ₀ * clamp x.2) * (h (u x) - h (u y)) + h (u y) * (σ₀ * (clamp x.2 - clamp y.2))|
          ≤ |(σ₀ * clamp x.2) * (h (u x) - h (u y))| +
            |h (u y) * (σ₀ * (clamp x.2 - clamp y.2))| := abs_add_le _ _
      _ = |σ₀| * |clamp x.2| * |h (u x) - h (u y)| +
            |h (u y)| * (|σ₀| * |clamp x.2 - clamp y.2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
      _ ≤ |σ₀| * R * ((1 / Δ_LOS ^ 2) * Ku * dist x y) +
            (1 / Δ_LOS) * (|σ₀| * dist x y) := by
          gcongr
          · exact hclamp_bd x.2
          · exact hh_bd (u y)
      _ = (|σ₀| * R * ((1 / Δ_LOS ^ 2) * Ku) + (1 / Δ_LOS) * |σ₀|) * dist x y := by ring
  have hdiff_all :
      (-k_d * x.2 + Δ_LOS * g (u x) - (σ₀ * clamp x.2) * h (u x)) -
        (-k_d * y.2 + Δ_LOS * g (u y) - (σ₀ * clamp y.2) * h (u y)) =
      (-k_d) * (x.2 - y.2) + Δ_LOS * (g (u x) - g (u y)) -
        ((σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y)) := by ring
  rw [hdiff_all]
  calc
    |(-k_d) * (x.2 - y.2) + Δ_LOS * (g (u x) - g (u y)) -
        ((σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y))|
        ≤ |(-k_d) * (x.2 - y.2) + Δ_LOS * (g (u x) - g (u y))| +
          |(σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y)| := abs_sub _ _
    _ ≤ |(-k_d) * (x.2 - y.2)| + |Δ_LOS * (g (u x) - g (u y))| +
          |(σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y)| := by
          gcongr; exact abs_add_le _ _
    _ = |k_d| * |x.2 - y.2| + Δ_LOS * |g (u x) - g (u y)| +
          |(σ₀ * clamp x.2) * h (u x) - (σ₀ * clamp y.2) * h (u y)| := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_pos hΔ]
    _ ≤ |k_d| * dist x y + Δ_LOS * ((1 / Δ_LOS ^ 2) * Ku * dist x y) +
          (|σ₀| * R * ((1 / Δ_LOS ^ 2) * Ku) + (1 / Δ_LOS) * |σ₀|) * dist x y := by
          gcongr
    _ = Ktot * dist x y := by dsimp [Ktot]; ring

/-- Local Lipschitz continuity of `ilosIntegratorDrift` on every bounded strip `{x | |x.2| ≤ R}`
for all `σ₀ : ℝ` and `0 < Δ_LOS`. -/
theorem lipschitzOnWith_ilosIntegratorDrift {Δ_LOS R : ℝ} (hΔ : 0 < Δ_LOS) (hR : 0 ≤ R)
    (σ₀ k_d θ_r : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r x.1) x.2)
      {x : EuclideanSpace ℝ (Fin 2) × ℝ | |x.2| ≤ R} := by
  obtain ⟨K, hK⟩ := lipschitzWith_ilosIntegratorDriftClamped hΔ hR σ₀ k_d θ_r
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [← ilosIntegratorDriftClamped_eq_of_abs_le hx, ← ilosIntegratorDriftClamped_eq_of_abs_le hy]
  exact lipschitzWith_iff_dist_le_mul.mp hK x y

/-- Full constrained ODS-ILOS closed-loop vector field on `EuclideanSpace ℝ (Fin 2) × ℝ` with
plant dynamics `ṗ = e11 • odsILOSFeedback ... x + d_μ` and integrator dynamics
`ṡ = ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r p) s`. -/
noncomputable def odsILOSClosedLoopField (q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ,
    ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r x.1) x.2)

/-- Definitional unfolding of `odsILOSClosedLoopField`. -/
lemma odsILOSClosedLoopField_def (q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ x =
      (e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ,
        ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r x.1) x.2) := by rfl

private noncomputable def odsILOSClosedLoopFieldClamped
    (q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ,
    ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r x.1) x.2)

private lemma lipschitzWith_odsILOSClosedLoopField_first {q₁ q₂ e11 Ω_SO : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : NNReal, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ) := by
  obtain ⟨Ku, hKu⟩ := lipschitzWith_odsILOSFeedback hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
  refine ⟨⟨|e11| * Ku, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h1 := lipschitzWith_iff_dist_le_mul.mp hKu x y
  rw [dist_eq_norm] at h1
  calc
    |e11| * ‖odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x -
        odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ y‖
        ≤ |e11| * (Ku * dist x y) := mul_le_mul_of_nonneg_left h1 (abs_nonneg e11)
    _ = (|e11| * Ku) * dist x y := (mul_assoc _ _ _).symm

private lemma lipschitzWith_ilosIntegratorDriftClamped_ne_zero {Δ_LOS R : ℝ} (hΔ : Δ_LOS ≠ 0)
    (hR : 0 ≤ R) (σ₀ k_d θ_r : ℝ) :
    ∃ K : NNReal, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r x.1) x.2) := by
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · obtain ⟨K, hK⟩ := lipschitzWith_ilosIntegratorDriftClamped (neg_pos.mpr hneg) hR σ₀ (-k_d) θ_r
    refine ⟨K, ?_⟩
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R (crossTrackError θ_r x.1) x.2) =
        fun x ↦ -(ilosIntegratorDriftClamped σ₀ (-Δ_LOS) (-k_d) R (crossTrackError θ_r x.1)
          x.2) := by
      ext x; rw [ilosIntegratorDriftClamped_def, ilosIntegratorDriftClamped_def]; ring
    rw [hfun]; exact hK.neg
  · exact lipschitzWith_ilosIntegratorDriftClamped hpos hR σ₀ k_d θ_r

private lemma lipschitzWith_odsILOSClosedLoopFieldClamped {q₁ q₂ e11 Ω_SO Δ_LOS R : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (hΔ : Δ_LOS ≠ 0) (hR : 0 ≤ R) (θ_r α_d σ₀ k_d : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : NNReal, LipschitzWith K
      (odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ) := by
  obtain ⟨K₁, hK₁⟩ :=
    lipschitzWith_odsILOSClosedLoopField_first hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
  obtain ⟨K₂, hK₂⟩ := lipschitzWith_ilosIntegratorDriftClamped_ne_zero hΔ hR σ₀ k_d θ_r
  exact ⟨max K₁ K₂, hK₁.prodMk hK₂⟩

/-- Global Lipschitz continuity of `odsILOSClosedLoopField` when `σ₀ = 0`, `0 < q₁`, `0 < q₂`,
`e11 ≠ 0`, `0 < Ω_SO`, and `0 < Δ_LOS`. -/
theorem lipschitzWith_odsILOSClosedLoopField_of_sigma_zero {q₁ q₂ e11 Ω_SO Δ_LOS : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (hΔ : 0 < Δ_LOS)
    (θ_r α_d k_d : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : NNReal, LipschitzWith K
      (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d 0 Δ_LOS k_d d_μ) := by
  obtain ⟨K₁, hK₁⟩ :=
    lipschitzWith_odsILOSClosedLoopField_first hq₁ hq₂ he11 hΩ θ_r α_d 0 Δ_LOS d_μ
  have hK₂ := lipschitzWith_ilosIntegratorDrift_of_sigma_zero hΔ k_d θ_r
  exact ⟨_, hK₁.prodMk hK₂⟩

/-- Local Lipschitz continuity of `odsILOSClosedLoopField` on every strip `{x | |x.2| ≤ R}`
whenever `0 < q₁`, `0 < q₂`, `e11 ≠ 0`, `0 < Ω_SO`, and `0 < Δ_LOS`. -/
theorem lipschitzOnWith_odsILOSClosedLoopField {q₁ q₂ e11 Ω_SO Δ_LOS R : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (hΔ : 0 < Δ_LOS) (hR : 0 ≤ R) (θ_r α_d σ₀ k_d : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) :
    ∃ K : NNReal, LipschitzOnWith K
      (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ)
      {x : EuclideanSpace ℝ (Fin 2) × ℝ | |x.2| ≤ R} := by
  obtain ⟨K, hK⟩ :=
    lipschitzWith_odsILOSClosedLoopFieldClamped hq₁ hq₂ he11 hΩ hΔ.ne' hR θ_r α_d σ₀ k_d d_μ
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [odsILOSClosedLoopField_def, odsILOSClosedLoopField_def]
  have hx' :
      (e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ,
        ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r x.1) x.2) =
      odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ x := by
    dsimp [odsILOSClosedLoopFieldClamped]; rw [ilosIntegratorDriftClamped_eq_of_abs_le hx]
  have hy' :
      (e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ y + d_μ,
        ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r y.1) y.2) =
      odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ y := by
    dsimp [odsILOSClosedLoopFieldClamped]; rw [ilosIntegratorDriftClamped_eq_of_abs_le hy]
  rw [hx', hy']; exact lipschitzWith_iff_dist_le_mul.mp hK x y

private lemma abs_ilosIntegratorDriftClamped_le {Δ_LOS R : ℝ} (hΔ : Δ_LOS ≠ 0) (hR : 0 ≤ R)
    (σ₀ k_d ε s : ℝ) :
    |ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R ε s| ≤ (|k_d| + |σ₀| / |Δ_LOS|) * |s| + 1 / 2 := by
  have hΔp : 0 < |Δ_LOS| := abs_pos.mpr hΔ
  let c : ℝ := max (-R) (min R s)
  have hc_le : |c| ≤ |s| := by
    dsimp [c]; rw [abs_le]
    rcases le_total 0 s with hs | hs
    · have hmax : max (-R) (min R s) = min R s := max_eq_right (by linarith [le_min hR hs])
      rw [abs_of_nonneg hs, hmax]; exact ⟨by linarith [le_min hR hs], min_le_right R s⟩
    · rw [abs_of_nonpos hs, min_eq_right (hs.trans hR)]
      exact ⟨by linarith [le_max_right (-R) s], max_le (by linarith) (by linarith)⟩
  let u : ℝ := ε + σ₀ * c
  have hden : 0 < u ^ 2 + |Δ_LOS| ^ 2 := by positivity
  have hid : ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R ε s =
      -k_d * s + Δ_LOS * (u / (u ^ 2 + |Δ_LOS| ^ 2)) -
        (σ₀ * c) * (Δ_LOS / (u ^ 2 + |Δ_LOS| ^ 2)) := by
    rw [ilosIntegratorDriftClamped_def, sq_abs]
    dsimp [u, c]; field_simp [show u ^ 2 + Δ_LOS ^ 2 ≠ 0 by positivity]; ring
  have h1 : |Δ_LOS| * |u / (u ^ 2 + |Δ_LOS| ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden, ← mul_div_assoc, div_le_iff₀ hden]
    have hsq : 0 ≤ (|u| - |Δ_LOS|) ^ 2 := sq_nonneg _
    linarith [sq_abs u]
  have h2 : |Δ_LOS| / (u ^ 2 + |Δ_LOS| ^ 2) ≤ 1 / |Δ_LOS| :=
    (div_le_div_of_nonneg_left hΔp.le (sq_pos_of_pos hΔp)
      (le_add_of_nonneg_left (sq_nonneg u))).trans_eq
      (by field_simp [hΔp.ne'])
  rw [hid]
  calc
    |-k_d * s + Δ_LOS * (u / (u ^ 2 + |Δ_LOS| ^ 2)) -
        (σ₀ * c) * (Δ_LOS / (u ^ 2 + |Δ_LOS| ^ 2))|
        ≤ |-k_d * s + Δ_LOS * (u / (u ^ 2 + |Δ_LOS| ^ 2))| +
          |(σ₀ * c) * (Δ_LOS / (u ^ 2 + |Δ_LOS| ^ 2))| := abs_sub _ _
    _ ≤ |-k_d * s| + |Δ_LOS * (u / (u ^ 2 + |Δ_LOS| ^ 2))| +
          |(σ₀ * c) * (Δ_LOS / (u ^ 2 + |Δ_LOS| ^ 2))| := by gcongr; exact abs_add_le _ _
    _ = |k_d| * |s| + |Δ_LOS| * |u / (u ^ 2 + |Δ_LOS| ^ 2)| +
          (|σ₀| * |c|) * (|Δ_LOS| / (u ^ 2 + |Δ_LOS| ^ 2)) := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul]
          congr 2
          rw [abs_div, abs_of_pos hden]
    _ ≤ |k_d| * |s| + 1 / 2 + (|σ₀| * |s|) * (1 / |Δ_LOS|) := by gcongr
    _ = (|k_d| + |σ₀| / |Δ_LOS|) * |s| + 1 / 2 := by ring

private lemma integrator_apriori_bound {Δ_LOS : ℝ} (hΔ : 0 < Δ_LOS)
    (σ₀ k_d : ℝ) {s : ℝ → ℝ} {ds : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (ds t) t)
    (hds : ∀ t, |ds t| ≤ (|k_d| + |σ₀| / Δ_LOS) * |s t| + 1 / 2)
    (t : ℝ) :
    |s t| ≤ Real.sqrt (s 0 ^ 2 + 1) *
      Real.exp ((|k_d| + |σ₀| / Δ_LOS + 1) * |t|) := by
  let C : ℝ := |k_d| + |σ₀| / Δ_LOS + 1
  have hC : 0 < C := by positivity
  let W : ℝ → ℝ := fun τ ↦ Real.sqrt (s τ ^ 2 + 1)
  let W' : ℝ → ℝ := fun τ ↦ (2 * s τ * ds τ) / (2 * W τ)
  have hW_ge_one : ∀ τ, 1 ≤ W τ := fun τ ↦ by
    dsimp [W]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (s τ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (s τ)])
  have hW_pos : ∀ τ, 0 < W τ := fun τ ↦ zero_lt_one.trans_le (hW_ge_one τ)
  have hW_abs : ∀ τ, |s τ| ≤ W τ := fun τ ↦ by
    dsimp [W]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hWd : ∀ τ, HasDerivAt W (W' τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun r ↦ s r ^ 2 + 1) (2 * s τ * ds τ) τ := by
      simpa using ((hs τ).pow 2).add_const 1
    exact hsq.sqrt (by positivity)
  have hW'_abs : ∀ τ, |W' τ| ≤ C * W τ := fun τ ↦ by
    dsimp [W']
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2) (hW_pos τ)), div_le_iff₀ (by positivity)]
    have h1 : |s τ| * |ds τ| ≤ W τ * (C * W τ) := by
      have hds_le : |ds τ| ≤ C * W τ := by
        have := hds τ
        have hab := hW_abs τ
        have h1w := hW_ge_one τ
        dsimp [C]
        nlinarith [show 0 ≤ |k_d| + |σ₀| / Δ_LOS by positivity]
      exact mul_le_mul (hW_abs τ) hds_le (abs_nonneg _) (hW_pos τ).le
    linarith
  rcases le_total 0 t with ht | ht
  · have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := W) (V' := W') (a := 0) (lam := -C)
      (fun τ _ ↦ (hWd τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hWd τ).hasDerivWithinAt)
      (fun τ _ ↦ by
        rw [neg_neg]
        exact (le_abs_self (W' τ)).trans (hW'_abs τ)) ht
    dsimp [C, W] at hcomp
    rw [sub_zero, neg_neg] at hcomp
    rw [abs_of_nonneg ht]
    exact (hW_abs t).trans hcomp
  · let Wr : ℝ → ℝ := fun τ ↦ W (-τ)
    let Wr' : ℝ → ℝ := fun τ ↦ -W' (-τ)
    have hWrd : ∀ τ, HasDerivAt Wr (Wr' τ) τ := fun τ ↦
      ((hWd (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by dsimp [Wr']; ring)
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := Wr) (V' := Wr') (a := 0) (lam := -C)
      (fun τ _ ↦ (hWrd τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hWrd τ).hasDerivWithinAt)
      (fun τ _ ↦ by
        rw [neg_neg]
        dsimp [Wr', Wr]
        exact (neg_le_abs (W' (-τ))).trans (hW'_abs (-τ))) (neg_nonneg.mpr ht)
    dsimp [C, Wr, W] at hcomp
    simp only [neg_zero, sub_zero, neg_neg] at hcomp
    rw [abs_of_nonpos ht]
    exact (hW_abs t).trans hcomp

private lemma eq_flowOfLipschitz_on_Icc
    {v : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {K : NNReal} (hv : LipschitzWith K v)
    {y : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ τ ∈ Icc (-T) T, HasDerivAt y (v (y τ)) τ)
    {τ : ℝ} (hτ : τ ∈ Icc (-T) T) :
    y τ = TauCeti.flowOfLipschitz v hv τ (y 0) :=
  TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv
    (fun r hr ↦ (hy r hr).hasDerivWithinAt)
    (uIcc_subset_Icc ⟨by linarith, hT⟩ hτ)

private lemma ac_odsILOS_traj {q₁ q₂ e11 Ω_SO : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (θ_r α_d σ₀ Δ_LOS k_d : ℝ)
    (d_μ : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hderiv : ∀ t : ℝ,
      HasDerivAt γ (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t)
    (hF_cont : Continuous
      (fun t ↦ odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t))) (a b : ℝ) :
    AbsolutelyContinuousOnInterval γ a b ∧
    AbsolutelyContinuousOnInterval
      (fun t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b ∧
    AbsolutelyContinuousOnInterval
      (fun t ↦ e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t) + d_μ) a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF_cont.continuousOn
  have hγ_lip : LipschitzOnWith (⟨max C 0, le_max_right C 0⟩ : NNReal) γ (uIcc a b) := by
    refine (convex_uIcc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    exact NNReal.coe_le_coe.mp ((by rw [coe_nnNorm]; exact (hC t ht).trans (le_max_left C 0)))
  have hγ_ac0 : AbsolutelyContinuousOnInterval γ a b := hγ_lip.absolutelyContinuousOnInterval
  obtain ⟨Ku, hKu⟩ := lipschitzWith_odsILOSFeedback hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
  obtain ⟨Kv, hKv⟩ :=
    lipschitzWith_odsILOSClosedLoopField_first hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
  exact ⟨hγ_ac0, hKu.comp_absolutelyContinuousOnInterval hγ_ac0,
    hKv.comp_absolutelyContinuousOnInterval hγ_ac0⟩

private lemma existsUnique_odsILOSClosedLoop_traj_ne_zero {q₁ q₂ e11 Ω_SO Δ_LOS : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (hΔ : Δ_LOS ≠ 0)
    (θ_r α_d σ₀ k_d : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      (γ 0 = x₀ ∧
      (∀ t : ℝ,
        HasDerivAt γ (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t) ∧
      (∀ t : ℝ, ‖odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)‖ ≤ Ω_SO) ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval γ a b ∧
        AbsolutelyContinuousOnInterval
          (fun t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b ∧
        AbsolutelyContinuousOnInterval
          (fun t ↦ e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t) + d_μ) a b)) ∧
      (∀ γ' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ, γ' 0 = x₀ →
        (∀ t : ℝ, HasDerivAt γ'
          (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ' t)) t) →
        γ' = γ) := by
  have hΔ_pos : 0 < |Δ_LOS| := abs_pos.mpr hΔ
  let boundS : ℝ → ℝ := fun T ↦
    Real.sqrt (x₀.2 ^ 2 + 1) * Real.exp ((|k_d| + |σ₀| / |Δ_LOS| + 1) * |T|) + 1
  have hboundS_pos : ∀ T : ℝ, 0 < boundS T := fun T ↦ by dsimp [boundS]; positivity
  have hboundS_mono : ∀ {T₁ T₂ : ℝ}, |T₁| ≤ |T₂| → boundS T₁ ≤ boundS T₂ := fun hT ↦ by
    dsimp [boundS]; gcongr
  have hlipR : ∀ (R : ℝ), 0 ≤ R → ∃ K : NNReal,
      LipschitzWith K
        (odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ) :=
    fun R hR ↦
      lipschitzWith_odsILOSClosedLoopFieldClamped hq₁ hq₂ he11 hΩ hΔ hR θ_r α_d σ₀ k_d d_μ
  let flowR : ∀ R : ℝ, 0 ≤ R → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun R hR t ↦
    TauCeti.flowOfLipschitz
      (odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ)
      (hlipR R hR).choose_spec t x₀
  have hflowR_zero : ∀ (R : ℝ) (hR : 0 ≤ R), flowR R hR 0 = x₀ := fun R hR ↦ by
    dsimp [flowR]; exact congrFun (Flow.map_zero _) x₀
  have hflowR_deriv : ∀ (R : ℝ) (hR : 0 ≤ R) (t : ℝ), HasDerivAt (flowR R hR)
      (odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ
        (flowR R hR t)) t := fun R hR t ↦ TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t
  have hflowR_s_bound : ∀ (R : ℝ) (hR : 0 ≤ R) (t : ℝ), |(flowR R hR t).2| < boundS t :=
    fun R hR t ↦ by
      have h1 := integrator_apriori_bound hΔ_pos σ₀ k_d (s := fun τ ↦ (flowR R hR τ).2)
        (ds := fun τ ↦ ilosIntegratorDriftClamped σ₀ Δ_LOS k_d R
          (crossTrackError θ_r (flowR R hR τ).1) (flowR R hR τ).2)
        (fun τ ↦ (hflowR_deriv R hR τ).snd)
        (fun τ ↦ abs_ilosIntegratorDriftClamped_le hΔ hR σ₀ k_d _ _) t
      rw [hflowR_zero R hR] at h1; dsimp [boundS]; linarith
  have hflowR_congr : ∀ {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {T : ℝ},
      0 ≤ T → boundS T ≤ R₁ → R₁ ≤ R₂ →
      ∀ τ ∈ Icc (-T) T, flowR R₁ hR₁ τ = flowR R₂ hR₂ τ := by
    intro R₁ R₂ hR₁ hR₂ T hT hTR₁ hR₁₂ τ hτ
    have heq := eq_flowOfLipschitz_on_Icc (hlipR R₁ hR₁).choose_spec hT
      (y := flowR R₂ hR₂) (fun r hr ↦ by
        have hs₂ : |(flowR R₂ hR₂ r).2| ≤ R₁ :=
          (hflowR_s_bound R₂ hR₂ r).le.trans
            ((hboundS_mono (by rw [abs_le, abs_of_nonneg hT]; exact hr)).trans hTR₁)
        have heqF :
            odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R₂
              d_μ (flowR R₂ hR₂ r) =
            odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R₁
              d_μ (flowR R₂ hR₂ r) := by
          dsimp [odsILOSClosedLoopFieldClamped]
          rw [ilosIntegratorDriftClamped_eq_of_abs_le (hs₂.trans hR₁₂),
            ilosIntegratorDriftClamped_eq_of_abs_le hs₂]
        rw [← heqF]; exact hflowR_deriv R₂ hR₂ r) hτ
    rw [hflowR_zero R₂ hR₂] at heq; exact heq.symm
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦
    flowR (boundS (|t| + 1)) (hboundS_pos (|t| + 1)).le t
  have hγ_zero : γ 0 = x₀ := hflowR_zero _ (hboundS_pos _).le
  have hγ_deriv : ∀ t : ℝ,
      HasDerivAt γ (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t := by
    intro t
    let T₀ : ℝ := |t| + 1
    let T : ℝ := |t| + 2
    have hT : 0 ≤ T := by positivity
    let R : ℝ := boundS T
    have hR : 0 ≤ R := (hboundS_pos T).le
    have hev : γ =ᶠ[𝓝 t] flowR R hR := by
      filter_upwards [Ioo_mem_nhds (by linarith [neg_abs_le t] : -T₀ < t)
        (by linarith [le_abs_self t] : t < T₀)] with τ hτ
      have hτ_le : |τ| ≤ T₀ := abs_le.mpr ⟨hτ.1.le, hτ.2.le⟩
      have hRτ_le : boundS (|τ| + 1) ≤ R := hboundS_mono (by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg τ) zero_le_one), abs_of_nonneg hT]
        dsimp [T₀, T] at hτ_le ⊢; linarith)
      exact hflowR_congr (hboundS_pos (|τ| + 1)).le hR (by positivity) le_rfl hRτ_le
        τ ⟨by linarith [neg_abs_le τ, hτ_le, show T₀ ≤ T by dsimp [T₀, T]; linarith],
          by linarith [le_abs_self τ, hτ_le, show T₀ ≤ T by dsimp [T₀, T]; linarith]⟩
    have hd := (hflowR_deriv R hR t).congr_of_eventuallyEq hev
    have hγt_eq : γ t = flowR R hR t := hev.eq_of_nhds
    have hs_lt : |(γ t).2| < R := by
      rw [hγt_eq]
      refine (hflowR_s_bound R hR t).trans_le (hboundS_mono ?_)
      rw [abs_of_nonneg hT]; dsimp [T]; linarith [le_abs_self t]
    have hfield_eq :
        odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ (flowR R hR t) =
        odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t) := by
      rw [← hγt_eq, odsILOSClosedLoopField_def]; dsimp [odsILOSClosedLoopFieldClamped]
      rw [ilosIntegratorDriftClamped_eq_of_abs_le hs_lt.le]
    rwa [hfield_eq] at hd
  have hγ_sat : ∀ t : ℝ,
      ‖odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)‖ ≤ Ω_SO := fun t ↦ by
    rw [odsILOSFeedback_def]; exact odsOptimalControl_norm_le hq₁ hq₂ he11 hΩ _
  have hγ_ac : ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval γ a b ∧
      AbsolutelyContinuousOnInterval
        (fun t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b ∧
      AbsolutelyContinuousOnInterval
        (fun t ↦ e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t) + d_μ) a b := by
    intro a b
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
    have hF_cont : Continuous
        (fun t ↦ odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) := by
      refine Continuous.prodMk ?_ ?_
      · obtain ⟨K₁, hK₁⟩ :=
          lipschitzWith_odsILOSClosedLoopField_first hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS d_μ
        exact hK₁.continuous.comp hγ_cont
      · have hdrift_eq :
            (fun t ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (γ t).1) (γ t).2) =
            fun t ↦ -k_d * (γ t).2 + Δ_LOS * (crossTrackError θ_r (γ t).1 /
              ((crossTrackError θ_r (γ t).1 + σ₀ * (γ t).2) ^ 2 + Δ_LOS ^ 2)) :=
          funext fun t ↦ ilosIntegratorDrift_def _ _ _ _ _
        rw [hdrift_eq]
        have hε_cont : Continuous (fun t ↦ crossTrackError θ_r (γ t).1) :=
          (lipschitzWith_crossTrackError θ_r).continuous.comp (continuous_fst.comp hγ_cont)
        have hs_cont : Continuous (fun t ↦ (γ t).2) := continuous_snd.comp hγ_cont
        have hden_ne : ∀ t : ℝ, (crossTrackError θ_r (γ t).1 + σ₀ * (γ t).2) ^ 2 + Δ_LOS ^ 2 ≠ 0 :=
          fun t ↦ by positivity
        fun_prop (disch := exact hden_ne)
    exact ac_odsILOS_traj hq₁ hq₂ he11 hΩ θ_r α_d σ₀ Δ_LOS k_d d_μ hγ_deriv hF_cont a b
  refine ⟨γ, ⟨hγ_zero, hγ_deriv, hγ_sat, hγ_ac⟩, fun γ' hγ'0 hγ'd ↦ ?_⟩
  funext t
  let T : ℝ := |t| + 1
  have hT : 0 ≤ T := by positivity
  let R : ℝ := boundS T
  have hR : 0 ≤ R := (hboundS_pos T).le
  have hγ'_s : ∀ τ : ℝ, |(γ' τ).2| < boundS τ := fun τ ↦ by
    have h1 := integrator_apriori_bound hΔ_pos σ₀ k_d (s := fun r ↦ (γ' r).2)
      (ds := fun r ↦ ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (γ' r).1) (γ' r).2)
      (fun r ↦ (hγ'd r).snd)
      (fun r ↦ by
        have heq := ilosIntegratorDriftClamped_eq_of_abs_le (σ₀ := σ₀) (Δ_LOS := Δ_LOS)
          (k_d := k_d) (R := |(γ' r).2|) (ε := crossTrackError θ_r (γ' r).1)
          (s := (γ' r).2) le_rfl
        rw [← heq]; exact abs_ilosIntegratorDriftClamped_le hΔ (abs_nonneg _) σ₀ k_d _ _) τ
    rw [hγ'0] at h1; dsimp [boundS]; linarith
  have heq_t := eq_flowOfLipschitz_on_Icc (hlipR R hR).choose_spec hT (y := γ') (fun τ hτ ↦ by
    have hsτ : |(γ' τ).2| ≤ R := (hγ'_s τ).le.trans
      (hboundS_mono (by rw [abs_le, abs_of_nonneg hT]; exact hτ))
    have heqF :
        odsILOSClosedLoopFieldClamped q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d R d_μ (γ' τ) =
        odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ' τ) := by
      rw [odsILOSClosedLoopField_def]; dsimp [odsILOSClosedLoopFieldClamped]
      rw [ilosIntegratorDriftClamped_eq_of_abs_le hsτ]
    rw [heqF]; exact hγ'd τ) (τ := t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  rw [hγ'0] at heq_t; exact heq_t

/-- **Global existence, uniqueness, step-out saturation, and absolute continuity of closed-loop
ODS-ILOS trajectories**: for every initial state `x₀ = (p₀, s₀)` and positive parameters
`0 < q₁`, `0 < q₂`, `e11 ≠ 0`, `0 < Ω_SO`, and `0 < Δ_LOS` (and any `σ₀, k_d, θ_r, α_d, d_μ`),
there exists a unique global differentiable trajectory `γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ`
solving `γ' = odsILOSClosedLoopField ... γ` with `γ 0 = x₀`; moreover, the step-out bound
`‖odsILOSFeedback ... (γ t)‖ ≤ Ω_SO` holds for all `t : ℝ`, and `γ`, the feedback control
`t ↦ odsILOSFeedback ... (γ t)`, and the closed-loop velocity
`t ↦ e11 • odsILOSFeedback ... (γ t) + d_μ`
are `AbsolutelyContinuousOnInterval` on every interval `[a, b]`. -/
theorem existsUnique_odsILOSClosedLoop_traj {q₁ q₂ e11 Ω_SO Δ_LOS : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO) (hΔ : 0 < Δ_LOS)
    (θ_r α_d σ₀ k_d : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      γ 0 = x₀ ∧
      (∀ t : ℝ,
        HasDerivAt γ (odsILOSClosedLoopField q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t) ∧
      (∀ t : ℝ, ‖odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)‖ ≤ Ω_SO) ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval γ a b ∧
        AbsolutelyContinuousOnInterval
          (fun t ↦ odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b ∧
        AbsolutelyContinuousOnInterval
          (fun t ↦ e11 • odsILOSFeedback q₁ q₂ e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t) + d_μ) a b) := by
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_odsILOSClosedLoop_traj_ne_zero hq₁ hq₂ he11 hΩ hΔ.ne'
    θ_r α_d σ₀ k_d d_μ x₀
  exact ⟨γ, hγ, fun γ' ⟨h0', hd', _⟩ ↦ huniq γ' h0' hd'⟩

/-- In the unsaturated isotropic regime `‖G_μ(x)‖ < Ω_SO / Ω₀` with `q = 1 / (Ω₀ * e11²)`,
`0 < Ω₀`, `e11 ≠ 0`, and `0 < Ω_SO`, `odsILOSFeedback` equals
`(1 / e11) • v^d(x) - (1 / e11) • d_μ`, so the closed-loop velocity
`e11 • odsILOSFeedback ... x + d_μ` cancels `d_μ` and tracks `ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2`
exactly. -/
theorem odsILOSClosedLoopField_eq_unconstrained_of_norm_lt {Ω₀ e11 Ω_SO : ℝ}
    (hΩ₀ : 0 < Ω₀) (he11 : e11 ≠ 0) (hΩ : 0 < Ω_SO)
    (θ_r α_d σ₀ Δ_LOS k_d : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2) × ℝ)
    (hlt : ‖WithLp.toLp 2 (odsVecG e11
        (odsDiagQ (1 / (Ω₀ * e11 ^ 2)) (1 / (Ω₀ * e11 ^ 2)))
        d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2))‖ < Ω_SO / Ω₀) :
    let q := 1 / (Ω₀ * e11 ^ 2)
    odsILOSFeedback q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x =
      (1 / e11) • ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2 - (1 / e11) • d_μ ∧
      e11 • odsILOSFeedback q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ =
        ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2 ∧
      odsILOSClosedLoopField q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ x =
        (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2,
          ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r x.1) x.2) := by
  intro q
  have hu : odsILOSFeedback q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x =
      (1 / e11) • ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2 - (1 / e11) • d_μ := by
    ext i
    rw [odsILOSFeedback_def, prop_trsSol_isotropic hΩ₀ he11 hΩ rfl rfl _,
      isotropicODSControl_of_norm_lt hlt]
    change (-(Ω₀ • odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2))) i = _
    rw [odsVecG_def, odsDiagQ_def]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_mulVec, Matrix.mulVec_diagonal, ite_self,
      WithLp.ofLp_sub, Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [q]
    have he2 : e11 ^ 2 ≠ 0 := pow_ne_zero 2 he11
    field_simp [hΩ₀.ne', he11, he2]
    ring
  have hvel : e11 • odsILOSFeedback q q e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x + d_μ =
      ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2 := by
    rw [hu, smul_sub, smul_smul, smul_smul, mul_one_div_cancel he11, one_smul, one_smul,
      sub_add_cancel]
  refine ⟨hu, hvel, ?_⟩
  rw [odsILOSClosedLoopField_def, hvel]

/-! ### Genuine-Carrier Counterexamples for Compiled-Source Sign, Regularity,
  and Quartic Discrepancies -/

/-- Anisotropic genuine-carrier counterexample refuting the "only if" claim that absolute
continuity requires `q₁ = q₂ = 1 / (Ω₀ * e11²)`: at `q₁ = 1`, `q₂ = 2`, `e11 = 1`, `Ω_SO = 1`
(with `(odsDiagQ 1 2).PosDef`), no `Ω₀ > 0` equalizes `(q₁, q₂)`, yet `odsILOSFeedback` is globally
Lipschitz, preserves `AbsolutelyContinuousOnInterval` along every absolutely continuous trajectory,
and for every `k_d > 0` and initial state `x₀` admits a unique global closed-loop trajectory whose
feedback control is `AbsolutelyContinuousOnInterval` on every `[a, b]`. -/
theorem anisotropic_odsILOSFeedback_counterexample
    (θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    (odsDiagQ 1 2).PosDef ∧
      (¬ ∃ Ω₀ > (0 : ℝ), (1 : ℝ) = 1 / (Ω₀ * (1 : ℝ) ^ 2) ∧ (2 : ℝ) = 1 / (Ω₀ * (1 : ℝ) ^ 2)) ∧
      (∃ K : NNReal, LipschitzWith K (odsILOSFeedback 1 2 1 1 θ_r α_d σ₀ Δ_LOS d_μ)) ∧
      (∀ (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (a b : ℝ),
        AbsolutelyContinuousOnInterval (fun t ↦ (p t, s t)) a b →
        AbsolutelyContinuousOnInterval
          (fun t ↦ odsILOSFeedback 1 2 1 1 θ_r α_d σ₀ Δ_LOS d_μ (p t, s t)) a b) ∧
      (∀ k_d > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin 2) × ℝ,
        ∃! γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
          γ 0 = x₀ ∧
          (∀ t : ℝ,
            HasDerivAt γ (odsILOSClosedLoopField 1 2 1 1 θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t) ∧
          ∀ a b : ℝ,
            AbsolutelyContinuousOnInterval
              (fun t ↦ odsILOSFeedback 1 2 1 1 θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b) := by
  refine ⟨odsDiagQ_posDef zero_lt_one zero_lt_two, ?_,
    lipschitzWith_odsILOSFeedback zero_lt_one zero_lt_two one_ne_zero zero_lt_one
      θ_r α_d σ₀ Δ_LOS d_μ,
    fun p s a b hγ ↦
      absolutelyContinuousOnInterval_odsILOSFeedback zero_lt_one zero_lt_two one_ne_zero
        zero_lt_one θ_r α_d σ₀ Δ_LOS d_μ hγ,
    fun k_d _ x₀ ↦ ?_⟩
  · rintro ⟨Ω₀, -, h1, h2⟩
    linarith
  · by_cases hΔ0 : Δ_LOS = 0
    · subst hΔ0
      obtain ⟨K₁, hK₁⟩ := lipschitzWith_odsILOSClosedLoopField_first zero_lt_one zero_lt_two
        one_ne_zero zero_lt_one θ_r α_d σ₀ 0 d_μ
      have hK₂ : LipschitzWith (⟨|k_d|, abs_nonneg k_d⟩ : NNReal)
          (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            ilosIntegratorDrift σ₀ 0 k_d (crossTrackError θ_r x.1) x.2) := by
        refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
        rw [Real.dist_eq, ilosIntegratorDrift_def, ilosIntegratorDrift_def]
        simp only [zero_mul, add_zero]
        have hs : |x.2 - y.2| ≤ dist x y :=
          (Real.dist_eq x.2 y.2).symm.trans_le (le_max_right (dist x.1 y.1) (dist x.2 y.2))
        rw [show (-k_d * x.2) - (-k_d * y.2) = (-k_d) * (x.2 - y.2) by ring, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left hs (abs_nonneg k_d)
      have hlip : LipschitzWith (max K₁ ⟨|k_d|, abs_nonneg k_d⟩)
          (odsILOSClosedLoopField 1 2 1 1 θ_r α_d σ₀ 0 k_d d_μ) := hK₁.prodMk hK₂
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦ TauCeti.flowOfLipschitz _ hlip t x₀
      have h0 : γ 0 = x₀ := congrFun (Flow.map_zero _) x₀
      have hderiv : ∀ t : ℝ,
          HasDerivAt γ (odsILOSClosedLoopField 1 2 1 1 θ_r α_d σ₀ 0 k_d d_μ (γ t)) t :=
        fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ t
      have hac : ∀ a b : ℝ,
          AbsolutelyContinuousOnInterval
            (fun t ↦ odsILOSFeedback 1 2 1 1 θ_r α_d σ₀ 0 d_μ (γ t)) a b := fun a b ↦
        (ac_odsILOS_traj zero_lt_one zero_lt_two one_ne_zero zero_lt_one θ_r α_d σ₀ 0 k_d d_μ
          hderiv (hlip.continuous.comp
            (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt)) a b).2.1
      refine ⟨γ, ⟨h0, hderiv, hac⟩, ?_⟩
      rintro γ' ⟨h0', hderiv', -⟩
      funext t
      have heq := eq_flowOfLipschitz_on_Icc hlip (T := |t| + 1) (by positivity)
        (y := γ') (fun τ _ ↦ hderiv' τ)
        (τ := t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rwa [h0'] at heq
    · obtain ⟨γ, ⟨h0, hderiv, -, hac⟩, huniq⟩ :=
        existsUnique_odsILOSClosedLoop_traj_ne_zero zero_lt_one zero_lt_two one_ne_zero zero_lt_one
          hΔ0 θ_r α_d σ₀ k_d d_μ x₀
      exact ⟨γ, ⟨h0, hderiv, fun a b ↦ (hac a b).2.1⟩,
        fun γ' ⟨h0', hderiv', _⟩ ↦ huniq γ' h0' hderiv'⟩

/-! ### Genuine-Carrier Counterexamples for Compiled-Source Sign and Quartic Statement
Discrepancies -/

/-- Counterexample to the negated linear-gradient formula `G_raw = -(A_μ / e11)(d_μ - v_d)`:
with `Q = diag(1, 1)` (`Q.PosDef`), `e11 = 1`, `Ω_SO = 2`, `d_μ = 0`, and `v_d = [1, 0]ᵀ`,
`u = [-1, 0]ᵀ` minimizes `trQuadModel A_μ G_raw` on `{‖w‖ ≤ 2}`, yet fails to minimize
`odsControlObj Q e11 d_μ v_d` on `{‖w‖ ≤ 2}` (where `u* = [1, 0]ᵀ` achieves `0 < 4`). -/
theorem unrepaired_odsVecG_sign_counterexample :
    let Q := odsDiagQ 1 1
    let e11 : ℝ := 1
    let Ω_SO : ℝ := 2
    let d_μ : EuclideanSpace ℝ (Fin 2) := 0
    let v_d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
    let G_raw : Fin 2 → ℝ := (-((1 / e11) • odsMatA e11 Q)).mulVec (d_μ - v_d).ofLp
    let u_raw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then -1 else 0
    Q.PosDef ∧
      ‖u_raw‖ ≤ Ω_SO ∧
      IsMinOn (Optimization.trQuadModel (odsMatA e11 Q) G_raw)
        {w : Fin 2 → ℝ | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} u_raw.ofLp ∧
      ¬ IsMinOn (odsControlObj Q e11 d_μ v_d) {w | ‖w‖ ≤ Ω_SO} u_raw := by
  intro Q e11 Ω_SO d_μ v_d G_raw u_raw
  have hQ : Q.PosDef := odsDiagQ_posDef zero_lt_one zero_lt_one
  have hu_norm : ‖u_raw‖ ≤ Ω_SO := by
    have hsq : ‖u_raw‖ ^ 2 = 1 := by
      rw [norm_toLp_fin2_sq]
      norm_num
    nlinarith [norm_nonneg u_raw]
  refine ⟨hQ, hu_norm, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro w _
    rw [Optimization.trQuadModel_def, Optimization.trQuadModel_def]
    have h1 : dotProduct G_raw u_raw.ofLp + (1 / 2) * dotProduct u_raw.ofLp
        ((odsMatA e11 Q).mulVec u_raw.ofLp) = -(1 / 2 : ℝ) := by
      simp [G_raw, u_raw, d_μ, v_d, Q, e11, odsMatA_def, odsDiagQ_def, dotProduct,
        neg_mulVec, one_mulVec, mulVec_neg]
      norm_num
    have h2 : dotProduct G_raw w + (1 / 2) * dotProduct w ((odsMatA e11 Q).mulVec w) =
        w 0 + (1 / 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      simp [G_raw, d_μ, v_d, Q, e11, odsMatA_def, odsDiagQ_def, dotProduct,
        Fin.sum_univ_two, neg_mulVec, one_mulVec, mulVec_neg]
      ring
    rw [h1, h2]
    have hsq : 0 ≤ (w 0 + 1) ^ 2 + w 1 ^ 2 := by positivity
    linarith
  · intro hmin
    have hv_norm : ‖v_d‖ ≤ Ω_SO := by
      have hsq : ‖v_d‖ ^ 2 = 1 := by
        rw [norm_toLp_fin2_sq]
        norm_num
      nlinarith [norm_nonneg v_d]
    have hle : odsControlObj Q e11 d_μ v_d u_raw ≤ odsControlObj Q e11 d_μ v_d v_d :=
      (isMinOn_iff.mp hmin) v_d hv_norm
    have hval1 : odsControlObj Q e11 d_μ v_d u_raw = 4 := by
      rw [odsControlObj_def, odsVelocityObj_def]
      simp [u_raw, d_μ, v_d, Q, e11, odsDiagQ_def, dotProduct, Fin.sum_univ_two]
      norm_num
    have hval2 : odsControlObj Q e11 d_μ v_d v_d = 0 := by
      rw [odsControlObj_def, odsVelocityObj_def]
      simp [d_μ, v_d, Q, e11, odsDiagQ_def, dotProduct]
    linarith

/-- Counterexample to omitting the `1 / Ω_SO²` and `G₀² / Ω_SO²` factors in the secular quartic:
at `q₁ = 1`, `q₂ = 2`, `e11 = 1`, `Ω_SO = 2`, `lam = 0`, and `G = [2, 0]ᵀ`, the standing
positivity hypotheses hold, the secular equation holds (`4 / 1 + 0 = 4`), whereas the unscaled
quartic evaluates to `-6 ≠ 0`. -/
theorem unrepaired_quartic_counterexample :
    let q₁ : ℝ := 1
    let q₂ : ℝ := 2
    let e11 : ℝ := 1
    let Ω_SO : ℝ := 2
    let lam : ℝ := 0
    let G : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let Ω₁ := q₁ * e11 ^ 2
    let Ω₂ := q₂ * e11 ^ 2
    let Ω_tilde := Ω₂ - Ω₁
    let lam_tilde := lam + Ω₁
    0 < q₁ ∧ 0 < q₂ ∧ 0 < e11 ∧ 0 < Ω_SO ∧ 0 ≤ lam ∧
      G 0 ^ 2 / (Ω₁ + lam) ^ 2 + G 1 ^ 2 / (Ω₂ + lam) ^ 2 = Ω_SO ^ 2 ∧
      lam_tilde ^ 4 + 2 * Ω_tilde * lam_tilde ^ 3 -
        ((G 0 ^ 2 + G 1 ^ 2) / Ω_SO ^ 2 - Ω_tilde ^ 2) * lam_tilde ^ 2 -
        2 * Ω_tilde * G 0 ^ 2 * lam_tilde - Ω_tilde ^ 2 ≠ 0 := by
  norm_num

end Papers.arxiv_2104_14241
