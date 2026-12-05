module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2101_05227.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Boundedness of Disc Hausdorff Operators on the Bloch Space (Theorem 1)

This module formalizes Section 2.1 of A. R. Mirotin, *Hausdorff Operators on Some Spaces of
Holomorphic Functions on the Unit Disc* (`arXiv:2101.05227`): Möbius invariance of the Bloch
seminorm, boundedness of involutive Möbius composition operators on $\mathcal{B}(\mathbb{D})$,
differentiation under the integral sign for $(\mathcal{H}_{K,\mu} f)(z)$, and Theorem 1 on the
boundedness and operator norm bound of $\mathcal{H}_{K,\mu}$ on $\mathcal{B}(\mathbb{D})$.

## Main declarations

* `Papers.«arxiv-2101.05227».seminorm_comp_diskInvolutiveMobius`: Möbius invariance of the Bloch
  boundedness condition for $f \circ \varphi_w$ ($w \in \mathbb{D}$).
* `Papers.«arxiv-2101.05227».compOpBloch`, `Papers.«arxiv-2101.05227».seminorm_compOpBloch`, and
  `Papers.«arxiv-2101.05227».norm_compOpBloch_le`: the involutive Möbius composition operator on
  `Complex.DiskBlochSpace`, its seminorm isometry property, and its norm bound.
* `Papers.«arxiv-2101.05227».differentiableOn_hausdorffOpVal` and
  `Papers.«arxiv-2101.05227».deriv_hausdorffOpVal`: holomorphicity and integral derivative formula
  for `hausdorffOpVal K μ f` on $\mathbb{D}$.
* `Papers.«arxiv-2101.05227».hausdorffOpBloch` and
  `Papers.«arxiv-2101.05227».norm_hausdorffOpBloch_le`: boundedness and operator norm bound of
  $\mathcal{H}_{K,\mu}$ on `Complex.DiskBlochSpace` (Theorem 1).

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Section 2.1 Möbius invariance (`main.tex:124-128`): `seminorm_comp_diskInvolutiveMobius`,
    `compOpBloch`, `seminorm_compOpBloch`, `norm_compOpBloch_le`.
  - Theorem 1 (`main.tex:131-205`): `differentiableOn_hausdorffOpVal`, `deriv_hausdorffOpVal`,
    `hausdorffOpBloch`, `norm_hausdorffOpBloch_le`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Möbius invariance of the Bloch seminorm and composition operators -/

/-- Pointwise conformal invariance identity
$(1 - \|z\|^2)\|(f \circ \varphi_w)'(z)\| = (1 - \|\varphi_w(z)\|^2)\|f'(\varphi_w(z))\|$
for $f \in \mathcal{B}(\mathbb{D})$ and $w, z \in \mathbb{D}$. -/
theorem one_sub_sq_mul_norm_deriv_comp_diskInvolutiveMobius (f : Complex.DiskBlochSpace)
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (f ∘ diskInvolutiveMobius w) z‖ =
      (1 - ‖diskInvolutiveMobius w z‖ ^ 2) * ‖deriv f (diskInvolutiveMobius w z)‖ := by
  have hφz : diskInvolutiveMobius w z ∈ ball (0 : ℂ) 1 := mapsTo_diskInvolutiveMobius hw hz
  have hdf : DifferentiableAt ℂ f (diskInvolutiveMobius w z) :=
    f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hφz)
  have hdφ : DifferentiableAt ℂ (diskInvolutiveMobius w) z :=
    (differentiableOn_diskInvolutiveMobius hw).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [deriv_comp z hdf hdφ, norm_mul]
  calc
    (1 - ‖z‖ ^ 2) * (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖)
      = ((1 - ‖z‖ ^ 2) * ‖deriv (diskInvolutiveMobius w) z‖) *
          ‖deriv f (diskInvolutiveMobius w z)‖ := by ring
    _ = (1 - ‖diskInvolutiveMobius w z‖ ^ 2) * ‖deriv f (diskInvolutiveMobius w z)‖ := by
          rw [one_sub_norm_sq_mul_norm_deriv_diskInvolutiveMobius hw hz]

/-- Möbius invariance of the Bloch boundedness predicate: if $f \in \mathcal{B}(\mathbb{D})$ and
$w \in \mathbb{D}$, then $f \circ \varphi_w$ satisfies the Bloch derivative bound. -/
theorem seminorm_comp_diskInvolutiveMobius (f : Complex.DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.SatisfiesBlochBound (f ∘ diskInvolutiveMobius w) := by
  refine ⟨f.seminorm, fun z hz ↦ ?_⟩
  rw [one_sub_sq_mul_norm_deriv_comp_diskInvolutiveMobius f hw hz]
  exact f.one_sub_sq_mul_norm_deriv_le_seminorm (mapsTo_diskInvolutiveMobius hw hz)

private noncomputable def compBlochFun (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBlochSpace) : Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn (f ∘ diskInvolutiveMobius w)
    (f.differentiableOn.comp (differentiableOn_diskInvolutiveMobius hw)
      (mapsTo_diskInvolutiveMobius hw))
    (seminorm_comp_diskInvolutiveMobius f hw)

private lemma compBlochFun_apply_of_mem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compBlochFun w hw f z = f (diskInvolutiveMobius w z) :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

private lemma seminorm_compBlochFun (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBlochSpace) :
    (compBlochFun w hw f).seminorm = f.seminorm := by
  refine le_antisymm ?_ ?_
  · rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro z hz
    rw [compBlochFun, Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
      one_sub_sq_mul_norm_deriv_comp_diskInvolutiveMobius f hw hz]
    exact f.one_sub_sq_mul_norm_deriv_le_seminorm (mapsTo_diskInvolutiveMobius hw hz)
  · rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro u hu
    let z : ℂ := diskInvolutiveMobius w u
    have hz : z ∈ ball (0 : ℂ) 1 := mapsTo_diskInvolutiveMobius hw hu
    have hφz : diskInvolutiveMobius w z = u := diskInvolutiveMobius_involutive hw hu
    calc
      (1 - ‖u‖ ^ 2) * ‖deriv f u‖
        = (1 - ‖diskInvolutiveMobius w z‖ ^ 2) * ‖deriv f (diskInvolutiveMobius w z)‖ := by
            rw [hφz]
      _ = (1 - ‖z‖ ^ 2) * ‖deriv (f ∘ diskInvolutiveMobius w) z‖ :=
            (one_sub_sq_mul_norm_deriv_comp_diskInvolutiveMobius f hw hz).symm
      _ = (1 - ‖z‖ ^ 2) * ‖deriv (compBlochFun w hw f) z‖ := by
            rw [compBlochFun, Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
      _ ≤ (compBlochFun w hw f).seminorm :=
            (compBlochFun w hw f).one_sub_sq_mul_norm_deriv_le_seminorm hz

private lemma norm_compBlochFun_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBlochSpace) :
    ‖compBlochFun w hw f‖ ≤
      (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) * ‖f‖ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlog_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [one_le_div (by linarith)]
    linarith [norm_nonneg w]
  have h0 : compBlochFun w hw f 0 = f w := by
    rw [compBlochFun_apply_of_mem w hw f (mem_ball_self one_pos), diskInvolutiveMobius_apply_zero]
  have hfw : ‖f w‖ ≤ ‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm := by
    have htri : ‖f w‖ ≤ ‖f 0‖ + ‖f w - f 0‖ := by simpa using norm_add_le (f 0) (f w - f 0)
    linarith [f.norm_sub_zero_le_log_mul_seminorm hw]
  have hsem_le : f.seminorm ≤ ‖f‖ := by
    rw [f.norm_eq_norm_zero_add_seminorm]
    linarith [norm_nonneg (f 0)]
  have hf0_le : ‖f 0‖ ≤ ‖f‖ := by
    rw [f.norm_eq_norm_zero_add_seminorm]
    linarith [f.seminorm_nonneg]
  rw [(compBlochFun w hw f).norm_eq_norm_zero_add_seminorm, h0, seminorm_compBlochFun]
  nlinarith

/-- The involutive Möbius composition operator $f \mapsto f \circ \varphi_w$ on
`Complex.DiskBlochSpace` for $w \in \mathbb{D}$. -/
noncomputable def compOpBloch (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.DiskBlochSpace →L[ℂ] Complex.DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := compBlochFun w hw
      map_add' := fun f g ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [compBlochFun_apply_of_mem w hw _ hz]
      map_smul' := fun c f ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [compBlochFun_apply_of_mem w hw _ hz] }
    (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)))
    (norm_compBlochFun_le w hw)

/-- Pointwise evaluation of `compOpBloch w hw f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem compOpBloch_apply_of_mem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOpBloch w hw f z = f (diskInvolutiveMobius w z) :=
  compBlochFun_apply_of_mem w hw f hz

/-- `compOpBloch w hw f` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem compOpBloch_apply_of_notMem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskBlochSpace)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOpBloch w hw f z = 0 :=
  (compOpBloch w hw f).apply_eq_zero_of_notMem hz

/-- Möbius invariance of the Bloch seminorm (`main.tex:126`):
$\|f \circ \varphi_w\|_{\mathcal{B}} = \|f\|_{\mathcal{B}}$. -/
theorem seminorm_compOpBloch (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskBlochSpace) :
    (compOpBloch w hw f).seminorm = f.seminorm :=
  seminorm_compBlochFun w hw f

/-- Operator norm bound for `compOpBloch w hw` on `Complex.DiskBlochSpace` (`main.tex:148-149`). -/
theorem norm_compOpBloch_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖compOpBloch w hw‖ ≤ 2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine LinearMap.mkContinuous_norm_le _ ?_ _
  have hlog : 0 ≤ Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith [norm_nonneg w]
  linarith

/-! ### Differentiation under the integral sign for $\mathcal{H}_{K,\mu} f$ -/

private lemma norm_f_diskInvolutiveMobius_le_of_mem_closedBall (f : Complex.DiskBlochSpace)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f (diskInvolutiveMobius w z)‖ ≤
      (1 + (1 / 2 : ℝ) * Real.log (16 / (1 - R ^ 2)) - (1 / 2 : ℝ) * Real.log (1 - ‖w‖)) *
        ‖f‖ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzR.trans_lt hR1)
  have hφz : diskInvolutiveMobius w z ∈ ball (0 : ℂ) 1 := mapsTo_diskInvolutiveMobius hw hz1
  have hφz1 : ‖diskInvolutiveMobius w z‖ < 1 := mem_ball_zero_iff.mp hφz
  have hden := one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz1)
  have hden_norm : ‖1 - starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 2 := by
    calc
      ‖1 - starRingEnd ℂ w * z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * z‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * ‖z‖ := by simp
      _ ≤ 1 + 1 * 1 := by gcongr; exact hzR.trans hR1.le
      _ = 2 := by ring
  have hden_sq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ w * z)]
  have hR2 : 0 < 1 - R ^ 2 := by nlinarith
  have hw_sub : 0 < 1 - ‖w‖ := by linarith
  have hnum_ge : (1 - ‖w‖) * (1 - R ^ 2) ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    have hw_fac : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hz_fac : 1 - R ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact mul_le_mul hw_fac hz_fac hR2.le (by nlinarith [norm_nonneg w])
  have hsq_ge : ((1 - ‖w‖) * (1 - R ^ 2)) / 4 ≤ 1 - ‖diskInvolutiveMobius w z‖ ^ 2 := by
    rw [one_sub_norm_sq_diskInvolutiveMobius hden]
    calc
      ((1 - ‖w‖) * (1 - R ^ 2)) / 4
        ≤ ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) / 4 := by gcongr
      _ ≤ ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z]))
              (sq_pos_of_ne_zero hden_norm) hden_sq
  have h1m_ge : ((1 - R ^ 2) / 8) * (1 - ‖w‖) ≤ 1 - ‖diskInvolutiveMobius w z‖ := by
    have hprod : 1 - ‖diskInvolutiveMobius w z‖ ^ 2 ≤ 2 * (1 - ‖diskInvolutiveMobius w z‖) := by
      nlinarith [norm_nonneg (diskInvolutiveMobius w z)]
    linarith
  have h1m_pos : 0 < 1 - ‖diskInvolutiveMobius w z‖ := by linarith
  have hrat_le : (1 + ‖diskInvolutiveMobius w z‖) / (1 - ‖diskInvolutiveMobius w z‖) ≤
      (16 / (1 - R ^ 2)) / (1 - ‖w‖) := by
    rw [div_le_div_iff₀ h1m_pos hw_sub]
    have h1p : 1 + ‖diskInvolutiveMobius w z‖ ≤ 2 := by linarith
    have hcalc : ((16 / (1 - R ^ 2)) * (1 - ‖diskInvolutiveMobius w z‖)) ≥ 2 * (1 - ‖w‖) := by
      have hmul :=
        mul_le_mul_of_nonneg_left h1m_ge (show (0 : ℝ) ≤ 16 / (1 - R ^ 2) by positivity)
      have hsimp : (16 / (1 - R ^ 2)) * (((1 - R ^ 2) / 8) * (1 - ‖w‖)) = 2 * (1 - ‖w‖) := by
        field_simp [hR2.ne']
        ring
      linarith
    nlinarith
  have hlog_le : Real.log ((1 + ‖diskInvolutiveMobius w z‖) / (1 - ‖diskInvolutiveMobius w z‖)) ≤
      Real.log (16 / (1 - R ^ 2)) - Real.log (1 - ‖w‖) := by
    have hpos_lhs : 0 < (1 + ‖diskInvolutiveMobius w z‖) / (1 - ‖diskInvolutiveMobius w z‖) :=
      div_pos (by linarith [norm_nonneg (diskInvolutiveMobius w z)]) h1m_pos
    have h1 := Real.log_le_log hpos_lhs hrat_le
    rw [Real.log_div (by positivity) hw_sub.ne'] at h1
    exact h1
  refine (f.norm_apply_le_log_mul_norm hφz).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

private lemma continuousOn_diskInvolutiveMobius_fst {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun w : ℂ ↦ diskInvolutiveMobius w z) (ball (0 : ℂ) 1) := by
  have hrew : (fun w : ℂ ↦ diskInvolutiveMobius w z) =
      fun w : ℂ ↦ (w - z) / (1 - starRingEnd ℂ w * z) :=
    funext fun w ↦ diskInvolutiveMobius_apply w z
  rw [hrew]
  intro w hw
  have hden : 1 - starRingEnd ℂ w * z ≠ 0 :=
    one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  have hnum : ContinuousAt (fun u : ℂ ↦ u - z) w :=
    (continuous_id.sub continuous_const).continuousAt
  have hden_cont : ContinuousAt (fun u : ℂ ↦ 1 - starRingEnd ℂ u * z) w :=
    (continuous_const.sub (continuous_star.mul continuous_const)).continuousAt
  exact (hnum.div hden_cont hden).continuousWithinAt

private lemma integrableOn_log_one_sub_norm_mul_norm {K : ℂ → ℂ} {μ : Measure ℂ}
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    IntegrableOn (fun w ↦ (-Real.log (1 - ‖w‖)) * ‖K w‖) (ball (0 : ℂ) 1) μ := by
  refine IntegrableOn.congr_fun hKlog.norm (fun w hw ↦ ?_) measurableSet_ball
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlog_nonpos : Real.log (1 - ‖w‖) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [norm_nonneg w])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, mul_comm]

private lemma integrableOn_norm_mul_two_add_half_log {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    IntegrableOn (fun w ↦ ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))))
      (ball (0 : ℂ) 1) μ := by
  have hmeas : AEStronglyMeasurable
      (fun w ↦ ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))))
      (μ.restrict (ball (0 : ℂ) 1)) := by
    refine hK.norm.aestronglyMeasurable.mul ?_
    have hm : Measurable (fun w : ℂ ↦ 2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) :=
      measurable_const.add (measurable_const.mul (Real.measurable_log.comp
        ((measurable_const.add measurable_norm).div (measurable_const.sub measurable_norm))))
    exact hm.aestronglyMeasurable
  have hdom : IntegrableOn
      (fun w ↦
        (2 + (1 / 2 : ℝ) * Real.log 2) * ‖K w‖ + (1 / 2 : ℝ) * ((-Real.log (1 - ‖w‖)) * ‖K w‖))
      (ball (0 : ℂ) 1) μ :=
    (hK.norm.const_mul _).add ((integrableOn_log_one_sub_norm_mul_norm hKlog).const_mul _)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have h1p : 0 < 1 + ‖w‖ := by linarith
  have h1m : 0 < 1 - ‖w‖ := by linarith
  have hlog_nonneg : 0 ≤ Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div h1m]
    linarith
  have hlog_le : Real.log ((1 + ‖w‖) / (1 - ‖w‖)) ≤ Real.log 2 - Real.log (1 - ‖w‖) := by
    rw [Real.log_div h1p.ne' h1m.ne']
    linarith [Real.log_le_log h1p (show 1 + ‖w‖ ≤ 2 by linarith)]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith))]
  nlinarith [norm_nonneg (K w)]

/-- Integrability of $w \mapsto K(w) f(\varphi_w(z))$ on $\mathbb{D}$ for every
$f \in \mathcal{B}(\mathbb{D})$ and $z \in \mathbb{D}$ (`main.tex:172-175`). -/
theorem integrableOn_hausdorff_integrand {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun w ↦ K w * f (diskInvolutiveMobius w z)) (ball (0 : ℂ) 1) μ := by
  have hmeas_fφ : AEStronglyMeasurable (fun w ↦ f (diskInvolutiveMobius w z))
      (μ.restrict (ball (0 : ℂ) 1)) :=
    (f.differentiableOn.continuousOn.comp (continuousOn_diskInvolutiveMobius_fst hz)
      (fun _ hw ↦ mapsTo_diskInvolutiveMobius hw hz)).aestronglyMeasurable
      measurableSet_ball
  have hmeas : AEStronglyMeasurable (fun w ↦ K w * f (diskInvolutiveMobius w z))
      (μ.restrict (ball (0 : ℂ) 1)) :=
    hK.aestronglyMeasurable.mul hmeas_fφ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let C : ℝ := (1 + (1 / 2 : ℝ) * Real.log (16 / (1 - ‖z‖ ^ 2))) * ‖f‖
  have hdom : IntegrableOn
      (fun w ↦ C * ‖K w‖ + ((1 / 2 : ℝ) * ‖f‖) * ((-Real.log (1 - ‖w‖)) * ‖K w‖))
      (ball (0 : ℂ) 1) μ :=
    (hK.norm.const_mul C).add ((integrableOn_log_one_sub_norm_mul_norm hKlog).const_mul _)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [norm_mul]
  have hbd := norm_f_diskInvolutiveMobius_le_of_mem_closedBall f (norm_nonneg z) hz1 hw
    (mem_closedBall_zero_iff.mpr le_rfl)
  have hbd' : ‖f (diskInvolutiveMobius w z)‖ ≤ C - (1 / 2 : ℝ) * Real.log (1 - ‖w‖) * ‖f‖ := by
    dsimp [C]
    linarith
  nlinarith [norm_nonneg (K w)]

/-- Complex differentiability and derivative under the integral sign for `hausdorffOpVal K μ f`
on $\mathbb{D}$ (`main.tex:154-180`). -/
theorem hasDerivAt_hausdorffOpVal {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (hausdorffOpVal K μ f)
      (∫ w in ball (0 : ℂ) 1,
        K w * (deriv f (diskInvolutiveMobius w z₀) * deriv (diskInvolutiveMobius w) z₀) ∂μ) z₀ := by
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set R : ℝ := (‖z₀‖ + 1) / 2
  have hR_lt : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z₀) hR_lt
  have hR2 : 0 < 1 - R ^ 2 := by nlinarith
  have hs : ball (0 : ℂ) R ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR_lt)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun w ↦ K w * f (diskInvolutiveMobius w z))
        (μ.restrict (ball (0 : ℂ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact (integrableOn_hausdorff_integrand hK hKlog f hz).aestronglyMeasurable
  have hF_int : Integrable (fun w ↦ K w * f (diskInvolutiveMobius w z₀))
      (μ.restrict (ball (0 : ℂ) 1)) :=
    integrableOn_hausdorff_integrand hK hKlog f hz₀
  have hF'_meas : AEStronglyMeasurable
      (fun w ↦ K w * (deriv f (diskInvolutiveMobius w z₀) * deriv (diskInvolutiveMobius w) z₀))
      (μ.restrict (ball (0 : ℂ) 1)) := by
    have hderiv_f : ContinuousOn (fun w ↦ deriv f (diskInvolutiveMobius w z₀)) (ball (0 : ℂ) 1) :=
      (f.analyticOnNhd.deriv.continuousOn).comp (continuousOn_diskInvolutiveMobius_fst hz₀)
        (fun _ hw ↦ mapsTo_diskInvolutiveMobius hw hz₀)
    have hderiv_φ : ContinuousOn (fun w ↦ deriv (diskInvolutiveMobius w) z₀) (ball (0 : ℂ) 1) := by
      have heq : EqOn (fun w ↦ deriv (diskInvolutiveMobius w) z₀)
          (fun w ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - starRingEnd ℂ w * z₀) ^ 2)
          (ball (0 : ℂ) 1) := fun w hw ↦
        deriv_diskInvolutiveMobius (one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz₀))
      refine ContinuousOn.congr ?_ heq
      intro w hw
      have hden : 1 - starRingEnd ℂ w * z₀ ≠ 0 :=
        one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz₀)
      have hnum : ContinuousAt (fun u : ℂ ↦ ((‖u‖ ^ 2 - 1 : ℝ) : ℂ)) w :=
        (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).sub continuous_const)).continuousAt
      have hden_cont : ContinuousAt (fun u : ℂ ↦ (1 - starRingEnd ℂ u * z₀) ^ 2) w :=
        ((continuous_const.sub (continuous_star.mul continuous_const)).pow 2).continuousAt
      exact (hnum.div hden_cont (pow_ne_zero 2 hden)).continuousWithinAt
    exact hK.aestronglyMeasurable.mul
      ((hderiv_f.mul hderiv_φ).aestronglyMeasurable measurableSet_ball)
  have h_bound : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ z ∈ ball (0 : ℂ) R,
      ‖K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)‖ ≤
        (f.seminorm / (1 - R ^ 2)) * ‖K w‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzR.trans hR1)
    have hz_sq : 1 - R ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hstep : (1 - R ^ 2) *
        (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖) ≤
          f.seminorm := by
      calc
        (1 - R ^ 2) *
            (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖)
          ≤ (1 - ‖z‖ ^ 2) *
              (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖) := by
              gcongr
        _ = ((1 - ‖z‖ ^ 2) * ‖deriv (diskInvolutiveMobius w) z‖) *
              ‖deriv f (diskInvolutiveMobius w z)‖ := by ring
        _ = (1 - ‖diskInvolutiveMobius w z‖ ^ 2) * ‖deriv f (diskInvolutiveMobius w z)‖ := by
              rw [one_sub_norm_sq_mul_norm_deriv_diskInvolutiveMobius hw hz1]
        _ ≤ f.seminorm :=
              f.one_sub_sq_mul_norm_deriv_le_seminorm (mapsTo_diskInvolutiveMobius hw hz1)
    rw [norm_mul, norm_mul]
    have hdiv : ‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖ ≤
        f.seminorm / (1 - R ^ 2) := by
      rw [le_div_iff₀' hR2]
      exact hstep
    calc
      ‖K w‖ * (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖)
        ≤ ‖K w‖ * (f.seminorm / (1 - R ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (norm_nonneg (K w))
      _ = (f.seminorm / (1 - R ^ 2)) * ‖K w‖ := by ring
  have h_diff : ∀ᵐ w ∂(μ.restrict (ball (0 : ℂ) 1)), ∀ z ∈ ball (0 : ℂ) R,
      HasDerivAt (fun z' ↦ K w * f (diskInvolutiveMobius w z'))
        (K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)) z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hR1)
    have hφz : diskInvolutiveMobius w z ∈ ball (0 : ℂ) 1 := mapsTo_diskInvolutiveMobius hw hz1
    have hdf : HasDerivAt f (deriv f (diskInvolutiveMobius w z)) (diskInvolutiveMobius w z) :=
      (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
    have hdφ : HasDerivAt (diskInvolutiveMobius w) (deriv (diskInvolutiveMobius w) z) z :=
      ((differentiableOn_diskInvolutiveMobius hw).differentiableAt
        (isOpen_ball.mem_nhds hz1)).hasDerivAt
    exact (hdf.comp z hdφ).const_mul (K w)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (hK.norm.const_mul _) h_diff).2
  simpa only [hausdorffOpVal_def] using hmain

/-- Holomorphicity of `hausdorffOpVal K μ f` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hausdorffOpVal {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) :
    DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_hausdorffOpVal hK hKlog f hz).differentiableAt.differentiableWithinAt

/-- Derivative formula for `hausdorffOpVal K μ f` at $z \in \mathbb{D}$. -/
theorem deriv_hausdorffOpVal {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (hausdorffOpVal K μ f) z =
      ∫ w in ball (0 : ℂ) 1,
        K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z) ∂μ :=
  (hasDerivAt_hausdorffOpVal hK hKlog f hz).deriv

private lemma one_sub_sq_mul_norm_deriv_hausdorffOpVal_le {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (hausdorffOpVal K μ f) z‖ ≤
      (∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [deriv_hausdorffOpVal hK hKlog f hz]
  have hint_norm : IntegrableOn
      (fun w ↦ ‖K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)‖)
      (ball (0 : ℂ) 1) μ := by
    have hmeas : AEStronglyMeasurable
        (fun w ↦ ‖K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)‖)
        (μ.restrict (ball (0 : ℂ) 1)) := by
      have hderiv_f : ContinuousOn (fun w ↦ deriv f (diskInvolutiveMobius w z)) (ball (0 : ℂ) 1) :=
        (f.analyticOnNhd.deriv.continuousOn).comp (continuousOn_diskInvolutiveMobius_fst hz)
          (fun _ hw ↦ mapsTo_diskInvolutiveMobius hw hz)
      have hderiv_φ : ContinuousOn (fun w ↦ deriv (diskInvolutiveMobius w) z) (ball (0 : ℂ) 1) := by
        have heq : EqOn (fun w ↦ deriv (diskInvolutiveMobius w) z)
            (fun w ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (1 - starRingEnd ℂ w * z) ^ 2)
            (ball (0 : ℂ) 1) := fun w hw ↦
          deriv_diskInvolutiveMobius (one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz))
        refine ContinuousOn.congr ?_ heq
        intro w hw
        have hden : 1 - starRingEnd ℂ w * z ≠ 0 :=
          one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
        exact
          ((Complex.continuous_ofReal.comp
            ((continuous_norm.pow 2).sub continuous_const)).continuousAt.div
            ((continuous_const.sub (continuous_star.mul continuous_const)).pow 2).continuousAt
            (pow_ne_zero 2 hden)).continuousWithinAt
      exact (hK.aestronglyMeasurable.mul
        ((hderiv_f.mul hderiv_φ).aestronglyMeasurable measurableSet_ball)).norm
    refine (hK.norm.const_mul (f.seminorm / (1 - ‖z‖ ^ 2))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hstep : (1 - ‖z‖ ^ 2) *
        (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖) ≤
          f.seminorm := by
      calc
        (1 - ‖z‖ ^ 2) *
            (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖)
          = ((1 - ‖z‖ ^ 2) * ‖deriv (diskInvolutiveMobius w) z‖) *
              ‖deriv f (diskInvolutiveMobius w z)‖ := by ring
        _ = (1 - ‖diskInvolutiveMobius w z‖ ^ 2) * ‖deriv f (diskInvolutiveMobius w z)‖ := by
              rw [one_sub_norm_sq_mul_norm_deriv_diskInvolutiveMobius hw hz]
        _ ≤ f.seminorm :=
              f.one_sub_sq_mul_norm_deriv_le_seminorm (mapsTo_diskInvolutiveMobius hw hz)
    have hdiv : ‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖ ≤
        f.seminorm / (1 - ‖z‖ ^ 2) := by
      rw [le_div_iff₀' hz_pos]
      exact hstep
    calc
      ‖K w‖ * (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖)
        ≤ ‖K w‖ * (f.seminorm / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (norm_nonneg (K w))
      _ = (f.seminorm / (1 - ‖z‖ ^ 2)) * ‖K w‖ := by ring
  calc
    (1 - ‖z‖ ^ 2) *
        ‖∫ w in ball (0 : ℂ) 1,
          K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z) ∂μ‖
      ≤ (1 - ‖z‖ ^ 2) *
          ∫ w in ball (0 : ℂ) 1,
            ‖K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hz_nonneg
    _ = ∫ w in ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) *
            ‖K w * (deriv f (diskInvolutiveMobius w z) * deriv (diskInvolutiveMobius w) z)‖ ∂μ := by
          rw [← integral_const_mul]
    _ ≤ ∫ w in ball (0 : ℂ) 1, ‖K w‖ * f.seminorm ∂μ := by
          refine integral_mono_ae (hint_norm.const_mul _) (hK.norm.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          rw [norm_mul, norm_mul]
          calc
            (1 - ‖z‖ ^ 2) *
                (‖K w‖ *
                  (‖deriv f (diskInvolutiveMobius w z)‖ * ‖deriv (diskInvolutiveMobius w) z‖))
              = ‖K w‖ * (((1 - ‖z‖ ^ 2) * ‖deriv (diskInvolutiveMobius w) z‖) *
                  ‖deriv f (diskInvolutiveMobius w z)‖) := by ring
            _ = ‖K w‖ * ((1 - ‖diskInvolutiveMobius w z‖ ^ 2) *
                  ‖deriv f (diskInvolutiveMobius w z)‖) := by
                  rw [one_sub_norm_sq_mul_norm_deriv_diskInvolutiveMobius hw hz]
            _ ≤ ‖K w‖ * f.seminorm :=
                  mul_le_mul_of_nonneg_left
                    (f.one_sub_sq_mul_norm_deriv_le_seminorm (mapsTo_diskInvolutiveMobius hw hz))
                    (norm_nonneg (K w))
    _ = (∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ) * f.seminorm := integral_mul_const _ _

/-- `hausdorffOpVal K μ f` satisfies the Bloch derivative bound on $\mathbb{D}$. -/
theorem satisfiesBlochBound_hausdorffOpVal {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) :
    Complex.SatisfiesBlochBound (hausdorffOpVal K μ f) :=
  ⟨(∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ) * f.seminorm,
    fun _ hz ↦ one_sub_sq_mul_norm_deriv_hausdorffOpVal_le hK hKlog f hz⟩

/-! ### Theorem 1: Boundedness and norm bound on the Bloch space -/

private noncomputable def hausdorffBlochFun {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) : Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn (hausdorffOpVal K μ f)
    (differentiableOn_hausdorffOpVal hK hKlog f)
    (satisfiesBlochBound_hausdorffOpVal hK hKlog f)

private lemma hausdorffBlochFun_apply_of_mem {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hausdorffBlochFun hK hKlog f z = hausdorffOpVal K μ f z :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

private lemma norm_hausdorffBlochFun_le {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) :
    ‖hausdorffBlochFun hK hKlog f‖ ≤
      (∫ w in ball (0 : ℂ) 1,
        ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) ∂μ) * ‖f‖ := by
  have hint_weight := integrableOn_norm_mul_two_add_half_log hK hKlog
  have hsem : (hausdorffBlochFun hK hKlog f).seminorm ≤
      ∫ w in ball (0 : ℂ) 1, ‖K w‖ * f.seminorm ∂μ := by
    rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro z hz
    rw [hausdorffBlochFun, Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
    exact (one_sub_sq_mul_norm_deriv_hausdorffOpVal_le hK hKlog f hz).trans_eq
      (integral_mul_const _ _).symm
  have h0 : ‖hausdorffBlochFun hK hKlog f 0‖ ≤
      ∫ w in ball (0 : ℂ) 1,
        ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm) ∂μ := by
    rw [hausdorffBlochFun_apply_of_mem hK hKlog f (mem_ball_self one_pos), hausdorffOpVal_apply]
    have hint_prod := integrableOn_hausdorff_integrand hK hKlog f (mem_ball_self one_pos)
    have hint_rhs : IntegrableOn
        (fun w ↦ ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm))
        (ball (0 : ℂ) 1) μ := by
      have hrew : (fun w ↦
          ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm)) =
          fun w ↦ (‖f 0‖ - 2 * f.seminorm) * ‖K w‖ +
            f.seminorm * (‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)))) := by
        ext w
        ring
      rw [hrew]
      exact (hK.norm.const_mul _).add (hint_weight.const_mul _)
    calc
      ‖∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius w 0) ∂μ‖
        ≤ ∫ w in ball (0 : ℂ) 1, ‖K w * f (diskInvolutiveMobius w 0)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ w in ball (0 : ℂ) 1,
            ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm) ∂μ := by
            refine integral_mono_ae hint_prod.norm hint_rhs ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            rw [norm_mul, diskInvolutiveMobius_apply_zero]
            have htri : ‖f w‖ ≤ ‖f 0‖ + ‖f w - f 0‖ := by simpa using norm_add_le (f 0) (f w - f 0)
            have hfw : ‖f w‖ ≤
                ‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm := by
              linarith [f.norm_sub_zero_le_log_mul_seminorm hw]
            exact mul_le_mul_of_nonneg_left hfw (norm_nonneg (K w))
  have hint_0_rhs : IntegrableOn
      (fun w ↦ ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm))
      (ball (0 : ℂ) 1) μ := by
    have hrew : (fun w ↦
        ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm)) =
        fun w ↦ (‖f 0‖ - 2 * f.seminorm) * ‖K w‖ +
          f.seminorm * (‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)))) := by
      ext w
      ring
    rw [hrew]
    exact (hK.norm.const_mul _).add (hint_weight.const_mul _)
  have hint_sem_rhs : IntegrableOn (fun w ↦ ‖K w‖ * f.seminorm) (ball (0 : ℂ) 1) μ :=
    hK.norm.mul_const _
  rw [(hausdorffBlochFun hK hKlog f).norm_eq_norm_zero_add_seminorm]
  calc
    ‖hausdorffBlochFun hK hKlog f 0‖ + (hausdorffBlochFun hK hKlog f).seminorm
      ≤ (∫ w in ball (0 : ℂ) 1,
          ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm) ∂μ) +
        (∫ w in ball (0 : ℂ) 1, ‖K w‖ * f.seminorm ∂μ) := add_le_add h0 hsem
    _ = ∫ w in ball (0 : ℂ) 1,
          (‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm) +
            ‖K w‖ * f.seminorm) ∂μ := (integral_add hint_0_rhs hint_sem_rhs).symm
    _ ≤ ∫ w in ball (0 : ℂ) 1,
          (‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)))) * ‖f‖ ∂μ := by
          refine integral_mono_ae (hint_0_rhs.add hint_sem_rhs) (hint_weight.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
          have hlog_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
            refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
            rw [one_le_div (by linarith)]
            linarith [norm_nonneg w]
          have hf0_le : ‖f 0‖ ≤ ‖f‖ := by
            rw [f.norm_eq_norm_zero_add_seminorm]
            linarith [f.seminorm_nonneg]
          have hsem_le : f.seminorm ≤ ‖f‖ := by
            rw [f.norm_eq_norm_zero_add_seminorm]
            linarith [norm_nonneg (f 0)]
          have hinner :
              ‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm + f.seminorm ≤
                (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) * ‖f‖ := by
            nlinarith
          have hfactor :
              ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm) +
                ‖K w‖ * f.seminorm =
              ‖K w‖ * (‖f 0‖ + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖)) * f.seminorm +
                f.seminorm) := by ring
          rw [hfactor]
          exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg (K w))).trans_eq (by ring)
    _ = (∫ w in ball (0 : ℂ) 1,
          ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) ∂μ) * ‖f‖ :=
          integral_mul_const _ _

/-- The disc Hausdorff operator $\mathcal{H}_{K,\mu}$ as a bounded complex-linear operator on
`Complex.DiskBlochSpace` under $K, K(\cdot)\log(1 - |\cdot|) \in L^1(\mathbb{D}, \mu)$
(Theorem 1, `main.tex:131-134`). -/
noncomputable def hausdorffOpBloch {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    Complex.DiskBlochSpace →L[ℂ] Complex.DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := hausdorffBlochFun hK hKlog
      map_add' := fun f g ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [hausdorffBlochFun_apply_of_mem hK hKlog _ hz, Complex.DiskBlochSpace.add_apply]
        exact hausdorffOpVal_add K μ
          (integrableOn_hausdorff_integrand hK hKlog f hz)
          (integrableOn_hausdorff_integrand hK hKlog g hz)
      map_smul' := fun c f ↦ Complex.DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [hausdorffBlochFun_apply_of_mem hK hKlog _ hz, Complex.DiskBlochSpace.smul_apply,
          RingHom.id_apply]
        exact hausdorffOpVal_smul K μ c f z }
    (∫ w in ball (0 : ℂ) 1,
      ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) ∂μ)
    (norm_hausdorffBlochFun_le hK hKlog)

/-- Pointwise evaluation of `hausdorffOpBloch hK hKlog f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem hausdorffOpBloch_apply_of_mem {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hausdorffOpBloch hK hKlog f z = hausdorffOpVal K μ f z :=
  hausdorffBlochFun_apply_of_mem hK hKlog f hz

/-- `hausdorffOpBloch hK hKlog f` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem hausdorffOpBloch_apply_of_notMem {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskBlochSpace) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hausdorffOpBloch hK hKlog f z = 0 :=
  (hausdorffOpBloch hK hKlog f).apply_eq_zero_of_notMem hz

/-- Operator norm bound for $\mathcal{H}_{K,\mu}$ on `Complex.DiskBlochSpace`
(Theorem 1, `main.tex:133`):
$\|\mathcal{H}_{K,\mu}\|_{\mathcal{B}\to\mathcal{B}} \le
\int_{\mathbb{D}} |K(w)| (2 + \frac{1}{2}\log \frac{1+|w|}{1-|w|})\, d\mu(w)$. -/
theorem norm_hausdorffOpBloch_le {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hKlog : IntegrableOn (fun w ↦ K w * ((Real.log (1 - ‖w‖) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    ‖hausdorffOpBloch hK hKlog‖ ≤
      ∫ w in ball (0 : ℂ) 1,
        ‖K w‖ * (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) ∂μ := by
  refine LinearMap.mkContinuous_norm_le _ ?_ _
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlog : 0 ≤ Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith [norm_nonneg w]
  positivity

end Papers.arxiv_2101_05227
