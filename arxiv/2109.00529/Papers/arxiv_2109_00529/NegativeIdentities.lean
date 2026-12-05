module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00529.SaddleQuadraticBridge

/-!
# Negative-Argument Contour Identities and Exact Section 1 Formulas (`arXiv:2109.00529v1`)

This module formalizes the negative-argument contour calculus and exact Section 1 identities
with Case-1 erratum verifications from R. B. Paris,
*The asymptotic expansion of the Bateman and Havelock functions of large order and argument*
(`arXiv:2109.00529v1`):

1. **Finite-Height Rectangle Contour Identities ($a \ge 0, x > 0, R > 0$)**:
   - Exact Cauchy rectangle identity `integral_exp_batemanPsiNeg_eq_rect` and its real/imaginary
     projections `batemanK_neg_eq_rect` and `havelockH_neg_eq_rect`.
2. **Section 1 Exact Identities and Errata (``, ``, ``)**:
   - Exact evaluations $k_0(-x) = k_0(x) = \mathrm{e}^{-x}$ ($x > 0$) and Case-1 counterexample
     `batemanK_zero_neg_ne_zero` to line 97's $k_{2n}(-x) = 0$ at $n = 0$.
   - Exact vertical-line Laplace integral `batemanK_neg_eq_sin_mul_integral_Ioi` ($\nu > 0, x > 0$),
     repaired vanishing $k_{2n}(-x) = 0$ ($n \ge 1$), repaired Tricomi $U$ representation
     `batemanK_neg_eq_kummerU` (Eq. 1.4 with $\frac{1}{\pi}$), Case-1 disproof
     `batemanK_neg_ne_printed_kummerU_without_inv_pi`, and leading asymptotic Eq. (1.5b).
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### 1. Finite-Height Rectangle Contour Identity for Negative Argument -/

theorem cos_add_mul_I_ne_zero_of_im_ne_zero (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Complex.cos ((ξ : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [cos_add_mul_I] at hre him
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_sub, Complex.zero_re, Complex.zero_im] at hre him
  have hcos : Real.cos ξ = 0 := (mul_eq_zero.mp hre).resolve_right (Real.cosh_pos η).ne'
  have hsin : Real.sin ξ = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp him)).resolve_right (Real.sinh_ne_zero.mpr hη)
  have h1 := Real.sin_sq_add_cos_sq ξ
  rw [hsin, hcos] at h1; norm_num at h1

theorem norm_exp_batemanPsiNeg_le_exp_neg_mul {a x ξ η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ‖Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (η : ℂ) * Complex.I))‖ ≤
      Real.exp (-(x * (a * η))) := by
  have hsinh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hden : 0 < Real.cos ξ ^ 2 + Real.sinh η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    batemanPsiNeg_re hden.ne', Real.exp_le_exp]
  have hterm2 : 0 ≤ Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) :=
    div_nonneg (mul_pos hsinh (Real.cosh_pos η)).le hden.le
  linarith [mul_le_mul_of_nonneg_left (show -a * η -
    Real.sinh η * Real.cosh η / (Real.cos ξ ^ 2 + Real.sinh η ^ 2) ≤ -(a * η) by
      linarith only [hterm2]) hx.le]

private lemma norm_exp_batemanPsiNeg_le_one {a x ξ η : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hη : 0 < η) :
    ‖Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (η : ℂ) * Complex.I))‖ ≤ 1 :=
  (norm_exp_batemanPsiNeg_le_exp_neg_mul hx hη).trans
    (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hx.le (mul_nonneg ha hη.le)]))

private lemma continuousOn_exp_batemanPsiNeg_add_mul_I (a x : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn
      (fun ξ : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I)))
      (Icc 0 (Real.pi / 2)) := fun ξ _ ↦ by
  have harg : ContinuousAt (fun t : ℝ ↦ (t : ℂ) + (R : ℂ) * Complex.I) ξ := by fun_prop
  have htan : ContinuousAt (fun t : ℝ ↦ Complex.tan ((t : ℂ) + (R : ℂ) * Complex.I)) ξ :=
    ContinuousAt.comp (g := Complex.tan)
      (Complex.hasDerivAt_tan (cos_add_mul_I_ne_zero_of_im_ne_zero ξ hR.ne')).continuousAt harg
  have hpsi : ContinuousAt (fun t : ℝ ↦ batemanPsiNeg a ((t : ℂ) + (R : ℂ) * Complex.I)) ξ := by
    have hfun : (fun t : ℝ ↦ batemanPsiNeg a ((t : ℂ) + (R : ℂ) * Complex.I)) = fun t : ℝ ↦
        Complex.I * (Complex.tan ((t : ℂ) + (R : ℂ) * Complex.I) +
          (a : ℂ) * ((t : ℂ) + (R : ℂ) * Complex.I)) := funext fun _ ↦ batemanPsiNeg_def a _
    rw [hfun]
    exact continuousAt_const.mul (htan.add (continuousAt_const.mul harg))
  exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hpsi)).continuousWithinAt

theorem intervalIntegrable_exp_neg_coth {a x R : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hR : 0 ≤ R) :
    IntervalIntegrable (fun y : ℝ ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))))
      (Ioo 0 R) := by
    refine Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add ?_)).neg)
    refine Real.continuous_tanh.continuousOn.inv₀ fun y hy ↦ by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr hy.1.ne') (Real.cosh_pos y).ne'
  have hae : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))))
      (volume.restrict (Ioc 0 R)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : 0 < y ∧ y ≤ R)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have htanh : 0 < Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hy.1) (Real.cosh_pos y)
  linarith [mul_nonneg hx.le (add_nonneg (mul_nonneg ha hy.1.le) (inv_pos.mpr htanh).le)]

private lemma tendsto_integral_nhdsLT_of_norm_le_one {f : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hint : IntervalIntegrable f volume 0 L) (hbnd : ∀ u ∈ Ioo 0 L, ‖f u‖ ≤ 1) :
    Tendsto (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, f u) (𝓝[<] L) (𝓝 (∫ u in (0 : ℝ)..L, f u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun b : ℝ ↦ L - b) (𝓝[<] L) (𝓝 0) := by
    have h : Tendsto (fun b : ℝ ↦ L - b) (𝓝 L) (𝓝 (L - L)) :=
      (continuous_const.sub continuous_id).tendsto L
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Ioo_mem_nhdsLT hL] with b hb
  have h1 := hint.mono_set (Set.uIcc_subset_uIcc_left (by
    rw [Set.uIcc_of_le hL.le]; exact ⟨hb.1.le, hb.2.le⟩))
  have h2 := hint.mono_set (Set.uIcc_subset_uIcc_right (by
    rw [Set.uIcc_of_le hL.le]; exact ⟨hb.1.le, hb.2.le⟩))
  have hdiff : (∫ u in (0 : ℝ)..b, f u) - (∫ u in (0 : ℝ)..L, f u) = -(∫ u in b..L, f u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
  rw [hdiff, norm_neg]
  have hle : ‖∫ u in b..L, f u‖ ≤ (1 : ℝ) * |L - b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae <| by
      rw [Set.uIoc_of_le hb.2.le]
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ L} = 0)] with u hneL hmem
      exact hbnd u ⟨hb.1.trans hmem.1, lt_of_le_of_ne hmem.2 hneL⟩
  rwa [one_mul, abs_of_pos (sub_pos.mpr hb.2)] at hle

/-- **Exact finite-height rectangle contour identity for negative argument** ($a \ge 0$, $x > 0$,
$R > 0$): integrating $\mathrm{e}^{x\psi_-(a, u)}$ around $[0, b] \times [0, R] \subset
\text{stripS}$ and sending $b \to (\pi/2)^-$ decomposes
$\int_0^{\pi/2} \mathrm{e}^{x\psi_-(a, u)}\,\mathrm{d}u$ into the imaginary-axis integral, the
horizontal top segment at height $R$, and the vertical line $\Re(u) = \pi/2$. -/
theorem integral_exp_batemanPsiNeg_eq_rect {a x R : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hR : 0 < R) :
    (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsiNeg a (u : ℂ))) =
      Complex.I * ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y))) : ℝ) : ℂ) +
        (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))) -
        Complex.I * Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) *
          ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ) := by
  let F : ℂ → ℂ := fun u ↦ Complex.exp ((x : ℂ) * batemanPsiNeg a u)
  have hF_diff : DifferentiableOn ℂ F stripS := differentiableOn_exp_mul_batemanPsiNeg a x
  let G : ℂ → ℂ := Complex.radialPrimitive F 0
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hrect_b : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫ u in (0 : ℝ)..b, F (u : ℂ)) =
        Complex.I * ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y))) : ℝ) : ℂ) +
          (∫ ξ in (0 : ℝ)..b, F ((ξ : ℂ) + (R : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..R, F ((b : ℂ) + (y : ℂ) * Complex.I)) := fun b hb ↦ by
    have hb_mem : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith only [hb.1, Real.pi_pos], hb.2⟩
    have hbot : (∫ u in (0 : ℝ)..b, F (u : ℂ)) = G (b : ℂ) - G 0 := by
      simpa only [Complex.ofReal_zero] using integral_ofReal_eq_radialPrimitive_sub hF_diff
        ⟨by linarith only [Real.pi_pos], hpi2⟩ hb_mem
    have hleft :
        Complex.I * ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y))) : ℝ) : ℂ) =
          G ((R : ℂ) * Complex.I) - G 0 := by
      have h1 := integral_mul_I_eq_radialPrimitive_sub hF_diff 0 R
      simp only [Complex.ofReal_zero, zero_mul] at h1
      rw [← h1]; congr 1
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [F]; rw [batemanPsiNeg_mul_I, ← Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; ring
    have htop : (∫ ξ in (0 : ℝ)..b, F ((ξ : ℂ) + (R : ℂ) * Complex.I)) =
        G ((b : ℂ) + (R : ℂ) * Complex.I) - G ((R : ℂ) * Complex.I) := by
      simpa only [one_mul, Complex.ofReal_zero, zero_add] using
        integral_curve_eq_radialPrimitive_sub (α := 0) (β := b) hF_diff
          (γ := fun ξ : ℝ ↦ (ξ : ℂ) + (R : ℂ) * Complex.I) (γ' := fun _ ↦ 1)
          (fun ξ hξ ↦ by
            rw [Set.uIcc_of_le hb.1.le] at hξ
            exact add_mul_I_mem_stripS ⟨by linarith only [hξ.1, Real.pi_pos], hξ.2.trans_lt hb.2⟩ R)
          (fun ξ _ ↦ (Complex.ofRealCLM.hasDerivAt : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ).add_const
            ((R : ℂ) * Complex.I)) continuousOn_const
    have hright : Complex.I * (∫ y in (0 : ℝ)..R, F ((b : ℂ) + (y : ℂ) * Complex.I)) =
        G ((b : ℂ) + (R : ℂ) * Complex.I) - G (b : ℂ) := by
      have h1 := integral_curve_eq_radialPrimitive_sub (α := 0) (β := R) hF_diff
        (γ := fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I) (γ' := fun _ ↦ Complex.I)
        (fun y _ ↦ add_mul_I_mem_stripS hb_mem y)
        (fun y _ ↦ by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y).mul_const
              Complex.I).const_add (b : ℂ)) continuousOn_const
      rw [intervalIntegral.integral_const_mul] at h1
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using h1
    rw [hbot, hleft, htop, hright]; ring
  have hF_real_int : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume 0 (Real.pi / 2) := by
    have hfun : (fun u : ℝ ↦ F (u : ℂ)) =
        fun u : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsi (-a) (u : ℂ)) :=
      funext fun u ↦ by dsimp [F]; rw [batemanPsiNeg_eq_batemanPsi_neg]
    rw [hfun]; exact intervalIntegrable_exp_mul_batemanPsi (-a) x
  have hlim_bot := tendsto_integral_nhdsLT_of_norm_le_one hpi2 hF_real_int fun u _ ↦ by
    dsimp [F]
    have hexp : (x : ℂ) * batemanPsiNeg a (u : ℂ) =
        ((x * Real.tan u + a * x * u : ℝ) : ℂ) * Complex.I := by
      rw [batemanPsiNeg_def, ← Complex.ofReal_tan]; push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hlim_top := tendsto_integral_nhdsLT_of_norm_le_one hpi2
    ((continuousOn_exp_batemanPsiNeg_add_mul_I a x hR).intervalIntegrable_of_Icc hpi2.le)
    fun ξ _ ↦ norm_exp_batemanPsiNeg_le_one ha hx hR
  have hlim_right :
      Tendsto (fun b : ℝ ↦ ∫ y in (0 : ℝ)..R, F ((b : ℂ) + (y : ℂ) * Complex.I))
        (𝓝[<] (Real.pi / 2))
        (𝓝 (Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) *
          ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ))) := by
    let g : ℝ → ℂ := fun y ↦
      Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) *
        ((Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ)
    have hg_int : Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) *
        ((∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ) =
        ∫ y in (0 : ℝ)..R, g y := by
      dsimp [g]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hg_int]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT hpi2] with b hb
      have hb_mem : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith only [hb.1, Real.pi_pos], hb.2⟩
      exact (continuous_iff_continuousAt.mpr fun y ↦ ContinuousAt.comp (g := F)
        (hF_diff.differentiableAt
          (isOpen_stripS.mem_nhds (add_mul_I_mem_stripS hb_mem y))).continuousAt
        (by fun_prop :
          ContinuousAt (fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * Complex.I) y)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT hpi2] with b _
      refine Eventually.of_forall fun y hy ↦ ?_
      rw [Set.uIoc_of_le hR.le] at hy; exact norm_exp_batemanPsiNeg_le_one ha hx hy.1
    · refine Eventually.of_forall fun y hy ↦ ?_
      rw [Set.uIoc_of_le hR.le] at hy
      have hF_cont : ContinuousAt F (((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        have hfun : F = fun z : ℂ ↦
            Complex.exp ((x : ℂ) * (Complex.I * (Complex.tan z + (a : ℂ) * z))) :=
          funext fun _ ↦ by dsimp [F]; rw [batemanPsiNeg_def]
        rw [hfun]
        exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (continuousAt_const.mul ((Complex.hasDerivAt_tan
            (cos_add_mul_I_ne_zero_of_im_ne_zero (Real.pi / 2) hy.1.ne')).continuousAt.add
            (continuousAt_const.mul continuousAt_id))))
      have harg : Tendsto (fun b : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I)
          (𝓝[<] (Real.pi / 2)) (𝓝 (((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.add continuous_const :
          Continuous fun b : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I).tendsto (Real.pi / 2)).mono_left
          nhdsWithin_le_nhds
      have hval : g y = F (((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        dsimp only [F, g]
        rw [batemanPsiNeg_pi_div_two_add_mul_I a hy.1.ne', Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hval]
      exact hF_cont.tendsto.comp harg
  have hlim_rhs := ((tendsto_const_nhds.add hlim_top).sub
    (tendsto_const_nhds.mul hlim_right)).congr'
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hpi2) fun b hb ↦ (hrect_b b hb).symm)
  simpa only [mul_assoc] using tendsto_nhds_unique hlim_bot hlim_rhs

/-- Exact finite-height rectangle representation of $k_{ax}(-x)$ for $a \ge 0$, $x > 0$, $R > 0$. -/
theorem batemanK_neg_eq_rect {a x R : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hR : 0 < R) :
    batemanK (a * x) (-x) =
      (2 / Real.pi) * Real.sin (Real.pi * a * x / 2) *
        (∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) +
      (2 / Real.pi) *
        (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).re := by
  have hk : batemanK (a * x) (-x) = (2 / Real.pi) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsiNeg a (u : ℂ))).re := by
    rw [show batemanK (a * x) (-x) = batemanK ((-a) * x) x by
      rw [neg_mul, ← batemanK_neg_neg, neg_neg], batemanK_mul_eq_re_integral_exp_batemanPsi]
    simp_rw [batemanPsiNeg_eq_batemanPsi_neg]
  have hexp : Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) =
      (Real.cos (Real.pi * a * x / 2) : ℂ) + (Real.sin (Real.pi * a * x / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hk, integral_exp_batemanPsiNeg_eq_rect ha hx hR, hexp]
  simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, one_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add]
  ring

/-- Exact finite-height rectangle representation of $h_{ax}(-x)$ for $a \ge 0$, $x > 0$, $R > 0$. -/
theorem havelockH_neg_eq_rect {a x R : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hR : 0 < R) :
    havelockH (a * x) (-x) =
      -(2 / Real.pi) * (∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y)))) +
      (2 / Real.pi) * Real.cos (Real.pi * a * x / 2) *
        (∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) -
      (2 / Real.pi) *
        (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).im := by
  have hh : havelockH (a * x) (-x) = -(2 / Real.pi) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsiNeg a (u : ℂ))).im := by
    rw [show havelockH (a * x) (-x) = -havelockH ((-a) * x) x by
      rw [neg_mul, ← neg_eq_iff_eq_neg, ← havelockH_neg_neg, neg_neg],
      havelockH_mul_eq_im_integral_exp_batemanPsi, neg_mul]
    simp_rw [batemanPsiNeg_eq_batemanPsi_neg]
  have hexp : Complex.exp (Complex.I * ((Real.pi * a * x / 2 : ℝ) : ℂ)) =
      (Real.cos (Real.pi * a * x / 2) : ℂ) + (Real.sin (Real.pi * a * x / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hh, integral_exp_batemanPsiNeg_eq_rect ha hx hR, hexp]
  simp only [Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, one_mul, mul_one, zero_sub, add_zero, zero_add]
  ring

/-! ### 2. Section 1 Exact Identities, Tricomi $U$, and Errata -/

private lemma tendsto_batemanPsiNeg_zero_add_mul_I (ξ : ℝ) :
    Tendsto (fun R : ℝ ↦ batemanPsiNeg 0 ((ξ : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 (-1 : ℂ)) := by
  have hsinh_top : Tendsto Real.sinh atTop atTop := by
    rw [show Real.sinh = fun R : ℝ ↦ (Real.exp R - Real.exp (-R)) / 2 from funext Real.sinh_eq]
    exact Filter.Tendsto.atTop_div_const zero_lt_two
      (Filter.Tendsto.atTop_add Real.tendsto_exp_atTop Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  have hsinh_sq_top : Tendsto (fun R : ℝ ↦ Real.sinh R ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsinh_top
  have hinv_sinh_sq : Tendsto (fun R : ℝ ↦ Real.cos ξ ^ 2 / Real.sinh R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsinh_sq_top
  have hinv_den : Tendsto (fun R : ℝ ↦ (Real.cos ξ ^ 2 + Real.sinh R ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (Real.cos ξ ^ 2) hsinh_sq_top)
  have hcoth : Tendsto (fun R : ℝ ↦ Real.cosh R / Real.sinh R) atTop (𝓝 1) := by
    have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(2 * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id)
    have h1 : Tendsto (fun R : ℝ ↦ (1 + Real.exp (-(2 * R))) / (1 - Real.exp (-(2 * R))))
        atTop (𝓝 1) := by
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)
      simpa only [Pi.div_def, add_zero, sub_zero, div_one] using hdiv
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only
    have hsinh : Real.sinh R ≠ 0 := Real.sinh_ne_zero.mpr hR.ne'
    have hexp_ne : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
    have h2 : Real.exp (-(2 * R)) = Real.exp (-R) / Real.exp R := by
      rw [Real.exp_neg, Real.exp_neg, div_eq_mul_inv, ← mul_inv, ← Real.exp_add]; congr 2; ring
    rw [Real.cosh_eq, Real.sinh_eq, h2]
    have hden : 1 - Real.exp (-R) / Real.exp R ≠ 0 := fun hz ↦ hsinh <| by
      have hmul := congrArg (fun t ↦ t * Real.exp R) hz
      simp only [sub_mul, one_mul, div_mul_cancel₀ _ hexp_ne, zero_mul] at hmul
      rw [Real.sinh_eq, hmul, zero_div]
    field_simp [hexp_ne, hden]
  have hre : Tendsto (fun R : ℝ ↦ (batemanPsiNeg 0 ((ξ : ℂ) + (R : ℂ) * Complex.I)).re)
      atTop (𝓝 (-1 : ℝ)) := by
    have hlim : Tendsto
        (fun R : ℝ ↦ -((Real.cosh R / Real.sinh R) / (Real.cos ξ ^ 2 / Real.sinh R ^ 2 + 1)))
        atTop (𝓝 (-1 : ℝ)) := by
      simpa using (hcoth.div (hinv_sinh_sq.add (tendsto_const_nhds (x := (1 : ℝ))))
        (by norm_num)).neg
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only
    have hsinh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
    have hden : 0 < Real.cos ξ ^ 2 + Real.sinh R ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh)
    rw [batemanPsiNeg_re hden.ne', neg_zero, zero_mul, zero_sub]
    congr 1; field_simp [hsinh.ne', hden.ne']
  have him : Tendsto (fun R : ℝ ↦ (batemanPsiNeg 0 ((ξ : ℂ) + (R : ℂ) * Complex.I)).im)
      atTop (𝓝 (0 : ℝ)) := by
    have hlim : Tendsto
        (fun R : ℝ ↦ Real.sin ξ * Real.cos ξ * (Real.cos ξ ^ 2 + Real.sinh R ^ 2)⁻¹)
        atTop (𝓝 (0 : ℝ)) := by simpa using tendsto_const_nhds.mul hinv_den
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only
    have hden : 0 < Real.cos ξ ^ 2 + Real.sinh R ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hR))
    rw [batemanPsiNeg_im hden.ne', zero_mul, add_zero, div_eq_mul_inv]
  simpa only [Function.comp_def, Complex.re_add_im, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, add_zero] using
    ((Complex.continuous_ofReal.tendsto (-1)).comp hre).add
      (((Complex.continuous_ofReal.tendsto 0).comp him).mul (tendsto_const_nhds (x := Complex.I)))

/-- Exact evaluation $k_0(-x) = \mathrm{e}^{-x}$ for $x > 0$ (Section 1). -/
theorem batemanK_zero_neg_eq_exp_neg {x : ℝ} (hx : 0 < x) :
    batemanK 0 (-x) = Real.exp (-x) := by
  have hconst : ∀ᶠ R : ℝ in atTop,
      batemanK 0 (-x) = (2 / Real.pi) * (∫ ξ in (0 : ℝ)..(Real.pi / 2),
        Complex.exp ((x : ℂ) * batemanPsiNeg 0 ((ξ : ℂ) + (R : ℂ) * Complex.I))).re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa only [zero_mul, mul_zero, zero_div, Real.sin_zero, zero_add] using
      batemanK_neg_eq_rect (a := 0) (x := x) (R := R) le_rfl hx hR
  have hlim_int :
      Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg 0 ((ξ : ℂ) + (R : ℂ) * Complex.I)))
        atTop (𝓝 (∫ _ in (0 : ℝ)..(Real.pi / 2), ((Real.exp (-x) : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hsub : Set.uIoc (0 : ℝ) (Real.pi / 2) ⊆ Icc 0 (Real.pi / 2) := by
        rw [Set.uIoc_of_le (half_pos Real.pi_pos).le]; exact Set.Ioc_subset_Icc_self
      exact ((continuousOn_exp_batemanPsiNeg_add_mul_I 0 x hR).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact Eventually.of_forall fun ξ _ ↦ norm_exp_batemanPsiNeg_le_one le_rfl hx hR
    · refine Eventually.of_forall fun ξ _ ↦ ?_
      have h1 := Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (x : ℂ))).mul (tendsto_batemanPsiNeg_zero_add_mul_I ξ))
      rwa [show Complex.exp ((x : ℂ) * (-1 : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp, Complex.ofReal_neg]; congr 1; ring] at h1
  have hlim_re := ((Complex.continuous_re.tendsto _).comp hlim_int).const_mul (2 / Real.pi)
  have hval : (2 / Real.pi) * (∫ _ in (0 : ℝ)..(Real.pi / 2), ((Real.exp (-x) : ℝ) : ℂ)).re =
      Real.exp (-x) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    field_simp [Real.pi_pos.ne']
  rw [hval] at hlim_re
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hlim_re

/-- Exact evaluation $k_0(x) = \mathrm{e}^{-x}$ for $x > 0$ (Section 1). -/
theorem batemanK_zero_eq_exp_neg {x : ℝ} (hx : 0 < x) :
    batemanK 0 x = Real.exp (-x) := by
  rw [← batemanK_zero_neg, batemanK_zero_neg_eq_exp_neg hx]

/-- Case-1 erratum counterexample at $n = 0$ to line 97 of `arXiv:2109.00529v1`
("$k_{2n}(-x) = 0$, $n = 0, 1, 2, \dots$"): for every $x > 0$, $k_0(-x) = \mathrm{e}^{-x} \ne 0$. -/
theorem batemanK_zero_neg_ne_zero {x : ℝ} (hx : 0 < x) :
    batemanK 0 (-x) ≠ 0 := by
  rw [batemanK_zero_neg_eq_exp_neg hx]; exact (Real.exp_pos (-x)).ne'

/-- Exact vertical-contour Laplace integral representation of $k_\nu(-x)$ for $\nu > 0, x > 0$:
$k_\nu(-x) = \frac{2}{\pi} \sin\left(\frac{\pi\nu}{2}\right)
\int_0^\infty \mathrm{e}^{-(x\coth y + \nu y)}\,\mathrm{d}y$. -/
theorem batemanK_neg_eq_sin_mul_integral_Ioi {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    batemanK ν (-x) =
      (2 / Real.pi) * Real.sin (Real.pi * ν / 2) *
        ∫ y in Ioi (0 : ℝ), Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y)) := by
  let a : ℝ := ν / x
  have ha : 0 < a := div_pos hν hx
  have hax : a * x = ν := div_mul_cancel₀ ν hx.ne'
  have hint_Ioi :
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y))) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y)))
        (Ioi 0) := by
      refine Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul ?_).add
        (continuousOn_const.mul continuousOn_id)).neg)
      refine Real.continuous_tanh.continuousOn.inv₀ fun y (hy : 0 < y) ↦ by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (Real.sinh_ne_zero.mpr hy.ne') (Real.cosh_pos y).ne'
    have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-(ν * y))) (Ioi 0) volume := by
      simpa [mul_comm] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) (0 : ℝ)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have htanh : 0 < Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hy) (Real.cosh_pos y)
    linarith [mul_pos hx (inv_pos.mpr htanh)]
  have hlim_vert := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hlim_top :
      Tendsto (fun R : ℝ ↦ (2 / Real.pi) * (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).re)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hν tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
    have h1 := Complex.abs_re_le_norm (∫ ξ in (0 : ℝ)..(Real.pi / 2),
      Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I)))
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
      (C := Real.exp (-(ν * R)))
      (f := fun ξ : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I)))
      fun ξ _ ↦ by
        have hb := norm_exp_batemanPsiNeg_le_exp_neg_mul (a := a) (x := x) (ξ := ξ) hx hR
        have hxa : x * (a * R) = ν * R := by rw [← mul_assoc, mul_comm x a, hax]
        rwa [hxa] at hb
    rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)] at h2
    calc (2 / Real.pi) * |(∫ ξ in (0 : ℝ)..(Real.pi / 2),
            Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).re|
        ≤ (2 / Real.pi) * (Real.exp (-(ν * R)) * (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg zero_le_two Real.pi_pos.le)
      _ = Real.exp (-(ν * R)) := by field_simp [Real.pi_pos.ne']
  have hconst : ∀ᶠ R : ℝ in atTop,
      batemanK ν (-x) = (2 / Real.pi) * Real.sin (Real.pi * ν / 2) *
          (∫ y in (0 : ℝ)..R, Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y))) +
        (2 / Real.pi) * (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := batemanK_neg_eq_rect (a := a) (x := x) (R := R) ha.le hx hR
    rw [hax, mul_assoc Real.pi a x, hax] at h
    rw [h]; congr 2
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have heq : x * (a * y) = ν * y := by rw [← mul_assoc, mul_comm x a, hax]
    congr 2; linarith [mul_add x (a * y) (Real.tanh y)⁻¹, heq]
  have hlim_rhs :=
    ((tendsto_const_nhds (x := (2 / Real.pi) * Real.sin (Real.pi * ν / 2))).mul hlim_vert).add
      hlim_top
  rw [add_zero] at hlim_rhs
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hlim_rhs

/-- Repaired vanishing identity for Section 1 (line 97): for every positive integer $n \ge 1$ and
every $x > 0$, $k_{2n}(-x) = 0$. -/
theorem batemanK_two_mul_nat_neg_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    batemanK (2 * (n : ℝ)) (-x) = 0 := by
  rw [batemanK_neg_eq_sin_mul_integral_Ioi (by positivity) hx,
    show Real.pi * (2 * (n : ℝ)) / 2 = (n : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- Exact change-of-variables identity connecting the vertical-line Laplace integral to Tricomi's
confluent hypergeometric function $U(\nu/2, 0, 2x)$ via $t = (\mathrm{e}^{2y} - 1)^{-1}$. -/
theorem integral_exp_coth_eq_gamma_mul_kummerU {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    2 * (∫ y in Ioi (0 : ℝ), Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y))) =
      Real.exp (-x) * Real.Gamma (ν / 2) *
        (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re := by
  have hΓ : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hkummer_re :
      (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re =
        (Real.Gamma (ν / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
          Real.exp (-(2 * x) * t) * t ^ (ν / 2 - 1) * (1 + t) ^ (-ν / 2 - 1) := by
    rw [Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    congr 1
    have hcongr : (∫ t in Ioi (0 : ℝ),
          Complex.exp (-((2 * x : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (((ν / 2 : ℝ) : ℂ) - 1) *
            (1 + (t : ℂ)) ^ ((0 : ℂ) - ((ν / 2 : ℝ) : ℂ) - 1)) =
        ∫ t in Ioi (0 : ℝ),
          ((Real.exp (-(2 * x) * t) * t ^ (ν / 2 - 1) * (1 + t) ^ (-ν / 2 - 1) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [show Complex.exp (-((2 * x : ℝ) : ℂ) * (t : ℂ)) = ((Real.exp (-(2 * x) * t) : ℝ) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        show (t : ℂ) ^ (((ν / 2 : ℝ) : ℂ) - 1) = ((t ^ (ν / 2 - 1) : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow ht.le]; push_cast; rfl,
        show (1 + (t : ℂ)) ^ ((0 : ℂ) - ((ν / 2 : ℝ) : ℂ) - 1) =
            (((1 + t) ^ (-ν / 2 - 1) : ℝ) : ℂ) by
          rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 + t)]; congr 1; push_cast; ring]
      push_cast; rfl
    have hofR : (∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(2 * x) * t) * t ^ (ν / 2 - 1) * (1 + t) ^ (-ν / 2 - 1) : ℝ) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ),
          Real.exp (-(2 * x) * t) * t ^ (ν / 2 - 1) * (1 + t) ^ (-ν / 2 - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcongr, hofR, Complex.ofReal_re]
  rw [hkummer_re, mul_assoc, ← mul_assoc (Real.Gamma (ν / 2)), mul_inv_cancel₀ hΓ, one_mul,
    ← integral_const_mul, ← integral_const_mul (Real.exp (-x))]
  let g : ℝ → ℝ := fun y ↦ (Real.exp (2 * y) - 1)⁻¹
  let g' : ℝ → ℝ := fun y ↦ -(2 * Real.exp (2 * y) / (Real.exp (2 * y) - 1) ^ 2)
  have hg_pos : ∀ y ∈ Ioi (0 : ℝ), 0 < Real.exp (2 * y) - 1 := fun y (hy : 0 < y) ↦
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hg_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' y) (Ioi 0) y := fun y hy ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) - 1) (2 * Real.exp (2 * y)) y :=
      ((((hasDerivAt_id y).const_mul 2).exp).sub_const 1).congr_deriv (by simp [mul_comm])
    exact (hd1.fun_inv (hg_pos y hy).ne').congr_deriv (by dsimp [g']; ring) |>.hasDerivWithinAt
  have hg_inj : InjOn g (Ioi 0) := fun y₁ _ y₂ _ hEq ↦ by
    linarith [Real.exp_injective (show Real.exp (2 * y₁) = Real.exp (2 * y₂) by
      linarith [inv_injective hEq])]
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨y, hy, rfl⟩; exact inv_pos.mpr (hg_pos y hy)
    · intro (ht : 0 < t)
      refine ⟨Real.log (1 + t⁻¹) / 2,
        half_pos (Real.log_pos (lt_add_of_pos_right 1 (inv_pos.mpr ht))), ?_⟩
      dsimp [g]; rw [mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log (by positivity : 0 < 1 + t⁻¹), add_sub_cancel_left, inv_inv]
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv
    hg_inj (fun t : ℝ ↦ Real.exp (-x) * (Real.exp (-(2 * x) * t) * t ^ (ν / 2 - 1) *
      (1 + t) ^ (-ν / 2 - 1)))
  rw [hg_img] at hsubst
  rw [hsubst]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have he : 0 < Real.exp (2 * y) - 1 := hg_pos y hy
  have ht : 0 < g y := inv_pos.mpr he
  have h1t_eq : 1 + g y = Real.exp (2 * y) * g y := by dsimp [g]; field_simp [he.ne']; ring
  have habs_g' : |g' y| = 2 * g y * (1 + g y) := by
    dsimp [g']; rw [abs_neg, abs_of_pos (by positivity), h1t_eq]; dsimp [g]; field_simp [he.ne']
  have hcoth : 1 + 2 * g y = (Real.tanh y)⁻¹ := by
    dsimp [g]; rw [Real.tanh_eq_sinh_div_cosh, inv_div, Real.cosh_eq, Real.sinh_eq]
    have hexp_pos : 0 < Real.exp y := Real.exp_pos y
    have h2y : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq_ne : Real.exp y ^ 2 - 1 ≠ 0 := by rw [← h2y]; exact he.ne'
    have hsinh : Real.exp y - (Real.exp y)⁻¹ ≠ 0 := fun hz ↦ by
      have hmul := congrArg (fun t ↦ t * Real.exp y) hz
      simp only [sub_mul, inv_mul_cancel₀ hexp_pos.ne', zero_mul] at hmul
      linarith [h2y, he, sq (Real.exp y), hmul]
    rw [h2y, Real.exp_neg]; field_simp [hsq_ne, hexp_pos.ne', hsinh]; ring
  have hexp_comb :
      Real.exp (-x) * Real.exp (-(2 * x) * g y) = Real.exp (-(x * (Real.tanh y)⁻¹)) := by
    rw [← Real.exp_add, ← hcoth]; congr 1; ring
  have hpow_comb :
      2 * g y * (1 + g y) * ((g y) ^ (ν / 2 - 1) * (1 + g y) ^ (-ν / 2 - 1)) =
        2 * Real.exp (-(ν * y)) := by
    have h1 : g y * (g y) ^ (ν / 2 - 1) = (g y) ^ (ν / 2) := by
      nth_rw 1 [← Real.rpow_one (g y)]; rw [← Real.rpow_add ht, add_sub_cancel]
    have h2 : (1 + g y) * (1 + g y) ^ (-ν / 2 - 1) = (1 + g y) ^ (-ν / 2) := by
      nth_rw 1 [← Real.rpow_one (1 + g y)]; rw [← Real.rpow_add (by linarith : 0 < 1 + g y)]
      congr 1; ring
    have h3 : (g y) ^ (ν / 2) * (1 + g y) ^ (-ν / 2) = Real.exp (-(ν * y)) := by
      rw [h1t_eq, Real.mul_rpow (Real.exp_pos _).le ht.le, ← mul_assoc,
        mul_comm ((g y) ^ (ν / 2)), mul_assoc, ← Real.rpow_add ht,
        show ν / 2 + -ν / 2 = 0 by ring, Real.rpow_zero, mul_one, ← Real.exp_mul]
      congr 1; ring
    calc 2 * g y * (1 + g y) * ((g y) ^ (ν / 2 - 1) * (1 + g y) ^ (-ν / 2 - 1))
        = 2 * ((g y * (g y) ^ (ν / 2 - 1)) * ((1 + g y) * (1 + g y) ^ (-ν / 2 - 1))) := by ring
      _ = 2 * Real.exp (-(ν * y)) := by rw [h1, h2, h3]
  dsimp only [smul_eq_mul]; rw [habs_g']
  calc 2 * Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y))
      = Real.exp (-(x * (Real.tanh y)⁻¹)) * (2 * Real.exp (-(ν * y))) := by
        rw [neg_add, Real.exp_add]; ring
    _ = (Real.exp (-x) * Real.exp (-(2 * x) * g y)) *
          (2 * g y * (1 + g y) * ((g y) ^ (ν / 2 - 1) * (1 + g y) ^ (-ν / 2 - 1))) := by
        rw [hexp_comb, hpow_comb]
    _ = 2 * g y * (1 + g y) *
          (Real.exp (-x) * (Real.exp (-(2 * x) * g y) * (g y) ^ (ν / 2 - 1) *
            (1 + g y) ^ (-ν / 2 - 1))) := by ring

/-- Repaired Eq. (1.4) (``) for $\nu > 0, x > 0$ (including the factor $\frac{1}{\pi}$
omitted in `arXiv:2109.00529v1`):
$k_\nu(-x) = \frac{1}{\pi} \mathrm{e}^{-x} \Gamma(\frac{\nu}{2}) \sin(\frac{\pi\nu}{2})
U(\frac{\nu}{2}, 0, 2x)$. -/
theorem batemanK_neg_eq_kummerU {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    batemanK ν (-x) =
      (1 / Real.pi) * Real.exp (-x) * Real.Gamma (ν / 2) * Real.sin (Real.pi * ν / 2) *
        (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re := by
  rw [batemanK_neg_eq_sin_mul_integral_Ioi hν hx]
  have h := integral_exp_coth_eq_gamma_mul_kummerU hν x
  have hdiv : (∫ y in Ioi (0 : ℝ), Real.exp (-(x * (Real.tanh y)⁻¹ + ν * y))) =
      (1 / 2 : ℝ) * (Real.exp (-x) * Real.Gamma (ν / 2) *
        (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re) := by linarith only [h]
  rw [hdiv]; ring

/-- Case-1 erratum disproof of printed Eq. (1.4) (``) without the factor
$\frac{1}{\pi}$: for every $\nu > 0$ and $x > 0$ with $\sin(\pi\nu/2) \ne 0$, the printed
right-hand side differs from $k_\nu(-x)$. -/
theorem batemanK_neg_ne_printed_kummerU_without_inv_pi {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hsin : Real.sin (Real.pi * ν / 2) ≠ 0) :
    batemanK ν (-x) ≠
      Real.exp (-x) * Real.Gamma (ν / 2) * Real.sin (Real.pi * ν / 2) *
        (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re := by
  rw [batemanK_neg_eq_kummerU hν hx]
  set R : ℝ := Real.exp (-x) * Real.Gamma (ν / 2) * Real.sin (Real.pi * ν / 2) *
    (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re
  have hU_pos : 0 < (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re := by
    simpa only [Complex.ofReal_zero] using
      Complex.kummerU_ofReal_re_pos (half_pos hν) 0 (by positivity : 0 < 2 * x)
  have hR_ne : R ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne'
    (Real.Gamma_pos_of_pos (half_pos hν)).ne') hsin) hU_pos.ne'
  have hpi_gt_one : 1 < Real.pi := by
    have h1 : (1 : ℝ) ≤ Real.pi / 2 := by
      simpa only [Real.sin_pi_div_two] using Real.sin_le (half_pos Real.pi_pos).le
    linarith
  have hinv_ne : (1 / Real.pi : ℝ) ≠ 1 := by
    rw [one_div]; exact (inv_lt_one_of_one_lt₀ hpi_gt_one).ne
  intro hEq
  exact hinv_ne (mul_right_cancel₀ hR_ne (by rw [one_mul]; simpa [R, mul_assoc] using hEq))

/-- Concrete non-vacuity witness at $\nu = 1, x = 1$ for
`batemanK_neg_ne_printed_kummerU_without_inv_pi`. -/
theorem batemanK_neg_ne_printed_kummerU_witness :
    batemanK 1 (-1) ≠
      Real.exp (-1) * Real.Gamma (1 / 2) * Real.sin (Real.pi * 1 / 2) *
        (Complex.kummerU ((1 / 2 : ℝ) : ℂ) 0 ((2 * 1 : ℝ) : ℂ)).re :=
  batemanK_neg_ne_printed_kummerU_without_inv_pi zero_lt_one zero_lt_one
    (by rw [mul_one, Real.sin_pi_div_two]; exact one_ne_zero)

/-- Leading fixed-order asymptotic equivalence for $k_\nu(-x)$ as $x \to +\infty$
(leading order of Eq. 1.5b, ``, valid for all $\nu > 0$ with $\sin(\pi\nu/2) \ne 0$). -/
theorem tendsto_batemanK_neg_fixed_order_div {ν : ℝ} (hν : 0 < ν)
    (hsin : Real.sin (Real.pi * ν / 2) ≠ 0) :
    Tendsto
      (fun x : ℝ ↦
        batemanK ν (-x) /
          ((1 / Real.pi) * (2 * x) ^ (-ν / 2) * Real.exp (-x) * Real.Gamma (ν / 2) *
            Real.sin (Real.pi * ν / 2)))
      atTop (𝓝 1) := by
  have hlim_c :
      Tendsto (fun x : ℝ ↦ ((2 * x : ℝ) : ℂ) ^ ((ν / 2 : ℝ) : ℂ) *
          Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)) atTop (𝓝 1) :=
    (Complex.tendsto_cpow_mul_kummerU_ofReal_atTop (a := ((ν / 2 : ℝ) : ℂ))
      (by simpa using half_pos hν) 0).comp (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  have hlim_re :
      Tendsto (fun x : ℝ ↦ (((2 * x : ℝ) : ℂ) ^ ((ν / 2 : ℝ) : ℂ) *
          Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto 1).comp hlim_c
  refine hlim_re.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  have h2x : 0 < 2 * x := by positivity
  have hpow : (2 * x) ^ (-ν / 2) = ((2 * x) ^ (ν / 2))⁻¹ := by rw [neg_div, Real.rpow_neg h2x.le]
  have hden : (1 / Real.pi) * ((2 * x) ^ (ν / 2))⁻¹ * Real.exp (-x) * Real.Gamma (ν / 2) *
      Real.sin (Real.pi * ν / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_pos one_pos Real.pi_pos).ne'
      (inv_ne_zero (Real.rpow_pos_of_pos h2x _).ne')) (Real.exp_pos _).ne')
      (Real.Gamma_pos_of_pos (half_pos hν)).ne') hsin
  rw [batemanK_neg_eq_kummerU hν hx, ← Complex.ofReal_cpow h2x.le, Complex.re_ofReal_mul, hpow,
    eq_div_iff hden]
  have hmul : (2 * x) ^ (ν / 2) * ((2 * x) ^ (ν / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h2x _).ne'
  linear_combination (1 / Real.pi) * Real.exp (-x) * Real.Gamma (ν / 2) *
    Real.sin (Real.pi * ν / 2) * (Complex.kummerU ((ν / 2 : ℝ) : ℂ) 0 ((2 * x : ℝ) : ℂ)).re * hmul

end Papers.arxiv_2109_00529

end
