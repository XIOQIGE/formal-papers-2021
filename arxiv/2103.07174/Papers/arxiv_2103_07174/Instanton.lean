module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.MountainPassGeometry
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Yamabe.Bubble.Cutoff
import TauCeti.Analysis.PDE.Yamabe.Bubble.SobolevQuotient
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Cutoff Talenti Instanton Asymptotics and Mountain-Pass Upper Bound

Constructs the smooth radial cutoff $\varphi \in C_c^\infty(B_2(0))$, the cutoff Talenti instanton
$u_\varepsilon = \varphi U_\varepsilon \in H_r^1(\mathbb{R}^3)$, and the $L^2$-normalized family
$v_\varepsilon = c u_\varepsilon / \|u_\varepsilon\|_2 \in S_r(c)$, establishes the asymptotic
estimates (Eq. (3.4)), and proves the strict mountain-pass energy upper bound
$\gamma_c \le \gamma_{c,r} < \gamma^*_c$ (Lemma 3.6, Steps 1–3).

## Main declarations

* `instantonCutoff`, `cutoffInstanton`, `normalizedInstanton`: smooth radial cutoff $\varphi$,
  cutoff instanton $u_\varepsilon \in H_r^1(\mathbb{R}^3)$, and mass-normalized instanton
  $v_\varepsilon \in S_r(c)$.
* `talentiInstanton_eq_bubble`, `cutoffInstanton_gradNormSq_asymptotic`,
  `cutoffInstanton_l6_asymptotic`, `cutoffInstanton_l2NormSq_bounds`,
  `cutoffInstanton_lpIntegral_bounds`, `cutoffInstanton_lpIntegral_asymptotic`:
  instanton norm asymptotics (Eq. (3.4)).
* `truncFiberPsi`, `truncFiberPsiMaxTime`, `truncFiberPsi_max_spec`,
  `truncFiberPsi_normalizedInstanton_le`: truncated fiber functional $\Psi_v$ and Step 1
  asymptotic upper bound (Eqs. (3.5)–(3.7)).
* `fiberMaxTime_normalizedInstanton_bounds`,
  `exists_normalizedInstanton_fiberEnergyPhi_lt_gammaStar`: Step 2 fiber maximizer scaling
  (Eq. (3.8)) and sub-threshold fiber maximum $\Phi_{v_\varepsilon}(s_1) < \gamma^*_c$.
* `mountainPassLevel_le_radialMountainPassLevel`, `radialMountainPassLevel_lt_gammaStar`,
  `lemma_m_p_l_upbdd`: Step 3 strict mountain-pass upper bounds $\gamma_{c,r} < \gamma^*_c$ and
  $\gamma_c < \gamma^*_c$ (Lemma 3.6).

## Source correspondence

Corresponds to Section 3, Lemma 3.6 and Eqs. (3.4)–(3.9).

## Formalization notes

* `main.tex:397, 498` (Lemma 3.6): omits standing hypothesis $c > 0$ and prints
  lowercase $s$ in $(4as + b^2 S^4)^{3/2}$ for $S$; lines 408–410, 457, 466–467 contain minor
  display typos in intermediate instanton and fiber-derivative displays that do not affect the
  strict inequality $\Phi_{v_\varepsilon}(s_1) < \gamma^*_c$.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Radial smooth cutoff and cutoff Talenti instanton -/

section CutoffAndInstanton

/-- Smooth radial cutoff $\varphi(x) = \chi((3 - \|x\|^2) / 2)$ equal to $1$ on $B_1(0)$ and
compactly supported in $B_2(0)$. -/
def instantonCutoff (x : R3) : ℝ := Real.smoothTransition ((3 - ‖x‖ ^ 2) / 2)

theorem instantonCutoff_def (x : R3) :
    instantonCutoff x = Real.smoothTransition ((3 - ‖x‖ ^ 2) / 2) := by rfl

/-- Smoothness ($C^\infty$) of `instantonCutoff`. -/
theorem contDiff_instantonCutoff {n : ℕ∞} : ContDiff ℝ n instantonCutoff := by
  rw [show instantonCutoff = fun x : R3 ↦ Real.smoothTransition ((3 - ‖x‖ ^ 2) / 2) from
    funext instantonCutoff_def]
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2)

theorem instantonCutoff_nonneg (x : R3) : 0 ≤ instantonCutoff x := by
  rw [instantonCutoff_def]; exact Real.smoothTransition.nonneg _

theorem instantonCutoff_le_one (x : R3) : instantonCutoff x ≤ 1 := by
  rw [instantonCutoff_def]; exact Real.smoothTransition.le_one _

theorem abs_instantonCutoff_le_one (x : R3) : |instantonCutoff x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [instantonCutoff_nonneg x], instantonCutoff_le_one x⟩

theorem instantonCutoff_eq_one_of_mem_ball {x : R3} (hx : x ∈ ball (0 : R3) 1) :
    instantonCutoff x = 1 := by
  rw [mem_ball_zero_iff] at hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  rw [instantonCutoff_def]; exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma instantonCutoff_eq_zero_of_ge {x : R3} (hx : (7 / 4 : ℝ) ≤ ‖x‖) :
    instantonCutoff x = 0 := by
  have hsq : (49 / 16 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  rw [instantonCutoff_def]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The topological support of `instantonCutoff` is contained in $B_2(0)$. -/
theorem tsupport_instantonCutoff_subset : tsupport instantonCutoff ⊆ ball (0 : R3) 2 := by
  have hsub : Function.support instantonCutoff ⊆ closedBall (0 : R3) (7 / 4) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hnot
    exact hx (instantonCutoff_eq_zero_of_ge (le_of_not_ge hnot))
  exact (closure_minimal hsub isClosed_closedBall).trans
    (closedBall_subset_ball (by norm_num : (7 / 4 : ℝ) < 2))

/-- Compact support of `instantonCutoff`. -/
theorem hasCompactSupport_instantonCutoff : HasCompactSupport instantonCutoff :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2) fun _ hx ↦
    ball_subset_closedBall (tsupport_instantonCutoff_subset (subset_tsupport _ hx))

/-- Orthogonal $O(3)$-invariance of `instantonCutoff`. -/
theorem instantonCutoff_radial (Q : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    instantonCutoff (Q x) = instantonCutoff x := by
  rw [instantonCutoff_def, instantonCutoff_def, Q.norm_map]

/-- Exact proportionality between `talentiInstanton eps` and `TauCeti.Yamabe.bubble eps 0` on
$\mathbb{R}^3$ for $\varepsilon > 0$. -/
theorem talentiInstanton_eq_bubble {eps : ℝ} (heps : 0 < eps) (x : R3) :
    talentiInstanton eps x =
      (talentiInstantonConst / √2) * TauCeti.Yamabe.bubble eps (0 : R3) x := by
  rw [talentiInstanton_formula heps, TauCeti.Yamabe.bubble_apply]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, sub_zero,
    show ((3 : ℝ) - 2) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [h2]

/-- Smoothness of the pointwise product $\varphi U_\varepsilon$ for $\varepsilon > 0$. -/
theorem contDiff_cutoff_mul_instanton {eps : ℝ} (heps : 0 < eps) {n : ℕ∞} :
    ContDiff ℝ n (fun x : R3 ↦ instantonCutoff x * talentiInstanton eps x) := by
  rw [show (fun x : R3 ↦ instantonCutoff x * talentiInstanton eps x) =
      fun x : R3 ↦ instantonCutoff x *
        ((talentiInstantonConst / √2) * TauCeti.Yamabe.bubble eps (0 : R3) x) from
    funext fun x ↦ congrArg (instantonCutoff x * ·) (talentiInstanton_eq_bubble heps x)]
  exact contDiff_instantonCutoff.mul
    (contDiff_const.mul (TauCeti.Yamabe.contDiff_bubble eps (0 : R3)))

/-- Compact support of the pointwise product $\varphi U_\varepsilon$. -/
theorem hasCompactSupport_cutoff_mul_instanton (eps : ℝ) :
    HasCompactSupport (fun x : R3 ↦ instantonCutoff x * talentiInstanton eps x) :=
  hasCompactSupport_instantonCutoff.mul_right

/-- Cutoff Talenti instanton $u_\varepsilon = \varphi U_\varepsilon \in H^1(\mathbb{R}^3)$ for
$\varepsilon > 0$ (and $0$ for $\varepsilon \le 0$). -/
def cutoffInstanton (eps : ℝ) : H1R3 :=
  if heps : 0 < eps then
    h1R3EquivW1p.symm (TauCeti.w1pOfC1Compact (contDiff_cutoff_mul_instanton heps (n := 1))
      (hasCompactSupport_cutoff_mul_instanton eps))
  else 0

theorem cutoffInstanton_of_pos {eps : ℝ} (heps : 0 < eps) :
    cutoffInstanton eps = h1R3EquivW1p.symm
      (TauCeti.w1pOfC1Compact (contDiff_cutoff_mul_instanton heps (n := 1))
        (hasCompactSupport_cutoff_mul_instanton eps)) := by
  simp [cutoffInstanton, heps]

theorem cutoffInstanton_of_nonpos {eps : ℝ} (heps : eps ≤ 0) : cutoffInstanton eps = 0 := by
  simp [cutoffInstanton, not_lt.mpr heps]

private lemma cutoffInstanton_value_ae {eps : ℝ} (heps : 0 < eps) :
    (TauCeti.W1p.value (cutoffInstanton eps).1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ instantonCutoff x * talentiInstanton eps x := by
  rw [cutoffInstanton_of_pos heps, h1R3EquivW1p_symm_coe]
  exact TauCeti.w1pOfC1Compact_value_ae _ _

private lemma cutoffInstanton_gradient_ae {eps : ℝ} (heps : 0 < eps) :
    (TauCeti.W1p.gradient (cutoffInstanton eps).1 : R3 → R3) =ᵐ[volume]
      ∇ (fun x ↦ instantonCutoff x * talentiInstanton eps x) := by
  rw [cutoffInstanton_of_pos heps, h1R3EquivW1p_symm_coe]
  exact TauCeti.w1pOfC1Compact_gradient_ae _ _

/-- Radiality of the cutoff instanton $u_\varepsilon \in H_r^1(\mathbb{R}^3)$. -/
theorem cutoffInstanton_mem_radialSubmodule (eps : ℝ) :
    cutoffInstanton eps ∈ radialSubmodule := by
  by_cases heps : 0 < eps
  · rw [mem_radialSubmodule_iff, cutoffInstanton_of_pos heps, h1R3EquivW1p_symm_coe]
    exact TauCeti.isRadialW1p_w1pOfC1Compact _ _ fun Q x ↦ by
      rw [instantonCutoff_radial Q x, talentiInstanton_radial eps Q x]
  · rw [cutoffInstanton_of_nonpos (le_of_not_gt heps)]; exact radialSubmodule.zero_mem

private lemma l2NormSq_cutoffInstanton_eq_integral {eps : ℝ} (heps : 0 < eps) :
    l2NormSq (cutoffInstanton eps) =
      ∫ x : R3, (instantonCutoff x * talentiInstanton eps x) ^ 2 := by
  rw [l2NormSq_eq_integral]
  exact integral_congr_ae ((cutoffInstanton_value_ae heps).mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma gradNormSq_cutoffInstanton_eq_integral {eps : ℝ} (heps : 0 < eps) :
    gradNormSq (cutoffInstanton eps) =
      ∫ x : R3, ‖fderiv ℝ (fun y ↦ instantonCutoff y * talentiInstanton eps y) x‖ ^ 2 := by
  rw [gradNormSq_eq_integral]
  refine integral_congr_ae ((cutoffInstanton_gradient_ae heps).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, TauCeti.norm_gradient_eq_norm_fderiv]

private lemma lpIntegral_cutoffInstanton_eq_integral (p : ℝ) {eps : ℝ} (heps : 0 < eps) :
    lpIntegral p (cutoffInstanton eps) =
      ∫ x : R3, |instantonCutoff x * talentiInstanton eps x| ^ p := by
  rw [lpIntegral_def]
  exact integral_congr_ae ((cutoffInstanton_value_ae heps).mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma integrable_cutoffInstanton_sq {eps : ℝ} (heps : 0 < eps) :
    Integrable (fun x : R3 ↦ (instantonCutoff x * talentiInstanton eps x) ^ 2) volume := by
  have hcont : Continuous (fun x : R3 ↦ (instantonCutoff x * talentiInstanton eps x) ^ 2) :=
    (contDiff_cutoff_mul_instanton heps (n := 1)).continuous.pow 2
  have hsupp : HasCompactSupport (fun x : R3 ↦ (instantonCutoff x * talentiInstanton eps x) ^ 2) :=
    (hasCompactSupport_cutoff_mul_instanton eps).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma ball_unit_measureReal_pos : 0 < volume.real (ball (0 : R3) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : R3) one_pos).ne' measure_ball_lt_top.ne

private lemma l2NormSq_cutoffInstanton_lower_all {eps : ℝ} (heps : 0 < eps) :
    volume.real (ball (0 : R3) 1) * (talentiInstantonConst ^ 2 * eps / (eps ^ 2 + 1)) ≤
      l2NormSq (cutoffInstanton eps) := by
  rw [l2NormSq_cutoffInstanton_eq_integral heps]
  have hle_ball : ∀ x ∈ ball (0 : R3) 1,
      talentiInstantonConst ^ 2 * eps / (eps ^ 2 + 1) ≤
        (instantonCutoff x * talentiInstanton eps x) ^ 2 := fun x hx ↦ by
    rw [instantonCutoff_eq_one_of_mem_ball hx, one_mul, talentiInstanton_formula heps, div_pow,
      mul_pow, Real.sq_sqrt heps.le, Real.sq_sqrt (by positivity)]
    rw [mem_ball_zero_iff] at hx
    have hnx : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hint := integrable_cutoffInstanton_sq heps
  have hset := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
    measurableSet_ball hle_ball
  rw [setIntegral_const, smul_eq_mul] at hset
  exact hset.trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _))

/-- Strict positivity $\|u_\varepsilon\|_2^2 > 0$ for $\varepsilon > 0$. -/
theorem l2NormSq_cutoffInstanton_pos {eps : ℝ} (heps : 0 < eps) :
    0 < l2NormSq (cutoffInstanton eps) :=
  lt_of_lt_of_le (mul_pos ball_unit_measureReal_pos (by
    have hC := talentiInstantonConst_pos; positivity))
    (l2NormSq_cutoffInstanton_lower_all heps)

/-- Mass-normalized cutoff instanton $v_\varepsilon = \frac{c}{\|u_\varepsilon\|_2} u_\varepsilon$
on $H^1(\mathbb{R}^3)$. -/
def normalizedInstanton (c eps : ℝ) : H1R3 :=
  (c / √(l2NormSq (cutoffInstanton eps))) • cutoffInstanton eps

theorem normalizedInstanton_def (c eps : ℝ) :
    normalizedInstanton c eps =
      (c / √(l2NormSq (cutoffInstanton eps))) • cutoffInstanton eps := by rfl

/-- Membership $v_\varepsilon \in S_r(c) = S(c) \cap H_r^1(\mathbb{R}^3)$ for $\varepsilon > 0$. -/
theorem normalizedInstanton_mem_radialMassSphere (c : ℝ) {eps : ℝ} (heps : 0 < eps) :
    normalizedInstanton c eps ∈ radialMassSphere c := by
  have hl2 := l2NormSq_cutoffInstanton_pos heps
  rw [radialMassSphere_def, mem_inter_iff, SetLike.mem_coe, mem_massSphereS_iff_l2NormSq,
    normalizedInstanton_def, l2NormSq_smul, div_pow, Real.sq_sqrt hl2.le,
    div_mul_cancel₀ _ hl2.ne']
  exact ⟨rfl, radialSubmodule.smul_mem _ (cutoffInstanton_mem_radialSubmodule eps)⟩

theorem normalizedInstanton_mem_massSphereS (c : ℝ) {eps : ℝ} (heps : 0 < eps) :
    normalizedInstanton c eps ∈ massSphereS c :=
  (mem_radialMassSphere_iff.mp (normalizedInstanton_mem_radialMassSphere c heps)).1

/-! ### Instanton norm asymptotics (Eq. (3.4)) -/

private lemma finrank_r3_gt_two : 2 < Module.finrank ℝ R3 := by simp

/-- Gradient $L^2$ asymptotic $\|\nabla u_\varepsilon\|_2^2 = S + O(\varepsilon)$ for
$\varepsilon \in (0, 1]$ (Eq. (3.4)). -/
theorem cutoffInstanton_gradNormSq_asymptotic :
    ∃ C₁ > 0, ∀ eps ∈ Ioc (0 : ℝ) 1,
      |gradNormSq (cutoffInstanton eps) - sobolevBestConstS| ≤ C₁ * eps := by
  set κ : ℝ := talentiInstantonConst / √2
  have hκ_pos : 0 < κ := div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr two_pos)
  set K_grad : ℝ := ∫ x : R3, (12 * ‖fderiv ℝ (TauCeti.Yamabe.bubble 1 (0 : R3)) x‖ ^ 2 +
    2 * ‖fderiv ℝ instantonCutoff x‖ ^ 2 * TauCeti.Yamabe.bubble 1 (0 : R3) x ^ 2)
  refine ⟨max 1 (2 * κ ^ 2 * |K_grad|), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro eps heps
  have he0 : 0 < eps := heps.1
  have hf_cut : ∀ y : R3, instantonCutoff y * talentiInstanton eps y =
      κ * (instantonCutoff y * TauCeti.Yamabe.bubble eps (0 : R3) y) := fun y ↦ by
    rw [talentiInstanton_eq_bubble he0 y]; dsimp only [κ]; ring
  have hgrad_cut : gradNormSq (cutoffInstanton eps) =
      κ ^ 2 * ∫ x : R3,
        ‖fderiv ℝ (fun y ↦ instantonCutoff y * TauCeti.Yamabe.bubble eps (0 : R3) y) x‖ ^ 2 := by
    rw [gradNormSq_cutoffInstanton_eq_integral he0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hdiff : DifferentiableAt ℝ
        (fun y : R3 ↦ instantonCutoff y * TauCeti.Yamabe.bubble eps (0 : R3) y) x :=
      (contDiff_instantonCutoff (n := 1).differentiable_one x).mul
        ((TauCeti.Yamabe.contDiff_bubble (m := 1) eps (0 : R3)).differentiable_one x)
    rw [show (fun y ↦ instantonCutoff y * talentiInstanton eps y) =
        fun y ↦ κ * (instantonCutoff y * TauCeti.Yamabe.bubble eps (0 : R3) y) from funext hf_cut,
      fderiv_const_mul hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hbubble_indep : ∫ x : R3, ‖fderiv ℝ (TauCeti.Yamabe.bubble eps (0 : R3)) x‖ ^ 2 =
      ∫ x : R3, ‖fderiv ℝ (TauCeti.Yamabe.bubble 1 (0 : R3)) x‖ ^ 2 := by
    have h1 :=
      TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
        (E := R3) finrank_r3_gt_two he0 (0 : R3)
    have h2 :=
      TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
        (E := R3) finrank_r3_gt_two one_pos (0 : R3)
    exact mul_left_cancel₀
      (TauCeti.Yamabe.conformalCoefficient_pos finrank_r3_gt_two).ne' (h1.trans h2.symm)
  have hS_eq : sobolevBestConstS =
      κ ^ 2 * ∫ x : R3, ‖fderiv ℝ (TauCeti.Yamabe.bubble eps (0 : R3)) x‖ ^ 2 := by
    rw [hbubble_indep, ← talentiInstanton_one_grad_integral, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hdiff1 : DifferentiableAt ℝ (TauCeti.Yamabe.bubble 1 (0 : R3)) x :=
      (TauCeti.Yamabe.contDiff_bubble (m := 1) (1 : ℝ) (0 : R3)).differentiable_one x
    rw [show talentiInstanton 1 = fun y : R3 ↦ κ * TauCeti.Yamabe.bubble 1 (0 : R3) y from
        funext (talentiInstanton_eq_bubble one_pos),
      fderiv_const_mul hdiff1, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hbd := TauCeti.Yamabe.abs_integral_norm_fderiv_cutoff_bubble_sq_sub_le
    finrank_r3_gt_two (contDiff_instantonCutoff (n := 1)) hasCompactSupport_instantonCutoff
    abs_instantonCutoff_le_one one_pos (fun x hx ↦ instantonCutoff_eq_one_of_mem_ball hx) he0
  have hbd' : |(∫ x : R3, ‖fderiv ℝ (fun y ↦ instantonCutoff y *
        TauCeti.Yamabe.bubble eps (0 : R3) y) x‖ ^ 2) -
      ∫ x : R3, ‖fderiv ℝ (TauCeti.Yamabe.bubble eps (0 : R3)) x‖ ^ 2| ≤
      2 * eps * K_grad := by
    simpa only [finrank_euclideanSpace_fin, show 3 - 2 = 1 by rfl, pow_one, div_one] using hbd
  rw [hgrad_cut, hS_eq, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hκ_pos)]
  calc κ ^ 2 * |(∫ x : R3, ‖fderiv ℝ (fun y ↦ instantonCutoff y *
          TauCeti.Yamabe.bubble eps (0 : R3) y) x‖ ^ 2) -
        ∫ x : R3, ‖fderiv ℝ (TauCeti.Yamabe.bubble eps (0 : R3)) x‖ ^ 2|
      ≤ κ ^ 2 * (2 * eps * K_grad) := mul_le_mul_of_nonneg_left hbd' (sq_nonneg κ)
    _ ≤ κ ^ 2 * (2 * eps * |K_grad|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self K_grad) (by positivity)) (sq_nonneg κ)
    _ = (2 * κ ^ 2 * |K_grad|) * eps := by ring
    _ ≤ max 1 (2 * κ ^ 2 * |K_grad|) * eps := mul_le_mul_of_nonneg_right (le_max_right _ _) he0.le

/-- Critical $L^6$ asymptotic $\|u_\varepsilon\|_6^6 = 1 + O(\varepsilon^3)$ for
$\varepsilon \in (0, 1]$ (Eq. (3.4)). -/
theorem cutoffInstanton_l6_asymptotic :
    ∃ C₂ > 0, ∀ eps ∈ Ioc (0 : ℝ) 1,
      |lpIntegral 6 (cutoffInstanton eps) - 1| ≤ C₂ * eps ^ 3 := by
  set κ : ℝ := talentiInstantonConst / √2
  have hκ_pos : 0 < κ := div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr two_pos)
  have hcrit3 : TauCeti.Yamabe.criticalExponent (Module.finrank ℝ R3) = 6 := by
    rw [TauCeti.Yamabe.criticalExponent_def, finrank_euclideanSpace_fin]; norm_num
  have hκ6_vol : κ ^ 6 * TauCeti.roundSphereVolume (Module.finrank ℝ R3) = 1 := by
    rw [← TauCeti.Yamabe.integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (E := R3)
      (by simp) (by simp) one_pos (0 : R3), hcrit3, ← integral_const_mul]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
      talentiInstanton_one_l6_integral
    rw [talentiInstanton_eq_bubble one_pos x,
      show (talentiInstantonConst / √2) = κ by rfl, abs_mul, abs_of_pos hκ_pos,
      abs_of_pos (TauCeti.Yamabe.bubble_pos one_pos (0 : R3) x),
      Real.mul_rpow hκ_pos.le (TauCeti.Yamabe.bubble_pos one_pos (0 : R3) x).le,
      show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast κ 6, Real.rpow_natCast]
  refine ⟨8, by norm_num, fun eps heps ↦ ?_⟩
  have he0 : 0 < eps := heps.1
  have hlp6 : lpIntegral 6 (cutoffInstanton eps) =
      κ ^ 6 * ∫ x : R3,
        |instantonCutoff x * TauCeti.Yamabe.bubble eps (0 : R3) x| ^
          TauCeti.Yamabe.criticalExponent (Module.finrank ℝ R3) := by
    rw [lpIntegral_cutoffInstanton_eq_integral 6 he0, hcrit3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [talentiInstanton_eq_bubble he0 x,
      show instantonCutoff x * ((talentiInstantonConst / √2) *
          TauCeti.Yamabe.bubble eps (0 : R3) x) =
        κ * (instantonCutoff x * TauCeti.Yamabe.bubble eps (0 : R3) x) by dsimp only [κ]; ring,
      abs_mul, abs_of_pos hκ_pos, Real.mul_rpow hκ_pos.le (abs_nonneg _),
      show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast κ 6, Real.rpow_natCast]
  have hbd :=
    TauCeti.Yamabe.abs_integral_cutoff_bubble_rpow_criticalExponent_sub_roundSphereVolume_le
      finrank_r3_gt_two (contDiff_instantonCutoff (n := 0)).continuous.measurable
      abs_instantonCutoff_le_one one_pos (fun x hx ↦ instantonCutoff_eq_one_of_mem_ball hx) he0
  have hsub_eq : lpIntegral 6 (cutoffInstanton eps) - 1 =
      κ ^ 6 * ((∫ x : R3, |instantonCutoff x * TauCeti.Yamabe.bubble eps (0 : R3) x| ^
          TauCeti.Yamabe.criticalExponent (Module.finrank ℝ R3)) -
        TauCeti.roundSphereVolume (Module.finrank ℝ R3)) := by
    rw [hlp6, mul_sub, hκ6_vol]
  rw [hsub_eq, abs_mul, abs_of_pos (pow_pos hκ_pos 6)]
  calc κ ^ 6 * |(∫ x : R3, |instantonCutoff x * TauCeti.Yamabe.bubble eps (0 : R3) x| ^
          TauCeti.Yamabe.criticalExponent (Module.finrank ℝ R3)) -
        TauCeti.roundSphereVolume (Module.finrank ℝ R3)|
      ≤ κ ^ 6 * ((2 * eps / 1) ^ Module.finrank ℝ R3 *
          TauCeti.roundSphereVolume (Module.finrank ℝ R3)) :=
        mul_le_mul_of_nonneg_left hbd (pow_nonneg hκ_pos.le 6)
    _ = (2 * eps) ^ 3 * (κ ^ 6 * TauCeti.roundSphereVolume (Module.finrank ℝ R3)) := by
        simp only [finrank_euclideanSpace_fin, div_one]; ring
    _ = 8 * eps ^ 3 := by rw [hκ6_vol]; ring

/-- Two-sided $\Theta(\varepsilon)$ bounds on $\|u_\varepsilon\|_2^2$ for
$\varepsilon \in (0, 1]$ (Eq. (3.4)). -/
theorem cutoffInstanton_l2NormSq_bounds :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ eps ∈ Ioc (0 : ℝ) 1,
        c_lo * eps ≤ l2NormSq (cutoffInstanton eps) ∧
          l2NormSq (cutoffInstanton eps) ≤ c_hi * eps := by
  set c_lo : ℝ := volume.real (ball (0 : R3) 1) * talentiInstantonConst ^ 2 / 2
  have hc_lo_pos : 0 < c_lo :=
    div_pos (mul_pos ball_unit_measureReal_pos (sq_pos_of_pos talentiInstantonConst_pos)) two_pos
  have hint_rpow : IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-2 : ℝ)) (ball (0 : R3) 2) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by simp; norm_num)
  set I_rpow : ℝ := ∫ x in ball (0 : R3) 2, ‖x‖ ^ (-2 : ℝ)
  set c_hi : ℝ := max c_lo (talentiInstantonConst ^ 2 * I_rpow)
  refine ⟨c_lo, c_hi, hc_lo_pos, le_max_left _ _, fun eps heps ↦ ?_⟩
  have he0 : 0 < eps := heps.1
  have he1 : eps ≤ 1 := heps.2
  refine ⟨?_, ?_⟩
  · have hlow := l2NormSq_cutoffInstanton_lower_all he0
    have hdiv : talentiInstantonConst ^ 2 * eps / 2 ≤
        talentiInstantonConst ^ 2 * eps / (eps ^ 2 + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    calc c_lo * eps = volume.real (ball (0 : R3) 1) * (talentiInstantonConst ^ 2 * eps / 2) := by
          dsimp only [c_lo]; ring
      _ ≤ volume.real (ball (0 : R3) 1) * (talentiInstantonConst ^ 2 * eps / (eps ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hdiv ball_unit_measureReal_pos.le
      _ ≤ l2NormSq (cutoffInstanton eps) := hlow
  · rw [l2NormSq_cutoffInstanton_eq_integral he0]
    have hsupp_eq : ∫ x : R3, (instantonCutoff x * talentiInstanton eps x) ^ 2 =
        ∫ x in ball (0 : R3) 2, (instantonCutoff x * talentiInstanton eps x) ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ ball (0 : R3) 2
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hx0 : instantonCutoff x = 0 := by
          by_contra hne; exact hx (tsupport_instantonCutoff_subset (subset_tsupport _ hne))
        rw [hx0, zero_mul, zero_pow two_ne_zero]
    rw [hsupp_eq]
    have hae_ne : ∀ᵐ x ∂(volume.restrict (ball (0 : R3) 2)), x ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hae_le : (fun x : R3 ↦ (instantonCutoff x * talentiInstanton eps x) ^ 2)
        ≤ᵐ[volume.restrict (ball (0 : R3) 2)]
        fun x : R3 ↦ (talentiInstantonConst ^ 2 * eps) * ‖x‖ ^ (-2 : ℝ) := by
      filter_upwards [hae_ne] with x hx_ne
      have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hcut_sq : instantonCutoff x ^ 2 ≤ 1 := by
        nlinarith [instantonCutoff_nonneg x, instantonCutoff_le_one x]
      calc (instantonCutoff x * talentiInstanton eps x) ^ 2
          = instantonCutoff x ^ 2 * talentiInstanton eps x ^ 2 := mul_pow _ _ 2
        _ ≤ 1 * talentiInstanton eps x ^ 2 := mul_le_mul_of_nonneg_right hcut_sq (sq_nonneg _)
        _ = talentiInstantonConst ^ 2 * eps / (eps ^ 2 + ‖x‖ ^ 2) := by
            rw [one_mul, talentiInstanton_formula he0, div_pow, mul_pow,
              Real.sq_sqrt he0.le, Real.sq_sqrt (by positivity)]
        _ ≤ talentiInstantonConst ^ 2 * eps / ‖x‖ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnx_pos)
              (by linarith [sq_nonneg eps])
        _ = (talentiInstantonConst ^ 2 * eps) * ‖x‖ ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg hnx_pos.le, Real.rpow_two]
    calc ∫ x in ball (0 : R3) 2, (instantonCutoff x * talentiInstanton eps x) ^ 2
        ≤ ∫ x in ball (0 : R3) 2, (talentiInstantonConst ^ 2 * eps) * ‖x‖ ^ (-2 : ℝ) :=
          integral_mono_ae (integrable_cutoffInstanton_sq he0).integrableOn
            (hint_rpow.const_mul _) hae_le
      _ = (talentiInstantonConst ^ 2 * I_rpow) * eps := by
          rw [integral_const_mul]; dsimp only [I_rpow]; ring
      _ ≤ c_hi * eps := mul_le_mul_of_nonneg_right (le_max_right _ _) he0.le

private lemma talentiInstanton_smul {eps : ℝ} (heps : 0 < eps) (y : R3) :
    talentiInstanton eps (eps • y) = eps ^ (-(1 / 2 : ℝ)) * talentiInstanton 1 y := by
  rw [talentiInstanton_formula heps, talentiInstanton_formula one_pos, norm_smul,
    Real.norm_of_nonneg heps.le, mul_pow,
    show eps ^ 2 + eps ^ 2 * ‖y‖ ^ 2 = eps ^ 2 * (1 ^ 2 + ‖y‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps.le, Real.sqrt_one, mul_one,
    Real.rpow_neg heps.le, ← Real.sqrt_eq_rpow]
  have he_ne : eps ≠ 0 := heps.ne'
  have hs_ne : √eps ≠ 0 := (Real.sqrt_pos.mpr heps).ne'
  have hd_ne : √(1 ^ 2 + ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [he_ne, hs_ne, hd_ne]; rw [Real.sq_sqrt heps.le]

private lemma integrable_talentiInstanton_one_rpow {p : ℝ} (hp3 : 3 < p) :
    Integrable (fun y : R3 ↦ |talentiInstanton 1 y| ^ p) volume := by
  have hbase : Integrable (fun y : R3 ↦ (1 ^ 2 + ‖y‖ ^ 2) ^ (-p / 2)) volume :=
    TauCeti.integrable_rpow_neg_sq_add_norm_sq volume one_ne_zero (by simpa using hp3)
  refine (hbase.const_mul (talentiInstantonConst ^ p)).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [talentiInstanton_formula one_pos, Real.sqrt_one, mul_one,
    abs_of_pos (div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr (by positivity))),
    Real.div_rpow talentiInstantonConst_pos.le (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  congr 2; ring

private lemma integral_talentiInstanton_rpow (p : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∫ x : R3, |talentiInstanton eps x| ^ p =
      eps ^ (3 - p / 2) * ∫ y : R3, |talentiInstanton 1 y| ^ p := by
  have hfn : (fun x : R3 ↦ |talentiInstanton eps x| ^ p) =
      fun x : R3 ↦ eps ^ (-p / 2) * |talentiInstanton 1 (eps⁻¹ • x)| ^ p := funext fun x ↦ by
    have hx : x = eps • (eps⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
    conv_lhs => rw [hx, talentiInstanton_smul heps]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps _),
      Real.mul_rpow (Real.rpow_pos_of_pos heps _).le (abs_nonneg _), ← Real.rpow_mul heps.le]
    congr 2; ring
  rw [hfn, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun y : R3 ↦ |talentiInstanton 1 y| ^ p) eps⁻¹,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast eps 3, ← Real.rpow_add heps]
  · congr 2; push_cast; ring
  · exact inv_nonneg.mpr heps.le

private lemma integrable_talentiInstanton_rpow {p eps : ℝ} (hp3 : 3 < p) (heps : 0 < eps) :
    Integrable (fun x : R3 ↦ |talentiInstanton eps x| ^ p) volume := by
  have h := ((integrable_talentiInstanton_one_rpow hp3).comp_smul
    (inv_ne_zero heps.ne')).const_mul (eps ^ (-p / 2))
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hx : x = eps • (eps⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ heps.ne', one_smul]
  conv_rhs => rw [hx, talentiInstanton_smul heps]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos heps _),
    Real.mul_rpow (Real.rpow_pos_of_pos heps _).le (abs_nonneg _), ← Real.rpow_mul heps.le]
  congr 2; ring

private lemma integrable_cutoffInstanton_rpow {p eps : ℝ} (hp0 : 0 < p) (heps : 0 < eps) :
    Integrable (fun x : R3 ↦ |instantonCutoff x * talentiInstanton eps x| ^ p) volume := by
  have hcont : Continuous (fun x : R3 ↦ |instantonCutoff x * talentiInstanton eps x| ^ p) :=
    ((contDiff_cutoff_mul_instanton heps (n := 1)).continuous.abs).rpow_const
      (fun _ ↦ Or.inr hp0.le)
  have hsupp : HasCompactSupport
      (fun x : R3 ↦ |instantonCutoff x * talentiInstanton eps x| ^ p) :=
    (hasCompactSupport_cutoff_mul_instanton eps).comp_left
      (g := fun t : ℝ ↦ |t| ^ p) (by rw [abs_zero, Real.zero_rpow hp0.ne'])
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Subcritical $L^p$ asymptotic
$\|u_\varepsilon\|_p^p = \varepsilon^{3 - p/2} (\|U_1\|_p^p + O(\varepsilon^{p - 3}))$ for
$p > 3$ and $\varepsilon > 0$ (Eq. (3.4)). -/
theorem cutoffInstanton_lpIntegral_asymptotic {p : ℝ} (hp3 : 3 < p) :
    ∃ C_err > 0, ∀ {eps : ℝ}, 0 < eps →
      |lpIntegral p (cutoffInstanton eps) -
        eps ^ (3 - p / 2) * ∫ y : R3, |talentiInstanton 1 y| ^ p| ≤
        C_err * eps ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hint1 := integrable_talentiInstanton_one_rpow hp3
  set K₃ : ℝ := ∫ y : R3, |talentiInstanton 1 y| ^ p
  refine ⟨max 1 (2 ^ (p / 2) * |K₃|), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro eps heps
  have hle_pt : ∀ x : R3,
      |instantonCutoff x * talentiInstanton eps x| ^ p ≤ |talentiInstanton eps x| ^ p :=
    fun x ↦ by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_one (abs_nonneg _) (abs_instantonCutoff_le_one x) hp0.le)
  have hint_cut := integrable_cutoffInstanton_rpow hp0 heps
  have hint_full := integrable_talentiInstanton_rpow hp3 heps
  have h2p_pos : 0 < (2 : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos two_pos _
  have hepsp_pos : 0 < eps ^ (p / 2) := Real.rpow_pos_of_pos heps _
  rw [lpIntegral_cutoffInstanton_eq_integral p heps, ← integral_talentiInstanton_rpow p heps,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (integral_mono hint_cut hint_full hle_pt)),
    ← integral_sub hint_full hint_cut]
  have hpt_diff : ∀ x : R3,
      |talentiInstanton eps x| ^ p - |instantonCutoff x * talentiInstanton eps x| ^ p ≤
        (2 ^ (p / 2) * eps ^ (p / 2)) * |talentiInstanton 1 x| ^ p := fun x ↦ by
    by_cases hx : x ∈ ball (0 : R3) 1
    · rw [instantonCutoff_eq_one_of_mem_ball hx, one_mul, sub_self]
      exact mul_nonneg (mul_nonneg h2p_pos.le hepsp_pos.le) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hx)
      have hsqrt_le : √((1 + ‖x‖ ^ 2) / 2) ≤ √(eps ^ 2 + ‖x‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg eps])
      have hinst_le : |talentiInstanton eps x| ≤ √2 * √eps * |talentiInstanton 1 x| := by
        rw [talentiInstanton_formula heps, talentiInstanton_formula one_pos, Real.sqrt_one, mul_one,
          abs_of_pos (div_pos (mul_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr heps))
            (Real.sqrt_pos.mpr (by positivity))),
          abs_of_pos (div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr (by positivity)))]
        refine (div_le_div_of_nonneg_left
          (mul_nonneg talentiInstantonConst_pos.le (Real.sqrt_nonneg eps))
          (Real.sqrt_pos.mpr (by positivity)) hsqrt_le).trans_eq ?_
        rw [Real.sqrt_div (by positivity)]
        have h2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hd_ne : √(1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [h2_ne, hd_ne]
      have hrpow_le := Real.rpow_le_rpow (abs_nonneg _) hinst_le hp0.le
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul heps.le, show (1 / 2 : ℝ) * p = p / 2 by ring] at hrpow_le
      exact (sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)).trans hrpow_le
  calc ∫ x : R3, (|talentiInstanton eps x| ^ p -
          |instantonCutoff x * talentiInstanton eps x| ^ p)
      ≤ ∫ x : R3, (2 ^ (p / 2) * eps ^ (p / 2)) * |talentiInstanton 1 x| ^ p :=
        integral_mono (hint_full.sub hint_cut) (hint1.const_mul _) hpt_diff
    _ = (2 ^ (p / 2) * K₃) * eps ^ (p / 2) := by
        rw [integral_const_mul]; dsimp only [K₃]; ring
    _ ≤ (2 ^ (p / 2) * |K₃|) * eps ^ (p / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self K₃) h2p_pos.le) hepsp_pos.le
    _ ≤ max 1 (2 ^ (p / 2) * |K₃|) * eps ^ (p / 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hepsp_pos.le

/-- Two-sided $\Theta(\varepsilon^{3 - p/2})$ bounds on $\|u_\varepsilon\|_p^p$ for $p > 3$ and
$\varepsilon \in (0, 1]$ (Eq. (3.4)). -/
theorem cutoffInstanton_lpIntegral_bounds {p : ℝ} (hp3 : 3 < p) :
    ∃ c₃ C₃ : ℝ, 0 < c₃ ∧ c₃ ≤ C₃ ∧
      ∀ eps ∈ Ioc (0 : ℝ) 1,
        c₃ * eps ^ (3 - p / 2) ≤ lpIntegral p (cutoffInstanton eps) ∧
          lpIntegral p (cutoffInstanton eps) ≤ C₃ * eps ^ (3 - p / 2) := by
  have hp0 : 0 < p := by linarith
  have hint1 := integrable_talentiInstanton_one_rpow hp3
  set c₃ : ℝ := ∫ y in ball (0 : R3) 1, |talentiInstanton 1 y| ^ p
  set C₃ : ℝ := ∫ y : R3, |talentiInstanton 1 y| ^ p
  have hc₃_pos : 0 < c₃ := by
    have hlow_ball : ∀ y ∈ ball (0 : R3) 1,
        (talentiInstantonConst / √2) ^ p ≤ |talentiInstanton 1 y| ^ p := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy
      have hny : 1 ^ 2 + ‖y‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg y]
      have ht1 : talentiInstantonConst / √2 ≤ |talentiInstanton 1 y| := by
        rw [talentiInstanton_formula one_pos, Real.sqrt_one, mul_one,
          abs_of_pos (div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr (by positivity)))]
        exact div_le_div_of_nonneg_left talentiInstantonConst_pos.le
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hny)
      exact Real.rpow_le_rpow
        (div_nonneg talentiInstantonConst_pos.le (Real.sqrt_nonneg 2)) ht1 hp0.le
    have hset := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint1.integrableOn
      measurableSet_ball hlow_ball
    rw [setIntegral_const, smul_eq_mul] at hset
    exact lt_of_lt_of_le (mul_pos ball_unit_measureReal_pos
      (Real.rpow_pos_of_pos (div_pos talentiInstantonConst_pos (Real.sqrt_pos.mpr two_pos)) _)) hset
  have hcC : c₃ ≤ C₃ :=
    setIntegral_le_integral hint1 (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨c₃, C₃, hc₃_pos, hcC, fun eps heps ↦ ?_⟩
  have he0 : 0 < eps := heps.1
  have he1 : eps ≤ 1 := heps.2
  rw [lpIntegral_cutoffInstanton_eq_integral p he0]
  refine ⟨?_, ?_⟩
  · let g : R3 → ℝ := (ball (0 : R3) 1).indicator fun y ↦ |talentiInstanton 1 y| ^ p
    have hg_int : Integrable g volume := hint1.integrableOn.integrable_indicator measurableSet_ball
    have hg_le : ∀ x : R3,
        eps ^ (-p / 2) * g (eps⁻¹ • x) ≤ |instantonCutoff x * talentiInstanton eps x| ^ p :=
      fun x ↦ by
        dsimp only [g]
        by_cases hx : eps⁻¹ • x ∈ ball (0 : R3) 1
        · rw [indicator_of_mem hx]
          have hxb1 : x ∈ ball (0 : R3) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he0.le),
              inv_mul_lt_iff₀ he0] at hx
            rw [mem_ball_zero_iff]; linarith
          rw [instantonCutoff_eq_one_of_mem_ball hxb1, one_mul]
          have hxeq : x = eps • (eps⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ he0.ne', one_smul]
          conv_rhs => rw [hxeq, talentiInstanton_smul he0]
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos he0 _),
            Real.mul_rpow (Real.rpow_pos_of_pos he0 _).le (abs_nonneg _), ← Real.rpow_mul he0.le]
          exact le_of_eq (by congr 2; ring)
        · rw [indicator_of_notMem hx, mul_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
    have hint_g_comp : Integrable (fun x : R3 ↦ eps ^ (-p / 2) * g (eps⁻¹ • x)) volume :=
      (hg_int.comp_smul (inv_ne_zero he0.ne')).const_mul _
    have hint_g_eq : ∫ x : R3, eps ^ (-p / 2) * g (eps⁻¹ • x) = c₃ * eps ^ (3 - p / 2) := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g eps⁻¹,
        finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
        show ∫ y : R3, g y = c₃ from integral_indicator measurableSet_ball]
      · calc eps ^ (-p / 2) * (eps ^ 3 * c₃)
            = c₃ * (eps ^ (-p / 2) * eps ^ (3 : ℝ)) := by
              rw [← Real.rpow_natCast eps 3, Nat.cast_ofNat]; ring
          _ = c₃ * eps ^ (3 - p / 2) := by rw [← Real.rpow_add he0]; congr 2; ring
      · exact inv_nonneg.mpr he0.le
    rw [← hint_g_eq]
    exact integral_mono hint_g_comp (integrable_cutoffInstanton_rpow hp0 he0) hg_le
  · have hle_pt : ∀ x : R3,
        |instantonCutoff x * talentiInstanton eps x| ^ p ≤ |talentiInstanton eps x| ^ p :=
      fun x ↦ by
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_le_one (abs_nonneg _) (abs_instantonCutoff_le_one x) hp0.le)
    calc ∫ x : R3, |instantonCutoff x * talentiInstanton eps x| ^ p
        ≤ ∫ x : R3, |talentiInstanton eps x| ^ p :=
          integral_mono (integrable_cutoffInstanton_rpow hp0 he0)
            (integrable_talentiInstanton_rpow hp3 he0) hle_pt
      _ = C₃ * eps ^ (3 - p / 2) := by
          rw [integral_talentiInstanton_rpow p he0]; dsimp only [C₃]; ring

end CutoffAndInstanton

/-! ### Steps 1–3 of Lemma 3.6 -/

section MountainPassUpperBound

/-- Truncated critical fiber functional
$\Psi_v(s) = \frac{a}{2} e^{2s} \|\nabla v\|_2^2 + \frac{b}{4} e^{4s} \|\nabla v\|_2^4 -
\frac{e^{6s}}{6} \|v\|_6^6$ (`main.tex:413`). -/
def truncFiberPsi (a b : ℝ) (v : H1R3) (s : ℝ) : ℝ :=
  (a / 2) * Real.exp (2 * s) * gradNormSq v +
    (b / 4) * Real.exp (4 * s) * (gradNormSq v) ^ 2 -
    (Real.exp (6 * s) / 6) * lpIntegral 6 v

theorem truncFiberPsi_def (a b : ℝ) (v : H1R3) (s : ℝ) :
    truncFiberPsi a b v s =
      (a / 2) * Real.exp (2 * s) * gradNormSq v +
        (b / 4) * Real.exp (4 * s) * (gradNormSq v) ^ 2 -
        (Real.exp (6 * s) / 6) * lpIntegral 6 v := by rfl

theorem fiberEnergyPhi_eq_truncFiberPsi_sub (a b p : ℝ) (v : H1R3) (s : ℝ) :
    fiberEnergyPhi a b p v s =
      truncFiberPsi a b v s - (Real.exp (p * betaP p * s) / p) * lpIntegral p v := by
  rw [fiberEnergyPhi_def, auxiliaryFunctionalI_def, truncFiberPsi_def,
    WithLp.toLp_fst, WithLp.toLp_snd]
  ring

private def truncFiberPsiExp2s0 (a b : ℝ) (v : H1R3) : ℝ :=
  (b * gradNormSq v ^ 2 +
    √(b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v)) /
    (2 * lpIntegral 6 v)

/-- Unique global maximizer time $s_0$ of $\Psi_v$ satisfying Eq. (3.5). -/
def truncFiberPsiMaxTime (a b : ℝ) (v : H1R3) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((b * gradNormSq v ^ 2 +
      √(b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v)) /
      (2 * lpIntegral 6 v))

theorem truncFiberPsiMaxTime_def (a b : ℝ) (v : H1R3) :
    truncFiberPsiMaxTime a b v =
      (1 / 2 : ℝ) * Real.log
        ((b * gradNormSq v ^ 2 +
          √(b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v)) /
          (2 * lpIntegral 6 v)) := by rfl

private lemma truncFiberPsiExp2s0_spec {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : H1R3} (hv : v ∈ massSphereS c) :
    let X₀ := truncFiberPsiExp2s0 a b v
    0 < X₀ ∧
    Real.exp (2 * truncFiberPsiMaxTime a b v) = X₀ ∧
    lpIntegral 6 v * X₀ ^ 2 = b * gradNormSq v ^ 2 * X₀ + a * gradNormSq v ∧
    b * gradNormSq v ^ 2 < lpIntegral 6 v * X₀ := by
  intro X₀
  have hG := gradNormSq_pos_of_mem_massSphereS hc hv
  have hL6 := lpIntegral_six_pos_of_mem_massSphereS hc hv
  set G := gradNormSq v
  set L6 := lpIntegral 6 v
  set D := b ^ 2 * G ^ 4 + 4 * a * G * L6
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsqrt_sq : (√D) ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hX₀_def : X₀ = (b * G ^ 2 + √D) / (2 * L6) := rfl
  have hX₀_pos : 0 < X₀ := by rw [hX₀_def]; positivity
  have hexp : Real.exp (2 * truncFiberPsiMaxTime a b v) = X₀ := by
    rw [truncFiberPsiMaxTime_def, show (b * gradNormSq v ^ 2 +
        √(b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v)) /
        (2 * lpIntegral 6 v) = X₀ from rfl,
      show 2 * ((1 / 2 : ℝ) * Real.log X₀) = Real.log X₀ by ring, Real.exp_log hX₀_pos]
  have h2L6 : 2 * L6 * X₀ = b * G ^ 2 + √D := by
    rw [hX₀_def, mul_div_cancel₀ _ (by positivity)]
  have hquad : L6 * X₀ ^ 2 = b * G ^ 2 * X₀ + a * G := by
    have hsq2 : (2 * L6 * X₀ - b * G ^ 2) ^ 2 = D := by rw [h2L6, add_sub_cancel_left, hsqrt_sq]
    dsimp only [D] at hsq2
    have h4L6 : 4 * L6 * (L6 * X₀ ^ 2 - (b * G ^ 2 * X₀ + a * G)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h4L6).resolve_left (by positivity)]
  have hgt : b * G ^ 2 < L6 * X₀ := by
    have hlt_sq : (b * G ^ 2) ^ 2 < (√D) ^ 2 := by
      rw [hsqrt_sq]; dsimp only [D]
      linarith [show (b * G ^ 2) ^ 2 = b ^ 2 * G ^ 4 by ring, mul_pos (mul_pos ha hG) hL6]
    have hsqrt_gt : b * G ^ 2 < √D := by nlinarith [Real.sqrt_nonneg D]
    linarith
  exact ⟨hX₀_pos, hexp, hquad, hgt⟩

/-- **Step 1a (Eqs. (3.5)–(3.6)):** For any $v \in S(c)$ ($c > 0$),
`truncFiberPsiMaxTime a b v` is the strict global maximizer of `truncFiberPsi a b v`, with
explicit maximum value matching Eq. (3.6). -/
theorem truncFiberPsi_max_spec {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : H1R3} (hv : v ∈ massSphereS c) :
    let s₀ := truncFiberPsiMaxTime a b v
    Real.exp (2 * s₀) =
      (b * gradNormSq v ^ 2 +
        √(b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v)) /
        (2 * lpIntegral 6 v) ∧
    (∀ s : ℝ, truncFiberPsi a b v s ≤ truncFiberPsi a b v s₀) ∧
    (∀ s : ℝ, s ≠ s₀ → truncFiberPsi a b v s < truncFiberPsi a b v s₀) ∧
    truncFiberPsi a b v s₀ =
      a * b * gradNormSq v ^ 3 / (4 * lpIntegral 6 v) +
        b ^ 3 * gradNormSq v ^ 6 / (24 * lpIntegral 6 v ^ 2) +
        (b ^ 2 * gradNormSq v ^ 4 + 4 * a * gradNormSq v * lpIntegral 6 v) ^ (3 / 2 : ℝ) /
          (24 * lpIntegral 6 v ^ 2) := by
  intro s₀
  obtain ⟨hX₀_pos, hexp0, hquad, hgt⟩ := truncFiberPsiExp2s0_spec ha hb hc hv
  have hG := gradNormSq_pos_of_mem_massSphereS hc hv
  have hL6 := lpIntegral_six_pos_of_mem_massSphereS hc hv
  set G := gradNormSq v
  set L6 := lpIntegral 6 v
  set X₀ := truncFiberPsiExp2s0 a b v
  have hpsi_exp : ∀ s : ℝ, truncFiberPsi a b v s =
      (a / 2) * G * Real.exp (2 * s) + (b / 4) * G ^ 2 * (Real.exp (2 * s)) ^ 2 -
        (L6 / 6) * (Real.exp (2 * s)) ^ 3 := fun s ↦ by
    rw [truncFiberPsi_def]
    have h4 : Real.exp (4 * s) = (Real.exp (2 * s)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.exp_mul]; congr 1; push_cast; ring
    have h6 : Real.exp (6 * s) = (Real.exp (2 * s)) ^ 3 := by
      rw [← Real.rpow_natCast _ 3, ← Real.exp_mul]; congr 1; push_cast; ring
    rw [h4, h6]; ring
  have hdiff_id : ∀ s : ℝ,
      truncFiberPsi a b v s₀ - truncFiberPsi a b v s =
        (Real.exp (2 * s) - X₀) ^ 2 *
          ((L6 / 6) * Real.exp (2 * s) + (L6 / 3) * X₀ - (b / 4) * G ^ 2) := fun s ↦ by
    rw [hpsi_exp s₀, hpsi_exp s, hexp0]
    linear_combination ((Real.exp (2 * s) - X₀) / 2) * hquad
  have hlin_pos : ∀ s : ℝ,
      0 < (L6 / 6) * Real.exp (2 * s) + (L6 / 3) * X₀ - (b / 4) * G ^ 2 := fun s ↦ by
    have hexp_pos : 0 < (L6 / 6) * Real.exp (2 * s) := mul_pos (by positivity) (Real.exp_pos _)
    linarith [hgt, mul_pos hb (sq_pos_of_pos hG)]
  refine ⟨hexp0, fun s ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · linarith [hdiff_id s, mul_nonneg (sq_nonneg (Real.exp (2 * s) - X₀)) (hlin_pos s).le]
  · have hne_exp : Real.exp (2 * s) - X₀ ≠ 0 := by
      rw [← hexp0, sub_ne_zero]
      exact fun heq ↦ hs (mul_left_cancel₀ two_ne_zero (Real.exp_injective heq))
    linarith [hdiff_id s, mul_pos (sq_pos_of_ne_zero hne_exp) (hlin_pos s)]
  · rw [hpsi_exp s₀, hexp0]
    have hsimp_val : (a / 2) * G * X₀ + (b / 4) * G ^ 2 * X₀ ^ 2 - (L6 / 6) * X₀ ^ 3 =
        (a / 3) * G * X₀ + (b / 12) * G ^ 2 * X₀ ^ 2 := by
      linear_combination -(X₀ / 6) * hquad
    rw [hsimp_val]
    set D := b ^ 2 * G ^ 4 + 4 * a * G * L6
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hsqrt_sq : (√D) ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hD32 : D ^ (3 / 2 : ℝ) = D * √D := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hD_pos.ne',
        ← Real.sqrt_eq_rpow]; ring
    have hX₀_eq : X₀ = (b * G ^ 2 + √D) / (2 * L6) := rfl
    rw [hD32, hX₀_eq]
    have hL6_ne : L6 ≠ 0 := hL6.ne'
    field_simp [hL6_ne]
    dsimp only [D] at hsqrt_sq ⊢
    linear_combination 288 * b * G ^ 2 * hsqrt_sq

private def thresholdQuotientFn (a b Q : ℝ) : ℝ :=
  a * b * Q ^ 3 / 4 + b ^ 3 * Q ^ 6 / 24 + (4 * a * Q + b ^ 2 * Q ^ 4) ^ (3 / 2 : ℝ) / 24

private lemma thresholdQuotientFn_sobolev (a b : ℝ) :
    thresholdQuotientFn a b sobolevBestConstS = gammaStar a b := by
  rw [thresholdQuotientFn, gammaStar_def, show (3 : ℝ) / 2 = (3 / 2 : ℝ) by rfl]

private lemma truncFiberPsi_max_eq_thresholdQuotientFn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {v : H1R3} (hv : v ∈ massSphereS c) :
    truncFiberPsi a b v (truncFiberPsiMaxTime a b v) =
      thresholdQuotientFn a b (gradNormSq v / lpIntegral 6 v ^ (1 / 3 : ℝ)) := by
  rw [(truncFiberPsi_max_spec ha hb hc hv).2.2.2, thresholdQuotientFn]
  have hG := gradNormSq_pos_of_mem_massSphereS hc hv
  have hL6 := lpIntegral_six_pos_of_mem_massSphereS hc hv
  set G := gradNormSq v
  set L6 := lpIntegral 6 v
  set L6_c := L6 ^ (1 / 3 : ℝ)
  have hL6c_pos : 0 < L6_c := Real.rpow_pos_of_pos hL6 _
  have hL6c_cube : L6_c ^ 3 = L6 := by
    rw [← Real.rpow_natCast L6_c 3, ← Real.rpow_mul hL6.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have h1 : (G / L6_c) ^ 3 = G ^ 3 / L6 := by rw [div_pow, hL6c_cube]
  have h2 : (G / L6_c) ^ 6 = G ^ 6 / L6 ^ 2 := by
    rw [div_pow, show L6_c ^ 6 = (L6_c ^ 3) ^ 2 by ring, hL6c_cube]
  have h3_in : b ^ 2 * G ^ 4 + 4 * a * G * L6 =
      L6_c ^ 4 * (4 * a * (G / L6_c) + b ^ 2 * (G / L6_c) ^ 4) := by
    have hL6c_ne : L6_c ≠ 0 := hL6c_pos.ne'
    rw [← hL6c_cube]; field_simp [hL6c_ne]; ring
  have hL6c_rpow : (L6_c ^ 4) ^ (3 / 2 : ℝ) = L6 ^ 2 := by
    rw [← Real.rpow_natCast L6_c 4, ← Real.rpow_mul hL6c_pos.le,
      show (4 : ℕ) * (3 / 2 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
      show L6_c ^ 6 = (L6_c ^ 3) ^ 2 by ring, hL6c_cube]
  have h3 : (b ^ 2 * G ^ 4 + 4 * a * G * L6) ^ (3 / 2 : ℝ) / (24 * L6 ^ 2) =
      (4 * a * (G / L6_c) + b ^ 2 * (G / L6_c) ^ 4) ^ (3 / 2 : ℝ) / 24 := by
    rw [h3_in, Real.mul_rpow (pow_nonneg hL6c_pos.le 4) (by positivity), hL6c_rpow]
    have hL6_sq_ne : L6 ^ 2 ≠ 0 := (sq_pos_of_pos hL6).ne'
    field_simp [hL6_sq_ne]
  rw [h1, h2, h3]
  have hL6_ne : L6 ≠ 0 := hL6.ne'
  field_simp [hL6_ne]

private lemma thresholdQuotientFn_mono {a b Q₁ Q₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hQ₁ : 0 ≤ Q₁) (hle : Q₁ ≤ Q₂) :
    thresholdQuotientFn a b Q₁ ≤ thresholdQuotientFn a b Q₂ := by
  rw [thresholdQuotientFn, thresholdQuotientFn]
  have hpow3 := pow_le_pow_left₀ hQ₁ hle 3
  have hpow4 := pow_le_pow_left₀ hQ₁ hle 4
  have hpow6 := pow_le_pow_left₀ hQ₁ hle 6
  have hrpow := Real.rpow_le_rpow (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * a by positivity))
      (mul_le_mul_of_nonneg_left hpow4 (sq_nonneg b))) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith [mul_le_mul_of_nonneg_left hpow3 (show 0 ≤ a * b by positivity),
    mul_le_mul_of_nonneg_left hpow6 (show 0 ≤ b ^ 3 by positivity)]

private lemma rpow_three_halves_sub_le {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (A + B) ^ (3 / 2 : ℝ) - A ^ (3 / 2 : ℝ) ≤ B * (√(A + B) + √A) := by
  have hAB : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hAB.ne',
    Real.rpow_add_one hA.ne', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsqA : (√A) ^ 2 = A := Real.sq_sqrt hA.le
  have hsqAB : (√(A + B)) ^ 2 = A + B := Real.sq_sqrt hAB.le
  have hsqrt_le : √A ≤ √(A + B) := Real.sqrt_le_sqrt (by linarith)
  have hprod_nn : 0 ≤ √A * √(A + B) * (√(A + B) - √A) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsqrt_le)
  have hid : B * (√(A + B) + √A) - (√(A + B) * (A + B) - √A * A) =
      √A * √(A + B) * (√(A + B) - √A) := by
    linear_combination -√A * hsqAB + √(A + B) * hsqA
  linarith

private lemma thresholdQuotientFn_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ L_Q > 0, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      thresholdQuotientFn a b (sobolevBestConstS + δ) ≤ gammaStar a b + L_Q * δ := by
  set S := sobolevBestConstS
  have hS : 0 < S := sobolevBestConstS_pos
  set K₃ : ℝ := 3 * S ^ 2 + 3 * S + 1
  set K₆ : ℝ := K₃ * ((S + 1) ^ 3 + S ^ 3)
  set K₄ : ℝ := 4 * a + b ^ 2 * (2 * S + 1) * ((S + 1) ^ 2 + S ^ 2)
  set A₀ : ℝ := 4 * a * S + b ^ 2 * S ^ 4
  set L_Q : ℝ := a * b * K₃ / 4 + b ^ 3 * K₆ / 24 + K₄ * (√(A₀ + K₄) + √A₀) / 24 + 1
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  have hK₄_pos : 0 < K₄ := by dsimp only [K₄]; positivity
  have hLQ_pos : 0 < L_Q := by dsimp only [L_Q, K₃, K₆]; positivity
  refine ⟨L_Q, hLQ_pos, fun {δ} hδ0 hδ1 ↦ ?_⟩
  rw [← thresholdQuotientFn_sobolev a b, thresholdQuotientFn, thresholdQuotientFn]
  have hd3 : (S + δ) ^ 3 - S ^ 3 ≤ K₃ * δ := by
    rw [show (S + δ) ^ 3 - S ^ 3 = (3 * S ^ 2 + 3 * S * δ + δ ^ 2) * δ by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K₃]; nlinarith) hδ0
  have hd6 : (S + δ) ^ 6 - S ^ 6 ≤ K₆ * δ := by
    rw [show (S + δ) ^ 6 - S ^ 6 = ((S + δ) ^ 3 - S ^ 3) * ((S + δ) ^ 3 + S ^ 3) by ring]
    have hsum3 : (S + δ) ^ 3 + S ^ 3 ≤ (S + 1) ^ 3 + S ^ 3 := by
      linarith [pow_le_pow_left₀ hS.le (by linarith : S ≤ S + δ) 3,
        pow_le_pow_left₀ (by positivity : 0 ≤ S + δ) (by linarith : S + δ ≤ S + 1) 3]
    calc ((S + δ) ^ 3 - S ^ 3) * ((S + δ) ^ 3 + S ^ 3)
        ≤ (K₃ * δ) * ((S + 1) ^ 3 + S ^ 3) :=
          mul_le_mul hd3 hsum3 (by positivity) (by dsimp only [K₃]; positivity)
      _ = K₆ * δ := by dsimp only [K₆]; ring
  set B := (4 * a * (S + δ) + b ^ 2 * (S + δ) ^ 4) - A₀
  have hd_in : B ≤ K₄ * δ := by
    have hd4 : (S + δ) ^ 4 - S ^ 4 ≤ (2 * S + 1) * ((S + 1) ^ 2 + S ^ 2) * δ := by
      rw [show (S + δ) ^ 4 - S ^ 4 = (2 * S + δ) * ((S + δ) ^ 2 + S ^ 2) * δ by ring]
      refine mul_le_mul_of_nonneg_right ?_ hδ0
      have hsq_le : (S + δ) ^ 2 + S ^ 2 ≤ (S + 1) ^ 2 + S ^ 2 := by
        nlinarith [hS, hδ0, hδ1]
      exact mul_le_mul (by linarith) hsq_le (by positivity) (by positivity)
    have hBeq : B = 4 * a * δ + b ^ 2 * ((S + δ) ^ 4 - S ^ 4) := by dsimp only [B, A₀]; ring
    have hK4eq : K₄ * δ = 4 * a * δ + b ^ 2 * ((2 * S + 1) * ((S + 1) ^ 2 + S ^ 2) * δ) := by
      dsimp only [K₄]; ring
    linarith [mul_le_mul_of_nonneg_left hd4 (sq_nonneg b)]
  have hB_nn : 0 ≤ B := by
    have hpow4 := pow_le_pow_left₀ hS.le (by linarith : S ≤ S + δ) 4
    have ha_le : 4 * a * S ≤ 4 * a * (S + δ) := by nlinarith
    dsimp only [B, A₀]
    linarith [mul_le_mul_of_nonneg_left hpow4 (sq_nonneg b)]
  have hrpow32 : (A₀ + B) ^ (3 / 2 : ℝ) - A₀ ^ (3 / 2 : ℝ) ≤
      K₄ * (√(A₀ + K₄) + √A₀) * δ := by
    have hB_K4 : B ≤ K₄ := hd_in.trans (by nlinarith)
    have hsqrt_K4 : √(A₀ + B) + √A₀ ≤ √(A₀ + K₄) + √A₀ := by
      linarith [Real.sqrt_le_sqrt (by linarith : A₀ + B ≤ A₀ + K₄)]
    calc (A₀ + B) ^ (3 / 2 : ℝ) - A₀ ^ (3 / 2 : ℝ)
        ≤ B * (√(A₀ + B) + √A₀) := rpow_three_halves_sub_le hA₀_pos hB_nn
      _ ≤ (K₄ * δ) * (√(A₀ + K₄) + √A₀) :=
          mul_le_mul hd_in hsqrt_K4 (by positivity) (by positivity)
      _ = K₄ * (√(A₀ + K₄) + √A₀) * δ := by ring
  rw [show 4 * a * (S + δ) + b ^ 2 * (S + δ) ^ 4 = A₀ + B by dsimp only [B]; ring]
  have h1 := mul_le_mul_of_nonneg_left hd3 (by positivity : 0 ≤ a * b / 4)
  have h2 := mul_le_mul_of_nonneg_left hd6 (by positivity : 0 ≤ b ^ 3 / 24)
  dsimp only [L_Q]; linarith

/-- **Step 1b (Eq. (3.7)):** Asymptotic upper bound
$\Psi_{v_\varepsilon}(s_0) \le \gamma^*_c + M_0 \varepsilon$ for small $\varepsilon > 0$. -/
theorem truncFiberPsi_normalizedInstanton_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ M₀ > 0, ∀ eps ∈ Ioc 0 ε₀,
      truncFiberPsi a b (normalizedInstanton c eps)
          (truncFiberPsiMaxTime a b (normalizedInstanton c eps)) ≤
        gammaStar a b + M₀ * eps := by
  set S := sobolevBestConstS
  have hS : 0 < S := sobolevBestConstS_pos
  obtain ⟨C₁, hC₁_pos, hgrad_asymp⟩ := cutoffInstanton_gradNormSq_asymptotic
  obtain ⟨C₂, hC₂_pos, hl6_asymp⟩ := cutoffInstanton_l6_asymptotic
  obtain ⟨L_Q, hLQ_pos, hLQ_bd⟩ := thresholdQuotientFn_add_le ha hb
  set K_Q : ℝ := 2 * (C₁ + S * C₂)
  have hKQ_pos : 0 < K_Q := by dsimp only [K_Q]; positivity
  set ε₀ : ℝ := min 1 (min (1 / (2 * C₂)) (1 / K_Q))
  have hε₀_pos : 0 < ε₀ :=
    lt_min zero_lt_one (lt_min (div_pos zero_lt_one (by positivity))
      (div_pos zero_lt_one hKQ_pos))
  refine ⟨ε₀, hε₀_pos, L_Q * K_Q, mul_pos hLQ_pos hKQ_pos, fun eps heps ↦ ?_⟩
  have he0 : 0 < eps := heps.1
  have he_le1 : eps ≤ 1 := heps.2.trans (min_le_left _ _)
  have he_C₂ : eps ≤ 1 / (2 * C₂) := heps.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_KQ : eps ≤ 1 / K_Q := heps.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv_mem := normalizedInstanton_mem_massSphereS c he0
  rw [truncFiberPsi_max_eq_thresholdQuotientFn ha hb hc hv_mem]
  have hl2_pos := l2NormSq_cutoffInstanton_pos he0
  set α : ℝ := c / √(l2NormSq (cutoffInstanton eps))
  have hα_pos : 0 < α := div_pos hc (Real.sqrt_pos.mpr hl2_pos)
  have hscale_Q : gradNormSq (normalizedInstanton c eps) /
        lpIntegral 6 (normalizedInstanton c eps) ^ (1 / 3 : ℝ) =
      gradNormSq (cutoffInstanton eps) / lpIntegral 6 (cutoffInstanton eps) ^ (1 / 3 : ℝ) := by
    rw [normalizedInstanton_def, show (c / √(l2NormSq (cutoffInstanton eps))) = α by rfl,
      gradNormSq_smul, lpIntegral_smul, abs_of_pos hα_pos,
      Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (lpIntegral_nonneg _ _),
      ← Real.rpow_mul hα_pos.le, show (6 : ℝ) * (1 / 3 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, mul_div_mul_left _ _ (sq_pos_of_pos hα_pos).ne']
  rw [hscale_Q]
  have hgrad_le : gradNormSq (cutoffInstanton eps) ≤ S + C₁ * eps := by
    linarith [(abs_le.mp (hgrad_asymp eps ⟨he0, he_le1⟩)).2]
  have hC₂_eps : C₂ * eps ≤ 1 / 2 :=
    calc C₂ * eps ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left he_C₂ hC₂_pos.le
      _ = 1 / 2 := by field_simp [hC₂_pos.ne']
  have hC₂_cu : C₂ * eps ^ 3 ≤ C₂ * eps :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg eps] : eps ^ 3 ≤ eps) hC₂_pos.le
  have hl6_ge : 1 - C₂ * eps ≤ lpIntegral 6 (cutoffInstanton eps) := by
    linarith [(abs_le.mp (hl6_asymp eps ⟨he0, he_le1⟩)).1]
  have hl6c_ge : 1 - C₂ * eps ≤ lpIntegral 6 (cutoffInstanton eps) ^ (1 / 3 : ℝ) := by
    have hcu : (1 - C₂ * eps) ^ (3 : ℕ) ≤ 1 - C₂ * eps := by
      have hle1 : 1 - C₂ * eps ≤ 1 := by linarith [mul_pos hC₂_pos he0]
      nlinarith [sq_nonneg (1 - C₂ * eps)]
    have hr := Real.rpow_le_rpow (pow_nonneg (by linarith) 3) (hcu.trans hl6_ge)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith),
      show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hQ_le : gradNormSq (cutoffInstanton eps) /
        lpIntegral 6 (cutoffInstanton eps) ^ (1 / 3 : ℝ) ≤ S + K_Q * eps := by
    refine (div_le_div₀ (by positivity) hgrad_le (by linarith) hl6c_ge).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - C₂ * eps)]
    have hsub : (S + K_Q * eps) * (1 - C₂ * eps) - (S + C₁ * eps) =
        (C₁ + S * C₂) * eps * (1 - 2 * C₂ * eps) := by dsimp only [K_Q]; ring
    have hnn : 0 ≤ (C₁ + S * C₂) * eps * (1 - 2 * C₂ * eps) :=
      mul_nonneg (mul_nonneg (by positivity) he0.le) (by linarith)
    linarith
  have hKQ_eps1 : K_Q * eps ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he_KQ hKQ_pos.le
    rwa [mul_one_div_cancel hKQ_pos.ne'] at h
  have hQ_nn : 0 ≤ gradNormSq (cutoffInstanton eps) /
      lpIntegral 6 (cutoffInstanton eps) ^ (1 / 3 : ℝ) :=
    div_nonneg (gradNormSq_nonneg _) (Real.rpow_nonneg (lpIntegral_nonneg _ _) _)
  exact (thresholdQuotientFn_mono ha hb hQ_nn hQ_le).trans
    ((hLQ_bd (mul_nonneg hKQ_pos.le he0.le) hKQ_eps1).trans_eq (by ring))

private lemma fiberMaxTime_exp_bounds_of_mem_massSphereS {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {v : H1R3} (hv : v ∈ massSphereS c) :
    let s₀ := truncFiberPsiMaxTime a b v
    let s₁ := fiberMaxTime a b p v
    Real.exp (2 * s₁) ≤ Real.exp (2 * s₀) ∧
    b * gradNormSq v ^ 2 / lpIntegral 6 v -
        betaP p * (Real.exp (2 * s₀)) ^ ((p * betaP p - 4) / 2) *
          (lpIntegral p v / lpIntegral 6 v) ≤
      Real.exp (2 * s₁) := by
  intro s₀ s₁
  have hp0 : 0 < p := by linarith
  obtain ⟨hX₀_pos, hexp0, hquad0, hgt0⟩ := truncFiberPsiExp2s0_spec ha hb hc hv
  have hG := gradNormSq_pos_of_mem_massSphereS hc hv
  have hL6 := lpIntegral_six_pos_of_mem_massSphereS hc hv
  set G := gradNormSq v
  set L6 := lpIntegral 6 v
  set Lp := lpIntegral p v
  set X₀ := truncFiberPsiExp2s0 a b v
  set X₁ := Real.exp (2 * s₁)
  have hX₁_pos : 0 < X₁ := Real.exp_pos _
  have hpz := (mem_pohozaevManifold_iff.mp (fiberMaxTime_spec ha hb hp14 hp6 hc hv).1).2
  rw [kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p v s₁,
    fiberMap_lpIntegral 6 v s₁] at hpz
  have hp_exp : 3 * (p - 2) / 2 * s₁ = p * betaP p * s₁ := by
    rw [betaP_def]; field_simp [hp0.ne']
  have h6_exp : 3 * ((6 : ℝ) - 2) / 2 * s₁ = 6 * s₁ := by ring
  have h4_exp : (X₁ * G) ^ 2 = X₁ ^ 2 * G ^ 2 := by ring
  have h6_pow : Real.exp (6 * s₁) = X₁ ^ 3 := by
    dsimp only [X₁]
    rw [← Real.rpow_natCast _ 3, ← Real.exp_mul]; congr 1; push_cast; ring
  change a * (X₁ * G) + b * (X₁ * G) ^ 2 -
      betaP p * (Real.exp (3 * (p - 2) / 2 * s₁) * Lp) -
      Real.exp (3 * ((6 : ℝ) - 2) / 2 * s₁) * L6 = 0 at hpz
  rw [hp_exp, h6_exp, h4_exp, h6_pow] at hpz
  have hbp_pos := betaP_pos (p := p) (by linarith)
  have hsub_nn : 0 ≤ betaP p * (Real.exp (p * betaP p * s₁) * Lp) :=
    mul_nonneg hbp_pos.le (mul_nonneg (Real.exp_pos _).le (lpIntegral_nonneg p v))
  have hquad1_le' : L6 * X₁ ^ 2 - b * G ^ 2 * X₁ - a * G ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith : X₁ * (L6 * X₁ ^ 2 - b * G ^ 2 * X₁ - a * G) ≤ 0)
      hX₁_pos
  have hfac : (X₁ - X₀) * (L6 * (X₁ + X₀) - b * G ^ 2) ≤ 0 := by
    linear_combination hquad1_le' - hquad0
  have hfactor_pos : 0 < L6 * (X₁ + X₀) - b * G ^ 2 := by nlinarith [hL6, hX₁_pos, hgt0]
  have hX₁_le_X₀ : X₁ ≤ X₀ := by linarith [nonpos_of_mul_nonpos_left hfac hfactor_pos]
  have hs₁_le_s₀ : s₁ ≤ s₀ := by
    linarith [Real.exp_le_exp.mp (hexp0 ▸ hX₁_le_X₀ : Real.exp (2 * s₁) ≤ Real.exp (2 * s₀))]
  refine ⟨hexp0 ▸ hX₁_le_X₀, ?_⟩
  set E_sub := Real.exp ((p * betaP p - 4) * s₁)
  have hdiv_eq : X₁ = b * G ^ 2 / L6 + a * G / (L6 * X₁) - betaP p * E_sub * (Lp / L6) := by
    have h4s : Real.exp (p * betaP p * s₁) = X₁ ^ 2 * E_sub := by
      dsimp only [X₁, E_sub]
      rw [← Real.rpow_natCast (Real.exp (2 * s₁)) 2, ← Real.exp_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [h4s] at hpz
    have hL6_ne : L6 ≠ 0 := hL6.ne'
    have hX₁_ne : X₁ ≠ 0 := hX₁_pos.ne'
    field_simp [hL6_ne, hX₁_ne]
    have hpz' : X₁ * (X₁ ^ 2 * L6 - (G * (X₁ * b * G + a) - X₁ * betaP p * E_sub * Lp)) = 0 := by
      linear_combination -hpz
    linarith [(mul_eq_zero.mp hpz').resolve_left hX₁_ne]
  have hpb_ge4 : 0 ≤ p * betaP p - 4 := sub_nonneg.mpr (p_mul_betaP_ge_four hp14)
  have hexp_pb_le : E_sub ≤ (Real.exp (2 * s₀)) ^ ((p * betaP p - 4) / 2) := by
    rw [← Real.exp_mul, show 2 * s₀ * ((p * betaP p - 4) / 2) = (p * betaP p - 4) * s₀ by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₁_le_s₀ hpb_ge4)
  have ha_term_pos : 0 ≤ a * G / (L6 * X₁) := by positivity
  have hsub_le : betaP p * E_sub * (Lp / L6) ≤
      betaP p * (Real.exp (2 * s₀)) ^ ((p * betaP p - 4) / 2) * (Lp / L6) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_pb_le hbp_pos.le)
      (div_nonneg (lpIntegral_nonneg p v) hL6.le)
  linarith

/-- **Step 2a (Eq. (3.8)):** Uniform linear two-sided scaling
$c_1 \varepsilon \le e^{2 s_1} \le e^{2 s_0} \le C_0 \varepsilon$ for the fiber maximizer
$s_1 = t_{v_\varepsilon}$ at small $\varepsilon > 0$. -/
theorem fiberMaxTime_normalizedInstanton_bounds {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ ε₁ > 0, ∃ c₁ C₀ : ℝ, 0 < c₁ ∧ c₁ ≤ C₀ ∧
      ∀ eps ∈ Ioc 0 ε₁,
        c₁ * eps ≤ Real.exp (2 * fiberMaxTime a b p (normalizedInstanton c eps)) ∧
          Real.exp (2 * fiberMaxTime a b p (normalizedInstanton c eps)) ≤
            Real.exp (2 * truncFiberPsiMaxTime a b (normalizedInstanton c eps)) ∧
          Real.exp (2 * truncFiberPsiMaxTime a b (normalizedInstanton c eps)) ≤ C₀ * eps := by
  set S := sobolevBestConstS
  have hS : 0 < S := sobolevBestConstS_pos
  have hp0 : 0 < p := by linarith
  have hbp_pos := betaP_pos (p := p) (by linarith)
  obtain ⟨C₁, hC₁_pos, hgrad_asymp⟩ := cutoffInstanton_gradNormSq_asymptotic
  obtain ⟨C₂, hC₂_pos, hl6_asymp⟩ := cutoffInstanton_l6_asymptotic
  obtain ⟨c_lo, c_hi, hc_lo_pos, hclo_chi, hl2_bds⟩ := cutoffInstanton_l2NormSq_bounds
  obtain ⟨c₃, C₃, hc₃_pos, hcC, hlp_bds⟩ := cutoffInstanton_lpIntegral_bounds (p := p) (by linarith)
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hc₃_pos hcC
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo_pos hclo_chi
  set K_X0 : ℝ := b * (2 * S) ^ 2 + √(b ^ 2 * (2 * S) ^ 4 + 4 * a * (2 * S) * 2)
  have hKX0_pos : 0 < K_X0 := by dsimp only [K_X0]; positivity
  set c₁ : ℝ := (c_lo / c ^ 2) * (b * (S / 2) ^ 2 / 4)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set C₀ : ℝ := max c₁ ((c_hi / c ^ 2) * K_X0)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hc₁_pos (le_max_left _ _)
  set C_sub : ℝ := betaP p * C₀ ^ ((p * betaP p - 4) / 2) *
    (2 * C₃ * (c_hi / c ^ 2) ^ ((6 - p) / 2))
  have hCsub_pos : 0 < C_sub := by dsimp only [C_sub]; positivity
  have hθ_pos : 0 < (6 - p) / 4 := by linarith
  set ε_base : ℝ := min 1 (min (S / (2 * C₁)) (1 / (2 * C₂)))
  have hε_base_pos : 0 < ε_base :=
    lt_min zero_lt_one (lt_min (div_pos hS (by positivity))
      (div_pos zero_lt_one (by positivity)))
  set ε₁ : ℝ := min ε_base ((c₁ / C_sub) ^ (4 / (6 - p)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min hε_base_pos (Real.rpow_pos_of_pos (div_pos hc₁_pos hCsub_pos) _)
  refine ⟨ε₁, hε₁_pos, c₁, C₀, hc₁_pos, le_max_left _ _, fun eps heps ↦ ?_⟩
  have he0 : 0 < eps := heps.1
  have he_base : eps ≤ ε_base := heps.2.trans (min_le_left _ _)
  have he1 : eps ≤ 1 := he_base.trans (min_le_left _ _)
  have he_grad : eps ≤ S / (2 * C₁) := he_base.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_l6 : eps ≤ 1 / (2 * C₂) := he_base.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he_sub : eps ≤ (c₁ / C_sub) ^ (4 / (6 - p)) := heps.2.trans (min_le_right _ _)
  set u := cutoffInstanton eps
  set v := normalizedInstanton c eps
  have hv_mem := normalizedInstanton_mem_massSphereS c he0
  obtain ⟨hs₁_le_s₀, hs₁_low⟩ := fiberMaxTime_exp_bounds_of_mem_massSphereS ha hb hp14 hp6 hc hv_mem
  have hGu_bd := abs_le.mp (hgrad_asymp eps ⟨he0, he1⟩)
  have hC₁_eps : C₁ * eps ≤ S / 2 :=
    calc C₁ * eps ≤ C₁ * (S / (2 * C₁)) := mul_le_mul_of_nonneg_left he_grad hC₁_pos.le
      _ = S / 2 := by field_simp [hC₁_pos.ne']
  have hGu_lo : S / 2 ≤ gradNormSq u := by linarith [hGu_bd.1]
  have hGu_hi : gradNormSq u ≤ 2 * S := by linarith [hGu_bd.2, hS]
  have hL6u_bd := abs_le.mp (hl6_asymp eps ⟨he0, he1⟩)
  have hC₂_eps : C₂ * eps ^ 3 ≤ 1 / 2 := by
    have h1 : eps ^ 3 ≤ eps := by nlinarith [sq_nonneg eps]
    have h2 : C₂ * eps ≤ 1 / 2 :=
      calc C₂ * eps ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left he_l6 hC₂_pos.le
        _ = 1 / 2 := by field_simp [hC₂_pos.ne']
    linarith [mul_le_mul_of_nonneg_left h1 hC₂_pos.le]
  have hL6u_lo : 1 / 2 ≤ lpIntegral 6 u := by linarith [hL6u_bd.1]
  have hL6u_hi : lpIntegral 6 u ≤ 2 := by linarith [hL6u_bd.2]
  obtain ⟨hL2u_lo, hL2u_hi⟩ := hl2_bds eps ⟨he0, he1⟩
  have hLpu_hi := (hlp_bds eps ⟨he0, he1⟩).2
  have hl2_pos := l2NormSq_cutoffInstanton_pos he0
  set α : ℝ := c / √(l2NormSq u)
  have hα_pos : 0 < α := div_pos hc (Real.sqrt_pos.mpr hl2_pos)
  have hα_sq : α ^ 2 = c ^ 2 / l2NormSq u := by
    dsimp only [α]; rw [div_pow, Real.sq_sqrt hl2_pos.le]
  have hGv : gradNormSq v = α ^ 2 * gradNormSq u := by
    dsimp only [v]; rw [normalizedInstanton_def, gradNormSq_smul]
  have hL6v : lpIntegral 6 v = α ^ 6 * lpIntegral 6 u := by
    dsimp only [v]
    rw [normalizedInstanton_def, lpIntegral_smul, abs_of_pos hα_pos,
      show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  have hLpv : lpIntegral p v = α ^ p * lpIntegral p u := by
    dsimp only [v]; rw [normalizedInstanton_def, lpIntegral_smul, abs_of_pos hα_pos]
  have hexp0_v : Real.exp (2 * truncFiberPsiMaxTime a b v) =
      (l2NormSq u / c ^ 2) * ((b * gradNormSq u ^ 2 +
        √(b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u)) /
        (2 * lpIntegral 6 u)) := by
    rw [(truncFiberPsi_max_spec ha hb hc hv_mem).1, hGv, hL6v]
    have hrad : √(b ^ 2 * (α ^ 2 * gradNormSq u) ^ 4 +
          4 * a * (α ^ 2 * gradNormSq u) * (α ^ 6 * lpIntegral 6 u)) =
        α ^ 4 * √(b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u) := by
      rw [show b ^ 2 * (α ^ 2 * gradNormSq u) ^ 4 +
          4 * a * (α ^ 2 * gradNormSq u) * (α ^ 6 * lpIntegral 6 u) =
        (α ^ 4) ^ 2 * (b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hα_pos.le 4)]
    rw [hrad, show l2NormSq u / c ^ 2 = (α ^ 2)⁻¹ by rw [hα_sq, inv_div]]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hL6u_ne : lpIntegral 6 u ≠ 0 := (by linarith : 0 < lpIntegral 6 u).ne'
    field_simp [hα_ne, hL6u_ne]
  have hexp0_upper : Real.exp (2 * truncFiberPsiMaxTime a b v) ≤ C₀ * eps := by
    rw [hexp0_v]
    have hGu_nn : 0 ≤ gradNormSq u := gradNormSq_nonneg u
    have hnum_le : b * gradNormSq u ^ 2 +
        √(b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u) ≤ K_X0 := by
      dsimp only [K_X0]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hGu_nn hGu_hi 2) hb.le)
        (Real.sqrt_le_sqrt (add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hGu_nn hGu_hi 4) (sq_nonneg b))
          (mul_le_mul (mul_le_mul_of_nonneg_left hGu_hi (by positivity)) hL6u_hi
            (by linarith) (by positivity))))
    have hquot_le : (b * gradNormSq u ^ 2 +
        √(b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u)) /
        (2 * lpIntegral 6 u) ≤ K_X0 :=
      (div_le_self (by positivity) (by linarith)).trans hnum_le
    have hl2_div : l2NormSq u / c ^ 2 ≤ (c_hi / c ^ 2) * eps := by
      rw [div_le_iff₀ (sq_pos_of_pos hc)]
      exact hL2u_hi.trans_eq (by field_simp [hc.ne'])
    calc (l2NormSq u / c ^ 2) * ((b * gradNormSq u ^ 2 +
            √(b ^ 2 * gradNormSq u ^ 4 + 4 * a * gradNormSq u * lpIntegral 6 u)) /
            (2 * lpIntegral 6 u))
        ≤ ((c_hi / c ^ 2) * eps) * K_X0 :=
          mul_le_mul hl2_div hquot_le (by positivity) (by positivity)
      _ = ((c_hi / c ^ 2) * K_X0) * eps := by ring
      _ ≤ C₀ * eps := mul_le_mul_of_nonneg_right (le_max_right _ _) he0.le
  refine ⟨?_, hs₁_le_s₀, hexp0_upper⟩
  have hmain_lo : 2 * c₁ * eps ≤ b * gradNormSq v ^ 2 / lpIntegral 6 v := by
    rw [hGv, hL6v]
    have hrew : b * (α ^ 2 * gradNormSq u) ^ 2 / (α ^ 6 * lpIntegral 6 u) =
        (l2NormSq u / c ^ 2) * (b * gradNormSq u ^ 2 / lpIntegral 6 u) := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hL6u_ne : lpIntegral 6 u ≠ 0 := (by linarith : 0 < lpIntegral 6 u).ne'
      rw [show l2NormSq u / c ^ 2 = (α ^ 2)⁻¹ by rw [hα_sq, inv_div]]
      field_simp [hα_ne, hL6u_ne]
    rw [hrew]
    have hl2_div_lo : (c_lo / c ^ 2) * eps ≤ l2NormSq u / c ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc)]
      exact (show (c_lo / c ^ 2) * eps * c ^ 2 = c_lo * eps by field_simp [hc.ne']).trans_le hL2u_lo
    have hquot_lo : b * (S / 2) ^ 2 / 2 ≤ b * gradNormSq u ^ 2 / lpIntegral 6 u :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGu_lo 2) hb.le)
        (by linarith) hL6u_hi
    calc 2 * c₁ * eps = ((c_lo / c ^ 2) * eps) * (b * (S / 2) ^ 2 / 2) := by
          dsimp only [c₁]; ring
      _ ≤ (l2NormSq u / c ^ 2) * (b * gradNormSq u ^ 2 / lpIntegral 6 u) :=
          mul_le_mul hl2_div_lo hquot_lo (by positivity) (div_nonneg hl2_pos.le (sq_nonneg c))
  have hLp_L6_le : lpIntegral p v / lpIntegral 6 v ≤
      2 * C₃ * (c_hi / c ^ 2) ^ ((6 - p) / 2) * eps ^ (6 - p) := by
    rw [hLpv, hL6v]
    have hα_pow : α ^ p / α ^ 6 = (l2NormSq u / c ^ 2) ^ ((6 - p) / 2) := by
      rw [← Real.rpow_natCast α 6, ← Real.rpow_sub hα_pos,
        show p - (6 : ℕ) = -(2 * ((6 - p) / 2)) by push_cast; ring, Real.rpow_neg hα_pos.le,
        Real.rpow_mul hα_pos.le, Real.rpow_two, hα_sq, ← Real.inv_rpow (by positivity), inv_div]
    rw [show α ^ p * lpIntegral p u / (α ^ 6 * lpIntegral 6 u) =
      (α ^ p / α ^ 6) * (lpIntegral p u / lpIntegral 6 u) by ring, hα_pow]
    have hl2_rpow : (l2NormSq u / c ^ 2) ^ ((6 - p) / 2) ≤
        (c_hi / c ^ 2) ^ ((6 - p) / 2) * eps ^ ((6 - p) / 2) := by
      have hl2_div : l2NormSq u / c ^ 2 ≤ (c_hi / c ^ 2) * eps := by
        rw [div_le_iff₀ (sq_pos_of_pos hc)]
        exact hL2u_hi.trans_eq (by field_simp [hc.ne'])
      exact (Real.rpow_le_rpow (by positivity) hl2_div (by linarith)).trans_eq
        (Real.mul_rpow (by positivity) he0.le)
    have hpu_div : lpIntegral p u / lpIntegral 6 u ≤ 2 * C₃ * eps ^ (3 - p / 2) :=
      (div_le_div₀ (by positivity) hLpu_hi (by norm_num : (0 : ℝ) < 1 / 2) hL6u_lo).trans_eq
        (by ring)
    calc (l2NormSq u / c ^ 2) ^ ((6 - p) / 2) * (lpIntegral p u / lpIntegral 6 u)
        ≤ ((c_hi / c ^ 2) ^ ((6 - p) / 2) * eps ^ ((6 - p) / 2)) *
            (2 * C₃ * eps ^ (3 - p / 2)) :=
          mul_le_mul hl2_rpow hpu_div
            (div_nonneg (lpIntegral_nonneg _ _) (lpIntegral_nonneg _ _)) (by positivity)
      _ = 2 * C₃ * (c_hi / c ^ 2) ^ ((6 - p) / 2) *
            (eps ^ ((6 - p) / 2) * eps ^ (3 - p / 2)) := by ring
      _ = 2 * C₃ * (c_hi / c ^ 2) ^ ((6 - p) / 2) * eps ^ (6 - p) := by
          rw [← Real.rpow_add he0]; congr 2; ring
  have hpb4_nn : 0 ≤ (p * betaP p - 4) / 2 :=
    div_nonneg (sub_nonneg.mpr (p_mul_betaP_ge_four hp14)) zero_le_two
  have hexp0_rpow_le :
      (Real.exp (2 * truncFiberPsiMaxTime a b v)) ^ ((p * betaP p - 4) / 2) ≤
        C₀ ^ ((p * betaP p - 4) / 2) * eps ^ ((p * betaP p - 4) / 2) :=
    (Real.rpow_le_rpow (Real.exp_pos _).le hexp0_upper hpb4_nn).trans_eq
      (Real.mul_rpow hC₀_pos.le he0.le)
  have hsub_term_le :
      betaP p * (Real.exp (2 * truncFiberPsiMaxTime a b v)) ^ ((p * betaP p - 4) / 2) *
          (lpIntegral p v / lpIntegral 6 v) ≤ c₁ * eps := by
    have hmul1 :
        betaP p * (Real.exp (2 * truncFiberPsiMaxTime a b v)) ^ ((p * betaP p - 4) / 2) *
            (lpIntegral p v / lpIntegral 6 v) ≤
          C_sub * (eps ^ ((p * betaP p - 4) / 2) * eps ^ (6 - p)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp0_rpow_le hbp_pos.le) hLp_L6_le
        (div_nonneg (lpIntegral_nonneg _ _) (lpIntegral_nonneg _ _)) (by positivity)).trans_eq
        (by dsimp only [C_sub]; ring)
    have hexp_sum : eps ^ ((p * betaP p - 4) / 2) * eps ^ (6 - p) =
        eps ^ ((6 - p) / 4) * eps := by
      rw [← Real.rpow_add he0, ← Real.rpow_add_one he0.ne']
      congr 1; rw [betaP_def]; field_simp [hp0.ne']; ring
    have he_theta : eps ^ ((6 - p) / 4) ≤ c₁ / C_sub := by
      have hr := Real.rpow_le_rpow he0.le he_sub hθ_pos.le
      rwa [← Real.rpow_mul (div_nonneg hc₁_pos.le hCsub_pos.le),
        show (4 / (6 - p)) * ((6 - p) / 4) = 1 by field_simp [(by linarith : 6 - p ≠ 0)],
        Real.rpow_one] at hr
    calc betaP p * (Real.exp (2 * truncFiberPsiMaxTime a b v)) ^ ((p * betaP p - 4) / 2) *
            (lpIntegral p v / lpIntegral 6 v)
        ≤ C_sub * (eps ^ ((6 - p) / 4) * eps) := by rw [← hexp_sum]; exact hmul1
      _ ≤ C_sub * ((c₁ / C_sub) * eps) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he_theta he0.le) hCsub_pos.le
      _ = c₁ * eps := by field_simp [hCsub_pos.ne']
  linarith [hs₁_low, hmain_lo, hsub_term_le]

/-- **Step 2b (`main.tex:480-486`):** Existence of $\varepsilon > 0$ such that the global fiber
maximum $\Phi_{v_\varepsilon}(s_1)$ lies strictly below $\gamma^*_c$. -/
theorem exists_normalizedInstanton_fiberEnergyPhi_lt_gammaStar {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ eps > 0,
      fiberEnergyPhi a b p (normalizedInstanton c eps)
          (fiberMaxTime a b p (normalizedInstanton c eps)) <
        gammaStar a b := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ε₀, hε₀_pos, M₀, hM₀_pos, hpsi_le⟩ := truncFiberPsi_normalizedInstanton_le ha hb hc
  obtain ⟨ε₁, hε₁_pos, c₁, _, hc₁_pos, _, hs₁_bds⟩ :=
    fiberMaxTime_normalizedInstanton_bounds ha hb hp14 hp6 hc
  obtain ⟨c_lo, c_hi, hc_lo_pos, hclo_chi, hl2_bds⟩ := cutoffInstanton_l2NormSq_bounds
  obtain ⟨c₃, _, hc₃_pos, _, hlp_bds⟩ := cutoffInstanton_lpIntegral_bounds (p := p) (by linarith)
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo_pos hclo_chi
  set c₅ : ℝ := c₁ ^ (p * betaP p / 2) * (c ^ 2 / c_hi) ^ (p / 2) * c₃ / p
  have hc₅_pos : 0 < c₅ := by dsimp only [c₅]; positivity
  set ε₂ : ℝ := min 1 (min ε₀ ε₁)
  have hε₂_pos : 0 < ε₂ := lt_min zero_lt_one (lt_min hε₀_pos hε₁_pos)
  set eps : ℝ := min ε₂ ((c₅ / (2 * M₀)) ^ (4 / (p - 2)))
  have heps_pos : 0 < eps :=
    lt_min hε₂_pos (Real.rpow_pos_of_pos (div_pos hc₅_pos (by positivity)) _)
  refine ⟨eps, heps_pos, ?_⟩
  have he1 : eps ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have he0_bd : eps ≤ ε₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he1_bd : eps ≤ ε₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he_small : eps ≤ (c₅ / (2 * M₀)) ^ (4 / (p - 2)) := min_le_right _ _
  set u := cutoffInstanton eps
  set v := normalizedInstanton c eps
  set s₀ := truncFiberPsiMaxTime a b v
  set s₁ := fiberMaxTime a b p v
  have hv_mem := normalizedInstanton_mem_massSphereS c heps_pos
  have hpsi_s₁_le_s₀ : truncFiberPsi a b v s₁ ≤ truncFiberPsi a b v s₀ :=
    (truncFiberPsi_max_spec ha hb hc hv_mem).2.1 s₁
  have hpsi_s₀_le : truncFiberPsi a b v s₀ ≤ gammaStar a b + M₀ * eps :=
    hpsi_le eps ⟨heps_pos, he0_bd⟩
  have hexp_s₁_lo : c₁ * eps ≤ Real.exp (2 * s₁) := (hs₁_bds eps ⟨heps_pos, he1_bd⟩).1
  have hpb_pos : 0 < p * betaP p / 2 :=
    div_pos (lt_trans zero_lt_two (p_mul_betaP_gt_two hp14)) two_pos
  have hexp_pb_lo :
      c₁ ^ (p * betaP p / 2) * eps ^ (p * betaP p / 2) ≤ Real.exp (p * betaP p * s₁) := by
    have heq_exp : Real.exp (p * betaP p * s₁) = (Real.exp (2 * s₁)) ^ (p * betaP p / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [heq_exp, ← Real.mul_rpow hc₁_pos.le heps_pos.le]
    exact Real.rpow_le_rpow (by positivity) hexp_s₁_lo hpb_pos.le
  have hl2_pos := l2NormSq_cutoffInstanton_pos heps_pos
  have hL2u_hi := (hl2_bds eps ⟨heps_pos, he1⟩).2
  have hLpu_lo := (hlp_bds eps ⟨heps_pos, he1⟩).1
  set α : ℝ := c / √(l2NormSq u)
  have hα_pos : 0 < α := div_pos hc (Real.sqrt_pos.mpr hl2_pos)
  have hα_p_lo : (c ^ 2 / c_hi) ^ (p / 2) * eps ^ (-p / 2) ≤ α ^ p := by
    have hα_sq : α ^ 2 = c ^ 2 / l2NormSq u := by
      dsimp only [α]; rw [div_pow, Real.sq_sqrt hl2_pos.le]
    have hα_p_eq : α ^ p = (α ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hα_pos.le]; congr 1; ring
    have hl2_div_lo : (c ^ 2 / c_hi) * eps⁻¹ ≤ c ^ 2 / l2NormSq u := by
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg c) hl2_pos hL2u_hi
    rw [hα_p_eq, hα_sq, show -p / 2 = -(p / 2) by ring, Real.rpow_neg heps_pos.le,
      ← Real.inv_rpow heps_pos.le, ← Real.mul_rpow (by positivity) (inv_nonneg.mpr heps_pos.le)]
    exact Real.rpow_le_rpow (by positivity) hl2_div_lo (by linarith)
  have hLpv_lo : (c ^ 2 / c_hi) ^ (p / 2) * c₃ * eps ^ (3 - p) ≤ lpIntegral p v := by
    have hLpv : lpIntegral p v = α ^ p * lpIntegral p u := by
      dsimp only [v]; rw [normalizedInstanton_def, lpIntegral_smul, abs_of_pos hα_pos]
    rw [hLpv]
    have hm := mul_le_mul hα_p_lo hLpu_lo (by positivity) (Real.rpow_nonneg hα_pos.le _)
    refine (le_of_eq ?_).trans hm
    calc (c ^ 2 / c_hi) ^ (p / 2) * c₃ * eps ^ (3 - p)
        = (c ^ 2 / c_hi) ^ (p / 2) * c₃ * (eps ^ (-p / 2) * eps ^ (3 - p / 2)) := by
          rw [← Real.rpow_add heps_pos]; congr 2; ring
      _ = ((c ^ 2 / c_hi) ^ (p / 2) * eps ^ (-p / 2)) * (c₃ * eps ^ (3 - p / 2)) := by ring
  have hsub_lo : c₅ * eps ^ ((6 - p) / 4) ≤
      (Real.exp (p * betaP p * s₁) / p) * lpIntegral p v := by
    have hm := mul_le_mul hexp_pb_lo hLpv_lo (by positivity) (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_right hm hp0.le
    refine (le_of_eq ?_).trans (hdiv.trans_eq (by ring))
    have hexp_eq : eps ^ (p * betaP p / 2) * eps ^ (3 - p) = eps ^ ((6 - p) / 4) := by
      rw [← Real.rpow_add heps_pos]; congr 1; rw [betaP_def]; field_simp [hp0.ne']; ring
    calc c₅ * eps ^ ((6 - p) / 4)
        = (c₁ ^ (p * betaP p / 2) * (c ^ 2 / c_hi) ^ (p / 2) * c₃ *
            (eps ^ (p * betaP p / 2) * eps ^ (3 - p))) / p := by
          rw [hexp_eq]; dsimp only [c₅]; ring
      _ = ((c₁ ^ (p * betaP p / 2) * eps ^ (p * betaP p / 2)) *
            ((c ^ 2 / c_hi) ^ (p / 2) * c₃ * eps ^ (3 - p))) / p := by ring
  have hgap_lt : M₀ * eps < c₅ * eps ^ ((6 - p) / 4) := by
    have hp2_pos : 0 < (p - 2) / 4 := by linarith
    have he_pow : eps ^ ((p - 2) / 4) ≤ c₅ / (2 * M₀) := by
      have hr := Real.rpow_le_rpow heps_pos.le he_small hp2_pos.le
      rwa [← Real.rpow_mul (by positivity),
        show (4 / (p - 2)) * ((p - 2) / 4) = 1 by field_simp [(by linarith : p - 2 ≠ 0)],
        Real.rpow_one] at hr
    have heps_split : eps = eps ^ ((p - 2) / 4) * eps ^ ((6 - p) / 4) := by
      rw [← Real.rpow_add heps_pos, show (p - 2) / 4 + (6 - p) / 4 = 1 by ring, Real.rpow_one]
    have hpos_rpow : 0 < eps ^ ((6 - p) / 4) := Real.rpow_pos_of_pos heps_pos _
    calc M₀ * eps = M₀ * (eps ^ ((p - 2) / 4) * eps ^ ((6 - p) / 4)) := by
          conv_lhs => rw [heps_split]
      _ ≤ M₀ * ((c₅ / (2 * M₀)) * eps ^ ((6 - p) / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right he_pow hpos_rpow.le) hM₀_pos.le
      _ = (c₅ / 2) * eps ^ ((6 - p) / 4) := by field_simp [hM₀_pos.ne']
      _ < c₅ * eps ^ ((6 - p) / 4) := by nlinarith [hc₅_pos, hpos_rpow]
  rw [fiberEnergyPhi_eq_truncFiberPsi_sub]
  change truncFiberPsi a b v s₁ - (Real.exp (p * betaP p * s₁) / p) * lpIntegral p v <
    gammaStar a b
  linarith

/-- Path inclusion bound $\gamma_c \le \gamma_{c,r}$ for $c, K > 0$. -/
theorem mountainPassLevel_le_radialMountainPassLevel {a b p c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    mountainPassLevel a b p c K ≤ radialMountainPassLevel a b p c K := by
  rw [mountainPassLevel_def, radialMountainPassLevel_def]
  exact csInf_le_csInf
    (bddBelow_mountainPassPaths (a := a) (b := b) (c := c) (K := K) (by linarith) hp6.le)
    ((nonempty_radialMountainPassPaths ha hb hp14 hp6 hc hK).image _)
    (image_mono fun _ hh ↦ (radialMountainPassPaths_def _ _ _ _ _ ▸ hh).1)

/-- **Step 3 (radial level, Lemma 3.6):** The radial mountain-pass minimax level
satisfies $\gamma_{c,r} < \gamma^*_c$. -/
theorem radialMountainPassLevel_lt_gammaStar {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    radialMountainPassLevel a b p c (barrierK a b p c) < gammaStar a b := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : 2 ≤ p := by linarith
  set K := barrierK a b p c
  have hK : 0 < K := barrierK_pos ha hp14
  obtain ⟨eps, heps, hlt_star⟩ :=
    exists_normalizedInstanton_fiberEnergyPhi_lt_gammaStar ha hb hp14 hp6 hc
  set v := normalizedInstanton c eps
  have hv_rad_mem := normalizedInstanton_mem_radialMassSphere c heps
  rw [mem_radialMassSphere_iff] at hv_rad_mem
  obtain ⟨s_lo, s_hi, hh_mp, hh_fib⟩ :=
    fiberSegmentPath_mem (K := K) ha hb hp14 hp6 hc hK hv_rad_mem.1
  let h : C(Icc (0 : ℝ) 1, H1R3) := fiberSegmentPath (u := v) s_lo s_hi
  have hh_rad : h ∈ radialMountainPassPaths a b p c K := by
    rw [radialMountainPassPaths_def]
    refine ⟨hh_mp, fun t ↦ ?_⟩
    obtain ⟨s, hs⟩ := hh_fib t
    change TauCeti.IsRadialW1p (fiberSegmentPath (u := v) s_lo s_hi t).1
    rw [hs]
    exact fiberMap_isRadial_iff.mpr hv_rad_mem.2
  have hsup_le : sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) ≤
      fiberEnergyPhi a b p v (fiberMaxTime a b p v) := by
    refine csSup_le ⟨kirchhoffEnergy a b p (h ⟨0, by norm_num, by norm_num⟩),
      ⟨0, by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hh_fib t
    change kirchhoffEnergy a b p (fiberSegmentPath (u := v) s_lo s_hi t) ≤ _
    rw [hs, ← fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0]
    exact fiberEnergyPhi_le_fiberMaxTime ha hb hp14 hp6 hc hv_rad_mem.1 s
  have hinf_le : radialMountainPassLevel a b p c K ≤
      sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) := by
    rw [radialMountainPassLevel_def]
    exact csInf_le (bddBelow_radialMountainPassPaths hp2 hp6.le) ⟨h, hh_rad, rfl⟩
  exact (hinf_le.trans hsup_le).trans_lt hlt_star

/-- **Upper bound for the mountain-pass level (Lemma 3.6, `main.tex:396-499`):**
Under $a, b > 0$, $14/3 \le p < 6$, and $c > 0$, $\gamma_c < \gamma^*_c$. -/
theorem lemma_m_p_l_upbdd {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    mountainPassLevel a b p c (barrierK a b p c) < gammaStar a b :=
  (mountainPassLevel_le_radialMountainPassLevel ha hb hp14 hp6 hc (barrierK_pos ha hp14)).trans_lt
    (radialMountainPassLevel_lt_gammaStar ha hb hp14 hp6 hc)

end MountainPassUpperBound

end Papers.arxiv_2103_07174
