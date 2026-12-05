/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.Profiles

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Stationary Anti-Kink/Kink Profiles and Real-Analytic Shift Map `\eqref{0anti3}`

Formalization of the stationary `2π`-anti-kink/kink soliton family `\eqref{antikink}` and the
associated shift-parameter map `\eqref{0anti3}`–`\eqref{0anti4}` from Section 1 and
Subsections 3.2.1–3.2.2 of Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Scalar anti-kink/kink profiles** (`antiKinkFirst`, `antiKinkOther`, `antiKinkDeriv`),
   reflection identities (`2π - kinkComponent`, `-kinkComponent`), ODE verification, asymptotic
   limits `φ₁(∞) = 2π`, `φ₂(∞) = φ₃(∞) = 0`, membership in `X(Y)`, and `Φ' ∈ H²(Y)`.
2. **Real-analytic shift map** `λ ↦ a₁(λ)` on all of `ℝ` solving `\eqref{0anti3}` via strict
   monotonicity `\eqref{0anti4}`, yielding regimes a)–c) and 1)–3), tail concavity `φ_j'' < 0` on
   `(- (π/2)(c₂ + c₃ - c₁), ∞)`, and uniform `L^∞` potential Lipschitz bounds.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.W1p (halfLineOpens)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2ToH1L halfLineH2Val)

/-! ### 1. Anti-Kink / Kink Profiles `\eqref{antikink}`, ODE, and `X(Y)` Regularity -/

/-- First-edge anti-kink profile `φ₁(x) = 4 arctan (exp ((x - a) / c))` (`\eqref{antikink}`). -/
@[expose] def antiKinkFirst (c a x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp ((x - a) / c))

/-- Equational unfolding of `antiKinkFirst`. -/
theorem antiKinkFirst_def (c a x : ℝ) :
    antiKinkFirst c a x = 4 * Real.arctan (Real.exp ((x - a) / c)) := by
  rw [antiKinkFirst]

/-- Other-edge kink profile `φ_j(x) = 4 arctan (exp ((x - a) / c)) - 2π` (`\eqref{antikink}`). -/
@[expose] def antiKinkOther (c a x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp ((x - a) / c)) - 2 * Real.pi

/-- Equational unfolding of `antiKinkOther`. -/
theorem antiKinkOther_def (c a x : ℝ) :
    antiKinkOther c a x = 4 * Real.arctan (Real.exp ((x - a) / c)) - 2 * Real.pi := by
  rw [antiKinkOther]

/-- Common spatial derivative `φ_j'(x) = (4/c) e^{(x-a)/c} / (1 + e^{2(x-a)/c})`. -/
@[expose] def antiKinkDeriv (c a x : ℝ) : ℝ :=
  -kinkComponentDeriv c a x

/-- Equational unfolding of `antiKinkDeriv`. -/
theorem antiKinkDeriv_def (c a x : ℝ) :
    antiKinkDeriv c a x = -kinkComponentDeriv c a x := by
  rw [antiKinkDeriv]

/-- Exact reflection identity: `antiKinkOther c a x = -kinkComponent c a x`. -/
theorem antiKinkOther_eq_neg_kinkComponent (c a x : ℝ) :
    antiKinkOther c a x = -kinkComponent c a x := by
  rw [antiKinkOther, kinkComponent_def,
    show -(x - a) / c = -((x - a) / c) by ring, Real.exp_neg,
    Real.arctan_inv_of_pos (Real.exp_pos _)]
  ring

/-- Exact reflection identity: `antiKinkFirst c a x = 2π - kinkComponent c a x`. -/
theorem antiKinkFirst_eq_two_pi_sub_kinkComponent (c a x : ℝ) :
    antiKinkFirst c a x = 2 * Real.pi - kinkComponent c a x := by
  have h := antiKinkOther_eq_neg_kinkComponent c a x
  rw [antiKinkOther] at h
  rw [antiKinkFirst]
  linarith

theorem antiKinkDeriv_pos {c : ℝ} (hc : 0 < c) (a x : ℝ) : 0 < antiKinkDeriv c a x :=
  neg_pos.mpr (kinkComponentDeriv_neg hc a x)

theorem hasDerivAt_antiKinkFirst (c a x : ℝ) :
    HasDerivAt (antiKinkFirst c a) (antiKinkDeriv c a x) x := by
  have heq : antiKinkFirst c a = fun t ↦ 2 * Real.pi - kinkComponent c a t :=
    funext (antiKinkFirst_eq_two_pi_sub_kinkComponent c a)
  rw [heq, antiKinkDeriv]
  exact ((hasDerivAt_kinkComponent c a x).const_sub (2 * Real.pi)).congr_deriv (by ring)

theorem hasDerivAt_antiKinkOther (c a x : ℝ) :
    HasDerivAt (antiKinkOther c a) (antiKinkDeriv c a x) x := by
  have heq : antiKinkOther c a = fun t ↦ -kinkComponent c a t :=
    funext (antiKinkOther_eq_neg_kinkComponent c a)
  rw [heq, antiKinkDeriv]
  exact (hasDerivAt_kinkComponent c a x).neg

theorem hasDerivAt_antiKinkDeriv {c : ℝ} (hc : c ≠ 0) (a x : ℝ) :
    HasDerivAt (antiKinkDeriv c a) (-kinkComponentSecondDeriv c a x) x :=
  (hasDerivAt_kinkComponentDeriv hc a x).neg

theorem antiKinkFirst_ode {c : ℝ} (hc : c ≠ 0) (a x : ℝ) :
    -(c ^ 2) * (-kinkComponentSecondDeriv c a x) + Real.sin (antiKinkFirst c a x) = 0 := by
  rw [antiKinkFirst_eq_two_pi_sub_kinkComponent, Real.sin_two_pi_sub]
  linarith [kinkComponent_ode hc a x]

theorem antiKinkOther_ode {c : ℝ} (hc : c ≠ 0) (a x : ℝ) :
    -(c ^ 2) * (-kinkComponentSecondDeriv c a x) + Real.sin (antiKinkOther c a x) = 0 := by
  rw [antiKinkOther_eq_neg_kinkComponent, Real.sin_neg]
  linarith [kinkComponent_ode hc a x]

/-- Asymptotic limit `φ₁(x) → 2π` as `x → +∞` (`c > 0`). -/
theorem tendsto_antiKinkFirst_atTop {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (antiKinkFirst c a) atTop (𝓝 (2 * Real.pi)) := by
  have heq : antiKinkFirst c a = fun t ↦
      2 * Real.pi - 4 * Real.arctan (Real.exp (-(t - a) / c)) :=
    funext (antiKinkFirst_eq_two_pi_sub_kinkComponent c a)
  rw [heq]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - a) / c)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_div_const_atBot_of_pos hc).mpr <|
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
  have hcomp : Tendsto (fun t : ℝ ↦ 4 * Real.arctan (Real.exp (-(t - a) / c))) atTop (𝓝 0) := by
    have hct : Continuous fun u : ℝ ↦ 4 * Real.arctan u := by fun_prop
    rw [show (fun t : ℝ ↦ 4 * Real.arctan (Real.exp (-(t - a) / c))) =
      (fun u ↦ 4 * Real.arctan u) ∘ (fun t ↦ Real.exp (-(t - a) / c)) from rfl]
    simpa only [Real.arctan_zero, mul_zero] using (hct.tendsto 0).comp hexp
  simpa using tendsto_const_nhds.sub hcomp

/-- Asymptotic limit `φ_j(x) → 0` as `x → +∞` (`c > 0`). -/
theorem tendsto_antiKinkOther_atTop {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (antiKinkOther c a) atTop (𝓝 0) := by
  have heq : antiKinkOther c a = fun t ↦ -(4 * Real.arctan (Real.exp (-(t - a) / c))) := by
    ext t; rw [antiKinkOther_eq_neg_kinkComponent, kinkComponent_def]
  rw [heq]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - a) / c)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_div_const_atBot_of_pos hc).mpr <|
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
  have hct : Continuous fun u : ℝ ↦ -(4 * Real.arctan u) := by fun_prop
  rw [show (fun t : ℝ ↦ -(4 * Real.arctan (Real.exp (-(t - a) / c)))) =
    (fun u ↦ -(4 * Real.arctan u)) ∘ (fun t ↦ Real.exp (-(t - a) / c)) from rfl]
  simpa only [Real.arctan_zero, mul_zero, neg_zero] using (hct.tendsto 0).comp hexp

/-- `φ₁` (`antiKinkFirst`) belongs to `H¹_loc(0, ∞)`. -/
theorem isHalfLineH1Loc_antiKinkFirst {c : ℝ} (hc : 0 < c) (b : ℝ) :
    IsHalfLineH1Loc (antiKinkFirst c b) := by
  intro r s _ hrs
  set Ω : Opens ℝ := ⟨Ioo r s, isOpen_Ioo⟩
  have hcont_f : Continuous (antiKinkFirst c b) :=
    (continuous_const.sub (continuous_kinkComponent c b)).congr fun x ↦
      (antiKinkFirst_eq_two_pi_sub_kinkComponent c b x).symm
  have hbound_d : ∀ x : ℝ, ‖antiKinkDeriv c b x‖ ≤ 4 / c := fun x ↦ by
    rw [Real.norm_eq_abs, antiKinkDeriv, abs_neg]
    have hE := Real.exp_pos (-(x - b) / c)
    have h2 : Real.exp (-(x - b) / c) ≤ 1 + (Real.exp (-(x - b) / c)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-(x - b) / c) - 1)]
    rw [kinkComponentDeriv_def, abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hc),
      abs_of_pos hE, abs_of_pos (by positivity : 0 < 1 + (Real.exp (-(x - b) / c)) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hc]
  have hlip : LipschitzWith (4 / c).toNNReal (antiKinkFirst c b) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hasDerivAt_antiKinkFirst c b x).differentiableAt)
      fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
          (hasDerivAt_antiKinkFirst c b x).deriv]
        exact hbound_d x
  have hloc : LocallyLipschitzOn (Ω : Set ℝ) (antiKinkFirst c b) :=
    hlip.locallyLipschitz.locallyLipschitzOn
  have hweak : TauCeti.HasWeakFDerivOn volume Ω (antiKinkFirst c b)
      (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (antiKinkDeriv c b x)) :=
    hloc.hasWeakFDerivOn
      (.of_forall fun x _ ↦ (hasDerivAt_antiKinkFirst c b x).hasFDerivAt)
  have hfin : IsFiniteMeasure (volume.restrict (Ioo r s)) :=
    Real.isFiniteMeasure_restrict_Ioo r s
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f.continuousOn
  have hmem_f : MemLp (antiKinkFirst c b) 2 (volume.restrict (Ioo r s)) :=
    MemLp.of_bound hcont_f.aestronglyMeasurable Cf
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hCf x (Ioo_subset_Icc_self hx))
  have hU_cont : Continuous (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (antiKinkDeriv c b x)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (continuous_kinkComponentDeriv c b).neg
  have hmem_fd : MemLp (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (antiKinkDeriv c b x)) 2 (volume.restrict (Ioo r s)) :=
    MemLp.of_bound hU_cont.aestronglyMeasurable (4 / c)
      (Eventually.of_forall fun x ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply,
          show (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ from rfl,
          ContinuousLinearMap.norm_id, one_mul]
        exact hbound_d x)
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_f hmem_fd hweak
  exact ⟨v, hv⟩

/-- Derivative component `φ_j' ∈ H²(0, ∞)` (`Φ' ∈ H²(Y)`). -/
def antiKinkDerivH2 {c : ℝ} (hc : 0 < c) (a : ℝ) : HalfLineH2 :=
  -kinkComponentDerivH2 hc a

/-- Equational unfolding of `antiKinkDerivH2`. -/
theorem antiKinkDerivH2_def {c : ℝ} (hc : 0 < c) (a : ℝ) :
    antiKinkDerivH2 hc a = -kinkComponentDerivH2 hc a := by
  rw [antiKinkDerivH2]

theorem halfLineH2Val_antiKinkDerivH2 {c : ℝ} (hc : 0 < c) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (antiKinkDerivH2 hc a) x = antiKinkDeriv c a x := by
  rw [antiKinkDerivH2, TauCeti.Wkp.halfLineH2Val_neg,
    halfLineH2Val_kinkComponentDerivH2 hc a hx, antiKinkDeriv]

theorem halfLineH2Deriv_antiKinkDerivH2 {c : ℝ} (hc : 0 < c) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (antiKinkDerivH2 hc a) x = -kinkComponentSecondDeriv c a x := by
  rw [antiKinkDerivH2, TauCeti.Wkp.halfLineH2Deriv_neg,
    halfLineH2Deriv_kinkComponentDerivH2 hc a hx]

/-! ### 2. Anti-Kink Shift Map `\eqref{0anti3}`–`\eqref{0anti4}`, Regimes, and Analyticity -/

/-- Anti-kink shift map `F(y) = ((1+y²)/y) ((∑ c_i) arctan y - (c₂ + c₃)π/2)` (`\eqref{0anti3}`).
-/
@[expose] def antiKinkShiftFun (c : Fin 3 → ℝ) (y : ℝ) : ℝ :=
  ((1 + y ^ 2) / y) * ((c 0 + c 1 + c 2) * Real.arctan y - ((c 1 + c 2) * Real.pi / 2))

/-- Equational unfolding of `antiKinkShiftFun`. -/
theorem antiKinkShiftFun_def (c : Fin 3 → ℝ) (y : ℝ) :
    antiKinkShiftFun c y =
      ((1 + y ^ 2) / y) * ((c 0 + c 1 + c 2) * Real.arctan y - ((c 1 + c 2) * Real.pi / 2)) := by
  rw [antiKinkShiftFun]

theorem antiKinkShiftFun_one (c : Fin 3 → ℝ) :
    antiKinkShiftFun c 1 = -(Real.pi / 2) * (c 1 + c 2 - c 0) := by
  rw [antiKinkShiftFun, one_pow, show (1 + 1 : ℝ) / 1 = 2 by ring, Real.arctan_one]
  ring

theorem hasDerivAt_antiKinkShiftFun (c : Fin 3 → ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (antiKinkShiftFun c)
      ((c 0 + c 1 + c 2) * (1 / y + ((y ^ 2 - 1) / y ^ 2) * (Real.arctan y - Real.pi / 2)) +
        ((c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2) * ((y ^ 2 - 1) / y ^ 2))
      y := by
  unfold antiKinkShiftFun
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) / t) ((y ^ 2 - 1) / y ^ 2) y :=
    ((((hasDerivAt_id y).pow 2).const_add 1).div (hasDerivAt_id y) hy).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (c 0 + c 1 + c 2) * Real.arctan t - (c 1 + c 2) * Real.pi / 2)
      ((c 0 + c 1 + c 2) / (1 + y ^ 2)) y := by
    have h := ((Real.hasDerivAt_arctan y).const_mul (c 0 + c 1 + c 2)).sub_const
      ((c 1 + c 2) * Real.pi / 2)
    exact h.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hy]
  ring

theorem antiKinkShiftFun_deriv_pos {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {y : ℝ} (hy : 0 < y) :
    0 < (c 0 + c 1 + c 2) * (1 / y + ((y ^ 2 - 1) / y ^ 2) * (Real.arctan y - Real.pi / 2)) +
      ((c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2) * ((y ^ 2 - 1) / y ^ 2) := by
  have htheta : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  rcases lt_or_ge y 1 with hy1 | hy1
  · have heq :
        (c 0 + c 1 + c 2) * (1 / y + ((y ^ 2 - 1) / y ^ 2) * (Real.arctan y - Real.pi / 2)) +
          ((c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2) * ((y ^ 2 - 1) / y ^ 2) =
        (c 0 + c 1 + c 2) * (1 / y + ((y ^ 2 - 1) / y ^ 2) * Real.arctan y) +
          ((c 1 + c 2) * Real.pi / 2) * ((1 - y ^ 2) / y ^ 2) := by
      ring
    rw [heq]
    have h1 := kinkShiftRatio_deriv_pos hy
    have hpi : 0 < (c 1 + c 2) * Real.pi / 2 := by
      have hc12 : 0 < c 1 + c 2 := add_pos (hc 1) (hc 2)
      positivity [Real.pi_pos]
    have h2 : 0 ≤ ((c 1 + c 2) * Real.pi / 2) * ((1 - y ^ 2) / y ^ 2) :=
      mul_nonneg hpi.le (div_nonneg (by nlinarith) hy2.le)
    nlinarith
  · have hstep : 0 < 1 / y + ((y ^ 2 - 1) / y ^ 2) * (Real.arctan y - Real.pi / 2) := by
      rw [show Real.arctan y - Real.pi / 2 = -Real.arctan y⁻¹ by
          rw [Real.arctan_inv_of_pos hy]; ring]
      set z := y⁻¹
      have hz_pos : 0 < z := inv_pos.mpr hy
      have hz_le1 : z ≤ 1 := inv_le_one_of_one_le₀ hy1
      have hid : 1 / y + ((y ^ 2 - 1) / y ^ 2) * (-Real.arctan z) =
          z - (1 - z ^ 2) * Real.arctan z := by
        simp only [z]
        field_simp [hy.ne']
        ring
      rw [hid]
      rcases eq_or_lt_of_le hz_le1 with hz1 | hz1
      · rw [hz1]; norm_num
      · have hart : (1 - z ^ 2) * Real.arctan z < (1 - z ^ 2) * z :=
          mul_lt_mul_of_pos_left (Real.arctan_lt_self hz_pos) (by nlinarith)
        have hz3 : 0 < z ^ 3 := pow_pos hz_pos 3
        linarith
    have htail : 0 ≤ ((c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2) *
        ((y ^ 2 - 1) / y ^ 2) := by
      have h0 : 0 ≤ (c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2 := by
        nlinarith [hc 0, Real.pi_pos]
      exact mul_nonneg h0 (div_nonneg (by nlinarith) hy2.le)
    nlinarith

theorem strictMonoOn_antiKinkShiftFun {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    StrictMonoOn (antiKinkShiftFun c) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · refine (((continuousOn_const.add (continuousOn_id.pow 2)) :
        ContinuousOn (fun x : ℝ ↦ 1 + x ^ 2) (Ioi 0)).div continuousOn_id
      (fun _ hy ↦ (mem_Ioi.mp hy).ne')).mul ?_
    exact ((continuous_const.mul Real.continuous_arctan).sub continuous_const).continuousOn
  · intro y hy
    rw [interior_Ioi, mem_Ioi] at hy
    rw [(hasDerivAt_antiKinkShiftFun c hy.ne').deriv]
    exact antiKinkShiftFun_deriv_pos hc hy

theorem tendsto_antiKinkShiftFun_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    Tendsto (antiKinkShiftFun c) (𝓝[>] 0) atBot := by
  have hq : Tendsto (fun y : ℝ ↦ (1 + y ^ 2) / y) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine tendsto_atTop_mono' (𝓝[>] 0) (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_) hinv
    have hy' : 0 < y := mem_Ioi.mp hy
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg y]) hy'.le
  have hfac : Tendsto (fun y : ℝ ↦ (c 0 + c 1 + c 2) * Real.arctan y - (c 1 + c 2) * Real.pi / 2)
      (𝓝[>] 0) (𝓝 (-((c 1 + c 2) * Real.pi / 2))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hct : Continuous fun y : ℝ ↦
        (c 0 + c 1 + c 2) * Real.arctan y - (c 1 + c 2) * Real.pi / 2 := by fun_prop
    simpa [Real.arctan_zero] using hct.tendsto 0
  have hc12 : 0 < c 1 + c 2 := add_pos (hc 1) (hc 2)
  have hneg : -((c 1 + c 2) * Real.pi / 2) < 0 := by linarith [mul_pos hc12 Real.pi_pos]
  exact Filter.Tendsto.atTop_mul_neg hneg hq hfac

theorem tendsto_antiKinkShiftFun_atTop {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    Tendsto (antiKinkShiftFun c) atTop atTop := by
  have hq : Tendsto (fun y : ℝ ↦ (1 + y ^ 2) / y) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_gt_atTop 0 |>.mono fun y hy ↦ ?_) tendsto_id
    change y ≤ (1 + y ^ 2) / y
    rw [le_div_iff₀ hy]; nlinarith
  have hfac : Tendsto (fun y : ℝ ↦ (c 0 + c 1 + c 2) * Real.arctan y - (c 1 + c 2) * Real.pi / 2)
      atTop (𝓝 (c 0 * Real.pi / 2)) := by
    have h1 := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ ↦ (c 0 + c 1 + c 2) * Real.arctan y - (c 1 + c 2) * Real.pi / 2)
        atTop (𝓝 ((c 0 + c 1 + c 2) * (Real.pi / 2) - (c 1 + c 2) * Real.pi / 2)) :=
      (tendsto_const_nhds.mul h1).sub tendsto_const_nhds
    rwa [show (c 0 + c 1 + c 2) * (Real.pi / 2) - (c 1 + c 2) * Real.pi / 2 =
      c 0 * Real.pi / 2 by ring] at h2
  have hc0 : 0 < c 0 := hc 0
  exact Filter.Tendsto.atTop_mul_pos (by positivity [Real.pi_pos]) hq hfac

private lemma exists_unique_antiKinkShiftFun_eq {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (lam : ℝ) : ∃! y : ℝ, 0 < y ∧ antiKinkShiftFun c y = lam := by
  obtain ⟨y₁, hy₁_lt, hy₁⟩ :=
    (((tendsto_antiKinkShiftFun_zero hc).eventually (eventually_lt_atBot lam)).and
      eventually_mem_nhdsWithin).exists
  obtain ⟨y₂, hy₂_gt, hy₂_ge⟩ :=
    (((tendsto_antiKinkShiftFun_atTop hc).eventually (eventually_gt_atTop lam)).and
      (eventually_ge_atTop (y₁ + 1))).exists
  have hcont : ContinuousOn (antiKinkShiftFun c) (Icc y₁ y₂) :=
    (((continuousOn_const.add (continuousOn_id.pow 2)) :
        ContinuousOn (fun x : ℝ ↦ 1 + x ^ 2) (Icc y₁ y₂)).div continuousOn_id
      (fun _ hx ↦ (lt_of_lt_of_le (mem_Ioi.mp hy₁) hx.1).ne')).mul
      ((continuous_const.mul Real.continuous_arctan).sub continuous_const).continuousOn
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by linarith : y₁ ≤ y₂) hcont
    ⟨hy₁_lt.le, hy₂_gt.le⟩
  have hy_pos : 0 < y := lt_of_lt_of_le (mem_Ioi.mp hy₁) hy_mem.1
  refine ⟨y, ⟨hy_pos, hy_eq⟩, fun y' ⟨hy'_pos, hy'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_antiKinkShiftFun hc).injOn hy'_pos hy_pos (hy'_eq.trans hy_eq.symm)

/-- Smooth inverse `y(λ) = exp(-a₁(λ)/c₁)` solving `\eqref{0anti3}` for all `λ ∈ ℝ`. -/
def antiKinkShiftY (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) : ℝ :=
  Classical.choose (exists_unique_antiKinkShiftFun_eq hc lam).exists

/-- Real-analytic shift vector `a_j(λ) = -c_j log(y(λ))` for the anti-kink/kink profile. -/
def antiKinkShiftA (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) : ℝ :=
  -(c j) * Real.log (antiKinkShiftY c hc lam)

/-- Equational unfolding of `antiKinkShiftA`. -/
theorem antiKinkShiftA_def (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    antiKinkShiftA c hc lam j = -(c j) * Real.log (antiKinkShiftY c hc lam) := by
  rw [antiKinkShiftA]

theorem antiKinkShiftY_pos {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    0 < antiKinkShiftY c hc lam :=
  (Classical.choose_spec (exists_unique_antiKinkShiftFun_eq hc lam).exists).1

theorem antiKinkShiftFun_antiKinkShiftY {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    antiKinkShiftFun c (antiKinkShiftY c hc lam) = lam :=
  (Classical.choose_spec (exists_unique_antiKinkShiftFun_eq hc lam).exists).2

theorem antiKinkShiftY_eq_iff {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {y lam : ℝ} (hy : 0 < y) :
    antiKinkShiftY c hc lam = y ↔ antiKinkShiftFun c y = lam := by
  constructor
  · rintro rfl; exact antiKinkShiftFun_antiKinkShiftY hc lam
  · intro h
    exact (exists_unique_antiKinkShiftFun_eq hc lam).unique
      ⟨antiKinkShiftY_pos hc lam, antiKinkShiftFun_antiKinkShiftY hc lam⟩ ⟨hy, h⟩

theorem strictMono_antiKinkShiftY {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    StrictMono (antiKinkShiftY c hc) := by
  intro l₁ l₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_antiKinkShiftFun hc).monotoneOn
    (antiKinkShiftY_pos hc l₂) (antiKinkShiftY_pos hc l₁) hle
  rw [antiKinkShiftFun_antiKinkShiftY, antiKinkShiftFun_antiKinkShiftY] at hmono
  linarith

theorem analyticAt_antiKinkShiftFun (c : Fin 3 → ℝ) {y : ℝ} (hy : y ≠ 0) :
    AnalyticAt ℝ (antiKinkShiftFun c) y := by
  have harc : AnalyticAt ℝ Real.arctan y := (Real.contDiff_arctan (n := ω).contDiffAt).analyticAt
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t ^ 2) / t) y :=
    (analyticAt_const.add (analyticAt_id.pow 2)).div analyticAt_id hy
  exact h1.mul ((analyticAt_const.mul harc).sub analyticAt_const)

theorem analyticAt_antiKinkShiftY {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    AnalyticAt ℝ (antiKinkShiftY c hc) lam := by
  set y := antiKinkShiftY c hc lam
  have hy : 0 < y := antiKinkShiftY_pos hc lam
  have hf : AnalyticAt ℝ (antiKinkShiftFun c) y := analyticAt_antiKinkShiftFun c hy.ne'
  have hderiv : deriv (antiKinkShiftFun c) y ≠ 0 := by
    rw [(hasDerivAt_antiKinkShiftFun c hy.ne').deriv]
    exact (antiKinkShiftFun_deriv_pos hc hy).ne'
  set g := hf.hasStrictDerivAt.localInverse (antiKinkShiftFun c)
    (deriv (antiKinkShiftFun c) y) y hderiv
  have hfu : antiKinkShiftFun c y = lam := antiKinkShiftFun_antiKinkShiftY hc lam
  have hg_an : AnalyticAt ℝ g lam := by
    convert hf.analyticAt_localInverse hderiv
    exact hfu.symm
  have hg_inv : ∀ᶠ l in 𝓝 lam, antiKinkShiftFun c (g l) = l := by
    have hr := hf.hasStrictDerivAt.eventually_right_inverse hderiv
    rwa [hfu] at hr
  have hg_cont : ContinuousAt g lam := hg_an.continuousAt
  have hgl_lam : g lam = y := by
    have hl := (hf.hasStrictDerivAt.eventually_left_inverse hderiv).self_of_nhds
    simpa only [g, hfu] using hl
  have hg_pos : ∀ᶠ l in 𝓝 lam, 0 < g l := by
    rw [← hgl_lam] at hy
    exact hg_cont.tendsto.eventually (Ioi_mem_nhds hy)
  have hev : ∀ᶠ l in 𝓝 lam, g l = antiKinkShiftY c hc l := by
    filter_upwards [hg_pos, hg_inv] with l hgl hrg
    exact ((antiKinkShiftY_eq_iff hc hgl).mpr hrg).symm
  exact hg_an.congr hev

theorem analyticAt_antiKinkShiftA {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    AnalyticAt ℝ (fun l ↦ antiKinkShiftA c hc l j) lam := by
  have hy : AnalyticAt ℝ (antiKinkShiftY c hc) lam := analyticAt_antiKinkShiftY hc lam
  have hlog : AnalyticAt ℝ (fun l ↦ Real.log (antiKinkShiftY c hc l)) lam :=
    (analyticAt_log (antiKinkShiftY_pos hc lam)).comp hy
  exact analyticAt_const.mul hlog

/-- Vector anti-kink/kink profile `Φ_λ(x)` (`\eqref{antikink}`). -/
@[expose] def tricrystalAntiKinkProfile (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    Fin 3 → ℝ → ℝ
  | 0 => antiKinkFirst (c 0) (antiKinkShiftA c hc lam 0)
  | 1 => antiKinkOther (c 1) (antiKinkShiftA c hc lam 1)
  | 2 => antiKinkOther (c 2) (antiKinkShiftA c hc lam 2)

@[simp] theorem tricrystalAntiKinkProfile_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    tricrystalAntiKinkProfile c hc lam 0 = antiKinkFirst (c 0) (antiKinkShiftA c hc lam 0) :=
  rfl

@[simp] theorem tricrystalAntiKinkProfile_one {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    tricrystalAntiKinkProfile c hc lam 1 = antiKinkOther (c 1) (antiKinkShiftA c hc lam 1) :=
  rfl

@[simp] theorem tricrystalAntiKinkProfile_two {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    tricrystalAntiKinkProfile c hc lam 2 = antiKinkOther (c 2) (antiKinkShiftA c hc lam 2) :=
  rfl

theorem tricrystalAntiKinkProfile_inX {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    IsInTricrystalX (tricrystalAntiKinkProfile c hc lam) := by
  refine ⟨isHalfLineH1Loc_antiKinkFirst (hc 0) _, ?_, ?_⟩
  · refine ⟨-(halfLineH2ToH1L (kinkComponentH2 (hc 1) (antiKinkShiftA c hc lam 1))), ?_⟩
    rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]
    have h1 := TauCeti.Wkp.value_ae_eq_halfLineH2Val
      (kinkComponentH2 (hc 1) (antiKinkShiftA c hc lam 1))
    rw [← Wkp.value_lowerOrder_one, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder] at h1
    filter_upwards [Lp.coeFn_neg
        (W1p.value (halfLineH2ToH1L (kinkComponentH2 (hc 1) (antiKinkShiftA c hc lam 1)))),
      h1, ae_restrict_mem measurableSet_Ioi] with x hneg hval hx
    rw [hneg, Pi.neg_apply, hval, halfLineH2Val_kinkComponentH2 _ _ hx.le]
    exact (antiKinkOther_eq_neg_kinkComponent _ _ _).symm
  · refine ⟨-(halfLineH2ToH1L (kinkComponentH2 (hc 2) (antiKinkShiftA c hc lam 2))), ?_⟩
    rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]
    have h1 := TauCeti.Wkp.value_ae_eq_halfLineH2Val
      (kinkComponentH2 (hc 2) (antiKinkShiftA c hc lam 2))
    rw [← Wkp.value_lowerOrder_one, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder] at h1
    filter_upwards [Lp.coeFn_neg
        (W1p.value (halfLineH2ToH1L (kinkComponentH2 (hc 2) (antiKinkShiftA c hc lam 2)))),
      h1, ae_restrict_mem measurableSet_Ioi] with x hneg hval hx
    rw [hneg, Pi.neg_apply, hval, halfLineH2Val_kinkComponentH2 _ _ hx.le]
    exact (antiKinkOther_eq_neg_kinkComponent _ _ _).symm

/-- Boundary δ'-conditions `\eqref{bcIIfam}` at the vertex `x = 0` for `tricrystalAntiKinkProfile`.
-/
theorem tricrystalAntiKinkProfile_bc {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (∀ j : Fin 3,
      c j * antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0 =
        4 * antiKinkShiftY c hc lam / (1 + (antiKinkShiftY c hc lam) ^ 2)) ∧
    ∑ j : Fin 3, c j * tricrystalAntiKinkProfile c hc lam j 0 =
      lam * (c 0 * antiKinkDeriv (c 0) (antiKinkShiftA c hc lam 0) 0) := by
  have hE : ∀ j : Fin 3,
      Real.exp (-antiKinkShiftA c hc lam j / c j) = antiKinkShiftY c hc lam := fun j ↦ by
    rw [antiKinkShiftA, neg_mul, neg_neg, mul_div_cancel_left₀ _ (hc j).ne',
      Real.exp_log (antiKinkShiftY_pos hc lam)]
  have hderiv : ∀ j : Fin 3,
      c j * antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0 =
        4 * antiKinkShiftY c hc lam / (1 + (antiKinkShiftY c hc lam) ^ 2) := fun j ↦ by
    rw [antiKinkDeriv, mul_neg, mul_kinkComponentDeriv_zero (hc j).ne']
    have hE' : Real.exp (antiKinkShiftA c hc lam j / c j) = (antiKinkShiftY c hc lam)⁻¹ := by
      rw [← hE j, ← Real.exp_neg, neg_div, neg_neg]
    rw [hE']
    have hy := (antiKinkShiftY_pos hc lam).ne'
    field_simp [hy]; ring
  refine ⟨hderiv, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [tricrystalAntiKinkProfile, antiKinkFirst, antiKinkOther, zero_sub]
  rw [hE 0, hE 1, hE 2, hderiv 0]
  have hy := antiKShiftY_pos_of hc lam
  have hden : 1 + (antiKinkShiftY c hc lam) ^ 2 ≠ 0 := by positivity
  have hEq := antiKinkShiftFun_antiKinkShiftY hc lam
  rw [antiKinkShiftFun] at hEq
  calc c 0 * (4 * Real.arctan (antiKinkShiftY c hc lam)) +
        c 1 * (4 * Real.arctan (antiKinkShiftY c hc lam) - 2 * Real.pi) +
        c 2 * (4 * Real.arctan (antiKinkShiftY c hc lam) - 2 * Real.pi)
      = 4 * (antiKinkShiftY c hc lam / (1 + (antiKinkShiftY c hc lam) ^ 2)) *
          (((1 + (antiKinkShiftY c hc lam) ^ 2) / antiKinkShiftY c hc lam) *
            ((c 0 + c 1 + c 2) * Real.arctan (antiKinkShiftY c hc lam) -
              ((c 1 + c 2) * Real.pi / 2))) := by
          field_simp [hy.ne', hden]; ring
    _ = lam * (4 * antiKinkShiftY c hc lam / (1 + (antiKinkShiftY c hc lam) ^ 2)) := by
          rw [hEq]; ring
where
  antiKShiftY_pos_of (hc' : ∀ j, 0 < c j) (l : ℝ) : 0 < antiKinkShiftY c hc' l :=
    antiKinkShiftY_pos hc' l

/-- Anti-kink shift sign regimes a)–c) from Subsection 3.2.1. -/
theorem antiKinkShift_regimes {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (lam = -(Real.pi / 2) * (c 1 + c 2 - c 0) ↔ antiKinkShiftA c hc lam 0 = 0) ∧
    (lam < -(Real.pi / 2) * (c 1 + c 2 - c 0) ↔ 0 < antiKinkShiftA c hc lam 0) ∧
    (-(Real.pi / 2) * (c 1 + c 2 - c 0) < lam ↔ antiKinkShiftA c hc lam 0 < 0) := by
  have hy1 : antiKinkShiftY c hc (-(Real.pi / 2) * (c 1 + c 2 - c 0)) = 1 :=
    (antiKinkShiftY_eq_iff hc one_pos).mpr (antiKinkShiftFun_one c)
  have hlog : ∀ y : ℝ, 0 < y →
      (-(c 0) * Real.log y = 0 ↔ y = 1) ∧
      (0 < -(c 0) * Real.log y ↔ y < 1) ∧
      (-(c 0) * Real.log y < 0 ↔ 1 < y) := fun y hy ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right (hc 0).ne', Real.log_eq_zero]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hy.ne') (fun h' ↦ h'.resolve_right (by linarith)),
        fun h ↦ Or.inr (Or.inl h)⟩
    · rw [neg_mul, Right.neg_pos_iff, mul_neg_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ (Real.log_neg_iff hy).mp h2)
          (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr (hc 0).le)),
        fun h ↦ Or.inl ⟨hc 0, Real.log_neg hy h⟩⟩
    · rw [neg_mul, Left.neg_neg_iff, mul_pos_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ (Real.log_pos_iff hy.le).mp h2)
          (fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr (hc 0).le)),
        fun h ↦ Or.inl ⟨hc 0, Real.log_pos h⟩⟩
  have hL := hlog (antiKinkShiftY c hc lam) (antiKinkShiftY_pos hc lam)
  have hsm := strictMono_antiKinkShiftY hc
  refine ⟨?_, ?_, ?_⟩
  · rw [antiKinkShiftA, hL.1, ← hy1]
    exact hsm.injective.eq_iff.symm
  · rw [antiKinkShiftA, hL.2.1, ← hy1]
    exact hsm.lt_iff_lt.symm
  · rw [antiKinkShiftA, hL.2.2, ← hy1]
    exact hsm.lt_iff_lt.symm

/-- Anti-kink/kink profile threshold regime `1)` from Subsection 3.2.1: at
`λ = -(π/2)(c₂ + c₃ - c₁)`, all shifts vanish (`a_j = 0`), `φ₁(0) = π`, `φ₂(0) = φ₃(0) = -π`,
`φ_j''(0) = 0`, and `φ_j''(x) < 0` for all `x > 0`. -/
theorem antiKink_regime_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    let lam := -(Real.pi / 2) * (c 1 + c 2 - c 0)
    (∀ j : Fin 3, antiKinkShiftA c hc lam j = 0) ∧
      tricrystalAntiKinkProfile c hc lam 0 0 = Real.pi ∧
      tricrystalAntiKinkProfile c hc lam 1 0 = -Real.pi ∧
      tricrystalAntiKinkProfile c hc lam 2 0 = -Real.pi ∧
      (∀ j : Fin 3, -kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0 = 0) ∧
      (∀ j : Fin 3, ∀ x > 0,
        -kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) x < 0) := by
  dsimp only
  set lam := -(Real.pi / 2) * (c 1 + c 2 - c 0)
  have hy1 : antiKinkShiftY c hc lam = 1 :=
    (antiKinkShiftY_eq_iff hc one_pos).mpr (antiKinkShiftFun_one c)
  have ha : ∀ j : Fin 3, antiKinkShiftA c hc lam j = 0 := fun j ↦ by
    rw [antiKinkShiftA, hy1, Real.log_one, mul_zero]
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tricrystalAntiKinkProfile_zero, ha 0, antiKinkFirst_def]
    norm_num [Real.arctan_one]
    ring
  · rw [tricrystalAntiKinkProfile_one, ha 1, antiKinkOther_def]
    norm_num [Real.arctan_one]
    ring
  · rw [tricrystalAntiKinkProfile_two, ha 2, antiKinkOther_def]
    norm_num [Real.arctan_one]
    ring
  · intro j
    rw [ha j, kinkComponentSecondDeriv_eq]
    simp [sub_self, Real.exp_zero]
  · intro j x hx
    rw [ha j, kinkComponentSecondDeriv_eq]
    have hcj := hc j
    have hE_pos : 0 < Real.exp (-(x - 0) / c j) := Real.exp_pos _
    have hE_lt1 : Real.exp (-(x - 0) / c j) < 1 := by
      rw [Real.exp_lt_one_iff, sub_zero, div_neg_iff]
      exact Or.inr ⟨by linarith, hcj⟩
    have hpos : 0 < 4 * Real.exp (-(x - 0) / c j) *
        (1 - Real.exp (-(x - 0) / c j) ^ 2) := by
      have h1 : 0 < 1 - Real.exp (-(x - 0) / c j) ^ 2 := by nlinarith
      positivity
    exact neg_lt_zero.mpr (div_pos hpos (by positivity))

/-- Anti-kink/kink profile bump regime `2)` from Subsection 3.2.1: for
`λ < -(π/2)(c₂ + c₃ - c₁)`, all shifts are positive (`a_j > 0`), each component inflection point
occurs at `a_j` (`φ_j''(a_j) = 0`), `φ_j''(0) > 0`, `φ₁(0) ∈ (0, π)`, and
`φ₂(0) = φ₃(0) ∈ (-2π, -π)` (note the typographical `φ_i''(a_1)` and `(-π, -2π)` in the
source text). -/
theorem antiKink_regime_bump {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(Real.pi / 2) * (c 1 + c 2 - c 0)) :
    (∀ j : Fin 3, 0 < antiKinkShiftA c hc lam j) ∧
      (∀ j : Fin 3,
        -kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j)
          (antiKinkShiftA c hc lam j) = 0) ∧
      (∀ j : Fin 3,
        0 < -kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0) ∧
      tricrystalAntiKinkProfile c hc lam 0 0 ∈ Ioo 0 Real.pi ∧
      tricrystalAntiKinkProfile c hc lam 1 0 ∈ Ioo (-2 * Real.pi) (-Real.pi) ∧
      tricrystalAntiKinkProfile c hc lam 2 0 ∈ Ioo (-2 * Real.pi) (-Real.pi) ∧
      tricrystalAntiKinkProfile c hc lam 1 0 = tricrystalAntiKinkProfile c hc lam 2 0 := by
  have hy_pos : 0 < antiKinkShiftY c hc lam := antiKinkShiftY_pos hc lam
  have ha0 : 0 < antiKinkShiftA c hc lam 0 := (antiKinkShift_regimes hc lam).2.1.mp hlam
  have hlog_neg : Real.log (antiKinkShiftY c hc lam) < 0 := by
    have h0 : antiKinkShiftA c hc lam 0 = -(c 0) * Real.log (antiKinkShiftY c hc lam) := rfl
    nlinarith [hc 0]
  have hy_lt1 : antiKinkShiftY c hc lam < 1 := (Real.log_neg_iff hy_pos).mp hlog_neg
  have hE0 : ∀ j : Fin 3, Real.exp ((0 - antiKinkShiftA c hc lam j) / c j) =
      antiKinkShiftY c hc lam := fun j ↦ by
    rw [zero_sub, antiKinkShiftA, neg_mul, neg_neg, mul_div_cancel_left₀ _ (hc j).ne',
      Real.exp_log hy_pos]
  have harc_pos : 0 < Real.arctan (antiKinkShiftY c hc lam) := by
    simpa [Real.arctan_zero] using Real.arctan_strictMono hy_pos
  have harc_lt : Real.arctan (antiKinkShiftY c hc lam) < Real.pi / 4 := by
    simpa [Real.arctan_one] using Real.arctan_strictMono hy_lt1
  have ha_pos : ∀ j : Fin 3, 0 < antiKinkShiftA c hc lam j := fun j ↦ by
    rw [antiKinkShiftA]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hc j)) hlog_neg
  refine ⟨ha_pos, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [kinkComponentSecondDeriv_eq]
    simp [sub_self, Real.exp_zero]
  · rw [kinkComponentSecondDeriv_eq]
    have hcj := hc j
    have hE_pos : 0 < Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) := Real.exp_pos _
    have hE_gt1 : 1 < Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) := by
      rw [Real.one_lt_exp_iff, zero_sub, neg_neg]
      exact div_pos (ha_pos j) hcj
    have hneg : 4 * Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) *
        (1 - Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) ^ 2) < 0 := by
      have h1 : 1 - Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) ^ 2 < 0 := by nlinarith
      nlinarith
    exact neg_pos.mpr (div_neg_of_neg_of_pos hneg (by positivity))
  · rw [tricrystalAntiKinkProfile_zero, antiKinkFirst_def, hE0 0]
    exact ⟨by linarith, by linarith⟩
  · rw [tricrystalAntiKinkProfile_one, antiKinkOther_def, hE0 1]
    exact ⟨by linarith, by linarith⟩
  · rw [tricrystalAntiKinkProfile_two, antiKinkOther_def, hE0 2]
    exact ⟨by linarith, by linarith⟩
  · rw [tricrystalAntiKinkProfile_one, tricrystalAntiKinkProfile_two,
      antiKinkOther_def, antiKinkOther_def, hE0 1, hE0 2]

/-- Tail regime 3): for `λ > -(π/2)(c₂ + c₃ - c₁)`, `a_j < 0` and `φ_j''(x) < 0` for all `x ≥ 0`. -/
theorem antiKink_secondDeriv_neg_of_tail {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : -(Real.pi / 2) * (c 1 + c 2 - c 0) < lam) (j : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    -kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) x < 0 := by
  have ha0 : antiKinkShiftA c hc lam 0 < 0 := (antiKinkShift_regimes hc lam).2.2.mp hlam
  have hy_gt1 : 1 < antiKinkShiftY c hc lam := by
    have hneg : 0 < Real.log (antiKinkShiftY c hc lam) := by
      have ha_eq : antiKinkShiftA c hc lam 0 = -(c 0) * Real.log (antiKinkShiftY c hc lam) := rfl
      nlinarith [hc 0]
    exact (Real.log_pos_iff (antiKinkShiftY_pos hc lam).le).mp hneg
  have hE_lt1 : Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) < 1 := by
    have ha_eq : antiKinkShiftA c hc lam j / c j = -Real.log (antiKinkShiftY c hc lam) := by
      rw [antiKinkShiftA, neg_mul, neg_div, mul_div_cancel_left₀ _ (hc j).ne']
    rw [Real.exp_lt_one_iff, show -(x - antiKinkShiftA c hc lam j) / c j =
      -(x / c j) + antiKinkShiftA c hc lam j / c j by ring, ha_eq]
    linarith [div_nonneg hx (hc j).le, Real.log_pos hy_gt1]
  have hE_pos : 0 < Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) := Real.exp_pos _
  have hcj := hc j
  rw [kinkComponentSecondDeriv_eq, show -(4 * Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) *
      (1 - Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) ^ 2) /
      (c j ^ 2 * (1 + Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) ^ 2) ^ 2)) =
    -(4 * Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) *
      (1 - Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) ^ 2)) /
      (c j ^ 2 * (1 + Real.exp (-(x - antiKinkShiftA c hc lam j) / c j) ^ 2) ^ 2) by ring]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem abs_cos_antiKinkFirst_sub_le {c : ℝ} (hc : 0 < c) (a₁ a₀ x : ℝ) :
    |Real.cos (antiKinkFirst c a₁ x) - Real.cos (antiKinkFirst c a₀ x)| ≤
      (2 / c) * |a₁ - a₀| := by
  rw [antiKinkFirst_eq_two_pi_sub_kinkComponent, antiKinkFirst_eq_two_pi_sub_kinkComponent,
    Real.cos_two_pi_sub, Real.cos_two_pi_sub]
  exact abs_cos_kinkComponent_sub_le hc a₁ a₀ x

theorem abs_cos_antiKinkOther_sub_le {c : ℝ} (hc : 0 < c) (a₁ a₀ x : ℝ) :
    |Real.cos (antiKinkOther c a₁ x) - Real.cos (antiKinkOther c a₀ x)| ≤
      (2 / c) * |a₁ - a₀| := by
  rw [antiKinkOther_eq_neg_kinkComponent, antiKinkOther_eq_neg_kinkComponent,
    Real.cos_neg, Real.cos_neg]
  exact abs_cos_kinkComponent_sub_le hc a₁ a₀ x

private lemma analyticAt_kinkComponent_shift (c b₀ x : ℝ) :
    AnalyticAt ℝ (fun b ↦ kinkComponent c b x) b₀ := by
  have heq : (fun b ↦ kinkComponent c b x) =
      fun b ↦ 4 * Real.arctan (Real.exp (-(x - b) / c)) :=
    funext fun b ↦ kinkComponent_def c b x
  rw [heq]
  have hexp : AnalyticAt ℝ (fun b : ℝ ↦ Real.exp (-(x - b) / c)) b₀ :=
    (Real.contDiff_exp (n := ω).contDiffAt).analyticAt.comp
      (((analyticAt_const.sub analyticAt_id).neg).mul analyticAt_const)
  have harc : AnalyticAt ℝ Real.arctan (Real.exp (-(x - b₀) / c)) :=
    (Real.contDiff_arctan (n := ω).contDiffAt).analyticAt
  exact analyticAt_const.mul (harc.fun_comp (f := fun b ↦ Real.exp (-(x - b) / c)) hexp)

/-- Real-analyticity in `λ ∈ ℝ` of `λ ↦ φ_j(x; λ)` at each spatial point `x`. -/
theorem analyticAt_tricrystalAntiKinkProfile_param {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (lam : ℝ) (j : Fin 3) (x : ℝ) :
    AnalyticAt ℝ (fun l ↦ tricrystalAntiKinkProfile c hc l j x) lam := by
  have hk (i : Fin 3) :
      AnalyticAt ℝ (fun l ↦ kinkComponent (c i) (antiKinkShiftA c hc l i) x) lam :=
    (analyticAt_kinkComponent_shift (c i) (antiKinkShiftA c hc lam i) x).fun_comp
      (f := fun l ↦ antiKinkShiftA c hc l i) (analyticAt_antiKinkShiftA hc lam i)
  match j with
  | 0 =>
    have heq : (fun l ↦ tricrystalAntiKinkProfile c hc l 0 x) =
        fun l ↦ 2 * Real.pi - kinkComponent (c 0) (antiKinkShiftA c hc l 0) x := by
      ext l
      rw [tricrystalAntiKinkProfile_zero, antiKinkFirst_eq_two_pi_sub_kinkComponent]
    rw [heq]
    exact analyticAt_const.sub (hk 0)
  | 1 =>
    have heq : (fun l ↦ tricrystalAntiKinkProfile c hc l 1 x) =
        fun l ↦ -kinkComponent (c 1) (antiKinkShiftA c hc l 1) x := by
      ext l
      rw [tricrystalAntiKinkProfile_one, antiKinkOther_eq_neg_kinkComponent]
    rw [heq]
    exact (hk 1).neg
  | 2 =>
    have heq : (fun l ↦ tricrystalAntiKinkProfile c hc l 2 x) =
        fun l ↦ -kinkComponent (c 2) (antiKinkShiftA c hc l 2) x := by
      ext l
      rw [tricrystalAntiKinkProfile_two, antiKinkOther_eq_neg_kinkComponent]
    rw [heq]
    exact (hk 2).neg

/-- Each component `φ_j` of `tricrystalAntiKinkProfile` solves `-c_j² φ_j'' + sin φ_j = 0`. -/
theorem tricrystalAntiKinkProfile_stationary_ode {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (lam : ℝ) (j : Fin 3) (x : ℝ) :
    -(c j ^ 2) * (-kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) x) +
      Real.sin (tricrystalAntiKinkProfile c hc lam j x) = 0 := by
  match j with
  | 0 =>
    simp only [tricrystalAntiKinkProfile_zero]
    exact antiKinkFirst_ode (hc 0).ne' (antiKinkShiftA c hc lam 0) x
  | 1 =>
    simp only [tricrystalAntiKinkProfile_one]
    exact antiKinkOther_ode (hc 1).ne' (antiKinkShiftA c hc lam 1) x
  | 2 =>
    simp only [tricrystalAntiKinkProfile_two]
    exact antiKinkOther_ode (hc 2).ne' (antiKinkShiftA c hc lam 2) x

/-- Asymptotic boundary sum `∑_{j=0}^2 φ_j(x; λ) → 2π` as `x → +∞`. -/
theorem tricrystalAntiKinkProfile_asymptotic_sum {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    Tendsto (fun x : ℝ ↦ ∑ j : Fin 3, tricrystalAntiKinkProfile c hc lam j x)
      atTop (𝓝 (2 * Real.pi)) := by
  simp_rw [Fin.sum_univ_three, tricrystalAntiKinkProfile_zero, tricrystalAntiKinkProfile_one,
    tricrystalAntiKinkProfile_two]
  have h := ((tendsto_antiKinkFirst_atTop (hc 0) (antiKinkShiftA c hc lam 0)).add
    (tendsto_antiKinkOther_atTop (hc 1) (antiKinkShiftA c hc lam 1))).add
    (tendsto_antiKinkOther_atTop (hc 2) (antiKinkShiftA c hc lam 2))
  simpa only [add_zero] using h

/-- Unconditional non-degenerate witness for the anti-kink/kink soliton family at distinct edge
velocities `c = ![1, 2, 3]` and `λ = -1`, exhibiting `X(Y)` membership, δ'-boundary conditions
`\eqref{bcIIfam}`, the stationary sine-Gordon ODE, and asymptotic sum `2π`. -/
theorem tricrystalAntiKinkProfile_nonempty_witness :
    let c : Fin 3 → ℝ := ![1, 2, 3]
    let lam : ℝ := -1
    ∃ hc : ∀ j, 0 < c j,
      IsInTricrystalX (tricrystalAntiKinkProfile c hc lam) ∧
      ((∀ j : Fin 3,
        c j * antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0 =
          4 * antiKinkShiftY c hc lam / (1 + (antiKinkShiftY c hc lam) ^ 2)) ∧
       ∑ j : Fin 3, c j * tricrystalAntiKinkProfile c hc lam j 0 =
         lam * (c 0 * antiKinkDeriv (c 0) (antiKinkShiftA c hc lam 0) 0)) ∧
      (∀ (j : Fin 3) (x : ℝ),
        -(c j ^ 2) * (-kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) x) +
          Real.sin (tricrystalAntiKinkProfile c hc lam j x) = 0) ∧
      Tendsto (fun x : ℝ ↦ ∑ j : Fin 3, tricrystalAntiKinkProfile c hc lam j x)
        atTop (𝓝 (2 * Real.pi)) := by
  intro c lam
  have hc : ∀ j, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  exact ⟨hc, tricrystalAntiKinkProfile_inX hc lam, tricrystalAntiKinkProfile_bc hc lam,
    tricrystalAntiKinkProfile_stationary_ode hc lam,
    tricrystalAntiKinkProfile_asymptotic_sum hc lam⟩

end Papers.arxiv_2104_09911

end
