module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation
   in Soma", arXiv:2109.14095 (v1), https://arxiv.org/abs/2109.14095. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14095.Backstepping
public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Lyapunov
public import Papers.arxiv_2109_14095.Model
public import Papers.arxiv_2109_14095.SublevelBounds
public import Papers.arxiv_2109_14095.TargetSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_14095.PoincareAgmon
import Papers.arxiv_2109_14095.Volterra

/-!
# $H_1$ Norm Equivalence, Invariant Lyapunov Decay, and Local Exponential Stability

Formalization of the uniform $H_1$ norm equivalence between `h1ErrorNormSq` and `lyapunovTotal`,
target-system exponential Lyapunov decay (``), the main closed-loop local
exponential stability theorem, additional source-errata counterexamples, and concrete biological
non-vacuity benchmarks of Cenk Demir, Shumon Koga, and Miroslav Krstic, *Neuron Growth Control by
PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma* (`arXiv:2109.14095v1`,
`final_CDC_draft.tex`).

## Main declarations

- **Uniform $H_1$ Norm Equivalence**: `exists_lyapunovTotal_le_mul_h1ErrorNormSq`,
  `exists_h1ErrorNormSq_le_mul_lyapunovTotal`.
- **Target-System Exponential Decay (``)**: `lyapunov_exp_decay_lemma3_of_weights`,
  `lyapunov_exp_decay_lemma3`.
- **Closed-Loop Local Exponential Stability**: `local_exponential_stability_of_hurwitz`,
  `local_exponential_stability`.
- **Errata & Biological Non-Vacuity Witnesses**: `errata_target_pde_minus_sign_mismatch`,
  `errata_invPhiKernel_negated_ode_mismatch`, `isClosedLoopSol_zero`,
  `unitAxonParams_closedLoop_nonvacuous`, `tableOneParams_closedLoop_nonvacuous`,
  `exists_nonzero_sublevel_state_tableOneParams`.

## Source correspondence

- Section 4, main theorem (lines 525--531): `local_exponential_stability_of_hurwitz`,
  `local_exponential_stability`.
- Section 4.1 & 4.4 (lines 535--542, 745--760, ``):
  `exists_lyapunovTotal_le_mul_h1ErrorNormSq`, `exists_h1ErrorNormSq_le_mul_lyapunovTotal`,
  `lyapunov_exp_decay_lemma3_of_weights`, `lyapunov_exp_decay_lemma3`.
- Section 3.1, 3.2 & Section 5 (``, ``--``,
  ``): `errata_target_pde_minus_sign_mismatch`,
  `errata_invPhiKernel_negated_ode_mismatch`, `tableOneParams_closedLoop_nonvacuous`.

## Formalization Notes

1. Equation `\eqref{tar-PDE}` (line 350) prints `-\dot{l}(t) F(x, X(t))` whereas differentiating
   `\eqref{bkst}` gives `+\dot{l}(t) F(x, X(t))` (`errata_target_pde_minus_sign_mismatch`).
2. Equations `\eqref{eqn:inv-ker-1}`--`\eqref{eqn:inv-ker-6}` (lines 452--453) print `+a \varphi'`
   and `+(g I + A + B K^\top) \varphi^\top` instead of `-a \varphi'` and
   `-\varphi^\top (g I + A + B K^\top)` (`errata_invPhiKernel_negated_ode_mismatch`).
3. See `README.md#formalization-notes` and `SublevelBounds.lean` for the remaining sign and
   constant discrepancies.
-/

public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open Function (uncurry)
open ContinuousLinearMap (fst snd)
open scoped Matrix

/-! ### 1. Uniform $H_1$ Norm Equivalence -/

section H1NormEquivalence

private lemma dotProduct_self_nonneg_fin2 (v : Fin 2 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma backsteppingKernel_diag_eq (p : AxonParameters) (K : Fin 2 → ℝ) (x : ℝ) :
    backsteppingKernel p K x x = -(1 / p.D) * (p.vecC ⬝ᵥ p.vecB) := by
  rw [backsteppingKernel_def, sub_self, phiKernel_zero]

private lemma sq_sum_four_le (s1 s2 s3 s4 : ℝ) :
    (s1 + s2 + s3 + s4) ^ 2 ≤ 4 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2) := by
  nlinarith [sq_nonneg (s1 - s2), sq_nonneg (s1 - s3), sq_nonneg (s1 - s4),
    sq_nonneg (s2 - s3), sq_nonneg (s2 - s4), sq_nonneg (s3 - s4)]

private lemma integral_volterra_sq_le {f a b : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {V : ℝ → Fin 2 → ℝ}
    {X : Fin 2 → ℝ} {c l lbar CG CV : ℝ} (hl : 0 ≤ l) (hllb : l ≤ lbar) (hCG : 0 ≤ CG)
    (hCV : 0 ≤ CV) (hf_c : ContinuousOn f (Icc 0 l)) (ha_c : ContinuousOn a (Icc 0 l))
    (hb_c : ContinuousOn b (Icc 0 l)) (hG_c : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2)
    (hf_eq : ∀ x ∈ Icc 0 l, f x = a x + c * b x + (∫ y in x..l, G x y * b y) + V (x - l) ⬝ᵥ X)
    (hG_bd : ∀ x ∈ Icc 0 lbar, ∀ y ∈ Icc 0 lbar, |G x y| ≤ CG)
    (hV_bd : ∀ s ∈ Icc (-lbar) 0, V s ⬝ᵥ V s ≤ CV) :
    ∫ x in (0 : ℝ)..l, f x ^ 2 ≤ 4 * (∫ x in (0 : ℝ)..l, a x ^ 2) +
      (4 * c ^ 2 + 4 * lbar ^ 2 * CG ^ 2) * (∫ x in (0 : ℝ)..l, b x ^ 2) +
      4 * lbar * CV * (X ⬝ᵥ X) := by
  have hint_b : IntervalIntegrable (fun y ↦ b y ^ 2) volume 0 l :=
    (hb_c.pow 2).intervalIntegrable_of_Icc hl
  have hpt : ∀ x ∈ Icc 0 l, f x ^ 2 ≤ 4 * a x ^ 2 + 4 * c ^ 2 * b x ^ 2 +
      (4 * lbar * CG ^ 2 * (∫ y in (0 : ℝ)..l, b y ^ 2) + 4 * CV * (X ⬝ᵥ X)) := by
    intro x hx; rw [hf_eq x hx]
    have h4 := sq_sum_four_le (a x) (c * b x) (∫ y in x..l, G x y * b y) (V (x - l) ⬝ᵥ X)
    have hGx_c : ContinuousOn (fun y ↦ G x y) (Icc x l) :=
      (hG_c.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hcs := sq_intervalIntegral_mul_le_of_continuousOn hx.2 hGx_c
      (hb_c.mono (Icc_subset_Icc_left hx.1))
    have hGsq : ∫ y in x..l, G x y ^ 2 ≤ lbar * CG ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hx.2 ((hGx_c.pow 2).intervalIntegrable_of_Icc
        hx.2) (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ CG ^ 2) volume x l)
        fun y hy ↦ by
          dsimp only [Pi.pow_apply]
          have := hG_bd x ⟨hx.1, hx.2.trans hllb⟩ y ⟨hx.1.trans hy.1, hy.2.trans hllb⟩
          nlinarith [sq_abs (G x y), abs_nonneg (G x y)]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg CG))
    have hb_sub : ∫ y in x..l, b y ^ 2 ≤ ∫ y in (0 : ℝ)..l, b y ^ 2 :=
      intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_b
    have hb0 : 0 ≤ ∫ y in x..l, b y ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
    have hI : (∫ y in x..l, G x y * b y) ^ 2 ≤ lbar * CG ^ 2 * ∫ y in (0 : ℝ)..l, b y ^ 2 :=
      hcs.trans (mul_le_mul hGsq hb_sub hb0 (mul_nonneg (hl.trans hllb) (sq_nonneg CG)))
    have hV : (V (x - l) ⬝ᵥ X) ^ 2 ≤ CV * (X ⬝ᵥ X) :=
      (sq_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_right
        (hV_bd (x - l) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (dotProduct_self_nonneg_fin2 X))
    nlinarith [show (c * b x) ^ 2 = c ^ 2 * b x ^ 2 by ring]
  have hf_int := (hf_c.pow 2).intervalIntegrable_of_Icc (μ := volume) hl
  have ha_int := ((ha_c.pow 2).const_mul 4).intervalIntegrable_of_Icc (μ := volume) hl
  have hb_int := ((hb_c.pow 2).const_mul (4 * c ^ 2)).intervalIntegrable_of_Icc (μ := volume) hl
  have hc_int : IntervalIntegrable
      (fun _ : ℝ ↦ 4 * lbar * CG ^ 2 * (∫ y in (0 : ℝ)..l, b y ^ 2) + 4 * CV * (X ⬝ᵥ X))
      volume 0 l := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hl hf_int ((ha_int.add hb_int).add hc_int) hpt
  rw [intervalIntegral.integral_add (ha_int.add hb_int) hc_int,
    intervalIntegral.integral_add ha_int hb_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    at hmono
  dsimp only [Pi.pow_apply] at hmono
  have hb_nn : 0 ≤ ∫ y in (0 : ℝ)..l, b y ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ 4 * lbar * CG ^ 2 * (∫ y in (0 : ℝ)..l, b y ^ 2) + 4 * CV * (X ⬝ᵥ X) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hl.trans hllb))
      (sq_nonneg CG)) hb_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hCV) (dotProduct_self_nonneg_fin2 X))
  linarith [mul_le_mul_of_nonneg_right hllb hc_nn]

/-- Uniform upper bound `lyapunovTotal ... ≤ C1 * h1ErrorNormSq u ux X l t` for all closed-loop
solutions satisfying `l t ≤ lbar`. -/
theorem exists_lyapunovTotal_le_mul_h1ErrorNormSq
    {p : AxonParameters} (_hp : p.IsPhysical) (K : Fin 2 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {d1 d2 : ℝ} (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {lbar : ℝ} (hlbar : 0 ≤ lbar) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} {t : ℝ},
      IsClosedLoopSol p K γ u ux ut uxx uxt X l → 0 ≤ t → l t ≤ lbar →
        lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
          (backsteppingTransformX p K u ux X l) X l t ≤ C1 * h1ErrorNormSq u ux X l t := by
  obtain ⟨Ck, Ckx, Cphi, Cphip, _, _, _, _, hCk, hCkx, hCphi, hCphip, _, _, _, _,
    hbk, hbkx, hbp, hbpp, _, _, _, _⟩ := exists_kernel_bounds p K hlbar
  let c0 : ℝ := -(1 / p.D) * (p.vecC ⬝ᵥ p.vecB)
  let ku : ℝ := d1 / 2 * (4 + 4 * lbar ^ 2 * Ck ^ 2) +
    (1 + γ * lbar) / 2 * (4 * c0 ^ 2 + 4 * lbar ^ 2 * Ckx ^ 2)
  let kux : ℝ := (1 + γ * lbar) / 2 * 4
  let kX : ℝ := d1 / 2 * (4 * lbar * Cphi) + (1 + γ * lbar) / 2 * (4 * lbar * Cphip) +
    d2 * lambdaMax hP.isHermitian
  let C1 : ℝ := ku + kux + kX + 1
  refine ⟨C1, by dsimp [C1, ku, kux, kX]; have := lambdaMax_pos hP; positivity, ?_⟩
  intro u ux ut uxx uxt X l t hsol ht hllb
  let w := backsteppingTransform p K u X l
  let wx := backsteppingTransformX p K u ux X l
  have hl0 : 0 ≤ l t := (hsol.l_pos ht).le
  have hw_f := isClassicalAxonFieldOn_backsteppingTransform hsol
  have hmap : MapsTo (fun x ↦ (x, t)) (Icc 0 (l t)) (spacetimeDomain l) :=
    fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  have hu_c : ContinuousOn (fun x ↦ u x t) (Icc 0 (l t)) :=
    hsol.classicalField.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap
  have hux_c : ContinuousOn (fun x ↦ ux x t) (Icc 0 (l t)) :=
    hsol.classicalField.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap
  have hw_c : ContinuousOn (fun x ↦ w x t) (Icc 0 (l t)) :=
    hw_f.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hwx_c : ContinuousOn (fun x ↦ wx x t) (Icc 0 (l t)) :=
    hw_f.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hw_sq : ∫ x in (0 : ℝ)..(l t), w x t ^ 2 ≤
      (4 + 4 * lbar ^ 2 * Ck ^ 2) * (∫ x in (0 : ℝ)..(l t), u x t ^ 2) +
        4 * lbar * Cphi * (X t ⬝ᵥ X t) := by
    have h := integral_volterra_sq_le (f := fun x ↦ w x t) (a := fun x ↦ u x t)
      (b := fun x ↦ u x t) (G := fun x y ↦ -backsteppingKernel p K x y)
      (V := fun s ↦ -phiKernel p K s) (X := X t) (c := 0) hl0 hllb hCk.le hCphi.le
      hw_c hu_c hu_c (continuous_backsteppingKernel p K).neg
      (fun x _ ↦ by
        dsimp [w]; rw [backsteppingTransform_apply]
        simp [intervalIntegral.integral_neg, zero_mul, add_zero, sub_eq_add_neg])
      (fun x hx y hy ↦ by simpa [abs_neg] using hbk x hx y hy) (fun s hs ↦ by simpa using hbp s hs)
    linarith
  have hwx_sq := integral_volterra_sq_le (f := fun x ↦ wx x t) (a := fun x ↦ ux x t)
    (b := fun x ↦ u x t) (G := fun x y ↦ -backsteppingKernelX p K x y)
    (V := fun s ↦ -phiKernelDeriv p K s) (X := X t) (c := c0) hl0 hllb hCkx.le hCphip.le
    hwx_c hux_c hu_c (continuous_backsteppingKernelX p K).neg
    (fun x _ ↦ by
      dsimp [wx]; rw [backsteppingTransformX_apply, backsteppingKernel_diag_eq]
      simp [c0, intervalIntegral.integral_neg, sub_eq_add_neg])
    (fun x hx y hy ↦ by simpa [abs_neg] using hbkx x hx y hy) (fun s hs ↦ by simpa using hbpp s hs)
  have hw0 : w 0 t ^ 2 ≤ lbar * ∫ x in (0 : ℝ)..(l t), wx x t ^ 2 :=
    (sq_zero_le_mul_integral_deriv_sq_of_eq_zero hl0 hw_c hwx_c
      (fun y hy ↦ hw_f.hasDerivWithinAt_space ht hy) (backsteppingTransform_bc_right hsol ht)).trans
      (mul_le_mul_of_nonneg_right hllb (intervalIntegral.integral_nonneg hl0 fun _ _ ↦ sq_nonneg _))
  have hXPX := dotProduct_le_lambdaMax_mul_dotProduct hP.isHermitian (X t)
  have hu_nn : 0 ≤ ∫ x in (0 : ℝ)..(l t), u x t ^ 2 :=
    intervalIntegral.integral_nonneg hl0 fun _ _ ↦ sq_nonneg _
  have hux_nn : 0 ≤ ∫ x in (0 : ℝ)..(l t), ux x t ^ 2 :=
    intervalIntegral.integral_nonneg hl0 fun _ _ ↦ sq_nonneg _
  have hX_nn : 0 ≤ X t ⬝ᵥ X t := dotProduct_self_nonneg_fin2 (X t)
  have hku0 : 0 ≤ ku := by dsimp [ku]; positivity
  have hkux0 : 0 ≤ kux := by dsimp [kux]; positivity
  have hkX0 : 0 ≤ kX := by dsimp [kX]; have := lambdaMax_pos hP; positivity
  rw [lyapunovTotal_apply, lyapunovV1_apply, lyapunovV2_apply, lyapunovV3_apply,
    h1ErrorNormSq_apply]
  have hw_m := mul_le_mul_of_nonneg_left hw_sq (show 0 ≤ d1 / 2 by positivity)
  have hwx_m := mul_le_mul_of_nonneg_left hwx_sq (show 0 ≤ (1 + γ * lbar) / 2 by positivity)
  dsimp [C1, ku, kux, kX] at *; nlinarith

/-- Uniform lower bound `h1ErrorNormSq u ux X l t ≤ C2 * lyapunovTotal ...` for all closed-loop
solutions satisfying `l t ≤ lbar`. -/
theorem exists_h1ErrorNormSq_le_mul_lyapunovTotal
    {p : AxonParameters} (hp : p.IsPhysical) (K : Fin 2 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {lbar : ℝ} (hlbar : 0 ≤ lbar) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} {t : ℝ},
      IsClosedLoopSol p K γ u ux ut uxx uxt X l → 0 ≤ t → l t ≤ lbar →
        h1ErrorNormSq u ux X l t ≤ C2 * lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
          (backsteppingTransformX p K u ux X l) X l t := by
  obtain ⟨_, _, _, _, Cq, Cqx, Cpi, Cpip, _, _, _, _, hCq, hCqx, hCpi, hCpip,
    _, _, _, _, hbq, hbqx, hbp_i, hbpp_i⟩ := exists_kernel_bounds p K hlbar
  let c0 : ℝ := (1 / p.D) * (p.vecC ⬝ᵥ p.vecB)
  let kw : ℝ := 4 + 4 * lbar ^ 2 * Cq ^ 2 + (4 * c0 ^ 2 + 4 * lbar ^ 2 * Cqx ^ 2)
  let kwx : ℝ := 4
  let kX : ℝ := 4 * lbar * Cpi + 4 * lbar * Cpip + 1
  let lmin : ℝ := lambdaMin hP.isHermitian
  have hlmin : 0 < lmin := lambdaMin_pos hP
  let C2 : ℝ := kw * (2 / d1) + kwx * 2 + kX / (d2 * lmin)
  refine ⟨C2, by positivity, ?_⟩
  intro u ux ut uxx uxt X l t hsol ht hllb
  let w := backsteppingTransform p K u X l
  let wx := backsteppingTransformX p K u ux X l
  have hlpos := hsol.l_pos ht
  have hl0 : 0 ≤ l t := hlpos.le
  have hD : p.D ≠ 0 := hp.1.ne'
  have hw_f := isClassicalAxonFieldOn_backsteppingTransform hsol
  have hmap : MapsTo (fun x ↦ (x, t)) (Icc 0 (l t)) (spacetimeDomain l) :=
    fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  have hu_c : ContinuousOn (fun x ↦ u x t) (Icc 0 (l t)) :=
    hsol.classicalField.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap
  have hux_c : ContinuousOn (fun x ↦ ux x t) (Icc 0 (l t)) :=
    hsol.classicalField.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap
  have hw_c : ContinuousOn (fun x ↦ w x t) (Icc 0 (l t)) :=
    hw_f.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hwx_c : ContinuousOn (fun x ↦ wx x t) (Icc 0 (l t)) :=
    hw_f.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hw_def_x : ∀ x ∈ Icc 0 (l t),
      w x t = u x t - (∫ y in x..(l t), backsteppingKernel p K x y * u y t) -
        phiKernel p K (x - l t) ⬝ᵥ X t := fun x _ ↦ backsteppingTransform_apply p K u X l x t
  have hu_sq : ∫ x in (0 : ℝ)..(l t), u x t ^ 2 ≤
      (4 + 4 * lbar ^ 2 * Cq ^ 2) * (∫ x in (0 : ℝ)..(l t), w x t ^ 2) +
        4 * lbar * Cpi * (X t ⬝ᵥ X t) := by
    have h := integral_volterra_sq_le (f := fun x ↦ u x t) (a := fun x ↦ w x t)
      (b := fun x ↦ w x t) (G := invBacksteppingKernel p K) (V := invPhiKernel p K)
      (X := X t) (c := 0) hl0 hllb hCq.le hCpi.le hu_c hw_c hw_c
      (continuous_invBacksteppingKernel p K)
      (fun x hx ↦ by
        simpa [zero_mul, add_zero] using
          volterra_spatial_inversion p K hD hl0 hu_c (X t) hw_def_x hx)
      hbq hbp_i
    linarith
  have hux_sq := integral_volterra_sq_le (f := fun x ↦ ux x t) (a := fun x ↦ wx x t)
    (b := fun x ↦ w x t) (G := invBacksteppingKernelX p K) (V := invPhiKernelDeriv p K)
    (X := X t) (c := c0) hl0 hllb hCqx.le hCpip.le hux_c hwx_c hw_c
    (continuous_invBacksteppingKernelX p K)
    (fun x hx ↦ by
      have hinv := volterra_spatial_deriv_inversion p K hD hlpos hu_c hw_c
        (fun y hy ↦ hsol.classicalField.hasDerivWithinAt_space ht hy)
        (fun y hy ↦ hw_f.hasDerivWithinAt_space ht hy) (X t) hw_def_x hx
      have hqq : -invBacksteppingKernel p K x x = c0 := by
        rw [invBacksteppingKernel_def, sub_self, invPhiKernel_zero]; ring
      rw [hinv]; linear_combination (w x t) * hqq)
    hbqx hbpp_i
  have hV1 := d1_mul_lyapunovV1_le_lyapunovTotal (d1 := d1) hγ hd2.le hP w wx X l hl0
  have hV2 := lyapunovV2_le_lyapunovTotal hγ hd1.le hd2.le hP w wx X l hl0
  have hV3 := d2_mul_lyapunovV3_le_lyapunovTotal (d2 := d2) hγ hd1.le w wx X P l hl0
  rw [lyapunovV1_apply] at hV1; rw [lyapunovV2_apply] at hV2; rw [lyapunovV3_apply] at hV3
  have hw_V : ∫ x in (0 : ℝ)..(l t), w x t ^ 2 ≤
      (2 / d1) * lyapunovTotal γ d1 d2 P w wx X l t := by
    have hEq : ∫ x in (0 : ℝ)..(l t), w x t ^ 2 =
        (2 / d1) * (d1 * ((1 / 2) * ∫ x in (0 : ℝ)..(l t), w x t ^ 2)) := by field_simp [hd1.ne']
    exact hEq.trans_le (mul_le_mul_of_nonneg_left hV1 (by positivity))
  have hwx_V : ∫ x in (0 : ℝ)..(l t), wx x t ^ 2 ≤ 2 * lyapunovTotal γ d1 d2 P w wx X l t := by
    linarith
  have hX_V : X t ⬝ᵥ X t ≤ (1 / (d2 * lmin)) * lyapunovTotal γ d1 d2 P w wx X l t := by
    have hmul : (d2 * lmin) * (X t ⬝ᵥ X t) ≤ lyapunovTotal γ d1 d2 P w wx X l t :=
      (show (d2 * lmin) * (X t ⬝ᵥ X t) = d2 * (lmin * (X t ⬝ᵥ X t)) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (lambdaMin_mul_dotProduct_le hP.isHermitian (X t))
          hd2.le).trans hV3)
    exact (show X t ⬝ᵥ X t = (1 / (d2 * lmin)) * ((d2 * lmin) * (X t ⬝ᵥ X t)) by
      field_simp [hd2.ne', hlmin.ne']).trans_le (mul_le_mul_of_nonneg_left hmul (by positivity))
  rw [h1ErrorNormSq_apply]
  have hsum : (∫ x in (0 : ℝ)..(l t), u x t ^ 2) + (∫ x in (0 : ℝ)..(l t), ux x t ^ 2) +
      (X t ⬝ᵥ X t) ≤ kw * (∫ x in (0 : ℝ)..(l t), w x t ^ 2) +
        kwx * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) + kX * (X t ⬝ᵥ X t) := by
    dsimp [kw, kwx, kX]; linarith
  exact hsum.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hw_V (by dsimp [kw]; positivity))
    (mul_le_mul_of_nonneg_left hwx_V (by dsimp [kwx]; positivity)))
    (mul_le_mul_of_nonneg_left hX_V (by dsimp [kX]; positivity))).trans_eq (by dsimp [C2]; ring))

end H1NormEquivalence

/-! ### 2. Target-System Invariant Sublevel Decay (``) -/

section StabilityTheorems

private lemma rpow_three_halves_eq_mul_sqrt {V : ℝ} (hV : 0 ≤ V) :
    V ^ (3 / 2 : ℝ) = V * Real.sqrt V := by
  rcases eq_or_lt_of_le hV with rfl | hpos
  · norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hpos, Real.rpow_one]

/-- Target-system invariant-sublevel exponential decay (``, lines 745--757) for any
fixed Lyapunov weights `(d1, d2)` satisfying the pointwise `V'` bound on `0 < l(t) ≤ \bar{l}` and
`|\dot{l}(t)| ≤ \bar{v}`. -/
theorem lyapunov_exp_decay_lemma3_of_weights
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    {γ lbar d1 d2 α beta : ℝ}
    (hγ_pos : 0 < γ) (hlbar : p.lS < lbar) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hα : 0 < α) (hbeta : 0 < beta)
    (hvdot : ∀ {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
      IsTargetSystemSol p K γ w wx wt wxx wxt X l →
      ∀ {t : ℝ}, 0 ≤ t → l t ≤ lbar →
        |p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar)) →
        ∃ V', HasDerivWithinAt (lyapunovTotal γ d1 d2 P w wx X l) V' (Set.Ici 0) t ∧
          V' ≤ -α * lyapunovTotal γ d1 d2 P w wx X l t +
            beta * (lyapunovTotal γ d1 d2 P w wx X l t) ^ (3 / 2 : ℝ)) :
    let vbar := min (p.g / (4 * γ)) (p.D / (8 * lbar))
    ∃ M > 0, ∀ {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
      IsTargetSystemSol p K γ w wx wt wxx wxt X l →
      lyapunovTotal γ d1 d2 P w wx X l 0 < M →
      ∀ t ≥ 0, (0 < l t ∧ l t ≤ lbar) ∧ |p.rG * X t 0| ≤ vbar ∧
        lyapunovTotal γ d1 d2 P w wx X l t < M ∧
        lyapunovTotal γ d1 d2 P w wx X l t ≤
          lyapunovTotal γ d1 d2 P w wx X l 0 * Real.exp (-(α / 2) * t) := by
  intro vbar
  have hlbar_pos : 0 < lbar := lt_trans hp.2.2.2.2.2.2 hlbar
  have hvbar_pos : 0 < vbar := by
    dsimp [vbar]; have := hp.1; have := hp.2.1; exact lt_min (by positivity) (by positivity)
  obtain ⟨M1, hM1_pos, hsub⟩ :=
    lyapunov_sublevel_bounds hp hP hlbar hvbar_pos hγ_pos.le hd1.le hd2
  let M : ℝ := min M1 (α ^ 2 / (4 * beta ^ 2))
  have hM_pos : 0 < M := lt_min hM1_pos (by positivity)
  have hMM1 : M ≤ M1 := min_le_left _ _
  have hM_sq : 2 * beta * Real.sqrt M ≤ α := by
    have hle : M ≤ (α / (2 * beta)) ^ 2 :=
      (min_le_right _ _).trans_eq (by field_simp [hbeta.ne']; ring)
    have hsqrt : Real.sqrt M ≤ α / (2 * beta) :=
      (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq
      (by field_simp [hbeta.ne'])
  refine ⟨M, hM_pos, fun {w wx wt wxx wxt X l} hsol hV0 t ht ↦ ?_⟩
  have hV_nn : ∀ s ≥ 0, 0 ≤ lyapunovTotal γ d1 d2 P w wx X l s := fun s hs ↦
    lyapunovTotal_nonneg hγ_pos.le hd1.le hd2.le hP w wx X l (hsol.l_pos hs).le
  have hdecay := exp_decay_of_sublevel_riccati (continuousOn_lyapunovTotal hsol) hV_nn
    hα.le hbeta.le hMM1 hM_sq hV0 ?_ t ht
  · obtain ⟨hVtM, hVexp⟩ := hdecay
    obtain ⟨hl_pos, hl_le, hv_le⟩ :=
      hsub (hsol.l_pos ht).le (hsol.l_eq ht) (lt_of_lt_of_le hVtM hMM1)
    exact ⟨⟨hl_pos, hl_le⟩, hv_le, hVtM, hVexp⟩
  · intro s hs hVsM1
    obtain ⟨_, hl_le, hv_le⟩ := hsub (hsol.l_pos hs).le (hsol.l_eq hs) hVsM1
    obtain ⟨V', hV', hV'_le⟩ := hvdot hsol hs hl_le hv_le
    rw [rpow_three_halves_eq_mul_sqrt (hV_nn s hs)] at hV'_le
    exact ⟨V', hV', by linarith⟩

/-- **Target-system local exponential decay (``, lines 745--757)**: for physical
parameters `p`, Hurwitz-stabilizing feedback gain `K`, control gain `\gamma \ge a / D`
(`\gamma > 0`), and domain bound `\bar{l} > l_{\mathrm{s}}`, there exist positive-definite Lyapunov
matrices `P, Q`, weights `d_1, d_2 > 0`, and a threshold `M > 0` such that `V(0) < M` implies the
moving-boundary bounds `0 < l(t) \le \bar{l}` and `|\dot{l}(t)| \le \bar{v}` together with
`V(t) \le V(0) \exp(-(\alpha / 2) t)` for all `t \ge 0`. -/
theorem lyapunov_exp_decay_lemma3
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} (hH : (closedLoopMatA p K).IsHurwitzStable)
    {γ lbar : ℝ} (hγ_pos : 0 < γ) (hγ_ge : p.a / p.D ≤ γ) (hlbar : p.lS < lbar) :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
      (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q ∧
      ∃ d1 > 0, ∃ d2 > 0, ∃ M > 0,
        ∀ {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
          IsTargetSystemSol p K γ w wx wt wxx wxt X l →
          lyapunovTotal γ d1 d2 P w wx X l 0 < M →
          ∀ t ≥ 0, (0 < l t ∧ l t ≤ lbar) ∧
            |p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar)) ∧
            lyapunovTotal γ d1 d2 P w wx X l t ≤
              lyapunovTotal γ d1 d2 P w wx X l 0 *
                Real.exp (-(lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian / 2) * t) := by
  obtain ⟨P, Q, hP, hQ, hlyap⟩ := exists_posDef_lyapunov_solution p K hH
  have hlbar_pos : 0 < lbar := lt_trans hp.2.2.2.2.2.2 hlbar
  obtain ⟨D1, hD1, hrest1⟩ := lyapunov_vdot_bound_pointwise hp hP hQ hlyap hγ_pos hγ_ge hlbar_pos
  obtain ⟨D2, hD2, hrest2⟩ := hrest1 D1 le_rfl
  obtain ⟨beta, hbeta, hvdot⟩ := hrest2 D2 ⟨hD2, le_rfl⟩
  have hα := lemmaOneAlpha_pos hp hlbar_pos hD1 hD2 hP hQ
  obtain ⟨M, hM_pos, hlem3⟩ :=
    lyapunov_exp_decay_lemma3_of_weights hp hP hγ_pos hlbar hD1 hD2 hα hbeta hvdot
  refine ⟨P, Q, hP, hQ, hlyap, D1, hD1, D2, hD2, M, hM_pos, fun hsol hV0 t ht ↦ ?_⟩
  obtain ⟨hl, hv, _, hexp⟩ := hlem3 hsol hV0 t ht
  exact ⟨hl, hv, hexp⟩

/-! ### 3. Closed-Loop Local Exponential Stability -/

/-- **Closed-loop local exponential stability under a Hurwitz gain `K` (lines 525--531)**: if `p`
is physical, `closedLoopMatA p K` is Hurwitz stable, `0 < \gamma`, and `a / D \le \gamma`, then
there exist uniform constants `\bar{M}, c, \kappa > 0` such that every classical closed-loop
solution with `Z(0) < \bar{M}` satisfies `Z(t) \le c Z(0) \exp(-\kappa t)` for all `t \ge 0`. -/
theorem local_exponential_stability_of_hurwitz
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} (hH : (closedLoopMatA p K).IsHurwitzStable)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_ge : p.a / p.D ≤ γ) :
    ∃ Mbar > 0, ∃ c > 0, ∃ κ > 0,
      ∀ {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
        IsClosedLoopSol p K γ u ux ut uxx uxt X l →
        h1ErrorNormSq u ux X l 0 < Mbar →
        ∀ t ≥ 0,
          h1ErrorNormSq u ux X l t ≤
            c * h1ErrorNormSq u ux X l 0 * Real.exp (-κ * t) := by
  let lbar : ℝ := p.lS + 1
  have hlbar_gt : p.lS < lbar := by dsimp [lbar]; linarith
  have hlbar_pos : 0 < lbar := lt_trans hp.2.2.2.2.2.2 hlbar_gt
  obtain ⟨P, Q, hP, hQ, _, d1, hd1, d2, hd2, M, hM_pos, hlem3⟩ :=
    lyapunov_exp_decay_lemma3 hp hH hγ_pos hγ_ge hlbar_gt
  obtain ⟨C1, hC1_pos, hV_le_Z⟩ :=
    exists_lyapunovTotal_le_mul_h1ErrorNormSq hp K hγ_pos.le hd1.le hd2.le hP hlbar_pos.le
  obtain ⟨C2, hC2_pos, hZ_le_V⟩ :=
    exists_h1ErrorNormSq_le_mul_lyapunovTotal hp K hγ_pos.le hd1 hd2 hP hlbar_pos.le
  let α : ℝ := lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian
  have hα_pos : 0 < α := lemmaOneAlpha_pos hp hlbar_pos hd1 hd2 hP hQ
  let Mbar : ℝ := min 1 (M / C1)
  have hMbar_pos : 0 < Mbar := lt_min zero_lt_one (div_pos hM_pos hC1_pos)
  refine ⟨Mbar, hMbar_pos, C1 * C2, mul_pos hC1_pos hC2_pos, α / 2, half_pos hα_pos,
    fun {u ux ut uxx uxt X l} hsol hZ0 t ht ↦ ?_⟩
  have hl0_le : l 0 ≤ lbar := by
    have hX_le : X 0 ⬝ᵥ X 0 ≤ h1ErrorNormSq u ux X l 0 :=
      dotProduct_self_le_h1ErrorNormSq u ux X l (hsol.l_pos le_rfl).le
    have hX1_sq : X 0 1 ^ 2 < 1 := by
      have hdot : X 0 ⬝ᵥ X 0 = X 0 0 ^ 2 + X 0 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, sq]
      have hZ_lt1 : h1ErrorNormSq u ux X l 0 < 1 := lt_of_lt_of_le hZ0 (min_le_left _ _)
      nlinarith [sq_nonneg (X 0 0)]
    have hX1_le : X 0 1 ≤ 1 := by nlinarith [sq_nonneg (X 0 1 - 1)]
    rw [hsol.l_eq le_rfl]; dsimp [lbar]; linarith
  have hV0_le : lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
      (backsteppingTransformX p K u ux X l) X l 0 ≤ C1 * h1ErrorNormSq u ux X l 0 :=
    hV_le_Z hsol le_rfl hl0_le
  have hV0_lt : lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
      (backsteppingTransformX p K u ux X l) X l 0 < M := by
    have hZ_lt : h1ErrorNormSq u ux X l 0 < M / C1 := lt_of_lt_of_le hZ0 (min_le_right _ _)
    exact lt_of_le_of_lt hV0_le ((lt_div_iff₀' hC1_pos).1 hZ_lt)
  have htar := isTargetSystemSol_of_isClosedLoopSol hp hsol
  obtain ⟨⟨_, hlt_le⟩, _, hV_decay⟩ := hlem3 htar hV0_lt t ht
  have hZt_le := hZ_le_V hsol ht hlt_le
  calc
    h1ErrorNormSq u ux X l t
        ≤ C2 * lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
            (backsteppingTransformX p K u ux X l) X l t := hZt_le
    _ ≤ C2 * (lyapunovTotal γ d1 d2 P (backsteppingTransform p K u X l)
          (backsteppingTransformX p K u ux X l) X l 0 * Real.exp (-(α / 2) * t)) :=
        mul_le_mul_of_nonneg_left hV_decay hC2_pos.le
    _ ≤ C2 * ((C1 * h1ErrorNormSq u ux X l 0) * Real.exp (-(α / 2) * t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hV0_le (Real.exp_pos _).le) hC2_pos.le
    _ = (C1 * C2) * h1ErrorNormSq u ux X l 0 * Real.exp (-(α / 2) * t) := by ring

/-- **Main Theorem: Local Exponential Stability of the Closed-Loop Axon-Growth System**
(Section 4, lines 525--531, combined with `\eqref{K-def}`, line 357): for any physical parameter
set `p`, feedback gain `K = [k_1, k_2]` satisfying `k_1 > \tilde{a} / \beta` and `k_2 > 0`, and
boundary gain `\gamma > 0` satisfying `\gamma \ge a / D`, there exist positive constants
`\bar{M} > 0`, `c > 0`, and `\kappa > 0` such that any classical closed-loop solution with
`Z(0) < \bar{M}` satisfies `Z(t) \le c Z(0) \exp(-\kappa t)` for all `t \ge 0`. -/
theorem local_exponential_stability
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} (hk0 : p.tildeA / p.beta < K 0) (hk1 : 0 < K 1)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_ge : p.a / p.D ≤ γ) :
    ∃ Mbar > 0, ∃ c > 0, ∃ κ > 0,
      ∀ {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
        IsClosedLoopSol p K γ u ux ut uxx uxt X l →
        h1ErrorNormSq u ux X l 0 < Mbar →
        ∀ t ≥ 0,
          h1ErrorNormSq u ux X l t ≤
            c * h1ErrorNormSq u ux X l 0 * Real.exp (-κ * t) :=
  local_exponential_stability_of_hurwitz hp (isHurwitzStable_closedLoopMatA hp hk0 hk1) hγ_pos hγ_ge

end StabilityTheorems

/-! ### 4. Additional Source-Errata Counterexamples and Concrete Biological Benchmarks -/

section ErrataAndBenchmarks

/-- **Target PDE forcing-sign counterexample (`\eqref{tar-PDE}`, line 350)**: on `unitAxonParams`
with Hurwitz gain `K = ![0, 1]`, along the nontrivial physical moving-boundary trajectory
`u(x, t) = -2 e^{-t}`, `X(t) = [-e^{-t}, e^{-t}]^\top`, `l(t) = 2 + e^{-t}` at `(x, t) = (3, 0)`,
the transformed field `w = backsteppingTransform` satisfies
`w_t = D w_{xx} - a w_x - g w + \dot{l} F` whereas the `- \dot{l} F` sign printed in
`\eqref{tar-PDE}` fails by `-2 \ne 0`. -/
theorem errata_target_pde_minus_sign_mismatch :
    let p := unitAxonParams
    let K : Fin 2 → ℝ := ![0, 1]
    let u : ℝ → ℝ → ℝ := fun _ t ↦ -2 * Real.exp (-t)
    let ux : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ut : ℝ → ℝ → ℝ := fun _ t ↦ 2 * Real.exp (-t)
    let uxx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let X : ℝ → Fin 2 → ℝ := fun t ↦ ![-(Real.exp (-t)), Real.exp (-t)]
    let X' : ℝ → Fin 2 → ℝ := fun t ↦ p.matA *ᵥ X t + ux (2 + Real.exp (-t)) t • p.vecB
    let l : ℝ → ℝ := fun t ↦ 2 + Real.exp (-t)
    let l' : ℝ → ℝ := fun t ↦ p.rG * X t 0
    p.IsPhysical ∧ (closedLoopMatA p K).IsHurwitzStable ∧
      IsLinearizedErrorSol p u ux ut uxx (fun _ _ ↦ 0) X l (fun _ ↦ 0) ∧
      backsteppingTransformT p K u ut X X' l l' (l 0) 0 =
        p.D * backsteppingTransformXX p K u ux uxx X l (l 0) 0 -
          p.a * backsteppingTransformX p K u ux X l (l 0) 0 -
          p.g * backsteppingTransform p K u X l (l 0) 0 +
          (p.rG * X 0 0) * (targetForcingVec p K (l 0 - l 0) ⬝ᵥ X 0) ∧
      backsteppingTransformT p K u ut X X' l l' (l 0) 0 ≠
        p.D * backsteppingTransformXX p K u ux uxx X l (l 0) 0 -
          p.a * backsteppingTransformX p K u ux X l (l 0) 0 -
          p.g * backsteppingTransform p K u X l (l 0) 0 -
          (p.rG * X 0 0) * (targetForcingVec p K (l 0 - l 0) ⬝ᵥ X 0) := by
  intro p K u ux ut uxx X X' l l'
  have hp : p.IsPhysical := unitAxonParams_isPhysical
  have hH : (closedLoopMatA p K).IsHurwitzStable := by
    apply isHurwitzStable_closedLoopMatA hp
    · rw [AxonParameters.tildeA_unitAxonParams, AxonParameters.beta_unitAxonParams]; norm_num [K]
    · norm_num [K]
  have hD1 : p.D = 1 := rfl
  have ha : p.a = 2 := rfl
  have hg : p.g = 1 := rfl
  have hrG : p.rG = 1 := rfl
  have hB0 : p.vecB 0 = -1 := by
    dsimp only [p]; rw [AxonParameters.vecB_zero, AxonParameters.beta_unitAxonParams]
  have hB1 : p.vecB 1 = 0 := AxonParameters.vecB_one p
  have hC0 : p.vecC 0 = 1 := AxonParameters.vecC_zero p
  have hC1 : p.vecC 1 = -1 := by
    dsimp only [p]; rw [AxonParameters.vecC_one, unitAxonParams_def]; norm_num
  have hF0 : targetForcingVec p K 0 = K := by
    rw [targetForcingVec_def, phiKernelDeriv_zero, phiKernel_zero]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hl'F : (p.rG * X 0 0) * (targetForcingVec p K (l 0 - l 0) ⬝ᵥ X 0) = -1 := by
    rw [sub_self, hF0]
    simp [K, X, hrG, dotProduct, Fin.sum_univ_two]
  have hplus : backsteppingTransformT p K u ut X X' l l' (l 0) 0 =
      p.D * backsteppingTransformXX p K u ux uxx X l (l 0) 0 -
        p.a * backsteppingTransformX p K u ux X l (l 0) 0 -
        p.g * backsteppingTransform p K u X l (l 0) 0 +
        (p.rG * X 0 0) * (targetForcingVec p K (l 0 - l 0) ⬝ᵥ X 0) := by
    have hD : p.D ≠ 0 := hp.1.ne'
    have hphi := congrArg (· ⬝ᵥ X 0) (phiKernel_ode p K hD 0)
    rw [zero_dotProduct, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, vecMul_vecMulVec,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_smul, vecMul_vecMulVec, add_dotProduct, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, phiKernel_zero, phiKernelDeriv_zero] at hphi
    rw [backsteppingTransformT_apply, backsteppingTransformXX_apply, backsteppingTransformX_apply,
      backsteppingTransform_apply, intervalIntegral.integral_same, intervalIntegral.integral_same,
      intervalIntegral.integral_same, intervalIntegral.integral_same, sub_self, hF0,
      phiKernel_zero, phiKernelDeriv_zero, backsteppingKernel_def, backsteppingKernelX_def,
      sub_self, phiKernel_zero, phiKernelDeriv_zero]
    have htildeA : p.tildeA = -1 := AxonParameters.tildeA_unitAxonParams
    simp only [K, u, ux, ut, uxx, X, X', l, l', Real.exp_zero, neg_zero,
      AxonParameters.matA_mulVec_zero, AxonParameters.matA_mulVec_one,
      dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hD1, ha, hg, hrG, htildeA, hB0, hB1, hC0, hC1]
      at hphi ⊢
    linarith
  refine ⟨hp, hH, isLinearizedErrorSol_unitWitness, hplus, fun hminus ↦ ?_⟩
  linarith

/-- **Inverse gain-kernel ODE sign counterexample (`\eqref{eqn:inv-ker-1}`--`\eqref{eqn:inv-ker-6}`,
lines 452--453)**: on `unitAxonParams` with Hurwitz gain `K = ![0, 1]`, the exact Volterra inverse
kernel `invPhiKernel` (`invPhiKernel_eq_phiKernel_add_integral`) satisfies
`D \varphi'' - a \varphi' - \varphi ᵥ* (g I + A + B K^\top) = 0`, whereas the sign-flipped sum
`D \varphi'' + a \varphi' + \varphi ᵥ* (g I + A + B K^\top)` printed in lines 452--453 equals
`![-2, 0] \ne 0` at `s = 0`. -/
theorem errata_invPhiKernel_negated_ode_mismatch :
    let p := unitAxonParams
    let K : Fin 2 → ℝ := ![0, 1]
    p.IsPhysical ∧ (closedLoopMatA p K).IsHurwitzStable ∧
      (p.D • invPhiKernelSecondDeriv p K 0 - p.a • invPhiKernelDeriv p K 0 -
        invPhiKernel p K 0 ᵥ*
          (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K)) = 0 ∧
      (p.D • invPhiKernelSecondDeriv p K 0 + p.a • invPhiKernelDeriv p K 0 +
        invPhiKernel p K 0 ᵥ*
          (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K)) ≠ 0 := by
  intro p K
  have hp : p.IsPhysical := unitAxonParams_isPhysical
  have hH : (closedLoopMatA p K).IsHurwitzStable := by
    apply isHurwitzStable_closedLoopMatA hp
    · rw [AxonParameters.tildeA_unitAxonParams, AxonParameters.beta_unitAxonParams]; norm_num [K]
    · norm_num [K]
  have hode := invPhiKernel_ode p K hp.1.ne' 0
  refine ⟨hp, hH, hode, fun hneg ↦ ?_⟩
  have hsum : (2 : ℝ) • (p.a • invPhiKernelDeriv p K 0 +
      invPhiKernel p K 0 ᵥ*
        (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K)) = 0 := by
    ext i
    have h1 := congr_fun hode i
    have h2 := congr_fun hneg i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have ha : p.a = 2 := rfl
  have hg : p.g = 1 := rfl
  have hrG : p.rG = 1 := rfl
  have htildeA : p.tildeA = -1 := AxonParameters.tildeA_unitAxonParams
  have hB0 : p.vecB 0 = -1 := by
    dsimp only [p]; rw [AxonParameters.vecB_zero, AxonParameters.beta_unitAxonParams]
  have hC0 : p.vecC 0 = 1 := AxonParameters.vecC_zero p
  have hC1 : p.vecC 1 = -1 := by
    dsimp only [p]; rw [AxonParameters.vecC_one, unitAxonParams_def]; norm_num
  have h1 := congr_fun hsum 0
  rw [invPhiKernel_zero, invPhiKernelDeriv_zero] at h1
  simp only [K, Matrix.vecMul, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
    AxonParameters.matA_zero_zero, AxonParameters.matA_one_zero,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    ha, hg, hrG, htildeA, hB0, hC0, hC1] at h1
  norm_num at h1

/-- Equilibrium zero-error closed-loop solution (`u = 0`, `X = 0`, `l(t) = l_s`) for any physical
parameter set `p`, gain `K`, and boundary parameter `\gamma`. -/
theorem isClosedLoopSol_zero {p : AxonParameters} (hp : p.IsPhysical) (K : Fin 2 → ℝ) (γ : ℝ) :
    IsClosedLoopSol p K γ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ p.lS) ∧
    h1ErrorNormSq (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ p.lS) 0 = 0 := by
  constructor
  · refine ⟨?_, continuousOn_const, fun _ _ ↦ hp.2.2.2.2.2.2, fun _ _ ↦ by simp,
      fun _ _ _ ↦ by ring, fun t _ ↦ ?_, fun _ _ ↦ by simp, fun t _ ↦ ?_⟩
    · refine IsClassicalAxonFieldOn.of_global continuous_const continuous_const continuous_const
        (fun x t ↦ ?_) (fun x t ↦ ?_)
      · have h0 : uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := rfl
        have hd : (0 : ℝ) • fst ℝ ℝ ℝ + (0 : ℝ) • snd ℝ ℝ ℝ = 0 := by simp
        rw [h0, hd]; exact hasFDerivAt_const (0 : ℝ) (x, t)
      · have h0 : uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := rfl
        have hd : (0 : ℝ) • fst ℝ ℝ ℝ + (0 : ℝ) • snd ℝ ℝ ℝ = 0 := by simp
        rw [h0, hd]; exact hasFDerivAt_const (0 : ℝ) (x, t)
    · simp [realControlLaw_apply]
    · simpa using hasDerivWithinAt_const t (Set.Ici 0) (0 : Fin 2 → ℝ)
  · simp [h1ErrorNormSq_apply]

/-- Joint intended-domain non-vacuity of `local_exponential_stability` on `unitAxonParams` with
`K = ![0, 1]` and `\gamma = 2`. -/
theorem unitAxonParams_closedLoop_nonvacuous :
    let p := unitAxonParams
    let K : Fin 2 → ℝ := ![0, 1]
    let γ : ℝ := 2
    p.IsPhysical ∧ p.tildeA / p.beta < K 0 ∧ 0 < K 1 ∧ (closedLoopMatA p K).IsHurwitzStable ∧
      0 < γ ∧ p.a / p.D ≤ γ ∧
      ∃ (Mbar c κ : ℝ), 0 < Mbar ∧ 0 < c ∧ 0 < κ ∧
        ∃ (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ),
          IsClosedLoopSol p K γ u ux ut uxx uxt X l ∧ h1ErrorNormSq u ux X l 0 < Mbar := by
  intro p K γ
  have hp : p.IsPhysical := unitAxonParams_isPhysical
  have hk0 : p.tildeA / p.beta < K 0 := by
    dsimp only [p]
    rw [AxonParameters.tildeA_unitAxonParams, AxonParameters.beta_unitAxonParams]; norm_num [K]
  have hk1 : 0 < K 1 := by norm_num [K]
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hγ_ge : p.a / p.D ≤ γ := by dsimp only [p]; rw [unitAxonParams_def]; norm_num [γ]
  obtain ⟨Mbar, hMbar, c, hc, κ, hκ, _⟩ := local_exponential_stability hp hk0 hk1 hγ_pos hγ_ge
  obtain ⟨hsol0, hZ0⟩ := isClosedLoopSol_zero hp K γ
  exact ⟨hp, hk0, hk1, isHurwitzStable_closedLoopMatA hp hk0 hk1, hγ_pos, hγ_ge,
    Mbar, c, κ, hMbar, hc, hκ, _, _, _, _, _, _, _, hsol0, by linarith⟩

/-- Joint intended-domain non-vacuity of `local_exponential_stability` on the biological
benchmark `tableOneParams` (``) with repaired Hurwitz gain `K = ![0.1, 10^{13}]`
and `\gamma = 10^4`. -/
theorem tableOneParams_closedLoop_nonvacuous :
    let p := tableOneParams
    let K : Fin 2 → ℝ := ![0.1, (1e13 : ℝ)]
    let γ : ℝ := 1e4
    p.IsPhysical ∧ p.tildeA / p.beta < K 0 ∧ 0 < K 1 ∧ (closedLoopMatA p K).IsHurwitzStable ∧
      0 < γ ∧ p.a / p.D ≤ γ ∧
      ∃ (Mbar c κ : ℝ), 0 < Mbar ∧ 0 < c ∧ 0 < κ ∧
        ∃ (u ux ut uxx uxt : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ),
          IsClosedLoopSol p K γ u ux ut uxx uxt X l ∧ h1ErrorNormSq u ux X l 0 < Mbar := by
  intro p K γ
  have hp : p.IsPhysical := tableOneParams_isPhysical
  have hk0 : p.tildeA / p.beta < K 0 := by
    dsimp only [p]
    rw [tableOneParams_def, AxonParameters.tildeA_def, AxonParameters.beta_def]; norm_num [K]
  have hk1 : 0 < K 1 := by norm_num [K]
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hγ_ge : p.a / p.D ≤ γ := by dsimp only [p]; rw [tableOneParams_def]; norm_num [γ]
  obtain ⟨Mbar, hMbar, c, hc, κ, hκ, _⟩ := local_exponential_stability hp hk0 hk1 hγ_pos hγ_ge
  obtain ⟨hsol0, hZ0⟩ := isClosedLoopSol_zero hp K γ
  exact ⟨hp, hk0, hk1, isHurwitzStable_closedLoopMatA hp hk0 hk1, hγ_pos, hγ_ge,
    Mbar, c, κ, hMbar, hc, hκ, _, _, _, _, _, _, _, hsol0, by linarith⟩

/-- Non-zero sublevel-set witness on `tableOneParams`: for the Lyapunov matrix `P` associated with
`K = ![0.1, 10^{13}]`, `\gamma = 10^4`, `lbar = 2 l_s`, and
`vbar = \min(g / (4\gamma), D / (8 lbar))`, the sublevel region `0 < V(0) < M_1` contains a
genuinely non-zero state `(w, wx, X, l)` with `w 0 0 \ne 0`, `X 0 0 \ne 0`, `X 0 1 \ne 0`,
`0 < l(0) \le lbar`, and `|\dot{l}(0)| \le vbar`. -/
theorem exists_nonzero_sublevel_state_tableOneParams :
    let p := tableOneParams
    let K : Fin 2 → ℝ := ![0.1, (1e13 : ℝ)]
    let γ : ℝ := 1e4
    let P := lyapunovMatrixP p K
    let lbar : ℝ := 2 * p.lS
    let vbar : ℝ := min (p.g / (4 * γ)) (p.D / (8 * lbar))
    ∃ M1 > 0, ∃ (w wx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ),
      w 0 0 ≠ 0 ∧ X 0 0 ≠ 0 ∧ X 0 1 ≠ 0 ∧ l 0 = p.lS + X 0 1 ∧
      0 < lyapunovTotal γ 1 1 P w wx X l 0 ∧ lyapunovTotal γ 1 1 P w wx X l 0 < M1 ∧
      0 < l 0 ∧ l 0 ≤ lbar ∧ |p.rG * X 0 0| ≤ vbar := by
  intro p K γ P lbar vbar
  have hp : p.IsPhysical := tableOneParams_isPhysical
  have hk0 : p.tildeA / p.beta < K 0 := by
    dsimp only [p]
    rw [tableOneParams_def, AxonParameters.tildeA_def, AxonParameters.beta_def]; norm_num [K]
  have hk1 : 0 < K 1 := by norm_num [K]
  have hP : P.PosDef := lyapunovMatrixP_posDef (isHurwitzStable_closedLoopMatA hp hk0 hk1)
  have hlbar : p.lS < lbar := by dsimp [lbar]; linarith [hp.2.2.2.2.2.2]
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hvbar : 0 < vbar := by
    dsimp [vbar]; have := hp.1; have := hp.2.1; have := hp.2.2.2.2.2.2
    exact lt_min (by positivity) (by dsimp [lbar]; positivity)
  obtain ⟨M1, hM1_pos, hsub⟩ :=
    lyapunov_sublevel_bounds hp hP hlbar hvbar hγ_pos.le zero_le_one zero_lt_one
  let lmax : ℝ := lambdaMax hP.isHermitian
  have hlmax : 0 < lmax := lambdaMax_pos hP
  let Ctot : ℝ := (3 / 2) * p.lS + γ / 2 + 2 * lmax
  have hCtot : 0 < Ctot := by dsimp [Ctot]; have := hp.2.2.2.2.2.2; positivity
  let δ : ℝ := min (p.lS / 2) (Real.sqrt (M1 / (2 * Ctot)))
  have hδ_pos : 0 < δ := lt_min (half_pos hp.2.2.2.2.2.2) (Real.sqrt_pos.2 (by positivity))
  let w : ℝ → ℝ → ℝ := fun _ _ ↦ δ
  let wx : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let X : ℝ → Fin 2 → ℝ := fun _ ↦ ![δ, δ]
  let l : ℝ → ℝ := fun _ ↦ p.lS + δ
  have hl0_pos : 0 < l 0 := by dsimp [l]; linarith [hp.2.2.2.2.2.2, hδ_pos]
  have hl0_le : l 0 ≤ (3 / 2) * p.lS := by
    dsimp [l]; linarith [min_le_left (p.lS / 2) (Real.sqrt (M1 / (2 * Ctot)))]
  have hV0_pos : 0 < lyapunovTotal γ 1 1 P w wx X l 0 := by
    have hb := boundary_sq_le_lyapunovTotal (γ := γ) (d1 := 1) (d2 := 1) (t := 0)
      zero_le_one zero_le_one hP w wx X l hl0_pos.le
    have hpos : 0 < (γ / 2) * w 0 0 ^ 2 := by dsimp [w]; positivity
    exact hpos.trans_le hb
  have hV0_lt : lyapunovTotal γ 1 1 P w wx X l 0 < M1 := by
    have hXPX := dotProduct_le_lambdaMax_mul_dotProduct hP.isHermitian (X 0)
    have hXX : X 0 ⬝ᵥ X 0 = 2 * δ ^ 2 := by simp [X, dotProduct, Fin.sum_univ_two]; ring
    have hV_le : lyapunovTotal γ 1 1 P w wx X l 0 ≤ Ctot * δ ^ 2 := by
      rw [lyapunovTotal_apply, lyapunovV1_apply, lyapunovV2_apply, lyapunovV3_apply]
      simp only [w, wx, zero_pow two_ne_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_zero]
      rw [hXX] at hXPX
      have hl_nn : 0 ≤ l 0 * δ ^ 2 := mul_nonneg hl0_pos.le (sq_nonneg δ)
      have hl_δ : l 0 * δ ^ 2 ≤ ((3 / 2) * p.lS) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hl0_le (sq_nonneg δ)
      have hexp : Ctot * δ ^ 2 = (3 / 2) * p.lS * δ ^ 2 + (γ / 2) * δ ^ 2 +
          lmax * (2 * δ ^ 2) := by dsimp [Ctot]; ring
      dsimp [lmax] at hXPX hexp; linarith
    have hδ_sq : δ ^ 2 ≤ M1 / (2 * Ctot) := by
      have hle : δ ≤ Real.sqrt (M1 / (2 * Ctot)) := min_le_right _ _
      exact (pow_le_pow_left₀ hδ_pos.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
    have hprod : Ctot * δ ^ 2 ≤ M1 / 2 :=
      (mul_le_mul_of_nonneg_left hδ_sq hCtot.le).trans_eq (by field_simp [hCtot.ne'])
    linarith
  obtain ⟨hl_pos, hl_le, hv_le⟩ := hsub hl0_pos.le rfl hV0_lt
  exact ⟨M1, hM1_pos, w, wx, X, l, hδ_pos.ne', hδ_pos.ne', hδ_pos.ne', rfl,
    hV0_pos, hV0_lt, hl_pos, hl_le, hv_le⟩

end ErrataAndBenchmarks

end Papers.arxiv_2109_14095

end
