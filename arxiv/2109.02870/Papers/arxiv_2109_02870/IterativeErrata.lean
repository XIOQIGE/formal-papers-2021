module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.PowerSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2109_02870.IterativeScheme
public import Papers.arxiv_2109_02870.SpectralRegularization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples and Source Discrepancy Disproofs for the Iterative Scheme

This module formalizes concrete periodic-box Sobolev counterexamples on `(0, 2π)` (`d = 1`)
disproving the uncorrected claims in Section 3 of `prob4.tex`:

1. **Clamped derivative vanishing & non-monotone blow-up (`thm:9`)**:
   `cutoff_nonmonotone_zero_deriv` proves that symmetric threshold clamping `cutoffNonlinear F M_ε`
   has derivative `0` outside `[-M_ε, M_ε]`, while `nonmonotoneCounterF` and
   `thm9_nonmonotone_blowup_disproof` construct an explicit `C¹` globally `10`-Lipschitz
   nonlinearity satisfying `\eqref{eq:2.17}` for which the `thm:9` stabilization choice `K` blows
   up in `H¹(0, 2π)` both without clamping and uniformly across clamping thresholds `M_ε ≥ 1`.
2. **Failure of unweighted `Hˢ` single-step contraction (`thm:10`, `\eqref{eq:3.7}`)**:
   `cubicMonotoneCounterF`, `cosModeReal`, and `thm10_step_contraction_erratum_disproof` construct
   a `C¹` globally monotone `2`-Lipschitz nonlinearity (`1 ≤ F' ≤ 2` everywhere) on `H¹⁶(0, 2π)`
   whose cubic harmonic transfer from mode `k = ±1` to mode `k = ±3` forces
   `‖u² - u¹‖_{H¹⁶} > ‖u¹ - u⁰‖_{H¹⁶}`.
3. **Failure of `ε`-independent contraction rate (`thm:10`)**:
   `thm10_eps_independent_mu_disproof` computes the mode-`0` iterates explicitly for `F = id` and
   proves that no `μ_bar ∈ (0, 1)` and `C₀ > 0` can bound the error uniformly for `C_cut ≥ 1` or
   along `cutoffParamCase2` as `ε → 0⁺`.
4. **Mismatch between frozen-Duhamel fixed point and continuous mild solution (`thm:10`)**:
   `thm10_limit_mismatch_disproof` shows for `F(w) = 2 w` that `u_ε(τ) = e^{τ - 1}` solves
   `IsBackwardHeatCutMild`, whereas `iterSol` converges to the strictly distinct limit
   `e^{1/2} / (2 e^{1/2} - 1)`.
5. **Failure of super-exponential Cesàro rate (`thm:10`)**:
   `thm10_cesaro_rate_disproof` refutes `‖w_ε^R - u_ε(t_n)‖ ≤ C₀ (μ_bar / R)^R` for `F = id`,
   confirming sharpness of the `O(1 / R)` Cesàro rate in `thm10_repaired`.
6. **Michaelis–Menten derivative bound failure on symmetric intervals**:
   `michaelis_menten_neg_domain_disproof` shows `(michaelisMenten 1 2)'(-1) = 2 > 1 / 2 = a / b` on
   `[-1, 1]`.

## Main declarations

* `Papers.arxiv_2109_02870.cutoff_nonmonotone_zero_deriv`
* `Papers.arxiv_2109_02870.nonmonotoneCounterF`,
  `Papers.arxiv_2109_02870.nonmonotoneCounterF_def`,
  `Papers.arxiv_2109_02870.hasDerivAt_nonmonotoneCounterF`,
  `Papers.arxiv_2109_02870.contDiff_nonmonotoneCounterF`,
  `Papers.arxiv_2109_02870.thm9_nonmonotone_blowup_disproof`
* `Papers.arxiv_2109_02870.cubicMonotoneCounterF`,
  `Papers.arxiv_2109_02870.cubicMonotoneCounterF_def`,
  `Papers.arxiv_2109_02870.cubicMonotoneCounterF_of_abs_le`,
  `Papers.arxiv_2109_02870.hasDerivAt_cubicMonotoneCounterF`,
  `Papers.arxiv_2109_02870.contDiff_cubicMonotoneCounterF`,
  `Papers.arxiv_2109_02870.deriv_cubicMonotoneCounterF_bounds`,
  `Papers.arxiv_2109_02870.monotone_cubicMonotoneCounterF`,
  `Papers.arxiv_2109_02870.abs_cubicMonotoneCounterF_sub_le`,
  `Papers.arxiv_2109_02870.cosModeReal`,
  `Papers.arxiv_2109_02870.cosModeReal_def`,
  `Papers.arxiv_2109_02870.thm10_step_contraction_erratum_disproof`
* `Papers.arxiv_2109_02870.thm10_eps_independent_mu_disproof`
* `Papers.arxiv_2109_02870.thm10_limit_mismatch_disproof`
* `Papers.arxiv_2109_02870.thm10_cesaro_rate_disproof`
* `Papers.arxiv_2109_02870.michaelis_menten_neg_domain_disproof`

## Source correspondence

* `prob4.tex` (Section 3, lines 816–1055):
  - Eq. `\eqref{eq:2.17}` and `\label{thm:9}` (lines 822, 859–866):
    `Papers.arxiv_2109_02870.cutoff_nonmonotone_zero_deriv`,
    `Papers.arxiv_2109_02870.nonmonotoneCounterF`,
    `Papers.arxiv_2109_02870.thm9_nonmonotone_blowup_disproof`.
  - `\label{thm:10}` and Eq. `\eqref{eq:3.7}` (lines 897, 929–948, 987–990):
    `Papers.arxiv_2109_02870.cubicMonotoneCounterF`,
    `Papers.arxiv_2109_02870.thm10_step_contraction_erratum_disproof`,
    `Papers.arxiv_2109_02870.thm10_eps_independent_mu_disproof`,
    `Papers.arxiv_2109_02870.thm10_limit_mismatch_disproof`,
    `Papers.arxiv_2109_02870.thm10_cesaro_rate_disproof`.
  - Michaelis–Menten remark (lines 1049–1055):
    `Papers.arxiv_2109_02870.michaelis_menten_neg_domain_disproof`.

## Formalization Notes

* Formalizes counterexamples to five distinct uncorrected claims in Section 3 of `prob4.tex`:
  (1) `0 < L₀ ≤ sup_{|w| ≤ M} F'(w) ≤ L₁` in `\eqref{eq:2.17}` permits negative derivatives and
  blow-up in `\label{thm:9}`, while clamping `F_{M_ε}` forces zero derivative outside `[-M_ε, M_ε]`;
  (2) unweighted `Hˢ` contraction `\eqref{eq:3.7}` fails due to nonlinear harmonic generation into
  higher retained modes; (3) the contraction factor `K / (K + 1)` approaches `1` as `C_ε → ∞` and
  cannot be chosen independent of `ε`; (4) the frozen-time Duhamel scheme `\eqref{eq:3.2}` converges
  to a fixed point distinct from the continuous mild solution `\eqref{eq:2.11}` when `u_ε` varies in
  time; (5) the Cesàro mean decays at rate `Θ(1 / R)` rather than `O((μ̄ / R)^R)`; and (6) the
  Michaelis–Menten derivative bound `F'(w) ≤ a / b` fails on negative concentrations `w ∈ [-M, 0)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

/-! ### 1. Constant-Mode Reduction and `(0, 2π)` Periodic-Box Helpers -/

section PrivateHelpers

private lemma hasDerivAt_of_piecewise_glue {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (hfa : f a = g₁ a) (hg12 : g₁ a = g₂ a)
    (hd1 : HasDerivAt g₁ d a) (hd2 : HasDerivAt g₂ d a)
    (hleft : ∀ᶠ y in 𝓝[≤] a, f y = g₁ y) (hright : ∀ᶠ y in 𝓝[≥] a, f y = g₂ y) :
    HasDerivAt f d a := by
  have hw1 : HasDerivWithinAt f d (Set.Iic a) a :=
    hd1.hasDerivWithinAt.congr_of_eventuallyEq hleft hfa
  have hw2 : HasDerivWithinAt f d (Set.Ici a) a :=
    hd2.hasDerivWithinAt.congr_of_eventuallyEq hright (hfa.trans hg12)
  simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hw1.union hw2

private lemma hasDerivAt_three_piece {g₁ g₂ g₃ g₁' g₂' g₃' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg12 : g₁ a = g₂ a) (hg23 : g₂ b = g₃ b) (hd12 : g₁' a = g₂' a) (hd23 : g₂' b = g₃' b)
    (hd1 : ∀ w, HasDerivAt g₁ (g₁' w) w) (hd2 : ∀ w, HasDerivAt g₂ (g₂' w) w)
    (hd3 : ∀ w, HasDerivAt g₃ (g₃' w) w) (w : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ a then g₁ y else if y ≤ b then g₂ y else g₃ y)
      (if w ≤ a then g₁' w else if w ≤ b then g₂' w else g₃' w) w := by
  set f := fun y ↦ if y ≤ a then g₁ y else if y ≤ b then g₂ y else g₃ y
  rcases lt_trichotomy w a with hwa | rfl | hwa
  · rw [ite_eq_left hwa.le]
    refine (hd1 w).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hwa] with y hy; exact ite_eq_left hy.le
  · rw [ite_eq_left le_rfl]
    refine hasDerivAt_of_piecewise_glue (f := f) (ite_eq_left le_rfl) hg12
      (hd1 w) (hd12 ▸ hd2 w) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact ite_eq_left hy
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with
        y hy1 hy2
      rcases eq_or_lt_of_le (Set.mem_Ici.1 hy1) with rfl | hgt
      · exact (ite_eq_left le_rfl).trans hg12
      · dsimp only [f]; rw [ite_eq_right (not_le.2 hgt), ite_eq_left hy2.le]
  · rcases lt_trichotomy w b with hwb | rfl | hwb
    · rw [ite_eq_right (not_le.2 hwa), ite_eq_left hwb.le]
      refine (hd2 w).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hwa, gt_mem_nhds hwb] with y hy1 hy2
      dsimp only [f]; rw [ite_eq_right (not_le.2 hy1), ite_eq_left hy2.le]
    · rw [ite_eq_right (not_le.2 hab), ite_eq_left le_rfl]
      have hfb : f w = g₂ w := by
        dsimp only [f]; rw [ite_eq_right (not_le.2 hab), ite_eq_left le_rfl]
      refine hasDerivAt_of_piecewise_glue hfb hg23 (hd2 w) (hd23 ▸ hd3 w) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab)] with
          y hy2 hy1
        dsimp only [f]; rw [ite_eq_right (not_le.2 hy1), ite_eq_left (Set.mem_Iic.1 hy2)]
      · filter_upwards [self_mem_nhdsWithin] with y hy2
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hy2) with rfl | hgt
        · exact hfb.trans hg23
        · dsimp only [f]; rw [ite_eq_right (not_le.2 (hab.trans hgt)), ite_eq_right (not_le.2 hgt)]
    · rw [ite_eq_right (not_le.2 (hab.trans hwb)), ite_eq_right (not_le.2 hwb)]
      refine (hd3 w).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hwb] with y hy
      dsimp only [f]; rw [ite_eq_right (not_le.2 (hab.trans hy)), ite_eq_right (not_le.2 hy)]

private lemma abs_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {L_lip : ℝ}
    (hder : ∀ w, HasDerivAt f (f' w) w) (hbd : ∀ w, |f' w| ≤ L_lip) (w₁ w₂ : ℝ) :
    |f w₁ - f w₂| ≤ L_lip * |w₁ - w₂| := by
  have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (hder w).differentiableAt)
    (fun w _ ↦ by rw [(hder w).deriv, Real.norm_eq_abs]; exact hbd w)
    (Set.mem_univ w₂) (Set.mem_univ w₁)
  simpa only [Real.norm_eq_abs] using hm

private lemma twoPi_len_eq :
    (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) =
      ![2 * Real.pi] := by
  ext j; fin_cases j; simp

private lemma boxVol_twoPi :
    boxVol (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) =
      2 * Real.pi := by
  rw [twoPi_len_eq, boxVol_def, Fin.prod_univ_one, Matrix.cons_val_zero,
    safeLen_of_pos (mul_pos two_pos Real.pi_pos)]

private lemma freqSq_twoPi (k : Fin 1 → ℤ) :
    freqSq (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) k =
      (k 0 : ℝ) ^ 2 := by
  rw [twoPi_len_eq, freqSq_def, Fin.sum_univ_one, freq_of_pos (mul_pos two_pos Real.pi_pos)]
  simp only [Matrix.cons_val_zero]
  rw [mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne']

private lemma realComposeReal_smul_unitReal {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (c : ℝ) :
    let L := fun j ↦ b j - a j
    realComposeReal a b hab hs F hFc (c • unitReal L s) = F c • unitReal L 0 := by
  intro L
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  have hsmul : ((F c • unitReal L 0 : realSubmodule L 0) : PeriodicBoxSobolev L 0) =
      (F c : ℂ) • single L 0 0 1 := by
    rw [Submodule.coe_smul_of_tower, coe_unitReal, Complex.coe_smul]
  rw [coe_realComposeReal, hsmul, map_smul]
  filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc (c • unitReal L s).1,
    Lp.coeFn_smul (F c : ℂ) (toL2 a b hab (single L 0 0 1)),
    toL2_single a b hab (0 : Fin d → ℤ) (1 : ℂ)] with x hx1 hx2 hx3
  have hev : (eval a b (c • unitReal L s).1 x).re = c := by
    rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul, coe_unitReal, eval_single,
      boxChar_zero, mul_one, mul_one, Complex.ofReal_re]
  rw [hx1, hev, hx2, Pi.smul_apply, hx3, boxChar_zero, mul_one, smul_eq_mul, mul_one]

private lemma backwardHeatCutLiftReal_smul_unitReal {d : ℕ} (L : Fin d → ℝ) (s τ : ℝ) {C : ℝ}
    (hC : 1 ≤ C) (c : ℝ) :
    backwardHeatCutLiftReal L 0 s τ C (c • unitReal L 0) = (c * Real.exp τ) • unitReal L s := by
  apply Subtype.ext; ext k
  rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, real_smul_coeff, real_smul_coeff, unitReal_coeff, unitReal_coeff]
  by_cases hk0 : k = 0
  · subst hk0
    rw [freqSq_zero, add_zero, ite_eq_left hC, ite_eq_left rfl, mul_one]; push_cast; ring
  · simp [hk0]

private lemma backwardDuhamelOp_smul_unitReal {d : ℕ} (L : Fin d → ℝ) (s t T : ℝ) {C : ℝ}
    (hC : 1 ≤ C) (c : ℝ) :
    backwardDuhamelOp L s t T C (c • unitReal L 0) = (c * gammaCoeff t T 1) • unitReal L s := by
  apply Subtype.ext; ext k
  rw [backwardDuhamelOp_coeff, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    real_smul_coeff, real_smul_coeff, unitReal_coeff, unitReal_coeff]
  by_cases hk0 : k = 0
  · subst hk0
    rw [freqSq_zero, add_zero, ite_eq_left hC, ite_eq_left rfl]; push_cast; ring
  · simp [hk0]

private def scalarIter (F_cut : ℝ → ℝ) (t T K g₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    (K + 1)⁻¹ * (K * scalarIter F_cut t T K g₀ r + g₀ * Real.exp (T - t) -
      gammaCoeff t T 1 * F_cut (scalarIter F_cut t T K g₀ r))

private lemma iterSol_eq_scalarIter_smul_unitReal {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F_cut : ℝ → ℝ) (hFc : Continuous F_cut) (t T : ℝ) {C : ℝ} (hC : 1 ≤ C)
    (K g₀ : ℝ) (r : ℕ) :
    let L := fun j ↦ b j - a j
    iterSol a b hab hs F_cut hFc t T C K (g₀ • unitReal L 0) r =
      scalarIter F_cut t T K g₀ r • unitReal L s := by
  intro L
  induction r with
  | zero => simp [scalarIter]
  | succ r ih =>
    rw [iterSol_succ, ih, realComposeReal_smul_unitReal,
      backwardHeatCutLiftReal_smul_unitReal L s (T - t) hC g₀,
      backwardDuhamelOp_smul_unitReal L s t T hC, smul_smul, ← add_smul, ← sub_smul, smul_smul]
    congr 1; simp only [scalarIter]; ring

private lemma isBackwardHeatCutMild_smul_unitReal {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (Fε : ℝ → ℝ) (hFεc : Continuous Fε) (t₀ T : ℝ) {C : ℝ} (hC : 1 ≤ C) (g₀ : ℝ)
    {α : ℝ → ℝ} (hαc : Continuous α)
    (hode : ∀ t ∈ Set.Icc t₀ T,
      α t = g₀ * Real.exp (T - t) - ∫ τ in t..T, Fε (α τ) * Real.exp (τ - t)) :
    let L := fun j ↦ b j - a j
    IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C (g₀ • unitReal L 0)
      (fun τ ↦ α τ • unitReal L s) := by
  intro L
  rw [isBackwardHeatCutMild_def]
  refine ⟨(hαc.smul continuous_const).continuousOn, fun t ht ↦ ?_⟩
  let Ψ : ℝ →L[ℝ] realSubmodule L s := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitReal L s)
  have hint : IntervalIntegrable (fun τ ↦ Fε (α τ) * Real.exp (τ - t)) volume t T :=
    ((hFεc.comp hαc).mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
      |>.intervalIntegrable t T
  have hcongr : (∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C
      (realComposeReal a b hab hs Fε hFεc (α τ • unitReal L s))) =
      (∫ τ in t..T, Fε (α τ) * Real.exp (τ - t)) • unitReal L s := by
    calc (∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C
            (realComposeReal a b hab hs Fε hFεc (α τ • unitReal L s)))
        = ∫ τ in t..T, Ψ (Fε (α τ) * Real.exp (τ - t)) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            rw [realComposeReal_smul_unitReal,
              backwardHeatCutLiftReal_smul_unitReal L s (τ - t) hC]; rfl
      _ = Ψ (∫ τ in t..T, Fε (α τ) * Real.exp (τ - t)) :=
          ContinuousLinearMap.intervalIntegral_comp_comm Ψ hint
      _ = (∫ τ in t..T, Fε (α τ) * Real.exp (τ - t)) • unitReal L s := rfl
  rw [backwardHeatCutLiftReal_smul_unitReal L s (T - t) hC g₀, hcongr, ← sub_smul, ← hode t ht]

private lemma exp_half_bounds :
    8 / 5 < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 17 / 10 ∧
      Real.exp 1 < 14 / 5 ∧ 1 < Real.exp (1 / 2) := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (1 / 2)
  refine ⟨?_, ?_, by linarith, Real.one_lt_exp_iff.2 (by norm_num)⟩
  · nlinarith [sq_nonneg (Real.exp (1 / 2) - 8 / 5)]
  · nlinarith [sq_nonneg (17 / 10 - Real.exp (1 / 2))]

end PrivateHelpers

/-! ### 2. Clamped Derivative Vanishing and Non-Monotone Blow-Up (`thm:9` Disproof) -/

section Thm9Disproof

/-- Outside `[-M_ε, M_ε]`, the symmetrically clamped nonlinearity `cutoffNonlinear F M_ε` is
locally constant and therefore has derivative `0`. -/
theorem cutoff_nonmonotone_zero_deriv (F : ℝ → ℝ) (M_ε : ℝ) {w : ℝ}
    (hw : w ∉ Set.Icc (-M_ε) M_ε) :
    HasDerivAt (cutoffNonlinear F M_ε) 0 w ∧ deriv (cutoffNonlinear F M_ε) w = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  have hder : HasDerivAt (cutoffNonlinear F M_ε) 0 w := by
    rcases hw with hw | hw
    · refine (hasDerivAt_const w (F (-M_ε))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hw] with y hy; exact cutoffNonlinear_of_le_neg hy.le
    · rcases le_or_gt 0 M_ε with hM | hM
      · refine (hasDerivAt_const w (F M_ε)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hw] with y hy; exact cutoffNonlinear_of_ge hM hy.le
      · refine (hasDerivAt_const w (F (-M_ε))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ ?_)
        rw [cutoffNonlinear_def, max_eq_left ((min_le_left M_ε y).trans (by linarith))]
  exact ⟨hder, hder.deriv⟩

/-- Explicit `C¹` globally `10`-Lipschitz non-monotone nonlinearity satisfying `F 0 = 0`,
`F' w = 1` for `w ≤ 1`, `F' w = 1 - 11 * (w - 1)` on `[1, 2]`, and `F' w = -10` for `w ≥ 2`. -/
def nonmonotoneCounterF (w : ℝ) : ℝ :=
  if w ≤ 1 then w
  else if w ≤ 2 then 1 + (w - 1) - 11 / 2 * (w - 1) ^ 2
  else -10 * w + 33 / 2

/-- Definitional formula for `Papers.arxiv_2109_02870.nonmonotoneCounterF`. -/
theorem nonmonotoneCounterF_def (w : ℝ) :
    nonmonotoneCounterF w =
      if w ≤ 1 then w
      else if w ≤ 2 then 1 + (w - 1) - 11 / 2 * (w - 1) ^ 2
      else -10 * w + 33 / 2 := rfl

@[simp] theorem nonmonotoneCounterF_zero : nonmonotoneCounterF 0 = 0 := by
  rw [nonmonotoneCounterF_def, ite_eq_left zero_le_one]

private lemma nonmonotoneCounterDeriv_eq (w : ℝ) :
    (if w ≤ 1 then (1 : ℝ) else if w ≤ 2 then 1 - 11 * (w - 1) else -10) =
      max (-10) (min 1 (1 - 11 * (w - 1))) := by
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Pointwise derivative formula for `nonmonotoneCounterF`. -/
theorem hasDerivAt_nonmonotoneCounterF (w : ℝ) :
    HasDerivAt nonmonotoneCounterF
      (if w ≤ 1 then 1 else if w ≤ 2 then 1 - 11 * (w - 1) else -10) w :=
  hasDerivAt_three_piece one_lt_two
    (g₁ := fun y ↦ y) (g₂ := fun y ↦ 1 + (y - 1) - 11 / 2 * (y - 1) ^ 2)
    (g₃ := fun y ↦ -10 * y + 33 / 2)
    (g₁' := fun _ ↦ 1) (g₂' := fun y ↦ 1 - 11 * (y - 1)) (g₃' := fun _ ↦ -10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun y ↦ hasDerivAt_id y)
    (fun y ↦ by
      have hsub : HasDerivAt (fun z : ℝ ↦ z - 1) 1 y :=
        (hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).sub_const 1
      exact ((hsub.const_add 1).sub ((hsub.pow 2).const_mul (11 / 2))).congr_deriv (by ring))
    (fun y ↦ (((hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).const_mul (-10)).add_const
      (33 / 2)).congr_deriv (by ring)) w

/-- `nonmonotoneCounterF` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_nonmonotoneCounterF : ContDiff ℝ 1 nonmonotoneCounterF := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_nonmonotoneCounterF w).differentiableAt, ?_⟩
  have hfun : deriv nonmonotoneCounterF = fun w ↦ max (-10) (min 1 (1 - 11 * (w - 1))) := by
    ext w; rw [(hasDerivAt_nonmonotoneCounterF w).deriv, nonmonotoneCounterDeriv_eq]
  rw [hfun]; fun_prop

private lemma abs_nonmonotoneCounterF_sub_le (w₁ w₂ : ℝ) :
    |nonmonotoneCounterF w₁ - nonmonotoneCounterF w₂| ≤ 10 * |w₁ - w₂| := by
  refine abs_sub_le_of_abs_deriv_le hasDerivAt_nonmonotoneCounterF (fun w ↦ ?_) w₁ w₂
  rw [nonmonotoneCounterDeriv_eq, abs_le]
  exact ⟨(le_max_left _ _).trans' (by norm_num),
    max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩

private lemma nonmonotoneCounterF_sSup_deriv {M : ℝ} (hM : 0 ≤ M) :
    (1 : ℝ) ≤ sSup (deriv nonmonotoneCounterF '' Set.Icc (-M) M) ∧
      sSup (deriv nonmonotoneCounterF '' Set.Icc (-M) M) ≤ 10 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, hM⟩
  have hd0 : deriv nonmonotoneCounterF 0 = 1 := by
    rw [(hasDerivAt_nonmonotoneCounterF 0).deriv, ite_eq_left zero_le_one]
  have hup : ∀ x ∈ deriv nonmonotoneCounterF '' Set.Icc (-M) M, x ≤ 1 := by
    rintro _ ⟨w, -, rfl⟩
    rw [(hasDerivAt_nonmonotoneCounterF w).deriv, nonmonotoneCounterDeriv_eq]
    exact max_le (by norm_num) (min_le_left _ _)
  refine ⟨?_, (csSup_le ((Set.nonempty_Icc.2 (by linarith : -M ≤ M)).image _) hup).trans
    (by norm_num)⟩
  rw [← hd0]
  exact le_csSup ⟨1, hup⟩ ⟨0, h0, rfl⟩

private lemma scalarIter_nonmonotone_ge (r : ℕ) :
    10 * (r : ℝ) ≤ scalarIter nonmonotoneCounterF (1 / 2) 1 (stabConst 10 (1 / 2) 1 2) 100 r := by
  set K := stabConst 10 (1 / 2) 1 2
  obtain ⟨he2_gt, _, he1_lt, _⟩ := exp_half_bounds
  have hK_pos : 0 < K := stabConst_pos 10 (1 / 2) zero_lt_one two_pos
  have hK1_pos : 0 < K + 1 := by linarith
  have hK_le : K ≤ 9 := by
    dsimp only [K]; rw [stabConst_def, gammaBar_def]
    have hsq : Real.exp (1 * 2) = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    refine max_le ?_ (by rw [hsq]; nlinarith [Real.exp_pos 1])
    rw [show (1 - 1 / 2) * (2 : ℝ) = 1 by norm_num]; linarith
  have hγ : gammaCoeff (1 / 2) 1 1 = Real.exp (1 / 2) - 1 := by
    rw [gammaCoeff_eq_div one_ne_zero]; norm_num
  induction r with
  | zero => simp [scalarIter]
  | succ r ih =>
    rcases r with _ | r
    · simp only [scalarIter, mul_zero, zero_add, nonmonotoneCounterF_zero, sub_zero,
        Nat.cast_one, mul_one]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact (le_inv_mul_iff₀ hK1_pos).2 (by linarith)
    · set c := scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 (r + 1)
      have hc_ge10 : 10 ≤ c := by
        have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
      have hFc : nonmonotoneCounterF c = -10 * c + 33 / 2 := by
        rw [nonmonotoneCounterF_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      change 10 * ((r + 1 + 1 : ℕ) : ℝ) ≤
        (K + 1)⁻¹ * (K * c + 100 * Real.exp (1 - 1 / 2) -
          gammaCoeff (1 / 2) 1 1 * nonmonotoneCounterF c)
      rw [hFc, hγ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, le_inv_mul_iff₀ hK1_pos]
      push_cast at ih ⊢; nlinarith

/-- **Non-monotone blow-up disproof**: `nonmonotoneCounterF` is `C¹`, globally `10`-Lipschitz, and
satisfies `nonmonotoneCounterF 0 = 0` with `sSup (F' '' [-M, M]) ∈ [1, 10]` for every `M ≥ 0`, yet
on `(0, 2π)` (`s = 1`, `t = 1 / 2`, `T = 1`, `C = 2`, `K = stabConst 10 (1 / 2) 1 2`,
`gTε = 100 • unitReal L 0`) the iterative sequence blows up in `H¹(0, 2π)` both without clamping
and across clamped nonlinearities `cutoffNonlinear nonmonotoneCounterF M_ε` (`M_ε ≥ 1`). -/
theorem thm9_nonmonotone_blowup_disproof :
    (nonmonotoneCounterF 0 = 0 ∧ ContDiff ℝ 1 nonmonotoneCounterF ∧
      (∀ M ≥ (0 : ℝ),
        (1 : ℝ) ≤ sSup (deriv nonmonotoneCounterF '' Set.Icc (-M) M) ∧
          sSup (deriv nonmonotoneCounterF '' Set.Icc (-M) M) ≤ 10) ∧
      (∀ w₁ w₂ : ℝ, |nonmonotoneCounterF w₁ - nonmonotoneCounterF w₂| ≤ 10 * |w₁ - w₂|)) ∧
    (let a : Fin 1 → ℝ := ![0]
     let b : Fin 1 → ℝ := ![2 * Real.pi]
     let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (mul_pos two_pos Real.pi_pos)
     let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
     let L : Fin 1 → ℝ := fun j ↦ b j - a j
     let K : ℝ := stabConst 10 (1 / 2) 1 2
     let gTε : realSubmodule L 0 := (100 : ℝ) • unitReal L 0
     (∀ B : ℝ, ∃ r : ℕ,
       B < ‖iterSol a b hab hs nonmonotoneCounterF contDiff_nonmonotoneCounterF.continuous
         (1 / 2) 1 2 K gTε r‖) ∧
     (∀ B : ℝ, ∃ M_ε ≥ (1 : ℝ), ∃ r : ℕ,
       B < ‖iterSol a b hab hs (cutoffNonlinear nonmonotoneCounterF M_ε)
         (continuous_cutoffNonlinear contDiff_nonmonotoneCounterF.continuous M_ε)
         (1 / 2) 1 2 K gTε r‖)) := by
  refine ⟨⟨nonmonotoneCounterF_zero, contDiff_nonmonotoneCounterF,
    fun M hM ↦ nonmonotoneCounterF_sSup_deriv hM, abs_nonmonotoneCounterF_sub_le⟩, ?_⟩
  intro a b hab hs L K gTε
  have hC1 : (1 : ℝ) ≤ 2 := one_le_two
  have hvol_gt1 : 1 < Real.sqrt (boxVol L) := by
    rw [boxVol_twoPi, Real.lt_sqrt zero_le_one, one_pow]; linarith [Real.two_le_pi]
  have hunclamped : ∀ B : ℝ, ∃ r : ℕ,
      B < ‖iterSol a b hab hs nonmonotoneCounterF contDiff_nonmonotoneCounterF.continuous
        (1 / 2) 1 2 K gTε r‖ := fun B ↦ by
    obtain ⟨r, hr⟩ := exists_nat_gt (max B 0 / 10)
    refine ⟨r, ?_⟩
    have hB_lt : B < 10 * (r : ℝ) :=
      (le_max_left B 0).trans_lt ((div_lt_iff₀' (by norm_num : (0 : ℝ) < 10)).1 hr)
    have hc := scalarIter_nonmonotone_ge r
    have hnn : 0 ≤ scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 r :=
      (by positivity : (0 : ℝ) ≤ 10 * r).trans hc
    have heq := iterSol_eq_scalarIter_smul_unitReal a b hab hs nonmonotoneCounterF
      contDiff_nonmonotoneCounterF.continuous (1 / 2) 1 hC1 K 100 r
    dsimp only at heq
    rw [heq, norm_smul, Real.norm_of_nonneg hnn, norm_unitReal]
    nlinarith
  refine ⟨hunclamped, fun B ↦ ?_⟩
  obtain ⟨r, hr⟩ := hunclamped B
  let M_ε : ℝ := max 1 (∑ j ∈ Finset.range r,
    |scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 j|)
  have hscalar_eq : ∀ j ≤ r,
      scalarIter (cutoffNonlinear nonmonotoneCounterF M_ε) (1 / 2) 1 K 100 j =
        scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj_lt : j < r := Nat.lt_of_succ_le hj
      have habs : |scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 j| ≤ M_ε :=
        (Finset.single_le_sum (f := fun i ↦ |scalarIter nonmonotoneCounterF (1 / 2) 1 K 100 i|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_range.2 hj_lt)).trans (le_max_right 1 _)
      simp only [scalarIter, ih hj_lt.le, cutoffNonlinear_of_abs_le habs]
  refine ⟨M_ε, le_max_left _ _, r, ?_⟩
  have heq1 := iterSol_eq_scalarIter_smul_unitReal a b hab hs
    (cutoffNonlinear nonmonotoneCounterF M_ε)
    (continuous_cutoffNonlinear contDiff_nonmonotoneCounterF.continuous M_ε) (1 / 2) 1 hC1 K 100 r
  have heq2 := iterSol_eq_scalarIter_smul_unitReal a b hab hs nonmonotoneCounterF
    contDiff_nonmonotoneCounterF.continuous (1 / 2) 1 hC1 K 100 r
  dsimp only at heq1 heq2
  rwa [heq1, hscalar_eq r le_rfl, ← heq2]

end Thm9Disproof

/-! ### 3. Failure of Unweighted `Hˢ` Step Contraction (`thm:10`, `\eqref{eq:3.7}` Disproof) -/

section StepContractionDisproof

/-- Explicit `C¹` globally monotone `2`-Lipschitz nonlinearity equal to `w + w ^ 3 / 3` on
`[-1, 1]`, `2 * w - 2 / 3` for `w ≥ 1`, and `2 * w + 2 / 3` for `w ≤ -1`, whose derivative lies
in `[1, 2]` everywhere on `ℝ`. -/
def cubicMonotoneCounterF (w : ℝ) : ℝ :=
  if w ≤ -1 then 2 * w + 2 / 3
  else if w ≤ 1 then w + w ^ 3 / 3
  else 2 * w - 2 / 3

/-- Definitional formula for `Papers.arxiv_2109_02870.cubicMonotoneCounterF`. -/
theorem cubicMonotoneCounterF_def (w : ℝ) :
    cubicMonotoneCounterF w =
      if w ≤ -1 then 2 * w + 2 / 3
      else if w ≤ 1 then w + w ^ 3 / 3
      else 2 * w - 2 / 3 := rfl

@[simp] theorem cubicMonotoneCounterF_zero : cubicMonotoneCounterF 0 = 0 := by
  rw [cubicMonotoneCounterF_def]; norm_num

/-- On `[-1, 1]`, `cubicMonotoneCounterF w = w + w ^ 3 / 3`. -/
theorem cubicMonotoneCounterF_of_abs_le {w : ℝ} (hw : |w| ≤ 1) :
    cubicMonotoneCounterF w = w + w ^ 3 / 3 := by
  rcases abs_le.1 hw with ⟨hl, hr⟩
  rcases eq_or_lt_of_le hl with rfl | hlt
  · rw [cubicMonotoneCounterF_def]; norm_num
  · rw [cubicMonotoneCounterF_def, ite_eq_right (not_le.2 hlt), ite_eq_left hr]

/-- Pointwise derivative `HasDerivAt cubicMonotoneCounterF (min 2 (1 + w ^ 2)) w` for all `w`. -/
theorem hasDerivAt_cubicMonotoneCounterF (w : ℝ) :
    HasDerivAt cubicMonotoneCounterF (min 2 (1 + w ^ 2)) w := by
  have hpiece : HasDerivAt cubicMonotoneCounterF
      (if w ≤ -1 then 2 else if w ≤ 1 then 1 + w ^ 2 else 2) w :=
    hasDerivAt_three_piece (by norm_num : (-1 : ℝ) < 1)
      (g₁ := fun y ↦ 2 * y + 2 / 3) (g₂ := fun y ↦ y + y ^ 3 / 3) (g₃ := fun y ↦ 2 * y - 2 / 3)
      (g₁' := fun _ ↦ 2) (g₂' := fun y ↦ 1 + y ^ 2) (g₃' := fun _ ↦ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y ↦ (((hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).const_mul 2).add_const
        (2 / 3)).congr_deriv (by ring))
      (fun y ↦ ((hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).add
        ((((hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).pow 3).div_const 3))).congr_deriv
        (by dsimp; ring))
      (fun y ↦ (((hasDerivAt_id y : HasDerivAt (fun z ↦ z) 1 y).const_mul 2).sub_const
        (2 / 3)).congr_deriv (by ring)) w
  refine hpiece.congr_deriv ?_
  split_ifs with h1 h2
  · exact (min_eq_left (by nlinarith)).symm
  · exact (min_eq_right (by nlinarith)).symm
  · exact (min_eq_left (by nlinarith)).symm

/-- `cubicMonotoneCounterF` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_cubicMonotoneCounterF : ContDiff ℝ 1 cubicMonotoneCounterF := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_cubicMonotoneCounterF w).differentiableAt, ?_⟩
  have hfun : deriv cubicMonotoneCounterF = fun w ↦ min 2 (1 + w ^ 2) := by
    ext w; exact (hasDerivAt_cubicMonotoneCounterF w).deriv
  rw [hfun]; fun_prop

/-- The derivative of `cubicMonotoneCounterF` satisfies `1 ≤ F' w ≤ 2` for every `w : ℝ`. -/
theorem deriv_cubicMonotoneCounterF_bounds (w : ℝ) :
    1 ≤ deriv cubicMonotoneCounterF w ∧ deriv cubicMonotoneCounterF w ≤ 2 := by
  rw [(hasDerivAt_cubicMonotoneCounterF w).deriv]
  exact ⟨le_min one_le_two (le_add_of_nonneg_right (sq_nonneg w)), min_le_left _ _⟩

/-- `cubicMonotoneCounterF` is globally monotone on `ℝ`. -/
theorem monotone_cubicMonotoneCounterF : Monotone cubicMonotoneCounterF :=
  monotone_of_deriv_nonneg
    (fun w ↦ (hasDerivAt_cubicMonotoneCounterF w).differentiableAt)
    (fun w ↦ zero_le_one.trans (deriv_cubicMonotoneCounterF_bounds w).1)

/-- `cubicMonotoneCounterF` is globally `2`-Lipschitz on `ℝ`. -/
theorem abs_cubicMonotoneCounterF_sub_le (w₁ w₂ : ℝ) :
    |cubicMonotoneCounterF w₁ - cubicMonotoneCounterF w₂| ≤ 2 * |w₁ - w₂| := by
  refine abs_sub_le_of_abs_deriv_le hasDerivAt_cubicMonotoneCounterF (fun w ↦ ?_) w₁ w₂
  rw [abs_le]
  exact ⟨by linarith [le_min one_le_two (le_add_of_nonneg_right (sq_nonneg w))],
    min_le_left _ _⟩

/-- Real single-mode cosine element `e₁ + e_{-1}` in
`realSubmodule (fun j ↦ ![2π] j - ![0] j) s` on `(0, 2π)` with Fourier coefficients `1` at modes
`![1]` and `![-1]` and `0` elsewhere. -/
def cosModeReal (s : ℝ) :
    realSubmodule (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) s :=
  let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
  ⟨single L s ![1] 1 + single L s ![-1] 1, by
    rw [mem_realSubmodule]; ext k
    simp only [conj_coeff, add_coeff, single_coeff]
    have h1 : (-k = (![1] : Fin 1 → ℤ)) ↔ k = ![-1] := by
      rw [neg_eq_iff_eq_neg]; congr! 1; ext j; fin_cases j; rfl
    have h2 : (-k = (![-1] : Fin 1 → ℤ)) ↔ k = ![1] := by
      rw [neg_eq_iff_eq_neg]; congr! 1; ext j; fin_cases j; rfl
    simp only [h1, h2]; split_ifs <;> simp⟩

/-- Definitional formula for `Papers.arxiv_2109_02870.cosModeReal`. -/
theorem cosModeReal_def (s : ℝ) :
    (cosModeReal s).1 =
      single (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) s ![1] 1 +
        single (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j)
          s ![-1] 1 := rfl

@[simp] theorem cosModeReal_coeff (s : ℝ) (k : Fin 1 → ℤ) :
    (cosModeReal s).1.coeff k = if k = ![1] then 1 else if k = ![-1] then 1 else 0 := by
  have hne : (![1] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by have := congrFun h 0; norm_num at this
  rw [cosModeReal_def, add_coeff, single_coeff, single_coeff]
  by_cases h1 : k = ![1]
  · subst h1; simp [hne]
  · by_cases h2 : k = ![-1]
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma mul_single_single {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (k₁ k₂ : Fin d → ℤ) (c₁ c₂ : ℂ) :
    PeriodicBox.mul hs (single L s k₁ c₁) (single L s k₂ c₂) =
      single L s (k₁ + k₂) (c₁ * c₂) := by
  ext k; rw [mul_coeff, single_coeff, tsum_eq_single k₁]
  · simp only [single_coeff, ↓reduceIte, sub_eq_iff_eq_add', mul_ite, mul_zero]
  · intro m hm; simp [single_coeff, hm]

private lemma realEval_half_cosModeReal {s : ℝ} (hs : ((1 : ℕ) : ℝ) / 2 < s) (x : Fin 1 → ℝ) :
    realEval ![0] ![2 * Real.pi] ((1 / 2 : ℝ) • cosModeReal s) x = Real.cos (x 0) := by
  have hch (m : ℤ) : boxChar ![0] ![2 * Real.pi] ![m] x =
      Complex.exp (((m : ℝ) * x 0 : ℂ) * Complex.I) := by
    rw [boxChar_def, Fin.sum_univ_one, twoPi_len_eq, freq_of_pos (mul_pos two_pos Real.pi_pos)]
    simp only [Matrix.cons_val_zero, sub_zero]
    rw [mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne']; congr 1; push_cast; ring
  rw [realEval_def, Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul, cosModeReal_def,
    eval_add ![0] ![2 * Real.pi] hs, eval_single, eval_single, one_mul, one_mul, hch 1, hch (-1)]
  have hexp1 : Complex.exp (((1 : ℤ) * x 0 : ℂ) * Complex.I) =
      Complex.cos (x 0) + Complex.sin (x 0) * Complex.I := by
    simpa using Complex.exp_mul_I (x 0 : ℂ)
  have hexp2 : Complex.exp (((-1 : ℤ) * x 0 : ℂ) * Complex.I) =
      Complex.cos (x 0) - Complex.sin (x 0) * Complex.I := by
    have h := Complex.exp_mul_I (-(x 0 : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg] at h
    convert h using 2 <;> [ (push_cast; ring); ring ]
  have hsum : (((1 / 2 : ℝ) : ℂ) * (Complex.exp ((((1 : ℤ) : ℝ) * x 0 : ℂ) * Complex.I) +
      Complex.exp ((((-1 : ℤ) : ℝ) * x 0 : ℂ) * Complex.I))) = ((Real.cos (x 0) : ℝ) : ℂ) := by
    push_cast at hexp1 hexp2 ⊢; rw [hexp1, hexp2, ← Complex.ofReal_cos]; ring
  rw [hsum, Complex.ofReal_re]

private lemma powRealSucc_cosModeReal_two_coeff_three
    (hs : ((1 : ℕ) : ℝ) / 2 < (16 : ℝ)) :
    (powRealSucc hs (cosModeReal 16) 2).1.coeff ![3] = 1 := by
  have hvec (m₁ m₂ : ℤ) : (![m₁] : Fin 1 → ℤ) + ![m₂] = ![m₁ + m₂] := by
    ext j; fin_cases j; rfl
  have hne (m : ℤ) (hm : (3 : ℤ) ≠ m) : (![3] : Fin 1 → ℤ) ≠ ![m] := fun h ↦
    hm (congrFun h 0)
  rw [powRealSucc_succ, powRealSucc_succ, powRealSucc_zero, coe_mulReal, coe_mulReal,
    cosModeReal_def]
  simp only [PeriodicBox.add_mul, PeriodicBox.mul_add, mul_single_single hs, one_mul, hvec]
  norm_num only [Int.reduceAdd, Int.reduceNeg]
  simp only [add_coeff, single_coeff, ↓reduceIte,
    hne 1 (by norm_num), hne (-1) (by norm_num), hne (-3) (by norm_num)]
  ring

private lemma realComposeReal_half_cosModeReal_cubic
    (hab : ∀ j : Fin 1, (![0] : Fin 1 → ℝ) j < (![2 * Real.pi] : Fin 1 → ℝ) j)
    (hs : ((1 : ℕ) : ℝ) / 2 < (16 : ℝ)) :
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let u₁ : realSubmodule L 16 := (1 / 2 : ℝ) • cosModeReal 16
    realComposeReal a b hab hs cubicMonotoneCounterF contDiff_cubicMonotoneCounterF.continuous u₁ =
      inclusionReal L (nonneg_of_div_two_lt hs) (u₁ + (1 / 3 : ℝ) • powRealSucc hs u₁ 2) := by
  intro a b L u₁
  set w : realSubmodule L 16 := u₁ + (1 / 3 : ℝ) • powRealSucc hs u₁ 2
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_realCompose_ae_eq a b hab hs cubicMonotoneCounterF
      contDiff_cubicMonotoneCounterF.continuous u₁.1,
    toL2_inclusion_ae_eq_eval a b hab hs w.1] with x hx1 hx2
  rw [coe_realComposeReal, coe_inclusionReal, hx1, hx2, ← realEval_def a b u₁ x]
  have hcos : realEval a b u₁ x = Real.cos (x 0) := realEval_half_cosModeReal hs x
  have hcub : cubicMonotoneCounterF (realEval a b u₁ x) =
      realEval a b u₁ x + realEval a b u₁ x ^ 3 / 3 :=
    cubicMonotoneCounterF_of_abs_le (hcos ▸ Real.abs_cos_le_one (x 0))
  have heval_w : eval a b w.1 x =
      ((realEval a b u₁ x + realEval a b u₁ x ^ 3 / 3 : ℝ) : ℂ) := by
    dsimp only [w]
    rw [Submodule.coe_add, eval_add a b hs, eval_coe_realSubmodule a b u₁ x,
      Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul,
      eval_coe_realSubmodule a b (powRealSucc hs u₁ 2) x, realEval_powRealSucc a b hs]
    push_cast; ring
  rw [hcub, heval_w]

private lemma norm_half_cosModeReal_lt :
    ‖((1 / 2 : ℝ) • cosModeReal 16)‖ < Real.sqrt (2 * Real.pi) * 200 := by
  let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
  set u₁ : realSubmodule L 16 := (1 / 2 : ℝ) • cosModeReal 16
  have hne : (![1] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hsq_sum : ‖u₁.1‖ ^ 2 =
      boxVol L * (1 + freqSq L ![1]) ^ (16 : ℝ) * ‖u₁.1.coeff ![1]‖ ^ 2 +
        boxVol L * (1 + freqSq L ![-1]) ^ (16 : ℝ) * ‖u₁.1.coeff ![-1]‖ ^ 2 := by
    have hsum : HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ (16 : ℝ) * ‖u₁.1.coeff k‖ ^ 2)
        (∑ k ∈ ({![1], ![-1]} : Finset (Fin 1 → ℤ)),
          boxVol L * (1 + freqSq L k) ^ (16 : ℝ) * ‖u₁.1.coeff k‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero (s := {![1], ![-1]}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [u₁, real_smul_coeff, hk.1, hk.2]
    exact ((hasSum_norm_sq u₁.1).unique hsum).trans (Finset.sum_pair hne)
  have hf1 : freqSq L ![1] = 1 := by rw [freqSq_twoPi]; norm_num
  have hf2 : freqSq L ![-1] = 1 := by rw [freqSq_twoPi]; norm_num
  have hc1 : ‖u₁.1.coeff ![1]‖ = 1 / 2 := by simp [u₁, real_smul_coeff]
  have hc2 : ‖u₁.1.coeff ![-1]‖ = 1 / 2 := by simp [u₁, real_smul_coeff, hne.symm]
  have hnorm_sq : ‖u₁‖ ^ 2 = 2 * Real.pi * 32768 := by
    change ‖u₁.1‖ ^ 2 = _
    rw [hsq_sum, boxVol_twoPi, hf1, hf2, hc1, hc2,
      show (1 + (1 : ℝ)) ^ (16 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) by norm_cast]
    norm_num; ring
  have hrhs_pos : 0 < Real.sqrt (2 * Real.pi) * 200 := by positivity
  refine (pow_lt_pow_iff_left₀ (norm_nonneg u₁) hrhs_pos.le two_ne_zero).1 ?_
  rw [hnorm_sq, mul_pow, Real.sq_sqrt (mul_pos two_pos Real.pi_pos).le]
  nlinarith [Real.pi_pos]

private lemma exp_five_ten_bounds :
    144 < Real.exp 5 - 1 ∧ Real.exp 10 + 1 < 24000 ∧
      stabConst 2 (1 / 2) 1 10 = Real.exp 10 := by
  have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by simp [← Real.exp_nat_mul]
  have hexp10 : Real.exp 10 = Real.exp 5 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have h5_gt : 145 < Real.exp 5 := by
    rw [hexp5]
    have h1 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)
    linarith [show (145 : ℝ) < (271 / 100 : ℝ) ^ 5 by norm_num]
  have h5_lt : Real.exp 5 < 150 := by
    rw [hexp5]
    have h1 := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num : (5 : ℕ) ≠ 0)
    linarith [show (272 / 100 : ℝ) ^ 5 < (150 : ℝ) by norm_num]
  refine ⟨by linarith, by rw [hexp10]; nlinarith [Real.exp_pos 5], ?_⟩
  rw [stabConst_def, gammaBar_def, show (1 - 1 / 2) * (10 : ℝ) = 5 by norm_num,
    show (1 : ℝ) * 10 = 10 by norm_num]
  exact max_eq_right (by rw [hexp10]; nlinarith)

/-- **Unweighted `Hˢ` single-step contraction disproof**: `cubicMonotoneCounterF` is `C¹`,
globally monotone, and globally `2`-Lipschitz with `1 ≤ F' ≤ 2` everywhere on `ℝ`, yet on
`H¹⁶(0, 2π)` (`t = 1 / 2`, `T = 1`, `C = 10`, `K = stabConst 2 (1 / 2) 1 10`,
`gTε = ((K + 1) / (2 * e)) • cosModeReal 0`) the first iterate equals `(1 / 2) • cosModeReal 16`
(evaluating pointwise to `cos x ∈ [-1, 1]`), cubic harmonic generation populates retained mode
`k = ![3]` (`1 + 3 ^ 2 = 10 ≤ C`), and `‖u² - u¹‖ > ‖u¹ - u⁰‖`, refuting `‖u² - u¹‖ ≤ μ_bar *
‖u¹ - u⁰‖` for every `μ_bar ∈ (0, 1)`. -/
theorem thm10_step_contraction_erratum_disproof :
    (cubicMonotoneCounterF 0 = 0 ∧ ContDiff ℝ 1 cubicMonotoneCounterF ∧
      Monotone cubicMonotoneCounterF ∧
      (∀ w₁ w₂ : ℝ, |cubicMonotoneCounterF w₁ - cubicMonotoneCounterF w₂| ≤ 2 * |w₁ - w₂|) ∧
      (∀ w : ℝ, 1 ≤ deriv cubicMonotoneCounterF w ∧ deriv cubicMonotoneCounterF w ≤ 2)) ∧
    (let a : Fin 1 → ℝ := ![0]
     let b : Fin 1 → ℝ := ![2 * Real.pi]
     let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (mul_pos two_pos Real.pi_pos)
     let hs : ((1 : ℕ) : ℝ) / 2 < (16 : ℝ) := by norm_num
     let L : Fin 1 → ℝ := fun j ↦ b j - a j
     let K : ℝ := stabConst 2 (1 / 2) 1 10
     let gTε : realSubmodule L 0 := ((K + 1) / (2 * Real.exp 1)) • cosModeReal 0
     let u := iterSol a b hab hs cubicMonotoneCounterF
       contDiff_cubicMonotoneCounterF.continuous (1 / 2) 1 10 K gTε
     u 1 = (1 / 2 : ℝ) • cosModeReal 16 ∧
       (∀ x : Fin 1 → ℝ, realEval a b (u 1) x = Real.cos (x 0)) ∧
       (powRealSucc hs (cosModeReal 16) 2).1.coeff ![3] = 1 ∧
       (u 2 - u 1).1.coeff ![3] ≠ 0 ∧
       ‖u 1 - u 0‖ < ‖u 2 - u 1‖ ∧
       (∀ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ¬ (‖u 2 - u 1‖ ≤ μ_bar * ‖u 1 - u 0‖))) := by
  refine ⟨⟨cubicMonotoneCounterF_zero, contDiff_cubicMonotoneCounterF,
    monotone_cubicMonotoneCounterF, abs_cubicMonotoneCounterF_sub_le,
    deriv_cubicMonotoneCounterF_bounds⟩, ?_⟩
  intro a b hab hs L K gTε u
  have hK_pos : 0 < K := stabConst_pos 2 (1 / 2) zero_lt_one (by norm_num)
  have hK1_ne : K + 1 ≠ 0 := by linarith
  have hcomp0 : realComposeReal a b hab hs cubicMonotoneCounterF
      contDiff_cubicMonotoneCounterF.continuous 0 = 0 := by
    simpa [cubicMonotoneCounterF_zero] using
      realComposeReal_smul_unitReal a b hab hs cubicMonotoneCounterF
        contDiff_cubicMonotoneCounterF.continuous 0
  have hlift_g : backwardHeatCutLiftReal L 0 16 (1 - 1 / 2) 10 gTε =
      ((K + 1) / 2 : ℝ) • cosModeReal 16 := by
    apply Subtype.ext; ext k
    rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, real_smul_coeff, real_smul_coeff, cosModeReal_coeff,
      cosModeReal_coeff]
    by_cases h1 : k = ![1]
    · subst h1
      rw [ite_eq_left rfl, freqSq_twoPi, show ((![1] : Fin 1 → ℤ) 0 : ℝ) ^ 2 = 1 by norm_num,
        ite_eq_left (by norm_num : (1 : ℝ) + 1 ≤ 10),
        show (1 - 1 / 2) * ((1 : ℝ) + 1) = 1 by norm_num, mul_one]
      push_cast; field_simp [(Real.exp_pos 1).ne']
    · by_cases h2 : k = ![-1]
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, freqSq_twoPi,
          show ((![-1] : Fin 1 → ℤ) 0 : ℝ) ^ 2 = 1 by norm_num,
          ite_eq_left (by norm_num : (1 : ℝ) + 1 ≤ 10),
          show (1 - 1 / 2) * ((1 : ℝ) + 1) = 1 by norm_num, mul_one]
        push_cast; field_simp [(Real.exp_pos 1).ne']
      · simp [h1, h2]
  have hu1 : u 1 = (1 / 2 : ℝ) • cosModeReal 16 := by
    dsimp only [u]
    rw [iterSol_succ, iterSol_zero, smul_zero, zero_add, hcomp0, map_zero, sub_zero, hlift_g,
      smul_smul]
    congr 1; field_simp [hK1_ne]
  have hpow_u1 : powRealSucc hs ((1 / 2 : ℝ) • cosModeReal 16) 2 =
      (1 / 8 : ℝ) • powRealSucc hs (cosModeReal 16) 2 := by
    simp only [powRealSucc_succ, powRealSucc_zero, smul_mulReal, mulReal_smul, smul_smul]
    norm_num
  have hc3_pow := powRealSucc_cosModeReal_two_coeff_three hs
  have hf3 : 1 + freqSq L ![3] = 10 := by rw [freqSq_twoPi]; norm_num
  have h3_ne1 : (![3] : Fin 1 → ℤ) ≠ ![1] := fun h ↦ by have := congrFun h 0; norm_num at this
  have h3_nem1 : (![3] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hc3_u2 : (u 2 - u 1).1.coeff ![3] =
      -(((K + 1)⁻¹ * gammaCoeff (1 / 2) 1 10 * (1 / 24) : ℝ) : ℂ) := by
    have hu2_step : u 2 = (K + 1)⁻¹ • (K • u 1 + backwardHeatCutLiftReal L 0 16 (1 - 1 / 2) 10 gTε -
        backwardDuhamelOp L 16 (1 / 2) 1 10 (realComposeReal a b hab hs cubicMonotoneCounterF
          contDiff_cubicMonotoneCounterF.continuous (u 1))) :=
      iterSol_succ _ _ _ _ _ _ _ _ _ _ _ 1
    rw [hu2_step, hlift_g, hu1, realComposeReal_half_cosModeReal_cubic hab hs]
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_add, sub_coeff,
      add_coeff, real_smul_coeff, backwardDuhamelOp_coeff, coe_inclusionReal, inclusion_coeff,
      cosModeReal_coeff, h3_ne1, h3_nem1, ↓reduceIte, mul_zero, add_zero, zero_sub, sub_zero,
      hpow_u1, hc3_pow, hf3, le_refl]
    push_cast; ring
  have hγ10 : gammaCoeff (1 / 2) 1 10 = (Real.exp 5 - 1) / 10 := by
    rw [gammaCoeff_eq_div (by norm_num : (10 : ℝ) ≠ 0)]; congr 1; norm_num
  obtain ⟨he5_gt, he10_lt, hK_eq⟩ := exp_five_ten_bounds
  have hK_val : K = Real.exp 10 := hK_eq
  have hc3_norm : (1 / 40000 : ℝ) < ‖(u 2 - u 1).1.coeff ![3]‖ := by
    rw [hc3_u2, norm_neg, Complex.norm_real, hγ10, hK_val, Real.norm_of_nonneg (by positivity)]
    have hden_pos : 0 < 240 * (Real.exp 10 + 1) := by positivity
    have hrew : (Real.exp 10 + 1)⁻¹ * ((Real.exp 5 - 1) / 10) * (1 / 24) =
        (Real.exp 5 - 1) / (240 * (Real.exp 10 + 1)) := by
      field_simp [(by positivity : Real.exp 10 + 1 ≠ 0)]
      ring
    rw [hrew, div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hc3_ne : (u 2 - u 1).1.coeff ![3] ≠ 0 :=
    norm_ne_zero_iff.1 ((by positivity : (0 : ℝ) < 1 / 40000).trans hc3_norm).ne'
  have hwt3 : normWeight L 16 ![3] = Real.sqrt (2 * Real.pi) * (10 : ℝ) ^ (8 : ℕ) := by
    rw [normWeight_def, boxVol_twoPi, sobolevWeight_def, hf3,
      show (16 : ℝ) / 2 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hu2_gt : Real.sqrt (2 * Real.pi) * 2500 < ‖u 2 - u 1‖ := by
    have hle := norm_coeff_le (u 2 - u 1).1 ![3]
    rw [hwt3] at hle
    have hlt := mul_lt_mul_of_pos_left hc3_norm
      (show 0 < Real.sqrt (2 * Real.pi) * (10 : ℝ) ^ (8 : ℕ) by positivity)
    have h2500 : Real.sqrt (2 * Real.pi) * (10 : ℝ) ^ (8 : ℕ) * (1 / 40000) =
        Real.sqrt (2 * Real.pi) * 2500 := by norm_num; ring
    exact (h2500 ▸ hlt).trans_le hle
  have hu1_sub_u0 : u 1 - u 0 = (1 / 2 : ℝ) • cosModeReal 16 := by
    have hu0 : u 0 = 0 := iterSol_zero _ _ _ _ _ _ _ _ _ _ _
    rw [hu0, sub_zero, hu1]
  have hnorm_lt : ‖u 1 - u 0‖ < ‖u 2 - u 1‖ := by
    rw [hu1_sub_u0]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
    exact norm_half_cosModeReal_lt.trans ((by nlinarith :
      Real.sqrt (2 * Real.pi) * 200 < Real.sqrt (2 * Real.pi) * 2500).trans hu2_gt)
  refine ⟨hu1, fun x ↦ hu1 ▸ realEval_half_cosModeReal hs x, hc3_pow, hc3_ne, hnorm_lt,
    fun μ_bar hμ hle ↦ ?_⟩
  have hu1_pos : 0 < ‖u 1 - u 0‖ := by
    rw [hu1_sub_u0]
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hc := congrArg (fun z : realSubmodule L 16 ↦ z.1.coeff ![1]) h0
    simp [real_smul_coeff] at hc
  linarith [mul_lt_of_lt_one_left hu1_pos hμ.2]

end StepContractionDisproof

/-! ### 4. Disproof of `ε`-Independent Contraction Rate (`thm:10` Disproof) -/

section EpsIndependentMuDisproof

private lemma scalarIter_id_formula {K : ℝ} (hK1 : K + 1 ≠ 0) (r : ℕ) :
    scalarIter id (1 / 2) 1 K 1 r = 1 - (1 - Real.exp (1 / 2) / (K + 1)) ^ r := by
  have hγ : gammaCoeff (1 / 2) 1 1 = Real.exp (1 / 2) - 1 := by
    rw [gammaCoeff_eq_div one_ne_zero]; norm_num
  induction r with
  | zero => simp [scalarIter]
  | succ r ih =>
    simp only [scalarIter, id_eq, ih, hγ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    field_simp [hK1]; ring

private lemma isBackwardHeatCutMild_const_unitReal
    (hab : ∀ j : Fin 1, (![0] : Fin 1 → ℝ) j < (![2 * Real.pi] : Fin 1 → ℝ) j)
    (hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)) (t₀ : ℝ) {C_cut : ℝ} (hC : 1 ≤ C_cut) :
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    IsBackwardHeatCutMild a b hab hs id continuous_id t₀ 1 C_cut (unitReal L 0)
      (fun _ ↦ unitReal L 1) := by
  intro a b L
  simpa only [one_smul] using isBackwardHeatCutMild_smul_unitReal a b hab hs id continuous_id
    t₀ 1 hC 1 (α := fun _ ↦ 1) continuous_const fun t _ ↦ by
      have hder : ∀ τ ∈ Set.uIcc t 1,
          HasDerivAt (fun y : ℝ ↦ Real.exp (y - t)) (id 1 * Real.exp (τ - t)) τ := fun τ _ ↦
        (((hasDerivAt_id τ : HasDerivAt (fun y ↦ y) 1 τ).sub_const t).exp).congr_deriv
          (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_id.sub continuous_const))).intervalIntegrable _ _),
        sub_self, Real.exp_zero]
      ring

private lemma cutoffParamCase2_ge_of_small_eps {M_G β ε₀ B_cut : ℝ} (hβ : β < 1 / 2)
    (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Set.Ioo 0 ε₀, B_cut ≤ cutoffParamCase2 1 (1 / 2) 1 M_G β ε := by
  set p : ℝ := 1 / 2 - β
  have hp : 0 < p := by dsimp only [p]; linarith
  let ε : ℝ := min (ε₀ / 2) (Real.exp (-B_cut / p))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (Real.exp_pos _)
  refine ⟨ε, ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩, ?_⟩
  rw [cutoffParamCase2_def, show (2 : ℝ) / (1 + 1 / 2 + 1 / 2) = 1 by norm_num, one_mul]
  refine (le_max_right 1 _).trans' ?_
  have hrpow_le : ε ^ p ≤ Real.exp (-B_cut) :=
    (Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne'])
  have hnum_ge1 : 1 ≤ max M_G 1 * Real.exp (1 / 2) :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by norm_num))
  have hquot : Real.exp B_cut ≤ max M_G 1 * Real.exp (1 / 2) / ε ^ p := by
    calc Real.exp B_cut = 1 / Real.exp (-B_cut) := by rw [one_div, Real.exp_neg, inv_inv]
      _ ≤ 1 / ε ^ p := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hε_pos p) hrpow_le
      _ ≤ max M_G 1 * Real.exp (1 / 2) / ε ^ p :=
        div_le_div_of_nonneg_right hnum_ge1 (Real.rpow_pos_of_pos hε_pos p).le
  exact (Real.log_exp B_cut).symm.trans_le (Real.log_le_log (Real.exp_pos B_cut) hquot)

/-- **`ε`-independent contraction rate disproof**: on `(0, 2π)` (`s = 1`, `T = 1`, `t = 1 / 2`,
`F = id`, `gTε = unitReal L 0`), `u_ε ≡ unitReal L 1` solves `IsBackwardHeatCutMild` for every
`C_cut ≥ 1`, mode `0` evolves as `1 - (1 - e^{1/2} / (K + 1)) ^ r`, no `μ_bar ∈ (0, 1)` and
`C₀ > 0` can bound `‖iterSol ... - u_ε (1 / 2)‖ ≤ C₀ * μ_bar ^ r` uniformly in `C_cut ≥ 1`, and
specializing to `cutoffParamCase2 1 (1 / 2) 1 M_G β ε` (`β < 1 / 2`, `ε₀ > 0`) yields `ε ∈ (0, ε₀)`
and `r ≥ 1` violating `C₀ * μ_bar ^ r`. -/
theorem thm10_eps_independent_mu_disproof :
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![2 * Real.pi]
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let gTε : realSubmodule L 0 := unitReal L 0
    let u_ε : ℝ → realSubmodule L 1 := fun _ ↦ unitReal L 1
    (∀ C_cut ≥ (1 : ℝ),
      IsBackwardHeatCutMild a b hab hs id continuous_id (1 / 2) 1 C_cut gTε u_ε ∧
        ∀ r : ℕ,
          iterSol a b hab hs id continuous_id (1 / 2) 1 C_cut (stabConst 1 (1 / 2) 1 C_cut) gTε r =
            (1 - (1 - Real.exp (1 / 2) / (stabConst 1 (1 / 2) 1 C_cut + 1)) ^ r) •
              unitReal L 1) ∧
    (¬ ∃ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ > 0, ∀ C_cut ≥ (1 : ℝ), ∀ r ≥ 1,
      ‖iterSol a b hab hs id continuous_id (1 / 2) 1 C_cut (stabConst 1 (1 / 2) 1 C_cut) gTε r -
          u_ε (1 / 2)‖ ≤ C₀ * μ_bar ^ r) ∧
    (∀ M_G : ℝ, ∀ β < (1 / 2 : ℝ), ∀ ε₀ > (0 : ℝ),
      ∀ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ∀ C₀ > (0 : ℝ),
        ∃ ε ∈ Set.Ioo 0 ε₀, ∃ r ≥ 1,
          let C_ε := cutoffParamCase2 1 (1 / 2) 1 M_G β ε
          C₀ * μ_bar ^ r <
            ‖iterSol a b hab hs id continuous_id (1 / 2) 1 C_ε (stabConst 1 (1 / 2) 1 C_ε) gTε r -
              u_ε (1 / 2)‖) := by
  intro a b hab hs L gTε u_ε
  have hformula : ∀ C_cut ≥ (1 : ℝ), ∀ r : ℕ,
      iterSol a b hab hs id continuous_id (1 / 2) 1 C_cut (stabConst 1 (1 / 2) 1 C_cut) gTε r =
        (1 - (1 - Real.exp (1 / 2) / (stabConst 1 (1 / 2) 1 C_cut + 1)) ^ r) • unitReal L 1 :=
    fun C_cut hC r ↦ by
      have hK_pos := stabConst_pos 1 (1 / 2) zero_lt_one (zero_lt_one.trans_le hC)
      have hg : gTε = (1 : ℝ) • unitReal L 0 := (one_smul ℝ _).symm
      rw [hg, iterSol_eq_scalarIter_smul_unitReal a b hab hs id continuous_id (1 / 2) 1 hC _ 1 r,
        scalarIter_id_formula (by linarith)]
  have hexists_break : ∀ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ∀ C₀ > (0 : ℝ),
      ∃ r ≥ 1, ∃ B_cut ≥ (1 : ℝ), ∀ C_cut ≥ B_cut,
        C₀ * μ_bar ^ r <
          ‖iterSol a b hab hs id continuous_id (1 / 2) 1 C_cut
            (stabConst 1 (1 / 2) 1 C_cut) gTε r - u_ε (1 / 2)‖ := by
    intro μ_bar hμ C₀ hC₀
    have hvol_pos : 0 < Real.sqrt (boxVol L) := Real.sqrt_pos.2 (boxVol_pos L)
    have htend : Tendsto (fun r : ℕ ↦ C₀ * μ_bar ^ r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).const_mul C₀
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds (half_pos hvol_pos)))
    let r : ℕ := max r₀ 1
    have hsmall : C₀ * μ_bar ^ r < Real.sqrt (boxVol L) / 2 := hr₀ r (le_max_left _ _)
    let B_cut : ℝ := max 1 (2 * (r : ℝ) * Real.exp (1 / 2))
    refine ⟨r, le_max_right _ _, B_cut, le_max_left _ _, fun C_cut hCB ↦ ?_⟩
    have hC1 : 1 ≤ C_cut := (le_max_left _ _).trans hCB
    set K := stabConst 1 (1 / 2) 1 C_cut
    have hK_ge_exp1 : Real.exp 1 ≤ K :=
      (Real.exp_le_exp.2 (by linarith : (1 : ℝ) ≤ 1 * C_cut)).trans
        (exp_le_stabConst 1 (1 / 2) 1 C_cut)
    have hK_gt_C : C_cut < K := by
      linarith [Real.add_one_le_exp (1 * C_cut), exp_le_stabConst 1 (1 / 2) 1 C_cut]
    have hK1_pos : 0 < K + 1 := by linarith [Real.exp_pos 1]
    have hq_nn : 0 ≤ 1 - Real.exp (1 / 2) / (K + 1) := by
      have he_lt : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
      rw [sub_nonneg, div_le_one hK1_pos]; linarith
    have hbern : 1 / 2 ≤ (1 - Real.exp (1 / 2) / (K + 1)) ^ r := by
      have hb := one_add_mul_le_pow (a := -(Real.exp (1 / 2) / (K + 1))) (by linarith) r
      rw [← sub_eq_add_neg] at hb
      have hdiv_le : (r : ℝ) * -(Real.exp (1 / 2) / (K + 1)) ≥ -(1 / 2) := by
        have hB2 : 2 * (r : ℝ) * Real.exp (1 / 2) ≤ B_cut := le_max_right _ _
        have hd : (r : ℝ) * Real.exp (1 / 2) / (K + 1) ≤ 1 / 2 := by
          rw [div_le_iff₀ hK1_pos]; linarith
        linarith [show (r : ℝ) * -(Real.exp (1 / 2) / (K + 1)) =
          -((r : ℝ) * Real.exp (1 / 2) / (K + 1)) by ring]
      linarith
    have hdiff : iterSol a b hab hs id continuous_id (1 / 2) 1 C_cut K gTε r - u_ε (1 / 2) =
        (-(1 - Real.exp (1 / 2) / (K + 1)) ^ r) • unitReal L 1 := by
      rw [hformula C_cut hC1 r]; dsimp only [u_ε]
      conv_lhs => rhs; rw [← one_smul ℝ (unitReal L 1)]
      rw [← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (pow_nonneg hq_nn r), norm_unitReal]
    nlinarith
  refine ⟨fun C_cut hC ↦ ⟨isBackwardHeatCutMild_const_unitReal hab hs (1 / 2) hC,
    hformula C_cut hC⟩, ?_, ?_⟩
  · rintro ⟨μ_bar, hμ, C₀, hC₀, hall⟩
    obtain ⟨r, hr1, B_cut, hB1, hgt⟩ := hexists_break μ_bar hμ C₀ hC₀
    exact (hgt B_cut le_rfl).not_ge (hall B_cut hB1 r hr1)
  · intro M_G β hβ ε₀ hε₀ μ_bar hμ C₀ hC₀
    obtain ⟨r, hr1, B_cut, _, hgt⟩ := hexists_break μ_bar hμ C₀ hC₀
    obtain ⟨ε, hε, hCB⟩ := cutoffParamCase2_ge_of_small_eps (M_G := M_G) hβ hε₀ (B_cut := B_cut)
    exact ⟨ε, hε, r, hr1, hgt _ hCB⟩

end EpsIndependentMuDisproof

/-! ### 5. Frozen-vs-Continuous Limit Mismatch and Cesàro Super-Exponential Rate Disproof -/

section LimitMismatchAndCesaroDisproof

private lemma scalarIter_two_mul_formula {K : ℝ} (hK1 : K + 1 ≠ 0) (r : ℕ) :
    let c_bar := Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1)
    let q := (K + 2 - 2 * Real.exp (1 / 2)) / (K + 1)
    scalarIter (fun w ↦ 2 * w) (1 / 2) 1 K 1 r = c_bar * (1 - q ^ r) := by
  intro c_bar q
  obtain ⟨he_gt, _, _, _⟩ := exp_half_bounds
  have hden : 2 * Real.exp (1 / 2) - 1 ≠ 0 := by linarith
  have hγ : gammaCoeff (1 / 2) 1 1 = Real.exp (1 / 2) - 1 := by
    rw [gammaCoeff_eq_div one_ne_zero]; norm_num
  induction r with
  | zero => simp [scalarIter]
  | succ r ih =>
    simp only [scalarIter, ih, hγ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    dsimp only [c_bar, q]
    field_simp [hK1, hden]; ring

/-- **Frozen-Duhamel vs. continuous mild limit mismatch disproof**: on `(0, 2π)` (`s = 1`, `T = 1`,
`t = 1 / 2`, `C = 2`, `F w = 2 * w`, `K = stabConst 2 (1 / 2) 1 2`, `gTε = unitReal L 0`),
`u_ε τ = exp (τ - 1) • unitReal L 1` solves `IsBackwardHeatCutMild`, whereas `iterSol` converges in
`H¹(0, 2π)` to `u_bar = (e^{1/2} / (2 e^{1/2} - 1)) • unitReal L 1 ≠ u_ε (1 / 2)`, refuting
geometric convergence of `iterSol` to `u_ε (1 / 2)`. -/
theorem thm10_limit_mismatch_disproof :
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![2 * Real.pi]
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let F : ℝ → ℝ := fun w ↦ 2 * w
    let hFc : Continuous F := continuous_const.mul continuous_id
    let K : ℝ := stabConst 2 (1 / 2) 1 2
    let gTε : realSubmodule L 0 := unitReal L 0
    let u_ε : ℝ → realSubmodule L 1 := fun τ ↦ Real.exp (τ - 1) • unitReal L 1
    let u_bar : realSubmodule L 1 :=
      (Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1)) • unitReal L 1
    IsBackwardHeatCutMild a b hab hs F hFc (1 / 2) 1 2 gTε u_ε ∧
      Tendsto (iterSol a b hab hs F hFc (1 / 2) 1 2 K gTε) atTop (𝓝 u_bar) ∧
      u_bar ≠ u_ε (1 / 2) ∧
      ¬ ∃ C₀ > 0, ∃ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ∃ R₀ : ℕ, ∀ r ≥ R₀,
        ‖iterSol a b hab hs F hFc (1 / 2) 1 2 K gTε r - u_ε (1 / 2)‖ ≤ C₀ * μ_bar ^ r := by
  intro a b hab hs L F hFc K gTε u_ε u_bar
  obtain ⟨he_gt, he_lt, _, he_gt1⟩ := exp_half_bounds
  have hmild : IsBackwardHeatCutMild a b hab hs F hFc (1 / 2) 1 2 gTε u_ε := by
    simpa only [one_smul] using isBackwardHeatCutMild_smul_unitReal a b hab hs F hFc (1 / 2) 1
      one_le_two 1 (α := fun τ ↦ Real.exp (τ - 1))
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)) fun t _ ↦ by
        have hder : ∀ τ ∈ Set.uIcc t 1,
            HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y - 1 - t))
              (F (Real.exp (τ - 1)) * Real.exp (τ - t)) τ := fun τ _ ↦ by
          have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1 - t) 2 τ :=
            ((((hasDerivAt_id τ : HasDerivAt (fun y ↦ y) 1 τ).const_mul 2).sub_const 1).sub_const
              t).congr_deriv (by ring)
          refine hlin.exp.congr_deriv ?_
          dsimp only [F]
          rw [mul_assoc, ← Real.exp_add, show τ - 1 + (τ - t) = 2 * τ - 1 - t by ring]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (((hFc.comp (Real.continuous_exp.comp (continuous_id.sub continuous_const))).mul
            (Real.continuous_exp.comp (continuous_id.sub continuous_const))).intervalIntegrable
              _ _)]
        rw [show 2 * (1 : ℝ) - 1 - t = 1 - t by ring,
          show 2 * t - 1 - t = t - 1 by ring]
        ring
  have hK_ge : Real.exp 2 ≤ K := by
    have h := exp_le_stabConst 2 (1 / 2) 1 2
    rwa [one_mul] at h
  have hexp2_gt : 4 < Real.exp 2 := by
    have h4 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hp := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    linarith [show (4 : ℝ) < (8 / 5 : ℝ) ^ 4 by norm_num]
  have hK1_pos : 0 < K + 1 := by linarith
  set q : ℝ := (K + 2 - 2 * Real.exp (1 / 2)) / (K + 1)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hK1_pos.le
  have hq1 : q < 1 := (div_lt_one hK1_pos).2 (by linarith)
  have hiter_eq : ∀ r : ℕ, iterSol a b hab hs F hFc (1 / 2) 1 2 K gTε r =
      ((Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1)) * (1 - q ^ r)) • unitReal L 1 :=
    fun r ↦ by
      have hg : gTε = (1 : ℝ) • unitReal L 0 := (one_smul ℝ _).symm
      rw [hg, iterSol_eq_scalarIter_smul_unitReal a b hab hs F hFc (1 / 2) 1 one_le_two K 1 r,
        scalarIter_two_mul_formula hK1_pos.ne' r]
  have htend : Tendsto (iterSol a b hab hs F hFc (1 / 2) 1 2 K gTε) atTop (𝓝 u_bar) := by
    have hsc : Tendsto
        (fun r : ℕ ↦ (Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1)) * (1 - q ^ r))
        atTop (𝓝 (Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1))) := by
      simpa only [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul
            (Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1))
    exact (hsc.smul_const (unitReal L 1)).congr fun r ↦ (hiter_eq r).symm
  have hne : u_bar ≠ u_ε (1 / 2) := by
    intro heq
    have hc := congrArg (fun z : realSubmodule L 1 ↦ (z.1.coeff 0).re) heq
    simp only [u_bar, u_ε, Submodule.coe_smul_of_tower, real_smul_coeff, unitReal_coeff,
      ↓reduceIte, mul_one, Complex.ofReal_re, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
      Real.exp_neg] at hc
    have hden_pos : 0 < 2 * Real.exp (1 / 2) - 1 := by linarith
    have he_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hdiff_eq : Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1) - (Real.exp (1 / 2))⁻¹ =
        (Real.exp (1 / 2) - 1) ^ 2 / (Real.exp (1 / 2) * (2 * Real.exp (1 / 2) - 1)) := by
      field_simp [hden_pos.ne', he_pos.ne']; ring
    have hpos : 0 < (Real.exp (1 / 2) - 1) ^ 2 /
        (Real.exp (1 / 2) * (2 * Real.exp (1 / 2) - 1)) :=
      div_pos (sq_pos_of_pos (by linarith)) (mul_pos he_pos hden_pos)
    linarith
  refine ⟨hmild, htend, hne, ?_⟩
  rintro ⟨C₀, -, μ_bar, hμ, R₀, hbd⟩
  have hlim0 : Tendsto (fun r : ℕ ↦ ‖iterSol a b hab hs F hFc (1 / 2) 1 2 K gTε r - u_ε (1 / 2)‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).const_mul C₀)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.2 ⟨R₀, hbd⟩)
  exact hne (tendsto_nhds_unique htend (tendsto_iff_norm_sub_tendsto_zero.2 hlim0))

/-- **Cesàro super-exponential rate disproof**: on `(0, 2π)` (`s = 1`, `T = 1`, `t = 1 / 2`,
`C = 2`, `F = id`, `K = stabConst 1 (1 / 2) 1 2`, `gTε = unitReal L 0`), `u_ε ≡ unitReal L 1`
solves `IsBackwardHeatCutMild`, yet the Cesàro mean error satisfies `‖w_ε^R - u_ε (1 / 2)‖ ≥ c / R`
and therefore cannot satisfy `‖w_ε^R - u_ε (1 / 2)‖ ≤ C₀ * (μ_bar / R) ^ R` for any `C₀ > 0` and
`μ_bar ∈ (0, 1)`. -/
theorem thm10_cesaro_rate_disproof :
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → ℝ := ![2 * Real.pi]
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let K : ℝ := stabConst 1 (1 / 2) 1 2
    let gTε : realSubmodule L 0 := unitReal L 0
    let u_ε : ℝ → realSubmodule L 1 := fun _ ↦ unitReal L 1
    IsBackwardHeatCutMild a b hab hs id continuous_id (1 / 2) 1 2 gTε u_ε ∧
      ¬ ∃ C₀ > 0, ∃ μ_bar ∈ Set.Ioo (0 : ℝ) 1, ∀ R : ℕ, 1 ≤ R →
        ‖cesaroMean (iterSol a b hab hs id continuous_id (1 / 2) 1 2 K gTε) R - u_ε (1 / 2)‖ ≤
          C₀ * (μ_bar / (R : ℝ)) ^ R := by
  intro a b hab hs L K gTε u_ε
  refine ⟨isBackwardHeatCutMild_const_unitReal hab hs (1 / 2) one_le_two, ?_⟩
  rintro ⟨C₀, hC₀, μ_bar, hμ, hrate⟩
  have hK_ge : Real.exp 2 ≤ K := by
    have h := exp_le_stabConst 1 (1 / 2) 1 2
    rwa [one_mul] at h
  have he_lt2 : Real.exp (1 / 2) < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  have hK1_pos : 0 < K + 1 := by linarith [Real.exp_pos 2]
  set q : ℝ := 1 - Real.exp (1 / 2) / (K + 1)
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [sub_pos, div_lt_one hK1_pos]; linarith
  have hvol_pos : 0 < Real.sqrt (boxVol L) := Real.sqrt_pos.2 (boxVol_pos L)
  have hlb : ∀ R : ℕ, 1 ≤ R →
      q * Real.sqrt (boxVol L) / (R : ℝ) ≤
        ‖cesaroMean (iterSol a b hab hs id continuous_id (1 / 2) 1 2 K gTε) R - u_ε (1 / 2)‖ := by
    intro R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.2 hR
    have hiter : ∀ r : ℕ, iterSol a b hab hs id continuous_id (1 / 2) 1 2 K gTε r =
        (1 - q ^ r) • unitReal L 1 := fun r ↦ by
      have hg : gTε = (1 : ℝ) • unitReal L 0 := (one_smul ℝ _).symm
      rw [hg, iterSol_eq_scalarIter_smul_unitReal a b hab hs id continuous_id
        (1 / 2) 1 one_le_two K 1 r, scalarIter_id_formula hK1_pos.ne' r]
    have hsum_u : (∑ r ∈ Finset.range (R + 1),
        iterSol a b hab hs id continuous_id (1 / 2) 1 2 K gTε r) =
        ((R : ℝ) - ∑ j ∈ Finset.range R, q ^ (j + 1)) • unitReal L 1 := by
      simp_rw [hiter, ← Finset.sum_smul]
      congr 1
      rw [Finset.sum_range_succ', pow_zero, sub_self, add_zero, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_one]
    have hces_sub : cesaroMean (iterSol a b hab hs id continuous_id (1 / 2) 1 2 K gTε) R -
        u_ε (1 / 2) =
        (-((∑ j ∈ Finset.range R, q ^ (j + 1)) / (R : ℝ))) • unitReal L 1 := by
      rw [cesaroMean_def, hsum_u, smul_smul]; dsimp only [u_ε]
      conv_lhs => rhs; rw [← one_smul ℝ (unitReal L 1)]
      rw [← sub_smul]; congr 1
      field_simp [hR_pos.ne']; ring
    have hsum_ge : q ≤ ∑ j ∈ Finset.range R, q ^ (j + 1) := by
      simpa using Finset.single_le_sum (f := fun j ↦ q ^ (j + 1))
        (fun j _ ↦ pow_nonneg hq_pos.le (j + 1)) (Finset.mem_range.2 hR)
    rw [hces_sub, norm_smul, norm_neg,
      Real.norm_of_nonneg (div_nonneg (hq_pos.le.trans hsum_ge) hR_pos.le), norm_unitReal,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_ge hvol_pos.le) hR_pos.le
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (C₀ / (q * Real.sqrt (boxVol L)))
  let R : ℕ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.2 (by omega)
  have hub : C₀ * (μ_bar / (R : ℝ)) ^ R ≤ C₀ / (R : ℝ) ^ 2 := by
    have hpow1 : (μ_bar / (R : ℝ)) ^ R ≤ (1 / (R : ℝ)) ^ R :=
      pow_le_pow_left₀ (div_nonneg hμ.1.le hR_pos.le)
        (div_le_div_of_nonneg_right hμ.2.le hR_pos.le) R
    have h1R_le1 : 1 / (R : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hR1) hR_pos.le
    have hpow2 : (1 / (R : ℝ)) ^ R ≤ (1 / (R : ℝ)) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) h1R_le1 hR2
    exact (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC₀.le).trans_eq (by ring)
  have hcomb := (hlb R hR1).trans ((hrate R hR1).trans hub)
  have hmul : q * Real.sqrt (boxVol L) * (R : ℝ) ≤ C₀ := by
    have h := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (R : ℝ))
    rwa [show q * Real.sqrt (boxVol L) / (R : ℝ) * (R : ℝ) ^ 2 =
        q * Real.sqrt (boxVol L) * (R : ℝ) by field_simp [hR_pos.ne'],
      div_mul_cancel₀ _ (pow_ne_zero 2 hR_pos.ne')] at h
  have hgt_C₀ : C₀ < q * Real.sqrt (boxVol L) * (R : ℝ) := by
    have h1 := (div_lt_iff₀' (mul_pos hq_pos hvol_pos)).1 hR₀
    have h2 : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    nlinarith [mul_pos hq_pos hvol_pos]
  linarith

end LimitMismatchAndCesaroDisproof

/-! ### 6. Michaelis–Menten Derivative Bound Failure on Symmetric Intervals -/

section MichaelisMentenDisproof

/-- **Michaelis–Menten negative-domain disproof**: for `a = 1`, `b = 2`, and `M = 1`, the point
`w = -1` lies in `[-M, M]`, `michaelisMenten 1 2` is differentiable on `[-1, 1]` with bounded
derivative, and `(michaelisMenten 1 2)' (-1) = 2 > 1 / 2 = a / b`, refuting
`sSup (F' '' [-M, M]) ≤ a / b` on symmetric intervals `[-M, M]`. -/
theorem michaelis_menten_neg_domain_disproof :
    (-1 : ℝ) ∈ Set.Icc (-1) 1 ∧
      HasDerivAt (michaelisMenten 1 2) 2 (-1) ∧
      (1 : ℝ) / 2 < 2 ∧
      BddAbove (deriv (michaelisMenten 1 2) '' Set.Icc (-1) 1) ∧
      ¬ (sSup (deriv (michaelisMenten 1 2) '' Set.Icc (-1) 1) ≤ (1 : ℝ) / 2) := by
  have hmem : (-1 : ℝ) ∈ Set.Icc (-1) 1 := ⟨le_rfl, by norm_num⟩
  have hfn : michaelisMenten 1 2 = fun x : ℝ ↦ 1 * x / (2 + x) :=
    funext (michaelisMenten_def 1 2)
  have hder_all : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (michaelisMenten 1 2) (2 / (2 + w) ^ 2) w := fun w hw ↦ by
    rw [hfn]
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 * x) 1 w :=
      ((hasDerivAt_id w : HasDerivAt (fun x ↦ x) 1 w).const_mul 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 w :=
      (hasDerivAt_id w : HasDerivAt (fun x ↦ x) 1 w).const_add 2
    exact (hnum.div hden (by linarith [hw.1] : (2 : ℝ) + w ≠ 0)).congr_deriv (by ring)
  have hder_m1 : HasDerivAt (michaelisMenten 1 2) 2 (-1) :=
    (hder_all (-1) hmem).congr_deriv (by norm_num)
  have hbdd : BddAbove (deriv (michaelisMenten 1 2) '' Set.Icc (-1) 1) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [(hder_all w hw).deriv]
    exact div_le_self zero_le_two (by nlinarith [hw.1])
  have hge2 : 2 ≤ sSup (deriv (michaelisMenten 1 2) '' Set.Icc (-1) 1) := by
    calc (2 : ℝ) = deriv (michaelisMenten 1 2) (-1) := hder_m1.deriv.symm
      _ ≤ sSup (deriv (michaelisMenten 1 2) '' Set.Icc (-1) 1) := le_csSup hbdd ⟨-1, hmem, rfl⟩
  exact ⟨hmem, hder_m1, by norm_num, hbdd, by linarith⟩

end MichaelisMentenDisproof

end Papers.arxiv_2109_02870
