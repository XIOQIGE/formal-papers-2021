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

public import Papers.arxiv_2109_02870.ForwardProblem
public import Papers.arxiv_2109_02870.ReactionModels
public import Papers.arxiv_2109_02870.SpectralRegularization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1–2 Source Discrepancy Disproofs and Completeness Bridges

This module formalizes compiling Lean disproofs for the remaining source discrepancies in
Sections 1–2
of `prob4.tex`, together with the Tikhonov parameter-choice
rate, time-Lipschitz mean-value bridge, and single-species multi-species reduction lemmas:

1. **Reaction-rate domain/Lipschitz errata (`rem:1` / `eq:1.5-1`, `prob4.tex:124-134, 232-236`)**:
   - `gompertz_symmetric_interval_disproof`: at `w = exp (-3) ∈ [-1, 1]` (`a = 0, b = 1, M = 1`),
     `|deriv (gompertzLaw 0 1) w| = 2 > 1 = |0| + |1| * 1`.
   - `dePillisRadunskaya_neg_domain_disproof`: at `w = -1 / 2 ∈ [-1, 1]` (`a = 1, b = 1, N = 1`),
     `HasDerivAt (dePillisRadunskayaLaw 1 1 1) 4 (-1 / 2)` with `4 > 1`, and at `w = -1` the
     denominator `1 + (-1) ^ 1 = 0` vanishes.
   - `arrhenius_neg_a_symmetric_interval_disproof`: at `w = -1 ∈ [-1, 1]` (`a = -1, M = 1`),
     `|deriv (arrheniusLaw (-1)) (-1)| = exp 1 > 1 = |-1|`.
2. **Case 1 `(C₂)` spectral commutation and `L²` Grönwall errata (`thm:3`, `prob4.tex:548-561`)**:
   - `thm3_C2_commutation_disproof`: for `F w = w ^ 2` and `u = realCosineMode 1` on `(0, 2π)`
     (`C = 1`), `spectralCutProjReal L 1 1 u = 0`, whereas `spectralCutProjReal L 0 1 (F u - F 0)`
     has `k = 0` coefficient `2 ≠ 0`.
   - `thm3_gronwall_L_sq_disproof`: for linear `F w = -(1 / 2) * w` (`L_F = 1 / 2`), `C_cut = 1`,
     `T = 2`, and `gTε = unitReal L 0`, `u_ε(t) = exp ((2 - t) * (3 / 2)) • unitReal L 1` solves
     `IsBackwardHeatCutMild`, yet `‖u_ε 0‖ = exp 3 * √(2π) > exp (5 / 2) * √(2π)` obtained from
     `L_F ^ 2 = 1 / 4`.
3. **Modified scheme `eq:2.11` missing `e^{-t₀ λ_ε}` erratum (`prob4.tex:689`)**:
   - `eq2_11_missing_t0_erratum_disproof`: on `(0, 2π)` (`t₀ = 1 / 2, T = 1, F = 0`),
     `u(τ) = exp(-τ) • unitReal L 1` solves `IsForwardHeatMild`, whereas the literal `eq:2.11`
     formula evaluates to `unitReal L 1 ≠ u (1 / 2)` for every `C_cut ≥ 1` and fails to converge
     to `u (1 / 2)` as `C_cut → ∞`.
4. **Case 2 (`thm:5`) missing `‖u‖_∞ ≤ M_ε` and direct `(C₂)` blowup (`prob4.tex:699-718`)**:
   - `thm5_missing_M_eps_lower_bound_disproof`: without `embeddingConst L s * M_u ≤ M_ε ε t`,
     `F w = w`, `u ≡ 2 • unitReal L 1`, and `M_ε ≡ 1` satisfy the `L_fn (M_ε)^2` condition on
     `(0, exp (-8)) × (0, 1)`, yet `u_ε(1 / 2) = (exp (1 / 2) + 1) • unitReal L 1` stays strictly
     bounded away from `u (1 / 2) = 2 • unitReal L 1`.
   - `thm5_direct_C2_blowup_disproof`: proves `(C₂)`'s direct `exp ((T - t) * L(M_ε))` factor
     along `L(M_ε)² = (1 / (2 (t - T))) * log (ε ^ β)` diverges to `+∞` as `ε → 0⁺`, refuting any
     uniform constant bound without the two-stage bootstrap, and shows the unbootstrapped tail
     and Lipschitz error term `(T - t) * L(M_ε) * exp (-t * C_ε) * exp ((T - t) * L(M_ε))`
     fails to stay `O(ε ^ (t (1 - 2β) / (T + t + s / 2)))` as `ε → 0⁺`.
5. **Balanced-time errata (`thm:4`, `thm:7`, `rem:Based-on-the`, `prob4.tex:647, 741, 808`)**:
   - `thm4_balanced_root_gt_T_disproof`: for `T = 1 / 2, s = 1, ε = exp (-1)`, the balanced root
     `t_* > 1 / 2 = T`.
   - `thm7_discriminant_typo_disproof`: verifies `(1 - log ε) ≠ (1 - (1 - 2β) log ε)` for
     `ε ∈ (0, 1)`, `β ∈ (0, 1 / 2)`, so the `prob4.tex:808` formula fails the balanced quadratic.
   - `budworm_eps_threshold_sharpness`: for `ε ≥ exp (2 * (t - T) / β)`, the `rem:Based-on-the`
     upper bound `(√((1 / (2 * (t - T))) * log (ε ^ β)) - 1) / 4 ≤ 0`, showing strict
     `ε < exp (2 * (t - T) / β)` is sharp.
6. **Completeness remark & bridge lemmas**:
   - `tikhonov_holder_rate_cor`: explicit differentiable concave power rate + parameter choice
     `α(δ)` via `InnerProductSpace.exists_alpha_norm_sub_le_of_hasDerivAt` (`prob4.tex:576-583`).
   - `norm_sub_zero_le_of_hasDerivAt_Ioo`: time-Lipschitz bridge from `ContinuousOn u (Icc 0 T)`
     and `‖u'(τ)‖ ≤ M₁` on `Ioo 0 T` to `∀ t ∈ Ioo 0 T, ‖u t - u 0‖ ≤ M₁ * t`
     (`prob4.tex:614`).
   - `massActionReal_single_species_eq` and `rem_based_on_thm5_multispecies_component`:
     single-species `L_spec = 1` reduction and componentwise local Lipschitz bridge
     (`prob4.tex:744-776`).

## Main declarations

* `Papers.arxiv_2109_02870.gompertz_symmetric_interval_disproof`
* `Papers.arxiv_2109_02870.dePillisRadunskaya_neg_domain_disproof`
* `Papers.arxiv_2109_02870.arrhenius_neg_a_symmetric_interval_disproof`
* `Papers.arxiv_2109_02870.thm3_C2_commutation_disproof`
* `Papers.arxiv_2109_02870.thm3_gronwall_L_sq_disproof`
* `Papers.arxiv_2109_02870.eq2_11_missing_t0_erratum_disproof`
* `Papers.arxiv_2109_02870.thm5_missing_M_eps_lower_bound_disproof`
* `Papers.arxiv_2109_02870.thm5_direct_C2_blowup_disproof`
* `Papers.arxiv_2109_02870.thm4_balanced_root_gt_T_disproof`
* `Papers.arxiv_2109_02870.thm7_discriminant_typo_disproof`
* `Papers.arxiv_2109_02870.budworm_eps_threshold_sharpness`
* `Papers.arxiv_2109_02870.tikhonov_holder_rate_cor`
* `Papers.arxiv_2109_02870.norm_sub_zero_le_of_hasDerivAt_Ioo`
* `Papers.arxiv_2109_02870.massActionReal_single_species_eq`
* `Papers.arxiv_2109_02870.rem_based_on_thm5_multispecies_component`

## Source correspondence & errata

* `prob4.tex` (`rem:1`, `eq:1.5-1`, `thm:3`, `thm:4`, `eq:2.11`,
  `thm:5`, `rem:Based-on-the`, `thm:7`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

/-! ### 1. Section 1 Reaction-Rate Symmetric-Interval Disproofs (`rem:1`, `eq:1.5-1`) -/

section ReactionLawDisproofs

/-- **Gompertz symmetric-interval disproof (`prob4.tex:124-126, 232`)**: for `a = 0`, `b = 1`,
`M = 1`, the interior point `w = exp(-3) ∈ [-1, 1]` satisfies `HasDerivAt (gompertzLaw 0 1) 2 w`
and `|0| + |1| * 1 = 1 < 2 = |deriv (gompertzLaw 0 1) w|`. -/
theorem gompertz_symmetric_interval_disproof :
    Real.exp (-3) ∈ Set.Icc (-1 : ℝ) 1 ∧
      HasDerivAt (gompertzLaw 0 1) 2 (Real.exp (-3)) ∧
      (|(0 : ℝ)| + |(1 : ℝ)| * (1 : ℝ)) < |deriv (gompertzLaw 0 1) (Real.exp (-3))| := by
  have hexp_pos : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hexp_le1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hder : HasDerivAt (gompertzLaw 0 1) 2 (Real.exp (-3)) := by
    have hlog : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log (Real.exp (-3)) + 1)
        (Real.exp (-3)) := by
      have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log x)
          (1 * Real.log (Real.exp (-3)) + Real.exp (-3) * (Real.exp (-3))⁻¹) (Real.exp (-3)) :=
        (hasDerivAt_id (Real.exp (-3))).mul (Real.hasDerivAt_log hexp_pos.ne')
      simpa [mul_inv_cancel₀ hexp_pos.ne', add_comm] using hmul
    have hfn : gompertzLaw 0 1 = fun x : ℝ ↦ -(x * Real.log x) := funext fun x ↦ by
      rw [gompertzLaw_def]; ring
    rw [hfn]
    refine hlog.neg.congr_deriv ?_
    rw [Real.log_exp]; norm_num
  refine ⟨⟨by linarith, hexp_le1⟩, hder, ?_⟩
  rw [hder.deriv]
  norm_num

/-- **de Pillis–Radunskaya negative-domain disproof (`prob4.tex:127-129, 233-234`)**: for `a = 1`,
`b = 1`, `N = 1`, `M = 1`, at `w = -1 / 2 ∈ [-1, 1]`,
`HasDerivAt (dePillisRadunskayaLaw 1 1 1) 4 (-1 / 2)` exceeds `|1 / 1| * 1 * 1 ^ 0 = 1`, while at
`w = -1 ∈ [-1, 1]` the denominator `1 + (-1) ^ 1 = 0` vanishes. -/
theorem dePillisRadunskaya_neg_domain_disproof :
    (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      (1 : ℝ) + (-1 : ℝ) ^ (1 : ℕ) = 0 ∧
      HasDerivAt (dePillisRadunskayaLaw 1 1 1) 4 (-1 / 2) ∧
      (|(1 : ℝ) / (1 : ℝ)| * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ (1 - 1)) <
        |deriv (dePillisRadunskayaLaw 1 1 1) (-1 / 2)| := by
  have hmem1 : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hder : HasDerivAt (dePillisRadunskayaLaw 1 1 1) 4 (-1 / 2) := by
    have hfn : dePillisRadunskayaLaw 1 1 1 = fun x : ℝ ↦ x / (1 + x) := funext fun x ↦ by
      rw [dePillisRadunskayaLaw_def, pow_one, one_mul]
    rw [hfn]
    have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 (-1 / 2) := hasDerivAt_id (-1 / 2)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 (-1 / 2) :=
      (hasDerivAt_id (-1 / 2)).const_add 1
    exact (hnum.div hden (by norm_num : (1 : ℝ) + (-1 / 2) ≠ 0)).congr_deriv (by norm_num)
  refine ⟨hmem1, hmem2, by norm_num, hder, ?_⟩
  rw [hder.deriv]
  norm_num

/-- **Arrhenius `a < 0` symmetric-interval disproof (`prob4.tex:133, 235-236`)**: for `a = -1` and
`M = 1`, at `w = -1 ∈ [-1, 1]`, `|deriv (arrheniusLaw (-1)) (-1)| = exp 1 > 1 = |-1|`. -/
theorem arrhenius_neg_a_symmetric_interval_disproof :
    (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      HasDerivAt (arrheniusLaw (-1)) (-Real.exp 1) (-1) ∧
      |(-1 : ℝ)| < |deriv (arrheniusLaw (-1)) (-1)| := by
  have hder : HasDerivAt (arrheniusLaw (-1)) (-Real.exp 1) (-1) := by
    change HasDerivAt (fun x : ℝ ↦ Real.exp (-1 * x)) (-Real.exp 1) (-1)
    have hlin : HasDerivAt (fun x : ℝ ↦ -1 * x) (-1) (-1) := by
      simpa using (hasDerivAt_id (-1 : ℝ)).const_mul (-1)
    exact hlin.exp.congr_deriv (by norm_num)
  refine ⟨⟨le_rfl, by norm_num⟩, hder, ?_⟩
  rw [hder.deriv, abs_neg, abs_neg, abs_one, abs_of_pos (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

end ReactionLawDisproofs

/-! ### 2. Case 1 `(C₂)` Commutation & `L²` Grönwall Errata (`thm:3`, `prob4.tex:548-561`) -/

section Case1Errata

private lemma twoPi_cubeL_eq :
    (fun j : Fin 1 ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j) = ![2 * Real.pi] := by
  ext j; fin_cases j; simp

private lemma freqSq_twoPi_cube (k : Fin 1 → ℤ) :
    freqSq (fun j : Fin 1 ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j) k = (k 0 : ℝ) ^ 2 := by
  rw [twoPi_cubeL_eq, freqSq_def, Fin.sum_univ_one, freq_of_pos (mul_pos two_pos Real.pi_pos)]
  simp only [Matrix.cons_val_zero]
  rw [mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne']

private lemma mul_single_single {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (k₁ k₂ : Fin d → ℤ) (c₁ c₂ : ℂ) :
    PeriodicBox.mul hs (single L s k₁ c₁) (single L s k₂ c₂) =
      single L s (k₁ + k₂) (c₁ * c₂) := by
  ext k; rw [mul_coeff, single_coeff, tsum_eq_single k₁]
  · simp only [single_coeff, ↓reduceIte, sub_eq_iff_eq_add', mul_ite, mul_zero]
  · intro m hm; simp [single_coeff, hm]

/-- **Refutation of the spectral commutation step in `prob4.tex:548`**: for `F w = w ^ 2` and
`u = realCosineMode 1` (`F 0 = 0`, `‖u‖_∞ = 2`) on `(0, 2π)` (`d = 1, s = 1`) with spectral cutoff
`C = 1` (killing modes `k = ±1` while retaining `k = 0`), `spectralCutProjReal L 1 1 u = 0`, so
`F (P_1 u) - F 0 = 0`, whereas `spectralCutProjReal L 0 1 (F u - F 0)` has nonzero `0`-th Fourier
coefficient `2`. -/
theorem thm3_C2_commutation_disproof :
    let a : Fin 1 → ℝ := cubeA 1; let b : Fin 1 → ℝ := cubeB 1 (2 * Real.pi)
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := cubeHab (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let F : ℝ → ℝ := fun w ↦ w ^ 2; let hFc : Continuous F := continuous_pow 2
    let u : realSubmodule L 1 :=
      ⟨⟨(realCosineMode 1).coeff, by
          change Memℓp (fun k ↦ normWeight (fun j ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j) 1 k •
            (realCosineMode 1).coeff k) 2
          rw [twoPi_cubeL_eq]
          exact (realCosineMode 1).memℓp⟩,
        by rw [mem_realSubmodule]; ext k; rw [conj_coeff]
           have hc := congrArg (fun z : PeriodicBoxSobolev ![2 * Real.pi] 1 ↦ z.coeff k)
             (mem_realSubmodule.1 (realCosineMode_mem_realSubmodule 1))
           rwa [conj_coeff] at hc⟩
    spectralCutProjReal L 1 1 u = 0 ∧
      spectralCutProjReal L 0 1
        (realComposeReal a b hab hs F hFc u - realComposeReal a b hab hs F hFc 0) ≠
      spectralCutProjReal L 0 1
        (realComposeReal a b hab hs F hFc (spectralCutProjReal L 1 1 u) -
          realComposeReal a b hab hs F hFc 0) := by
  intro a b L hab hs F hFc u
  have hproj_zero : spectralCutProjReal L 1 1 u = 0 := by
    apply Subtype.ext; ext k
    rw [coe_spectralCutProjReal, spectralCutProj_coeff, Submodule.coe_zero, zero_coeff]
    by_cases h1 : k = fun _ ↦ 1
    · subst h1
      have hf : 1 + freqSq L (fun _ ↦ 1) = 2 := by rw [freqSq_twoPi_cube]; norm_num
      rw [ite_eq_right (by linarith)]
    · by_cases h2 : k = fun _ ↦ -1
      · subst h2
        have hf : 1 + freqSq L (fun _ ↦ -1) = 2 := by rw [freqSq_twoPi_cube]; norm_num
        rw [ite_eq_right (by linarith)]
      · have hc0 : u.1.coeff k = 0 := by simp [u, realCosineMode_def, h1, h2]
        rw [hc0, ite_self]
  have hzero_comp : realComposeReal a b hab hs F hFc 0 = 0 := by
    apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
    filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc (0 : realSubmodule L 1).1,
      Lp.coeFn_zero ℂ 2 (volume.restrict (boxDomain a b))] with x hx hz
    have hev : (eval a b (0 : PeriodicBoxSobolev L 1) x).re = 0 := by simp
    have hF0 : F 0 = 0 := by simp [F]
    rw [coe_realComposeReal, Submodule.coe_zero, Submodule.coe_zero, map_zero]
    rw [Submodule.coe_zero, hev, hF0, Complex.ofReal_zero] at hx
    exact hx.trans (hz.trans (Pi.zero_apply x)).symm
  have hFu_eq : realComposeReal a b hab hs F hFc u =
      inclusionReal L (nonneg_of_div_two_lt hs) (powRealSucc hs u 1) := by
    apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
    filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc u.1,
      toL2_inclusion_ae_eq_eval a b hab hs (powRealSucc hs u 1).1] with x hx1 hx2
    rw [coe_realComposeReal, coe_inclusionReal, hx1, hx2, ← realEval_def a b u x,
      eval_coe_realSubmodule a b (powRealSucc hs u 1) x, realEval_powRealSucc a b hs]
  have hFu_coeff0 : (realComposeReal a b hab hs F hFc u).1.coeff 0 = 2 := by
    rw [hFu_eq, coe_inclusionReal, inclusion_coeff, powRealSucc_succ, powRealSucc_zero,
      coe_mulReal]
    have hmul : u.1 = single L 1 (fun _ ↦ 1) 1 + single L 1 (fun _ ↦ -1) 1 := by
      ext k
      rw [add_coeff, single_coeff, single_coeff]
      by_cases h1 : k = fun _ ↦ 1
      · subst h1; simp [u, realCosineMode_def]
      · by_cases h2 : k = fun _ ↦ -1
        · subst h2; simp [u, realCosineMode_def]
        · simp [u, realCosineMode_def, h1, h2]
    have hadd1 : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (-1 : ℤ)) = 0 := by ext j; simp
    have hadd2 : (fun _ : Fin 1 ↦ (-1 : ℤ)) + (fun _ : Fin 1 ↦ (1 : ℤ)) = 0 := by ext j; simp
    have hne1 : (0 : Fin 1 → ℤ) ≠ (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (1 : ℤ)) :=
      fun h ↦ by have := congrFun h 0; norm_num at this
    have hne2 : (0 : Fin 1 → ℤ) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) + (fun _ : Fin 1 ↦ (-1 : ℤ)) :=
      fun h ↦ by have := congrFun h 0; norm_num at this
    rw [hmul, PeriodicBox.add_mul, PeriodicBox.mul_add, PeriodicBox.mul_add,
      mul_single_single hs, mul_single_single hs, mul_single_single hs, mul_single_single hs,
      add_coeff, add_coeff, add_coeff, single_coeff, single_coeff, single_coeff, single_coeff,
      hadd1, hadd2]
    simp [hne1, hne2]; norm_num
  refine ⟨hproj_zero, fun heq ↦ ?_⟩
  rw [hproj_zero, hzero_comp, sub_self, sub_zero, map_zero] at heq
  have hc0 := congrArg (fun z : realSubmodule L 0 ↦ z.1.coeff 0) heq
  rw [coe_spectralCutProjReal, spectralCutProj_coeff, freqSq_zero, add_zero,
    ite_eq_left le_rfl, hFu_coeff0, Submodule.coe_zero, zero_coeff] at hc0
  norm_num at hc0

/-- **Refutation of replacing `L` by `L²` in the Case 1 Grönwall bound (`prob4.tex:553`)**:
for globally `(1 / 2)`-Lipschitz `F w = -(1 / 2) * w` (`L_F = 1 / 2`, `L_F² = 1 / 4 < 1 / 2`) on
`(0, 2π)` (`d = 1, s = 1, T = 2, C_cut = 1`) and `gTε = unitReal L 0`,
`u_ε(t) = exp ((2 - t) * (3 / 2)) • unitReal L 1` solves `IsBackwardHeatCutMild`, yet
`‖u_ε 0‖ = exp 3 * ‖gTε‖ > 1 ^ (1 / 2) * exp ((2 - 0) * (1 + (1 / 2) ^ 2)) * ‖gTε‖`. -/
theorem thm3_gronwall_L_sq_disproof :
    let a : Fin 1 → ℝ := cubeA 1; let b : Fin 1 → ℝ := cubeB 1 (2 * Real.pi)
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := cubeHab (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let F : ℝ → ℝ := fun w ↦ -(1 / 2 : ℝ) * w
    let hFc : Continuous F := continuous_const.mul continuous_id
    let uε : ℝ → realSubmodule L 1 := fun t ↦ Real.exp ((2 - t) * (3 / 2)) • unitReal L 1
    let gTε : realSubmodule L 0 := unitReal L 0
    (∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ (1 / 2 : ℝ) * |ξ₁ - ξ₂|) ∧
      IsBackwardHeatCutMild a b hab hs F hFc 0 2 1 gTε uε ∧
      (1 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp ((2 - 0) * (1 + (1 / 2 : ℝ) ^ 2)) * ‖gTε‖ < ‖uε 0‖ := by
  intro a b L hab hs F hFc uε gTε
  have hlip : ∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ (1 / 2 : ℝ) * |ξ₁ - ξ₂| := fun ξ₁ ξ₂ ↦ by
    dsimp only [F]; rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcomp_unit : ∀ c : ℝ,
      realComposeReal a b hab hs F hFc (c • unitReal L 1) = F c • unitReal L 0 := fun c ↦ by
    apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
    have hsmul : ((F c • unitReal L 0 : realSubmodule L 0) : PeriodicBoxSobolev L 0) =
        (F c : ℂ) • single L 0 0 1 := by
      rw [Submodule.coe_smul_of_tower, coe_unitReal, Complex.coe_smul]
    rw [coe_realComposeReal, hsmul, map_smul]
    filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc (c • unitReal L 1).1,
      Lp.coeFn_smul (F c : ℂ) (toL2 a b hab (single L 0 0 1)),
      toL2_single a b hab 0 1] with x hx1 hx2 hx3
    have hev : (eval a b (c • unitReal L 1).1 x).re = c := by
      rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul, coe_unitReal, eval_single,
        boxChar_zero, mul_one, mul_one, Complex.ofReal_re]
    rw [hx1, hev, hx2, Pi.smul_apply, hx3, boxChar_zero, mul_one, smul_eq_mul, mul_one]
  have hback_unit : ∀ τ c : ℝ,
      backwardHeatCutLiftReal L 0 1 τ 1 (c • unitReal L 0) =
        (c * Real.exp τ) • unitReal L 1 := fun τ c ↦ by
    apply Subtype.ext; ext k
    rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, real_smul_coeff, real_smul_coeff, unitReal_coeff, unitReal_coeff]
    by_cases hk0 : k = 0
    · subst hk0; simp [freqSq_zero]; ring
    · simp [hk0]
  have hmild : IsBackwardHeatCutMild a b hab hs F hFc 0 2 1 gTε uε := by
    rw [isBackwardHeatCutMild_def]
    refine ⟨((Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul
        continuous_const)).smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    let Ψ : ℝ →L[ℝ] realSubmodule L 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitReal L 1)
    have hcont_sc : Continuous fun τ : ℝ ↦
        (-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t) := by fun_prop
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ (-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t))
        volume t 2 := hcont_sc.intervalIntegrable t 2
    have hcongr : (∫ τ in t..2, backwardHeatCutLiftReal L 0 1 (τ - t) 1
        (realComposeReal a b hab hs F hFc (uε τ))) =
        (∫ τ in t..2, (-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t)) •
          unitReal L 1 := by
      calc (∫ τ in t..2, backwardHeatCutLiftReal L 0 1 (τ - t) 1
              (realComposeReal a b hab hs F hFc (uε τ)))
          = ∫ τ in t..2, Ψ ((-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t)) :=
            intervalIntegral.integral_congr fun τ _ ↦ by
              dsimp only [uε]; rw [hcomp_unit, hback_unit]; rfl
        _ = Ψ (∫ τ in t..2, (-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t)) :=
            ContinuousLinearMap.intervalIntegral_comp_comm Ψ hint
        _ = _ := rfl
    have hint_val : (∫ τ in t..2,
        (-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t)) =
        Real.exp (2 - t) - Real.exp ((2 - t) * (3 / 2)) := by
      have hder : ∀ τ ∈ Set.uIcc t 2,
          HasDerivAt (fun y : ℝ ↦ Real.exp (3 - t - y / 2))
            ((-(1 / 2 : ℝ) * Real.exp ((2 - τ) * (3 / 2))) * Real.exp (τ - t)) τ := fun τ _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ 3 - t - y / 2) (-1 / 2) τ :=
          (((hasDerivAt_id τ).div_const 2).const_sub (3 - t)).congr_deriv (by norm_num)
        refine hlin.exp.congr_deriv ?_
        rw [mul_assoc, ← Real.exp_add, show (2 - τ) * (3 / 2) + (τ - t) = 3 - t - τ / 2 by ring]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hgT : backwardHeatCutLiftReal L 0 1 (2 - t) 1 gTε = Real.exp (2 - t) • unitReal L 1 := by
      dsimp only [gTε]
      simpa only [one_smul, one_mul] using hback_unit (2 - t) 1
    rw [hgT, hcongr, hint_val, ← sub_smul]; dsimp only [uε]; congr 1; ring
  refine ⟨hlip, hmild, ?_⟩
  have hnorm_gT : ‖gTε‖ = Real.sqrt (boxVol L) := by dsimp only [gTε]; exact norm_unitReal L 0
  have hnorm_u0 : ‖uε 0‖ = Real.exp 3 * Real.sqrt (boxVol L) := by
    dsimp only [uε]
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_unitReal,
      show (2 : ℝ) * (3 / 2) = 3 by norm_num]
  rw [hnorm_gT, hnorm_u0, Real.one_rpow, one_mul,
    show (2 - 0 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2) = 5 / 2 by norm_num]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by norm_num)) (Real.sqrt_pos.2 (boxVol_pos L))

end Case1Errata

/-! ### 3. Modified Formula `eq:2.11` & Case 2 (`thm:5`) Errata (`prob4.tex:689-718`) -/

section Case2Errata

/-- **Erratum disproof for `eq:2.11` (`prob4.tex:689`)**: on `(0, 2π)` (`t₀ = 1 / 2, T = 1,
F = 0`), `u(τ) = exp(-τ) • unitReal L 1` solves `IsForwardHeatMild`, whereas the literal `eq:2.11`
formula replacing `e^{(T - t₀) λ_ε}` with `e^{T λ_ε}` evaluates to `unitReal L 1 ≠ u (1 / 2)` for
every `C_cut ≥ 1` and fails to converge to `u (1 / 2)` as `C_cut → ∞`. -/
theorem eq2_11_missing_t0_erratum_disproof :
    let a : Fin 1 → ℝ := cubeA 1; let b : Fin 1 → ℝ := cubeB 1 (2 * Real.pi)
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := cubeHab (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let u : ℝ → realSubmodule L 1 := fun τ ↦ Real.exp (-τ) • unitReal L 1
    let gT : realSubmodule L 0 := inclusionReal L (nonneg_of_div_two_lt hs) (u 1)
    let P_lit : ℝ → realSubmodule L 1 := fun C_cut ↦
      backwardHeatCutLiftReal L 0 1 1 C_cut gT
    IsForwardHeatMild a b hab hs (fun _ ↦ 0) continuous_const 0 1 u ∧
      (∀ C_cut ≥ (1 : ℝ), P_lit C_cut = unitReal L 1) ∧
      (∀ C_cut ≥ (1 : ℝ), P_lit C_cut ≠ u (1 / 2)) ∧
      ¬ Tendsto P_lit atTop (𝓝 (u (1 / 2))) := by
  intro a b L hab hs u gT P_lit
  have hunit_heat : ∀ δ ≥ 0, heatSemigroupReal L 0 δ (unitReal L 0) =
      Real.exp (-δ) • unitReal L 0 := fun δ hδ ↦ by
    apply Subtype.ext; ext k
    rw [coe_heatSemigroupReal, heatSemigroup_coeff hδ, Submodule.coe_smul_of_tower,
      real_smul_coeff, unitReal_coeff]
    split_ifs with hk <;> [subst hk; skip] <;> simp [freqSq_zero]
  have hunit_inc : ∀ c : ℝ, inclusionReal L (nonneg_of_div_two_lt hs) (c • unitReal L 1) =
      c • unitReal L 0 := fun c ↦ by
    apply Subtype.ext; ext k; simp [coe_inclusionReal, inclusion_coeff, real_smul_coeff]
  have hu_mild : IsForwardHeatMild a b hab hs (fun _ ↦ 0) continuous_const 0 1 u := by
    rw [isForwardHeatMild_def]
    refine ⟨((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn,
      fun t₁ t₂ _ _ ht₁₂ ↦ ?_⟩
    have hcomp0 : ∀ τ, realComposeReal a b hab hs (fun _ ↦ 0) continuous_const (u τ) = 0 :=
      fun τ ↦ by
        apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
        filter_upwards [toL2_realCompose_ae_eq a b hab hs (fun _ ↦ 0) continuous_const (u τ).1,
          Lp.coeFn_zero ℂ 2 (volume.restrict (boxDomain a b))] with x hx hz
        rw [coe_realComposeReal, Submodule.coe_zero, map_zero, hx, hz, Pi.zero_apply,
          Complex.ofReal_zero]
    have hint : (∫ τ in t₁..t₂, heatSemigroupReal L 0 (t₂ - τ)
        (realComposeReal a b hab hs (fun _ ↦ 0) continuous_const (u τ))) = 0 := by
      rw [intervalIntegral.integral_congr fun τ _ ↦ by rw [hcomp0 τ, map_zero]]
      exact intervalIntegral.integral_zero
    rw [hint, add_zero]; dsimp only [u]
    rw [hunit_inc, hunit_inc, map_smul, hunit_heat (t₂ - t₁) (sub_nonneg.2 ht₁₂), smul_smul]
    congr 1; rw [← Real.exp_add]; congr 1; ring
  have hP_eq : ∀ C_cut ≥ (1 : ℝ), P_lit C_cut = unitReal L 1 := fun C_cut hC ↦ by
    dsimp only [P_lit, gT, u]; rw [hunit_inc]
    apply Subtype.ext; ext k
    rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, Submodule.coe_smul_of_tower,
      real_smul_coeff, unitReal_coeff]
    by_cases hk0 : k = 0
    · subst hk0; simp only [freqSq_zero, add_zero, ite_eq_left hC, ↓reduceIte, mul_one]
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    · simp [hk0]
  have hne : unitReal L 1 ≠ u (1 / 2) := fun heq ↦ by
    have hc := congrArg (fun z : realSubmodule L 1 ↦ (z.1.coeff 0).re) heq
    simp only [u, Submodule.coe_smul_of_tower, real_smul_coeff, unitReal_coeff, ↓reduceIte,
      mul_one, Complex.ofReal_re, Complex.one_re] at hc
    linarith [Real.exp_lt_one_iff.2 (by norm_num : -(1 / 2 : ℝ) < 0)]
  refine ⟨hu_mild, hP_eq, fun C hC ↦ (hP_eq C hC).symm ▸ hne, fun htend ↦ hne ?_⟩
  have hconst : Tendsto P_lit atTop (𝓝 (unitReal L 1)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun C hC ↦ (hP_eq C hC).symm⟩)
  exact tendsto_nhds_unique hconst htend

/-- **Necessity of `‖u‖_∞ ≤ M_ε` in `thm:5` (`prob4.tex:699-718`)**: without
`embeddingConst L s * M_u ≤ M_ε ε t`, `F w = w` (`L_fn R = 1`), constant `u ≡ 2 • unitReal L 1`,
and `M_ε ≡ 1` satisfy `(2.13)` on `(0, exp (-8)) × (0, 1)`, yet noiseless (`g_T = u 1`) truncated
backward solutions satisfy `‖u_ε (1 / 2) - u (1 / 2)‖ ≥ c_gap > 0` uniformly in `ε` and `C_cut`. -/
theorem thm5_missing_M_eps_lower_bound_disproof :
    let a : Fin 1 → ℝ := cubeA 1; let b : Fin 1 → ℝ := cubeB 1 (2 * Real.pi)
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := cubeHab (mul_pos two_pos Real.pi_pos)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let F : ℝ → ℝ := fun w ↦ w
    let u : ℝ → realSubmodule L 1 := fun _ ↦ (2 : ℝ) • unitReal L 1
    let gT : realSubmodule L 0 := inclusionReal L (nonneg_of_div_two_lt hs) (u 1)
    let M_ε : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsForwardHeatMild a b hab hs F continuous_id 0 1 u ∧
      (∀ ε ∈ Set.Ioo 0 (Real.exp (-8)), ∀ t ∈ Set.Ioo 0 1,
        (1 : ℝ) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ (1 / 4 : ℝ))) ∧
      ∃ c_gap > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-8)), ∀ C_cut ≥ (1 : ℝ),
        ∃ uε : ℝ → realSubmodule L 1,
          IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F (M_ε ε (1 / 2)))
            (continuous_cutoffNonlinear continuous_id 1) (1 / 2) 1 C_cut gT uε ∧
          c_gap ≤ ‖uε (1 / 2) - u (1 / 2)‖ := by
  intro a b L hab hs F u gT M_ε
  have hcomp_unit : ∀ c : ℝ,
      realComposeReal a b hab hs F continuous_id (c • unitReal L 1) = c • unitReal L 0 :=
    fun c ↦ by
      apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
      have hsmul : ((c • unitReal L 0 : realSubmodule L 0) : PeriodicBoxSobolev L 0) =
          (c : ℂ) • single L 0 0 1 := by
        rw [Submodule.coe_smul_of_tower, coe_unitReal, Complex.coe_smul]
      rw [coe_realComposeReal, hsmul, map_smul]
      filter_upwards [toL2_realCompose_ae_eq a b hab hs F continuous_id (c • unitReal L 1).1,
        Lp.coeFn_smul (c : ℂ) (toL2 a b hab (single L 0 0 1)),
        toL2_single a b hab 0 1] with x hx1 hx2 hx3
      have hev : (eval a b (c • unitReal L 1).1 x).re = c := by
        rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul, coe_unitReal, eval_single,
          boxChar_zero, mul_one, mul_one, Complex.ofReal_re]
      rw [hx1, hev, hx2, Pi.smul_apply, hx3, boxChar_zero, mul_one, smul_eq_mul, mul_one]
  have hcomp_cut : ∀ (c : ℝ) (hc : 1 ≤ c),
      realComposeReal a b hab hs (cutoffNonlinear F 1)
        (continuous_cutoffNonlinear continuous_id 1) (c • unitReal L 1) = unitReal L 0 :=
    fun c hc ↦ by
      apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
      filter_upwards [toL2_realCompose_ae_eq a b hab hs (cutoffNonlinear F 1)
          (continuous_cutoffNonlinear continuous_id 1) (c • unitReal L 1).1,
        toL2_single a b hab 0 1] with x hx1 hx2
      have hev : (eval a b (c • unitReal L 1).1 x).re = c := by
        rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul, coe_unitReal, eval_single,
          boxChar_zero, mul_one, mul_one, Complex.ofReal_re]
      rw [coe_realComposeReal, hx1, hev, cutoffNonlinear_of_ge zero_le_one hc,
        show F 1 = 1 from rfl, coe_unitReal, hx2, boxChar_zero, mul_one, Complex.ofReal_one]
  have hheat_unit : ∀ δ ≥ 0, heatSemigroupReal L 0 δ (unitReal L 0) =
      Real.exp (-δ) • unitReal L 0 := fun δ hδ ↦ by
    apply Subtype.ext; ext k
    rw [coe_heatSemigroupReal, heatSemigroup_coeff hδ, Submodule.coe_smul_of_tower,
      real_smul_coeff, unitReal_coeff]
    split_ifs with hk <;> [subst hk; skip] <;> simp [freqSq_zero]
  have hback_unit : ∀ τ C_cut : ℝ, 1 ≤ C_cut →
      backwardHeatCutLiftReal L 0 1 τ C_cut (unitReal L 0) = Real.exp τ • unitReal L 1 :=
    fun τ C_cut hC ↦ by
      apply Subtype.ext; ext k
      rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff, Submodule.coe_smul_of_tower,
        real_smul_coeff, unitReal_coeff]
      by_cases hk0 : k = 0
      · subst hk0; simp [freqSq_zero, hC]
      · simp [hk0]
  have hinc_2 : gT = (2 : ℝ) • unitReal L 0 := by
    apply Subtype.ext; ext k; simp [gT, u, coe_inclusionReal, inclusion_coeff, real_smul_coeff]
  have hu_mild : IsForwardHeatMild a b hab hs F continuous_id 0 1 u := by
    rw [isForwardHeatMild_def]
    refine ⟨continuousOn_const, fun t₁ t₂ _ _ ht₁₂ ↦ ?_⟩
    have hcongr : (∫ τ in t₁..t₂, heatSemigroupReal L 0 (t₂ - τ)
        (realComposeReal a b hab hs F continuous_id (u τ))) =
        ∫ τ in t₁..t₂, (2 * Real.exp (-(t₂ - τ))) • unitReal L 0 :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht₁₂] at hτ
        dsimp only [u]; rw [hcomp_unit, map_smul, hheat_unit (t₂ - τ) (sub_nonneg.2 hτ.2),
          smul_smul]
    rw [hcongr, intervalIntegral.integral_smul_const]
    have hint_val : (∫ τ in t₁..t₂, 2 * Real.exp (-(t₂ - τ))) = 2 - 2 * Real.exp (-(t₂ - t₁)) := by
      have heq : (fun x : ℝ ↦ 2 * Real.exp (-(t₂ - x))) = fun x : ℝ ↦ 2 * Real.exp (x - t₂) :=
        funext fun x ↦ by ring_nf
      have hder : ∀ τ ∈ Set.uIcc t₁ t₂,
          HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (-(t₂ - x))) (2 * Real.exp (-(t₂ - τ))) τ :=
        fun τ _ ↦ by
          rw [heq]; simpa [heq] using (((hasDerivAt_id τ).sub_const t₂).exp).const_mul 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun τ ↦ 2 * Real.exp (-(t₂ - τ))).intervalIntegrable _ _)]
      simp
    have h1 : inclusionReal L (nonneg_of_div_two_lt hs) (u t₁) = (2 : ℝ) • unitReal L 0 := by
      apply Subtype.ext; ext k; simp [u, coe_inclusionReal, inclusion_coeff, real_smul_coeff]
    have h2 : inclusionReal L (nonneg_of_div_two_lt hs) (u t₂) = (2 : ℝ) • unitReal L 0 := by
      apply Subtype.ext; ext k; simp [u, coe_inclusionReal, inclusion_coeff, real_smul_coeff]
    rw [h1]
    change (2 : ℝ) • unitReal L 0 = _
    rw [map_smul, hheat_unit (t₂ - t₁) (sub_nonneg.2 ht₁₂), smul_smul, hint_val, ← add_smul]
    congr 1; ring
  have hlog : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-8)), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 : ℝ) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ (1 / 4 : ℝ)) := fun ε hε t ht ↦ by
    have hlt : Real.log ε < -8 := (Real.log_lt_iff_lt_exp hε.1).2 hε.2
    have hprod : 8 * (1 - t) ≤ -Real.log ε := by nlinarith [ht.1]
    have h8t : 0 < 8 * (1 - t) := by linarith [ht.2]
    rw [one_pow]
    refine ((le_div_iff₀' h8t).2 (hprod.trans_eq' (by ring))).trans_eq ?_
    rw [show 2 * (t - 1) = -(2 * (1 - t)) by ring, Real.log_rpow hε.1]
    field_simp [show (1 : ℝ) - t ≠ 0 by linarith [ht.2]]; ring
  refine ⟨hu_mild, hlog, (Real.exp (1 / 2) - 1) * Real.sqrt (boxVol L),
    mul_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by norm_num))) (Real.sqrt_pos.2 (boxVol_pos L)),
    fun ε _ C_cut hC ↦ ?_⟩
  let uε : ℝ → realSubmodule L 1 := fun τ ↦ (Real.exp (1 - τ) + 1) • unitReal L 1
  have huε_mild : IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F (M_ε ε (1 / 2)))
      (continuous_cutoffNonlinear continuous_id 1) (1 / 2) 1 C_cut gT uε := by
    rw [isBackwardHeatCutMild_def]
    refine ⟨((Real.continuous_exp.comp (continuous_const.sub continuous_id)).add
        continuous_const).smul continuous_const |>.continuousOn, fun t _ ↦ ?_⟩
    have hcongr : (∫ τ in t..1, backwardHeatCutLiftReal L 0 1 (τ - t) C_cut
        (realComposeReal a b hab hs (cutoffNonlinear F 1)
          (continuous_cutoffNonlinear continuous_id 1) (uε τ))) =
        (∫ τ in t..1, Real.exp (τ - t)) • unitReal L 1 := by
      have heq : (∫ τ in t..1, backwardHeatCutLiftReal L 0 1 (τ - t) C_cut
          (realComposeReal a b hab hs (cutoffNonlinear F 1)
            (continuous_cutoffNonlinear continuous_id 1) (uε τ))) =
          ∫ τ in t..1, Real.exp (τ - t) • unitReal L 1 :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          dsimp only [uε]
          rw [hcomp_cut (Real.exp (1 - τ) + 1) (by linarith [Real.exp_pos (1 - τ)]),
            hback_unit (τ - t) C_cut hC]
      rw [heq, intervalIntegral.integral_smul_const]
    have hint_val : (∫ τ in t..1, Real.exp (τ - t)) = Real.exp (1 - t) - 1 := by
      have hder : ∀ τ ∈ Set.uIcc t 1, HasDerivAt (fun x : ℝ ↦ Real.exp (x - t))
          (Real.exp (τ - t)) τ := fun τ _ ↦ by
        simpa using ((hasDerivAt_id τ).sub_const t).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      simp
    have hlift_g : backwardHeatCutLiftReal L 0 1 (1 - t) C_cut gT =
        (2 * Real.exp (1 - t)) • unitReal L 1 := by
      rw [hinc_2, map_smul, hback_unit (1 - t) C_cut hC, smul_smul]
    rw [hlift_g, hcongr, hint_val, ← sub_smul]
    dsimp only [uε]; congr 1; ring
  refine ⟨uε, huε_mild, ?_⟩
  have hsub : uε (1 / 2) - u (1 / 2) = (Real.exp (1 / 2) - 1) • unitReal L 1 := by
    dsimp only [uε, u]; rw [← sub_smul]; congr 1
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; ring
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by norm_num))),
    norm_unitReal]

/-- **Blow-up of unbootstrapped Case 2 Grönwall growth (`prob4.tex:702, 722`)**: along
`L(M_ε) = √((1 / (2 (t - T))) * log (ε ^ β))` (`t < T`, `β ∈ (0, 1 / 2)`), both the direct
Grönwall factor `exp ((T - t) * L(M_ε))` and the unbootstrapped `norm_sub_backwardHeatCut_le`
Lipschitz/tail ratio
`((T - t) * L(M_ε) * exp (-t * C_ε) * exp ((T - t) * L(M_ε))) / ε ^ (t (1 - 2β) / (T + t + s / 2))`
diverge to `+∞` as `ε → 0⁺`, refuting any uniform constant bound without the two-stage bootstrap. -/
theorem thm5_direct_C2_blowup_disproof {T t s M_G β : ℝ} (ht : t ∈ Set.Ioo 0 T) (hs : 0 ≤ s)
    (hβ : β ∈ Set.Ioo 0 (1 / 2)) :
    let L_naive : ℝ → ℝ := fun ε ↦ Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β))
    Tendsto (fun ε : ℝ ↦ Real.exp ((T - t) * L_naive ε)) (𝓝[>] 0) atTop ∧
      Tendsto (fun ε : ℝ ↦
          ((T - t) * L_naive ε * Real.exp (-t * cutoffParamCase2 T t s M_G β ε) *
              Real.exp ((T - t) * L_naive ε)) /
            ε ^ (t * (1 - 2 * β) / (T + t + s / 2)))
        (𝓝[>] 0) atTop := by
  intro L_naive
  have hTt : 0 < T - t := sub_pos.2 ht.2
  have hA : 0 < T + t + s / 2 := by linarith [ht.1, ht.2, hs]
  have h12β : 0 < 1 - 2 * β := by linarith [hβ.2]
  have hhalfβ : 0 < 1 / 2 - β := by linarith [hβ.2]
  let c : ℝ := Real.sqrt ((T - t) * β / 2)
  have hc : 0 < c := Real.sqrt_pos.2 (by have := hβ.1; positivity)
  have hL_id : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (T - t) * L_naive ε = c * Real.sqrt (Real.log ε⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have harg : (T - t) ^ 2 * ((1 / (2 * (t - T))) * Real.log (ε ^ β)) =
        ((T - t) * β / 2) * Real.log ε⁻¹ := by
      rw [show 2 * (t - T) = -(2 * (T - t)) by ring, Real.log_rpow hε.1, Real.log_inv]
      field_simp [hTt.ne']
    rw [← Real.sqrt_sq hTt.le, ← Real.sqrt_mul (sq_nonneg _), harg,
      Real.sqrt_mul (by have := hβ.1; positivity)]
  have htend_inv : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have htend_sqrt : Tendsto (fun ε : ℝ ↦ c * Real.sqrt (Real.log ε⁻¹)) (𝓝[>] 0) atTop :=
    ((tendsto_atTop_atTop.2 fun b ↦ ⟨(max 0 b) ^ 2, fun x hx ↦
        (le_max_right 0 b).trans
          ((Real.le_sqrt (le_max_left 0 b) (le_trans (sq_nonneg _) hx)).2 hx)⟩).comp
      htend_inv).const_mul_atTop hc
  have htend_root : Tendsto (fun ε : ℝ ↦ Real.exp (c * Real.sqrt (Real.log ε⁻¹)))
      (𝓝[>] 0) atTop := Real.tendsto_exp_atTop.comp htend_sqrt
  have htend_exp : Tendsto (fun ε : ℝ ↦ Real.exp ((T - t) * L_naive ε)) (𝓝[>] 0) atTop :=
    htend_root.congr' (hL_id.mono fun ε h ↦ by simp [h])
  refine ⟨htend_exp, ?_⟩
  let B : ℝ := max M_G 1 * Real.exp (s / 2)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by linarith))
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let ε₁ : ℝ := Real.exp (-((T + t + s / 2) / (1 - 2 * β)))
  have hε₁0 : 0 < ε₁ := Real.exp_pos _
  have hlb_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      B ^ (-(2 * t / (T + t + s / 2))) * ((T - t) * L_naive ε) *
          Real.exp ((T - t) * L_naive ε) ≤
        ((T - t) * L_naive ε * Real.exp (-t * cutoffParamCase2 T t s M_G β ε) *
            Real.exp ((T - t) * L_naive ε)) /
          ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hε₁0)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε_le_ε₁ : ε < ε₁ := hε.2.trans_le (min_le_right _ _)
    have hlog_ε : -((T + t + s / 2) / (1 - 2 * β)) > Real.log ε :=
      (Real.log_lt_iff_lt_exp hε0).2 hε_le_ε₁
    have hbr : 1 ≤ (2 / (T + t + s / 2)) * Real.log (B / ε ^ (1 / 2 - β)) := by
      have h1 : (T + t + s / 2) / 2 ≤ (1 / 2 - β) * Real.log ε⁻¹ := by
        rw [Real.log_inv]
        have hmul := mul_lt_mul_of_pos_left (show (T + t + s / 2) / (1 - 2 * β) < -Real.log ε by
          linarith) hhalfβ
        have : (1 / 2 - β) * ((T + t + s / 2) / (1 - 2 * β)) = (T + t + s / 2) / 2 := by
          field_simp [h12β.ne']
        linarith
      have h2 : (ε ^ (1 / 2 - β))⁻¹ ≤ B / ε ^ (1 / 2 - β) := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right hB (Real.rpow_pos_of_pos hε0 _).le
      have h3 := Real.log_le_log (inv_pos.2 (Real.rpow_pos_of_pos hε0 _)) h2
      rw [Real.log_inv, Real.log_rpow hε0, show -((1 / 2 - β) * Real.log ε) =
        (1 / 2 - β) * Real.log ε⁻¹ by rw [Real.log_inv]; ring] at h3
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (div_pos two_pos hA).le
      refine le_trans (le_of_eq ?_) h4
      field_simp [hA.ne']; rw [div_self (by linarith)]
    have hC_eq : cutoffParamCase2 T t s M_G β ε =
        (2 / (T + t + s / 2)) * Real.log (B / ε ^ (1 / 2 - β)) := by
      rw [cutoffParamCase2_def]; exact max_eq_right hbr
    have hexp_tail : Real.exp (-t * cutoffParamCase2 T t s M_G β ε) =
        B ^ (-(2 * t / (T + t + s / 2))) * ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
      rw [hC_eq, show -t * ((2 / (T + t + s / 2)) * Real.log (B / ε ^ (1 / 2 - β))) =
          Real.log (B / ε ^ (1 / 2 - β)) * (-(2 * t / (T + t + s / 2))) by ring,
        Real.exp_mul, Real.exp_log (div_pos hB0 (Real.rpow_pos_of_pos hε0 _)),
        Real.div_rpow hB0.le (Real.rpow_pos_of_pos hε0 _).le,
        ← Real.rpow_mul hε0.le, Real.rpow_neg hB0.le, div_eq_mul_inv,
        ← Real.rpow_neg hε0.le]
      congr 2; ring
    have hpow_ne : ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) ≠ 0 :=
      (Real.rpow_pos_of_pos hε0 _).ne'
    rw [hexp_tail]
    have hcalc : B ^ (-(2 * t / (T + t + s / 2))) * ((T - t) * L_naive ε) *
          Real.exp ((T - t) * L_naive ε) =
        (T - t) * L_naive ε *
            (B ^ (-(2 * t / (T + t + s / 2))) * ε ^ (t * (1 - 2 * β) / (T + t + s / 2))) *
            Real.exp ((T - t) * L_naive ε) / ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
      field_simp [hpow_ne]
    exact hcalc.le
  have htend_prod : Tendsto (fun ε : ℝ ↦
      B ^ (-(2 * t / (T + t + s / 2))) * ((T - t) * L_naive ε) *
        Real.exp ((T - t) * L_naive ε)) (𝓝[>] 0) atTop := by
    have hL_tend : Tendsto (fun ε : ℝ ↦ (T - t) * L_naive ε) (𝓝[>] 0) atTop :=
      htend_sqrt.congr' (hL_id.mono fun ε h ↦ by simp [h])
    have hmul_id : Tendsto (fun x : ℝ ↦ x * Real.exp x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 1 b, fun x hx ↦ ?_⟩
      have hx1 : (1 : ℝ) ≤ x := (le_max_left 1 b).trans hx
      have hexp1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp (zero_le_one.trans hx1)
      have hmul : x ≤ x * Real.exp x := le_mul_of_one_le_right (zero_le_one.trans hx1) hexp1
      exact (le_max_right 1 b).trans (hx.trans hmul)
    have hmul_tend : Tendsto (fun ε : ℝ ↦ ((T - t) * L_naive ε) *
        Real.exp ((T - t) * L_naive ε)) (𝓝[>] 0) atTop := hmul_id.comp hL_tend
    have hc_tend := hmul_tend.const_mul_atTop
      (Real.rpow_pos_of_pos hB0 (-(2 * t / (T + t + s / 2))))
    refine hc_tend.congr fun ε ↦ ?_
    exact (mul_assoc _ _ _).symm
  exact tendsto_atTop_mono' _ hlb_ev htend_prod

end Case2Errata

/-! ### 4. Balanced-Time Quadratic Errata (`thm:4`, `thm:7`, `rem:Based-on-the`) -/

section BalancedTimeErrata

/-- **Literal balanced root exceeds `T` (`thm:4`, `prob4.tex:647`)**: for `T = 1 / 2`, `s = 1`,
and `ε = exp (-1)`, the balanced quadratic `(L + 1) t² + (A₀ - 1) t - A₀ = 0` (`A₀ = T + s / 2 = 1`,
`L = log ε⁻¹ = 1`) has unique positive root `t_* = √(1 / 2) > 1 / 2 = T`. -/
theorem thm4_balanced_root_gt_T_disproof :
    let T : ℝ := 1 / 2; let s : ℝ := 1; let ε : ℝ := Real.exp (-1)
    let b : ℝ := T + s / 2 - 1
    let t_star : ℝ := (-b + Real.sqrt (b ^ 2 + 4 * (b + 1) * (1 - Real.log ε))) /
      (2 * (1 - Real.log ε))
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧ (Real.log ε⁻¹ + 1) * t_star ^ 2 + b * t_star - (b + 1) = 0 ∧
      T < t_star := by
  intro T s ε b t_star
  have hlog : Real.log ε = -1 := Real.log_exp (-1)
  have hb0 : b = 0 := by dsimp only [b, T, s]; norm_num
  have ht_val : t_star = Real.sqrt 8 / 4 := by
    dsimp only [t_star]; rw [hb0, hlog]; norm_num
  refine ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩, ?_, ?_⟩
  · have hlinv : Real.log ε⁻¹ = 1 := by rw [Real.log_inv, hlog]; norm_num
    rw [ht_val, hb0, hlinv]
    have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; norm_num
  · rw [ht_val]
    have h2 : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    dsimp only [T]; linarith

/-- **Discriminant typo in `thm:7` (`prob4.tex:808`)**: for `ε ∈ (0, 1)` and `β ∈ (0, 1 / 2)`,
`1 - log ε ≠ 1 - (1 - 2β) log ε`, so the literal root formula in `prob4.tex:808` (omitting
`1 - 2β` inside the radical) fails to annihilate the balanced quadratic
`((1 - 2β) log ε⁻¹ + 1) t² + b t - (b + 1)`. -/
theorem thm7_discriminant_typo_disproof {T s β ε : ℝ} (hT : 0 < T) (hs : 0 ≤ s)
    (hβ : β ∈ Set.Ioo 0 (1 / 2)) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let b : ℝ := T + s / 2 - 1
    let A : ℝ := 1 - (1 - 2 * β) * Real.log ε
    let t_lit : ℝ := (-b + Real.sqrt (b ^ 2 + 4 * (b + 1) * (1 - Real.log ε))) / (2 * A)
    1 - (1 - 2 * β) * Real.log ε < 1 - Real.log ε ∧
      0 < A * t_lit ^ 2 + b * t_lit - (b + 1) := by
  intro b A t_lit
  have hlog : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  have hb1 : 0 < b + 1 := by dsimp only [b]; linarith
  have hA_pos : 0 < A := by
    dsimp only [A]
    have : 0 ≤ (1 - 2 * β) * (-Real.log ε) := mul_nonneg (by linarith [hβ.2]) (by linarith)
    linarith
  have hdisc_lt : 1 - (1 - 2 * β) * Real.log ε < 1 - Real.log ε := by
    have : 0 < 2 * β * (-Real.log ε) := mul_pos (by linarith [hβ.1]) (by linarith)
    linarith
  refine ⟨hdisc_lt, ?_⟩
  let D_lit : ℝ := b ^ 2 + 4 * (b + 1) * (1 - Real.log ε)
  let D_rep : ℝ := b ^ 2 + 4 * (b + 1) * A
  have hD_rep_nn : 0 ≤ D_rep := by dsimp only [D_rep]; positivity
  have hD_lt : D_rep < D_lit := by dsimp only [D_rep, D_lit]; nlinarith
  have hsq : Real.sqrt D_lit ^ 2 = D_lit := Real.sq_sqrt (hD_rep_nn.trans hD_lt.le)
  have hquad : A * t_lit ^ 2 + b * t_lit - (b + 1) = (D_lit - D_rep) / (4 * A) := by
    dsimp only [t_lit, D_rep]
    have hmul : (A * (((-b + Real.sqrt (b ^ 2 + 4 * (b + 1) * (1 - Real.log ε))) / (2 * A)) ^ 2) +
        b * ((-b + Real.sqrt (b ^ 2 + 4 * (b + 1) * (1 - Real.log ε))) / (2 * A)) -
        (b + 1)) * (4 * A) =
        (-b + Real.sqrt D_lit) ^ 2 + 2 * b * (-b + Real.sqrt D_lit) - 4 * A * (b + 1) := by
      dsimp only [D_lit]; field_simp [hA_pos.ne']; ring
    rw [eq_div_iff (by positivity : (4 * A : ℝ) ≠ 0), hmul]
    calc
      (-b + Real.sqrt D_lit) ^ 2 + 2 * b * (-b + Real.sqrt D_lit) - 4 * A * (b + 1)
        = (Real.sqrt D_lit) ^ 2 - b ^ 2 - 4 * (b + 1) * A := by ring
      _ = D_lit - (b ^ 2 + 4 * (b + 1) * A) := by rw [hsq]; ring
  rw [hquad]
  exact div_pos (sub_pos.2 hD_lt) (by positivity)

/-- **Sharpness of `ε < exp (2 (t - T) / β)` in `rem:Based-on-the` (`prob4.tex:741-743`)**:
when `t < T`, `β > 0`, and `exp (2 (t - T) / β) ≤ ε`, we have
`(1 / (2 (t - T))) * log (ε ^ β) ≤ 1`, forcing `(√((1 / (2 (t - T))) * log (ε ^ β)) - 1) / 4 ≤ 0`
so no `M_ε > 0` exists. -/
theorem budworm_eps_threshold_sharpness {t T β ε : ℝ} (htT : t < T) (hβ : 0 < β) (hε : 0 < ε)
    (hge : Real.exp (2 * (t - T) / β) ≤ ε) :
    (1 / (2 * (t - T))) * Real.log (ε ^ β) ≤ 1 ∧
      (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4 ≤ 0 := by
  have hlog_ge : 2 * (t - T) / β ≤ Real.log ε := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hge
  have hmul : 2 * (t - T) ≤ β * Real.log ε := by
    have := mul_le_mul_of_nonneg_left hlog_ge hβ.le
    rwa [mul_div_cancel₀ _ hβ.ne'] at this
  have hval : (1 / (2 * (t - T))) * Real.log (ε ^ β) ≤ 1 := by
    rw [Real.log_rpow hε, one_div_mul_eq_div]
    exact (div_le_one_of_neg (by linarith)).2 hmul
  refine ⟨hval, div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)⟩
  linarith [Real.sqrt_le_sqrt hval |>.trans_eq Real.sqrt_one]

end BalancedTimeErrata

/-! ### 5. Completeness Bridges: Tikhonov Rate, Time-Lipschitz, and Multi-Species Reduction -/

section CompletenessBridges

/-- **Tikhonov parameter-choice power rate (`prob4.tex:576-583`)**: if `ψ δ = A * δ ^ θ` with
`A > 0` and `θ ∈ (0, 1)` (as in `thm:3` / `thm:5` with `θ = t / (T + t + s / 2)` or
`θ = t (1 - 2β) / (T + t + s / 2)`) provides a variational source condition for `T : X → Y` at
`f₀ ∈ D` and `‖T f₀ - yδ‖ ≤ δ` (`δ > 0`), then there exists `α > 0` (matching
`-1 / (2α) ∈ ∂(-ψ)(4δ²)`, viz. `α = (2 A θ)⁻¹ * (4 δ²) ^ (1 - θ)`) yielding
`‖fα - f₀‖ ≤ √(2 A) * (2 δ) ^ θ` for every Tikhonov minimizer `fα ∈ D`. -/
theorem tikhonov_holder_rate_cor {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [SeminormedAddCommGroup Y] (T : X → Y) (D : Set X) {f₀ : X} {yδ : Y} {A θ δ : ℝ}
    (hf₀ : f₀ ∈ D) (hA : 0 < A) (hθ : θ ∈ Set.Ioo 0 1) (hδ : 0 < δ) (hnoise : ‖T f₀ - yδ‖ ≤ δ)
    (hVSC : InnerProductSpace.IsVariationalSourceCond T D f₀ (fun r ↦ A * r ^ θ)) :
    ∃ α > 0, ∀ fα ∈ D, IsMinOn (fun f ↦ ‖T f - yδ‖ ^ 2 + α * ‖f‖ ^ 2) D fα →
      ‖fα - f₀‖ ≤ Real.sqrt (2 * A) * (2 * δ) ^ θ := by
  let ψ : ℝ → ℝ := fun r ↦ A * r ^ θ
  have hconc : ConcaveOn ℝ (Set.Ici 0) ψ := (Real.concaveOn_rpow hθ.1.le hθ.2.le).smul hA.le
  have hx0 : 0 < 4 * δ ^ 2 := by positivity
  have hderiv : HasDerivAt ψ (A * (θ * (4 * δ ^ 2) ^ (θ - 1))) (4 * δ ^ 2) :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul A
  have hd_pos : 0 < A * (θ * (4 * δ ^ 2) ^ (θ - 1)) :=
    mul_pos hA (mul_pos hθ.1 (Real.rpow_pos_of_pos hx0 _))
  obtain ⟨α, hα, hbd⟩ := InnerProductSpace.exists_alpha_norm_sub_le_of_hasDerivAt T D hf₀ hδ.le
    hnoise hVSC hconc hderiv hd_pos
  refine ⟨α, hα, fun fα hfα hmin ↦ (hbd fα hfα hmin).trans_eq ?_⟩
  have hsq : 4 * δ ^ 2 = (2 * δ) ^ 2 := by ring
  change Real.sqrt (2 * (A * (4 * δ ^ 2) ^ θ)) = Real.sqrt (2 * A) * (2 * δ) ^ θ
  rw [hsq, ← mul_assoc, Real.sqrt_mul (by positivity),
    show Real.sqrt (((2 * δ) ^ 2) ^ θ) = (2 * δ) ^ θ by
      rw [← Real.rpow_natCast (2 * δ) 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]; congr 1; ring]

/-- **Time-Lipschitz bridge at `t = 0` (`prob4.tex:614`, `thm:4`/`thm:7`)**: if
`u ∈ C([0, T]; Hˢ)` (`T > 0`) is differentiable on `(0, T)` with `∀ τ ∈ (0, T), ‖u' τ‖ ≤ M₁`
(`M₁ ≥ 0`), then `∀ t ∈ (0, T), ‖u t - u 0‖ ≤ M₁ * t`. -/
theorem norm_sub_zero_le_of_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T M₁ : ℝ} (hT : 0 < T) {u u' : ℝ → E} (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_der : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt u (u' τ) τ) (hu_bd : ∀ τ ∈ Set.Ioo 0 T, ‖u' τ‖ ≤ M₁) :
    ∀ t ∈ Set.Ioo 0 T, ‖u t - u 0‖ ≤ M₁ * t := fun t ht ↦ by
  have hdiff_on : ∀ ε ∈ Set.Ioo 0 t, ‖u t - u ε‖ ≤ M₁ * (t - ε) := fun ε hε ↦
    norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (f' := u') (C := M₁)
      (a := ε) (b := t)
      (fun τ hτ ↦ (hu_der τ ⟨hε.1.trans_le hτ.1, hτ.2.trans_lt ht.2⟩).hasDerivWithinAt)
      (fun τ hτ ↦ hu_bd τ ⟨hε.1.trans_le hτ.1, lt_trans hτ.2 ht.2⟩)
      t (Set.right_mem_Icc.2 hε.2.le)
  have hlim_l : Tendsto (fun ε ↦ ‖u t - u ε‖) (𝓝[>] 0) (𝓝 ‖u t - u 0‖) := by
    have hgt : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      (hu_cont 0 ⟨le_rfl, hT.le⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)))
    exact (tendsto_const_nhds.sub hgt).norm
  have hlim_r : Tendsto (fun ε ↦ M₁ * (t - ε)) (𝓝[>] 0) (𝓝 (M₁ * t)) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    have hsub : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝 (t - 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ t) (𝓝[>] 0) (𝓝 t)).sub hid
    simpa only [sub_zero] using hsub.const_mul M₁
  have hev : ∀ᶠ ε in 𝓝[>] 0, ‖u t - u ε‖ ≤ M₁ * (t - ε) :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT ht.1) hdiff_on
  exact le_of_tendsto_of_tendsto hlim_l hlim_r hev

/-- **Single-species reduction of `massActionF` and `massActionReal` (`prob4.tex:744-776`)**:
for `L_spec = 1`, `massActionF α η` reduces to the single-variable polynomial reaction
`fun w ↦ ∑ r : Fin R_react, (η 0 r - α 0 r) * w ^ α 0 r`, and `massActionReal` coincides with
`realComposeReal` applied to that polynomial nonlinearity. -/
theorem massActionReal_single_species_eq {d R_react : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (α η : Fin 1 → Fin R_react → ℕ)
    (u : Fin 1 → realSubmodule (fun j ↦ b j - a j) s) :
    let F₁ : ℝ → ℝ := fun w ↦ ∑ r : Fin R_react, ((η 0 r : ℝ) - (α 0 r : ℝ)) * w ^ α 0 r
    have hFc : Continuous F₁ := by dsimp only [F₁]; fun_prop
    (∀ w : ℝ, massActionF α η (fun _ ↦ w) 0 = F₁ w) ∧
      massActionReal a b hab hs α η u 0 = realComposeReal a b hab hs F₁ hFc (u 0) := by
  intro F₁ hFc
  refine ⟨fun w ↦ by simp [massActionF_def, F₁], ?_⟩
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_massActionReal_ae_eq a b hab hs α η u 0,
    toL2_realCompose_ae_eq a b hab hs F₁ hFc (u 0).1] with x hx1 hx2
  rw [coe_realComposeReal, hx1, hx2, ← realEval_def a b (u 0) x]
  have hpi : (fun j : Fin 1 ↦ realEval a b (u j) x) = fun _ ↦ realEval a b (u 0) x :=
    funext fun j ↦ by fin_cases j; rfl
  rw [hpi, massActionF_def]; simp [F₁]

/-- **Componentwise local Lipschitz bridge for multi-species systems (`prob4.tex:744-776`)**:
when species components `j ≠ l₀` are frozen, component `l₀` of `massActionReal` is locally
Lipschitz in component `l₀` with constant `massActionLipConst α η (C_emb * M_u)`. -/
theorem rem_based_on_thm5_multispecies_component {d L_spec R_react : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s) (α η : Fin L_spec → Fin R_react → ℕ)
    {M_u : ℝ} (hMu : 0 ≤ M_u) (u v : Fin L_spec → realSubmodule (fun j ↦ b j - a j) s)
    (hu : ∀ j, ‖u j‖ ≤ M_u) (hv : ∀ j, ‖v j‖ ≤ M_u) (l₀ : Fin L_spec)
    (h_agree : ∀ j : Fin L_spec, j ≠ l₀ → u j = v j) :
    ‖massActionReal a b hab hs α η u l₀ - massActionReal a b hab hs α η v l₀‖ ≤
      massActionLipConst α η (embeddingConst (fun m ↦ b m - a m) s * M_u) *
        ‖inclusionReal (fun m ↦ b m - a m) (nonneg_of_div_two_lt hs) (u l₀ - v l₀)‖ := by
  have hms := (rem_based_on_thm5_multispecies α η).2 hab hs hMu u v hu hv l₀
  have hsum : (∑ j : Fin L_spec,
      ‖inclusionReal (fun m ↦ b m - a m) (nonneg_of_div_two_lt hs) (u j - v j)‖) =
      ‖inclusionReal (fun m ↦ b m - a m) (nonneg_of_div_two_lt hs) (u l₀ - v l₀)‖ :=
    Finset.sum_eq_single l₀
      (fun j _ hj ↦ by rw [h_agree j hj, sub_self, map_zero, norm_zero])
      (fun h ↦ absurd (Finset.mem_univ l₀) h)
  rwa [hsum] at hms

end CompletenessBridges

end Papers.arxiv_2109_02870
