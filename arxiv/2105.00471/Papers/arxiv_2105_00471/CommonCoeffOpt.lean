module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Wang, Vincent K. N. Lau, "Multi-Level
   Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks",
   arXiv:2105.00471 (v1), https://arxiv.org/abs/2105.00471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Closed-Form Transceiver Optimization under a Common Transmit Coefficient

This module formalizes Section V and Appendix A of Feng Wang and Vincent K. N. Lau,
"Multi-Level Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks"
(`arXiv:2105.00471v1`):

1. **MSE objective and primal decomposition (`mseObj`, `mseCommon`, `mseCommon_complex_ge_abs`)**:
   reduction of problem `({\cal P}1)` under a common transmit coefficient `\eta \mathbf{1}`
   to the scalar problem `({\cal P}1.1)` with `\eta > 0`, and primal decomposition into inner
   receive-filter minimization `({\cal P}2.1)` and outer power-constrained minimization
   `({\cal P}2.2)`.
2. **Optimal receive filtering factor (`optGammaCommon`, `optGammaCommon_isMinOn`)**: Lemma 3,
   establishing `\gamma^{\mathrm{opt}}(\eta) = \eta + \sigma^2 / (\eta |\mathbf{1}^T a|^2)`
   via completing the square in `t = 1/\gamma`, together with Remark 2 on finite-SNR bias and
   asymptotic unbiasedness `\lim_{\eta \to \infty} \eta / \gamma^{\mathrm{opt}}(\eta) = 1`.
3. **Closed-form global solution (`optEtaCommon`, `optJointCommon_isMinOn`)**: Propositions 1
   and 2, proving that `\eta^{\mathrm{opt}} = \min_i \sqrt{B_i}` and
   `\gamma^{\mathrm{opt}} = \gamma^{\mathrm{opt}}(\eta^{\mathrm{opt}})` globally minimize
   `{\rm MSE}(\eta, \gamma)` subject to `\eta^2 \le B_i`.
4. **MSE performance comparison against unbiased aggregation (`mseUnbiased_isMinOn`,
   `mseCommon_opt_lt_unbiased`)**: Section V-C comparison showing
   `\eta^{\mathrm{opt}} = \eta_{\mathrm{unbiased}} = \sqrt{P_{\min}}`,
   `\gamma^{\mathrm{opt}} > \gamma_{\mathrm{unbiased}}`, and strictly smaller MSE than the
   zero-signal-misalignment unbiased scheme.

## Main declarations

* `mseObj`, `mseCommon`, `mseObj_const_eq_mseCommon`, `mseCommon_complex_ge_abs`
* `optGammaCommon`, `optGammaCommon_eq_div`, `optGammaCommon_pos`,
  `mseCommon_eq_quadratic_inv`, `optGammaCommon_isMinOn`, `optGammaCommon_strictMinOn`
* `eta_div_optGammaCommon_lt_one`, `tendsto_eta_div_optGammaCommon`
* `mseCommon_optGammaCommon_eq`, `mseCommon_optGammaCommon_strictAntiOn`,
  `pMin`, `optEtaCommon`, `optEtaCommon_isMinOn`, `optGammaJointCommon`, `optJointCommon_isMinOn`
* `mseUnbiased_isMinOn`, `optGammaJointCommon_gt_unbiased`, `mseCommon_opt_lt_unbiased`

## Source correspondence

Compiled source `main-single-column.tex` (`arXiv:2105.00471v1`):
* `\eqref{eq.MSE}` & `\eqref{eq.prob1}` (L350-391): `mseObj`.
* Sec. V-A `\eqref{eq.prob11}`–`\eqref{eq.prob2-2}` (L398-417): `mseCommon`,
  `mseObj_const_eq_mseCommon`, `mseCommon_complex_ge_abs`.
* Lemma 3 `\label{lemma:opt-gamma}` & Appendix A (L428-437, L761-773): `optGammaCommon`,
  `optGammaCommon_eq_div`, `mseCommon_eq_quadratic_inv`, `optGammaCommon_isMinOn`,
  `optGammaCommon_strictMinOn`.
* Remark 2 (L439-449): `eta_div_optGammaCommon_lt_one`, `tendsto_eta_div_optGammaCommon`.
* `\eqref{eq.mse-eta}`, Proposition 1 `\label{prop:eta-opt}`, Proposition 2 `\label{prop:gamma-opt}`
  (L454-483): `mseCommon_optGammaCommon_eq`, `mseCommon_optGammaCommon_strictAntiOn`,
  `optEtaCommon`, `optEtaCommon_isMinOn`, `optGammaJointCommon`, `optJointCommon_isMinOn`.
* Sec. V-C `\eqref{eq.mse-biased-opt}`–`\eqref{eq.comp}` (L510-534): `pMin`,
  `mseCommon_opt_eq_pMin`, `mseUnbiased_isMinOn`, `optGammaJointCommon_gt_unbiased`,
  `mseCommon_opt_lt_unbiased`.

## Formalization Notes

* Proposition 2 (L477) contains a prose typo referring to the receive filtering factor as
  `\eta^{\rm opt}` before writing the formula `\gamma^{\rm opt} = \gamma^{\rm opt}(\eta^{\rm opt})`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_00471

section Objective

variable {ι : Type*} [Fintype ι]

/-- Computation mean squared error `{\rm MSE}(\eta, \gamma) = |(\eta^T a)/\gamma - 1^T a|^2 +
\sigma^2 / \gamma^2` (`\eqref{eq.MSE}`). -/
noncomputable def mseObj (a : ι → ℂ) (σ_sq : ℝ) (η : ι → ℂ) (γ : ℝ) : ℝ :=
  ‖((γ : ℂ))⁻¹ * (∑ i : ι, η i * a i) - ∑ i : ι, a i‖ ^ 2 + σ_sq / γ ^ 2

theorem mseObj_def (a : ι → ℂ) (σ_sq : ℝ) (η : ι → ℂ) (γ : ℝ) :
    mseObj a σ_sq η γ =
      ‖((γ : ℂ))⁻¹ * (∑ i : ι, η i * a i) - ∑ i : ι, a i‖ ^ 2 + σ_sq / γ ^ 2 := by
  unfold mseObj; rfl

/-- Scalar-coefficient MSE `{\rm MSE}(\eta, \gamma) = (\eta / \gamma - 1)^2 |1^T a|^2 +
\sigma^2 / \gamma^2` for real common transmit coefficient `\eta` (`\eqref{eq.prob11}`). -/
noncomputable def mseCommon (a : ι → ℂ) (σ_sq η γ : ℝ) : ℝ :=
  (η / γ - 1) ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq / γ ^ 2

theorem mseCommon_def (a : ι → ℂ) (σ_sq η γ : ℝ) :
    mseCommon a σ_sq η γ = (η / γ - 1) ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq / γ ^ 2 := by
  unfold mseCommon; rfl

/-- Specializing `\eta_i = (\eta : \mathbb{C})` recovers `mseCommon`. -/
theorem mseObj_const_eq_mseCommon (a : ι → ℂ) (σ_sq η γ : ℝ) :
    mseObj a σ_sq (fun _ ↦ (η : ℂ)) γ = mseCommon a σ_sq η γ := by
  rw [mseObj_def, mseCommon_def]
  congr 1
  have hsum : (∑ i : ι, (η : ℂ) * a i) = (η : ℂ) * ∑ i : ι, a i := by
    rw [← Finset.mul_sum]
  have hfactor :
      ((γ : ℂ))⁻¹ * ((η : ℂ) * ∑ i : ι, a i) - ∑ i : ι, a i =
        (((η / γ - 1 : ℝ) : ℂ)) * ∑ i : ι, a i := by
    push_cast
    ring
  rw [hsum, hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Replacing a complex common transmit coefficient `\eta \in \mathbb{C}` with its modulus
`\|\eta\| \ge 0` never increases `{\rm MSE}` for any `\gamma > 0`, justifying `\eta \in \mathbb{R}`
in `({\cal P}1.1)` without loss of optimality. -/
theorem mseCommon_complex_ge_abs (a : ι → ℂ) (σ_sq : ℝ) (η : ℂ) {γ : ℝ} (hγ : 0 < γ) :
    mseCommon a σ_sq ‖η‖ γ ≤ mseObj a σ_sq (fun _ ↦ η) γ := by
  rw [mseCommon_def, mseObj_def]
  gcongr
  have hsum : (∑ i : ι, η * a i) = η * ∑ i : ι, a i := by rw [← Finset.mul_sum]
  have hfactor :
      ((γ : ℂ))⁻¹ * (η * ∑ i : ι, a i) - ∑ i : ι, a i =
        (((γ : ℂ))⁻¹ * η - 1) * ∑ i : ι, a i := by ring
  rw [hsum, hfactor, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs : |‖η‖ / γ - 1| ≤ ‖((γ : ℂ))⁻¹ * η - 1‖ := by
    have h1 : ‖((γ : ℂ))⁻¹ * η‖ = ‖η‖ / γ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le, div_eq_inv_mul]
    have h2 : ‖(1 : ℂ)‖ = 1 := norm_one
    calc
      |‖η‖ / γ - 1| = |‖((γ : ℂ))⁻¹ * η‖ - ‖(1 : ℂ)‖| := by rw [h1, h2]
      _ ≤ ‖((γ : ℂ))⁻¹ * η - 1‖ := abs_norm_sub_norm_le _ _
  calc
    (‖η‖ / γ - 1) ^ 2 = |‖η‖ / γ - 1| ^ 2 := (sq_abs _).symm
    _ ≤ ‖((γ : ℂ))⁻¹ * η - 1‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2

end Objective

/-! ### Section V-B.1: Lemma 3 and Remark 2 (`\gamma^{\mathrm{opt}}(\eta)`) -/

section InnerOpt

variable {ι : Type*} [Fintype ι]

/-- Optimal receive filtering factor `\gamma^{\mathrm{opt}}(\eta) = \eta + \sigma^2 /
(\eta |1^T a|^2)` under given common transmit coefficient `\eta > 0` (`\eqref{eq.opt-gamma}`). -/
noncomputable def optGammaCommon (S_sq σ_sq η : ℝ) : ℝ :=
  η + σ_sq / (η * S_sq)

theorem optGammaCommon_def (S_sq σ_sq η : ℝ) :
    optGammaCommon S_sq σ_sq η = η + σ_sq / (η * S_sq) := by
  unfold optGammaCommon; rfl

theorem optGammaCommon_eq_div {S_sq σ_sq η : ℝ} (hS : S_sq ≠ 0) (hη : η ≠ 0) :
    optGammaCommon S_sq σ_sq η = (η ^ 2 * S_sq + σ_sq) / (η * S_sq) := by
  rw [optGammaCommon_def]
  have hne : η * S_sq ≠ 0 := mul_ne_zero hη hS
  field_simp [hne]

theorem optGammaCommon_pos {S_sq σ_sq η : ℝ} (hS : 0 < S_sq) (hσ : 0 ≤ σ_sq) (hη : 0 < η) :
    0 < optGammaCommon S_sq σ_sq η := by
  rw [optGammaCommon_def]
  have hnonneg : 0 ≤ σ_sq / (η * S_sq) := div_nonneg hσ (mul_pos hη hS).le
  linarith

/-- Quadratic expansion `\eqref{eq.mse-eta-1}` of `{\rm MSE}(\eta, \gamma)` in `t = 1/\gamma`. -/
theorem mseCommon_eq_quadratic_inv (a : ι → ℂ) (σ_sq η γ : ℝ) :
    mseCommon a σ_sq η γ =
      (η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq) * (1 / γ) ^ 2 -
        2 * (η * ‖∑ i : ι, a i‖ ^ 2) * (1 / γ) + ‖∑ i : ι, a i‖ ^ 2 := by
  rw [mseCommon_def]
  ring

/-- Completing-the-square identity `\eqref{eq.mse-t}` in Appendix A for `t = 1/\gamma`. -/
theorem mseCommon_complete_square {a : ι → ℂ} {σ_sq η : ℝ} (hσ : 0 ≤ σ_sq) (hη : 0 < η)
    (ha : ∑ i : ι, a i ≠ 0) (γ : ℝ) :
    mseCommon a σ_sq η γ =
      (η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq) *
          (1 / γ - 1 / optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) ^ 2 +
        (‖∑ i : ι, a i‖ ^ 2 -
          (η ^ 2 * ‖∑ i : ι, a i‖ ^ 4) / (η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq)) := by
  have hS : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hA : 0 < η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq := by positivity
  rw [mseCommon_eq_quadratic_inv, optGammaCommon_eq_div hS.ne' hη.ne']
  have hB : 1 / ((η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq) / (η * ‖∑ i : ι, a i‖ ^ 2)) =
      (η * ‖∑ i : ι, a i‖ ^ 2) / (η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq) := by
    field_simp [hA.ne', hS.ne', hη.ne']
  rw [hB]
  set S2 := ‖∑ i : ι, a i‖ ^ 2
  set t := 1 / γ
  have hS4 : ‖∑ i : ι, a i‖ ^ 4 = S2 ^ 2 := by
    dsimp only [S2]
    ring
  rw [hS4]
  field_simp [hA.ne']
  ring

/-- Lemma 3: for any feasible `\eta > 0` (with `\sum_i a_i \neq 0`
and `\sigma^2 \ge 0`), `\gamma^{\mathrm{opt}}(\eta)` globally minimizes `{\rm MSE}(\eta, \gamma)`
over all `\gamma > 0`. -/
theorem optGammaCommon_isMinOn {a : ι → ℂ} {σ_sq η : ℝ} (hσ : 0 ≤ σ_sq) (hη : 0 < η)
    (ha : ∑ i : ι, a i ≠ 0) :
    IsMinOn (mseCommon a σ_sq η) (Set.Ioi 0)
      (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) := by
  intro γ _
  simp only [Set.mem_ofPred_eq]
  rw [mseCommon_complete_square hσ hη ha γ,
    mseCommon_complete_square hσ hη ha (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    le_add_iff_nonneg_left]
  have hA : 0 ≤ η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq := by positivity
  exact mul_nonneg hA (sq_nonneg _)

/-- Strict uniqueness of `\gamma^{\mathrm{opt}}(\eta)` in Lemma 3. -/
theorem optGammaCommon_strictMinOn {a : ι → ℂ} {σ_sq η γ : ℝ} (hσ : 0 ≤ σ_sq) (hη : 0 < η)
    (ha : ∑ i : ι, a i ≠ 0)
    (hne : γ ≠ optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) :
    mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) <
      mseCommon a σ_sq η γ := by
  rw [mseCommon_complete_square hσ hη ha γ,
    mseCommon_complete_square hσ hη ha (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    lt_add_iff_pos_left]
  have hA : 0 < η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq := by positivity
  have hdiff : 1 / γ - 1 / optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η ≠ 0 := by
    intro h0
    apply hne
    have hinv : 1 / γ = 1 / optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η := sub_eq_zero.mp h0
    simp only [one_div, inv_inj] at hinv
    exact hinv
  exact mul_pos hA (sq_pos_of_ne_zero hdiff)

/-- Remark 2 (Finite-SNR bias): when `\sigma^2 > 0`, `S^2 > 0`, and `\eta > 0`, the effective
signal scaling satisfies `0 < \eta / \gamma^{\mathrm{opt}}(\eta) < 1`. -/
theorem eta_div_optGammaCommon_lt_one {S_sq σ_sq η : ℝ} (hS : 0 < S_sq) (hσ : 0 < σ_sq)
    (hη : 0 < η) :
    0 < η / optGammaCommon S_sq σ_sq η ∧ η / optGammaCommon S_sq σ_sq η < 1 := by
  have hopt_pos := optGammaCommon_pos hS hσ.le hη
  refine ⟨div_pos hη hopt_pos, ?_⟩
  rw [div_lt_one hopt_pos, optGammaCommon_def]
  have hterm : 0 < σ_sq / (η * S_sq) := div_pos hσ (mul_pos hη hS)
  linarith

/-- Remark 2 (Asymptotic unbiasedness): as `\eta \to \infty`, the ratio
`\eta / \gamma^{\mathrm{opt}}(\eta)` converges to `1`. -/
theorem tendsto_eta_div_optGammaCommon {S_sq σ_sq : ℝ} (hS : 0 < S_sq) :
    Filter.Tendsto (fun η ↦ η / optGammaCommon S_sq σ_sq η) Filter.atTop (nhds 1) := by
  have h_eq : ∀ᶠ η in Filter.atTop,
      η / optGammaCommon S_sq σ_sq η = (1 + (σ_sq / S_sq) * (η ^ 2)⁻¹)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with η hη
    rw [optGammaCommon_def]
    have hne : η ≠ 0 := hη.ne'
    have hSne : S_sq ≠ 0 := hS.ne'
    field_simp [hne, hSne]
  rw [Filter.tendsto_congr' h_eq]
  have hsq : Filter.Tendsto (fun η : ℝ ↦ (η ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).inv_tendsto_atTop
  have hinv : Filter.Tendsto (fun η : ℝ ↦ (σ_sq / S_sq) * (η ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hsq.const_mul (σ_sq / S_sq)
  have hden :
      Filter.Tendsto (fun η : ℝ ↦ 1 + (σ_sq / S_sq) * (η ^ 2)⁻¹) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using hinv.const_add 1
  simpa only [inv_one] using hden.inv₀ one_ne_zero

end InnerOpt

/-! ### Section V-B.2 & V-C: Propositions 1 & 2 and MSE Comparison -/

section OuterOpt

variable {ι : Type*} [Fintype ι]

/-- Equation `\eqref{eq.mse-eta}`: substituting `\gamma^{\mathrm{opt}}(\eta)` yields
`{\rm MSE}(\eta, \gamma^{\mathrm{opt}}(\eta)) = \sigma^2 / (\eta^2 + \sigma^2 / |1^T a|^2)`. -/
theorem mseCommon_optGammaCommon_eq {a : ι → ℂ} {σ_sq η : ℝ} (hσ : 0 ≤ σ_sq) (hη : 0 < η)
    (ha : ∑ i : ι, a i ≠ 0) :
    mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) =
      σ_sq / (η ^ 2 + σ_sq / ‖∑ i : ι, a i‖ ^ 2) := by
  have hS : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [mseCommon_complete_square hσ hη ha (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  have hA : η ^ 2 * ‖∑ i : ι, a i‖ ^ 2 + σ_sq ≠ 0 := by positivity
  have hD : η ^ 2 + σ_sq / ‖∑ i : ι, a i‖ ^ 2 ≠ 0 := by positivity
  set S2 := ‖∑ i : ι, a i‖ ^ 2
  have hS4 : ‖∑ i : ι, a i‖ ^ 4 = S2 ^ 2 := by
    dsimp only [S2]
    ring
  rw [hS4]
  field_simp [hA, hD, hS.ne']
  ring

/-- On `\eta > 0` with `\sigma^2 > 0` and `\sum_i a_i \neq 0`, the concentrated objective
`\eta \mapsto {\rm MSE}(\eta, \gamma^{\mathrm{opt}}(\eta))` is strictly antitone. -/
theorem mseCommon_optGammaCommon_strictAntiOn {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) :
    StrictAntiOn (fun η ↦ mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η))
      (Set.Ioi 0) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  dsimp only
  rw [mseCommon_optGammaCommon_eq hσ.le hη₁ ha, mseCommon_optGammaCommon_eq hσ.le hη₂ ha]
  have hS : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hden1 : 0 < η₁ ^ 2 + σ_sq / ‖∑ i : ι, a i‖ ^ 2 := by positivity
  have hη₁_le : 0 ≤ η₁ := le_of_lt hη₁
  refine div_lt_div_of_pos_left hσ hden1 ?_
  gcongr

/-- Minimal power-gain-to-signal ratio `P_{\min} = \min_{i} B_i` (`\eqref{eq.mse-biased-opt}`). -/
noncomputable def pMin [Nonempty ι] (B : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty B

theorem pMin_pos [Nonempty ι] {B : ι → ℝ} (hB : ∀ i, 0 < B i) : 0 < pMin B := by
  unfold pMin
  rw [Finset.lt_inf'_iff]
  intro i _
  exact hB i

theorem pMin_le [Nonempty ι] (B : ι → ℝ) (i : ι) : pMin B ≤ B i := by
  unfold pMin
  exact Finset.inf'_le B (Finset.mem_univ i)

/-- Optimal common transmit coefficient `\eta^{\mathrm{opt}} = \min_i \sqrt{B_i} = \sqrt{P_{\min}}`
(`Proposition 1`). -/
noncomputable def optEtaCommon [Nonempty ι] (B : ι → ℝ) : ℝ :=
  Real.sqrt (pMin B)

theorem optEtaCommon_pos [Nonempty ι] {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    0 < optEtaCommon B := by
  unfold optEtaCommon
  exact Real.sqrt_pos.mpr (pMin_pos hB)

theorem optEtaCommon_sq_eq_pMin [Nonempty ι] {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    (optEtaCommon B) ^ 2 = pMin B := by
  unfold optEtaCommon
  exact Real.sq_sqrt (pMin_pos hB).le

theorem optEtaCommon_feasible [Nonempty ι] {B : ι → ℝ} (hB : ∀ i, 0 < B i) (i : ι) :
    (optEtaCommon B) ^ 2 ≤ B i := by
  rw [optEtaCommon_sq_eq_pMin hB]
  exact pMin_le B i

/-- Proposition 1: `\eta^{\mathrm{opt}}` minimizes
`{\rm MSE}(\eta, \gamma^{\mathrm{opt}}(\eta))` over all `\eta > 0` satisfying
`\eta^2 \le B_i` for all `i`. -/
theorem optEtaCommon_isMinOn [Nonempty ι] {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    IsMinOn (fun η ↦ mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η))
      {η : ℝ | 0 < η ∧ ∀ i, η ^ 2 ≤ B i} (optEtaCommon B) := by
  intro η ⟨hη_pos, hη_feas⟩
  simp only [Set.mem_ofPred_eq]
  have hopt_pos := optEtaCommon_pos hB
  have hle_opt : η ≤ optEtaCommon B := by
    have hsq : η ^ 2 ≤ pMin B := by
      unfold pMin
      rw [Finset.le_inf'_iff]
      intro i _
      exact hη_feas i
    unfold optEtaCommon
    rw [Real.le_sqrt hη_pos.le (pMin_pos hB).le]
    exact hsq
  by_cases hσ0 : σ_sq = 0
  · rw [mseCommon_optGammaCommon_eq hσ hopt_pos ha, mseCommon_optGammaCommon_eq hσ hη_pos ha,
      hσ0]
    simp
  · have hσ_pos : 0 < σ_sq := lt_of_le_of_ne hσ (Ne.symm hσ0)
    exact (mseCommon_optGammaCommon_strictAntiOn hσ_pos ha).antitoneOn hη_pos hopt_pos hle_opt

/-- Optimal joint receive filtering factor `\gamma^{\mathrm{opt}} =
\gamma^{\mathrm{opt}}(\eta^{\mathrm{opt}})` (`Proposition 2`). -/
noncomputable def optGammaJointCommon [Nonempty ι] (S_sq σ_sq : ℝ) (B : ι → ℝ) : ℝ :=
  optGammaCommon S_sq σ_sq (optEtaCommon B)

theorem optGammaJointCommon_pos [Nonempty ι] {S_sq σ_sq : ℝ} (hS : 0 < S_sq) (hσ : 0 ≤ σ_sq)
    {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    0 < optGammaJointCommon S_sq σ_sq B := by
  unfold optGammaJointCommon
  exact optGammaCommon_pos hS hσ (optEtaCommon_pos hB)

/-- Propositions 1 & 2:
`(\eta^{\mathrm{opt}}, \gamma^{\mathrm{opt}})` is a global minimizer of `{\rm MSE}(\eta, \gamma)`
over all feasible pairs `(\eta, \gamma) \in \mathbb{R}_{>0} \times \mathbb{R}_{>0}` of
problem `({\cal P}1.1)`. -/
theorem optJointCommon_isMinOn [Nonempty ι] {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    IsMinOn (fun p : ℝ × ℝ ↦ mseCommon a σ_sq p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ ∀ i, p.1 ^ 2 ≤ B i}
      (optEtaCommon B, optGammaJointCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq B) := by
  intro ⟨η, γ⟩ ⟨hη_pos, hγ_pos, hη_feas⟩
  simp only [Set.mem_ofPred_eq, optGammaJointCommon]
  have h1 : mseCommon a σ_sq (optEtaCommon B)
      (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq (optEtaCommon B)) ≤
      mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) :=
    optEtaCommon_isMinOn hσ ha hB ⟨hη_pos, hη_feas⟩
  have h2 : mseCommon a σ_sq η (optGammaCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq η) ≤
      mseCommon a σ_sq η γ :=
    optGammaCommon_isMinOn hσ hη_pos ha hγ_pos
  exact h1.trans h2

/-! ### Section V-C: MSE Performance Comparison vs Unbiased Aggregation -/

/-- Equation `\eqref{eq.mse-biased-opt}`: optimal MSE achieved by `(\eta^{\mathrm{opt}},
\gamma^{\mathrm{opt}})` expressed in terms of `P_{\min}`. -/
theorem mseCommon_opt_eq_pMin [Nonempty ι] {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    mseCommon a σ_sq (optEtaCommon B) (optGammaJointCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq B) =
      σ_sq / (pMin B + σ_sq / ‖∑ i : ι, a i‖ ^ 2) := by
  unfold optGammaJointCommon
  rw [mseCommon_optGammaCommon_eq hσ (optEtaCommon_pos hB) ha, optEtaCommon_sq_eq_pMin hB]

/-- Equation `\eqref{eq.mse-unbiased}`: for the unbiased design `\gamma = \eta`,
`{\rm MSE}(\eta, \eta) = \sigma^2 / \eta^2` is minimized at `\eta_{\mathrm{unbiased}} =
\gamma_{\mathrm{unbiased}} = \sqrt{P_{\min}}` with minimum value `\sigma^2 / P_{\min}`. -/
theorem mseUnbiased_isMinOn [Nonempty ι] (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    IsMinOn (fun η ↦ mseCommon a σ_sq η η)
      {η : ℝ | 0 < η ∧ ∀ i, η ^ 2 ≤ B i} (optEtaCommon B) ∧
      mseCommon a σ_sq (optEtaCommon B) (optEtaCommon B) = σ_sq / pMin B := by
  have hopt_pos := optEtaCommon_pos hB
  refine ⟨fun η ⟨hη_pos, hη_feas⟩ ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [mseCommon_def, mseCommon_def, div_self hopt_pos.ne', div_self hη_pos.ne']
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    have hsq : η ^ 2 ≤ (optEtaCommon B) ^ 2 := by
      rw [optEtaCommon_sq_eq_pMin hB]
      unfold pMin
      rw [Finset.le_inf'_iff]
      intro i _
      exact hη_feas i
    exact div_le_div_of_nonneg_left hσ (sq_pos_of_pos hη_pos) hsq
  · rw [mseCommon_def, div_self hopt_pos.ne', optEtaCommon_sq_eq_pMin hB]
    simp

/-- Equation `\eqref{eq.comp}` (second line): `\gamma^{\mathrm{opt}} > \gamma_{\mathrm{unbiased}}`
whenever `\sigma^2 > 0` and `\sum_i a_i \neq 0`. -/
theorem optGammaJointCommon_gt_unbiased [Nonempty ι] {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    optEtaCommon B < optGammaJointCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq B := by
  unfold optGammaJointCommon
  rw [optGammaCommon_def]
  have hS : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hterm : 0 < σ_sq / (optEtaCommon B * ‖∑ i : ι, a i‖ ^ 2) :=
    div_pos hσ (mul_pos (optEtaCommon_pos hB) hS)
  linarith

/-- Section V-C strict MSE advantage: the proposed biased joint transceiver design achieves
strictly lower MSE than the unbiased scheme whenever `\sigma^2 > 0` and `\sum_i a_i \neq 0`. -/
theorem mseCommon_opt_lt_unbiased [Nonempty ι] {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {B : ι → ℝ} (hB : ∀ i, 0 < B i) :
    mseCommon a σ_sq (optEtaCommon B) (optGammaJointCommon (‖∑ i : ι, a i‖ ^ 2) σ_sq B) <
      mseCommon a σ_sq (optEtaCommon B) (optEtaCommon B) := by
  rw [mseCommon_opt_eq_pMin hσ.le ha hB, (mseUnbiased_isMinOn a hσ.le hB).2]
  have hS : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hp : 0 < pMin B := pMin_pos hB
  refine div_lt_div_of_pos_left hσ hp ?_
  linarith [div_pos hσ hS]

end OuterOpt

end Papers.arxiv_2105_00471
