module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Probability.GaussianConvolution.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2110_10796.CharFunction

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Limiting Probability Density and Super-Exponential Decay (Proposition 3 (II))

Constructs $\mathcal{P}_1(x) = \widehat{\Phi}_1(x)$ from Section 4 of `arXiv:2110.10796v1` and
proves Proposition 3 (II) (``, ``–``):
real-valuedness, $C^\infty$ smoothness, Fourier derivative formula, super-exponential decay with
rate $\rho = \pi / (5 C_1)$, polynomial-growth integrability, and Fourier inversion.

## Main declarations

* `Papers.arxiv_2110_10796.limitingDensity`, `Papers.arxiv_2110_10796.limitingDensityRho`,
  `Papers.arxiv_2110_10796.limitingDensityRho_pos`: $\mathcal{P}_1(x)$ and
  $\rho = \pi / (5 C_1) > 0$.
* `Papers.arxiv_2110_10796.integrable_pow_mul_limitingCharFun_shift`,
  `Papers.arxiv_2110_10796.integrable_pow_mul_limitingCharFun`,
  `Papers.arxiv_2110_10796.integrable_limitingCharFun`: horizontal strip integrability of
  $(\sigma + i\tau)^j \Phi_1(\sigma + i\tau)$.
* `Papers.arxiv_2110_10796.ofReal_limitingDensity_eq_fourier`,
  `Papers.arxiv_2110_10796.contDiff_limitingDensity`,
  `Papers.arxiv_2110_10796.ofReal_iteratedDeriv_limitingDensity`: real-valuedness, smoothness,
  and Fourier derivative identity.
* `Papers.arxiv_2110_10796.exists_iteratedDeriv_limitingDensity_decay`: super-exponential decay
  $|\mathcal{P}_1^{(j)}(x)| \le \exp(-\frac{\pi}{2} |x| \exp(\rho |x|))$.
* `Papers.arxiv_2110_10796.integrable_pow_mul_limitingDensity`,
  `Papers.arxiv_2110_10796.integrable_limitingDensity`,
  `Papers.arxiv_2110_10796.integrable_polyGrowth_mul_limitingDensity`,
  `Papers.arxiv_2110_10796.limitingCharFun_eq_fourierInv_limitingDensity`:
  moment/polynomial-growth integrability and Fourier inversion.

## Source correspondence

Formalizes Proposition 3 (II) (``, ``–``,
`main.tex` lines 224–235, 1104–1112, 1327–1480) of `main.tex`
(`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10796

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

/-! ### 1. Limiting Density and Decay Constant -/

/-- Limiting probability density $\mathcal{P}_1(x) = \mathrm{Re}(\widehat{\Phi}_1(x))$
(``). -/
noncomputable def limitingDensity (x : ℝ) : ℝ :=
  (𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) x).re

/-- Definitional unfolding of `limitingDensity`. -/
theorem limitingDensity_def (x : ℝ) :
    limitingDensity x = (𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) x).re := by rfl

/-- Super-exponential decay rate $\rho = \pi / (5 C_1)$ (``). -/
noncomputable def limitingDensityRho : ℝ := Real.pi / (5 * charFunDecayConst)

/-- Definitional unfolding of `limitingDensityRho`. -/
theorem limitingDensityRho_def :
    limitingDensityRho = Real.pi / (5 * charFunDecayConst) := by rfl

/-- Positivity $\rho > 0$ (``, ``). -/
theorem limitingDensityRho_pos : 0 < limitingDensityRho := by
  have hC1 : 0 < charFunDecayConst := zero_lt_one.trans one_lt_charFunDecayConst
  rw [limitingDensityRho_def]; positivity

/-! ### 2. Horizontal Strip Decay and Integrability -/

private lemma wigertExponent_ge_three_fourths {x : ℝ}
    (hx : Real.exp (Real.exp (4 * wigertThetaConst + 4)) ≤ x) :
    3 / 4 ≤ wigertExponent x ∧ wigertExponent x < 1 := by
  have hc := wigertThetaConst_pos
  have hlog : Real.exp (4 * wigertThetaConst + 4) ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx)
  have hll : 4 * wigertThetaConst + 4 ≤ Real.log (Real.log x) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlog)
  have hll_pos : 0 < Real.log (Real.log x) := by linarith only [hc, hll]
  have hdiv_le : wigertThetaConst / Real.log (Real.log x) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hll_pos zero_lt_four]; linarith only [hc, hll]
  rw [wigertExponent_def]
  exact ⟨by linarith only [hdiv_le], by linarith only [div_pos hc hll_pos]⟩

private lemma rpow_neg_four_thirds_le_wigert {x B : ℝ}
    (hx : Real.exp (Real.exp (4 * wigertThetaConst + 4)) ≤ x) (hx_gt1 : 1 < x) (hxB : x ≤ B) :
    B ^ (-(4 / 3 : ℝ)) ≤ x ^ (-(1 / wigertExponent x)) := by
  obtain ⟨hθ_lo, _⟩ := wigertExponent_ge_three_fourths hx
  exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx_gt1) hxB (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
      (neg_le_neg_iff.mpr ((div_le_iff₀ (by linarith only [hθ_lo])).mpr
        (by linarith only [hθ_lo]))))

private lemma integrable_of_bound_inv_one_add_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf_cont : Continuous f)
    (hbd : ∃ M C₀ : ℝ, 1 ≤ M ∧ 0 ≤ C₀ ∧ ∀ σ : ℝ, M ≤ |σ| → ‖f σ‖ ≤ C₀ * (1 + σ ^ 2)⁻¹) :
    Integrable f := by
  obtain ⟨M, C₀, _, hC₀_nn, hM_bd⟩ := hbd
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  let C : ℝ := max (max B 0 * (1 + M ^ 2)) C₀
  refine (integrable_inv_one_add_sq.const_mul C).mono' hf_cont.aestronglyMeasurable
    (Eventually.of_forall fun σ ↦ ?_)
  by_cases hσ : |σ| ≤ M
  · have hsq : 1 + σ ^ 2 ≤ 1 + M ^ 2 := by
      rw [← sq_abs σ]; linarith only [pow_le_pow_left₀ (abs_nonneg σ) hσ 2]
    calc ‖f σ‖ ≤ max B 0 := (hB σ (abs_le.mp hσ)).trans (le_max_left _ _)
      _ = max B 0 * (1 + M ^ 2) * (1 + M ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ C * (1 + M ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C * (1 + σ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq)
          (hC₀_nn.trans (le_max_right _ _))
  · exact (hM_bd σ (not_le.mp hσ).le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma inv_sq_le_two_inv_one_add_sq {x : ℝ} (hx : 1 ≤ |x|) :
    (|x| ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs x]; exact one_le_pow₀ hx
  calc (|x| ^ 2)⁻¹ = 2 * (2 * x ^ 2)⁻¹ := by rw [sq_abs, mul_inv]; ring
    _ ≤ 2 * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith only [hx2])) zero_le_two

private lemma norm_pow_mul_limitingCharFun_le_inv_one_add_sq (T₀ : ℝ) (j : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ σ y : ℝ, M ≤ |σ| → |y| ≤ T₀ →
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ j *
          limitingCharFun ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (1 + σ ^ 2)⁻¹ := by
  obtain ⟨R₀, hR₀_gt, hR₀_bd⟩ := exists_norm_limitingCharFun_le
  let C₁ : ℝ := charFunDecayConst
  have hC1_gt : 1 < C₁ := one_lt_charFunDecayConst
  have hC1_pos : 0 < C₁ := zero_lt_one.trans hC1_gt
  let T₀' : ℝ := max T₀ 0; let R₁ : ℝ := Real.exp (Real.exp (4 * wigertThetaConst + 4))
  let c₀ : ℝ := (Real.pi ^ 2 / 4) * C₁⁻¹ * (2 : ℝ) ^ (-(4 / 3 : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let K : ℝ := max 1 ((C₁ * T₀' + (j : ℝ) + 3) / c₀)
  let M : ℝ := max 2 (max R₀ (max R₁ (max (2 * C₁ * T₀' + 2) (K ^ 2))))
  refine ⟨M, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), fun σ y hσ hy ↦ ?_⟩
  have ⟨hσ_2, hσ_R0, hσ_R1, hσ_T, hσ_K⟩ :
      2 ≤ |σ| ∧ R₀ ≤ |σ| ∧ R₁ ≤ |σ| ∧ 2 * C₁ * T₀' + 2 ≤ |σ| ∧ K ^ 2 ≤ |σ| := by
    simpa [M, max_le_iff] using hσ
  have hy' : |y| ≤ T₀' := hy.trans (le_max_left _ _)
  let α : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hα_re : α.re = σ := by simp [α]
  have hα_im : α.im = y := by simp [α]
  have hσ_le_α : |σ| ≤ ‖α‖ := by simpa [hα_re] using Complex.abs_re_le_norm α
  have hα_R0 : R₀ ≤ ‖α‖ := hσ_R0.trans hσ_le_α
  have hα_ge2 : 2 ≤ ‖α‖ := hσ_2.trans hσ_le_α
  have hα_pos : 0 < ‖α‖ := by linarith only [hα_ge2]
  have hα_sq : ‖α‖ ^ 2 = σ ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hα_re, hα_im]; ring
  have h2C1T_le_σ : 2 * C₁ * |y| ≤ |σ| :=
    (mul_le_mul_of_nonneg_left hy' (by positivity)).trans (by linarith only [hσ_T])
  have hα_le_2σ : ‖α‖ ≤ 2 * |σ| := by
    have hy_le : |y| ≤ |σ| :=
      (le_mul_of_one_le_left (abs_nonneg y) (by linarith only [hC1_gt])).trans h2C1T_le_σ
    have hy2 : y ^ 2 ≤ σ ^ 2 := by
      rw [← sq_abs y, ← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
    have h4 : (2 * |σ|) ^ 2 = 4 * σ ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    exact (abs_le_of_sq_le_sq' (by rw [hα_sq, h4]; linarith only [hy2, sq_nonneg σ])
      (by positivity)).2
  have hquad : (1 / 2 : ℝ) * C₁⁻¹ * σ ^ 2 ≤ C₁⁻¹ * σ ^ 2 - C₁ * y ^ 2 := by
    have hsq : 4 * C₁ ^ 2 * y ^ 2 ≤ σ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) h2C1T_le_σ 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hinv : C₁ * y ^ 2 ≤ (1 / 4 : ℝ) * C₁⁻¹ * σ ^ 2 :=
      ((div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 4 * C₁)).trans_eq'
        (by field_simp [hC1_pos.ne'])).trans_eq (by ring)
    linarith only [hinv, mul_nonneg (inv_nonneg.mpr hC1_pos.le) (sq_nonneg σ)]
  have hrpow_ge : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * |σ| ^ (-(4 / 3 : ℝ)) ≤
      ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) := by
    rw [← Real.mul_rpow zero_le_two (abs_nonneg σ)]
    exact rpow_neg_four_thirds_le_wigert (hσ_R1.trans hσ_le_α) (by linarith only [hα_ge2]) hα_le_2σ
  have hσ_rpow_ge : |σ| ^ (2 / 3 : ℝ) ≤
      σ ^ 2 * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) / (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc |σ| ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(4 / 3 : ℝ))
      _ = (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (|σ| ^ (2 : ℝ) * |σ| ^ (-(4 / 3 : ℝ))) := by
          rw [← Real.rpow_add (by linarith only [hσ_2])]; norm_num; ring
      _ = σ ^ 2 * ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * |σ| ^ (-(4 / 3 : ℝ))) := by
          rw [Real.rpow_two, sq_abs]; ring
      _ ≤ σ ^ 2 * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) :=
          mul_le_mul_of_nonneg_left hrpow_ge (sq_nonneg σ)
  have hσ23_ge : K ≤ |σ| ^ (2 / 3 : ℝ) :=
    (Real.rpow_one K).symm.trans_le ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
      (by norm_num : (1 : ℝ) ≤ 4 / 3)).trans ((by
        rw [← Real.rpow_natCast K 2, ← Real.rpow_mul (by positivity)]; norm_num :
        K ^ (4 / 3 : ℝ) = (K ^ 2) ^ (2 / 3 : ℝ)).trans_le
        (Real.rpow_le_rpow (by positivity) hσ_K (by norm_num))))
  have hc₀_ge : C₁ * |y| + (j : ℝ) + 3 ≤ c₀ * |σ| ^ (2 / 3 : ℝ) := by
    have h1 : C₁ * T₀' + (j : ℝ) + 3 ≤ c₀ * |σ| ^ (2 / 3 : ℝ) :=
      ((div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hσ23_ge)).trans_eq (mul_comm _ _)
    linarith only [h1, mul_le_mul_of_nonneg_left hy' hC1_pos.le]
  have hlogα_gt1 : 1 < Real.log ‖α‖ := by
    have hR0_gt_e : Real.exp 1 < R₀ :=
      (Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1)).trans hR₀_gt
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (hR0_gt_e.trans_le hα_R0)
  have hmain_bound : -(Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
        ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ + C₁ * |α.im| * Real.log ‖α‖ ≤
      -((j : ℝ) + 2) * Real.log ‖α‖ - Real.log 2 := by
    have h0 : c₀ * |σ| ^ (2 / 3 : ℝ) ≤
        (Real.pi ^ 2 / 2) * ((1 / 2 : ℝ) * C₁⁻¹ * σ ^ 2) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) :=
      (mul_le_mul_of_nonneg_left hσ_rpow_ge (by dsimp [c₀]; positivity)).trans_eq (by
        have h2nz : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≠ 0 := by positivity
        dsimp only [c₀]; field_simp [h2nz]; ring)
    have hterm1 : c₀ * |σ| ^ (2 / 3 : ℝ) ≤
        (Real.pi ^ 2 / 2) * (C₁⁻¹ * σ ^ 2 - C₁ * y ^ 2) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) :=
      h0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquad (by positivity)) (Real.rpow_nonneg hα_pos.le _))
    rw [hα_re, hα_im]
    linarith only [mul_le_mul_of_nonneg_right (hc₀_ge.trans hterm1) (by linarith only [hlogα_gt1]),
      hlogα_gt1, Real.log_le_log zero_lt_two hα_ge2]
  calc ‖α ^ j * limitingCharFun α‖ = ‖α ^ j‖ * ‖limitingCharFun α‖ := norm_mul _ _
    _ ≤ Real.exp ((j : ℝ) * Real.log ‖α‖) *
          Real.exp (-((j : ℝ) + 2) * Real.log ‖α‖ - Real.log 2) := by
        rw [norm_pow, ← Real.rpow_natCast ‖α‖ j, Real.rpow_def_of_pos hα_pos,
          mul_comm (Real.log ‖α‖)]
        exact mul_le_mul_of_nonneg_left
          ((hR₀_bd α hα_R0).trans (Real.exp_le_exp.mpr hmain_bound)) (Real.exp_pos _).le
    _ = (2 * ‖α‖ ^ 2)⁻¹ := by
        rw [← Real.exp_add, show (j : ℝ) * Real.log ‖α‖ + (-((j : ℝ) + 2) * Real.log ‖α‖ -
          Real.log 2) = -(Real.log ‖α‖ * 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add,
          Real.exp_mul, Real.exp_log hα_pos, Real.rpow_two, Real.exp_log zero_lt_two, mul_comm]
    _ ≤ (1 + σ ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have hσ2 : 1 ≤ σ ^ 2 := by rw [← sq_abs σ]; exact one_le_pow₀ (by linarith only [hσ_2])
        rw [hα_sq]; linarith only [hσ2, sq_nonneg y]

/-- Horizontal strip integrability of $(\sigma + i\tau)^j \Phi_1(\sigma + i\tau)$ for every
$\tau \in \mathbb{R}$ and $j \in \mathbb{N}$. -/
theorem integrable_pow_mul_limitingCharFun_shift (τ : ℝ) (j : ℕ) :
    Integrable fun σ : ℝ ↦
      ((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
  have hlin : Continuous fun σ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I :=
    Complex.continuous_ofReal.add continuous_const
  obtain ⟨M, hM1, hM_bd⟩ := norm_pow_mul_limitingCharFun_le_inv_one_add_sq |τ| j
  exact integrable_of_bound_inv_one_add_sq
    ((hlin.pow j).mul (differentiable_limitingCharFun.continuous.comp hlin))
    ⟨M, 1, hM1, zero_le_one, fun σ hσ ↦ (hM_bd σ τ hσ le_rfl).trans_eq (one_mul _).symm⟩

/-- Integrability of $\sigma \mapsto \sigma^j \Phi_1(\sigma)$ on $\mathbb{R}$. -/
theorem integrable_pow_mul_limitingCharFun (j : ℕ) :
    Integrable fun σ : ℝ ↦ (σ : ℂ) ^ j * limitingCharFun (σ : ℂ) := by
  simpa using integrable_pow_mul_limitingCharFun_shift 0 j

/-- Integrability of $\Phi_1$ on $\mathbb{R}$. -/
theorem integrable_limitingCharFun : Integrable fun σ : ℝ ↦ limitingCharFun (σ : ℂ) := by
  simpa using integrable_pow_mul_limitingCharFun 0

/-! ### 3. Real-Valuedness, Smoothness, and Derivative Formula (``) -/

/-- Real-valuedness of $\widehat{\Phi}_1(x)$ (``):
$(\mathcal{P}_1(x) : \mathbb{C}) = \widehat{\Phi}_1(x)$. -/
theorem ofReal_limitingDensity_eq_fourier (x : ℝ) :
    (limitingDensity x : ℂ) = 𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) x := by
  let g : ℝ → ℂ := fun σ ↦
    Complex.exp (((-2 * Real.pi * σ * x : ℝ) : ℂ) * Complex.I) * limitingCharFun (σ : ℂ)
  have hconj_pt : ∀ σ : ℝ, starRingEnd ℂ (g σ) = g (-σ) := fun σ ↦ by
    dsimp only [g]
    rw [map_mul, ← limitingCharFun_neg_ofReal σ, ← Complex.exp_conj, Complex.ofReal_neg]
    congr 2; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hconj : starRingEnd ℂ (∫ σ : ℝ, g σ) = ∫ σ : ℝ, g σ :=
    calc starRingEnd ℂ (∫ σ : ℝ, g σ) = ∫ σ : ℝ, starRingEnd ℂ (g σ) := integral_conj.symm
      _ = ∫ σ : ℝ, g ((-1 : ℝ) * σ) := integral_congr_ae (Eventually.of_forall fun σ ↦ by
          simpa using hconj_pt σ)
      _ = ∫ σ : ℝ, g σ := by rw [Measure.integral_comp_mul_left g (-1)]; norm_num
  have him : (𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) x).im = 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have := congrArg Complex.im hconj; simp only [Complex.conj_im] at this
    change (∫ σ : ℝ, g σ).im = 0; linarith only [this]
  rw [limitingDensity_def]; exact Complex.ext rfl him.symm

/-- Smoothness $\mathcal{P}_1 \in C^\infty(\mathbb{R})$ (Proposition 3 (II)). -/
theorem contDiff_limitingDensity : ContDiff ℝ ∞ limitingDensity :=
  Complex.reCLM.contDiff.comp (Real.contDiff_fourier fun n _ ↦ by
    simpa [norm_mul, norm_pow, Complex.norm_real] using (integrable_pow_mul_limitingCharFun n).norm)

private lemma ofReal_iteratedDeriv_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    ((iteratedDeriv j f x : ℝ) : ℂ) = iteratedDeriv j (fun t : ℝ ↦ (f t : ℂ)) x := by
  induction j generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show (iteratedDeriv n fun t : ℝ ↦ (f t : ℂ)) =
      fun t : ℝ ↦ ((iteratedDeriv n f t : ℝ) : ℂ) from funext fun t ↦ (ih t).symm]
    have hdiff := (hf.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableAt (x := x)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv.symm

/-- Fourier integral formula for the $j$-th derivative $\mathcal{P}_1^{(j)}(x)$
(``). -/
theorem ofReal_iteratedDeriv_limitingDensity (j : ℕ) (x : ℝ) :
    ((iteratedDeriv j limitingDensity x : ℝ) : ℂ) =
      (-2 * Real.pi * Complex.I) ^ j *
        ∫ σ : ℝ, (σ : ℂ) ^ j * limitingCharFun (σ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ)) := by
  have hfun : (fun t : ℝ ↦ (limitingDensity t : ℂ)) =
      𝓕 (fun σ : ℝ ↦ limitingCharFun (σ : ℂ)) := funext ofReal_limitingDensity_eq_fourier
  rw [ofReal_iteratedDeriv_eq contDiff_limitingDensity j x, hfun]
  rw [Real.iteratedDeriv_fourier (fun n _ ↦ by
      simpa [Complex.real_smul, Complex.ofReal_pow] using integrable_pow_mul_limitingCharFun n)
    (le_refl _), Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_); dsimp only
  rw [show Complex.exp (((-2 * Real.pi * σ * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ)) by congr 1; push_cast; ring,
    mul_pow]; ring

/-! ### 4. Contour Shift and Super-Exponential Decay (``, ``) -/

private lemma integral_pow_mul_limitingCharFun_contour_shift (j : ℕ) (x τ : ℝ) :
    ∫ σ : ℝ, (σ : ℂ) ^ j * limitingCharFun (σ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ)) =
      Complex.exp (2 * Real.pi * (x : ℂ) * (τ : ℂ)) *
        ∫ σ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
          limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ)) := by
  let F : ℂ → ℂ := fun z ↦
    z ^ j * limitingCharFun z * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * z)
  have hF_diff : Differentiable ℂ F :=
    ((differentiable_pow j).mul differentiable_limitingCharFun).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  have hunit (s : ℝ) : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (x : ℂ) * (s : ℂ) =
      ((-2 * Real.pi * x * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hF_real_int : Integrable fun σ : ℝ ↦ F (σ : ℂ) :=
    (integrable_pow_mul_limitingCharFun j).norm.mono'
      (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun σ ↦ by dsimp only [F]; rw [norm_mul, hunit, mul_one])
  have hF_shift_eq (σ : ℝ) : F ((σ : ℂ) + (τ : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * (x : ℂ) * (τ : ℂ)) *
        (((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j * limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ))) := by
    dsimp only [F]
    rw [show Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      Complex.exp (2 * Real.pi * (x : ℂ) * (τ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ)) by
      rw [← Complex.exp_add]; congr 1
      linear_combination -2 * Real.pi * (x : ℂ) * (τ : ℂ) * Complex.I_sq]; ring
  have hF_shift_int : Integrable fun σ : ℝ ↦ F ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
    refine ((integrable_pow_mul_limitingCharFun_shift τ j).norm.const_mul
      (Real.exp (2 * Real.pi * x * τ))).mono' (hF_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun σ ↦ ?_)
    rw [hF_shift_eq, norm_mul, norm_mul, hunit, mul_one, Complex.norm_exp,
      show (2 * Real.pi * (x : ℂ) * (τ : ℂ)).re = 2 * Real.pi * x * τ by simp [Complex.mul_re]]
  have htend_diff : Tendsto (fun R : ℝ ↦
      (∫ σ in (-R)..R, F (σ : ℂ)) - ∫ σ in (-R)..R, F ((σ : ℂ) + (τ : ℂ) * Complex.I))
      atTop (𝓝 ((∫ σ : ℝ, F (σ : ℂ)) - ∫ σ : ℝ, F ((σ : ℂ) + (τ : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hF_real_int tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hF_shift_int tendsto_neg_atTop_atBot tendsto_id)
  obtain ⟨M, hM1, hM_bd⟩ := norm_pow_mul_limitingCharFun_le_inv_one_add_sq |τ| j
  have hdiff_le : ∀ᶠ R : ℝ in atTop,
      ‖(∫ σ in (-R)..R, F (σ : ℂ)) - ∫ σ in (-R)..R, F ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (2 * |τ| * Real.exp (2 * Real.pi * |x| * |τ|)) * (1 + R ^ 2)⁻¹ := by
    filter_upwards [eventually_ge_atTop M] with R hRM
    have hrect := RiemannZeta.rectInt_eq_zero_of_diff (a := -R) (b := R) (c := min 0 τ)
      (d := max 0 τ) (by linarith only [hM1, hRM]) min_le_max hF_diff.differentiableOn
    have hvert_bd (σ₀ : ℝ) (hσ₀ : M ≤ |σ₀|) :
        ‖∫ y in (min 0 τ)..(max 0 τ), F ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (|τ| * Real.exp (2 * Real.pi * |x| * |τ|)) * (1 + σ₀ ^ 2)⁻¹ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        Real.exp (2 * Real.pi * |x| * |τ|) * (1 + σ₀ ^ 2)⁻¹) fun y hy ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le min_le_max] at hy
        have hy_abs : |y| ≤ |τ| := abs_le.mpr
          ⟨(le_min (neg_nonpos.mpr (abs_nonneg τ)) (neg_abs_le τ)).trans hy.1.le,
           hy.2.trans (max_le (abs_nonneg τ) (le_abs_self τ))⟩
        have hF_norm : ‖F ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖ =
            ‖((σ₀ : ℂ) + (y : ℂ) * Complex.I) ^ j *
              limitingCharFun ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖ *
              Real.exp (2 * Real.pi * x * y) := by
          dsimp only [F]; rw [norm_mul, Complex.norm_exp]; congr 2; simp [Complex.mul_re]
        have hexp_le : Real.exp (2 * Real.pi * x * y) ≤ Real.exp (2 * Real.pi * |x| * |τ|) :=
          Real.exp_le_exp.mpr ((by ring : 2 * Real.pi * x * y = 2 * Real.pi * (x * y)).trans_le
            ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul x y))
              (by positivity)).trans ((mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hy_abs (abs_nonneg x)) (by positivity)).trans_eq
                (by ring))))
        rw [hF_norm]; exact (mul_le_mul (hM_bd σ₀ y hσ₀ hy_abs) hexp_le (Real.exp_pos _).le
          (by positivity)).trans_eq (mul_comm _ _)
      · have hlen : |max 0 τ - min 0 τ| = |τ| := by
          rcases le_total 0 τ with hτ | hτ <;> simp [hτ, abs_of_nonneg, abs_of_nonpos]
        rw [hlen]; ring
    have hdiff_eq :
        ‖(∫ σ in (-R)..R, F (σ : ℂ)) - ∫ σ in (-R)..R, F ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ =
        ‖Complex.I * (∫ y in (min 0 τ)..(max 0 τ), F ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (min 0 τ)..(max 0 τ), F (-(R : ℂ) + (y : ℂ) * Complex.I))‖ := by
      rw [RiemannZeta.rectInt_def] at hrect; simp only [Complex.ofReal_neg] at hrect
      rcases le_total 0 τ with hτ | hτ
      · simp only [min_eq_left hτ, max_eq_right hτ, Complex.ofReal_zero, zero_mul, add_zero]
          at hrect ⊢
        rw [show (∫ σ in (-R)..R, F (σ : ℂ)) - ∫ σ in (-R)..R, F ((σ : ℂ) + (τ : ℂ) * Complex.I) =
          -(Complex.I * (∫ y in (0 : ℝ)..τ, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..τ, F (-(R : ℂ) + (y : ℂ) * Complex.I))) by
          linear_combination hrect, norm_neg]
      · simp only [min_eq_right hτ, max_eq_left hτ, Complex.ofReal_zero, zero_mul, add_zero]
          at hrect ⊢
        rw [show (∫ σ in (-R)..R, F (σ : ℂ)) - ∫ σ in (-R)..R, F ((σ : ℂ) + (τ : ℂ) * Complex.I) =
          Complex.I * (∫ y in τ..(0 : ℝ), F ((R : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in τ..(0 : ℝ), F (-(R : ℂ) + (y : ℂ) * Complex.I)) by
          linear_combination -hrect]
    rw [hdiff_eq]
    have h1 := hvert_bd R (hRM.trans (le_abs_self R))
    have h2 := hvert_bd (-R) (by simpa [abs_neg] using hRM.trans (le_abs_self R))
    simp only [Complex.ofReal_neg, neg_sq] at h2
    exact ((norm_sub_le _ _).trans_eq (by simp)).trans ((add_le_add h1 h2).trans_eq (by ring))
  have htend_rhs : Tendsto (fun R : ℝ ↦
      (2 * |τ| * Real.exp (2 * Real.pi * |x| * |τ|)) * (1 + R ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
      (tendsto_pow_atTop two_ne_zero))).const_mul (2 * |τ| * Real.exp (2 * Real.pi * |x| * |τ|))
  have heq : ∫ σ : ℝ, F (σ : ℂ) = ∫ σ : ℝ, F ((σ : ℂ) + (τ : ℂ) * Complex.I) :=
    sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique htend_diff.norm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_le)))
  exact heq.trans (by simp_rw [hF_shift_eq, integral_const_mul])

private lemma strip_quad_eq (τ u : ℝ) :
    let C₁ : ℝ := charFunDecayConst; let α : ℂ := (C₁ * |τ| * u : ℂ) + (τ : ℂ) * Complex.I
    α.re = C₁ * |τ| * u ∧ α.im = τ ∧ |τ| ≤ ‖α‖ ∧
      ‖α‖ ^ 2 = (C₁ * |τ| * u) ^ 2 + |τ| ^ 2 ∧
      C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2 = C₁ * |τ| ^ 2 * (u ^ 2 - 1) := by
  intro C₁ α
  have hC1_pos : 0 < C₁ := zero_lt_one.trans one_lt_charFunDecayConst
  have hre : α.re = C₁ * |τ| * u := by simp [α]
  have him : α.im = τ := by simp [α]
  refine ⟨hre, him, by simpa [him] using Complex.abs_im_le_norm α, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs τ]; ring
  · rw [hre, him, ← sq_abs τ]; field_simp [hC1_pos.ne']

private lemma integrable_outer_integrand (τ : ℝ) (hτ : τ ≠ 0) (j : ℕ) :
    Continuous (fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1)) ^ j *
      ‖limitingCharFun ((charFunDecayConst * |τ| * u : ℂ) + (τ : ℂ) * Complex.I)‖) ∧
    Integrable (fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1)) ^ j *
      ‖limitingCharFun ((charFunDecayConst * |τ| * u : ℂ) + (τ : ℂ) * Complex.I)‖) := by
  let C₁ : ℝ := charFunDecayConst; let T : ℝ := |τ|
  have hC1_pos : 0 < C₁ := zero_lt_one.trans one_lt_charFunDecayConst
  have hT_pos : 0 < T := abs_pos.mpr hτ
  have hcont : Continuous fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1)) ^ j *
      ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ :=
    (((continuous_pow 2).add continuous_const).sqrt.pow j).mul
      (differentiable_limitingCharFun.continuous.comp
        ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)).norm
  refine ⟨hcont, ?_⟩
  have hint_u : Integrable fun u : ℝ ↦
      ‖((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ :=
    ((integrable_pow_mul_limitingCharFun_shift τ j).norm.comp_mul_left'
      (mul_pos hC1_pos hT_pos).ne').congr (Eventually.of_forall fun u ↦ by
        simp only [Complex.ofReal_mul, mul_assoc])
  refine (hint_u.const_mul (T⁻¹ ^ j)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) (norm_nonneg _))]
  have hsq : T ^ 2 * (u ^ 2 + 1) ≤ ‖(C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2 := by
    have hu : T ^ 2 * u ^ 2 ≤ (C₁ * T * u) ^ 2 :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 2)
        one_lt_charFunDecayConst.le)).trans_eq (by dsimp only [C₁]; ring)
    dsimp only [C₁, T]; rw [(strip_quad_eq τ u).2.2.2.1]; linarith only [hu]
  have hrt : Real.sqrt (u ^ 2 + 1) ≤ T⁻¹ * ‖(C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I‖ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT_pos.le, Real.sqrt_sq (norm_nonneg _)] at h1
    exact (by field_simp [hT_pos.ne'] : Real.sqrt (u ^ 2 + 1) =
      T⁻¹ * (T * Real.sqrt (u ^ 2 + 1))).trans_le
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt j)
    (norm_nonneg _)).trans_eq (by rw [mul_pow, norm_mul, norm_pow]; ring)

private lemma rpow_one_sub_inv_wigertExponent_le :
    ∃ T_w : ℝ, Real.exp (Real.exp (4 * wigertThetaConst + 4)) ≤ T_w ∧
      ∀ x : ℝ, T_w ≤ x → x ^ (1 - 1 / wigertExponent x) ≤ 1 / (2 * Real.pi ^ 2) := by
  have hc := wigertThetaConst_pos
  let u₀ : ℝ := max (4 * wigertThetaConst + 4) (10 / wigertThetaConst)
  refine ⟨Real.exp (Real.exp u₀),
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)), fun x hx ↦ ?_⟩
  obtain ⟨hθ_lo, hθ_hi⟩ := wigertExponent_ge_three_fourths
    ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))).trans hx)
  have hθ_pos : 0 < wigertExponent x := by linarith only [hθ_lo]
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlogx_ge : Real.exp u₀ ≤ Real.log x := (Real.log_exp _).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hx)
  let u : ℝ := Real.log (Real.log x)
  have hu_ge : u₀ ≤ u := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogx_ge)
  have hu_pos : 0 < u := by
    linarith only [hc, le_max_left (4 * wigertThetaConst + 4) (10 / wigertThetaConst), hu_ge]
  have hdiv_ge : 5 / wigertThetaConst ≤ Real.log x / u := by
    have hpow := Real.pow_div_factorial_le_exp (x := u) hu_pos.le 2
    rw [Nat.factorial_two, Nat.cast_two, Real.exp_log (by linarith [Real.exp_pos u₀])] at hpow
    rw [le_div_iff₀ hu_pos]
    calc 5 / wigertThetaConst * u = (10 / wigertThetaConst / 2) * u := by ring
      _ ≤ (u / 2) * u := mul_le_mul_of_nonneg_right
          (by linarith only [(le_max_right (4 * wigertThetaConst + 4) _).trans hu_ge]) hu_pos.le
      _ ≤ Real.log x := (by ring : (u / 2) * u = u ^ 2 / 2).trans_le hpow
  have hexp_le : 1 - 1 / wigertExponent x ≤ -(wigertThetaConst / u) := by
    have h1 : 1 - 1 / wigertExponent x = -(wigertThetaConst / u) / wigertExponent x := by
      rw [one_sub_div hθ_pos.ne']; congr 1; rw [wigertExponent_def]; dsimp only [u]; ring
    rw [h1, neg_div, neg_le_neg_iff]; exact le_div_self (by positivity) hθ_pos hθ_hi.le
  have hlog_bd : (1 - 1 / wigertExponent x) * Real.log x ≤ -5 :=
    (mul_le_mul_of_nonneg_right hexp_le ((Real.exp_pos u₀).le.trans hlogx_ge)).trans
      ((by ring : -(wigertThetaConst / u) * Real.log x =
        -(wigertThetaConst * (Real.log x / u))).trans_le
        ((neg_le_neg (mul_le_mul_of_nonneg_left hdiv_ge hc.le)).trans_eq (by field_simp [hc.ne'])))
  have hexp5 : Real.exp (-5 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) := by
    have h32 : (32 : ℝ) < Real.exp 5 :=
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) zero_le_two (by norm_num) :
        (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5).trans_eq' (by norm_num) |>.trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity)
      ((by nlinarith [Real.pi_lt_four, Real.pi_pos] : 2 * Real.pi ^ 2 < 32).trans h32).le
  rw [Real.rpow_def_of_pos hx_pos, mul_comm]; exact (Real.exp_le_exp.mpr hlog_bd).trans hexp5

private lemma integrable_pow_abs_mul_exp_neg_sqrt (j : ℕ) :
    Integrable fun v : ℝ ↦ |v| ^ j * Real.exp (-Real.sqrt |v|) := by
  let m : ℕ := 2 * (j + 2)
  refine integrable_of_bound_inv_one_add_sq (by fun_prop)
    ⟨1, 2 * (m.factorial : ℝ), le_rfl, by positivity, fun v hv ↦ ?_⟩
  have hpow := Real.pow_div_factorial_le_exp (x := Real.sqrt |v|) (Real.sqrt_nonneg |v|) m
  rw [(by dsimp only [m]; rw [pow_mul, Real.sq_sqrt (abs_nonneg v)] :
    (Real.sqrt |v|) ^ m = |v| ^ (j + 2))] at hpow
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_le : |v| ^ (j + 2) * Real.exp (-Real.sqrt |v|) ≤ (m.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact ((div_le_iff₀ hfact_pos).mp hpow).trans_eq (mul_comm _ _)
  have hj_le : |v| ^ j * Real.exp (-Real.sqrt |v|) ≤ (m.factorial : ℝ) * (|v| ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith only [hv]) 2)]
    simpa [pow_add, mul_right_comm] using hexp_le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg v) j) (Real.exp_pos _).le)]
  exact hj_le.trans ((mul_le_mul_of_nonneg_left (inv_sq_le_two_inv_one_add_sq hv)
    hfact_pos.le).trans_eq (by ring))

private noncomputable def stripCA : ℝ :=
  (Real.pi ^ 2 / 4) * (2 * charFunDecayConst) ^ (-(4 / 3 : ℝ))

private lemma stripCA_pos : 0 < stripCA := by
  have := zero_lt_one.trans one_lt_charFunDecayConst; dsimp [stripCA]; positivity

private noncomputable def stripKcut : ℝ := stripCA ^ (-(3 / 2 : ℝ))

private lemma stripKcut_pos : 0 < stripKcut := Real.rpow_pos_of_pos stripCA_pos _

private noncomputable def stripScale (τ : ℝ) : ℝ := stripKcut * |τ| ^ (1 / 2 : ℝ)

private lemma stripScale_nonneg (τ : ℝ) : 0 ≤ stripScale τ :=
  mul_nonneg stripKcut_pos.le (Real.rpow_nonneg (abs_nonneg τ) _)

private lemma one_le_stripScale {τ : ℝ} (h : stripKcut⁻¹ ^ 2 ≤ |τ|) : 1 ≤ stripScale τ := by
  have hK : stripKcut⁻¹ ≤ |τ| ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr stripKcut_pos.le), Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (sq_nonneg _) h (by norm_num)
  exact (mul_inv_cancel₀ stripKcut_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hK stripKcut_pos.le)

private lemma strip_inner_bound (j : ℕ) :
    ∃ T₁ : ℝ, 3 ≤ T₁ ∧ ∀ τ : ℝ, T₁ ≤ |τ| →
      ∫ u in Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ),
        (Real.sqrt (u ^ 2 + 1)) ^ j *
          ‖limitingCharFun ((charFunDecayConst * |τ| * u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (8 * stripScale τ) ^ (j + 1) *
          Real.exp ((5 / 2) * charFunDecayConst * |τ| * Real.log |τ|) := by
  obtain ⟨R₀, _, hR₀_bd⟩ := exists_norm_limitingCharFun_le
  obtain ⟨T_w, _, hTw_bd⟩ := rpow_one_sub_inv_wigertExponent_le
  let C₁ : ℝ := charFunDecayConst; let K₃ : ℝ := 8 * C₁ * stripKcut
  let T₁ : ℝ := max 3 (max R₀ (max T_w (max (stripKcut⁻¹ ^ 2) (K₃ ^ 2))))
  refine ⟨T₁, le_max_left _ _, fun τ hτ ↦ ?_⟩
  let T : ℝ := |τ|
  have ⟨hT_3, hT_R0, hT_Tw, hT_Kcut, hT_K3⟩ :
      3 ≤ T ∧ R₀ ≤ T ∧ T_w ≤ T ∧ stripKcut⁻¹ ^ 2 ≤ T ∧ K₃ ^ 2 ≤ T := by
    simpa [T₁, max_le_iff] using hτ
  have hC1_gt : 1 < C₁ := one_lt_charFunDecayConst
  have hC1_pos : 0 < C₁ := zero_lt_one.trans hC1_gt
  have hT_pos : 0 < T := by linarith only [hT_3]
  have h1_Ts : 1 ≤ stripScale τ := one_le_stripScale hT_Kcut
  have hTs_nn : 0 ≤ stripScale τ := stripScale_nonneg τ
  have ⟨hcont_g, _⟩ := integrable_outer_integrand τ (abs_ne_zero.mp hT_pos.ne') j
  have hpt : ∀ u ∈ Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ),
      (Real.sqrt (u ^ 2 + 1)) ^ j * ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (8 * stripScale τ) ^ j * Real.exp ((5 / 2) * C₁ * T * Real.log T) := fun u hu ↦ by
    have hu2 : u ^ 2 ≤ (4 * stripScale τ) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 2
    have hsqrt_le : Real.sqrt (u ^ 2 + 1) ≤ 8 * stripScale τ :=
      (Real.sqrt_le_sqrt (by linarith only [hu2, (by nlinarith only [h1_Ts] :
        (1 : ℝ) ≤ (4 * stripScale τ) ^ 2), show (8 * stripScale τ) ^ 2 =
        4 * (4 * stripScale τ) ^ 2 by ring])).trans_eq
        (Real.sqrt_sq (mul_nonneg (by norm_num) hTs_nn))
    let α : ℂ := (C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I
    obtain ⟨_, hα_im, hα_ge_T, hα_sq, hquad_eq⟩ := strip_quad_eq τ u
    have hα_pos : 0 < ‖α‖ := hT_pos.trans_le hα_ge_T
    have hα_le_T2 : ‖α‖ ≤ T ^ 2 := by
      have hu4 : (C₁ * T * u) ^ 2 ≤ (4 * C₁ * T * stripScale τ) ^ 2 :=
        ((mul_le_mul_of_nonneg_left hu2 (sq_nonneg (C₁ * T))).trans_eq' (by ring)).trans_eq
          (by ring)
      have him4 : T ^ 2 ≤ (4 * C₁ * T * stripScale τ) ^ 2 :=
        pow_le_pow_left₀ hT_pos.le ((le_mul_of_one_le_left hT_pos.le
          (by nlinarith only [hC1_gt, h1_Ts] : 1 ≤ 4 * C₁ * stripScale τ)).trans_eq (by ring)) 2
      have hK3_nn : 0 ≤ K₃ := mul_nonneg (mul_nonneg (by norm_num) hC1_pos.le) stripKcut_pos.le
      have hsq : ‖α‖ ^ 2 ≤ (K₃ * (T * T ^ (1 / 2 : ℝ))) ^ 2 := by
        have h8 : K₃ * (T * T ^ (1 / 2 : ℝ)) = 8 * C₁ * T * stripScale τ := by
          dsimp [K₃, stripScale, T]; ring
        rw [hα_sq, h8, show (8 * C₁ * T * stripScale τ) ^ 2 =
          4 * (4 * C₁ * T * stripScale τ) ^ 2 by ring]
        linarith only [hu4, him4, sq_nonneg (4 * C₁ * T * stripScale τ)]
      have hK3 : K₃ ≤ T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq hK3_nn, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (sq_nonneg _) hT_K3 (by norm_num)
      calc ‖α‖ ≤ K₃ * (T * T ^ (1 / 2 : ℝ)) := (abs_le_of_sq_le_sq' hsq (mul_nonneg hK3_nn
            (mul_nonneg hT_pos.le (Real.rpow_nonneg hT_pos.le _)))).2
        _ ≤ T ^ (1 / 2 : ℝ) * (T * T ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hK3 (by positivity)
        _ = T ^ 2 := by rw [mul_left_comm, ← Real.rpow_add hT_pos]; norm_num; ring
    have hlogα_le : Real.log ‖α‖ ≤ 2 * Real.log T :=
      (Real.log_le_log hα_pos hα_le_T2).trans_eq (by rw [Real.log_pow]; norm_num)
    have hquad_ge : -C₁ * T ^ 2 ≤ C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2 := by
      rw [hquad_eq]; exact (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg u] :
        (-1 : ℝ) ≤ u ^ 2 - 1) (mul_nonneg hC1_pos.le (sq_nonneg |τ|))).trans_eq' (by ring)
    have hrpow_w : T ^ 2 * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) ≤ T / (2 * Real.pi ^ 2) := by
      have hα_rpow : ‖α‖ * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) =
          ‖α‖ ^ (1 - 1 / wigertExponent ‖α‖) := by
        simpa [Real.rpow_one, ← sub_eq_add_neg] using
          (Real.rpow_add hα_pos 1 (-(1 / wigertExponent ‖α‖))).symm
      calc T ^ 2 * ‖α‖ ^ (-(1 / wigertExponent ‖α‖))
        _ ≤ (T * ‖α‖) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) :=
            mul_le_mul_of_nonneg_right (sq T ▸ mul_le_mul_of_nonneg_left hα_ge_T hT_pos.le)
              (Real.rpow_nonneg hα_pos.le _)
        _ = T * ‖α‖ ^ (1 - 1 / wigertExponent ‖α‖) := by rw [mul_assoc, hα_rpow]
        _ ≤ T * (1 / (2 * Real.pi ^ 2)) :=
            mul_le_mul_of_nonneg_left (hTw_bd ‖α‖ (hT_Tw.trans hα_ge_T)) hT_pos.le
        _ = T / (2 * Real.pi ^ 2) := by ring
    have hexp_le : -(Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
          ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ + C₁ * |α.im| * Real.log ‖α‖ ≤
        (5 / 2) * C₁ * T * Real.log T := by
      have h1 : -(Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
            ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) ≤ (1 / 4 : ℝ) * C₁ * T :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hquad_ge
          (neg_nonpos.mpr (div_nonneg (sq_nonneg Real.pi) zero_le_two)))
          (Real.rpow_nonneg hα_pos.le _)).trans
          ((by ring : -(Real.pi ^ 2 / 2) * (-C₁ * T ^ 2) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) =
            (Real.pi ^ 2 / 2) * C₁ * (T ^ 2 * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)))).trans_le
            ((mul_le_mul_of_nonneg_left hrpow_w (by positivity)).trans_eq
              (by field_simp [Real.pi_ne_zero]; ring)))
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.log_nonneg (by linarith only [hT_3, hα_ge_T] : (1 : ℝ) ≤ ‖α‖))
      have h3 : (5 / 4 : ℝ) * C₁ * T * Real.log ‖α‖ ≤ (5 / 2) * C₁ * T * Real.log T :=
        (mul_le_mul_of_nonneg_left hlogα_le (by positivity)).trans_eq (by ring)
      rw [show |α.im| = T by rw [hα_im]]; linarith only [h2, h3]
    exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le j)
      ((hR₀_bd α (hT_R0.trans hα_ge_T)).trans (Real.exp_le_exp.mpr hexp_le)) (norm_nonneg _)
      (pow_nonneg (mul_nonneg (by norm_num) hTs_nn) j)
  calc ∫ u in Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ),
        (Real.sqrt (u ^ 2 + 1)) ^ j * ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖
    _ ≤ ∫ _ in Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ),
          (8 * stripScale τ) ^ j * Real.exp ((5 / 2) * C₁ * T * Real.log T) :=
        setIntegral_mono_on hcont_g.integrableOn_Icc (integrableOn_const (hs :=
          measure_Icc_lt_top.ne)) measurableSet_Icc hpt
    _ = (8 * stripScale τ) ^ (j + 1) * Real.exp ((5 / 2) * C₁ * T * Real.log T) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith only [h1_Ts]), pow_succ]
        ring

private lemma strip_outer_bound (j : ℕ) :
    ∃ T₂ : ℝ, 3 ≤ T₂ ∧ ∀ τ : ℝ, T₂ ≤ |τ| →
      ∫ u in (Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ))ᶜ,
        (Real.sqrt (u ^ 2 + 1)) ^ j *
          ‖limitingCharFun ((charFunDecayConst * |τ| * u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (8 * stripScale τ) ^ (j + 1) * (∫ v : ℝ, |v| ^ j * Real.exp (-Real.sqrt |v|)) := by
  obtain ⟨R₀, _, hR₀_bd⟩ := exists_norm_limitingCharFun_le
  let C₁ : ℝ := charFunDecayConst; let R₁ : ℝ := Real.exp (Real.exp (4 * wigertThetaConst + 4))
  let T₂ : ℝ := max 3 (max R₀ (max R₁ (stripKcut⁻¹ ^ 2)))
  refine ⟨T₂, le_max_left _ _, fun τ hτ ↦ ?_⟩
  let T : ℝ := |τ|
  have ⟨hT_3, hT_R0, hT_R1, hT_Kcut⟩ : 3 ≤ T ∧ R₀ ≤ T ∧ R₁ ≤ T ∧ stripKcut⁻¹ ^ 2 ≤ T := by
    simpa [T₂, max_le_iff] using hτ
  have hC1_gt : 1 < C₁ := one_lt_charFunDecayConst
  have hC1_pos : 0 < C₁ := zero_lt_one.trans hC1_gt
  have hT_pos : 0 < T := by linarith only [hT_3]
  have h1_Ts : 1 ≤ stripScale τ := one_le_stripScale hT_Kcut
  have hTs_pos : 0 < stripScale τ := by linarith only [h1_Ts]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have ⟨_, hg_int⟩ := integrable_outer_integrand τ (abs_ne_zero.mp hT_pos.ne') j
  let h₂ : ℝ → ℝ := fun u ↦ |u| ^ j * Real.exp (-Real.sqrt ((stripScale τ)⁻¹ * |u|))
  have hh₂_int : Integrable h₂ := by
    have hcomp : h₂ = fun u : ℝ ↦ (stripScale τ) ^ j *
        (|(stripScale τ)⁻¹ * u| ^ j * Real.exp (-Real.sqrt |(stripScale τ)⁻¹ * u|)) := by
      ext u; dsimp only [h₂]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hTs_pos), mul_pow, inv_pow]
      simp only [← mul_assoc]; rw [mul_inv_cancel₀ (pow_ne_zero j hTs_pos.ne'), one_mul]
    rw [hcomp]
    exact ((integrable_pow_abs_mul_exp_neg_sqrt j).comp_mul_left'
      (inv_ne_zero hTs_pos.ne')).const_mul _
  have hh₂_val : ∫ u : ℝ, h₂ u =
      (stripScale τ) ^ (j + 1) * ∫ v : ℝ, |v| ^ j * Real.exp (-Real.sqrt |v|) := by
    have hmul := Measure.integral_comp_mul_left h₂ (stripScale τ)
    have hcomp : (fun v : ℝ ↦ h₂ (stripScale τ * v)) =
        fun v : ℝ ↦ (stripScale τ) ^ j * (|v| ^ j * Real.exp (-Real.sqrt |v|)) := by
      ext v; dsimp only [h₂]
      rw [abs_mul, abs_of_pos hTs_pos, mul_pow, ← mul_assoc (stripScale τ)⁻¹,
        inv_mul_cancel₀ hTs_pos.ne', one_mul, mul_assoc]
    rw [hcomp, integral_const_mul, abs_of_pos (inv_pos.mpr hTs_pos), smul_eq_mul] at hmul
    exact (by field_simp [hTs_pos.ne'] : ∫ u : ℝ, h₂ u = stripScale τ * ((stripScale τ)⁻¹ *
      ∫ u : ℝ, h₂ u)).trans ((congrArg (stripScale τ * ·) hmul.symm).trans
        (by rw [pow_succ]; ring))
  have hpt2 : ∀ u ∈ (Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ))ᶜ,
      (Real.sqrt (u ^ 2 + 1)) ^ j * ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (Real.sqrt 2) ^ j * h₂ u := fun u hu ↦ by
    have hu_4T : 4 * stripScale τ < |u| := by by_contra! hle; exact hu (abs_le.mp hle)
    have hu_gt4 : 4 < |u| := by linarith only [h1_Ts, hu_4T]
    have hu_pos : 0 < |u| := by linarith only [hu_gt4]
    have hu2_gt2 : 2 < |u| ^ 2 := by nlinarith only [hu_gt4]
    have hsqrt_le : Real.sqrt (u ^ 2 + 1) ≤ Real.sqrt 2 * |u| :=
      (Real.sqrt_le_sqrt (show u ^ 2 + 1 ≤ 2 * u ^ 2 by
        rw [← sq_abs u]; linarith only [hu2_gt2])).trans_eq
        (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs])
    let α : ℂ := (C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I
    obtain ⟨_, hα_im, hα_ge_T, hα_sq, hquad_eq⟩ := strip_quad_eq τ u
    have hα_le : ‖α‖ ≤ 2 * C₁ * T * |u| := by
      have him : T ^ 2 ≤ (C₁ * T * u) ^ 2 := by
        rw [← sq_abs (C₁ * T * u), abs_mul, abs_mul, abs_of_pos hC1_pos, abs_of_pos hT_pos]
        exact pow_le_pow_left₀ hT_pos.le ((le_mul_of_one_le_left hT_pos.le
          (by nlinarith only [hC1_gt, hu_gt4] : 1 ≤ C₁ * |u|)).trans_eq (by ring)) 2
      have hsq : ‖α‖ ^ 2 ≤ (2 * C₁ * T * |u|) ^ 2 := by
        dsimp only [C₁, T] at him ⊢; rw [hα_sq]
        linarith only [him, sq_nonneg (charFunDecayConst * |τ| * u),
          show (2 * charFunDecayConst * |τ| * |u|) ^ 2 =
            4 * (charFunDecayConst * |τ| * u) ^ 2 by rw [mul_pow, sq_abs u]; ring]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hquad : (1 / 2 : ℝ) * C₁ * T ^ 2 * |u| ^ 2 ≤ C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2 := by
      rw [hquad_eq, ← sq_abs u]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hu2_gt2] :
        (1 / 2 : ℝ) * |u| ^ 2 ≤ |u| ^ 2 - 1) (by positivity : 0 ≤ C₁ * T ^ 2)).trans_eq' (by ring)
    have hrpow_α := rpow_neg_four_thirds_le_wigert (hT_R1.trans hα_ge_T)
      (by linarith only [hT_3, hα_ge_T]) hα_le
    let v : ℝ := (stripScale τ)⁻¹ * |u|
    have hv_eq : v ^ (2 / 3 : ℝ) = stripCA * T ^ (-(1 / 3 : ℝ)) * |u| ^ (2 / 3 : ℝ) := by
      have hk : stripKcut ^ (-(2 / 3 : ℝ)) = stripCA := by
        dsimp only [stripKcut]; rw [← Real.rpow_mul stripCA_pos.le]; norm_num
      have hT2 : (T ^ (1 / 2 : ℝ)) ^ (-(2 / 3 : ℝ)) = T ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hT_pos.le]; norm_num
      dsimp only [v]; rw [Real.mul_rpow (inv_nonneg.mpr hTs_pos.le) (abs_nonneg u),
        Real.inv_rpow hTs_pos.le, ← Real.rpow_neg hTs_pos.le]
      dsimp only [stripScale, T]
      rw [Real.mul_rpow stripKcut_pos.le (Real.rpow_nonneg hT_pos.le _), hk, hT2]
    have hterm : C₁ * T * v ^ (2 / 3 : ℝ) ≤
        (Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
          ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) := by
      have hTpow : T ^ ((2 : ℕ) : ℝ) * T ^ (-(4 / 3 : ℝ)) = T * T ^ (-(1 / 3 : ℝ)) :=
        ((Real.rpow_add hT_pos _ _).symm.trans (by norm_num)).trans
          ((Real.rpow_add hT_pos 1 (-(1 / 3 : ℝ))).trans (by rw [Real.rpow_one]))
      have hupow : |u| ^ ((2 : ℕ) : ℝ) * |u| ^ (-(4 / 3 : ℝ)) = |u| ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hu_pos]; congr 1; norm_num
      have h1 : C₁ * T * v ^ (2 / 3 : ℝ) = (Real.pi ^ 2 / 2) *
          ((1 / 2 : ℝ) * C₁ * T ^ 2 * |u| ^ 2) * (2 * C₁ * T * |u|) ^ (-(4 / 3 : ℝ)) := by
        rw [hv_eq, Real.mul_rpow (by positivity) (abs_nonneg u),
          Real.mul_rpow (by positivity) hT_pos.le, ← Real.rpow_natCast T 2,
          ← Real.rpow_natCast |u| 2]; dsimp only [stripCA]
        calc C₁ * T * ((Real.pi ^ 2 / 4) * (2 * C₁) ^ (-(4 / 3 : ℝ)) *
              T ^ (-(1 / 3 : ℝ)) * |u| ^ (2 / 3 : ℝ))
          _ = (Real.pi ^ 2 / 4) * C₁ * (2 * C₁) ^ (-(4 / 3 : ℝ)) *
                (T * T ^ (-(1 / 3 : ℝ))) * |u| ^ (2 / 3 : ℝ) := by ring
          _ = (Real.pi ^ 2 / 4) * C₁ * (2 * C₁) ^ (-(4 / 3 : ℝ)) *
                (T ^ ((2 : ℕ) : ℝ) * T ^ (-(4 / 3 : ℝ))) *
                (|u| ^ ((2 : ℕ) : ℝ) * |u| ^ (-(4 / 3 : ℝ))) := by rw [hTpow, hupow]
          _ = _ := by ring
      rw [h1]; exact mul_le_mul (mul_le_mul_of_nonneg_left hquad (by positivity)) hrpow_α
        (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by positivity)
          (le_trans (by positivity) hquad))
    have hv_gt4 : 4 < v :=
      ((by field_simp [hTs_pos.ne'] : (4 : ℝ) = (stripScale τ)⁻¹ * (4 * stripScale τ))).trans_lt
        (mul_lt_mul_of_pos_left hu_4T (inv_pos.mpr hTs_pos))
    have hv_sub_ge : (1 / 2 : ℝ) * Real.sqrt v ≤ v ^ (2 / 3 : ℝ) - 1 := by
      have h3 : (2 : ℝ) ^ 3 < v ^ 2 := by
        linarith only [pow_lt_pow_left₀ hv_gt4 zero_le_four (by norm_num : 2 ≠ 0)]
      have hv23 : 2 < v ^ (2 / 3 : ℝ) :=
        ((by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num :
          (2 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)).trans_lt
          (Real.rpow_lt_rpow (by positivity) h3 (by norm_num))).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hv_gt4])]; norm_num)
      have hsqrt_le : Real.sqrt v ≤ v ^ (2 / 3 : ℝ) :=
        (Real.sqrt_eq_rpow v).trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hv_gt4]) (by norm_num))
      linarith only [hv23, hsqrt_le]
    have hCT_ge2 : 2 ≤ C₁ * T * Real.log ‖α‖ :=
      (by norm_num : (2 : ℝ) ≤ 1 * 3 * 1).trans (mul_le_mul (mul_le_mul hC1_gt.le hT_3
        zero_le_three hC1_pos.le) (hlogT_ge1.trans (Real.log_le_log hT_pos hα_ge_T))
        zero_le_one (by positivity))
    have hexp_le : -(Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
          ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ + C₁ * |α.im| * Real.log ‖α‖ ≤
        -Real.sqrt ((stripScale τ)⁻¹ * |u|) := by
      have h1 : -(Real.pi ^ 2 / 2) * (C₁⁻¹ * α.re ^ 2 - C₁ * α.im ^ 2) *
            ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ + C₁ * |α.im| * Real.log ‖α‖ ≤
          -(C₁ * T * Real.log ‖α‖) * (v ^ (2 / 3 : ℝ) - 1) := by
        rw [show |α.im| = T by rw [hα_im]]
        linarith only [mul_le_mul_of_nonneg_right hterm
          (Real.log_nonneg (by linarith only [hT_3, hα_ge_T] : (1 : ℝ) ≤ ‖α‖))]
      have h2 := mul_le_mul hCT_ge2 hv_sub_ge (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (by positivity : 0 ≤ C₁ * T * Real.log ‖α‖)
      exact h1.trans (by dsimp only [v] at h2; linarith only [h2])
    have hpow_le : (Real.sqrt (u ^ 2 + 1)) ^ j ≤ (Real.sqrt 2) ^ j * |u| ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le j
    exact (mul_le_mul hpow_le ((hR₀_bd α (hT_R0.trans hα_ge_T)).trans
      (Real.exp_le_exp.mpr hexp_le)) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [α, h₂, C₁, T]; ring)
  have hsqrt2_le8 : (Real.sqrt 2) ^ j ≤ (8 : ℝ) ^ (j + 1) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [Real.sqrt_le_iff]; norm_num) j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  calc ∫ u in (Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ))ᶜ,
        (Real.sqrt (u ^ 2 + 1)) ^ j * ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖
    _ ≤ ∫ u in (Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ))ᶜ, (Real.sqrt 2) ^ j * h₂ u :=
        setIntegral_mono_on hg_int.integrableOn (hh₂_int.const_mul _).integrableOn
          measurableSet_Icc.compl hpt2
    _ ≤ ∫ u : ℝ, (Real.sqrt 2) ^ j * h₂ u :=
        setIntegral_le_integral (hh₂_int.const_mul _) (Eventually.of_forall fun u ↦
          mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) (by dsimp [h₂]; positivity))
    _ = (Real.sqrt 2) ^ j * ((stripScale τ) ^ (j + 1) *
          ∫ v : ℝ, |v| ^ j * Real.exp (-Real.sqrt |v|)) := by rw [integral_const_mul, hh₂_val]
    _ ≤ (8 * stripScale τ) ^ (j + 1) * ∫ v : ℝ, |v| ^ j * Real.exp (-Real.sqrt |v|) :=
        (mul_le_mul_of_nonneg_right hsqrt2_le8 (mul_nonneg (pow_nonneg hTs_pos.le _)
          (integral_nonneg fun _ ↦ by positivity))).trans_eq (by rw [mul_pow]; ring)

private lemma norm_shift_integral_bound (j : ℕ) :
    ∃ T₀ : ℝ, Real.exp 1 ≤ T₀ ∧ ∀ τ : ℝ, T₀ ≤ |τ| →
      ∫ σ : ℝ, ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
          limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        (charFunDecayConst * |τ|) ^ (j + 1) *
          Real.exp (5 * charFunDecayConst * |τ| * Real.log |τ|) := by
  obtain ⟨T₁, hT₁_3, hinner⟩ := strip_inner_bound j
  obtain ⟨T₂, _, houter⟩ := strip_outer_bound j
  let C₁ : ℝ := charFunDecayConst; let I₄ : ℝ := ∫ v : ℝ, |v| ^ j * Real.exp (-Real.sqrt |v|)
  let T₀ : ℝ := max T₁ (max T₂ (max (Real.log (max I₄ 1))
    (max ((j : ℝ) + 1) (((j : ℝ) + 1) * max (Real.log (16 * stripKcut)) 0))))
  refine ⟨T₀, (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
    (hT₁_3.trans (le_max_left _ _)), fun τ hτ ↦ ?_⟩
  let T : ℝ := |τ|
  have ⟨hT_T1, hT_T2, hT_I4, hT_j1, hT_B1⟩ :
      T₁ ≤ T ∧ T₂ ≤ T ∧ Real.log (max I₄ 1) ≤ T ∧ (j : ℝ) + 1 ≤ T ∧
        ((j : ℝ) + 1) * max (Real.log (16 * stripKcut)) 0 ≤ T := by
    simpa [T₀, max_le_iff] using hτ
  have hC1_gt : 1 < C₁ := one_lt_charFunDecayConst
  have hC1_pos : 0 < C₁ := zero_lt_one.trans hC1_gt
  have hT_3 : 3 ≤ T := hT₁_3.trans hT_T1; have hT_pos : 0 < T := by linarith only [hT_3]
  have hTs_nn : 0 ≤ stripScale τ := stripScale_nonneg τ
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hT_le_CTlog : T ≤ C₁ * T * Real.log T :=
    (by ring : T = 1 * T * 1).trans_le (mul_le_mul (mul_le_mul_of_nonneg_right hC1_gt.le hT_pos.le)
      hlogT_ge1 zero_le_one (by positivity))
  have hCTlog_nn : 0 ≤ C₁ * T * Real.log T := by positivity
  have hI₄_exp : I₄ ≤ Real.exp ((5 / 2) * C₁ * T * Real.log T) :=
    (le_max_left I₄ 1).trans ((Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr (hT_I4.trans (hT_le_CTlog.trans (by linarith only [hCTlog_nn])))))
  have hpoly_exp : 2 * (8 * stripScale τ) ^ (j + 1) ≤ Real.exp (2 * C₁ * T * Real.log T) := by
    have hT_scale_le : stripScale τ ≤ stripKcut * T :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_3]) (by norm_num : (1 / 2 : ℝ) ≤ 1))
        stripKcut_pos.le
    have h1 : 2 * (8 * stripScale τ) ^ (j + 1) ≤ (16 * stripKcut * T) ^ (j + 1) :=
      (mul_le_mul (by simpa using pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 j))
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) hTs_nn)
          (mul_le_mul_of_nonneg_left hT_scale_le (by norm_num)) _)
        (pow_nonneg (mul_nonneg (by norm_num) hTs_nn) _) (by positivity)).trans_eq
        (by rw [← mul_pow]; congr 1; ring)
    have hlog_lhs : ((j : ℝ) + 1) * Real.log (16 * stripKcut * T) ≤ 2 * C₁ * T * Real.log T := by
      rw [Real.log_mul (mul_pos (by norm_num) stripKcut_pos).ne' hT_pos.ne']
      have hjB1 : ((j : ℝ) + 1) * Real.log (16 * stripKcut) ≤ C₁ * T * Real.log T :=
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity)).trans
          (hT_B1.trans hT_le_CTlog)
      have hjlogT : ((j : ℝ) + 1) * Real.log T ≤ C₁ * T * Real.log T :=
        mul_le_mul_of_nonneg_right
          (hT_j1.trans (le_mul_of_one_le_left hT_pos.le hC1_gt.le)) (by linarith only [hlogT_ge1])
      linarith only [hjB1, hjlogT]
    have h16KT_pos : 0 < 16 * stripKcut * T := mul_pos (mul_pos (by norm_num) stripKcut_pos) hT_pos
    have hpow_exp : (16 * stripKcut * T) ^ (j + 1) =
        Real.exp (((j : ℝ) + 1) * Real.log (16 * stripKcut * T)) := by
      rw [← Real.rpow_natCast _ (j + 1), Real.rpow_def_of_pos h16KT_pos, mul_comm]
      push_cast; rfl
    exact h1.trans (hpow_exp.le.trans (Real.exp_le_exp.mpr hlog_lhs))
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (u ^ 2 + 1)) ^ j *
    ‖limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖
  have ⟨_, hg_int⟩ := integrable_outer_integrand τ (abs_ne_zero.mp hT_pos.ne') j
  have h8Ts_nn : 0 ≤ (8 * stripScale τ) ^ (j + 1) := pow_nonneg (mul_nonneg (by norm_num) hTs_nn) _
  have hint_g : ∫ u : ℝ, g u ≤ Real.exp (5 * C₁ * T * Real.log T) :=
    calc ∫ u : ℝ, g u = (∫ u in Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ), g u) +
            ∫ u in (Set.Icc (-(4 * stripScale τ)) (4 * stripScale τ))ᶜ, g u :=
          (integral_add_compl measurableSet_Icc hg_int).symm
      _ ≤ (2 * (8 * stripScale τ) ^ (j + 1)) * Real.exp ((5 / 2) * C₁ * T * Real.log T) :=
          ((add_le_add (hinner τ hT_T1) (houter τ hT_T2)).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI₄_exp h8Ts_nn))).trans_eq (by ring)
      _ ≤ Real.exp (2 * C₁ * T * Real.log T) * Real.exp ((5 / 2) * C₁ * T * Real.log T) :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
      _ ≤ Real.exp (5 * C₁ * T * Real.log T) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
            (by linarith only [show 0 ≤ C₁ * T * Real.log T by positivity])
  have hcomp_mul := Measure.integral_comp_mul_left (fun σ : ℝ ↦
      ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) (C₁ * T)
  rw [abs_of_pos (inv_pos.mpr (mul_pos hC1_pos hT_pos)), smul_eq_mul] at hcomp_mul
  simp only [Complex.ofReal_mul] at hcomp_mul
  have hsub : ∫ σ : ℝ, ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ =
      (C₁ * T) * ∫ u : ℝ, ‖((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    rw [hcomp_mul, ← mul_assoc, mul_inv_cancel₀ (mul_pos hC1_pos hT_pos).ne', one_mul]
  have hlhs_int : Integrable fun u : ℝ ↦
      ‖((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ :=
    ((integrable_pow_mul_limitingCharFun_shift τ j).norm.comp_mul_left'
      (mul_pos hC1_pos hT_pos).ne').congr (Eventually.of_forall fun u ↦ by
        simp only [Complex.ofReal_mul, mul_assoc])
  have hpt_u (u : ℝ) : ‖((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I) ^ j *
        limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (C₁ * T) ^ j * g u := by
    have hsq_eq := (strip_quad_eq τ u).2.2.2.1
    have hsq : ‖(C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2 ≤
        (C₁ * T * Real.sqrt (u ^ 2 + 1)) ^ 2 := by
      have hT2 : T ^ 2 ≤ C₁ ^ 2 * T ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg T) (one_le_pow₀ hC1_gt.le)
      dsimp only [C₁, T] at hsq_eq hT2 ⊢
      rw [hsq_eq]
      simp only [mul_pow]
      rw [Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + 1)]
      linarith only [hT2]
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((abs_le_of_sq_le_sq' hsq (by positivity)).2) j) (norm_nonneg _)).trans_eq
      (by dsimp [g]; rw [mul_pow]; ring)
  calc ∫ σ : ℝ, ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
          limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
    _ = (C₁ * T) * ∫ u : ℝ, ‖((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I) ^ j *
          limitingCharFun ((C₁ * T * u : ℂ) + (τ : ℂ) * Complex.I)‖ := hsub
    _ ≤ (C₁ * T) * ((C₁ * T) ^ j * ∫ u : ℝ, g u) := by
        gcongr; rw [← integral_const_mul]; exact integral_mono hlhs_int (hg_int.const_mul _) hpt_u
    _ ≤ (C₁ * T) * ((C₁ * T) ^ j * Real.exp (5 * C₁ * T * Real.log T)) := by gcongr
    _ = (C₁ * T) ^ (j + 1) * Real.exp (5 * C₁ * T * Real.log T) := by rw [pow_succ]; ring

/-- Super-exponential decay of $\mathcal{P}_1$ and all of its derivatives
(``, ``, Proposition 3 (II)):
for every $j \ge 0$, $|\mathcal{P}_1^{(j)}(x)| \le \exp(-\frac{\pi}{2}|x|\exp(\rho|x|))$
for all sufficiently large $|x|$. -/
theorem exists_iteratedDeriv_limitingDensity_decay (j : ℕ) :
    ∃ X₀ > 0, ∀ x : ℝ, X₀ ≤ |x| →
      |iteratedDeriv j limitingDensity x| ≤
        Real.exp (-(Real.pi / 2) * |x| * Real.exp (limitingDensityRho * |x|)) := by
  obtain ⟨T₀, hT₀_e, hstrip⟩ := norm_shift_integral_bound j
  let C₁ : ℝ := charFunDecayConst
  have hC1_pos : 0 < C₁ := zero_lt_one.trans one_lt_charFunDecayConst
  have hρ_pos : 0 < limitingDensityRho := limitingDensityRho_pos
  have hT₀_pos : 0 < T₀ := (Real.exp_pos 1).trans_le hT₀_e
  let K_x : ℝ := max 1 (max (Real.log T₀ / limitingDensityRho)
    (max (Real.log (max ((4 * ((j : ℝ) + 1) * limitingDensityRho) / Real.pi) 1) /
        limitingDensityRho)
      (4 * ((j : ℝ) + 1) * max (Real.log (2 * Real.pi * C₁)) 0 / Real.pi)))
  refine ⟨K_x, by positivity, fun x hx ↦ ?_⟩
  have ⟨_, hx_req, hx_rho, hx_c⟩ :
      1 ≤ |x| ∧ Real.log T₀ / limitingDensityRho ≤ |x| ∧
        Real.log (max ((4 * ((j : ℝ) + 1) * limitingDensityRho) / Real.pi) 1) /
          limitingDensityRho ≤ |x| ∧
        4 * ((j : ℝ) + 1) * max (Real.log (2 * Real.pi * C₁)) 0 / Real.pi ≤ |x| := by
    simpa [K_x, max_le_iff] using hx
  let τ : ℝ := if 0 ≤ x then -Real.exp (limitingDensityRho * |x|) else
    Real.exp (limitingDensityRho * |x|)
  let T : ℝ := |τ|
  have hT_eq : T = Real.exp (limitingDensityRho * |x|) := by dsimp only [T, τ]; split_ifs <;> simp
  have hx_τ : x * τ = -|x| * T := by
    dsimp only [T, τ]; split_ifs with h
    · rw [abs_of_nonneg h, abs_neg, abs_of_pos (Real.exp_pos _)]; ring
    · rw [abs_of_neg (not_le.mp h), abs_of_pos (Real.exp_pos _)]; ring
  have hT_ge : T₀ ≤ T := by
    rw [hT_eq]; exact (Real.exp_log hT₀_pos).symm.trans_le
      (Real.exp_le_exp.mpr (((div_le_iff₀ hρ_pos).mp hx_req).trans_eq (mul_comm _ _)))
  have hT_ge_e : Real.exp 1 ≤ T := hT₀_e.trans hT_ge
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT_ge_e
  have hiter := ofReal_iteratedDeriv_limitingDensity j x
  rw [integral_pow_mul_limitingCharFun_contour_shift j x τ] at hiter
  have hnorm_iter : |iteratedDeriv j limitingDensity x| =
      ‖(-2 * Real.pi * Complex.I) ^ j‖ * ‖Complex.exp (2 * Real.pi * (x : ℂ) * (τ : ℂ))‖ *
        ‖∫ σ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
            limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hiter, norm_mul, norm_mul, ← mul_assoc]
  have h2pi_norm : ‖(-2 * Real.pi * Complex.I) ^ j‖ = (2 * Real.pi) ^ j := by
    rw [norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * (x : ℂ) * (τ : ℂ))‖ =
      Real.exp (-2 * Real.pi * |x| * T) := by
    rw [Complex.norm_exp, show 2 * Real.pi * (x : ℂ) * (τ : ℂ) =
      ((-2 * Real.pi * |x| * T : ℝ) : ℂ) by
        rw [mul_assoc (2 * Real.pi : ℂ), ← Complex.ofReal_mul, hx_τ]; push_cast; ring,
      Complex.ofReal_re]
  have hint_norm :
      ‖∫ σ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
          limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ))‖ ≤
        (C₁ * T) ^ (j + 1) * Real.exp (5 * C₁ * T * Real.log T) := by
    refine ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun σ ↦ ?_))).trans (hstrip τ hT_ge)
    dsimp only; rw [norm_mul, show -2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ) =
      ((-2 * Real.pi * x * σ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2pi_pow : (2 * Real.pi) ^ j ≤ (2 * Real.pi) ^ (j + 1) :=
    pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (Nat.le_succ j)
  have h2pi_bd : |iteratedDeriv j limitingDensity x| ≤ (2 * Real.pi * C₁ * T) ^ (j + 1) *
      Real.exp (-2 * Real.pi * |x| * T + 5 * C₁ * T * Real.log T) := by
    rw [hnorm_iter, h2pi_norm, hexp_norm]
    calc (2 * Real.pi) ^ j * Real.exp (-2 * Real.pi * |x| * T) *
          ‖∫ σ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ^ j *
            limitingCharFun ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (σ : ℂ))‖
      _ ≤ (2 * Real.pi) ^ (j + 1) * Real.exp (-2 * Real.pi * |x| * T) *
            ((C₁ * T) ^ (j + 1) * Real.exp (5 * C₁ * T * Real.log T)) := by gcongr
      _ = (2 * Real.pi * C₁ * T) ^ (j + 1) *
            Real.exp (-2 * Real.pi * |x| * T + 5 * C₁ * T * Real.log T) := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_pow, ← mul_assoc]
  have hpow_exp : (2 * Real.pi * C₁ * T) ^ (j + 1) =
      Real.exp (((j : ℝ) + 1) * (Real.log (2 * Real.pi * C₁) + limitingDensityRho * |x|)) := by
    rw [← (by rw [Real.log_mul (by positivity) hT_pos.ne', hT_eq, Real.log_exp] :
      Real.log (2 * Real.pi * C₁ * T) = Real.log (2 * Real.pi * C₁) + limitingDensityRho * |x|),
      ← Real.rpow_natCast _ (j + 1), Real.rpow_def_of_pos (by positivity), mul_comm]
    push_cast; rfl
  have hexp_mid : -2 * Real.pi * |x| * T + 5 * C₁ * T * Real.log T = -Real.pi * |x| * T := by
    have h5rho : 5 * C₁ * limitingDensityRho = Real.pi := by
      rw [limitingDensityRho_def]; dsimp only [C₁]
      field_simp [(zero_lt_one.trans one_lt_charFunDecayConst).ne']
    rw [hT_eq, Real.log_exp]
    linear_combination |x| * Real.exp (limitingDensityRho * |x|) * h5rho
  have hT_ge_rho : 4 * ((j : ℝ) + 1) * limitingDensityRho / Real.pi ≤ T :=
    (le_max_left _ 1).trans ((Real.exp_log (by positivity)).symm.trans_le (by
      rw [hT_eq]; exact Real.exp_le_exp.mpr (((div_le_iff₀ hρ_pos).mp hx_rho).trans_eq
        (mul_comm _ _))))
  have hterm1 : ((j : ℝ) + 1) * limitingDensityRho * |x| ≤ (Real.pi / 4) * |x| * T :=
    (mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ Real.pi_pos).mp hT_ge_rho] :
      ((j : ℝ) + 1) * limitingDensityRho ≤ (Real.pi / 4) * T) (abs_nonneg x)).trans_eq (by ring)
  have hterm2 : ((j : ℝ) + 1) * Real.log (2 * Real.pi * C₁) ≤ (Real.pi / 4) * |x| * T := by
    have h1 : ((j : ℝ) + 1) * Real.log (2 * Real.pi * C₁) ≤ (Real.pi / 4) * |x| :=
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by positivity)).trans
        (by linarith only [(div_le_iff₀ Real.pi_pos).mp hx_c])
    have hT_ge1 : 1 ≤ T := (Real.add_one_le_exp 1 |>.trans' (by norm_num)).trans hT_ge_e
    exact h1.trans ((by ring : (Real.pi / 4) * |x| = (Real.pi / 4) * |x| * 1).trans_le
      (mul_le_mul_of_nonneg_left hT_ge1 (by positivity)))
  refine h2pi_bd.trans ?_
  rw [hpow_exp, hexp_mid, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [hT_eq] at hterm1 hterm2 ⊢; linarith only [hterm1, hterm2])

/-! ### 5. Moment Integrability and Fourier Inversion -/

/-- Integrability of $x \mapsto x^j \mathcal{P}_1(x)$ on $\mathbb{R}$. -/
theorem integrable_pow_mul_limitingDensity (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ j * limitingDensity x) := by
  obtain ⟨X₀, _, hdecay⟩ := exists_iteratedDeriv_limitingDensity_decay 0
  let m : ℕ := j + 2
  refine integrable_of_bound_inv_one_add_sq
    ((continuous_pow j).mul contDiff_limitingDensity.continuous)
    ⟨max X₀ 1, 2 * (m.factorial : ℝ), le_max_right _ _, by positivity, fun x hx ↦ ?_⟩
  have hP := hdecay x ((le_max_left X₀ 1).trans hx); rw [iteratedDeriv_zero] at hP
  have hle_exp : |limitingDensity x| ≤ Real.exp (-|x|) := hP.trans (Real.exp_le_exp.mpr (by
    have h1 : |x| ≤ (Real.pi / 2) * |x| * Real.exp (limitingDensityRho * |x|) :=
      ((by ring : |x| = 1 * |x| * 1).trans_le (mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg x))
        (Real.one_le_exp (mul_nonneg limitingDensityRho_pos.le (abs_nonneg x))) zero_le_one
        (by positivity)))
    linarith only [h1]))
  have hx_ge1 : 1 ≤ |x| := (le_max_right X₀ 1).trans hx
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_inv : Real.exp (-|x|) ≤ (m.factorial : ℝ) / |x| ^ m := by
    rw [Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (pow_pos (by linarith only [hx_ge1]) m), one_mul]
    exact ((div_le_iff₀ hfact_pos).mp
      (Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m)).trans_eq (mul_comm _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |x| ^ j * |limitingDensity x|
    _ ≤ |x| ^ j * ((m.factorial : ℝ) / |x| ^ m) :=
        mul_le_mul_of_nonneg_left (hle_exp.trans hexp_inv) (pow_nonneg (abs_nonneg x) j)
    _ = (m.factorial : ℝ) * (|x| ^ 2)⁻¹ := by
        dsimp only [m]; rw [pow_add]; field_simp [(by linarith only [hx_ge1] : |x| ≠ 0)]
    _ ≤ 2 * (m.factorial : ℝ) * (1 + x ^ 2)⁻¹ :=
        (mul_le_mul_of_nonneg_left (inv_sq_le_two_inv_one_add_sq hx_ge1) hfact_pos.le).trans_eq
          (by ring)

/-- Integrability of $\mathcal{P}_1$ on $\mathbb{R}$. -/
theorem integrable_limitingDensity : Integrable limitingDensity := by
  simpa using integrable_pow_mul_limitingDensity 0

/-- Integrability of $f(x)\,\mathcal{P}_1(x)$ for measurable $f$ of polynomial growth. -/
theorem integrable_polyGrowth_mul_limitingDensity {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : ProbabilityTheory.HasPolyGrowth f) :
    Integrable (fun x : ℝ ↦ f x * limitingDensity x) := by
  obtain ⟨c, hc, q, hq, hbd⟩ := hf_poly
  let n : ℕ := ⌈q⌉₊
  have hdom : Integrable (fun x : ℝ ↦
      c * (2 * |limitingDensity x| + |x| ^ n * |limitingDensity x|)) :=
    ((integrable_limitingDensity.norm.const_mul 2).add
      (by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using
        (integrable_pow_mul_limitingDensity n).norm)).const_mul c
  refine hdom.mono' (hf_meas.mul contDiff_limitingDensity.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have hrpow : |x| ^ q ≤ 1 + |x| ^ n := by
    by_cases hx : |x| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg x) hx hq).trans
        (le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) n))
    · exact ((Real.rpow_le_rpow_of_exponent_le (not_le.mp hx).le (Nat.le_ceil q)).trans_eq
        (Real.rpow_natCast _ n)).trans (le_add_of_nonneg_left zero_le_one)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f x| * |limitingDensity x|
    _ ≤ (c * (1 + |x| ^ q)) * |limitingDensity x| :=
        mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)
    _ ≤ (c * (2 + |x| ^ n)) * |limitingDensity x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hrpow]) hc.le)
          (abs_nonneg _)
    _ = c * (2 * |limitingDensity x| + |x| ^ n * |limitingDensity x|) := by ring

/-- Fourier inversion: $\Phi_1(\sigma) = \mathcal{F}^{-1}\mathcal{P}_1(\sigma)$. -/
theorem limitingCharFun_eq_fourierInv_limitingDensity (σ : ℝ) :
    limitingCharFun (σ : ℂ) = 𝓕⁻ (fun x : ℝ ↦ (limitingDensity x : ℂ)) σ := by
  have hΦ_cont : Continuous (fun s : ℝ ↦ limitingCharFun (s : ℂ)) :=
    differentiable_limitingCharFun.continuous.comp Complex.continuous_ofReal
  have h𝓕_eq : 𝓕 (fun s : ℝ ↦ limitingCharFun (s : ℂ)) =
      fun x : ℝ ↦ (limitingDensity x : ℂ) :=
    funext fun x ↦ (ofReal_limitingDensity_eq_fourier x).symm
  have h𝓕_int : Integrable (𝓕 fun s : ℝ ↦ limitingCharFun (s : ℂ)) := by
    rw [h𝓕_eq]; exact Complex.ofRealCLM.integrable_comp integrable_limitingDensity
  have hinv := Continuous.fourierInv_fourier_eq hΦ_cont integrable_limitingCharFun h𝓕_int
  rw [h𝓕_eq] at hinv; exact (congrFun hinv σ).symm

end Papers.arxiv_2110_10796
