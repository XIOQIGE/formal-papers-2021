module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.ClassicalKernels
public import Papers.arxiv_2101_07323.DistributedOrderKernels
public import Papers.arxiv_2101_07323.TelegraphVariance

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Classical, Mittag-Leffler, and Distributed-Order Telegraph Variance Examples

Formalization of the Section 1 fractional telegraph variance formula and the classical and
distributed-order variance asymptotic examples (Examples 3.3–3.8) of `arXiv:2101.07323v1`, proved
under standard Lean axioms:

- Section 1 & Example 3.3 (``): exact Mittag-Leffler variance formula
  `telegraphVariance_rlKernel`, long-time asymptotic `telegraphVariance_rlKernel_asymp_atTop`,
  and short-time asymptotic `telegraphVariance_rlKernel_asymp_zero` for $(g_{1-\alpha}, g_\alpha)$.
- Example 3.4 (``): long-time and short-time variance asymptotics for the
  two-term fractional kernel $k = g_{1-\alpha} + g_{1-\beta}$ (`twoFracConj`).
- Example 3.5 (``): long-time asymptotic
  `telegraphVariance_mlWeightConj_asymp_atTop`,
  repaired short-time asymptotic `telegraphVariance_mlWeightConj_asymp_zero` with denominator
  $\Gamma(3 - 2\beta)$, and standard-axioms refutation
  `telegraphVariance_mlWeightConj_not_asymp_zero_printed` /
  `exists_mlWeightConj_not_asymp_zero_printed` of the printed $\Gamma(2 + \alpha - \beta)$
  denominator.
- Example 3.6 & Remark 3.7 (``): long-time asymptotic
  `telegraphVariance_distOrderConj_asymp_atTop`, logarithmic specialization at $b = 1$
  `telegraphVariance_distOrderConj_b_one_asymp_atTop`, repaired short-time asymptotic
  `telegraphVariance_distOrderConj_asymp_zero`, and standard-axioms refutation
  `telegraphVariance_distOrderConj_not_asymp_zero_printed` /
  `exists_distOrderConj_not_asymp_zero_printed` of the printed $t^{1 + b - 2a} / \Gamma(2 - b)$
  formula.
- Example 3.8 (``): long-time and short-time variance asymptotics for the
  iterated distributed-order pairs $(\theta_n, \zeta_n)$ ($n \ge 1$).

## Main declarations

- `Papers.arxiv_2101_07323.telegraphVariance_rlKernel`,
  `Papers.arxiv_2101_07323.telegraphVariance_rlKernel_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_rlKernel_asymp_zero`
- `Papers.arxiv_2101_07323.telegraphVariance_twoFracConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_twoFracConj_asymp_zero`
- `Papers.arxiv_2101_07323.telegraphVariance_mlWeightConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_mlWeightConj_asymp_zero`,
  `Papers.arxiv_2101_07323.telegraphVariance_mlWeightConj_not_asymp_zero_printed`,
  `Papers.arxiv_2101_07323.exists_mlWeightConj_not_asymp_zero_printed`
- `Papers.arxiv_2101_07323.telegraphVariance_distOrderConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_distOrderConj_b_one_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_distOrderConj_asymp_zero`,
  `Papers.arxiv_2101_07323.telegraphVariance_distOrderConj_not_asymp_zero_printed`,
  `Papers.arxiv_2101_07323.exists_distOrderConj_not_asymp_zero_printed`
- `Papers.arxiv_2101_07323.telegraphVariance_thetaConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_thetaConj_asymp_zero`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (lines 127–131): exact fractional telegraph variance `telegraphVariance_rlKernel`.
- Section 3, Example 3.3 (``, lines 288–296): fractional telegraph asymptotics.
- Section 3, Example 3.4 (``, lines 300–308): two-term fractional asymptotics.
- Section 3, Example 3.5 (``, lines 312–321): Mittag-Leffler weight asymptotics.
- Section 3, Example 3.6 and Remark 3.7 (``, lines 324–335): distributed-order
  asymptotics and logarithmic regime at $b = 1$.
- Section 3, Example 3.8 (``, lines 351–398): iterated distributed-order
  telegraph variance asymptotics for $(\theta_n, \zeta_n)$.

## Formalization Notes

- In Example 3.5 (``, line 318), the short-time asymptotic prints denominator
  $\Gamma(2 + \alpha - \beta)$ (carried over from line 314) instead of $\Gamma(3 - 2\beta)$
  since $\varrho_1 = \beta - 1$ gives $1 - 2\varrho_1 = 3 - 2\beta$; refuted for
  $\Gamma(3 - 2\beta) \ne \Gamma(2 + \alpha - \beta)$ in
  `telegraphVariance_mlWeightConj_not_asymp_zero_printed` and witnessed at
  $(\alpha, \beta, \omega) = (1/4, 1/4, 1)$ in `exists_mlWeightConj_not_asymp_zero_printed`.
- In Example 3.6 (``, line 330), the short-time asymptotic prints
  $2\nu t^{1 + b - 2a} (\log t)^2 / \Gamma(2 - b)$ instead of
  $2\nu t^{2 - 2a} (\log t)^2 / \Gamma(3 - 2a)$ since $\varrho_1 = a - 1$ gives
  $1 - 2\varrho_1 = 3 - 2a$; refuted whenever $b < 1$ or $\Gamma(3 - 2a) \ne \Gamma(2 - b)$ in
  `telegraphVariance_distOrderConj_not_asymp_zero_printed` and witnessed at $(a, b) = (0, 1)$ in
  `exists_distOrderConj_not_asymp_zero_printed`.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory Set
open scoped Topology

/-! ### 1. Section 1 & Example 3.3: Time-Fractional Telegraph Equation (``) -/

/-- Exact Mittag-Leffler formula for the time-fractional telegraph variance:
$\mathrm{Var}[X_\alpha(t)] = 2\nu t^{2\alpha} E_{\alpha, 2\alpha + 1}(-\eta t^\alpha)$ for
$0 < \alpha < 1$, $\eta > 0$, $\nu \ge 0$, and $t \ge 0$ (Section 1, lines 127–131). -/
theorem telegraphVariance_rlKernel {α η ν : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 < η) (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    telegraphVariance η ν (rlKernel α) t =
      2 * ν * t ^ (2 * α) * Real.mittagLeffler α (2 * α + 1) (-η * t ^ α) := by
  rw [(isPCKernelPair_rlKernel hα₀ hα₁).telegraphVariance_eq_two_mul_nu_conv hη hν ht,
    two_mul_nu_conv_rlKernel_scalarResolvent hα₀ hα₁ hη.le ht]

/-- Long-time asymptotic growth of the time-fractional telegraph variance:
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} \frac{t^\alpha}{\Gamma(1 + \alpha)}$ as $t \to \infty$
(Example 3.3, ``). -/
theorem telegraphVariance_rlKernel_asymp_atTop {α η ν : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (rlKernel α) ~[atTop]
      fun t ↦ (2 * ν / η) * (t ^ α / Real.Gamma (1 + α)) := by
  have hinv_eq : (fun t : ℝ ↦ realLaplaceTransform (rlKernel α) t⁻¹) =ᶠ[atTop]
      fun t : ℝ ↦ t ^ α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [realLaplaceTransform_rlKernel hα₀ (inv_pos.mpr ht), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_neg]
  have hrv : IsRegularlyVarying (fun t ↦ realLaplaceTransform (rlKernel α) t⁻¹) α :=
    (isRegularlyVarying_rpow α).congr hinv_eq.symm
  have hasymp := (isPCKernelPair_rlKernel hα₀ hα₁).telegraphVariance_asymp_atTop_of_pos_index
    hη hν hα₀ hrv
  refine hasymp.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [hinv_eq] with t ht
  rw [ht]
  ring

/-- Short-time asymptotic behavior of the time-fractional telegraph variance:
$\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2\alpha}}{\Gamma(1 + 2\alpha)}$ as $t \to 0^+$
(Example 3.3, ``). -/
theorem telegraphVariance_rlKernel_asymp_zero {α η ν : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (rlKernel α) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (2 * α) / Real.Gamma (1 + 2 * α)) := by
  have hlap_eq : realLaplaceTransform (rlKernel α) =ᶠ[atTop] fun s : ℝ ↦ s ^ (-α) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact realLaplaceTransform_rlKernel hα₀ hs
  have hrv : IsRegularlyVarying (realLaplaceTransform (rlKernel α)) (-α) :=
    (isRegularlyVarying_rpow (-α)).congr hlap_eq.symm
  have hasymp := (isPCKernelPair_rlKernel hα₀ hα₁).telegraphVariance_asymp_zero
    hη hν (by linarith : -α < 1 / 2) hrv
  refine hasymp.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [realLaplaceTransform_rlKernel hα₀ (inv_pos.mpr ht), Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_two (t ^ α), ← Real.rpow_mul ht.le,
    mul_comm α 2, show 1 - 2 * (-α) = 1 + 2 * α by ring]
  ring

/-! ### 2. Example 3.4: Sum of Two Fractional Derivatives (``) -/

/-- Long-time asymptotic growth of the telegraph variance for the two-term fractional kernel
$k = g_{1 - \alpha} + g_{1 - \beta}$ ($0 < \alpha < \beta < 1$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} \frac{t^\alpha}{\Gamma(1 + \alpha)}$ as $t \to \infty$
(Example 3.4, ``). -/
theorem telegraphVariance_twoFracConj_asymp_atTop {α β η ν : ℝ} (hα₀ : 0 < α) (hαβ : α < β)
    (hβ₁ : β < 1) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (twoFracConj α β) ~[atTop]
      fun t ↦ (2 * ν / η) * (t ^ α / Real.Gamma (1 + α)) := by
  obtain ⟨-, -, hpc, -, -, -, hasymp_top, -, hrv_top, -⟩ := ex_two_frac_pair hα₀ hαβ hβ₁
  have hasymp := hpc.telegraphVariance_asymp_atTop_of_pos_index hη hν hα₀ hrv_top
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / (η * Real.Gamma (1 + α)))).mul hasymp_top)).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; ring))

/-- Short-time asymptotic behavior of the telegraph variance for the two-term fractional kernel
$k = g_{1 - \alpha} + g_{1 - \beta}$ ($0 < \alpha < \beta < 1$):
$\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2\beta}}{\Gamma(1 + 2\beta)}$ as $t \to 0^+$
(Example 3.4, ``). -/
theorem telegraphVariance_twoFracConj_asymp_zero {α β η ν : ℝ} (hα₀ : 0 < α) (hαβ : α < β)
    (hβ₁ : β < 1) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (twoFracConj α β) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (2 * β) / Real.Gamma (1 + 2 * β)) := by
  obtain ⟨-, -, hpc, -, -, hasymp_zero, -, hrv_s, -, -⟩ := ex_two_frac_pair hα₀ hαβ hβ₁
  have hβ₀ : 0 < β := hα₀.trans hαβ
  have hasymp := hpc.telegraphVariance_asymp_zero hη hν (by linarith : -β < 1 / 2) hrv_s
  have hsq : (fun t ↦ realLaplaceTransform (twoFracConj α β) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ t ^ (2 * β) := by
    refine ((hasymp_zero.mul hasymp_zero).congr_left (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        dsimp only [Pi.mul_apply]
        rw [← sq, ← Real.rpow_two (t ^ β), ← Real.rpow_mul ht.le, mul_comm β 2])
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (-β)))).mul hsq)).congr_right
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [show 1 - 2 * (-β) = 1 + 2 * β by ring]; ring)

/-! ### 3. Example 3.5: Mittag-Leffler Weight (``) -/

/-- Long-time asymptotic growth of the telegraph variance for the Mittag-Leffler weighted kernel
`mlWeightKernel α β ω` ($0 < \alpha \le \beta < 1$, $\omega > 0$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta}
\frac{\omega t^{\alpha + 1 - \beta}}{\Gamma(2 + \alpha - \beta)}$ as $t \to \infty$
(Example 3.5, ``). -/
theorem telegraphVariance_mlWeightConj_asymp_atTop {α β ω η ν : ℝ} (hα₀ : 0 < α) (hαβ : α ≤ β)
    (hβ₁ : β < 1) (hω : 0 < ω) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (mlWeightConj α β ω) ~[atTop]
      fun t ↦ (2 * ν / η) * (ω * t ^ (α + 1 - β) / Real.Gamma (2 + α - β)) := by
  obtain ⟨-, -, -, -, hpc, -, -, -, -, hasymp_top, -, hrv_top, -⟩ :=
    isPCKernelPair_mlWeightKernel hα₀ hαβ hβ₁ hω
  have hasymp := hpc.telegraphVariance_asymp_atTop_of_pos_index hη hν (by linarith) hrv_top
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / (η * Real.Gamma (1 + (1 + α - β))))).mul hasymp_top)).congr_right
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]
        rw [show 1 + (1 + α - β) = 2 + α - β by ring, show 1 + α - β = α + 1 - β by ring]
        ring)

/-- Repaired short-time asymptotic behavior of the telegraph variance for the Mittag-Leffler
weighted kernel `mlWeightKernel α β ω` ($0 < \alpha \le \beta < 1$, $\omega > 0$):
$\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2 - 2\beta}}{\Gamma(3 - 2\beta)}$ as $t \to 0^+$.
(The source prints denominator $\Gamma(2 + \alpha - \beta)$ at line 318.) -/
theorem telegraphVariance_mlWeightConj_asymp_zero {α β ω η ν : ℝ} (hα₀ : 0 < α) (hαβ : α ≤ β)
    (hβ₁ : β < 1) (hω : 0 < ω) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (mlWeightConj α β ω) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (2 - 2 * β) / Real.Gamma (3 - 2 * β)) := by
  obtain ⟨-, -, -, -, hpc, -, -, -, hasymp_zero, -, hrv_s, -, -⟩ :=
    isPCKernelPair_mlWeightKernel hα₀ hαβ hβ₁ hω
  have hβ₀ : 0 < β := hα₀.trans_le hαβ
  have hasymp := hpc.telegraphVariance_asymp_zero hη hν (by linarith : β - 1 < 1 / 2) hrv_s
  have hsq : (fun t ↦ realLaplaceTransform (mlWeightConj α β ω) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ t ^ (2 - 2 * β) := by
    refine ((hasymp_zero.mul hasymp_zero).congr_left (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        dsimp only [Pi.mul_apply]
        rw [← sq, ← Real.rpow_two (t ^ (1 - β)), ← Real.rpow_mul ht.le,
          show (1 - β) * 2 = 2 - 2 * β by ring])
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (β - 1)))).mul hsq)).congr_right
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [show 1 - 2 * (β - 1) = 3 - 2 * β by ring]; ring)

/-- Refutation of the printed short-time asymptotic formula in Example 3.5 (``,
line 318) whenever $\Gamma(3 - 2\beta) \ne \Gamma(2 + \alpha - \beta)$. -/
theorem telegraphVariance_mlWeightConj_not_asymp_zero_printed {α β ω η ν : ℝ}
    (hα₀ : 0 < α) (hαβ : α ≤ β) (hβ₁ : β < 1) (hω : 0 < ω) (hη : 0 < η) (hν : 0 < ν)
    (hne : Real.Gamma (3 - 2 * β) ≠ Real.Gamma (2 + α - β)) :
    ¬ (telegraphVariance η ν (mlWeightConj α β ω) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (2 - 2 * β) / Real.Gamma (2 + α - β))) := by
  intro hprinted
  have heq := (telegraphVariance_mlWeightConj_asymp_zero hα₀ hαβ hβ₁ hω hη hν).symm.trans hprinted
  have hpos_den : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2 * ν * (t ^ (2 - 2 * β) / Real.Gamma (2 + α - β)) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    have hG : 0 < Real.Gamma (2 + α - β) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hlim := (isEquivalent_iff_tendsto_one hpos_den).mp heq
  have hconst : Tendsto (fun _ : ℝ ↦ Real.Gamma (2 + α - β) / Real.Gamma (3 - 2 * β))
      (𝓝[>] 0) (𝓝 1) := by
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
    have hpow_ne : t ^ (2 - 2 * β) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hG1 : Real.Gamma (3 - 2 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (2 + α - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Pi.div_apply]
    field_simp [hν.ne', hpow_ne, hG1, hG2]
  have h1 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact hne ((div_eq_one_iff_eq (Real.Gamma_pos_of_pos (by linarith)).ne').mp h1).symm

/-- Concrete witness refuting the printed short-time asymptotic denominator in Example 3.5
(``, line 318) at $(\alpha, \beta, \omega) = (1/4, 1/4, 1)$. -/
theorem exists_mlWeightConj_not_asymp_zero_printed {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) :
    ∃ α β ω : ℝ, 0 < α ∧ α ≤ β ∧ β < 1 ∧ 0 < ω ∧
      ¬ (telegraphVariance η ν (mlWeightConj α β ω) ~[𝓝[>] 0]
        fun t ↦ 2 * ν * (t ^ (2 - 2 * β) / Real.Gamma (2 + α - β))) := by
  refine ⟨1 / 4, 1 / 4, 1, by norm_num, le_rfl, by norm_num, zero_lt_one, ?_⟩
  refine telegraphVariance_mlWeightConj_not_asymp_zero_printed
    (by norm_num) le_rfl (by norm_num) zero_lt_one hη hν ?_
  have hG2 : Real.Gamma (2 + (1 / 4 : ℝ) - 1 / 4) = 1 := by
    rw [show (2 + (1 / 4 : ℝ) - 1 / 4) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  have hG52 : Real.Gamma (3 - 2 * (1 / 4 : ℝ)) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 - 2 * (1 / 4 : ℝ)) = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsqrt : (4 / 3 : ℝ) < Real.sqrt Real.pi :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [Real.pi_gt_three])
  rw [hG2, hG52]
  linarith

/-! ### 4. Example 3.6 & Remark 3.7: Distributed Order (``) -/

/-- Long-time asymptotic growth of the telegraph variance for the distributed-order kernel
$k(t) = \int_a^b g_\alpha(t)\,\mathrm{d}\alpha$ ($0 \le a < b \le 1$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} \frac{t^{1 - b} \log t}{\Gamma(2 - b)}$ as $t \to \infty$
(Example 3.6, ``). -/
theorem telegraphVariance_distOrderConj_asymp_atTop {a b η ν : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (distOrderConj a b) ~[atTop]
      fun t ↦ (2 * ν / η) * (t ^ (1 - b) * Real.log t / Real.Gamma (2 - b)) := by
  obtain ⟨-, -, -, -, hpc, -, -, -, -, hasymp_top, -, hrv_top, hnot_int⟩ :=
    ex_dist_order_pair ha hab hb
  have hasymp := hpc.telegraphVariance_asymp_atTop hη hν (by linarith : -1 < 1 - b)
    hrv_top hnot_int
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / (η * Real.Gamma (1 + (1 - b))))).mul hasymp_top)).congr_right
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]; rw [show 1 + (1 - b) = 2 - b by ring]; ring)

/-- Logarithmic long-time variance regime in Remark 3.7 (``): at $b = 1$ with
$0 \le a < 1$, $\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} \log t$ as $t \to \infty$. -/
theorem telegraphVariance_distOrderConj_b_one_asymp_atTop {a η ν : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (distOrderConj a 1) ~[atTop] fun t ↦ (2 * ν / η) * Real.log t := by
  refine (telegraphVariance_distOrderConj_asymp_atTop ha ha₁ le_rfl hη hν).congr_right
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul, show (2 - 1 : ℝ) = 1 by norm_num, Real.Gamma_one, div_one]

/-- Repaired short-time asymptotic behavior of the telegraph variance for the distributed-order
kernel `distOrderKernel a b` ($0 \le a < b \le 1$):
$\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2 - 2a} (\log t)^2}{\Gamma(3 - 2a)}$ as $t \to 0^+$.
(The source prints $2\nu t^{1 + b - 2a} (\log t)^2 / \Gamma(2 - b)$ at line 330.) -/
theorem telegraphVariance_distOrderConj_asymp_zero {a b η ν : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (distOrderConj a b) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (2 - 2 * a) * Real.log t ^ 2 / Real.Gamma (3 - 2 * a)) := by
  obtain ⟨-, -, -, -, hpc, -, -, -, hasymp_zero, -, hrv_s, -, -⟩ := ex_dist_order_pair ha hab hb
  have ha₁ : a < 1 := hab.trans_le hb
  have hasymp := hpc.telegraphVariance_asymp_zero hη hν (by linarith : a - 1 < 1 / 2) hrv_s
  have hsq : (fun t ↦ realLaplaceTransform (distOrderConj a b) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ t ^ (2 - 2 * a) * Real.log t ^ 2 := by
    refine ((hasymp_zero.mul hasymp_zero).congr_left (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        dsimp only [Pi.mul_apply]
        rw [← sq, mul_pow, ← Real.rpow_two (t ^ (1 - a)), ← Real.rpow_mul ht.le,
          show (1 - a) * 2 = 2 - 2 * a by ring, Real.log_inv, neg_sq])
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (a - 1)))).mul hsq)).congr_right
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [show 1 - 2 * (a - 1) = 3 - 2 * a by ring]; ring)

/-- Refutation of the printed short-time asymptotic formula in Example 3.6 (``,
line 330) whenever $b < 1$ or $\Gamma(3 - 2a) \ne \Gamma(2 - b)$. -/
theorem telegraphVariance_distOrderConj_not_asymp_zero_printed {a b η ν : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hη : 0 < η) (hν : 0 < ν)
    (hne : b < 1 ∨ Real.Gamma (3 - 2 * a) ≠ Real.Gamma (2 - b)) :
    ¬ (telegraphVariance η ν (distOrderConj a b) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * (t ^ (1 + b - 2 * a) * Real.log t ^ 2 / Real.Gamma (2 - b))) := by
  intro hprinted
  have ha₁ : a < 1 := hab.trans_le hb
  have heq := (telegraphVariance_distOrderConj_asymp_zero ha hab hb hη hν).symm.trans hprinted
  have hpos_den : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2 * ν * (t ^ (1 + b - 2 * a) * Real.log t ^ 2 / Real.Gamma (2 - b)) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hlog : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
    have hG : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hν.ne')
      (div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ht.1 _).ne' (pow_ne_zero 2 hlog)) hG.ne')
  have hlim := (isEquivalent_iff_tendsto_one hpos_den).mp heq
  have hratio : Tendsto
      (fun t : ℝ ↦ (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) * t ^ (1 - b))
      (𝓝[>] 0) (𝓝 1) := by
    refine hlim.congr' (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hlog : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
    have hG1 : Real.Gamma (3 - 2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (2 - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpow1 : t ^ (2 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    have hpow2 : t ^ (1 + b - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    have hpow_div : t ^ (2 - 2 * a) / t ^ (1 + b - 2 * a) = t ^ (1 - b) := by
      rw [← Real.rpow_sub ht.1]; congr 1; ring
    change (2 * ν * (t ^ (2 - 2 * a) * Real.log t ^ 2 / Real.Gamma (3 - 2 * a))) /
        (2 * ν * (t ^ (1 + b - 2 * a) * Real.log t ^ 2 / Real.Gamma (2 - b))) =
      (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) * t ^ (1 - b)
    calc (2 * ν * (t ^ (2 - 2 * a) * Real.log t ^ 2 / Real.Gamma (3 - 2 * a))) /
          (2 * ν * (t ^ (1 + b - 2 * a) * Real.log t ^ 2 / Real.Gamma (2 - b)))
        = (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) *
            (t ^ (2 - 2 * a) / t ^ (1 + b - 2 * a)) := by
          field_simp [hν.ne', hlog, hG1, hG2, hpow1, hpow2]
      _ = (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) * t ^ (1 - b) := by rw [hpow_div]
  rcases hne with hb_lt | hG_ne
  · have hzero : Tendsto
        (fun t : ℝ ↦ (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) * t ^ (1 - b))
        (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ ↦ t ^ (1 - b)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hb_lt).ne'] using
          ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).rpow_const
            (Or.inr (sub_pos.mpr hb_lt).le)).tendsto
      simpa only [mul_zero] using
        hp.const_mul (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a))
    exact one_ne_zero (tendsto_nhds_unique hratio hzero)
  · rcases eq_or_lt_of_le hb with rfl | hb_lt
    · have hconst : Tendsto (fun _ : ℝ ↦ Real.Gamma (2 - 1) / Real.Gamma (3 - 2 * a))
          (𝓝[>] 0) (𝓝 1) :=
        hratio.congr (fun t ↦ by simp)
      have h1 := tendsto_nhds_unique tendsto_const_nhds hconst
      exact hG_ne ((div_eq_one_iff_eq (Real.Gamma_pos_of_pos (by linarith)).ne').mp h1).symm
    · have hp : Tendsto (fun t : ℝ ↦ t ^ (1 - b)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hb_lt).ne'] using
          ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).rpow_const
            (Or.inr (sub_pos.mpr hb_lt).le)).tendsto
      have hzero : Tendsto
          (fun t : ℝ ↦ (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a)) * t ^ (1 - b))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          hp.const_mul (Real.Gamma (2 - b) / Real.Gamma (3 - 2 * a))
      exact one_ne_zero (tendsto_nhds_unique hratio hzero)

/-- Concrete witness refuting the printed short-time asymptotic formula in Example 3.6
(``, line 330) at $(a, b) = (0, 1)$, where $\Gamma(3) = 2 \ne 1 = \Gamma(1)$. -/
theorem exists_distOrderConj_not_asymp_zero_printed {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ¬ (telegraphVariance η ν (distOrderConj a b) ~[𝓝[>] 0]
        fun t ↦ 2 * ν * (t ^ (1 + b - 2 * a) * Real.log t ^ 2 / Real.Gamma (2 - b))) := by
  refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, ?_⟩
  refine telegraphVariance_distOrderConj_not_asymp_zero_printed
    le_rfl zero_lt_one le_rfl hη hν (Or.inr ?_)
  have hG3 : Real.Gamma (3 - 2 * (0 : ℝ)) = 2 := by
    rw [show (3 - 2 * (0 : ℝ)) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG1 : Real.Gamma (2 - (1 : ℝ)) = 1 := by
    rw [show (2 - (1 : ℝ)) = 1 by norm_num, Real.Gamma_one]
  rw [hG3, hG1]
  norm_num

/-! ### 5. Example 3.8: Iterated Distributed-Order Kernels (``) -/

/-- Long-time asymptotic growth of the telegraph variance for the iterated distributed-order
pair $(\theta_n, \zeta_n)$ ($n \ge 1$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} (\log t)^n$ as $t \to \infty$
(Example 3.8, ``). -/
theorem telegraphVariance_thetaConj_asymp_atTop {n : ℕ} (hn : 1 ≤ n) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (thetaConj n) ~[atTop] fun t ↦ (2 * ν / η) * Real.log t ^ n := by
  obtain ⟨-, -, -, -, hpc, -, -, hasymp_top, -, hsv_top, hnot_int⟩ := ex_theta_pair hn
  have hasymp := hpc.telegraphVariance_asymp_atTop hη hν (by norm_num : (-1 : ℝ) < 0)
    hsv_top.isRegularlyVarying hnot_int
  simp only [add_zero, Real.Gamma_one, mul_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * ν / η)).mul hasymp_top)

/-- Short-time asymptotic behavior of the telegraph variance for the iterated distributed-order
pair $(\theta_n, \zeta_n)$ ($n \ge 1$):
$\mathrm{Var}[X(t)] \sim \nu ((n - 1)!)^2 (t \log t)^2$ as $t \to 0^+$
(Example 3.8, ``). -/
theorem telegraphVariance_thetaConj_asymp_zero {n : ℕ} (hn : 1 ≤ n) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (thetaConj n) ~[𝓝[>] 0]
      fun t ↦ ν * (((n - 1).factorial : ℝ) ^ 2 * (t * Real.log t) ^ 2) := by
  obtain ⟨-, -, -, -, hpc, -, hasymp_zero, -, hrv_s, -, -⟩ := ex_theta_pair hn
  have hasymp := hpc.telegraphVariance_asymp_zero hη hν (by norm_num : (-1 : ℝ) < 1 / 2) hrv_s
  have hG : Real.Gamma (1 - 2 * (-1 : ℝ)) = 2 := by
    rw [show (1 - 2 * (-1 : ℝ)) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsq : (fun t ↦ realLaplaceTransform (thetaConj n) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ ((n - 1).factorial : ℝ) ^ 2 * (t * Real.log t) ^ 2 := by
    refine ((hasymp_zero.mul hasymp_zero).congr_left (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]
        rw [← sq, mul_pow, mul_pow, Real.log_inv, neg_sq, ← mul_pow])
  refine (hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (-1 : ℝ)))).mul hsq)).congr_right
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]; rw [hG]; ring)

end Papers.arxiv_2101_07323
