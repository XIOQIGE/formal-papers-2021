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

public import Papers.arxiv_2101_07323.TelegraphVariance
public import Papers.arxiv_2101_07323.UltraslowKernels

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ultraslow Iterated-Logarithm Telegraph Variance Examples

Formalization of the iterated-logarithm and fractional-logarithmic telegraph variance examples
and main introduction synthesis results in `arXiv:2101.07323v1`, proved under standard Lean
axioms:

- Example 3.12 (``): long-time and short-time asymptotics and strictly
  sublogarithmic growth (`=o[atTop] Real.log`) for the fractional-logarithmic pair
  $(\phi_1^\delta, \psi_1^\delta)$ (`telegraphVariance_ultraslowBaseConj_asymp_atTop`,
  `telegraphVariance_ultraslowBaseConj_asymp_zero`,
  `telegraphVariance_ultraslowBaseConj_isLittleO_log`).
- Example 3.15 (``): long-time and short-time asymptotics and strictly
  sublogarithmic growth for the iterated-logarithm pair $(\phi_n, \psi_n)$
  (`telegraphVariance_ultraslowConj_asymp_atTop`, `telegraphVariance_ultraslowConj_asymp_zero`,
  `telegraphVariance_ultraslowConj_isLittleO_log`).
- Example 3.17 (``): long-time and short-time asymptotics and strictly
  sublogarithmic growth for the fractional iterated-logarithm pair
  $(\phi_n^\delta, \psi_n^\delta)$ (`telegraphVariance_ultraslowPowerConj_asymp_atTop`,
  `telegraphVariance_ultraslowPowerConj_asymp_zero`,
  `telegraphVariance_ultraslowPowerConj_isLittleO_log`).
- Main introduction synthesis theorems (Section 1, lines 146–147, and Section 3):
  `exists_pcKernelPair_telegraphVariance_isLittleO_log` and
  `exists_pcKernelPair_telegraphVariance_asymp_iterLog_rpow`.

## Main declarations

- `Papers.arxiv_2101_07323.telegraphVariance_ultraslowBaseConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowBaseConj_asymp_zero`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowBaseConj_isLittleO_log`
- `Papers.arxiv_2101_07323.telegraphVariance_ultraslowConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowConj_asymp_zero`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowConj_isLittleO_log`
- `Papers.arxiv_2101_07323.telegraphVariance_ultraslowPowerConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowPowerConj_asymp_zero`,
  `Papers.arxiv_2101_07323.telegraphVariance_ultraslowPowerConj_isLittleO_log`
- `Papers.arxiv_2101_07323.exists_pcKernelPair_telegraphVariance_isLittleO_log`,
  `Papers.arxiv_2101_07323.exists_pcKernelPair_telegraphVariance_asymp_iterLog_rpow`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (lines 146–147) and Section 3: existence of $(\mathcal{PC})$ kernel pairs with
  strictly sublogarithmic telegraph variance.
- Section 3 (``, lines 487–511): telegraph variance asymptotics for
  $(\phi_1^\delta, \psi_1^\delta)$ with $\delta \in (0, 1]$ (generalizing $n = 1$ in
  Examples 3.15 and 3.17 where the long-time and short-time asymptotic formulas remain valid).
- Section 3 (``, lines 598–634): telegraph variance asymptotics for
  $(\phi_n, \psi_n)$ ($n \ge 1$, strictly sublogarithmic for $n \ge 2$).
- Section 3 (``, lines 668–681): telegraph variance asymptotics for
  $(\phi_n^\delta, \psi_n^\delta)$ ($n \ge 1$, $\delta \in (0, 1]$, strictly sublogarithmic for
  $n \ge 2$ or $\delta < 1$).

## Source notes

In `arXiv:2101.07323v1`, Example 3.17 (line 669) contains a minor notational typo writing
$(\phi_n, \psi_n)$ in place of $(\phi_n^\delta, \psi_n^\delta)$ given in Corollary 3.16.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory Set
open scoped Topology

/-! ### 1. Asymptotic Rate Helpers -/

private lemma iterLog_isLittleO_log {n : ℕ} (hn : 2 ≤ n) : iterLog n =o[atTop] Real.log := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h2 | hgt
    · cases h2
      refine (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).congr_left ?_
      intro t
      rw [iterLog_succ_apply, iterLog_one]
      rfl
    · have ih' := ih (Nat.le_of_lt_succ hgt)
      have hstep : iterLog (n + 1) =o[atTop] iterLog n :=
        (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_iterLog_atTop n)).congr_left fun t ↦
          (iterLog_succ_apply n t).symm
      exact hstep.trans ih'

private lemma rpow_isLittleO_id {δ : ℝ} (hδ : δ < 1) :
    (fun x : ℝ ↦ x ^ δ) =o[atTop] id := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ δ / x) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (δ - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hδ)
    refine hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    rw [Real.rpow_sub hx, Real.rpow_one]
  exact isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx h0 ↦
    absurd h0 hx.ne') |>.mpr h1

private lemma iterLog_rpow_isLittleO_log {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₁ : δ ≤ 1) (hslow : 2 ≤ n ∨ δ < 1) :
    (fun t ↦ iterLog n t ^ δ) =o[atTop] Real.log := by
  rcases hslow with hn2 | hδlt
  · have hbig : (fun t ↦ iterLog n t ^ δ) =O[atTop] iterLog n := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [(tendsto_iterLog_atTop n).eventually_ge_atTop 1] with t ht
      have hle : iterLog n t ^ δ ≤ iterLog n t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht hδ₁
      rw [Real.rpow_one] at hle
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) δ),
        Real.norm_of_nonneg (zero_le_one.trans ht), one_mul]
      exact hle
    exact hbig.trans_isLittleO (iterLog_isLittleO_log hn2)
  · have ho_n := (rpow_isLittleO_id hδlt).comp_tendsto (tendsto_iterLog_atTop n)
    rcases eq_or_lt_of_le hn with rfl | hn_gt
    · exact ho_n.congr_right fun t ↦ iterLog_one t
    · exact ho_n.trans_isBigO (iterLog_isLittleO_log hn_gt).isBigO

/-! ### 2. Example 3.12: Fractional-Logarithmic Pair $(\phi_1^\delta, \psi_1^\delta)$ -/

/-- Long-time asymptotic growth of the telegraph variance for the fractional-logarithmic pair
$(\phi_1^\delta, \psi_1^\delta)$ ($\delta \in (0, 1]$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} (\log t)^\delta$ as $t \to \infty$ (Example 3.12). -/
theorem telegraphVariance_ultraslowBaseConj_asymp_atTop {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    telegraphVariance η ν (ultraslowBaseConj δ) ~[atTop]
      fun t ↦ (2 * ν / η) * Real.log t ^ δ := by
  have hasymp := (isPCKernelPair_ultraslowBasePair hδ₀ hδ₁).telegraphVariance_asymp_atTop hη hν
    (by norm_num : (-1 : ℝ) < 0)
    (isSlowlyVarying_laplace_inv_ultraslowBaseConj hδ₀ hδ₁).isRegularlyVarying
    (not_integrableOn_ultraslowBaseConj hδ₀ hδ₁)
  simp only [add_zero, Real.Gamma_one, mul_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * ν / η)).mul
    (isEquivalent_laplace_ultraslowBaseConj_atTop hδ₀ hδ₁))

/-- Short-time asymptotic behavior of the telegraph variance for the fractional-logarithmic pair
$(\phi_1^\delta, \psi_1^\delta)$ ($\delta \in (0, 1]$):
$\mathrm{Var}[X(t)] \sim 2\nu \frac{(t \log(t^{-1}))^{2\delta}}{\Gamma(1 + 2\delta)}$ as
$t \to 0^+$ (Example 3.12). -/
theorem telegraphVariance_ultraslowBaseConj_asymp_zero {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    telegraphVariance η ν (ultraslowBaseConj δ) ~[𝓝[>] 0]
      fun t ↦ 2 * ν * ((t * Real.log t⁻¹) ^ (2 * δ) / Real.Gamma (1 + 2 * δ)) := by
  have hasymp := (isPCKernelPair_ultraslowBasePair hδ₀ hδ₁).telegraphVariance_asymp_zero hη hν
    (by linarith : -δ < 1 / 2) (isRegularlyVarying_laplace_ultraslowBaseConj hδ₀ hδ₁)
  have hsq : (fun t ↦ realLaplaceTransform (ultraslowBaseConj δ) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ (t * Real.log t⁻¹) ^ (2 * δ) := by
    have h0 := isEquivalent_laplace_ultraslowBaseConj_nhdsGT_zero hδ₀ hδ₁
    refine ((h0.mul h0).congr_left (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hinv_gt : 1 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2]
    have hlog : 0 ≤ Real.log t⁻¹ := (Real.log_pos hinv_gt).le
    dsimp only [mem_ofPred_eq, Pi.mul_apply]
    rw [← sq, ← Real.rpow_two ((t * Real.log t⁻¹) ^ δ),
      ← Real.rpow_mul (mul_nonneg ht.1.le hlog), mul_comm δ 2]
  have hcomb := hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (-δ)))).mul hsq)
  refine hcomb.congr_right (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [show 1 - 2 * (-δ) = 1 + 2 * δ by ring]
  ring

/-- Strictly sublogarithmic telegraph variance $\mathrm{Var}[X(t)] = o(\log t)$ as $t \to \infty$
for $(\phi_1^\delta, \psi_1^\delta)$ with $0 < \delta < 1$. -/
theorem telegraphVariance_ultraslowBaseConj_isLittleO_log {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    telegraphVariance η ν (ultraslowBaseConj δ) =o[atTop] Real.log := by
  have hasymp := telegraphVariance_ultraslowBaseConj_asymp_atTop hη hν hδ₀ hδ₁.le
  exact hasymp.isBigO.trans_isLittleO
    (((rpow_isLittleO_id hδ₁).comp_tendsto Real.tendsto_log_atTop).const_mul_left (2 * ν / η))

/-! ### 3. Example 3.15: Iterated-Logarithm Pair $(\phi_n, \psi_n)$ -/

/-- Long-time asymptotic growth of the telegraph variance for the iterated-logarithm pair
$(\phi_n, \psi_n)$ ($n \ge 1$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} \log^{[n]}(t)$ as $t \to \infty$ (Example 3.15). -/
theorem telegraphVariance_ultraslowConj_asymp_atTop {n : ℕ} (hn : 1 ≤ n) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (ultraslowConj n) ~[atTop] fun t ↦ (2 * ν / η) * iterLog n t := by
  have hasymp := (isPCKernelPair_ultraslowPair hn).telegraphVariance_asymp_atTop hη hν
    (by norm_num : (-1 : ℝ) < 0)
    (isSlowlyVarying_laplace_inv_ultraslowConj hn).isRegularlyVarying
    (not_integrableOn_ultraslowConj hn)
  simp only [add_zero, Real.Gamma_one, mul_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * ν / η)).mul
    (isEquivalent_laplace_ultraslowConj_atTop hn))

/-- Short-time asymptotic behavior of the telegraph variance for the iterated-logarithm pair
$(\phi_n, \psi_n)$ ($n \ge 1$):
$\mathrm{Var}[X(t)] \sim \nu t^2 (\log(t^{-1}))^{2n}$ as $t \to 0^+$ (Example 3.15). -/
theorem telegraphVariance_ultraslowConj_asymp_zero {n : ℕ} (hn : 1 ≤ n) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (ultraslowConj n) ~[𝓝[>] 0]
      fun t ↦ ν * (t ^ 2 * Real.log t⁻¹ ^ (2 * n)) := by
  have hasymp := (isPCKernelPair_ultraslowPair hn).telegraphVariance_asymp_zero hη hν
    (by norm_num : (-1 : ℝ) < 1 / 2) (isRegularlyVarying_laplace_ultraslowConj hn)
  have hG : Real.Gamma (1 - 2 * (-1 : ℝ)) = 2 := by
    rw [show (1 - 2 * (-1 : ℝ)) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsq : (fun t ↦ realLaplaceTransform (ultraslowConj n) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ t ^ 2 * Real.log t⁻¹ ^ (2 * n) := by
    have h0 := isEquivalent_laplace_ultraslowConj_nhdsGT_zero hn
    refine ((h0.mul h0).congr_left (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← sq, mul_pow, ← pow_mul, mul_comm n 2]
  have hcomb := hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (-1 : ℝ)))).mul hsq)
  refine hcomb.congr_right (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [hG]
  ring

/-- Strictly sublogarithmic telegraph variance $\mathrm{Var}[X(t)] = o(\log t)$ as $t \to \infty$
for $(\phi_n, \psi_n)$ whenever $n \ge 2$ (Example 3.15). -/
theorem telegraphVariance_ultraslowConj_isLittleO_log {n : ℕ} (hn : 2 ≤ n) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    telegraphVariance η ν (ultraslowConj n) =o[atTop] Real.log := by
  have hasymp := telegraphVariance_ultraslowConj_asymp_atTop (by omega : 1 ≤ n) hη hν
  exact hasymp.isBigO.trans_isLittleO ((iterLog_isLittleO_log hn).const_mul_left (2 * ν / η))

/-! ### 4. Example 3.17: Fractional Iterated-Logarithm Pair $(\phi_n^\delta, \psi_n^\delta)$ -/

/-- Long-time asymptotic growth of the telegraph variance for the fractional iterated-logarithm
pair $(\phi_n^\delta, \psi_n^\delta)$ ($n \ge 1$, $\delta \in (0, 1]$):
$\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta} (\log^{[n]}(t))^\delta$ as $t \to \infty$
(Example 3.17). -/
theorem telegraphVariance_ultraslowPowerConj_asymp_atTop {n : ℕ} (hn : 1 ≤ n) {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    telegraphVariance η ν (ultraslowPowerConj n δ) ~[atTop]
      fun t ↦ (2 * ν / η) * iterLog n t ^ δ := by
  have hasymp :=
    (isPCKernelPair_ultraslowPowerPair hn hδ₀ hδ₁).telegraphVariance_asymp_atTop hη hν
    (by norm_num : (-1 : ℝ) < 0)
    (isSlowlyVarying_laplace_inv_ultraslowPowerConj hn hδ₀ hδ₁).isRegularlyVarying
    (not_integrableOn_ultraslowPowerConj hn hδ₀ hδ₁)
  simp only [add_zero, Real.Gamma_one, mul_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * ν / η)).mul
    (isEquivalent_laplace_ultraslowPowerConj_atTop hn hδ₀ hδ₁))

/-- Short-time asymptotic behavior of the telegraph variance for the fractional iterated-logarithm
pair $(\phi_n^\delta, \psi_n^\delta)$ ($n \ge 1$, $\delta \in (0, 1]$):
$\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2\delta} (\log(t^{-1}))^{2n\delta}}{\Gamma(1 + 2\delta)}$
as $t \to 0^+$ (Example 3.17). -/
theorem telegraphVariance_ultraslowPowerConj_asymp_zero {n : ℕ} (hn : 1 ≤ n) {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    telegraphVariance η ν (ultraslowPowerConj n δ) ~[𝓝[>] 0]
      fun t ↦ 2 * ν *
        (t ^ (2 * δ) * Real.log t⁻¹ ^ (2 * (n : ℝ) * δ) / Real.Gamma (1 + 2 * δ)) := by
  have hasymp :=
    (isPCKernelPair_ultraslowPowerPair hn hδ₀ hδ₁).telegraphVariance_asymp_zero hη hν
    (by linarith : -δ < 1 / 2) (isRegularlyVarying_laplace_ultraslowPowerConj hn hδ₀ hδ₁)
  have hsq : (fun t ↦ realLaplaceTransform (ultraslowPowerConj n δ) t⁻¹ ^ 2) ~[𝓝[>] 0]
      fun t ↦ t ^ (2 * δ) * Real.log t⁻¹ ^ (2 * (n : ℝ) * δ) := by
    have h0 := isEquivalent_laplace_ultraslowPowerConj_nhdsGT_zero hn hδ₀ hδ₁
    refine ((h0.mul h0).congr_left (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply]; exact (sq _).symm)).congr_right
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have hinv_gt : 1 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht.1]; linarith [ht.2]
    have hlog : 0 ≤ Real.log t⁻¹ := (Real.log_pos hinv_gt).le
    dsimp only [mem_ofPred_eq, Pi.mul_apply]
    rw [← sq, mul_pow, ← Real.rpow_two (t ^ δ), ← Real.rpow_mul ht.1.le, mul_comm δ 2,
      ← Real.rpow_two (Real.log t⁻¹ ^ (δ * (n : ℝ))), ← Real.rpow_mul hlog,
      show δ * (n : ℝ) * 2 = 2 * (n : ℝ) * δ by ring]
  have hcomb := hasymp.trans ((IsEquivalent.refl
    (u := fun _ ↦ 2 * ν / Real.Gamma (1 - 2 * (-δ)))).mul hsq)
  refine hcomb.congr_right (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [show 1 - 2 * (-δ) = 1 + 2 * δ by ring]
  ring

/-- Strictly sublogarithmic telegraph variance $\mathrm{Var}[X(t)] = o(\log t)$ as $t \to \infty$
for $(\phi_n^\delta, \psi_n^\delta)$ whenever $n \ge 2$ or $\delta < 1$ (Example 3.17). -/
theorem telegraphVariance_ultraslowPowerConj_isLittleO_log {n : ℕ} (hn : 1 ≤ n) {η ν δ : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hslow : 2 ≤ n ∨ δ < 1) :
    telegraphVariance η ν (ultraslowPowerConj n δ) =o[atTop] Real.log := by
  have hasymp := telegraphVariance_ultraslowPowerConj_asymp_atTop hn hη hν hδ₀ hδ₁
  exact hasymp.isBigO.trans_isLittleO
    ((iterLog_rpow_isLittleO_log hn hδ₁ hslow).const_mul_left (2 * ν / η))

/-! ### 5. Main Introduction Synthesis Theorems -/

/-- Affirmative answer to the main question of Section 1: for any $\eta, \nu > 0$, there exists a
completely monotone $(\mathcal{PC})$ kernel pair $(k, \ell)$ whose non-local telegraph variance
grows strictly slower than $\log t$ at infinity ($\mathrm{Var}[X(t)] = o(\log t)$). -/
theorem exists_pcKernelPair_telegraphVariance_isLittleO_log {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) :
    ∃ k ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi k ∧ TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      IsPCKernelPair k ℓ ∧ telegraphVariance η ν ℓ =o[atTop] Real.log :=
  ⟨ultraslowKernel 2, ultraslowConj 2,
    isCompletelyMonotoneOnIoi_ultraslowKernel (by norm_num : 1 ≤ 2),
    isCompletelyMonotoneOnIoi_ultraslowConj (by norm_num : 1 ≤ 2),
    isPCKernelPair_ultraslowPair (by norm_num : 1 ≤ 2),
    telegraphVariance_ultraslowConj_isLittleO_log (by norm_num : 2 ≤ 2) hη hν⟩

/-- Family of completely monotone $(\mathcal{PC})$ kernel pairs $(\phi_n^\delta, \psi_n^\delta)$
($n \ge 1$, $\delta \in (0, 1]$) witnessing arbitrary iterated-logarithmic fractional variance
growth rates at both $t \to \infty$ and $t \to 0^+$. -/
theorem exists_pcKernelPair_telegraphVariance_asymp_iterLog_rpow {n : ℕ} (hn : 1 ≤ n)
    {η ν δ : ℝ} (hη : 0 < η) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ k ℓ : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi k ∧ TauCeti.IsCompletelyMonotoneOnIoi ℓ ∧
      IsPCKernelPair k ℓ ∧
      (telegraphVariance η ν ℓ ~[atTop] fun t ↦ (2 * ν / η) * iterLog n t ^ δ) ∧
      (telegraphVariance η ν ℓ ~[𝓝[>] 0]
        fun t ↦ 2 * ν *
          (t ^ (2 * δ) * Real.log t⁻¹ ^ (2 * (n : ℝ) * δ) / Real.Gamma (1 + 2 * δ))) :=
  ⟨ultraslowPowerKernel n δ, ultraslowPowerConj n δ,
    isCompletelyMonotoneOnIoi_ultraslowPowerKernel hn hδ₀ hδ₁,
    isCompletelyMonotoneOnIoi_ultraslowPowerConj hn hδ₀ hδ₁,
    isPCKernelPair_ultraslowPowerPair hn hδ₀ hδ₁,
    telegraphVariance_ultraslowPowerConj_asymp_atTop hn hη hν hδ₀ hδ₁,
    telegraphVariance_ultraslowPowerConj_asymp_zero hn hη hν hδ₀ hδ₁⟩

end Papers.arxiv_2101_07323
