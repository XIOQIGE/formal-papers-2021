module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adimensional Majorizing Quadratics and Scalar Error-Bound Systems

This module formalizes, under standard Lean axioms, the scalar majorizing polynomials, their
roots and invariants, Newton's two-sequence scalar error-bound system, and Steffensen's
five-sequence scalar error-bound system from Vicente F. Candela, *On the Adimensional Scale
Invariant Steffensen (ASIS) Method* (`arXiv:2106.07603v1`).

## Main declarations

* `Papers.arxiv_2106_07603.adimQuad`, `Papers.arxiv_2106_07603.kantorovichQuad`,
  `Papers.arxiv_2106_07603.sStar`, `Papers.arxiv_2106_07603.sStarStar`: the adimensional
  quadratic $q(s) = \frac{a}{2}s^2 - s + 1$, Kantorovich quadratic
  $p(t) = \frac{K_2}{2}t^2 - \frac{1}{B}t + \frac{\eta}{B}$, and roots $s^* \le s^{**}$.
* `Papers.arxiv_2106_07603.newtonSeqPair`, `Papers.arxiv_2106_07603.newtonSeqA`,
  `Papers.arxiv_2106_07603.newtonSeqD`, `Papers.arxiv_2106_07603.newtonSeqS`,
  `Papers.arxiv_2106_07603.quadNewtonIter`: Newton's two-sequence recurrence and iterates on $q$.
* `Papers.arxiv_2106_07603.quadSteffDivDiff`, `Papers.arxiv_2106_07603.quadSteffStep`,
  `Papers.arxiv_2106_07603.quadSteffIter`: Steffensen's divided difference and iterates on $q$.
* `Papers.arxiv_2106_07603.steffSeqTriple`, `Papers.arxiv_2106_07603.steffSeqA`,
  `Papers.arxiv_2106_07603.steffSeqB`, `Papers.arxiv_2106_07603.steffSeqC`,
  `Papers.arxiv_2106_07603.steffSeqD`, `Papers.arxiv_2106_07603.steffSeqR`: Steffensen's
  five-sequence recurrence system, realization by `quadSteffIter`, invariants, and rates.

## Source correspondence

* Adimensional and Kantorovich quadratics, rescaling invariance, and positive roots: `adimQuad`,
  `kantorovichQuad`, `kantorovichQuad_eq_mul_adimQuad`, `adimParam_scale_invariant`,
  `kantorovichQuad_rescale`, `sStar`, `sStarStar`.
* Newton two-sequence scalar error-bound system: `newtonSeqA`, `newtonSeqD`, `newtonSeqS`,
  `quadNewtonIter`, `newtonSeqA_pos_iff`, `newtonSeqA_pos_iff_summable`, `newtonSeq_invariant`,
  `newtonSeqD_succ_eq_div_sqrt`, `hasSum_newtonSeqD`, `newtonSeqS_eq_one_sub_one_div_div`,
  `sStarStar_sub_newtonSeqS_succ`.
* Adimensional Steffensen iteration and diagonal rescaling analysis: `monotone_quadSteffIter`,
  `tendsto_quadSteffIter`, `quadNewtonIter_le_quadSteffIter_le_sStar`,
  `kantorovichQuad_divDiff_zero_eq_zero`, `kantorovichQuad_steffStep_zero_neg`,
  `rescaledAdimQuad_divDiff_zero`.
* Steffensen five-sequence system, invariants, and convergence rates: `steffSeqA`–`steffSeqR`,
  `abs_inv_deriv_adimQuad_quadSteffIter`, `abs_inv_quadSteffDivDiff_quadSteffIter`,
  `abs_adimQuad_quadSteffIter`, `abs_quadSteffIter_succ_sub`, `quadSteffIter_eq_steffSeqR`,
  `steffSeq_invariant`, `one_div_steffSeqA_eq`, `steffSeqD_succ_eq_rate`,
  `steffSeqD_succ_le_quadratic`, `steffSeqD_half_succ_le`.

## Formalization Notes

1. Rescaling factor: $p(t) = (\eta / B) q(s)$ rather than $(B / \eta) q(s)$
   (`kantorovichQuad_eq_mul_adimQuad`, `kantorovichQuad_ne_div_mul_adimQuad`).
2. Positivity range and Newton recurrence identities: positivity for $a > 0$ holds iff
   $0 < a \le 1/2$ (`newtonSeqA_pos_iff`, `newtonSeqA_pos_iff_summable`, `newtonSeqA_pos_at_half`);
   the quadratic invariant carries factor $2$ on $a(d_n / a_n)$ (`newtonSeq_invariant`,
   `newtonSeq_literal_cons_ne`); the scalar step recurrence has denominator
   $\sqrt{(a d_n)^2 + (1 - 2a)}$ (`newtonSeqD_succ_eq_div_sqrt`, `newtonSeqD_literal_dn_ne`).
3. Diagonal rescaling ($B = 1$) vs general $B$: $p(t) = \frac{a/\eta}{2}t^2 - t + \eta = \eta
   q(t/\eta)$ has constant divided difference $a/2 - 1 < 0$ (`rescaledAdimQuad_divDiff_zero`),
   whereas `kantorovichQuad` with $K_2 B \eta = a$ exhibits $p[0, p(0)] = 0$ at $1/B = 2/a$ and
   $p[0, p(0)] > 0$, $t_1 < 0$ for $1/B > 2/a$ (`kantorovichQuad_divDiff_zero_eq_zero`,
   `kantorovichQuad_steffStep_zero_neg`).
4. Five-sequence identities: the alternative residual recurrence uses $1 - 1/a_n$ rather than
   $1/a_n + 1$ (`steffSeqC_succ_eq_mul_sq`, `steffSeqC_literal_iv_ne`), the Steffensen step
   multiplies $q[s_n, s_n + q(s_n)]^{-1}$ by $q(s_n)$ (`quadSteff_literal_step_zero_ne`), and the
   scalar rate recurrence expresses $d_{n+1} = b_{n+1} c_{n+1}$ (`steffSeqD_succ_eq_rate`,
   `steffSeqD_literal_rate_ne`).
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_2106_07603

private lemma pos_of_div_pos {x y : ℝ} (hx : 0 < x) (hxy : 0 < x / y) : 0 < y := by
  by_contra! hy; linarith [div_nonpos_of_nonneg_of_nonpos hx.le hy]

/-! ### 1. Kantorovich and Adimensional Quadratics and Their Roots -/

/-- The adimensional majorizing quadratic polynomial $q_a(s) = \frac{a}{2} s^2 - s + 1$. -/
noncomputable def adimQuad (a s : ℝ) : ℝ := (a / 2) * s ^ 2 - s + 1

theorem adimQuad_def (a : ℝ) : adimQuad a = fun s ↦ (a / 2) * s ^ 2 - s + 1 := rfl
@[grind =] theorem adimQuad_apply (a s : ℝ) : adimQuad a s = (a / 2) * s ^ 2 - s + 1 := rfl
@[simp, grind =] theorem adimQuad_zero (a : ℝ) : adimQuad a 0 = 1 := by simp [adimQuad_apply]

/-- Derivative of `adimQuad a` at `s` as a `HasDerivAt` certificate. -/
theorem hasDerivAt_adimQuad (a s : ℝ) : HasDerivAt (adimQuad a) (a * s - 1) s := by
  rw [adimQuad_def]
  have h : HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2 - x) ((a / 2) * (2 * s ^ 1) - 1) s :=
    ((hasDerivAt_pow 2 s).const_mul (a / 2)).sub (hasDerivAt_id s)
  convert h.add_const 1 using 1; ring

/-- Differentiability of `adimQuad a` on $\mathbb{R}$. -/
theorem differentiable_adimQuad (a : ℝ) : Differentiable ℝ (adimQuad a) :=
  fun s ↦ (hasDerivAt_adimQuad a s).differentiableAt

/-- Continuity of `adimQuad a` on $\mathbb{R}$. -/
theorem continuous_adimQuad (a : ℝ) : Continuous (adimQuad a) :=
  (differentiable_adimQuad a).continuous

@[simp, grind =] theorem deriv_adimQuad (a s : ℝ) : deriv (adimQuad a) s = a * s - 1 :=
  (hasDerivAt_adimQuad a s).deriv

theorem deriv_adimQuad_zero (a : ℝ) : deriv (adimQuad a) 0 = -1 := by simp

/-- Exact second-order Taylor expansion of `adimQuad a` around any point `s`. -/
theorem adimQuad_add (a s h : ℝ) :
    adimQuad a (s + h) = adimQuad a s + deriv (adimQuad a) s * h + (a / 2) * h ^ 2 := by
  simp only [adimQuad_apply, deriv_adimQuad]; ring

/-- Quadratic discriminant invariant $q'(s)^2 - 2 a q(s) = 1 - 2a$ for `adimQuad`. -/
theorem deriv_adimQuad_sq_sub_two_mul (a s : ℝ) :
    (deriv (adimQuad a) s) ^ 2 - 2 * a * adimQuad a s = 1 - 2 * a := by
  simp only [adimQuad_apply, deriv_adimQuad]; ring

/-- Kantorovich majorizing quadratic $p(t) = \frac{K_2}{2} t^2 - \frac{1}{B} t + \frac{\eta}{B}$. -/
noncomputable def kantorovichQuad (K₂ B η t : ℝ) : ℝ := (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B

theorem kantorovichQuad_def (K₂ B η : ℝ) :
    kantorovichQuad K₂ B η = fun t ↦ (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B := rfl
@[grind =] theorem kantorovichQuad_apply (K₂ B η t : ℝ) :
    kantorovichQuad K₂ B η t = (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B := rfl
@[simp, grind =] theorem kantorovichQuad_zero (K₂ B η : ℝ) :
    kantorovichQuad K₂ B η 0 = η / B := by simp [kantorovichQuad_apply]

/-- Normalization $p(t) = (\eta / B) q_{K_2 B \eta}(t / \eta)$ for $B \neq 0$ and $\eta \neq 0$. -/
theorem kantorovichQuad_eq_mul_adimQuad {K₂ B η : ℝ} (hB : B ≠ 0) (hη : η ≠ 0) (t : ℝ) :
    kantorovichQuad K₂ B η t = (η / B) * adimQuad (K₂ * B * η) (t / η) := by
  simp only [kantorovichQuad_apply, adimQuad_apply]; field_simp

/-- Disproof of the inverted prefactor $B / \eta$ in place of $\eta / B$ at $B = 1$, $\eta = 2$. -/
theorem kantorovichQuad_ne_div_mul_adimQuad (K₂ : ℝ) :
    kantorovichQuad K₂ 1 2 0 ≠ ((1 : ℝ) / 2) * adimQuad (K₂ * 1 * 2) (0 / 2) := by
  simp only [kantorovichQuad_zero, zero_div, adimQuad_zero]; norm_num

/-- Scale invariance of $a = K_2 B \eta$ under domain scaling $c \neq 0$ and codomain $k \neq 0$. -/
theorem adimParam_scale_invariant (K₂ B η : ℝ) {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    ((k / c ^ 2) * K₂) * ((c / k) * B) * (c * η) = K₂ * B * η := by field_simp

/-- Equivariance of `kantorovichQuad` under $\tilde t = c t$ and $\tilde p = k p$. -/
theorem kantorovichQuad_rescale (K₂ B η t : ℝ) {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) :
    kantorovichQuad ((k / c ^ 2) * K₂) ((c / k) * B) (c * η) (c * t) =
      k * kantorovichQuad K₂ B η t := by simp only [kantorovichQuad_apply]; field_simp

/-- Smaller positive root $s^*(a) = \frac{2}{1 + \sqrt{1 - 2a}}$ of `adimQuad a`. -/
noncomputable def sStar (a : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 - 2 * a))

theorem sStar_def (a : ℝ) : sStar a = 2 / (1 + Real.sqrt (1 - 2 * a)) := rfl
@[simp, grind =] theorem sStar_zero : sStar 0 = 1 := by rw [sStar_def]; norm_num
@[simp, grind =] theorem sStar_two_inv : sStar 2⁻¹ = 2 := by rw [sStar_def]; norm_num
theorem sStar_half : sStar (1 / 2) = 2 := by simp

private lemma one_add_sqrt_pos (a : ℝ) : 0 < 1 + Real.sqrt (1 - 2 * a) := by
  linarith [Real.sqrt_nonneg (1 - 2 * a)]

private lemma mul_sStar_eq {a : ℝ} (ha₁ : a ≤ 1 / 2) :
    a * sStar a = 1 - Real.sqrt (1 - 2 * a) := by
  set r := Real.sqrt (1 - 2 * a)
  have hden : 1 + r ≠ 0 := (one_add_sqrt_pos a).ne'
  have hsq : r ^ 2 = 1 - 2 * a := Real.sq_sqrt (by linarith)
  rw [sStar_def]; change a * (2 / (1 + r)) = 1 - r; field_simp [hden]; linarith

/-- Quadratic-formula expression $s^*(a) = \frac{1 - \sqrt{1 - 2a}}{a}$ for $0 < a \le 1/2$. -/
theorem sStar_eq_div {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    sStar a = (1 - Real.sqrt (1 - 2 * a)) / a := by
  rw [eq_div_iff ha₀.ne', mul_comm]; exact mul_sStar_eq ha₁

/-- Root identity $q_a(s^*(a)) = 0$ for $a \le 1/2$. -/
theorem adimQuad_sStar {a : ℝ} (ha₁ : a ≤ 1 / 2) : adimQuad a (sStar a) = 0 := by
  set r := Real.sqrt (1 - 2 * a); have hden : 1 + r ≠ 0 := (one_add_sqrt_pos a).ne'
  have hsq : r ^ 2 = 1 - 2 * a := Real.sq_sqrt (by linarith)
  rw [adimQuad_apply, sStar_def]; change (a / 2) * (2 / (1 + r)) ^ 2 - 2 / (1 + r) + 1 = 0
  field_simp [hden]; linarith

/-- Derivative evaluation $q_a'(s^*(a)) = -\sqrt{1 - 2a}$ for $a \le 1/2$. -/
theorem deriv_adimQuad_sStar {a : ℝ} (ha₁ : a ≤ 1 / 2) :
    deriv (adimQuad a) (sStar a) = -Real.sqrt (1 - 2 * a) := by
  rw [deriv_adimQuad, mul_sStar_eq ha₁]; ring

/-- Lower bound $1 \le s^*(a)$ for $0 \le a$. -/
theorem one_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) : 1 ≤ sStar a := by
  rw [sStar_def, le_div_iff₀ (one_add_sqrt_pos a)]
  linarith [Real.sqrt_le_one.mpr (show 1 - 2 * a ≤ 1 by linarith)]

/-- Strict positivity $0 < s^*(a)$. -/
theorem sStar_pos (a : ℝ) : 0 < sStar a := div_pos zero_lt_two (one_add_sqrt_pos a)

/-- Strict lower bound $1 < s^*(a)$ when $0 < a \le 1/2$. -/
theorem one_lt_sStar {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) : 1 < sStar a := by
  have hsqrt : Real.sqrt (1 - 2 * a) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) (show 1 - 2 * a < 1 by linarith)
  rw [sStar_def, lt_div_iff₀ (one_add_sqrt_pos a)]; linarith

/-- Upper bound $s^*(a) \le 2$. -/
theorem sStar_le_two (a : ℝ) : sStar a ≤ 2 := by
  rw [sStar_def, div_le_iff₀ (one_add_sqrt_pos a)]; linarith [Real.sqrt_nonneg (1 - 2 * a)]

/-- Strict upper bound $s^*(a) < 2$ when $a < 1/2$. -/
theorem sStar_lt_two {a : ℝ} (ha₁ : a < 1 / 2) : sStar a < 2 := by
  rw [sStar_def, div_lt_iff₀ (one_add_sqrt_pos a)]
  linarith [Real.sqrt_pos.mpr (show 0 < 1 - 2 * a by linarith)]

/-- Expansion $q_a(s) = \sqrt{1 - 2a}\,(s^* - s) + \frac{a}{2}(s^* - s)^2$ for $a \le 1/2$. -/
theorem adimQuad_eq_around_sStar {a : ℝ} (ha₁ : a ≤ 1 / 2) (s : ℝ) :
    adimQuad a s = Real.sqrt (1 - 2 * a) * (sStar a - s) + (a / 2) * (sStar a - s) ^ 2 := by
  have h := adimQuad_add a (sStar a) (s - sStar a)
  rw [add_sub_cancel, adimQuad_sStar ha₁, deriv_adimQuad_sStar ha₁] at h
  linarith [show (s - sStar a) ^ 2 = (sStar a - s) ^ 2 by ring]

/-- Strict positivity $0 < q_a(s)$ for $0 \le a \le 1/2$ and $s < s^*(a)$. -/
theorem adimQuad_pos_of_lt_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) {s : ℝ}
    (hs : s < sStar a) : 0 < adimQuad a s := by
  rw [adimQuad_eq_around_sStar ha₁]
  have hu : 0 < sStar a - s := sub_pos.mpr hs
  rcases eq_or_lt_of_le ha₀ with rfl | ha_pos
  · simpa using hu
  · linarith [mul_nonneg (Real.sqrt_nonneg (1 - 2 * a)) hu.le,
      show 0 < (a / 2) * (sStar a - s) ^ 2 by positivity]

/-- Nonnegativity $0 \le q_a(s)$ for $0 \le a \le 1/2$ and $s \le s^*(a)$. -/
theorem adimQuad_nonneg_of_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) {s : ℝ}
    (hs : s ≤ sStar a) : 0 ≤ adimQuad a s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [adimQuad_sStar ha₁]
  · exact (adimQuad_pos_of_lt_sStar ha₀ ha₁ hlt).le

/-- Upper bound $q_a(s) \le 1$ for $0 \le a \le 1/2$ and $0 \le s \le s^*(a)$. -/
theorem adimQuad_le_one_of_mem_Icc {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ sStar a) : adimQuad a s ≤ 1 := by
  have hs2 : (a / 2) * s ≤ a := by
    simpa using mul_le_mul_of_nonneg_left (hs₁.trans (sStar_le_two a)) (by linarith : 0 ≤ a / 2)
  rw [adimQuad_apply]; nlinarith

/-- Strict negativity $q_a'(s) < 0$ for $0 \le a \le 1/2$ and $s < s^*(a)$. -/
theorem deriv_adimQuad_neg_of_lt_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) {s : ℝ}
    (hs : s < sStar a) : deriv (adimQuad a) s < 0 := by
  rw [deriv_adimQuad]
  rcases eq_or_lt_of_le ha₀ with rfl | ha_pos
  · norm_num
  · linarith [mul_sStar_eq ha₁, Real.sqrt_nonneg (1 - 2 * a), mul_pos ha_pos (sub_pos.mpr hs)]

/-- Larger positive root $s^{**}(a) = \frac{1 + \sqrt{1 - 2a}}{a}$ of `adimQuad a` for $0 < a$. -/
noncomputable def sStarStar (a : ℝ) : ℝ := (1 + Real.sqrt (1 - 2 * a)) / a

theorem sStarStar_def (a : ℝ) : sStarStar a = (1 + Real.sqrt (1 - 2 * a)) / a := rfl
@[simp, grind =] theorem sStarStar_two_inv : sStarStar 2⁻¹ = 2 := by rw [sStarStar_def]; norm_num
theorem sStarStar_half : sStarStar (1 / 2) = 2 := by simp

/-- Root identity $q_a(s^{**}(a)) = 0$ for $0 < a \le 1/2$. -/
theorem adimQuad_sStarStar {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    adimQuad a (sStarStar a) = 0 := by
  set r := Real.sqrt (1 - 2 * a); have hsq : r ^ 2 = 1 - 2 * a := Real.sq_sqrt (by linarith)
  rw [adimQuad_apply, sStarStar_def]; change (a / 2) * ((1 + r) / a) ^ 2 - (1 + r) / a + 1 = 0
  field_simp [ha₀.ne']; linarith

/-- Root ordering $s^*(a) \le s^{**}(a)$ for $0 < a \le 1/2$. -/
theorem sStar_le_sStarStar {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    sStar a ≤ sStarStar a := by
  rw [sStar_eq_div ha₀ ha₁, sStarStar_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - 2 * a)]) ha₀.le

/-- Simple-root characterization $s^*(a) < s^{**}(a) \leftrightarrow a < 1/2$ ($0 < a \le 1/2$). -/
theorem sStar_lt_sStarStar_iff {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    sStar a < sStarStar a ↔ a < 1 / 2 := by
  rw [sStar_eq_div ha₀ ha₁, sStarStar_def, div_lt_div_iff_of_pos_right ha₀]
  exact ⟨fun h ↦ by linarith [Real.sqrt_pos.mp (show 0 < Real.sqrt (1 - 2 * a) by linarith)],
    fun h ↦ by linarith [Real.sqrt_pos.mpr (show 0 < 1 - 2 * a by linarith)]⟩

/-- Root factorization $q_a(s) = \frac{a}{2}(s - s^*(a))(s - s^{**}(a))$ for $0 < a \le 1/2$. -/
theorem adimQuad_eq_mul_roots {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (s : ℝ) :
    adimQuad a s = (a / 2) * (s - sStar a) * (s - sStarStar a) := by
  set r := Real.sqrt (1 - 2 * a); have hsq : r ^ 2 = 1 - 2 * a := Real.sq_sqrt (by linarith)
  rw [adimQuad_apply, sStar_eq_div ha₀ ha₁, sStarStar_def]
  change (a / 2) * s ^ 2 - s + 1 = (a / 2) * (s - (1 - r) / a) * (s - (1 + r) / a)
  field_simp [ha₀.ne']; linarith

/-! ### 2. Newton's Two-Sequence Error-Bound System -/

/-- Coupled pair recurrence $(a_n, d_n)$ for Newton's adimensional error-bound system. -/
noncomputable def newtonSeqPair (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
    let (an, dn) := newtonSeqPair a n
    let an1 := an / (1 - a * an * dn)
    (an1, (a / 2) * an1 * dn ^ 2)

/-- Inverse-derivative majorant sequence $a_n$ in Newton's scalar bound system. -/
noncomputable def newtonSeqA (a : ℝ) (n : ℕ) : ℝ := (newtonSeqPair a n).1

/-- Step-length majorant sequence $d_n$ in Newton's scalar bound system. -/
noncomputable def newtonSeqD (a : ℝ) (n : ℕ) : ℝ := (newtonSeqPair a n).2

/-- Partial-sum sequence $s_n = \sum_{k=0}^{n-1} d_k$ of Newton step bounds. -/
noncomputable def newtonSeqS (a : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, newtonSeqD a k

/-- Newton iteration $t_0 = 0$, $t_{n+1} = t_n - q_a(t_n) / q_a'(t_n)$ on `adimQuad a`. -/
noncomputable def quadNewtonIter (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let t := quadNewtonIter a n
    t - adimQuad a t / deriv (adimQuad a) t

@[simp, grind =] theorem newtonSeqPair_zero (a : ℝ) : newtonSeqPair a 0 = (1, 1) := rfl
theorem newtonSeqPair_succ (a : ℝ) (n : ℕ) :
    newtonSeqPair a (n + 1) =
      (newtonSeqA a n / (1 - a * newtonSeqA a n * newtonSeqD a n),
        (a / 2) * (newtonSeqA a n / (1 - a * newtonSeqA a n * newtonSeqD a n)) *
          newtonSeqD a n ^ 2) := rfl
theorem newtonSeqA_def (a : ℝ) (n : ℕ) : newtonSeqA a n = (newtonSeqPair a n).1 := rfl
theorem newtonSeqD_def (a : ℝ) (n : ℕ) : newtonSeqD a n = (newtonSeqPair a n).2 := rfl
theorem newtonSeqS_def (a : ℝ) (n : ℕ) :
    newtonSeqS a n = ∑ k ∈ Finset.range n, newtonSeqD a k := rfl
@[simp, grind =] theorem newtonSeqA_zero (a : ℝ) : newtonSeqA a 0 = 1 := rfl
@[simp, grind =] theorem newtonSeqD_zero (a : ℝ) : newtonSeqD a 0 = 1 := rfl
@[simp, grind =] theorem newtonSeqA_succ (a : ℝ) (n : ℕ) :
    newtonSeqA a (n + 1) = newtonSeqA a n / (1 - a * newtonSeqA a n * newtonSeqD a n) := rfl
@[simp, grind =] theorem newtonSeqD_succ (a : ℝ) (n : ℕ) :
    newtonSeqD a (n + 1) = (a / 2) * newtonSeqA a (n + 1) * newtonSeqD a n ^ 2 := rfl
@[simp, grind =] theorem newtonSeqS_zero (a : ℝ) : newtonSeqS a 0 = 0 := by simp [newtonSeqS]
@[simp, grind =] theorem newtonSeqS_succ (a : ℝ) (n : ℕ) :
    newtonSeqS a (n + 1) = newtonSeqS a n + newtonSeqD a n := Finset.sum_range_succ _ _
@[simp, grind =] theorem quadNewtonIter_zero (a : ℝ) : quadNewtonIter a 0 = 0 := rfl
@[simp, grind =] theorem quadNewtonIter_succ (a : ℝ) (n : ℕ) :
    quadNewtonIter a (n + 1) =
      quadNewtonIter a n -
        adimQuad a (quadNewtonIter a n) / deriv (adimQuad a) (quadNewtonIter a n) := rfl

private lemma newtonSeq_core {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a n = newtonSeqS a n ∧
      0 < newtonSeqA a n ∧
      deriv (adimQuad a) (quadNewtonIter a n) = -(newtonSeqA a n)⁻¹ ∧
      adimQuad a (quadNewtonIter a n) = newtonSeqD a n / newtonSeqA a n ∧
      quadNewtonIter a n ≤ sStar a ∧
      (0 < a → quadNewtonIter a n < sStar a) := by
  induction n with
  | zero => exact ⟨by simp, by simp, by simp, by simp, (sStar_pos a).le, fun _ ↦ sStar_pos a⟩
  | succ n ih =>
    rcases ih with ⟨ht_eq, ha_pos, hderiv, hq, ht_le, ht_lt⟩
    set t := quadNewtonIter a n
    have ha_ne : newtonSeqA a n ≠ 0 := ha_pos.ne'
    have hstep : adimQuad a t / deriv (adimQuad a) t = -newtonSeqD a n := by
      rw [hq, hderiv]; field_simp [ha_ne]
    have ht_succ : quadNewtonIter a (n + 1) = t + newtonSeqD a n := by
      rw [quadNewtonIter_succ, hstep, sub_neg_eq_add]
    have hroot_err : sStar a - (t + newtonSeqD a n) =
        (a * newtonSeqA a n / 2) * (sStar a - t) ^ 2 := by
      have h0 := adimQuad_add a t (sStar a - t)
      rw [add_sub_cancel, adimQuad_sStar ha₁, hq, hderiv] at h0
      field_simp [ha_ne] at h0 ⊢; linarith
    have ht_le_succ : quadNewtonIter a (n + 1) ≤ sStar a := by
      rw [ht_succ]; linarith [show 0 ≤ (a * newtonSeqA a n / 2) * (sStar a - t) ^ 2 by positivity]
    have ht_lt_succ : 0 < a → quadNewtonIter a (n + 1) < sStar a := fun hap ↦ by
      rw [ht_succ]; have hsub : 0 < sStar a - t := sub_pos.mpr (ht_lt hap)
      linarith [show 0 < (a * newtonSeqA a n / 2) * (sStar a - t) ^ 2 by positivity]
    have hderiv_neg : deriv (adimQuad a) (quadNewtonIter a (n + 1)) < 0 := by
      rcases eq_or_lt_of_le ha₀ with rfl | hap
      · simp
      · exact deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ (ht_lt_succ hap)
    have hderiv_alg : deriv (adimQuad a) (quadNewtonIter a (n + 1)) =
        -(1 - a * newtonSeqA a n * newtonSeqD a n) / newtonSeqA a n := by
      rw [ht_succ, deriv_adimQuad]
      rw [deriv_adimQuad] at hderiv
      rw [show a * (t + newtonSeqD a n) - 1 = (a * t - 1) + a * newtonSeqD a n by ring, hderiv]
      field_simp [ha_ne]; ring
    have hdenom_pos : 0 < 1 - a * newtonSeqA a n * newtonSeqD a n := by
      have hneg : -(1 - a * newtonSeqA a n * newtonSeqD a n) / newtonSeqA a n < 0 :=
        hderiv_alg ▸ hderiv_neg
      rw [div_lt_iff₀ ha_pos, zero_mul] at hneg; linarith
    have ha_pos_succ : 0 < newtonSeqA a (n + 1) := by
      rw [newtonSeqA_succ]; exact div_pos ha_pos hdenom_pos
    refine ⟨by rw [ht_succ, ht_eq, newtonSeqS_succ], ha_pos_succ, ?_, ?_, ht_le_succ, ht_lt_succ⟩
    · rw [hderiv_alg, newtonSeqA_succ]; field_simp [ha_ne, hdenom_pos.ne']
    · rw [ht_succ, adimQuad_add, hq, hderiv, newtonSeqD_succ]
      field_simp [ha_ne, ha_pos_succ.ne']; ring

/-- Equality $t_n = s_n$ between Newton iterates and partial sums for $0 \le a \le 1/2$. -/
theorem quadNewtonIter_eq_newtonSeqS {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a n = newtonSeqS a n := (newtonSeq_core ha₀ ha₁ n).1

/-- Newton step identity $t_{n+1} - t_n = d_n$ for $0 \le a \le 1/2$. -/
theorem quadNewtonIter_succ_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a (n + 1) - quadNewtonIter a n = newtonSeqD a n := by
  rw [quadNewtonIter_eq_newtonSeqS ha₀ ha₁ (n + 1), quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n,
    newtonSeqS_succ]; ring

/-- Strict positivity $0 < a_n$ for $0 \le a \le 1/2$. -/
theorem newtonSeqA_pos {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < newtonSeqA a n := (newtonSeq_core ha₀ ha₁ n).2.1

/-- Derivative identity $q_a'(t_n) = -a_n^{-1}$ along Newton iterates for $0 \le a \le 1/2$. -/
theorem deriv_adimQuad_quadNewtonIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    deriv (adimQuad a) (quadNewtonIter a n) = -(newtonSeqA a n)⁻¹ :=
  (newtonSeq_core ha₀ ha₁ n).2.2.1

/-- Residual identity $q_a(t_n) = d_n / a_n$ along Newton iterates for $0 \le a \le 1/2$. -/
theorem adimQuad_quadNewtonIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    adimQuad a (quadNewtonIter a n) = newtonSeqD a n / newtonSeqA a n :=
  (newtonSeq_core ha₀ ha₁ n).2.2.2.1

/-- Upper bound $t_n \le s^*(a)$ for $0 \le a \le 1/2$. -/
theorem quadNewtonIter_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a n ≤ sStar a := (newtonSeq_core ha₀ ha₁ n).2.2.2.2.1

/-- Strict upper bound $t_n < s^*(a)$ for $0 < a \le 1/2$. -/
theorem quadNewtonIter_lt_sStar {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a n < sStar a := (newtonSeq_core ha₀.le ha₁ n).2.2.2.2.2 ha₀

/-- Nonnegativity $0 \le d_n$ for $0 \le a \le 1/2$. -/
theorem newtonSeqD_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ newtonSeqD a n := by
  have hq := adimQuad_nonneg_of_le_sStar ha₀ ha₁ (quadNewtonIter_le_sStar ha₀ ha₁ n)
  rwa [adimQuad_quadNewtonIter ha₀ ha₁ n, le_div_iff₀ (newtonSeqA_pos ha₀ ha₁ n), zero_mul] at hq

/-- Strict positivity $0 < d_n$ for $0 < a \le 1/2$. -/
theorem newtonSeqD_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < newtonSeqD a n := by
  have hq := adimQuad_pos_of_lt_sStar ha₀.le ha₁ (quadNewtonIter_lt_sStar ha₀ ha₁ n)
  rwa [adimQuad_quadNewtonIter ha₀.le ha₁ n,
    lt_div_iff₀ (newtonSeqA_pos ha₀.le ha₁ n), zero_mul] at hq

/-- Banach-invertibility bound $a a_n d_n < 1$ for $0 \le a \le 1/2$. -/
theorem mul_newtonSeqA_mul_newtonSeqD_lt_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    a * newtonSeqA a n * newtonSeqD a n < 1 := by
  have ha1_pos := newtonSeqA_pos ha₀ ha₁ (n + 1); rw [newtonSeqA_succ] at ha1_pos
  linarith [pos_of_div_pos (newtonSeqA_pos ha₀ ha₁ n) ha1_pos]

/-- Nonnegativity $0 \le t_n$ of Newton iterates for $0 \le a \le 1/2$. -/
theorem quadNewtonIter_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ quadNewtonIter a n := by
  rw [quadNewtonIter_eq_newtonSeqS ha₀ ha₁, newtonSeqS_def]
  exact Finset.sum_nonneg fun k _ ↦ newtonSeqD_nonneg ha₀ ha₁ k

/-- Monotonicity of `newtonSeqS a` for $0 \le a \le 1/2$. -/
theorem monotone_newtonSeqS {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Monotone (newtonSeqS a) :=
  monotone_nat_of_le_succ fun n ↦ by rw [newtonSeqS_succ]; linarith [newtonSeqD_nonneg ha₀ ha₁ n]

/-- Monotonicity of `quadNewtonIter a` for $0 \le a \le 1/2$. -/
theorem monotone_quadNewtonIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Monotone (quadNewtonIter a) := by
  rw [funext (quadNewtonIter_eq_newtonSeqS ha₀ ha₁)]; exact monotone_newtonSeqS ha₀ ha₁

private lemma newtonSeq_half_closed (n : ℕ) :
    newtonSeqA (1 / 2) n = 2 ^ n ∧ newtonSeqD (1 / 2) n = (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hA, hD⟩
    have hmul : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hA1 : newtonSeqA (1 / 2) (n + 1) = 2 ^ (n + 1) := by
      rw [newtonSeqA_succ, hA, hD,
        show 1 - (1 / 2 : ℝ) * 2 ^ n * (1 / 2) ^ n = 1 / 2 by linarith [hmul], pow_succ]; ring
    refine ⟨hA1, ?_⟩
    rw [newtonSeqD_succ, hA1, hD]
    calc ((1 / 2 : ℝ) / 2) * 2 ^ (n + 1) * ((1 / 2 : ℝ) ^ n) ^ 2
        = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n * (1 / 2)) := by rw [pow_succ]; ring
      _ = (1 / 2) ^ (n + 1) := by rw [hmul, one_mul, pow_succ]

/-- Closed form $a_n = 2^n$ at the double-root boundary $a = 1/2$. -/
theorem newtonSeqA_half (n : ℕ) : newtonSeqA (1 / 2) n = 2 ^ n := (newtonSeq_half_closed n).1

/-- Closed form $d_n = (1/2)^n$ at the double-root boundary $a = 1/2$. -/
theorem newtonSeqD_half (n : ℕ) : newtonSeqD (1 / 2) n = (1 / 2) ^ n := (newtonSeq_half_closed n).2

/-- Strict positivity $a_n > 0$ at $a = 1/2$, refuting the strict upper bound $a < 1/2$. -/
theorem newtonSeqA_pos_at_half (n : ℕ) : 0 < newtonSeqA (1 / 2) n := by
  rw [newtonSeqA_half]; positivity

private lemma newtonSeq_alg_of_den_ne {a : ℝ}
    (hden : ∀ n : ℕ, 1 - a * newtonSeqA a n * newtonSeqD a n ≠ 0) (n : ℕ) :
    newtonSeqA a n ≠ 0 ∧
      1 / newtonSeqA a n = 1 - a * newtonSeqS a n ∧
      adimQuad a (newtonSeqS a n) = newtonSeqD a n / newtonSeqA a n := by
  induction n with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨ha_ne, hinv, hq⟩
    have ha1_ne : newtonSeqA a (n + 1) ≠ 0 := by
      rw [newtonSeqA_succ]; exact div_ne_zero ha_ne (hden n)
    have hstep : 1 / newtonSeqA a (n + 1) = 1 / newtonSeqA a n - a * newtonSeqD a n := by
      rw [newtonSeqA_succ]; field_simp [ha_ne, hden n]
    refine ⟨ha1_ne, by rw [hstep, hinv, newtonSeqS_succ]; ring, ?_⟩
    rw [newtonSeqS_succ, adimQuad_add, hq, deriv_adimQuad,
      show a * newtonSeqS a n - 1 = -(1 / newtonSeqA a n) by linarith, newtonSeqD_succ]
    field_simp [ha_ne, ha1_ne]; ring

private lemma newtonSeq_den_ne_of_pos {a : ℝ} (hpos : ∀ n : ℕ, 0 < newtonSeqA a n) (n : ℕ) :
    1 - a * newtonSeqA a n * newtonSeqD a n ≠ 0 := by
  intro hzero; have : newtonSeqA a (n + 1) = 0 := by simp [newtonSeqA_succ, hzero]
  linarith [hpos (n + 1)]

/-- If $0 < a$ and `newtonSeqA a n > 0` for all $n$, then `newtonSeqD a` is summable. -/
theorem summable_newtonSeqD_of_newtonSeqA_pos {a : ℝ} (ha : 0 < a)
    (hpos : ∀ n : ℕ, 0 < newtonSeqA a n) : Summable (newtonSeqD a) := by
  have halg := newtonSeq_alg_of_den_ne (newtonSeq_den_ne_of_pos hpos)
  have hd_nn : ∀ n : ℕ, 0 ≤ newtonSeqD a n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n _ => rw [newtonSeqD_succ]; have := hpos (n + 1); positivity
  refine summable_of_sum_range_le hd_nn (c := 1 / a) fun n ↦ ?_
  have hinv_pos : 0 < 1 - a * newtonSeqS a n := by
    rw [← (halg n).2.1]; exact one_div_pos.mpr (hpos n)
  rw [← newtonSeqS_def, le_div_iff₀' ha]; linarith

private lemma le_half_of_newtonSeq_den_ne_of_summable {a : ℝ}
    (hden : ∀ n : ℕ, 1 - a * newtonSeqA a n * newtonSeqD a n ≠ 0)
    (hsum : Summable (newtonSeqD a)) : a ≤ 1 / 2 := by
  have halg := newtonSeq_alg_of_den_ne hden
  have hsq_id : ∀ n : ℕ,
      (1 / newtonSeqA a (n + 1)) ^ 2 = (1 - 2 * a) + (a * newtonSeqD a n) ^ 2 := fun n ↦ by
    have h1 : 1 / newtonSeqA a (n + 1) = 1 / newtonSeqA a n - a * newtonSeqD a n := by
      rw [(halg (n + 1)).2.1, (halg n).2.1, newtonSeqS_succ]; ring
    have hdisc := deriv_adimQuad_sq_sub_two_mul a (newtonSeqS a n)
    rw [deriv_adimQuad, (halg n).2.2,
      show a * newtonSeqS a n - 1 = -(1 / newtonSeqA a n) by linarith [(halg n).2.1]] at hdisc
    rw [h1]; linarith [show (1 / newtonSeqA a n - a * newtonSeqD a n) ^ 2 =
      (-(1 / newtonSeqA a n)) ^ 2 - 2 * a * (newtonSeqD a n / newtonSeqA a n) +
        (a * newtonSeqD a n) ^ 2 by simp only [div_eq_mul_inv]; ring]
  have htend : Tendsto (fun n ↦ (1 - 2 * a) + (a * newtonSeqD a n) ^ 2) atTop (𝓝 (1 - 2 * a)) := by
    simpa using tendsto_const_nhds.add ((hsum.tendsto_atTop_zero.const_mul a).pow 2)
  linarith [ge_of_tendsto' htend fun n ↦ by rw [← hsq_id n]; positivity]

/-- For $0 < a$, strict positivity $0 < a_n$ for all $n$ is equivalent to nonvanishing recurrence
denominators $1 - a a_n d_n \neq 0$ together with summability of $d_n$. -/
theorem newtonSeqA_pos_iff_summable {a : ℝ} (ha : 0 < a) :
    (∀ n : ℕ, 0 < newtonSeqA a n) ↔
      (∀ n : ℕ, 1 - a * newtonSeqA a n * newtonSeqD a n ≠ 0) ∧ Summable (newtonSeqD a) :=
  ⟨fun hpos ↦ ⟨newtonSeq_den_ne_of_pos hpos, summable_newtonSeqD_of_newtonSeqA_pos ha hpos⟩,
    fun ⟨hden, hsum⟩ ↦ newtonSeqA_pos ha.le (le_half_of_newtonSeq_den_ne_of_summable hden hsum)⟩

/-- Exact positivity characterization $(0 < a \land \forall n,\; 0 < a_n) \leftrightarrow
0 < a \le 1/2$. -/
theorem newtonSeqA_pos_iff (a : ℝ) :
    (0 < a ∧ ∀ n : ℕ, 0 < newtonSeqA a n) ↔ 0 < a ∧ a ≤ 1 / 2 :=
  ⟨fun ⟨ha, hpos⟩ ↦ ⟨ha, le_half_of_newtonSeq_den_ne_of_summable
    (newtonSeq_den_ne_of_pos hpos) (summable_newtonSeqD_of_newtonSeqA_pos ha hpos)⟩,
    fun ⟨ha, ha₁⟩ ↦ ⟨ha, newtonSeqA_pos ha.le ha₁⟩⟩

/-- Repaired quadratic invariant $(1 / a_n)^2 - 2 a (d_n / a_n) = 1 - 2a$ for $0 \le a \le 1/2$. -/
theorem newtonSeq_invariant {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    (1 / newtonSeqA a n) ^ 2 - 2 * a * (newtonSeqD a n / newtonSeqA a n) = 1 - 2 * a := by
  have hdisc := deriv_adimQuad_sq_sub_two_mul a (quadNewtonIter a n)
  rw [deriv_adimQuad_quadNewtonIter ha₀ ha₁ n, adimQuad_quadNewtonIter ha₀ ha₁ n] at hdisc
  linarith [show (-(newtonSeqA a n)⁻¹) ^ 2 = (1 / newtonSeqA a n) ^ 2 by rw [one_div]; ring]

/-- Disproof of the literal un-doubled invariant $(1 / a_n)^2 - a (d_n / a_n) = 1 - 2a$ at $n = 0$
for $a \neq 0$. -/
theorem newtonSeq_literal_cons_ne {a : ℝ} (ha : a ≠ 0) :
    (1 / newtonSeqA a 0) ^ 2 - a * (newtonSeqD a 0 / newtonSeqA a 0) ≠ 1 - 2 * a := by
  simp only [newtonSeqA_zero, newtonSeqD_zero]; intro h; exact ha (by linarith)

private lemma one_div_newtonSeqA_succ_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    1 / newtonSeqA a (n + 1) = 1 / newtonSeqA a n - a * newtonSeqD a n := by
  have hden_ne : 1 - a * newtonSeqA a n * newtonSeqD a n ≠ 0 := by
    linarith [mul_newtonSeqA_mul_newtonSeqD_lt_one ha₀ ha₁ n]
  rw [newtonSeqA_succ]; field_simp [(newtonSeqA_pos ha₀ ha₁ n).ne', hden_ne]

/-- Closed expression $1 / a_{n+1} = \sqrt{(a d_n)^2 + (1 - 2a)}$ for $0 \le a \le 1/2$. -/
theorem one_div_newtonSeqA_succ_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    1 / newtonSeqA a (n + 1) = Real.sqrt ((a * newtonSeqD a n) ^ 2 + (1 - 2 * a)) := by
  have hsq : (1 / newtonSeqA a (n + 1)) ^ 2 = (a * newtonSeqD a n) ^ 2 + (1 - 2 * a) := by
    rw [one_div_newtonSeqA_succ_sub ha₀ ha₁ n]
    linarith [newtonSeq_invariant ha₀ ha₁ n, show (1 / newtonSeqA a n - a * newtonSeqD a n) ^ 2 =
      (1 / newtonSeqA a n) ^ 2 - 2 * a * (newtonSeqD a n / newtonSeqA a n) +
        (a * newtonSeqD a n) ^ 2 by simp only [div_eq_mul_inv]; ring]
  rw [← hsq, Real.sqrt_sq (one_div_pos.mpr (newtonSeqA_pos ha₀ ha₁ (n + 1))).le]

/-- Closed expression $1 / a_n = a d_n + \sqrt{(a d_n)^2 + (1 - 2a)}$ for $0 \le a \le 1/2$. -/
theorem one_div_newtonSeqA_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    1 / newtonSeqA a n = a * newtonSeqD a n + Real.sqrt ((a * newtonSeqD a n) ^ 2 + (1 - 2 * a)) :=
  by linarith [one_div_newtonSeqA_succ_sub ha₀ ha₁ n, one_div_newtonSeqA_succ_eq ha₀ ha₁ n]

/-- Repaired scalar rate recurrence $d_{n+1} = \frac{a}{2} d_n^2 / \sqrt{(a d_n)^2 + (1 - 2a)}$
for $0 \le a \le 1/2$. -/
theorem newtonSeqD_succ_eq_div_sqrt {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    newtonSeqD a (n + 1) =
      (a / 2) * newtonSeqD a n ^ 2 / Real.sqrt ((a * newtonSeqD a n) ^ 2 + (1 - 2 * a)) := by
  rw [← one_div_newtonSeqA_succ_eq ha₀ ha₁ n, newtonSeqD_succ]
  field_simp [(newtonSeqA_pos ha₀ ha₁ (n + 1)).ne']

/-- Disproof of literal denominator $a d_n + \sqrt{(a d_n)^2 + (1 - 2a)}$ at $a = 1/2, n = 0$. -/
theorem newtonSeqD_literal_dn_ne :
    newtonSeqD (1 / 2) 1 ≠
      ((1 / 2 : ℝ) / 2) * newtonSeqD (1 / 2) 0 ^ 2 /
        ((1 / 2) * newtonSeqD (1 / 2) 0 +
          Real.sqrt (((1 / 2) * newtonSeqD (1 / 2) 0) ^ 2 + (1 - 2 * (1 / 2)))) := by
  have hd1 : newtonSeqD (1 / 2) 1 = 1 / 2 := by rw [newtonSeqD_half]; norm_num
  have hsqrt : Real.sqrt (((1 / 2 : ℝ) * 1) ^ 2 + (1 - 2 * (1 / 2))) = 1 / 2 := by
    rw [show ((1 / 2 : ℝ) * 1) ^ 2 + (1 - 2 * (1 / 2)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hd1, newtonSeqD_zero, hsqrt]; norm_num

/-- Partial-sum formula $\sum_{k=0}^{n-1} d_k = (1 - 1 / a_n) / a$ ($0 \le a \le 1/2, a \neq 0$). -/
theorem newtonSeqS_eq_one_sub_one_div_div {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (ha : a ≠ 0)
    (n : ℕ) : newtonSeqS a n = (1 - 1 / newtonSeqA a n) / a := by
  have h := deriv_adimQuad_quadNewtonIter ha₀ ha₁ n
  rw [quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n, deriv_adimQuad, ← one_div] at h
  rw [eq_div_iff ha]; linarith

/-- Monotone convergence `newtonSeqS a n → sStar a` for $0 \le a \le 1/2$. -/
theorem tendsto_newtonSeqS {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Tendsto (newtonSeqS a) atTop (𝓝 (sStar a)) := by
  have hbdd : BddAbove (Set.range (newtonSeqS a)) :=
    ⟨sStar a, by rintro _ ⟨n, rfl⟩; simpa [quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n] using
      quadNewtonIter_le_sStar ha₀ ha₁ n⟩
  set L := ⨆ n, newtonSeqS a n
  have htendL : Tendsto (newtonSeqS a) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_newtonSeqS ha₀ ha₁) hbdd
  have hL_le : L ≤ sStar a := ciSup_le fun n ↦ by
    simpa [quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n] using quadNewtonIter_le_sStar ha₀ ha₁ n
  have hd_zero : Tendsto (newtonSeqD a) atTop (𝓝 0) := by
    simpa [newtonSeqS_succ] using (htendL.comp (tendsto_add_atTop_nat 1)).sub htendL
  have hq_eq : ∀ n : ℕ, adimQuad a (newtonSeqS a n) = newtonSeqD a n * (1 - a * newtonSeqS a n) :=
    fun n ↦ by
      have h1 := adimQuad_quadNewtonIter ha₀ ha₁ n
      have h2 := deriv_adimQuad_quadNewtonIter ha₀ ha₁ n
      rw [quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n] at h1 h2; rw [deriv_adimQuad] at h2
      rw [h1, div_eq_mul_inv, show (newtonSeqA a n)⁻¹ = 1 - a * newtonSeqS a n by linarith]
  have hq_tend1 : Tendsto (fun n ↦ adimQuad a (newtonSeqS a n)) atTop (𝓝 (adimQuad a L)) :=
    ((continuous_adimQuad a).tendsto L).comp htendL
  have hq_tend2 : Tendsto (fun n ↦ adimQuad a (newtonSeqS a n)) atTop (𝓝 0) := by
    rw [funext hq_eq]
    simpa using hd_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (htendL.const_mul a))
  have hqL : adimQuad a L = 0 := tendsto_nhds_unique hq_tend1 hq_tend2
  have hL_eq : L = sStar a := by
    by_contra hne; linarith [adimQuad_pos_of_lt_sStar ha₀ ha₁ (lt_of_le_of_ne hL_le hne)]
  rwa [← hL_eq]

/-- Convergence `quadNewtonIter a n → sStar a` for $0 \le a \le 1/2$. -/
theorem tendsto_quadNewtonIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Tendsto (quadNewtonIter a) atTop (𝓝 (sStar a)) := by
  rw [funext (quadNewtonIter_eq_newtonSeqS ha₀ ha₁)]; exact tendsto_newtonSeqS ha₀ ha₁

/-- Infinite-series identity $\sum_{n=0}^\infty d_n = s^*(a)$ for $0 \le a \le 1/2$. -/
theorem hasSum_newtonSeqD {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    HasSum (newtonSeqD a) (sStar a) :=
  (hasSum_iff_tendsto_nat_of_nonneg (newtonSeqD_nonneg ha₀ ha₁) (sStar a)).mpr
    (tendsto_newtonSeqS ha₀ ha₁)

/-- Evaluation $\sum'_{n=0}^\infty d_n = s^*(a)$ for $0 \le a \le 1/2$. -/
theorem tsum_newtonSeqD {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∑' n, newtonSeqD a n = sStar a := (hasSum_newtonSeqD ha₀ ha₁).tsum_eq

/-- Quadratic convergence bound $d_{n+1} \le \frac{a}{2\sqrt{1 - 2a}} d_n^2$ for $0 < a < 1/2$. -/
theorem newtonSeqD_succ_le_quadratic {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (n : ℕ) :
    newtonSeqD a (n + 1) ≤ (a / (2 * Real.sqrt (1 - 2 * a))) * newtonSeqD a n ^ 2 := by
  rw [newtonSeqD_succ_eq_div_sqrt ha₀.le ha₁.le n]
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * a) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt (1 - 2 * a) ≤ Real.sqrt ((a * newtonSeqD a n) ^ 2 + (1 - 2 * a)) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  calc (a / 2) * newtonSeqD a n ^ 2 / Real.sqrt ((a * newtonSeqD a n) ^ 2 + (1 - 2 * a))
      ≤ (a / 2) * newtonSeqD a n ^ 2 / Real.sqrt (1 - 2 * a) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    _ = (a / (2 * Real.sqrt (1 - 2 * a))) * newtonSeqD a n ^ 2 := by ring

/-- Exact quadratic error identity $s^*(a) - s_{n+1} = \frac{a a_n}{2}(s^*(a) - s_n)^2$ for
$0 \le a \le 1/2$. -/
theorem sStar_sub_newtonSeqS_succ {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    sStar a - newtonSeqS a (n + 1) =
      (a * newtonSeqA a n / 2) * (sStar a - newtonSeqS a n) ^ 2 := by
  have ha_ne : newtonSeqA a n ≠ 0 := (newtonSeqA_pos ha₀ ha₁ n).ne'
  have h0 := adimQuad_add a (quadNewtonIter a n) (sStar a - quadNewtonIter a n)
  rw [add_sub_cancel, adimQuad_sStar ha₁, adimQuad_quadNewtonIter ha₀ ha₁ n,
    deriv_adimQuad_quadNewtonIter ha₀ ha₁ n, quadNewtonIter_eq_newtonSeqS ha₀ ha₁ n] at h0
  rw [newtonSeqS_succ]; field_simp [ha_ne] at h0 ⊢; linarith

/-- Exact quadratic uniqueness identity $s^{**}(a) - s_{n+1} = \frac{a a_n}{2}(s^{**}(a) - s_n)^2$
for $0 < a \le 1/2$. -/
theorem sStarStar_sub_newtonSeqS_succ {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    sStarStar a - newtonSeqS a (n + 1) =
      (a * newtonSeqA a n / 2) * (sStarStar a - newtonSeqS a n) ^ 2 := by
  have ha_ne : newtonSeqA a n ≠ 0 := (newtonSeqA_pos ha₀.le ha₁ n).ne'
  have h0 := adimQuad_add a (quadNewtonIter a n) (sStarStar a - quadNewtonIter a n)
  rw [add_sub_cancel, adimQuad_sStarStar ha₀ ha₁, adimQuad_quadNewtonIter ha₀.le ha₁ n,
    deriv_adimQuad_quadNewtonIter ha₀.le ha₁ n, quadNewtonIter_eq_newtonSeqS ha₀.le ha₁ n] at h0
  rw [newtonSeqS_succ]; field_simp [ha_ne] at h0 ⊢; linarith

/-! ### 3. Steffensen's Iteration on the Adimensional Quadratic and Rescaling Breakdown -/

/-- Steffensen divided difference $q_a[s, s + q_a(s)] = q_a'(s) + \frac{a}{2} q_a(s)$ on
`adimQuad a`. -/
noncomputable def quadSteffDivDiff (a s : ℝ) : ℝ := deriv (adimQuad a) s + (a / 2) * adimQuad a s

/-- Single Steffensen step $s - q_a[s, s + q_a(s)]^{-1} q_a(s)$ on `adimQuad a`. -/
noncomputable def quadSteffStep (a s : ℝ) : ℝ := s - (quadSteffDivDiff a s)⁻¹ * adimQuad a s

/-- Steffensen iterate sequence $s_0 = 0$, $s_{n+1} = \mathrm{quadSteffStep}\,a\,s_n$. -/
noncomputable def quadSteffIter (a : ℝ) : ℕ → ℝ := fun n ↦ (quadSteffStep a)^[n] 0

theorem quadSteffDivDiff_def (a s : ℝ) :
    quadSteffDivDiff a s = deriv (adimQuad a) s + (a / 2) * adimQuad a s := rfl
@[grind =] theorem quadSteffDivDiff_apply (a s : ℝ) :
    quadSteffDivDiff a s = (a * s - 1) + (a / 2) * ((a / 2) * s ^ 2 - s + 1) := by
  simp [quadSteffDivDiff_def, adimQuad_apply]
@[simp, grind =] theorem quadSteffDivDiff_zero (a : ℝ) : quadSteffDivDiff a 0 = a / 2 - 1 := by
  rw [quadSteffDivDiff_def]; simp; ring
theorem quadSteffStep_def (a s : ℝ) :
    quadSteffStep a s = s - (quadSteffDivDiff a s)⁻¹ * adimQuad a s := rfl
theorem quadSteffIter_def (a : ℝ) (n : ℕ) : quadSteffIter a n = (quadSteffStep a)^[n] 0 := rfl
@[simp, grind =] theorem quadSteffIter_zero (a : ℝ) : quadSteffIter a 0 = 0 := rfl
@[simp, grind =] theorem quadSteffIter_succ (a : ℝ) (n : ℕ) :
    quadSteffIter a (n + 1) = quadSteffStep a (quadSteffIter a n) :=
  Function.iterate_succ_apply' (quadSteffStep a) n 0

/-- Difference-quotient identity $(q_a(s + q_a(s)) - q_a(s)) / q_a(s) = \mathrm{quadSteffDivDiff}$
when $q_a(s) \neq 0$. -/
theorem quadSteffDivDiff_eq_div {a s : ℝ} (hq : adimQuad a s ≠ 0) :
    (adimQuad a (s + adimQuad a s) - adimQuad a s) / adimQuad a s = quadSteffDivDiff a s := by
  rw [adimQuad_add a s (adimQuad a s), quadSteffDivDiff_def]; field_simp [hq]; ring

/-- Value of `quadSteffDivDiff a` at `sStar a` for $a \le 1/2$. -/
theorem quadSteffDivDiff_sStar {a : ℝ} (ha₁ : a ≤ 1 / 2) :
    quadSteffDivDiff a (sStar a) = -Real.sqrt (1 - 2 * a) := by
  rw [quadSteffDivDiff_def, deriv_adimQuad_sStar ha₁, adimQuad_sStar ha₁]; ring

/-- Fixed-point property $\mathrm{quadSteffStep}\,a\,(s^*(a)) = s^*(a)$ for $a \le 1/2$. -/
theorem quadSteffStep_sStar {a : ℝ} (ha₁ : a ≤ 1 / 2) : quadSteffStep a (sStar a) = sStar a := by
  rw [quadSteffStep_def, adimQuad_sStar ha₁]; ring

/-- Monotonicity of `quadSteffDivDiff a` on $[0, \infty)$ when $0 \le a$. -/
theorem quadSteffDivDiff_mono_on_nonneg {a s₁ s₂ : ℝ} (ha₀ : 0 ≤ a) (hs₁ : 0 ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) : quadSteffDivDiff a s₁ ≤ quadSteffDivDiff a s₂ := by
  simp only [quadSteffDivDiff_apply]
  nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ s₂ ^ 2 - s₁ ^ 2 by nlinarith)]

/-- Strict monotonicity of `quadSteffDivDiff a` on $[0, \infty)$ when $0 < a$. -/
theorem quadSteffDivDiff_strictMono_on_nonneg {a s₁ s₂ : ℝ} (ha₀ : 0 < a) (hs₁ : 0 ≤ s₁)
    (hs₁₂ : s₁ < s₂) : quadSteffDivDiff a s₁ < quadSteffDivDiff a s₂ := by
  simp only [quadSteffDivDiff_apply]
  nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ s₂ ^ 2 - s₁ ^ 2 by nlinarith)]

/-- Strict negativity `quadSteffDivDiff a s < 0` for $0 \le a \le 1/2$ and $0 \le s < s^*(a)$. -/
theorem quadSteffDivDiff_neg_of_lt_sStar {a s : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hs₀ : 0 ≤ s) (hs₁ : s < sStar a) : quadSteffDivDiff a s < 0 := by
  rcases eq_or_lt_of_le ha₀ with rfl | hap
  · simp [quadSteffDivDiff_apply]
  · calc quadSteffDivDiff a s
        < quadSteffDivDiff a (sStar a) := quadSteffDivDiff_strictMono_on_nonneg hap hs₀ hs₁
      _ = -Real.sqrt (1 - 2 * a) := quadSteffDivDiff_sStar ha₁
      _ ≤ 0 := by linarith [Real.sqrt_nonneg (1 - 2 * a)]

private lemma sStar_sub_quadSteffStep {a s : ℝ} (ha₁ : a ≤ 1 / 2)
    (hg : quadSteffDivDiff a s ≠ 0) :
    sStar a - quadSteffStep a s =
      (a ^ 2 / 4) * (sStar a - s) ^ 2 * (sStar a + s) / (-quadSteffDivDiff a s) := by
  rw [quadSteffStep_def, eq_div_iff (neg_ne_zero.mpr hg),
    show (sStar a - (s - (quadSteffDivDiff a s)⁻¹ * adimQuad a s)) * (-quadSteffDivDiff a s) =
      (sStar a - s) * (-quadSteffDivDiff a s) - adimQuad a s by field_simp [hg]; ring,
    quadSteffDivDiff_def, deriv_adimQuad, adimQuad_eq_around_sStar ha₁,
    show a * s - 1 = -Real.sqrt (1 - 2 * a) - a * (sStar a - s) by linarith [mul_sStar_eq ha₁]]
  linear_combination (a / 2 * (sStar a - s) ^ 2) * (mul_sStar_eq ha₁).symm

private lemma newtonStep_le_quadSteffStep {a s : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ sStar a) :
    s - adimQuad a s / deriv (adimQuad a) s ≤ quadSteffStep a s := by
  rcases eq_or_lt_of_le hs₁ with rfl | hlt
  · simp [adimQuad_sStar ha₁, quadSteffStep_sStar ha₁]
  · have hq : 0 ≤ adimQuad a s := (adimQuad_pos_of_lt_sStar ha₀ ha₁ hlt).le
    have hg_neg : quadSteffDivDiff a s < 0 := quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁ hs₀ hlt
    have hd_le_g : deriv (adimQuad a) s ≤ quadSteffDivDiff a s := by
      rw [quadSteffDivDiff_def]; linarith [mul_nonneg (show 0 ≤ a / 2 by linarith) hq]
    have hdiv := div_le_div_of_nonneg_left hq (neg_pos.mpr hg_neg)
      (show -quadSteffDivDiff a s ≤ -deriv (adimQuad a) s by linarith)
    rw [quadSteffStep_def]
    linarith [show s - adimQuad a s / deriv (adimQuad a) s = s + adimQuad a s /
        (-deriv (adimQuad a) s) by ring,
      show s - (quadSteffDivDiff a s)⁻¹ * adimQuad a s =
        s + adimQuad a s / (-quadSteffDivDiff a s) by ring]

private lemma newtonStep_mono_on_Icc {a t₁ t₂ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ sStar a) :
    t₁ - adimQuad a t₁ / deriv (adimQuad a) t₁ ≤
      t₂ - adimQuad a t₂ / deriv (adimQuad a) t₂ := by
  have herr : ∀ t : ℝ, t < sStar a →
      sStar a - (t - adimQuad a t / deriv (adimQuad a) t) =
        (a / 2) * (sStar a - t) ^ 2 / (-deriv (adimQuad a) t) := fun t ht ↦ by
    have hd_neg : deriv (adimQuad a) t < 0 := deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ ht
    have h0 := adimQuad_add a t (sStar a - t)
    rw [add_sub_cancel, adimQuad_sStar ha₁] at h0
    rw [eq_div_iff (neg_pos.mpr hd_neg).ne']
    have hmul : (sStar a - (t - adimQuad a t / deriv (adimQuad a) t)) * (-deriv (adimQuad a) t) =
        -(adimQuad a t + deriv (adimQuad a) t * (sStar a - t)) := by
      have hd_ne := hd_neg.ne
      field_simp [hd_ne]; ring
    linarith
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_lt
  · rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁_lt
    · exact le_rfl
    · rw [adimQuad_sStar ha₁, zero_div, sub_zero]
      have hd_pos : 0 < -deriv (adimQuad a) t₁ :=
        neg_pos.mpr (deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ ht₁_lt)
      linarith [herr t₁ ht₁_lt,
        show 0 ≤ (a / 2) * (sStar a - t₁) ^ 2 / (-deriv (adimQuad a) t₁) by positivity]
  · have ht₁_lt : t₁ < sStar a := lt_of_le_of_lt ht₁₂ ht₂_lt
    set u₁ := sStar a - t₁; set u₂ := sStar a - t₂; set r := Real.sqrt (1 - 2 * a)
    have hd₁ : -deriv (adimQuad a) t₁ = r + a * u₁ := by
      rw [deriv_adimQuad]; linarith [mul_sStar_eq ha₁]
    have hd₂ : -deriv (adimQuad a) t₂ = r + a * u₂ := by
      rw [deriv_adimQuad]; linarith [mul_sStar_eq ha₁]
    have hd₁_pos : 0 < r + a * u₁ := by linarith [deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ ht₁_lt]
    have hd₂_pos : 0 < r + a * u₂ := by linarith [deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ ht₂_lt]
    have hcross : u₂ ^ 2 * (r + a * u₁) ≤ u₁ ^ 2 * (r + a * u₂) := by
      have hr : 0 ≤ r := Real.sqrt_nonneg _; have hu2 : 0 ≤ u₂ := (sub_pos.mpr ht₂_lt).le
      nlinarith [mul_nonneg (show 0 ≤ u₁ - u₂ by linarith)
        (show 0 ≤ r * (u₁ + u₂) + a * u₁ * u₂ by positivity)]
    have hdiv : (a / 2) * u₂ ^ 2 / (r + a * u₂) ≤ (a / 2) * u₁ ^ 2 / (r + a * u₁) := by
      rw [div_le_div_iff₀ hd₂_pos hd₁_pos]; nlinarith
    have he₁ := herr t₁ ht₁_lt; have he₂ := herr t₂ ht₂_lt
    rw [hd₁] at he₁; rw [hd₂] at he₂; linarith

private lemma quadSteffIter_core {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ quadNewtonIter a n ∧
      quadNewtonIter a n ≤ quadSteffIter a n ∧
      quadSteffIter a n ≤ sStar a ∧
      quadSteffIter a n ≤ quadSteffIter a (n + 1) ∧
      (0 < a → quadSteffIter a n < sStar a) := by
  induction n with
  | zero =>
    have hg0 := quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁ le_rfl (sStar_pos a)
    have hs1 : 0 ≤ quadSteffIter a 1 := by
      rw [quadSteffIter_succ, quadSteffIter_zero, quadSteffStep_def, adimQuad_zero]
      linarith [neg_pos.mpr (inv_lt_zero.mpr hg0)]
    exact ⟨by simp, le_rfl, (sStar_pos a).le, by simpa using hs1, fun _ ↦ sStar_pos a⟩
  | succ n ih =>
    rcases ih with ⟨ht_nonneg, hts_le, hs_le, _, hs_lt⟩
    set s := quadSteffIter a n; have hs_nonneg : 0 ≤ s := ht_nonneg.trans hts_le
    have hs1_le : quadSteffIter a (n + 1) ≤ sStar a := by
      rw [quadSteffIter_succ]
      rcases eq_or_lt_of_le hs_le with heq | hlt
      · change quadSteffStep a s ≤ sStar a; rw [heq, quadSteffStep_sStar ha₁]
      · have hg_neg := quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁ hs_nonneg hlt
        have hpos_g : 0 < -quadSteffDivDiff a s := neg_pos.mpr hg_neg
        have hsum_pos : 0 ≤ sStar a + s := by linarith [sStar_pos a]
        linarith [sStar_sub_quadSteffStep ha₁ hg_neg.ne, show 0 ≤ (a ^ 2 / 4) *
          (sStar a - s) ^ 2 * (sStar a + s) / (-quadSteffDivDiff a s) by positivity]
    have hs1_lt : 0 < a → quadSteffIter a (n + 1) < sStar a := fun hap ↦ by
      rw [quadSteffIter_succ]; have hlt : s < sStar a := hs_lt hap
      have hg_neg := quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁ hs_nonneg hlt
      have hpos_g : 0 < -quadSteffDivDiff a s := neg_pos.mpr hg_neg
      have hsub_pos : 0 < sStar a - s := sub_pos.mpr hlt
      have hsum_pos : 0 < sStar a + s := by linarith [sStar_pos a]
      linarith [sStar_sub_quadSteffStep ha₁ hg_neg.ne, show 0 < (a ^ 2 / 4) *
        (sStar a - s) ^ 2 * (sStar a + s) / (-quadSteffDivDiff a s) by positivity]
    have hts1_le : quadNewtonIter a (n + 1) ≤ quadSteffIter a (n + 1) := by
      rw [quadNewtonIter_succ, quadSteffIter_succ]
      exact (newtonStep_mono_on_Icc ha₀ ha₁ hts_le hs_le).trans
        (newtonStep_le_quadSteffStep ha₀ ha₁ hs_nonneg hs_le)
    have ht1_nonneg := quadNewtonIter_nonneg ha₀ ha₁ (n + 1)
    have hs1_nonneg : 0 ≤ quadSteffIter a (n + 1) := ht1_nonneg.trans hts1_le
    refine ⟨ht1_nonneg, hts1_le, hs1_le, ?_, hs1_lt⟩
    rw [quadSteffIter_succ a (n + 1)]
    rcases eq_or_lt_of_le hs1_le with heq | hlt
    · rw [heq, quadSteffStep_sStar ha₁]
    · have hg_neg := quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁ hs1_nonneg hlt
      rw [quadSteffStep_def]
      linarith [mul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr hg_neg.le))
        (adimQuad_nonneg_of_le_sStar ha₀ ha₁ hs1_le)]

/-- Comparison chain $0 \le t_n \le s_n \le s^*(a)$ for $0 \le a \le 1/2$. -/
theorem quadNewtonIter_le_quadSteffIter_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
    (n : ℕ) :
    0 ≤ quadNewtonIter a n ∧
      quadNewtonIter a n ≤ quadSteffIter a n ∧
      quadSteffIter a n ≤ sStar a := by
  rcases quadSteffIter_core ha₀ ha₁ n with ⟨h1, h2, h3, _, _⟩; exact ⟨h1, h2, h3⟩

/-- Nonnegativity $0 \le s_n$ of Steffensen iterates for $0 \le a \le 1/2$. -/
theorem quadSteffIter_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ quadSteffIter a n :=
  (quadSteffIter_core ha₀ ha₁ n).1.trans (quadSteffIter_core ha₀ ha₁ n).2.1

/-- Pointwise dominance $t_n \le s_n$ of Steffensen iterates over Newton iterates. -/
theorem quadNewtonIter_le_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadNewtonIter a n ≤ quadSteffIter a n := (quadSteffIter_core ha₀ ha₁ n).2.1

/-- Upper bound $s_n \le s^*(a)$ for Steffensen iterates when $0 \le a \le 1/2$. -/
theorem quadSteffIter_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffIter a n ≤ sStar a := (quadSteffIter_core ha₀ ha₁ n).2.2.1

/-- Strict upper bound $s_n < s^*(a)$ for Steffensen iterates when $0 < a \le 1/2$. -/
theorem quadSteffIter_lt_sStar {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffIter a n < sStar a := (quadSteffIter_core ha₀.le ha₁ n).2.2.2.2 ha₀

/-- Strict negativity $q_a[s_n, s_n + q_a(s_n)] < 0$ for $0 \le a \le 1/2$. -/
theorem quadSteffDivDiff_quadSteffIter_neg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffDivDiff a (quadSteffIter a n) < 0 := by
  rcases eq_or_lt_of_le ha₀ with rfl | hap
  · simp [quadSteffDivDiff_apply]
  · exact quadSteffDivDiff_neg_of_lt_sStar ha₀ ha₁
      (quadSteffIter_nonneg ha₀ ha₁ n) (quadSteffIter_lt_sStar hap ha₁ n)

/-- Monotonicity of `quadSteffIter a` for $0 \le a \le 1/2$. -/
theorem monotone_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Monotone (quadSteffIter a) :=
  monotone_nat_of_le_succ fun n ↦ (quadSteffIter_core ha₀ ha₁ n).2.2.2.1

/-- Convergence `quadSteffIter a n → sStar a` for $0 \le a \le 1/2$. -/
theorem tendsto_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Tendsto (quadSteffIter a) atTop (𝓝 (sStar a)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_quadNewtonIter ha₀ ha₁) tendsto_const_nhds
    (quadNewtonIter_le_quadSteffIter ha₀ ha₁) (quadSteffIter_le_sStar ha₀ ha₁)

/-- Diagonal rescaled quadratic $p(t) = \frac{a / \eta}{2} t^2 - t + \eta$ ($B = 1$). -/
noncomputable def rescaledAdimQuad (a η t : ℝ) : ℝ := ((a / η) / 2) * t ^ 2 - t + η

theorem rescaledAdimQuad_def (a η t : ℝ) :
    rescaledAdimQuad a η t = ((a / η) / 2) * t ^ 2 - t + η := rfl

/-- Diagonal rescaling identity $p(t) = \eta q_a(t / \eta)$ for $\eta \neq 0$. -/
theorem rescaledAdimQuad_eq_mul_adimQuad {a η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    rescaledAdimQuad a η t = η * adimQuad a (t / η) := by
  simp only [rescaledAdimQuad_def, adimQuad_apply]; field_simp

/-- Initial Steffensen divided difference of `rescaledAdimQuad a η` equals $a / 2 - 1$. -/
theorem rescaledAdimQuad_divDiff_zero {a η : ℝ} (hη : η ≠ 0) :
    (rescaledAdimQuad a η (0 + rescaledAdimQuad a η 0) - rescaledAdimQuad a η 0) /
      rescaledAdimQuad a η 0 = a / 2 - 1 := by
  simp only [rescaledAdimQuad_def, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add]
  field_simp [hη]; ring

/-- Initial Steffensen divided difference $p[0, p(0)] = \frac{1}{B}(\frac{a}{2B} - 1)$ on
`kantorovichQuad K₂ B η`. -/
theorem kantorovichQuad_divDiff_zero {K₂ B η : ℝ} (hB : B ≠ 0) (hη : η ≠ 0) :
    let p := kantorovichQuad K₂ B η
    (p (0 + p 0) - p 0) / p 0 = (1 / B) * ((K₂ * B * η) / (2 * B) - 1) := by
  dsimp only; simp only [kantorovichQuad_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
    zero_add]; field_simp [hB, hη]; ring

/-- Vanishing initial Steffensen divided difference on `kantorovichQuad` when $B = a / 2$. -/
theorem kantorovichQuad_divDiff_zero_eq_zero {K₂ B η a : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hparam : K₂ * B * η = a) (hB : B = a / 2) :
    let p := kantorovichQuad K₂ B η
    (p (0 + p 0) - p 0) / p 0 = 0 := by
  dsimp only; have hB_pos : 0 < B := by linarith
  have hdd := kantorovichQuad_divDiff_zero (K₂ := K₂) hB_pos.ne' hη.ne'; dsimp only at hdd
  rw [hdd, hparam, hB]; field_simp [ha.ne']; ring

/-- Positive initial Steffensen divided difference on `kantorovichQuad` when $0 < B < a / 2$. -/
theorem kantorovichQuad_divDiff_zero_pos {K₂ B η a : ℝ} (hB₀ : 0 < B) (hη : 0 < η)
    (hparam : K₂ * B * η = a) (hB : B < a / 2) :
    let p := kantorovichQuad K₂ B η
    0 < (p (0 + p 0) - p 0) / p 0 := by
  dsimp only; have hdd := kantorovichQuad_divDiff_zero (K₂ := K₂) hB₀.ne' hη.ne'; dsimp only at hdd
  rw [hdd, hparam]; have h1 : 1 < a / (2 * B) := (one_lt_div (by positivity)).mpr (by linarith)
  exact mul_pos (one_div_pos.mpr hB₀) (by linarith)

/-- Wrong-direction first Steffensen step $t_1 < 0 = t_0$ when $0 < B < a / 2$. -/
theorem kantorovichQuad_steffStep_zero_neg {K₂ B η a : ℝ} (hB₀ : 0 < B) (hη : 0 < η)
    (hparam : K₂ * B * η = a) (hB : B < a / 2) :
    let p := kantorovichQuad K₂ B η
    0 - ((p (0 + p 0) - p 0) / p 0)⁻¹ * p 0 < 0 := by
  dsimp only; have hdd := kantorovichQuad_divDiff_zero_pos hB₀ hη hparam hB; dsimp only at hdd
  have hp0 : 0 < kantorovichQuad K₂ B η 0 := by rw [kantorovichQuad_zero]; exact div_pos hη hB₀
  linarith [mul_pos (inv_pos.mpr hdd) hp0]

/-! ### 4. Steffensen's Five-Sequence Error-Bound System and Convergence Rates -/

/-- Coupled state recurrence $(a_n, c_n, r_n)$ for Steffensen's five-sequence bound system. -/
noncomputable def steffSeqTriple (a : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 0)
  | n + 1 =>
    let (an, cn, rn) := steffSeqTriple a n
    let bn := an / (1 - (a / 2) * an * cn)
    let dn := bn * cn
    (an / (1 - a * an * dn), (a ^ 2 / 2) * dn ^ 2 * (rn + cn / 2), rn + dn)

/-- Inverse-derivative bound sequence $a_n$ in Steffensen's five-sequence system. -/
noncomputable def steffSeqA (a : ℝ) (n : ℕ) : ℝ := (steffSeqTriple a n).1

/-- Residual bound sequence $c_n$ in Steffensen's five-sequence system. -/
noncomputable def steffSeqC (a : ℝ) (n : ℕ) : ℝ := (steffSeqTriple a n).2.1

/-- Cumulative step-bound sequence $r_n$ in Steffensen's five-sequence system. -/
noncomputable def steffSeqR (a : ℝ) (n : ℕ) : ℝ := (steffSeqTriple a n).2.2

/-- Inverse divided-difference bound sequence $b_n = \frac{a_n}{1 - \frac{a}{2} a_n c_n}$. -/
noncomputable def steffSeqB (a : ℝ) (n : ℕ) : ℝ :=
  steffSeqA a n / (1 - (a / 2) * steffSeqA a n * steffSeqC a n)

/-- Step-length bound sequence $d_n = b_n c_n$ in Steffensen's five-sequence system. -/
noncomputable def steffSeqD (a : ℝ) (n : ℕ) : ℝ := steffSeqB a n * steffSeqC a n

@[simp, grind =] theorem steffSeqTriple_zero (a : ℝ) : steffSeqTriple a 0 = (1, 1, 0) := rfl
theorem steffSeqA_def (a : ℝ) (n : ℕ) : steffSeqA a n = (steffSeqTriple a n).1 := rfl
theorem steffSeqC_def (a : ℝ) (n : ℕ) : steffSeqC a n = (steffSeqTriple a n).2.1 := rfl
theorem steffSeqR_def (a : ℝ) (n : ℕ) : steffSeqR a n = (steffSeqTriple a n).2.2 := rfl
theorem steffSeqB_def (a : ℝ) (n : ℕ) :
    steffSeqB a n = steffSeqA a n / (1 - (a / 2) * steffSeqA a n * steffSeqC a n) := rfl
theorem steffSeqD_def (a : ℝ) (n : ℕ) : steffSeqD a n = steffSeqB a n * steffSeqC a n := rfl
@[simp, grind =] theorem steffSeqA_zero (a : ℝ) : steffSeqA a 0 = 1 := rfl
@[simp, grind =] theorem steffSeqC_zero (a : ℝ) : steffSeqC a 0 = 1 := rfl
@[simp, grind =] theorem steffSeqR_zero (a : ℝ) : steffSeqR a 0 = 0 := rfl
@[simp, grind =] theorem steffSeqB_zero (a : ℝ) : steffSeqB a 0 = (1 - a / 2)⁻¹ := by
  rw [steffSeqB_def, steffSeqA_zero, steffSeqC_zero]; ring_nf
@[simp, grind =] theorem steffSeqD_zero (a : ℝ) : steffSeqD a 0 = (1 - a / 2)⁻¹ := by
  rw [steffSeqD_def, steffSeqB_zero, steffSeqC_zero, mul_one]
@[simp, grind =] theorem steffSeqA_succ (a : ℝ) (n : ℕ) :
    steffSeqA a (n + 1) = steffSeqA a n / (1 - a * steffSeqA a n * steffSeqD a n) := rfl
@[simp, grind =] theorem steffSeqC_succ (a : ℝ) (n : ℕ) :
    steffSeqC a (n + 1) =
      (a ^ 2 / 2) * steffSeqD a n ^ 2 * (steffSeqR a n + steffSeqC a n / 2) := rfl
@[simp, grind =] theorem steffSeqR_succ (a : ℝ) (n : ℕ) :
    steffSeqR a (n + 1) = steffSeqR a n + steffSeqD a n := rfl

private lemma steffSeq_core {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    steffSeqA a n = -(deriv (adimQuad a) (quadSteffIter a n))⁻¹ ∧
      steffSeqC a n = adimQuad a (quadSteffIter a n) ∧
      steffSeqR a n = quadSteffIter a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hA, hC, hR⟩; set s := quadSteffIter a n
    have hd_neg : deriv (adimQuad a) s < 0 := by
      rcases eq_or_lt_of_le ha₀ with rfl | hap
      · simp
      · exact deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ (quadSteffIter_lt_sStar hap ha₁ n)
    have hg_neg : quadSteffDivDiff a s < 0 := quadSteffDivDiff_quadSteffIter_neg ha₀ ha₁ n
    have ha_pos : 0 < steffSeqA a n := by rw [hA]; exact neg_pos.mpr (inv_lt_zero.mpr hd_neg)
    have hderiv_s : deriv (adimQuad a) s = -(steffSeqA a n)⁻¹ := by
      rw [hA, inv_neg, neg_neg, inv_inv]
    have hg_alg : quadSteffDivDiff a s =
        -(1 - (a / 2) * steffSeqA a n * steffSeqC a n) / steffSeqA a n := by
      rw [quadSteffDivDiff_def, hderiv_s, hC]; field_simp [ha_pos.ne']; ring
    have hdenB_ne : 1 - (a / 2) * steffSeqA a n * steffSeqC a n ≠ 0 := by
      intro hzero; rw [hzero, neg_zero, zero_div] at hg_alg; linarith
    have hB : steffSeqB a n = -(quadSteffDivDiff a s)⁻¹ := by
      rw [steffSeqB_def, hg_alg]; field_simp [ha_pos.ne', hdenB_ne]
    have hD : steffSeqD a n = quadSteffIter a (n + 1) - s := by
      rw [steffSeqD_def, hB, hC, quadSteffIter_succ, quadSteffStep_def]; ring
    have hd1_neg : deriv (adimQuad a) (quadSteffIter a (n + 1)) < 0 := by
      rcases eq_or_lt_of_le ha₀ with rfl | hap
      · simp
      · exact deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ (quadSteffIter_lt_sStar hap ha₁ (n + 1))
    have hs1_eq : quadSteffIter a (n + 1) = s + steffSeqD a n := by linarith
    have hd1_alg : deriv (adimQuad a) (quadSteffIter a (n + 1)) =
        -(1 - a * steffSeqA a n * steffSeqD a n) / steffSeqA a n := by
      rw [hs1_eq, deriv_adimQuad]; rw [deriv_adimQuad] at hderiv_s
      rw [show a * (s + steffSeqD a n) - 1 = (a * s - 1) + a * steffSeqD a n by ring, hderiv_s]
      field_simp [ha_pos.ne']; ring
    have hdenA_ne : 1 - a * steffSeqA a n * steffSeqD a n ≠ 0 := by
      intro hzero; rw [hzero, neg_zero, zero_div] at hd1_alg; linarith
    have hstep_eq : adimQuad a s = -quadSteffDivDiff a s * steffSeqD a n := by
      rw [steffSeqD_def, hB, hC]; field_simp [hg_neg.ne]
    refine ⟨by rw [steffSeqA_succ, hd1_alg]; field_simp [ha_pos.ne', hdenA_ne], ?_,
      by rw [steffSeqR_succ, hR, hD]; ring⟩
    rw [hs1_eq, adimQuad_add]; symm
    calc adimQuad a s + deriv (adimQuad a) s * steffSeqD a n + (a / 2) * steffSeqD a n ^ 2
        = (-quadSteffDivDiff a s * steffSeqD a n) + deriv (adimQuad a) s * steffSeqD a n +
            (a / 2) * steffSeqD a n ^ 2 := by rw [← hstep_eq]
      _ = (a / 2) * steffSeqD a n * (steffSeqD a n - adimQuad a s) := by
          rw [quadSteffDivDiff_def]; ring
      _ = (a / 2) * steffSeqD a n * (steffSeqD a n + quadSteffDivDiff a s * steffSeqD a n) := by
          rw [hstep_eq]; ring
      _ = steffSeqC a (n + 1) := by
          rw [quadSteffDivDiff_def, deriv_adimQuad, ← hC, ← hR, steffSeqC_succ]; ring

/-- Signed derivative formula $q_a'(s_n) = -a_n^{-1}$ for $0 \le a \le 1/2$. -/
theorem deriv_adimQuad_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    deriv (adimQuad a) (quadSteffIter a n) = -(steffSeqA a n)⁻¹ := by
  rw [(steffSeq_core ha₀ ha₁ n).1, inv_neg, neg_neg, inv_inv]

/-- Strict positivity $0 < a_n$ in Steffensen's five-sequence system for $0 \le a \le 1/2$. -/
theorem steffSeqA_pos {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < steffSeqA a n := by
  rw [(steffSeq_core ha₀ ha₁ n).1]
  rcases eq_or_lt_of_le ha₀ with rfl | hap
  · simp
  · exact neg_pos.mpr (inv_lt_zero.mpr
      (deriv_adimQuad_neg_of_lt_sStar ha₀ ha₁ (quadSteffIter_lt_sStar hap ha₁ n)))

/-- Absolute-value inverse-derivative identity $|q_a'(s_n)^{-1}| = a_n$ for $0 \le a \le 1/2$. -/
theorem abs_inv_deriv_adimQuad_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    |(deriv (adimQuad a) (quadSteffIter a n))⁻¹| = steffSeqA a n := by
  rw [show (deriv (adimQuad a) (quadSteffIter a n))⁻¹ = -steffSeqA a n by
    linarith [(steffSeq_core ha₀ ha₁ n).1], abs_neg, abs_of_pos (steffSeqA_pos ha₀ ha₁ n)]

/-- Exact residual identity $q_a(s_n) = c_n$ for $0 \le a \le 1/2$. -/
theorem adimQuad_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    adimQuad a (quadSteffIter a n) = steffSeqC a n := (steffSeq_core ha₀ ha₁ n).2.1.symm

/-- Nonnegativity $0 \le c_n$ for $0 \le a \le 1/2$. -/
theorem steffSeqC_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ steffSeqC a n := by
  rw [← adimQuad_quadSteffIter ha₀ ha₁ n]
  exact adimQuad_nonneg_of_le_sStar ha₀ ha₁ (quadSteffIter_le_sStar ha₀ ha₁ n)

/-- Strict positivity $0 < c_n$ when $0 < a \le 1/2$. -/
theorem steffSeqC_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < steffSeqC a n := by
  rw [← adimQuad_quadSteffIter ha₀.le ha₁ n]
  exact adimQuad_pos_of_lt_sStar ha₀.le ha₁ (quadSteffIter_lt_sStar ha₀ ha₁ n)

/-- Absolute-value residual identity $|q_a(s_n)| = c_n$ for $0 \le a \le 1/2$. -/
theorem abs_adimQuad_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    |adimQuad a (quadSteffIter a n)| = steffSeqC a n := by
  rw [adimQuad_quadSteffIter ha₀ ha₁ n, abs_of_nonneg (steffSeqC_nonneg ha₀ ha₁ n)]

/-- Banach-invertibility bound $\frac{a}{2} a_n c_n < 1$ for $0 \le a \le 1/2$. -/
theorem half_mul_steffSeqA_mul_steffSeqC_lt_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    (a / 2) * steffSeqA a n * steffSeqC a n < 1 := by
  have hg_neg := quadSteffDivDiff_quadSteffIter_neg ha₀ ha₁ n
  rw [quadSteffDivDiff_def, deriv_adimQuad_quadSteffIter ha₀ ha₁ n,
    adimQuad_quadSteffIter ha₀ ha₁ n] at hg_neg
  have ha_pos := steffSeqA_pos ha₀ ha₁ n; have hmul := mul_neg_of_pos_of_neg ha_pos hg_neg
  linarith [show steffSeqA a n * (-(steffSeqA a n)⁻¹ + (a / 2) * steffSeqC a n) =
    -1 + (a / 2) * steffSeqA a n * steffSeqC a n by field_simp [ha_pos.ne']]

/-- Strict positivity $0 < b_n$ for $0 \le a \le 1/2$. -/
theorem steffSeqB_pos {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < steffSeqB a n := by
  rw [steffSeqB_def]; exact div_pos (steffSeqA_pos ha₀ ha₁ n)
    (by linarith [half_mul_steffSeqA_mul_steffSeqC_lt_one ha₀ ha₁ n])

/-- Divided-difference identity $q_a[s_n, s_n + q_a(s_n)] = -b_n^{-1}$ for $0 \le a \le 1/2$. -/
theorem quadSteffDivDiff_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffDivDiff a (quadSteffIter a n) = -(steffSeqB a n)⁻¹ := by
  have ha_pos := steffSeqA_pos ha₀ ha₁ n
  have hden : 1 - (a / 2) * steffSeqA a n * steffSeqC a n ≠ 0 := by
    linarith [half_mul_steffSeqA_mul_steffSeqC_lt_one ha₀ ha₁ n]
  rw [quadSteffDivDiff_def, deriv_adimQuad_quadSteffIter ha₀ ha₁ n,
    adimQuad_quadSteffIter ha₀ ha₁ n, steffSeqB_def]; field_simp [ha_pos.ne', hden]; ring

/-- Absolute-value divided-difference identity $|q_a[s_n, s_n + q_a(s_n)]^{-1}| = b_n$ for
$0 \le a \le 1/2$. -/
theorem abs_inv_quadSteffDivDiff_quadSteffIter {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    |(quadSteffDivDiff a (quadSteffIter a n))⁻¹| = steffSeqB a n := by
  rw [quadSteffDivDiff_quadSteffIter ha₀ ha₁ n, inv_neg, abs_neg, inv_inv,
    abs_of_pos (steffSeqB_pos ha₀ ha₁ n)]

/-- Exact iterate realization $s_n = r_n$ for $0 \le a \le 1/2$. -/
theorem quadSteffIter_eq_steffSeqR {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffIter a n = steffSeqR a n := (steffSeq_core ha₀ ha₁ n).2.2.symm

/-- Exact step realization $s_{n+1} - s_n = d_n$ for $0 \le a \le 1/2$. -/
theorem quadSteffIter_succ_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    quadSteffIter a (n + 1) - quadSteffIter a n = steffSeqD a n := by
  rw [quadSteffIter_eq_steffSeqR ha₀ ha₁ (n + 1), quadSteffIter_eq_steffSeqR ha₀ ha₁ n,
    steffSeqR_succ]; ring

/-- Nonnegativity $0 \le d_n$ for $0 \le a \le 1/2$. -/
theorem steffSeqD_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ steffSeqD a n :=
  mul_nonneg (steffSeqB_pos ha₀ ha₁ n).le (steffSeqC_nonneg ha₀ ha₁ n)

/-- Strict positivity $0 < d_n$ when $0 < a \le 1/2$. -/
theorem steffSeqD_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 < steffSeqD a n :=
  mul_pos (steffSeqB_pos ha₀.le ha₁ n) (steffSeqC_pos ha₀ ha₁ n)

/-- Absolute-value step identity $|s_{n+1} - s_n| = d_n$ for $0 \le a \le 1/2$. -/
theorem abs_quadSteffIter_succ_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    |quadSteffIter a (n + 1) - quadSteffIter a n| = steffSeqD a n := by
  rw [quadSteffIter_succ_sub ha₀ ha₁ n, abs_of_nonneg (steffSeqD_nonneg ha₀ ha₁ n)]

/-- Disproof of the un-inverted step $s_1 = s_0 - q_a[s_0, s_0 + q_a(s_0)]$ at $n = 0$
($s_0 = 0$) for $0 < a \le 1/2$: $|s_1 - s_0| = 1 - a / 2 \neq (1 - a / 2)^{-1} = d_0$. -/
theorem quadSteff_literal_step_zero_ne {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    |(0 : ℝ) - quadSteffDivDiff a 0 - 0| ≠ steffSeqD a 0 := by
  rw [quadSteffDivDiff_zero, steffSeqD_zero, show (0 : ℝ) - (a / 2 - 1) - 0 = 1 - a / 2 by ring,
    abs_of_pos (by linarith : 0 < 1 - a / 2)]
  intro h; have h1 : (1 - a / 2) ^ 2 = 1 := by
    calc (1 - a / 2) ^ 2 = (1 - a / 2) * (1 - a / 2) := by ring
      _ = (1 - a / 2) * (1 - a / 2)⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel₀ (by linarith)
  nlinarith

/-- Partial-sum representation $r_n = \sum_{k=0}^{n-1} d_k$. -/
theorem steffSeqR_eq_sum_range (a : ℝ) (n : ℕ) :
    steffSeqR a n = ∑ k ∈ Finset.range n, steffSeqD a k := by
  induction n with
  | zero => simp
  | succ n ih => rw [steffSeqR_succ, Finset.sum_range_succ, ih]

/-- Nonnegativity $0 \le r_n$ for $0 \le a \le 1/2$. -/
theorem steffSeqR_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    0 ≤ steffSeqR a n := by
  rw [← quadSteffIter_eq_steffSeqR ha₀ ha₁ n]; exact quadSteffIter_nonneg ha₀ ha₁ n

/-- Upper bound $r_n \le s^*(a)$ for $0 \le a \le 1/2$. -/
theorem steffSeqR_le_sStar {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    steffSeqR a n ≤ sStar a := by
  rw [← quadSteffIter_eq_steffSeqR ha₀ ha₁ n]; exact quadSteffIter_le_sStar ha₀ ha₁ n

/-- Banach-invertibility bound $a a_n d_n < 1$ for $0 \le a \le 1/2$. -/
theorem mul_steffSeqA_mul_steffSeqD_lt_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    a * steffSeqA a n * steffSeqD a n < 1 := by
  have ha1_pos := steffSeqA_pos ha₀ ha₁ (n + 1); rw [steffSeqA_succ] at ha1_pos
  linarith [pos_of_div_pos (steffSeqA_pos ha₀ ha₁ n) ha1_pos]

/-- Convergence `steffSeqR a n → sStar a` for $0 \le a \le 1/2$. -/
theorem tendsto_steffSeqR {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Tendsto (steffSeqR a) atTop (𝓝 (sStar a)) := by
  rw [← funext (quadSteffIter_eq_steffSeqR ha₀ ha₁)]; exact tendsto_quadSteffIter ha₀ ha₁

/-- Infinite-series identity $\sum_{n=0}^\infty d_n = s^*(a)$ for Steffensen's step sequence. -/
theorem hasSum_steffSeqD {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    HasSum (steffSeqD a) (sStar a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (steffSeqD_nonneg ha₀ ha₁) (sStar a)]
  simpa [← steffSeqR_eq_sum_range] using tendsto_steffSeqR ha₀ ha₁

/-- Evaluation $\sum'_{n=0}^\infty d_n = s^*(a)$ for Steffensen's step sequence. -/
theorem tsum_steffSeqD {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∑' n, steffSeqD a n = sStar a := (hasSum_steffSeqD ha₀ ha₁).tsum_eq

/-- Residual convergence `steffSeqC a n → 0` for $0 \le a \le 1/2$. -/
theorem tendsto_steffSeqC {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Tendsto (steffSeqC a) atTop (𝓝 0) := by
  have hcont : Tendsto (fun n ↦ adimQuad a (quadSteffIter a n)) atTop
      (𝓝 (adimQuad a (sStar a))) :=
    ((continuous_adimQuad a).tendsto (sStar a)).comp (tendsto_quadSteffIter ha₀ ha₁)
  rwa [adimQuad_sStar ha₁, funext (adimQuad_quadSteffIter ha₀ ha₁)] at hcont

/-- Quadratic discriminant invariant $(1 / a_n)^2 - 2 a c_n = 1 - 2a$ for $0 \le a \le 1/2$. -/
theorem steffSeq_invariant {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    (1 / steffSeqA a n) ^ 2 - 2 * a * steffSeqC a n = 1 - 2 * a := by
  have hdisc := deriv_adimQuad_sq_sub_two_mul a (quadSteffIter a n)
  rw [deriv_adimQuad_quadSteffIter ha₀ ha₁ n, adimQuad_quadSteffIter ha₀ ha₁ n] at hdisc
  linarith [show (-(steffSeqA a n)⁻¹) ^ 2 = (1 / steffSeqA a n) ^ 2 by rw [one_div]; ring]

private lemma steffSeqC_eq_div {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    steffSeqC a n = (1 / steffSeqA a n) * steffSeqD a n / (1 + (a / 2) * steffSeqD a n) := by
  have ha_pos := steffSeqA_pos ha₀ ha₁ n; have hd_nn := steffSeqD_nonneg ha₀ ha₁ n
  have hden1 : 0 < 1 + (a / 2) * steffSeqD a n := by positivity
  have hdenB : 1 - (a / 2) * steffSeqA a n * steffSeqC a n ≠ 0 := by
    linarith [half_mul_steffSeqA_mul_steffSeqC_lt_one ha₀ ha₁ n]
  rw [eq_div_iff hden1.ne', steffSeqD_def, steffSeqB_def]
  set A := steffSeqA a n; set C := steffSeqC a n
  have h2 : 2 - C * a * A ≠ 0 := by intro h; exact hdenB (by linarith)
  field_simp [ha_pos.ne', hdenB, h2]; ring

/-- Closed expression for $1 / a_n$ in terms of $d_n$ in Steffensen's five-sequence system. -/
theorem one_div_steffSeqA_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    1 / steffSeqA a n =
      a * steffSeqD a n / (1 + (a / 2) * steffSeqD a n) +
        Real.sqrt ((a * steffSeqD a n / (1 + (a / 2) * steffSeqD a n)) ^ 2 + (1 - 2 * a)) := by
  set α := 1 / steffSeqA a n; set c := steffSeqC a n; set d := steffSeqD a n
  set w := a * d / (1 + (a / 2) * d)
  have hα_pos : 0 < α := one_div_pos.mpr (steffSeqA_pos ha₀ ha₁ n)
  have hc_nonneg : 0 ≤ c := steffSeqC_nonneg ha₀ ha₁ n
  have hac_eq : a * c = α * w := by
    change a * steffSeqC a n = α * (a * d / (1 + (a / 2) * d))
    rw [steffSeqC_eq_div ha₀ ha₁ n]; ring
  have hinv := steffSeq_invariant ha₀ ha₁ n
  have hsq : (α - w) ^ 2 = w ^ 2 + (1 - 2 * a) := by
    linarith [show (α - w) ^ 2 - w ^ 2 = α ^ 2 - 2 * (α * w) by ring, hac_eq]
  have hsub_nonneg : 0 ≤ α - w := by
    have hprod : α * (α - w) = (1 - 2 * a) + a * c := by
      linarith [show α * (α - w) = α ^ 2 - α * w by ring, hac_eq]
    exact nonneg_of_mul_nonneg_right (by rw [hprod]; nlinarith) hα_pos
  linarith [show Real.sqrt (w ^ 2 + (1 - 2 * a)) = α - w by rw [← hsq, Real.sqrt_sq hsub_nonneg]]

/-- Repaired alternative recurrence
$c_{n+1} = \left(1 - \frac{1}{a_n} + \frac{a}{2} c_n\right)\frac{a}{2} d_n^2$
for $0 \le a \le 1/2$. -/
theorem steffSeqC_succ_eq_mul_sq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    steffSeqC a (n + 1) =
      (1 - 1 / steffSeqA a n + (a / 2) * steffSeqC a n) * (a / 2) * steffSeqD a n ^ 2 := by
  have hderiv := deriv_adimQuad_quadSteffIter ha₀ ha₁ n
  rw [quadSteffIter_eq_steffSeqR ha₀ ha₁ n, deriv_adimQuad, ← one_div] at hderiv
  rw [steffSeqC_succ]; linear_combination (a / 2 * steffSeqD a n ^ 2) * hderiv

/-- Explicit evaluation $c_1 = 1 / 9$ at $a = 1/2$. -/
theorem steffSeqC_half_one : steffSeqC (1 / 2) 1 = 1 / 9 := by
  rw [steffSeqC_succ, steffSeqR_zero, steffSeqC_zero, steffSeqD_zero]; norm_num

/-- Disproof of the literal sign $((1 / a_n + 1) + \frac{a}{2} c_n)\frac{a}{2} d_n^2$
at $a = 1/2$, $n = 0$. -/
theorem steffSeqC_literal_iv_ne :
    steffSeqC (1 / 2) 1 ≠
      ((1 / steffSeqA (1 / 2) 0 + 1) + ((1 / 2 : ℝ) / 2) * steffSeqC (1 / 2) 0) *
        ((1 / 2) / 2) * steffSeqD (1 / 2) 0 ^ 2 := by
  rw [steffSeqC_half_one, steffSeqA_zero, steffSeqC_zero, steffSeqD_zero]; norm_num

/-- Exact scalar rate-of-convergence recurrence for $d_{n+1}$ in terms of $d_n$ and
$\alpha_n = \frac{a d_n}{1 + (a/2) d_n} + \sqrt{(\frac{a d_n}{1 + (a/2) d_n})^2 + (1 - 2a)}$
for $0 \le a \le 1/2$. -/
theorem steffSeqD_succ_eq_rate {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (n : ℕ) :
    let d := steffSeqD a n
    let w := a * d / (1 + (a / 2) * d)
    let α := w + Real.sqrt (w ^ 2 + (1 - 2 * a))
    let c₁ := (a / 2) * ((1 - α) + (a / 2) * (α * d / (1 + (a / 2) * d))) * d ^ 2
    0 < (α - a * d) - (a / 2) * c₁ ∧
      steffSeqD a (n + 1) = c₁ / ((α - a * d) - (a / 2) * c₁) := by
  dsimp only
  have ha_pos := steffSeqA_pos ha₀ ha₁ n; have ha1_pos := steffSeqA_pos ha₀ ha₁ (n + 1)
  have hdenA : 1 - a * steffSeqA a n * steffSeqD a n ≠ 0 := by
    linarith [mul_steffSeqA_mul_steffSeqD_lt_one ha₀ ha₁ n]
  have hα₁ : 1 / steffSeqA a (n + 1) = 1 / steffSeqA a n - a * steffSeqD a n := by
    rw [steffSeqA_succ]; field_simp [ha_pos.ne', hdenA]
  rw [← one_div_steffSeqA_eq ha₀ ha₁ n, ← steffSeqC_eq_div ha₀ ha₁ n, ← hα₁,
    show (a / 2) * ((1 - 1 / steffSeqA a n) + (a / 2) * steffSeqC a n) * steffSeqD a n ^ 2 =
      steffSeqC a (n + 1) by rw [steffSeqC_succ_eq_mul_sq ha₀ ha₁ n]; ring]
  have hnum_pos : 0 < 1 - (a / 2) * steffSeqA a (n + 1) * steffSeqC a (n + 1) := by
    linarith [half_mul_steffSeqA_mul_steffSeqC_lt_one ha₀ ha₁ (n + 1)]
  have hden_eq : 1 / steffSeqA a (n + 1) - (a / 2) * steffSeqC a (n + 1) =
      (1 - (a / 2) * steffSeqA a (n + 1) * steffSeqC a (n + 1)) / steffSeqA a (n + 1) := by
    field_simp [ha1_pos.ne']
  rw [hden_eq, steffSeqD_def, steffSeqB_def]
  exact ⟨div_pos hnum_pos ha1_pos, by field_simp [ha1_pos.ne', hnum_pos.ne']⟩

/-- Disproof of the literal scalar rate formula
$\frac{a}{2} \frac{(1 + \alpha_n) + (a/2)\alpha_n d_n / (1 + (a/2)d_n)}{\alpha_n
(1 - (a/2) d_n / (1 + (a/2)d_n))} d_n^2$ at $n = 0$ for every $0 < a \le 1/2$. -/
theorem steffSeqD_literal_rate_ne {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 2) :
    let d := steffSeqD a 0
    let w := a * d / (1 + (a / 2) * d)
    let α := w + Real.sqrt (w ^ 2 + (1 - 2 * a))
    steffSeqD a 1 ≠
      (a / 2) * (((1 + α) + (a / 2) * (α * d / (1 + (a / 2) * d))) /
        (α * (1 - (a / 2) * (d / (1 + (a / 2) * d))))) * d ^ 2 := by
  dsimp only
  rw [← one_div_steffSeqA_eq ha₀.le ha₁ 0, steffSeqA_zero, div_one, one_mul, one_mul]
  have h2a : 2 - a ≠ 0 := by linarith
  have hd_eq : steffSeqD a 0 = 2 / (2 - a) := by
    rw [steffSeqD_zero, inv_eq_one_div]; field_simp [h2a]
  have h1d : 1 + (a / 2) * steffSeqD a 0 = 2 / (2 - a) := by
    rw [hd_eq]; field_simp [h2a]; ring
  have hden2 : 2 * (2 - 3 * a) * (2 - a) - a ^ 3 ≠ 0 :=
    (show 0 < 2 * (2 - 3 * a) * (2 - a) - a ^ 3 by nlinarith [sq_nonneg a]).ne'
  have hc1 : steffSeqC a 1 = a ^ 2 / (2 - a) ^ 2 := by
    rw [steffSeqC_succ, steffSeqR_zero, steffSeqC_zero, hd_eq]; field_simp [h2a]; ring
  have ha1 : steffSeqA a 1 = (2 - a) / (2 - 3 * a) := by
    rw [steffSeqA_succ, steffSeqA_zero, hd_eq]; field_simp [h2a, show 2 - 3 * a ≠ 0 by linarith]
    ring
  have hdenB : 1 - a / 2 * ((2 - a) / (2 - 3 * a)) * (a ^ 2 / (2 - a) ^ 2) ≠ 0 := by
    have : 0 < 1 - a / 2 * ((2 - a) / (2 - 3 * a)) * (a ^ 2 / (2 - a) ^ 2) := by
      rw [sub_pos, show a / 2 * ((2 - a) / (2 - 3 * a)) * (a ^ 2 / (2 - a) ^ 2) =
        a ^ 3 / (2 * (2 - 3 * a) * (2 - a)) by field_simp [h2a, show 2 - 3 * a ≠ 0 by linarith],
        div_lt_one (by nlinarith)]; nlinarith [sq_nonneg a]
    exact this.ne'
  have hd1 : steffSeqD a 1 = 2 * a ^ 2 / (2 * (2 - 3 * a) * (2 - a) - a ^ 3) := by
    rw [steffSeqD_def, steffSeqB_def, ha1, hc1]; field_simp [h2a, show 2 - a * 3 ≠ 0 by linarith,
      hdenB, hden2]
  have hrhs : (a / 2) * (((1 + 1) + (a / 2) * (steffSeqD a 0 / (1 + (a / 2) * steffSeqD a 0))) /
      (1 - (a / 2) * (steffSeqD a 0 / (1 + (a / 2) * steffSeqD a 0)))) * steffSeqD a 0 ^ 2 =
      2 * a * (4 + a) / (2 - a) ^ 3 := by rw [h1d, hd_eq]; field_simp [h2a]; ring
  rw [hd1, hrhs]; intro heq
  have hcross := (div_eq_div_iff hden2 (pow_ne_zero 3 h2a)).mp heq
  nlinarith [mul_pos ha₀ (show 0 < 32 * (1 - 2 * a) + 4 * a ^ 2 * (5 - a) by nlinarith)]

/-- Uniform upper bound $b_n \le (\sqrt{1 - 2a})^{-1}$ for simple roots $0 \le a < 1/2$. -/
theorem steffSeqB_le_inv_sqrt {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2) (n : ℕ) :
    steffSeqB a n ≤ (Real.sqrt (1 - 2 * a))⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * a) := Real.sqrt_pos.mpr (by linarith)
  have hg_le : quadSteffDivDiff a (quadSteffIter a n) ≤ -Real.sqrt (1 - 2 * a) :=
    (quadSteffDivDiff_mono_on_nonneg ha₀ (quadSteffIter_nonneg ha₀ ha₁.le n)
      (quadSteffIter_le_sStar ha₀ ha₁.le n)).trans_eq (quadSteffDivDiff_sStar ha₁.le)
  rw [show steffSeqB a n = (-quadSteffDivDiff a (quadSteffIter a n))⁻¹ by
    rw [quadSteffDivDiff_quadSteffIter ha₀ ha₁.le n, neg_neg, inv_inv]]
  exact inv_anti₀ hsqrt_pos (by linarith)

/-- Quadratic convergence bound
$d_{n+1} \le \frac{a^2 (s^*(a) + 1/2)}{2 \sqrt{1 - 2a}}\, d_n^2$ for $0 < a < 1/2$. -/
theorem steffSeqD_succ_le_quadratic {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (n : ℕ) :
    steffSeqD a (n + 1) ≤
      (a ^ 2 * (sStar a + 1 / 2) / (2 * Real.sqrt (1 - 2 * a))) * steffSeqD a n ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * a) := Real.sqrt_pos.mpr (by linarith)
  have hc_le_one : steffSeqC a n ≤ 1 := by
    rw [← adimQuad_quadSteffIter ha₀.le ha₁.le n]
    exact adimQuad_le_one_of_mem_Icc ha₀.le ha₁.le (quadSteffIter_nonneg ha₀.le ha₁.le n)
      (quadSteffIter_le_sStar ha₀.le ha₁.le n)
  have hr_le := steffSeqR_le_sStar ha₀.le ha₁.le n
  have hc1_le : steffSeqC a (n + 1) ≤ (a ^ 2 / 2) * (sStar a + 1 / 2) * steffSeqD a n ^ 2 := by
    rw [steffSeqC_succ]; calc (a ^ 2 / 2) * steffSeqD a n ^ 2 * (steffSeqR a n + steffSeqC a n / 2)
        ≤ (a ^ 2 / 2) * steffSeqD a n ^ 2 * (sStar a + 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (a ^ 2 / 2) * (sStar a + 1 / 2) * steffSeqD a n ^ 2 := by ring
  rw [steffSeqD_def]
  calc steffSeqB a (n + 1) * steffSeqC a (n + 1)
      ≤ (Real.sqrt (1 - 2 * a))⁻¹ * ((a ^ 2 / 2) * (sStar a + 1 / 2) * steffSeqD a n ^ 2) :=
        mul_le_mul (steffSeqB_le_inv_sqrt ha₀.le ha₁ (n + 1)) hc1_le
          (steffSeqC_nonneg ha₀.le ha₁.le (n + 1)) (inv_nonneg.mpr hsqrt_pos.le)
    _ = (a ^ 2 * (sStar a + 1 / 2) / (2 * Real.sqrt (1 - 2 * a))) * steffSeqD a n ^ 2 := by ring

/-- Existential Q-order-2 bound for `steffSeqD a` when $0 < a < 1/2$. -/
theorem exists_pos_steffSeqD_succ_le_sq {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, steffSeqD a (n + 1) ≤ C * steffSeqD a n ^ 2 :=
  ⟨a ^ 2 * (sStar a + 1 / 2) / (2 * Real.sqrt (1 - 2 * a)), by
    have hsqrt_pos : 0 < Real.sqrt (1 - 2 * a) := Real.sqrt_pos.mpr (by linarith)
    have hs_pos : 0 < sStar a := sStar_pos a; positivity, steffSeqD_succ_le_quadratic ha₀ ha₁⟩

/-- Strict positivity $0 < d_n$ at $a = 1/2$. -/
theorem steffSeqD_half_pos (n : ℕ) : 0 < steffSeqD (1 / 2) n :=
  steffSeqD_pos (by norm_num) le_rfl n

private lemma quadSteffIter_half_lt_two (n : ℕ) : quadSteffIter (1 / 2) n < 2 := by
  have h := quadSteffIter_lt_sStar (a := 1 / 2) (by norm_num) le_rfl n; rwa [sStar_half] at h

private lemma steffSeqD_half_eq_of_err (n : ℕ) :
    let u := 2 - quadSteffIter (1 / 2) n
    steffSeqD (1 / 2) n = 4 * u / (8 - u) := by
  dsimp only; set s := quadSteffIter (1 / 2) n; set u := 2 - s
  have hu_pos : 0 < u := sub_pos.mpr (quadSteffIter_half_lt_two n)
  have hu_le : u ≤ 2 := by linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl n]
  have hq : adimQuad (1 / 2) s = u ^ 2 / 4 := by rw [show s = 2 - u by ring, adimQuad_apply]; ring
  have hg : quadSteffDivDiff (1 / 2) s = -u * (8 - u) / 16 := by
    rw [show s = 2 - u by ring, quadSteffDivDiff_apply]; ring
  rw [← quadSteffIter_succ_sub (a := 1 / 2) (by norm_num) le_rfl n,
    quadSteffIter_succ, quadSteffStep_def, show s - (quadSteffDivDiff (1 / 2) s)⁻¹ *
      adimQuad (1 / 2) s - s = -(quadSteffDivDiff (1 / 2) s)⁻¹ * adimQuad (1 / 2) s by ring, hq, hg]
  field_simp [hu_pos.ne', show 8 - u ≠ 0 by linarith]; ring

private lemma steffSeqD_half_ratio_eq (n : ℕ) :
    let u := 2 - quadSteffIter (1 / 2) n
    let u' := 2 - quadSteffIter (1 / 2) (n + 1)
    steffSeqD (1 / 2) (n + 1) / steffSeqD (1 / 2) n = (4 - u) / (8 - u') := by
  dsimp only; set u := 2 - quadSteffIter (1 / 2) n; set u' := 2 - quadSteffIter (1 / 2) (n + 1)
  have hu_pos : 0 < u := sub_pos.mpr (quadSteffIter_half_lt_two n)
  have hu_le : u ≤ 2 := by linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl n]
  have hu'_le : u' ≤ 2 := by
    linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl (n + 1)]
  have hd : steffSeqD (1 / 2) n = 4 * u / (8 - u) := steffSeqD_half_eq_of_err n
  have hd' : steffSeqD (1 / 2) (n + 1) = 4 * u' / (8 - u') := steffSeqD_half_eq_of_err (n + 1)
  have hu'_eq : u' = u * (4 - u) / (8 - u) := by
    rw [show u' = u - steffSeqD (1 / 2) n by
      linarith [quadSteffIter_succ_sub (a := 1 / 2) (by norm_num) le_rfl n], hd]
    field_simp [show 8 - u ≠ 0 by linarith]; ring
  rw [hd, hd']; nth_rw 1 [hu'_eq]
  field_simp [hu_pos.ne', show 8 - u ≠ 0 by linarith, show 8 - u' ≠ 0 by linarith]

/-- Linear convergence upper bound $d_{n+1} \le \frac{1}{2} d_n$ at $a = 1/2$. -/
theorem steffSeqD_half_succ_le (n : ℕ) :
    steffSeqD (1 / 2) (n + 1) ≤ (1 / 2) * steffSeqD (1 / 2) n := by
  have hratio := steffSeqD_half_ratio_eq n; dsimp only at hratio
  have hs_mono := monotone_quadSteffIter (a := 1 / 2) (by norm_num) le_rfl (Nat.le_succ n)
  have hu_pos : 0 < 2 - quadSteffIter (1 / 2) n := sub_pos.mpr (quadSteffIter_half_lt_two n)
  have hu'_le : 2 - quadSteffIter (1 / 2) (n + 1) ≤ 2 := by
    linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl (n + 1)]
  rw [← div_le_iff₀ (steffSeqD_half_pos n), hratio, div_le_iff₀ (by linarith)]; linarith

/-- Companion linear lower bound $\frac{1}{4} d_n < d_{n+1}$ at $a = 1/2$. -/
theorem one_fourth_mul_lt_steffSeqD_half_succ (n : ℕ) :
    (1 / 4) * steffSeqD (1 / 2) n < steffSeqD (1 / 2) (n + 1) := by
  have hratio := steffSeqD_half_ratio_eq n; dsimp only at hratio
  have hu_le : 2 - quadSteffIter (1 / 2) n ≤ 2 := by
    linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl n]
  have hu'_pos : 0 < 2 - quadSteffIter (1 / 2) (n + 1) :=
    sub_pos.mpr (quadSteffIter_half_lt_two (n + 1))
  have hu'_le : 2 - quadSteffIter (1 / 2) (n + 1) ≤ 2 := by
    linarith [quadSteffIter_nonneg (a := 1 / 2) (by norm_num) le_rfl (n + 1)]
  rw [← lt_div_iff₀ (steffSeqD_half_pos n), hratio, lt_div_iff₀ (by linarith)]; linarith

/-- Asymptotic Q-factor $\lim_{n \to \infty} d_{n+1} / d_n = 1/2$ at $a = 1/2$. -/
theorem tendsto_steffSeqD_half_ratio :
    Tendsto (fun n ↦ steffSeqD (1 / 2) (n + 1) / steffSeqD (1 / 2) n) atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto (quadSteffIter (1 / 2)) atTop (𝓝 2) := by
    simpa [sStar_half] using tendsto_quadSteffIter (a := 1 / 2) (by norm_num) le_rfl
  have hu : Tendsto (fun n ↦ 2 - quadSteffIter (1 / 2) n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hs
  have hdiv : Tendsto (fun n ↦ (4 - (2 - quadSteffIter (1 / 2) n)) /
      (8 - (2 - quadSteffIter (1 / 2) (n + 1)))) atTop (𝓝 ((4 - 0) / (8 - 0))) :=
    ((tendsto_const_nhds (x := (4 : ℝ))).sub hu).div
      ((tendsto_const_nhds (x := (8 : ℝ))).sub (hu.comp (tendsto_add_atTop_nat 1))) (by norm_num)
  rw [funext steffSeqD_half_ratio_eq]; convert hdiv using 2; norm_num

end Papers.arxiv_2106_07603
