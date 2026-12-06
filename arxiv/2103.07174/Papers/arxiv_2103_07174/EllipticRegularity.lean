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

public import Papers.arxiv_2103_07174.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Critical Brezis–Kato $L^{18}$ Boost, $L^\infty$ Boundedness, and $H^2$ Regularity

Establishes under standard Lean axioms that weak solutions $v \in H^1(\mathbb{R}^3)$ of the
frozen-coefficient critical elliptic equation (Eq. (4.5)) belong to
$L^\infty(\mathbb{R}^3) \cap H^2(\mathbb{R}^3)$ with symmetric coordinate weak second derivatives.

## Main declarations

* `exists_ae_abs_value_le_of_weightedWeakEllipticSol`: global $L^\infty(\mathbb{R}^3)$ bound for
  weak solutions of Eq. (4.5) via critical Brezis–Kato ($L^6 \to L^{18}$) and local
  inhomogeneous De Giorgi boundedness.
* `exists_coord_derivs_of_weightedWeakEllipticSol`: global $H^2(\mathbb{R}^3)$ coordinate weak
  derivatives with symmetric Hessian for weak solutions of Eq. (4.5).

## Source correspondence

Regularity prerequisite for Section 2 (Lemma 2.1) and Section 4 (Eqs. (4.5) and (4.6)).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instFactOneLeTwoPoh : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma abs_rpow_six_eq_pow_six (s : ℝ) : |s| ^ (6 : ℝ) = s ^ 6 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |s| ^ 6 = (|s| ^ 2) ^ 3 by ring, sq_abs]; ring

private lemma abs_rpow_four_mul_self (s : ℝ) : |s| ^ ((6 : ℝ) - 2) * s = s ^ 5 := by
  rw [show (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma abs_rpow_sub_two_mul_self_sq {p : ℝ} (hp : 0 < p) (s : ℝ) :
    |s| ^ (p - 2) * s * s = |s| ^ p := by
  rcases eq_or_lt_of_le (abs_nonneg s) with h0 | hpos
  · rw [abs_eq_zero.mp h0.symm, abs_zero, Real.zero_rpow hp.ne', mul_zero]
  · calc |s| ^ (p - 2) * s * s = |s| ^ (p - 2) * |s| ^ (2 : ℝ) := by
          rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
      _ = |s| ^ p := by rw [← Real.rpow_add hpos]; congr 1; ring

private lemma lt_nat_add_one {r : ℝ} {n : ℕ} (hn : Nat.ceil r ≤ n) : r < (n : ℝ) + 1 := by
  have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have h2 : (Nat.ceil r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma integrable_pow_six_value (v : H1R3) :
    Integrable (fun x : R3 ↦ (TauCeti.W1p.value v.1 x) ^ 6) volume :=
  (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl v).congr
    (Eventually.of_forall fun x ↦ abs_rpow_six_eq_pow_six (TauCeti.W1p.value v.1 x))

private lemma integrable_sq_value (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ (TauCeti.W1p.value u x) ^ 2) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq

private lemma integrable_sq_norm_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq

private lemma integrable_norm_value_mul_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    Integrable (fun x : R3 ↦ ‖TauCeti.W1p.value u x‖ * ‖TauCeti.W1p.gradient u x‖) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_def] using
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient u)).norm

private lemma aestronglyMeasurable_value
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    AEStronglyMeasurable (TauCeti.W1p.value u : R3 → ℝ) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.aestronglyMeasurable (TauCeti.W1p.value u)

private lemma aestronglyMeasurable_gradient
    (u : TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :
    AEStronglyMeasurable (TauCeti.W1p.gradient u : R3 → R3) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)

private lemma hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, g r) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

private lemma contDiff_one_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 1 (fun x ↦ ∫ r in (0 : ℝ)..x, g r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_integral_of_continuous hg t).differentiableAt, ?_⟩
  rwa [show deriv (fun x ↦ ∫ r in (0 : ℝ)..x, g r) = g from
    funext fun t ↦ (hasDerivAt_integral_of_continuous hg t).deriv]

/-! ### Critical Brezis–Kato $L^6 \to L^{18}$ boost -/

section BrezisKato

private def bkTrunc (k : ℕ) (L t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (min |r| L) ^ k

private lemma continuous_min_abs_pow (k : ℕ) (L : ℝ) :
    Continuous (fun r : ℝ ↦ (min |r| L) ^ k) := (continuous_abs.min continuous_const).pow k

private lemma hasDerivAt_bkTrunc (k : ℕ) (L t : ℝ) :
    HasDerivAt (bkTrunc k L) ((min |t| L) ^ k) t :=
  hasDerivAt_integral_of_continuous (continuous_min_abs_pow k L) t

private lemma contDiff_bkTrunc (k : ℕ) (L : ℝ) : ContDiff ℝ 1 (bkTrunc k L) :=
  contDiff_one_integral_of_continuous (continuous_min_abs_pow k L)

private lemma nnnorm_deriv_bkTrunc_le (k : ℕ) {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    ‖deriv (bkTrunc k L) t‖₊ ≤ (L ^ k).toNNReal := by
  rw [(hasDerivAt_bkTrunc k L t).deriv]
  change |(min |t| L) ^ k| ≤ ((L ^ k).toNNReal : ℝ)
  have hmin : 0 ≤ min |t| L := le_min (abs_nonneg t) hL
  rw [abs_of_nonneg (pow_nonneg hmin k), Real.coe_toNNReal _ (pow_nonneg hL k)]
  exact pow_le_pow_left₀ hmin (min_le_right _ _) k

private lemma bkTrunc_odd (k : ℕ) (L t : ℝ) : bkTrunc k L (-t) = -bkTrunc k L t := by
  rw [bkTrunc, bkTrunc]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t)
    (fun r ↦ (min |r| L) ^ k)
  simp only [neg_zero, abs_neg] at h1
  rw [intervalIntegral.integral_symm (a := -t) (b := 0), ← h1]

private lemma bkTrunc_of_nonneg_le (k : ℕ) {L t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    bkTrunc k L t = t ^ (k + 1) / ((k : ℝ) + 1) := by
  have hcongr : Set.EqOn (fun r ↦ (min |r| L) ^ k) (fun r ↦ r ^ k) (Set.uIcc 0 t) := fun r hr ↦ by
    rw [Set.uIcc_of_le ht] at hr
    dsimp only; rw [abs_of_nonneg hr.1, min_eq_left (hr.2.trans htL)]
  rw [bkTrunc, intervalIntegral.integral_congr hcongr, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero]

private lemma bkTrunc_of_ge (k : ℕ) {L t : ℝ} (hL : 0 ≤ L) (htL : L ≤ t) :
    bkTrunc k L t = L ^ k * t - (k : ℝ) / ((k : ℝ) + 1) * L ^ (k + 1) := by
  have hc := continuous_min_abs_pow k L
  rw [bkTrunc, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L t)]
  have hcongr : Set.EqOn (fun r ↦ (min |r| L) ^ k) (fun _ ↦ L ^ k) (Set.uIcc L t) := fun r hr ↦ by
    rw [Set.uIcc_of_le htL] at hr
    dsimp only; rw [abs_of_nonneg (hL.trans hr.1), min_eq_right hr.1]
  rw [show ∫ r in (0 : ℝ)..L, (min |r| L) ^ k = L ^ (k + 1) / ((k : ℝ) + 1) from
      bkTrunc_of_nonneg_le k hL le_rfl,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, pow_succ]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

private lemma abs_bkTrunc_two_of_le {L t : ℝ} (hLt : |t| ≤ L) :
    |bkTrunc 2 L t| = |t| ^ 3 / 3 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hLt ⊢
    rw [bkTrunc_of_nonneg_le 2 ht hLt, abs_of_nonneg (by positivity)]; norm_num
  · have hnt : 0 ≤ -t := by linarith
    rw [show bkTrunc 2 L t = -bkTrunc 2 L (-t) by rw [bkTrunc_odd, neg_neg], abs_neg,
      bkTrunc_of_nonneg_le 2 hnt (by rwa [abs_of_neg ht] at hLt),
      abs_of_nonneg (by positivity), abs_of_neg ht]; norm_num

private lemma mul_bkTrunc_four_nonneg (L t : ℝ) : 0 ≤ t * bkTrunc 4 L t := by
  rcases le_or_gt 0 t with ht | ht
  · exact mul_nonneg ht (intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity)
  · rw [show t * bkTrunc 4 L t = (-t) * bkTrunc 4 L (-t) by rw [bkTrunc_odd]; ring]
    exact mul_nonneg (by linarith)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)

private lemma mul_bkTrunc_four_le_pow_six {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    t * bkTrunc 4 L t ≤ t ^ 6 := by
  have h4 : |bkTrunc 4 L t| ≤ |t| ^ 5 := by
    have hbd : ∀ r ∈ Set.uIoc (0 : ℝ) t, ‖(min |r| L) ^ 4‖ ≤ |t| ^ 4 := fun r hr ↦ by
      have hr_le : |r| ≤ |t| := by
        rcases le_or_gt 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hr; rw [abs_of_pos hr.1, abs_of_nonneg ht]; exact hr.2
        · rw [Set.uIoc_of_ge ht.le] at hr; rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
      have hmin : 0 ≤ min |r| L := le_min (abs_nonneg r) hL
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hmin 4)]
      exact pow_le_pow_left₀ hmin ((min_le_left _ _).trans hr_le) 4
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hint
    exact hint.trans_eq (by ring)
  calc t * bkTrunc 4 L t ≤ |t * bkTrunc 4 L t| := le_abs_self _
    _ = |t| * |bkTrunc 4 L t| := abs_mul _ _
    _ ≤ |t| * |t| ^ 5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = (|t| ^ 2) ^ 3 := by ring
    _ = t ^ 6 := by rw [sq_abs]; ring

private lemma mul_bkTrunc_four_le_sq_two {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    t * bkTrunc 4 L t ≤ 9 * (bkTrunc 2 L t) ^ 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u * bkTrunc 4 L u ≤ 9 * (bkTrunc 2 L u) ^ 2 := fun u hu ↦ by
    rcases le_total u L with huL | hLu
    · rw [bkTrunc_of_nonneg_le 4 hu huL, bkTrunc_of_nonneg_le 2 hu huL]
      have : 0 ≤ u ^ 6 := by positivity
      norm_num; linarith
    · rw [bkTrunc_of_ge 4 hL hLu, bkTrunc_of_ge 2 hL hLu]; norm_num
      have hdiff : 9 * (L ^ 2 * u - 2 / 3 * L ^ 3) ^ 2 - u * (L ^ 4 * u - 4 / 5 * L ^ 5) =
          L ^ 4 * (4 * (u - L) * (2 * u - L) + 4 / 5 * L * u) := by ring
      have hpos : 0 ≤ L ^ 4 * (4 * (u - L) * (2 * u - L) + 4 / 5 * L * u) :=
        mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by positivity))
      linarith
  rcases le_or_gt 0 t with ht | ht
  · exact hnn t ht
  · rw [show t * bkTrunc 4 L t = (-t) * bkTrunc 4 L (-t) by rw [bkTrunc_odd]; ring,
      show (bkTrunc 2 L t) ^ 2 = (bkTrunc 2 L (-t)) ^ 2 by rw [bkTrunc_odd]; ring]
    exact hnn (-t) (by linarith)

private def bkTail (k : ℕ) (K s : ℝ) : ℝ := ({r : ℝ | K < |r|}.indicator fun r ↦ r ^ k) s

private lemma measurable_bkTail (k : ℕ) (K : ℝ) : Measurable (bkTail k K) :=
  (measurable_id.pow_const k).indicator (isOpen_lt continuous_const continuous_abs).measurableSet

private lemma bkTail_nonneg {k : ℕ} (hk : Even k) (K s : ℝ) : 0 ≤ bkTail k K s :=
  Set.indicator_nonneg (fun r _ ↦ hk.pow_nonneg r) s

private lemma bkTail_le {k : ℕ} (hk : Even k) (K s : ℝ) : bkTail k K s ≤ s ^ k := by
  unfold bkTail
  by_cases h : K < |s|
  · simp only [Set.mem_ofPred_eq, h, Set.indicator_of_mem, le_refl]
  · simp only [Set.mem_ofPred_eq, h, not_false_eq_true, Set.indicator_of_notMem]
    exact hk.pow_nonneg s

private lemma bkTail_four_rpow_eq_six (K s : ℝ) :
    (bkTail 4 K s) ^ ((3 : ℝ) / 2) = bkTail 6 K s := by
  unfold bkTail
  by_cases h : K < |s|
  · simp only [Set.mem_ofPred_eq, h, Set.indicator_of_mem]
    rw [show s ^ 4 = (s ^ 2) ^ (2 : ℕ) by ring, ← Real.rpow_natCast (s ^ 2) 2,
      ← Real.rpow_mul (sq_nonneg s)]; norm_num; ring
  · simp only [Set.mem_ofPred_eq, h, not_false_eq_true, Set.indicator_of_notMem]
    exact Real.zero_rpow (by norm_num)

private lemma abs_rpow_le_one_add_pow_four {p : ℝ} (hp2 : 2 < p) (hp6 : p < 6) (s : ℝ) :
    |s| ^ (p - 2) ≤ 1 + s ^ 4 := by
  rcases le_or_gt |s| 1 with hs1 | hs1
  · have h1 := Real.rpow_le_one (abs_nonneg s) hs1 (by linarith : 0 ≤ p - 2)
    have h4 : 0 ≤ s ^ 4 := by positivity
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith : p - 2 ≤ 4)
    have h4 : |s| ^ (4 : ℝ) = s ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
    linarith

private lemma bk_rhs_pointwise_le {p lam L : ℝ} (K : ℝ) (hp2 : 2 < p) (hp6 : p < 6)
    (hL : 0 ≤ L) (s : ℝ) :
    lam * (s * bkTrunc 4 L s) + |s| ^ (p - 2) * s * bkTrunc 4 L s + s ^ 5 * bkTrunc 4 L s ≤
      (|lam| + 1) * s ^ 2 + (|lam| + 1 + 2 * K ^ 4) * s ^ 6 +
        18 * bkTail 4 K s * (bkTrunc 2 L s) ^ 2 := by
  have hsphi_nn := mul_bkTrunc_four_nonneg L s
  have hsphi_le6 := mul_bkTrunc_four_le_pow_six hL s
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have h_lam : lam * (s * bkTrunc 4 L s) ≤ |lam| * s ^ 2 + |lam| * s ^ 6 := by
    calc lam * (s * bkTrunc 4 L s) ≤ |lam * (s * bkTrunc 4 L s)| := le_abs_self _
      _ = |lam| * (s * bkTrunc 4 L s) := by rw [abs_mul, abs_of_nonneg hsphi_nn]
      _ ≤ |lam| * s ^ 6 := mul_le_mul_of_nonneg_left hsphi_le6 (abs_nonneg _)
      _ ≤ |lam| * s ^ 2 + |lam| * s ^ 6 := le_add_of_nonneg_left (by positivity)
  have h_sub : |s| ^ (p - 2) * s * bkTrunc 4 L s ≤ s ^ 2 + s ^ 6 + s ^ 4 * (s * bkTrunc 4 L s) := by
    calc |s| ^ (p - 2) * s * bkTrunc 4 L s = |s| ^ (p - 2) * (s * bkTrunc 4 L s) := by ring
      _ ≤ (1 + s ^ 4) * (s * bkTrunc 4 L s) :=
          mul_le_mul_of_nonneg_right (abs_rpow_le_one_add_pow_four hp2 hp6 s) hsphi_nn
      _ = s * bkTrunc 4 L s + s ^ 4 * (s * bkTrunc 4 L s) := by ring
      _ ≤ s ^ 2 + s ^ 6 + s ^ 4 * (s * bkTrunc 4 L s) := by linarith
  have h_crit : 2 * (s ^ 4 * (s * bkTrunc 4 L s)) ≤
      2 * K ^ 4 * s ^ 6 + 18 * bkTail 4 K s * (bkTrunc 2 L s) ^ 2 := by
    unfold bkTail
    by_cases hKs : K < |s|
    · simp only [Set.mem_ofPred_eq, hKs, Set.indicator_of_mem]
      have h1 : 2 * (s ^ 4 * (s * bkTrunc 4 L s)) ≤ 18 * s ^ 4 * (bkTrunc 2 L s) ^ 2 := by
        calc 2 * (s ^ 4 * (s * bkTrunc 4 L s)) = 2 * s ^ 4 * (s * bkTrunc 4 L s) := by ring
          _ ≤ 2 * s ^ 4 * (9 * (bkTrunc 2 L s) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_bkTrunc_four_le_sq_two hL s) (by positivity)
          _ = 18 * s ^ 4 * (bkTrunc 2 L s) ^ 2 := by ring
      have hK6 : 0 ≤ 2 * K ^ 4 * s ^ 6 := by positivity
      linarith
    · simp only [Set.mem_ofPred_eq, hKs, not_false_eq_true, Set.indicator_of_notMem,
        mul_zero, zero_mul, add_zero]
      push Not at hKs
      have hs4_le : s ^ 4 ≤ K ^ 4 := by
        calc s ^ 4 = (|s| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ = |s| ^ 4 := by ring
          _ ≤ K ^ 4 := pow_le_pow_left₀ (abs_nonneg s) hKs 4
      calc 2 * (s ^ 4 * (s * bkTrunc 4 L s)) ≤ 2 * (K ^ 4 * s ^ 6) := by gcongr
        _ = 2 * K ^ 4 * s ^ 6 := by ring
  linarith

private lemma bk_tail_holder_bound {K L : ℝ} (v zL0 : H1R3)
    (hz_val : (TauCeti.W1p.value zL0.1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ bkTrunc 2 L (TauCeti.W1p.value v.1 x)) :
    ∫ x : R3, bkTail 4 K (TauCeti.W1p.value v.1 x) *
        (bkTrunc 2 L (TauCeti.W1p.value v.1 x)) ^ 2 ≤
      sobolevBestConstS⁻¹ *
        (∫ x : R3, bkTail 6 K (TauCeti.W1p.value v.1 x)) ^ ((2 : ℝ) / 3) * gradNormSq zL0 := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  let pf : R3 → ℝ := fun x ↦ bkTrunc 2 L (uf x)
  have hu_m := aestronglyMeasurable_value v.1
  have hp2_m : AEStronglyMeasurable (fun x ↦ (pf x) ^ 2) volume :=
    ((contDiff_bkTrunc 2 L).continuous.comp_aestronglyMeasurable hu_m).pow 2
  have ht4_m : AEStronglyMeasurable (fun x ↦ bkTail 4 K (uf x)) volume :=
    ((measurable_bkTail 4 K).comp_aemeasurable hu_m.aemeasurable).aestronglyMeasurable
  have ht6_m : AEStronglyMeasurable (fun x ↦ bkTail 6 K (uf x)) volume :=
    ((measurable_bkTail 6 K).comp_aemeasurable hu_m.aemeasurable).aestronglyMeasurable
  have ht6_int : Integrable (fun x ↦ bkTail 6 K (uf x)) volume :=
    (integrable_pow_six_value v).mono' ht6_m (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (bkTail_nonneg (k := 6) (by decide) K (uf x))]
      exact bkTail_le (k := 6) (by decide) K _)
  have ht4_mem : MemLp (fun x ↦ bkTail 4 K (uf x)) (ENNReal.ofReal (3 / 2)) volume := by
    rw [← integrable_norm_rpow_iff ht4_m (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)]
    exact ht6_int.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (bkTail_nonneg (k := 4) (by decide) K (uf x)),
        bkTail_four_rpow_eq_six])
  have hz6_int : Integrable (fun x ↦ |pf x| ^ (6 : ℝ)) volume :=
    (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl zL0).congr
      (hz_val.mono fun x hx ↦ by dsimp only [pf, uf]; rw [hx])
  have hp2_mem : MemLp (fun x ↦ (pf x) ^ 2) (ENNReal.ofReal 3) volume := by
    rw [← integrable_norm_rpow_iff hp2_m (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)]
    exact hz6_int.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (pf x),
        ← Real.rpow_natCast |pf x| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num)
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (by rw [Real.holderConjugate_iff]; norm_num : ((3 : ℝ) / 2).HolderConjugate 3)
    (Eventually.of_forall fun x ↦ bkTail_nonneg (k := 4) (by decide) K (uf x))
    (Eventually.of_forall fun x ↦ sq_nonneg (pf x)) ht4_mem hp2_mem
  have h1_eq : (∫ x : R3, (bkTail 4 K (uf x)) ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) =
      (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3) := by
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ bkTail_four_rpow_eq_six K (uf x)),
      show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
  have h2_eq : (∫ x : R3, ((pf x) ^ 2) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) =
      (lpIntegral 6 zL0) ^ (1 / (3 : ℝ)) := by
    congr 1; rw [lpIntegral_def]
    refine integral_congr_ae (hz_val.mono fun x hx ↦ ?_)
    dsimp only [pf, uf]
    rw [hx, ← sq_abs, ← Real.rpow_natCast |bkTrunc 2 L (TauCeti.W1p.value v.1 x)| 2,
      ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hsob : (lpIntegral 6 zL0) ^ (1 / (3 : ℝ)) ≤ sobolevBestConstS⁻¹ * gradNormSq zL0 := by
    rw [← div_eq_inv_mul, le_div_iff₀' sobolevBestConstS_pos]; exact sobolev_h1_integral_ineq zL0
  calc ∫ x : R3, bkTail 4 K (uf x) * (pf x) ^ 2
      ≤ (∫ x : R3, (bkTail 4 K (uf x)) ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) *
          (∫ x : R3, ((pf x) ^ 2) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := hhold
    _ = (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3) * (lpIntegral 6 zL0) ^ (1 / (3 : ℝ)) := by
        rw [h1_eq, h2_eq]
    _ ≤ (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3) * (sobolevBestConstS⁻¹ * gradNormSq zL0) :=
        mul_le_mul_of_nonneg_left hsob
          (Real.rpow_nonneg (integral_nonneg fun x ↦ bkTail_nonneg (k := 6) (by decide) K (uf x)) _)
    _ = sobolevBestConstS⁻¹ * (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3) * gradNormSq zL0 := by
        ring

private lemma exists_bk_tail_small {μ : ℝ} (hμ : 0 < μ) (v : H1R3) :
    ∃ K : ℝ, 0 ≤ K ∧
      18 * sobolevBestConstS⁻¹ *
        (∫ x : R3, bkTail 6 K (TauCeti.W1p.value v.1 x)) ^ ((2 : ℝ) / 3) ≤ μ / 2 := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  have hu_m := aestronglyMeasurable_value v.1
  have hlim_int : Tendsto (fun m : ℕ ↦ ∫ x : R3, bkTail 6 ((m : ℝ) + 1) (uf x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (uf x) ^ 6)
      (fun m ↦ ((measurable_bkTail 6 ((m : ℝ) + 1)).comp_aemeasurable
        hu_m.aemeasurable).aestronglyMeasurable)
      (integrable_pow_six_value v)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (bkTail_nonneg (k := 6) (by decide) _ _)]
        exact bkTail_le (k := 6) (by decide) _ _)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |uf x|)] with m hm
    have hnot : ¬ ((m : ℝ) + 1 < |uf x|) := not_lt_of_ge (lt_nat_add_one hm).le
    simp [bkTail, hnot]
  have hlim_full : Tendsto (fun m : ℕ ↦ 18 * sobolevBestConstS⁻¹ *
      (∫ x : R3, bkTail 6 ((m : ℝ) + 1) (uf x)) ^ ((2 : ℝ) / 3)) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) ((2 : ℝ) / 3)
      (Or.inr (by norm_num))).tendsto.comp hlim_int
    rw [Real.zero_rpow (by norm_num)] at hc
    simpa only [Function.comp_def, mul_zero] using hc.const_mul (18 * sobolevBestConstS⁻¹)
  obtain ⟨m, hm⟩ := (hlim_full.eventually (gt_mem_nhds (half_pos hμ))).exists
  exact ⟨(m : ℝ) + 1, by positivity, le_of_lt hm⟩

private lemma bk_gradNormSq_core {a b A p lam K L : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6) (hL : 0 ≤ L)
    {v : H1R3} (hsol : IsWeightedWeakEllipticSol a b A p lam v)
    (htail_small : 18 * sobolevBestConstS⁻¹ *
      (∫ x : R3, bkTail 6 K (TauCeti.W1p.value v.1 x)) ^ ((2 : ℝ) / 3) ≤ (a + b * A ^ 2) / 2)
    (zL0 wL0 : H1R3)
    (hz_val : (TauCeti.W1p.value zL0.1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ bkTrunc 2 L (TauCeti.W1p.value v.1 x))
    (hw_val : (TauCeti.W1p.value wL0.1 : R3 → ℝ) =ᵐ[volume]
      fun x ↦ bkTrunc 4 L (TauCeti.W1p.value v.1 x))
    (hz_grad : (TauCeti.W1p.gradient zL0.1 : R3 → R3) =ᵐ[volume]
      fun x ↦ (min |TauCeti.W1p.value v.1 x| L) ^ 2 • TauCeti.W1p.gradient v.1 x)
    (hw_grad : (TauCeti.W1p.gradient wL0.1 : R3 → R3) =ᵐ[volume]
      fun x ↦ (min |TauCeti.W1p.value v.1 x| L) ^ 4 • TauCeti.W1p.gradient v.1 x) :
    ((a + b * A ^ 2) / 2) * gradNormSq zL0 ≤
      (|lam| + 1) * l2NormSq v + (|lam| + 1 + 2 * K ^ 4) * lpIntegral 6 v := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  let wf : R3 → ℝ := TauCeti.W1p.value wL0.1
  have hgrad_eq : gradNormSq zL0 = ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient wL0.1⟫_ℝ := by
    rw [gradNormSq_def, ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hz_grad, hw_grad] with x hzx hwx
    rw [hzx, hwx, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  have hweak := (isWeightedWeakEllipticSol_def a b A p lam v).mp hsol wL0
  have hinner_val : ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value wL0.1⟫_ℝ = ∫ x : R3, uf x * wf x := by
    simpa only [Opens.coe_top, setIntegral_univ] using
      TauCeti.W1p.inner_value_eq_setIntegral v.1 wL0.1
  have hint_mass : Integrable (fun x : R3 ↦ lam * (uf x * wf x)) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_apply] using
      ((Lp.memLp (TauCeti.W1p.value v.1)).integrable_mul
        (Lp.memLp (TauCeti.W1p.value wL0.1))).const_mul lam
  have hint_sub : Integrable (fun x : R3 ↦ |uf x| ^ (p - 2) * uf x * wf x) volume :=
    integrable_rpow_mul_value hp2.le hp6.le v wL0
  have hint_crit : Integrable (fun x : R3 ↦ (uf x) ^ 5 * wf x) volume :=
    integrable_pow_five_mul_value v wL0
  have hint_lhs12 : Integrable
      (fun x : R3 ↦ lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) volume :=
    Integrable.add hint_mass hint_sub
  have hint_lhs : Integrable (fun x : R3 ↦
      (lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) + (uf x) ^ 5 * wf x) volume :=
    Integrable.add hint_lhs12 hint_crit
  have hlhs_int : (a + b * A ^ 2) * gradNormSq zL0 =
      ∫ x : R3, ((lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) + (uf x) ^ 5 * wf x) := by
    have hs1 := integral_add hint_lhs12 hint_crit
    have hs2 := integral_add hint_mass hint_sub
    change ∫ x : R3, ((lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) +
      (uf x) ^ 5 * wf x) = _ at hs1
    change ∫ x : R3, (lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) = _ at hs2
    rw [hs1, hs2, integral_const_mul lam _, ← hinner_val, hgrad_eq]; linarith [hweak]
  have hu2_int : Integrable (fun x : R3 ↦ (uf x) ^ 2) volume := integrable_sq_value v.1
  have hu6_int : Integrable (fun x : R3 ↦ (uf x) ^ 6) volume := integrable_pow_six_value v
  have hu6_eq : ∫ x : R3, (uf x) ^ 6 = lpIntegral 6 v := by
    rw [lpIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (abs_rpow_six_eq_pow_six (uf x)).symm)
  have htail_int :
      Integrable (fun x : R3 ↦ bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2) volume := by
    have hu_m := aestronglyMeasurable_value v.1
    have ht4_m : AEStronglyMeasurable (fun x ↦ bkTail 4 K (uf x)) volume :=
      ((measurable_bkTail 4 K).comp_aemeasurable hu_m.aemeasurable).aestronglyMeasurable
    have hp2_m : AEStronglyMeasurable (fun x ↦ (bkTrunc 2 L (uf x)) ^ 2) volume :=
      ((contDiff_bkTrunc 2 L).continuous.comp_aestronglyMeasurable hu_m).pow 2
    have hz6_int : Integrable (fun x ↦ ((bkTrunc 2 L (uf x)) ^ 2) ^ 3) volume :=
      (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl zL0).congr
        (hz_val.mono fun x hx ↦ by dsimp only [uf]; rw [hx, abs_rpow_six_eq_pow_six]; ring)
    refine (hu6_int.add hz6_int).mono' (ht4_m.mul hp2_m) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (bkTail_nonneg (k := 4) (by decide) _ _) (sq_nonneg _))]
    have ha := bkTail_le (k := 4) (by decide) K (uf x)
    rcases le_total ((uf x) ^ 2) ((bkTrunc 2 L (uf x)) ^ 2) with hle | hle
    · have h1 : bkTail 4 K (uf x) ≤ ((bkTrunc 2 L (uf x)) ^ 2) ^ 2 :=
        ha.trans (by calc (uf x) ^ 4 = ((uf x) ^ 2) ^ 2 := by ring
          _ ≤ ((bkTrunc 2 L (uf x)) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2)
      calc bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2
          ≤ ((bkTrunc 2 L (uf x)) ^ 2) ^ 2 * (bkTrunc 2 L (uf x)) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ((bkTrunc 2 L (uf x)) ^ 2) ^ 3 := by ring
        _ ≤ (uf x) ^ 6 + ((bkTrunc 2 L (uf x)) ^ 2) ^ 3 := le_add_of_nonneg_left (by positivity)
    · calc bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2
          ≤ (uf x) ^ 4 * (uf x) ^ 2 := mul_le_mul ha hle (sq_nonneg _) (by positivity)
        _ = (uf x) ^ 6 := by ring
        _ ≤ (uf x) ^ 6 + ((bkTrunc 2 L (uf x)) ^ 2) ^ 3 := le_add_of_nonneg_right (by positivity)
  have hrhs12_int : Integrable
      (fun x : R3 ↦ (|lam| + 1) * (uf x) ^ 2 + (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) volume :=
    Integrable.add (hu2_int.const_mul (|lam| + 1)) (hu6_int.const_mul (|lam| + 1 + 2 * K ^ 4))
  have hrhs_int : Integrable (fun x : R3 ↦
      ((|lam| + 1) * (uf x) ^ 2 + (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) +
        18 * (bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2)) volume :=
    Integrable.add hrhs12_int (htail_int.const_mul 18)
  have hmono : ∫ x : R3, ((lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) +
        (uf x) ^ 5 * wf x) ≤
      ∫ x : R3, (((|lam| + 1) * (uf x) ^ 2 + (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) +
        18 * (bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2)) :=
    integral_mono_ae hint_lhs hrhs_int (hw_val.mono fun x hwx ↦ by
      dsimp only [wf]; rw [hwx, ← mul_assoc 18]; exact bk_rhs_pointwise_le K hp2 hp6 hL (uf x))
  have hrhs_eval : ∫ x : R3, (((|lam| + 1) * (uf x) ^ 2 +
        (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) +
        18 * (bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2)) =
      (|lam| + 1) * l2NormSq v + (|lam| + 1 + 2 * K ^ 4) * lpIntegral 6 v +
        18 * ∫ x : R3, bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2 := by
    have hr1 := integral_add hrhs12_int (htail_int.const_mul 18)
    have hr2 := integral_add (hu2_int.const_mul (|lam| + 1))
      (hu6_int.const_mul (|lam| + 1 + 2 * K ^ 4))
    change ∫ x : R3, (((|lam| + 1) * (uf x) ^ 2 + (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) +
      18 * (bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2)) = _ at hr1
    change ∫ x : R3, ((|lam| + 1) * (uf x) ^ 2 + (|lam| + 1 + 2 * K ^ 4) * (uf x) ^ 6) = _ at hr2
    rw [hr1, hr2, integral_const_mul, integral_const_mul, integral_const_mul,
      ← l2NormSq_eq_integral v, hu6_eq]
  have h18_le : 18 * (∫ x : R3, bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2) ≤
      ((a + b * A ^ 2) / 2) * gradNormSq zL0 := by
    calc 18 * (∫ x : R3, bkTail 4 K (uf x) * (bkTrunc 2 L (uf x)) ^ 2)
        ≤ 18 * (sobolevBestConstS⁻¹ *
            (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3) * gradNormSq zL0) :=
          mul_le_mul_of_nonneg_left (bk_tail_holder_bound (K := K) (L := L) v zL0 hz_val)
            (by norm_num)
      _ = (18 * sobolevBestConstS⁻¹ *
            (∫ x : R3, bkTail 6 K (uf x)) ^ ((2 : ℝ) / 3)) * gradNormSq zL0 := by ring
      _ ≤ ((a + b * A ^ 2) / 2) * gradNormSq zL0 :=
          mul_le_mul_of_nonneg_right htail_small (gradNormSq_nonneg zL0)
  linarith [hlhs_int, hmono, hrhs_eval, h18_le]

private lemma memLp_eighteen_of_weightedWeakEllipticSol {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    MemLp (TauCeti.W1p.value v.1 : R3 → ℝ) (ENNReal.ofReal 18) volume := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  have hu_m := aestronglyMeasurable_value v.1
  obtain ⟨K, _, htail_small⟩ := exists_bk_tail_small hμ v
  let C₀ : ℝ := (|lam| + 1) * l2NormSq v + (|lam| + 1 + 2 * K ^ 4) * lpIntegral 6 v
  let B₀ : ℝ := (sobolevBestConstS⁻¹ * (2 * C₀ / (a + b * A ^ 2))) ^ 3
  have hL_bound : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ x : R3, ‖bkTrunc 2 L (uf x)‖ₑ ^ (6 : ℝ) ∂volume ≤ ENNReal.ofReal B₀ := fun L hL ↦ by
    let zL := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_bkTrunc 2 L) (nnnorm_deriv_bkTrunc_le 2 hL) intervalIntegral.integral_same v.1
    let zL0 : H1R3 := ⟨zL, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top zL⟩
    let wL := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_bkTrunc 4 L) (nnnorm_deriv_bkTrunc_le 4 hL) intervalIntegral.integral_same v.1
    let wL0 : H1R3 := ⟨wL, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top wL⟩
    have hz_val : (TauCeti.W1p.value zL0.1 : R3 → ℝ) =ᵐ[volume] fun x ↦ bkTrunc 2 L (uf x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          (contDiff_bkTrunc 2 L) (nnnorm_deriv_bkTrunc_le 2 hL) intervalIntegral.integral_same v.1
    have hw_val : (TauCeti.W1p.value wL0.1 : R3 → ℝ) =ᵐ[volume] fun x ↦ bkTrunc 4 L (uf x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          (contDiff_bkTrunc 4 L) (nnnorm_deriv_bkTrunc_le 4 hL) intervalIntegral.integral_same v.1
    have hz_grad : (TauCeti.W1p.gradient zL0.1 : R3 → R3) =ᵐ[volume]
        fun x ↦ (min |uf x| L) ^ 2 • TauCeti.W1p.gradient v.1 x := by
      have h := TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_bkTrunc 2 L) (nnnorm_deriv_bkTrunc_le 2 hL) intervalIntegral.integral_same v.1
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h.mono fun x hx ↦
        hx.trans (congrArg (· • TauCeti.W1p.gradient v.1 x) (hasDerivAt_bkTrunc 2 L _).deriv)
    have hw_grad : (TauCeti.W1p.gradient wL0.1 : R3 → R3) =ᵐ[volume]
        fun x ↦ (min |uf x| L) ^ 4 • TauCeti.W1p.gradient v.1 x := by
      have h := TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_bkTrunc 4 L) (nnnorm_deriv_bkTrunc_le 4 hL) intervalIntegral.integral_same v.1
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h.mono fun x hx ↦
        hx.trans (congrArg (· • TauCeti.W1p.gradient v.1 x) (hasDerivAt_bkTrunc 4 L _).deriv)
    have hgrad_le : gradNormSq zL0 ≤ 2 * C₀ / (a + b * A ^ 2) := by
      rw [le_div_iff₀ hμ]
      linarith [bk_gradNormSq_core hp2 hp6 hL hsol htail_small zL0 wL0
        hz_val hw_val hz_grad hw_grad]
    have hsob : (lpIntegral 6 zL0) ^ (1 / (3 : ℝ)) ≤
        sobolevBestConstS⁻¹ * (2 * C₀ / (a + b * A ^ 2)) := by
      calc (lpIntegral 6 zL0) ^ (1 / (3 : ℝ)) ≤ sobolevBestConstS⁻¹ * gradNormSq zL0 := by
            rw [← div_eq_inv_mul, le_div_iff₀' sobolevBestConstS_pos]
            exact sobolev_h1_integral_ineq zL0
        _ ≤ sobolevBestConstS⁻¹ * (2 * C₀ / (a + b * A ^ 2)) :=
            mul_le_mul_of_nonneg_left hgrad_le (inv_nonneg.mpr sobolevBestConstS_pos.le)
    have hlp6_le : lpIntegral 6 zL0 ≤ B₀ := by
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (lpIntegral_nonneg 6 zL0) _) hsob 3
      rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (lpIntegral_nonneg 6 zL0),
        show (1 / (3 : ℝ)) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
    have hz6_int : Integrable (fun x : R3 ↦ |bkTrunc 2 L (uf x)| ^ (6 : ℝ)) volume :=
      (integrable_abs_rpow_of_two_le_six (by norm_num) le_rfl zL0).congr
        (hz_val.mono fun x hx ↦ by dsimp only [uf]; rw [hx])
    have hz6_eq : ∫ x : R3, |bkTrunc 2 L (uf x)| ^ (6 : ℝ) = lpIntegral 6 zL0 := by
      rw [lpIntegral_def]
      exact integral_congr_ae (hz_val.mono fun x hx ↦ by dsimp only [uf]; rw [hx])
    have hlint_eq : ∫⁻ x : R3, ‖bkTrunc 2 L (uf x)‖ₑ ^ (6 : ℝ) ∂volume =
        ENNReal.ofReal (∫ x : R3, |bkTrunc 2 L (uf x)| ^ (6 : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hz6_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [hlint_eq, hz6_eq]; exact ENNReal.ofReal_le_ofReal hlp6_le
  have hlim : ∀ x : R3, ‖(|uf x| ^ 3 / 3 : ℝ)‖ₑ ^ (6 : ℝ) =
      Filter.liminf (fun n : ℕ ↦ ‖bkTrunc 2 ((n : ℝ) + 1) (uf x)‖ₑ ^ (6 : ℝ)) atTop := fun x ↦ by
    have hev : ∀ᶠ n : ℕ in atTop,
        ‖bkTrunc 2 ((n : ℝ) + 1) (uf x)‖ₑ ^ (6 : ℝ) = ‖(|uf x| ^ 3 / 3 : ℝ)‖ₑ ^ (6 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |uf x|)] with n hn
      have hnn : 0 ≤ |uf x| ^ 3 / 3 := div_nonneg (pow_nonneg (abs_nonneg _) 3) (by norm_num)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_bkTrunc_two_of_le (lt_nat_add_one hn).le, abs_of_nonneg hnn]
    exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
  have hfatou : (∫⁻ x : R3, ‖(|uf x| ^ 3 / 3 : ℝ)‖ₑ ^ (6 : ℝ) ∂volume) ≤ ENNReal.ofReal B₀ := by
    calc ∫⁻ x : R3, ‖(|uf x| ^ 3 / 3 : ℝ)‖ₑ ^ (6 : ℝ) ∂volume
        = ∫⁻ x : R3, Filter.liminf
            (fun n : ℕ ↦ ‖bkTrunc 2 ((n : ℝ) + 1) (uf x)‖ₑ ^ (6 : ℝ)) atTop ∂volume :=
          lintegral_congr hlim
      _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ x : R3,
            ‖bkTrunc 2 ((n : ℝ) + 1) (uf x)‖ₑ ^ (6 : ℝ) ∂volume) atTop :=
          lintegral_liminf_le' fun n ↦
            ((contDiff_bkTrunc 2 ((n : ℝ) + 1)).continuous.comp_aestronglyMeasurable
              hu_m).eNorm.pow_const 6
      _ ≤ ENNReal.ofReal B₀ := Filter.liminf_le_of_frequently_le'
          (Eventually.of_forall fun n : ℕ ↦ hL_bound ((n : ℝ) + 1) (by positivity)).frequently
  have hlt_top : (∫⁻ x : R3, ‖uf x‖ₑ ^ (18 : ℝ) ∂volume) < (⊤ : ℝ≥0∞) := by
    calc ∫⁻ x : R3, ‖uf x‖ₑ ^ (18 : ℝ) ∂volume
        = (ENNReal.ofReal 3) ^ (6 : ℝ) *
            ∫⁻ x : R3, ‖(|uf x| ^ 3 / 3 : ℝ)‖ₑ ^ (6 : ℝ) ∂volume := by
          rw [← lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
          refine lintegral_congr fun x ↦ ?_
          have hnn : 0 ≤ |uf x| ^ 3 / 3 := div_nonneg (pow_nonneg (abs_nonneg _) 3) (by norm_num)
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            mul_div_cancel₀ _ (by norm_num), show (18 : ℝ) = 3 * 6 by norm_num, ENNReal.rpow_mul,
            ← Real.rpow_natCast |uf x| 3,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]; norm_num
      _ ≤ (ENNReal.ofReal 3) ^ (6 : ℝ) * ENNReal.ofReal B₀ := by gcongr
      _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    ENNReal.ofReal_ne_top hu_m, ENNReal.toReal_ofReal (by norm_num)]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_top.ne

end BrezisKato

/-! ### Global $L^\infty$ boundedness and global $H^2$ regularity -/

section BoundednessAndH2

private lemma ae_of_forall_ae_restrict_ball {P : R3 → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ x₀ : R3, ∀ᵐ x ∂volume.restrict (ball x₀ r), P x) : ∀ᵐ x : R3, P x := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense R3
  have hall : ∀ᵐ x : R3, ∀ y ∈ s, x ∈ ball y r → P x :=
    (ae_ball_iff hs_count).2 fun y _ ↦ (ae_restrict_iff' isOpen_ball.measurableSet).1 (h y)
  filter_upwards [hall] with x hx
  obtain ⟨y, hy_ball, hy_s⟩ := hs_dense.inter_open_nonempty (ball x r) isOpen_ball
    ⟨x, mem_ball_self hr⟩
  exact hx y hy_s (by simpa only [mem_ball, dist_comm] using hy_ball)

private lemma pow_ten_le_sq_add_rpow_eighteen (s : ℝ) : s ^ 10 ≤ s ^ 2 + |s| ^ (18 : ℝ) := by
  rcases le_or_gt |s| 1 with hs1 | hs1
  · have h8 : s ^ 8 ≤ 1 := by
      calc s ^ 8 = (|s| ^ 2) ^ 4 := by rw [sq_abs]; ring
        _ = |s| ^ 8 := by ring
        _ ≤ 1 ^ 8 := pow_le_pow_left₀ (abs_nonneg s) hs1 8
        _ = 1 := one_pow 8
    calc s ^ 10 = s ^ 8 * s ^ 2 := by ring
      _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg s)
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 2 + |s| ^ (18 : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg s) _)
  · rw [show s ^ 10 = |s| ^ (10 : ℝ) by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |s| ^ 10 = (|s| ^ 2) ^ 5 by ring, sq_abs]; ring]
    exact (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans
      (le_add_of_nonneg_left (sq_nonneg s))

private def weightedEllipticRhs (a b A p lam : ℝ) (v : H1R3) (x : R3) : ℝ :=
  (a + b * A ^ 2)⁻¹ *
    (lam * TauCeti.W1p.value v.1 x +
      |TauCeti.W1p.value v.1 x| ^ (p - 2) * TauCeti.W1p.value v.1 x +
      (TauCeti.W1p.value v.1 x) ^ 5)

private lemma memLp_weightedEllipticRhs_two {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    MemLp (weightedEllipticRhs a b A p lam v) 2 volume := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  have hu_m := aestronglyMeasurable_value v.1
  have hf_m : AEStronglyMeasurable (weightedEllipticRhs a b A p lam v) volume :=
    (continuous_const.mul (((continuous_const.mul continuous_id).add
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id)).add
      (continuous_id.pow 5))).comp_aestronglyMeasurable hu_m
  have hu18_int : Integrable (fun x : R3 ↦ |uf x| ^ (18 : ℝ)) volume := by
    have h := (memLp_eighteen_of_weightedWeakEllipticSol hμ hp2 hp6 hsol).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 18)] using h
  have hu10_int : Integrable (fun x : R3 ↦ (uf x) ^ 10) volume :=
    ((integrable_sq_value v.1).add hu18_int).mono' (hu_m.pow 10) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ (uf x) ^ 10 by
        calc (0 : ℝ) ≤ ((uf x) ^ 5) ^ 2 := sq_nonneg _
          _ = (uf x) ^ 10 := by ring)]
      exact pow_ten_le_sq_add_rpow_eighteen (uf x))
  have hu5_m : AEStronglyMeasurable (fun x : R3 ↦ |uf x| ^ 5) volume := hu_m.norm.pow 5
  have hu5_mem : MemLp (fun x : R3 ↦ |uf x| ^ 5) 2 volume := by
    rw [← integrable_norm_rpow_iff hu5_m (by norm_num) ENNReal.ofNat_ne_top]
    exact hu10_int.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 5),
        Real.rpow_two, show (|uf x| ^ 5) ^ 2 = (|uf x| ^ 2) ^ 5 by ring, sq_abs]; ring)
  have hu1_mem : MemLp (fun x : R3 ↦ |uf x|) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] using
      (Lp.memLp (TauCeti.W1p.value v.1)).norm
  have hdom : MemLp (fun x : R3 ↦ (a + b * A ^ 2)⁻¹ * ((|lam| + 1) * |uf x| + 2 * |uf x| ^ 5))
      2 volume :=
    ((hu1_mem.const_mul (|lam| + 1)).add (hu5_mem.const_mul 2)).const_mul (a + b * A ^ 2)⁻¹
  refine MemLp.of_le hdom hf_m (Eventually.of_forall fun x ↦ ?_)
  dsimp only [weightedEllipticRhs]
  have hinv_nn : 0 ≤ (a + b * A ^ 2)⁻¹ := inv_nonneg.mpr hμ.le
  have hdom_nn : 0 ≤ (a + b * A ^ 2)⁻¹ * ((|lam| + 1) * |uf x| + 2 * |uf x| ^ 5) :=
    mul_nonneg hinv_nn (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hdom_nn, abs_mul, abs_of_nonneg hinv_nn]
  refine mul_le_mul_of_nonneg_left ?_ hinv_nn
  calc |lam * uf x + |uf x| ^ (p - 2) * uf x + (uf x) ^ 5|
      ≤ |lam * uf x| + |(|uf x| ^ (p - 2) * uf x)| + |(uf x) ^ 5| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |lam| * |uf x| + |uf x| ^ (p - 2) * |uf x| + |uf x| ^ 5 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_pow]
    _ ≤ |lam| * |uf x| + (1 + (uf x) ^ 4) * |uf x| + |uf x| ^ 5 := by
        gcongr; exact abs_rpow_le_one_add_pow_four hp2 hp6 (uf x)
    _ = (|lam| + 1) * |uf x| + 2 * |uf x| ^ 5 := by
        have h45 : (uf x) ^ 4 * |uf x| = |uf x| ^ 5 := by
          calc (uf x) ^ 4 * |uf x| = (|uf x| ^ 2) ^ 2 * |uf x| := by rw [sq_abs]; ring
            _ = |uf x| ^ 5 := by ring
        linarith

private lemma energyFormH1_eq_setIntegral_weightedEllipticRhs {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) (w : H1R3) :
    TauCeti.PDE.energyFormH1 (fun _ : R3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 v.1 w.1 =
      ∫ x in ((⊤ : Opens R3) : Set R3),
        weightedEllipticRhs a b A p lam v x * TauCeti.W1p.value w.1 x ∂volume := by
  let uf : R3 → ℝ := TauCeti.W1p.value v.1
  let wf : R3 → ℝ := TauCeti.W1p.value w.1
  have hweak := (isWeightedWeakEllipticSol_def a b A p lam v).mp hsol w
  have hinner : ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value w.1⟫_ℝ = ∫ x : R3, uf x * wf x := by
    simpa only [Opens.coe_top, setIntegral_univ] using
      TauCeti.W1p.inner_value_eq_setIntegral v.1 w.1
  have hint_mass : Integrable (fun x : R3 ↦ lam * (uf x * wf x)) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_apply] using
      ((Lp.memLp (TauCeti.W1p.value v.1)).integrable_mul
        (Lp.memLp (TauCeti.W1p.value w.1))).const_mul lam
  have hint_sub : Integrable (fun x : R3 ↦ |uf x| ^ (p - 2) * uf x * wf x) volume :=
    integrable_rpow_mul_value hp2.le hp6.le v w
  have hint_crit : Integrable (fun x : R3 ↦ (uf x) ^ 5 * wf x) volume :=
    integrable_pow_five_mul_value v w
  have hint12 : Integrable
      (fun x : R3 ↦ lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) volume :=
    Integrable.add hint_mass hint_sub
  have hrhs_eq : ∫ x in ((⊤ : Opens R3) : Set R3), weightedEllipticRhs a b A p lam v x * wf x =
      (a + b * A ^ 2)⁻¹ * (lam * ⟪TauCeti.W1p.value v.1, TauCeti.W1p.value w.1⟫_ℝ +
        (∫ x : R3, |uf x| ^ (p - 2) * uf x * wf x) + ∫ x : R3, (uf x) ^ 5 * wf x) := by
    simp only [Opens.coe_top, setIntegral_univ]
    have hcongr : (fun x : R3 ↦ weightedEllipticRhs a b A p lam v x * wf x) =
        fun x : R3 ↦ (a + b * A ^ 2)⁻¹ *
          ((lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) + (uf x) ^ 5 * wf x) :=
      funext fun x ↦ by dsimp only [weightedEllipticRhs, uf, wf]; ring
    have hs1 := integral_add hint12 hint_crit
    have hs2 := integral_add hint_mass hint_sub
    change ∫ x : R3, ((lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) +
      (uf x) ^ 5 * wf x) = _ at hs1
    change ∫ x : R3, (lam * (uf x * wf x) + |uf x| ^ (p - 2) * uf x * wf x) = _ at hs2
    rw [hcongr, integral_const_mul, hs1, hs2, integral_const_mul, ← hinner]
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (mu := volume) (Omega := (⊤ : Opens R3))
      v.1 w.1, hrhs_eq, eq_inv_mul_iff_mul_eq₀ hμ.ne']
  linarith [hweak]

/-- Global $L^\infty(\mathbb{R}^3)$ bound for weak solutions $v \in H^1(\mathbb{R}^3)$ of
the frozen-coefficient critical elliptic equation (Eq. (4.5)). -/
theorem exists_ae_abs_value_le_of_weightedWeakEllipticSol {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : R3, |TauCeti.W1p.value v.1 x| ≤ M := by
  let f : R3 → ℝ := weightedEllipticRhs a b A p lam v
  have hf_mem_glob : MemLp f ((2 : ℝ≥0) : ℝ≥0∞) volume := by
    simpa only [ENNReal.coe_ofNat] using memLp_weightedEllipticRhs_two hμ hp2 hp6 hsol
  let B : ℝ≥0∞ := eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞) volume
  obtain ⟨D, hD, hloc⟩ := TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp
    (ι := Fin 3) (mu := volume) (lam := 1) (Lam := 1) (r := 2) (by norm_num)
    (by simp only [Fintype.card_fin]; norm_num)
  refine ⟨D * (‖TauCeti.W1p.value v.1‖ + B.toReal), by positivity,
    ae_of_forall_ae_restrict_ball (r := (1 : ℝ) / 2) (by positivity) fun x₀ ↦ ?_⟩
  have hball := hloc (Omega := (⊤ : Opens R3)) (a := fun _ ↦ 1) (f := f) (u := v.1)
    (x₀ := x₀) (R := 1) (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const (hf_mem_glob.restrict (ball x₀ 1))
    (energyFormH1_eq_setIntegral_weightedEllipticRhs hμ hp2 hp6 hsol) one_pos (subset_univ _)
  have hsq_le : √(∫ x in ball x₀ 1, (TauCeti.W1p.value v.1 x) ^ 2 ∂volume) ≤
      ‖TauCeti.W1p.value v.1‖ := by
    calc √(∫ x in ball x₀ 1, (TauCeti.W1p.value v.1 x) ^ 2 ∂volume)
        ≤ √(∫ x : R3, (TauCeti.W1p.value v.1 x) ^ 2 ∂volume) := Real.sqrt_le_sqrt
          (setIntegral_le_integral (integrable_sq_value v.1)
            (Eventually.of_forall fun _ ↦ sq_nonneg _))
      _ = √(‖TauCeti.W1p.value v.1‖ ^ 2) := by rw [← l2NormSq_eq_integral, l2NormSq_def]
      _ = ‖TauCeti.W1p.value v.1‖ := Real.sqrt_sq (norm_nonneg _)
  have hf_le := ENNReal.toReal_mono hf_mem_glob.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure f Measure.restrict_le_self : eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (ball x₀ 1)) ≤ B)
  filter_upwards [hball] with x hx
  simp only [Real.one_rpow, one_mul, div_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add hsq_le hf_le) hD.le)

/-- Global $H^2(\mathbb{R}^3)$ coordinate weak derivatives with symmetric Hessian for weak
solutions $v \in H^1(\mathbb{R}^3)$ of Eq. (4.5). -/
theorem exists_coord_derivs_of_weightedWeakEllipticSol {a b A p lam : ℝ}
    (hμ : 0 < a + b * A ^ 2) (hp2 : 2 < p) (hp6 : p < 6) {v : H1R3}
    (hsol : IsWeightedWeakEllipticSol a b A p lam v) :
    ∃ d : Fin 3 → TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2,
      (∀ j : Fin 3, (TauCeti.W1p.value (d j) : R3 → ℝ) =ᵐ[volume]
        fun x ↦ ⟪TauCeti.W1p.gradient v.1 x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) ∧
      (∀ i j : Fin 3,
        (fun x ↦ ⟪TauCeti.W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) =ᵐ[volume]
        fun x ↦ ⟪TauCeti.W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) := by
  let f : R3 → ℝ := weightedEllipticRhs a b A p lam v
  have hf_mem : MemLp f 2 ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_weightedEllipticRhs_two hμ hp2 hp6 hsol
  have hweak : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ : R3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (hf_mem.toLp f) v := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
    intro w
    rw [integral_congr_ae (hf_mem.coeFn_toLp.mono fun x hx ↦
      congrArg (· * TauCeti.W1p.value w.1 x) hx)]
    exact energyFormH1_eq_setIntegral_weightedEllipticRhs hμ hp2 hp6 hsol w
  have hA : ∀ ξ : R3, (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]; simp
  obtain ⟨U, hU⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq (lam := 1) one_pos hA hweak
  let e : Fin 3 → R3 := fun j ↦ EuclideanSpace.basisFun (Fin 3) ℝ j
  choose d hd_wd hd_grad using
    fun j : Fin 3 ↦ TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (e j)
  have hvalU : TauCeti.Wkp.value 2 U = TauCeti.W1p.value v.1 :=
    (TauCeti.Wkp.value_lowerOrder_one U).symm.trans (congrArg TauCeti.W1p.value hU)
  refine ⟨d, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have hwd_v : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens R3) (TauCeti.W1p.value v.1)
        (fun x ↦ ⟪TauCeti.W1p.gradient v.1 x, e j⟫_ℝ) (e j) := by
      simpa only [innerSL_apply_apply] using
        (TauCeti.W1p.hasWeakFDerivOn v.1).hasWeakLineDerivOn (e j)
    have hwd_d : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens R3) (TauCeti.W1p.value v.1)
        (TauCeti.W1p.value (d j)) (e j) := hvalU ▸ hd_wd j
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwd_d.ae_eq hwd_v
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      ((hd_grad j (e i)).trans
        (TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq U (e i) (e j))).trans
        (hd_grad i (e j)).symm

end BoundednessAndH2

end Papers.arxiv_2103_07174
