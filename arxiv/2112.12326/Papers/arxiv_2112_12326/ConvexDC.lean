module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu
   Han, H. Vincent Poor, Lajos Hanzo, "Age of Information in Energy Harvesting Aided Massive
   Multiple Access Networks", arXiv:2112.12326 (v1), https://arxiv.org/abs/2112.12326. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_12326.AoIFoundations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Convexity, DC Decompositions, and Discrepancy Analysis of Peak AoI

Formalizes convexity, Difference-of-Convex (DC) splitting counterexamples, and three sharp
repairs for the peak AoI optimization problems in Section IV and Appendix B of Fang et al.
(`arXiv:2112.12326v1`):

- **Slot transmit-power cost**: `slotPowerCost`, first/second derivatives on `0 < x`, strict
  convexity (`strictConvexOn_slotPowerCost`), and strict decrease (`strictAntiOn_slotPowerCost`).
- **Fixed-rate convexity (Lemma 3, )**: `fixedLamPeakAoIMV`, `fixedLamPeakAoIST`,
  diagonal Hessian `fixedLamHessian` PSD (`fixedLam_hessian_diag`), and convexity
  (`convexOn_fixedLamPeakAoIMV`, `convexOn_fixedLamPeakAoIST`).
- **Lemma 4 counterexamples**: `dcSplitF1MV`, `dcSplitF2MV`, `dcSplitF1ST`,
  `dcSplitF2ST`, sum identities, convexity of `f₁`, `ConcaveOn` refutations
  (`not_concaveOn_dcSplitF2MV`, `not_concaveOn_dcSplitF2ST`,
  `lemma4_dcSplitF2MV_not_concaveOn_stableDomain`, `lemma4_dcSplitF2ST_not_concaveOn_stableDomain`),
  `paperEq32Matrix` (`appendixB_eq32_not_negSemidef`,
  `appendixB_eq32_leading_minor2_neg_witness`), indefinite `dcSplitF2MVHessian`,
  `linearized_stability_not_implies_lt_one`, and `tdma_stable_domain_nonvacuous`.
- **Repairs 1 & 2 for Lemma 4** (Repair 3 log-variable convexity/DC is in `LogConvexDC`):
  1. `peakAoIMVHessian` is PSD iff `λ τ_b ≤ 2 - √2` (`peakAoIMVHessian_posSemidef_of_le`,
     `peakAoIMVHessian_not_posSemidef_of_gt`).
  2. Bounded-box quadratic shifts `repairedF1MV`/`repairedF2MV`, `repairedF1ST`/`repairedF2ST`,
     and `safeStabilityLinearization`. For ST,
     `λ_max^3 τ_max^2 ≤ (1 + M_min - (4 β λ_min)⁻¹) α (1 - λ_max τ_max)^6` yields
     `convexOn_repairedF1ST` (`M_min ≥ 1`, `β ≥ (4 λ_min)⁻¹`) and
     `convexOn_repairedF1ST_of_three_le` (`M_min ≥ 3`, `β ≥ (8 λ_min)⁻¹`), while
     `not_convexOn_repairedF1ST_eighth` refutes `β = (8 λ_min)⁻¹` at `M_min = 1`.

## Source discrepancies (`AoI_EH_mMTC.tex:636-650,692-700,936-961`)

- **Lemma 4 discrepancy**: (1) `dcSplitF2MV` and `dcSplitF2ST` are not concave
  on any convex set containing `(1/2, 1/2)` and `(3/2, 1/2)` (resp. with `M = 1`), in particular on
  the TDMA stability domains; `dcSplitF2MVHessian` is indefinite with determinant
  `-τ_b^2 / (1 - λ τ_b)^5`. (2) Eq. (50) (`paperEq32Matrix`) is the
  Hessian of `peakAoIMV`, not `dcSplitF2MV`, has `D₁ > 0` (`¬ (-paperEq32Matrix).PosSemidef`), and
  fails `D₂ ≥ 0` at `(3/2, 1/2)` (`D₂ = -7 / 16 < 0`). (3) Linearized stability
  `λ τ_k + τ_b λ_k < 1 + λ_k τ_k` does not imply `λ τ_b < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open scoped Topology
open Set

public section

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt g g' x)
    (hf : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt f f' x := by
  rwa [show f = g from funext hf, hd]

private lemma hasDerivAt_cmul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ c * f t) (c * f') x := by
  simpa using (hasDerivAt_const x c).fun_mul h

private lemma hasDerivAt_mulc {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t * c) (f' * c) x := by
  simpa using h.fun_mul (hasDerivAt_const x c)

private lemma hasDerivAt_affine (a d t : ℝ) : HasDerivAt (fun u : ℝ ↦ a + u * d) d t := by
  simpa using (hasDerivAt_const t a).fun_add (hasDerivAt_mulc d (hasDerivAt_id t))

private lemma hasDerivAt_const_div_id (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x :=
  hasDerivAt_eq ((hasDerivAt_const x c).fun_div (hasDerivAt_id x) hx)
    (fun _ ↦ rfl) (by dsimp only [id_eq]; ring)

private lemma hasDerivAt_const_div_two_one_sub_sq {c a d t : ℝ} (h : a + t * d ≠ 1) :
    HasDerivAt (fun u : ℝ ↦ c / (2 * (1 - (a + u * d)) ^ 2))
      (c * d / (1 - (a + t * d)) ^ 3) t := by
  have h1 : 1 - (a + t * d) ≠ 0 := sub_ne_zero.mpr h.symm
  have hin : HasDerivAt (fun u : ℝ ↦ 1 - (a + u * d)) (-d) t := by
    simpa using (hasDerivAt_const t 1).fun_sub (hasDerivAt_affine a d t)
  have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 - (a + u * d)) ^ 2)
      (-4 * d * (1 - (a + t * d))) t :=
    hasDerivAt_eq (hasDerivAt_cmul 2 (hin.fun_pow 2)) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_eq
    ((hasDerivAt_const t c).fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1)))
    (fun _ ↦ rfl) (by field_simp [h1]; ring)

/-! ### 1. Slot Transmit-Power Cost `slotPowerCost` -/

/-- Slot energy cost function `x ↦ x * (2 ^ (c / x) - 1)`. -/
noncomputable def slotPowerCost (c x : ℝ) : ℝ := x * (2 ^ (c / x) - 1)

/-- Unapplied definitional equality for `slotPowerCost`. -/
theorem slotPowerCost_def : slotPowerCost = fun c x ↦ x * (2 ^ (c / x) - 1) := by
  unfold slotPowerCost; rfl

/-- Pointwise evaluation of `slotPowerCost`. -/
@[simp, grind =]
theorem slotPowerCost_apply (c x : ℝ) : slotPowerCost c x = x * (2 ^ (c / x) - 1) := by
  unfold slotPowerCost; rfl

/-- First derivative of `slotPowerCost c` at any nonzero `x`. -/
theorem hasDerivAt_slotPowerCost (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (slotPowerCost c)
      ((2 ^ (c / x) - 1) - (c * Real.log 2 / x) * 2 ^ (c / x)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (c / t))
      (Real.log 2 * (-c / x ^ 2) * (2 : ℝ) ^ (c / x)) x :=
    (hasDerivAt_const_div_id c hx).const_rpow (by norm_num : (0 : ℝ) < 2)
  exact hasDerivAt_eq ((hasDerivAt_id x).fun_mul (hpow.fun_sub (hasDerivAt_const x 1)))
    (fun t ↦ (slotPowerCost_apply c t).symm) (by dsimp only [id_eq]; field_simp [hx]; ring)

/-- Second derivative of `slotPowerCost c` at any nonzero `x`. -/
theorem hasDerivAt_slotPowerCost_deriv (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 ^ (c / t) - 1) - (c * Real.log 2 / t) * 2 ^ (c / t))
      (((c * Real.log 2) ^ 2 / x ^ 3) * 2 ^ (c / x)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (c / t))
      (Real.log 2 * (-c / x ^ 2) * (2 : ℝ) ^ (c / x)) x :=
    (hasDerivAt_const_div_id c hx).const_rpow (by norm_num : (0 : ℝ) < 2)
  exact hasDerivAt_eq
    ((hpow.fun_sub (hasDerivAt_const x 1)).fun_sub
      ((hasDerivAt_const_div_id (c * Real.log 2) hx).fun_mul hpow))
    (fun _ ↦ rfl) (by field_simp [hx]; ring)

/-- `slotPowerCost c` is strictly convex on `(0, +∞)` whenever `0 < c`. -/
theorem strictConvexOn_slotPowerCost {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Ioi 0) (slotPowerCost c) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_slotPowerCost c (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  let f' : ℝ → ℝ := fun t ↦ (2 ^ (c / t) - 1) - (c * Real.log 2 / t) * 2 ^ (c / t)
  have hf'_mono : StrictMonoOn f' (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_slotPowerCost_deriv c hx.ne').continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx; rw [(hasDerivAt_slotPowerCost_deriv c (ne_of_gt hx)).deriv]
    have hx' : 0 < x := hx; have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : 0 < (2 : ℝ) ^ (c / x) := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (div_pos (sq_pos_of_pos (mul_pos hc hlog)) (pow_pos hx' 3)) hpow
  exact hf'_mono.congr fun x hx ↦ ((hasDerivAt_slotPowerCost c (ne_of_gt hx)).deriv).symm

/-- `slotPowerCost c` is convex on `(0, +∞)` whenever `0 < c`. -/
theorem convexOn_slotPowerCost {c : ℝ} (hc : 0 < c) : ConvexOn ℝ (Ioi 0) (slotPowerCost c) :=
  (strictConvexOn_slotPowerCost hc).convexOn

/-- `slotPowerCost c` is strictly decreasing on `(0, +∞)` whenever `0 < c`. -/
theorem strictAntiOn_slotPowerCost {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (slotPowerCost c) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_slotPowerCost c (ne_of_gt hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_slotPowerCost c (ne_of_gt hx)).deriv]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num); have hx' : 0 < x := hx
  let u : ℝ := c * Real.log 2 / x; have hu : 0 < u := by positivity
  have hpow : (2 : ℝ) ^ (c / x) = Real.exp u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp [u]; ring
  rw [hpow]
  have hmul := mul_lt_mul_of_pos_right (Real.one_sub_lt_exp_neg hu.ne') (Real.exp_pos u)
  have hid : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

/-! ### 2. Fixed-`λ` Convexity & Diagonal Hessian -/

/-- Fixed-`λ` average peak AoI `(τ_b, τ_s) ↦ peakAoIMV λ τ_b τ_s`. -/
noncomputable def fixedLamPeakAoIMV (lam : ℝ) (p : ℝ × ℝ) : ℝ := peakAoIMV lam p.1 p.2

/-- Unapplied definitional equality for `fixedLamPeakAoIMV`. -/
theorem fixedLamPeakAoIMV_def :
    fixedLamPeakAoIMV = fun lam (p : ℝ × ℝ) ↦ peakAoIMV lam p.1 p.2 := by
  unfold fixedLamPeakAoIMV; rfl

/-- Pointwise evaluation of `fixedLamPeakAoIMV`. -/
@[simp, grind =]
theorem fixedLamPeakAoIMV_apply (lam : ℝ) (p : ℝ × ℝ) :
    fixedLamPeakAoIMV lam p = peakAoIMV lam p.1 p.2 := by unfold fixedLamPeakAoIMV; rfl

/-- Fixed-`λ` average peak AoI `(τ_b, M) ↦ peakAoIST λ τ_b M`. -/
noncomputable def fixedLamPeakAoIST (lam : ℝ) (p : ℝ × ℝ) : ℝ := peakAoIST lam p.1 p.2

/-- Unapplied definitional equality for `fixedLamPeakAoIST`. -/
theorem fixedLamPeakAoIST_def :
    fixedLamPeakAoIST = fun lam (p : ℝ × ℝ) ↦ peakAoIST lam p.1 p.2 := by
  unfold fixedLamPeakAoIST; rfl

/-- Pointwise evaluation of `fixedLamPeakAoIST`. -/
@[simp, grind =]
theorem fixedLamPeakAoIST_apply (lam : ℝ) (p : ℝ × ℝ) :
    fixedLamPeakAoIST lam p = peakAoIST lam p.1 p.2 := by unfold fixedLamPeakAoIST; rfl

/-- First derivative of `τ_b ↦ τ_b + λ τ_b^2 / (2 (1 - λ τ_b))` whenever `λ τ_b ≠ 1`. -/
theorem hasDerivAt_fixedLamServicePart (lam : ℝ) {tau_b : ℝ} (hrho : lam * tau_b ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ t + lam * t ^ 2 / (2 * (1 - lam * t)))
      (1 / 2 + 1 / (2 * (1 - lam * tau_b) ^ 2)) tau_b := by
  have h1 : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have h1' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  have hnum : HasDerivAt (fun t : ℝ ↦ lam * t ^ 2) (2 * lam * tau_b) tau_b :=
    hasDerivAt_eq (hasDerivAt_cmul lam ((hasDerivAt_id tau_b).fun_pow 2))
      (fun _ ↦ rfl) (by dsimp only [id_eq]; ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 - lam * t)) (-2 * lam) tau_b :=
    hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_const tau_b 1).fun_sub
      (hasDerivAt_cmul lam (hasDerivAt_id tau_b)))) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_eq
    ((hasDerivAt_id tau_b).fun_add (hnum.fun_div hden (mul_ne_zero two_ne_zero h1)))
    (fun _ ↦ rfl) (by field_simp [h1, h1']; ring)

/-- Second derivative of `τ_b ↦ τ_b + λ τ_b^2 / (2 (1 - λ τ_b))` whenever `λ τ_b ≠ 1`. -/
theorem hasDerivAt_fixedLamServicePart_deriv (lam : ℝ) {tau_b : ℝ} (hrho : lam * tau_b ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ 1 / 2 + 1 / (2 * (1 - lam * t) ^ 2))
      (lam / (1 - lam * tau_b) ^ 3) tau_b := by
  have hq := hasDerivAt_const_div_two_one_sub_sq (c := 1) (a := 0) (d := lam)
    (by simpa [mul_comm] using hrho)
  exact hasDerivAt_eq ((hasDerivAt_const tau_b (1 / 2)).fun_add hq)
    (fun u ↦ by simp [mul_comm]) (by simp [mul_comm])

/-- Diagonal Hessian matrix `diag[λ / (1 - λ τ_b)^3, 0]` of fixed-`λ` peak AoI. -/
noncomputable def fixedLamHessian (lam tau_b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lam / (1 - lam * tau_b) ^ 3, 0], ![0, 0]]

/-- Unapplied definitional equality for `fixedLamHessian`. -/
theorem fixedLamHessian_def : fixedLamHessian = fun lam tau_b ↦
    Matrix.of ![![lam / (1 - lam * tau_b) ^ 3, 0], ![0, 0]] := by unfold fixedLamHessian; rfl

/-- Pointwise evaluation of `fixedLamHessian`. -/
@[simp, grind =]
theorem fixedLamHessian_apply (lam tau_b : ℝ) : fixedLamHessian lam tau_b =
    Matrix.of ![![lam / (1 - lam * tau_b) ^ 3, 0], ![0, 0]] := by unfold fixedLamHessian; rfl

/-- `fixedLamHessian` equals `Matrix.diagonal ![λ / (1 - λ τ_b)^3, 0]`. -/
theorem fixedLamHessian_eq_diagonal (lam tau_b : ℝ) :
    fixedLamHessian lam tau_b = Matrix.diagonal ![lam / (1 - lam * tau_b) ^ 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `fixedLamHessian` is positive semidefinite whenever `0 ≤ λ` and `λ τ_b < 1`. -/
theorem fixedLam_hessian_diag {lam tau_b : ℝ} (hlam : 0 ≤ lam) (hrho : lam * tau_b < 1) :
    (fixedLamHessian lam tau_b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
    simp only [fixedLamHessian_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    rw [show v 0 * (lam / (1 - lam * tau_b) ^ 3 * v 0) =
      (lam / (1 - lam * tau_b) ^ 3) * v 0 ^ 2 by ring]; positivity

private lemma convex_fixedLamSet (lam : ℝ) : Convex ℝ {t : ℝ | lam * t < 1} := by
  intro x hx y hy a b ha hb hab; change lam * (a • x + b • y) < 1; simp only [smul_eq_mul]
  rw [show lam * (a * x + b * y) = a * (lam * x) + b * (lam * y) by ring]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · have := mul_lt_mul_of_pos_left hx ha_pos; have := mul_le_mul_of_nonneg_left hy.le hb; linarith

private lemma convexOn_fixedLamServicePart {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ {t : ℝ | lam * t < 1} (fun t : ℝ ↦ t + lam * t ^ 2 / (2 * (1 - lam * t))) := by
  have hint : interior {t : ℝ | lam * t < 1} = {t : ℝ | lam * t < 1} :=
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const).interior_eq
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t ↦ 1 / 2 + 1 / (2 * (1 - lam * t) ^ 2))
    (f'' := fun t ↦ lam / (1 - lam * t) ^ 3) (convex_fixedLamSet lam)
    (fun t ht ↦ (hasDerivAt_fixedLamServicePart lam (ne_of_lt ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [hint] at ht; exact (hasDerivAt_fixedLamServicePart lam ht.ne).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [hint] at ht; exact (hasDerivAt_fixedLamServicePart_deriv lam ht.ne).hasDerivWithinAt)
    (fun t ht ↦ by rw [hint] at ht; exact div_nonneg hlam (pow_nonneg (sub_pos.mpr ht).le 3))

private lemma convex_fixedLamProdDomain (lam : ℝ) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 < 1} := fun _ hx _ hy a b ha hb hab ↦
  ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    by simpa [smul_eq_mul] using (convex_fixedLamSet lam) hx.2 hy.2 ha hb hab⟩

/-- Fixed-`λ` MV peak AoI is convex on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ λ p.1 < 1}` for `0 < λ`. -/
theorem convexOn_fixedLamPeakAoIMV {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 < 1} (fixedLamPeakAoIMV lam) := by
  have hS := convex_fixedLamProdDomain lam
  have hmain := ((convexOn_fixedLamServicePart hlam.le).comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ)).subset (s := {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 < 1})
    (fun _ hp ↦ hp.2) hS
  have hlin := (((convexOn_id convex_univ).comp_linearMap
    ((1 / 2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)).add_const lam⁻¹).subset (subset_univ _) hS
  refine (hmain.add hlin).congr fun p _ ↦ ?_
  simp only [fixedLamPeakAoIMV_apply, peakAoIMV_apply, Pi.add_apply, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, id_eq, smul_eq_mul]; ring

/-- Fixed-`λ` ST peak AoI is convex on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ λ p.1 < 1}` for `0 < λ`. -/
theorem convexOn_fixedLamPeakAoIST {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 < 1} (fixedLamPeakAoIST lam) := by
  have hS := convex_fixedLamProdDomain lam
  have hmain := ((convexOn_fixedLamServicePart hlam.le).comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ)).subset (s := {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 < 1})
    (fun _ hp ↦ hp.2) hS
  have hlin := (((convexOn_id convex_univ).comp_linearMap
    ((2 * lam)⁻¹ • LinearMap.snd ℝ ℝ ℝ)).add_const (lam⁻¹ - (2 * lam)⁻¹)).subset
    (subset_univ _) hS
  refine (hmain.add hlin).congr fun p _ ↦ ?_
  simp only [fixedLamPeakAoIST_apply, peakAoIST_apply, Pi.add_apply, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, id_eq, smul_eq_mul]; ring

/-! ### 3. DC Split Definitions and Lemma 4 Counterexamples -/

/-- Proposed convex component `f₁^{TM}(λ, τ_b, τ_s) = τ_s / 2 + τ_b / 2 + λ⁻¹`. -/
noncomputable def dcSplitF1MV (lam tau_b tau_s : ℝ) : ℝ := tau_s / 2 + tau_b / 2 + lam⁻¹

/-- Unapplied definitional equality for `dcSplitF1MV`. -/
theorem dcSplitF1MV_def : dcSplitF1MV = fun lam tau_b tau_s ↦ tau_s / 2 + tau_b / 2 + lam⁻¹ := by
  unfold dcSplitF1MV; rfl

/-- Pointwise evaluation of `dcSplitF1MV`. -/
@[simp, grind =]
theorem dcSplitF1MV_apply (lam tau_b tau_s : ℝ) :
    dcSplitF1MV lam tau_b tau_s = tau_s / 2 + tau_b / 2 + lam⁻¹ := by unfold dcSplitF1MV; rfl

/-- Proposed concave component `f₂^{TM}(λ, τ_b) = τ_b / (2 (1 - λ τ_b))`. -/
noncomputable def dcSplitF2MV (lam tau_b : ℝ) : ℝ := tau_b / (2 * (1 - lam * tau_b))

/-- Unapplied definitional equality for `dcSplitF2MV`. -/
theorem dcSplitF2MV_def : dcSplitF2MV = fun lam tau_b ↦ tau_b / (2 * (1 - lam * tau_b)) := by
  unfold dcSplitF2MV; rfl

/-- Pointwise evaluation of `dcSplitF2MV`. -/
@[simp, grind =]
theorem dcSplitF2MV_apply (lam tau_b : ℝ) :
    dcSplitF2MV lam tau_b = tau_b / (2 * (1 - lam * tau_b)) := by unfold dcSplitF2MV; rfl

/-- Proposed convex component `f₁^{ST}(λ, τ_b) = τ_b + (2 λ)⁻¹`. -/
noncomputable def dcSplitF1ST (lam tau_b : ℝ) : ℝ := tau_b + (2 * lam)⁻¹

/-- Unapplied definitional equality for `dcSplitF1ST`. -/
theorem dcSplitF1ST_def : dcSplitF1ST = fun lam tau_b ↦ tau_b + (2 * lam)⁻¹ := by
  unfold dcSplitF1ST; rfl

/-- Pointwise evaluation of `dcSplitF1ST`. -/
@[simp, grind =]
theorem dcSplitF1ST_apply (lam tau_b : ℝ) : dcSplitF1ST lam tau_b = tau_b + (2 * lam)⁻¹ := by
  unfold dcSplitF1ST; rfl

/-- Proposed concave component `f₂^{ST}(λ, τ_b, M) = λ τ_b^2 / (2 (1 - λ τ_b)) + M / (2 λ)`. -/
noncomputable def dcSplitF2ST (lam tau_b M : ℝ) : ℝ :=
  lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + M / (2 * lam)

/-- Unapplied definitional equality for `dcSplitF2ST`. -/
theorem dcSplitF2ST_def :
    dcSplitF2ST = fun lam tau_b M ↦ lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + M / (2 * lam) := by
  unfold dcSplitF2ST; rfl

/-- Pointwise evaluation of `dcSplitF2ST`. -/
@[simp, grind =]
theorem dcSplitF2ST_apply (lam tau_b M : ℝ) :
    dcSplitF2ST lam tau_b M = lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + M / (2 * lam) := by
  unfold dcSplitF2ST; rfl

/-- Algebraic sum identity `peakAoIMV = dcSplitF1MV + dcSplitF2MV` whenever `λ τ_b ≠ 1`. -/
theorem peakAoIMV_eq_dcSplit_add {lam tau_b tau_s : ℝ} (hrho : lam * tau_b ≠ 1) :
    peakAoIMV lam tau_b tau_s = dcSplitF1MV lam tau_b tau_s + dcSplitF2MV lam tau_b := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have hden' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  rw [peakAoIMV_apply, dcSplitF1MV_apply, dcSplitF2MV_apply]; field_simp [hden, hden']; ring

/-- Algebraic sum identity `peakAoIST = dcSplitF1ST + dcSplitF2ST` whenever `λ ≠ 0`. -/
theorem peakAoIST_eq_dcSplit_add {lam tau_b M : ℝ} (hlam : lam ≠ 0) :
    peakAoIST lam tau_b M = dcSplitF1ST lam tau_b + dcSplitF2ST lam tau_b M := by
  rw [peakAoIST_apply, dcSplitF1ST_apply, dcSplitF2ST_apply]; field_simp [hlam]; ring

/-- `dcSplitF1MV` is convex on `{p : ℝ × ℝ × ℝ | 0 < p.1}`. -/
theorem convexOn_dcSplitF1MV :
    ConvexOn ℝ {p : ℝ × ℝ × ℝ | 0 < p.1} (fun p ↦ dcSplitF1MV p.1 p.2.1 p.2.2) := by
  have hS : Convex ℝ {p : ℝ × ℝ × ℝ | 0 < p.1} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hinv := ((strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn).comp_linearMap
    (LinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hlin := ((convexOn_id convex_univ).comp_linearMap
    ((1 / 2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (1 / 2 : ℝ) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)))).subset
    (subset_univ _) hS
  refine (hlin.add hinv).congr fun p _ ↦ ?_
  simp only [dcSplitF1MV_apply, Pi.add_apply, Function.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
    id_eq, smul_eq_mul, zpow_neg_one]; ring

/-- `dcSplitF1ST` is convex on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem convexOn_dcSplitF1ST : ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1} (fun p ↦ dcSplitF1ST p.1 p.2) := by
  have hS : Convex ℝ {p : ℝ × ℝ | 0 < p.1} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hinv := (((strictConvexOn_zpow (m := -1) (by decide) (by decide)).convexOn).comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlin := ((convexOn_id convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).subset
    (subset_univ _) hS
  refine (hlin.add hinv).congr fun p _ ↦ ?_
  simp only [dcSplitF1ST_apply, Pi.add_apply, Function.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, id_eq, smul_eq_mul, zpow_neg_one]; ring

private lemma hasDerivAt_dcSplitF2MV_lam (tau_b : ℝ) {lam : ℝ} (hrho : lam * tau_b ≠ 1) :
    HasDerivAt (fun l : ℝ ↦ dcSplitF2MV l tau_b) (tau_b ^ 2 / (2 * (1 - lam * tau_b) ^ 2)) lam := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have hden' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  have hdenom : HasDerivAt (fun l : ℝ ↦ 2 * (1 - l * tau_b)) (-2 * tau_b) lam :=
    hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_const lam 1).fun_sub
      (hasDerivAt_mulc tau_b (hasDerivAt_id lam)))) (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_eq ((hasDerivAt_const lam tau_b).fun_div hdenom (mul_ne_zero two_ne_zero hden))
    (fun l ↦ (dcSplitF2MV_apply l tau_b).symm) (by field_simp [hden, hden']; ring)

/-- For any `τ_b > 0`, `λ ↦ dcSplitF2MV λ τ_b` is strictly convex on `(0, τ_b⁻¹)`. -/
theorem dcSplitF2MV_strictConvexOn_lam {tau_b : ℝ} (hτb : 0 < tau_b) :
    StrictConvexOn ℝ (Ioo 0 tau_b⁻¹) (fun lam ↦ dcSplitF2MV lam tau_b) := by
  have hmem : ∀ lam ∈ Ioo 0 tau_b⁻¹, lam * tau_b < 1 :=
    fun lam h ↦ (lt_div_iff₀ hτb).mp (by simpa [div_eq_mul_inv, one_mul] using h.2)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 tau_b⁻¹)
    (fun lam h ↦ (hasDerivAt_dcSplitF2MV_lam tau_b (hmem lam h).ne).continuousAt.continuousWithinAt)
    ?_
  rw [interior_Ioo]
  let f' : ℝ → ℝ := fun l ↦ tau_b ^ 2 / (2 * (1 - l * tau_b) ^ 2)
  have hd2 : ∀ lam ∈ Ioo 0 tau_b⁻¹, HasDerivAt f' (tau_b ^ 3 / (1 - lam * tau_b) ^ 3) lam :=
    fun lam h ↦ hasDerivAt_eq
      (hasDerivAt_const_div_two_one_sub_sq (c := tau_b ^ 2) (a := 0) (d := tau_b)
        (by simpa using (hmem lam h).ne)) (fun u ↦ by simp [f']) (by simp [pow_succ])
  have hf'_mono : StrictMonoOn f' (Ioo 0 tau_b⁻¹) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 tau_b⁻¹)
      (fun lam h ↦ (hd2 lam h).continuousAt.continuousWithinAt) fun lam h ↦ ?_
    rw [interior_Ioo] at h; rw [(hd2 lam h).deriv]
    exact div_pos (pow_pos hτb 3) (pow_pos (sub_pos.mpr (hmem lam h)) 3)
  exact hf'_mono.congr fun lam h ↦ ((hasDerivAt_dcSplitF2MV_lam tau_b (hmem lam h).ne).deriv).symm

/-- For any `λ > 0`, `τ_b ↦ dcSplitF2MV λ τ_b` is strictly convex on `[0, λ⁻¹)`. -/
theorem dcSplitF2MV_strictConvexOn_tau_b {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ (Ico 0 lam⁻¹) (fun tau_b ↦ dcSplitF2MV lam tau_b) := by
  have hmem : ∀ tau_b ∈ Ico 0 lam⁻¹, lam * tau_b < 1 :=
    fun tau_b h ↦ (lt_div_iff₀' hlam).mp (by simpa [one_div] using h.2)
  have hg' : ∀ t ∈ Ico 0 lam⁻¹,
      HasDerivAt (fun u : ℝ ↦ dcSplitF2MV lam u) (1 / (2 * (1 - lam * t) ^ 2)) t := by
    intro t ht
    have h1 : 1 - lam * t ≠ 0 := (sub_pos.mpr (hmem t ht)).ne'
    have h1' : 1 - t * lam ≠ 0 := by rwa [mul_comm]
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 - lam * u)) (-2 * lam) t :=
      hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_const t 1).fun_sub
        (hasDerivAt_cmul lam (hasDerivAt_id t)))) (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_eq ((hasDerivAt_id t).fun_div hden (mul_ne_zero two_ne_zero h1))
      (fun u ↦ (dcSplitF2MV_apply lam u).symm)
      (by dsimp only [id_eq]; field_simp [h1, h1']; ring)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 lam⁻¹)
    (fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  let g' : ℝ → ℝ := fun t ↦ 1 / (2 * (1 - lam * t) ^ 2)
  have hg'd : ∀ t ∈ Ioo 0 lam⁻¹, HasDerivAt g' (lam / (1 - lam * t) ^ 3) t := fun t ht ↦
    hasDerivAt_eq (hasDerivAt_const_div_two_one_sub_sq (c := 1) (a := 0) (d := lam)
      (by simpa [mul_comm] using (hmem t ⟨ht.1.le, ht.2⟩).ne))
      (fun u ↦ by simp [g', mul_comm]) (by simp [mul_comm])
  have hg'_mono : StrictMonoOn g' (Ioo 0 lam⁻¹) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 lam⁻¹)
      (fun t ht ↦ (hg'd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hg'd t ht).deriv]
    exact div_pos hlam (pow_pos (sub_pos.mpr (hmem t ⟨ht.1.le, ht.2⟩)) 3)
  exact hg'_mono.congr fun t ht ↦ ((hg' t ⟨ht.1.le, ht.2⟩).deriv).symm

/-- **Lemma 4 counterexample (MV)**: `dcSplitF2MV` is not concave on any
convex set containing `(1/2, 1/2)` and `(3/2, 1/2)`. -/
theorem not_concaveOn_dcSplitF2MV {S : Set (ℝ × ℝ)}
    (hp1 : (1 / 2, 1 / 2) ∈ S) (hp2 : (3 / 2, 1 / 2) ∈ S) :
    ¬ ConcaveOn ℝ S (fun p : ℝ × ℝ ↦ dcSplitF2MV p.1 p.2) := by
  intro hconc
  have hge := hconc.2 hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 / 2, 1 / 2) + (1 / 2 : ℝ) • (3 / 2, 1 / 2) =
    ((1 : ℝ), (1 / 2 : ℝ)) by ext <;> norm_num] at hge
  simp only [dcSplitF2MV_apply, smul_eq_mul] at hge; norm_num at hge

/-- **Lemma 4 counterexample (ST)**: `dcSplitF2ST` is not concave on any
convex set containing `(1/2, 1/2, 1)` and `(3/2, 1/2, 1)`. -/
theorem not_concaveOn_dcSplitF2ST {S : Set (ℝ × ℝ × ℝ)}
    (hp1 : (1 / 2, 1 / 2, 1) ∈ S) (hp2 : (3 / 2, 1 / 2, 1) ∈ S) :
    ¬ ConcaveOn ℝ S (fun p : ℝ × ℝ × ℝ ↦ dcSplitF2ST p.1 p.2.1 p.2.2) := by
  intro hconc
  have hge := hconc.2 hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 / 2, 1 / 2, 1) + (1 / 2 : ℝ) • (3 / 2, 1 / 2, 1) =
    ((1 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) by ext <;> norm_num] at hge
  simp only [dcSplitF2ST_apply, smul_eq_mul] at hge; norm_num at hge

/-- Matrix written in Appendix B, Eq. (50) as a putative Hessian of
`dcSplitF2MV` (actually `peakAoIMV`). -/
noncomputable def paperEq32Matrix (lam tau_b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - lam * tau_b) ^ (-3 : ℤ) • Matrix.of
    ![![2 * (1 - lam * tau_b) ^ 3 / lam ^ 3 + tau_b ^ 3, tau_b, 0],
      ![tau_b, lam, 0], ![0, 0, 0]]

/-- Unapplied definitional equality for `paperEq32Matrix`. -/
theorem paperEq32Matrix_def : paperEq32Matrix = fun lam tau_b ↦
    (1 - lam * tau_b) ^ (-3 : ℤ) • Matrix.of
      ![![2 * (1 - lam * tau_b) ^ 3 / lam ^ 3 + tau_b ^ 3, tau_b, 0],
        ![tau_b, lam, 0], ![0, 0, 0]] := by unfold paperEq32Matrix; rfl

/-- Pointwise evaluation of `paperEq32Matrix`. -/
@[simp, grind =]
theorem paperEq32Matrix_apply (lam tau_b : ℝ) : paperEq32Matrix lam tau_b =
    (1 - lam * tau_b) ^ (-3 : ℤ) • Matrix.of
      ![![2 * (1 - lam * tau_b) ^ 3 / lam ^ 3 + tau_b ^ 3, tau_b, 0],
        ![tau_b, lam, 0], ![0, 0, 0]] := by unfold paperEq32Matrix; rfl

/-- The `(0, 0)` entry of `paperEq32Matrix` strictly exceeds `τ_b^3 / (1 - λ τ_b)^3`. -/
theorem paperEq32Matrix_zero_zero_gt {lam tau_b : ℝ} (hlam : 0 < lam) (hrho : lam * tau_b < 1) :
    tau_b ^ 3 / (1 - lam * tau_b) ^ 3 < (paperEq32Matrix lam tau_b) 0 0 := by
  have h1ne : 1 - lam * tau_b ≠ 0 := (sub_pos.mpr hrho).ne'
  rw [paperEq32Matrix_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
  rw [show (1 - lam * tau_b) ^ (-3 : ℤ) = ((1 - lam * tau_b) ^ 3)⁻¹ by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  have heq : ((1 - lam * tau_b) ^ 3)⁻¹ *
      (2 * (1 - lam * tau_b) ^ 3 / lam ^ 3 + tau_b ^ 3) =
      2 / lam ^ 3 + tau_b ^ 3 / (1 - lam * tau_b) ^ 3 := by
    field_simp [h1ne, show 1 - tau_b * lam ≠ 0 by rwa [mul_comm]]
  rw [heq]
  have hpos : 0 < 2 / lam ^ 3 := by positivity
  linarith

/-- Both `(0, 0)` and `(1, 1)` entries of `paperEq32Matrix` are strictly positive. -/
theorem paperEq32Matrix_diag_pos {lam tau_b : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) :
    0 < (paperEq32Matrix lam tau_b) 0 0 ∧ 0 < (paperEq32Matrix lam tau_b) 1 1 := by
  refine ⟨lt_of_le_of_lt (by positivity) (paperEq32Matrix_zero_zero_gt hlam hrho), ?_⟩
  rw [paperEq32Matrix_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]
  exact mul_pos (zpow_pos (sub_pos.mpr hrho) (-3)) hlam

/-- `paperEq32Matrix` is NOT negative semidefinite (`¬ (-paperEq32Matrix lam tau_b).PosSemidef`). -/
theorem not_posSemidef_neg_paperEq32Matrix {lam tau_b : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) : ¬ (-paperEq32Matrix lam tau_b).PosSemidef := by
  intro hpsd; have h00 := (paperEq32Matrix_diag_pos hlam hτb hrho).1
  have hv := hpsd.dotProduct_mulVec_nonneg ![1, 0, 0]
  have heval : star ![1, 0, 0] ⬝ᵥ ((-paperEq32Matrix lam tau_b).mulVec ![1, 0, 0]) =
      -((paperEq32Matrix lam tau_b) 0 0) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  linarith

/-- True `2×2` Hessian matrix of `(λ, τ_b) ↦ dcSplitF2MV λ τ_b`. -/
noncomputable def dcSplitF2MVHessian (lam tau_b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]]

/-- Unapplied definitional equality for `dcSplitF2MVHessian`. -/
theorem dcSplitF2MVHessian_def : dcSplitF2MVHessian = fun lam tau_b ↦ Matrix.of
    ![![tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]] := by
  unfold dcSplitF2MVHessian; rfl

/-- Pointwise evaluation of `dcSplitF2MVHessian`. -/
@[simp, grind =]
theorem dcSplitF2MVHessian_apply (lam tau_b : ℝ) : dcSplitF2MVHessian lam tau_b = Matrix.of
    ![![tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]] := by
  unfold dcSplitF2MVHessian; rfl

/-- Exact determinant `-τ_b^2 / (1 - λ τ_b)^5` of `dcSplitF2MVHessian`. -/
theorem dcSplitF2MVHessian_det {lam tau_b : ℝ} (hrho : lam * tau_b ≠ 1) :
    (dcSplitF2MVHessian lam tau_b).det = -tau_b ^ 2 / (1 - lam * tau_b) ^ 5 := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  rw [dcSplitF2MVHessian_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden, show 1 - tau_b * lam ≠ 0 by rwa [mul_comm]]; ring

/-- `dcSplitF2MVHessian` has negative determinant and is strictly indefinite. -/
theorem dcSplitF2MVHessian_indefinite {lam tau_b : ℝ} (hlam : 0 < lam) (hτb : 0 < tau_b)
    (hrho : lam * tau_b < 1) :
    (dcSplitF2MVHessian lam tau_b).det < 0 ∧
      ¬ (dcSplitF2MVHessian lam tau_b).PosSemidef ∧
      ¬ (-dcSplitF2MVHessian lam tau_b).PosSemidef := by
  have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
  have h1' : 1 - tau_b * lam ≠ 0 := by rw [mul_comm]; exact h1.ne'
  have hdet : (dcSplitF2MVHessian lam tau_b).det < 0 := by
    rw [dcSplitF2MVHessian_det hrho.ne]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hτb)) (pow_pos h1 5)
  refine ⟨hdet, fun hpsd ↦ ?_, fun hnpsd ↦ ?_⟩
  · have hv := hpsd.dotProduct_mulVec_nonneg ![lam, -tau_b]
    have heval : star ![lam, -tau_b] ⬝ᵥ
        ((dcSplitF2MVHessian lam tau_b).mulVec ![lam, -tau_b]) =
        -(lam * tau_b ^ 2) / (1 - lam * tau_b) ^ 2 := by
      simp only [dcSplitF2MVHessian_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        star_trivial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h1.ne', h1']; ring
    have hneg : -(lam * tau_b ^ 2) / (1 - lam * tau_b) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam (sq_pos_of_pos hτb))) (sq_pos_of_pos h1)
    linarith
  · have hv := hnpsd.dotProduct_mulVec_nonneg ![0, 1]
    have heval : star ![0, 1] ⬝ᵥ ((-dcSplitF2MVHessian lam tau_b).mulVec ![0, 1]) =
        -(lam / (1 - lam * tau_b) ^ 3) := by
      simp [dcSplitF2MVHessian_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hpos : 0 < lam / (1 - lam * tau_b) ^ 3 := div_pos hlam (pow_pos h1 3); linarith

/-- Mixed partial derivative verification for the `(0, 1)` entry of `dcSplitF2MVHessian`. -/
theorem hasDerivAt_dcSplitF2MV_mixed (tau_b : ℝ) {lam : ℝ} (hrho : lam * tau_b ≠ 1) :
    HasDerivAt (fun l : ℝ ↦ 1 / (2 * (1 - l * tau_b) ^ 2))
      (tau_b / (1 - lam * tau_b) ^ 3) lam :=
  hasDerivAt_eq (hasDerivAt_const_div_two_one_sub_sq (c := 1) (a := 0) (d := tau_b)
    (by simpa using hrho)) (fun u ↦ by simp) (by simp)

/-- Counterexample refuting naive linearized stability `λ τ_k + τ_b λ_k < 1 + λ_k τ_k`. -/
theorem linearized_stability_not_implies_lt_one :
    ∃ (lam_k tau_k lam tau_b : ℝ),
      0 < lam_k ∧ 0 < tau_k ∧ lam_k * tau_k < 1 ∧ 0 < lam ∧ 0 < tau_b ∧
      lam * tau_k + tau_b * lam_k < 1 + lam_k * tau_k ∧ 1 < lam * tau_b := by
  refine ⟨1 / 2, 1 / 2, 3 / 2, 3 / 4, ?_⟩; norm_num

/-! ### 4. Lemma 4 — Three Sharp Repairs -/

/-! #### Repair 1: Sharp Restricted-Domain Convexity of `peakAoIMV` (`λ τ_b ≤ 2 - √2`) -/

/-- True `2×2` Hessian matrix of `(λ, τ_b) ↦ peakAoIMV λ τ_b τ_s`. -/
noncomputable def peakAoIMVHessian (lam tau_b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![2 / lam ^ 3 + tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]]

/-- Unapplied definitional equality for `peakAoIMVHessian`. -/
theorem peakAoIMVHessian_def : peakAoIMVHessian = fun lam tau_b ↦ Matrix.of
    ![![2 / lam ^ 3 + tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]] := by
  unfold peakAoIMVHessian; rfl

/-- Pointwise evaluation of `peakAoIMVHessian`. -/
@[simp, grind =]
theorem peakAoIMVHessian_apply (lam tau_b : ℝ) : peakAoIMVHessian lam tau_b = Matrix.of
    ![![2 / lam ^ 3 + tau_b ^ 3 / (1 - lam * tau_b) ^ 3, tau_b / (1 - lam * tau_b) ^ 3],
      ![tau_b / (1 - lam * tau_b) ^ 3, lam / (1 - lam * tau_b) ^ 3]] := by
  unfold peakAoIMVHessian; rfl

/-- The upper-left `2×2` submatrix of `paperEq32Matrix` equals `peakAoIMVHessian`. -/
theorem paperEq32Matrix_submatrix_eq_peakAoIMVHessian {lam tau_b : ℝ} (hrho : lam * tau_b ≠ 1) :
    (paperEq32Matrix lam tau_b).submatrix Fin.castSucc Fin.castSucc =
      peakAoIMVHessian lam tau_b := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have hden' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_two, Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one,
    paperEq32Matrix_apply, peakAoIMVHessian_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    show (1 - lam * tau_b) ^ (-3 : ℤ) = ((1 - lam * tau_b) ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp [hden, hden']

/-- Scaling `peakAoIMVHessian` by `(1 - λ τ_b)^3` recovers the Eq. (50)
bracket matrix. -/
theorem one_sub_cube_smul_peakAoIMVHessian {lam tau_b : ℝ} (hrho : lam * tau_b ≠ 1) :
    (1 - lam * tau_b) ^ 3 • peakAoIMVHessian lam tau_b =
      Matrix.of ![![2 * (1 - lam * tau_b) ^ 3 / lam ^ 3 + tau_b ^ 3, tau_b], ![tau_b, lam]] := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have hden' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_two, peakAoIMVHessian_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp [hden, hden']

private lemma peakAoIMVHessian_det_eq {lam tau_b : ℝ} (hlam : lam ≠ 0) (hrho : lam * tau_b ≠ 1) :
    (peakAoIMVHessian lam tau_b).det =
      (2 - 4 * (lam * tau_b) + (lam * tau_b) ^ 2) / (lam ^ 2 * (1 - lam * tau_b) ^ 5) := by
  have hden : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.symm
  have hden' : 1 - tau_b * lam ≠ 0 := by rwa [mul_comm]
  rw [peakAoIMVHessian_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hlam, hden, hden']; ring

private lemma quad_root_factor (r : ℝ) :
    2 - 4 * r + r ^ 2 = (2 - Real.sqrt 2 - r) * (2 + Real.sqrt 2 - r) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (2 - Real.sqrt 2 - r) * (2 + Real.sqrt 2 - r) =
      4 - Real.sqrt 2 ^ 2 - 4 * r + r ^ 2 by ring]

private lemma quad_form_nonneg {a b c : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * b - c ^ 2)
    (v₁ v₂ : ℝ) : 0 ≤ a * v₁ ^ 2 + 2 * c * v₁ * v₂ + b * v₂ ^ 2 := by
  have hid : a * v₁ ^ 2 + 2 * c * v₁ * v₂ + b * v₂ ^ 2 =
      ((a * v₁ + c * v₂) ^ 2 + (a * b - c ^ 2) * v₂ ^ 2) / a := by field_simp [ha.ne']; ring
  rw [hid]; exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))) ha.le

/-- Sharp quadratic-form positivity of `peakAoIMVHessian` for `λ τ_b ≤ 2 - √2`. -/
theorem peakAoIMV_hessian_psd_of_le {lam tau_b : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) (hle : lam * tau_b ≤ 2 - Real.sqrt 2) (v₁ v₂ : ℝ) :
    0 ≤ (peakAoIMVHessian lam tau_b) 0 0 * v₁ ^ 2 +
      2 * (peakAoIMVHessian lam tau_b) 0 1 * v₁ * v₂ +
      (peakAoIMVHessian lam tau_b) 1 1 * v₂ ^ 2 := by
  have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
  set a := (peakAoIMVHessian lam tau_b) 0 0; set c := (peakAoIMVHessian lam tau_b) 0 1
  set b := (peakAoIMVHessian lam tau_b) 1 1
  have ha : 0 < a := by
    dsimp [a, peakAoIMVHessian]
    have : 0 < 2 / lam ^ 3 := by positivity
    have : 0 ≤ tau_b ^ 3 / (1 - lam * tau_b) ^ 3 := by positivity
    linarith
  have hschur : a * b - c ^ 2 =
      (2 - 4 * (lam * tau_b) + (lam * tau_b) ^ 2) / (lam ^ 2 * (1 - lam * tau_b) ^ 5) := by
    have hdet := peakAoIMVHessian_det_eq hlam.ne' hrho.ne
    dsimp [a, c, b]; rw [← hdet, peakAoIMVHessian_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnum : 0 ≤ 2 - 4 * (lam * tau_b) + (lam * tau_b) ^ 2 := by
    rw [quad_root_factor]; exact mul_nonneg (sub_nonneg.mpr hle) (by linarith [Real.sqrt_nonneg 2])
  exact quad_form_nonneg ha (by
    rw [hschur]; exact div_nonneg hnum (mul_nonneg (sq_nonneg lam) (pow_nonneg h1.le 5))) v₁ v₂

/-- `peakAoIMVHessian` is positive semidefinite for `λ τ_b ≤ 2 - √2`. -/
theorem peakAoIMVHessian_posSemidef_of_le {lam tau_b : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) (hle : lam * tau_b ≤ 2 - Real.sqrt 2) :
    (peakAoIMVHessian lam tau_b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hq := peakAoIMV_hessian_psd_of_le hlam hτb hrho hle (v 0) (v 1)
    have heval : star v ⬝ᵥ ((peakAoIMVHessian lam tau_b).mulVec v) =
        (peakAoIMVHessian lam tau_b) 0 0 * v 0 ^ 2 +
          2 * (peakAoIMVHessian lam tau_b) 0 1 * v 0 * v 1 +
          (peakAoIMVHessian lam tau_b) 1 1 * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        peakAoIMVHessian_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    linarith

/-- Sharpness of Repair 1: whenever `2 - √2 < λ τ_b < 1`, `peakAoIMVHessian` is not PSD. -/
theorem peakAoIMVHessian_not_posSemidef_of_gt {lam tau_b : ℝ} (hlam : 0 < lam)
    (hrho : lam * tau_b < 1) (hgt : 2 - Real.sqrt 2 < lam * tau_b) :
    ¬ (peakAoIMVHessian lam tau_b).PosSemidef := by
  intro hpsd; have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
  have hnum : 2 - 4 * (lam * tau_b) + (lam * tau_b) ^ 2 < 0 := by
    rw [quad_root_factor]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hgt)
      (by linarith [Real.sqrt_nonneg 2])
  set a := (peakAoIMVHessian lam tau_b) 0 0; set c := (peakAoIMVHessian lam tau_b) 0 1
  set b := (peakAoIMVHessian lam tau_b) 1 1
  have hb : 0 < b := by dsimp [b, peakAoIMVHessian]; positivity
  have hdet : a * b - c ^ 2 < 0 := by
    have hdet' : (peakAoIMVHessian lam tau_b).det = a * b - c ^ 2 := by
      dsimp [a, c, b]; rw [peakAoIMVHessian_apply, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [← hdet', peakAoIMVHessian_det_eq hlam.ne' hrho.ne]
    exact div_neg_of_neg_of_pos hnum (mul_pos (sq_pos_of_pos hlam) (pow_pos h1 5))
  have hv := hpsd.dotProduct_mulVec_nonneg ![b, -c]
  have heval : star ![b, -c] ⬝ᵥ ((peakAoIMVHessian lam tau_b).mulVec ![b, -c]) =
      b * (a * b - c ^ 2) := by
    dsimp [a, c, b]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      peakAoIMVHessian_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hneg := mul_neg_of_pos_of_neg hb hdet; linarith

/-! #### Repair 2: Bounded-Box Quadratic-Shift DC Decomposition & Safe Stability Linearization -/

/-- Repaired convex component `peakAoIMV p.1 p.2.1 p.2.2 + (α / 2) * p.2.1^2`. -/
noncomputable def repairedF1MV (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  peakAoIMV p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2

/-- Unapplied definitional equality for `repairedF1MV`. -/
theorem repairedF1MV_def : repairedF1MV = fun α (p : ℝ × ℝ × ℝ) ↦
    peakAoIMV p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2 := by unfold repairedF1MV; rfl

/-- Pointwise evaluation of `repairedF1MV`. -/
@[simp, grind =]
theorem repairedF1MV_apply (α : ℝ) (p : ℝ × ℝ × ℝ) : repairedF1MV α p =
    peakAoIMV p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2 := by unfold repairedF1MV; rfl

/-- Repaired concave component `repairedF2MV α p := -(α / 2) * p.2.1^2`. -/
noncomputable def repairedF2MV (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := -(α / 2) * p.2.1 ^ 2

/-- Unapplied definitional equality for `repairedF2MV`. -/
theorem repairedF2MV_def : repairedF2MV = fun α (p : ℝ × ℝ × ℝ) ↦ -(α / 2) * p.2.1 ^ 2 := by
  unfold repairedF2MV; rfl

/-- Pointwise evaluation of `repairedF2MV`. -/
@[simp, grind =]
theorem repairedF2MV_apply (α : ℝ) (p : ℝ × ℝ × ℝ) :
    repairedF2MV α p = -(α / 2) * p.2.1 ^ 2 := by unfold repairedF2MV; rfl

/-- Exact DC identity `peakAoIMV = repairedF1MV α + repairedF2MV α`. -/
theorem peakAoIMV_eq_repaired_add (α : ℝ) (p : ℝ × ℝ × ℝ) :
    peakAoIMV p.1 p.2.1 p.2.2 = repairedF1MV α p + repairedF2MV α p := by
  rw [repairedF1MV_apply, repairedF2MV_apply]; ring

/-- `repairedF2MV α` is globally concave on `ℝ × ℝ × ℝ` whenever `0 ≤ α`. -/
theorem concaveOn_repairedF2MV {α : ℝ} (hα : 0 ≤ α) : ConcaveOn ℝ univ (repairedF2MV α) := by
  have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  refine (((hsq.comp_linearMap (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))).smul
    (by linarith : 0 ≤ α / 2)).neg).congr fun p _ ↦ ?_
  simp only [repairedF2MV_apply, Pi.neg_apply, Function.comp_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.fst_apply, smul_eq_mul]; ring

private lemma convexOn_of_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ}
    (hseg : ∀ x ∈ S, ∀ y ∈ S, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ f ((1 - t) • x + t • y))) :
    ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have ha' : a = 1 - b := by linarith
  simpa [ha', smul_eq_mul] using
    (hseg x hx y hy).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab

private lemma convexOn_Icc01_of_secondDeriv {φ ψ ψ' ψ'' : ℝ → ℝ}
    (heq : EqOn φ ψ (Icc 0 1)) (h1 : ∀ t ∈ Icc 0 1, HasDerivAt ψ (ψ' t) t)
    (h2 : ∀ t ∈ Icc 0 1, HasDerivAt ψ' (ψ'' t) t) (hnn : ∀ t ∈ Ioo 0 1, 0 ≤ ψ'' t) :
    ConvexOn ℝ (Icc 0 1) φ := by
  have hcont : ContinuousOn ψ (Icc 0 1) :=
    fun t ht ↦ (h1 t ht).continuousAt.continuousWithinAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := ψ') (f'' := ψ'') (convex_Icc 0 1)
    (hcont.congr heq) ?_ ?_ ?_
  · intro t ht; rw [interior_Icc] at ht
    have hev : φ =ᶠ[𝓝 t] ψ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun u hu ↦ heq ⟨hu.1.le, hu.2.le⟩)
    exact ((h1 t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq hev).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht; exact (h2 t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
  · intro t ht; rw [interior_Icc] at ht; exact hnn t ht

private lemma segment_mem_Icc {lo hi x y t : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : x + t * (y - x) ∈ Icc lo hi := by
  have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [show x + t * (y - x) = (1 - t) * x + t * y by ring]
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private lemma hasDerivAt_serviceLine (lam0 dlam tau0 dtau : ℝ) {t : ℝ}
    (hrho : (lam0 + t * dlam) * (tau0 + t * dtau) ≠ 1) :
    HasDerivAt
      (fun u : ℝ ↦ (tau0 + u * dtau) / 2 +
        (tau0 + u * dtau) / (2 * (1 - (lam0 + u * dlam) * (tau0 + u * dtau))))
      (dtau / 2 + (dtau + (tau0 + t * dtau) ^ 2 * dlam) /
        (2 * (1 - (lam0 + t * dlam) * (tau0 + t * dtau)) ^ 2)) t := by
  have h1 : 1 - (lam0 + t * dlam) * (tau0 + t * dtau) ≠ 0 := sub_ne_zero.mpr hrho.symm
  set L := lam0 + t * dlam; set T := tau0 + t * dtau; set u := 1 - L * T
  have hu : u ≠ 0 := h1
  have hlam := hasDerivAt_affine lam0 dlam t; have htau := hasDerivAt_affine tau0 dtau t
  have hden : HasDerivAt (fun s ↦ 2 * (1 - (lam0 + s * dlam) * (tau0 + s * dtau)))
      (-2 * (dlam * T + L * dtau)) t :=
    hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_const t 1).fun_sub
      (hlam.fun_mul htau))) (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_eq
    ((hasDerivAt_mulc (1 / 2) htau).fun_add (htau.fun_div hden (mul_ne_zero two_ne_zero h1)))
    (fun s ↦ by ring) ?_
  change dtau / 2 + (dtau + T ^ 2 * dlam) / (2 * u ^ 2) =
    dtau * (1 / 2) + (dtau * (2 * u) - T * (-2 * (dlam * T + L * dtau))) / (2 * u) ^ 2
  field_simp [hu]; dsimp only [u]; ring

private lemma hasDerivAt_serviceLine_deriv (lam0 dlam tau0 dtau : ℝ) {t : ℝ}
    (hrho : (lam0 + t * dlam) * (tau0 + t * dtau) ≠ 1) :
    HasDerivAt
      (fun s : ℝ ↦ dtau / 2 + (dtau + (tau0 + s * dtau) ^ 2 * dlam) /
        (2 * (1 - (lam0 + s * dlam) * (tau0 + s * dtau)) ^ 2))
      (((tau0 + t * dtau) ^ 3 * dlam ^ 2 + 2 * (tau0 + t * dtau) * dlam * dtau +
        (lam0 + t * dlam) * dtau ^ 2) / (1 - (lam0 + t * dlam) * (tau0 + t * dtau)) ^ 3) t := by
  have h1 : 1 - (lam0 + t * dlam) * (tau0 + t * dtau) ≠ 0 := sub_ne_zero.mpr hrho.symm
  set L := lam0 + t * dlam; set T := tau0 + t * dtau; set u := 1 - L * T
  have hu : u ≠ 0 := h1
  have hlam := hasDerivAt_affine lam0 dlam t; have htau := hasDerivAt_affine tau0 dtau t
  have hnum : HasDerivAt (fun s ↦ dtau + (tau0 + s * dtau) ^ 2 * dlam)
      (2 * T * dtau * dlam) t :=
    hasDerivAt_eq ((hasDerivAt_const t dtau).fun_add (hasDerivAt_mulc dlam
      (htau.fun_pow 2))) (fun _ ↦ rfl) (by ring)
  have hden : HasDerivAt (fun s ↦ 2 * (1 - (lam0 + s * dlam) * (tau0 + s * dtau)) ^ 2)
      (-4 * u * (dlam * T + L * dtau)) t :=
    hasDerivAt_eq (hasDerivAt_cmul 2
      (((hasDerivAt_const t 1).fun_sub (hlam.fun_mul htau)).fun_pow 2)) (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_eq ((hasDerivAt_const t (dtau / 2)).fun_add
      (hnum.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1)))) (fun _ ↦ rfl) ?_
  change (T ^ 3 * dlam ^ 2 + 2 * T * dlam * dtau + L * dtau ^ 2) / u ^ 3 =
    0 + ((2 * T * dtau * dlam) * (2 * u ^ 2) - (dtau + T ^ 2 * dlam) *
      (-4 * u * (dlam * T + L * dtau))) / (2 * u ^ 2) ^ 2
  field_simp [hu]; dsimp only [u]; ring

private lemma hasDerivAt_k_div_two_affine (K lam0 dlam t : ℝ) (hl : lam0 + t * dlam ≠ 0) :
    HasDerivAt (fun u ↦ K / (2 * (lam0 + u * dlam)))
      (-K * dlam / (2 * (lam0 + t * dlam) ^ 2)) t :=
  hasDerivAt_eq ((hasDerivAt_const t K).fun_div (hasDerivAt_cmul 2 (hasDerivAt_affine lam0 dlam t))
    (mul_ne_zero two_ne_zero hl)) (fun _ ↦ rfl) (by field_simp [hl]; ring)

private lemma hasDerivAt_k_div_two_affine_deriv (K lam0 dlam t : ℝ) (hl : lam0 + t * dlam ≠ 0) :
    HasDerivAt (fun u ↦ -K * dlam / (2 * (lam0 + u * dlam) ^ 2))
      (K * dlam ^ 2 / (lam0 + t * dlam) ^ 3) t := by
  set s := lam0 + t * dlam
  have hden : HasDerivAt (fun u ↦ 2 * (lam0 + u * dlam) ^ 2) (4 * s * dlam) t :=
    hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_affine lam0 dlam t).fun_pow 2))
      (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_eq ((hasDerivAt_const t (-K * dlam)).fun_div hden
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl))) (fun _ ↦ rfl) ?_
  change K * dlam ^ 2 / s ^ 3 =
    (0 * (2 * s ^ 2) - (-K * dlam) * (4 * s * dlam)) / (2 * s ^ 2) ^ 2
  have hs : s ≠ 0 := hl
  field_simp [hs]; ring

private lemma schur_shift_nonneg {K lam lamMax tau tauMax α : ℝ}
    (hK : 0 < K) (hlam_pos : 0 < lam) (hlam_hi : lam ≤ lamMax) (htau_nn : 0 ≤ tau)
    (htau_hi : tau ≤ tauMax) (hrho : lam * tau < 1) (hrhoMax : lamMax * tauMax < 1)
    (hmul : lam * tau ≤ lamMax * tauMax) (hα_nn : 0 ≤ α)
    (hbound : lamMax ^ 3 * tauMax ^ 2 ≤ K * α * (1 - lamMax * tauMax) ^ 6) :
    0 ≤ (K / lam ^ 3 + tau ^ 3 / (1 - lam * tau) ^ 3) * (lam / (1 - lam * tau) ^ 3 + α) -
      (tau / (1 - lam * tau) ^ 3) ^ 2 := by
  have h1 : 0 < 1 - lam * tau := sub_pos.mpr hrho
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlam_pos hlam_hi
  have h1_part : tau ^ 2 / (1 - lam * tau) ^ 6 ≤ tauMax ^ 2 / (1 - lamMax * tauMax) ^ 6 :=
    div_le_div₀ (sq_nonneg tauMax) (pow_le_pow_left₀ htau_nn htau_hi 2) (pow_pos h1Max 6)
      (pow_le_pow_left₀ h1Max.le (sub_le_sub_left hmul 1) 6)
  have h2_part : tauMax ^ 2 / (1 - lamMax * tauMax) ^ 6 ≤ K / lamMax ^ 3 * α := by
    rw [div_le_iff₀ (pow_pos h1Max 6), show K / lamMax ^ 3 * α * (1 - lamMax * tauMax) ^ 6 =
        (K * α * (1 - lamMax * tauMax) ^ 6) / lamMax ^ 3 by ring,
      le_div_iff₀ (pow_pos hlamMax_pos 3)]; linarith
  have h3_part : K / lamMax ^ 3 * α ≤ K / lam ^ 3 * α :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK.le (pow_pos hlam_pos 3)
      (pow_le_pow_left₀ hlam_pos.le hlam_hi 3)) hα_nn
  have hmain := h1_part.trans (h2_part.trans h3_part)
  have hexpand :
      (K / lam ^ 3 + tau ^ 3 / (1 - lam * tau) ^ 3) * (lam / (1 - lam * tau) ^ 3 + α) -
        (tau / (1 - lam * tau) ^ 3) ^ 2 =
      (K / lam ^ 3 * α - tau ^ 2 / (1 - lam * tau) ^ 6) +
        (K / lam ^ 3 * (lam / (1 - lam * tau) ^ 3) +
          tau ^ 3 / (1 - lam * tau) ^ 3 * (lam / (1 - lam * tau) ^ 3) +
          tau ^ 3 / (1 - lam * tau) ^ 3 * α) := by field_simp [h1.ne', hlam_pos.ne']; ring
  rw [hexpand]
  have hrem : 0 ≤ K / lam ^ 3 * (lam / (1 - lam * tau) ^ 3) +
      tau ^ 3 / (1 - lam * tau) ^ 3 * (lam / (1 - lam * tau) ^ 3) +
      tau ^ 3 / (1 - lam * tau) ^ 3 * α := by positivity
  linarith

private noncomputable def repairedCore2D (K α : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + p.1 * p.2 ^ 2 / (2 * (1 - p.1 * p.2)) + K / (2 * p.1) + (α / 2) * p.2 ^ 2

private lemma convexOn_repairedCore2D {K α lamMin lamMax tauMin tauMax : ℝ}
    (hK : 0 < K) (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin)
    (hrhoMax : lamMax * tauMax < 1)
    (hα : lamMax ^ 3 * tauMax ^ 2 ≤ K * α * (1 - lamMax * tauMax) ^ 6) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax) (repairedCore2D K α) := by
  have hS : Convex ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax) :=
    (convex_Icc lamMin lamMax).prod (convex_Icc tauMin tauMax)
  refine convexOn_of_segment hS fun x hx y hy ↦ ?_
  let dlam : ℝ := y.1 - x.1; let dtau : ℝ := y.2 - x.2
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1,
      (x.1 + t * dlam) ∈ Icc lamMin lamMax ∧ (x.2 + t * dtau) ∈ Icc tauMin tauMax ∧
        0 < x.1 + t * dlam ∧ (x.1 + t * dlam) * (x.2 + t * dtau) ≤ lamMax * tauMax ∧
        (x.1 + t * dlam) * (x.2 + t * dtau) < 1 := by
    intro t ht
    have hlt := segment_mem_Icc hx.1 hy.1 ht; have htt := segment_mem_Icc hx.2 hy.2 ht
    have hmul := mul_le_mul hlt.2 htt.2 (le_trans htauMin htt.1) (le_trans hlamMin.le hlam)
    exact ⟨hlt, htt, lt_of_lt_of_le hlamMin hlt.1, hmul, lt_of_le_of_lt hmul hrhoMax⟩
  let ψ : ℝ → ℝ := fun t ↦
    ((x.2 + t * dtau) / 2 +
      (x.2 + t * dtau) / (2 * (1 - (x.1 + t * dlam) * (x.2 + t * dtau)))) +
      K / (2 * (x.1 + t * dlam)) + (α / 2) * (x.2 + t * dtau) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    (dtau / 2 + (dtau + (x.2 + t * dtau) ^ 2 * dlam) /
      (2 * (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 2)) +
      (-K * dlam / (2 * (x.1 + t * dlam) ^ 2)) + α * (x.2 + t * dtau) * dtau
  let ψ'' : ℝ → ℝ := fun t ↦
    (K / (x.1 + t * dlam) ^ 3 +
      (x.2 + t * dtau) ^ 3 / (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 3) * dlam ^ 2 +
      2 * ((x.2 + t * dtau) / (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 3) * dlam * dtau +
      ((x.1 + t * dlam) / (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 3 + α) * dtau ^ 2
  refine convexOn_Icc01_of_secondDeriv (ψ := ψ) (ψ' := ψ') (ψ'' := ψ'') ?_ ?_ ?_ ?_
  · intro t ht
    have h1 : 1 - (x.1 + t * dlam) * (x.2 + t * dtau) ≠ 0 :=
      (sub_pos.mpr (hbox t ht).2.2.2.2).ne'
    have h1' : 1 - (x.2 + t * dtau) * (x.1 + t * dlam) ≠ 0 := by rwa [mul_comm]
    have hcoord : (1 - t) • x + t • y = (x.1 + t * dlam, x.2 + t * dtau) := by
      ext <;> simp [dlam, dtau, smul_eq_mul] <;> ring
    dsimp only [ψ]; rw [hcoord]; unfold repairedCore2D; field_simp [h1, h1']; ring
  · intro t ht
    have ⟨_, _, hlam_pos, _, hrho⟩ := hbox t ht
    have h1 := hasDerivAt_serviceLine x.1 dlam x.2 dtau hrho.ne
    have h2 := hasDerivAt_k_div_two_affine K x.1 dlam t hlam_pos.ne'
    have h3 := hasDerivAt_eq (hasDerivAt_cmul (α / 2) ((hasDerivAt_affine x.2 dtau t).fun_pow 2))
      (fun _ ↦ rfl) (by ring : α * (x.2 + t * dtau) * dtau =
        α / 2 * (↑2 * (x.2 + t * dtau) ^ (2 - 1) * dtau))
    exact (h1.fun_add h2).fun_add h3
  · intro t ht
    have ⟨_, _, hlam_pos, _, hrho⟩ := hbox t ht
    have h1 := hasDerivAt_serviceLine_deriv x.1 dlam x.2 dtau hrho.ne
    have h2 := hasDerivAt_k_div_two_affine_deriv K x.1 dlam t hlam_pos.ne'
    have h3 := hasDerivAt_eq
      (hasDerivAt_cmul α (hasDerivAt_mulc dtau (hasDerivAt_affine x.2 dtau t)))
      (fun _ ↦ rfl) (by ring : α * dtau ^ 2 = α * (dtau * dtau))
    exact hasDerivAt_eq ((h1.fun_add h2).fun_add h3)
      (fun _ ↦ by dsimp only [ψ']; ring) (by dsimp only [ψ'']; ring)
  · intro t ht
    have ⟨hlt, htt, hlam_pos, hmul, hrho⟩ := hbox t ⟨ht.1.le, ht.2.le⟩
    have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
    have hα_nn : 0 ≤ α := by
      have hm : 0 ≤ lamMax ^ 3 * tauMax ^ 2 :=
        mul_nonneg (pow_nonneg (le_trans hlamMin.le hlam) 3) (sq_nonneg tauMax)
      nlinarith [mul_pos hK (pow_pos h1Max 6)]
    have hdet := schur_shift_nonneg hK hlam_pos hlt.2 (le_trans htauMin htt.1) htt.2
      hrho hrhoMax hmul hα_nn hα
    have h1 : 0 < 1 - (x.1 + t * dlam) * (x.2 + t * dtau) := sub_pos.mpr hrho
    have ha : 0 < K / (x.1 + t * dlam) ^ 3 +
        (x.2 + t * dtau) ^ 3 / (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 3 := by
      have : 0 < K / (x.1 + t * dlam) ^ 3 := div_pos hK (pow_pos hlam_pos 3)
      have : 0 ≤ (x.2 + t * dtau) ^ 3 / (1 - (x.1 + t * dlam) * (x.2 + t * dtau)) ^ 3 :=
        div_nonneg (pow_nonneg (le_trans htauMin htt.1) 3) (pow_nonneg h1.le 3)
      linarith
    exact quad_form_nonneg ha hdet dlam dtau

private def proj12 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ⟨⟨fun p ↦ (p.1, p.2.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private lemma proj12_apply (p : ℝ × ℝ × ℝ) : proj12 p = (p.1, p.2.1) := by unfold proj12; rfl
private def proj13 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ⟨⟨fun p ↦ (p.1, p.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private lemma proj13_apply (p : ℝ × ℝ × ℝ) : proj13 p = (p.1, p.2.2) := by unfold proj13; rfl

/-- `repairedF1MV α` is convex on `[λ_min, λ_max] × [τ_min, τ_max] × ℝ`. -/
theorem convexOn_repairedF1MV {lamMin lamMax tauMin tauMax α : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin)
    (hrhoMax : lamMax * tauMax < 1)
    (hα : lamMax ^ 3 * tauMax ^ 2 / (2 * (1 - lamMax * tauMax) ^ 6) ≤ α) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ univ) (repairedF1MV α) := by
  have hS : Convex ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ (univ : Set ℝ)) :=
    (convex_Icc lamMin lamMax).prod ((convex_Icc tauMin tauMax).prod convex_univ)
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hbound : lamMax ^ 3 * tauMax ^ 2 ≤ 2 * α * (1 - lamMax * tauMax) ^ 6 := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * (1 - lamMax * tauMax) ^ 6)).mp hα; linarith
  have hcore := (convexOn_repairedCore2D (by norm_num : (0 : ℝ) < 2) hlamMin hlam htauMin
    hrhoMax hbound).comp_linearMap proj12
  have hsub : Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ (univ : Set ℝ) ⊆
      ⇑proj12 ⁻¹' (Icc lamMin lamMax ×ˢ Icc tauMin tauMax) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hlin := (((convexOn_id convex_univ).comp_linearMap
    ((1 / 2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)))).subset
    (subset_univ _) hS)
  refine ((hcore.subset hsub hS).add hlin).congr fun p hp ↦ ?_
  have hlam_pos : 0 < p.1 := lt_of_lt_of_le hlamMin hp.1.1
  simp only [repairedF1MV_apply, peakAoIMV_apply, Pi.add_apply, Function.comp_apply,
    proj12_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, id_eq,
    smul_eq_mul]
  unfold repairedCore2D; field_simp [hlam_pos.ne']; ring

/-- Repaired convex component `peakAoIST p.1 p.2.1 p.2.2 + (α / 2) p.2.1^2 + (β / 2) p.2.2^2`. -/
noncomputable def repairedF1ST (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  peakAoIST p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2 + (β / 2) * p.2.2 ^ 2

/-- Unapplied definitional equality for `repairedF1ST`. -/
theorem repairedF1ST_def : repairedF1ST = fun α β (p : ℝ × ℝ × ℝ) ↦
    peakAoIST p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2 + (β / 2) * p.2.2 ^ 2 := by
  unfold repairedF1ST; rfl

/-- Pointwise evaluation of `repairedF1ST`. -/
@[simp, grind =]
theorem repairedF1ST_apply (α β : ℝ) (p : ℝ × ℝ × ℝ) : repairedF1ST α β p =
    peakAoIST p.1 p.2.1 p.2.2 + (α / 2) * p.2.1 ^ 2 + (β / 2) * p.2.2 ^ 2 := by
  unfold repairedF1ST; rfl

/-- Repaired concave component `repairedF2ST α β p := -(α / 2) p.2.1^2 - (β / 2) p.2.2^2`. -/
noncomputable def repairedF2ST (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -(α / 2) * p.2.1 ^ 2 - (β / 2) * p.2.2 ^ 2

/-- Unapplied definitional equality for `repairedF2ST`. -/
theorem repairedF2ST_def : repairedF2ST = fun α β (p : ℝ × ℝ × ℝ) ↦
    -(α / 2) * p.2.1 ^ 2 - (β / 2) * p.2.2 ^ 2 := by unfold repairedF2ST; rfl

/-- Pointwise evaluation of `repairedF2ST`. -/
@[simp, grind =]
theorem repairedF2ST_apply (α β : ℝ) (p : ℝ × ℝ × ℝ) : repairedF2ST α β p =
    -(α / 2) * p.2.1 ^ 2 - (β / 2) * p.2.2 ^ 2 := by unfold repairedF2ST; rfl

/-- Exact DC identity `peakAoIST = repairedF1ST α β + repairedF2ST α β`. -/
theorem peakAoIST_eq_repaired_add (α β : ℝ) (p : ℝ × ℝ × ℝ) :
    peakAoIST p.1 p.2.1 p.2.2 = repairedF1ST α β p + repairedF2ST α β p := by
  rw [repairedF1ST_apply, repairedF2ST_apply]; ring

/-- `repairedF2ST α β` is globally concave on `ℝ × ℝ × ℝ` whenever `0 ≤ α` and `0 ≤ β`. -/
theorem concaveOn_repairedF2ST {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConcaveOn ℝ univ (repairedF2ST α β) := by
  have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  have hc1 := ((hsq.comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))).smul (by linarith : 0 ≤ α / 2)).neg
  have hc2 := ((hsq.comp_linearMap
    (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))).smul (by linarith : 0 ≤ β / 2)).neg
  refine (hc1.add hc2).congr fun p _ ↦ ?_
  simp only [repairedF2ST_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, smul_eq_mul]; ring

private noncomputable def stCoupling2D (K β : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 + q.2 - K) / (2 * q.1) + (β / 2) * q.2 ^ 2

private lemma convexOn_stCoupling2D {K β lamMin lamMax MMin MMax : ℝ}
    (hlamMin : 0 < lamMin) (hβ : 0 < β) (hK : K ≤ 1 + MMin - (4 * β * lamMin)⁻¹) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc MMin MMax) (stCoupling2D K β) := by
  have hS : Convex ℝ (Icc lamMin lamMax ×ˢ Icc MMin MMax) :=
    (convex_Icc lamMin lamMax).prod (convex_Icc MMin MMax)
  refine convexOn_of_segment hS fun x hx y hy ↦ ?_
  let dlam : ℝ := y.1 - x.1; let dM : ℝ := y.2 - x.2
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1,
      (x.1 + t * dlam) ∈ Icc lamMin lamMax ∧ (x.2 + t * dM) ∈ Icc MMin MMax ∧ 0 < x.1 + t * dlam :=
    fun t ht ↦ let hlt := segment_mem_Icc hx.1 hy.1 ht; ⟨hlt, segment_mem_Icc hx.2 hy.2 ht,
      lt_of_lt_of_le hlamMin hlt.1⟩
  let C : ℝ := (1 + x.2 - K) * dlam - dM * x.1
  let ψ : ℝ → ℝ := fun t ↦
    (1 + (x.2 + t * dM) - K) / (2 * (x.1 + t * dlam)) + (β / 2) * (x.2 + t * dM) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ -C / (2 * (x.1 + t * dlam) ^ 2) + β * (x.2 + t * dM) * dM
  let ψ'' : ℝ → ℝ := fun t ↦ C * dlam / (x.1 + t * dlam) ^ 3 + β * dM ^ 2
  refine convexOn_Icc01_of_secondDeriv (ψ := ψ) (ψ' := ψ') (ψ'' := ψ'') ?_ ?_ ?_ ?_
  · intro t _
    have hcoord : (1 - t) • x + t • y = (x.1 + t * dlam, x.2 + t * dM) := by
      ext <;> simp [dlam, dM, smul_eq_mul] <;> ring
    dsimp only [ψ]; rw [hcoord]; unfold stCoupling2D; rfl
  · intro t ht
    have ⟨_, _, hlam_pos⟩ := hbox t ht
    have hq : HasDerivAt (fun u ↦ (1 + (x.2 + u * dM) - K) / (2 * (x.1 + u * dlam)))
        (-C / (2 * (x.1 + t * dlam) ^ 2)) t :=
      hasDerivAt_eq ((hasDerivAt_affine (1 + x.2 - K) dM t).fun_div
        (hasDerivAt_cmul 2 (hasDerivAt_affine x.1 dlam t)) (mul_ne_zero two_ne_zero hlam_pos.ne'))
        (fun _ ↦ by ring) (by dsimp only [C]; field_simp [hlam_pos.ne']; ring)
    have hqb : HasDerivAt (fun u ↦ (β / 2) * (x.2 + u * dM) ^ 2)
        (β * (x.2 + t * dM) * dM) t :=
      hasDerivAt_eq (hasDerivAt_cmul (β / 2) ((hasDerivAt_affine x.2 dM t).fun_pow 2))
        (fun _ ↦ rfl) (by ring : β * (x.2 + t * dM) * dM =
          β / 2 * (↑2 * (x.2 + t * dM) ^ (2 - 1) * dM))
    exact hq.fun_add hqb
  · intro t ht
    have ⟨_, _, hlam_pos⟩ := hbox t ht
    have h1 : HasDerivAt (fun u ↦ -C / (2 * (x.1 + u * dlam) ^ 2))
        (C * dlam / (x.1 + t * dlam) ^ 3) t := by
      set s := x.1 + t * dlam; have hs : s ≠ 0 := hlam_pos.ne'
      refine hasDerivAt_eq ((hasDerivAt_const t (-C)).fun_div
        (hasDerivAt_eq (hasDerivAt_cmul 2 ((hasDerivAt_affine x.1 dlam t).fun_pow 2))
          (fun _ ↦ rfl) (by ring : 4 * s * dlam = 2 * (↑2 * s ^ (2 - 1) * dlam)))
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam_pos.ne'))) (fun _ ↦ rfl) ?_
      change C * dlam / s ^ 3 = (0 * (2 * s ^ 2) - (-C) * (4 * s * dlam)) / (2 * s ^ 2) ^ 2
      field_simp [hs]; ring
    have h2 : HasDerivAt (fun u ↦ β * (x.2 + u * dM) * dM) (β * dM ^ 2) t :=
      hasDerivAt_eq (hasDerivAt_cmul β (hasDerivAt_mulc dM (hasDerivAt_affine x.2 dM t)))
        (fun _ ↦ by ring) (by ring : β * dM ^ 2 = β * (dM * dM))
    exact h1.fun_add h2
  · intro t ht
    have ⟨hlt, hMt, hlam_pos⟩ := hbox t ⟨ht.1.le, ht.2.le⟩
    set lam : ℝ := x.1 + t * dlam; set M : ℝ := x.2 + t * dM
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hK_le : 0 ≤ 1 + M - K - (4 * β * lam)⁻¹ := by
      have hinv : (4 * β * lam)⁻¹ ≤ (4 * β * lamMin)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_left hlt.1 (by positivity))
      linarith [hMt.1]
    have hrearr : ψ'' t =
        β * (dM - dlam / (2 * β * lam ^ 2)) ^ 2 +
          ((1 + M - K - (4 * β * lam)⁻¹) / lam ^ 3) * dlam ^ 2 := by
      dsimp only [ψ'', C]
      rw [show x.1 + t * dlam = lam from rfl, show x.1 = lam - t * dlam by dsimp [lam]; ring,
        show x.2 = M - t * dM by dsimp [M]; ring]
      field_simp [hβ.ne', hlam_ne]; ring
    rw [hrearr]
    exact add_nonneg (by positivity)
      (mul_nonneg (div_nonneg hK_le (pow_nonneg hlam_pos.le 3)) (sq_nonneg _))

/-- General coupled-shift convexity of `repairedF1ST α β` on
`[λ_min, λ_max] × [τ_min, τ_max] × [M_min, M_max]`. -/
theorem convexOn_repairedF1ST_of_coupled {lamMin lamMax tauMin tauMax MMin MMax α β : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin)
    (hrhoMax : lamMax * tauMax < 1) (hβ : 0 < β) (hK : (4 * β * lamMin)⁻¹ < 1 + MMin)
    (hα : lamMax ^ 3 * tauMax ^ 2 ≤
      (1 + MMin - (4 * β * lamMin)⁻¹) * α * (1 - lamMax * tauMax) ^ 6) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax) (repairedF1ST α β) := by
  have hS : Convex ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax) :=
    (convex_Icc lamMin lamMax).prod ((convex_Icc tauMin tauMax).prod (convex_Icc MMin MMax))
  set K : ℝ := 1 + MMin - (4 * β * lamMin)⁻¹
  have hcore := (convexOn_repairedCore2D (sub_pos.mpr hK) hlamMin hlam htauMin hrhoMax
    hα).comp_linearMap proj12
  have hcoup := (convexOn_stCoupling2D (K := K) (lamMax := lamMax) (MMax := MMax)
    hlamMin hβ le_rfl).comp_linearMap proj13
  have hsub1 : Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax ⊆
      ⇑proj12 ⁻¹' (Icc lamMin lamMax ×ˢ Icc tauMin tauMax) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hsub2 : Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax ⊆
      ⇑proj13 ⁻¹' (Icc lamMin lamMax ×ˢ Icc MMin MMax) := fun _ hp ↦ ⟨hp.1, hp.2.2⟩
  refine ((hcore.subset hsub1 hS).add (hcoup.subset hsub2 hS)).congr fun p _ ↦ ?_
  simp only [repairedF1ST_apply, peakAoIST_apply, Pi.add_apply, Function.comp_apply,
    proj12_apply, proj13_apply]
  unfold repairedCore2D stCoupling2D; ring

/-- Convexity of `repairedF1ST α β` on `[λ_min, λ_max] × [τ_min, τ_max] × [M_min, M_max]`
when `1 ≤ M_min`, `α ≥ λ_max^3 τ_max^2 / (1 - λ_max τ_max)^6`, and `β ≥ (4 λ_min)⁻¹`. -/
theorem convexOn_repairedF1ST {lamMin lamMax tauMin tauMax MMin MMax α β : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin)
    (hrhoMax : lamMax * tauMax < 1) (hMMin : 1 ≤ MMin)
    (hα : lamMax ^ 3 * tauMax ^ 2 / (1 - lamMax * tauMax) ^ 6 ≤ α)
    (hβ : (4 * lamMin)⁻¹ ≤ β) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax) (repairedF1ST α β) := by
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin hlam
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hinv_le : (4 * β * lamMin)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have hm := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 4 * lamMin)
    rw [mul_inv_cancel₀ (by positivity : 4 * lamMin ≠ 0)] at hm
    linarith [show 4 * β * lamMin = 4 * lamMin * β by ring]
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα
  have h1 := (div_le_iff₀ (pow_pos h1Max 6)).mp hα
  have h2 := le_mul_of_one_le_left (mul_nonneg hα_nn (pow_nonneg h1Max.le 6))
    (by linarith : 1 ≤ 1 + MMin - (4 * β * lamMin)⁻¹)
  exact convexOn_repairedF1ST_of_coupled hlamMin hlam htauMin hrhoMax
    hβpos (by linarith) (by linarith)

/-- When `3 ≤ M_min`, halved `α` with `β ≥ (8 λ_min)⁻¹` suffices for convexity of `repairedF1ST`. -/
theorem convexOn_repairedF1ST_of_three_le {lamMin lamMax tauMin tauMax MMin MMax α β : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin)
    (hrhoMax : lamMax * tauMax < 1) (hMMin : 3 ≤ MMin)
    (hα : lamMax ^ 3 * tauMax ^ 2 / (2 * (1 - lamMax * tauMax) ^ 6) ≤ α)
    (hβ : (8 * lamMin)⁻¹ ≤ β) :
    ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax) (repairedF1ST α β) := by
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin hlam
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hinv_le : (4 * β * lamMin)⁻¹ ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 4 * lamMin)
    have heq : 4 * lamMin * (8 * lamMin)⁻¹ = 1 / 2 := by field_simp [hlamMin.ne']; norm_num
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith [show 4 * β * lamMin = 4 * lamMin * β by ring]
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα
  have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (1 - lamMax * tauMax) ^ 6)).mp hα
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 1 + MMin - (4 * β * lamMin)⁻¹)
    (mul_nonneg hα_nn (pow_nonneg h1Max.le 6))
  exact convexOn_repairedF1ST_of_coupled hlamMin hlam htauMin hrhoMax
    hβpos (by linarith) (by linarith)

/-- Counterexample showing `β = (8 λ_min)⁻¹` and halved `α` fail at `M_min = 1`. -/
theorem not_convexOn_repairedF1ST_eighth :
    let lamMin : ℝ := 1 / 2; let lamMax : ℝ := 1; let tauMin : ℝ := 0; let tauMax : ℝ := 1 / 4
    let MMin : ℝ := 1; let MMax : ℝ := 2
    let α : ℝ := lamMax ^ 3 * tauMax ^ 2 / (2 * (1 - lamMax * tauMax) ^ 6)
    let β : ℝ := (8 * lamMin)⁻¹
    ¬ ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax)
      (repairedF1ST α β) := by
  dsimp only; intro hconv
  have hp1 : (1 / 2, 1 / 4, (1 : ℝ)) ∈
      Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 4) ×ˢ Icc (1 : ℝ) 2 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp2 : (1 / 2 + 1 / 500, 1 / 4 - 1 / 1000, (1 + 8 / 500 : ℝ)) ∈
      Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 4) ×ˢ Icc (1 : ℝ) 2 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hle := hconv.2 hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 / 2, 1 / 4, (1 : ℝ)) +
      (1 / 2 : ℝ) • (1 / 2 + 1 / 500, 1 / 4 - 1 / 1000, (1 + 8 / 500 : ℝ)) =
      ((1 / 2 + 1 / 1000 : ℝ), (1 / 4 - 1 / 2000 : ℝ), (1 + 4 / 500 : ℝ)) by
    ext <;> norm_num] at hle
  simp only [repairedF1ST_apply, peakAoIST_apply, smul_eq_mul] at hle; norm_num at hle

/-- Safe quadratic-linearized inner approximation of `λ τ_b`. -/
noncomputable def safeStabilityLinearization (lam_k tau_k lam tau_b : ℝ) : ℝ :=
  ((lam + tau_b) ^ 2 - (lam_k - tau_k) ^ 2 -
    2 * (lam_k - tau_k) * ((lam - tau_b) - (lam_k - tau_k))) / 4

/-- Unapplied definitional equality for `safeStabilityLinearization`. -/
theorem safeStabilityLinearization_def :
    safeStabilityLinearization = fun lam_k tau_k lam tau_b ↦
      ((lam + tau_b) ^ 2 - (lam_k - tau_k) ^ 2 -
        2 * (lam_k - tau_k) * ((lam - tau_b) - (lam_k - tau_k))) / 4 := by
  unfold safeStabilityLinearization; rfl

/-- Pointwise evaluation of `safeStabilityLinearization`. -/
@[simp, grind =]
theorem safeStabilityLinearization_apply (lam_k tau_k lam tau_b : ℝ) :
    safeStabilityLinearization lam_k tau_k lam tau_b =
      ((lam + tau_b) ^ 2 - (lam_k - tau_k) ^ 2 -
        2 * (lam_k - tau_k) * ((lam - tau_b) - (lam_k - tau_k))) / 4 := by
  unfold safeStabilityLinearization; rfl

/-- `safeStabilityLinearization` globally majorizes `λ τ_b`. -/
theorem lam_mul_le_safeStabilityLinearization (lam_k tau_k lam tau_b : ℝ) :
    lam * tau_b ≤ safeStabilityLinearization lam_k tau_k lam tau_b := by
  have hdiff : safeStabilityLinearization lam_k tau_k lam tau_b - lam * tau_b =
      ((lam - tau_b) - (lam_k - tau_k)) ^ 2 / 4 := by
    rw [safeStabilityLinearization_apply]; ring
  have hsq : 0 ≤ ((lam - tau_b) - (lam_k - tau_k)) ^ 2 / 4 := by positivity
  linarith

/-- At `(λ_k, τ_k)`, `safeStabilityLinearization` equals `λ_k τ_k`. -/
theorem safeStabilityLinearization_self (lam_k tau_k : ℝ) :
    safeStabilityLinearization lam_k tau_k lam_k tau_k = lam_k * tau_k := by
  rw [safeStabilityLinearization_apply]; ring

/-- Any point satisfying the safe stability surrogate `< 1` strictly satisfies `λ τ_b < 1`. -/
theorem safeStabilityLinearization_implies_lt_one {lam_k tau_k lam tau_b : ℝ}
    (h : ((lam + tau_b) ^ 2 - (lam_k - tau_k) ^ 2 -
      2 * (lam_k - tau_k) * ((lam - tau_b) - (lam_k - tau_k))) / 4 < 1) :
    lam * tau_b < 1 := by
  rw [← safeStabilityLinearization_apply] at h
  exact lt_of_le_of_lt (lam_mul_le_safeStabilityLinearization lam_k tau_k lam tau_b) h

/-- `(λ, τ_b) ↦ safeStabilityLinearization lam_k tau_k lam tau_b` is globally convex on `ℝ × ℝ`. -/
theorem convexOn_safeStabilityLinearization (lam_k tau_k : ℝ) :
    ConvexOn ℝ univ (fun p : ℝ × ℝ ↦ safeStabilityLinearization lam_k tau_k p.1 p.2) := by
  have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  have hq := (hsq.comp_linearMap
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have haff := ((convexOn_id convex_univ).comp_linearMap
    ((-(lam_k - tau_k) / 2) • LinearMap.fst ℝ ℝ ℝ +
      ((lam_k - tau_k) / 2) • LinearMap.snd ℝ ℝ ℝ)).add_const ((lam_k - tau_k) ^ 2 / 4)
  refine (hq.add haff).congr fun p _ ↦ ?_
  simp only [safeStabilityLinearization_apply, Pi.add_apply, Function.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    id_eq, smul_eq_mul]; ring

/-! ### 5. Stable-Domain Lemma 4 Refutations and Non-Vacuity Witnesses -/

/-- **Refutation of Lemma 4**: `dcSplitF2MV` is not concave on the MV
stability domain `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 < 1}`. -/
theorem lemma4_dcSplitF2MV_not_concaveOn_stableDomain :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 < 1}
      (fun p : ℝ × ℝ ↦ dcSplitF2MV p.1 p.2) :=
  not_concaveOn_dcSplitF2MV ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Refutation of Lemma 4**: `dcSplitF2ST` is not concave on the ST
stability domain `{p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 * p.2.1 < 1 ∧ 1 ≤ p.2.2}`. -/
theorem lemma4_dcSplitF2ST_not_concaveOn_stableDomain :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 * p.2.1 < 1 ∧ 1 ≤ p.2.2}
      (fun p : ℝ × ℝ × ℝ ↦ dcSplitF2ST p.1 p.2.1 p.2.2) :=
  not_concaveOn_dcSplitF2ST ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Appendix B, Eq. (50)**: `-paperEq32Matrix lam tau_b` is not
everywhere positive semidefinite on `0 < lam`, `0 ≤ tau_b`, `lam * tau_b < 1`. -/
theorem appendixB_eq32_not_negSemidef :
    ¬ (∀ lam tau_b : ℝ, 0 < lam → 0 ≤ tau_b → lam * tau_b < 1 →
      (-paperEq32Matrix lam tau_b).PosSemidef) := fun h ↦
  not_posSemidef_neg_paperEq32Matrix (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1)
    (h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))

/-- **Appendix B, Eq. (50) (`AoI_EH_mMTC.tex:959`)**: The leading
`2 × 2` principal minor `D₂` of `paperEq32Matrix` can be strictly negative inside the stability
region, refuting the claim `D₂ ≥ 0`. -/
theorem appendixB_eq32_leading_minor2_neg_witness :
    ∃ lam tau_b : ℝ, 0 < lam ∧ 0 < tau_b ∧ lam * tau_b < 1 ∧
      ((paperEq32Matrix lam tau_b).submatrix Fin.castSucc Fin.castSucc).det < 0 := by
  refine ⟨3 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [paperEq32Matrix_submatrix_eq_peakAoIMVHessian (by norm_num),
    peakAoIMVHessian_det_eq (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity witness showing both the MV (`0 ≤ τ_s`) and ST (`1 ≤ M`) TDMA stability
domains are nonempty. -/
theorem tdma_stable_domain_nonvacuous :
    ({p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 * p.2.1 < 1 ∧ 0 ≤ p.2.2}).Nonempty ∧
      ({p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 * p.2.1 < 1 ∧ 1 ≤ p.2.2}).Nonempty :=
  ⟨⟨(1 / 2, 1 / 2, 0), by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨(1 / 2, 1 / 2, 1), by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end

end Papers.arxiv_2112_12326
