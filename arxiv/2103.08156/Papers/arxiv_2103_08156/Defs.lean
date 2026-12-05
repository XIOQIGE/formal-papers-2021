/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.LightCone1D

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Definitions and PDE Preliminaries for 1D Semilinear Wave Equations with Spatial Weights

Core definitions, classical and mild solution predicates, mild-to-classical equivalence, finite
propagation speed, 1D conditional Huygens vanishing, non-vacuity witnesses, and characteristic
spacetime domains for the 1D semilinear wave Cauchy problem
`(∂_t² - ∂_x²) u(t, x) = |u(t, x)| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` on `[0, T) × ℝ` with
compactly supported initial data `(ε * f, ε * g)` (`p > 1`, `a ∈ ℝ`, `ε > 0`).

## Main declarations

* `Papers.arxiv_2103_08156.spatialWeight`, `Papers.arxiv_2103_08156.weightedWaveRHS`,
  `Papers.arxiv_2103_08156.duhamelWeightOp`.
* `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol`,
  `Papers.arxiv_2103_08156.IsWeightedWaveIntegralSol`,
  `Papers.arxiv_2103_08156.isWeightedWaveClassicalSol_iff_integralSol`,
  `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.eq_zero_of_lt_abs`.
* `Papers.arxiv_2103_08156.dAlembert_eq_zero_of_huygens`,
  `Papers.arxiv_2103_08156.support_dAlembert_subset_huygens`,
  `Papers.arxiv_2103_08156.closure_support_dAlembert_subset_huygens`.
* `Papers.arxiv_2103_08156.interiorDomain`, `Papers.arxiv_2103_08156.exteriorDomain`,
  `Papers.arxiv_2103_08156.originDomain`, `Papers.arxiv_2103_08156.upperInteriorDomain`,
  `Papers.arxiv_2103_08156.boundedInteriorDomain`,
  `Papers.arxiv_2103_08156.mem_domains_of_abs_le_add`.

## Source correspondence

* `main.tex`:
  - Section 1 (``): `spatialWeight`, `weightedWaveRHS`.
  - Section 2 (``, ``, ``,
    ``, ``, ``,
    ``, ``, ``, ``,
    ``): `duhamelWeightOp`, `IsWeightedWaveClassicalSol`,
    `IsWeightedWaveIntegralSol`, `isWeightedWaveClassicalSol_iff_integralSol`,
    `IsWeightedWaveClassicalSol.eq_zero_of_lt_abs`, `dAlembert_eq_zero_of_huygens`,
    `support_dAlembert_subset_huygens`, `closure_support_dAlembert_subset_huygens`,
    `interiorDomain`, `exteriorDomain`, `originDomain`, `mem_domains_of_abs_le_add`.
  - Section 3 (``): `one_add_abs_div_sqrt_two_le`,
    `sqrt_one_add_sq_le_one_add_abs`, `spatialWeight_le_rpow_one_add_abs`,
    `rpow_one_add_abs_le_spatialWeight`, `duhamelWeightOp_eq_nullIntegral`.
  - Section 4 (``, ``): `upperInteriorDomain`, `boundedInteriorDomain`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Section 1: Spatial weight and semilinear wave forcing -/

/-- The spatial weight `((1 + x ^ 2) ^ ((1 + a) / 2))⁻¹` in the weighted 1D wave equation. -/
def spatialWeight (a x : ℝ) : ℝ := ((1 + x ^ 2) ^ ((1 + a) / 2))⁻¹

theorem spatialWeight_def (a x : ℝ) :
    spatialWeight a x = ((1 + x ^ 2) ^ ((1 + a) / 2))⁻¹ := by rfl
@[simp, grind =] theorem spatialWeight_zero (a : ℝ) : spatialWeight a 0 = 1 := by
  simp [spatialWeight_def]
@[simp] theorem spatialWeight_neg (a x : ℝ) : spatialWeight a (-x) = spatialWeight a x := by
  simp [spatialWeight_def]

/-- Strict positivity of `spatialWeight a x` for all `a, x : ℝ`. -/
theorem spatialWeight_pos (a x : ℝ) : 0 < spatialWeight a x := by
  rw [spatialWeight_def]; exact inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

/-- Nonnegativity of `spatialWeight a x` for all `a, x : ℝ`. -/
theorem spatialWeight_nonneg (a x : ℝ) : 0 ≤ spatialWeight a x := (spatialWeight_pos a x).le

/-- Smoothness (`C^∞`) of the spatial weight `x ↦ spatialWeight a x` on `ℝ`. -/
theorem contDiff_spatialWeight (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (spatialWeight a) :=
  ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun _ ↦ by positivity).inv fun _ ↦
    (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Lower comparison `(1 + |y|) / √2 ≤ √(1 + y ^ 2)` for all `y : ℝ`. -/
theorem one_add_abs_div_sqrt_two_le (y : ℝ) :
    (1 + |y|) / Real.sqrt 2 ≤ Real.sqrt (1 + y ^ 2) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 - |y|), sq_abs y])

/-- Upper comparison `√(1 + y ^ 2) ≤ 1 + |y|` for all `y : ℝ`. -/
theorem sqrt_one_add_sq_le_one_add_abs (y : ℝ) : Real.sqrt (1 + y ^ 2) ≤ 1 + |y| :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg y, sq_abs y]⟩

private lemma spatialWeight_eq_sqrt_rpow_neg (a x : ℝ) :
    spatialWeight a x = (Real.sqrt (1 + x ^ 2)) ^ (-(1 + a)) := by
  rw [spatialWeight_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1; ring

/-- All-`a` upper bound comparing `spatialWeight a x` with `(1 + |x|) ^ (1 + a)`. -/
theorem spatialWeight_le_rpow_one_add_abs (a x : ℝ) :
    spatialWeight a x ≤ (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (1 + |x|) ^ (1 + a) := by
  have h1x : 0 < 1 + |x| := by positivity
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rcases le_or_gt 0 (1 + a) with ha | ha
  · rw [max_eq_right ha, spatialWeight_eq_sqrt_rpow_neg, Real.rpow_neg hsq.le]
    have hrpow : ((1 + |x|) / Real.sqrt 2) ^ (1 + a) ≤ (Real.sqrt (1 + x ^ 2)) ^ (1 + a) :=
      Real.rpow_le_rpow (by positivity) (one_add_abs_div_sqrt_two_le x) ha
    rw [Real.div_rpow h1x.le hs2.le] at hrpow
    simpa [inv_div] using inv_anti₀ (by positivity) hrpow
  · rw [max_eq_left ha.le, Real.rpow_zero, one_div, ← Real.rpow_neg h1x.le,
      spatialWeight_eq_sqrt_rpow_neg]
    exact Real.rpow_le_rpow hsq.le (sqrt_one_add_sq_le_one_add_abs x) (by linarith)

/-- All-`a` lower bound comparing `spatialWeight a x` with `(1 + |x|) ^ (1 + a)`. -/
theorem rpow_one_add_abs_le_spatialWeight (a x : ℝ) :
    ((Real.sqrt 2)⁻¹) ^ max (0 : ℝ) (-(1 + a)) / (1 + |x|) ^ (1 + a) ≤ spatialWeight a x := by
  have h1x : 0 < 1 + |x| := by positivity
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases le_or_gt 0 (1 + a) with ha | ha
  · rw [max_eq_left (by linarith), Real.rpow_zero, one_div, spatialWeight_eq_sqrt_rpow_neg,
      Real.rpow_neg hsq.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hsq _)
      (Real.rpow_le_rpow hsq.le (sqrt_one_add_sq_le_one_add_abs x) ha)
  · have hna : 0 ≤ -(1 + a) := by linarith
    rw [max_eq_right hna, div_eq_mul_inv, ← Real.rpow_neg h1x.le,
      ← Real.mul_rpow (by positivity) h1x.le, spatialWeight_eq_sqrt_rpow_neg]
    exact Real.rpow_le_rpow (by positivity)
      (by simpa [div_eq_inv_mul] using one_add_abs_div_sqrt_two_le x) hna

/-- The spatially weighted power nonlinearity `|z| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)`. -/
def weightedWaveRHS (p a x z : ℝ) : ℝ := |z| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)

theorem weightedWaveRHS_def (p a x z : ℝ) :
    weightedWaveRHS p a x z = |z| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2) := by rfl
/-- Product factorization `weightedWaveRHS p a x z = |z| ^ p * spatialWeight a x`. -/
theorem weightedWaveRHS_eq_mul_spatialWeight (p a x z : ℝ) :
    weightedWaveRHS p a x z = |z| ^ p * spatialWeight a x := by
  rw [weightedWaveRHS_def, spatialWeight_def, div_eq_mul_inv]
@[simp, grind =] theorem weightedWaveRHS_zero_right {p : ℝ} (hp : 0 < p) (a x : ℝ) :
    weightedWaveRHS p a x 0 = 0 := by
  rw [weightedWaveRHS_def, abs_zero, Real.zero_rpow hp.ne', zero_div]
@[simp] theorem weightedWaveRHS_neg_left (p a x z : ℝ) :
    weightedWaveRHS p a (-x) z = weightedWaveRHS p a x z := by simp [weightedWaveRHS_def]
@[simp] theorem weightedWaveRHS_neg_right (p a x z : ℝ) :
    weightedWaveRHS p a x (-z) = weightedWaveRHS p a x z := by simp [weightedWaveRHS_def]

/-- Nonnegativity of `weightedWaveRHS p a x z` for all `p, a, x, z : ℝ`. -/
theorem weightedWaveRHS_nonneg (p a x z : ℝ) : 0 ≤ weightedWaveRHS p a x z := by
  rw [weightedWaveRHS_eq_mul_spatialWeight]
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg z) p) (spatialWeight_nonneg a x)

/-- Joint `C¹` regularity of `(x, z) ↦ weightedWaveRHS p a x z` on `ℝ × ℝ` whenever `1 < p`. -/
theorem contDiff_one_weightedWaveRHS {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (weightedWaveRHS p a)) := by
  have heq : Function.uncurry (weightedWaveRHS p a) =
      fun q : ℝ × ℝ ↦ ‖q.2‖ ^ p * spatialWeight a q.1 := by
    ext ⟨x, z⟩; simp [weightedWaveRHS_eq_mul_spatialWeight, Real.norm_eq_abs]
  rw [heq]
  exact ((contDiff_norm_rpow (E := ℝ) hp).comp contDiff_snd).mul
    (((contDiff_spatialWeight a).of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst)

/-! ### Section 2: Free wave helpers and weighted Duhamel operator `L_a` -/

/-- Linearity of `TauCeti.PDE.dAlembert` under simultaneous scaling of initial data by `ε : ℝ`. -/
theorem dAlembert_smul_data (ε : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :
    TauCeti.PDE.dAlembert (fun y ↦ ε * f y) (fun y ↦ ε * g y) t x =
      ε * TauCeti.PDE.dAlembert f g t x := by
  rw [TauCeti.PDE.dAlembert_def, TauCeti.PDE.dAlembert_def, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]; ring

/-- Spatial reflection symmetry of `TauCeti.PDE.dAlembert`. -/
theorem dAlembert_neg_space (f g : ℝ → ℝ) (t x : ℝ) :
    TauCeti.PDE.dAlembert (fun y ↦ f (-y)) (fun y ↦ g (-y)) t x =
      TauCeti.PDE.dAlembert f g t (-x) := by
  rw [TauCeti.PDE.dAlembert_def, TauCeti.PDE.dAlembert_def, intervalIntegral.integral_comp_neg]
  rw [show -(x + t) = -x - t by ring, show -(x - t) = -x + t by ring, add_comm (f (-x - t))]

private lemma apply_eq_zero_of_tsupport_subset_Icc {h : ℝ → ℝ} {R y : ℝ}
    (hsupp : tsupport h ⊆ Icc (-R) R) (hy : R < |y|) : h y = 0 := by
  by_contra hne
  have hmem : y ∈ Icc (-R) R := hsupp (subset_tsupport h hne)
  rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hmem.1, hmem.2]

/-- Uniform spacetime bound on `TauCeti.PDE.dAlembert f g t x` for `t ≥ 0` when `f, g` are
continuous and compactly supported in `[-R, R]`. -/
theorem exists_pos_abs_dAlembert_le {R : ℝ} {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x : ℝ, |TauCeti.PDE.dAlembert f g t x| ≤ C := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  have hf_le : ∀ y : ℝ, |f y| ≤ max Mf 0 := fun y ↦ by
    by_cases hy : y ∈ Icc (-R) R
    · exact (Real.norm_eq_abs (f y) ▸ hMf y hy).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have habs : R < |y| := hy.elim
        (fun hlt ↦ lt_of_lt_of_le (by linarith) (neg_le_abs y))
        (fun hgt ↦ lt_of_lt_of_le hgt (le_abs_self y))
      rw [apply_eq_zero_of_tsupport_subset_Icc hf_supp habs, abs_zero]; exact le_max_right _ _
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport g).trans hg_supp))
  let C : ℝ := max Mf 0 + (2 : ℝ)⁻¹ * (∫ y : ℝ, ‖g y‖) + 1
  have hC_pos : 0 < C := by
    have hint_nn : 0 ≤ ∫ y : ℝ, ‖g y‖ := integral_nonneg fun _ ↦ norm_nonneg _
    linarith [le_max_right Mf 0, show C = max Mf 0 + (2 : ℝ)⁻¹ * (∫ y : ℝ, ‖g y‖) + 1 from rfl]
  refine ⟨C, hC_pos, fun t ht x ↦ ?_⟩
  have hint_le : |∫ y in (x - t)..(x + t), g y| ≤ ∫ y : ℝ, ‖g y‖ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  rw [TauCeti.PDE.dAlembert_def, smul_eq_mul, smul_eq_mul]
  calc |(2 : ℝ)⁻¹ * (f (x + t) + f (x - t)) + (2 : ℝ)⁻¹ * ∫ y in (x - t)..(x + t), g y|
      ≤ (2 : ℝ)⁻¹ * (|f (x + t)| + |f (x - t)|) +
          (2 : ℝ)⁻¹ * |∫ y in (x - t)..(x + t), g y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
        gcongr; exact abs_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (max Mf 0 + max Mf 0) + (2 : ℝ)⁻¹ * ∫ y : ℝ, ‖g y‖ := by
        gcongr
        · exact hf_le (x + t)
        · exact hf_le (x - t)
    _ ≤ C := by linarith [show C = max Mf 0 + (2 : ℝ)⁻¹ * (∫ y : ℝ, ‖g y‖) + 1 from rfl]

/-- The weighted 1D retarded Duhamel operator `L_a(v)(t, x)` integrating
`v(s, y) / (1 + y ^ 2) ^ ((1 + a) / 2)` over the backward light-cone of `(t, x)`. -/
def duhamelWeightOp (a : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  PDE.waveDuhamel1D (fun s y ↦ v s y / (1 + y ^ 2) ^ ((1 + a) / 2)) t x

theorem duhamelWeightOp_def (a : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelWeightOp a v t x =
      PDE.waveDuhamel1D (fun s y ↦ v s y / (1 + y ^ 2) ^ ((1 + a) / 2)) t x := by rfl

/-- Explicit iterated interval-integral representation of `duhamelWeightOp`. -/
theorem duhamelWeightOp_eq_integral (a : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelWeightOp a v t x = (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..t,
      ∫ y in (x - (t - s))..(x + (t - s)), v s y / (1 + y ^ 2) ^ ((1 + a) / 2) := by
  rw [duhamelWeightOp_def, PDE.waveDuhamel1D_def, smul_eq_mul]

@[simp, grind =] theorem duhamelWeightOp_zero_left (a : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelWeightOp a v 0 x = 0 := by rw [duhamelWeightOp_def, PDE.waveDuhamel1D_zero_left]
@[simp, grind =] theorem duhamelWeightOp_zero_forcing (a t x : ℝ) :
    duhamelWeightOp a 0 t x = 0 := by simp [duhamelWeightOp_def]
@[simp, grind =] theorem duhamelWeightOp_fun_zero (a t x : ℝ) :
    duhamelWeightOp a (fun _ _ ↦ 0) t x = 0 := by simp [duhamelWeightOp_def]

/-- Backward light-cone congruence for `duhamelWeightOp`. -/
theorem duhamelWeightOp_congr {a : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∀ y ∈ uIcc (x - (t - s)) (x + (t - s)), v₁ s y = v₂ s y) :
    duhamelWeightOp a v₁ t x = duhamelWeightOp a v₂ t x :=
  PDE.waveDuhamel1D_congr fun s hs y hy ↦ by rw [h s hs y hy]

@[simp] theorem duhamelWeightOp_neg (a : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelWeightOp a (-v) t x = -duhamelWeightOp a v t x := by
  rw [duhamelWeightOp_def, duhamelWeightOp_def, ← PDE.waveDuhamel1D_neg]
  congr 1; ext s y; simp [neg_div]

/-- Homogeneity of `duhamelWeightOp` under scalar multiplication. -/
theorem duhamelWeightOp_smul (a c : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelWeightOp a (fun s y ↦ c * v s y) t x = c * duhamelWeightOp a v t x := by
  rw [duhamelWeightOp_def, duhamelWeightOp_def, ← smul_eq_mul, ← PDE.waveDuhamel1D_smul]
  congr 1; ext s y; simp [mul_div_assoc]

private lemma continuousOn_div_weight {a : ℝ} {v : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hv : ContinuousOn (Function.uncurry v) S) :
    ContinuousOn (Function.uncurry fun s y ↦ v s y / (1 + y ^ 2) ^ ((1 + a) / 2)) S := by
  have heq : (Function.uncurry fun s y ↦ v s y / (1 + y ^ 2) ^ ((1 + a) / 2)) =
      fun q : ℝ × ℝ ↦ v q.1 q.2 * spatialWeight a q.2 := by
    ext ⟨s, y⟩; simp [spatialWeight_def, div_eq_mul_inv]
  rw [heq]; exact hv.mul (((contDiff_spatialWeight a).continuous.comp continuous_snd).continuousOn)

/-- Additivity of `duhamelWeightOp` for forcings continuous on the backward cone rectangle. -/
theorem duhamelWeightOp_add {a : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|))) :
    duhamelWeightOp a (v₁ + v₂) t x = duhamelWeightOp a v₁ t x + duhamelWeightOp a v₂ t x := by
  rw [duhamelWeightOp_def, duhamelWeightOp_def, duhamelWeightOp_def,
    ← PDE.waveDuhamel1D_add (continuousOn_div_weight hv₁) (continuousOn_div_weight hv₂)]
  congr 1; ext s y; simp [add_div]

/-- Linearity of `duhamelWeightOp` under subtraction of continuous forcings. -/
theorem duhamelWeightOp_sub {a : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|))) :
    duhamelWeightOp a (v₁ - v₂) t x = duhamelWeightOp a v₁ t x - duhamelWeightOp a v₂ t x := by
  have hneg : ContinuousOn (Function.uncurry (-v₂)) (uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|)) :=
    hv₂.neg
  rw [sub_eq_add_neg, duhamelWeightOp_add hv₁ hneg, duhamelWeightOp_neg, ← sub_eq_add_neg]

/-- Spatial reflection symmetry of `duhamelWeightOp`. -/
theorem duhamelWeightOp_neg_space (a : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelWeightOp a (fun s y ↦ v s (-y)) t x = duhamelWeightOp a v t (-x) := by
  rw [duhamelWeightOp_def, duhamelWeightOp_def, ← PDE.waveDuhamel1D_neg_space]
  congr 1; ext s y; simp

/-- Nonnegative backward-cone forcing yields `0 ≤ duhamelWeightOp a v t x` (`t ≥ 0`). -/
theorem duhamelWeightOp_nonneg {a : ℝ} {v : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - (t - s)) (x + (t - s)), 0 ≤ v s y) :
    0 ≤ duhamelWeightOp a v t x :=
  PDE.waveDuhamel1D_nonneg ht fun s hs y hy ↦ div_nonneg (hv s hs y hy) (by positivity)

/-- Pointwise monotonicity of `duhamelWeightOp` on the backward light-cone for `t ≥ 0`. -/
theorem duhamelWeightOp_mono {a : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv₁ : ContinuousOn (Function.uncurry v₁) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hle : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (x - (t - s)) (x + (t - s)), v₁ s y ≤ v₂ s y) :
    duhamelWeightOp a v₁ t x ≤ duhamelWeightOp a v₂ t x :=
  PDE.waveDuhamel1D_mono ht (continuousOn_div_weight hv₁) (continuousOn_div_weight hv₂)
    fun s hs y hy ↦ div_le_div_of_nonneg_right (hle s hs y hy) (by positivity)

/-- Triangle inequality `|duhamelWeightOp a v t x| ≤ duhamelWeightOp a (|v|) t x` for `t ≥ 0`. -/
theorem abs_duhamelWeightOp_le_duhamelWeightOp_abs {a : ℝ} {v : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ Icc (x - t) (x + t))) :
    |duhamelWeightOp a v t x| ≤ duhamelWeightOp a (fun s y ↦ |v s y|) t x := by
  refine abs_le.mpr ⟨?_, duhamelWeightOp_mono ht hv hv.abs fun s _ y _ ↦ le_abs_self (v s y)⟩
  have hneg : ContinuousOn (Function.uncurry (-(fun s y ↦ |v s y|)))
      (Icc 0 t ×ˢ Icc (x - t) (x + t)) := hv.abs.neg
  rw [← duhamelWeightOp_neg]
  exact duhamelWeightOp_mono ht hneg hv fun s _ y _ ↦ neg_abs_le (v s y)

/-- Forward light-cone support propagation for `duhamelWeightOp`. -/
theorem duhamelWeightOp_eq_zero_of_lt_abs {a : ℝ} {v : ℝ → ℝ → ℝ} {t x R : ℝ} (ht : 0 ≤ t)
    (hx : t + R < |x|) (hsupp : ∀ s ∈ Icc 0 t, ∀ y, s + R < |y| → v s y = 0) :
    duhamelWeightOp a v t x = 0 :=
  PDE.waveDuhamel1D_eq_zero_of_lt_abs ht hx fun s hs y hy ↦ by
    rw [hsupp s hs y hy, zero_div]

/-- Joint continuity of `duhamelWeightOp a v` on `[0, T] × ℝ` (`0 ≤ T`) for continuous `v`. -/
theorem continuousOn_duhamelWeightOp {a T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (duhamelWeightOp a v)) (Icc 0 T ×ˢ univ) := by
  let vExt : ℝ → ℝ → ℝ := fun s y ↦ v (min (max s 0) T) y / (1 + y ^ 2) ^ ((1 + a) / 2)
  have hv_cl : Continuous (Function.uncurry fun s y ↦ v (min (max s 0) T) y) :=
    continuousOn_univ.mp <| hv.comp
      (((continuous_fst.max continuous_const).min continuous_const).prodMk
        continuous_snd).continuousOn
      fun _ _ ↦ ⟨⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩, mem_univ _⟩
  have hvExt : Continuous (Function.uncurry vExt) :=
    continuousOn_univ.mp (continuousOn_div_weight hv_cl.continuousOn)
  refine (PDE.contDiff_one_waveDuhamel1D hvExt).continuous.continuousOn.congr ?_
  rintro ⟨t, x⟩ hp
  refine PDE.waveDuhamel1D_congr fun s hs y _ ↦ ?_
  rw [uIcc_of_le hp.1.1] at hs; dsimp [vExt]
  rw [max_eq_left hs.1, min_eq_left (hs.2.trans hp.1.2)]

/-- Null-coordinate representation of `duhamelWeightOp` (`α = s + y`, `β = s - y`) for `t ≥ 0`. -/
theorem duhamelWeightOp_eq_nullIntegral {a : ℝ} {v : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ univ)) :
    duhamelWeightOp a v t x = (4 : ℝ)⁻¹ * ∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x),
      v ((α + β) / 2) ((α - β) / 2) / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2) := by
  rw [duhamelWeightOp_def, PDE.waveDuhamel1D_eq_nullIntegral ht x
    (continuousOn_div_weight hv), smul_eq_mul]

/-! ### Section 3: Classical and mild solution predicates and preliminary PDE theorems -/

/-- Classical `C²` solution on `[0, T) × ℝ` (`0 < T`) of the 1D weighted semilinear wave Cauchy
problem `(∂_t² - ∂_x²) u = |u| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` with data `(ε * f, ε * g)`. -/
def IsWeightedWaveClassicalSol (p a ε : ℝ) (f g : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
    (∀ x : ℝ, u 0 x = ε * f x) ∧
    (∀ x : ℝ, derivWithin (fun s ↦ u s x) (Set.Ico 0 T) 0 = ε * g x) ∧
    ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
      derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Set.Ico 0 T) s) (Set.Ico 0 T) t -
          deriv (deriv (u t)) x = |u t x| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)

theorem isWeightedWaveClassicalSol_def (p a ε : ℝ) (f g : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsWeightedWaveClassicalSol p a ε f g T u =
      (0 < T ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = ε * f x) ∧
        (∀ x : ℝ, derivWithin (fun s ↦ u s x) (Set.Ico 0 T) 0 = ε * g x) ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
          derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Set.Ico 0 T) s) (Set.Ico 0 T) t -
              deriv (deriv (u t)) x = |u t x| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)) := by rfl

@[simp, grind =]
theorem isWeightedWaveClassicalSol_iff {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeightedWaveClassicalSol p a ε f g T u ↔
      0 < T ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = ε * f x) ∧
        (∀ x : ℝ, derivWithin (fun s ↦ u s x) (Set.Ico 0 T) 0 = ε * g x) ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
          derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Set.Ico 0 T) s) (Set.Ico 0 T) t -
              deriv (deriv (u t)) x = |u t x| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2) := Iff.rfl

/-- Continuous integral (mild) solution on `[0, T) × ℝ` (`0 < T`) of
`u = ε * dAlembert f g + duhamelWeightOp a (|u| ^ p)`. -/
def IsWeightedWaveIntegralSol (p a ε : ℝ) (f g : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
      u t x = ε * TauCeti.PDE.dAlembert f g t x + duhamelWeightOp a (fun s y ↦ |u s y| ^ p) t x

theorem isWeightedWaveIntegralSol_def (p a ε : ℝ) (f g : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsWeightedWaveIntegralSol p a ε f g T u =
      (0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
          u t x = ε * TauCeti.PDE.dAlembert f g t x +
            duhamelWeightOp a (fun s y ↦ |u s y| ^ p) t x) := by rfl

@[simp, grind =]
theorem isWeightedWaveIntegralSol_iff {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeightedWaveIntegralSol p a ε f g T u ↔
      0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x : ℝ,
          u t x = ε * TauCeti.PDE.dAlembert f g t x +
            duhamelWeightOp a (fun s y ↦ |u s y| ^ p) t x := Iff.rfl

/-- Restriction of a continuous integral solution from `[0, T₂)` to `[0, T₁)` (`0 < T₁ ≤ T₂`). -/
theorem IsWeightedWaveIntegralSol.mono {p a ε : ℝ} {f g : ℝ → ℝ} {T₁ T₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveIntegralSol p a ε f g T₂ u) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    IsWeightedWaveIntegralSol p a ε f g T₁ u :=
  ⟨hT₁, hu.2.1.mono fun _ hp ↦ ⟨Ico_subset_Ico_right hT hp.1, hp.2⟩,
    fun t ht x ↦ hu.2.2 t (Ico_subset_Ico_right hT ht) x⟩

/-- Spatial reflection of a continuous integral solution. -/
theorem IsWeightedWaveIntegralSol.neg_space {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveIntegralSol p a ε f g T u) :
    IsWeightedWaveIntegralSol p a ε (fun x ↦ f (-x)) (fun x ↦ g (-x)) T (fun t x ↦ u t (-x)) := by
  refine ⟨hu.1, hu.2.1.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
    (fun _ hp ↦ ⟨hp.1, mem_univ _⟩), fun t ht x ↦ ?_⟩
  dsimp only; rw [dAlembert_neg_space, hu.2.2 t ht (-x), ← duhamelWeightOp_neg_space]

private lemma derivWithin_Ico_congr_upper {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (φ : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    derivWithin φ (Ico 0 T₁) s = derivWithin φ (Ico 0 T₂) s := by
  have heq : Ico 0 T₁ = Ico 0 T₂ ∩ Iio T₁ := by
    ext r; simp only [mem_Ico, mem_inter_iff, mem_Iio]
    exact ⟨fun hr ↦ ⟨⟨hr.1, hr.2.trans_le hT⟩, hr.2⟩, fun hr ↦ ⟨hr.1.1, hr.2⟩⟩
  rw [heq, derivWithin_inter (Iio_mem_nhds hs.2)]

/-- Restriction of a classical `C²` solution from `[0, T₂)` to `[0, T₁)` (`0 < T₁ ≤ T₂`). -/
theorem IsWeightedWaveClassicalSol.mono {p a ε : ℝ} {f g : ℝ → ℝ} {T₁ T₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T₂ u) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    IsWeightedWaveClassicalSol p a ε f g T₁ u := by
  refine ⟨hT₁, hu.2.1.mono (fun _ hp ↦ ⟨Ico_subset_Ico_right hT hp.1, hp.2⟩), hu.2.2.1,
    fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [derivWithin_Ico_congr_upper hT _ ⟨le_rfl, hT₁⟩]; exact hu.2.2.2.1 x
  · have hcongr : EqOn (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 T₁) s)
        (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 T₂) s) (Ico 0 T₁) :=
      fun s hs ↦ derivWithin_Ico_congr_upper hT _ hs
    rw [derivWithin_congr hcongr (hcongr ht), derivWithin_Ico_congr_upper hT _ ht]
    exact hu.2.2.2.2 t (Ico_subset_Ico_right hT ht) x

/-- Spatial reflection symmetry of classical solutions. -/
theorem IsWeightedWaveClassicalSol.neg_space {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) :
    IsWeightedWaveClassicalSol p a ε (fun x ↦ f (-x)) (fun x ↦ g (-x)) T (fun t x ↦ u t (-x)) := by
  refine ⟨hu.1, hu.2.1.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
    (fun _ hp ↦ ⟨hp.1, mem_univ _⟩), fun x ↦ hu.2.2.1 (-x), fun x ↦ hu.2.2.2.1 (-x),
    fun t ht x ↦ ?_⟩
  have hdx1 : deriv (fun y ↦ u t (-y)) = -fun z ↦ deriv (u t) (-z) :=
    funext fun y ↦ deriv_comp_neg (f := u t) (x := y)
  have hdx2 : deriv (deriv (fun y ↦ u t (-y))) x = deriv (deriv (u t)) (-x) := by
    rw [hdx1, deriv.neg, deriv_comp_neg (f := deriv (u t)) (x := x), neg_neg]
  dsimp only; rw [hdx2]; simpa using hu.2.2.2.2 t ht (-x)

/-- Every classical `C²` solution on `[0, T) × ℝ` satisfies the Duhamel integral equation. -/
theorem IsWeightedWaveClassicalSol.isWeightedWaveIntegralSol {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) :
    IsWeightedWaveIntegralSol p a ε f g T u := by
  refine ⟨hu.1, hu.2.1.continuousOn, fun t ht x ↦ ?_⟩
  have hrep := PDE.eq_dAlembert_add_waveDuhamel1D_of_contDiffOn hu.2.1 ht x
  dsimp only at hrep
  rw [funext hu.2.2.1, show (fun y ↦ derivWithin (fun s ↦ u s y) (Ico 0 T) 0) = fun y ↦ ε * g y
    from funext hu.2.2.2.1, dAlembert_smul_data] at hrep
  refine hrep.trans (congrArg _ (PDE.waveDuhamel1D_congr fun s hs y _ ↦ ?_))
  rw [uIcc_of_le ht.1] at hs; exact hu.2.2.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ y

/-- **Mild-to-classical regularity bootstrap**: for `1 < p`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)`, every
continuous solution of the weighted Duhamel integral equation on `[0, T) × ℝ` is a `C²` classical
solution of the weighted wave Cauchy problem. -/
theorem IsWeightedWaveIntegralSol.isWeightedWaveClassicalSol {p : ℝ} (hp : 1 < p) {a ε : ℝ}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveIntegralSol p a ε f g T u) :
    IsWeightedWaveClassicalSol p a ε f g T u := by
  have heq : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      u t x = TauCeti.PDE.dAlembert (fun y ↦ ε * f y) (fun y ↦ ε * g y) t x +
        PDE.waveDuhamel1D (fun s y ↦ weightedWaveRHS p a y (u s y)) t x := by
    intro t ht x; rw [dAlembert_smul_data, hu.2.2 t ht x, duhamelWeightOp_def]; rfl
  obtain ⟨hc2, hu0, hv0, hpde⟩ := PDE.contDiffOn_two_of_eq_dAlembert_add_waveDuhamel1D
    hu.1 (contDiff_const.mul hf) (contDiff_const.mul hg) (contDiff_one_weightedWaveRHS hp a)
    hu.2.1 heq
  exact ⟨hu.1, hc2, congr_fun hu0, hv0, hpde⟩

/-- Equivalence between classical `C²` solutions and continuous integral solutions when `1 < p`,
`f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)`. -/
theorem isWeightedWaveClassicalSol_iff_integralSol {p : ℝ} (hp : 1 < p) {a ε : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeightedWaveClassicalSol p a ε f g T u ↔ IsWeightedWaveIntegralSol p a ε f g T u :=
  ⟨IsWeightedWaveClassicalSol.isWeightedWaveIntegralSol,
    IsWeightedWaveIntegralSol.isWeightedWaveClassicalSol hp hf hg⟩

/-- **Finite propagation speed**: if `1 < p`, `tsupport f ⊆ [-R, R]`, `tsupport g ⊆ [-R, R]`, and
`u` is a classical solution on `[0, T) × ℝ`, then `u t x = 0` whenever `t + R < |x|`. -/
theorem IsWeightedWaveClassicalSol.eq_zero_of_lt_abs {p : ℝ} (hp : 1 < p) {a ε R : ℝ}
    {f g : ℝ → ℝ} (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) (hx : t + R < |x|) :
    u t x = 0 := by
  have hu_K : ContinuousOn (Function.uncurry u) (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
    hu.2.1.continuousOn.mono fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, mem_univ _⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu_K
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (x - t) (x + t)) (contDiff_spatialWeight a).continuous.continuousOn
  let B : ℝ := max B₀ 0
  let W : ℝ := max W₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hout : ∀ y ∈ Icc (x - t) (x + t), R < |y| := fun y hy ↦ by
    rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hy.1, hy.2]
  refine PDE.eq_zero_on_lightCone_of_norm_waveOp_le hu.2.1 ht
    (mul_nonneg (Real.rpow_nonneg hB_nn (p - 1)) (le_max_right W₀ 0))
    (fun y hy ↦ by
      rw [hu.2.2.1 y, apply_eq_zero_of_tsupport_subset_Icc hf_supp (hout y hy), mul_zero])
    (fun y hy ↦ by
      rw [hu.2.2.2.1 y, apply_eq_zero_of_tsupport_subset_Icc hg_supp (hout y hy), mul_zero])
    (fun s hs y hy ↦ ?_) ⟨ht.1, le_rfl⟩ (by simp)
  have hy_Icc : y ∈ Icc (x - t) (x + t) :=
    ⟨by linarith [hs.1, (abs_le.mp hy).1], by linarith [hs.1, (abs_le.mp hy).2]⟩
  have hus_le : |u s y| ≤ B :=
    (Real.norm_eq_abs (u s y) ▸ hB₀ (s, y) ⟨hs, hy_Icc⟩).trans (le_max_left _ _)
  have hWy_le : spatialWeight a y ≤ W :=
    (Real.norm_of_nonneg (spatialWeight_nonneg a y) ▸ hW₀ y hy_Icc).trans (le_max_left _ _)
  rw [hu.2.2.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ y, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)),
    div_eq_mul_inv, ← spatialWeight_def]
  have hp_split : |u s y| ^ p = |u s y| ^ (p - 1) * |u s y| := by
    nth_rw 1 [show p = (p - 1) + 1 by ring]
    exact Real.rpow_add_one' (abs_nonneg _) (by linarith)
  rw [hp_split, show |u s y| ^ (p - 1) * |u s y| * spatialWeight a y =
    (|u s y| ^ (p - 1) * spatialWeight a y) * |u s y| by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hus_le (by linarith)) hWy_le
      (spatialWeight_nonneg a y) (Real.rpow_nonneg hB_nn _)) (abs_nonneg _)

/-- **1D conditional Huygens vanishing**: if `0 ≤ R`, `f` is continuous with `tsupport f ⊆ [-R, R]`,
`tsupport g ⊆ [-R, R]`, and `∫ x, g x = 0`, then `dAlembert f g t x = 0` outside the strip. -/
theorem dAlembert_eq_zero_of_huygens {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hmean : ∫ x : ℝ, g x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hcone : t + R < |x| ∨ R + |x| ≤ t) :
    TauCeti.PDE.dAlembert f g t x = 0 :=
  PDE.dAlembert_eq_zero_outside_characteristics hR ht hf_cont
    (fun _ hy ↦ apply_eq_zero_of_tsupport_subset_Icc hf_supp hy)
    (fun _ hy ↦ apply_eq_zero_of_tsupport_subset_Icc hg_supp hy) hmean hcone

/-- **Support strip inclusion for 1D Huygens waves** under zero total initial momentum. -/
theorem support_dAlembert_subset_huygens {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hmean : ∫ x : ℝ, g x = 0) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ TauCeti.PDE.dAlembert f g p.1 p.2 ≠ 0} ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ max (p.1 - R) 0 ≤ |p.2| ∧ |p.2| ≤ p.1 + R} := by
  rintro ⟨t, x⟩ ⟨ht, hne⟩
  refine ⟨ht, max_le ?_ (abs_nonneg x), ?_⟩ <;> by_contra hlt
  · exact hne <| dAlembert_eq_zero_of_huygens hR hf_cont hf_supp hg_supp hmean ht
      (Or.inr (by linarith))
  · exact hne <| dAlembert_eq_zero_of_huygens hR hf_cont hf_supp hg_supp hmean ht
      (Or.inl (by linarith))


/-- **Closed topological support inclusion for 1D Huygens waves**: taking the topological closure
(corresponding to `supp u⁰` on `[0, ∞) × ℝ`) preserves inclusion in the closed strip. -/
theorem closure_support_dAlembert_subset_huygens {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hmean : ∫ x : ℝ, g x = 0) :
    closure {p : ℝ × ℝ | 0 ≤ p.1 ∧ TauCeti.PDE.dAlembert f g p.1 p.2 ≠ 0} ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ max (p.1 - R) 0 ≤ |p.2| ∧ |p.2| ≤ p.1 + R} := by
  refine closure_minimal (support_dAlembert_subset_huygens hR hf_cont hf_supp hg_supp hmean) ?_
  have hc1 : IsClosed {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} := isClosed_le continuous_const continuous_fst
  have hc2 : IsClosed {p : ℝ × ℝ | max (p.1 - R) 0 ≤ |p.2|} :=
    isClosed_le ((continuous_fst.sub continuous_const).max continuous_const)
      (continuous_abs.comp continuous_snd)
  have hc3 : IsClosed {p : ℝ × ℝ | |p.2| ≤ p.1 + R} :=
    isClosed_le (continuous_abs.comp continuous_snd) (continuous_fst.add continuous_const)
  simpa only [ofPred_and] using hc1.inter (hc2.inter hc3)

/-- Zero solves the homogeneous-data weighted wave problem (`0 < p`, `0 < T`). -/
theorem isWeightedWaveClassicalSol_zero {p : ℝ} (hp : 0 < p) (a ε : ℝ) {T : ℝ} (hT : 0 < T) :
    IsWeightedWaveClassicalSol p a ε 0 0 T 0 :=
  ⟨hT, contDiffOn_const, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ _ ↦ by simp [Real.zero_rpow hp.ne']⟩

/-- Non-vacuity witness: nontrivial (`u 0 0 ≠ 0`) classical blow-up solution
`u(t, x) = 6 * (1 - t) ^ (-2 : ℝ)` on `[0, 1) × ℝ` at `(p, a, ε) = (2, -1, 1)`. -/
theorem exists_isWeightedWaveClassicalSol :
    ∃ u : ℝ → ℝ → ℝ, u 0 0 ≠ 0 ∧
      IsWeightedWaveClassicalSol 2 (-1) 1 (fun _ ↦ 6) (fun _ ↦ 12) 1 u := by
  let u : ℝ → ℝ → ℝ := fun t _ ↦ 6 * (1 - t) ^ (-2 : ℝ)
  have hd_pow : ∀ (c k : ℝ) {s : ℝ}, s < 1 →
      HasDerivAt (fun r : ℝ ↦ c * (1 - r) ^ k) (-c * k * (1 - s) ^ (k - 1)) s := fun c k s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((h1.rpow_const (Or.inl (by linarith))).const_mul c).congr_deriv (by ring)
  refine ⟨u, by norm_num [u], zero_lt_one, ?_, fun _ ↦ by norm_num [u], ?_, ?_⟩
  · exact contDiffOn_const.mul
      ((contDiffOn_const.sub contDiffOn_fst).rpow_const_of_ne fun _ hp ↦ by linarith [hp.1.2])
  · intro x
    dsimp only [u]
    rw [((hd_pow 6 (-2) zero_lt_one).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico 0 1 0 ⟨le_rfl, zero_lt_one⟩)]
    norm_num
  · intro t ht x
    have hd1 : EqOn (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 1) s)
        (fun s ↦ 12 * (1 - s) ^ (-3 : ℝ)) (Ico 0 1) := fun s hs ↦ by
      dsimp only [u]
      rw [((hd_pow 6 (-2) hs.2).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ico 0 1 s hs)]
      congr 1 <;> norm_num
    have hdt2 : derivWithin (fun s ↦ derivWithin (fun r ↦ u r x) (Ico 0 1) s) (Ico 0 1) t =
        36 * (1 - t) ^ (-4 : ℝ) := by
      rw [(((hd_pow 12 (-3) ht.2).hasDerivWithinAt).congr hd1 (hd1 ht)).derivWithin
        (uniqueDiffOn_Ico 0 1 t ht)]
      congr 1 <;> norm_num
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [hdt2, show deriv (deriv (u t)) x = 0 by simp [u], sub_zero]
    dsimp only [u]
    rw [show (1 + (-1 : ℝ)) / 2 = 0 by norm_num, Real.rpow_zero, div_one,
      abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hpos _)),
      Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hpos _).le, ← Real.rpow_mul hpos.le]
    norm_num

/-- Negative non-vacuity witness: for any `(p, a, ε, f, g, T)`, there exists `u` failing
`IsWeightedWaveClassicalSol p a ε f g T u`. -/
theorem exists_not_isWeightedWaveClassicalSol (p a ε : ℝ) (f g : ℝ → ℝ) (T : ℝ) :
    ∃ u : ℝ → ℝ → ℝ, ¬ IsWeightedWaveClassicalSol p a ε f g T u :=
  ⟨fun _ _ ↦ ε * f 0 + 1, fun hu ↦ by linarith [hu.2.2.1 0]⟩

/-! ### Section 4: Characteristic spacetime domains -/

/-- The interior cone domain `D_Int = {(t, x) ∈ [0, T] × ℝ | R ≤ t + |x| ∧ R ≤ t - |x|}`. -/
def interiorDomain (R T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ R ≤ p.1 - |p.2|}

theorem interiorDomain_def (R T : ℝ) :
    interiorDomain R T = {p | p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ R ≤ p.1 - |p.2|} := by rfl
@[simp, grind =] theorem mem_interiorDomain_iff {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ interiorDomain R T ↔ p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ R ≤ p.1 - |p.2| := Iff.rfl

/-- The exterior strip domain `D_Ext = {(t, x) ∈ [0, T] × ℝ | R ≤ t + |x| ∧ |(t - |x|)| ≤ R}`. -/
def exteriorDomain (R T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ |(p.1 - |p.2|)| ≤ R}

theorem exteriorDomain_def (R T : ℝ) :
    exteriorDomain R T = {p | p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ |(p.1 - |p.2|)| ≤ R} := by rfl
@[simp, grind =] theorem mem_exteriorDomain_iff {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ exteriorDomain R T ↔ p.1 ∈ Set.Icc 0 T ∧ R ≤ p.1 + |p.2| ∧ |(p.1 - |p.2|)| ≤ R := Iff.rfl

/-- The near-origin domain `D_Ori = {(t, x) ∈ [0, T] × ℝ | t + |x| ≤ R ∧ |(t - |x|)| ≤ R}`. -/
def originDomain (R T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ p.1 + |p.2| ≤ R ∧ |(p.1 - |p.2|)| ≤ R}

theorem originDomain_def (R T : ℝ) :
    originDomain R T = {p | p.1 ∈ Set.Icc 0 T ∧ p.1 + |p.2| ≤ R ∧ |(p.1 - |p.2|)| ≤ R} := by rfl
@[simp, grind =] theorem mem_originDomain_iff {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ originDomain R T ↔ p.1 ∈ Set.Icc 0 T ∧ p.1 + |p.2| ≤ R ∧ |(p.1 - |p.2|)| ≤ R := Iff.rfl

/-- The positive-space interior blow-up cone `D = {(t, x) ∈ [0, T) × ℝ | 0 < x ∧ R < t - x}`. -/
def upperInteriorDomain (R T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ico 0 T ∧ 0 < p.2 ∧ R < p.1 - p.2}

theorem upperInteriorDomain_def (R T : ℝ) :
    upperInteriorDomain R T = {p | p.1 ∈ Set.Ico 0 T ∧ 0 < p.2 ∧ R < p.1 - p.2} := by rfl
@[simp, grind =] theorem mem_upperInteriorDomain_iff {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ upperInteriorDomain R T ↔ p.1 ∈ Set.Ico 0 T ∧ 0 < p.2 ∧ R < p.1 - p.2 := Iff.rfl

/-- Inclusion `upperInteriorDomain R T ⊆ interiorDomain R T`. -/
theorem upperInteriorDomain_subset_interiorDomain (R T : ℝ) :
    upperInteriorDomain R T ⊆ interiorDomain R T := by
  rintro ⟨t, x⟩ ⟨ht, hx, hR⟩
  refine ⟨⟨ht.1, ht.2.le⟩, ?_, ?_⟩ <;> rw [abs_of_pos hx] <;> linarith

/-- The spatially bounded blow-up subregion `D_R = {(t, x) ∈ D | x ≤ R}`. -/
def boundedInteriorDomain (R T : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ upperInteriorDomain R T ∧ p.2 ≤ R}

theorem boundedInteriorDomain_def (R T : ℝ) :
    boundedInteriorDomain R T = {p | p ∈ upperInteriorDomain R T ∧ p.2 ≤ R} := by rfl
@[simp, grind =] theorem mem_boundedInteriorDomain_iff {R T : ℝ} {p : ℝ × ℝ} :
    p ∈ boundedInteriorDomain R T ↔ p ∈ upperInteriorDomain R T ∧ p.2 ≤ R := Iff.rfl

/-- Every `(t, x)` in the forward cone `0 ≤ t ≤ T`, `|x| ≤ t + R` lies in
`interiorDomain R T ∪ exteriorDomain R T ∪ originDomain R T`. -/
theorem mem_domains_of_abs_le_add {R T t x : ℝ} (ht : t ∈ Icc 0 T) (hx : |x| ≤ t + R) :
    (t, x) ∈ interiorDomain R T ∪ exteriorDomain R T ∪ originDomain R T := by
  rcases le_total (t + |x|) R with hori | hext_int
  · exact Or.inr ⟨ht, hori, abs_le.mpr ⟨by linarith [ht.1], by linarith [abs_nonneg x]⟩⟩
  · rcases le_total R (t - |x|) with hint | hext
    · exact Or.inl (Or.inl ⟨ht, hext_int, hint⟩)
    · exact Or.inl (Or.inr ⟨ht, hext_int, abs_le.mpr ⟨by linarith, hext⟩⟩)


end Papers.arxiv_2103_08156
