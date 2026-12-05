/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples

import Papers.arxiv_2104_03689.EndpointCounterexampleBase

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two-Dimensional Endpoint Counterexamples (`t₀ = 1`) for Subsection 4.1.1

Constructs concrete 2-dimensional counterexamples on `Q₄ = (-2, 2)²` (`p = 4`, `c_* = -3`) showing
that three unguarded endpoint (`t₀ = 1`, `x₀ = z₀`) claims in
`GSWW_arxiv_v2.tex` Subsection 4.1.1 fail in general under
`IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and `IsPositiveExtremal`:

* `optcond12_optcond22_optcond13_counterexample_2d`: exhibits `u : EuclideanSpace ℝ (Fin 2) → ℝ`
  and `q₀ = (z₀, y₀, z₀)` satisfying `IsSteinerSymmetricAtOrigin 4 u`, `HypothesisH1 4 u (-3)`,
  `IsPositiveExtremal 4 u (-3) q₀`, `q₀.1 = q₀.2.2`, `fderiv ℝ (fderiv ℝ u) z₀ (y₀ - z₀) = 0`,
  `fderiv ℝ u y₀ = fderiv ℝ u z₀`, and `0 < D³u(z₀)(y₀ - z₀)³`.
* `optcond12_counterexample_2d`: refutes unguarded linearity `∇u(z₀) = α • D²u(z₀)(y₀ - z₀)`.
* `optcond22_norm_counterexample_2d`: refutes unguarded strict norm inequality
  `‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖` when `t₀ = 1`.
* `optcond13_counterexample_2d`: refutes unguarded `D³u(z₀)(y₀ - z₀)³ ≤ 0` when `t₀ = 1`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

open EndpointCounterexample


/-! ### Global Upper Bound on `tripleGap uCounter` -/

private lemma tripleGap_le_of_quad_bound {x y z : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z = t • x + (1 - t) • y) (hux : uCounter z < uCounter x)
    (hbd : χSym z ≠ 0 → 0 < χSym z - χSym x - ‖x - z‖ ^ 2 →
      (χSym z - χSym x - ‖x - z‖ ^ 2) ^ 2 ≤ 4 * ‖x - z‖ ^ 2 * (gap0 - χSym z)) :
    tripleGap uCounter (x, y, z) ≤ gap0 := by
  have hne : z ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hux
  set δ := ‖x - z‖; set r := ‖y - z‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have ht0 : 0 < t := ht.1; have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have hyz : y - z = (t / (1 - t)) • (z - x) := by
    have hz' : (1 - t) • (y - z) = t • (z - x) := by
      rw [smul_sub]
      calc (1 - t) • y - (1 - t) • z = (z - t • x) - (1 - t) • z := by rw [hz]; abel
        _ = t • z - t • x := by rw [sub_smul, one_smul]; abel
        _ = t • (z - x) := (smul_sub t z x).symm
    calc y - z = (1 - t)⁻¹ • ((1 - t) • (y - z)) := by
          rw [smul_smul, inv_mul_cancel₀ h1mt.ne', one_smul]
      _ = (t / (1 - t)) • (z - x) := by rw [hz', smul_smul]; ring_nf
  have hr : r = (t / (1 - t)) * δ := by
    simp only [r, δ, hyz, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht0 h1mt), norm_sub_rev]
  have hr_pos : 0 < r := hr ▸ mul_pos (div_pos ht0 h1mt) hδ
  have hquad : ‖y‖ ^ 2 - ‖z‖ ^ 2 + (r / δ) * (‖x‖ ^ 2 - ‖z‖ ^ 2) = r * (r + δ) := by
    let e := δ⁻¹ • (z - x)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), norm_sub_rev]
      exact inv_mul_cancel₀ hδ.ne'
    have hde : δ • e = z - x := by simp [e, smul_smul, mul_inv_cancel₀ hδ.ne']
    have hx_eq : x = z - δ • e := by rw [hde]; abel
    have hy_eq : y = z + r • e := by
      have hre : r • e = y - z := by
        rw [hr, smul_smul, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one, ← hyz]
      rw [hre]; abel
    have hxn : ‖x‖ ^ 2 - ‖z‖ ^ 2 = -2 * δ * inner ℝ z e + δ ^ 2 := by
      rw [hx_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ, he]; ring
    have hyn : ‖y‖ ^ 2 - ‖z‖ ^ 2 = 2 * r * inner ℝ z e + r ^ 2 := by
      rw [hy_eq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_pos, he]; ring
    rw [hxn, hyn]; field_simp [hδ.ne']; ring
  have hnorm_x : ‖x‖ ^ 2 - ‖z‖ ^ 2 < χSym z - χSym x := by simp only [uCounter_def] at hux; linarith
  have hgap : tripleGap uCounter (x, y, z) < -r ^ 2 + r * ((χSym z - χSym x - δ ^ 2) / δ) +
      χSym z := by
    simp only [tripleGap_apply, uCounter_def]
    have h1 := mul_lt_mul_of_pos_left hnorm_x (div_pos hr_pos hδ)
    have h2 : -(‖y‖ ^ 2 - ‖z‖ ^ 2) = (r / δ) * (‖x‖ ^ 2 - ‖z‖ ^ 2) - r * (r + δ) := by linarith
    have h3 : -‖y‖ ^ 2 - χSym y - (-‖z‖ ^ 2 - χSym z) ≤ -(‖y‖ ^ 2 - ‖z‖ ^ 2) + χSym z := by
      linarith [χSym_nonneg y]
    have h4 : (r / δ) * (χSym z - χSym x) - r * (r + δ) =
        -r ^ 2 + r * ((χSym z - χSym x - δ ^ 2) / δ) := by field_simp [hδ.ne']; ring
    linarith
  by_cases hχz : χSym z = 0
  · have hD0 : χSym z - χSym x - δ ^ 2 < 0 := by linarith [χSym_nonneg x, sq_pos_of_pos hδ]
    have h1 : r * ((χSym z - χSym x - δ ^ 2) / δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr_pos.le (div_nonpos_of_nonpos_of_nonneg hD0.le hδ.le)
    linarith [sq_pos_of_pos hr_pos, show (0 : ℝ) < gap0 by norm_num [gap0_def]]
  set D := χSym z - χSym x - δ ^ 2
  rcases le_or_gt D 0 with hD | hD
  · have hχ_bd : χSym z ≤ gap0 := by
      linarith [χSym_le z, show (42 : ℝ) / 100000 ≤ gap0 by norm_num [gap0_def]]
    have hrD : r * (D / δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr_pos.le (div_nonpos_of_nonpos_of_nonneg hD hδ.le)
    linarith [sq_pos_of_pos hr_pos]
  · have hsq := hbd hχz hD
    have hcomp : 4 * δ ^ 2 * (gap0 - (-r ^ 2 + r * (D / δ) + χSym z)) =
        (2 * δ * r - D) ^ 2 + (4 * δ ^ 2 * (gap0 - χSym z) - D ^ 2) := by
      field_simp [hδ.ne']; ring
    have hnonneg : 0 ≤ 4 * δ ^ 2 * (gap0 - (-r ^ 2 + r * (D / δ) + χSym z)) := by
      rw [hcomp]; linarith [sq_nonneg (2 * δ * r - D)]
    have hle : -r ^ 2 + r * (D / δ) + χSym z ≤ gap0 := by nlinarith [sq_pos_of_pos hδ]
    linarith

private lemma admissible_map_refl0 {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : (x, y, z) ∈ AdmissibleTriples 4 uCounter (-3)) :
    (refl0CLM x, refl0CLM y, refl0CLM z) ∈ AdmissibleTriples 4 uCounter (-3) := by
  rcases h with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨t, ht, hz⟩, hux⟩
  refine ⟨⟨fun i ↦ by fin_cases i <;> simpa using hx1 _, by simpa [uCounter_refl0] using hx2⟩,
    ⟨fun i ↦ by fin_cases i <;> simpa using hy1 _, by simpa [uCounter_refl0] using hy2⟩,
    ⟨t, ht, ?_⟩, by simpa [uCounter_refl0] using hux⟩
  dsimp only at hz ⊢; rw [hz, map_add, map_smul, map_smul]

private lemma admissible_map_refl1 {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : (x, y, z) ∈ AdmissibleTriples 4 uCounter (-3)) :
    (refl1CLM x, refl1CLM y, refl1CLM z) ∈ AdmissibleTriples 4 uCounter (-3) := by
  rcases h with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨t, ht, hz⟩, hux⟩
  refine ⟨⟨fun i ↦ by fin_cases i <;> simpa using hx1 _, by simpa [uCounter_refl1] using hx2⟩,
    ⟨fun i ↦ by fin_cases i <;> simpa using hy1 _, by simpa [uCounter_refl1] using hy2⟩,
    ⟨t, ht, ?_⟩, by simpa [uCounter_refl1] using hux⟩
  dsimp only at hz ⊢; rw [hz, map_add, map_smul, map_smul]

private def Rfn (v : ℝ) : ℝ := aP + αP * v - v ^ 2 / 2 - bumpV v

private lemma hasDerivAt_Rfn (v : ℝ) : HasDerivAt Rfn (αP - v - bumpVDeriv v) v :=
  ((((hasDerivAt_const v aP).add ((hasDerivAt_id v).const_mul αP)).sub
    ((hasDerivAt_pow 2 v).div_const 2)).sub (hasDerivAt_bumpV v)).congr_deriv (by ring)

private lemma deriv_Rfn_eq (v : ℝ) :
    αP - v - bumpVDeriv v =
      (αP - v) * (1 - gaussV v) + ((αP / Rv ^ 2) * v ^ 2 + (βP / Rv ^ 2) * v ^ 3) * gaussV v := by
  simp only [bumpVDeriv_def, aP_def, αP_def, βP_def, Rv_def]; ring

private lemma deriv_Rfn_ge {v : ℝ} (hv : |v| ≤ 37 / 10000) :
    14100 * v ^ 2 ≤ αP - v - bumpVDeriv v := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  have hu_bd : |u| ≤ 37 / 10 := by rw [hu_def, abs_mul]; norm_num; linarith [abs_le.mp hv]
  have hgauss_eq : gaussV v = Real.exp (-(u ^ 2 / 2)) := by
    simp only [gaussV_def]; congr 1; rw [hv_eq]; norm_num [Rv_def]; ring
  rw [deriv_Rfn_eq, hgauss_eq, hv_eq, show 14100 * (u / 1000) ^ 2 = (141 / 10000) * u ^ 2 by ring]
  simp only [αP_def, βP_def, Rv_def]
  have hrew : (3 / 10 - u / 1000) * (1 - Real.exp (-(u ^ 2 / 2))) +
      (3 / 10 / (1 / 1000) ^ 2 * (u / 1000) ^ 2 + 249 / 2 / (1 / 1000) ^ 2 * (u / 1000) ^ 3) *
        Real.exp (-(u ^ 2 / 2)) =
      (3 / 10 - u / 1000) * (1 - Real.exp (-(u ^ 2 / 2))) +
        ((3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3) * Real.exp (-(u ^ 2 / 2)) := by ring
  rw [hrew]
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have hu_sq : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu1]
    have h1 : (3 / 8 : ℝ) * u ^ 2 ≤ 1 - Real.exp (-(u ^ 2 / 2)) := by
      have := exp_neg_le_one_sub_add (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)
      nlinarith [sq_nonneg u]
    have h4 : (0 : ℝ) ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
      have : (0 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith [(abs_le.mp hu1).1]
      nlinarith [sq_nonneg u]
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(u ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(u ^ 2 / 2))]
    have ht1 : (87 / 800 : ℝ) * u ^ 2 ≤
      (3 / 10 - u / 1000) * (1 - Real.exp (-(u ^ 2 / 2))) :=
      (by nlinarith only [sq_nonneg u] : (87 / 800 : ℝ) * u ^ 2 ≤
        (29 / 100) * ((3 / 8) * u ^ 2)).trans
        (mul_le_mul (by linarith [(abs_le.mp hu1).2]) h1 (by positivity)
          (by linarith [(abs_le.mp hu1).2]))
    have ht2 : (17 / 200 : ℝ) * u ^ 2 ≤
      ((3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3) * Real.exp (-(u ^ 2 / 2)) := by
      have ha : (17 / 100 : ℝ) * u ^ 2 ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
        have : (17 / 100 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith [(abs_le.mp hu1).1]
        nlinarith [sq_nonneg u]
      exact (by nlinarith [sq_nonneg u] : (17 / 200 : ℝ) * u ^ 2 ≤
        ((3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3) * (1 / 2)).trans
        (mul_le_mul_of_nonneg_left h2 h4)
    linarith only [ht1, ht2, sq_nonneg u]
  · have hu_sq_ge : 1 ≤ u ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hu1.le 2; rwa [sq_abs, one_pow] at this
    have hu_sq_le : u ^ 2 ≤ 1369 / 100 := by
      have := pow_le_pow_left₀ (abs_nonneg u) hu_bd 2; rw [sq_abs] at this; linarith
    set t2 := 1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2; set t3 := t2 + (u ^ 2 / 2) ^ 3 / 6
    have ht2_pos : 0 < t2 := by positivity
    have ht3_pos : 0 < t3 := by positivity
    have hexp_inv : Real.exp (-(u ^ 2 / 2)) ≤ t3⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) ht3_pos]
      simpa [t3, t2] using exp_ge_taylor3 (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)
    have hexp_inv2 : Real.exp (-(u ^ 2 / 2)) ≤ t2⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) ht2_pos]
      simpa [t2] using exp_ge_taylor2 (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)
    have h1m : (t3 - 1) / t3 ≤ 1 - Real.exp (-(u ^ 2 / 2)) := by
      have : 1 - t3⁻¹ = (t3 - 1) / t3 := by field_simp [ht3_pos.ne']
      linarith
    by_cases hu_ge : -2 ≤ u
    · have hp : (0 : ℝ) ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
        have : (0 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith
        nlinarith [sq_nonneg u]
      have h2 := mul_nonneg hp (Real.exp_pos (-(u ^ 2 / 2))).le
      have hdiv : (141 / 10000) * u ^ 2 ≤ (29 / 100) * ((t3 - 1) / t3) := by
        rw [← mul_div_assoc, le_div_iff₀ ht3_pos]
        have hrem : 0 ≤ (29 / 200 - 141 / 10000 : ℝ) + (29 / 800 - 141 / 20000) * u ^ 2 +
            u ^ 4 * ((29 / 4800 - 141 / 80000) - (141 / 480000) * u ^ 2) := by
          have h1 : 0 ≤ (29 / 4800 - 141 / 80000 : ℝ) - (141 / 480000) * u ^ 2 := by
            linarith only [hu_sq_le]
          have h2' : 0 ≤ u ^ 2 := sq_nonneg u
          have h3' : 0 ≤ u ^ 4 := by positivity
          positivity
        have hid : 29 / 100 * (t3 - 1) - 141 / 10000 * u ^ 2 * t3 =
            u ^ 2 * ((29 / 200 - 141 / 10000) + (29 / 800 - 141 / 20000) * u ^ 2 +
              u ^ 4 * ((29 / 4800 - 141 / 80000) - (141 / 480000) * u ^ 2)) := by
          simp only [t3, t2]; ring
        have hmul := mul_nonneg (sq_nonneg u) hrem
        linarith only [hid, hmul]
      have ht3_m1_nn : 0 ≤ (t3 - 1) / t3 := by
        have hnum : t3 - 1 = u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 + (u ^ 2 / 2) ^ 3 / 6 := by
          simp only [t3, t2]; ring
        rw [hnum]; positivity
      have hprod := mul_le_mul (by linarith [(abs_le.mp hu_bd).2] : (29 / 100 : ℝ) ≤
        3 / 10 - u / 1000) h1m ht3_m1_nn (by linarith [(abs_le.mp hu_bd).2])
      linarith only [h2, hdiv, hprod]
    · push Not at hu_ge
      by_cases hu_ge3 : -3 ≤ u
      · have hu4 : 4 ≤ u ^ 2 := by nlinarith only [hu_ge]
        have h1m_ge : 16 / 19 ≤ 1 - Real.exp (-(u ^ 2 / 2)) := by
          have ht3_ge : 19 / 3 ≤ t3 := by
            simp only [t3, t2]
            have h4' : 0 ≤ u ^ 2 - 4 := sub_nonneg.mpr hu4
            have h8 : 0 ≤ (u ^ 2) ^ 2 / 8 := by positivity
            have h48 : 0 ≤ (u ^ 2 / 2) ^ 3 / 6 := by positivity
            nlinarith only [hu4, h8, h48]
          exact (by rw [le_div_iff₀ ht3_pos]; linarith : 16 / 19 ≤ (t3 - 1) / t3).trans h1m
        have hterm1 : 24 / 95 ≤ (3 / 10 - u / 1000) * (1 - Real.exp (-(u ^ 2 / 2))) :=
          (by norm_num : (24 / 95 : ℝ) ≤ (3 / 10) * (16 / 19)).trans
            (mul_le_mul (by linarith) h1m_ge (by norm_num) (by linarith))
        have hu_t2 : u ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 4 / 5 := by
          have : u ^ 2 * t2⁻¹ ≤ 4 / 5 := by
            rw [← div_eq_mul_inv, div_le_iff₀ ht2_pos]; simp only [t2]
            have hid : 4 / 5 * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) - u ^ 2 =
                (u ^ 2 - 4) * (u ^ 2 - 2) / 10 := by ring
            have hnn : 0 ≤ (u ^ 2 - 4) * (u ^ 2 - 2) / 10 := by
              have h1 : 0 ≤ u ^ 2 - 4 := sub_nonneg.mpr hu4
              have h2 : 0 ≤ u ^ 2 - 2 := by linarith
              positivity
            linarith only [hid, hnn]
          exact (mul_le_mul_of_nonneg_left hexp_inv2 (sq_nonneg u)).trans this
        have hpoly_neg : -(8 / 100) * u ^ 2 ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
          have : -(8 / 100 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith
          nlinarith only [this, sq_nonneg u]
        have hterm2 : -(8 / 100) * (4 / 5) ≤
          ((3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3) * Real.exp (-(u ^ 2 / 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hpoly_neg (Real.exp_pos (-(u ^ 2 / 2))).le
          have h2 := mul_le_mul_of_nonpos_left hu_t2 (by norm_num : -(8 / 100 : ℝ) ≤ 0)
          linarith only [h1, h2]
        have hu9' : u ^ 2 ≤ 9 := by nlinarith only [hu_ge3, hu_ge]
        linarith only [hterm1, hterm2, hu9']
      · push Not at hu_ge3
        have hu9 : 9 ≤ u ^ 2 := by nlinarith only [hu_ge3]
        have h1m_ge : 29 / 30 ≤ 1 - Real.exp (-(u ^ 2 / 2)) := by
          have ht3_ge : 30 ≤ t3 := by
            simp only [t3, t2]
            have h1 : 9 ^ 2 ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hu9 2
            have h2 : 9 ^ 3 ≤ (u ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hu9 3
            nlinarith only [hu9, h1, h2]
          exact (by rw [le_div_iff₀ ht3_pos]; linarith : 29 / 30 ≤ (t3 - 1) / t3).trans h1m
        have hterm1 : (303 / 1000) * (29 / 30) ≤
          (3 / 10 - u / 1000) * (1 - Real.exp (-(u ^ 2 / 2))) :=
          mul_le_mul (by linarith) h1m_ge (by norm_num) (by linarith)
        have hu_t2 : u ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 72 / 125 := by
          have : u ^ 2 * t2⁻¹ ≤ 72 / 125 := by
            rw [← div_eq_mul_inv, div_le_iff₀ ht2_pos]; simp only [t2]
            have hid : 72 / 125 * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) - u ^ 2 =
                (u ^ 2 - 9) * (9 * u ^ 2 - 8) / 125 := by ring
            have hnn : 0 ≤ (u ^ 2 - 9) * (9 * u ^ 2 - 8) / 125 := by
              have h1 : 0 ≤ u ^ 2 - 9 := sub_nonneg.mpr hu9
              have h2 : 0 ≤ 9 * u ^ 2 - 8 := by linarith
              positivity
            linarith only [hid, hnn]
          exact (mul_le_mul_of_nonneg_left hexp_inv2 (sq_nonneg u)).trans this
        have hpoly_neg : -(161 / 1000) * u ^ 2 ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
          have : -(161 / 1000 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith [(abs_le.mp hu_bd).1]
          nlinarith only [this, sq_nonneg u]
        have hterm2 : -(161 / 1000) * (72 / 125) ≤
            ((3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3) * Real.exp (-(u ^ 2 / 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hpoly_neg (Real.exp_pos (-(u ^ 2 / 2))).le
          have h2 := mul_le_mul_of_nonpos_left hu_t2 (by norm_num : -(161 / 1000 : ℝ) ≤ 0)
          linarith only [h1, h2]
        linarith only [hterm1, hterm2, hu_sq_le]

private lemma deriv_Rfn_le {v : ℝ} (hv : |v| ≤ 1 / 3500) :
    αP - v - bumpVDeriv v ≤ 495000 * v ^ 2 := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  have hu_bd : |u| ≤ 2 / 7 := by rw [hu_def, abs_mul]; norm_num; linarith [abs_le.mp hv]
  have hgauss_eq : gaussV v = Real.exp (-(u ^ 2 / 2)) := by
    simp only [gaussV_def]; congr 1; rw [hv_eq]; norm_num [Rv_def]; ring
  rw [deriv_Rfn_eq, hgauss_eq, hv_eq]; simp only [αP_def, βP_def, Rv_def]
  have h1m : 1 - Real.exp (-(u ^ 2 / 2)) ≤ u ^ 2 / 2 := by
    linarith [Real.add_one_le_exp (-(u ^ 2 / 2))]
  have hge0 : (0 : ℝ) ≤ 3 / 10 - u / 1000 := by linarith [(abs_le.mp hu_bd).2]
  have hp_pos : (0 : ℝ) ≤ (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by
    have : (0 : ℝ) ≤ 3 / 10 + (249 / 2000) * u := by linarith [(abs_le.mp hu_bd).1]
    nlinarith [sq_nonneg u]
  have hgp : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ht1 := mul_le_mul_of_nonneg_left h1m hge0
  have ht2 := mul_le_mul_of_nonneg_left hgp hp_pos
  have h1 : (3 / 10 - u / 1000) * (u ^ 2 / 2) ≤ (301 / 2000) * u ^ 2 := by
    have : 3 / 10 - u / 1000 ≤ 301 / 1000 := by linarith [(abs_le.mp hu_bd).1]
    nlinarith [sq_nonneg u]
  have h2 : (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 ≤ (34 / 100) * u ^ 2 := by
    have : 3 / 10 + (249 / 2000) * u ≤ 34 / 100 := by linarith [(abs_le.mp hu_bd).2]
    nlinarith [sq_nonneg u]
  have hrew : 3 / 10 / (1 / 1000) ^ 2 * (u / 1000) ^ 2 +
      249 / 2 / (1 / 1000) ^ 2 * (u / 1000) ^ 3 = (3 / 10) * u ^ 2 + (249 / 2000) * u ^ 3 := by ring
  rw [hrew]; linarith [sq_nonneg u]

private lemma Rfn_diff_ge {vx vz : ℝ} (hx : -(37 / 10000) ≤ vx) (hxz : vx ≤ vz)
    (hz : vz ≤ 37 / 10000) : 4700 * (vz ^ 3 - vx ^ 3) ≤ Rfn vz - Rfn vx := by
  let g : ℝ → ℝ := fun v ↦ Rfn v - 4700 * v ^ 3
  have hg : ∀ v : ℝ, HasDerivAt g (αP - v - bumpVDeriv v - 14100 * v ^ 2) v := fun v ↦
    ((hasDerivAt_Rfn v).sub ((hasDerivAt_pow 3 v).const_mul 4700)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc (-(37 / 10000)) (37 / 10000)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun v _ ↦ (hg v).continuousAt.continuousWithinAt)
      (fun v _ ↦ (hg v).differentiableAt.differentiableWithinAt) fun v hv ↦ by
        rw [interior_Icc] at hv; rw [(hg v).deriv]
        linarith [deriv_Rfn_ge (abs_le.mpr ⟨hv.1.le, hv.2.le⟩)]
  have hle := hmono ⟨hx, hxz.trans hz⟩ ⟨hx.trans hxz, hz⟩ hxz
  simp only [g] at hle; linarith

private lemma Rfn_zero : Rfn 0 = 0 := by simp [Rfn, bumpV_def, polyV_def, gaussV_def]

private lemma Rfn_nonneg_of_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 37 / 10000) : 0 ≤ Rfn v := by
  have := Rfn_diff_ge (by norm_num) hv0 hv1; rw [Rfn_zero] at this
  linarith [pow_nonneg hv0 3]

private lemma Rfn_ge_of_nonpos {v : ℝ} (hv0 : -(1 / 3500) ≤ v) (hv1 : v ≤ 0) :
    165000 * v ^ 3 ≤ Rfn v := by
  let g : ℝ → ℝ := fun t ↦ 165000 * t ^ 3 - Rfn t
  have hg : ∀ t : ℝ, HasDerivAt g (495000 * t ^ 2 - (αP - t - bumpVDeriv t)) t := fun t ↦
    (((hasDerivAt_pow 3 t).const_mul 165000).sub (hasDerivAt_Rfn t)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc (-(1 / 3500)) 0) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg t).deriv]
        exact sub_nonneg.mpr (deriv_Rfn_le (abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩))
  have hle := hmono ⟨hv0, hv1⟩ ⟨by norm_num, le_rfl⟩ hv1
  simp only [g, Rfn_zero] at hle; linarith

private lemma smallBall_vx_lt_vz_bound {sz sx vz vx δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_small : δ < 1 / 1000) (hsz_vz_sq : sz ^ 2 + vz ^ 2 < 9 / 2000000)
    (hd_sq : (sz - sx) ^ 2 + (vz - vx) ^ 2 = 2 * δ ^ 2) (hv_lt : vx < vz)
    (hD_pos : 0 < gaussS sz * bumpV vz - gaussS sx * bumpV vx - δ ^ 2) :
    (gaussS sz * bumpV vz - gaussS sx * bumpV vx - δ ^ 2) ^ 2 ≤
      4 * δ ^ 2 * (gap0 - gaussS sz * bumpV vz) := by
  set ds := sz - sx; set dv := vz - vx
  have hdv_pos : 0 < dv := sub_pos.mpr hv_lt
  have hsz_abs : |sz| < 22 / 10000 := by
    have hsq : sz ^ 2 < (22 / 10000 : ℝ) ^ 2 := by nlinarith only [hsz_vz_sq, sq_nonneg vz]
    exact abs_lt.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hvz_abs : |vz| < 22 / 10000 := by
    have hsq : vz ^ 2 < (22 / 10000 : ℝ) ^ 2 := by nlinarith only [hsz_vz_sq, sq_nonneg sz]
    exact abs_lt.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hds_abs : |ds| < 15 / 10000 := by
    have hδ2 := pow_lt_pow_left₀ hδ_small hδ_pos.le two_ne_zero
    have hsq : ds ^ 2 < (15 / 10000 : ℝ) ^ 2 := by nlinarith only [hd_sq, sq_nonneg dv, hδ2]
    exact abs_lt.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hdv_abs : |dv| < 15 / 10000 := by
    have hδ2 := pow_lt_pow_left₀ hδ_small hδ_pos.le two_ne_zero
    have hsq : dv ^ 2 < (15 / 10000 : ℝ) ^ 2 := by nlinarith only [hd_sq, sq_nonneg ds, hδ2]
    exact abs_lt.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hvx_abs : |vx| ≤ 37 / 10000 := by
    have : vx = vz - dv := by simp [dv]
    rw [abs_le]; constructor <;> linarith [(abs_lt.mp hvz_abs).1, (abs_lt.mp hvz_abs).2,
      (abs_lt.mp hdv_abs).1, (abs_lt.mp hdv_abs).2]
  set g := gaussS sz; set E := 1 - g; set S := |sz|; set D := |ds|; set V := dv
  have hS_sq : S ^ 2 = sz ^ 2 := sq_abs sz
  have hD_sq : D ^ 2 = ds ^ 2 := sq_abs ds
  have hS2_le : S ^ 2 < 9 / 2000000 := by rw [hS_sq]; linarith [sq_nonneg vz]
  have hE_div : E ≤ sz ^ 2 / (2 * Rs ^ 2) := by
    simp only [E, g, gaussS_def]; linarith [Real.add_one_le_exp (-(sz ^ 2 / (2 * Rs ^ 2)))]
  have hdiv_14 : sz ^ 2 / (2 * Rs ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < 2 * Rs ^ 2)]
    have hnum : (1 / 4 : ℝ) * (2 * Rs ^ 2) = 9 / 2000000 := by norm_num [Rs_def]
    linarith only [hS2_le, hS_sq, hnum]
  have hE_le : E ≤ (55556 : ℝ) * S ^ 2 := by
    have h2 : sz ^ 2 / (2 * Rs ^ 2) ≤ (55556 : ℝ) * S ^ 2 := by
      rw [hS_sq, div_le_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < 2 * Rs ^ 2)]
      have hnum : (55556 : ℝ) * (2 * Rs ^ 2) ≥ 1 := by norm_num [Rs_def]
      nlinarith only [sq_nonneg sz, hnum]
    exact hE_div.trans h2
  have hE_ge : (48611 : ℝ) * S ^ 2 ≤ E := by
    have hdiv_nn : 0 ≤ sz ^ 2 / (2 * Rs ^ 2) :=
      div_nonneg (sq_nonneg sz) (by norm_num [Rs_def] : (0 : ℝ) ≤ 2 * Rs ^ 2)
    have h1 := exp_neg_le_one_sub_add hdiv_nn
    have h2 : sz ^ 2 / (2 * Rs ^ 2) * (7 / 8) ≤ E := by
      have hsq_le : (sz ^ 2 / (2 * Rs ^ 2)) ^ 2 / 2 ≤ (sz ^ 2 / (2 * Rs ^ 2)) / 8 := by
        nlinarith only [hdiv_14, hdiv_nn]
      simp only [E, g, gaussS_def] at *; linarith only [h1, hsq_le]
    have h3 : (48611 : ℝ) * S ^ 2 ≤ sz ^ 2 / (2 * Rs ^ 2) * (7 / 8) := by
      rw [hS_sq, ← mul_div_right_comm, le_div_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < 2 * Rs ^ 2)]
      have hnum : (48611 : ℝ) * (2 * Rs ^ 2) ≤ 7 / 8 := by norm_num [Rs_def]
      nlinarith only [sq_nonneg sz, hnum]
    exact h3.trans h2
  have hE_bd : 0 ≤ E ∧ E ≤ 1 / 4 := ⟨sub_nonneg.mpr (gaussS_le_one sz), hE_div.trans hdiv_14⟩
  have hg_bd : 3 / 4 ≤ g ∧ g ≤ 1 := ⟨by linarith [hE_bd.2], gaussS_le_one sz⟩
  have hgs_diff : |gaussS sz - gaussS sx| * bumpV vx ≤ 47 * S * D + 47 * D ^ 2 := by
    have h1 := mul_le_mul (abs_gaussS_sub_le sz sx) (bumpV_le vx) (bumpV_pos _).le (by positivity)
    have h2 : (S + D) / Rs ^ 2 * D * (42 / 100000) ≤ 47 * S * D + 47 * D ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < Rs ^ 2)]
      have h3 : (42 : ℝ) / 100000 ≤ 47 * Rs ^ 2 := by norm_num [Rs_def]
      have hSD : 0 ≤ (S + D) * D :=
        mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      calc (S + D) * D * (42 / 100000)
          ≤ (S + D) * D * (47 * Rs ^ 2) := mul_le_mul_of_nonneg_left h3 hSD
        _ = (47 * S * D + 47 * D ^ 2) * Rs ^ 2 := by ring
    exact h1.trans h2
  have hR_diff : 3500 * vz ^ 2 * V ≤ Rfn vz - Rfn vx := by
    have h1 := Rfn_diff_ge (abs_le.mp hvx_abs).1 hv_lt.le
      ((abs_lt.mp hvz_abs).2.le.trans (by norm_num))
    have h2 : vz ^ 3 - vx ^ 3 = V * ((3 / 4) * vz ^ 2 + (vx + vz / 2) ^ 2) := by
      simp only [V, dv]; ring
    nlinarith only [h1, h2, sq_nonneg (vx + vz / 2), hdv_pos]
  have hbv_eq : ∀ w, bumpV w = aP + αP * w - w ^ 2 / 2 - Rfn w := fun w ↦ by simp only [Rfn]; ring
  have hbv_diff : bumpV vz - bumpV vx ≤ (αP - vz - 3500 * vz ^ 2) * V + V ^ 2 / 2 := by
    rw [hbv_eq vz, hbv_eq vx]
    have : αP * vz - vz ^ 2 / 2 - (αP * vx - vx ^ 2 / 2) = αP * V - vz * V + V ^ 2 / 2 := by
      simp only [V, dv]; ring
    linarith
  set Bv := if vz ≤ -(1 / 3500) then αP else αP - vz - 3500 * vz ^ 2
  set Lv := if vz ≤ -(1 / 3500) then (0 : ℝ) else
    if vz ≤ 0 then αP * vz - vz ^ 2 / 2 - 165000 * vz ^ 3 else αP * vz - vz ^ 2 / 2
  have hBv_ge : αP - vz - 3500 * vz ^ 2 ≤ Bv := by
    dsimp only [Bv]
    split_ifs with h
    · simp only [αP_def]
      have hmul : 0 ≤ vz * (1 + 3500 * vz) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by linarith only [h])
      have hid : (3 / 10 : ℝ) - (3 / 10 - vz - 3500 * vz ^ 2) = vz * (1 + 3500 * vz) := by ring
      linarith only [hmul, hid]
    · exact le_rfl
  have hBv_bd : 0 ≤ Bv ∧ Bv ≤ 3001 / 10000 := by
    dsimp only [Bv]
    split_ifs with h
    · norm_num [αP_def]
    · simp only [αP_def]
      have hvz_lt : vz < 22 / 10000 := (abs_lt.mp hvz_abs).2
      have hvz_gt : -(22 / 10000) < vz := (abs_lt.mp hvz_abs).1
      have hvz_sq : vz ^ 2 ≤ (22 / 10000) ^ 2 := by nlinarith only [hvz_lt, hvz_gt]
      exact ⟨by linarith only [hvz_lt, hvz_sq], by linarith only [sq_nonneg (7000 * vz + 1)]⟩
  have hbv_up : bumpV vz ≤ aP + Lv := by
    dsimp only [Lv]
    split_ifs with h1 h2
    · simpa using bumpV_le_aP_of_nonpos (h1.trans (by norm_num))
    · rw [hbv_eq vz]; linarith [Rfn_ge_of_nonpos (lt_of_not_ge h1).le h2]
    · rw [hbv_eq vz]
      linarith [Rfn_nonneg_of_nonneg (lt_of_not_ge h2).le (by linarith [(abs_lt.mp hvz_abs).2])]
  set B := g * Bv * V + 47 * S * D + 47 * D ^ 2
  have hB_le : gaussS sz * bumpV vz - gaussS sx * bumpV vx - δ ^ 2 ≤ B := by
    have hrew : gaussS sz * bumpV vz - gaussS sx * bumpV vx =
        g * (bumpV vz - bumpV vx) + (gaussS sz - gaussS sx) * bumpV vx := by simp [g]; ring
    have h_g : g * (bumpV vz - bumpV vx) - δ ^ 2 ≤ g * Bv * V := by
      have h1 := mul_le_mul_of_nonneg_left hbv_diff (gaussS_pos sz).le
      have h2 : g * (V ^ 2 / 2) - δ ^ 2 ≤ 0 := by
        have := mul_le_of_le_one_left (by positivity : 0 ≤ V ^ 2 / 2) hg_bd.2
        linarith [sq_nonneg ds, hd_sq]
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBv_ge (gaussS_pos sz).le) hdv_pos.le
      linarith
    have h_s : (gaussS sz - gaussS sx) * bumpV vx ≤ 47 * S * D + 47 * D ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (bumpV_pos _)]; exact hgs_diff)
    linarith
  have hrhs_low : (D ^ 2 + V ^ 2) * (αP ^ 2 + 2 * E * aP - 2 * g * Lv) ≤
      4 * δ ^ 2 * (gap0 - gaussS sz * bumpV vz) := by
    have h1 : αP ^ 2 + 2 * E * aP - 2 * g * Lv ≤ 2 * (gap0 - gaussS sz * bumpV vz) := by
      have hE : g = 1 - E := by simp [E]
      have hgap : gap0 = αP ^ 2 / 2 + aP := by norm_num [gap0_def, αP_def, aP_def]
      have h2 := mul_le_mul_of_nonneg_left hbv_up (gaussS_pos sz).le
      change g * bumpV vz ≤ g * (aP + Lv) at h2
      have hE2 : 2 * E * aP = 2 * aP - 2 * g * aP := by rw [hE]; ring
      have h2' : 2 * g * bumpV vz ≤ 2 * g * aP + 2 * g * Lv := by linarith only [h2]
      linarith only [hgap, hE2, h2']
    rw [show D ^ 2 + V ^ 2 = 2 * δ ^ 2 by rw [hD_sq]; exact hd_sq]
    nlinarith only [h1, sq_nonneg δ]
  have hV_coeff : 7569 * S ^ 2 ≤ αP ^ 2 - g ^ 2 * Bv ^ 2 + 2 * E * aP - 2 * g * Lv := by
    have h1mg2 : (7656 : ℝ) * S ^ 2 ≤ (1 - g ^ 2) * αP ^ 2 := by
      rw [show 1 - g ^ 2 = E * (2 - E) by simp [E]; ring]
      have hmul := mul_le_mul hE_ge (by linarith [hE_bd.2] : (7 / 4 : ℝ) ≤ 2 - E)
        (by norm_num) (by linarith [hE_bd.2])
      have hnum : (7656 : ℝ) ≤ 48611 * (7 / 4) * αP ^ 2 := by norm_num [αP_def]
      nlinarith only [hmul, hnum, sq_nonneg S, sq_nonneg αP]
    have haP_nn : (0 : ℝ) ≤ aP := by norm_num [aP_def]
    dsimp only [Bv, Lv]; split_ifs with h1 h2
    · have hid : αP ^ 2 - g ^ 2 * αP ^ 2 = (1 - g ^ 2) * αP ^ 2 := by ring
      have hEa := mul_nonneg hE_bd.1 haP_nn
      linarith only [h1mg2, hid, hEa, sq_nonneg S]
    · have hvz_ge : -(1 / 3500) < vz := lt_of_not_ge h1
      have h320 : -(95 : ℝ) * g * vz ^ 2 ≤ 330000 * g * vz ^ 3 := by
        have hlin : -(95 : ℝ) ≤ 330000 * vz := by linarith only [hvz_ge]
        have hgv2 : 0 ≤ g * vz ^ 2 := mul_nonneg (by linarith only [hg_bd.1]) (sq_nonneg vz)
        nlinarith only [hlin, hgv2]
      have hsq_v : (vz + 3500 * vz ^ 2) ^ 2 ≤ vz ^ 2 := by
        have h1' : -1 ≤ 3500 * vz := by linarith only [hvz_ge]
        have h2' : 3500 * vz ≤ 0 := by linarith only [h2]
        have hsq1 : (1 + 3500 * vz) ^ 2 ≤ 1 := by nlinarith only [h1', h2']
        have hid : (vz + 3500 * vz ^ 2) ^ 2 = vz ^ 2 * (1 + 3500 * vz) ^ 2 := by ring
        nlinarith only [hsq1, hid, sq_nonneg vz]
      have hgvz : 0 ≤ g * (g - 1) * vz := by
        have h1' : 0 ≤ (g - 1) * vz :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith only [hg_bd.2]) h2
        rw [mul_assoc]
        exact mul_nonneg (by linarith only [hg_bd.1]) h1'
      have hgsq : g ^ 2 * (vz + 3500 * vz ^ 2) ^ 2 ≤ g ^ 2 * vz ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_v (sq_nonneg g)
      have hgpoly : 0 ≤ (2099 * g ^ 2 - 94 * g) * vz ^ 2 :=
        mul_nonneg (by nlinarith only [hg_bd.1]) (sq_nonneg vz)
      simp only [αP_def] at *
      have hEa := mul_nonneg hE_bd.1 haP_nn
      have hid : (3 / 10 : ℝ) ^ 2 - g ^ 2 * (3 / 10 - vz - 3500 * vz ^ 2) ^ 2 + 2 * E * aP -
            2 * g * (3 / 10 * vz - vz ^ 2 / 2 - 165000 * vz ^ 3) =
          (1 - g ^ 2) * (3 / 10) ^ 2 + 2 * E * aP + (3 / 5) * (g * (g - 1) * vz) +
            (g ^ 2 * vz ^ 2 - g ^ 2 * (vz + 3500 * vz ^ 2) ^ 2) +
            (2099 * g ^ 2 - 94 * g) * vz ^ 2 + (330000 * g * vz ^ 3 + 95 * g * vz ^ 2) := by
        ring
      linarith only [hid, h1mg2, hEa, hgvz, hgsq, hgpoly, h320, sq_nonneg S]
    · have hvz_pos : 0 < vz := lt_of_not_ge h2
      have hE_v : -(74 : ℝ) * S ^ 2 ≤ -2 * g * (1 - g) * αP * vz := by
        have hα : αP = 3 / 10 := αP_def
        have hbd : 2 * g * αP * vz ≤ 2 * 1 * (3 / 10) * (22 / 10000) := by
          have hvz_lt := (abs_lt.mp hvz_abs).2
          have hgα : g * αP ≤ 3 / 10 := by nlinarith only [hg_bd.2, hα]
          nlinarith only [hgα, hvz_lt, hvz_pos]
        have hEg : 1 - g = E := by simp [E]
        have hnn_rhs : 0 ≤ 2 * g * αP * vz := by
          have : 0 ≤ g := by linarith only [hg_bd.1]
          have : 0 ≤ αP := by linarith only [hα]
          positivity
        have h1' := mul_le_mul hE_le hbd hnn_rhs (by positivity)
        have hrew : -2 * g * (1 - g) * αP * vz = -(E * (2 * g * αP * vz)) := by rw [hEg]; ring
        linarith only [h1', hrew, sq_nonneg S]
      have h_v2 : 0 ≤ g ^ 2 * (2 * αP * 3500 * vz ^ 2 - (vz + 3500 * vz ^ 2) ^ 2) + g * vz ^ 2 := by
        have hsqv : (vz + 3500 * vz ^ 2) ^ 2 ≤ 100 * vz ^ 2 := by
          have hvz_lt := (abs_lt.mp hvz_abs).2
          have h100 : (1 + 3500 * vz) ^ 2 ≤ 100 := by nlinarith only [hvz_lt, hvz_pos]
          have hid : (vz + 3500 * vz ^ 2) ^ 2 = vz ^ 2 * (1 + 3500 * vz) ^ 2 := by ring
          nlinarith only [h100, hid, sq_nonneg vz]
        simp only [αP_def] at *
        nlinarith only [hsqv, sq_nonneg vz, hg_bd.1, hg_bd.2]
      simp only [αP_def] at *
      have hEa := mul_nonneg hE_bd.1 haP_nn
      nlinarith only [h1mg2, hE_v, h_v2, hEa, sq_nonneg S, sq_nonneg vz]
  have hD_coeff : 885 / 10000 ≤ αP ^ 2 + 2 * E * aP - 2 * g * Lv := by
    have haP_nn : (0 : ℝ) ≤ aP := by norm_num [aP_def]
    have hEa := mul_nonneg hE_bd.1 haP_nn
    have hα2 : (885 : ℝ) / 10000 ≤ αP ^ 2 := by norm_num [αP_def]
    by_cases h1 : vz ≤ -(1 / 3500)
    · have hLv0 : Lv = 0 := by dsimp only [Lv]; split_ifs; rfl
      rw [hLv0, mul_zero, sub_zero]; linarith only [hα2, hEa]
    · by_cases h2 : vz ≤ 0
      · have hLv_eq : Lv = αP * vz - vz ^ 2 / 2 - 165000 * vz ^ 3 := by
          dsimp only [Lv]; split_ifs; rfl
        have hLv_le : Lv ≤ 0 := by
          have h3 : 165000 * vz ^ 2 ≤ αP := by
            have hvz_ge : -(1 / 3500) < vz := lt_of_not_ge h1
            norm_num [αP_def]; nlinarith only [hvz_ge, h2]
          have hid : Lv = vz * (αP - 165000 * vz ^ 2) - vz ^ 2 / 2 := by rw [hLv_eq]; ring
          have hmul : vz * (αP - 165000 * vz ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr h3)
          linarith only [hid, hmul, sq_nonneg vz]
        have hgLv : 0 ≤ -2 * g * Lv := by nlinarith only [hg_bd.1, hLv_le]
        linarith only [hα2, hEa, hgLv]
      · have hLv_eq : Lv = αP * vz - vz ^ 2 / 2 := by dsimp only [Lv]; split_ifs; rfl
        have hvz_pos : 0 < vz := lt_of_not_ge h2
        have hLv_bd : Lv ≤ αP * vz := by rw [hLv_eq]; linarith only [sq_nonneg vz]
        have hα : αP = 3 / 10 := αP_def
        have hvz_lt := (abs_lt.mp hvz_abs).2
        have h2' : αP * vz ≤ (3 / 10) * (22 / 10000) := by
          rw [hα]; exact mul_le_mul_of_nonneg_left hvz_lt.le (by norm_num)
        have hnn_av : 0 ≤ αP * vz := mul_nonneg (by linarith only [hα]) hvz_pos.le
        have hbd : g * (αP * vz) ≤ 1 * ((3 / 10) * (22 / 10000)) :=
          mul_le_mul hg_bd.2 h2' hnn_av zero_le_one
        have hgLv : 2 * g * Lv ≤ 2 * (1 * ((3 / 10) * (22 / 10000))) := by
          nlinarith only [hLv_bd, hg_bd.1, hbd]
        have hα2' : (885 : ℝ) / 10000 + 2 * (1 * ((3 / 10) * (22 / 10000))) ≤ αP ^ 2 := by
          norm_num [αP_def]
        linarith only [hα2', hEa, hgLv]
  have hSOS : B ^ 2 ≤ (D ^ 2 + V ^ 2) * (αP ^ 2 + 2 * E * aP - 2 * g * Lv) := by
    have h_cross : 2 * g * Bv * 47 ≤ 29 := by
      nlinarith only [hg_bd.1, hg_bd.2, hBv_bd.1, hBv_bd.2]
    have hcs_VD : 29 * V + 4418 * (22 / 10000) * D ≤ 45 / 1000 := by
      have h1 : (29 * V + 4418 * (22 / 10000) * D) ^ 2 ≤
          (29 ^ 2 + (4418 * (22 / 10000)) ^ 2) * (V ^ 2 + D ^ 2) := by
        nlinarith only [sq_nonneg (29 * D - 4418 * (22 / 10000) * V)]
      have h2 : V ^ 2 + D ^ 2 < 1 / 500000 := by
        have hδ2 := pow_lt_pow_left₀ hδ_small hδ_pos.le two_ne_zero
        linarith only [hd_sq, hD_sq, hδ2]
      have h3 : (29 * V + 4418 * (22 / 10000) * D) ^ 2 ≤ (45 / 1000 : ℝ) ^ 2 := by
        have hnum : (29 ^ 2 + (4418 * (22 / 10000)) ^ 2) * (1 / 500000 : ℝ) ≤
            (45 / 1000) ^ 2 := by norm_num
        nlinarith only [h1, h2, hnum]
      nlinarith only [h3, abs_nonneg ds, hdv_pos]
    have hS2_45 : S ^ 2 ≤ 45 / 10000000 := by linarith only [hS2_le]
    have hD2_20 : D ^ 2 ≤ 1 / 500000 := by
      have hδ2 := pow_lt_pow_left₀ hδ_small hδ_pos.le two_ne_zero
      linarith only [sq_nonneg V, hD_sq, hd_sq, hδ2]
    have h_sq1 : 0 ≤ (87 * S * V - (29 / 174 : ℝ) * D) ^ 2 := sq_nonneg _
    have h_D_rem : (29 / 174 : ℝ) ^ 2 + 29 * V + (47 * S + 47 * D) ^ 2 ≤ 885 / 10000 := by
      have h_exp : (47 * S + 47 * D) ^ 2 = 2209 * S ^ 2 + 4418 * S * D + 2209 * D ^ 2 := by ring
      have h_sd : 4418 * S * D ≤ 4418 * (22 / 10000) * D := by
        nlinarith only [abs_nonneg ds, hsz_abs]
      linarith only [h_exp, h_sd, hS2_45, hD2_20, hcs_VD]
    have hB_exp : B ^ 2 = g ^ 2 * Bv ^ 2 * V ^ 2 + 2 * g * Bv * 47 * S * D * V +
        2 * g * Bv * 47 * V * D ^ 2 + (47 * S + 47 * D) ^ 2 * D ^ 2 := by simp only [B]; ring
    have hcross_term : 2 * g * Bv * 47 * S * D * V ≤ 29 * S * D * V := by
      have hSDV : 0 ≤ S * D * V :=
        mul_nonneg (mul_nonneg (abs_nonneg sz) (abs_nonneg ds)) hdv_pos.le
      nlinarith only [h_cross, hSDV]
    have hVD2_term : 2 * g * Bv * 47 * V * D ^ 2 ≤ 29 * V * D ^ 2 := by
      have hVD2 : 0 ≤ V * D ^ 2 := mul_nonneg hdv_pos.le (sq_nonneg D)
      nlinarith only [h_cross, hVD2]
    rw [hB_exp]
    have hV2_le := mul_le_mul_of_nonneg_left hV_coeff (sq_nonneg V)
    have hD2_le := mul_le_mul_of_nonneg_left hD_coeff (sq_nonneg D)
    nlinarith only [hV2_le, hD2_le, hcross_term, hVD2_term, h_sq1, h_D_rem, sq_nonneg D,
      sq_nonneg V]
  exact (pow_le_pow_left₀ hD_pos.le hB_le 2).trans (hSOS.trans hrhs_low)

private lemma tripleGap_outer_bound {x z : EuclideanSpace ℝ (Fin 2)}
    (hδ_pos : 0 < ‖x - z‖) (hδ_small : ‖x - z‖ < 1 / 1000)
    (hz_outer : 15 / 10000 ≤ ‖z - z₀‖)
    (hχz_eq : χSym z = χ₀ z) (hχx_eq : χSym x = χ₀ x)
    (hD_pos : 0 < χSym z - χSym x - ‖x - z‖ ^ 2) :
    (χSym z - χSym x - ‖x - z‖ ^ 2) ^ 2 ≤ 4 * ‖x - z‖ ^ 2 * (gap0 - χSym z) := by
  set δ := ‖x - z‖
  let γ : ℝ → ℝ := fun r ↦ χ₀ (x + r • (z - x))
  have hγ : ∀ r : ℝ, HasDerivAt γ (fderiv ℝ χ₀ (x + r • (z - x)) (z - x)) r := fun r ↦ by
    change HasDerivAt (χ₀ ∘ fun r ↦ x + r • (z - x)) _ r
    exact (contDiff_χ₀.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const (z - x)).const_add x)
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := exists_hasDerivAt_eq_slope γ
    (fun r ↦ fderiv ℝ χ₀ (x + r • (z - x)) (z - x)) zero_lt_one
    (fun r _ ↦ (hγ r).continuousAt.continuousWithinAt) (fun r _ ↦ hγ r)
  set ξ := x + r₀ • (z - x)
  have hξ_slope : χSym z - χSym x = fderiv ℝ χ₀ ξ (z - x) := by
    rw [hχz_eq, hχx_eq]; simpa [γ] using hr₀_eq.symm
  have hξ_dist : 5 / 10000 ≤ ‖ξ - z₀‖ := by
    have h1 : ξ - z = -(1 - r₀) • (z - x) := by simp only [ξ]; module
    have h2 : ‖ξ - z‖ ≤ δ := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos (sub_pos.mpr hr₀.2)),
        neg_neg, norm_sub_rev]
      nlinarith only [hr₀.1, hr₀.2, hδ_pos]
    have htri : ‖z - z₀‖ ≤ ‖ξ - z‖ + ‖ξ - z₀‖ := by
      simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (z - ξ) (ξ - z₀)
    linarith only [hz_outer, hδ_small, h2, htri]
  have hξ_in : ‖ξ - z₀‖ < Rcut := by
    by_contra hge; push Not at hge
    have hcut_le : cutoffArg ξ ≤ 0 := by
      simp only [cutoffArg_def]; have := pow_le_pow_left₀ (by norm_num [Rcut_def]) hge 2
      rw [sub_nonpos, le_div_iff₀ (by norm_num [Rcut_def] : (0 : ℝ) < Rcut ^ 2)]; linarith
    have hdst0 : deriv Real.smoothTransition (cutoffArg ξ) = 0 := by
      rw [(hasDerivAt_smoothTransition (cutoffArg ξ)).deriv,
        expNegInvGlue.zero_of_nonpos hcut_le]; ring
    have hfd0 : fderiv ℝ χ₀ ξ = 0 := by
      rw [(hasFDerivAt_χ₀ ξ).fderiv, Real.smoothTransition.zero_of_nonpos hcut_le, hdst0]; simp
    rw [hfd0, zero_apply] at hξ_slope; linarith [sq_pos_of_pos hδ_pos]
  have hzx_norm : ‖z - x‖ = δ := norm_sub_rev z x
  have hbd_lin : (fderiv ℝ χ₀ ξ (z - x)) ^ 2 ≤ (178 / 1000) * δ ^ 2 := by
    rcases le_or_gt (‖ξ - z₀‖ ^ 2) (Rcut ^ 2 / 2) with h_core | h_ann
    · have hst_eq : Real.smoothTransition (cutoffArg ξ) = 1 := cutoff_eq_one_of_sq_le h_core
      have hdst0 : deriv Real.smoothTransition (cutoffArg ξ) = 0 := by
        rw [(hasDerivAt_smoothTransition (cutoffArg ξ)).deriv]
        have h1mc : 1 - cutoffArg ξ ≤ 0 := by
          simp only [cutoffArg_def]
          have hdiv : 2 * ‖ξ - z₀‖ ^ 2 / Rcut ^ 2 ≤ 1 :=
            (div_le_one (by norm_num [Rcut_def] : (0 : ℝ) < Rcut ^ 2)).mpr (by linarith)
          linarith
        simp [expNegInvGlue.zero_of_nonpos h1mc]
      rw [(hasFDerivAt_χ₀ ξ).fderiv, hdst0, hst_eq]
      simp only [zero_mul, zero_smul, zero_add, one_mul, add_apply, smul_apply, smul_eq_mul]
      set ds := -(sCoord ξ / Rs ^ 2) * gaussS (sCoord ξ) * bumpV (vCoord ξ)
      set dv := gaussS (sCoord ξ) * bumpVDeriv (vCoord ξ)
      have hsv_norm : sLin (z - x) ^ 2 + vLin (z - x) ^ 2 = 2 * δ ^ 2 := by
        have := (EuclideanSpace.norm_sq_eq (z - x)).symm
        rw [sLin_apply, vLin_apply]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at this
        rw [hzx_norm] at this; linarith only [this]
      have hcs : (ds * sLin (z - x) + dv * vLin (z - x)) ^ 2 ≤
          (ds ^ 2 + dv ^ 2) * (2 * δ ^ 2) := by
        rw [← hsv_norm]
        nlinarith only [sq_nonneg (ds * vLin (z - x) - dv * sLin (z - x))]
      have hc_sq : ds ^ 2 + dv ^ 2 ≤ 89 / 1000 := by
        set st := sCoord ξ / Rs; set u := 1000 * vCoord ξ
        have hst_sq : 18 * st ^ 2 + 2 * u ^ 2 ≥ 1 := by
          have h1 := pow_le_pow_left₀ (by norm_num) hξ_dist 2; rw [norm_sub_z₀_sq] at h1
          have hs_eq : sCoord ξ ^ 2 = 9 / 1000000 * st ^ 2 := by simp [st, Rs_def]; ring
          have hv_eq : vCoord ξ ^ 2 = 1 / 1000000 * u ^ 2 := by simp [u]; ring
          linarith only [h1, hs_eq, hv_eq]
        have hgs_eq : gaussS (sCoord ξ) ^ 2 = (Real.exp (st ^ 2))⁻¹ := by
          simp only [gaussS_def, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1
          simp only [st, Rs_def]; ring
        have hds_le : ds ^ 2 ≤ (196 / 10000) * st ^ 2 * (Real.exp (st ^ 2))⁻¹ := by
          have h1 : ds = -(st / Rs * bumpV (vCoord ξ)) * gaussS (sCoord ξ) := by
            simp only [ds, st, Rs_def]; ring
          have h2 : (st / Rs * bumpV (vCoord ξ)) ^ 2 ≤ (196 / 10000) * st ^ 2 := by
            have hb2 : bumpV (vCoord ξ) ^ 2 ≤ (42 / 100000) ^ 2 :=
              pow_le_pow_left₀ (bumpV_pos _).le (bumpV_le _) 2
            have hdiv : (bumpV (vCoord ξ) / Rs) ^ 2 ≤ 196 / 10000 := by
              rw [div_pow, div_le_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < Rs ^ 2)]
              have hnum : (42 / 100000 : ℝ) ^ 2 = 196 / 10000 * Rs ^ 2 := by norm_num [Rs_def]
              linarith only [hb2, hnum]
            rw [show st / Rs * bumpV (vCoord ξ) = (bumpV (vCoord ξ) / Rs) * st by ring, mul_pow]
            exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg st)
          rw [h1, mul_pow, neg_sq, hgs_eq]
          exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_pos _).le)
        rcases le_or_gt (1 / 2) |u| with hu_half | hu_small
        · have hdv_le : dv ^ 2 ≤ (841 / 10000) * (Real.exp (st ^ 2))⁻¹ := by
            have hb2 : bumpVDeriv (vCoord ξ) ^ 2 ≤ 841 / 10000 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (abs_bumpVDeriv_le_of_half hu_half) 2
              rw [sq_abs] at this; norm_num at this; exact this
            rw [show dv ^ 2 =
              bumpVDeriv (vCoord ξ) ^ 2 * gaussS (sCoord ξ) ^ 2 by simp [dv]; ring,
              hgs_eq]
            exact mul_le_mul_of_nonneg_right hb2 (inv_nonneg.mpr (Real.exp_pos _).le)
          have hexp1 : 1 + st ^ 2 ≤ Real.exp (st ^ 2) := by
            linarith [Real.add_one_le_exp (st ^ 2)]
          have hle1 : ((196 / 10000) * st ^ 2 + 841 / 10000) * (Real.exp (st ^ 2))⁻¹ ≤
              89 / 1000 := by
            rw [mul_inv_le_iff₀ (Real.exp_pos _)]
            have hlin : (196 / 10000) * st ^ 2 + 841 / 10000 ≤ (89 / 1000) * (1 + st ^ 2) := by
              linarith only [sq_nonneg st]
            exact hlin.trans (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
          linarith only [hds_le, hdv_le, hle1]
        · have hst_16 : 1 / 36 ≤ st ^ 2 := by
            have hu2 : u ^ 2 < 1 / 4 := by
              have := pow_lt_pow_left₀ hu_small (abs_nonneg _) two_ne_zero
              rw [sq_abs] at this; norm_num at this; exact this
            linarith only [hst_sq, hu2]
          have hdv_le : dv ^ 2 ≤ (90601 / 1000000) * (Real.exp (st ^ 2))⁻¹ := by
            have hb2 : bumpVDeriv (vCoord ξ) ^ 2 ≤ 90601 / 1000000 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (abs_bumpVDeriv_le (vCoord ξ)) 2
              rw [sq_abs] at this; norm_num at this; exact this
            rw [show dv ^ 2 =
              bumpVDeriv (vCoord ξ) ^ 2 * gaussS (sCoord ξ) ^ 2 by simp [dv]; ring,
              hgs_eq]
            exact mul_le_mul_of_nonneg_right hb2 (inv_nonneg.mpr (Real.exp_pos _).le)
          have hexp2 := exp_ge_taylor2 (sq_nonneg st)
          have hle3 : ((196 / 10000) * st ^ 2 + 90601 / 1000000) * (Real.exp (st ^ 2))⁻¹ ≤
              89 / 1000 := by
            rw [mul_inv_le_iff₀ (Real.exp_pos _)]
            have hsq2 : (1 / 36 : ℝ) ^ 2 ≤ (st ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hst_16 2
            have hquad : (196 / 10000) * st ^ 2 + 90601 / 1000000 ≤
                (89 / 1000) * (1 + st ^ 2 + (st ^ 2) ^ 2 / 2) := by
              linarith only [hst_16, hsq2]
            exact hquad.trans (mul_le_mul_of_nonneg_left hexp2 (by norm_num))
          linarith only [hds_le, hdv_le, hle3]
      nlinarith only [hcs, hc_sq, sq_nonneg δ]
    · have hann := fderiv_χ₀_annulus_abs_le hδ_pos.le (by rw [hzx_norm]) h_ann hξ_in
      have h1 : (fderiv ℝ χ₀ ξ (z - x)) ^ 2 ≤ ((3 / 100) * δ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hann 2; rwa [sq_abs] at this
      nlinarith only [h1, sq_nonneg δ]
  have hbd1 : (χSym z - χSym x - δ ^ 2) ^ 2 ≤ (fderiv ℝ χ₀ ξ (z - x)) ^ 2 := by
    rw [← hξ_slope]
    exact pow_le_pow_left₀ hD_pos.le (by linarith [sq_nonneg δ] : χSym z - χSym x - δ ^ 2 ≤
      χSym z - χSym x) 2
  have hrhs : (178 / 1000 : ℝ) * δ ^ 2 ≤ 4 * δ ^ 2 * (gap0 - χSym z) := by
    have hχz_le := χSym_le z
    have hgap_num : (178 / 1000 : ℝ) ≤ 4 * (gap0 - 42 / 100000) := by norm_num [gap0_def]
    nlinarith only [hχz_le, hgap_num, sq_nonneg δ]
  exact hbd1.trans (hbd_lin.trans hrhs)

private lemma tripleGap_inner_bound {x z : EuclideanSpace ℝ (Fin 2)}
    (hδ_pos : 0 < ‖x - z‖) (hδ_small : ‖x - z‖ < 1 / 1000)
    (hz_inner : ‖z - z₀‖ < 15 / 10000)
    (hχz_eq : χSym z = χ₀ z) (hχx_eq : χSym x = χ₀ x)
    (hD_pos : 0 < χSym z - χSym x - ‖x - z‖ ^ 2) :
    (χSym z - χSym x - ‖x - z‖ ^ 2) ^ 2 ≤ 4 * ‖x - z‖ ^ 2 * (gap0 - χSym z) := by
  set δ := ‖x - z‖
  have hz_core : ‖z - z₀‖ ^ 2 ≤ Rcut ^ 2 / 2 := by
    have := pow_lt_pow_left₀ hz_inner (norm_nonneg _) two_ne_zero
    norm_num [Rcut_def] at this ⊢; linarith
  have hx_core : ‖x - z₀‖ ^ 2 ≤ Rcut ^ 2 / 2 := by
    have htri : ‖x - z₀‖ < 25 / 10000 := by
      have h1 : ‖x - z₀‖ ≤ δ + ‖z - z₀‖ := by
        simpa [δ, sub_add_sub_cancel] using norm_add_le (x - z) (z - z₀)
      linarith only [h1, hδ_small, hz_inner]
    have := pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero
    norm_num [Rcut_def] at this ⊢; linarith
  have hχz_prod : χSym z = gaussS (sCoord z) * bumpV (vCoord z) := by
    rw [hχz_eq, χ₀_def, cutoff_eq_one_of_sq_le hz_core, one_mul]
  have hχx_prod : χSym x = gaussS (sCoord x) * bumpV (vCoord x) := by
    rw [hχx_eq, χ₀_def, cutoff_eq_one_of_sq_le hx_core, one_mul]
  set sz := sCoord z; set vz := vCoord z; set sx := sCoord x; set vx := vCoord x
  set ds := sz - sx; set dv := vz - vx
  have hd_sq : ds ^ 2 + dv ^ 2 = 2 * δ ^ 2 := by
    have h3 := (EuclideanSpace.norm_sq_eq (z - x)).symm
    rw [show ds = sLin (z - x) by simp [ds, sz, sx, sCoord_def]; ring,
      show dv = vLin (z - x) by simp [dv, vz, vx, vCoord_def]; ring, sLin_apply, vLin_apply]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h3
    rw [norm_sub_rev z x] at h3; linarith only [h3]
  have hsz_vz_sq : sz ^ 2 + vz ^ 2 < 9 / 2000000 := by
    have h1 := pow_lt_pow_left₀ hz_inner (norm_nonneg _) two_ne_zero
    rw [norm_sub_z₀_sq] at h1
    linarith only [h1]
  have hgs_bv : |gaussS sz - gaussS sx| * bumpV vz ≤ (86 / 1000) * |ds| := by
    have h1 := mul_le_mul (abs_gaussS_sub_le_const sz sx) (bumpV_le vz)
      (bumpV_pos _).le (mul_nonneg (div_nonneg (by norm_num) (by norm_num [Rs_def])) (abs_nonneg _))
    have h2 : (61 / 100) / Rs * |ds| * (42 / 100000) ≤ (86 / 1000) * |ds| := by
      have hnum : (61 / 100 : ℝ) / Rs * (42 / 100000) ≤ 86 / 1000 := by norm_num [Rs_def]
      nlinarith only [hnum, abs_nonneg ds]
    exact h1.trans h2
  rcases le_or_gt vz vx with hv_le | hv_lt
  · have hbv_diff : bumpV vz - bumpV vx ≤ (285 / 1000) * |dv| := by
      rcases eq_or_lt_of_le hv_le with heq | hlt
      · rw [heq, sub_self]; positivity
      · obtain ⟨η, _, hη⟩ := exists_hasDerivAt_eq_slope bumpV _ hlt
          (fun r _ ↦ (hasDerivAt_bumpV r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hasDerivAt_bumpV r)
        have hslope : bumpV vz - bumpV vx = bumpVDeriv η * (vz - vx) := by
          have : vx - vz ≠ 0 := sub_ne_zero.mpr hlt.ne'; rw [hη]; field_simp [this]; ring
        have hdv_abs' : vx - vz = |dv| := by rw [abs_of_nonpos (by linarith : dv ≤ 0)]; simp [dv]
        have := mul_le_mul_of_nonneg_right (bumpVDeriv_ge_neg η) (by linarith : 0 ≤ -(vz - vx))
        linarith only [hslope, hdv_abs', this]
    have hdiff_le : χSym z - χSym x - δ ^ 2 ≤ (86 / 1000) * |ds| + (285 / 1000) * |dv| := by
      rw [hχz_prod, hχx_prod]
      have hrew : gaussS sz * bumpV vz - gaussS sx * bumpV vx =
          (gaussS sz - gaussS sx) * bumpV vz + gaussS sx * (bumpV vz - bumpV vx) := by ring
      have h2 : gaussS sx * (bumpV vz - bumpV vx) ≤ (285 / 1000) * |dv| := by
        rcases le_or_gt (bumpV vz - bumpV vx) 0 with h0 | h0
        · linarith only [mul_nonpos_of_nonneg_of_nonpos (gaussS_pos sx).le h0, abs_nonneg dv]
        · linarith only [mul_le_mul (gaussS_le_one sx) hbv_diff h0.le zero_le_one]
      have h1 : (gaussS sz - gaussS sx) * bumpV vz ≤ (86 / 1000) * |ds| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (bumpV_pos _)]; exact hgs_bv)
      linarith only [hrew, h1, h2, sq_nonneg δ]
    have hsq_bd : (χSym z - χSym x - δ ^ 2) ^ 2 ≤
        ((86 / 1000) ^ 2 + (285 / 1000) ^ 2) * (2 * δ ^ 2) := by
      have h2 : ((86 / 1000) * |ds| + (285 / 1000) * |dv|) ^ 2 ≤
          ((86 / 1000) ^ 2 + (285 / 1000) ^ 2) * (|ds| ^ 2 + |dv| ^ 2) := by
        nlinarith only [sq_nonneg ((86 / 1000) * |dv| - (285 / 1000) * |ds|)]
      rw [sq_abs, sq_abs, hd_sq] at h2
      exact (pow_le_pow_left₀ hD_pos.le hdiff_le 2).trans h2
    have hχz_le := χSym_le z
    have hgap_num : ((86 / 1000 : ℝ) ^ 2 + (285 / 1000) ^ 2) * 2 ≤
        4 * (gap0 - 42 / 100000) := by norm_num [gap0_def]
    nlinarith only [hsq_bd, hχz_le, hgap_num, sq_nonneg δ]
  · by_cases hbv_neg : bumpV vz < bumpV vx
    · have hdiff_le : χSym z - χSym x - δ ^ 2 ≤ (86 / 1000) * |ds| := by
        rw [hχz_prod, hχx_prod]
        have hrew : gaussS sz * bumpV vz - gaussS sx * bumpV vx =
            (gaussS sz - gaussS sx) * bumpV vz + gaussS sx * (bumpV vz - bumpV vx) := by ring
        have h1 : (gaussS sz - gaussS sx) * bumpV vz ≤ (86 / 1000) * |ds| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (bumpV_pos _)]; exact hgs_bv)
        have h2 := mul_nonpos_of_nonneg_of_nonpos (gaussS_pos sx).le (sub_neg.mpr hbv_neg).le
        linarith only [hrew, h1, h2, sq_nonneg δ]
      have hsq_bd : (χSym z - χSym x - δ ^ 2) ^ 2 ≤ (86 / 1000) ^ 2 * (2 * δ ^ 2) := by
        have hpow : ((86 / 1000) * |ds|) ^ 2 = (86 / 1000) ^ 2 * ds ^ 2 := by
          rw [mul_pow, sq_abs]
        exact (pow_le_pow_left₀ hD_pos.le hdiff_le 2).trans
          (by nlinarith only [hpow, sq_nonneg dv, hd_sq])
      have hχz_le := χSym_le z
      have hgap_num : (86 / 1000 : ℝ) ^ 2 * 2 ≤ 4 * (gap0 - 42 / 100000) := by
        norm_num [gap0_def]
      nlinarith only [hsq_bd, hχz_le, hgap_num, sq_nonneg δ]
    · rw [hχz_prod, hχx_prod] at hD_pos ⊢
      exact smallBall_vx_lt_vz_bound hδ_pos hδ_small hsz_vz_sq hd_sq hv_lt hD_pos

private lemma tripleGap_uCounter_le_gap0
    {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ AdmissibleTriples (4 : ℝ) uCounter (-3)) :
    tripleGap uCounter q ≤ gap0 := by
  have hred : ∃ x y z : EuclideanSpace ℝ (Fin 2),
      (x, y, z) ∈ AdmissibleTriples (4 : ℝ) uCounter (-3) ∧
      tripleGap uCounter (x, y, z) = tripleGap uCounter q ∧
      (χSym z = 0 ∨ ‖z - z₀‖ < Rcut) := by
    rcases q with ⟨x, y, z⟩
    by_cases hχz : χSym z = 0
    · exact ⟨x, y, z, hq, rfl, Or.inl hχz⟩
    · have hne0 : ‖z - z₀‖ < Rcut ∨ ‖refl0CLM z - z₀‖ < Rcut ∨ ‖refl1CLM z - z₀‖ < Rcut ∨
          ‖refl0CLM (refl1CLM z) - z₀‖ < Rcut := by
        by_contra hall; push Not at hall
        exact hχz (by simp [χSym_def, χ₀_eq_zero_of_le_norm hall.1, χ₀_eq_zero_of_le_norm hall.2.1,
          χ₀_eq_zero_of_le_norm hall.2.2.1, χ₀_eq_zero_of_le_norm hall.2.2.2])
      rcases hne0 with h | h | h | h
      · exact ⟨x, y, z, hq, rfl, Or.inr h⟩
      · exact ⟨refl0CLM x, refl0CLM y, refl0CLM z, admissible_map_refl0 hq,
          by simp [tripleGap_apply, uCounter_refl0], Or.inr h⟩
      · exact ⟨refl1CLM x, refl1CLM y, refl1CLM z, admissible_map_refl1 hq,
          by simp [tripleGap_apply, uCounter_refl1], Or.inr h⟩
      · exact ⟨refl0CLM (refl1CLM x), refl0CLM (refl1CLM y), refl0CLM (refl1CLM z),
          admissible_map_refl0 (admissible_map_refl1 hq),
          by simp [tripleGap_apply, uCounter_refl0, uCounter_refl1], Or.inr h⟩
  obtain ⟨x, y, z, ⟨_, _, ⟨t, ht, hz⟩, hux⟩, hgap_eq, hcase⟩ := hred
  rw [← hgap_eq]
  refine tripleGap_le_of_quad_bound ht hz hux fun hχz_ne hD_pos ↦ ?_
  have hz_ball : ‖z - z₀‖ < Rcut := hcase.resolve_left hχz_ne
  set δ := ‖x - z‖
  have hδ_pos : 0 < δ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by subst h; exact lt_irrefl _ hux)
  rcases le_or_gt (1 / 1000) δ with hδ_big | hδ_small
  · have hχ_diff : χSym z - χSym x - δ ^ 2 ≤ (419 / 1000) * δ := by
      nlinarith only [χSym_le z, χSym_nonneg x, hδ_big]
    have hsq : (χSym z - χSym x - δ ^ 2) ^ 2 ≤ (419 / 1000) ^ 2 * δ ^ 2 := by
      have := pow_le_pow_left₀ hD_pos.le hχ_diff 2; linarith
    have hrhs : (419 / 1000 : ℝ) ^ 2 * δ ^ 2 ≤ 4 * δ ^ 2 * (gap0 - χSym z) := by
      have hχz_le := χSym_le z
      have hgap_num : (419 / 1000 : ℝ) ^ 2 ≤ 4 * (gap0 - 42 / 100000) := by norm_num [gap0_def]
      nlinarith only [hχz_le, hgap_num, sq_pos_of_pos hδ_pos]
    exact hsq.trans hrhs
  have hz_pos := pos_coords_of_mem_ball_z₀ hz_ball
  have hx_pos : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
    have htri : ‖x - z₀‖ < 21 / 1000 := by
      have h1 : ‖x - z₀‖ ≤ δ + ‖z - z₀‖ := by
        simpa [δ, sub_add_sub_cancel] using norm_add_le (x - z) (z - z₀)
      norm_num [Rcut_def] at hδ_small hz_ball; linarith
    have h0 : |x 0 - z₀ 0| < 21 / 1000 := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - z₀) 0).trans_lt htri
    have h1 : |x 1 - z₀ 1| < 21 / 1000 := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - z₀) 1).trans_lt htri
    rw [abs_lt, z₀_0] at h0; rw [abs_lt, z₀_1] at h1
    exact ⟨by linarith, by linarith⟩
  have hχz_eq : χSym z = χ₀ z :=
    χSym_eq_χ₀_of_pos_coords (by linarith [hz_pos.1]) (by linarith [hz_pos.2])
  have hχx_eq : χSym x = χ₀ x := χSym_eq_χ₀_of_pos_coords hx_pos.1 hx_pos.2
  rcases le_or_gt (15 / 10000) ‖z - z₀‖ with hz_outer | hz_inner
  · exact tripleGap_outer_bound hδ_pos hδ_small hz_outer hχz_eq hχx_eq hD_pos
  · exact tripleGap_inner_bound hδ_pos hδ_small hz_inner hχz_eq hχx_eq hD_pos

/-! ### Maximizing Sequence, Derivatives at `y₀` and `z₀`, and Public Counterexamples -/

private def xSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  z₀ - ((1 / 20000 : ℝ) / ((k : ℝ) + 1)) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))

private def zSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - (1 / 100000 : ℝ) / ((k : ℝ) + 1) ^ 2) • xSeq k +
    ((1 / 100000 : ℝ) / ((k : ℝ) + 1) ^ 2) • y₀

private def qSeq (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (xSeq k, y₀, zSeq k)

private lemma xSeq_norm_sub_z₀ (k : ℕ) : ‖xSeq k - z₀‖ ≤ 1 / 10000 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  set dk := (1 / 20000 : ℝ) / ((k : ℝ) + 1)
  have hdk_pos : 0 < dk := by positivity
  have hdk_le : dk ≤ 1 / 20000 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : ‖xSeq k - z₀‖ = dk * ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ := by
    simp only [xSeq, dk, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hdk_pos]
  have hn : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    have : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))]
  rw [h1]; nlinarith

private lemma zSeq_norm_sub_z₀ (k : ℕ) : ‖zSeq k - z₀‖ ≤ 1 / 5000 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  set ek := (1 / 100000 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hek_bd : 0 < ek ∧ ek ≤ 1 / 100000 :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have hyz : ‖y₀ - z₀‖ ≤ 1 := by
    have : ‖y₀ - z₀‖ ^ 2 = 9 / 200 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y₀_0, y₀_1, z₀_0, z₀_1]; norm_num
    nlinarith [norm_nonneg (y₀ - z₀)]
  rw [show zSeq k - z₀ = (1 - ek) • (xSeq k - z₀) + ek • (y₀ - z₀) by simp only [zSeq, ek]; module]
  have htri := norm_add_le ((1 - ek) • (xSeq k - z₀)) (ek • (y₀ - z₀))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith [hek_bd.2]), abs_of_pos hek_bd.1] at htri
  nlinarith [xSeq_norm_sub_z₀ k, hyz]

private lemma y₀_mem_ball_sqrt3 : y₀ ∈ superlevelSet (4 : ℝ) uCounter (-3) := by
  rw [superlevelSet_uCounter_eq_ball, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, y₀_0, y₀_1]; norm_num

private lemma qSeq_mem_admissible (k : ℕ) : qSeq k ∈ AdmissibleTriples (4 : ℝ) uCounter (-3) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  set dk := (1 / 20000 : ℝ) / ((k : ℝ) + 1); set ek := (1 / 100000 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hdk_pos : 0 < dk := by positivity
  have hdk_le : dk ≤ 1 / 20000 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hek_eq : ek = 4000 * dk ^ 2 := by simp only [ek, dk]; field_simp; ring
  have hek_bd : 0 < ek ∧ ek < 1 := ⟨by rw [hek_eq]; positivity, by rw [hek_eq]; nlinarith⟩
  have hx_ball : xSeq k ∈ superlevelSet (4 : ℝ) uCounter (-3) := by
    rw [superlevelSet_uCounter_eq_ball, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    have hnz : ‖z₀‖ < 145 / 100 := by
      have : ‖z₀‖ ^ 2 = 409 / 200 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z₀_0, z₀_1]; norm_num
      nlinarith [norm_nonneg z₀]
    have hnx : ‖xSeq k‖ < 15 / 10 := by
      linarith [norm_le_norm_add_norm_sub' (xSeq k) z₀, xSeq_norm_sub_z₀ k]
    nlinarith [norm_nonneg (xSeq k)]
  have hlt_core : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p - z₀‖ ≤ 1 / 5000 →
      χSym p = gaussS (sCoord p) * bumpV (vCoord p) := fun p hp ↦ by
    have hp_pos := pos_coords_of_mem_ball_z₀ (hp.trans_lt (by norm_num [Rcut_def]))
    have hp_sq : ‖p - z₀‖ ^ 2 ≤ Rcut ^ 2 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hp 2; norm_num [Rcut_def] at this ⊢; linarith
    rw [χSym_eq_χ₀_of_pos_coords (by linarith [hp_pos.1]) (by linarith [hp_pos.2]), χ₀_def,
      cutoff_eq_one_of_sq_le hp_sq, one_mul]
  have hχx : χSym (xSeq k) = gaussS (-2 * dk) * bumpV 0 := by
    rw [hlt_core (xSeq k) ((xSeq_norm_sub_z₀ k).trans (by norm_num))]
    congr 1 <;> congr 1
    · simp [sCoord_eq, xSeq, z₀_0, z₀_1, dk]; ring
    · simp [vCoord_eq, xSeq, z₀_0, z₀_1]
  have hχz : χSym (zSeq k) = gaussS (-2 * (1 - ek) * dk) * bumpV ((3 / 10) * ek) := by
    rw [hlt_core (zSeq k) (zSeq_norm_sub_z₀ k)]
    congr 1 <;> congr 1
    · simp [sCoord_eq, zSeq, xSeq, y₀_0, y₀_1, z₀_0, z₀_1, dk, ek]; ring
    · simp [vCoord_eq, zSeq, xSeq, y₀_0, y₀_1, z₀_0, z₀_1, ek]; ring
  have hek_le : ek ≤ 1 / 100000 := by rw [hek_eq]; nlinarith only [hdk_pos, hdk_le]
  have hux : uCounter (zSeq k) < uCounter (xSeq k) := by
    have hnorm_diff : ‖zSeq k‖ ^ 2 - ‖xSeq k‖ ^ 2 =
        -(9 / 100) * ek + 4 * ek * dk - 4 * ek * dk ^ 2 +
          ek ^ 2 * (9 / 200 + 2 * dk ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [zSeq, xSeq, y₀_0, y₀_1, z₀_0, z₀_1, dk, ek]; ring
    have hgs_ge : gaussS (-2 * dk) ≤ gaussS (-2 * (1 - ek) * dk) := by
      simp only [gaussS_def, Real.exp_le_exp, neg_le_neg_iff]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg dk, hek_bd.1, hek_bd.2]
    have hEs : 1 - gaussS (-2 * (1 - ek) * dk) ≤ 250000 * dk ^ 2 := by
      have h1 := Real.add_one_le_exp (-((-2 * (1 - ek) * dk) ^ 2 / (2 * Rs ^ 2)))
      have h2 : (-2 * (1 - ek) * dk) ^ 2 / (2 * Rs ^ 2) ≤ 250000 * dk ^ 2 := by
        rw [div_le_iff₀ (by norm_num [Rs_def] : (0 : ℝ) < 2 * Rs ^ 2)]
        have : (1 - ek) ^ 2 ≤ 1 := by nlinarith [hek_bd.1, hek_bd.2]
        nlinarith [sq_nonneg dk, show (250000 : ℝ) * (2 * Rs ^ 2) = 9 / 2 by norm_num [Rs_def]]
      simp only [gaussS_def]; linarith
    have hR_le : Rfn ((3 / 10) * ek) ≤ (165000 : ℝ) * ((3 / 10) * ek) ^ 3 := by
      let g : ℝ → ℝ := fun t ↦ 165000 * t ^ 3 - Rfn t
      have hg : ∀ t : ℝ, HasDerivAt g (495000 * t ^ 2 - (αP - t - bumpVDeriv t)) t := fun t ↦
        (((hasDerivAt_pow 3 t).const_mul 165000).sub (hasDerivAt_Rfn t)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Icc 0 (1 / 3500)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hg t).deriv]
            exact sub_nonneg.mpr (deriv_Rfn_le (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩))
      have h0 := hmono (a := 0) (b := (3 / 10) * ek)
        ⟨le_rfl, by norm_num⟩ ⟨by linarith [hek_bd.1], by linarith [hek_le]⟩
        (by linarith [hek_bd.1])
      simp only [g, Rfn_zero] at h0; linarith
    have hbv0 : bumpV 0 = aP := by simp [bumpV_def, polyV_def, gaussV_def]
    have hbv_vz : aP + (9 / 100) * ek - (9 / 200) * ek ^ 2 - 4455 * ek ^ 3 ≤
        bumpV ((3 / 10) * ek) := by
      rw [show bumpV ((3 / 10) * ek) = aP + αP * ((3 / 10) * ek) - ((3 / 10) * ek) ^ 2 / 2 -
        Rfn ((3 / 10) * ek) by simp [Rfn], αP_def]
      linarith
    have hterm_g : (1 - 250000 * dk ^ 2) * ((9 / 100) * ek) - (9 / 200) * ek ^ 2 -
        4455 * ek ^ 3 ≤ gaussS (-2 * (1 - ek) * dk) * (bumpV ((3 / 10) * ek) - aP) := by
      have h1 : 0 ≤ (9 / 100) * ek - (9 / 200) * ek ^ 2 - 4455 * ek ^ 3 := by
        nlinarith [hek_bd.1, hek_bd.2, hek_le]
      have h2 := mul_le_mul_of_nonneg_left hbv_vz (gaussS_pos (-2 * (1 - ek) * dk)).le
      have h3 : (1 - 250000 * dk ^ 2) * ((9 / 100) * ek) ≤
          gaussS (-2 * (1 - ek) * dk) * ((9 / 100) * ek) := by nlinarith [hek_bd.1]
      have h4 := mul_le_of_le_one_left
        (by positivity [hek_bd.1] : 0 ≤ (9 / 200) * ek ^ 2 + 4455 * ek ^ 3)
        (gaussS_le_one (-2 * (1 - ek) * dk))
      nlinarith
    have hχ_diff : (1 - 250000 * dk ^ 2) * ((9 / 100) * ek) - (9 / 200) * ek ^ 2 -
        4455 * ek ^ 3 ≤ χSym (zSeq k) - χSym (xSeq k) := by
      rw [hχz, hχx, hbv0]
      have h1 : 0 ≤ (gaussS (-2 * (1 - ek) * dk) - gaussS (-2 * dk)) * aP :=
        mul_nonneg (sub_nonneg.mpr hgs_ge) (by norm_num [aP_def])
      linarith [show gaussS (-2 * (1 - ek) * dk) * bumpV ((3 / 10) * ek) - gaussS (-2 * dk) * aP =
        gaussS (-2 * (1 - ek) * dk) * (bumpV ((3 / 10) * ek) - aP) +
          (gaussS (-2 * (1 - ek) * dk) - gaussS (-2 * dk)) * aP by ring]
    have hpos_final : 0 < uCounter (xSeq k) - uCounter (zSeq k) := by
      have hu_rew : uCounter (xSeq k) - uCounter (zSeq k) =
          (‖zSeq k‖ ^ 2 - ‖xSeq k‖ ^ 2) + (χSym (zSeq k) - χSym (xSeq k)) := by
        simp only [uCounter_def]; ring
      have hdk2_le : dk ^ 2 ≤ (1 / 20000 : ℝ) * dk := by
        calc dk ^ 2 = dk * dk := sq dk
          _ ≤ (1 / 20000) * dk := mul_le_mul_of_nonneg_right hdk_le hdk_pos.le
      have hek2_le : ek ^ 2 ≤ (1 / 100000 : ℝ) * (4000 * dk ^ 2) := by
        calc ek ^ 2 = ek * ek := sq ek
          _ ≤ (1 / 100000) * ek := mul_le_mul_of_nonneg_right hek_le hek_bd.1.le
          _ = (1 / 100000) * (4000 * dk ^ 2) := by rw [hek_eq]
      have hfac_pos : 0 < 4 * dk - 22504 * dk ^ 2 + 2 * ek * dk ^ 2 - 4455 * ek ^ 2 := by
        have hekdk : 0 ≤ 2 * ek * dk ^ 2 := by positivity
        linarith only [hdk_pos, hdk2_le, hek2_le, hekdk]
      have hmul_pos : 0 < ek * (4 * dk - 22504 * dk ^ 2 + 2 * ek * dk ^ 2 - 4455 * ek ^ 2) :=
        mul_pos hek_bd.1 hfac_pos
      have hid : ek * (4 * dk - 22504 * dk ^ 2 + 2 * ek * dk ^ 2 - 4455 * ek ^ 2) =
          (-(9 / 100) * ek + 4 * ek * dk - 4 * ek * dk ^ 2 + ek ^ 2 * (9 / 200 + 2 * dk ^ 2)) +
            ((1 - 250000 * dk ^ 2) * ((9 / 100) * ek) - (9 / 200) * ek ^ 2 - 4455 * ek ^ 3) := by
        ring
      linarith only [hu_rew, hnorm_diff, hχ_diff, hmul_pos, hid]
    linarith
  exact ⟨hx_ball, y₀_mem_ball_sqrt3, ⟨1 - ek, ⟨by linarith [hek_bd.2], by linarith [hek_bd.1]⟩,
    by simp only [qSeq, zSeq, ek]; module⟩, hux⟩

private lemma tendsto_qSeq : Tendsto qSeq atTop (𝓝 (z₀, y₀, z₀)) := by
  have hinv1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdk : Tendsto (fun k : ℕ ↦ (1 / 20000 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv1.const_mul (1 / 20000 : ℝ)
  have hek : Tendsto (fun k : ℕ ↦ (1 / 100000 : ℝ) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (0 ^ 2)) := hinv1.pow 2
    simpa [div_eq_mul_inv, zero_pow two_ne_zero] using this.const_mul (1 / 100000 : ℝ)
  have hx : Tendsto xSeq atTop (𝓝 z₀) := by
    have h : Tendsto xSeq atTop
        (𝓝 (z₀ - (0 : ℝ) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)))) :=
      (tendsto_const_nhds (x := z₀)).sub
        (hdk.smul_const (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)))
    simpa only [zero_smul, sub_zero] using h
  have hz : Tendsto zSeq atTop (𝓝 z₀) := by
    have h : Tendsto zSeq atTop (𝓝 (((1 : ℝ) - 0) • z₀ + (0 : ℝ) • y₀)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hek).smul hx).add (hek.smul_const y₀)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h
  exact hx.prodMk_nhds ((tendsto_const_nhds (x := y₀)).prodMk_nhds hz)

private lemma isPositiveExtremal_uCounter :
    IsPositiveExtremal (4 : ℝ) uCounter (-3) (z₀, y₀, z₀) := by
  have hz₀_clos : z₀ ∈ closure (superlevelSet (4 : ℝ) uCounter (-3)) := by
    rw [superlevelSet_uCounter_eq_ball, closure_ball 0 (Real.sqrt_ne_zero'.mpr (by norm_num)),
      mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z₀_0, z₀_1]; norm_num
  have hgap_val : tripleGap uCounter (z₀, y₀, z₀) = gap0 := by
    have hy_chi : χSym y₀ = 0 := by
      have h0 : Rcut ≤ ‖y₀ - z₀‖ := by
        have : ‖y₀ - z₀‖ ^ 2 = 9 / 200 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y₀_0, y₀_1, z₀_0, z₀_1]; norm_num
        nlinarith [norm_nonneg (y₀ - z₀), show Rcut ^ 2 ≤ 9 / 200 by norm_num [Rcut_def]]
      simp [χSym_def, χ₀_eq_zero_of_le_norm h0,
        χ₀_eq_zero_of_nonpos_coord (x := refl0CLM y₀) (Or.inl (by simp)),
        χ₀_eq_zero_of_nonpos_coord (x := refl1CLM y₀) (Or.inr (by simp)),
        χ₀_eq_zero_of_nonpos_coord (x := refl0CLM (refl1CLM y₀)) (Or.inl (by simp))]
    have hz_chi : χSym z₀ = aP := by
      have hp := pos_coords_of_mem_ball_z₀ (x := z₀) (by simp; norm_num [Rcut_def])
      rw [χSym_eq_χ₀_of_pos_coords (by linarith [hp.1]) (by linarith [hp.2]), χ₀_def,
        cutoff_eq_one_of_sq_le (by rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity),
        one_mul]
      simp [sCoord_def, vCoord_def, gaussS_def, bumpV_def, polyV_def, gaussV_def]
    have hny : ‖y₀‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
    have hnz : ‖z₀‖ ^ 2 = 409 / 200 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z₀_0, z₀_1]; norm_num
    simp only [tripleGap_apply, uCounter_def, hy_chi, hz_chi, hny, hnz, gap0_def, aP_def]; norm_num
  have htend_gap : Tendsto (fun k ↦ tripleGap uCounter (qSeq k)) atTop
      (𝓝 (tripleGap uCounter (z₀, y₀, z₀))) := by
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ tripleGap uCounter q :=
      (contDiff_uCounter.continuous.comp (continuous_fst.comp continuous_snd)).sub
        (contDiff_uCounter.continuous.comp (continuous_snd.comp continuous_snd))
    exact (hcont.tendsto _).comp tendsto_qSeq
  refine ⟨⟨qSeq, qSeq_mem_admissible, tendsto_qSeq, htend_gap⟩, hz₀_clos,
    subset_closure y₀_mem_ball_sqrt3, hz₀_clos, ⟨1, by norm_num, by simp⟩, le_rfl, ?_,
    fun q hq ↦ ?_⟩
  · rw [hgap_val]; norm_num [gap0_def]
  · rw [hgap_val]; exact tripleGap_uCounter_le_gap0 hq

/-! ### Derivatives at `y₀` and `z₀` and Main Counterexample Theorems -/

private lemma χSym_eventuallyEq_zero_y₀ : χSym =ᶠ[𝓝 y₀] Function.const _ (0 : ℝ) := by
  have hlt : Rcut < ‖y₀ - z₀‖ := by
    have : ‖y₀ - z₀‖ ^ 2 = 9 / 200 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y₀_0, y₀_1, z₀_0, z₀_1]; norm_num
    nlinarith [norm_nonneg (y₀ - z₀), show Rcut ^ 2 < 9 / 200 by norm_num [Rcut_def]]
  have hopen1 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | Rcut < ‖y - z₀‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hopen2 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < y 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  filter_upwards [hopen1.mem_nhds hlt, hopen2.mem_nhds (by simp : (0 : ℝ) < y₀ 0 ∧ 0 < y₀ 1)] with
    y hy1 ⟨hy0, hy1'⟩
  rw [Function.const_apply, χSym_eq_χ₀_of_pos_coords hy0.le hy1'.le]
  exact χ₀_eq_zero_of_le_norm hy1.le

private lemma uCounter_eventuallyEq_z₀ :
    uCounter =ᶠ[𝓝 z₀] fun x ↦ -‖x‖ ^ 2 - gaussS (sCoord x) * bumpV (vCoord x) := by
  have hopen1 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ‖x - z₀‖ ^ 2 < Rcut ^ 2 / 2} :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
  have hopen2 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  filter_upwards [hopen1.mem_nhds (by simp; norm_num [Rcut_def]),
    hopen2.mem_nhds (by simp [z₀_0, z₀_1] : (0 : ℝ) < z₀ 0 ∧ 0 < z₀ 1)] with x hx1 ⟨hx0, hx1'⟩
  simp only [uCounter_def, χSym_eq_χ₀_of_pos_coords hx0.le hx1'.le, χ₀_def,
    cutoff_eq_one_of_sq_le hx1.le, one_mul]

private lemma fderiv_uCounter_y₀ :
    fderiv ℝ uCounter y₀ = (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y₀ := by
  rw [fderiv_uCounter_eq y₀, χSym_eventuallyEq_zero_y₀.fderiv_eq, fderiv_const]; ext w; simp

private lemma hasFDerivAt_sCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sCoord sLin x := by
  have h := sLin.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z₀)
  have hfn : (⇑sLin ∘ fun y ↦ id y - z₀) = sCoord := funext fun y ↦ (sCoord_def y).symm
  rw [hfn] at h
  exact h.congr_fderiv (by ext w; simp)

private lemma hasFDerivAt_vCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt vCoord vLin x := by
  have h := vLin.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z₀)
  have hfn : (⇑vLin ∘ fun y ↦ id y - z₀) = vCoord := funext fun y ↦ (vCoord_def y).symm
  rw [hfn] at h
  exact h.congr_fderiv (by ext w; simp)

private lemma fderiv_uCounter_z₀ :
    fderiv ℝ uCounter z₀ = (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y₀ := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2 - gaussS (sCoord x) * bumpV (vCoord x)
  have hgn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2)
      ((-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z₀) z₀ := by
    refine ((hasFDerivAt_id z₀).norm_sq).neg.congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply]
  have hs := (hasDerivAt_gaussS (sCoord z₀)).comp_hasFDerivAt z₀ (hasFDerivAt_sCoord z₀)
  have hv := (hasDerivAt_bumpV (vCoord z₀)).comp_hasFDerivAt z₀ (hasFDerivAt_vCoord z₀)
  have hg_fd : HasFDerivAt g ((-2 : ℝ) • InnerProductSpace.toDual ℝ _ z₀ -
      (3 / 10 : ℝ) • vLin) z₀ :=
    (hgn.sub (hs.mul hv)).congr_fderiv <| by
      ext w
      simp [sCoord_def, vCoord_def, gaussS_def, bumpV_def, bumpVDeriv_def, polyV_def, gaussV_def,
        aP_def, αP_def]
  rw [uCounter_eventuallyEq_z₀.fderiv_eq, hg_fd.fderiv]
  ext w; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, y₀_0, y₀_1, z₀_0, z₀_1]; ring

private lemma hasDerivAt_gaussV (v : ℝ) :
    HasDerivAt gaussV (-(v / Rv ^ 2) * gaussV v) v := by
  have he : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / (2 * Rv ^ 2))) (-(v / Rv ^ 2)) v :=
    (((hasDerivAt_pow 2 v).div_const (2 * Rv ^ 2)).neg).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (2 * Rv ^ 2))))
      (-(v / Rv ^ 2) * gaussV v) v :=
    he.exp.congr_deriv (by simp only [gaussV_def]; ring)
  exact (show (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (2 * Rv ^ 2)))) = gaussV from
    funext fun t ↦ (gaussV_def t).symm) ▸ hexp

private lemma fderiv2_uCounter_z₀_w : fderiv ℝ (fderiv ℝ uCounter) z₀ (y₀ - z₀) = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2 - gaussS (sCoord x) * bumpV (vCoord x)
  have hfg : fderiv ℝ uCounter =ᶠ[𝓝 z₀] fderiv ℝ g :=
    uCounter_eventuallyEq_z₀.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
  have hs_lin := hasFDerivAt_sCoord z₀
  have hv_lin := hasFDerivAt_vCoord z₀
  have hc1 : HasFDerivAt (fun x ↦ -(sCoord x / Rs ^ 2) * gaussS (sCoord x) * bumpV (vCoord x))
      ((-(aP / Rs ^ 2)) • sLin) z₀ := by
    have ha : HasFDerivAt (fun x ↦ -(sCoord x / Rs ^ 2)) ((-(1 / Rs ^ 2)) • sLin) z₀ := by
      have h := hs_lin.const_mul (-(1 / Rs ^ 2))
      rwa [show (fun x ↦ -(1 / Rs ^ 2) * sCoord x) = (fun x ↦ -(sCoord x / Rs ^ 2)) from
        funext fun x ↦ by ring] at h
    have hA : HasFDerivAt (fun x ↦ -(sCoord x / Rs ^ 2) * gaussS (sCoord x))
        ((-(1 / Rs ^ 2)) • sLin) z₀ := by
      refine (ha.mul ((hasDerivAt_gaussS (sCoord z₀)).comp_hasFDerivAt z₀ hs_lin)).congr_fderiv ?_
      ext w; simp [sCoord_def, gaussS_def]
    refine (hA.mul ((hasDerivAt_bumpV (vCoord z₀)).comp_hasFDerivAt z₀ hv_lin)).congr_fderiv ?_
    ext w; simp [sCoord_def, vCoord_def, gaussS_def, bumpV_def, polyV_def, gaussV_def]; ring
  have hbv2 : HasDerivAt bumpVDeriv (-1) 0 := by
    have hp : HasDerivAt (fun v : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 -
        (βP / Rv ^ 2) * v ^ 3) (2 * βP - aP / Rv ^ 2) 0 :=
      ((((hasDerivAt_const 0 αP).add ((hasDerivAt_id 0).const_mul (2 * βP - aP / Rv ^ 2))).sub
        ((hasDerivAt_pow 2 0).const_mul (αP / Rv ^ 2))).sub
        ((hasDerivAt_pow 3 0).const_mul (βP / Rv ^ 2))).congr_deriv (by ring)
    have hg0 : HasDerivAt gaussV 0 0 := (hasDerivAt_gaussV 0).congr_deriv (by ring)
    have hmul : HasDerivAt ((fun v : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * v -
        (αP / Rv ^ 2) * v ^ 2 - (βP / Rv ^ 2) * v ^ 3) * gaussV) (-1) 0 :=
      (hp.mul hg0).congr_deriv (by simp [gaussV_def, aP_def, βP_def, Rv_def]; norm_num)
    exact (show (fun v : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 -
        (βP / Rv ^ 2) * v ^ 3) * gaussV = bumpVDeriv from
      funext fun v ↦ by simp only [Pi.mul_apply, bumpVDeriv_def]) ▸ hmul
  have hc2 : HasFDerivAt (fun x ↦ gaussS (sCoord x) * bumpVDeriv (vCoord x))
      ((-1 : ℝ) • vLin) z₀ := by
    have ha := (hasDerivAt_gaussS (sCoord z₀)).comp_hasFDerivAt z₀ hs_lin
    have hvc : vCoord z₀ = 0 := by simp [vCoord_def]
    have hb := (hvc ▸ hbv2).comp_hasFDerivAt z₀ hv_lin
    refine (ha.mul hb).congr_fderiv ?_; ext w; simp [sCoord_def, gaussS_def]
  have hfg_eq : fderiv ℝ g = fun x ↦ (-2 : ℝ) • InnerProductSpace.toDual ℝ _ x -
      ((-(sCoord x / Rs ^ 2) * gaussS (sCoord x) * bumpV (vCoord x)) • sLin +
        (gaussS (sCoord x) * bumpVDeriv (vCoord x)) • vLin) := by
    ext x w
    have hgn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2)
        ((-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      refine ((hasFDerivAt_id x).norm_sq).neg.congr_fderiv ?_
      ext u; simp [InnerProductSpace.toDual_apply_apply]
    have hs := (hasDerivAt_gaussS (sCoord x)).comp_hasFDerivAt x (hasFDerivAt_sCoord x)
    have hv := (hasDerivAt_bumpV (vCoord x)).comp_hasFDerivAt x (hasFDerivAt_vCoord x)
    have hd := (hgn.sub (hs.mul hv)).fderiv
    change fderiv ℝ g x = _ at hd
    rw [hd]; simp only [sub_apply, smul_apply, smul_eq_mul, add_apply, Function.comp_apply]; ring
  let toDualCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x)
      ((-2 : ℝ) • toDualCLM) z₀ := by
    have h := (toDualCLM.hasFDerivAt (x := z₀)).const_smul (-2 : ℝ)
    exact (show (-2 : ℝ) • ⇑toDualCLM = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x from rfl) ▸ h
  have hfn_eq : (fun x ↦ (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x -
      ((-(sCoord x / Rs ^ 2) * gaussS (sCoord x) * bumpV (vCoord x)) • sLin +
        (gaussS (sCoord x) * bumpVDeriv (vCoord x)) • vLin)) =
      (fun x ↦ (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) -
      ((fun x ↦ (-(sCoord x / Rs ^ 2) * gaussS (sCoord x) * bumpV (vCoord x)) • sLin) +
        (fun x ↦ (gaussS (sCoord x) * bumpVDeriv (vCoord x)) • vLin)) := by
    ext x w; simp only [Pi.sub_apply, Pi.add_apply, sub_apply, add_apply]
  have htoDual : toDualCLM (y₀ - z₀) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (y₀ - z₀) := rfl
  rw [hfg.fderiv_eq, hfg_eq, hfn_eq,
    (hlin.sub ((hc1.smul_const sLin).add (hc2.smul_const vLin))).fderiv]
  ext ξ
  simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    htoDual, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, star_trivial, zero_apply, WithLp.ofLp_sub, Pi.sub_apply,
    sLin_apply, vLin_apply]
  rw [show y₀.ofLp 0 = 1 from y₀_0, show y₀.ofLp 1 = 1 from y₀_1,
    show z₀.ofLp 0 = 23 / 20 from z₀_0, show z₀.ofLp 1 = 17 / 20 from z₀_1]
  ring

private lemma fderiv3_uCounter_z₀_w :
    fderiv ℝ (fderiv ℝ (fderiv ℝ uCounter)) z₀ (y₀ - z₀) (y₀ - z₀) (y₀ - z₀) = 24300 := by
  set w := y₀ - z₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z₀ + t • w
  have hγ : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
    have := ((hasDerivAt_id t).smul_const w).const_add z₀
    simpa [γ] using this
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ uCounter) := contDiff_uCounter.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ uCounter)) := hcd1.fderiv_right (by simp)
  let u₁ : ℝ → ℝ := fun t ↦ fderiv ℝ uCounter (γ t) w
  let u₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ uCounter) (γ t) w w
  have hu₁ : ∀ t : ℝ, HasDerivAt (uCounter ∘ γ) (u₁ t) t := fun t ↦
    (contDiff_uCounter.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hu₂ : ∀ t : ℝ, HasDerivAt u₁ (u₂ t) t := fun t ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (γ t)
      (hcd1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hγ t)
  have hu₃ : HasDerivAt u₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ uCounter)) z₀ w w w) 0 := by
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hL := (((ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ _ w)).hasFDerivAt.comp (γ 0)
      (hcd2.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 (hγ 0)
    rw [hγ0] at hL; exact hL
  let h : ℝ → ℝ := fun t ↦ -(409 / 200) + (9 / 100) * t - (9 / 200) * t ^ 2 - bumpV ((3 / 10) * t)
  have h_eq : (uCounter ∘ γ) =ᶠ[𝓝 0] h := by
    have hγ0 : γ 0 = z₀ := by simp [γ]
    filter_upwards [(hγ 0).continuousAt.tendsto.eventually
      (hγ0.symm ▸ uCounter_eventuallyEq_z₀)] with t ht
    have htu : uCounter (γ t) = -‖γ t‖ ^ 2 - gaussS (sCoord (γ t)) * bumpV (vCoord (γ t)) := ht
    have hns : ‖γ t‖ ^ 2 = 409 / 200 - (9 / 100) * t + (9 / 200) * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [γ, w, y₀_0, y₀_1, z₀_0, z₀_1]; ring
    have hsc : sCoord (γ t) = 0 := by simp [sCoord_eq, γ, w, y₀_0, y₀_1, z₀_0, z₀_1]; ring
    have hvc : vCoord (γ t) = (3 / 10) * t := by
      simp [vCoord_eq, γ, w, y₀_0, y₀_1, z₀_0, z₀_1]; ring
    simp only [Function.comp_apply, htu, h, hns, hsc, hvc, gaussS_def, neg_zero,
      zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul]; ring
  let h₁ : ℝ → ℝ := fun t ↦ 9 / 100 - (9 / 100) * t - (3 / 10) * bumpVDeriv ((3 / 10) * t)
  have hh₁ : ∀ t : ℝ, HasDerivAt h (h₁ t) t := fun t ↦ by
    have ha : HasDerivAt (fun s ↦ -(409 / 200 : ℝ) + (9 / 100) * s - (9 / 200) * s ^ 2)
        (9 / 100 - (9 / 100) * t) t :=
      (((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).sub
        ((hasDerivAt_pow 2 t).const_mul _)).congr_deriv (by ring)
    have hb := (hasDerivAt_bumpV ((3 / 10) * t)).comp t ((hasDerivAt_id t).const_mul (3 / 10))
    exact (ha.sub hb).congr_deriv (by simp [h₁]; ring)
  have hu₁_eq : u₁ =ᶠ[𝓝 0] h₁ := by
    filter_upwards [h_eq.eventuallyEq_nhds] with t ht
    rw [← (hu₁ t).deriv, ht.deriv_eq, (hh₁ t).deriv]
  let bvd2 : ℝ → ℝ := fun v ↦
    (-1 - (2 * αP / Rv ^ 2) * v - (3 * βP / Rv ^ 2) * v ^ 2) * gaussV v -
      (v / Rv ^ 2) * bumpVDeriv v
  have hbvd2 : ∀ v : ℝ, HasDerivAt bumpVDeriv (bvd2 v) v := fun v ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * r - (αP / Rv ^ 2) * r ^ 2 -
        (βP / Rv ^ 2) * r ^ 3) (-1 - (2 * αP / Rv ^ 2) * v - (3 * βP / Rv ^ 2) * v ^ 2) v :=
      ((((hasDerivAt_const v αP).add ((hasDerivAt_id v).const_mul (2 * βP - aP / Rv ^ 2))).sub
        ((hasDerivAt_pow 2 v).const_mul (αP / Rv ^ 2))).sub
        ((hasDerivAt_pow 3 v).const_mul (βP / Rv ^ 2))).congr_deriv
        (by simp [aP_def, βP_def, Rv_def]; ring)
    have hmul : HasDerivAt ((fun r : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * r -
        (αP / Rv ^ 2) * r ^ 2 - (βP / Rv ^ 2) * r ^ 3) * gaussV) (bvd2 v) v :=
      (hp.mul (hasDerivAt_gaussV v)).congr_deriv
        (by dsimp only [bvd2]; simp only [bumpVDeriv_def]; ring)
    exact (show (fun r : ℝ ↦ αP + (2 * βP - aP / Rv ^ 2) * r - (αP / Rv ^ 2) * r ^ 2 -
        (βP / Rv ^ 2) * r ^ 3) * gaussV = bumpVDeriv from
      funext fun r ↦ by simp only [Pi.mul_apply, bumpVDeriv_def]) ▸ hmul
  let h₂ : ℝ → ℝ := fun t ↦ -(9 / 100) - (9 / 100) * bvd2 ((3 / 10) * t)
  have hh₂ : ∀ t : ℝ, HasDerivAt h₁ (h₂ t) t := fun t ↦ by
    have ha := (hasDerivAt_const t (9 / 100 : ℝ)).sub ((hasDerivAt_id t).const_mul (9 / 100))
    have hb := ((hbvd2 ((3 / 10) * t)).comp t ((hasDerivAt_id t).const_mul (3 / 10))).const_mul
      (3 / 10)
    exact (ha.sub hb).congr_deriv (by simp [h₂]; ring)
  have hu₂_eq : u₂ =ᶠ[𝓝 0] h₂ := by
    filter_upwards [hu₁_eq.eventuallyEq_nhds] with t ht
    rw [← (hu₂ t).deriv, ht.deriv_eq, (hh₂ t).deriv]
  have hbvd2_0 : HasDerivAt bvd2 (-900000) 0 := by
    have hp : HasDerivAt (fun v : ℝ ↦ -1 - (2 * αP / Rv ^ 2) * v - (3 * βP / Rv ^ 2) * v ^ 2)
        (-(2 * αP / Rv ^ 2)) 0 :=
      (((hasDerivAt_const 0 (-1 : ℝ)).sub ((hasDerivAt_id 0).const_mul _)).sub
        ((hasDerivAt_pow 2 0).const_mul _)).congr_deriv (by ring)
    have hg0 : HasDerivAt gaussV 0 0 := (hasDerivAt_gaussV 0).congr_deriv (by ring)
    have hq : HasDerivAt (fun v : ℝ ↦ v / Rv ^ 2) (1 / Rv ^ 2) 0 :=
      ((hasDerivAt_id 0).div_const _).congr_deriv (by ring)
    refine ((hp.mul hg0).sub (hq.mul (hbvd2 0))).congr_deriv ?_
    simp [gaussV_def, bumpVDeriv_def, αP_def, Rv_def]; norm_num
  have hh₃_0 : HasDerivAt h₂ 24300 0 := by
    have h3 : HasDerivAt (fun t : ℝ ↦ (3 / 10 : ℝ) * t) (3 / 10) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 / 10)
    have h1 := (hasDerivAt_const 0 (-(9 / 100 : ℝ))).sub
      ((((by norm_num : (3 / 10 : ℝ) * 0 = 0) ▸ hbvd2_0).comp 0 h3).const_mul (9 / 100))
    exact h1.congr_deriv (by norm_num)
  rw [← hu₃.deriv, hu₂_eq.deriv_eq, hh₃_0.deriv]

/-- Explicit 2-dimensional `t₀ = 1` (`x₀ = z₀`) counterexample to all three unguarded
Subsection 4.1.1 optimality claims under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`,
and `IsPositiveExtremal`. -/
theorem optcond12_optcond22_optcond13_counterexample_2d :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsSteinerSymmetricAtOrigin 4 u ∧ HypothesisH1 4 u (-3) ∧
        IsPositiveExtremal 4 u (-3) q₀ ∧ q₀.1 = q₀.2.2 ∧
        fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) = 0 ∧
        fderiv ℝ u q₀.2.1 = fderiv ℝ u q₀.2.2 ∧
        0 < fderiv ℝ (fderiv ℝ (fderiv ℝ u)) q₀.2.2 (q₀.2.1 - q₀.2.2) (q₀.2.1 - q₀.2.2)
          (q₀.2.1 - q₀.2.2) :=
  ⟨uCounter, (z₀, y₀, z₀), isSteinerSymmetricAtOrigin_uCounter, hypothesisH1_uCounter,
    isPositiveExtremal_uCounter, rfl, fderiv2_uCounter_z₀_w,
    fderiv_uCounter_y₀.trans fderiv_uCounter_z₀.symm, by rw [fderiv3_uCounter_z₀_w]; norm_num⟩

/-- Counterexample refuting the unguarded `t₀ = 1` gradient-collinearity claim
`∇u(z₀) = α • D²u(z₀)(y₀ - z₀)` in Subsection 4.1.1. -/
theorem optcond12_counterexample_2d :
    ∃ (p c_star : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsSteinerSymmetricAtOrigin p u ∧ HypothesisH1 p u c_star ∧
        IsPositiveExtremal p u c_star q₀ ∧ q₀.1 = q₀.2.2 ∧
        ¬ ∃ α : ℝ, α ≠ 0 ∧
          fderiv ℝ u q₀.2.2 = α • fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) := by
  refine ⟨4, -3, uCounter, (z₀, y₀, z₀), isSteinerSymmetricAtOrigin_uCounter, hypothesisH1_uCounter,
    isPositiveExtremal_uCounter, rfl, ?_⟩
  rintro ⟨α, _, hα⟩
  rw [fderiv2_uCounter_z₀_w, smul_zero, fderiv_uCounter_z₀] at hα
  have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L y₀) hα
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_self_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, zero_apply] at hev
  simpa [y₀_0] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hev

/-- Counterexample refuting the unguarded `t₀ = 1` strict gradient-norm inequality
`‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖` in Subsection 4.1.1. -/
theorem optcond22_norm_counterexample_2d :
    ∃ (p c_star : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsSteinerSymmetricAtOrigin p u ∧ HypothesisH1 p u c_star ∧
        IsPositiveExtremal p u c_star q₀ ∧ q₀.1 = q₀.2.2 ∧
        ‖fderiv ℝ u q₀.2.1‖ = ‖fderiv ℝ u q₀.2.2‖ := by
  obtain ⟨u, q₀, h1, h2, h3, h4, _, h6, _⟩ := optcond12_optcond22_optcond13_counterexample_2d
  exact ⟨4, -3, u, q₀, h1, h2, h3, h4, congrArg norm h6⟩

/-- Counterexample refuting the unguarded `t₀ = 1` third-derivative non-positivity claim
`D³u(z₀)(y₀ - z₀)³ ≤ 0` in Subsection 4.1.1. -/
theorem optcond13_counterexample_2d :
    ∃ (p c_star : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (q₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsSteinerSymmetricAtOrigin p u ∧ HypothesisH1 p u c_star ∧
        IsPositiveExtremal p u c_star q₀ ∧ q₀.1 = q₀.2.2 ∧
        0 < fderiv ℝ (fderiv ℝ (fderiv ℝ u)) q₀.2.2 (q₀.2.1 - q₀.2.2) (q₀.2.1 - q₀.2.2)
          (q₀.2.1 - q₀.2.2) := by
  obtain ⟨u, q₀, h1, h2, h3, h4, _, _, h7⟩ := optcond12_optcond22_optcond13_counterexample_2d
  exact ⟨4, -3, u, q₀, h1, h2, h3, h4, h7⟩

end Papers.arxiv_2104_03689
