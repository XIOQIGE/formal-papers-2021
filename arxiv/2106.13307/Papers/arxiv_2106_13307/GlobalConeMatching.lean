module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.GlobalLimitTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Transition-Cone Matching and Appendix Analysis (Remark 2 & Section 3 Appendix)

Formalizes Remark 2 and Section 3 Appendix (`\label{Att}`, `main.tex` lines 225–257, 832–886)
of Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential*
(`arXiv:2106.13307`):

* `globalLimit_matches_interior`: agreement of Theorem 1(c) with Theorem 1(a) in `C_ε^{int}`.
* `globalLimit_cone_layer_comparison`: `O(t^{-1/2})` comparison in the `√t |θ - √(2λ₀)| ≤ 1`
  transition layer around the critical cone.
* `exteriorPoleCoeff`, `exteriorPoleCoeff_bounds`, `globalLimit_exterior_term_order`,
  `globalLimit_exterior_firstTerm_asymptotic`: exterior pole coefficient `d(θ, α, y)` and
  asymptotic identification of the first term in Theorem 1(c).
* `globalLimit_matches_exterior`: exact pole cancellation and agreement of Theorem 1(c) with
  Theorem 1(b) in `C_ε^{ext}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section ConeMatchingHelpers

variable {d : ℕ}

private lemma hConeZero_eq (d : ℕ) (lam0 : ℝ) :
    hConeZero d lam0 = Real.sqrt 2 * (2 * lam0) ^ (((d : ℝ) - 3) / 4) := rfl

private lemma one_sub_dim_half_nonpos [NeZero d] : (1 - (d : ℝ)) / 2 ≤ 0 := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (NeZero.pos d); linarith

private lemma norm_sub_triangle (x : Space d) {y : Space d} {R : ℝ} (hy : ‖y‖ ≤ R) :
    ‖x - y‖ - R ≤ ‖x‖ ∧ ‖x‖ ≤ ‖x - y‖ + R :=
  ⟨by linarith [norm_sub_le x y],
    by linarith [show ‖x‖ ≤ ‖x - y‖ + ‖y‖ by simpa [sub_add_cancel] using norm_add_le (x - y) y]⟩

private lemma norm_unitDir_le_one (z : Space d) : ‖unitDir z‖ ≤ 1 := by
  by_cases hz : z = 0 <;>
    [rw [hz, show unitDir (0 : Space d) = 0 from smul_zero _, norm_zero]; rw [norm_unitDir hz]]
  norm_num


private lemma abs_exp_sub_exp_le {B a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  simpa [Real.norm_eq_abs] using (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ _ ↦ (Real.hasDerivAt_exp _).hasDerivWithinAt)
    (fun _ hx ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hx.2)
    (abs_le.mp hb) (abs_le.mp ha)

private lemma abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 < a) (hp : p ≤ 0)
    (hlo : a / 2 ≤ b) (hhi : b ≤ 2 * a) :
    |b ^ p - a ^ p| ≤ (|p| * (2 : ℝ) ^ (1 - p)) * a ^ p * (|b - a| / a) := by
  have ha2 := half_pos ha
  have hf : ∀ x ∈ Set.Icc (a / 2) (2 * a), HasDerivWithinAt (fun x : ℝ ↦ x ^ p)
      (p * x ^ (p - 1)) (Set.Icc (a / 2) (2 * a)) x := fun _ hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha2.trans_le hx.1).ne')).hasDerivWithinAt
  have h : |b ^ p - a ^ p| ≤ |p| * (a / 2) ^ (p - 1) * |b - a| := by
    simpa [Real.norm_eq_abs] using
      (convex_Icc (a / 2) (2 * a)).norm_image_sub_le_of_norm_hasDerivWithin_le hf
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ha2.trans_le hx.1) _)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha2 hx.1 (by linarith))
            (abs_nonneg p)) ⟨by linarith, by linarith⟩ ⟨hlo, hhi⟩
  rw [Real.div_rpow ha.le zero_le_two, Real.rpow_sub_one ha.ne', div_eq_mul_inv, div_eq_mul_inv,
    ← Real.rpow_neg zero_le_two, show -(p - 1) = 1 - p by ring] at h
  exact h.trans_eq (by ring)

private lemma norm_unitDir_sub_unitDir_le {x y : Space d} (hx : x ≠ 0) (hxy : x - y ≠ 0) :
    ‖unitDir x - unitDir (x - y)‖ ≤ 2 * ‖y‖ / ‖x - y‖ := by
  have hx_pos := norm_pos_iff.mpr hx; have hxy_pos := norm_pos_iff.mpr hxy
  have ueq : ∀ {w : Space d}, w ≠ 0 → unitDir w = ‖w‖⁻¹ • w := fun {w} hw ↦ by
    have h := congrArg (‖w‖⁻¹ • ·) (norm_smul_unitDir w)
    rwa [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul] at h
  have hdecomp : unitDir x - unitDir (x - y) = (‖x‖⁻¹ - ‖x - y‖⁻¹) • x + ‖x - y‖⁻¹ • y := by
    rw [ueq hx, ueq hxy, sub_smul, smul_sub]; abel
  have hdiff : |‖x‖⁻¹ - ‖x - y‖⁻¹| = |‖x - y‖ - ‖x‖| / (‖x‖ * ‖x - y‖) := by
    rw [inv_sub_inv hx_pos.ne' hxy_pos.ne', abs_div, abs_of_pos (mul_pos hx_pos hxy_pos)]
  have htri : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by
    simpa [sub_sub_cancel] using abs_norm_sub_norm_le (x - y) x
  refine (hdecomp ▸ norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hdiff]
  rw [show |‖x - y‖ - ‖x‖| / (‖x‖ * ‖x - y‖) * ‖x‖ + ‖x - y‖⁻¹ * ‖y‖ =
    (|‖x - y‖ - ‖x‖| + ‖y‖) / ‖x - y‖ by field_simp, two_mul]
  exact div_le_div_of_nonneg_right (add_le_add htri le_rfl) hxy_pos.le

private lemma integral_mul_v_groundState_bound [NeZero d] {v : Space d → ℝ} {R M B C_f : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_suppR : ∀ z : Space d, R < ‖z‖ → v z = 0)
    (hψB : ∀ z, |groundState hv_cont hv_supp hpos z| ≤ B) {f : Space d → ℝ}
    (hf_cont : Continuous f) (hC_f : 0 ≤ C_f)
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : Space d) R, |f z| ≤ C_f) :
    Integrable (fun z ↦ f z * (v z * groundState hv_cont hv_supp hpos z)) ∧
      |∫ z, f z * (v z * groundState hv_cont hv_supp hpos z)| ≤
        C_f * (M * B) * volume.real (Metric.closedBall (0 : Space d) R) := by
  let cb := Metric.closedBall (0 : Space d) R
  have hind := (integrableOn_const (μ := volume) (s := cb) (hs := measure_closedBall_lt_top.ne)
    (C := C_f * (M * B))).integrable_indicator measurableSet_closedBall
  have hdom : ∀ z, ‖f z * (v z * groundState hv_cont hv_supp hpos z)‖ ≤
      cb.indicator (fun _ ↦ C_f * (M * B)) z := fun z ↦ by
    by_cases hz : z ∈ cb
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hf_bd z hz) (mul_le_mul (hvM z) (hψB z) (abs_nonneg _) hM)
        (by positivity) hC_f
    · rw [indicator_of_notMem hz, hv_suppR z (by simpa [cb] using hz), zero_mul, mul_zero,
        norm_zero]
  have hn := norm_integral_le_of_norm_le hind (ae_of_all _ hdom)
  rw [Real.norm_eq_abs, integral_indicator measurableSet_closedBall, setIntegral_const,
    smul_eq_mul, mul_comm] at hn
  exact ⟨hind.mono' ((hf_cont.mul (hv_cont.mul
    (continuous_groundState hv_cont hv_supp hpos))).aestronglyMeasurable) (ae_of_all _ hdom), hn⟩

private lemma integral_exp_neg_inner_bound [NeZero d] {v : Space d → ℝ} {R M B : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_suppR : ∀ z : Space d, R < ‖z‖ → v z = 0)
    (hψB : ∀ z, |groundState hv_cont hv_supp hpos z| ≤ B) (theta : ℝ) (dir y : Space d)
    {C_e : ℝ} (hCe : |theta| * ‖dir‖ * (‖y‖ + R) ≤ C_e) :
    Integrable (fun z ↦ Real.exp (-theta * ⟪dir, y - z⟫_ℝ) *
        (v z * groundState hv_cont hv_supp hpos z)) ∧
      |∫ z, Real.exp (-theta * ⟪dir, y - z⟫_ℝ) * (v z * groundState hv_cont hv_supp hpos z)| ≤
        Real.exp C_e * (M * B) * volume.real (Metric.closedBall (0 : Space d) R) :=
  integral_mul_v_groundState_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB (by fun_prop)
    (Real.exp_pos _).le fun z hz ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (((le_abs_self _).trans ?_).trans hCe)
      rw [abs_mul, abs_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm dir (y - z)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le y z).trans
          (add_le_add le_rfl (mem_closedBall_zero_iff.mp hz))) (norm_nonneg _))) (abs_nonneg _)

private lemma v_groundState_setup [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < R ∧ 0 < principalEigenvalue hv_cont hv_supp ∧
      ∃ M ≥ 0, (∀ z : Space d, R < ‖z‖ → v z = 0) ∧ (∀ z, |v z| ≤ M) ∧
      ∃ B > 0, (∀ z, |groundState hv_cont hv_supp hpos z| ≤ B) ∧
      ∃ c_y > 0, ∀ y : Space d, ‖y‖ ≤ R → c_y ≤ groundState hv_cont hv_supp hpos y := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, _, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  obtain ⟨y_m, _, hmin_R⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (continuous_groundState hv_cont hv_supp hpos).continuousOn
  exact ⟨hR, principalEigenvalue_pos hv_cont hv_supp hpos, M, hM, fun z hz ↦ hv_supp₀ z
    (hR₀R.trans hz), hvM, B, (groundState_pos hv_cont hv_supp hpos 0).trans_le
    ((le_abs_self _).trans (hψB 0)), hψB, groundState hv_cont hv_supp hpos y_m,
    groundState_pos hv_cont hv_supp hpos y_m, fun y hy ↦ hmin_R (mem_closedBall_zero_iff.mpr hy)⟩


private lemma norm_cmp_and_geo_diff {x y : Space d} {R : ℝ} (hy : ‖y‖ ≤ R)
    (hxy_2R : 2 * R ≤ ‖x - y‖) (hxy_ne : x - y ≠ 0) :
    ‖x - y‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ‖x - y‖ ∧
      |‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ| ≤ R ^ 2 / ‖x - y‖ ∧
      |‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ| ≤ R := by
  have htri := norm_sub_triangle x hy
  have hgeo := norm_sub_norm_sub_inner_unitDir_le hy hxy_2R (sub_ne_zero.mp hxy_ne)
  refine ⟨by linarith, by linarith, hgeo, hgeo.trans ?_⟩
  rw [sq, mul_div_assoc]
  exact mul_le_of_le_one_right ((norm_nonneg y).trans hy)
    ((div_le_one (norm_pos_iff.mpr hxy_ne)).mpr (by linarith))


private lemma rpow_neg_one_le_neg_half {r : ℝ} (hr : 1 ≤ r) : r⁻¹ ≤ r ^ (-(1 / 2 : ℝ)) :=
  (Real.rpow_neg_one r).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ)))


end ConeMatchingHelpers

/-! ### 3. Remark 2 and Section 3 Appendix Cone-Matching Results (`\label{Att}`) -/

section AppendixMatching

variable {d : ℕ}

/-- **Remark 2 (Interior-Cone Matching)** (`main.tex` lines 234–235, 830): inside
`interiorCone lam₀ eps y`, `(1 + erf(...)) * globalA1` is exponentially close to `1` in `t`,
and `p₀(t, x - y) * |globalA2|` is exponentially smaller in `t` than `exp(λ₀ t) ψ x ψ y`. -/
theorem globalLimit_matches_interior [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps : ℝ}, 0 < eps → ∃ δ > 0, ∃ T₀ ≥ (1 : ℝ), ∃ C > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        T₀ ≤ t → (t, x) ∈ interiorCone (principalEigenvalue hv_cont hv_supp) eps y →
        ‖y‖ ≤ R →
        |(1 + TauCeti.Real.erf (Real.sqrt t *
            (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
              velocityParam t (x - y)) / Real.sqrt 2)) *
            globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y - 1| ≤
          C * Real.exp (-δ * t) ∧
        p0 t (x - y) * |globalA2 hv_cont hv_supp hpos (velocityParam t (x - y))
            (unitDir (x - y)) y| ≤
          C * Real.exp (-δ * t) * (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y) := by
  intro eps heps; let lam₀ := principalEigenvalue hv_cont hv_supp
  let s₀ := Real.sqrt (2 * lam₀); let ψ := groundState hv_cont hv_supp hpos
  obtain ⟨δ₁, hδ₁, T₁, hT₁, C₁, hC₁, h_erf⟩ := interiorCone_erf_sub_one_le (lam₀ := lam₀) heps
  obtain ⟨δ₂, hδ₂, T₂, _, C₂, hC₂, h_p0⟩ :=
    p0_le_exp_sub_mul_groundState_interiorCone hv_cont hv_supp hpos heps
  obtain ⟨C_A2, hC_A2, hA2⟩ :=
    bounded_globalA2 hv_cont hv_supp hpos (show 0 < (s₀ + 1)⁻¹ by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max T₁ T₂, hT₁.trans (le_max_left _ _), max C₁ (C₂ * C_A2),
    lt_max_of_lt_left hC₁, fun {t x y} ht hcone hy ↦ ?_⟩
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (zero_le_one.trans hT₁).trans ht1
  have hθ : velocityParam t (x - y) ≤ ((s₀ + 1)⁻¹)⁻¹ := by rw [inv_inv]; linarith [hcone.2]
  have hψx := (groundState_pos hv_cont hv_supp hpos x).le
  have hψy := (groundState_pos hv_cont hv_supp hpos y).le
  have hC1 : C₁ ≤ max C₁ (C₂ * C_A2) := le_max_left _ _
  have hC2 : C₂ * C_A2 ≤ max C₁ (C₂ * C_A2) := le_max_right _ _
  refine ⟨?_, ?_⟩
  · rw [globalA1_of_le hv_cont hv_supp hpos (hcone.2.trans (by linarith))]
    have hexp1 : Real.exp (-δ₁ * t) ≤ Real.exp (-(min δ₁ δ₂) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht0)
    exact (h_erf ht1 hcone.2).trans (by gcongr)
  · have hexp2 : Real.exp ((lam₀ - δ₂) * t) ≤
        Real.exp (-(min δ₁ δ₂) * t) * Real.exp (lam₀ * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht0, min_le_right δ₁ δ₂])
    dsimp only [lam₀] at hexp2
    have hp0_bd : p0 t (x - y) ≤ C₂ * (Real.exp (-(min δ₁ δ₂) * t) *
        Real.exp (principalEigenvalue hv_cont hv_supp * t)) *
        groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y :=
      (h_p0 ((le_max_right _ _).trans ht) hcone hy).trans (by gcongr)
    have hA2_bd := hA2 hθ (norm_unitDir_le_one (x - y)) hy
    calc p0 t (x - y) * |globalA2 hv_cont hv_supp hpos (velocityParam t (x - y))
          (unitDir (x - y)) y|
        ≤ (C₂ * (Real.exp (-(min δ₁ δ₂) * t) *
            Real.exp (principalEigenvalue hv_cont hv_supp * t)) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y) * C_A2 :=
          mul_le_mul hp0_bd hA2_bd (abs_nonneg _) (by positivity)
      _ = (C₂ * C_A2) * Real.exp (-(min δ₁ δ₂) * t) *
            (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y) := by ring
      _ ≤ max C₁ (C₂ * C_A2) * Real.exp (-(min δ₁ δ₂) * t) *
            (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
              groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y) := by gcongr

private lemma integral_exp_inner_v_groundState_bounds [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ γ > 0, ∃ I_min > 0, ∃ I_max > 0, ∀ {theta : ℝ} {dir : Space d},
      |theta - Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)| ≤ γ → ‖dir‖ = 1 →
      I_min ≤ ∫ z, Real.exp (theta * ⟪dir, z⟫_ℝ) * v z * groundState hv_cont hv_supp hpos z ∧
        ∫ z, Real.exp (theta * ⟪dir, z⟫_ℝ) * v z * groundState hv_cont hv_supp hpos z ≤ I_max := by
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀)
  obtain ⟨hR, _, M, hM, hv_suppR, hvM, B, _, hψB, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c_min, hc_min, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  let k_far := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * lam₀) ^ (((d : ℝ) - 3) / 4)
  have hk_far : 0 < k_far := by positivity
  let I_0 := c_min / k_far; have hI_0 : 0 < I_0 := div_pos hc_min hk_far
  let V_ball := volume.real (Metric.closedBall (0 : Space d) R)
  let K_lip := Real.exp (2 * s₀ * R) * R * (M * B) * V_ball
  let γ := min (s₀ / 2) (I_0 / (2 * (K_lip + 1)))
  let I_max := Real.exp (2 * s₀ * R) * (M * B) * V_ball + I_0
  refine ⟨γ, lt_min (half_pos hs₀) (by positivity), I_0 / 2, half_pos hI_0, I_max, by positivity,
    fun {theta dir} hθ hdir ↦ ?_⟩
  have hθ_bd : |theta| ≤ 2 * s₀ := by
    have := abs_le.mp (hθ.trans (min_le_left _ _)); rw [abs_le]; constructor <;> linarith
  have hin_z : ∀ z ∈ Metric.closedBall (0 : Space d) R, |⟪dir, z⟫_ℝ| ≤ R := fun z hz ↦
    (abs_real_inner_le_norm dir z).trans
      (by rw [hdir, one_mul]; exact mem_closedBall_zero_iff.mp hz)
  have h_bd : ∀ t' : ℝ, |t'| ≤ 2 * s₀ →
      Integrable (fun z : Space d ↦ Real.exp (t' * ⟪dir, z⟫_ℝ) * (v z * ψ z)) ∧
      |∫ z, Real.exp (t' * ⟪dir, z⟫_ℝ) * (v z * ψ z)| ≤
        Real.exp (2 * s₀ * R) * (M * B) * V_ball := fun t' ht' ↦ by
    have hb := integral_exp_neg_inner_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB t' dir 0
      (C_e := 2 * s₀ * R) (by
        rw [hdir, mul_one, norm_zero, zero_add]
        exact mul_le_mul_of_nonneg_right ht' hR.le)
    dsimp only [ψ, V_ball]; simpa only [zero_sub, inner_neg_right, neg_mul_neg] using hb
  have hI0_le : I_0 ≤ ∫ z, Real.exp (s₀ * ⟪dir, z⟫_ℝ) * v z * ψ z := by
    have hfg := hfar dir hdir; rw [groundStateFarField_def] at hfg
    exact (div_le_iff₀' hk_far).mpr (hfg.trans_eq (by dsimp [k_far]; congr 2 with z; ring))
  have h_diff := integral_mul_v_groundState_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB
    (f := fun z ↦ Real.exp (theta * ⟪dir, z⟫_ℝ) - Real.exp (s₀ * ⟪dir, z⟫_ℝ)) (by fun_prop)
    (by positivity : 0 ≤ Real.exp (2 * s₀ * R) * R * |theta - s₀|) fun z hz ↦ by
      have h1 : ∀ t' : ℝ, |t'| ≤ 2 * s₀ → |t' * ⟪dir, z⟫_ℝ| ≤ 2 * s₀ * R := fun t' ht' ↦
        abs_mul t' _ ▸ mul_le_mul ht' (hin_z z hz) (abs_nonneg _) (by positivity)
      have hsub := abs_exp_sub_exp_le (h1 theta hθ_bd) (h1 s₀ (by rw [abs_of_pos hs₀]; linarith))
      rw [← sub_mul, abs_mul] at hsub
      exact hsub.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hin_z z hz) (abs_nonneg _))
        (Real.exp_pos _).le).trans_eq (by ring))
  have hdiff_bd : |∫ z, (Real.exp (theta * ⟪dir, z⟫_ℝ) - Real.exp (s₀ * ⟪dir, z⟫_ℝ)) *
      (v z * ψ z)| ≤ I_0 / 2 :=
    h_diff.2.trans <| ((mul_le_mul (by linarith only [h_diff.2] : K_lip ≤ K_lip + 1)
      (hθ.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)).trans_eq'
      (by dsimp [K_lip, V_ball]; ring)).trans_eq
        (by field_simp [show (K_lip + 1) ≠ 0 by positivity])
  have hi_θ := h_bd theta hθ_bd; have hi_s := h_bd s₀ (by rw [abs_of_pos hs₀]; linarith)
  have hsub_eq : (∫ z, Real.exp (theta * ⟪dir, z⟫_ℝ) * v z * ψ z) -
      (∫ z, Real.exp (s₀ * ⟪dir, z⟫_ℝ) * v z * ψ z) =
      ∫ z, (Real.exp (theta * ⟪dir, z⟫_ℝ) - Real.exp (s₀ * ⟪dir, z⟫_ℝ)) * (v z * ψ z) := by
    simp_rw [mul_assoc (Real.exp _)] at hi_θ hi_s ⊢
    rw [← integral_sub hi_θ.1 hi_s.1]; congr 1 with z; ring
  have h_ub : ∫ z, Real.exp (theta * ⟪dir, z⟫_ℝ) * v z * ψ z ≤ I_max := by
    simp_rw [mul_assoc (Real.exp _)]
    exact (le_abs_self _).trans (hi_θ.2.trans (by dsimp [I_max]; linarith only [hI_0]))
  exact ⟨by linarith [(abs_le.mp (hsub_eq ▸ hdiff_bd)).1, hI0_le], h_ub⟩

private lemma gamma1Coeff_of_gt_eq [NeZero d] {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {theta : ℝ}
    (htheta : Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < theta) (xhat y : Space d) :
    let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
    let s₀ := Real.sqrt (2 * lam₀)
    let K := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam₀
    gamma1Coeff d lam₀ v ψ theta xhat y =
      K * Real.exp (s₀ * ⟪xhat, y⟫_ℝ) * ∫ z, Real.exp (-theta * ⟪xhat, y - z⟫_ℝ) * v z * ψ z := by
  intro lam₀ ψ s₀ K
  have h1 : ∀ z, Real.exp (s₀ * ⟪xhat, z⟫_ℝ) * bTransition lam₀ theta xhat y z * v z * ψ z =
      Real.exp (s₀ * ⟪xhat, y⟫_ℝ) * (Real.exp (-theta * ⟪xhat, y - z⟫_ℝ) * v z * ψ z) := fun z ↦ by
    rw [bTransition_of_gt htheta]
    have hx : Real.exp (s₀ * ⟪xhat, z⟫_ℝ) * Real.exp ((theta - s₀) * ⟪xhat, z - y⟫_ℝ) =
        Real.exp (s₀ * ⟪xhat, y⟫_ℝ) * Real.exp (-theta * ⟪xhat, y - z⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [inner_sub_right, inner_sub_right]; ring
    linear_combination (v z * ψ z) * hx
  rw [gamma1Coeff_def, integral_congr_ae (ae_of_all _ h1), integral_const_mul]; dsimp [K]; ring

/-- **Remark 2 & Section 3 Appendix (Transition-Cone Layer Comparison)** (`main.tex` lines 235,
837–847): on the `√t |θ - √(2λ₀)| ≤ 1` layer around the critical cone, `p₀(t, x - y) |a₂|` is
bounded by `C t^{-1/2}` times the strictly positive first term `exp(λ₀ t) ψ x ψ y (1 + erf) a₁`. -/
theorem globalLimit_cone_layer_comparison [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      T₀ ≤ t →
      Real.sqrt t * |velocityParam t (x - y) -
        Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)| ≤ 1 →
      ‖y‖ ≤ R →
      0 < Real.exp (principalEigenvalue hv_cont hv_supp * t) *
          groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
          (1 + TauCeti.Real.erf (Real.sqrt t *
            (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
              velocityParam t (x - y)) / Real.sqrt 2)) *
          globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y ∧
        p0 t (x - y) * |globalA2 hv_cont hv_supp hpos (velocityParam t (x - y))
            (unitDir (x - y)) y| ≤
          C * t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
              groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
              (1 + TauCeti.Real.erf (Real.sqrt t *
                (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                  velocityParam t (x - y)) / Real.sqrt 2)) *
              globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y) := by
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀)
  obtain ⟨hR, hlam₀, M, hM, hv_suppR, hvM, B, _, hψB, c_y, hc_y, hψ_minR⟩ :=
    v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c_min, hc_min, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  obtain ⟨X_lb, hX_lb, c_gf, hc_gf, hψx_lb⟩ := groundState_ge_half_farField hv_cont hv_supp hpos
  obtain ⟨C_A2, _, hA2⟩ := bounded_globalA2 hv_cont hv_supp hpos (show 0 < (s₀ + 1)⁻¹ by positivity)
  let K_g1 := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam₀
  let C_g1 := K_g1 * Real.exp (s₀ * R) * Real.exp (2 * R) * (2 * R) * (M * B) *
    volume.real (Metric.closedBall (0 : Space d) R) / c_min
  let T₀ := max (max (max 1 R) ((2 / s₀) ^ 2)) (max (2 * (X_lb + R) / s₀) ((4 * C_g1) ^ 2))
  have herf_m1 : 0 < 1 + TauCeti.Real.erf (-1) := by linarith [TauCeti.Real.neg_one_lt_erf (-1)]
  let C_p := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (s₀ * R) * (s₀ + 2) ^ (((d : ℝ) - 1) / 2)
  let C := C_p * C_A2 / ((c_gf / 2) * c_y * (1 + TauCeti.Real.erf (-1)) * (1 / 4))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨T₀, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)), C,
    hC_pos, fun {t x y} ht hlayer hy ↦ ?_⟩
  set θ := velocityParam t (x - y); set u := Real.sqrt t * (s₀ - θ) / Real.sqrt 2
  have ht1 : 1 ≤ t := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ht
  have ht_R : R ≤ t :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hθ_diff : |θ - s₀| ≤ 1 / Real.sqrt t := (le_div_iff₀' (Real.sqrt_pos.mpr ht_pos)).mpr hlayer
  have hθ_diff1 : |θ - s₀| ≤ 1 :=
    hθ_diff.trans (div_le_one_of_le₀ (Real.one_le_sqrt.mpr ht1) (Real.sqrt_nonneg _))
  have hθ_hi : θ ≤ s₀ + 1 := by linarith [(abs_le.mp hθ_diff1).2]
  have hx_lb : X_lb ≤ ‖x‖ := by
    have h1 := (div_le_iff₀ hs₀).mp (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
    have h2 : 2 ≤ s₀ * Real.sqrt t := (div_le_iff₀' hs₀).mp <|
      (Real.sqrt_sq (by positivity : 0 ≤ 2 / s₀)).symm.trans_le <|
        Real.sqrt_le_sqrt (((le_max_right _ ((2 / s₀) ^ 2)).trans (le_max_left _ _)).trans ht)
    have h1t : 1 / Real.sqrt t ≤ s₀ / 2 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ht_pos) zero_lt_two]; linarith
    have hxy_lb : (s₀ / 2) * t ≤ ‖x - y‖ :=
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hθ_diff).1]) ht_pos.le).trans_eq
        (velocityParam_mul_self ht_pos.ne' _)
    linarith [norm_sub_le x y]
  have hx_pos : 0 < ‖x‖ := by linarith only [hX_lb, hR, hx_lb]
  have hx_ub : ‖x‖ ≤ (s₀ + 2) * t := by
    have hxy_ub : ‖x - y‖ ≤ (s₀ + 1) * t := (velocityParam_mul_self ht_pos.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_right hθ_hi ht_pos.le)
    have := (norm_sub_triangle x hy).2; nlinarith only [ht_R, this, hxy_ub]
  have hxhat : ‖unitDir x‖ = 1 := norm_unitDir (norm_pos_iff.mp hx_pos)
  have hA1_lb : 1 / 4 ≤ globalA1 hv_cont hv_supp hpos θ (unitDir x) y := by
    by_cases hle : θ ≤ s₀
    · rw [globalA1_of_le hv_cont hv_supp hpos hle]; norm_num
    · push Not at hle; have hC_pos := hc_min.trans_le (hfar (unitDir x) hxhat)
      have h_eq : globalA1 hv_cont hv_supp hpos θ (unitDir x) y - 1 / 2 =
          (gamma1Coeff d lam₀ v ψ θ (unitDir x) y - gamma1Coeff d lam₀ v ψ s₀ (unitDir x) y) /
            groundStateFarField hv_cont hv_supp hpos (unitDir x) := by
        rw [globalA1_of_gt hv_cont hv_supp hpos hle, sub_div,
          ← globalA1_eq_div_of_norm_eq_one hv_cont hv_supp hpos s₀ hxhat y,
          globalA1_of_le hv_cont hv_supp hpos le_rfl]
      have h_int_bd := integral_mul_v_groundState_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB
        (f := fun z ↦ Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ) * (bTransition lam₀ θ (unitDir x) y z - 1))
        ((by fun_prop : Continuous fun z : Space d ↦ Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ)).mul
          (((continuous_bTransition lam₀).comp (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_id)))).sub continuous_const))
        (by positivity : 0 ≤ Real.exp (s₀ * R) * (Real.exp (2 * R) * (2 * R / Real.sqrt t)))
        fun z hz ↦ by
          have hz_in : |⟪unitDir x, z⟫_ℝ| ≤ R := (abs_real_inner_le_norm (unitDir x) z).trans
            (by rw [hxhat, one_mul]; exact mem_closedBall_zero_iff.mp hz)
          have hzy : |⟪unitDir x, z - y⟫_ℝ| ≤ 2 * R := by
            have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
            have hsubR : ‖z - y‖ ≤ 2 * R := (norm_sub_le z y).trans (by linarith)
            exact (abs_real_inner_le_norm (unitDir x) (z - y)).trans
              (by rw [hxhat, one_mul]; exact hsubR)
          have hsub := abs_exp_sub_exp_le (abs_mul (θ - s₀) _ ▸ (mul_le_mul hθ_diff1 hzy
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _) : |(θ - s₀) * ⟪unitDir x, z - y⟫_ℝ|
            ≤ 2 * R) (show |(0 : ℝ)| ≤ 2 * R by rw [abs_zero]; positivity)
          rw [Real.exp_zero, sub_zero, abs_mul] at hsub
          rw [abs_mul, abs_of_pos (Real.exp_pos _), bTransition_of_gt hle]
          exact mul_le_mul (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (abs_le.mp hz_in).2 hs₀.le)) (hsub.trans <|
            mul_le_mul_of_nonneg_left
              ((mul_le_mul hθ_diff hzy (abs_nonneg _) (by positivity)).trans_eq
                (by ring)) (Real.exp_pos _).le) (abs_nonneg _) (Real.exp_pos _).le
      have hi2_raw : Integrable fun z ↦ Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ) * (v z * ψ z) := by
        simpa only [zero_sub, inner_neg_right, neg_mul_neg] using
          (integral_exp_neg_inner_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB
            s₀ (unitDir x) 0 (by rw [norm_zero, zero_add, hxhat, mul_one, abs_of_pos hs₀])).1
      have hi1 : Integrable fun z ↦
          Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ) * bTransition lam₀ θ (unitDir x) y z * v z * ψ z :=
        (h_int_bd.1.add hi2_raw).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, ψ]; ring)
      have hi2 : Integrable fun z ↦
          Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ) * bTransition lam₀ s₀ (unitDir x) y z * v z * ψ z :=
        hi2_raw.congr (ae_of_all _ fun _ ↦ by
          dsimp only [s₀, ψ]; rw [bTransition_of_le le_rfl]; ring)
      have h_sub_eq : gamma1Coeff d lam₀ v ψ θ (unitDir x) y -
          gamma1Coeff d lam₀ v ψ s₀ (unitDir x) y = K_g1 * ∫ z, Real.exp (s₀ * ⟪unitDir x, z⟫_ℝ) *
            (bTransition lam₀ θ (unitDir x) y z - 1) * (v z * ψ z) := by
        rw [gamma1Coeff_def, gamma1Coeff_def, ← mul_sub, ← integral_sub hi1 hi2]
        congr 1; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
        dsimp only [s₀]; rw [bTransition_of_le le_rfl]; ring
      have hK_g1 : 0 < K_g1 := by dsimp [K_g1]; rw [hConeZero_eq]; positivity
      have h_t : C_g1 / Real.sqrt t ≤ 1 / 4 := by
        have h1 := (Real.sqrt_sq (by positivity : 0 ≤ 4 * C_g1)).symm.trans_le (Real.sqrt_le_sqrt
          (((le_max_right _ ((4 * C_g1) ^ 2)).trans (le_max_right _ _)).trans ht))
        rw [div_le_iff₀ (Real.sqrt_pos.mpr ht_pos)]; linarith
      have h_quot : |globalA1 hv_cont hv_supp hpos θ (unitDir x) y - 1 / 2| ≤ 1 / 4 := by
        have hcmin_eq : K_g1 * (Real.exp (s₀ * R) * (Real.exp (2 * R) * (2 * R / Real.sqrt t)) *
            (M * B) * volume.real (Metric.closedBall (0 : Space d) R)) =
            (C_g1 / Real.sqrt t) * c_min := by
          dsimp [C_g1]; field_simp [hc_min.ne', (Real.sqrt_pos.mpr ht_pos).ne']
        rw [h_eq, abs_div, abs_of_pos hC_pos, div_le_iff₀ hC_pos, h_sub_eq, abs_mul,
          abs_of_pos hK_g1]
        exact ((mul_le_mul_of_nonneg_left h_int_bd.2 hK_g1.le).trans_eq hcmin_eq).trans
          (mul_le_mul h_t (hfar (unitDir x) hxhat) hc_min.le (by norm_num))
      linarith [(abs_le.mp h_quot).1]
  have hu_lb : -1 ≤ u := (le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr <| by
    have h2 : |Real.sqrt t * (s₀ - θ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]; exact hlayer
    nlinarith [(abs_le.mp h2).1, Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have herf_lb : 1 + TauCeti.Real.erf (-1) ≤ 1 + TauCeti.Real.erf u := by
    linarith [TauCeti.Real.strictMono_erf.monotone hu_lb]
  have hψ_x := hψx_lb x hx_lb; have hψ_y : c_y ≤ ψ y := hψ_minR y hy
  have hfirst_pos : 0 < Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
      globalA1 hv_cont hv_supp hpos θ (unitDir x) y := by
    have := groundState_pos hv_cont hv_supp hpos x; have := groundState_pos hv_cont hv_supp hpos y
    have : 0 < 1 + TauCeti.Real.erf u := herf_m1.trans_le herf_lb
    have : 0 < globalA1 hv_cont hv_supp hpos θ (unitDir x) y := by linarith
    positivity
  refine ⟨hfirst_pos, ?_⟩
  have hexp_p0 : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤
      Real.exp (s₀ * R) * (Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖)) := by
    have h1 := cone_phase_sub_erf_sq_eq ht_pos hlam₀.le x y; dsimp only at h1
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by
      linarith only [h1, sq_nonneg u, mul_le_mul_of_nonneg_left (norm_sub_triangle x hy).2 hs₀.le])
  have hpow_t : t ^ (-(d : ℝ) / 2) ≤
      (s₀ + 2) ^ (((d : ℝ) - 1) / 2) * t ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hx_pos hx_ub (one_sub_dim_half_nonpos (d := d))
    rw [Real.mul_rpow (by positivity) ht_pos.le] at h1
    have h1' : t ^ ((1 - (d : ℝ)) / 2) ≤ (s₀ + 2) ^ (((d : ℝ) - 1) / 2) *
        ‖x‖ ^ ((1 - (d : ℝ)) / 2) := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq' (by
      rw [← mul_assoc, ← Real.rpow_add (by positivity),
        show (((d : ℝ) - 1) / 2 + (1 - (d : ℝ)) / 2) = 0 by ring, Real.rpow_zero, one_mul])
    exact ((show t ^ (-(d : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ ((1 - (d : ℝ)) / 2) by
      rw [← Real.rpow_add ht_pos]; congr 1; ring) ▸
      mul_le_mul_of_nonneg_left h1' (by positivity)).trans_eq (by ring)
  have hp0_bd : p0 t (x - y) ≤ C_p * t ^ (-(1 / 2 : ℝ)) *
      (Real.exp (lam₀ * t) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)) := by
    rw [p0_eq, Real.mul_rpow (by positivity) ht_pos.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow_t (by positivity)) hexp_p0
      (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [C_p]; ring)
  have hA2_bd := hA2 (theta := θ) (by rw [inv_inv]; exact hθ_hi) (norm_unitDir_le_one (x - y)) hy
  have hψx_nn : 0 ≤ ψ x := (groundState_pos hv_cont hv_supp hpos x).le
  have hψy_nn : 0 ≤ ψ y := (groundState_pos hv_cont hv_supp hpos y).le
  have herf_nn : 0 ≤ 1 + TauCeti.Real.erf u := (herf_m1.trans_le herf_lb).le
  have h_prod_le : (c_gf / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) * c_y *
      (1 + TauCeti.Real.erf (-1)) * (1 / 4) ≤
      ψ x * ψ y * (1 + TauCeti.Real.erf u) * globalA1 hv_cont hv_supp hpos θ (unitDir x) y := by
    calc _ ≤ ψ x * ψ y * (1 + TauCeti.Real.erf u) *
            globalA1 hv_cont hv_supp hpos θ (unitDir x) y := by gcongr
      _ = _ := rfl
  calc p0 t (x - y) * |globalA2 hv_cont hv_supp hpos θ (unitDir (x - y)) y|
      ≤ (C_p * t ^ (-(1 / 2 : ℝ)) *
          (Real.exp (lam₀ * t) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖))) * C_A2 :=
        mul_le_mul hp0_bd hA2_bd (abs_nonneg _) (by positivity)
    _ = C * t ^ (-(1 / 2 : ℝ)) * (Real.exp (lam₀ * t) *
          ((c_gf / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) * c_y *
            (1 + TauCeti.Real.erf (-1)) * (1 / 4))) := by
        dsimp [C]; field_simp [hc_gf.ne', hc_y.ne', herf_m1.ne']
    _ ≤ C * t ^ (-(1 / 2 : ℝ)) * (Real.exp (lam₀ * t) *
          (ψ x * ψ y * (1 + TauCeti.Real.erf u) *
            globalA1 hv_cont hv_supp hpos θ (unitDir x) y)) := by gcongr
    _ = C * t ^ (-(1 / 2 : ℝ)) * (Real.exp (lam₀ * t) * ψ x * ψ y *
          (1 + TauCeti.Real.erf u) * globalA1 hv_cont hv_supp hpos θ (unitDir x) y) := by ring

/-- Explicit pole coefficient `d(θ, α, y)` of the first term in `globalLimit_theorem` for
`θ > √(2λ₀)`, cancelling the pole of `γ₂(θ, α, y)` in `globalA2` (`\label{Att}`, `main.tex`
lines 851, 865–881). -/
def exteriorPoleCoeff {d : ℕ} (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
      (Real.sqrt (2 * lam0) * (theta - Real.sqrt (2 * lam0)))) * ψ y *
    ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z

/-- Defining formula for `exteriorPoleCoeff`. -/
theorem exteriorPoleCoeff_def {d : ℕ} (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    exteriorPoleCoeff lam0 v ψ theta alpha y =
      ((theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
          (Real.sqrt (2 * lam0) * (theta - Real.sqrt (2 * lam0)))) * ψ y *
        ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by
  unfold exteriorPoleCoeff; rfl

private lemma exp_bounds_of_abs_le {x B : ℝ} (h : |x| ≤ B) :
    Real.exp (-B) ≤ Real.exp x ∧ Real.exp x ≤ Real.exp B :=
  ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩

/-- Uniform two-sided order `c₁ / (θ - √(2λ₀)) ≤ d(θ, α, y) ≤ c₂ / (θ - √(2λ₀))` for
`exteriorPoleCoeff` near `θ = √(2λ₀)` (`main.tex` line 857). -/
theorem exteriorPoleCoeff_bounds [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ γ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ {theta : ℝ} {alpha y : EuclideanSpace ℝ (Fin d)},
      Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < theta →
      theta - Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) ≤ γ →
      ‖alpha‖ = 1 → ‖y‖ ≤ R →
      c₁ / (theta - Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)) ≤
        exteriorPoleCoeff (principalEigenvalue hv_cont hv_supp) v
          (groundState hv_cont hv_supp hpos) theta alpha y ∧
      exteriorPoleCoeff (principalEigenvalue hv_cont hv_supp) v
          (groundState hv_cont hv_supp hpos) theta alpha y ≤
        c₂ / (theta - Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)) := by
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀); have hd_nn := @one_sub_dim_half_nonpos d _
  obtain ⟨_, _, _, _, _, _, B, _, hψB, c_y, hc_y, hψ_minR⟩ :=
    v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨γ₀, hγ₀, I_min, hI_min, I_max, _, hI⟩ :=
    integral_exp_inner_v_groundState_bounds hv_cont hv_supp hpos
  let γ := min γ₀ (s₀ / 2)
  let c₁ := ((3 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) / s₀) * c_y * Real.exp (-(2 * s₀ * R)) * I_min
  let c₂ := ((1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) / s₀) * B * Real.exp (2 * s₀ * R) * I_max
  refine ⟨γ, lt_min hγ₀ (half_pos hs₀), c₁, by dsimp [c₁]; positivity, c₂,
    by dsimp [c₂]; positivity, fun {theta alpha y} hlt hle hα hy ↦ ?_⟩
  have hdiff_pos : 0 < theta - s₀ := sub_pos.mpr hlt; have hθ_pos := hs₀.trans hlt
  have hleR : theta - s₀ ≤ s₀ / 2 := hle.trans (min_le_right _ _)
  have hrl : (3 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) ≤ (theta / s₀) ^ ((1 - (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hθ_pos hs₀) ((div_le_iff₀ hs₀).mpr (by linarith)) hd_nn
  have hrh : (theta / s₀) ^ ((1 - (d : ℝ)) / 2) ≤ (1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) ((le_div_iff₀ hs₀).mpr (by linarith)) hd_nn
  have heq_int : ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z =
      Real.exp (-theta * ⟪alpha, y⟫_ℝ) * ∫ z, Real.exp (theta * ⟪alpha, z⟫_ℝ) * v z * ψ z := by
    rw [← integral_const_mul]; congr 1 with z
    have hx : Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) =
        Real.exp (-theta * ⟪alpha, y⟫_ℝ) * Real.exp (theta * ⟪alpha, z⟫_ℝ) := by
      rw [← Real.exp_add, inner_sub_right]; congr 1; ring
    linear_combination (v z * ψ z) * hx
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_bounds_of_abs_le (x := -theta * ⟪alpha, y⟫_ℝ) (B := 2 * s₀ * R)
    (by rw [abs_mul, abs_neg, abs_of_pos hθ_pos]
        exact mul_le_mul (by linarith) ((abs_real_inner_le_norm alpha y).trans
          (by rw [hα, one_mul]; exact hy)) (abs_nonneg _) (by positivity))
  obtain ⟨hI_lo, hI_hi⟩ := hI ((abs_of_pos hdiff_pos).symm ▸ (hle.trans (min_le_left _ _))) hα
  have hψy_le : ψ y ≤ B := (le_abs_self _).trans (hψB y)
  have hψy_ge := hψ_minR y hy; have hden_pos : 0 < s₀ * (theta - s₀) := by positivity
  have hψy_nn : 0 ≤ ψ y := (groundState_pos hv_cont hv_supp hpos y).le
  have hI_nn : 0 ≤ ∫ z, Real.exp (theta * ⟪alpha, z⟫_ℝ) * v z * ψ z := hI_min.le.trans hI_lo
  rw [exteriorPoleCoeff_def, heq_int]; dsimp only [lam₀, ψ, s₀] at *
  refine ⟨?_, ?_⟩
  · calc c₁ / (theta - s₀) = ((3 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (theta - s₀))) * c_y *
            (Real.exp (-(2 * s₀ * R)) * I_min) := by
          dsimp [c₁]; field_simp [hs₀.ne', hdiff_pos.ne']
      _ ≤ _ := by gcongr
  · calc _ ≤ ((1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (theta - s₀))) * B *
            (Real.exp (2 * s₀ * R) * I_max) := by gcongr
      _ = c₂ / (theta - s₀) := by dsimp [c₂]; field_simp [hs₀.ne', hdiff_pos.ne']

private lemma pole_prefactor_eq {d : ℕ} {lam0 t theta : ℝ} (hlam : 0 < lam0) (ht : 0 < t)
    (hθ : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0)) :
    let s₀ := Real.sqrt (2 * lam0)
    let K := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam0
    K * (Real.sqrt Real.pi * (Real.sqrt t * (theta - s₀) / Real.sqrt 2))⁻¹ *
        (theta * t) ^ ((1 - (d : ℝ)) / 2) =
      ((theta / s₀) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (theta - s₀))) *
        (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  intro s₀ K; have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_assoc, Real.mul_self_sqrt zero_le_two, ← Real.rpow_add_one two_ne_zero]; norm_num
  have hpi : (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 *
      (Real.sqrt 2 / Real.sqrt Real.pi) = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    calc _ = (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) *
          (((2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 * Real.sqrt 2) *
            (Real.sqrt Real.pi)⁻¹) := by ring
      _ = (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
          rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le,
            ← Real.mul_rpow zero_le_two Real.pi_pos.le]
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hs : (2 * lam0) ^ (((d : ℝ) - 3) / 4) = (s₀ ^ ((1 - (d : ℝ)) / 2))⁻¹ * s₀⁻¹ := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * lam0), ← Real.rpow_natCast s₀ 2,
      ← Real.rpow_mul hs₀.le, ← Real.rpow_neg hs₀.le, ← Real.rpow_neg_one, ← Real.rpow_add hs₀]
    congr 1; push_cast; ring
  have ht_p : (Real.sqrt t)⁻¹ * t ^ ((1 - (d : ℝ)) / 2) = t ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
  have hθ_p : theta ^ ((1 - (d : ℝ)) / 2) * (s₀ ^ ((1 - (d : ℝ)) / 2))⁻¹ =
      (theta / s₀) ^ ((1 - (d : ℝ)) / 2) := by rw [← div_eq_mul_inv, ← Real.div_rpow hθ.le hs₀.le]
  have hinv : (Real.sqrt Real.pi * (Real.sqrt t * (theta - s₀) / Real.sqrt 2))⁻¹ =
      (Real.sqrt 2 / Real.sqrt Real.pi) * (Real.sqrt t)⁻¹ * (theta - s₀)⁻¹ := by
    have := sub_ne_zero.mpr hne; field_simp
  dsimp [K]
  rw [hConeZero_eq, hs, Real.mul_rpow hθ.le ht.le, Real.mul_rpow (by positivity) ht.le, hinv]
  calc _ = ((2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt 2 *
          (Real.sqrt 2 / Real.sqrt Real.pi)) * ((Real.sqrt t)⁻¹ * t ^ ((1 - (d : ℝ)) / 2)) *
          (theta ^ ((1 - (d : ℝ)) / 2) * (s₀ ^ ((1 - (d : ℝ)) / 2))⁻¹) *
          (s₀⁻¹ * (theta - s₀)⁻¹) := by ring
    _ = _ := by rw [hpi, ht_p, hθ_p]; field_simp [hs₀.ne', sub_ne_zero.mpr hne]

private lemma firstTerm_saddle_pole_eq [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {t : ℝ} (ht : 0 < t) {x y : Space d}
    (hx : 0 < ‖x‖)
    (hθ : Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < velocityParam t (x - y)) :
    let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
    let s₀ := Real.sqrt (2 * lam₀); let θ := velocityParam t (x - y); let xhat := unitDir x
    let u := Real.sqrt t * (s₀ - θ) / Real.sqrt 2
    (Real.exp (lam₀ * t) * ψ y * gamma1Coeff d lam₀ v ψ θ xhat y) *
        (‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)) *
        ((Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2)) =
      exteriorPoleCoeff lam₀ v ψ θ xhat y * p0 t (x - y) *
        ((‖x‖ / ‖x - y‖) ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ))) := by
  intro lam₀ ψ s₀ θ xhat u; have hlam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have hθ_pos := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam₀)).trans hθ
  have hxy_eq : ‖x - y‖ = θ * t := (velocityParam_mul_self ht.ne' _).symm
  have hu_abs : |u| = Real.sqrt t * (θ - s₀) / Real.sqrt 2 := by
    rw [abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr ht)
      (by linarith)) (Real.sqrt_pos.mpr zero_lt_two))]; ring
  have hdiv_rpow : (‖x‖ / (θ * t)) ^ ((1 - (d : ℝ)) / 2) * (θ * t) ^ ((1 - (d : ℝ)) / 2) =
      ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by
    rw [Real.div_rpow hx.le (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hc := cone_phase_sub_erf_sq_eq ht hlam₀.le x y; dsimp only [lam₀, ψ, s₀, θ, xhat, u] at hc ⊢
  have hexp : Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖) * Real.exp (-u ^ 2) *
      Real.exp (s₀ * ⟪xhat, y⟫_ℝ) = Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
        Real.exp (-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [lam₀, ψ, s₀, θ, xhat, u] at hc ⊢; linarith only [hc]
  rw [gamma1Coeff_of_gt_eq hv_cont hv_supp hpos hθ xhat y, hu_abs, exteriorPoleCoeff_def, p0_eq,
    hxy_eq, ← hdiv_rpow]
  calc _ = ((‖x‖ / (θ * t)) ^ ((1 - (d : ℝ)) / 2) * (Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖) *
          Real.exp (-u ^ 2) * Real.exp (s₀ * ⟪xhat, y⟫_ℝ))) *
        (((2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * hConeZero d lam₀) *
          (Real.sqrt Real.pi * (Real.sqrt t * (θ - s₀) / Real.sqrt 2))⁻¹ *
          (θ * t) ^ ((1 - (d : ℝ)) / 2)) *
        ψ y * ∫ z, Real.exp (-θ * ⟪xhat, y - z⟫_ℝ) * v z * ψ z := by
        dsimp only [lam₀, ψ, s₀, θ, xhat, u]; ring
    _ = _ := by
        rw [hexp, pole_prefactor_eq (d := d) hlam₀ ht hθ_pos hθ.ne', ← hxy_eq]
        dsimp only [lam₀, ψ, s₀, θ, xhat, u]; ring

/-- **Remark 2 & Section 3 Appendix (Exterior-Transition Term Order)** (`main.tex` lines 235,
849–858): on `1 ≤ √t (θ - √(2λ₀))` and `θ - √(2λ₀) ≤ γ`, the first term of `globalLimit_theorem`
has exact two-sided order `p₀(t, x - y) / (θ - √(2λ₀))`. -/
theorem globalLimit_exterior_term_order [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ γ > 0, ∃ T₀ ≥ (1 : ℝ), ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        T₀ ≤ t →
        1 ≤ Real.sqrt t * (velocityParam t (x - y) -
          Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)) →
        velocityParam t (x - y) -
          Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) ≤ γ →
        ‖y‖ ≤ R →
        (c₁ / (velocityParam t (x - y) -
            Real.sqrt (2 * principalEigenvalue hv_cont hv_supp))) * p0 t (x - y) ≤
          Real.exp (principalEigenvalue hv_cont hv_supp * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
            (1 + TauCeti.Real.erf (Real.sqrt t *
              (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                velocityParam t (x - y)) / Real.sqrt 2)) *
            globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y ∧
        Real.exp (principalEigenvalue hv_cont hv_supp * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
            (1 + TauCeti.Real.erf (Real.sqrt t *
              (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                velocityParam t (x - y)) / Real.sqrt 2)) *
            globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y ≤
          (c₂ / (velocityParam t (x - y) -
            Real.sqrt (2 * principalEigenvalue hv_cont hv_supp))) * p0 t (x - y) := by
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀); obtain ⟨hR, _, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity); have hd_nn := @one_sub_dim_half_nonpos d _
  obtain ⟨γ, hγ_pos, c_p1, hc_p1, c_p2, _, h_pole⟩ := exteriorPoleCoeff_bounds hv_cont hv_supp hpos
  obtain ⟨X_m, hX_m, _, _, _, _, hdiv_bds⟩ := groundState_div_farField_bounds hv_cont hv_supp hpos
  have herf_m1 : 0 < 1 + TauCeti.Real.erf (-1) := by linarith [TauCeti.Real.neg_one_lt_erf (-1)]
  let c_mills := min (1 / 2 : ℝ) ((1 + TauCeti.Real.erf (-1)) * (Real.sqrt Real.pi / Real.sqrt 2))
  have hc_mills : 0 < c_mills := lt_min (by norm_num) (mul_pos herf_m1 (by positivity))
  let c₁ := (1 / 2 : ℝ) * c_mills * (2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-(2 * s₀ * R)) * c_p1
  let c₂ := (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (2 * s₀ * R) * c_p2
  refine ⟨γ, hγ_pos, max 1 (max (2 * R / s₀) ((X_m + R) / s₀)), le_max_left _ _, c₁,
    by dsimp [c₁]; positivity, c₂, by dsimp [c₂]; positivity, fun {t x y} ht hsq hγ hy ↦ ?_⟩
  set θ := velocityParam t (x - y); set u := Real.sqrt t * (s₀ - θ) / Real.sqrt 2
  set xhat := unitDir x; have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hθ_gt : s₀ < θ := by
    linarith only [pos_of_mul_pos_right (zero_lt_one.trans_le hsq) (Real.sqrt_nonneg t)]
  have hxy_eq : ‖x - y‖ = θ * t := (velocityParam_mul_self ht_pos.ne' _).symm
  have hxy_2R : 2 * R ≤ ‖x - y‖ := by
    have h1 := (div_le_iff₀ hs₀).mp (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
    nlinarith only [h1, hθ_gt.le, hxy_eq, ht_pos.le]
  have hx_m : X_m ≤ ‖x‖ := by
    have h1 := (div_le_iff₀ hs₀).mp (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    linarith only [show X_m + R ≤ ‖x - y‖ by nlinarith only [h1, hθ_gt.le, hxy_eq, ht_pos.le],
      norm_sub_le x y, hy]
  have hx_pos : 0 < ‖x‖ := by linarith only [hX_m, hR, hx_m]
  have hxy_pos : 0 < ‖x - y‖ := by linarith only [hR, hxy_2R]
  have hxhat : ‖xhat‖ = 1 := norm_unitDir (norm_pos_iff.mp hx_pos)
  obtain ⟨hx_lo, hx_hi, _, hxy_diff⟩ := norm_cmp_and_geo_diff hy hxy_2R (norm_pos_iff.mp hxy_pos)
  have hxp_lo : (2 : ℝ) ^ ((1 - (d : ℝ)) / 2) ≤ (‖x‖ / ‖x - y‖) ^ ((1 - (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hx_pos hxy_pos) ((div_le_iff₀ hxy_pos).mpr hx_hi) hd_nn
  have hxp_hi : (‖x‖ / ‖x - y‖) ^ ((1 - (d : ℝ)) / 2) ≤ (1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num)
      ((le_div_iff₀ hxy_pos).mpr (by linarith [hx_lo])) hd_nn
  obtain ⟨hC_x, _, _, hψ_lo, hψ_hi⟩ := hdiv_bds x hx_m
  have hu_ub : u ≤ -(1 / Real.sqrt 2) := (div_le_div_of_nonneg_right
    (by linarith only [hsq] : Real.sqrt t * (s₀ - θ) ≤ -1) (Real.sqrt_nonneg 2)).trans_eq (by ring)
  have hu_neg : u < 0 := lt_of_le_of_lt hu_ub (neg_lt_zero.mpr (by positivity))
  let T_erf := (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2)
  have htail_pos : 0 < T_erf := by dsimp [T_erf]; have := abs_pos.mpr hu_neg.ne; positivity
  have herf_lo : c_mills * T_erf ≤ 1 + TauCeti.Real.erf u := by
    rcases le_or_gt u (-1) with hum1 | hum1
    · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by
        linarith only [div_le_div_of_nonneg_left zero_le_one zero_lt_two
          (by nlinarith only [hum1] : 2 ≤ 2 * u ^ 2)])) htail_pos.le).trans
        ((mul_assoc _ _ _).symm.trans_le (tail_lower_le_one_add_erf hu_neg))
    · have htail_ub : T_erf ≤ Real.sqrt 2 / Real.sqrt Real.pi :=
        (mul_le_mul (inv_anti₀ (by positivity : 0 < Real.sqrt Real.pi * (1 / Real.sqrt 2))
          (mul_le_mul_of_nonneg_left (by rw [abs_of_neg hu_neg]; linarith only [hu_ub])
            (Real.sqrt_nonneg _))) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
          (Real.exp_pos _).le (by positivity)).trans_eq
          (by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne'])
      have h_mul : c_mills * T_erf ≤ 1 + TauCeti.Real.erf (-1) :=
        (mul_le_mul (min_le_right _ _) htail_ub htail_pos.le (by positivity)).trans_eq (by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne'])
      linarith only [h_mul, TauCeti.Real.strictMono_erf.monotone hum1.le]
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_bounds_of_abs_le (x := -s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ))
    (B := 2 * s₀ * R) (by rw [abs_mul, abs_neg, abs_of_pos hs₀]
                          nlinarith only [hs₀.le, hR.le, mul_le_mul_of_nonneg_left hxy_diff hs₀.le])
  obtain ⟨hpole_lo, hpole_hi⟩ := h_pole hθ_gt hγ hxhat hy
  let F_x := ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)
  have hF_pos : 0 < F_x := by positivity
  have hR₁_lo : 1 / 2 ≤ (ψ x / groundStateFarField hv_cont hv_supp hpos xhat) / F_x :=
    (le_div_iff₀ hF_pos).mpr (by dsimp only [F_x, s₀, ψ]; linarith)
  have hR₁_hi : (ψ x / groundStateFarField hv_cont hv_supp hpos xhat) / F_x ≤ 3 / 2 :=
    (div_le_iff₀ hF_pos).mpr (by dsimp only [F_x, s₀, ψ]; linarith)
  have hR₂_lo : c_mills ≤ (1 + TauCeti.Real.erf u) / T_erf := (le_div_iff₀ htail_pos).mpr herf_lo
  have hR₂_hi : (1 + TauCeti.Real.erf u) / T_erf ≤ 1 :=
    (div_le_one htail_pos).mpr (one_add_erf_le_tail hu_neg)
  have hfirst_eq : Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
      globalA1 hv_cont hv_supp hpos θ xhat y =
      ((ψ x / groundStateFarField hv_cont hv_supp hpos xhat) / F_x) *
        ((1 + TauCeti.Real.erf u) / T_erf) *
        ((‖x‖ / ‖x - y‖) ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ))) *
        (exteriorPoleCoeff lam₀ v ψ θ xhat y * p0 t (x - y)) := by
    have hsp := firstTerm_saddle_pole_eq hv_cont hv_supp hpos ht_pos hx_pos hθ_gt (y := y)
    dsimp only at hsp; rw [globalA1_of_gt hv_cont hv_supp hpos hθ_gt]
    calc _ = ((ψ x / groundStateFarField hv_cont hv_supp hpos xhat) / F_x) *
          ((1 + TauCeti.Real.erf u) / T_erf) *
          ((Real.exp (lam₀ * t) * ψ y * gamma1Coeff d lam₀ v ψ θ xhat y) * F_x * T_erf) := by
          dsimp only [ψ, lam₀]; field_simp [hC_x.ne', hF_pos.ne', htail_pos.ne']
      _ = _ := by rw [hsp]; ring
  have hp0_nn := (p0_pos ht_pos (x - y)).le; have hdiff_nn := (sub_pos.mpr hθ_gt).le
  have hpole_nn := (div_nonneg hc_p1.le hdiff_nn).trans hpole_lo
  have hR1_nn : 0 ≤ (ψ x / groundStateFarField hv_cont hv_supp hpos xhat) / F_x := by linarith
  have hR2_nn : 0 ≤ (1 + TauCeti.Real.erf u) / T_erf := by linarith
  rw [hfirst_eq]
  refine ⟨?_, ?_⟩
  · calc (c₁ / (θ - s₀)) * p0 t (x - y)
        = (1 / 2 : ℝ) * c_mills * ((2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (-(2 * s₀ * R))) *
            (c_p1 / (θ - s₀) * p0 t (x - y)) := by dsimp [c₁]; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (3 / 2 : ℝ) * 1 * ((1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (2 * s₀ * R)) *
            (c_p2 / (θ - s₀) * p0 t (x - y)) := by gcongr
      _ = (c₂ / (θ - s₀)) * p0 t (x - y) := by dsimp [c₂]; ring

/-- **Section 3 Appendix (Exterior-Cone Pole Identification for First Term)** (`\label{Att}`,
`main.tex` lines 849–856): on `exteriorCone lam₀ eps y` with `θ ≤ ε₀⁻¹`, `‖y‖ ≤ R`, and
`X₀ ≤ ‖x - y‖`, the first term of `globalLimit_theorem` equals
`exteriorPoleCoeff λ₀ v ψ θ α y * p₀(t, x - y) + O(p₀(t, x - y) ‖x - y‖^{-1/2})`. -/
theorem globalLimit_exterior_firstTerm_asymptotic [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps eps0 : ℝ}, 0 < eps → 0 < eps0 →
      ∃ X₀ ≥ (1 : ℝ), ∃ C > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        (t, x) ∈ exteriorCone (principalEigenvalue hv_cont hv_supp) eps y →
        velocityParam t (x - y) ≤ eps0⁻¹ → ‖y‖ ≤ R → X₀ ≤ ‖x - y‖ →
        |Real.exp (principalEigenvalue hv_cont hv_supp * t) *
            groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
            (1 + TauCeti.Real.erf (Real.sqrt t *
              (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                velocityParam t (x - y)) / Real.sqrt 2)) *
            globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y -
          exteriorPoleCoeff (principalEigenvalue hv_cont hv_supp) v
            (groundState hv_cont hv_supp hpos) (velocityParam t (x - y))
            (unitDir (x - y)) y * p0 t (x - y)| ≤
          C * p0 t (x - y) * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
  intro eps eps0 heps heps0
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀); have hd_nn := @one_sub_dim_half_nonpos d _
  obtain ⟨hR, _, M, hM, hv_suppR, hvM, B, _, hψB, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨X_m, hX_m, C_as, hC_as, c_min, hc_min, hdiv_bds⟩ :=
    groundState_div_farField_bounds hv_cont hv_supp hpos
  let V_b := volume.real (Metric.closedBall (0 : Space d) R)
  let M_pre := ((s₀ + eps) / s₀) ^ ((1 - (d : ℝ)) / 2) / (s₀ * eps) * B
  let M_int := Real.exp (eps0⁻¹ * (2 * R)) * (M * B) * V_b; let M_pole := M_pre * M_int
  let C_P2 := M_pole * ((1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (s₀ * R))
  let C_rp := |(1 - (d : ℝ)) / 2| * (2 : ℝ) ^ (1 - (1 - (d : ℝ)) / 2) * R
  let C_1 := 2 * (C_as / c_min) * C_P2; let C_2 := (eps0 * eps ^ 2)⁻¹ * C_P2
  let C_3 := M_pole * Real.exp (s₀ * R) * (C_rp + s₀ * R ^ 2)
  let C_4 := M_pre * (Real.exp (eps0⁻¹ * (2 * R)) * eps0⁻¹ * 4 * R ^ 2 * (M * B) * V_b)
  refine ⟨max 1 (max (2 * R + 1) (X_m + R)), le_max_left _ _, C_1 + C_2 + C_3 + C_4 + 1,
    by dsimp [C_1, C_2, C_3, C_4, C_P2, C_rp, M_pole, M_pre, M_int, V_b]; positivity,
    fun {t x y} hcone hθ_ub hy hxy_ge ↦ ?_⟩
  set θ := velocityParam t (x - y); set xhat := unitDir x; set α := unitDir (x - y)
  set u := Real.sqrt t * (s₀ - θ) / Real.sqrt 2; have ht_pos : 0 < t := hcone.1
  have hθ_ge : s₀ + eps ≤ θ := hcone.2; have hθ_gt : s₀ < θ := by linarith only [heps, hθ_ge]
  have hθ_pos := hs₀.trans hθ_gt
  have hxy_2R : 2 * R ≤ ‖x - y‖ := by
    linarith only [((le_max_left _ _).trans (le_max_right _ _)).trans hxy_ge]
  have hx_m : X_m ≤ ‖x‖ := by
    linarith only [((le_max_right _ _).trans (le_max_right _ _)).trans hxy_ge, norm_sub_le x y, hy]
  have hx_pos : 0 < ‖x‖ := by linarith only [hX_m, hR, hx_m]
  have hxy_pos : 0 < ‖x - y‖ := by linarith only [hR, hxy_2R]
  have hx_ne := norm_pos_iff.mp hx_pos; have hxy_ne := norm_pos_iff.mp hxy_pos
  have hxhat := norm_unitDir hx_ne; have hα := norm_unitDir hxy_ne
  obtain ⟨hx_lo, hx_hi, hgeo2, hgeo2_R⟩ := norm_cmp_and_geo_diff hy hxy_2R hxy_ne
  have h_pre : |(θ / s₀) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (θ - s₀)) * ψ y| ≤ M_pre := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right hθ_ge hs₀.le) hd_nn) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [hθ_ge]) hs₀.le))
      (hψB y) (abs_nonneg _) (by positivity)
  have hi_fun : ∀ dir : Space d, ‖dir‖ = 1 → Integrable (fun z ↦ Real.exp (-θ * ⟪dir, y - z⟫_ℝ) *
      (v z * ψ z)) ∧ |∫ z, Real.exp (-θ * ⟪dir, y - z⟫_ℝ) * (v z * ψ z)| ≤ M_int := fun dir hd ↦
    integral_exp_neg_inner_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB θ dir y (by
      rw [abs_of_pos hθ_pos, hd, mul_one]; exact mul_le_mul hθ_ub (by linarith) (by positivity)
        (by positivity))
  have h_pole_bd : ∀ dir : Space d, ‖dir‖ = 1 → |exteriorPoleCoeff lam₀ v ψ θ dir y| ≤ M_pole :=
    fun dir hd ↦ by
      rw [exteriorPoleCoeff_def, abs_mul]
      exact mul_le_mul h_pre (by simpa only [mul_assoc] using (hi_fun dir hd).2) (abs_nonneg _)
        (by dsimp [M_pre]; positivity)
  have hu_neg : u < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr ht_pos)
    (by linarith only [hθ_gt])) (Real.sqrt_pos.mpr zero_lt_two)
  set T_erf := (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2)
  have htail_pos : 0 < T_erf := by dsimp [T_erf]; have := abs_pos.mpr hu_neg.ne; positivity
  set F_x := ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)
  set C_x := groundStateFarField hv_cont hv_supp hpos xhat
  set G := Real.exp (lam₀ * t) * ψ y * gamma1Coeff d lam₀ v ψ θ xhat y
  set P₁ := G * F_x * (1 + TauCeti.Real.erf u); set P₂ := G * F_x * T_erf
  set P₃ := exteriorPoleCoeff lam₀ v ψ θ xhat y * p0 t (x - y)
  set P₄ := exteriorPoleCoeff lam₀ v ψ θ α y * p0 t (x - y)
  have hM_pre : 0 ≤ M_pre := by dsimp [M_pre]; positivity
  have hM_pole : 0 ≤ M_pole := mul_nonneg hM_pre (by dsimp [M_int, V_b]; positivity)
  have hp0_pos := p0_pos ht_pos (x - y); have hF_pos : 0 < F_x := by positivity
  have hP2_eq := firstTerm_saddle_pole_eq hv_cont hv_supp hpos ht_pos hx_pos hθ_gt (y := y)
  dsimp only at hP2_eq
  have hexp_geo_bd : Real.exp (-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ)) ≤ Real.exp (s₀ * R) :=
    Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg, abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left hgeo2_R hs₀.le
  have hP2_bd : |P₂| ≤ C_P2 * p0 t (x - y) := by
    dsimp only [P₂, P₃] at hP2_eq ⊢
    rw [hP2_eq, abs_mul, abs_mul, abs_of_pos hp0_pos, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos hx_pos hxy_pos) _), abs_of_pos (Real.exp_pos _)]
    have h_half_le : (1 / 2 : ℝ) ≤ ‖x‖ / ‖x - y‖ :=
      (le_div_iff₀ hxy_pos).mpr (by linarith only [hx_lo])
    have := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1 / 2 : ℝ)) h_half_le hd_nn
    have := h_pole_bd xhat hxhat
    calc _ ≤ (M_pole * p0 t (x - y)) * ((1 / 2 : ℝ) ^ ((1 - (d : ℝ)) / 2) * Real.exp (s₀ * R)) :=
          by gcongr
      _ = C_P2 * p0 t (x - y) := by dsimp [C_P2]; ring
  obtain ⟨_, _, hψ_err, _, _⟩ := hdiv_bds x hx_m
  have herf_nn : 0 ≤ 1 + TauCeti.Real.erf u := by linarith only [TauCeti.Real.neg_one_lt_erf u]
  have h_step1 : |G * (ψ x / C_x) * (1 + TauCeti.Real.erf u) - P₁| ≤
      C_1 * p0 t (x - y) * ‖x - y‖⁻¹ := by
    have hψ_err' : |ψ x / C_x - F_x| ≤ (C_as / c_min) * ‖x‖⁻¹ * F_x := by
      dsimp only [C_x, F_x, ψ, s₀, lam₀]; rw [← mul_assoc]; exact hψ_err.trans_eq (by ring)
    have h_inv : ‖x‖⁻¹ ≤ 2 * ‖x - y‖⁻¹ :=
      (inv_anti₀ (by positivity) hx_lo).trans_eq (by rw [inv_div]; ring)
    have h1 := one_add_erf_le_tail hu_neg; have hdiv_nn := div_nonneg hC_as.le hc_min.le
    calc |G * (ψ x / C_x) * (1 + TauCeti.Real.erf u) - P₁|
        = |G| * |ψ x / C_x - F_x| * (1 + TauCeti.Real.erf u) := by
          dsimp [P₁]; rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg herf_nn]
      _ ≤ |G| * ((C_as / c_min) * ‖x‖⁻¹ * F_x) * T_erf := by gcongr
      _ = (C_as / c_min) * ‖x‖⁻¹ * |P₂| := by
          dsimp [P₂]; rw [abs_mul (G * F_x) T_erf, abs_mul G F_x, abs_of_pos hF_pos,
            abs_of_pos htail_pos]; ring
      _ ≤ (C_as / c_min) * (2 * ‖x - y‖⁻¹) * (C_P2 * p0 t (x - y)) := by gcongr
      _ = C_1 * p0 t (x - y) * ‖x - y‖⁻¹ := by dsimp [C_1]; ring
  have h_step2 : |P₁ - P₂| ≤ C_2 * p0 t (x - y) * ‖x - y‖⁻¹ := by
    have ht_xy : eps0 * ‖x - y‖ ≤ t := by
      have := mul_le_mul_of_nonneg_left ((velocityParam_mul_self ht_pos.ne' _).symm ▸
        mul_le_mul_of_nonneg_right hθ_ub ht_pos.le) heps0.le
      rwa [← mul_assoc, mul_inv_cancel₀ heps0.ne', one_mul] at this
    have hu2_lb : (eps0 * eps ^ 2) * ‖x - y‖ ≤ 2 * u ^ 2 := by
      rw [show 2 * u ^ 2 = t * (θ - s₀) ^ 2 by
        dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt zero_le_two]; ring]
      exact (mul_le_mul ht_xy (pow_le_pow_left₀ heps.le (by linarith) 2)
        (by positivity) ht_pos.le).trans_eq' (by ring)
    have h_ediff : |(1 + TauCeti.Real.erf u) - T_erf| ≤ (2 * u ^ 2)⁻¹ * T_erf := by
      have hlo := tail_lower_le_one_add_erf hu_neg; have hhi := one_add_erf_le_tail hu_neg
      rw [mul_assoc] at hlo
      exact abs_le.mpr ⟨by linarith only [hlo, show (1 - 1 / (2 * u ^ 2)) * T_erf =
          T_erf - (2 * u ^ 2)⁻¹ * T_erf by ring],
        by linarith only [hhi, show (0 : ℝ) ≤ (2 * u ^ 2)⁻¹ * T_erf by positivity]⟩
    have hinv_u := inv_anti₀ (by positivity : 0 < eps0 * eps ^ 2 * ‖x - y‖) hu2_lb
    calc |P₁ - P₂| = |G * F_x| * |(1 + TauCeti.Real.erf u) - T_erf| := by
          dsimp [P₁, P₂]; rw [← mul_sub, abs_mul]
      _ ≤ |G * F_x| * ((2 * u ^ 2)⁻¹ * T_erf) := by gcongr
      _ = (2 * u ^ 2)⁻¹ * |P₂| := by
          dsimp [P₂]; rw [abs_mul (G * F_x) T_erf, abs_of_pos htail_pos]; ring
      _ ≤ ((eps0 * eps ^ 2) * ‖x - y‖)⁻¹ * (C_P2 * p0 t (x - y)) := by gcongr
      _ = C_2 * p0 t (x - y) * ‖x - y‖⁻¹ := by dsimp [C_2]; rw [mul_inv]; ring
  have h_step3 : |P₂ - P₃| ≤ C_3 * p0 t (x - y) * ‖x - y‖⁻¹ := by
    set A := (‖x‖ / ‖x - y‖) ^ ((1 - (d : ℝ)) / 2)
    set B_e := Real.exp (-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ))
    have hA : |A - 1| ≤ C_rp * ‖x - y‖⁻¹ := by
      have h1 := abs_rpow_sub_rpow_le (a := 1) (b := ‖x‖ / ‖x - y‖) zero_lt_one hd_nn
        (by rw [one_div]; exact (le_div_iff₀ hxy_pos).mpr (by linarith only [hx_lo]))
        (by rw [mul_one]; exact (div_le_iff₀ hxy_pos).mpr hx_hi)
      rw [Real.one_rpow, mul_one, div_one] at h1
      have h_ratio : |‖x‖ / ‖x - y‖ - 1| ≤ R / ‖x - y‖ := by
        rw [show ‖x‖ / ‖x - y‖ - 1 = (‖x‖ - ‖x - y‖) / ‖x - y‖ by field_simp [hxy_pos.ne'],
          abs_div, abs_of_pos hxy_pos]
        exact div_le_div_of_nonneg_right
          ((by simpa using abs_norm_sub_norm_le x (x - y) : |‖x‖ - ‖x - y‖| ≤ ‖y‖).trans hy)
          hxy_pos.le
      exact (h1.trans (mul_le_mul_of_nonneg_left h_ratio (by positivity))).trans_eq
        (by dsimp [C_rp]; ring)
    have hB_err : |B_e - 1| ≤ Real.exp (s₀ * R) * (s₀ * R ^ 2) * ‖x - y‖⁻¹ := by
      have hsub := abs_exp_sub_exp_le (show |-s₀ * (‖x‖ - ‖x - y‖ - ⟪xhat, y⟫_ℝ)| ≤ s₀ * R by
        rw [abs_mul, abs_neg, abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left hgeo2_R hs₀.le)
        (by rw [abs_zero]; positivity)
      rw [Real.exp_zero, sub_zero, abs_mul, abs_neg, abs_of_pos hs₀] at hsub
      exact hsub.trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeo2 hs₀.le)
        (Real.exp_pos _).le).trans_eq (by ring)
    have hP3_bd : |P₃| ≤ M_pole * p0 t (x - y) := by
      dsimp only [P₃]; rw [abs_mul, abs_of_pos hp0_pos]
      exact mul_le_mul_of_nonneg_right (h_pole_bd xhat hxhat) hp0_pos.le
    have hCrp : 0 ≤ C_rp * ‖x - y‖⁻¹ := by dsimp [C_rp]; positivity
    calc |P₂ - P₃| = |P₃| * |(A - 1) * B_e + (B_e - 1)| := by
          dsimp only [P₂, P₃, A, B_e] at hP2_eq ⊢; rw [← abs_mul, hP2_eq]; congr 1; ring
      _ ≤ |P₃| * (|A - 1| * B_e + |B_e - 1|) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)])) (abs_nonneg _)
      _ ≤ (M_pole * p0 t (x - y)) * ((C_rp * ‖x - y‖⁻¹) * Real.exp (s₀ * R) +
            Real.exp (s₀ * R) * (s₀ * R ^ 2) * ‖x - y‖⁻¹) := by gcongr
      _ = C_3 * p0 t (x - y) * ‖x - y‖⁻¹ := by dsimp [C_3]; ring
  have h_step4 : |P₃ - P₄| ≤ C_4 * p0 t (x - y) * ‖x - y‖⁻¹ := by
    have h_ang := (norm_unitDir_sub_unitDir_le hx_ne hxy_ne).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le_two) hxy_pos.le)
    have h_int_d := integral_mul_v_groundState_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB
      (f := fun z ↦ Real.exp (-θ * ⟪xhat, y - z⟫_ℝ) - Real.exp (-θ * ⟪α, y - z⟫_ℝ)) (by fun_prop)
      (C_f := Real.exp (eps0⁻¹ * (2 * R)) * (eps0⁻¹ * (2 * R) * (2 * R / ‖x - y‖)))
      (by positivity) fun z hz ↦ by
        have hyz : ‖y - z‖ ≤ 2 * R :=
          (norm_sub_le y z).trans (by linarith only [hy, mem_closedBall_zero_iff.mp hz])
        have h_in : ∀ dir : Space d, ‖dir‖ = 1 → |-θ * ⟪dir, y - z⟫_ℝ| ≤ eps0⁻¹ * (2 * R) :=
          fun dir hd ↦ by
            rw [abs_mul, abs_neg, abs_of_pos hθ_pos]
            exact mul_le_mul hθ_ub ((abs_real_inner_le_norm dir (y - z)).trans
              (by rw [hd, one_mul]; exact hyz)) (abs_nonneg _) (by positivity)
        refine (abs_exp_sub_exp_le (h_in xhat hxhat) (h_in α hα)).trans ?_
        rw [show -θ * ⟪xhat, y - z⟫_ℝ - -θ * ⟪α, y - z⟫_ℝ = -θ * ⟪xhat - α, y - z⟫_ℝ by
          rw [inner_sub_left]; ring, abs_mul, abs_neg, abs_of_pos hθ_pos]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul hθ_ub ((abs_real_inner_le_norm (xhat - α)
          (y - z)).trans (mul_le_mul h_ang hyz (norm_nonneg _) (by positivity))) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)) (Real.exp_pos _).le
    have h_int_sub : |(∫ z, Real.exp (-θ * ⟪xhat, y - z⟫_ℝ) * v z * ψ z) -
        (∫ z, Real.exp (-θ * ⟪α, y - z⟫_ℝ) * v z * ψ z)| ≤ Real.exp (eps0⁻¹ * (2 * R)) *
          (eps0⁻¹ * (2 * R) * (2 * R / ‖x - y‖)) * (M * B) * V_b := by
      simp_rw [mul_assoc (Real.exp _)]; rw [← integral_sub (hi_fun xhat hxhat).1 (hi_fun α hα).1]
      exact (congrArg abs (congrArg (integral volume) (funext fun z ↦ by ring))).trans_le
        (h_int_d.2.trans_eq (by dsimp only [V_b]; ring))
    rw [show P₃ - P₄ = (exteriorPoleCoeff lam₀ v ψ θ xhat y - exteriorPoleCoeff lam₀ v ψ θ α y) *
        p0 t (x - y) by dsimp only [P₃, P₄]; ring, abs_mul, abs_of_pos hp0_pos,
      exteriorPoleCoeff_def, exteriorPoleCoeff_def, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h_pre h_int_sub (abs_nonneg _) hM_pre)
      hp0_pos.le).trans_eq (by dsimp [C_4]; ring)
  rw [show Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
      globalA1 hv_cont hv_supp hpos θ xhat y = G * (ψ x / C_x) * (1 + TauCeti.Real.erf u) by
    rw [globalA1_of_gt hv_cont hv_supp hpos hθ_gt]; dsimp only [G, C_x, lam₀, ψ]; ring]
  exact (by linarith only [abs_sub_le (G * (ψ x / C_x) * (1 + TauCeti.Real.erf u)) P₁ P₄,
    abs_sub_le P₁ P₂ P₄, abs_sub_le P₂ P₃ P₄, h_step1, h_step2, h_step3, h_step4] :
      |G * (ψ x / C_x) * (1 + TauCeti.Real.erf u) - P₄| ≤
        (C_1 + C_2 + C_3 + C_4) * p0 t (x - y) * ‖x - y‖⁻¹).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only) hp0_pos.le)
      (rpow_neg_one_le_neg_half ((le_max_left _ _).trans hxy_ge)) (inv_nonneg.mpr hxy_pos.le)
      (by positivity)

/-- **Section 3 Appendix (Matching with Exterior Amplitude)** (`\label{Att}`, `main.tex` lines
860–885): for every `θ > √(2λ₀)`, the sum of the first-term pole coefficient `exteriorPoleCoeff`
and `globalA2` equals the exterior amplitude `exteriorAmplitude v θ α y`. -/
theorem globalLimit_matches_exterior [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {theta : ℝ}, Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < theta →
      ∀ alpha y : EuclideanSpace ℝ (Fin d),
        exteriorPoleCoeff (principalEigenvalue hv_cont hv_supp) v
            (groundState hv_cont hv_supp hpos) theta alpha y +
          globalA2 hv_cont hv_supp hpos theta alpha y =
          exteriorAmplitude v theta alpha y := by
  intro theta htheta alpha y
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀); let δ := theta ^ 2 / 2 - (lam₀ - spectralGap hv_cont hv_supp)
  let δ₀ := (theta ^ 2 - 2 * lam₀) / 2
  obtain ⟨_, hlam₀, M, hM, hv_suppR, hvM, B, _, hψB, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  obtain ⟨C_st, hC_st, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  have hθ_pos := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam₀)).trans htheta
  have hth_split := (thetaSplit_lt_sqrt hv_cont hv_supp hpos).le.trans htheta.le
  have h2lg := (sqrt_sub_gap_lt_thetaSplit hv_cont hv_supp hpos).trans_le hth_split
  have hδ : 0 < δ := by
    have hsq := pow_lt_pow_left₀ h2lg (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (mul_nonneg zero_le_two
      (sub_nonneg.mpr (spectralGap_le_principalEigenvalue hv_cont hv_supp hpos)))] at hsq
    dsimp [δ]; linarith
  have hδ₀ : 0 < δ₀ := by
    have hsq := pow_lt_pow_left₀ htheta (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * lam₀)] at hsq; dsimp [δ₀]; linarith
  let k s z := Real.exp (-(theta ^ 2 * s / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * v z
  let f₀ s z := k s z * (Real.exp (lam₀ * s) * ψ z * ψ y)
  have hf₀_eq : ∀ s z, f₀ s z = (Real.exp (-δ₀ * s) * ψ y) *
      (Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * (v z * ψ z)) := fun s z ↦ by
    have hx : Real.exp (-(theta ^ 2 * s / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * Real.exp (lam₀ * s) =
        Real.exp (-δ₀ * s) * Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ₀]; ring
    dsimp only [f₀, k]; linear_combination (ψ y * (v z * ψ z)) * hx
  have hf₀_int : ∀ s : ℝ, ∫ z, f₀ s z = Real.exp (-δ₀ * s) *
      (ψ y * ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z) := fun s ↦ by
    rw [funext (hf₀_eq s), integral_const_mul, mul_assoc]; congr 2; simp_rw [mul_assoc]
  obtain ⟨hz, hst_int, htl_int, _⟩ := duhamel_dysonBeta_pieces_info hv_cont hv_supp hpos hM hvM
    hv_suppR hC_st.le hst hC_β.le hbeta hδ le_rfl (th := theta) (by dsimp [δ]; linarith)
    (alpha := alpha) (y := y)
  have hpole : (theta / s₀) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (theta - s₀)) +
      (theta / s₀) ^ ((1 - (d : ℝ)) / 2) / (s₀ * (s₀ - theta)) = 0 := by
    rw [show s₀ - theta = -(theta - s₀) by ring, mul_neg, div_neg, add_neg_cancel]
  rw [globalA2_eq_of_ge hv_cont hv_supp hpos hth_split,
    gamma2Coeff_partial_fraction d hlam₀ hθ_pos htheta.ne', exteriorPoleCoeff_def,
    exteriorAmplitude_def, duhamelAmplitude_dysonBeta_eq_add hv_cont hv_supp hpos h2lg]
  refine Eq.trans ?_ (show 1 + (2 / (theta ^ 2 - 2 * lam₀) *
      (ψ y * (∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z)) +
      (duhamelAmplitude v (shortTimeKernel (dysonBeta hv_cont hv_supp hpos)) theta alpha y +
        duhamelAmplitude v (dysonBetaTail hv_cont hv_supp hpos) theta alpha y)) =
      1 + duhamelAmplitude v (dysonKernel v) theta alpha y from ?_)
  · dsimp only [lam₀, ψ, s₀] at hpole ⊢
    linear_combination (groundState hv_cont hv_supp hpos y *
      ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * groundState hv_cont hv_supp hpos z) *
      hpole
  · rw [two_div_sub_eq_integral_exp hlam₀ htheta, ← integral_mul_const]
    simp_rw [duhamelAmplitude_def]
    have hf₀_i : IntegrableOn (fun s ↦ ∫ z, f₀ s z) (Set.Ioi 0) :=
      (funext hf₀_int) ▸ (exp_neg_integrableOn_Ioi 0 hδ₀).mul_const _
    have hf₀_sub : ∫ a in Set.Ioi (0 : ℝ),
        Real.exp (-theta ^ 2 * a / 2 + principalEigenvalue hv_cont hv_supp * a) *
          (ψ y * ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z) =
        ∫ s in Set.Ioi (0 : ℝ), ∫ z, f₀ s z :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [hf₀_int s]; congr 2; dsimp [δ₀, lam₀]; ring
    have hst_tl : IntegrableOn (fun a ↦
        (∫ z, Real.exp (-(theta ^ 2 * a / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * v z *
          shortTimeKernel (dysonBeta hv_cont hv_supp hpos) a z y) +
        (∫ z, Real.exp (-(theta ^ 2 * a / 2 + theta * ⟪alpha, y - z⟫_ℝ)) * v z *
          dysonBetaTail hv_cont hv_supp hpos a z y)) (Set.Ioi 0) := hst_int.add htl_int
    rw [hf₀_sub, ← integral_add hst_int htl_int, ← integral_add hf₀_i hst_tl]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hg_z := (integral_exp_neg_inner_bound hv_cont hv_supp hpos hM hvM hv_suppR hψB theta alpha
      y le_rfl).1
    have hz_s : Integrable (fun z ↦ k s z * shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y +
        k s z * dysonBetaTail hv_cont hv_supp hpos s z y) := (hz s hs).1.add (hz s hs).2
    rw [← integral_add (hz s hs).1 (hz s hs).2,
      ← integral_add ((funext (hf₀_eq s)) ▸ hg_z.const_mul _) hz_s]
    congr 1 with z; dsimp only [f₀, k]
    rw [shortTimeKernel_def, dysonBetaTail_def, dysonBeta_def]; split_ifs <;> ring

end AppendixMatching

end Papers.arxiv_2106_13307
