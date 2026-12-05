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

public import Papers.arxiv_2106_13307.ExteriorLimit
public import Papers.arxiv_2106_13307.SaddlePointExpansion
public import Papers.arxiv_2106_13307.ShortTimeDuhamel

import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2106_13307.DysonPDE

/-!
# Global Transition Amplitudes (`a₁`, `a₂`) and Spectral-Remainder Splitting

Formalizes the transition-sector splitting threshold `thetaSplit`, the continuous global
asymptotic amplitude functions `globalA1` and `globalA2` (`a₁`, `a₂` in `\label{tc}`,
`main.tex` lines 193–198, 823–830), their joint continuity and uniform boundedness, and the
Duhamel spectral-remainder splitting `duhamelAmplitude_dysonBeta_eq_add` and expansion lemmas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Transition Split Threshold `thetaSplit` and First Global Amplitude `globalA1` -/

section GlobalAmplitudeOne

variable {d : ℕ}

/-- Transition velocity threshold halfway between `√(2(λ₀ - ϰ))` and `√(2λ₀)` used to glue
`globalA2` continuously below the critical cone while remaining strictly above `√(2(λ₀ - ϰ))`
(`main.tex` lines 828–830). -/
def thetaSplit {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (_hpos : HasPositiveEigenvalue hv_cont hv_supp) : ℝ :=
  (Real.sqrt (2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)) +
    Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)) / 2

/-- Defining formula for `thetaSplit`. -/
theorem thetaSplit_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    thetaSplit hv_cont hv_supp hpos =
      (Real.sqrt (2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)) +
        Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)) / 2 := by
  unfold thetaSplit; rfl

/-- Strict inequalities `0 < thetaSplit` and `√(2(λ₀ - ϰ)) < thetaSplit < √(2λ₀)`. -/
theorem thetaSplit_lt_and_gt [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < thetaSplit hv_cont hv_supp hpos ∧
      Real.sqrt (2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)) <
        thetaSplit hv_cont hv_supp hpos ∧
      thetaSplit hv_cont hv_supp hpos < Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) := by
  have hlam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  have hgap := spectralGap_pos hv_cont hv_supp hpos
  have hgap_le := spectralGap_le_principalEigenvalue hv_cont hv_supp hpos
  have hlt := Real.sqrt_lt_sqrt (by linarith) (by linarith :
    2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) <
      2 * principalEigenvalue hv_cont hv_supp)
  have hnn := Real.sqrt_nonneg (2 * (principalEigenvalue hv_cont hv_supp -
    spectralGap hv_cont hv_supp))
  rw [thetaSplit_def]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity `0 < thetaSplit`. -/
theorem thetaSplit_pos [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) : 0 < thetaSplit hv_cont hv_supp hpos :=
  (thetaSplit_lt_and_gt hv_cont hv_supp hpos).1

/-- Strict lower spectral-gap bound `√(2(λ₀ - ϰ)) < thetaSplit`. -/
theorem sqrt_sub_gap_lt_thetaSplit [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Real.sqrt (2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)) <
      thetaSplit hv_cont hv_supp hpos :=
  (thetaSplit_lt_and_gt hv_cont hv_supp hpos).2.1

/-- Strict upper cone bound `thetaSplit < √(2λ₀)`. -/
theorem thetaSplit_lt_sqrt [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    thetaSplit hv_cont hv_supp hpos < Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) :=
  (thetaSplit_lt_and_gt hv_cont hv_supp hpos).2.2

/-- First global transition amplitude `a₁(θ, x̂, y)` (`\label{tc}`, `main.tex` line 823):
equals `1 / 2` for `θ ≤ √(2λ₀)` and `γ₁(θ, x̂, y) / C(x̂)` for `θ > √(2λ₀)`. -/
def globalA1 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (theta : ℝ) (xhat y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if theta ≤ Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) then 1 / 2
  else gamma1Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
    theta xhat y / groundStateFarField hv_cont hv_supp hpos xhat

/-- Defining formula for `globalA1`. -/
theorem globalA1_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (theta : ℝ) (xhat y : EuclideanSpace ℝ (Fin d)) :
    globalA1 hv_cont hv_supp hpos theta xhat y =
      if theta ≤ Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) then 1 / 2
      else gamma1Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
        theta xhat y / groundStateFarField hv_cont hv_supp hpos xhat := by
  unfold globalA1; rfl

/-- On and inside the critical cone (`θ ≤ √(2λ₀)`), `globalA1` equals `1 / 2`. -/
theorem globalA1_of_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {theta : ℝ} (htheta : theta ≤ Real.sqrt (2 * principalEigenvalue hv_cont hv_supp))
    (xhat y : EuclideanSpace ℝ (Fin d)) :
    globalA1 hv_cont hv_supp hpos theta xhat y = 1 / 2 := by
  rw [globalA1_def]; exact ite_eq_left_iff.mpr fun h ↦ (h htheta).elim

/-- Outside the critical cone (`√(2λ₀) < θ`), `globalA1` equals `γ₁(θ, x̂, y) / C(x̂)`. -/
theorem globalA1_of_gt [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {theta : ℝ} (htheta : Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) < theta)
    (xhat y : EuclideanSpace ℝ (Fin d)) :
    globalA1 hv_cont hv_supp hpos theta xhat y =
      gamma1Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
        theta xhat y / groundStateFarField hv_cont hv_supp hpos xhat := by
  rw [globalA1_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr htheta h).elim

/-- For any unit vector `‖x̂‖ = 1` and all `θ ∈ ℝ`, `globalA1` equals `γ₁(θ, x̂, y) / C(x̂)`. -/
theorem globalA1_eq_div_of_norm_eq_one [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (theta : ℝ) {xhat : EuclideanSpace ℝ (Fin d)} (hxhat : ‖xhat‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    globalA1 hv_cont hv_supp hpos theta xhat y =
      gamma1Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
        theta xhat y / groundStateFarField hv_cont hv_supp hpos xhat := by
  by_cases hle : theta ≤ Real.sqrt (2 * principalEigenvalue hv_cont hv_supp)
  · rw [globalA1_of_le hv_cont hv_supp hpos hle]
    obtain ⟨c_min, hc_min, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
    have hC_pos := hc_min.trans_le (hfar xhat hxhat)
    have hfar_eq : (1 / 2 : ℝ) * (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) *
        (2 * principalEigenvalue hv_cont hv_supp) ^ (((d : ℝ) - 3) / 4) *
        ∫ z : Space d, Real.exp (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) *
          ⟪xhat, z⟫_ℝ) * v z * groundState hv_cont hv_supp hpos z =
        (1 / 2 : ℝ) * groundStateFarField hv_cont hv_supp hpos xhat := by
      rw [groundStateFarField_def]; simp_rw [mul_assoc (Real.exp _)]; ring
    rw [gamma1Coeff_of_le d (principalEigenvalue_pos hv_cont hv_supp hpos) hle, hfar_eq,
      mul_div_cancel_right₀ _ hC_pos.ne']
  · exact globalA1_of_gt hv_cont hv_supp hpos (lt_of_not_ge hle) xhat y

/-- Joint continuity of `globalA1` on `ℝ × {‖x̂‖ = 1} × closedBall 0 R` (`\label{tc}`). -/
theorem continuousOn_globalA1 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        globalA1 hv_cont hv_supp hpos p.1 p.2.1 p.2.2)
      {p | ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R} := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, _, _, hR₀R, _, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨c_min, hc_min, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  have hγ₁ := continuous_gamma1Coeff (lam0 := principalEigenvalue hv_cont hv_supp)
    hv_cont.measurable hvM (fun z hz ↦ hv_supp₀ z (hR₀R.trans hz))
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  exact (hγ₁.continuousOn.div
      (s := {p : ℝ × Space d × Space d | ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R})
      ((continuous_groundStateFarField hv_cont hv_supp hpos).comp continuous_snd.fst).continuousOn
      fun p hp ↦ (hc_min.trans_le (hfar p.2.1 hp.1)).ne').congr fun p hp ↦
    globalA1_eq_div_of_norm_eq_one hv_cont hv_supp hpos p.1 hp.1 p.2.2

/-- Uniform boundedness of `globalA1` on `{θ ≤ ε₀⁻¹} × {‖x̂‖ = 1} × {‖y‖ ≤ R}` (`\label{tc}`). -/
theorem bounded_globalA1 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {eps0 : ℝ} (_heps0 : 0 < eps0) :
    ∃ C > 0, ∀ {theta : ℝ} {xhat y : EuclideanSpace ℝ (Fin d)},
      theta ≤ eps0⁻¹ → ‖xhat‖ = 1 → ‖y‖ ≤ R →
      |globalA1 hv_cont hv_supp hpos theta xhat y| ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod ((isCompact_sphere (0 : Space d) 1).prod
    (isCompact_closedBall (0 : Space d) R))).exists_bound_of_continuousOn
    ((continuousOn_globalA1 hv_cont hv_supp hpos).mono fun p hp ↦
      ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hp.2.1, hp.2.2⟩)
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, fun {theta xhat y} hθ hxhat hy ↦ ?_⟩
  rcases le_or_gt 0 theta with hθ0 | hθ_neg
  · exact (by simpa [Real.norm_eq_abs] using hB (theta, xhat, y) ⟨⟨hθ0, hθ⟩,
      by simpa [Metric.mem_sphere, dist_zero_right] using hxhat,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩ :
      |globalA1 hv_cont hv_supp hpos theta xhat y| ≤ B).trans (le_max_left B 1)
  · rw [globalA1_of_le hv_cont hv_supp hpos (hθ_neg.le.trans (Real.sqrt_nonneg _))]; norm_num

end GlobalAmplitudeOne

/-! ### 2. Beta-Amplitude Splitting, `globalA2`, and Duhamel Beta Expansions -/

section GlobalAmplitudeTwo

variable {d : ℕ}

private def dysonBetaPos [NeZero d] {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (s : ℝ) (z y : Space d) : ℝ :=
  if 0 < s then dysonBeta hv_cont hv_supp hpos s z y else 0

private lemma dysonBetaPos_eq [NeZero d] {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {s : ℝ} (hs : 0 < s) (z y : Space d) :
    dysonBetaPos hv_cont hv_supp hpos s z y = dysonBeta hv_cont hv_supp hpos s z y :=
  ite_eq_left_iff.mpr fun h ↦ (h hs).elim

private lemma shortTimeKernel_dysonBetaPos_eq [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {s : ℝ} (hs : 0 < s) (z y : Space d) :
    shortTimeKernel (dysonBetaPos hv_cont hv_supp hpos) s z y =
      shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y := by
  by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
  · rw [shortTimeKernel_of_mem _ hs1, shortTimeKernel_of_mem _ hs1,
      dysonBetaPos_eq hv_cont hv_supp hpos hs]
  · rw [shortTimeKernel_of_notMem _ hs1, shortTimeKernel_of_notMem _ hs1]

private def dysonBetaTailPos [NeZero d] {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (s : ℝ) (z y : Space d) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 then 0 else dysonBetaPos hv_cont hv_supp hpos s z y

private lemma dysonBetaTailPos_eq [NeZero d] {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {s : ℝ} (hs : 0 < s) (z y : Space d) :
    dysonBetaTailPos hv_cont hv_supp hpos s z y = dysonBetaTail hv_cont hv_supp hpos s z y := by
  rw [dysonBetaTail_def, dysonBetaTailPos]
  split_ifs <;> [rfl; exact dysonBetaPos_eq hv_cont hv_supp hpos hs z y]

private lemma duhamelAmplitude_congr_pos {v : Space d → ℝ} {K₁ K₂ : ℝ → Space d → Space d → ℝ}
    (th : ℝ) (α y : Space d) (heq : ∀ {s : ℝ}, 0 < s → ∀ z, K₁ s z y = K₂ s z y) :
    duhamelAmplitude v K₁ th α y = duhamelAmplitude v K₂ th α y := by
  rw [duhamelAmplitude_def, duhamelAmplitude_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by congr 1 with z; rw [heq hs z]

private lemma intervalIntegral_congr_pos {v : Space d → ℝ} {K₁ K₂ : ℝ → Space d → Space d → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (x y : Space d) (heq : ∀ {s : ℝ}, 0 < s → ∀ z, K₁ s z y = K₂ s z y) :
    (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * K₁ s z y) =
      ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * K₂ s z y := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by congr 1 with z; rw [heq hs.1 z]

private lemma continuousOn_dysonBeta [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ContinuousOn (fun q : ℝ × Space d × Space d ↦
      dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont
    (pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos) hv_supp
  rw [show (fun q : ℝ × Space d × Space d ↦ dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2) =
      fun q ↦ dysonKernel v q.1 q.2.1 q.2.2 - Real.exp (principalEigenvalue hv_cont hv_supp * q.1) *
        groundState hv_cont hv_supp hpos q.2.1 * groundState hv_cont hv_supp hpos q.2.2 from
    funext fun q ↦ dysonBeta_def hv_cont hv_supp hpos q.1 q.2.1 q.2.2]
  have hψ := continuous_groundState hv_cont hv_supp hpos
  exact (continuousOn_dysonKernel hv_cont.measurable hM hvM).sub
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hψ.comp continuous_snd.fst)).mul (hψ.comp continuous_snd.snd)).continuousOn)

/-- Joint measurability of `(t, z, y) ↦ if 0 < t then dysonBeta t z y else 0`. -/
theorem measurable_dysonBetaPos [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if 0 < q.1 then dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2 else 0 := by
  classical
  change Measurable ({q : ℝ × Space d × Space d | 0 < q.1}.piecewise
    (fun q ↦ dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2) (fun _ ↦ 0))
  exact (continuousOn_dysonBeta hv_cont hv_supp hpos).measurable_piecewise continuousOn_const
    (measurableSet_lt measurable_const measurable_fst)

private lemma measurable_dysonBetaTailPos [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Measurable fun q : ℝ × Space d × Space d ↦
      dysonBetaTailPos hv_cont hv_supp hpos q.1 q.2.1 q.2.2 := by
  classical
  change Measurable ({q : ℝ × Space d × Space d | q.1 ∈ Set.Ioo (0 : ℝ) 1}.piecewise (fun _ ↦ 0)
    (fun q ↦ dysonBetaPos hv_cont hv_supp hpos q.1 q.2.1 q.2.2))
  exact Measurable.piecewise (measurableSet_Ioo.preimage measurable_fst) measurable_const
    (measurable_dysonBetaPos hv_cont hv_supp hpos)

private lemma measurable_shortTimeBetaPos [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Measurable fun q : ℝ × Space d × Space d ↦
      shortTimeKernel (dysonBetaPos hv_cont hv_supp hpos) q.1 q.2.1 q.2.2 := by
  have heq : (fun q : ℝ × Space d × Space d ↦
      shortTimeKernel (dysonBetaPos hv_cont hv_supp hpos) q.1 q.2.1 q.2.2) =
      ({q : ℝ × Space d × Space d | q.1 ∈ Set.Ioo (0 : ℝ) 1}.indicator
        (fun q ↦ dysonBetaPos hv_cont hv_supp hpos q.1 q.2.1 q.2.2)) := by
    ext q; simp only [shortTimeKernel_def, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]; exact (measurable_dysonBetaPos hv_cont hv_supp hpos).indicator
    (measurableSet_Ioo.preimage measurable_fst)

/-- Uniform short-time bound `|dysonBeta s z y| ≤ C_st (p₀(s, z - y) + 1)` for `s ∈ (0, 1)`. -/
theorem abs_dysonBeta_shortTime_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ C_st > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z y : EuclideanSpace ℝ (Fin d),
      |dysonBeta hv_cont hv_supp hpos s z y| ≤ C_st * (p0 s (z - y) + 1) := by
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont
    (pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos) hv_supp
  obtain ⟨B, _, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  have hlam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  refine ⟨max (Real.exp M) (Real.exp (principalEigenvalue hv_cont hv_supp) * B ^ 2),
    lt_max_of_lt_left (Real.exp_pos M), fun s hs z y ↦ ?_⟩
  rw [dysonBeta_def]
  have hk := (abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM hs.1 z y).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hM hs.2.le))
      (p0_pos hs.1 _).le
  have hψ : |Real.exp (principalEigenvalue hv_cont hv_supp * s) *
      groundState hv_cont hv_supp hpos z * groundState hv_cont hv_supp hpos y| ≤
      Real.exp (principalEigenvalue hv_cont hv_supp) * B ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := Real.exp_le_exp.mpr (mul_le_of_le_one_right hlam₀.le hs.2.le)
    have := hψB z; have := hψB y
    exact (by gcongr : _ ≤ Real.exp (principalEigenvalue hv_cont hv_supp) * B * B).trans_eq
      (by ring)
  exact (abs_sub _ _).trans <| (add_le_add (hk.trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (p0_pos hs.1 _).le)) (hψ.trans (le_max_right _ _))).trans_eq (by ring)

private lemma thetaSplit_gap_params [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    let lam₀ := principalEigenvalue hv_cont hv_supp; let gap := spectralGap hv_cont hv_supp
    let th := thetaSplit hv_cont hv_supp hpos; let μ := ((lam₀ - gap) + th ^ 2 / 2) / 2
    0 < lam₀ ∧ 0 ≤ lam₀ - gap ∧ 0 < th ∧ Real.sqrt (2 * (lam₀ - gap)) < th ∧
      2 * (lam₀ - gap) < th ^ 2 ∧ lam₀ - gap < μ ∧ 2 * μ < th ^ 2 := by
  have hlt := sqrt_sub_gap_lt_thetaSplit hv_cont hv_supp hpos
  have hgap_nn := sub_nonneg.mpr (spectralGap_le_principalEigenvalue hv_cont hv_supp hpos)
  have h2lg_lt : 2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) <
      thetaSplit hv_cont hv_supp hpos ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  exact ⟨principalEigenvalue_pos hv_cont hv_supp hpos, hgap_nn,
    thetaSplit_pos hv_cont hv_supp hpos, hlt, h2lg_lt, by linarith, by linarith⟩

private lemma neg_mul_inner_le {R th : ℝ} {α y z : Space d} (hz : ‖z‖ ≤ R) :
    -(th * ⟪α, y - z⟫_ℝ) ≤ |th| * ‖α‖ * (‖y‖ + R) :=
  (neg_le_abs _).trans <| by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm α (y - z)).trans <|
      mul_le_mul_of_nonneg_left ((norm_sub_le y z).trans (by linarith)) (norm_nonneg α))
      (abs_nonneg th)

private lemma aem_duhamel_outer {v : Space d → ℝ} {K : ℝ → Space d → Space d → ℝ}
    (hv : Measurable v) (hK : Measurable fun q : ℝ × Space d × Space d ↦ K q.1 q.2.1 q.2.2)
    (th : ℝ) (α y : Space d) :
    AEStronglyMeasurable (fun s ↦ ∫ z,
        Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z * K s z y)
      (volume.restrict (Set.Ioi 0)) :=
  (((by fun_prop : Measurable fun p : ℝ × Space d ↦
      Real.exp (-(th ^ 2 * p.1 / 2 + th * ⟪α, y - p.2⟫_ℝ))).mul (hv.comp measurable_snd)).mul
    (hK.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    |>.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable.restrict

private lemma beta_slice_int_and_norm {v : Space d → ℝ}
    {K K_pos : ℝ → Space d → Space d → ℝ} (hv_cont : Continuous v)
    (hK_pos : Measurable fun q : ℝ × Space d × Space d ↦ K_pos q.1 q.2.1 q.2.2)
    {s : ℝ} (heq : ∀ z y, K_pos s z y = K s z y)
    {g : Space d → ℝ} (hg_int : Integrable g) (y : Space d) (th : ℝ) (α : Space d)
    (hdom : ∀ z, ‖Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z * K s z y‖ ≤ g z) :
    Integrable (fun z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z * K s z y) ∧
    ‖∫ z, Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z * K s z y‖ ≤ ∫ z, g z := by
  have hm : Measurable fun z : Space d ↦
      Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z * K s z y := by
    rw [show (fun z : Space d ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z *
        K s z y) = fun z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ)) * v z *
        K_pos s z y from funext fun z ↦ by rw [heq z y]]
    exact (((by fun_prop : Measurable fun z : Space d ↦
      Real.exp (-(th ^ 2 * s / 2 + th * ⟪α, y - z⟫_ℝ))).mul hv_cont.measurable).mul
      (hK_pos.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))))
  exact ⟨hg_int.mono' hm.aestronglyMeasurable (ae_of_all _ hdom),
    norm_integral_le_of_norm_le hg_int (ae_of_all _ hdom)⟩

private lemma integral_Ioi_exp_neg_mul_zero {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-δ * s) = δ⁻¹ := by
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-δ * s) / δ) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)).neg.div_const δ
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := fun s ↦ -Real.exp (-δ * s) / δ) (g' := fun s ↦ Real.exp (-δ * s))
    (fun s _ ↦ (((hasDerivAt_id s).const_mul (-δ)).exp.neg).div_const δ
      |>.congr_deriv (by dsimp only [id]; field_simp)) (fun s _ ↦ (Real.exp_pos _).le) htend
  rw [hint, mul_zero, Real.exp_zero]; ring

/-- Slice integrability, outer `Ioi 0` integrability, and bounds for the short-time and tail
Duhamel amplitudes of `dysonBeta`. -/
theorem duhamel_dysonBeta_pieces_info [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {R M C_st C_β : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hv_suppR : ∀ z : EuclideanSpace ℝ (Fin d), R < ‖z‖ → v z = 0) (hC_st : 0 ≤ C_st)
    (hst : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z y : EuclideanSpace ℝ (Fin d),
      |dysonBeta hv_cont hv_supp hpos s z y| ≤ C_st * (p0 s (z - y) + 1))
    (hC_β : 0 ≤ C_β) (hbeta : ∀ {t : ℝ}, 1 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
      |dysonBeta hv_cont hv_supp hpos t x y| ≤
        C_β * Real.exp ((principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) * t))
    {th E₀ δ : ℝ} {alpha y : EuclideanSpace ℝ (Fin d)} (hδ : 0 < δ)
    (hE₀_le : Real.exp (|th| * ‖alpha‖ * (‖y‖ + R)) ≤ E₀)
    (hδ_le : 2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) + 2 * δ ≤
      th ^ 2) :
    (∀ s ∈ Set.Ioi (0 : ℝ),
      Integrable (fun z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) *
        v z * shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y) ∧
      Integrable (fun z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) *
        v z * dysonBetaTail hv_cont hv_supp hpos s z y)) ∧
    IntegrableOn (fun s ↦ ∫ z, Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) *
      v z * shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y) (Set.Ioi 0) ∧
    IntegrableOn (fun s ↦ ∫ z, Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) *
      v z * dysonBetaTail hv_cont hv_supp hpos s z y) (Set.Ioi 0) ∧
    |duhamelAmplitude v (shortTimeKernel (dysonBeta hv_cont hv_supp hpos)) th alpha y| ≤
      E₀ * M * C_st * (1 + volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) ∧
    |duhamelAmplitude v (dysonBetaTail hv_cont hv_supp hpos) th alpha y| ≤
      E₀ * M * C_β * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) / δ := by
  have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le.trans hE₀_le
  have hind_int : Integrable ((Metric.closedBall (0 : Space d) R).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  let f_st := fun s z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) * v z *
    shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y
  let f_tl := fun s z ↦ Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) * v z *
    dysonBetaTail hv_cont hv_supp hpos s z y
  let C_s := E₀ * M * C_st * (1 + volume.real (Metric.closedBall (0 : Space d) R))
  let B₀ := E₀ * M * C_β * volume.real (Metric.closedBall (0 : Space d) R)
  have hst_slice : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 →
      Integrable (f_st s) ∧ ‖∫ z, f_st s z‖ ≤ C_s := fun {s} hs ↦ by
    let c₀ := E₀ * M * C_st
    have hp0_int : Integrable fun z : Space d ↦ p0 s (z - y) :=
      (TauCeti.integrable_heatKernel (E := Space d) (half_pos hs.1)).comp_sub_right y
    have hres := beta_slice_int_and_norm (K := shortTimeKernel (dysonBeta hv_cont hv_supp hpos))
      (K_pos := shortTimeKernel (dysonBetaPos hv_cont hv_supp hpos)) hv_cont
      (measurable_shortTimeBetaPos hv_cont hv_supp hpos)
      (fun z y' ↦ shortTimeKernel_dysonBetaPos_eq hv_cont hv_supp hpos hs.1 z y')
      ((hp0_int.const_mul c₀).add (hind_int.const_mul c₀)) y th alpha fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall (0 : Space d) R
        · have h1 := neg_mul_inner_le (R := R) (th := th) (α := alpha) (y := y)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hExp : Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) ≤ E₀ :=
            (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg th, hs.1.le])).trans hE₀_le
          rw [shortTimeKernel_of_mem _ hs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          have hbd := mul_le_mul (mul_le_mul hExp (hvM z) (abs_nonneg _) hE₀) (hst s hs z y)
            (abs_nonneg _) (mul_nonneg hE₀ hM)
          simp only [Pi.add_apply, indicator_of_mem hz, mul_one]; dsimp [c₀] at *; linarith
        · rw [hv_suppR z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz), mul_zero,
            zero_mul, norm_zero]
          have := (p0_pos hs.1 (z - y)).le; have := indicator_nonneg
            (s := Metric.closedBall (0 : Space d) R) (fun _ _ ↦ zero_le_one (α := ℝ)) z
          simp only [Pi.add_apply]; dsimp [c₀]; positivity
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    simp_rw [Pi.add_apply]; rw [integral_add (hp0_int.const_mul c₀) (hind_int.const_mul c₀),
      integral_const_mul, integral_const_mul, integral_sub_right_eq_self (f := p0 s) y,
      integral_p0 hs.1, integral_indicator measurableSet_closedBall, setIntegral_const,
      smul_eq_mul, mul_one]; dsimp [c₀, C_s]; ring
  have htl_slice : ∀ {s : ℝ}, 0 < s →
      Integrable (f_tl s) ∧ ‖∫ z, f_tl s z‖ ≤ B₀ * Real.exp (-δ * s) := fun {s} hs ↦ by
    by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
    · have h0 : f_tl s = fun _ ↦ 0 := funext fun z ↦ by
        simp only [f_tl, dysonBetaTail_def, ite_eq_left_iff.mpr fun h ↦ (h hs1).elim, mul_zero]
      rw [h0, integral_zero, norm_zero]; exact ⟨integrable_zero _ _ _, by dsimp [B₀]; positivity⟩
    · have hs_ge1 : 1 ≤ s := not_lt.mp fun h ↦ hs1 ⟨hs, h⟩
      let C₀ := E₀ * M * C_β * Real.exp (-δ * s)
      have hres := beta_slice_int_and_norm (K := dysonBetaTail hv_cont hv_supp hpos)
        (K_pos := dysonBetaTailPos hv_cont hv_supp hpos) hv_cont
        (measurable_dysonBetaTailPos hv_cont hv_supp hpos)
        (fun z y' ↦ dysonBetaTailPos_eq hv_cont hv_supp hpos hs z y')
        (hind_int.const_mul C₀) y th alpha fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall (0 : Space d) R
        · have h1 := neg_mul_inner_le (R := R) (th := th) (α := alpha) (y := y)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
          have hExp_tl : Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) *
              Real.exp ((principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) * s)
              ≤ E₀ * Real.exp (-δ * s) := by
            rw [← Real.exp_add]
            exact ((Real.exp_le_exp.mpr (by nlinarith [hs.le])).trans_eq
              (Real.exp_add _ _)).trans (mul_le_mul_of_nonneg_right hE₀_le (Real.exp_pos _).le)
          rw [dysonBetaTail_def, ite_eq_right_iff.mpr fun h ↦ (hs1 h).elim, indicator_of_mem hz,
            mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) * |v z| *
                |dysonBeta hv_cont hv_supp hpos s z y|
              ≤ Real.exp (-(th ^ 2 * s / 2 + th * ⟪alpha, y - z⟫_ℝ)) * M *
                  (C_β * Real.exp ((principalEigenvalue hv_cont hv_supp -
                    spectralGap hv_cont hv_supp) * s)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hvM z) (Real.exp_pos _).le)
                  (hbeta hs_ge1 z y) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM)
            _ ≤ C₀ := (mul_le_mul_of_nonneg_left hExp_tl (mul_nonneg hM hC_β)).trans_eq
                (by dsimp [C₀]; ring) |>.trans_eq' (by ring)
        · rw [hv_suppR z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz), mul_zero,
            zero_mul, norm_zero, indicator_of_notMem hz, mul_zero]
      refine ⟨hres.1, hres.2.trans_eq ?_⟩
      dsimp only [C₀, B₀]; rw [integral_const_mul, integral_indicator measurableSet_closedBall,
        setIntegral_const, smul_eq_mul, mul_one]; ring
  have hst_zero : ∀ {s : ℝ}, s ∉ Set.Ioo (0 : ℝ) 1 → f_st s = fun _ ↦ 0 := fun {s} hs1 ↦
    funext fun z ↦ by simp only [f_st, shortTimeKernel_of_notMem _ hs1, mul_zero]
  have hst_dom : IntegrableOn ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ C_s)) (Set.Ioi 0) :=
    ((integrableOn_const (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)
      (C := C_s)).integrable_indicator measurableSet_Ioo).integrableOn
  have hst_ae : ∀ᵐ s ∂volume.restrict (Set.Ioi 0),
      ‖∫ z, f_st s z‖ ≤ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ C_s) s := ae_of_all _ fun s ↦ by
    by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs1]; exact (hst_slice hs1).2
    · rw [indicator_of_notMem hs1, hst_zero hs1, integral_zero, norm_zero]
  refine ⟨fun s hs ↦ ⟨if hs1 : s ∈ Set.Ioo (0 : ℝ) 1 then (hst_slice hs1).1 else
      by change Integrable (f_st s) _; rw [hst_zero hs1]; exact integrable_zero _ _ _,
    (htl_slice hs).1⟩, hst_dom.mono' ((aem_duhamel_outer hv_cont.measurable
      (measurable_shortTimeBetaPos hv_cont hv_supp hpos) th alpha y).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        congr 1 with z; rw [shortTimeKernel_dysonBetaPos_eq hv_cont hv_supp hpos hs z y])) hst_ae,
    ((exp_neg_integrableOn_Ioi 0 hδ).const_mul B₀).mono'
      ((aem_duhamel_outer hv_cont.measurable (measurable_dysonBetaTailPos hv_cont hv_supp hpos)
        th alpha y).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          congr 1 with z; rw [dysonBetaTailPos_eq hv_cont hv_supp hpos hs z y]))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (htl_slice hs).2), ?_, ?_⟩
  · have hbd := norm_integral_le_of_norm_le (f := fun s ↦ ∫ z, f_st s z) hst_dom hst_ae
    rw [duhamelAmplitude_def]; rwa [Real.norm_eq_abs, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left zero_le_one, smul_eq_mul, one_mul] at hbd
  · have hbd := norm_integral_le_of_norm_le (f := fun s ↦ ∫ z, f_tl s z)
      ((exp_neg_integrableOn_Ioi 0 hδ).const_mul B₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (htl_slice hs).2)
    rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul_zero hδ] at hbd
    rw [duhamelAmplitude_def]; exact hbd.trans_eq (by dsimp [B₀]; ring)

/-- Splitting of `duhamelAmplitude v (dysonBeta ...)` into short-time `(0, 1)` and tail `[1, ∞)`
Duhamel amplitudes whenever `√(2(λ₀ - ϰ)) < θ` (`\label{betaeqa}`, `main.tex` line 624). -/
theorem duhamelAmplitude_dysonBeta_eq_add [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {theta : ℝ} (htheta : Real.sqrt (2 * (principalEigenvalue hv_cont hv_supp -
      spectralGap hv_cont hv_supp)) < theta) (alpha y : EuclideanSpace ℝ (Fin d)) :
    duhamelAmplitude v (dysonBeta hv_cont hv_supp hpos) theta alpha y =
      duhamelAmplitude v (shortTimeKernel (dysonBeta hv_cont hv_supp hpos)) theta alpha y +
        duhamelAmplitude v (dysonBetaTail hv_cont hv_supp hpos) theta alpha y := by
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ := exists_strict_support_radius_and_bound hv_cont
    (pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos) hv_supp
  obtain ⟨C_st, hC_st, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  have hgap_nn := sub_nonneg.mpr (spectralGap_le_principalEigenvalue hv_cont hv_supp hpos)
  have h2lg_lt : 2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) <
      theta ^ 2 := by
    have hsq := pow_lt_pow_left₀ htheta (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let δ_tail := theta ^ 2 / 2 - (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)
  obtain ⟨hz, hst_int, htl_int, _⟩ := duhamel_dysonBeta_pieces_info hv_cont hv_supp hpos
    hM hvM (fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)) hC_st.le hst hC_β.le hbeta
    (by dsimp [δ_tail]; linarith : 0 < δ_tail) le_rfl (th := theta) (by dsimp [δ_tail]; linarith)
    (alpha := alpha) (y := y)
  rw [duhamelAmplitude_def, duhamelAmplitude_def, duhamelAmplitude_def,
    ← integral_add hst_int htl_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [← integral_add (hz s hs).1 (hz s hs).2]
  congr 1 with z; rw [shortTimeKernel_def, dysonBetaTail_def]; split_ifs <;> ring

/-- Second global transition amplitude `a₂(θ, α, y)` (`\label{tc}`, `main.tex` lines 827–830):
equals `1 + γ₂(θ, α, y) + a_β(θ, α, y)` for `θ ≥ thetaSplit`, extended continuously for
`θ < thetaSplit` by freezing `θ` at `thetaSplit`. -/
def globalA2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let th := max theta (thetaSplit hv_cont hv_supp hpos)
  1 + gamma2Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
      th alpha y +
    duhamelAmplitude v (dysonBeta hv_cont hv_supp hpos) th alpha y

/-- Defining formula for `globalA2`. -/
theorem globalA2_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (theta : ℝ)
    (alpha y : EuclideanSpace ℝ (Fin d)) :
    globalA2 hv_cont hv_supp hpos theta alpha y =
      1 + gamma2Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
          (max theta (thetaSplit hv_cont hv_supp hpos)) alpha y +
        duhamelAmplitude v (dysonBeta hv_cont hv_supp hpos)
          (max theta (thetaSplit hv_cont hv_supp hpos)) alpha y := by
  unfold globalA2; rfl

/-- Above `thetaSplit`, `globalA2` equals `1 + γ₂(θ, α, y) + duhamelAmplitude v dysonBeta θ α y`. -/
theorem globalA2_eq_of_ge [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {theta : ℝ} (htheta : thetaSplit hv_cont hv_supp hpos ≤ theta)
    (alpha y : EuclideanSpace ℝ (Fin d)) :
    globalA2 hv_cont hv_supp hpos theta alpha y =
      1 + gamma2Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
          theta alpha y +
        duhamelAmplitude v (dysonBeta hv_cont hv_supp hpos) theta alpha y := by
  rw [globalA2_def, max_eq_left htheta]

/-- Joint continuity of `globalA2` on `ℝ × {‖α‖ = 1} × closedBall 0 R` (`\label{tc}`). -/
theorem continuousOn_globalA2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      globalA2 hv_cont hv_supp hpos p.1 p.2.1 p.2.2)
      {p | ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R} := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  have hv_suppR : ∀ z : Space d, R < ‖z‖ → v z = 0 := fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)
  obtain ⟨hlam₀, _, hth_pos, hlt_split, _, hμ_gt, h2μ_lt⟩ :=
    thetaSplit_gap_params hv_cont hv_supp hpos
  obtain ⟨C_st, hC_st, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨C_tl, hC_tl, htl⟩ := abs_v_mul_dysonBetaTail_le hv_cont hv_supp hpos hμ_gt
  let S : Set (ℝ × Space d × Space d) := {p | ‖p.2.1‖ = 1 ∧ p.2.2 ∈ Metric.closedBall 0 R}
  let clamp : ℝ × Space d × Space d → ℝ × Space d × Space d :=
    fun p ↦ (max p.1 (thetaSplit hv_cont hv_supp hpos), p.2.1, p.2.2)
  have hclamp_cont : ContinuousOn clamp S :=
    ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
  have hγ₂_cont := continuousOn_gamma2Coeff hlam₀ hv_cont.measurable hvM hv_suppR
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  have hst_cont := continuousOn_duhamelAmplitude_shortTime hR hv_cont.measurable hvM hv_suppR
    (K := dysonBetaPos hv_cont hv_supp hpos) (measurable_dysonBetaPos hv_cont hv_supp hpos) hC_st.le
    (fun s hs z y _ _ ↦ by rw [dysonBetaPos_eq hv_cont hv_supp hpos hs.1]; exact hst s hs z y)
    (fun s hs z _ ↦ by
      rw [show (fun y ↦ dysonBetaPos hv_cont hv_supp hpos s z y) =
          fun y ↦ dysonBeta hv_cont hv_supp hpos s z y from
        funext fun y ↦ dysonBetaPos_eq hv_cont hv_supp hpos hs.1 z y]
      exact ((continuousOn_dysonBeta hv_cont hv_supp hpos).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun _ ↦ hs.1).continuousOn)
  have htl_cont := continuousOn_duhamelAmplitude hR hM hv_cont.measurable hvM hv_suppR
    (measurable_dysonBetaTailPos hv_cont hv_supp hpos) hC_tl.le
    (fun s hs z y hy ↦ by rw [dysonBetaTailPos_eq hv_cont hv_supp hpos hs]; exact htl s hs z y hy)
    (fun s hs z _ ↦ by
      by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
      · exact continuousOn_const.congr fun y _ ↦ by
          rw [dysonBetaTailPos, ite_eq_left_iff.mpr fun h ↦ (h hs1).elim]
      · rw [show (fun y ↦ dysonBetaTailPos hv_cont hv_supp hpos s z y) =
            fun y ↦ dysonBeta hv_cont hv_supp hpos s z y from funext fun y ↦ by
          rw [dysonBetaTailPos, ite_eq_right_iff.mpr fun h ↦ (hs1 h).elim,
            dysonBetaPos_eq hv_cont hv_supp hpos hs]]
        exact ((continuousOn_dysonBeta hv_cont hv_supp hpos).comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun _ ↦ hs).continuousOn)
  have hcomb : ContinuousOn (fun p : ℝ × Space d × Space d ↦
      1 + gamma2Coeff d (principalEigenvalue hv_cont hv_supp) v (groundState hv_cont hv_supp hpos)
          (clamp p).1 (clamp p).2.1 (clamp p).2.2 +
        (duhamelAmplitude v (shortTimeKernel (dysonBetaPos hv_cont hv_supp hpos))
            (clamp p).1 (clamp p).2.1 (clamp p).2.2 +
          duhamelAmplitude v (dysonBetaTailPos hv_cont hv_supp hpos)
            (clamp p).1 (clamp p).2.1 (clamp p).2.2)) S :=
    (continuousOn_const.add (hγ₂_cont.comp hclamp_cont fun _ hp ↦
        ⟨lt_of_lt_of_le hth_pos (le_max_right _ _), hp.2⟩)).add
      ((hst_cont.comp hclamp_cont fun _ hp ↦
          by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2).add
        (htl_cont.comp hclamp_cont fun p hp ↦ ⟨lt_of_lt_of_le hth_pos (le_max_right _ _),
          lt_of_lt_of_le h2μ_lt (pow_le_pow_left₀ hth_pos.le (le_max_right _ _) 2),
          hp.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2⟩))
  refine hcomb.congr fun p _ ↦ ?_
  rw [globalA2_def, duhamelAmplitude_dysonBeta_eq_add hv_cont hv_supp hpos
    (lt_of_lt_of_le hlt_split (le_max_right _ _)),
    duhamelAmplitude_congr_pos (clamp p).1 (clamp p).2.1 (clamp p).2.2
      (fun hs z ↦ (shortTimeKernel_dysonBetaPos_eq hv_cont hv_supp hpos hs z p.2.2).symm),
    duhamelAmplitude_congr_pos (clamp p).1 (clamp p).2.1 (clamp p).2.2
      (fun hs z ↦ (dysonBetaTailPos_eq hv_cont hv_supp hpos hs z p.2.2).symm)]

/-- Uniform boundedness of `globalA2` on `{θ ≤ ε₀⁻¹} × {‖α‖ ≤ 1} × {‖y‖ ≤ R}` (`\label{tc}`,
covering both unit directions `‖α‖ = 1` and `α = 0` at `x = y`). -/
theorem bounded_globalA2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {eps0 : ℝ} (_heps0 : 0 < eps0) :
    ∃ C > 0, ∀ {theta : ℝ} {alpha y : EuclideanSpace ℝ (Fin d)},
      theta ≤ eps0⁻¹ → ‖alpha‖ ≤ 1 → ‖y‖ ≤ R →
      |globalA2 hv_cont hv_supp hpos theta alpha y| ≤ C := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  have hv_suppR : ∀ z : Space d, R < ‖z‖ → v z = 0 := fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)
  obtain ⟨C_β, _, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  obtain ⟨C_st, _, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨hlam₀, _, hth_pos, hlt_split, _, _, _⟩ := thetaSplit_gap_params hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp; let gap := spectralGap hv_cont hv_supp
  let th_split := thetaSplit hv_cont hv_supp hpos; let Θ_max := max th_split eps0⁻¹
  let δ_tail := th_split ^ 2 / 2 - (lam₀ - gap)
  have hδ_tail : 0 < δ_tail := by
    dsimp [δ_tail]; linarith [thetaSplit_gap_params hv_cont hv_supp hpos]
  obtain ⟨C_γ₂, hC_γ₂⟩ := (isCompact_Icc.prod ((isCompact_closedBall (0 : Space d) 1).prod
    (isCompact_closedBall (0 : Space d) R))).exists_bound_of_continuousOn
    ((continuousOn_gamma2Coeff hlam₀ hv_cont.measurable hvM hv_suppR
      (continuous_groundState hv_cont hv_supp hpos).continuousOn).mono fun q hq ↦
        ⟨lt_of_lt_of_le hth_pos hq.1.1, hq.2.2⟩)
  let E₀ := Real.exp (Θ_max * (2 * R))
  let C_s := E₀ * M * C_st * (1 + volume.real (Metric.closedBall (0 : Space d) R))
  let C_t := E₀ * M * C_β * volume.real (Metric.closedBall (0 : Space d) R) / δ_tail
  have hvol_nn : 0 ≤ volume.real (Metric.closedBall (0 : Space d) R) := ENNReal.toReal_nonneg
  refine ⟨1 + max C_γ₂ 0 + C_s + C_t + 1, by dsimp [C_s, C_t]; positivity,
    fun {theta alpha y} hθ hα hy ↦ ?_⟩
  let th := max theta th_split; have hth_lo : th_split ≤ th := le_max_right _ _
  have hth_hi : th ≤ Θ_max := max_le (hθ.trans (le_max_right _ _)) (le_max_left _ _)
  have hth_pos_th := lt_of_lt_of_le hth_pos hth_lo
  have hγ₂_bd : |gamma2Coeff d lam₀ v (groundState hv_cont hv_supp hpos) th alpha y| ≤ max C_γ₂ 0 :=
    (by simpa [Real.norm_eq_abs] using hC_γ₂ (th, alpha, y) ⟨⟨hth_lo, hth_hi⟩,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hα,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩ :
      |gamma2Coeff d lam₀ v (groundState hv_cont hv_supp hpos) th alpha y| ≤ C_γ₂).trans
      (le_max_left _ _)
  have hE₀_le : Real.exp (|th| * ‖alpha‖ * (‖y‖ + R)) ≤ E₀ := Real.exp_le_exp.mpr <| by
    rw [abs_of_pos hth_pos_th]
    exact mul_le_mul ((mul_le_of_le_one_right hth_pos_th.le hα).trans hth_hi)
      (by linarith) (by positivity) (hth_pos_th.le.trans hth_hi)
  have hδ_le : 2 * (lam₀ - gap) + 2 * δ_tail ≤ th ^ 2 := by
    have := pow_le_pow_left₀ hth_pos.le hth_lo 2; dsimp only [δ_tail]; linarith
  obtain ⟨_, _, _, hst_bd, htl_bd⟩ := duhamel_dysonBeta_pieces_info hv_cont hv_supp hpos
    hM hvM hv_suppR (by positivity) hst (by positivity) hbeta hδ_tail hE₀_le hδ_le
    (alpha := alpha) (y := y)
  rw [globalA2_def, duhamelAmplitude_dysonBeta_eq_add hv_cont hv_supp hpos
    (lt_of_lt_of_le hlt_split hth_lo)]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (by rw [abs_one])) (abs_add_le _ _))).trans (by linarith)

/-- Short-time Duhamel expansion for `shortTimeKernel (dysonBeta ...)` above `thetaSplit`. -/
theorem dysonBeta_shortTime_expansion [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ X₀ > 1, ∃ C_rem > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      2 ≤ t → thetaSplit hv_cont hv_supp hpos ≤ velocityParam t (x - y) →
      velocityParam t (x - y) ≤ eps0⁻¹ → ‖y‖ ≤ R → X₀ ≤ ‖x - y‖ →
      |(∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z *
          shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y) -
        p0 t (x - y) * duhamelAmplitude v (shortTimeKernel (dysonBeta hv_cont hv_supp hpos))
          (velocityParam t (x - y)) (unitDir (x - y)) y| ≤ C_rem * p0 t (x - y) / ‖x - y‖ := by
  obtain ⟨_, M, _, hR₀R, _, hv_supp₀, hvM⟩ := exists_strict_support_radius_and_bound hv_cont
    (pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos) hv_supp
  obtain ⟨C_st, hC_st, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨X₀, hX₀, C_rem, hC_rem, hexp⟩ := duhamel_shortTime_expansion
    (pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos) hv_cont.measurable hvM
    (fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)) (K := dysonBetaPos hv_cont hv_supp hpos)
    (measurable_dysonBetaPos hv_cont hv_supp hpos)
    hC_st.le (fun s hs z y _ _ ↦ by
      rw [dysonBetaPos_eq hv_cont hv_supp hpos hs.1]; exact hst s hs z y)
    (thetaSplit_pos hv_cont hv_supp hpos) heps0
  refine ⟨X₀, hX₀, C_rem, hC_rem, fun {t x y} ht hθ_lo hθ_hi hy hx ↦ ?_⟩
  rw [← intervalIntegral_congr_pos (by linarith) x y
      (fun hs z ↦ shortTimeKernel_dysonBetaPos_eq hv_cont hv_supp hpos hs z y),
    ← duhamelAmplitude_congr_pos (velocityParam t (x - y)) (unitDir (x - y)) y
      (fun hs z ↦ shortTimeKernel_dysonBetaPos_eq hv_cont hv_supp hpos hs z y)]
  exact hexp ht hθ_lo hθ_hi hy hx

/-- Tail Duhamel expansion for `dysonBetaTail` above `thetaSplit`. -/
theorem dysonBetaTail_exterior_expansion [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ X₀ > 0, ∃ C_rem > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      0 < t → ‖y‖ ≤ R → X₀ ≤ ‖x‖ →
      thetaSplit hv_cont hv_supp hpos ≤ velocityParam t (x - y) →
      |(∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z *
          dysonBetaTail hv_cont hv_supp hpos s z y) -
        p0 t (x - y) * duhamelAmplitude v (dysonBetaTail hv_cont hv_supp hpos)
          (velocityParam t (x - y)) (unitDir (x - y)) y| ≤
        C_rem * p0 t (x - y) * (t / ‖x - y‖ ^ 2) := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨_, _, _, _, _, hμ_gt, _⟩ := thetaSplit_gap_params hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp; let gap := spectralGap hv_cont hv_supp
  let th_split := thetaSplit hv_cont hv_supp hpos
  let μ := ((lam₀ - gap) + th_split ^ 2 / 2) / 2; let η := th_split ^ 2 / 2 - (lam₀ - gap)
  obtain ⟨C_tl, hC_tl, htl⟩ := abs_v_mul_dysonBetaTail_le hv_cont hv_supp hpos hμ_gt
  obtain ⟨X₀, hX₀, C_rem, hC_rem, hexp⟩ := duhamel_exterior_expansion hR hM hv_cont.measurable hvM
    (fun z hz ↦ hv_supp₀ z (hR₀R.trans hz)) (measurable_dysonBetaTailPos hv_cont hv_supp hpos)
    hC_tl.le (fun s hs z y hy ↦ by
      rw [dysonBetaTailPos_eq hv_cont hv_supp hpos hs]; exact htl s hs z y hy)
    (η := η) (thetaSplit_pos hv_cont hv_supp hpos)
    (by dsimp [η]; linarith [thetaSplit_gap_params hv_cont hv_supp hpos])
    (by dsimp [μ, η]; linarith [thetaSplit_gap_params hv_cont hv_supp hpos])
  refine ⟨X₀, hX₀, C_rem, hC_rem, fun {t x y} ht hy hx hθ ↦ ?_⟩
  rw [← intervalIntegral_congr_pos ht.le x y
      (fun hs z ↦ dysonBetaTailPos_eq hv_cont hv_supp hpos hs z y),
    ← duhamelAmplitude_congr_pos (velocityParam t (x - y)) (unitDir (x - y)) y
      (fun hs z ↦ dysonBetaTailPos_eq hv_cont hv_supp hpos hs z y)]
  exact hexp ht hy hx hθ

end GlobalAmplitudeTwo

end Papers.arxiv_2106_13307
