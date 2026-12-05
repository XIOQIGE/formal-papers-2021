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

public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import Papers.arxiv_2106_13307.StationarySpectrum
public import Papers.arxiv_2106_13307.SaddlePointJacobian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Joint Non-Vacuity Witness and Source Discrepancies Verification

Validates the formalization of Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations
with a Potential* (`arXiv:2106.13307v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. **Joint non-vacuity witness (`d = 1`, `R = 2`, `λ₀ = 1/2`)**: explicit `validationPotential`
   (`tsupport ⊆ Metric.ball 0 2`) and positive `C²` `H²(ℝ¹)` eigenfunction `validationProfile`
   witnessing `HasPositiveEigenvalue`, `interiorCone`, `exteriorCone`, and `transitionCone`.
2. **Case-1 source discrepancies**: normalization defect in misprinted `p₀` (`main.tex` line 162),
   extraneous `(2π)^{-d/2}` prefactor in `\label{ga2}` (`main.tex` line 816), and sign error +
   spurious pole in the Appendix factor (`main.tex` line 865, `\label{Att}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Joint Non-Vacuity Witness in `d = 1` -/

section NonVacuityWitness

private def u0Scalar (r : ℝ) : ℝ :=
  if |r| ≤ 1 then ((r ^ 2 - 2) ^ 2 + 3) / 4 else Real.exp (1 - |r|)

private def u1Scalar (r : ℝ) : ℝ :=
  if |r| ≤ 1 then r ^ 3 - 2 * r
  else if 1 < r then -Real.exp (1 - r) else Real.exp (1 + r)

private def u2Scalar (r : ℝ) : ℝ :=
  if |r| ≤ 1 then 3 * r ^ 2 - 2 else Real.exp (1 - |r|)

private def v0Scalar (r : ℝ) : ℝ :=
  if |r| < 1 then (((r ^ 2 - 2) ^ 2 + 3) / 4 - (3 * r ^ 2 - 2)) /
      (2 * (((r ^ 2 - 2) ^ 2 + 3) / 4))
  else 0

private lemma u0Scalar_pos (r : ℝ) : 0 < u0Scalar r := by
  dsimp only [u0Scalar]; split_ifs <;> [positivity; exact Real.exp_pos _]

private lemma u0Scalar_abs_le {r : ℝ} (hr : |r| ≤ 1) :
    u0Scalar r = ((r ^ 2 - 2) ^ 2 + 3) / 4 := by
  rw [u0Scalar, ite_eq_left_iff.mpr fun h => absurd hr h]

private lemma u0Scalar_one_le {r : ℝ} (hr : 1 ≤ r) : u0Scalar r = Real.exp (1 - r) := by
  dsimp only [u0Scalar]; split_ifs with h
  · rw [show r = 1 by linarith [(abs_le.mp h).2]]; norm_num
  · rw [abs_of_pos (by linarith)]

private lemma u0Scalar_le_neg_one {r : ℝ} (hr : r ≤ -1) : u0Scalar r = Real.exp (1 + r) := by
  dsimp only [u0Scalar]; split_ifs with h
  · rw [show r = -1 by linarith [(abs_le.mp h).1]]; norm_num
  · rw [abs_of_neg (by linarith), sub_neg_eq_add]

private lemma u1Scalar_abs_le {r : ℝ} (hr : |r| ≤ 1) : u1Scalar r = r ^ 3 - 2 * r := by
  rw [u1Scalar, ite_eq_left_iff.mpr fun h => absurd hr h]

private lemma u1Scalar_one_le {r : ℝ} (hr : 1 ≤ r) : u1Scalar r = -Real.exp (1 - r) := by
  dsimp only [u1Scalar]; split_ifs with h1 h2
  · rw [show r = 1 by linarith [(abs_le.mp h1).2]]; norm_num
  · rfl
  · exact (h1 (by rw [show r = 1 by linarith]; norm_num)).elim

private lemma u1Scalar_le_neg_one {r : ℝ} (hr : r ≤ -1) : u1Scalar r = Real.exp (1 + r) := by
  dsimp only [u1Scalar]; split_ifs with h1 h2
  · rw [show r = -1 by linarith [(abs_le.mp h1).1]]; norm_num
  · linarith
  · rfl

private lemma u2Scalar_abs_le {r : ℝ} (hr : |r| ≤ 1) : u2Scalar r = 3 * r ^ 2 - 2 := by
  rw [u2Scalar, ite_eq_left_iff.mpr fun h => absurd hr h]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  refine (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

private lemma hasDerivAt_poly0 (r : ℝ) :
    HasDerivAt (fun x : ℝ => ((x ^ 2 - 2) ^ 2 + 3) / 4) (r ^ 3 - 2 * r) r :=
  ((((hasDerivAt_pow 2 r).sub_const (2 : ℝ)).pow 2).add_const (3 : ℝ) |>.div_const 4
    ).congr_deriv (by ring)

private lemma hasDerivAt_poly1 (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 - 2 * x) (3 * r ^ 2 - 2) r :=
  ((hasDerivAt_pow 3 r).sub ((hasDerivAt_id r).const_mul 2)).congr_deriv (by simp)

private lemma hasDerivAt_expPos (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (1 - x)) (-Real.exp (1 - r)) r := by
  simpa using ((hasDerivAt_id r).const_sub (1 : ℝ)).exp

private lemma hasDerivAt_negExpPos (r : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (1 - x)) (Real.exp (1 - r)) r := by
  convert (hasDerivAt_expPos r).neg using 1; simp

private lemma hasDerivAt_expNeg (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (1 + x)) (Real.exp (1 + r)) r := by
  simpa using ((hasDerivAt_id r).const_add (1 : ℝ)).exp

private lemma abs_le_one_nhds_Ici : ∀ᶠ x : ℝ in 𝓝[Ici (-1)] (-1), |x| ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx1 hx2
  exact abs_le.mpr ⟨hx1, hx2.le⟩

private lemma abs_le_one_nhds_Iic : ∀ᶠ x : ℝ in 𝓝[Iic 1] 1, |x| ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x hx1 hx2
  exact abs_le.mpr ⟨hx2.le, hx1⟩

private lemma hasDerivAt_join {f fL fR : ℝ → ℝ} {a d : ℝ}
    (hL : HasDerivAt fL d a) (hR : HasDerivAt fR d a)
    (heqL : f =ᶠ[𝓝[Iic a] a] fL) (heqR : f =ᶠ[𝓝[Ici a] a] fR)
    (hfaL : f a = fL a) (hfaR : f a = fR a) : HasDerivAt f d a := by
  have hU := (hL.hasDerivWithinAt.congr_of_eventuallyEq heqL hfaL).union
    (hR.hasDerivWithinAt.congr_of_eventuallyEq heqR hfaR)
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU

private lemma hasDerivAt_u0Scalar (r : ℝ) : HasDerivAt u0Scalar (u1Scalar r) r := by
  rcases lt_trichotomy r (-1) with hlt | rfl | hgt
  · rw [u1Scalar_le_neg_one hlt.le]; exact (hasDerivAt_expNeg r).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx => u0Scalar_le_neg_one hx.le)
  · rw [u1Scalar_le_neg_one le_rfl]
    exact hasDerivAt_join (hasDerivAt_expNeg (-1))
      (by convert hasDerivAt_poly0 (-1) using 1; norm_num)
      (Eventually.mono self_mem_nhdsWithin fun _ hx => u0Scalar_le_neg_one hx)
      (abs_le_one_nhds_Ici.mono fun _ hx => u0Scalar_abs_le hx)
      (u0Scalar_le_neg_one le_rfl) (u0Scalar_abs_le (by norm_num : |(-1 : ℝ)| ≤ 1))
  · rcases lt_trichotomy r 1 with hlt1 | rfl | hgt1
    · rw [u1Scalar_abs_le (abs_le.mpr ⟨hgt.le, hlt1.le⟩)]
      exact (hasDerivAt_poly0 r).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hgt hlt1)
        fun _ hx => u0Scalar_abs_le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
    · rw [u1Scalar_one_le le_rfl]
      exact hasDerivAt_join (by convert hasDerivAt_poly0 1 using 1; norm_num)
        (hasDerivAt_expPos 1) (abs_le_one_nhds_Iic.mono fun _ hx => u0Scalar_abs_le hx)
        (Eventually.mono self_mem_nhdsWithin fun _ hx => u0Scalar_one_le hx)
        (u0Scalar_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)) (u0Scalar_one_le le_rfl)
    · rw [u1Scalar_one_le hgt1.le]; exact (hasDerivAt_expPos r).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt1) fun _ hx => u0Scalar_one_le hx.le)

private lemma hasDerivAt_u1Scalar (r : ℝ) : HasDerivAt u1Scalar (u2Scalar r) r := by
  rcases lt_trichotomy r (-1) with hlt | rfl | hgt
  · have h1 : ¬|r| ≤ 1 := not_le.mpr ((lt_neg.mpr hlt).trans_le (neg_le_abs r))
    rw [u2Scalar, ite_eq_right_iff.mpr fun h => (h1 h).elim, abs_of_neg (by linarith),
      sub_neg_eq_add]
    exact (hasDerivAt_expNeg r).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx => u1Scalar_le_neg_one hx.le)
  · rw [u2Scalar_abs_le (by norm_num : |(-1 : ℝ)| ≤ 1)]
    exact hasDerivAt_join (by convert hasDerivAt_expNeg (-1) using 1; norm_num)
      (hasDerivAt_poly1 (-1))
      (Eventually.mono self_mem_nhdsWithin fun _ hx => u1Scalar_le_neg_one hx)
      (abs_le_one_nhds_Ici.mono fun _ hx => u1Scalar_abs_le hx)
      (u1Scalar_le_neg_one le_rfl) (u1Scalar_abs_le (by norm_num : |(-1 : ℝ)| ≤ 1))
  · rcases lt_trichotomy r 1 with hlt1 | rfl | hgt1
    · rw [u2Scalar_abs_le (abs_le.mpr ⟨hgt.le, hlt1.le⟩)]
      exact (hasDerivAt_poly1 r).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hgt hlt1)
        fun _ hx => u1Scalar_abs_le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
    · rw [u2Scalar_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
      exact hasDerivAt_join (hasDerivAt_poly1 1)
        (by convert hasDerivAt_negExpPos 1 using 1; norm_num)
        (abs_le_one_nhds_Iic.mono fun _ hx => u1Scalar_abs_le hx)
        (Eventually.mono self_mem_nhdsWithin fun _ hx => u1Scalar_one_le hx)
        (u1Scalar_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)) (u1Scalar_one_le le_rfl)
    · have h1 : ¬|r| ≤ 1 := not_le.mpr (hgt1.trans_le (le_abs_self r))
      rw [u2Scalar, ite_eq_right_iff.mpr fun h => (h1 h).elim, abs_of_pos (by linarith)]
      exact (hasDerivAt_negExpPos r).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt1) fun _ hx => u1Scalar_one_le hx.le)

private lemma continuous_u2Scalar : Continuous u2Scalar := by
  have heq : u2Scalar = fun r => if |r| ≤ 1 then 3 * r ^ 2 - 2 else Real.exp (1 - |r|) := rfl
  rw [heq]
  refine Continuous.if_le ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)
    (Real.continuous_exp.comp (continuous_const.sub continuous_abs)) continuous_abs
    continuous_const fun r hr => ?_
  have hr2 : r ^ 2 = 1 := by rw [← sq_abs, hr, one_pow]
  rw [hr, hr2]; norm_num

private lemma contDiff_u0Scalar : ContDiff ℝ 2 u0Scalar := by
  have hd0 : Differentiable ℝ u0Scalar := fun r => (hasDerivAt_u0Scalar r).differentiableAt
  have hd1 : Differentiable ℝ u1Scalar := fun r => (hasDerivAt_u1Scalar r).differentiableAt
  have hderiv0 : deriv u0Scalar = u1Scalar := funext fun r => (hasDerivAt_u0Scalar r).deriv
  have hderiv1 : deriv u1Scalar = u2Scalar := funext fun r => (hasDerivAt_u1Scalar r).deriv
  have hc1 : ContDiff ℝ 1 u1Scalar := contDiff_succ_iff_deriv (n := 0) |>.mpr
    ⟨hd1, fun h => by simp at h, hderiv1 ▸ contDiff_zero.mpr continuous_u2Scalar⟩
  exact contDiff_succ_iff_deriv (n := 1) |>.mpr ⟨hd0, fun h => by simp at h, hderiv0 ▸ hc1⟩

private def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0CLM x = x 0 := by
  simp [coord0CLM, PiLp.inner_apply]

private lemma gradient_coord0CLM (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (coord0CLM : EuclideanSpace ℝ (Fin 1) → ℝ) x = EuclideanSpace.single 0 (1 : ℝ) := by
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_gradient_left, coord0CLM.fderiv]; rfl

private lemma laplacian_coord0CLM (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (coord0CLM : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 := by
  rw [TauCeti.laplacian_eq_traceL]
  have hf : fderiv ℝ (coord0CLM : EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ => coord0CLM :=
    funext fun _ => coord0CLM.fderiv
  rw [hf, fderiv_const_apply, map_zero]

/-- Compactly supported continuous `1D` potential witnessing `HasPositiveEigenvalue` at
`λ = 1/2`. -/
def validationPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ := v0Scalar (x 0)

/-- Defining piecewise formula for `validationPotential`. -/
theorem validationPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    validationPotential x =
      if |x 0| < 1 then (((x 0 ^ 2 - 2) ^ 2 + 3) / 4 - (3 * x 0 ^ 2 - 2)) /
          (2 * (((x 0 ^ 2 - 2) ^ 2 + 3) / 4)) else 0 := by
  unfold validationPotential v0Scalar; rfl

/-- Continuity of `validationPotential` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem validationPotential_continuous : Continuous validationPotential := by
  have hv0_eq : v0Scalar = fun r => if |r| ≤ 1 then (((r ^ 2 - 2) ^ 2 + 3) / 4 -
      (3 * r ^ 2 - 2)) / (2 * (((r ^ 2 - 2) ^ 2 + 3) / 4)) else 0 := by
    ext r; dsimp only [v0Scalar]; by_cases hlt : |r| < 1 <;> by_cases hle : |r| ≤ 1
    · simp [hlt, hle]
    · exact (hle hlt.le).elim
    · have hr2 : r ^ 2 = 1 := by rw [← sq_abs, le_antisymm hle (not_lt.mp hlt), one_pow]
      simp [hlt, hle, hr2]; norm_num
    · simp [hlt, hle]
  have hv0_cont : Continuous v0Scalar := by
    rw [hv0_eq]
    refine Continuous.if_le (Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity)
      continuous_const continuous_abs continuous_const fun r hr => ?_
    have hr2 : r ^ 2 = 1 := by rw [← sq_abs, hr, one_pow]
    rw [hr2]; norm_num
  have hcomp : validationPotential = v0Scalar ∘ coord0CLM := by
    ext x; rw [Function.comp_apply, coord0CLM_apply]; rfl
  rw [hcomp]; exact hv0_cont.comp coord0CLM.continuous

/-- Topological support of `validationPotential` is contained in `Metric.ball 0 2`. -/
theorem validationPotential_tsupport :
    tsupport validationPotential ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  have hsupp : Function.support validationPotential ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    by_contra! hgt; apply hx; simp [validationPotential, v0Scalar, not_lt.mpr hgt.le]
  exact (closure_minimal hsupp Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by norm_num))

/-- Strictly positive smooth eigenfunction profile on `EuclideanSpace ℝ (Fin 1)` at `λ = 1/2`. -/
def validationProfile (x : EuclideanSpace ℝ (Fin 1)) : ℝ := u0Scalar (x 0)

/-- Defining piecewise formula for `validationProfile`. -/
theorem validationProfile_def (x : EuclideanSpace ℝ (Fin 1)) :
    validationProfile x =
      if |x 0| ≤ 1 then ((x 0 ^ 2 - 2) ^ 2 + 3) / 4 else Real.exp (1 - |x 0|) := by
  unfold validationProfile u0Scalar; rfl

/-- Strict positivity of `validationProfile` everywhere on `ℝ¹`. -/
theorem validationProfile_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < validationProfile x :=
  u0Scalar_pos (x 0)

private lemma validationProfile_comp : validationProfile = u0Scalar ∘ coord0CLM := by
  ext x; rw [Function.comp_apply, coord0CLM_apply]; rfl

private lemma validationPotential_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ validationPotential x := by
  rw [validationPotential_def]; split_ifs with hx
  · have hx2 : x 0 ^ 2 < 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    have hid : ((x 0 ^ 2 - 2) ^ 2 + 3) / 4 - (3 * x 0 ^ 2 - 2) =
        (1 - x 0 ^ 2) * (15 - x 0 ^ 2) / 4 := by ring
    exact div_nonneg (by rw [hid]; nlinarith) (by positivity)
  · exact le_rfl

private lemma exp_bound_of_piecewise {g : ℝ → ℝ} (hbd1 : ∀ r, |r| ≤ 1 → |g r| ≤ 2)
    (hbd2 : ∀ r, ¬|r| ≤ 1 → |g r| = Real.exp (1 - |r|)) (x : EuclideanSpace ℝ (Fin 1)) :
    |g (x 0)| ≤ (2 * Real.exp 1) * Real.exp (-‖x‖) := by
  rw [norm_fin1_eq_abs, mul_assoc, ← Real.exp_add, show 1 + -|x 0| = 1 - |x 0| by ring]
  by_cases hx : |x 0| ≤ 1
  · nlinarith [hbd1 (x 0) hx, Real.one_le_exp (sub_nonneg.mpr hx)]
  · rw [hbd2 (x 0) hx]; exact le_mul_of_one_le_left (Real.exp_pos _).le one_le_two

private lemma memLp_exp_bound {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hbd : ∀ x : EuclideanSpace ℝ (Fin 1), |g x| ≤ C * Real.exp (-‖x‖)) :
    MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  refine (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr ?_
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) =>
      C ^ 2 * Real.exp (-(2 * ‖x‖))) volume :=
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (by norm_num : (0 : ℝ) < 2)).const_mul (C ^ 2)
  refine hint.mono' (hg_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
  calc |g x| ^ 2 ≤ (C * Real.exp (-‖x‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
    _ = C ^ 2 * Real.exp (-(2 * ‖x‖)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- The potential `validationPotential` admits `λ = 1 / 2` as an `H²(ℝ¹)` eigenvalue of
`stationaryOp`. -/
theorem validationPotential_hasPositiveEigenvalue :
    HasPositiveEigenvalue validationPotential_continuous validationPotential_tsupport := by
  have hf_cd : ContDiff ℝ 2 validationProfile :=
    validationProfile_comp ▸ contDiff_u0Scalar.comp coord0CLM.contDiff
  have hΔf : ∀ x : EuclideanSpace ℝ (Fin 1), Δ validationProfile x = u2Scalar (x 0) := fun x => by
    have hns : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by simp
    rw [validationProfile_comp,
      (contDiff_u0Scalar.contDiffAt).laplacian_comp (coord0CLM.contDiff.contDiffAt),
      coord0CLM_apply, gradient_coord0CLM, hns, mul_one, laplacian_coord0CLM, mul_zero, add_zero,
      show deriv (deriv u0Scalar) = u2Scalar from
        (congrArg deriv (funext fun r => (hasDerivAt_u0Scalar r).deriv)).trans
          (funext fun r => (hasDerivAt_u1Scalar r).deriv)]
  have hf_bd : ∀ x, |validationProfile x| ≤ (2 * Real.exp 1) * Real.exp (-‖x‖) :=
    exp_bound_of_piecewise
      (fun r hr => by rw [u0Scalar_abs_le hr, abs_of_nonneg (by positivity)]
                      have : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
                      nlinarith [sq_nonneg (r ^ 2 - 2)])
      (fun r hr => by rw [u0Scalar, ite_eq_right_iff.mpr fun h => (hr h).elim,
        abs_of_pos (Real.exp_pos _)])
  have hΔf_bd : ∀ x, |Δ validationProfile x| ≤ (2 * Real.exp 1) * Real.exp (-‖x‖) := fun x => by
    rw [hΔf]
    refine exp_bound_of_piecewise
      (fun r hr => by have : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
                      rw [u2Scalar_abs_le hr]
                      exact abs_le.mpr ⟨by linarith [sq_nonneg r], by linarith⟩)
      (fun r hr => by rw [u2Scalar, ite_eq_right_iff.mpr fun h => (hr h).elim,
        abs_of_pos (Real.exp_pos _)]) x
  obtain ⟨u, hu_val, hu_lap⟩ := TauCeti.LaplacianH2Space.exists_of_contDiff_memLp hf_cd
    (memLp_exp_bound hf_cd.continuous hf_bd) (memLp_exp_bound hf_cd.continuous_laplacian hΔf_bd)
  have hu_ne : u ≠ 0 := fun h0 => by
    have hcast := congrArg (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (volume_restrict_top_eq (d := 1)))
      (by rw [h0, map_zero] : TauCeti.LaplacianH2Space.toL2CLM u = 0)
    rw [map_zero] at hcast
    have hae : validationProfile =ᵐ[volume] 0 := by
      filter_upwards [hu_val, Lp.coeFn_zero ℝ 2 _] with x h1 h3
      have h2 := TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (volume_restrict_top_eq (d := 1)) (TauCeti.LaplacianH2Space.toL2CLM u) x
      rw [← h1, ← h2, hcast, h3]
    exact Set.eq_empty_iff_forall_notMem.mp
      (((isOpen_ne.preimage hf_cd.continuous).measure_eq_zero_iff (μ := volume)).mp
        (ae_iff.mp hae)) 0 (validationProfile_pos 0).ne'
  have hu_eig : stationaryOp validationPotential_continuous validationPotential_tsupport u =
      (1 / 2 : ℝ) • TauCeti.LaplacianH2Space.toL2CLM u := by
    let V0 := potentialC0 validationPotential_continuous validationPotential_tsupport
    rw [stationaryOp_apply]; apply Lp.ext
    have hμ := ae_mono (Measure.restrict_le_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (s := ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))))
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • TauCeti.LaplacianH2Space.laplacianCLM u)
        (TauCeti.LaplacianH2Space.mulC0CLM V0 u),
      Lp.coeFn_smul (1 / 2 : ℝ) (TauCeti.LaplacianH2Space.laplacianCLM u),
      Lp.coeFn_smul (1 / 2 : ℝ) (TauCeti.LaplacianH2Space.toL2CLM u),
      (TauCeti.LaplacianH2Space.mulC0CLM_ae V0 u).filter_mono hμ,
      hu_val.filter_mono hμ, hu_lap.filter_mono hμ] with x hadd hsm1 hsm2 hmul hval hlap
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul,
      hmul, potentialC0_apply, hlap, hval, hΔf x, validationPotential_def, validationProfile_def]
    rcases lt_or_ge |x 0| 1 with hlt | hge
    · have hden : ((x 0 ^ 2 - 2) ^ 2 + 3) / 4 ≠ 0 := by positivity
      simp only [hlt, ↓reduceIte, hlt.le, u2Scalar]; field_simp; ring
    · rcases eq_or_lt_of_le hge with heq | hgt
      · have hx2 : x 0 ^ 2 = 1 := by rw [← sq_abs, ← heq, one_pow]
        simp only [not_lt.mpr hge, ↓reduceIte, heq.symm.le, u2Scalar, hx2]; norm_num
      · simp [not_lt.mpr hge, not_le.mpr hgt, u2Scalar]
  exact (hasPositiveEigenvalue_iff
    validationPotential_continuous validationPotential_tsupport).mpr
    ⟨1 / 2, by norm_num, u, hu_ne, hu_eig⟩

private lemma velocityParam_one (z : EuclideanSpace ℝ (Fin 1)) : velocityParam 1 z = ‖z‖ := by
  simpa using velocityParam_mul_self one_ne_zero z

/-- Joint non-vacuity witness in `d = 1` (`R = 2`, `λ₀ = 1/2`, `ϰ = 1/2`, `ε₀ = 1/2`, `y = 0`):
`validationPotential` satisfies `HasPositiveEigenvalue` and the cones `interiorCone`,
`exteriorCone`, and `transitionCone` are simultaneously inhabited by explicit points. -/
theorem validation_hasPositiveEigenvalue_and_cones :
    HasPositiveEigenvalue validationPotential_continuous validationPotential_tsupport ∧
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈ interiorCone (1 / 2) (1 / 2) 0 ∧
      ((1 : ℝ), EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) ∈ exteriorCone (1 / 2) (1 / 2) 0 ∧
      ((1 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈
        transitionCone (1 / 2) (1 / 2) (1 / 2) 0 := by
  have hsingle2 : ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ)‖ = 2 := by simp
  have hsingle1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  refine ⟨validationPotential_hasPositiveEigenvalue, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, ?_⟩; rw [sub_zero, velocityParam_one, norm_zero]; norm_num
  · refine ⟨zero_lt_one, ?_⟩; rw [sub_zero, velocityParam_one, hsingle2]; norm_num
  · refine ⟨zero_lt_one, ?_, ?_⟩ <;> rw [sub_zero, velocityParam_one, hsingle1] <;> norm_num

end NonVacuityWitness

/-! ### 2. Case-1 Source Discrepancy Counterexamples and Repairs -/

section SourceErrata

/-- Misprinted unperturbed heat kernel from `main.tex` line 162, missing `t` inside
`(2πt)^{-d/2}`. -/
def misprintedP0 (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t))

/-- Defining formula for `misprintedP0`. -/
theorem misprintedP0_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    misprintedP0 d t x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t)) := by
  unfold misprintedP0; rfl

/-- For `d ≥ 1` and `t > 0` with `t ≠ 1`, the misprinted `p₀` from `main.tex` line 162 integrates
to `t^{d/2} ≠ 1`, whereas the repaired `p0` satisfies `integral_p0 = 1`. -/
theorem misprintedP0_integral_ne_one (d : ℕ) [NeZero d] {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    (∫ x : EuclideanSpace ℝ (Fin d), misprintedP0 d t x) = t ^ ((d : ℝ) / 2) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), misprintedP0 d t x) ≠ 1 := by
  have hmul : ∀ x : EuclideanSpace ℝ (Fin d),
      misprintedP0 d t x = t ^ ((d : ℝ) / 2) * p0 t x := fun x => by
    rw [misprintedP0_def, p0_eq, neg_div, Real.mul_rpow (by positivity) ht.le,
      Real.rpow_neg (by positivity), Real.rpow_neg ht.le]
    have hne : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'; field_simp
  have hint : (∫ x : EuclideanSpace ℝ (Fin d), misprintedP0 d t x) = t ^ ((d : ℝ) / 2) := by
    simp_rw [hmul]; rw [integral_const_mul, integral_p0 ht, mul_one]
  refine ⟨hint, ?_⟩; rw [hint]
  have hd : (0 : ℝ) < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) zero_lt_two
  intro heq; rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · exact (Real.rpow_lt_one ht.le hlt hd).ne heq
  · exact (Real.one_lt_rpow hgt hd).ne' heq

/-- Misprinted `γ₂` formula from `main.tex` line 816 (`\label{ga2}`), carrying an extraneous
prefactor `(2π)^{-d/2}`. -/
def misprintedGamma2 (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * ψ y * theta ^ (-(d : ℝ) / 2) *
    ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta)) *
    ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z

/-- Defining formula for `misprintedGamma2`. -/
theorem misprintedGamma2_def (d : ℕ) (lam0 : ℝ) (v ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (theta : ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    misprintedGamma2 d lam0 v ψ theta alpha y =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ψ y * theta ^ (-(d : ℝ) / 2) *
        ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta)) *
        ∫ z, Real.exp (-theta * ⟪alpha, y - z⟫_ℝ) * v z * ψ z := by
  unfold misprintedGamma2; rfl

/-- Off the critical cone `θ = √(2λ₀)`, `misprintedGamma2` equals `(2π)^{-d/2} * gamma2Coeff`. -/
theorem misprintedGamma2_eq_mul_gamma2Coeff (d : ℕ) {lam0 theta : ℝ} (hlam : 0 < lam0)
    (htheta : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0))
    (v ψ : EuclideanSpace ℝ (Fin d) → ℝ) (alpha y : EuclideanSpace ℝ (Fin d)) :
    misprintedGamma2 d lam0 v ψ theta alpha y =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * gamma2Coeff d lam0 v ψ theta alpha y := by
  rw [misprintedGamma2_def, gamma2Coeff_of_ne d hlam htheta hne]; ring

/-- Whenever `gamma2Coeff ≠ 0` (off `θ = √(2λ₀)`), the extraneous `(2π)^{-d/2}` prefactor in
`\label{ga2}` makes `misprintedGamma2` strictly differ from `gamma2Coeff`. -/
theorem misprintedGamma2_ne_gamma2Coeff_of_ne_zero (d : ℕ) [NeZero d] {lam0 theta : ℝ}
    (hlam : 0 < lam0) (htheta : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0))
    {v ψ : EuclideanSpace ℝ (Fin d) → ℝ} {alpha y : EuclideanSpace ℝ (Fin d)}
    (hnonzero : gamma2Coeff d lam0 v ψ theta alpha y ≠ 0) :
    misprintedGamma2 d lam0 v ψ theta alpha y ≠ gamma2Coeff d lam0 v ψ theta alpha y := by
  rw [misprintedGamma2_eq_mul_gamma2Coeff d hlam htheta hne]; intro heq
  have hfac : (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 :=
    mul_right_cancel₀ hnonzero (by simpa [one_mul] using heq)
  have hd : (0 : ℝ) < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) zero_lt_two
  rw [neg_div, Real.rpow_neg (by positivity)] at hfac
  exact (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith [Real.two_le_pi]) hd)).ne hfac

/-- Explicit positive-parameter counterexample on `validationPotential` and `validationProfile`
showing `misprintedGamma2 ≠ gamma2Coeff` at `d = 1, λ₀ = 1/2, θ = 2, α = e₀, y = 0`. -/
theorem misprintedGamma2_ne_gamma2Coeff :
    misprintedGamma2 1 (1 / 2) validationPotential validationProfile 2
        (EuclideanSpace.single 0 1) 0 ≠
      gamma2Coeff 1 (1 / 2) validationPotential validationProfile 2
        (EuclideanSpace.single 0 1) 0 := by
  refine misprintedGamma2_ne_gamma2Coeff_of_ne_zero 1 (by norm_num) (by norm_num) (by norm_num) ?_
  rw [gamma2Coeff_partial_fraction 1 (by norm_num) (by norm_num) (by norm_num)]
  have hfac_ne :
      (((2 : ℝ) / Real.sqrt (2 * (1 / 2))) ^ ((1 - ((1 : ℕ) : ℝ)) / 2) /
          (Real.sqrt (2 * (1 / 2)) * (Real.sqrt (2 * (1 / 2)) - 2)) +
        2 / ((2 : ℝ) ^ 2 - 2 * (1 / 2))) = -(1 / 3) := by norm_num
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z =>
    Real.exp (-2 * ⟪EuclideanSpace.single (0 : Fin 1) 1, 0 - z⟫_ℝ) *
      validationPotential z * validationProfile z
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner
      (continuous_const.sub continuous_id)))).mul validationPotential_continuous).mul
      (validationProfile_comp ▸ contDiff_u0Scalar.continuous.comp coord0CLM.continuous)
  have hg_supp : HasCompactSupport g :=
    (hasCompactSupport_of_tsupport_subset_ball validationPotential_tsupport).mul_left.mul_right
  have hg0 : 0 < g 0 := by
    refine mul_pos (mul_pos (Real.exp_pos _) ?_) (validationProfile_pos 0)
    rw [validationPotential_def]; simp only [PiLp.zero_apply, abs_zero, zero_lt_one, ↓reduceIte]
    norm_num
  have hint_pos : 0 < ∫ z, g z :=
    (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (validationPotential_nonneg z)) (validationProfile_pos z).le)
      (hg_cont.integrable_of_hasCompactSupport hg_supp)).mpr
      ((hg_cont.isOpen_support.measure_pos volume) ⟨0, hg0.ne'⟩)
  rw [hfac_ne]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (validationProfile_pos 0).ne') hint_pos.ne'

/-- Misprinted Appendix partial-fraction factor from `main.tex` line 865 (`\label{Att}`), with a
spurious minus sign on `(θ / √(2λ₀))^{(1-d)/2}`. -/
def misprintedAppendixFactor (d : ℕ) (lam0 theta : ℝ) : ℝ :=
  -(theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
      (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
    2 / (theta ^ 2 - 2 * lam0)

/-- Defining formula for `misprintedAppendixFactor`. -/
theorem misprintedAppendixFactor_def (d : ℕ) (lam0 theta : ℝ) :
    misprintedAppendixFactor d lam0 theta =
      -(theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
          (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
        2 / (theta ^ 2 - 2 * lam0) := by
  unfold misprintedAppendixFactor; rfl

/-- Repaired Appendix partial-fraction factor matching `hCone_quotient_partial_fraction` and
`gamma2Coeff_partial_fraction`. -/
def trueAppendixFactor (d : ℕ) (lam0 theta : ℝ) : ℝ :=
  (theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
      (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
    2 / (theta ^ 2 - 2 * lam0)

/-- Defining formula for `trueAppendixFactor`. -/
theorem trueAppendixFactor_def (d : ℕ) (lam0 theta : ℝ) :
    trueAppendixFactor d lam0 theta =
      (theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
          (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
        2 / (theta ^ 2 - 2 * lam0) := by
  unfold trueAppendixFactor; rfl

/-- Off the critical cone `θ = √(2λ₀)`, `trueAppendixFactor` equals the smooth quotient factor in
`gamma2Coeff`. -/
theorem trueAppendixFactor_eq_quotient (d : ℕ) {lam0 theta : ℝ} (hlam : 0 < lam0)
    (htheta : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0)) :
    trueAppendixFactor d lam0 theta =
      theta ^ (-(d : ℝ) / 2) *
        ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta)) := by
  have hpf := hCone_quotient_partial_fraction d hlam htheta hne
  rw [mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2))] at hpf
  exact (mul_left_cancel₀
    (Real.rpow_pos_of_pos (show 0 < 2 * Real.pi by positivity) (-(d : ℝ) / 2)).ne' hpf).symm

/-- At `d = 1`, `λ₀ = 1/2`, `θ = 2`, the misprinted Appendix factor from `main.tex` line 865 equals
`5 / 3` whereas the repaired factor equals `-1 / 3`. -/
theorem misprintedAppendixFactor_ne_true :
    misprintedAppendixFactor 1 (1 / 2) 2 = 5 / 3 ∧
      trueAppendixFactor 1 (1 / 2) 2 = -(1 / 3) ∧
      misprintedAppendixFactor 1 (1 / 2) 2 ≠ trueAppendixFactor 1 (1 / 2) 2 := by
  refine ⟨by rw [misprintedAppendixFactor_def]; norm_num,
    by rw [trueAppendixFactor_def]; norm_num, ?_⟩
  rw [misprintedAppendixFactor_def, trueAppendixFactor_def]; norm_num

private lemma gCone_eq_of_pos {lam0 theta : ℝ} (hlam : 0 < lam0) (htheta : 0 < theta) :
    gCone lam0 theta = (Real.sqrt (2 * lam0) * theta⁻¹ - 1) / Real.sqrt (2 * theta⁻¹) := by
  have h := sigmaSaddle_inv_eq hlam (gCone lam0 theta)
  rw [sigmaSaddle_gCone hlam htheta] at h; exact h.symm

/-- Unlike `trueAppendixFactor` (which cancels the pole at `θ = √(2λ₀)` and converges to a finite
limit), `misprintedAppendixFactor` diverges as `θ → √(2λ₀)`. -/
theorem tendsto_trueAppendixFactor_and_diverges_misprinted (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) :
    (∃ L : ℝ, Tendsto (trueAppendixFactor d lam0) (𝓝[≠] (Real.sqrt (2 * lam0))) (𝓝 L)) ∧
      Tendsto (fun theta => |misprintedAppendixFactor d lam0 theta|)
        (𝓝[≠] (Real.sqrt (2 * lam0))) atTop := by
  set s := Real.sqrt (2 * lam0)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let Φ : ℝ → ℝ := fun theta =>
    theta ^ (-(d : ℝ) / 2) * (-(dslope (hSaddle d lam0) 0 (gCone lam0 theta)) / 2)
  have hg_ev : gCone lam0 =ᶠ[𝓝 s] fun t => (s * t⁻¹ - 1) / Real.sqrt (2 * t⁻¹) :=
    Eventually.mono (Ioi_mem_nhds hs) fun _ ht => gCone_eq_of_pos hlam ht
  have hfc : ContinuousAt (fun t : ℝ => (s * t⁻¹ - 1) / Real.sqrt (2 * t⁻¹)) s :=
    ((continuousAt_const.mul (continuousAt_id.inv₀ hs.ne')).sub continuousAt_const).div
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.inv₀ hs.ne')))
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two (inv_pos.mpr hs))).ne'
  have hg_cont : ContinuousAt (gCone lam0) s := hfc.congr_of_eventuallyEq hg_ev
  have hg_s : gCone lam0 s = 0 := by
    rw [gCone_eq_of_pos hlam hs, mul_inv_cancel₀ hs.ne', sub_self, zero_div]
  have hd_at0 : ContinuousAt (dslope (hSaddle d lam0) 0) 0 :=
    continuousAt_dslope_same.mpr (((contDiff_hSaddle d hlam).differentiable (by simp)) 0)
  have hΦ_cont : ContinuousAt Φ s :=
    (continuousAt_id.rpow continuousAt_const (Or.inl hs.ne')).mul
      ((hd_at0.comp_of_eq hg_cont hg_s).neg.div_const 2)
  have hΦ_eq : trueAppendixFactor d lam0 =ᶠ[𝓝[≠] s] Φ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs), self_mem_nhdsWithin] with theta hpos hne
    rw [mem_Ioi] at hpos
    have hg_ne : gCone lam0 theta ≠ 0 := by
      rw [gCone_eq_of_pos hlam hpos]
      refine div_ne_zero (sub_ne_zero.mpr fun h => hne ?_)
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpos.ne'] at h; exact h.symm
    rw [trueAppendixFactor_eq_quotient d hlam hpos hne]
    dsimp only [Φ]
    rw [dslope_of_ne _ hg_ne, slope_def_field, sub_zero, hSaddle_zero d hlam,
      hSaddle_gCone d hlam hpos]
    congr 1; field_simp; ring
  have htrue_lim : Tendsto (trueAppendixFactor d lam0) (𝓝[≠] s) (𝓝 (Φ s)) :=
    (hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hΦ_eq.symm
  refine ⟨⟨Φ s, htrue_lim⟩, ?_⟩
  let err : ℝ → ℝ := fun theta => 2 * (theta / s) ^ ((1 - (d : ℝ)) / 2) / (s * (s - theta))
  have herr_diff : ∀ theta, misprintedAppendixFactor d lam0 theta =
      trueAppendixFactor d lam0 theta - err theta := fun theta => by
    rw [misprintedAppendixFactor_def, trueAppendixFactor_def]; dsimp only [err]; ring
  have hnum_lim : Tendsto (fun theta : ℝ => 2 * (theta / s) ^ ((1 - (d : ℝ)) / 2))
      (𝓝[≠] s) (𝓝 2) := by
    have hc : ContinuousAt (fun theta : ℝ => 2 * (theta / s) ^ ((1 - (d : ℝ)) / 2)) s :=
      continuousAt_const.mul ((continuousAt_id.div_const s).rpow continuousAt_const
        (Or.inl (div_pos hs hs).ne'))
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [div_self hs.ne', Real.one_rpow, mul_one]
  have hden_lim : Tendsto (fun theta : ℝ => |s * (s - theta)|) (𝓝[≠] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun theta : ℝ => |s * (s - theta)|) s :=
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).abs
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact Eventually.mono self_mem_nhdsWithin fun _ hne =>
        abs_pos.mpr (mul_ne_zero hs.ne' (sub_ne_zero.mpr (Ne.symm hne)))
  have herr_abs : Tendsto (fun theta => |err theta|) (𝓝[≠] s) atTop := by
    have h1 : Tendsto (fun theta => |2 * (theta / s) ^ ((1 - (d : ℝ)) / 2)|) (𝓝[≠] s) (𝓝 2) := by
      simpa only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hnum_lim.abs
    simp_rw [err, abs_div, div_eq_mul_inv]
    exact h1.pos_mul_atTop zero_lt_two
      ((tendsto_inv_nhdsGT_zero : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop).comp hden_lim)
  have hbd : ∀ᶠ theta in 𝓝[≠] s, |trueAppendixFactor d lam0 theta| ≤ |Φ s| + 1 := by
    filter_upwards [htrue_lim.eventually (Metric.ball_mem_nhds (Φ s) zero_lt_one)] with theta ht
    rw [Real.dist_eq] at ht
    linarith [abs_sub_abs_le_abs_sub (trueAppendixFactor d lam0 theta) (Φ s)]
  refine Filter.tendsto_atTop.mpr fun b => ?_
  filter_upwards [hbd, Filter.tendsto_atTop.mp herr_abs (b + (|Φ s| + 1))] with theta htheta herr
  rw [herr_diff]
  linarith [abs_sub_abs_le_abs_sub (err theta) (trueAppendixFactor d lam0 theta),
    abs_sub_comm (err theta) (trueAppendixFactor d lam0 theta)]

end SourceErrata

end Papers.arxiv_2106_13307
