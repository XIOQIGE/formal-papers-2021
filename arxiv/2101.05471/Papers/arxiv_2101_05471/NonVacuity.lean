module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.GenericAdam
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witness for Polynomial and Sufficient-Condition Schedules

This module provides an unconditional, non-degenerate 2D stochastic non-vacuity witness
`genericAdam_poly_nonvacuity` on `EuclideanSpace ℝ (Fin 2)` over `Ω = Bool` (with uniform
probability measure and genuinely noisy first-step stochastic gradients) simultaneously inhabiting
`AdamAssumptions`, `ParamRestrictions`, `ThetaCutoff`, and the sufficient-condition /
polynomial-schedule hypotheses of `convergence_in_expectation`, `sufficient_condition_convergence`,
`poly_setting_convergence`, `adaEMA_convergence`, `adamNC_convergence`, and `rmsProp_convergence`.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace

noncomputable section

public section

private def polyWitnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Optimization.gemanMcClure1D (x 0) + Optimization.gemanMcClure1D (x 1)

private theorem polyWitnessObj_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polyWitnessObj x :=
  add_nonneg (Optimization.gemanMcClure1D_nonneg _) (Optimization.gemanMcClure1D_nonneg _)

private theorem hasDerivAt_gemanMcClure1D_poly (u : ℝ) :
    HasDerivAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
  have hfn : Optimization.gemanMcClure1D = fun t : ℝ => t ^ 2 / (1 + t ^ 2) :=
    funext Optimization.gemanMcClure1D_def
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by simpa using hnum.const_add 1
  rw [hfn]
  exact (hnum.div hden (by positivity)).congr_deriv (by field_simp; ring)

private theorem gradient_gemanMcClure1D_poly (u : ℝ) :
    gradient Optimization.gemanMcClure1D u = 2 * u / (1 + u ^ 2) ^ 2 := by
  have h : HasGradientAt Optimization.gemanMcClure1D (2 * u / (1 + u ^ 2) ^ 2) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasDerivAt_gemanMcClure1D_poly u).hasFDerivAt using 1; ext; simp
  exact h.gradient

private theorem hasGradientAt_polyWitnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt polyWitnessObj
      (WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hEq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2)) =
        (2 * x 0 / (1 + (x 0) ^ 2) ^ 2) • p0 + (2 * x 1 / (1 + (x 1) ^ 2) ^ 2) • p1 := by
    ext v; simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hEq]
  exact ((hasDerivAt_gemanMcClure1D_poly (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).add
    ((hasDerivAt_gemanMcClure1D_poly (x 1)).comp_hasFDerivAt x p1.hasFDerivAt)

private theorem gradient_polyWitnessObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient polyWitnessObj x =
      WithLp.toLp 2 (fun k : Fin 2 => 2 * x k / (1 + (x k) ^ 2) ^ 2) :=
  (hasGradientAt_polyWitnessObj x).gradient

private theorem isLipschitzGrad_polyWitnessObj :
    Optimization.IsLipschitzGrad 2 polyWitnessObj := by
  rw [Optimization.isLipschitzGrad_iff]
  refine ⟨by norm_num, fun x => (hasGradientAt_polyWitnessObj x).differentiableAt, fun x y => ?_⟩
  have hk : ∀ k : Fin 2, (2 * x k / (1 + (x k) ^ 2) ^ 2 -
      2 * y k / (1 + (y k) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 2 * (x k - y k) ^ 2 := fun k => by
    have h := Optimization.isLipschitzGrad_gemanMcClure1D.norm_gradient_sub_le (x k) (y k)
    rw [gradient_gemanMcClure1D_poly, gradient_gemanMcClure1D_poly, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    rw [← sq_abs (_ - _), ← sq_abs (x k - y k), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : ‖gradient polyWitnessObj x - gradient polyWitnessObj y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [gradient_polyWitnessObj, gradient_polyWitnessObj, mul_pow, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hk 0, hk 1]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))] at hroot

private theorem norm_gradient_polyWitnessObj_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient polyWitnessObj x‖ ≤ 1 := by
  have hcoord : ∀ u : ℝ, |2 * u / (1 + u ^ 2) ^ 2| ≤ 2 / 3 := fun u => by
    have hpos : 0 < (1 + u ^ 2) ^ 2 := by positivity
    have hkey : 3 * |u| ≤ (1 + u ^ 2) ^ 2 := by
      have hsq : 0 ≤ (u ^ 2 - 1 / 2) ^ 2 + 3 * (|u| - 1 / 2) ^ 2 := by positivity
      nlinarith [sq_abs u]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos,
      div_le_iff₀ hpos]
    linarith
  have c : ∀ k : Fin 2, (2 * x k / (1 + (x k) ^ 2) ^ 2) ^ 2 ≤ (2 / 3) ^ 2 := fun k => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord (x k)) 2
  have hsq : ‖gradient polyWitnessObj x‖ ^ 2 ≤ 1 := by
    rw [gradient_polyWitnessObj, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [c 0, c 1]
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hroot

private def polyNoiseVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if b then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • EuclideanSpace.single (0 : Fin 2) 1

private theorem norm_polyNoiseVec (b : Bool) : ‖polyNoiseVec b‖ = 1 / 4 := by
  dsimp only [polyNoiseVec]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  cases b <;> norm_num

private def polyWitnessRun (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (x₁, 0, WithLp.toLp 2 (fun _ => ε))
  | n + 1, b =>
      let st := polyWitnessRun α β θ ε x₁ n b
      let gCur : EuclideanSpace ℝ (Fin 2) :=
        if n = 0 then gradient polyWitnessObj x₁ + polyNoiseVec b else gradient polyWitnessObj st.1
      let v' := WithLp.toLp 2 fun k => θ (n + 1) * st.2.2 k + (1 - θ (n + 1)) * (gCur k) ^ 2
      let m' := WithLp.toLp 2 fun k => β (n + 1) * st.2.1 k + (1 - β (n + 1)) * gCur k
      let x' := WithLp.toLp 2 fun k => st.1 k - α (n + 1) * m' k / Real.sqrt (v' k)
      (x', m', v')

private def polyWitnessGrad (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | 1, b => gradient polyWitnessObj x₁ + polyNoiseVec b
  | n + 2, b => gradient polyWitnessObj (polyWitnessRun α β θ ε x₁ (n + 1) b).1

private theorem polyWitnessRun_spec (α β θ : ℕ → ℝ) (ε : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (b : Bool) :
    vSeq θ ε (polyWitnessGrad α β θ ε x₁) n b = (polyWitnessRun α β θ ε x₁ n b).2.2 ∧
      mSeq β (polyWitnessGrad α β θ ε x₁) n b = (polyWitnessRun α β θ ε x₁ n b).2.1 ∧
      xSeq α β θ ε x₁ (polyWitnessGrad α β θ ε x₁) (n + 1) b =
        (polyWitnessRun α β θ ε x₁ n b).1 := by
  induction n with
  | zero =>
    exact ⟨by ext k; simp [vSeq_zero, polyWitnessRun],
      by ext k; simp [mSeq_zero, polyWitnessRun], xSeq_one α β θ ε x₁ _ b⟩
  | succ m ih =>
    obtain ⟨ihV, ihM, ihX⟩ := ih
    have hg : polyWitnessGrad α β θ ε x₁ (m + 1) b =
        if m = 0 then gradient polyWitnessObj x₁ + polyNoiseVec b
        else gradient polyWitnessObj (polyWitnessRun α β θ ε x₁ m b).1 := by
      cases m <;> rfl
    have hv : vSeq θ ε (polyWitnessGrad α β θ ε x₁) (m + 1) b =
        (polyWitnessRun α β θ ε x₁ (m + 1) b).2.2 := by ext k; rw [vSeq_succ, ihV, hg]; rfl
    have hm : mSeq β (polyWitnessGrad α β θ ε x₁) (m + 1) b =
        (polyWitnessRun α β θ ε x₁ (m + 1) b).2.1 := by ext k; rw [mSeq_succ, ihM, hg]; rfl
    have hx : xSeq α β θ ε x₁ (polyWitnessGrad α β θ ε x₁) (m + 2) b =
        (polyWitnessRun α β θ ε x₁ (m + 1) b).1 := by
      ext k; rw [xSeq_def, adamX_succ_of_pos _ _ _ _ _ _ (Nat.succ_pos m) k, ← xSeq_def, ihX,
        ← vSeq_def, ← mSeq_def, hm, hv]; rfl
    exact ⟨hv, hm, hx⟩

private def polyWitnessFiltr : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' _ _ _ := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs <;> first | exact bot_le | exact le_rfl

private def polyWitnessMeas : Measure Bool := Measure.uniformOfFinset Finset.univ

private theorem polyWitnessMeas_isProb : IsProbabilityMeasure polyWitnessMeas := ⟨by
  have hcard2 : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [polyWitnessMeas, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, hcard2]
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private theorem sum_Icc_inv_le_one_add_log_nv {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, ((t : ℝ))⁻¹ ≤ 1 + Real.log T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
    have hdiv : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith

/-- Joint non-vacuity witness for `AdamAssumptions`, `ParamRestrictions`, `ThetaCutoff`, and the
sufficient-condition / polynomial-schedule hypotheses of `convergence_in_expectation`,
`sufficient_condition_convergence`, and `poly_setting_convergence` on the smooth non-convex 2D
Geman–McClure objective over the non-trivial probability space `Ω = Bool`. -/
theorem genericAdam_poly_nonvacuity :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
      Optimization.gemanMcClure1D (x 0) + Optimization.gemanMcClure1D (x 1)
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let α := polyAlpha 1 (1 / 2)
    let β : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
    let θ := polyTheta 1 1 2
    let ε : ℝ := 1
    let fStar : ℝ := 0
    let L : ℝ := 2
    let G : ℝ := 2
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (N : ℕ),
      AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g ∧
      ParamRestrictions α β θ (1 / 2) 1 1 (chiSeq α θ) ∧
      ThetaCutoff θ (1 / 2) (5 / 8) N ∧
      Tendsto
        (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T))
        atTop (𝓝 0) := by
  intro f x₁ α β θ ε fStar L G
  have hf_eq : f = polyWitnessObj := rfl
  have hR : ParamRestrictions α β θ (1 / 2) 1 1 (chiSeq α θ) :=
    paramRestrictions_poly one_pos one_pos (by omega) (by norm_num) one_pos (by norm_num)
      (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num)
  obtain ⟨N, hC⟩ := exists_thetaCutoff_of_lt hR (θ' := 5 / 8) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure polyWitnessMeas := polyWitnessMeas_isProb
  let g := polyWitnessGrad α β θ ε x₁
  have hFt_eq : ∀ t, 1 ≤ t → polyWitnessFiltr t = (inferInstance : MeasurableSpace Bool) :=
    fun t ht => by change (if t = 0 then ⊥ else _) = _; simp [show t ≠ 0 by omega]
  have hx_eq : ∀ n b, xSeq α β θ ε x₁ g (n + 1) b =
      (polyWitnessRun α β θ ε x₁ n b).1 := fun n b =>
    (polyWitnessRun_spec α β θ ε x₁ n b).2.2
  have hA : AdamAssumptions polyWitnessFiltr polyWitnessMeas f fStar L G ε α β θ x₁ g := by
    rw [hf_eq]
    refine
      { eps_pos := one_pos
        G_nonneg := by norm_num [G]
        lower_bound := polyWitnessObj_nonneg
        lipschitz_grad := isLipschitzGrad_polyWitnessObj
        g_meas := fun t ht => by
          rw [hFt_eq t ht]; exact Measurable.stronglyMeasurable (measurable_of_finite _)
        g_sq_integrable := fun _ _ => Integrable.of_finite
        unbiased := fun t ht => ?_
        second_moment_le := fun t ht => ?_ }
    · rcases eq_or_lt_of_le ht with rfl | ht2
      · have hF0 : polyWitnessFiltr (1 - 1) = ⊥ := rfl
        rw [hF0, condExp_bot]
        refine Filter.EventuallyEq.of_eq ?_; funext b; rw [xSeq_one]
        have hg1 : g 1 = fun b' => gradient polyWitnessObj x₁ + polyNoiseVec b' := rfl
        rw [hg1, integral_add (integrable_const _) Integrable.of_finite, integral_const,
          probReal_univ, one_smul]
        have hnoise : ∫ b', polyNoiseVec b' ∂polyWitnessMeas = 0 := by
          have hcard2 : (Finset.univ : Finset Bool).card = 2 := by decide
          rw [polyWitnessMeas, Measure.uniformOfFinset, integral_finsetSum_measure]
          · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
              ENNReal.toReal_natCast, hcard2, ← Finset.smul_sum]
            have hfac : ∀ b' : Bool, polyNoiseVec b' =
                (if b' then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) •
                  EuclideanSpace.single (0 : Fin 2) 1 := fun _ => rfl
            have hs : (∑ b' : Bool, if b' then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) = 0 := by
              rw [Fintype.sum_bool]; norm_num
            simp_rw [hfac, ← Finset.sum_smul, hs, zero_smul, smul_zero]
          · intro a _; exact (integrable_dirac (by simp)).smul_measure
              (ENNReal.inv_ne_top.mpr (by norm_num [hcard2]))
        rw [hnoise, add_zero]
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
        have hgs_eq : g (k + 2) =
          fun b => gradient polyWitnessObj (xSeq α β θ ε x₁ g (k + 2) b) := by
          funext b; rw [hx_eq (k + 1) b]; rfl
        rw [hFt_eq (k + 2 - 1) (by omega), hgs_eq]
        exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
          (Measurable.stronglyMeasurable (measurable_of_finite _)) Integrable.of_finite)
    · have hbd : ∀ b, ‖g t b‖ ^ 2 ≤ G ^ 2 := fun b =>
        pow_le_pow_left₀ (norm_nonneg _) (by
          rcases eq_or_lt_of_le ht with rfl | ht2
          · calc ‖g 1 b‖ ≤ ‖gradient polyWitnessObj x₁‖ + ‖polyNoiseVec b‖ := norm_add_le _ _
              _ ≤ 1 + 1 / 4 := add_le_add (norm_gradient_polyWitnessObj_le_one x₁)
                  (norm_polyNoiseVec b).le
              _ ≤ G := by norm_num [G]
          · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
            exact le_trans (norm_gradient_polyWitnessObj_le_one _) (by norm_num [G])) 2
      have hmono := condExp_mono (m := polyWitnessFiltr (t - 1))
        (Integrable.of_finite (μ := polyWitnessMeas)) (integrable_const (G ^ 2))
        (Filter.Eventually.of_forall hbd)
      rwa [condExp_const (polyWitnessFiltr.le (t - 1)) (G ^ 2)] at hmono
  refine ⟨polyWitnessFiltr, polyWitnessMeas, polyWitnessMeas_isProb, g, N, hA, hR, hC, ?_⟩
  have hlog_div : Tendsto (fun T : ℕ => (2 + Real.log T) / Real.sqrt T) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun T : ℕ => Real.sqrt T) atTop atTop := by
      simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun T : ℕ => (2 : ℝ) / Real.sqrt T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have h2 : Tendsto (fun T : ℕ => Real.log T / (T : ℝ) ^ (1 - (1 / 2 : ℝ))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have h2' : Tendsto (fun T : ℕ => Real.log T / Real.sqrt T) atTop (𝓝 0) := by
      refine h2.congr fun T => ?_
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    simpa only [add_div, add_zero] using h1.add h2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    exact div_nonneg (Finset.sum_nonneg fun t ht => mul_nonneg
      (hR.alpha_pos t (Finset.mem_Icc.mp ht).1).le (Real.sqrt_nonneg _))
      (mul_pos (Nat.cast_pos.mpr (by omega)) (hR.alpha_pos T hT)).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hden_eq : (T : ℝ) * α T = Real.sqrt T := by
      dsimp only [α]; rw [polyAlpha_def, Real.sqrt_eq_rpow]
      have h1 : (T : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
      have h2 : (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hT_pos]; norm_num
      calc (T : ℝ) * (1 / (T : ℝ) ^ (1 / 2 : ℝ)) =
            ((T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) * (1 / (T : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [← h2]
        _ = (T : ℝ) ^ (1 / 2 : ℝ) := by field_simp
    have hterm : ∀ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) ≤ ((t : ℝ))⁻¹ := fun t ht => by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      dsimp only [α, θ]
      rw [polyAlpha_def, polyTheta_def]
      have hmax : (if t < 2 then 1 - 1 / ((2 : ℕ) : ℝ) ^ (1 : ℝ)
            else 1 - 1 / (t : ℝ) ^ (1 : ℝ)) =
          1 - 1 / ((max 2 t : ℕ) : ℝ) := by
        split_ifs with h
        · rw [max_eq_left h.le]; simp
        · rw [max_eq_right (Nat.le_of_not_lt h)]; simp
      rw [hmax, sub_sub_cancel, ← Real.sqrt_eq_rpow, one_div, one_div, Real.sqrt_inv]
      calc (Real.sqrt t)⁻¹ * (Real.sqrt ((max 2 t : ℕ) : ℝ))⁻¹
          ≤ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (inv_anti₀ (Real.sqrt_pos.mpr ht_pos)
                (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right 2 t)))
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = ((t : ℝ))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
    have hsum : ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) ≤ 2 + Real.log T := by
      have h1 := le_trans (Finset.sum_le_sum hterm) (sum_Icc_inv_le_one_add_log_nv hT)
      linarith
    rw [hden_eq]
    exact div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)

end

end

end Papers.arxiv_2101_05471
