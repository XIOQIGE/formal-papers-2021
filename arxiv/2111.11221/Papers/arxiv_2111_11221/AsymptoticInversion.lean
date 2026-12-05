module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.AsymptoticExpansion
public import Papers.arxiv_2111_11221.TaylorCoefficients
public import Papers.arxiv_2111_11221.NewtonIteration
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Inversion Method and Non-Vacuity Example

Formalizes Section 4.2 (``, ``–``) and
Example 4.4 (``) of Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`) under
standard Lean axioms: Proposition 4.3 inversion coefficients (`tau1Coeff`, `tau2Coeff`,
`invXi`), exact incomplete-beta derivative and inversion equations, $O(\nu^{-1})$ / $O(\nu^{-2})$
perturbation cancellations (general and instantiated on `tauG`), and the `(99, 49, 1/2)` witness.

## Source correspondence

* `SumAsy02-Rev.tex`, ``,
  ``–``, `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_11221

open Filter MeasureTheory Set Topology

/-! ### Iterated divided differences of `y ↦ exp (-y)` at `0` and moment integrals -/

/-- First divided difference `y ↦ (e^{-y} - 1) / y` extended analytically to `-1` at `y = 0`. -/
def expNeg1 (y : ℝ) : ℝ := dslope (fun u : ℝ ↦ Real.exp (-u)) 0 y
theorem expNeg1_def (y : ℝ) : expNeg1 y = dslope (fun u : ℝ ↦ Real.exp (-u)) 0 y := by rfl
/-- Second divided difference `y ↦ (e^{-y} - 1 + y) / y^2` extended to `1 / 2` at `y = 0`. -/
def expNeg2 (y : ℝ) : ℝ := dslope expNeg1 0 y
theorem expNeg2_def (y : ℝ) : expNeg2 y = dslope expNeg1 0 y := by rfl
/-- Third divided difference `y ↦ (e^{-y} - 1 + y - y^2/2) / y^3` extended to `-1/6` at `0`. -/
def expNeg3 (y : ℝ) : ℝ := dslope expNeg2 0 y
theorem expNeg3_def (y : ℝ) : expNeg3 y = dslope expNeg2 0 y := by rfl
theorem analyticAt_expNeg1 : AnalyticAt ℝ expNeg1 0 := (analyticAt_id.neg.rexp).dslope 0
theorem analyticAt_expNeg2 : AnalyticAt ℝ expNeg2 0 := analyticAt_expNeg1.dslope 0
theorem analyticAt_expNeg3 : AnalyticAt ℝ expNeg3 0 := analyticAt_expNeg2.dslope 0
@[simp] theorem expNeg1_zero : expNeg1 0 = -1 := by
  rw [expNeg1_def, dslope_same]; simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).deriv
theorem expNeg1_of_ne {y : ℝ} (hy : y ≠ 0) : expNeg1 y = (Real.exp (-y) - 1) / y := by
  rw [expNeg1_def, dslope_of_ne _ hy, slope_def_field]; simp
theorem expNeg2_of_ne {y : ℝ} (hy : y ≠ 0) : expNeg2 y = (Real.exp (-y) - 1 + y) / y ^ 2 := by
  rw [expNeg2_def, dslope_of_ne _ hy, slope_def_field, expNeg1_of_ne hy, expNeg1_zero]
  field_simp; ring
private lemma expNeg_zero_of_eq {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) (c : ℝ)
    (heq : ∀ y ≠ 0, f y = (Real.exp (-y) -
      ∑ m ∈ Finset.range (k + 1), (-y) ^ m / m.factorial) / y ^ k + c) : f 0 = c := by
  set C : ℝ := ((k + 1 : ℕ).succ : ℝ) / ((k + 1).factorial * ((k + 1 : ℕ) : ℝ))
  have hC : 0 < C := by positivity
  have ht : Tendsto (fun y : ℝ ↦ (Real.exp (-y) -
      ∑ m ∈ Finset.range (k + 1), (-y) ^ m / m.factorial) / y ^ k) (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; refine fun ε hε ↦ ⟨min 1 (ε / C), by positivity, ?_⟩
    intro y hy hd; rw [Real.dist_eq, sub_zero] at hd ⊢
    have hb := Real.exp_bound (x := -y) (by simpa using hd.le.trans (min_le_left _ _)) k.succ_pos
    rw [abs_neg] at hb; rw [abs_div, abs_pow]; have ha : |y| ≠ 0 := abs_ne_zero.mpr hy
    refine ((div_le_div_of_nonneg_right hb (pow_nonneg (abs_nonneg y) k)).trans_eq <| by
      dsimp only [C]; rw [Nat.succ_eq_add_one, pow_succ]; field_simp).trans_lt
      ((lt_div_iff₀ hC).mp (hd.trans_le (min_le_right _ _)))
  have hev : f =ᶠ[𝓝[≠] (0 : ℝ)] fun y ↦ (Real.exp (-y) -
      ∑ m ∈ Finset.range (k + 1), (-y) ^ m / m.factorial) / y ^ k + c :=
    Eventually.mono self_mem_nhdsWithin fun y (hy : y ≠ 0) ↦ heq y hy
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa using (ht.add_const c).congr' hev.symm)
@[simp] theorem expNeg2_zero : expNeg2 0 = 1 / 2 := expNeg_zero_of_eq analyticAt_expNeg2 2 (1 / 2)
  fun y hy ↦ by
    rw [expNeg2_of_ne hy]; simp [Finset.sum_range_succ, Nat.factorial]; field_simp; ring
theorem expNeg3_of_ne {y : ℝ} (hy : y ≠ 0) :
    expNeg3 y = (Real.exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3 := by
  rw [expNeg3_def, dslope_of_ne _ hy, slope_def_field, expNeg2_of_ne hy, expNeg2_zero]
  field_simp; ring
@[simp] theorem expNeg3_zero : expNeg3 0 = -(1 / 6) :=
  expNeg_zero_of_eq analyticAt_expNeg3 3 (-(1 / 6)) fun y hy ↦ by
    rw [expNeg3_of_ne hy]; simp [Finset.sum_range_succ, Nat.factorial]; field_simp; ring
theorem one_add_mul_expNeg1 (y : ℝ) : 1 + y * expNeg1 y = Real.exp (-y) := by
  by_cases hy : y = 0 <;> [subst hy; rw [expNeg1_of_ne hy]] <;> [simp; (field_simp; ring)]
theorem neg_expNeg1_add_mul_expNeg2 (y : ℝ) : -expNeg1 y + y * expNeg2 y = 1 := by
  by_cases hy : y = 0 <;> [subst hy; rw [expNeg1_of_ne hy, expNeg2_of_ne hy]] <;>
    [simp; (field_simp; ring)]
private lemma integral_01 {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f v) v) :
    (∫ v in (0 : ℝ)..1, f v) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable 0 1)
theorem intervalIntegral_exp_mul (ξ : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (ξ * v)) = -Real.exp ξ * expNeg1 ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp
  rw [integral_01 (by fun_prop) (F := fun t ↦ Real.exp (ξ * t) / ξ) fun v _ ↦
    (((hasDerivAt_id v).const_mul ξ).exp.div_const ξ).congr_deriv (by simp; field_simp),
    expNeg1_of_ne hξ]
  have := Real.exp_ne_zero ξ; simp [Real.exp_neg]; field_simp; ring
theorem intervalIntegral_id_mul_exp_mul (ξ : ℝ) :
    (∫ v in (0 : ℝ)..1, v * Real.exp (ξ * v)) = Real.exp ξ * expNeg2 ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [integral_id]
  rw [integral_01 (by fun_prop) (F := fun t ↦ (t / ξ - 1 / ξ ^ 2) * Real.exp (ξ * t))
    fun v _ ↦ ((((hasDerivAt_id v).div_const ξ).sub_const (1 / ξ ^ 2)).mul
      ((hasDerivAt_id v).const_mul ξ).exp).congr_deriv (by simp; field_simp; ring),
    expNeg2_of_ne hξ]
  have := Real.exp_ne_zero ξ; simp [Real.exp_neg]; field_simp; ring
theorem intervalIntegral_sq_mul_exp_mul (ξ : ℝ) :
    (∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (ξ * v)) = -2 * Real.exp ξ * expNeg3 ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp; norm_num
  rw [integral_01 (by fun_prop)
    (F := fun t ↦ (t ^ 2 / ξ - 2 * t / ξ ^ 2 + 2 / ξ ^ 3) * Real.exp (ξ * t)) fun v _ ↦
    (((((hasDerivAt_pow 2 v).div_const ξ).sub
      (((hasDerivAt_id v).const_mul 2).div_const (ξ ^ 2))).add_const (2 / ξ ^ 3)).mul
      ((hasDerivAt_id v).const_mul ξ).exp).congr_deriv
      (by simp only [id_eq, mul_one]; norm_num; field_simp; ring), expNeg3_of_ne hξ]
  have := Real.exp_ne_zero ξ; simp [Real.exp_neg]; field_simp; ring

/-! ### Proposition 4.3 (``, ``–``) -/

/-- Starting value `θ₀ = z(τ₀)` for asymptotic and Newton inversion (``). -/
def newtonInitTheta (n m : ℕ) (s : ℝ) : ℝ := temmeZOfT n m (reducedTau0 n m s)
theorem newtonInitTheta_def (n m : ℕ) (s : ℝ) :
    newtonInitTheta n m s = temmeZOfT n m (reducedTau0 n m s) := by rfl
/-- Auxiliary rational function `ρ(τ) = (t₀ - τ) / (τ (1 + τ))` (``). -/
def invRho (n m : ℕ) (τ : ℝ) : ℝ := (saddlePointT0 n m - τ) / (τ * (1 + τ))
theorem invRho_def (n m : ℕ) (τ : ℝ) :
    invRho n m τ = (saddlePointT0 n m - τ) / (τ * (1 + τ)) := by rfl
theorem hasDerivAt_invRho (n m : ℕ) {τ : ℝ} (hτ0 : τ ≠ 0) (hτ1 : 1 + τ ≠ 0) :
    HasDerivAt (invRho n m)
      (-(saddlePointT0 n m * (1 + 2 * τ) - τ ^ 2) / (τ * (1 + τ)) ^ 2) τ :=
  ((((hasDerivAt_const τ (saddlePointT0 n m)).fun_sub (hasDerivAt_id τ)).fun_div
    ((hasDerivAt_id τ).fun_mul ((hasDerivAt_const τ 1).fun_add (hasDerivAt_id τ)))
    (mul_ne_zero hτ0 hτ1)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (invRho_def n m t).symm)).congr_deriv
    (by simp only [id_eq]; field_simp; ring)
theorem deriv_invRho (n m : ℕ) {τ : ℝ} (hτ0 : τ ≠ 0) (hτ1 : 1 + τ ≠ 0) :
    deriv (invRho n m) τ = -(saddlePointT0 n m * (1 + 2 * τ) - τ ^ 2) / (τ * (1 + τ)) ^ 2 :=
  (hasDerivAt_invRho n m hτ0 hτ1).deriv
private lemma newtonInitTheta_spec {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hne : reducedTau0 n m s ≠ saddlePointT0 n m) :
    0 < newtonInitTheta n m s ∧ newtonInitTheta n m s ≠ saddlePointZ0 n m := by
  have hτ₀ := reducedTau0_pos hm hmn.le hs
  exact ⟨by rw [newtonInitTheta_def]; exact temmeZOfT_pos hm hmn hτ₀, fun h ↦ hne <| by
    simpa [newtonInitTheta_def, temmeTOfZ_temmeZOfT hm hmn hτ₀,
      temmeTOfZ_saddlePointZ0 hm hmn] using congrArg (temmeTOfZ n m) h⟩
/-- Strict positivity `(t₀ - τ₀) * f(t₀) > 0` (``). -/
theorem zero_lt_sub_mul_temmeF_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hne : reducedTau0 n m s ≠ saddlePointT0 n m) :
    0 < (saddlePointT0 n m - reducedTau0 n m s) *
      (temmeF n m (newtonInitTheta n m s) (saddlePointT0 n m : ℂ)).re := by
  have hτ₀ := reducedTau0_pos hm hmn.le hs; have ht₀ := saddlePointT0_pos hm hmn
  obtain ⟨hθ₀, hθ_ne⟩ := newtonInitTheta_spec hm hmn hs hne
  rw [(temmeF_and_temmeG_saddlePointT0 hm hmn hθ₀ hθ_ne).1, Complex.ofReal_re]
  have hdiv : 0 < (saddlePointT0 n m - reducedTau0 n m s) /
      (saddlePointZ0 n m - newtonInitTheta n m s) := by
    rw [newtonInitTheta_def, ← temmeZOfT_saddlePointT0 hm hmn]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (strictMonoOn_temmeZOfT hm hmn hτ₀ ht₀ h))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (strictMonoOn_temmeZOfT hm hmn ht₀ hτ₀ h))
  convert mul_pos hdiv (Real.sqrt_pos.mpr (div_pos (iteratedDeriv_two_chi_saddlePointT0_pos
    hm hmn).2 (iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn))) using 1; ring
/-- First asymptotic inversion coefficient `τ₁` (``), extended to `τ₀ = t₀`. -/
def tau1Coeff (n m : ℕ) (s : ℝ) : ℝ :=
  let τ₀ := reducedTau0 n m s; let t₀ := saddlePointT0 n m
  if τ₀ = t₀ then -(t₀ * (t₀ + 1)) * tauG n m 0 t₀ else (τ₀ * (τ₀ + 1) / (τ₀ - t₀)) *
    Real.log ((t₀ - τ₀) * (temmeF n m (newtonInitTheta n m s) (t₀ : ℂ)).re)
theorem tau1Coeff_def (n m : ℕ) (s : ℝ) : tau1Coeff n m s =
    let τ₀ := reducedTau0 n m s; let t₀ := saddlePointT0 n m
    if τ₀ = t₀ then -(t₀ * (t₀ + 1)) * tauG n m 0 t₀ else (τ₀ * (τ₀ + 1) / (τ₀ - t₀)) *
      Real.log ((t₀ - τ₀) * (temmeF n m (newtonInitTheta n m s) (t₀ : ℂ)).re) := by rfl
/-- Auxiliary parameter `ξ = τ₁ ρ(τ₀)` (``). -/
def invXi (n m : ℕ) (s : ℝ) : ℝ := tau1Coeff n m s * invRho n m (reducedTau0 n m s)
theorem invXi_def (n m : ℕ) (s : ℝ) :
    invXi n m s = tau1Coeff n m s * invRho n m (reducedTau0 n m s) := by rfl
/-- Exponential identity `exp (-ξ) = 1 + (t₀ - τ₀) G₀(τ₀)` (``,
``). -/
theorem exp_neg_invXi_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-invXi n m s) =
      1 + (saddlePointT0 n m - reducedTau0 n m s) * tauG n m 0 (reducedTau0 n m s) := by
  rcases eq_or_ne (reducedTau0 n m s) (saddlePointT0 n m) with hne | hne
  · simp [invXi_def, invRho_def, hne]
  have hτ₀ := reducedTau0_pos hm hmn.le hs
  obtain ⟨hθ₀, hθ_ne⟩ := newtonInitTheta_spec hm hmn hs hne
  have hre := congrArg Complex.re (temmeF_and_temmeG_saddlePointT0 hm hmn hθ₀ hθ_ne).2
  simp only [tauParam_def, newtonInitTheta_def, temmeTOfZ_temmeZOfT hm hmn hτ₀, Complex.sub_re,
    ← Complex.ofReal_sub, one_div, ← Complex.ofReal_inv, Complex.ofReal_re,
    show (temmeG n m (temmeZOfT n m (reducedTau0 n m s)) (saddlePointT0 n m : ℂ)).re =
      tauG n m 0 (reducedTau0 n m s) by rw [tauG_def, temmeCoeffG_zero]] at hre
  have hdiff := sub_ne_zero.mpr (Ne.symm hne); have hτ1 : 1 + reducedTau0 n m s ≠ 0 := by linarith
  have hxi : -invXi n m s = Real.log ((saddlePointT0 n m - reducedTau0 n m s) *
      (temmeF n m (newtonInitTheta n m s) (saddlePointT0 n m : ℂ)).re) := by
    rw [invXi_def, tau1Coeff_def, invRho_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; field_simp [hτ₀.ne', hτ1]; ring
  rw [hxi, Real.exp_log (zero_lt_sub_mul_temmeF_saddlePointT0 hm hmn hs hne), newtonInitTheta_def,
    show (temmeF n m (temmeZOfT n m (reducedTau0 n m s)) (saddlePointT0 n m : ℂ)).re =
      tauG n m 0 (reducedTau0 n m s) + (saddlePointT0 n m - reducedTau0 n m s)⁻¹ by linarith]
  field_simp; ring
/-- Exact `O(1)` cancellation `(τ₁ / (τ₀ (τ₀ + 1))) * expNeg1 ξ = tauG n m 0 τ₀`. -/
theorem tau1Coeff_mul_expNeg1_invXi {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let τ₀ := reducedTau0 n m s
    (tau1Coeff n m s / (τ₀ * (τ₀ + 1))) * expNeg1 (invXi n m s) = tauG n m 0 τ₀ := by
  dsimp only; have hτ₀ := reducedTau0_pos hm hmn.le hs
  have hden : reducedTau0 n m s * (reducedTau0 n m s + 1) ≠ 0 := by positivity
  rcases eq_or_ne (reducedTau0 n m s) (saddlePointT0 n m) with hne | hne
  · rw [invXi_def, invRho_def, hne, sub_self, zero_div, mul_zero, expNeg1_zero, tau1Coeff_def]
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, ← hne]
    rw [neg_mul, neg_div, mul_neg, mul_one, neg_neg, mul_div_cancel_left₀ _ hden]
  have hexp := exp_neg_invXi_eq hm hmn hs; have hdiff := sub_ne_zero.mpr (Ne.symm hne)
  rcases eq_or_ne (invXi n m s) 0 with hxi | hxi
  · have hτ₁ : tau1Coeff n m s = 0 := by
      rw [invXi_def, invRho_def] at hxi
      exact (mul_eq_zero.mp hxi).elim id fun h ↦ (div_eq_zero_iff.mp h).elim
        (fun h' ↦ absurd h' hdiff) (fun h' ↦ absurd h' (by positivity))
    rw [hxi, neg_zero, Real.exp_zero] at hexp
    rw [hxi, hτ₁, (mul_eq_zero.mp (by linarith : (saddlePointT0 n m - reducedTau0 n m s) *
      tauG n m 0 (reducedTau0 n m s) = 0)).resolve_left hdiff]; ring
  · have hτ₁ : tau1Coeff n m s ≠ 0 := fun h ↦ hxi (by rw [invXi_def, h, zero_mul])
    rw [expNeg1_of_ne hxi, hexp, invXi_def, invRho_def]; field_simp; ring
/-- Second asymptotic inversion coefficient `τ₂` (``), extended to `ξ = 0`. -/
def tau2Coeff (n m : ℕ) (s : ℝ) : ℝ :=
  let τ₀ := reducedTau0 n m s; let τ₁ := tau1Coeff n m s; let ξ := invXi n m s
  let ρ' := deriv (invRho n m) τ₀
  Real.exp ξ * (τ₁ * expNeg1 ξ + ((2 * τ₀ + 1) * τ₁ ^ 2 / (τ₀ * (τ₀ + 1))) * expNeg2 ξ +
    ρ' * τ₁ ^ 3 * expNeg3 ξ - τ₀ * (τ₀ + 1) * (tauG n m 1 τ₀ + τ₁ * deriv (tauG n m 0) τ₀ +
      (1 / 2) * ρ' * τ₁ ^ 2 * tauG n m 0 τ₀))
theorem tau2Coeff_def (n m : ℕ) (s : ℝ) : tau2Coeff n m s =
    let τ₀ := reducedTau0 n m s; let τ₁ := tau1Coeff n m s; let ξ := invXi n m s
    let ρ' := deriv (invRho n m) τ₀
    Real.exp ξ * (τ₁ * expNeg1 ξ + ((2 * τ₀ + 1) * τ₁ ^ 2 / (τ₀ * (τ₀ + 1))) * expNeg2 ξ +
      ρ' * τ₁ ^ 3 * expNeg3 ξ - τ₀ * (τ₀ + 1) * (tauG n m 1 τ₀ + τ₁ * deriv (tauG n m 0) τ₀ +
        (1 / 2) * ρ' * τ₁ ^ 2 * tauG n m 0 τ₀)) := by rfl
/-- Exact literal equation `` for `e^{-ξ} τ₂` when `ξ = invXi n m s ≠ 0`. -/
theorem exp_neg_invXi_mul_tau2Coeff {n m : ℕ} {s : ℝ} (hξ : invXi n m s ≠ 0) :
    let τ₀ := reducedTau0 n m s; let τ₁ := tau1Coeff n m s; let ξ := invXi n m s
    let ρ' := deriv (invRho n m) τ₀
    Real.exp (-ξ) * tau2Coeff n m s =
      τ₁ * ((Real.exp (-ξ) - 1) / ξ) +
        ((2 * τ₀ + 1) * τ₁ ^ 2 / (τ₀ * (τ₀ + 1))) * ((Real.exp (-ξ) - 1 + ξ) / ξ ^ 2) +
        ρ' * τ₁ ^ 3 * ((Real.exp (-ξ) - 1 + ξ - (1 / 2) * ξ ^ 2) / ξ ^ 3) -
        τ₀ * (τ₀ + 1) * (tauG n m 1 τ₀ + τ₁ * deriv (tauG n m 0) τ₀ +
          (1 / 2) * ρ' * τ₁ ^ 2 * tauG n m 0 τ₀) := by
  dsimp only; rw [tau2Coeff_def]; dsimp only
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    expNeg1_of_ne hξ, expNeg2_of_ne hξ, expNeg3_of_ne hξ]; ring
/-- One-term asymptotic `τ`-approximation `τ₀ + τ₁ / (n - m)` (``). -/
def asympTauApprox1 (n m : ℕ) (s : ℝ) : ℝ :=
  reducedTau0 n m s + tau1Coeff n m s / ((n : ℝ) - (m : ℝ))
theorem asympTauApprox1_def (n m : ℕ) (s : ℝ) :
    asympTauApprox1 n m s = reducedTau0 n m s + tau1Coeff n m s / ((n : ℝ) - (m : ℝ)) := by rfl
/-- Two-term asymptotic `τ`-approximation `τ₀ + τ₁/(n-m) + τ₂/(n-m)^2` (``). -/
def asympTauApprox2 (n m : ℕ) (s : ℝ) : ℝ :=
  reducedTau0 n m s + tau1Coeff n m s / ((n : ℝ) - (m : ℝ)) +
    tau2Coeff n m s / ((n : ℝ) - (m : ℝ)) ^ 2
theorem asympTauApprox2_def (n m : ℕ) (s : ℝ) : asympTauApprox2 n m s =
    reducedTau0 n m s + tau1Coeff n m s / ((n : ℝ) - (m : ℝ)) +
      tau2Coeff n m s / ((n : ℝ) - (m : ℝ)) ^ 2 := by rfl
/-- One-term asymptotic `θ`-approximation `z(τ₀ + τ₁ / (n - m))` (``). -/
def asympThetaApprox1 (n m : ℕ) (s : ℝ) : ℝ := temmeZOfT n m (asympTauApprox1 n m s)
theorem asympThetaApprox1_def (n m : ℕ) (s : ℝ) :
    asympThetaApprox1 n m s = temmeZOfT n m (asympTauApprox1 n m s) := by rfl
/-- Two-term `θ`-approximation `z(τ₀ + τ₁/(n-m) + τ₂/(n-m)^2)` (``). -/
def asympThetaApprox2 (n m : ℕ) (s : ℝ) : ℝ := temmeZOfT n m (asympTauApprox2 n m s)
theorem asympThetaApprox2_def (n m : ℕ) (s : ℝ) :
    asympThetaApprox2 n m s = temmeZOfT n m (asympTauApprox2 n m s) := by rfl

/-! ### Incomplete-beta derivative, exact inversion equation, and perturbation residual -/

private lemma one_div_beta_eq_mul_choose {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    1 / ProbabilityTheory.beta (m : ℝ) ((n : ℝ) - (m : ℝ) + 1) =
      ((n : ℝ) - (m : ℝ) + 1) * (n.choose (m - 1) : ℝ) := by
  have hbeta : ProbabilityTheory.beta (m : ℝ) ((n : ℝ) - (m : ℝ) + 1) =
      ((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [ProbabilityTheory.beta, show (m : ℝ) + ((n : ℝ) - (m : ℝ) + 1) = (n : ℝ) + 1 by ring,
      show (n : ℝ) - (m : ℝ) + 1 = ((n - m : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hmn],
      show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hcomb := Nat.add_choose_mul_factorial_mul_factorial (n - m + 1) (m - 1)
  rw [show n - m + 1 + (m - 1) = n by omega, Nat.factorial_succ (n - m)] at hcomb
  have h := congrArg (Nat.cast (R := ℝ)) hcomb; push_cast at h; rw [Nat.cast_sub hmn] at h
  rw [hbeta]; field_simp; linear_combination h.symm

/-- Exact derivative of `τ ↦ I_{τ / (1 + τ)}(m, n - m + 1)` on `(0, ∞)` (``). -/
theorem hasDerivAt_regularizedIncompleteBeta_tau {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt
      (fun t : ℝ ↦ TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (t / (1 + t)))
      (((n : ℝ) - (m : ℝ) + 1) * (n.choose (m - 1) : ℝ) * Real.exp (-chi n m τ) /
        (τ * (1 + τ))) τ := by
  have h1τ : 0 < 1 + τ := by linarith
  have hI := TauCeti.hasDerivAt_regularizedIncompleteBeta (b := (n : ℝ) - (m : ℝ) + 1)
    (Nat.cast_pos.mpr hm) (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
    (div_pos hτ h1τ) ((div_lt_one h1τ).mpr (by linarith))
  have hx : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) (1 / (1 + τ) ^ 2) τ :=
    (((hasDerivAt_id τ).fun_div ((hasDerivAt_const τ 1).fun_add (hasDerivAt_id τ))
      h1τ.ne')).congr_deriv (by simp only [id_eq]; field_simp; ring)
  refine (hI.comp τ hx).congr_deriv ?_
  have hexp : Real.exp (-chi n m τ) = τ ^ m / (1 + τ) ^ n := by
    rw [chi_def, show -((n : ℝ) * Real.log (τ + 1) - (m : ℝ) * Real.log τ) =
      (m : ℝ) * Real.log τ - (n : ℝ) * Real.log (τ + 1) by ring, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hτ,
      Real.exp_log (by linarith : 0 < τ + 1), add_comm 1 τ]
  rw [show 1 - τ / (1 + τ) = 1 / (1 + τ) by field_simp; ring,
    show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
    show (n : ℝ) - (m : ℝ) + 1 - 1 = ((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn]; ring,
    Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_one_div _ (ProbabilityTheory.beta _ _),
    one_div_beta_eq_mul_choose hm hmn, hexp,
    show τ ^ m = τ ^ (m - 1) * τ by rw [← pow_succ, Nat.sub_add_cancel hm],
    show (1 + τ) ^ n = (1 + τ) ^ (m - 1) * (1 + τ) ^ (n - m) * (1 + τ) by
      conv_lhs => rw [← show (m - 1) + (n - m) + 1 = n by omega, pow_add, pow_add, pow_one],
    div_pow, one_div, inv_pow]; field_simp

/-- Integral representation of `I_{(τ₀+ε)/(1+τ₀+ε)}(m, n-m+1) - I_{τ₀/(1+τ₀)}(m, n-m+1)`. -/
theorem regularizedIncompleteBeta_tau_sub_eq_integral {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {τ₀ eps : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 < τ₀ + eps) :
    TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1)
          ((τ₀ + eps) / (1 + (τ₀ + eps))) -
        TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ₀ / (1 + τ₀)) =
      ((n : ℝ) - (m : ℝ) + 1) * (n.choose (m - 1) : ℝ) *
        ∫ u in τ₀..(τ₀ + eps), Real.exp (-chi n m u) / (u * (1 + u)) := by
  have hu : ∀ u ∈ Set.uIcc τ₀ (τ₀ + eps), 0 < u := fun u h ↦ (lt_min hτ₀ hτ).trans_le h.1
  have hcont : ContinuousOn (fun u : ℝ ↦ ((n : ℝ) - (m : ℝ) + 1) * (n.choose (m - 1) : ℝ) *
      Real.exp (-chi n m u) / (u * (1 + u))) (Set.uIcc τ₀ (τ₀ + eps)) :=
    ContinuousOn.div (ContinuousOn.mul continuousOn_const
      ((continuousOn_chi n m).mono hu).neg.rexp)
      (continuousOn_id.mul (continuousOn_const.add continuousOn_id))
      fun u h ↦ by have := hu u h; positivity
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u h ↦ hasDerivAt_regularizedIncompleteBeta_tau hm hmn (hu u h))
      hcont.intervalIntegrable, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Exact inversion equation (``) and asymptotic expansion for `1 ≤ m < n`. -/
theorem exact_inversion_equation_tau {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let θ := invertStirlingSumS (n + 1) (m + 1) s
    let τ := tauParam n m θ
    0 < τ ∧ temmeZOfT n m τ = θ ∧
      TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ / (1 + τ)) +
          remainderR n m (temmeZOfT n m τ) = s ∧
      ∀ N : ℕ, ∃ σ > 0, Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ ∧
        s = TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ / (1 + τ)) +
          Real.exp (-chi n m τ) * (n.choose (m - 1) : ℝ) *
            ∑ k ∈ Finset.range N, tauG n m k τ / ((n : ℝ) - (m : ℝ)) ^ k +
          ((Complex.exp (-(chi n m τ : ℂ)) /
              (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) ^ N)) *
            ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ N t).re := by
  intro θ τ; have hθ := invertStirlingSumS_pos (n := n + 1) (m := m + 1) (by omega) (by omega) hs
  have hzτ : temmeZOfT n m τ = θ := by dsimp [τ]; rw [tauParam_def, temmeZOfT_temmeTOfZ hm hmn hθ]
  have hbase : TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ / (1 + τ)) +
      remainderR n m (temmeZOfT n m τ) = s := by
    rw [hzτ, ← (stirlingSumS_succ_and_T_succ_eq_incompleteBeta_add_remainderR hm hmn hθ).2.2.1,
      stirlingSumS_invertStirlingSumS (by omega) (by omega) hs]
  refine ⟨(tauParam_spec hm hmn hθ).1, hzτ, hbase, fun N ↦ ?_⟩
  obtain ⟨σ, hσ, hdom⟩ := exists_pos_closedBall_subset_temmeGDomain hm hmn hθ
  refine ⟨σ, hσ, hdom, ?_⟩
  have hexp := congrArg Complex.re (remainderR_eq_asymptoticExpansion N hm hmn hθ hσ hdom)
  simp only [Complex.ofReal_re, Complex.add_re] at hexp
  have hsum : (∑ k ∈ Finset.range N,
      temmeCoeffG n m θ k (saddlePointT0 n m : ℂ) / ((n : ℂ) - (m : ℂ)) ^ k).re =
      ∑ k ∈ Finset.range N, tauG n m k τ / ((n : ℝ) - (m : ℝ)) ^ k := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((n : ℂ) - (m : ℂ)) ^ k = ((((n : ℝ) - (m : ℝ)) ^ k : ℝ) : ℂ) by push_cast; rfl,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv, ← hzτ,
      tauG_def]
  rw [show Complex.exp (-(chi n m τ : ℂ)) * (n.choose (m - 1) : ℂ) =
      ((Real.exp (-chi n m τ) * (n.choose (m - 1) : ℝ) : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast],
    Complex.re_ofReal_mul, hsum] at hexp
  rw [hzτ] at hbase; linarith

/-- Logarithmic phase difference `t₀ log(u / τ₀) - (t₀ + 1) log((1 + u) / (1 + τ₀))`. -/
def perturbationPhaseDiff (t₀ τ₀ u : ℝ) : ℝ :=
  t₀ * Real.log (u / τ₀) - (t₀ + 1) * Real.log ((1 + u) / (1 + τ₀))
theorem perturbationPhaseDiff_def (t₀ τ₀ u : ℝ) : perturbationPhaseDiff t₀ τ₀ u =
    t₀ * Real.log (u / τ₀) - (t₀ + 1) * Real.log ((1 + u) / (1 + τ₀)) := by rfl
/-- Normalized perturbation residual (``) truncated to `S₀ + S₁ / ν`. -/
def perturbationResidual (t₀ τ₀ : ℝ) (S₀ S₁ : ℝ → ℝ) (ν eps : ℝ) : ℝ :=
  (ν + 1) * (∫ u in τ₀..(τ₀ + eps),
      Real.exp (ν * perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) +
    Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps)) * (S₀ (τ₀ + eps) + S₁ (τ₀ + eps) / ν)
theorem perturbationResidual_def (t₀ τ₀ : ℝ) (S₀ S₁ : ℝ → ℝ) (ν eps : ℝ) :
    perturbationResidual t₀ τ₀ S₀ S₁ ν eps =
      (ν + 1) * (∫ u in τ₀..(τ₀ + eps),
          Real.exp (ν * perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) +
        Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps)) *
          (S₀ (τ₀ + eps) + S₁ (τ₀ + eps) / ν) := by rfl

private lemma exp_nu_phaseDiff {n m : ℕ} (hmn : m < n) {τ₀ u : ℝ} (hτ₀ : 0 < τ₀) (hu : 0 < u) :
    Real.exp (((n : ℝ) - (m : ℝ)) * perturbationPhaseDiff (saddlePointT0 n m) τ₀ u) =
      Real.exp (-chi n m u) / Real.exp (-chi n m τ₀) := by
  have hnm : (n : ℝ) - (m : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hmn)).ne'
  rw [perturbationPhaseDiff_def, saddlePointT0_def, mul_sub, ← mul_assoc, ← mul_assoc,
    show ((n : ℝ) - (m : ℝ)) * ((m : ℝ) / ((n : ℝ) - (m : ℝ))) = (m : ℝ) by field_simp,
    show ((n : ℝ) - (m : ℝ)) * ((m : ℝ) / ((n : ℝ) - (m : ℝ)) + 1) = (n : ℝ) by field_simp; ring,
    Real.log_div hu.ne' hτ₀.ne', Real.log_div (by linarith) (by linarith),
    ← Real.exp_sub, chi_def, chi_def, add_comm u 1, add_comm τ₀ 1]; congr 1; ring

/-- Equivalence between `perturbationResidual` and the normalized truncated form of
`` for `1 ≤ m < n`, `0 < τ₀`, and `0 < τ`. -/
theorem perturbationResidual_eq_of_tau {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (S₀ S₁ : ℝ → ℝ) {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 < τ) :
    perturbationResidual (saddlePointT0 n m) τ₀ S₀ S₁ ((n : ℝ) - (m : ℝ)) (τ - τ₀) =
      ((TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ / (1 + τ)) -
          TauCeti.regularizedIncompleteBeta m ((n : ℝ) - (m : ℝ) + 1) (τ₀ / (1 + τ₀))) +
        Real.exp (-chi n m τ) * (n.choose (m - 1) : ℝ) *
          (S₀ τ + S₁ τ / ((n : ℝ) - (m : ℝ)))) /
      (Real.exp (-chi n m τ₀) * (n.choose (m - 1) : ℝ)) := by
  have hinc := regularizedIncompleteBeta_tau_sub_eq_integral (eps := τ - τ₀) hm hmn.le hτ₀
    (by simpa using hτ)
  simp only [add_sub_cancel] at hinc
  have hch : (n.choose (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hexp : Real.exp (-chi n m τ₀) ≠ 0 := Real.exp_ne_zero _
  have hint : (∫ u in τ₀..τ,
      Real.exp (((n : ℝ) - (m : ℝ)) * perturbationPhaseDiff (saddlePointT0 n m) τ₀ u) /
        (u * (1 + u))) = (Real.exp (-chi n m τ₀))⁻¹ *
      ∫ u in τ₀..τ, Real.exp (-chi n m u) / (u * (1 + u)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [exp_nu_phaseDiff hmn hτ₀ ((lt_min hτ₀ hτ).trans_le hu.1)]; ring
  rw [perturbationResidual_def, show τ₀ + (τ - τ₀) = τ by ring, hinc, hint,
    exp_nu_phaseDiff hmn hτ₀ hτ]; field_simp

/-! ### Perturbation bounds (`O(ν⁻¹)` and `O(ν⁻²)`) -/

private lemma perturbationPhaseDiff_taylor3 {t₀ τ₀ h : ℝ} (hτ₀ : 0 < τ₀) (hh : |h| ≤ τ₀ / 2) :
    |perturbationPhaseDiff t₀ τ₀ (τ₀ + h) - (((t₀ - τ₀) / (τ₀ * (1 + τ₀))) * h +
        (1 / 2) * (-(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / (τ₀ * (1 + τ₀)) ^ 2) * h ^ 2)| ≤
      2 * (|t₀| / τ₀ ^ 3 + |t₀ + 1| / (1 + τ₀) ^ 3) * |h| ^ 3 := by
  have log3 {y : ℝ} (hy : |y| ≤ 1 / 2) : |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ 2 * |y| ^ 3 := by
    have hb := Real.abs_log_sub_add_sum_range_le
      (by simpa [abs_neg] using hy.trans_lt (by norm_num) : |-y| < 1) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, show (-y) ^ (0 + 1) / (↑(0 : ℕ) + 1) +
      (-y) ^ (1 + 1) / (↑(1 : ℕ) + 1) + Real.log (1 - -y) =
      Real.log (1 + y) - (y - y ^ 2 / 2) by rw [sub_neg_eq_add]; push_cast; ring, abs_neg] at hb
    exact hb.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith : 1 / 2 ≤ 1 - |y|)).trans_eq (by ring))
  have h1τ₀ : 0 < 1 + τ₀ := by linarith
  have hb1 : |Real.log ((τ₀ + h) / τ₀) - (h / τ₀ - (h / τ₀) ^ 2 / 2)| ≤ 2 * |h / τ₀| ^ 3 := by
    simpa [show (τ₀ + h) / τ₀ = 1 + h / τ₀ by field_simp] using
      log3 (by rw [abs_div, abs_of_pos hτ₀, div_le_iff₀ hτ₀]; linarith)
  have hb2 : |Real.log ((1 + (τ₀ + h)) / (1 + τ₀)) -
      (h / (1 + τ₀) - (h / (1 + τ₀)) ^ 2 / 2)| ≤ 2 * |h / (1 + τ₀)| ^ 3 := by
    simpa [show (1 + (τ₀ + h)) / (1 + τ₀) = 1 + h / (1 + τ₀) by field_simp; ring] using
      log3 (by rw [abs_div, abs_of_pos h1τ₀, div_le_iff₀ h1τ₀]; linarith)
  set r₁ := Real.log ((τ₀ + h) / τ₀) - (h / τ₀ - (h / τ₀) ^ 2 / 2)
  set r₂ := Real.log ((1 + (τ₀ + h)) / (1 + τ₀)) - (h / (1 + τ₀) - (h / (1 + τ₀)) ^ 2 / 2)
  rw [perturbationPhaseDiff_def, show t₀ * Real.log ((τ₀ + h) / τ₀) -
      (t₀ + 1) * Real.log ((1 + (τ₀ + h)) / (1 + τ₀)) - (((t₀ - τ₀) / (τ₀ * (1 + τ₀))) * h +
        (1 / 2) * (-(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / (τ₀ * (1 + τ₀)) ^ 2) * h ^ 2) =
      t₀ * r₁ - (t₀ + 1) * r₂ by dsimp [r₁, r₂]; field_simp; ring]
  calc _ ≤ |t₀| * |r₁| + |t₀ + 1| * |r₂| := (abs_sub _ _).trans (by simp [abs_mul])
    _ ≤ |t₀| * (2 * |h / τ₀| ^ 3) + |t₀ + 1| * (2 * |h / (1 + τ₀)| ^ 3) := by gcongr
    _ = _ := by rw [abs_div, abs_div, abs_of_pos hτ₀, abs_of_pos h1τ₀, div_pow, div_pow]; ring

private lemma inv_quad_taylor2 {τ₀ h : ℝ} (hτ₀ : 0 < τ₀) (hh : |h| ≤ τ₀ / 2) :
    (τ₀ * (1 + τ₀)) / 4 ≤ (τ₀ + h) * (1 + (τ₀ + h)) ∧
    |((τ₀ + h) * (1 + (τ₀ + h)))⁻¹ - (τ₀ * (1 + τ₀))⁻¹ +
        ((1 + 2 * τ₀) / (τ₀ * (1 + τ₀)) ^ 2) * h| ≤
      ((|(1 + 2 * τ₀) ^ 2 - τ₀ * (1 + τ₀)| + |1 + 2 * τ₀| * (τ₀ / 2)) /
        ((τ₀ * (1 + τ₀)) ^ 2 * (τ₀ * (1 + τ₀) / 4))) * h ^ 2 := by
  set a₀ := τ₀ * (1 + τ₀); set D := (τ₀ + h) * (1 + (τ₀ + h)); have ha₀ : 0 < a₀ := by positivity
  have hD : a₀ / 4 ≤ D := (by dsimp [a₀]; ring : a₀ / 4 = (τ₀ / 2) * ((1 + τ₀) / 2)).trans_le
    (mul_le_mul (by linarith [(abs_le.mp hh).1]) (by linarith [(abs_le.mp hh).1])
      (by positivity) (by linarith [(abs_le.mp hh).1]))
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  refine ⟨hD, ?_⟩
  rw [show D⁻¹ - a₀⁻¹ + ((1 + 2 * τ₀) / a₀ ^ 2) * h =
      h ^ 2 * (((1 + 2 * τ₀) ^ 2 - a₀) + (1 + 2 * τ₀) * h) / (a₀ ^ 2 * D) by
    field_simp; dsimp [a₀, D]; ring, abs_div, abs_mul, abs_sq,
    abs_of_pos (mul_pos (sq_pos_of_pos ha₀) hDpos)]
  have hnum : h ^ 2 * |((1 + 2 * τ₀) ^ 2 - a₀) + (1 + 2 * τ₀) * h| ≤
      h ^ 2 * (|(1 + 2 * τ₀) ^ 2 - a₀| + |1 + 2 * τ₀| * (τ₀ / 2)) :=
    mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr)) (sq_nonneg _)
  exact (div_le_div₀ (by positivity) hnum (by positivity)
    (mul_le_mul_of_nonneg_left hD (sq_nonneg _))).trans_eq (by ring)

private lemma abs_exp_mul_le {ξ v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (ξ * v) ≤ Real.exp |ξ| := Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
  rw [abs_mul, abs_of_nonneg hv.1]; exact mul_le_of_le_one_right (abs_nonneg _) hv.2)
private lemma tendsto_abs_le_half {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) : ∀ᶠ ν : ℝ in atTop, |f ν| ≤ τ₀ / 2 :=
  hf.abs.eventually (eventually_le_nhds (by simpa using half_pos hτ₀))
private lemma isBigO_const_one (c : ℝ) : (fun _ : ℝ ↦ c) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_iff.mpr ⟨|c|, Eventually.of_forall fun _ ↦ by simp⟩
private lemma isBigO_inv_one : (fun ν : ℝ ↦ ν⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun ν hν ↦ by
    simpa [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ν)] using inv_le_one_of_one_le₀ hν⟩
private lemma isBigO_sq_inv_inv : (fun ν : ℝ ↦ ν⁻¹ ^ 2) =O[atTop] (fun ν : ℝ ↦ ν⁻¹) :=
  (isBigO_inv_one.mul (Asymptotics.isBigO_refl _ atTop)).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ one_mul _)
private lemma tendsto_eps_zero (τ₁ τ₂ : ℝ) :
    Tendsto (fun ν : ℝ ↦ τ₁ / ν + τ₂ / ν ^ 2) atTop (𝓝 0) := by
  simpa only [add_zero, id_eq] using ((tendsto_const_nhds (x := τ₁)).div_atTop tendsto_id).add
    ((tendsto_const_nhds (x := τ₂)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
private lemma eps_abs_le {τ₁ τ₂ ν : ℝ} (hν : 1 ≤ ν) :
    |τ₁ / ν + τ₂ / ν ^ 2| ≤ (|τ₁| + |τ₂|) * ν⁻¹ := by
  have hν0 : 0 < ν := by positivity
  rw [show τ₁ / ν + τ₂ / ν ^ 2 = (τ₁ + τ₂ * ν⁻¹) * ν⁻¹ by ring, abs_mul,
    abs_of_pos (inv_pos.mpr hν0)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl <| by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
    exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hν))) (by positivity)
private lemma quad_A_abs_le {a b c v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |a * v + 1 / 2 * b * c ^ 2 * v ^ 2| ≤ |a| + 1 / 2 * |b| * c ^ 2 := by
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hbc : 0 ≤ 1 / 2 * |b| * c ^ 2 := by positivity
  have h1 : |a * v| + |1 / 2 * b * c ^ 2 * v ^ 2| = |a| * v + 1 / 2 * |b| * c ^ 2 * v ^ 2 := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hv.1, abs_sq]
  exact (abs_add_le _ _).trans (h1.le.trans (by nlinarith [abs_nonneg a, hbc, hv.2]))
private lemma isBigO_mul_sub₂ {f g : ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ}
    (hf : (fun ν ↦ f ν - (f₀ + f₁ * ν⁻¹)) =O[atTop] fun ν ↦ ν⁻¹ ^ 2)
    (hg : (fun ν ↦ g ν - (g₀ + g₁ * ν⁻¹)) =O[atTop] fun ν ↦ ν⁻¹ ^ 2) :
    (fun ν ↦ f ν * g ν - (f₀ * g₀ + (f₁ * g₀ + f₀ * g₁) * ν⁻¹)) =O[atTop] fun ν ↦ ν⁻¹ ^ 2 :=
  (((hf.mul ((((hg.trans (isBigO_inv_one.pow 2)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by simp)).add ((isBigO_const_one g₀).add
      (isBigO_inv_one.const_mul_left g₁))).congr' (Eventually.of_forall fun _ ↦ by ring)
      EventuallyEq.rfl)).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).add
    ((((isBigO_const_one f₀).add (isBigO_inv_one.const_mul_left f₁)).mul hg).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)) |>.add
    (Asymptotics.isBigO_const_mul_self (f₁ * g₁) (fun ν : ℝ ↦ ν⁻¹ ^ 2) atTop)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma exp_phase_taylor2 {t₀ τ₀ τ₁ τ₂ : ℝ} (hτ₀ : 0 < τ₀) :
    let a₀ := τ₀ * (1 + τ₀); let ρ₀ := (t₀ - τ₀) / a₀
    let ρ' := -(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / a₀ ^ 2; let ξ := τ₁ * ρ₀
    let A : ℝ → ℝ := fun v ↦ τ₂ * ρ₀ * v + (1 / 2) * ρ' * τ₁ ^ 2 * v ^ 2
    ∃ C : ℝ, ∀ᶠ ν : ℝ in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + (τ₁ / ν + τ₂ / ν ^ 2) * v)) -
          Real.exp (ξ * v) * (1 + A v * ν⁻¹)| ≤ C * ν⁻¹ ^ 2 := by
  intro a₀ ρ₀ ρ' ξ A; set Cφ₃ := 2 * (|t₀| / τ₀ ^ 3 + |t₀ + 1| / (1 + τ₀) ^ 3)
  set Kφ := Cφ₃ * (|τ₁| + |τ₂|) ^ 3 + (1 / 2) * |ρ'| * (2 * |τ₁| * |τ₂| + τ₂ ^ 2)
  set KA := |τ₂ * ρ₀| + (1 / 2) * |ρ'| * τ₁ ^ 2
  refine ⟨Real.exp |ξ| * (Kφ + (KA + Kφ) ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_abs_le_half (tendsto_eps_zero τ₁ τ₂) hτ₀,
    ((tendsto_const_nhds (x := KA + Kφ)).div_atTop tendsto_id).eventually
      (eventually_le_nhds one_pos)] with ν hν1 hτν hKA v hv
  have hν0 : 0 < ν := by positivity
  set eps := τ₁ / ν + τ₂ / ν ^ 2
  have hhv : |eps * v| ≤ τ₀ / 2 := (abs_mul _ _).trans_le <| by
    rw [abs_of_nonneg hv.1]; exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hτν
  set δ := ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps * v) - (ξ * v + A v * ν⁻¹)
  have hδ_le : |δ| ≤ Kφ * ν⁻¹ ^ 2 := by
    rw [show δ = ν * (perturbationPhaseDiff t₀ τ₀ (τ₀ + eps * v) - (ρ₀ * (eps * v) +
        (1 / 2) * ρ' * (eps * v) ^ 2)) +
        (1 / 2) * ρ' * (2 * τ₁ * τ₂ + τ₂ ^ 2 * ν⁻¹) * v ^ 2 * ν⁻¹ ^ 2 by
      dsimp [δ, A, ξ, eps]; field_simp; ring]
    have hpow : |eps * v| ^ 3 ≤ ((|τ₁| + |τ₂|) * ν⁻¹) ^ 3 := by
      gcongr; rw [abs_mul, abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans (eps_abs_le hν1)
    have h1 : |ν * (perturbationPhaseDiff t₀ τ₀ (τ₀ + eps * v) - (ρ₀ * (eps * v) +
        (1 / 2) * ρ' * (eps * v) ^ 2))| ≤ Cφ₃ * (|τ₁| + |τ₂|) ^ 3 * ν⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_pos hν0]
      exact (mul_le_mul_of_nonneg_left ((perturbationPhaseDiff_taylor3 hτ₀ hhv).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))) hν0.le).trans_eq
        (by dsimp only [Cφ₃]; field_simp)
    have h2t : |2 * τ₁ * τ₂ + τ₂ ^ 2 * ν⁻¹| ≤ 2 * |τ₁| * |τ₂| + τ₂ ^ 2 := (abs_add_le _ _).trans
      (add_le_add (by simp [abs_mul]) (by rw [abs_mul, abs_sq, abs_of_pos (inv_pos.mpr hν0)]
                                          nlinarith [sq_nonneg τ₂, inv_le_one_of_one_le₀ hν1]))
    have h2 : |(1 / 2) * ρ' * (2 * τ₁ * τ₂ + τ₂ ^ 2 * ν⁻¹) * v ^ 2 * ν⁻¹ ^ 2| ≤
        (1 / 2) * |ρ'| * (2 * |τ₁| * |τ₂| + τ₂ ^ 2) * ν⁻¹ ^ 2 := by
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
      exact (by gcongr : _ ≤ (1 / 2) * |ρ'| * (2 * |τ₁| * |τ₂| + τ₂ ^ 2) * 1 * ν⁻¹ ^ 2).trans_eq
        (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [Kφ]; ring))
  have hδ' : |δ| ≤ Kφ * ν⁻¹ := hδ_le.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [inv_nonneg.mpr hν0.le, inv_le_one_of_one_le₀ hν1]) (by dsimp [Kφ]; positivity))
  set Δ := A v * ν⁻¹ + δ
  have hΔ : |Δ| ≤ (KA + Kφ) * ν⁻¹ := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (quad_A_abs_le hv) (by positivity)) hδ'
  rw [show ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps * v) = ξ * v + Δ by dsimp [Δ, δ]; ring,
    Real.exp_add, show Real.exp (ξ * v) * Real.exp Δ - Real.exp (ξ * v) * (1 + A v * ν⁻¹) =
      Real.exp (ξ * v) * ((Real.exp Δ - 1 - Δ) + δ) by dsimp [Δ]; ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsq : Δ ^ 2 ≤ (KA + Kφ) ^ 2 * ν⁻¹ ^ 2 := by
    rw [← sq_abs Δ]; exact (sq_le_sq' (by linarith [abs_nonneg Δ]) hΔ).trans_eq (by ring)
  exact (mul_le_mul (abs_exp_mul_le hv) ((abs_add_le _ _).trans (add_le_add
    (Real.abs_exp_sub_one_sub_id_le (hΔ.trans (by simpa [div_eq_mul_inv] using hKA))) le_rfl))
    (abs_nonneg _) (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hsq hδ_le) (Real.exp_pos _).le).trans_eq (by ring))

private lemma perturbation_integral_asymptotic {t₀ τ₀ τ₁ τ₂ : ℝ} (hτ₀ : 0 < τ₀) :
    let a₀ := τ₀ * (1 + τ₀); let ρ₀ := (t₀ - τ₀) / a₀
    let ρ' := -(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / a₀ ^ 2; let ξ := τ₁ * ρ₀
    let J₀ := (-Real.exp ξ * expNeg1 ξ) * a₀⁻¹
    let J₁ := (Real.exp ξ / a₀) *
      ((τ₂ * ρ₀ - (1 + 2 * τ₀) * τ₁ / a₀) * expNeg2 ξ - ρ' * τ₁ ^ 2 * expNeg3 ξ)
    let A₁ := τ₂ * ρ₀ + (1 / 2) * ρ' * τ₁ ^ 2
    (fun ν : ℝ ↦ (ν + 1) * (∫ u in τ₀..(τ₀ + (τ₁ / ν + τ₂ / ν ^ 2)),
        Real.exp (ν * perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) -
      (τ₁ * J₀ + ((τ₁ + τ₂) * J₀ + τ₁ * J₁) * ν⁻¹)) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) ∧
    (fun ν : ℝ ↦ Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + (τ₁ / ν + τ₂ / ν ^ 2))) -
      (Real.exp ξ + Real.exp ξ * A₁ * ν⁻¹)) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) := by
  intro a₀ ρ₀ ρ' ξ J₀ J₁ A₁; let eps : ℝ → ℝ := fun ν ↦ τ₁ / ν + τ₂ / ν ^ 2
  let A : ℝ → ℝ := fun v ↦ τ₂ * ρ₀ * v + (1 / 2) * ρ' * τ₁ ^ 2 * v ^ 2
  let M : ℝ → ℝ → ℝ := fun ν v ↦ Real.exp (ξ * v) * a₀⁻¹ + (Real.exp (ξ * v) * A v * a₀⁻¹ +
    Real.exp (ξ * v) * (-(1 + 2 * τ₀) * τ₁ * v / a₀ ^ 2)) * ν⁻¹
  obtain ⟨KE, hE⟩ := exp_phase_taylor2 (t₀ := t₀) (τ₁ := τ₁) (τ₂ := τ₂) hτ₀
  set CD₂ := (|(1 + 2 * τ₀) ^ 2 - a₀| + |1 + 2 * τ₀| * (τ₀ / 2)) / (a₀ ^ 2 * (a₀ / 4))
  set KD := CD₂ * (|τ₁| + |τ₂|) ^ 2 + |(1 + 2 * τ₀) * τ₂| / a₀ ^ 2
  set KA := |τ₂ * ρ₀| + (1 / 2) * |ρ'| * τ₁ ^ 2; set D₁ := |1 + 2 * τ₀| * |τ₁| / a₀ ^ 2
  set K := (Real.exp |ξ| + Real.exp |ξ| * KA) * KD + KE * (4 / a₀) + (Real.exp |ξ| * KA) * D₁
  have ha₀_ne : a₀ ≠ 0 := by positivity
  have hint : (fun ν : ℝ ↦ (∫ v in (0 : ℝ)..1,
      Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps ν * v)) /
        ((τ₀ + eps ν * v) * (1 + (τ₀ + eps ν * v)))) - (∫ v in (0 : ℝ)..1, M ν v))
      =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨max K 0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_abs_le_half (tendsto_eps_zero τ₁ τ₂) hτ₀, hE] with ν hν1 hε hEν
    have hν0 : 0 < ν := by positivity
    have hhv : ∀ v ∈ Set.Icc (0 : ℝ) 1, |eps ν * v| ≤ τ₀ / 2 := fun v hv ↦ (abs_mul _ _).trans_le
      (by rw [abs_of_nonneg hv.1]; exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hε)
    have hpos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < τ₀ + eps ν * v := fun v hv ↦ by
      linarith [(abs_le.mp (hhv v hv)).1]
    have hint_c : ContinuousOn (fun v : ℝ ↦ Real.exp (ν * perturbationPhaseDiff t₀ τ₀
        (τ₀ + eps ν * v)) / ((τ₀ + eps ν * v) * (1 + (τ₀ + eps ν * v)))) (Set.Icc 0 1) :=
      ContinuousOn.div (ContinuousOn.rexp (continuousOn_const.mul (ContinuousOn.sub
        (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun v hv ↦
          div_ne_zero (hpos v hv).ne' hτ₀.ne')) (continuousOn_const.mul (ContinuousOn.log
          (by fun_prop) fun v hv ↦ div_ne_zero (by linarith [hpos v hv]) (by linarith))))))
        (by fun_prop) fun v hv ↦ by have := hpos v hv; positivity
    rw [← intervalIntegral.integral_sub (hint_c.intervalIntegrable_of_Icc zero_le_one)
        ((by dsimp only [M, A]; fun_prop : Continuous (M ν)).continuousOn.intervalIntegrable_of_Icc
          zero_le_one), Real.norm_eq_abs (ν⁻¹ ^ 2), abs_of_nonneg (sq_nonneg ν⁻¹)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
      (C := max K 0 * ν⁻¹ ^ 2) fun v hv ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hv; have hv' : v ∈ Set.Icc 0 1 := ⟨hv.1.le, hv.2⟩
    set Dinv := ((τ₀ + eps ν * v) * (1 + (τ₀ + eps ν * v)))⁻¹
    set d₁ := -(1 + 2 * τ₀) * τ₁ * v / a₀ ^ 2; set rD := Dinv - (a₀⁻¹ + d₁ * ν⁻¹)
    set rE := Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps ν * v)) -
      Real.exp (ξ * v) * (1 + A v * ν⁻¹)
    obtain ⟨hD_lo, hq⟩ := inv_quad_taylor2 hτ₀ (hhv v hv')
    have hDpos : 0 < (τ₀ + eps ν * v) * (1 + (τ₀ + eps ν * v)) :=
      lt_of_lt_of_le (by positivity) hD_lo
    have hDinv : |Dinv| ≤ 4 / a₀ := (abs_of_pos (inv_pos.mpr hDpos)).symm ▸
      ((inv_le_inv₀ hDpos (by positivity)).mpr hD_lo).trans_eq (inv_div _ _)
    have he₀ : |Real.exp (ξ * v)| ≤ Real.exp |ξ| :=
      (abs_of_pos (Real.exp_pos _)).trans_le (abs_exp_mul_le hv')
    have he₁ : |Real.exp (ξ * v) * A v| ≤ Real.exp |ξ| * KA := (abs_mul _ _).trans_le
      (mul_le_mul he₀ (quad_A_abs_le hv') (abs_nonneg _) (Real.exp_pos _).le)
    have hd₁ : |d₁| ≤ D₁ := by
      dsimp [d₁, D₁]; simp only [abs_div, abs_sq, abs_mul, abs_neg, abs_of_nonneg hv'.1]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hv'.2) (sq_nonneg _)
    have hrD : |rD| ≤ KD * ν⁻¹ ^ 2 := by
      have hbd : |eps ν * v| ≤ (|τ₁| + |τ₂|) * ν⁻¹ := (abs_mul _ _).trans_le (by
        rw [abs_of_nonneg hv'.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hv'.2).trans (eps_abs_le hν1))
      have hq' : |Dinv - a₀⁻¹ + (1 + 2 * τ₀) / a₀ ^ 2 * (eps ν * v)| ≤
          CD₂ * (|τ₁| + |τ₂|) ^ 2 * ν⁻¹ ^ 2 := hq.trans ((mul_le_mul_of_nonneg_left
        ((sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq
          (mul_pow _ _ 2))) (by positivity)).trans_eq (by dsimp [CD₂]; ring))
      rw [show rD = (Dinv - a₀⁻¹ + ((1 + 2 * τ₀) / a₀ ^ 2) * (eps ν * v)) -
          ((1 + 2 * τ₀) * τ₂ * v / a₀ ^ 2) * ν⁻¹ ^ 2 by
        dsimp [rD, Dinv, d₁, eps]; field_simp [hDpos.ne', ha₀_ne]; ring]
      have hlin : |((1 + 2 * τ₀) * τ₂ * v / a₀ ^ 2) * ν⁻¹ ^ 2| ≤
          (|(1 + 2 * τ₀) * τ₂| / a₀ ^ 2) * ν⁻¹ ^ 2 := by
        rw [abs_mul, abs_div, abs_sq, abs_mul ((1 + 2 * τ₀) * τ₂) v, abs_of_nonneg hv'.1, abs_sq]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) hv'.2) (sq_nonneg _)) (sq_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add hq' hlin).trans_eq (by dsimp [KD]; ring))
    have he01 : |Real.exp (ξ * v) + (Real.exp (ξ * v) * A v) * ν⁻¹| ≤
        Real.exp |ξ| + Real.exp |ξ| * KA := (abs_add_le _ _).trans (add_le_add he₀ <| by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hν1)).trans he₁)
    rw [Real.norm_eq_abs, div_eq_mul_inv _ ((τ₀ + _) * _),
      show Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + eps ν * v)) * Dinv - M ν v =
        (Real.exp (ξ * v) + (Real.exp (ξ * v) * A v) * ν⁻¹) * rD + rE * Dinv +
          ((Real.exp (ξ * v) * A v) * d₁) * ν⁻¹ ^ 2 by dsimp [M, rE, rD]; ring]
    have hE' := hEν v hv'
    have hKE : 0 ≤ KE := nonneg_of_mul_nonneg_left ((abs_nonneg rE).trans hE') (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul _ rD, abs_mul rE, abs_mul (_ * d₁), abs_mul (_ * A v) d₁, abs_sq]
    exact (by gcongr : _ ≤ (Real.exp |ξ| + Real.exp |ξ| * KA) * (KD * ν⁻¹ ^ 2) +
        (KE * ν⁻¹ ^ 2) * (4 / a₀) + (Real.exp |ξ| * KA) * D₁ * ν⁻¹ ^ 2).trans
      ((le_of_eq (by dsimp [K]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (sq_nonneg _)))
  have hpoly : (fun ν : ℝ ↦ (ν + 1) * eps ν) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨2 * (|τ₁| + |τ₂|), (eventually_ge_atTop (1 : ℝ)).mono fun ν hν ↦ by
      have h0 : 0 < ν := zero_lt_one.trans_le hν
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < ν + 1)] using
        (mul_le_mul (by linarith : ν + 1 ≤ 2 * ν) (eps_abs_le hν) (abs_nonneg _)
          (by positivity)).trans_eq (by field_simp)⟩
  have hInt0 : (fun ν : ℝ ↦ (ν + 1) * (∫ u in τ₀..(τ₀ + eps ν),
        Real.exp (ν * perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) -
      ((ν + 1) * eps ν) * (∫ v in (0 : ℝ)..1, M ν v)) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) :=
    (hpoly.mul hint).congr' (Eventually.of_forall fun ν ↦ by
      have hcov := (intervalIntegral.smul_integral_comp_add_mul (fun u : ℝ ↦ Real.exp (ν *
        perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) (eps ν) τ₀ (a := 0) (b := 1)).symm
      simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at hcov; dsimp only; rw [hcov]; ring)
      (Eventually.of_forall fun _ ↦ one_mul _)
  have hM_int (ν : ℝ) : (∫ v in (0 : ℝ)..1, M ν v) = J₀ + J₁ * ν⁻¹ := by
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
      fun f hf ↦ hf.intervalIntegrable 0 1
    rw [show (fun v : ℝ ↦ M ν v) = fun v ↦ a₀⁻¹ * Real.exp (ξ * v) +
        (((τ₂ * ρ₀ * a₀⁻¹ - (1 + 2 * τ₀) * τ₁ / a₀ ^ 2) * ν⁻¹) * (v * Real.exp (ξ * v)) +
          (((1 / 2) * ρ' * τ₁ ^ 2 * a₀⁻¹ * ν⁻¹) * (v ^ 2 * Real.exp (ξ * v)))) by
      ext v; dsimp [M, A]; ring, intervalIntegral.integral_add (hi _ (by fun_prop))
      ((hi _ (by fun_prop)).add (hi _ (by fun_prop))),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul,
      intervalIntegral_id_mul_exp_mul, intervalIntegral_sq_mul_exp_mul]
    dsimp [J₀, J₁]; field_simp; ring
  have hrem : (fun ν : ℝ ↦ ((ν + 1) * eps ν) * (J₀ + J₁ * ν⁻¹) -
      (τ₁ * J₀ + ((τ₁ + τ₂) * J₀ + τ₁ * J₁) * ν⁻¹)) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) :=
    ((Asymptotics.isBigO_const_mul_self ((τ₁ + τ₂) * J₁ + τ₂ * J₀) _ atTop).add
      (((isBigO_inv_one.const_mul_left (τ₂ * J₁)).mul (Asymptotics.isBigO_refl _ atTop)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _))).congr'
      (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun ν hν ↦ by
        have hν0 := (zero_lt_one.trans_le hν).ne'; dsimp [eps]; field_simp; ring) EventuallyEq.rfl
  refine ⟨(hInt0.add hrem).congr' (Eventually.of_forall fun ν ↦ by
      dsimp only [eps]; rw [hM_int]; ring) EventuallyEq.rfl, Asymptotics.isBigO_iff.mpr ⟨KE, ?_⟩⟩
  filter_upwards [hE, eventually_ge_atTop (1 : ℝ)] with ν hEν _
  have h := hEν 1 ⟨zero_le_one, le_rfl⟩; rw [mul_one, mul_one] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ν⁻¹)]
  convert h using 2; dsimp [A, eps, A₁]; ring

/-- First-order perturbation cancellation (``–``):
`perturbationResidual t₀ τ₀ S₀ S₁ ν (τ₁ / ν) = O(ν⁻¹)` as `ν → ∞`. -/
theorem perturbationResidual_one_term_isBigO {t₀ τ₀ τ₁ : ℝ} {S₀ S₁ : ℝ → ℝ}
    (hτ₀ : 0 < τ₀) (hS₀ : DifferentiableAt ℝ S₀ τ₀) (hS₁ : ContinuousAt S₁ τ₀)
    (hc₁ : τ₁ / (τ₀ * (τ₀ + 1)) * expNeg1 (τ₁ * ((t₀ - τ₀) / (τ₀ * (1 + τ₀)))) = S₀ τ₀) :
    (fun ν : ℝ ↦ perturbationResidual t₀ τ₀ S₀ S₁ ν (τ₁ / ν)) =O[atTop] (fun ν ↦ ν⁻¹) := by
  set a₀ := τ₀ * (1 + τ₀); set ρ₀ := (t₀ - τ₀) / a₀; set ξ := τ₁ * ρ₀
  set ρ' := -(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / a₀ ^ 2
  obtain ⟨hInt2, hE2⟩ := perturbation_integral_asymptotic (t₀ := t₀) (τ₀ := τ₀) (τ₁ := τ₁)
    (τ₂ := 0) hτ₀
  set J₀ := (-Real.exp ξ * expNeg1 ξ) * a₀⁻¹
  set J₁ := (Real.exp ξ / a₀) *
    ((0 * ρ₀ - (1 + 2 * τ₀) * τ₁ / a₀) * expNeg2 ξ - ρ' * τ₁ ^ 2 * expNeg3 ξ)
  set A₁ := 0 * ρ₀ + (1 / 2) * ρ' * τ₁ ^ 2
  have hInt1 : (fun ν : ℝ ↦ (ν + 1) * (∫ u in τ₀..(τ₀ + τ₁ / ν),
        Real.exp (ν * perturbationPhaseDiff t₀ τ₀ u) / (u * (1 + u))) - τ₁ * J₀) =O[atTop]
      (fun ν ↦ ν⁻¹) := ((hInt2.trans isBigO_sq_inv_inv).add
    (Asymptotics.isBigO_const_mul_self ((τ₁ + 0) * J₀ + τ₁ * J₁) (fun ν : ℝ ↦ ν⁻¹) atTop)).congr'
    (Eventually.of_forall fun _ ↦ by
      dsimp only [J₁, ρ', ξ, ρ₀, a₀]; simp only [zero_div, add_zero]; ring) EventuallyEq.rfl
  have hE1 : (fun ν : ℝ ↦ Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + τ₁ / ν)) - Real.exp ξ)
      =O[atTop] (fun ν ↦ ν⁻¹) := ((hE2.trans isBigO_sq_inv_inv).add
    (Asymptotics.isBigO_const_mul_self (Real.exp ξ * A₁) (fun ν : ℝ ↦ ν⁻¹) atTop)).congr'
    (Eventually.of_forall fun _ ↦ by
      dsimp only [A₁, ρ', ξ, ρ₀, a₀]; simp only [zero_div, add_zero]; ring) EventuallyEq.rfl
  have ht_lim : Tendsto (fun ν : ℝ ↦ τ₀ + τ₁ / ν) atTop (𝓝 τ₀) := by
    simpa only [add_zero, id_eq] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := τ₁)).div_atTop tendsto_id)
  have hS_lim : (fun ν : ℝ ↦ S₀ (τ₀ + τ₁ / ν) + S₁ (τ₀ + τ₁ / ν) / ν - S₀ τ₀) =O[atTop]
      (fun ν ↦ ν⁻¹) :=
    (((hS₀.isBigO_sub.comp_tendsto ht_lim).trans (Asymptotics.isBigO_iff.mpr ⟨|τ₁|,
      Eventually.of_forall fun ν ↦ by simp [add_sub_cancel_left, div_eq_mul_inv]⟩)).add
      ((((hS₁.tendsto.comp ht_lim).isBigO_one ℝ).mul (Asymptotics.isBigO_refl _ atTop)).congr'
        (Eventually.of_forall fun ν ↦ (div_eq_mul_inv _ _).symm)
        (Eventually.of_forall fun _ ↦ one_mul _))).congr'
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]; ring) EventuallyEq.rfl
  have hS_bd : (fun ν : ℝ ↦ S₀ (τ₀ + τ₁ / ν) + S₁ (τ₀ + τ₁ / ν) / ν) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := ((hS_lim.trans isBigO_inv_one).add
    (isBigO_const_one (S₀ τ₀))).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hEnd : (fun ν : ℝ ↦ Real.exp (ν * perturbationPhaseDiff t₀ τ₀ (τ₀ + τ₁ / ν)) *
      (S₀ (τ₀ + τ₁ / ν) + S₁ (τ₀ + τ₁ / ν) / ν) - Real.exp ξ * S₀ τ₀) =O[atTop]
      (fun ν ↦ ν⁻¹) :=
    (((hE1.mul hS_bd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).add
      (hS_lim.const_mul_left (Real.exp ξ))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hcancel : τ₁ * J₀ + Real.exp ξ * S₀ τ₀ = 0 := by
    have hc1' : τ₁ / a₀ * expNeg1 ξ = S₀ τ₀ := by simpa [a₀, ξ, add_comm τ₀ 1] using hc₁
    dsimp [J₀]; rw [← hc1']; ring
  exact (hInt1.add hEnd).congr' (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [perturbationResidual_def]; linear_combination -hcancel) EventuallyEq.rfl

private lemma contDiffAt_two_taylor2 {S₀ : ℝ → ℝ} {τ₀ : ℝ} (hS₀ : ContDiffAt ℝ 2 S₀ τ₀) :
    (fun x : ℝ ↦ S₀ x - S₀ τ₀ - (x - τ₀) * deriv S₀ τ₀) =O[𝓝 τ₀] fun x ↦ (x - τ₀) ^ 2 := by
  obtain ⟨u, hu, hxU, hcont⟩ := hS₀.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (Set.mem_univ τ₀), Set.univ_inter] at hcont
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu τ₀ hxU
  have hB : τ₀ ∈ Metric.ball τ₀ r := Metric.mem_ball_self hr
  have hlo := (taylor_isLittleO (convex_ball τ₀ r) hB (hcont.mono hsub)).isBigO
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds τ₀ hr)] at hlo
  refine (hlo.add (Asymptotics.isBigO_const_mul_self (1 / 2 * iteratedDeriv 2 S₀ τ₀) _
    (𝓝 τ₀))).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, smul_eq_mul,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball hB, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Second-order perturbation cancellation (``–``):
`perturbationResidual t₀ τ₀ S₀ S₁ ν (τ₁ / ν + τ₂ / ν^2) = O(ν⁻²)` as `ν → ∞`. -/
theorem perturbationResidual_two_term_isBigO {t₀ τ₀ τ₁ τ₂ : ℝ} {S₀ S₁ : ℝ → ℝ}
    (hτ₀ : 0 < τ₀) (hS₀ : ContDiffAt ℝ 2 S₀ τ₀) (hS₁ : DifferentiableAt ℝ S₁ τ₀)
    (hc₁ : τ₁ / (τ₀ * (τ₀ + 1)) * expNeg1 (τ₁ * ((t₀ - τ₀) / (τ₀ * (1 + τ₀)))) = S₀ τ₀)
    (hc₂ : let a₀ := τ₀ * (1 + τ₀); let ξ := τ₁ * ((t₀ - τ₀) / a₀)
      let ρ' := -(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / a₀ ^ 2
      Real.exp (-ξ) * τ₂ = τ₁ * expNeg1 ξ + ((2 * τ₀ + 1) * τ₁ ^ 2 / a₀) * expNeg2 ξ +
        ρ' * τ₁ ^ 3 * expNeg3 ξ -
        a₀ * (S₁ τ₀ + τ₁ * deriv S₀ τ₀ + (1 / 2) * ρ' * τ₁ ^ 2 * S₀ τ₀)) :
    (fun ν : ℝ ↦ perturbationResidual t₀ τ₀ S₀ S₁ ν (τ₁ / ν + τ₂ / ν ^ 2)) =O[atTop]
      (fun ν ↦ ν⁻¹ ^ 2) := by
  set a₀ := τ₀ * (1 + τ₀); set ρ₀ := (t₀ - τ₀) / a₀
  set ρ' := -(t₀ * (1 + 2 * τ₀) - τ₀ ^ 2) / a₀ ^ 2; set ξ := τ₁ * ρ₀
  let eps : ℝ → ℝ := fun ν ↦ τ₁ / ν + τ₂ / ν ^ 2; set J₀ := (-Real.exp ξ * expNeg1 ξ) * a₀⁻¹
  set J₁ := (Real.exp ξ / a₀) *
    ((τ₂ * ρ₀ - (1 + 2 * τ₀) * τ₁ / a₀) * expNeg2 ξ - ρ' * τ₁ ^ 2 * expNeg3 ξ)
  set A₁ := τ₂ * ρ₀ + (1 / 2) * ρ' * τ₁ ^ 2
  obtain ⟨hInt1, hE2⟩ := perturbation_integral_asymptotic (t₀ := t₀) (τ₀ := τ₀) (τ₁ := τ₁)
    (τ₂ := τ₂) hτ₀
  have ht_lim : Tendsto (fun ν : ℝ ↦ τ₀ + eps ν) atTop (𝓝 τ₀) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_eps_zero τ₁ τ₂)
  have heps_O : eps =O[atTop] (fun ν ↦ ν⁻¹) := Asymptotics.isBigO_iff.mpr
    ⟨|τ₁| + |τ₂|, (eventually_ge_atTop (1 : ℝ)).mono fun ν hν ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith : 0 < ν))]
      exact eps_abs_le hν⟩
  have hS_lim : (fun ν : ℝ ↦ S₀ (τ₀ + eps ν) + S₁ (τ₀ + eps ν) / ν -
      (S₀ τ₀ + (S₁ τ₀ + τ₁ * deriv S₀ τ₀) * ν⁻¹)) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) := by
    have hS0_t := ((contDiffAt_two_taylor2 hS₀).comp_tendsto ht_lim).trans
      ((heps_O.pow 2).congr' (Eventually.of_forall fun _ ↦ by simp) EventuallyEq.rfl)
    simp only [Function.comp_def, add_sub_cancel_left] at hS0_t
    have hS0_rem : (fun ν : ℝ ↦ (eps ν - τ₁ * ν⁻¹) * deriv S₀ τ₀) =O[atTop]
        (fun ν ↦ ν⁻¹ ^ 2) := (Asymptotics.isBigO_const_mul_self (τ₂ * deriv S₀ τ₀) _
      atTop).congr' (Eventually.of_forall fun ν ↦ by dsimp [eps]; ring) EventuallyEq.rfl
    have hS1_2 : (fun ν : ℝ ↦ (S₁ (τ₀ + eps ν) - S₁ τ₀) * ν⁻¹) =O[atTop] (fun ν ↦ ν⁻¹ ^ 2) :=
      ((((hS₁.isBigO_sub.comp_tendsto ht_lim).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ by simp)).trans heps_O).mul
        (Asymptotics.isBigO_refl _ atTop)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    exact ((hS0_t.add hS0_rem).add hS1_2).congr'
      (Eventually.of_forall fun ν ↦ by dsimp [eps]; ring) EventuallyEq.rfl
  have ha₀_ne : a₀ ≠ 0 := by positivity
  have hc1' : τ₁ / a₀ * expNeg1 ξ = S₀ τ₀ := by simpa [a₀, ξ, add_comm τ₀ 1] using hc₁
  have hcancel0 : τ₁ * J₀ + Real.exp ξ * S₀ τ₀ = 0 := by dsimp [J₀]; rw [← hc1']; field_simp; ring
  have hcancel1 : ((τ₁ + τ₂) * J₀ + τ₁ * J₁) +
      Real.exp ξ * (S₁ τ₀ + τ₁ * deriv S₀ τ₀ + A₁ * S₀ τ₀) = 0 := by
    have hτ₂ : τ₂ * (1 + ξ * expNeg1 ξ) = τ₁ * expNeg1 ξ + ((2 * τ₀ + 1) * τ₁ ^ 2 / a₀) *
        expNeg2 ξ + ρ' * τ₁ ^ 3 * expNeg3 ξ -
        a₀ * (S₁ τ₀ + τ₁ * deriv S₀ τ₀ + 1 / 2 * ρ' * τ₁ ^ 2 * S₀ τ₀) := by
      rw [one_add_mul_expNeg1 ξ, mul_comm τ₂]; exact hc₂
    have hA1 : a₀ * (τ₂ * ρ₀ + 1 / 2 * ρ' * τ₁ ^ 2) * S₀ τ₀ =
        τ₂ * ξ * expNeg1 ξ + 1 / 2 * ρ' * τ₁ ^ 2 * a₀ * S₀ τ₀ := by
      rw [← hc1']; dsimp [ξ]; field_simp
    calc _ = (Real.exp ξ / a₀) * (-(τ₁ + τ₂) * expNeg1 ξ + (τ₂ * ξ - (2 * τ₀ + 1) * τ₁ ^ 2 / a₀) *
            expNeg2 ξ - ρ' * τ₁ ^ 3 * expNeg3 ξ + a₀ * (S₁ τ₀ + τ₁ * deriv S₀ τ₀ +
            (τ₂ * ρ₀ + 1 / 2 * ρ' * τ₁ ^ 2) * S₀ τ₀)) := by
          dsimp [J₀, J₁, A₁, ξ]; field_simp; ring
      _ = (Real.exp ξ / a₀) * 0 := congrArg _ (by
          linear_combination hA1 + τ₂ * neg_expNeg1_add_mul_expNeg2 ξ + hτ₂)
      _ = 0 := mul_zero _
  exact (hInt1.add (isBigO_mul_sub₂ hE2 hS_lim)).congr' (Eventually.of_forall fun ν ↦ by
    dsimp only; rw [perturbationResidual_def]; linear_combination -hcancel0 - hcancel1 * ν⁻¹)
    EventuallyEq.rfl

/-! ### Analyticity of `tauG` and instantiations on `tauG n m 0`, `tauG n m 1` -/

/-- Real analyticity of `τ ↦ tauG n m 0 τ` on `(0, ∞)` (including `τ₀ = t₀`) for `1 ≤ m < n`. -/
theorem analyticAt_tauG_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    AnalyticAt ℝ (tauG n m 0) τ₀ :=
  ((analyticAt_temmeGCoeffByTau_of_pos hm hmn hτ₀ 0).re_ofReal).congr
    (Eventually.mono (Ioi_mem_nhds hτ₀) fun _ h ↦ (tauG_zero_eq hm hmn h).symm)

/-- Real analyticity of `τ ↦ tauG n m 1 τ` on `(0, ∞)` (including `τ₀ = t₀`) for `1 ≤ m < n`. -/
theorem analyticAt_tauG_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    AnalyticAt ℝ (tauG n m 1) τ₀ := by
  set t₀ := saddlePointT0 n m
  refine (((analyticAt_const (v := -(1 + 2 * t₀))).mul
      (analyticAt_temmeGCoeffByTau_of_pos hm hmn hτ₀ 1).re_ofReal).sub
    ((analyticAt_const (v := t₀ * (t₀ + 1))).mul
      (analyticAt_temmeGCoeffByTau_of_pos hm hmn hτ₀ 2).re_ofReal)).congr ?_
  filter_upwards [Ioi_mem_nhds hτ₀] with τ hτ
  have hθ := temmeZOfT_pos hm hmn hτ; have hc1 := temmeGCoeffByTau_tauParam hm hmn hθ 1
  have hc2 := temmeGCoeffByTau_tauParam hm hmn hθ 2
  rw [tauParam_def, temmeTOfZ_temmeZOfT hm hmn hτ] at hc1 hc2
  simp only [Pi.sub_apply, Pi.mul_apply, tauG_def,
    (temmeCoeffG_at_saddlePointT0_zero_one_two hm hmn hθ).2.1, ← hc1, ← hc2, Complex.sub_re]
  rw [show -(1 + 2 * (t₀ : ℂ)) * temmeGCoeffByTau n m 1 (τ : ℂ) =
      ((-(1 + 2 * t₀) : ℝ) : ℂ) * temmeGCoeffByTau n m 1 (τ : ℂ) by push_cast; ring,
    show (t₀ : ℂ) * ((t₀ : ℂ) + 1) = ((t₀ * (t₀ + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- First-order `O(ν⁻¹)` residual cancellation for `S₀ = tauG n m 0`, `S₁ = tauG n m 1`. -/
theorem perturbationResidual_one_term_isBigO_tauG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ν : ℝ ↦ perturbationResidual (saddlePointT0 n m) (reducedTau0 n m s)
      (tauG n m 0) (tauG n m 1) ν (tau1Coeff n m s / ν)) =O[atTop] (fun ν ↦ ν⁻¹) := by
  have hτ₀ := reducedTau0_pos hm hmn.le hs
  exact perturbationResidual_one_term_isBigO hτ₀ (analyticAt_tauG_zero hm hmn hτ₀).differentiableAt
    (analyticAt_tauG_one hm hmn hτ₀).continuousAt
    (by simpa [invXi_def, invRho_def] using tau1Coeff_mul_expNeg1_invXi hm hmn hs)

/-- Second-order `O(ν⁻²)` residual cancellation for `S₀ = tauG n m 0`, `S₁ = tauG n m 1`. -/
theorem perturbationResidual_two_term_isBigO_tauG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ν : ℝ ↦ perturbationResidual (saddlePointT0 n m) (reducedTau0 n m s)
      (tauG n m 0) (tauG n m 1) ν (tau1Coeff n m s / ν + tau2Coeff n m s / ν ^ 2)) =O[atTop]
      (fun ν ↦ ν⁻¹ ^ 2) := by
  have hτ₀ := reducedTau0_pos hm hmn.le hs
  refine perturbationResidual_two_term_isBigO hτ₀ (analyticAt_tauG_zero hm hmn hτ₀).contDiffAt
    (analyticAt_tauG_one hm hmn hτ₀).differentiableAt
    (by simpa [invXi_def, invRho_def] using tau1Coeff_mul_expNeg1_invXi hm hmn hs) ?_
  have hτ₂ := congrArg (Real.exp (-invXi n m s) * ·) (tau2Coeff_def n m s); dsimp only at hτ₂
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hτ₂
  simpa [invXi_def, invRho_def, deriv_invRho n m hτ₀.ne' (by linarith),
    add_comm (reducedTau0 n m s) 1] using hτ₂

/-! ### Example 4.4 (``): Non-vacuity witness for `(n, m, s) = (99, 49, 1/2)` -/

/-- Non-vacuity and localization witness for Example 4.4 (``) with
`(n, m, s) = (99, 49, 1 / 2)`. -/
theorem example_99_49_nonvacuity :
    1 ≤ (49 : ℕ) ∧ (49 : ℕ) < 99 ∧ 2 ≤ (50 : ℕ) ∧ (50 : ℕ) ≤ 100 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ saddlePointT0 99 49 = 49 / 50 ∧
      24 / 49 < reducedBetaRootX 99 49 (1 / 2) ∧ reducedBetaRootX 99 49 (1 / 2) < 49 / 100 ∧
      24 / 25 < reducedTau0 99 49 (1 / 2) ∧ reducedTau0 99 49 (1 / 2) < betaMeanTau 99 49 ∧
      betaMeanTau 99 49 < saddlePointT0 99 49 ∧
      0 < newtonInitTheta 99 49 (1 / 2) ∧ newtonInitTheta 99 49 (1 / 2) < saddlePointZ0 99 49 ∧
      0 < (saddlePointT0 99 49 - reducedTau0 99 49 (1 / 2)) *
        (temmeF 99 49 (newtonInitTheta 99 49 (1 / 2)) (saddlePointT0 99 49 : ℂ)).re ∧
      38 < saddlePointZ0 99 49 ∧ saddlePointZ0 99 49 < 41 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht₀ : saddlePointT0 99 49 = 49 / 50 := by rw [saddlePointT0_def]; norm_num
  have hx_mem := reducedBetaRootX_mem_Ioo (n := 99) (m := 49) (by omega) (by omega) hs
  have hx_eq := regularizedIncompleteBeta_reducedBetaRootX (n := 99) (m := 49) (by omega)
    (by omega) hs
  have hmono := (TauCeti.strictMonoOn_regularizedIncompleteBeta (a := 49) (b := 51)
    (by norm_num) (by norm_num)).monotoneOn
  have hmode := ProbabilityTheory.regularizedIncompleteBeta_mode_lt_one_half (a := 49) (b := 51)
    (by norm_num) (by norm_num)
  have hmean := ProbabilityTheory.one_half_lt_regularizedIncompleteBeta_mean (a := 49) (b := 51)
    (by norm_num) (by norm_num)
  norm_num at hx_eq hmode hmean
  have hx_lo : 24 / 49 < reducedBetaRootX 99 49 (1 / 2) := by
    by_contra! h; linarith [hmono ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨by norm_num, by norm_num⟩ h]
  have hx_hi : reducedBetaRootX 99 49 (1 / 2) < 49 / 100 := by
    by_contra! h; linarith [hmono ⟨by norm_num, by norm_num⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ h]
  have hτ_lo : 24 / 25 < reducedTau0 99 49 (1 / 2) := by
    rw [reducedTau0_def, lt_div_iff₀ (sub_pos.mpr hx_mem.2)]; linarith
  have hτ_mean : reducedTau0 99 49 (1 / 2) < betaMeanTau 99 49 := by
    rw [reducedTau0_def, betaMeanTau_def, div_lt_iff₀ (sub_pos.mpr hx_mem.2)]; norm_num; linarith
  have hmean_t₀ : betaMeanTau 99 49 < saddlePointT0 99 49 := by rw [betaMeanTau_def, ht₀]; norm_num
  have hτ_pos := reducedTau0_pos (n := 99) (m := 49) (by omega) (by omega) hs
  have hτ_lt := hτ_mean.trans hmean_t₀
  have hθ_lt : newtonInitTheta 99 49 (1 / 2) < saddlePointZ0 99 49 := by
    rw [newtonInitTheta_def, ← temmeZOfT_saddlePointT0 (n := 99) (m := 49) (by omega) (by omega)]
    exact strictMonoOn_temmeZOfT (by omega) (by omega) hτ_pos
      (saddlePointT0_pos (by omega) (by omega)) hτ_lt
  have htel_bd (c : ℝ) (hc : 0 < c) :
      ∑ k ∈ Finset.range 99, 1 / (c + 1 + k) < Real.log ((c + (99 : ℕ)) / c) ∧
      Real.log ((c + (99 : ℕ)) / c) < ∑ k ∈ Finset.range 99, 1 / (c + k) := by
    have hb (k : ℕ) : 1 / (c + k + 1) < Real.log (c + ((k + 1 : ℕ) : ℝ)) - Real.log (c + k) ∧
        Real.log (c + ((k + 1 : ℕ) : ℝ)) - Real.log (c + k) < 1 / (c + k) := by
      have ha := add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg k); have ha1 := add_pos ha one_pos
      have h1 := Real.log_lt_sub_one_of_pos (div_pos ha1 ha)
        (by rw [ne_eq, div_eq_one_iff_eq ha.ne']; linarith)
      have h2 := Real.log_lt_sub_one_of_pos (div_pos ha ha1)
        (by rw [ne_eq, div_eq_one_iff_eq ha1.ne']; linarith)
      rw [← inv_div (c + k + 1) (c + k), Real.log_inv, inv_div] at h2
      rw [← Real.log_div (by positivity) ha.ne', show (c + ((k + 1 : ℕ) : ℝ)) / (c + k) =
        (c + k + 1) / (c + k) by push_cast; ring]
      have he : (c + k) / (c + k + 1) - 1 = -(1 / (c + k + 1)) ∧
          (c + k + 1) / (c + k) - 1 = 1 / (c + k) := ⟨by field_simp; ring, by field_simp; ring⟩
      exact ⟨by linarith, by linarith⟩
    have hne : (Finset.range 99).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [← show ∑ k ∈ Finset.range 99, (Real.log (c + ((k + 1 : ℕ) : ℝ)) - Real.log (c + k)) =
        Real.log ((c + (99 : ℕ)) / c) by
      rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.log (c + k)) 99,
        Real.log_div (by positivity) hc.ne']; simp]
    exact ⟨Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ by
        simpa [add_comm (1 : ℝ) k, add_assoc] using (hb k).1,
      Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ (hb k).2⟩
  have hz_lo : 38 < saddlePointZ0 99 49 := by
    have hsum := (htel_bd 38 (by norm_num)).1
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 38) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hlog_lt : Real.log ((38 + (99 : ℕ)) / 38) < 49 / 38 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by norm_num at hexp ⊢; linarith)
    have hd : deriv (phi 99 49) 38 < 0 := by rw [deriv_phi_eq_sum 99 49 (by norm_num)]; linarith
    by_contra! hle; rcases eq_or_lt_of_le hle with h | h
    · rw [← h, deriv_phi_saddlePointZ0 (by omega) (by omega)] at hd; exact lt_irrefl 0 hd
    · linarith [deriv_phi_pos_of_gt (by omega) (by omega) h]
  have hz_hi : saddlePointZ0 99 49 < 41 := by
    have hsum : Real.log ((42 + (99 : ℕ)) / 42) <
        ∑ k ∈ Finset.range 99, 1 / ((41 : ℝ) + 1 + k) := by
      simpa [show (41 : ℝ) + 1 = 42 by norm_num] using (htel_bd 42 (by norm_num)).2
    have hexp := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 49 / 82) (by norm_num) (by decide : 0 < 5)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hlog_gt : 49 / 41 < Real.log ((42 + (99 : ℕ)) / 42) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by
        rw [show (49 / 41 : ℝ) = (2 : ℕ) * (49 / 82) by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_pos (49 / 82)])
    have hd : 0 < deriv (phi 99 49) 41 := by rw [deriv_phi_eq_sum 99 49 (by norm_num)]; linarith
    by_contra! hle; rcases eq_or_lt_of_le hle with h | h
    · rw [h, deriv_phi_saddlePointZ0 (by omega) (by omega)] at hd; exact lt_irrefl 0 hd
    · linarith [deriv_phi_neg_of_lt (by omega) (by omega) (by norm_num) h]
  exact ⟨by omega, by omega, by omega, by omega, hs, ht₀, hx_lo, hx_hi, hτ_lo, hτ_mean,
    hmean_t₀, temmeZOfT_pos (by omega) (by omega) hτ_pos, hθ_lt,
    zero_lt_sub_mul_temmeF_saddlePointT0 (n := 99) (m := 49) (by omega) (by omega) hs hτ_lt.ne,
    hz_lo, hz_hi⟩

end Papers.arxiv_2111_11221
