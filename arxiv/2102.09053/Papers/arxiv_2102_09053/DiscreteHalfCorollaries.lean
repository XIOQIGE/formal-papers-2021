module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.DiscreteHalf

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Specializations of `Theorem 2` (`θ ∈ (0, 1 / 2]`)

Formalizes the automatic grid-reachability regime (`θ ∈ (2 / 5, 1 / 2]`), the independent
variables specialization (`S_n = 1`), and the polynomial-sparsity regime (`π_n = p_n^{-γ}`)
for `Theorem 2` (`thm:discrete_0.5`) of X. Jessie Jeng (`arXiv:2102.09053v1`).

## Main declarations

* `Papers.arxiv_2102_09053.discreteHalf_upper_bound_of_gt_two_fifths`: automatic grid
  reachability for `θ ∈ (2 / 5, 1 / 2]` without a separate `hgrid` hypothesis.
* `Papers.arxiv_2102_09053.discreteHalf_upper_bound_indep`: independent variables (`S_n = 1`,
  `ρ̄_S = 1 / p_n`) specialization (`Proportion.tex` lines 272–275).
* `Papers.arxiv_2102_09053.discreteHalf_upper_bound_poly`: polynomial-sparsity corollary
  `π_n = p_n^{-γ}` for `0 < γ < min 1 (5 * θ / 2)`.

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`, lines 253–276).

## Formalization Notes

* For `θ ∈ (0, 2 / 5]`, literal `thm:discrete_0.5` omits the grid-reachability condition
  (`γ < 5 * θ / 2` for `π_n = p_n^{-γ}`); see `README.md#formalization-notes` and
  `DiscreteErrata.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

private lemma discreteHalfBound_le_const_rpow {p : ℕ} (hp : 1 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {θ α : ℝ} (_hα : 0 ≤ α) :
    discreteHalfBound S θ α ≤ discreteHalfConst α * (Real.log p) ^ ((θ + 1 / 2) / 2) := by
  have hx0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have hcell : ∀ i j, |S i j| ≤ 1 := fun i j ↦ by
    simpa [hdiag i, hdiag j] using abs_corr_le_one_of_posSemidef hS i j
      (by rw [hdiag i]; norm_num) (by rw [hdiag j]; norm_num)
  have hρ_le : meanAbsCorr S ≤ 1 := by
    rw [meanAbsCorr_def]; exact div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hcell i j).trans_eq (by simp [sq])) (sq_nonneg _)
  rw [discreteHalfBound_def, sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left ((rpow_le_rpow (mul_nonneg (meanAbsCorr_nonneg _)
    (rpow_nonneg hx0 _)) ((mul_le_mul_of_nonneg_right hρ_le (rpow_nonneg hx0 _)).trans_eq
    (one_mul _)) (by norm_num)).trans_eq (by rw [← rpow_mul hx0]; congr 1; ring))
    (discreteHalfConst_nonneg α)

/-- Automatic grid-reachability upper bound when `θ ∈ (2 / 5, 1 / 2]` under `0 < π_n < 1`. -/
theorem discreteHalf_upper_bound_of_gt_two_fifths {θ α : ℝ}
    (hθ : θ ∈ Set.Ioc (2 / 5 : ℝ) (1 / 2)) (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {I₁ : ∀ n, Finset (Fin (p n))} {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ℕ → ℝ}
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hS : ∀ n, (S n).PosSemidef)
    (hdiag : ∀ n i, S n i i = 1)
    (hZ : ∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) (S n)) (P n))
    (hπ_pos : ∀ n, 0 < signalProp (p n) (I₁ n)) (hπ_lt : ∀ n, signalProp (p n) (I₁ n) < 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hA : Tendsto A atTop atTop)
    (hcond : ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr (S n) *
      (Real.log (p n)) ^ (θ + 1 / 2))) ∧ Tendsto (fun n ↦ A n - stdGaussianSurvInv
      ((signalProp (p n) (I₁ n) ^ (1 / θ)) / ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) *
      (Real.log (p n)) ^ ((θ + 1 / 2) / (2 * θ))))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt
      (meanAbsCorr (S n) * (Real.log (p n)) ^ (θ + 1 / 2)) ≤ signalProp (p n) (I₁ n))) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) <
      discretePiHat (fun i ↦ Z n ω i) (thetaBoundingFun θ) (discreteHalfBound (S n) θ α)})
      atTop (𝓝 1) :=
  discreteHalf_upper_bound_jointNormal ⟨by linarith [hθ.1], hθ.2⟩ hα0 hα1 hS hdiag hZ hπ_pos
    hπ_lt hπ_tend hA (discreteGrid_reachability_of_gt_two_fifths hθ.1
      (Eventually.of_forall fun n ↦ discreteHalfBound_nonneg (S n) θ α)
      (discreteHalfConst_pos hα0).le
      ((tendsto_p_atTop_of_signalProp_tendsto (Eventually.of_forall fun n ↦
        ⟨hπ_pos n, hπ_lt n⟩) hπ_tend).eventually (eventually_ge_atTop 2) |>.mono fun n hn ↦
        discreteHalfBound_le_const_rpow (by omega) (hS n) (hdiag n) hα0.le)
      (Eventually.of_forall fun n ↦ ⟨hπ_pos n, hπ_lt n⟩) hπ_tend) hcond

/-- Independent-variables specialization (`Proportion.tex` lines 272–275): when `S_n = 1`
(`ρ̄_S = 1 / p_n`), condition `cond:theta_05` degenerates to
`A_n - Φ̄⁻¹(π_n^{1/θ} p_n^{1/(2θ)} / (log p_n)^{(θ+1/2)/(2θ)}) → ∞`. -/
theorem discreteHalf_upper_bound_indep {θ α : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {I₁ : ∀ n, Finset (Fin (p n))} {A : ℕ → ℝ}
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hZ : ∀ n, HasLaw (Z n) (multivariateGaussian (signalMean (I₁ n) (A n)) 1) (P n))
    (hπ_pos : ∀ n, 0 < signalProp (p n) (I₁ n)) (hπ_lt : ∀ n, signalProp (p n) (I₁ n) < 1)
    (hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hA : Tendsto A atTop atTop)
    (hgrid : Tendsto (fun n ↦ discreteHalfBound (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) θ α *
      (stdGaussianSurv (Nat.floor (Real.sqrt (5 * Real.log (p n))))) ^ θ /
        signalProp (p n) (I₁ n)) atTop (𝓝 0)) (hcond :
    ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt ((p n : ℝ)⁻¹ * (Real.log (p n)) ^
      (θ + 1 / 2))) ∧ Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^
      (1 / θ) * (p n : ℝ) ^ (1 / (2 * θ))) / (Real.log (p n)) ^
      ((θ + 1 / 2) / (2 * θ)))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt ((p n : ℝ)⁻¹ *
      (Real.log (p n)) ^ (θ + 1 / 2)) ≤ signalProp (p n) (I₁ n))) : ∀ ε > 0, Tendsto (fun n ↦
    (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
      (thetaBoundingFun θ) (discreteHalfBound (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) θ α)})
      atTop (𝓝 1) := by
  have hρ_one : ∀ n, meanAbsCorr (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) = (p n : ℝ)⁻¹ := fun n ↦ by
    have h0 := hπ_pos n
    have hp : 0 < p n := Nat.pos_of_ne_zero fun hp0 ↦ by simp [signalProp_def, hp0] at h0
    have hpR : (0 : ℝ) < p n := Nat.cast_pos.mpr hp
    rw [meanAbsCorr_def]
    have hsum : (∑ i : Fin (p n), ∑ j : Fin (p n),
        |(1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) i j|) = (p n : ℝ) := by
      simp [Matrix.one_apply, apply_ite abs]
    rw [hsum, sq]; field_simp [hpR.ne']
  refine discreteHalf_upper_bound_jointNormal hθ hα0 hα1 (fun _ ↦ Matrix.PosSemidef.one)
    (fun _ i ↦ Matrix.one_apply_eq i) hZ hπ_pos hπ_lt hπ_tend hA hgrid ?_
  have hconv : ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr
      (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) * (Real.log (p n)) ^ (θ + 1 / 2))) ∧
      Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^ (1 / θ)) /
      ((meanAbsCorr (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) ^ (1 / (2 * θ)) *
      (Real.log (p n)) ^ ((θ + 1 / 2) / (2 * θ))))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt
      (meanAbsCorr (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ) * (Real.log (p n)) ^ (θ + 1 / 2)) ≤
      signalProp (p n) (I₁ n)) := by
    rcases hcond with ⟨h1, h2⟩ | h
    · refine Or.inl ⟨by simpa only [hρ_one] using h1, h2.congr fun n ↦ ?_⟩
      congr 2; rw [hρ_one n, Real.inv_rpow (Nat.cast_nonneg _)]
      simp_rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
    · exact Or.inr (by simpa only [hρ_one] using h)
  exact hconv

/-- Polynomial-sparsity corollary of `discreteHalf_upper_bound` for `π_n = p_n^{-γ}` with
`0 < γ < min 1 (5 * θ / 2)` (covering all `γ ∈ (0, 1)` when `θ ∈ [2 / 5, 1 / 2]`). -/
theorem discreteHalf_upper_bound_poly {θ α γ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hγ0 : 0 < γ) (hγ_lt : γ < min 1 (5 * θ / 2)) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {I₁ : ∀ n, Finset (Fin (p n))} {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ℕ → ℝ}
    {Z W : ∀ n, Ω n → EuclideanSpace ℝ (Fin (p n))} (hp2 : ∀ n, 2 ≤ p n)
    (hp_tend : Tendsto p atTop atTop) (hpi_eq : ∀ n, signalProp (p n) (I₁ n) = (p n : ℝ) ^ (-γ))
    (hS : ∀ n, (S n).PosSemidef) (hdiag : ∀ n i, S n i i = 1) (hW : ∀ n, HasLaw (W n)
      (multivariateGaussian 0 (S n)) (P n)) (hmatch : ∀ n, (P n).map (fun ω
      (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ Z n ω j.1) = (P n).map (fun ω
      (j : ((I₁ n)ᶜ : Finset (Fin (p n)))) ↦ W n ω j.1)) (hsig : ∀ n, ∀ j ∈ I₁ n, HasLaw (fun ω ↦
      Z n ω j) (gaussianReal (A n) 1) (P n)) (hA : Tendsto A atTop atTop) (hcond :
    ((∀ᶠ n in atTop, signalProp (p n) (I₁ n) < Real.sqrt (meanAbsCorr (S n) * (Real.log (p n)) ^
      (θ + 1 / 2))) ∧ Tendsto (fun n ↦ A n - stdGaussianSurvInv ((signalProp (p n) (I₁ n) ^
      (1 / θ)) / ((meanAbsCorr (S n)) ^ (1 / (2 * θ)) * (Real.log (p n)) ^
      ((θ + 1 / 2) / (2 * θ))))) atTop atTop) ∨ (∀ᶠ n in atTop, Real.sqrt (meanAbsCorr (S n) *
      (Real.log (p n)) ^ (θ + 1 / 2)) ≤ signalProp (p n) (I₁ n))) : ∀ ε > 0, Tendsto (fun n ↦
    (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) < discretePiHat (fun i ↦ Z n ω i)
      (thetaBoundingFun θ) (discreteHalfBound (S n) θ α)}) atTop (𝓝 1) := by
  have hπ_pos (n) : 0 < signalProp (p n) (I₁ n) := hpi_eq n ▸ rpow_pos_of_pos
    (by exact_mod_cast Nat.zero_lt_two.trans_le (hp2 n)) _
  have hπ_lt (n) : signalProp (p n) (I₁ n) < 1 := by
    have hp1 : (1 : ℝ) < p n := by exact_mod_cast Nat.one_lt_two.trans_le (hp2 n)
    rw [hpi_eq n]; exact (rpow_lt_rpow_of_exponent_lt hp1 (by linarith)).trans_eq (rpow_zero _)
  have hp_real : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_tend
  have hπ_tend : Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hγ0).comp hp_real).congr fun n ↦ (hpi_eq n).symm
  have hx_tend := tendsto_log_atTop.comp hp_real
  let η := 5 * θ / 2 - γ; have hη : 0 < η := sub_pos.mpr (lt_min_iff.mp hγ_lt).2
  have hgrid : Tendsto (fun n ↦ discreteHalfBound (S n) θ α * (stdGaussianSurv (Nat.floor
      √(5 * log (p n)))) ^ θ / signalProp (p n) (I₁ n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg
      (discreteHalfBound_nonneg _ _ _) (rpow_nonneg (stdGaussianSurv_nonneg _) _))
      (hπ_pos n).le) ?_ (by simpa [mul_assoc] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        ((θ + 1 / 2) / 2) (η / 2) (by linarith)).comp hx_tend).const_mul (discreteHalfConst α))
    filter_upwards [hx_tend.eventually (eventually_ge_atTop (max 1 (4 * θ ^ 2 * 5 / η ^ 2)))]
      with n hxn
    let lx := log (p n); have hx1 : 1 ≤ lx := (le_max_left _ _).trans hxn
    have hx0 : 0 ≤ lx := zero_le_one.trans hx1
    have hc_le := discreteHalfBound_le_const_rpow (le_trans (by decide) (hp2 n)) (hS n) (hdiag n)
      hα0.le (θ := θ)
    let N := Nat.floor √(5 * lx); have hs : √(5 * lx) ^ 2 = 5 * lx := sq_sqrt (by linarith)
    have hN_sq : 5 * lx - 2 * √(5 * lx) ≤ (N : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_sqrt.mpr (by linarith)))
        (Nat.sub_one_lt_floor √(5 * lx)).le 2; nlinarith
    have hrpow_surv : (stdGaussianSurv (N : ℝ)) ^ θ ≤
        Real.exp (-(5 * θ / 2) * lx + θ * Real.sqrt (5 * lx)) :=
      (rpow_le_rpow (stdGaussianSurv_nonneg _) ((stdGaussianSurv_le_half_exp (Nat.cast_nonneg N)
        ).trans ((by nlinarith [exp_pos (-(N : ℝ) ^ 2 / 2)] : (1 / 2 : ℝ) * exp (-(N : ℝ) ^ 2 / 2)
        ≤ exp (-(N : ℝ) ^ 2 / 2)).trans (exp_le_exp.mpr (by linarith :
        -(N : ℝ) ^ 2 / 2 ≤ -(5 / 2) * lx + Real.sqrt (5 * lx))))) hθ.1.le).trans_eq
        (by rw [← exp_mul]; congr 1; ring)
    have hpi_exp : (signalProp (p n) (I₁ n))⁻¹ = exp (γ * lx) := by
      rw [hpi_eq n, rpow_def_of_pos (by exact_mod_cast Nat.zero_lt_two.trans_le (hp2 n)),
        ← exp_neg]; congr 1; ring
    have hsqrt_eta : θ * √(5 * lx) ≤ (η / 2) * lx := by
      have h4 : 4 * θ ^ 2 * 5 * lx ≤ lx * η ^ 2 * lx := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos hη)).mp ((le_max_right _ _).trans hxn)) hx0
      have hsq : (2 * θ * √(5 * lx)) ^ 2 ≤ (η * lx) ^ 2 := by rw [mul_pow, hs, mul_pow]; nlinarith
      linarith [le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hη.le hx0) hsq]
    have hexp_comb : exp (-(5 * θ / 2) * lx + θ * √(5 * lx)) * exp (γ * lx) ≤
        exp (-(η / 2) * lx) := by rw [← exp_add, exp_le_exp]; dsimp [η] at hsqrt_eta ⊢; linarith
    rw [div_eq_mul_inv, hpi_exp]; exact (((mul_le_mul_of_nonneg_right (mul_le_mul hc_le hrpow_surv
      (rpow_nonneg (stdGaussianSurv_nonneg _) _) (mul_nonneg (discreteHalfConst_nonneg α)
        (rpow_nonneg hx0 _))) (exp_pos (γ * lx)).le).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg (discreteHalfConst_nonneg α)
        (rpow_nonneg hx0 ((θ + 1 / 2) / 2))))).trans_eq (by dsimp [lx]; ring_nf)
  exact discreteHalf_upper_bound hθ hα0 hα1 hS hdiag hW hmatch hsig hπ_pos hπ_lt hπ_tend hA
    hgrid hcond

end Papers.arxiv_2102_09053
