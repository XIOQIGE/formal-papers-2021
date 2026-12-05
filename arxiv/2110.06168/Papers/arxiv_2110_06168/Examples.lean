module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2110_06168.Gegenbauer
public import Papers.arxiv_2110_06168.Hessenberg

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Concrete TV-ARMA Examples, DAB-AR(2;2), and Time-Varying Persistence

Formalizes Sections 3.4, 4.2, 5.3, and 9 (Gegenbauer bridge, logistic/two-regime, periodic,
modular periodic, exponential AR(1), DAB-AR(2;2) solutions, second-moment structure, and
time-varying persistence) of Karanasos, Paraskevopoulos, Magdalinos, and Canepa
(`arXiv:2110.06168v1`).

## Main declarations (in `Papers.arxiv_2110_06168`)

- **Section 3.4**: `det_gegenbauerPrincipalMatrix_eq_principalDet`,
  `det_gegenbauerSecondFundMatrix_eq_fundamentalSol`, `gegenbauerCoeff_eq_principalDet_sub`.
- **Section 4.2**: `logisticTransition`, `logisticArCoeff`, `principalDet_arOne_twoRegime`,
  `tendsto_principalDet_twoRegime_atBot_iff`, `tendsto_principalDet_twoRegime_atTop_iff`,
  `principalDet_arOne_periodic_step`, `tendsto_principalDet_periodic_atBot_iff`,
  `abs_prod_lt_one_of_forall_abs_lt_one`, `periodic_arOne_non_necessity_witness`.
- **Section 5.3**: `periodicModCoeff`, `principalDet_arOne_periodicMod`,
  `summable_sq_principalDet_periodicMod_iff`, `tsum_sq_principalDet_periodicMod`, `expArCoeff`,
  `principalDet_expAr_mid`, `principalDet_expAr_mid_alt`, `principalDet_expAr_nonpos_eq_one`,
  `summable_sq_principalDet_expAr_iff`, `tsum_sq_principalDet_expAr`.
- **Section 9**: `dabAr2Coeff`, `tridiagPhi`, `principalMatrix_dabAr2_postBreak`,
  `principalMatrix_dabAr2_acrossBreak`, `dabAr2_explicit_rep`, `ar2_stationarity_triangle`,
  `stationary_ar2_variance_and_lag1_cov`, `dabAr2_variance`, `dabAr2_variance_oneBreak`,
  `dabAr2_variance_zeroBreak`, `dabAr2_secondOrderPersistence`,
  `stationary_ar2_firstOrderPersistence`.

## Source correspondence & errata (`arXiv:2110.06168v1`)

`TimeVarying_Sept21.tex` (Sections 3.4, 4.2, 5.3, 9), with
counterexamples for Example 3 line 537 (`twoRegime_exponent_counterexample`), Example 5 lines
752–753 (`periodicMod_missing_square_counterexample`), Example 6 lines 776/778/785
(`expAr_mid_exponent_counterexample`, `expAr_nonpos_factor_counterexample`), and Section 9 lines
1502 & 1533–1534 (`dabAr2_explicit_rep_counterexample`, `dabAr2_variance_counterexample`).
-/

@[expose] public section
namespace Papers.arxiv_2110_06168
open scoped BigOperators Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Gegenbauer Hessenbergians and `principalMatrix` Bridge -/
section GegenbauerBridge

/-- Entrywise identification of `gegenbauerPrincipalMatrix d phi j` with `principalMatrix`. -/
theorem gegenbauerPrincipalMatrix_eq_submatrix_principalMatrix (d phi : ℝ) (j : ℕ) :
    gegenbauerPrincipalMatrix d phi j =
      (principalMatrix 2 (gegenbauerArCoeff d phi) (j : ℤ) 1).submatrix
        (finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega))
        (finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega)) := by
  ext i l; rw [gegenbauerPrincipalMatrix_def, Matrix.of_apply, Matrix.submatrix_apply,
    principalMatrix_apply]
  change _ = if l.1 = i.1 + 1 then -1 else if l.1 ≤ i.1 ∧ i.1 - l.1 + 1 ≤ 2 then
    gegenbauerArCoeff d phi (i.1 - l.1 + 1) (1 + 1 + i.1) else 0
  split_ifs <;> first | rfl | (exfalso; omega) |
    exact congrArg₂ (gegenbauerArCoeff d phi) (by omega) (by push_cast; ring)
/-- Determinant equality `(gegenbauerPrincipalMatrix d phi j).det = principalDet ... j 1`. -/
theorem det_gegenbauerPrincipalMatrix_eq_principalDet (d phi : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (gegenbauerPrincipalMatrix d phi j).det = principalDet 2 (gegenbauerArCoeff d phi) (j : ℤ) 1 :=
  by rw [gegenbauerPrincipalMatrix_eq_submatrix_principalMatrix, Matrix.det_submatrix_equiv_self,
    principalDet_eq_det_of_le _ _ (by omega)]
/-- Entrywise identification of `gegenbauerSubMatrix d phi j` with `principalMatrix`. -/
theorem gegenbauerSubMatrix_eq_submatrix_principalMatrix (d phi : ℝ) (j : ℕ) :
    gegenbauerSubMatrix d phi j =
      (principalMatrix 2 (gegenbauerArCoeff d phi) (j : ℤ) 2).submatrix
        (finCongr (show j - 2 = ((j : ℤ) - 2).toNat by omega))
        (finCongr (show j - 2 = ((j : ℤ) - 2).toNat by omega)) := by
  ext i l; rw [gegenbauerSubMatrix_def, Matrix.of_apply, Matrix.submatrix_apply,
    principalMatrix_apply]
  change _ = if l.1 = i.1 + 1 then -1 else if l.1 ≤ i.1 ∧ i.1 - l.1 + 1 ≤ 2 then
    gegenbauerArCoeff d phi (i.1 - l.1 + 1) (2 + 1 + i.1) else 0
  split_ifs <;> first | rfl | (exfalso; omega) |
    exact congrArg₂ (gegenbauerArCoeff d phi) (by omega) (by push_cast; ring)
/-- Determinant equality `(gegenbauerSubMatrix d phi j).det = principalDet ... j 2`. -/
theorem det_gegenbauerSubMatrix_eq_principalDet (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    (gegenbauerSubMatrix d phi j).det = principalDet 2 (gegenbauerArCoeff d phi) (j : ℤ) 2 := by
  rw [gegenbauerSubMatrix_eq_submatrix_principalMatrix, Matrix.det_submatrix_equiv_self,
    principalDet_eq_det_of_le _ _ (by omega)]
/-- Entrywise identification of `gegenbauerSecondFundMatrix` with `fundamentalMatrix`. -/
theorem gegenbauerSecondFundMatrix_eq_submatrix_fundamentalMatrix (d phi : ℝ) (j : ℕ) :
    gegenbauerSecondFundMatrix d phi j =
      (fundamentalMatrix 2 (gegenbauerArCoeff d phi) 2 (j : ℤ) 1).submatrix
        (finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega))
        (finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega)) := by
  ext i l; rw [gegenbauerSecondFundMatrix_def, Matrix.of_apply, Matrix.submatrix_apply,
    fundamentalMatrix_apply]
  have hi : ((finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega) i : Fin _) : ℕ) = i.1 := rfl
  have hl : ((finCongr (show j - 1 = ((j : ℤ) - 1).toNat by omega) l : Fin _) : ℕ) = l.1 := rfl
  rw [hi, hl]; by_cases hl0 : l.1 = 0
  · simp only [hl0, ↓reduceIte]; by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, add_zero, Nat.cast_zero, le_refl]
      rw [show (1 : ℤ) + 1 = 2 by norm_num, gegenbauerArCoeff_two_at_two]; simp
    · simp only [hi0, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun _ ↦ False.elim (hi0 (by omega))).symm
  · simp only [hl0, ↓reduceIte]; simpa only [Matrix.submatrix_apply] using
      congrFun (congrFun (gegenbauerPrincipalMatrix_eq_submatrix_principalMatrix d phi j) i) l
/-- Determinant equality `(gegenbauerSecondFundMatrix d phi j).det = fundamentalSol ... 2 j 1`. -/
theorem det_gegenbauerSecondFundMatrix_eq_fundamentalSol (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    (gegenbauerSecondFundMatrix d phi j).det =
      fundamentalSol 2 (gegenbauerArCoeff d phi) 2 (j : ℤ) 1 := by
  rw [gegenbauerSecondFundMatrix_eq_submatrix_fundamentalMatrix, Matrix.det_submatrix_equiv_self,
    det_fundamentalMatrix_eq_fundamentalSol _ (by omega) (by omega)]
/-- Unified Hessenberg form of the Gegenbauer coefficient formula for `j ≥ 2`. -/
theorem gegenbauerCoeff_eq_principalDet_add_fundamentalSol (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerCoeff d phi j = principalDet 2 (gegenbauerArCoeff d phi) (j : ℤ) 1 * (2 * phi * d) +
      fundamentalSol 2 (gegenbauerArCoeff d phi) 2 (j : ℤ) 1 := by
  rw [gegenbauerCoeff_eq_principal_det_add_second d phi hj,
    det_gegenbauerPrincipalMatrix_eq_principalDet d phi (by omega),
    det_gegenbauerSecondFundMatrix_eq_fundamentalSol d phi hj]
/-- Two-principal-determinant Hessenberg form of the Gegenbauer coefficient formula (`j ≥ 2`). -/
theorem gegenbauerCoeff_eq_principalDet_sub (d phi : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    gegenbauerCoeff d phi j = principalDet 2 (gegenbauerArCoeff d phi) (j : ℤ) 1 * (2 * phi * d) -
      d * principalDet 2 (gegenbauerArCoeff d phi) (j : ℤ) 2 := by
  rw [gegenbauerCoeff_eq_principal_det_sub d phi hj,
    det_gegenbauerPrincipalMatrix_eq_principalDet d phi (by omega),
    det_gegenbauerSubMatrix_eq_principalDet d phi hj]

end GegenbauerBridge

/-! ### 2. Logistic Smooth Transition and Two-Regime AR(1) -/
section LogisticSmoothTransition
/-- First-order logistic transition function $F(t; \gamma, \tau) = (1 + e^{\gamma(t - \tau)})^{-1}$.
-/
noncomputable def logisticTransition (γ : ℝ) (τ t : ℤ) : ℝ :=
  (1 + Real.exp (γ * ((t : ℝ) - (τ : ℝ))))⁻¹
/-- Definitional expansion of `logisticTransition`. -/
theorem logisticTransition_def (γ : ℝ) (τ t : ℤ) :
    logisticTransition γ τ t = (1 + Real.exp (γ * ((t : ℝ) - (τ : ℝ))))⁻¹ := rfl
/-- Strict positivity of `logisticTransition`. -/
theorem logisticTransition_pos (γ : ℝ) (τ t : ℤ) : 0 < logisticTransition γ τ t :=
  inv_pos.mpr (by linarith [Real.exp_pos (γ * ((t : ℝ) - (τ : ℝ)))])
/-- Strict upper bound `logisticTransition < 1`. -/
theorem logisticTransition_lt_one (γ : ℝ) (τ t : ℤ) : logisticTransition γ τ t < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (γ * ((t : ℝ) - (τ : ℝ)))])
/-- The strict logistic function never attains `0`. -/
theorem logisticTransition_ne_zero (γ : ℝ) (τ t : ℤ) : logisticTransition γ τ t ≠ 0 :=
  (logisticTransition_pos γ τ t).ne'
/-- The strict logistic function never attains `1`. -/
theorem logisticTransition_ne_one (γ : ℝ) (τ t : ℤ) : logisticTransition γ τ t ≠ 1 :=
  (logisticTransition_lt_one γ τ t).ne
@[simp, grind =]
theorem logisticTransition_self (γ : ℝ) (τ : ℤ) : logisticTransition γ τ τ = 1 / 2 := by
  rw [logisticTransition_def]; norm_num
/-- For `γ > 0` and `t > τ`, `logisticTransition γ τ t < 1 / 2`. -/
theorem logisticTransition_lt_half_of_gt {γ : ℝ} (hγ : 0 < γ) {τ t : ℤ} (ht : τ < t) :
    logisticTransition γ τ t < 1 / 2 := by
  rw [logisticTransition_def, one_div]; refine inv_strictAnti₀ (by norm_num) ?_
  linarith [Real.one_lt_exp_iff.mpr (mul_pos hγ (sub_pos.mpr (Int.cast_lt.mpr ht)))]
/-- For `γ > 0` and `t < τ`, `1 / 2 < logisticTransition γ τ t`. -/
theorem logisticTransition_gt_half_of_lt {γ : ℝ} (hγ : 0 < γ) {τ t : ℤ} (ht : t < τ) :
    1 / 2 < logisticTransition γ τ t := by
  rw [logisticTransition_def, one_div]
  refine inv_strictAnti₀ (by linarith [Real.exp_pos (γ * ((t : ℝ) - (τ : ℝ)))]) ?_
  linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hγ (sub_neg.mpr (Int.cast_lt.mpr ht)))]
/-- For `γ > 0`, `t ↦ logisticTransition γ τ t` is strictly decreasing. -/
theorem logisticTransition_strictAnti {γ : ℝ} (hγ : 0 < γ) (τ : ℤ) :
    StrictAnti (logisticTransition γ τ) := fun t₁ t₂ hlt ↦ by
  rw [logisticTransition_def, logisticTransition_def]
  refine inv_strictAnti₀ (by linarith [Real.exp_pos (γ * ((t₁ : ℝ) - (τ : ℝ)))]) ?_
  linarith [Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (Int.cast_lt.mpr hlt) (τ : ℝ)) hγ)]
/-- Logistic smooth transition AR(1) coefficient
$\phi(t) = \phi_1 F(t; \gamma, \tau) + (1 - F(t; \gamma, \tau)) \phi_2$. -/
noncomputable def logisticArCoeff (φ₁ φ₂ γ : ℝ) (τ t : ℤ) : ℝ :=
  φ₁ * logisticTransition γ τ t + (1 - logisticTransition γ τ t) * φ₂
/-- Definitional expansion of `logisticArCoeff`. -/
theorem logisticArCoeff_def (φ₁ φ₂ γ : ℝ) (τ t : ℤ) : logisticArCoeff φ₁ φ₂ γ τ t =
    φ₁ * logisticTransition γ τ t + (1 - logisticTransition γ τ t) * φ₂ := rfl
private lemma prod_Icc_split {α : Type*} [CommMonoid α] (f : ℤ → α) {a b c : ℤ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∏ r ∈ Finset.Icc a c, f r) =
      (∏ r ∈ Finset.Icc a b, f r) * ∏ r ∈ Finset.Icc (b + 1) c, f r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
  congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
private lemma abs_lt_one_of_tendsto_pow_zero {a : ℝ}
    (h : Tendsto (fun k : ℕ ↦ a ^ k) atTop (nhds 0)) : |a| < 1 := by
  by_contra hge
  obtain ⟨k, hk⟩ := ((by simpa only [abs_zero, abs_pow] using h.abs :
    Tendsto (fun k : ℕ ↦ |a| ^ k) atTop (nhds 0)).eventually (gt_mem_nhds zero_lt_one)).exists
  exact not_le_of_gt hk (one_le_pow₀ (not_lt.mp hge))
private lemma sq_lt_one_iff_abs_lt_one {a : ℝ} : a ^ 2 < 1 ↔ |a| < 1 :=
  ⟨fun h ↦ by nlinarith [sq_abs a, abs_nonneg a], fun h ↦ by
    have := pow_lt_pow_left₀ h (abs_nonneg a) (by norm_num : 2 ≠ 0); rwa [sq_abs, one_pow] at this⟩
private lemma summable_nonneg_pow_mul_iff {r c : ℝ} (hr : 0 ≤ r) (hc : c ≠ 0) :
    Summable (fun m : ℕ ↦ r ^ m * c) ↔ r < 1 := by
  refine ⟨fun hsum ↦ ?_, fun hlt ↦ (summable_geometric_of_lt_one hr hlt).mul_right c⟩
  have hpow : Summable (fun m : ℕ ↦ r ^ m) :=
    (hsum.mul_right c⁻¹).congr fun m ↦ by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  simpa [abs_of_nonneg hr] using abs_lt_one_of_tendsto_pow_zero hpow.tendsto_atTop_zero
/-- Exact AR(1) principal determinant for a two-regime clamped coefficient (`t₁ < t₂`,
`s ≤ t₁`, `t₂ ≤ t`). -/
theorem principalDet_arOne_twoRegime {φ : ℤ → ℝ} {φ₁ φ₂ : ℝ} {t₁ t₂ : ℤ} (ht12 : t₁ < t₂)
    (h1 : ∀ r, r ≤ t₁ → φ r = φ₁) (h2 : ∀ r, t₂ ≤ r → φ r = φ₂) {s t : ℤ}
    (hs : s ≤ t₁) (ht : t₂ ≤ t) :
    principalDet 1 (fun _ ↦ φ) t s =
      φ₁ ^ (t₁ - s).toNat * (∏ r ∈ Finset.Icc (t₁ + 1) (t₂ - 1), φ r) *
        φ₂ ^ (t - t₂ + 1).toNat := by
  rw [principalDet_arOne _ (by omega),
    prod_Icc_split φ (a := s + 1) (b := t₁) (c := t) (by omega) (by omega),
    prod_Icc_split φ (a := t₁ + 1) (b := t₂ - 1) (c := t) (by omega) (by omega),
    show t₂ - 1 + 1 = t₂ by ring, ← mul_assoc,
    Finset.prod_congr rfl fun r hr ↦ h1 r (Finset.mem_Icc.mp hr).2, Finset.prod_const,
    Int.card_Icc, Finset.prod_congr rfl fun r hr ↦ h2 r (Finset.mem_Icc.mp hr).1,
    Finset.prod_const, Int.card_Icc]
  congr 2 <;> congr 1 <;> omega
/-- Backward asymptotic stability criterion for a two-regime AR(1) coefficient (`t ≥ t₂`). -/
theorem tendsto_principalDet_twoRegime_atBot_iff {φ : ℤ → ℝ} {φ₁ φ₂ : ℝ} {t₁ t₂ t : ℤ}
    (ht12 : t₁ < t₂) (ht : t₂ ≤ t) (h1 : ∀ r, r ≤ t₁ → φ r = φ₁) (h2 : ∀ r, t₂ ≤ r → φ r = φ₂)
    (hmid : (∏ r ∈ Finset.Icc (t₁ + 1) (t₂ - 1), φ r) ≠ 0) (hφ₂ : φ₂ ≠ 0) :
    Tendsto (fun s ↦ principalDet 1 (fun _ ↦ φ) t s) atBot (nhds 0) ↔ |φ₁| < 1 := by
  set c : ℝ := (∏ r ∈ Finset.Icc (t₁ + 1) (t₂ - 1), φ r) * φ₂ ^ (t - t₂ + 1).toNat
  have hc : c ≠ 0 := mul_ne_zero hmid (pow_ne_zero _ hφ₂)
  constructor
  · intro hlim
    have hcomp : Tendsto (fun k : ℕ ↦ φ₁ ^ k * c) atTop (nhds 0) :=
      (hlim.comp (show Tendsto (fun k : ℕ ↦ t₁ - (k : ℤ)) atTop atBot from tendsto_atBot.mpr
        fun b ↦ eventually_atTop.mpr ⟨(t₁ - b).toNat, fun k hk ↦ by omega⟩)).congr fun k ↦ by
          simp only [Function.comp_apply]
          rw [principalDet_arOne_twoRegime ht12 h1 h2 (by omega) ht, mul_assoc]; congr 2; omega
    have hdiv := hcomp.div_const c; rw [zero_div] at hdiv
    exact abs_lt_one_of_tendsto_pow_zero (hdiv.congr fun k ↦ mul_div_cancel_right₀ _ hc)
  · intro hφ₁
    have hpow : Tendsto (fun s : ℤ ↦ φ₁ ^ (t₁ - s).toNat * c) atBot (nhds 0) := by
      simpa only [zero_mul, Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        hφ₁).comp (tendsto_atTop.mpr fun N ↦
          eventually_atBot.mpr ⟨t₁ - (N : ℤ), fun s hs ↦ by omega⟩)).mul_const c
    exact hpow.congr' (by
      filter_upwards [eventually_le_atBot t₁] with s hs
      rw [principalDet_arOne_twoRegime ht12 h1 h2 hs ht, mul_assoc])
/-- Forward asymptotic stability criterion for a two-regime AR(1) coefficient (`s ≤ t₁`). -/
theorem tendsto_principalDet_twoRegime_atTop_iff {φ : ℤ → ℝ} {φ₁ φ₂ : ℝ} {t₁ t₂ s : ℤ}
    (ht12 : t₁ < t₂) (hs : s ≤ t₁) (h1 : ∀ r, r ≤ t₁ → φ r = φ₁) (h2 : ∀ r, t₂ ≤ r → φ r = φ₂)
    (hmid : (∏ r ∈ Finset.Icc (t₁ + 1) (t₂ - 1), φ r) ≠ 0) (hφ₁ : φ₁ ≠ 0) :
    Tendsto (fun t ↦ principalDet 1 (fun _ ↦ φ) t s) atTop (nhds 0) ↔ |φ₂| < 1 := by
  set c : ℝ := φ₁ ^ (t₁ - s).toNat * ∏ r ∈ Finset.Icc (t₁ + 1) (t₂ - 1), φ r
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hφ₁) hmid
  constructor
  · intro hlim
    have hcomp : Tendsto (fun k : ℕ ↦ c * φ₂ ^ (k + 1)) atTop (nhds 0) :=
      (hlim.comp (show Tendsto (fun k : ℕ ↦ t₂ + (k : ℤ)) atTop atTop from tendsto_atTop.mpr
        fun b ↦ eventually_atTop.mpr ⟨(b - t₂).toNat, fun k hk ↦ by omega⟩)).congr fun k ↦ by
          simp only [Function.comp_apply]
          rw [principalDet_arOne_twoRegime ht12 h1 h2 hs (by omega)]; congr 2; omega
    have hdiv := hcomp.const_mul c⁻¹; rw [mul_zero] at hdiv
    exact abs_lt_one_of_tendsto_pow_zero ((tendsto_add_atTop_iff_nat 1).mp
      (hdiv.congr fun k ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]))
  · intro hφ₂
    have hpow : Tendsto (fun t : ℤ ↦ c * φ₂ ^ (t - t₂ + 1).toNat) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        hφ₂).comp (tendsto_atTop.mpr fun N ↦
          eventually_atTop.mpr ⟨t₂ + (N : ℤ), fun t ht ↦ by omega⟩)).const_mul c
    exact hpow.congr' (by
      filter_upwards [eventually_ge_atTop t₂] with t ht
      rw [principalDet_arOne_twoRegime ht12 h1 h2 hs ht])
/-- Counterexample showing exponent `(t₁ - s + 1)` fails (`1 / 3 ≠ 1 / 6`). -/
theorem twoRegime_exponent_counterexample :
    let φ : ℤ → ℝ := fun r ↦ if r ≤ 0 then (1 / 2 : ℝ) else if 2 ≤ r then (1 / 3 : ℝ) else 1
    (∀ r, r ≤ 0 → φ r = 1 / 2) ∧ (∀ r, 2 ≤ r → φ r = 1 / 3) ∧
      principalDet 1 (fun _ ↦ φ) 2 0 = 1 / 3 ∧ principalDet 1 (fun _ ↦ φ) 2 0 ≠
        (1 / 2 : ℝ) ^ ((0 : ℤ) - 0 + 1).toNat *
          (∏ r ∈ Finset.Icc ((0 : ℤ) + 1) ((2 : ℤ) - 1), φ r) *
          (1 / 3 : ℝ) ^ ((2 : ℤ) - 2 + 1).toNat := by
  intro φ
  have h1 : ∀ r, r ≤ 0 → φ r = 1 / 2 := fun r hr ↦ by simp [φ, hr]
  have h2 : ∀ r, 2 ≤ r → φ r = 1 / 3 := fun r hr ↦ by
    have : ¬ r ≤ 0 := by omega
    simp [φ, this, hr]
  have hdet : principalDet 1 (fun _ ↦ φ) 2 0 = 1 / 3 := by
    rw [principalDet_arOne_twoRegime (by omega : (0 : ℤ) < 2) h1 h2 le_rfl le_rfl]; norm_num [φ]
  exact ⟨h1, h2, hdet, by rw [hdet]; norm_num [φ]⟩
end LogisticSmoothTransition

/-! ### 3. Periodic AR(1; ℓ) -/
section PeriodicArOne
private lemma prod_Icc_periodic_step {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) (a : ℤ) :
    (∏ r ∈ Finset.Icc (a + 2) (a + 1 + (ℓ : ℤ)), φ r) =
      ∏ r ∈ Finset.Icc (a + 1) (a + (ℓ : ℤ)), φ r := by
  have hL : Finset.Icc (a + 2) (a + 1 + (ℓ : ℤ)) =
      insert (a + 1 + (ℓ : ℤ)) (Finset.Icc (a + 2) (a + (ℓ : ℤ))) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hR : Finset.Icc (a + 1) (a + (ℓ : ℤ)) =
      insert (a + 1) (Finset.Icc (a + 2) (a + (ℓ : ℤ))) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hL, hR, Finset.prod_insert (by simp), Finset.prod_insert (by simp), hper (a + 1)]
private lemma prod_Icc_periodic {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) (a : ℤ) :
    (∏ r ∈ Finset.Icc (a + 1) (a + (ℓ : ℤ)), φ r) = ∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, prod_Icc_periodic_step hℓ hper n, ih]
  | pred n ih =>
    rw [← ih, ← prod_Icc_periodic_step hℓ hper (-(n : ℤ) - 1)]; congr 2 <;> ring
/-- Exact multi-period principal determinant for periodic AR(`1; ℓ`) (`ℓ ≥ 1`). -/
theorem principalDet_arOne_periodic_step {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) (t : ℤ) (k : ℕ) :
    principalDet 1 (fun _ ↦ φ) t (t - (k : ℤ) * (ℓ : ℤ)) =
      (∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [principalDet_arOne _ (by nlinarith),
      prod_Icc_split φ (b := t - (k : ℤ) * (ℓ : ℤ)) (by push_cast; nlinarith) (by nlinarith),
      show t - (k : ℤ) * (ℓ : ℤ) = (t - ((k + 1 : ℕ) : ℤ) * (ℓ : ℤ)) + (ℓ : ℤ) by push_cast; ring,
      prod_Icc_periodic hℓ hper _,
      show (t - ((k + 1 : ℕ) : ℤ) * (ℓ : ℤ)) + (ℓ : ℤ) = t - (k : ℤ) * (ℓ : ℤ) by push_cast; ring,
      ← principalDet_arOne (fun _ ↦ φ) (by nlinarith), ih, pow_succ']
private lemma principalDet_arOne_periodic_ediv {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) {t s : ℤ} (hs : s ≤ t) :
    principalDet 1 (fun _ ↦ φ) t s =
      (∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r) ^ ((t - s) / (ℓ : ℤ)).toNat *
        principalDet 1 (fun _ ↦ φ) t (t - (t - s) % (ℓ : ℤ)) := by
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by positivity
  set q : ℕ := ((t - s) / (ℓ : ℤ)).toNat; set rem : ℤ := (t - s) % (ℓ : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg (t - s) hℓpos.ne'
  have hdivmod : t - s = (q : ℤ) * (ℓ : ℤ) + rem := by
    have h := Int.mul_ediv_add_emod (t - s) (ℓ : ℤ)
    have hq_eq : (q : ℤ) = (t - s) / (ℓ : ℤ) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hℓpos.le)
    rw [← hq_eq, mul_comm] at h; exact h.symm
  have hqℓ : 0 ≤ (q : ℤ) * (ℓ : ℤ) := by positivity
  rw [principalDet_arOne _ hs, prod_Icc_split φ (b := t - rem) (by linarith) (by linarith),
    ← principalDet_arOne (fun _ ↦ φ) (by linarith), show s = (t - rem) - (q : ℤ) * (ℓ : ℤ) by
      linarith, ← principalDet_arOne (fun _ ↦ φ) (by linarith),
    principalDet_arOne_periodic_step hℓ hper]
/-- Multi-period asymptotic stability criterion for periodic AR(`1; ℓ`). -/
theorem tendsto_principalDet_periodic_step_iff {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ principalDet 1 (fun _ ↦ φ) t (t - (k : ℤ) * (ℓ : ℤ))) atTop (nhds 0) ↔
      |∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r| < 1 := by
  simp_rw [principalDet_arOne_periodic_step hℓ hper t]
  exact ⟨abs_lt_one_of_tendsto_pow_zero, tendsto_pow_atTop_nhds_zero_of_abs_lt_one⟩
/-- Full backward asymptotic stability criterion for periodic AR(`1; ℓ`). -/
theorem tendsto_principalDet_periodic_atBot_iff {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hper : ∀ r : ℤ, φ (r + (ℓ : ℤ)) = φ r) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ principalDet 1 (fun _ ↦ φ) t s) atBot (nhds 0) ↔
      |∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r| < 1 := by
  set P : ℝ := ∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r
  constructor
  · intro hlim
    refine (tendsto_principalDet_periodic_step_iff hℓ hper t).mp (hlim.comp (tendsto_atBot.mpr
      fun b ↦ eventually_atTop.mpr ⟨(t - b).toNat, fun k hk ↦ by
        have hk' : t - b ≤ (k : ℤ) := by omega
        have hℓ' : (1 : ℤ) ≤ (ℓ : ℤ) := by omega
        nlinarith⟩))
  · intro hP
    let M : ℝ := ∑ j ∈ Finset.range ℓ, |principalDet 1 (fun _ ↦ φ) t (t - (j : ℤ))|
    have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by positivity
    have hq : Tendsto (fun s : ℤ ↦ ((t - s) / (ℓ : ℤ)).toNat) atBot atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨t - (N : ℤ) * (ℓ : ℤ), fun s hs ↦ by
        have := (Int.le_ediv_iff_mul_le hℓpos).mpr (show (N : ℤ) * (ℓ : ℤ) ≤ t - s by linarith)
        omega⟩
    have hub : Tendsto (fun s : ℤ ↦ |P| ^ ((t - s) / (ℓ : ℤ)).toNat * M) atBot (nhds 0) := by
      have hP' : |(|P|)| < 1 := by simpa [abs_abs] using hP
      simpa only [zero_mul, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hP').comp hq).mul_const M
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [eventually_le_atBot t] with s hs
    have hrem_nn : 0 ≤ (t - s) % (ℓ : ℤ) := Int.emod_nonneg (t - s) hℓpos.ne'
    have hrem_lt : ((t - s) % (ℓ : ℤ)).toNat < ℓ := by
      have := Int.emod_lt_of_pos (t - s) hℓpos; omega
    rw [Real.norm_eq_abs, principalDet_arOne_periodic_ediv hℓ hper hs, abs_mul, abs_pow,
      ← Int.toNat_of_nonneg hrem_nn]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : ℕ ↦ |principalDet 1 (fun _ ↦ φ) t (t - (j : ℤ))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hrem_lt)) (pow_nonneg (abs_nonneg P) _)
/-- Sufficiency: if `|φ r| < 1` for every season `r ∈ [1, ℓ]` (`ℓ ≥ 1`), then `|∏ φ r| < 1`. -/
theorem abs_prod_lt_one_of_forall_abs_lt_one {φ : ℤ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : ∀ r ∈ Finset.Icc 1 (ℓ : ℤ), |φ r| < 1) : |∏ r ∈ Finset.Icc 1 (ℓ : ℤ), φ r| < 1 := by
  have h1 : (1 : ℤ) ∈ Finset.Icc 1 (ℓ : ℤ) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ h1]
  have hle : ∀ s : Finset ℤ, (∀ r ∈ s, |φ r| ≤ 1) → ∏ r ∈ s, |φ r| ≤ 1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; rw [Finset.prod_insert ha]
      have h0 : 0 ≤ ∏ r ∈ s, |φ r| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [hs a (Finset.mem_insert_self a s),
        ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr), abs_nonneg (φ a)]
  have hrest := hle ((Finset.Icc 1 (ℓ : ℤ)).erase 1) fun r hr ↦
    (h r (Finset.mem_of_mem_erase hr)).le
  nlinarith [h 1 h1, abs_nonneg (φ 1)]
/-- Non-necessity witness for periodic AR(`1; 2`): `φ₁ = 2`, `φ₂ = 1 / 4` yields stability with
`|φ₁ * φ₂| = 1 / 2 < 1` while `|φ(1)| = 2 ≥ 1`. -/
theorem periodic_arOne_non_necessity_witness (t : ℤ) :
    let φ : ℤ → ℝ := fun r ↦ if r % 2 = 0 then (1 / 4 : ℝ) else 2
    (∀ r : ℤ, φ (r + 2) = φ r) ∧ |∏ r ∈ Finset.Icc (1 : ℤ) 2, φ r| = 1 / 2 ∧
      Tendsto (fun s : ℤ ↦ principalDet 1 (fun _ ↦ φ) t s) atBot (nhds 0) ∧
      ¬ (∀ r : ℤ, |φ r| < 1) := by
  intro φ
  have hper : ∀ r : ℤ, φ (r + 2) = φ r := fun r ↦ by simp [φ]
  have habs : |∏ r ∈ Finset.Icc (1 : ℤ) 2, φ r| = 1 / 2 := by
    rw [show Finset.Icc (1 : ℤ) 2 = {1, 2} by decide, Finset.prod_pair (by decide)]; norm_num [φ]
  exact ⟨hper, habs, (tendsto_principalDet_periodic_atBot_iff (ℓ := 2) (by omega) hper t).mpr
    (by norm_num [habs]), fun hall ↦ by have h1 := hall 1; norm_num [φ] at h1⟩
end PeriodicArOne

/-! ### 4. Periodic AR(1) with Modular Coefficient (Azrak & Mélard 2006) -/
section PeriodicModArOne

/-- Period-`n` modular AR(1) coefficient $\phi(t) = \beta_{t - n\lfloor t/n\rfloor}$. -/
def periodicModCoeff (n : ℕ) (β : ℕ → ℝ) (t : ℤ) : ℝ := β (t % (n : ℤ)).toNat
/-- Definitional expansion of `periodicModCoeff`. -/
theorem periodicModCoeff_def (n : ℕ) (β : ℕ → ℝ) (t : ℤ) :
    periodicModCoeff n β t = β (t % (n : ℤ)).toNat := rfl
@[simp, grind =]
theorem periodicModCoeff_add_period (n : ℕ) (β : ℕ → ℝ) (t : ℤ) :
    periodicModCoeff n β (t + (n : ℤ)) = periodicModCoeff n β t := by simp [periodicModCoeff_def]
/-- Product of `periodicModCoeff n β` over `[1, n]` equals `∏ i ∈ range n, β i`. -/
theorem prod_Icc_periodicModCoeff {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) :
    (∏ r ∈ Finset.Icc 1 (n : ℤ), periodicModCoeff n β r) = ∏ i ∈ Finset.range n, β i := by
  rw [← prod_Icc_periodic hn (periodicModCoeff_add_period n β) (-1),
    show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) + (n : ℤ) = (n : ℤ) - 1 by ring]
  refine Finset.prod_nbij' (fun r : ℤ ↦ r.toNat) (fun i : ℕ ↦ (i : ℤ))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun i _ ↦ Int.toNat_natCast i)
    fun r hr ↦ by
      have hr' := Finset.mem_Icc.mp hr
      rw [periodicModCoeff_def, Int.emod_eq_of_lt hr'.1 (by omega)]
/-- Exact `principalDet` decomposition for `periodicModCoeff n β` (`n ≥ 1`, `r ≤ t`). -/
theorem principalDet_arOne_periodicMod {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) {t r : ℤ} (hrt : r ≤ t) :
    principalDet 1 (fun _ ↦ periodicModCoeff n β) t r =
      (∏ i ∈ Finset.range n, β i) ^ ((t - r) / (n : ℤ)).toNat *
        principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (t - r) % (n : ℤ)) := by
  rw [principalDet_arOne_periodic_ediv hn (periodicModCoeff_add_period n β) hrt,
    prod_Icc_periodicModCoeff hn]
/-- Explicit remainder-product form of `principalDet 1 (fun _ ↦ periodicModCoeff n β) t r`. -/
theorem principalDet_arOne_periodicMod_prod {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) {t r : ℤ}
    (hrt : r ≤ t) :
    principalDet 1 (fun _ ↦ periodicModCoeff n β) t r =
      (∏ i ∈ Finset.range n, β i) ^ ((t - r) / (n : ℤ)).toNat *
        ∏ j ∈ Finset.range ((t - r) % (n : ℤ)).toNat, periodicModCoeff n β (t - (j : ℤ)) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by positivity
  have hrem_nn : 0 ≤ (t - r) % (n : ℤ) := Int.emod_nonneg (t - r) hn0.ne'
  rw [principalDet_arOne_periodicMod hn β hrt, principalDet_arOne _ (by omega)]; congr 1
  refine Finset.prod_nbij' (fun k : ℤ ↦ (t - k).toNat) (fun j : ℕ ↦ t - (j : ℤ))
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ by omega) fun k hk ↦ by
      have := Finset.mem_Icc.mp hk; rw [show t - ((t - k).toNat : ℤ) = k by omega]
private lemma principalDet_periodicMod_mul_add {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) (t : ℤ)
    (q : ℕ) (j : Fin n) :
    principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - ((q * n + j.1 : ℕ) : ℤ)) =
      (∏ i ∈ Finset.range n, β i) ^ q *
        principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (j.1 : ℤ)) := by
  have h1 := principalDet_arOne_periodicMod hn β (t := t) (r := t - ((q * n + j.1 : ℕ) : ℤ))
    (by omega)
  rw [show t - (t - ((q * n + j.1 : ℕ) : ℤ)) = ((q * n + j.1 : ℕ) : ℤ) by ring] at h1
  have hdiv : ((q * n + j.1 : ℕ) : ℤ) / (n : ℤ) = (q : ℤ) := by
    norm_cast; rw [Nat.add_div_of_dvd_right (dvd_mul_left n q), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : ((q * n + j.1 : ℕ) : ℤ) % (n : ℤ) = (j.1 : ℤ) := by
    norm_cast; simp [Nat.mod_eq_of_lt j.isLt]
  rw [h1, hdiv, hmod, Int.toNat_natCast]
private lemma sum_range_mul_eq_sum_fin (n : ℕ) (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N * n), f k) = ∑ j : Fin n, ∑ q ∈ Finset.range N, f (q * n + j.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Fin.sum_univ_eq_sum_range,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_succ]
private lemma summable_of_periodic_slices {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hslice : ∀ j : Fin n, Summable (fun q : ℕ ↦ f (q * n + j.1))) :
    Summable f ∧ ∑' k : ℕ, f k = ∑ j : Fin n, ∑' q : ℕ, f (q * n + j.1) := by
  have hsum : Summable f := summable_of_sum_le hf fun s ↦ by
    let M : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range (M * n) := fun k hk ↦ Finset.mem_range.mpr (by
      have hle : k ≤ s.sup id := Finset.le_sup (f := id) hk; dsimp only [M]; nlinarith)
    calc ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.range (M * n), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hf k)
      _ = ∑ j : Fin n, ∑ q ∈ Finset.range M, f (q * n + j.1) := sum_range_mul_eq_sum_fin n f M
      _ ≤ ∑ j : Fin n, ∑' q : ℕ, f (q * n + j.1) :=
          Finset.sum_le_sum fun j _ ↦ (hslice j).sum_le_tsum _ (fun _ _ ↦ hf _)
  refine ⟨hsum, tendsto_nhds_unique ((hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun N hN ↦ by nlinarith⟩)).congr
      fun N ↦ sum_range_mul_eq_sum_fin n f N)
    (tendsto_finsetSum Finset.univ fun j _ ↦ (hslice j).hasSum.tendsto_sum_nat)⟩
private lemma summable_periodic_geom_iff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hg0 : g 0 = 1) (hstep : ∀ q (j : Fin n), g (q * n + j.1) = r ^ q * g j.1) :
    Summable g ↔ r < 1 := by
  refine ⟨fun hsum ↦ ?_, fun hlt ↦ (summable_of_periodic_slices hn hg fun j ↦
    ((summable_geometric_of_lt_one hr hlt).mul_right (g j.1)).congr fun q ↦ (hstep q j).symm).1⟩
  have hinj : Function.Injective (fun q : ℕ ↦ q * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h
  have hsub : Summable (fun q : ℕ ↦ r ^ q) := (hsum.comp_injective hinj).congr fun q ↦ by
    simp only [Function.comp_apply]
    have h := hstep q ⟨0, by omega⟩; simp only [add_zero, hg0, mul_one] at h; exact h
  simpa [abs_of_nonneg hr] using abs_lt_one_of_tendsto_pow_zero hsub.tendsto_atTop_zero
private lemma tsum_periodic_geom {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1)
    (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hstep : ∀ q (j : Fin n), g (q * n + j.1) = r ^ q * g j.1) :
    ∑' k : ℕ, g k = (1 - r)⁻¹ * ∑ j ∈ Finset.range n, g j := by
  have hslice : ∀ j : Fin n, Summable (fun q : ℕ ↦ g (q * n + j.1)) := fun j ↦
    ((summable_geometric_of_lt_one hr hlt).mul_right (g j.1)).congr fun q ↦ (hstep q j).symm
  rw [(summable_of_periodic_slices hn hg hslice).2, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun q : ℕ ↦ g (q * n + j.1)) = fun q ↦ r ^ q * g j.1 := funext fun q ↦ hstep q j
  rw [hfun, tsum_mul_right, tsum_geometric_of_lt_one hr hlt]
/-- Unconditional absolute summability criterion for modular periodic AR(1) (`n ≥ 1`). -/
theorem summable_abs_principalDet_periodicMod_iff {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) (t : ℤ) :
    Summable (fun k : ℕ ↦ |principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (k : ℤ))|) ↔
      |∏ i ∈ Finset.range n, β i| < 1 :=
  summable_periodic_geom_iff hn (abs_nonneg _) _ (fun _ ↦ abs_nonneg _) (by simp)
    fun q j ↦ by rw [principalDet_periodicMod_mul_add hn β t q j, abs_mul, abs_pow]
/-- Unconditional square summability criterion for modular periodic AR(1) (`n ≥ 1`). -/
theorem summable_sq_principalDet_periodicMod_iff {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) (t : ℤ) :
    Summable (fun k : ℕ ↦ (principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (k : ℤ))) ^ 2) ↔
      |∏ i ∈ Finset.range n, β i| < 1 := by
  rw [summable_periodic_geom_iff hn (sq_nonneg _) _ (fun _ ↦ sq_nonneg _) (by simp)
    (fun q j ↦ by rw [principalDet_periodicMod_mul_add hn β t q j, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm q 2])]
  exact sq_lt_one_iff_abs_lt_one
/-- Exact closed-form sum of squares for modular periodic AR(1) when `|B| < 1`. -/
theorem tsum_sq_principalDet_periodicMod {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) (t : ℤ)
    (hB : |∏ i ∈ Finset.range n, β i| < 1) :
    ∑' k : ℕ, (principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (k : ℤ))) ^ 2 =
      (1 - (∏ i ∈ Finset.range n, β i) ^ 2)⁻¹ *
        ∑ j ∈ Finset.range n,
          (principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (j : ℤ))) ^ 2 :=
  tsum_periodic_geom hn (sq_nonneg _) (sq_lt_one_iff_abs_lt_one.mpr hB) _ (fun _ ↦ sq_nonneg _)
    fun q j ↦ by
      rw [principalDet_periodicMod_mul_add hn β t q j, mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
/-- Interval-indexed version (`r ∈ [t - n + 1, t]`) of `tsum_sq_principalDet_periodicMod`. -/
theorem tsum_sq_principalDet_periodicMod_Icc {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ) (t : ℤ)
    (hB : |∏ i ∈ Finset.range n, β i| < 1) :
    ∑' k : ℕ, (principalDet 1 (fun _ ↦ periodicModCoeff n β) t (t - (k : ℤ))) ^ 2 =
      (1 - (∏ i ∈ Finset.range n, β i) ^ 2)⁻¹ *
        ∑ r ∈ Finset.Icc (t - (n : ℤ) + 1) t,
          (principalDet 1 (fun _ ↦ periodicModCoeff n β) t r) ^ 2 := by
  rw [tsum_sq_principalDet_periodicMod hn β t hB]; congr 1
  refine Finset.sum_nbij' (fun j : ℕ ↦ t - (j : ℤ)) (fun r : ℤ ↦ (t - r).toNat)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun _ _ ↦ by omega) (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ rfl)
/-- Counterexample showing that omitting the square on the inner remainder product fails
(`n = 2`, `β₀ = β₁ = 1 / 2`, `t = 0`: `4 / 3 ≠ 8 / 5`). -/
theorem periodicMod_missing_square_counterexample :
    let β : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let B : ℝ := ∏ i ∈ Finset.range 2, β i
    |B| < 1 ∧ (∑' k : ℕ, (principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (k : ℤ))) ^ 2) =
        4 / 3 ∧ (1 - B ^ 2)⁻¹ * (∑ j ∈ Finset.range 2,
        principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (j : ℤ))) = 8 / 5 ∧
      (∑' k : ℕ, (principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (k : ℤ))) ^ 2) ≠
        (1 - B ^ 2)⁻¹ * (∑ j ∈ Finset.range 2,
          principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (j : ℤ))) := by
  intro β B
  have hBval : B = 1 / 4 := by norm_num [B, β, Finset.prod_range_succ]
  have hB : |B| < 1 := by rw [hBval]; norm_num
  have h1 : principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (-1) = 1 / 2 := by
    rw [principalDet_arOne _ (by omega)]; norm_num [periodicModCoeff, β]
  have hsum : (∑' k : ℕ, (principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (k : ℤ))) ^ 2) =
      4 / 3 := by
    rw [tsum_sq_principalDet_periodicMod (by omega) β 0 hB]; change (1 - B ^ 2)⁻¹ * _ = 4 / 3
    simp [hBval, Finset.sum_range_succ, h1]; norm_num
  have huns : (1 - B ^ 2)⁻¹ * (∑ j ∈ Finset.range 2,
      principalDet 1 (fun _ ↦ periodicModCoeff 2 β) 0 (0 - (j : ℤ))) = 8 / 5 := by
    simp [hBval, Finset.sum_range_succ, h1]; norm_num
  exact ⟨hB, hsum, huns, by rw [hsum, huns]; norm_num⟩
end PeriodicModArOne

/-! ### 5. Exponential AR(1) (Azrak & Mélard 2006) -/
section ExponentialArOne

/-- Exponentially varying AR(1) coefficient (`T ≥ 1`): `φ` for `t ≤ 0`, `φ * lam ^ (t / T)` for
`1 ≤ t ≤ T - 1`, and `φ * lam` for `t ≥ T`. -/
noncomputable def expArCoeff (T : ℕ) (φ lam : ℝ) (t : ℤ) : ℝ :=
  if t ≤ 0 then φ else if t < (T : ℤ) then φ * lam ^ ((t : ℝ) / (T : ℝ)) else φ * lam
/-- Definitional expansion of `expArCoeff`. -/
theorem expArCoeff_def (T : ℕ) (φ lam : ℝ) (t : ℤ) : expArCoeff T φ lam t =
    if t ≤ 0 then φ else if t < (T : ℤ) then φ * lam ^ ((t : ℝ) / (T : ℝ)) else φ * lam := rfl
@[simp, grind =]
theorem expArCoeff_of_nonpos (T : ℕ) (φ lam : ℝ) {t : ℤ} (ht : t ≤ 0) :
    expArCoeff T φ lam t = φ := by
  rw [expArCoeff_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
/-- Value of `expArCoeff` on `1 ≤ t < T`. -/
theorem expArCoeff_of_pos_of_lt (T : ℕ) (φ lam : ℝ) {t : ℤ} (ht0 : 0 < t) (htT : t < (T : ℤ)) :
    expArCoeff T φ lam t = φ * lam ^ ((t : ℝ) / (T : ℝ)) := by
  rw [expArCoeff_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt ht0 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h htT))]
/-- Value of `expArCoeff` on `t ≥ T` (`T ≥ 1`). -/
theorem expArCoeff_of_ge {T : ℕ} (hT : 1 ≤ T) (φ lam : ℝ) {t : ℤ} (htT : (T : ℤ) ≤ t) :
    expArCoeff T φ lam t = φ * lam := by
  rw [expArCoeff_def, ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]
/-- Exact principal determinant for `expArCoeff` on `T ≤ r ≤ t`. -/
theorem principalDet_expAr_ge_T {T : ℕ} (hT : 1 ≤ T) (φ lam : ℝ) {t r : ℤ}
    (hrT : (T : ℤ) ≤ r) (hrt : r ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r = (φ * lam) ^ (t - r).toNat := by
  rw [principalDet_arOne _ hrt, Finset.prod_congr rfl fun k hk ↦
      expArCoeff_of_ge hT φ lam (by have := (Finset.mem_Icc.mp hk).1; omega),
    Finset.prod_const, Int.card_Icc]; congr 1; omega
private lemma sum_Icc_int_cast_real {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc (a + 1) b, (k : ℝ)) =
      ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = a + (m : ℤ) := ⟨(b - a).toNat, by omega⟩; subst hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (a + 1) (a + ((m + 1 : ℕ) : ℤ)) =
        insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc (a + 1) (a + (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]; push_cast; ring
/-- Exact principal determinant for `expArCoeff` on `0 ≤ r ≤ T - 1` (`t ≥ T`). -/
theorem principalDet_expAr_mid {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {t r : ℤ} (hr0 : 0 ≤ r) (hrT : r ≤ (T : ℤ) - 1) (htT : (T : ℤ) ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r =
      (φ * lam) ^ (t - (T : ℤ) + 1).toNat * φ ^ ((T : ℤ) - 1 - r).toNat *
        lam ^ ((((T : ℝ) - 1) * (T : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) / (2 * (T : ℝ))) := by
  rw [principalDet_arOne _ (by omega),
    prod_Icc_split (expArCoeff T φ lam) (b := (T : ℤ) - 1) (by omega) (by omega),
    show (T : ℤ) - 1 + 1 = (T : ℤ) by ring,
    Finset.prod_congr rfl fun k hk ↦ expArCoeff_of_ge hT φ lam (Finset.mem_Icc.mp hk).1,
    Finset.prod_const, Int.card_Icc,
    show (t + 1 - (T : ℤ)).toNat = (t - (T : ℤ) + 1).toNat by congr 1; omega,
    Finset.prod_congr rfl fun k hk ↦ expArCoeff_of_pos_of_lt T φ lam
      (by have := (Finset.mem_Icc.mp hk).1; omega) (by have := (Finset.mem_Icc.mp hk).2; omega),
    Finset.prod_mul_distrib, Finset.prod_const, Int.card_Icc,
    show ((T : ℤ) - 1 + 1 - (r + 1)).toNat = ((T : ℤ) - 1 - r).toNat by congr 1; omega,
    ← Real.rpow_sum_of_pos hlam, ← Finset.sum_div, sum_Icc_int_cast_real hrT,
    show (((((T : ℤ) - 1 : ℤ) : ℝ) * ((((T : ℤ) - 1 : ℤ) : ℝ) + 1) -
      (r : ℝ) * ((r : ℝ) + 1)) / 2 / (T : ℝ)) =
      (((T : ℝ) - 1) * (T : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) / (2 * (T : ℝ)) by push_cast; ring]
  ring
/-- Alternative `(φ * lam)^t` factorization of `principalDet_expAr_mid` (`φ ≠ 0`, `lam > 0`). -/
theorem principalDet_expAr_mid_alt {T : ℕ} (hT : 1 ≤ T) {φ lam : ℝ} (hφ : φ ≠ 0)
    (hlam : 0 < lam) {t r : ℤ} (hr0 : 0 ≤ r) (hrT : r ≤ (T : ℤ) - 1) (htT : (T : ℤ) ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r =
      (φ * lam) ^ t.toNat * (φ ^ r.toNat)⁻¹ *
        lam ^ (-(((T : ℝ) - 1) / 2 + (r : ℝ) * ((r : ℝ) + 1) / (2 * (T : ℝ)))) := by
  rw [principalDet_expAr_mid hT φ hlam hr0 hrT htT, mul_pow, mul_pow]
  have hTne : (T : ℝ) ≠ 0 := by positivity
  have hφ_pow : φ ^ (t - (T : ℤ) + 1).toNat * φ ^ ((T : ℤ) - 1 - r).toNat =
      φ ^ t.toNat * (φ ^ r.toNat)⁻¹ := by
    rw [← pow_add, show (t - (T : ℤ) + 1).toNat + ((T : ℤ) - 1 - r).toNat = t.toNat - r.toNat by
      omega, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hφ), ← pow_add, Nat.sub_add_cancel (by omega)]
  have hlam_pow : lam ^ (t - (T : ℤ) + 1).toNat *
        lam ^ ((((T : ℝ) - 1) * (T : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) / (2 * (T : ℝ))) =
      lam ^ t.toNat * lam ^ (-(((T : ℝ) - 1) / 2 + (r : ℝ) * ((r : ℝ) + 1) / (2 * (T : ℝ)))) := by
    rw [← Real.rpow_natCast lam (t - (T : ℤ) + 1).toNat, ← Real.rpow_natCast lam t.toNat,
      ← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1
    have h1 : ((t - (T : ℤ) + 1).toNat : ℝ) = (t : ℝ) - (T : ℝ) + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ t - (T : ℤ) + 1 by omega)
    have h2 : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ t by omega)
    rw [h1, h2]; field_simp [hTne]; ring
  rw [mul_right_comm (φ ^ _), mul_assoc _ (lam ^ _), hφ_pow, hlam_pow]; ring
/-- Exact principal determinant for `expArCoeff` on `r ≤ 0`: `ξ(t, r) = φ ^ (-r).toNat * ξ(t, 0)`.
-/
theorem principalDet_expAr_nonpos (T : ℕ) (φ lam : ℝ) {t r : ℤ} (hr : r ≤ 0) (ht : 0 ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r =
      φ ^ (-r).toNat * principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 0 := by
  rw [principalDet_arOne _ (by omega), prod_Icc_split (expArCoeff T φ lam) (b := 0) (by omega) ht,
    ← principalDet_arOne (fun _ ↦ expArCoeff T φ lam) ht]; congr 1
  rw [Finset.prod_congr rfl fun k hk ↦ expArCoeff_of_nonpos T φ lam (Finset.mem_Icc.mp hk).2,
    Finset.prod_const, Int.card_Icc]; congr 1; omega
/-- Exact relation between `ξ(t, r)` (`r ≤ 0`) and `ξ(t, 1)` for `expArCoeff` (`T ≥ 1`, `t ≥ 1`).
-/
theorem principalDet_expAr_nonpos_eq_one {T : ℕ} (hT : 1 ≤ T) (φ lam : ℝ)
    {t r : ℤ} (hr : r ≤ 0) (ht : 1 ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r =
      φ ^ (1 - r).toNat * lam ^ (1 / (T : ℝ)) *
        principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 1 := by
  rw [principalDet_expAr_nonpos T φ lam hr (by omega),
    principalDet_arOne _ (by omega : (0 : ℤ) ≤ t),
    prod_Icc_split (expArCoeff T φ lam) (b := 1) (by omega) ht,
    zero_add, Finset.Icc_self, Finset.prod_singleton,
    ← principalDet_arOne (fun _ ↦ expArCoeff T φ lam) ht]
  have h1 : expArCoeff T φ lam 1 = φ * lam ^ (1 / (T : ℝ)) := by
    rcases eq_or_lt_of_le hT with rfl | hT2
    · rw [expArCoeff_of_ge le_rfl _ _ (by norm_num : ((1 : ℕ) : ℤ) ≤ 1)]; simp
    · rw [expArCoeff_of_pos_of_lt T φ lam (by omega) (by omega), Int.cast_one]
  rw [h1, show (1 - r).toNat = (-r).toNat + 1 by omega, pow_succ]; ring
private lemma principalDet_expAr_zero_ne_zero {T : ℕ} (hT : 1 ≤ T) {φ lam : ℝ} (hφ : φ ≠ 0)
    (hlam : 0 < lam) {t : ℤ} (htT : (T : ℤ) ≤ t) :
    principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 0 ≠ 0 := by
  rw [principalDet_expAr_mid hT φ hlam le_rfl (by omega) htT]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hφ hlam.ne')) (pow_ne_zero _ hφ))
    (Real.rpow_pos_of_pos hlam _).ne'
/-- Unconditional absolute summability criterion for exponential AR(1) (`T ≥ 1`, `lam > 0`,
`t ≥ T`). -/
theorem summable_abs_principalDet_expAr_iff {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {t : ℤ} (htT : (T : ℤ) ≤ t) :
    Summable (fun k : ℕ ↦ |principalDet 1 (fun _ ↦ expArCoeff T φ lam) t (t - (k : ℤ))|) ↔
      |φ| < 1 := by
  rw [← summable_nat_add_iff t.toNat]
  have hfun : (fun m : ℕ ↦ |principalDet 1 (fun _ ↦ expArCoeff T φ lam) t
      (t - ((m + t.toNat : ℕ) : ℤ))|) =
      fun m ↦ |φ| ^ m * |principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 0| := funext fun m ↦ by
    rw [show t - ((m + t.toNat : ℕ) : ℤ) = -(m : ℤ) by omega,
      principalDet_expAr_nonpos T φ lam (by omega) (by omega), abs_mul, abs_pow]; simp
  rw [hfun]; by_cases hφ : φ = 0
  · subst hφ
    exact iff_of_true ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      (by norm_num)
  · exact summable_nonneg_pow_mul_iff (abs_nonneg φ)
      (abs_ne_zero.mpr (principalDet_expAr_zero_ne_zero hT hφ hlam htT))
private lemma sq_principalDet_expAr_tail (T : ℕ) (φ lam : ℝ) {t : ℤ} (ht : 0 ≤ t) :
    (fun m : ℕ ↦ (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t
        (t - ((m + t.toNat : ℕ) : ℤ))) ^ 2) =
      fun m ↦ (φ ^ 2) ^ m * (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 0) ^ 2 :=
  funext fun m ↦ by
    rw [show t - ((m + t.toNat : ℕ) : ℤ) = -(m : ℤ) by omega,
      principalDet_expAr_nonpos T φ lam (by omega) ht, mul_pow,
      show (-(m : ℤ)) = -((m : ℕ) : ℤ) by rfl, neg_neg, Int.toNat_natCast,
      ← pow_mul, mul_comm m 2, pow_mul]
/-- Unconditional square summability criterion for exponential AR(1) (`T ≥ 1`, `lam > 0`,
`t ≥ T`). -/
theorem summable_sq_principalDet_expAr_iff {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {t : ℤ} (htT : (T : ℤ) ≤ t) :
    Summable (fun k : ℕ ↦ (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t (t - (k : ℤ))) ^ 2) ↔
      |φ| < 1 := by
  rw [← summable_nat_add_iff t.toNat, sq_principalDet_expAr_tail T φ lam (by omega)]
  by_cases hφ : φ = 0
  · subst hφ
    exact iff_of_true ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      (by norm_num)
  · rw [summable_nonneg_pow_mul_iff (sq_nonneg φ)
      (pow_ne_zero 2 (principalDet_expAr_zero_ne_zero hT hφ hlam htT))]
    exact sq_lt_one_iff_abs_lt_one
/-- Exact closed-form sum of squares for exponential AR(1) (`T ≥ 1`, `lam > 0`, `t ≥ T`,
`|φ| < 1`, `(φ * lam)^2 ≠ 1`). -/
theorem tsum_sq_principalDet_expAr {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {t : ℤ} (htT : (T : ℤ) ≤ t) (hφ : |φ| < 1) (hpl : (φ * lam) ^ 2 ≠ 1) :
    ∑' k : ℕ, (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t (t - (k : ℤ))) ^ 2 =
      (1 - φ ^ 2)⁻¹ * (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t 0) ^ 2 +
        (∑ r ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - 1),
          (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r) ^ 2) +
        (1 - (φ * lam) ^ (2 * (t - (T : ℤ) + 1).toNat)) / (1 - (φ * lam) ^ 2) := by
  rw [← ((summable_sq_principalDet_expAr_iff hT φ hlam htT).mpr hφ).sum_add_tsum_nat_add t.toNat,
    sq_principalDet_expAr_tail T φ lam (by omega), tsum_mul_right,
    tsum_geometric_of_lt_one (sq_nonneg φ) (sq_lt_one_iff_abs_lt_one.mpr hφ)]
  have hhead : (∑ k ∈ Finset.range t.toNat,
      (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t (t - (k : ℤ))) ^ 2) =
      (∑ r ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - 1),
        (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r) ^ 2) +
      (∑ r ∈ Finset.Icc (T : ℤ) t, (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r) ^ 2) := by
    trans ∑ r ∈ Finset.Icc (1 : ℤ) t, (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r) ^ 2
    · exact Finset.sum_nbij' (fun k : ℕ ↦ t - (k : ℤ)) (fun r : ℤ ↦ (t - r).toNat)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun _ _ ↦ by omega) (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ rfl)
    · rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
      congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hgeom : (∑ r ∈ Finset.Icc (T : ℤ) t,
      (principalDet 1 (fun _ ↦ expArCoeff T φ lam) t r) ^ 2) =
      (1 - (φ * lam) ^ (2 * (t - (T : ℤ) + 1).toNat)) / (1 - (φ * lam) ^ 2) := by
    trans ∑ j ∈ Finset.range (t - (T : ℤ) + 1).toNat, ((φ * lam) ^ 2) ^ j
    · exact Finset.sum_nbij' (fun r : ℤ ↦ (t - r).toNat) (fun j : ℕ ↦ t - (j : ℤ))
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
        (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ by omega) fun r hr ↦ by
          have := Finset.mem_Icc.mp hr
          rw [principalDet_expAr_ge_T hT φ lam this.1 this.2, ← pow_mul, mul_comm _ 2, pow_mul]
    · rw [geom_sum_eq hpl, ← pow_mul, show (φ * lam) ^ (2 * (t - (T : ℤ) + 1).toNat) - 1 =
          -(1 - (φ * lam) ^ (2 * (t - (T : ℤ) + 1).toNat)) by ring,
        show (φ * lam) ^ 2 - 1 = -(1 - (φ * lam) ^ 2) by ring, neg_div_neg_eq]
  rw [hhead, hgeom]; ring
/-- Counterexample showing `-((T + 1) / 2 + r (r - 1) / (2 T))` fails (`4 ≠ 2`). -/
theorem expAr_mid_exponent_counterexample :
    principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 1 = 4 ∧
      ((1 / 2 : ℝ) * 4) ^ (3 : ℕ) * ((1 / 2 : ℝ) ^ (1 : ℕ))⁻¹ *
        (4 : ℝ) ^ (-((((2 : ℝ) + 1) / 2) + (1 : ℝ) * ((1 : ℝ) - 1) / (2 * (2 : ℝ)))) = 2 ∧
      principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 1 ≠
        ((1 / 2 : ℝ) * 4) ^ (3 : ℕ) * ((1 / 2 : ℝ) ^ (1 : ℕ))⁻¹ *
          (4 : ℝ) ^ (-((((2 : ℝ) + 1) / 2) + (1 : ℝ) * ((1 : ℝ) - 1) / (2 * (2 : ℝ)))) := by
  have hdet : principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 1 = 4 := by
    rw [principalDet_expAr_mid (by omega) (1 / 2) (by norm_num) (by omega) (by omega) (by omega)]
    norm_num
  have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num [Real.rpow_neg]
  have hwrong : ((1 / 2 : ℝ) * 4) ^ (3 : ℕ) * ((1 / 2 : ℝ) ^ (1 : ℕ))⁻¹ *
      (4 : ℝ) ^ (-((((2 : ℝ) + 1) / 2) + (1 : ℝ) * ((1 : ℝ) - 1) / (2 * (2 : ℝ)))) = 2 := by
    rw [show -((((2 : ℝ) + 1) / 2) + (1 : ℝ) * ((1 : ℝ) - 1) / (2 * (2 : ℝ))) = -(3 / 2 : ℝ) by
      norm_num, h4]; norm_num
  exact ⟨hdet, hwrong, by rw [hdet, hwrong]; norm_num⟩
/-- Counterexample showing `φ^(1 - r) * ξ(t, 1)` omits `lam^(1 / T)` (`4 ≠ 2`). -/
theorem expAr_nonpos_factor_counterexample :
    principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 0 = 4 ∧
      (1 / 2 : ℝ) ^ (1 : ℕ) * principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 1 = 2 ∧
      principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 0 ≠
        (1 / 2 : ℝ) ^ (1 : ℕ) * principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 1 := by
  have h31 := expAr_mid_exponent_counterexample.1
  have h4half : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h30 : principalDet 1 (fun _ ↦ expArCoeff 2 (1 / 2) 4) 3 0 = 4 := by
    rw [principalDet_expAr_nonpos_eq_one (by omega) (1 / 2) 4 le_rfl (by omega), h31]
    simp only [Nat.cast_ofNat]; rw [h4half]; norm_num
  exact ⟨h30, by rw [h31]; norm_num, by rw [h30, h31]; norm_num⟩
end ExponentialArOne

/-! ### 6. DAB-AR(2;2), Block Decompositions, Variance Structure, and Persistence -/
section DabAr2

/-- Three-regime autoregressive coefficients for DAB-AR(`2; 2`) with breaks `t₂ < t₁`. -/
def dabAr2Coeff (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 1, t => if t₁ < t then φ₁ 1 else if t₂ < t then φ₁ 2 else φ₁ 3
  | 2, t => if t₁ < t then φ₂ 1 else if t₂ < t then φ₂ 2 else φ₂ 3
  | _, _ => 0
/-- Definitional case split of `dabAr2Coeff`. -/
theorem dabAr2Coeff_def (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (m : ℕ) (t : ℤ) :
    dabAr2Coeff t₁ t₂ φ₁ φ₂ m t = match m with
      | 1 => if t₁ < t then φ₁ 1 else if t₂ < t then φ₁ 2 else φ₁ 3
      | 2 => if t₁ < t then φ₂ 1 else if t₂ < t then φ₂ 2 else φ₂ 3
      | _ => 0 := by rcases m with _ | _ | _ | _ <;> rfl
@[simp, grind =]
theorem dabAr2Coeff_one (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (t : ℤ) :
    dabAr2Coeff t₁ t₂ φ₁ φ₂ 1 t = if t₁ < t then φ₁ 1 else if t₂ < t then φ₁ 2 else φ₁ 3 := rfl
@[simp, grind =]
theorem dabAr2Coeff_two (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (t : ℤ) :
    dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 t = if t₁ < t then φ₂ 1 else if t₂ < t then φ₂ 2 else φ₂ 3 := rfl
/-- Three-regime drift $\varphi(t)$ for DAB-AR(`2; 2`). -/
def dabAr2Drift (t₁ t₂ : ℤ) (d : ℕ → ℝ) (t : ℤ) : ℝ :=
  if t₁ < t then d 1 else if t₂ < t then d 2 else d 3
/-- Definitional expansion of `dabAr2Drift`. -/
theorem dabAr2Drift_def (t₁ t₂ : ℤ) (d : ℕ → ℝ) (t : ℤ) :
    dabAr2Drift t₁ t₂ d t = if t₁ < t then d 1 else if t₂ < t then d 2 else d 3 := rfl
/-- Three-regime innovation standard deviation $\sigma(t)$ for DAB-AR(`2; 2`). -/
def dabAr2Sigma (t₁ t₂ : ℤ) (σ : ℕ → ℝ) (t : ℤ) : ℝ :=
  if t₁ < t then σ 1 else if t₂ < t then σ 2 else σ 3
/-- Definitional expansion of `dabAr2Sigma`. -/
theorem dabAr2Sigma_def (t₁ t₂ : ℤ) (σ : ℕ → ℝ) (t : ℤ) :
    dabAr2Sigma t₁ t₂ σ t = if t₁ < t then σ 1 else if t₂ < t then σ 2 else σ 3 := rfl
/-- Regime-1 value of `dabAr2Sigma`. -/
theorem dabAr2Sigma_of_gt (t₁ t₂ : ℤ) (σ : ℕ → ℝ) {t : ℤ} (h : t₁ < t) :
    dabAr2Sigma t₁ t₂ σ t = σ 1 := by
  rw [dabAr2Sigma_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]
/-- Regime-2 value of `dabAr2Sigma`. -/
theorem dabAr2Sigma_of_mid (t₁ t₂ : ℤ) (σ : ℕ → ℝ) {t : ℤ} (h1 : t ≤ t₁) (h2 : t₂ < t) :
    dabAr2Sigma t₁ t₂ σ t = σ 2 := by
  rw [dabAr2Sigma_def, ite_eq_right_iff.mpr (fun hlt ↦ False.elim (not_lt_of_ge h1 hlt)),
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h2)]
/-- Regime-3 value of `dabAr2Sigma`. -/
theorem dabAr2Sigma_of_le (t₁ t₂ : ℤ) (σ : ℕ → ℝ) {t : ℤ} (h1 : t ≤ t₁) (h2 : t ≤ t₂) :
    dabAr2Sigma t₁ t₂ σ t = σ 3 := by
  rw [dabAr2Sigma_def, ite_eq_right_iff.mpr (fun hlt ↦ False.elim (not_lt_of_ge h1 hlt)),
    ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt_of_ge h2 hlt)]
/-- Tridiagonal Toeplitz matrix $\mathbf{\Phi}_r^{(j)}$ with diagonal `a`, subdiagonal `b`,
and superdiagonal `-1`. -/
def tridiagPhi (a b : ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then -1 else if (j : ℕ) = (i : ℕ) then a
    else if (i : ℕ) = (j : ℕ) + 1 then b else 0
/-- Definitional expansion of `tridiagPhi`. -/
theorem tridiagPhi_def (a b : ℝ) (r : ℕ) : tridiagPhi a b r = Matrix.of fun i j : Fin r ↦
    if (j : ℕ) = (i : ℕ) + 1 then -1 else if (j : ℕ) = (i : ℕ) then a
    else if (i : ℕ) = (j : ℕ) + 1 then b else 0 := rfl
@[simp, grind =]
theorem tridiagPhi_apply (a b : ℝ) (r : ℕ) (i j : Fin r) : tridiagPhi a b r i j =
    if (j : ℕ) = (i : ℕ) + 1 then -1 else if (j : ℕ) = (i : ℕ) then a
    else if (i : ℕ) = (j : ℕ) + 1 then b else 0 := rfl
/-- Upper-right coupling block $\bar{\mathbf{0}}$ (`r × l`): `-1` at `(r - 1, 0)`. -/
def dabBlockUpperRight (r l : ℕ) : Matrix (Fin r) (Fin l) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = r ∧ (j : ℕ) = 0 then -1 else 0
/-- Definitional expansion of `dabBlockUpperRight`. -/
theorem dabBlockUpperRight_def (r l : ℕ) : dabBlockUpperRight r l =
    Matrix.of fun (i : Fin r) (j : Fin l) ↦ if (i : ℕ) + 1 = r ∧ (j : ℕ) = 0 then -1 else 0 := rfl
@[simp, grind =]
theorem dabBlockUpperRight_apply (r l : ℕ) (i : Fin r) (j : Fin l) :
    dabBlockUpperRight r l i j = if (i : ℕ) + 1 = r ∧ (j : ℕ) = 0 then -1 else 0 := rfl
/-- Lower-left coupling block $\widetilde{\mathbf{0}}$ (`l × r`): `b` at `(0, r - 1)`. -/
def dabBlockLowerLeft (b : ℝ) (r l : ℕ) : Matrix (Fin l) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = r then b else 0
/-- Definitional expansion of `dabBlockLowerLeft`. -/
theorem dabBlockLowerLeft_def (b : ℝ) (r l : ℕ) : dabBlockLowerLeft b r l =
    Matrix.of fun (i : Fin l) (j : Fin r) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = r then b else 0 := rfl
@[simp, grind =]
theorem dabBlockLowerLeft_apply (b : ℝ) (r l : ℕ) (i : Fin l) (j : Fin r) :
    dabBlockLowerLeft b r l i j = if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = r then b else 0 := rfl
/-- Post-break principal matrix identity: $\mathbf{\Phi}_{t_1+l,t_1+r} = \mathbf{\Phi}_{l-r}^{(1)}$.
-/
theorem principalMatrix_dabAr2_postBreak (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) {r l : ℕ} (hrl : r ≤ l) :
    (principalMatrix 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ + (r : ℤ))).submatrix
        (finCongr (show l - r = ((t₁ + (l : ℤ)) - (t₁ + (r : ℤ))).toNat by omega))
        (finCongr (show l - r = ((t₁ + (l : ℤ)) - (t₁ + (r : ℤ))).toNat by omega)) =
      tridiagPhi (φ₁ 1) (φ₂ 1) (l - r) := by
  ext i j; rw [Matrix.submatrix_apply, principalMatrix_apply, tridiagPhi_apply]
  have hgt : t₁ < t₁ + (r : ℤ) + 1 + (i.1 : ℤ) := by omega
  change (if j.1 = i.1 + 1 then -1 else if j.1 ≤ i.1 ∧ i.1 - j.1 + 1 ≤ 2 then
    dabAr2Coeff t₁ t₂ φ₁ φ₂ (i.1 - j.1 + 1) (t₁ + (r : ℤ) + 1 + (i.1 : ℤ)) else 0) = _
  split_ifs <;> try (first | rfl | (exfalso; omega))
  · rw [show i.1 - j.1 + 1 = 1 by omega, dabAr2Coeff_one, ite_eq_left_iff.mpr fun h ↦ by omega]
  · rw [show i.1 - j.1 + 1 = 2 by omega, dabAr2Coeff_two, ite_eq_left_iff.mpr fun h ↦ by omega]
/-- Post-break principal determinant identity (`r ≤ l`). -/
theorem principalDet_dabAr2_postBreak (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) {r l : ℕ} (hrl : r ≤ l) :
    principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ + (r : ℤ)) =
      (tridiagPhi (φ₁ 1) (φ₂ 1) (l - r)).det := by
  rw [principalDet_eq_det_of_le _ _ (by omega), ← principalMatrix_dabAr2_postBreak t₁ t₂ φ₁ φ₂ hrl,
    Matrix.det_submatrix_equiv_self]
/-- Across-break block lower-Hessenberg decomposition (`0 ≤ r ≤ t₁ - t₂`, `l : ℕ`). -/
theorem principalMatrix_dabAr2_acrossBreak {t₁ t₂ : ℤ} (φ₁ φ₂ : ℕ → ℝ) {r : ℕ}
    (hr : (r : ℤ) ≤ t₁ - t₂) (l : ℕ) :
    let e : Fin r ⊕ Fin l ≃ Fin ((t₁ + (l : ℤ)) - (t₁ - (r : ℤ))).toNat :=
      finSumFinEquiv.trans (finCongr (show r + l = ((t₁ + (l : ℤ)) - (t₁ - (r : ℤ))).toNat by
        omega))
    (principalMatrix 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ - (r : ℤ))).submatrix e e =
      Matrix.fromBlocks (tridiagPhi (φ₁ 2) (φ₂ 2) r) (dabBlockUpperRight r l)
        (dabBlockLowerLeft (φ₂ 1) r l) (tridiagPhi (φ₁ 1) (φ₂ 1) l) := by
  intro e; ext a b; rw [Matrix.submatrix_apply, principalMatrix_apply]
  rcases a with i | i <;> rcases b with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, tridiagPhi_apply, e, Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]; have := i.isLt
    split_ifs <;> try (first | rfl | (exfalso; omega))
    · rw [show i.1 - j.1 + 1 = 1 by omega, dabAr2Coeff_one,
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]
    · rw [show i.1 - j.1 + 1 = 2 by omega, dabAr2Coeff_two,
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]
  · simp only [Matrix.fromBlocks_apply₁₂, dabBlockUpperRight_apply, e, Equiv.trans_apply,
      finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; have := i.isLt; split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [Matrix.fromBlocks_apply₂₁, dabBlockLowerLeft_apply, e, Equiv.trans_apply,
      finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; have := j.isLt
    split_ifs <;> try (first | rfl | (exfalso; omega))
    rw [show r + i.1 - j.1 + 1 = 2 by omega, dabAr2Coeff_two, ite_eq_left_iff.mpr fun _ ↦ by omega]
  · simp only [Matrix.fromBlocks_apply₂₂, tridiagPhi_apply, e, Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
    split_ifs <;> try (first | rfl | (exfalso; omega))
    · rw [show r + i.1 - (r + j.1) + 1 = 1 by omega, dabAr2Coeff_one,
        ite_eq_left_iff.mpr fun _ ↦ by omega]
    · rw [show r + i.1 - (r + j.1) + 1 = 2 by omega, dabAr2Coeff_two,
        ite_eq_left_iff.mpr fun _ ↦ by omega]
private lemma dabAr2_explicit_rep_of_lt {t₁ t₂ : ℤ} (φ₁ φ₂ : ℕ → ℝ) {y drift ε : ℤ → ℝ}
    {l : ℕ} (hlt : t₂ < t₁ + (l : ℤ))
    (hy : ∀ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)), y r = drift r +
      dabAr2Coeff t₁ t₂ φ₁ φ₂ 1 r * y (r - 1) + dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 r * y (r - 2) + ε r) :
    y (t₁ + (l : ℤ)) = (∑ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
        principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) r * (drift r + ε r)) +
      principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂ * y t₂ +
      dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 (t₂ + 1) *
        principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1) * y (t₂ - 1) := by
  have hy' : ∀ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
      y r = drift r + (∑ m ∈ Finset.Icc 1 2, dabAr2Coeff t₁ t₂ φ₁ φ₂ m r * y (r - m)) +
        (ε r + ∑ j ∈ Finset.Icc 1 0, (0 : ℕ → ℤ → ℝ) j r * ε (r - j)) := fun r hr ↦ by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero, hy r hr]
    simp only [Nat.cast_one, Nat.cast_ofNat]; ring
  have hrep := arma_explicit_rep_Icc hy' hlt
  simp only [maHessenbergCoeff_zero_ma, obsMaHessenbergCoeff_zero_ma, Finset.sum_const_zero,
    add_zero, zero_mul] at hrep
  rw [homSol_def, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    fundamentalSol_one, fundamentalSol_of_lt _ _ _ hlt,
    show Finset.Icc 1 (2 + 1 - 2) = {1} by decide, Finset.sum_singleton] at hrep
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hrep, Nat.cast_one, Nat.cast_ofNat, show t₂ + 1 - 1 = t₂ by ring,
    show t₂ + 1 - 2 = t₂ - 1 by ring, show 2 - 1 + 1 = 2 by rfl]; ring
/-- Explicit solution representation for DAB-AR(`2; 2`) at `t₁ + l` (`t₂ < t₁`, `l : ℕ`) with
exact regime-2 coefficient `φ₂ 2` at `t₂ + 1`. -/
theorem dabAr2_explicit_rep {t₁ t₂ : ℤ} (ht : t₂ < t₁) (φ₁ φ₂ : ℕ → ℝ) {y drift ε : ℤ → ℝ}
    (l : ℕ) (hy : ∀ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)), y r = drift r +
      dabAr2Coeff t₁ t₂ φ₁ φ₂ 1 r * y (r - 1) + dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 r * y (r - 2) + ε r) :
    y (t₁ + (l : ℤ)) = (∑ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
        principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) r * (drift r + ε r)) +
      principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂ * y t₂ +
      φ₂ 2 * principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1) * y (t₂ - 1) := by
  rw [dabAr2_explicit_rep_of_lt φ₁ φ₂ (by omega) hy, dabAr2Coeff_two,
    ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]
/-- One-break specialization (`t₁ = t₂`) of the explicit DAB-AR(`2; 2`) representation. -/
theorem dabAr2_explicit_rep_oneBreak (t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) {y drift ε : ℤ → ℝ} (l : ℕ)
    (hy : ∀ r ∈ Finset.Icc (t₂ + 1) (t₂ + (l : ℤ)), y r = drift r +
      dabAr2Coeff t₂ t₂ φ₁ φ₂ 1 r * y (r - 1) + dabAr2Coeff t₂ t₂ φ₁ φ₂ 2 r * y (r - 2) + ε r) :
    y (t₂ + (l : ℤ)) = (∑ r ∈ Finset.Icc (t₂ + 1) (t₂ + (l : ℤ)),
        principalDet 2 (dabAr2Coeff t₂ t₂ φ₁ φ₂) (t₂ + (l : ℤ)) r * (drift r + ε r)) +
      principalDet 2 (dabAr2Coeff t₂ t₂ φ₁ φ₂) (t₂ + (l : ℤ)) t₂ * y t₂ +
      φ₂ 1 * principalDet 2 (dabAr2Coeff t₂ t₂ φ₁ φ₂) (t₂ + (l : ℤ)) (t₂ + 1) * y (t₂ - 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [dabAr2_explicit_rep_of_lt φ₁ φ₂ (by omega) hy, dabAr2Coeff_two,
      ite_eq_left_iff.mpr fun _ ↦ by omega]
/-- Counterexample showing that the literal `φ₂ 1` coefficient fails when `t₂ < t₁`. -/
theorem dabAr2_explicit_rep_counterexample :
    let φ₁ : ℕ → ℝ := fun _ ↦ 0
    let φ₂ : ℕ → ℝ := fun i ↦ if i = 1 then (1 / 4 : ℝ) else 0
    let y : ℤ → ℝ := fun r ↦ if r = -1 then 1 else 0
    (∀ r ∈ Finset.Icc (1 : ℤ) 1, y r = 0 + dabAr2Coeff 1 0 φ₁ φ₂ 1 r * y (r - 1) +
        dabAr2Coeff 1 0 φ₁ φ₂ 2 r * y (r - 2) + 0) ∧
      y 1 ≠ (∑ r ∈ Finset.Icc (1 : ℤ) 1, principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 r * (0 + 0)) +
        principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 0 * y 0 +
        φ₂ 1 * principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 1 * y (-1) := by
  intro φ₁ φ₂ y
  refine ⟨fun r hr ↦ by
    have hr1 : r = 1 := by have := Finset.mem_Icc.mp hr; omega
    subst hr1; norm_num [y, dabAr2Coeff, φ₁, φ₂], ?_⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, add_zero, mul_zero, zero_add, principalDet_self]
  norm_num [y, φ₂]

/-! #### 6.1 Stationarity Triangle, Stationary AR(2) Moments, and Time-Varying Variance -/

/-- AR(2) stationarity triangle under
$1 - \phi_1 B - \phi_2 B^2 = (1 - \lambda_1 B)(1 - \lambda_2 B)$ with
$|\lambda_1|, |\lambda_2| < 1$. -/
theorem ar2_stationarity_triangle {φ₁ φ₂ : ℝ} {lam₁ lam₂ : ℂ}
    (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) :
    |φ₂| < 1 ∧ 0 < 1 - φ₂ ∧ 0 < 1 + φ₂ ∧ 0 < 1 - φ₁ - φ₂ ∧ 0 < 1 + φ₁ - φ₂ ∧
      0 < (1 - φ₂) ^ 2 - φ₁ ^ 2 ∧ 0 < (1 + φ₂) * ((1 - φ₂) ^ 2 - φ₁ ^ 2) := by
  have hrhs : (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X) =
      1 - Polynomial.C (lam₁ + lam₂) * Polynomial.X +
        Polynomial.C (lam₁ * lam₂) * Polynomial.X ^ 2 := by simp only [map_add, map_mul]; ring
  have hc1 := congrArg (fun P ↦ P.coeff 1) (hfac.trans hrhs)
  have hc2 := congrArg (fun P ↦ P.coeff 2) (hfac.trans hrhs)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at hc1 hc2; norm_num at hc1 hc2
  have hφ₁ : (φ₁ : ℂ) = lam₁ + lam₂ := by linear_combination -hc1
  have hφ₂ : (φ₂ : ℂ) = -(lam₁ * lam₂) := by linear_combination -hc2
  have hφ₂_abs : |φ₂| < 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real φ₂, hφ₂, norm_neg, norm_mul]
    nlinarith [norm_nonneg lam₁, norm_nonneg lam₂]
  have h1m : 0 < 1 - φ₂ := by linarith [(abs_lt.mp hφ₂_abs).2]
  have h1p : 0 < 1 + φ₂ := by linarith [(abs_lt.mp hφ₂_abs).1]
  have hre1 : φ₁ = lam₁.re + lam₂.re := by simpa using congrArg Complex.re hφ₁
  have him1 : 0 = lam₁.im + lam₂.im := by simpa using congrArg Complex.im hφ₁
  have hre2 : φ₂ = -(lam₁.re * lam₂.re - lam₁.im * lam₂.im) := by simpa using congrArg (·.re) hφ₂
  have him2 : 0 = -(lam₁.re * lam₂.im + lam₁.im * lam₂.re) := by simpa using congrArg (·.im) hφ₂
  have hsub_pos : 0 < 1 - φ₁ - φ₂ ∧ 0 < 1 + φ₁ - φ₂ := by
    by_cases him : lam₁.im = 0
    · have him2' : lam₂.im = 0 := by linarith
      have hr1 := (Complex.abs_re_le_norm lam₁).trans_lt hlam₁
      have hr2 := (Complex.abs_re_le_norm lam₂).trans_lt hlam₂
      rw [show 1 - φ₁ - φ₂ = (1 - lam₁.re) * (1 - lam₂.re) by rw [hre1, hre2, him, him2']; ring,
        show 1 + φ₁ - φ₂ = (1 + lam₁.re) * (1 + lam₂.re) by rw [hre1, hre2, him, him2']; ring]
      exact ⟨mul_pos (by linarith [(abs_lt.mp hr1).2]) (by linarith [(abs_lt.mp hr2).2]),
        mul_pos (by linarith [(abs_lt.mp hr1).1]) (by linarith [(abs_lt.mp hr2).1])⟩
    · have h2im : lam₂.im = -lam₁.im := by linarith
      have h2re : lam₂.re = lam₁.re := sub_eq_zero.mp ((mul_eq_zero.mp
        (show lam₁.im * (lam₂.re - lam₁.re) = 0 by rw [h2im] at him2; linarith)).resolve_left him)
      rw [show 1 - φ₁ - φ₂ = (1 - lam₁.re) ^ 2 + lam₁.im ^ 2 by rw [hre1, hre2, h2im, h2re]; ring,
        show 1 + φ₁ - φ₂ = (1 + lam₁.re) ^ 2 + lam₁.im ^ 2 by rw [hre1, hre2, h2im, h2re]; ring]
      have : 0 < lam₁.im ^ 2 := sq_pos_of_ne_zero him; exact ⟨by positivity, by positivity⟩
  have hsq : 0 < (1 - φ₂) ^ 2 - φ₁ ^ 2 := by
    rw [show (1 - φ₂) ^ 2 - φ₁ ^ 2 = (1 - φ₁ - φ₂) * (1 + φ₁ - φ₂) by ring]
    exact mul_pos hsub_pos.1 hsub_pos.2
  exact ⟨hφ₂_abs, h1m, h1p, hsub_pos.1, hsub_pos.2, hsq, mul_pos h1p hsq⟩

section DabAr2Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Stationary AR(2) variance and lag-1 covariance formulas via the Yule–Walker equations. -/
theorem stationary_ar2_variance_and_lag1_cov [IsProbabilityMeasure μ] {φ₁ φ₂ d σ : ℝ}
    {lam₁ lam₂ : ℂ} (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} (t₂ : ℤ)
    (hy_eq : ∀ ω, y t₂ ω = d + φ₁ * y (t₂ - 1) ω + φ₂ * y (t₂ - 2) ω + σ * e t₂ ω)
    (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ) (he0 : MemLp (e t₂) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : Var[e t₂; μ] = 1) (hcov1 : cov[y (t₂ - 1), e t₂; μ] = 0)
    (hcov2 : cov[y (t₂ - 2), e t₂; μ] = 0) :
    Var[y t₂; μ] = (1 - φ₂) * σ ^ 2 / ((1 + φ₂) * ((1 - φ₂) ^ 2 - φ₁ ^ 2)) ∧
      cov[y t₂, y (t₂ - 1); μ] = (φ₁ / (1 - φ₂)) * Var[y t₂; μ] := by
  obtain ⟨_, h1m, _, _, _, _, hden⟩ := ar2_stationarity_triangle hfac hlam₁ hlam₂
  let Z : Ω → ℝ := (fun ω ↦ φ₁ * y (t₂ - 1) ω) + fun ω ↦ φ₂ * y (t₂ - 2) ω
  let E : Ω → ℝ := fun ω ↦ σ * e t₂ ω
  have hZ : MemLp Z 2 μ := (hy1.const_mul φ₁).add (hy2.const_mul φ₂)
  have hE : MemLp E 2 μ := he0.const_mul σ
  have hy_fun : y t₂ = fun ω ↦ d + (Z + E) ω := by
    ext ω; simp only [Pi.add_apply, Z, E]; linarith [hy_eq ω]
  have hcovZE : cov[Z, E; μ] = 0 := by
    rw [covariance_add_left (hy1.const_mul φ₁) (hy2.const_mul φ₂) hE]; dsimp only [E]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, hcov1, hcov2]; ring
  have hYW1 : cov[y t₂, y (t₂ - 1); μ] = φ₁ * Var[y t₂; μ] + φ₂ * cov[y t₂, y (t₂ - 1); μ] := by
    nth_rw 1 [hy_fun]
    rw [covariance_const_add_left ((hZ.add hE).integrable one_le_two),
      covariance_add_left hZ hE hy1, covariance_add_left (hy1.const_mul φ₁) (hy2.const_mul φ₂) hy1]
    dsimp only [E]
    rw [covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left,
      covariance_self hy1.aemeasurable, covariance_comm (y (t₂ - 2)) (y (t₂ - 1)),
      covariance_comm (e t₂) (y (t₂ - 1)), hstat_v1, hstat_c, hcov1]; ring
  have hYW2 : Var[y t₂; μ] =
      (φ₁ ^ 2 + φ₂ ^ 2) * Var[y t₂; μ] + 2 * φ₁ * φ₂ * cov[y t₂, y (t₂ - 1); μ] + σ ^ 2 := by
    nth_rw 1 [hy_fun]
    rw [variance_const_add (hZ.add hE).aestronglyMeasurable, variance_add hZ hE, hcovZE, mul_zero,
      add_zero, variance_add (hy1.const_mul φ₁) (hy2.const_mul φ₂)]; dsimp only [E]
    rw [variance_const_mul, variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, hstat_v1, hstat_v2, hstat_c, he_var]; ring
  have hlin : (1 - φ₂) * cov[y t₂, y (t₂ - 1); μ] = φ₁ * Var[y t₂; μ] := by linarith
  have hcomb : (1 + φ₂) * ((1 - φ₂) ^ 2 - φ₁ ^ 2) * Var[y t₂; μ] = (1 - φ₂) * σ ^ 2 := by
    linear_combination (1 - φ₂) * hYW2 + (2 * φ₁ * φ₂) * hlin
  refine ⟨(eq_div_iff hden.ne').mpr (by linarith), ?_⟩
  have h1m_ne : 1 - φ₂ ≠ 0 := h1m.ne'; field_simp [h1m_ne]; linarith
/-- Regime-1 variance weight $A_{t_1 + l} = \sum_{r=1}^l \xi^2(t_1 + l, t_1 + r)$. -/
noncomputable def dabAr2VarA (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 l, (principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ + (r : ℤ))) ^ 2
/-- Definitional expansion of `dabAr2VarA`. -/
theorem dabAr2VarA_def (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : dabAr2VarA t₁ t₂ φ₁ φ₂ l =
    ∑ r ∈ Finset.Icc 1 l,
      (principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ + (r : ℤ))) ^ 2 := rfl
@[simp, grind =]
theorem dabAr2VarA_zero (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) : dabAr2VarA t₁ t₂ φ₁ φ₂ 0 = 0 := by
  simp [dabAr2VarA_def]
/-- Regime-2 variance weight $B_{t_1 + l} = \sum_{r=0}^{t_1 - t_2 - 1} \xi^2(t_1 + l, t_1 - r)$. -/
noncomputable def dabAr2VarB (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc (0 : ℤ) (t₁ - t₂ - 1),
    (principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ - r)) ^ 2
/-- Definitional expansion of `dabAr2VarB`. -/
theorem dabAr2VarB_def (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : dabAr2VarB t₁ t₂ φ₁ φ₂ l =
    ∑ r ∈ Finset.Icc (0 : ℤ) (t₁ - t₂ - 1),
      (principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₁ - r)) ^ 2 := rfl
@[simp, grind =]
theorem dabAr2VarB_self (t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : dabAr2VarB t₂ t₂ φ₁ φ₂ l = 0 := by
  rw [dabAr2VarB_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
/-- Regime-3 variance weight $C_{t_1 + l}$ (with exact regime-2 coefficient $\phi_{2,2}$). -/
noncomputable def dabAr2VarC (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : ℝ :=
  let ξ0 := principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂
  let ξ1 := principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1)
  ((1 - φ₂ 3) * (ξ0 ^ 2 + (φ₂ 2) ^ 2 * ξ1 ^ 2) + 2 * φ₁ 3 * ξ0 * (φ₂ 2 * ξ1)) /
    ((1 + φ₂ 3) * ((1 - φ₂ 3) ^ 2 - (φ₁ 3) ^ 2))
/-- Definitional expansion of `dabAr2VarC`. -/
theorem dabAr2VarC_def (t₁ t₂ : ℤ) (φ₁ φ₂ : ℕ → ℝ) (l : ℕ) : dabAr2VarC t₁ t₂ φ₁ φ₂ l =
    ((1 - φ₂ 3) * ((principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂) ^ 2 +
        (φ₂ 2) ^ 2 * (principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1)) ^ 2) +
      2 * φ₁ 3 * principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂ *
        (φ₂ 2 * principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1))) /
    ((1 + φ₂ 3) * ((1 - φ₂ 3) ^ 2 - (φ₁ 3) ^ 2)) := rfl
private lemma variance_weighted_uncorr_sum [IsFiniteMeasure μ] (S : Finset ℤ) (w : ℤ → ℝ)
    (e : ℤ → Ω → ℝ) (he : ∀ r ∈ S, MemLp (e r) 2 μ) (hvar : ∀ r ∈ S, Var[e r; μ] = 1)
    (hcov : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ → cov[e r₁, e r₂; μ] = 0) :
    Var[fun ω ↦ ∑ r ∈ S, w r * e r ω; μ] = ∑ r ∈ S, (w r) ^ 2 := by
  rw [variance_fun_sum' (fun r hr ↦ (he r hr).const_mul (w r))]
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
  rw [Finset.sum_eq_single r₁ (fun r₂ hr₂ hne ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov r₁ hr₁ r₂ hr₂ hne.symm,
        mul_zero, mul_zero]) (fun h ↦ False.elim (h hr₁)),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self (he r₁ hr₁).aemeasurable, hvar r₁ hr₁]; ring
private lemma dabAr2_variance_core [IsProbabilityMeasure μ] {t₁ t₂ : ℤ} (ht : t₂ ≤ t₁)
    (φ₁ φ₂ d σ : ℕ → ℝ) {lam₁ lam₂ : ℂ}
    (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} (l : ℕ)
    (hy_rep : ∀ ω, y (t₁ + (l : ℤ)) ω = (∑ r ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
        principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) r *
          (dabAr2Drift t₁ t₂ d r + dabAr2Sigma t₁ t₂ σ r * e r ω)) +
      principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) t₂ * y t₂ ω +
      φ₂ 2 * principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) (t₂ + 1) * y (t₂ - 1) ω)
    (hy_t₂ : ∀ ω, y t₂ ω = d 3 + φ₁ 3 * y (t₂ - 1) ω + φ₂ 3 * y (t₂ - 2) ω + σ 3 * e t₂ ω)
    (hy0 : MemLp (y t₂) 2 μ) (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ)
    (he_mem : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), MemLp (e r) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), Var[e r; μ] = 1)
    (he_uncorr : ∀ r₁ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
      ∀ r₂ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)), r₁ ≠ r₂ → cov[e r₁, e r₂; μ] = 0)
    (hcausal : ∀ s ∈ Finset.Icc (t₂ - 2) t₂, ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)),
      s < r → cov[y s, e r; μ] = 0) :
    Var[y (t₁ + (l : ℤ)); μ] = dabAr2VarA t₁ t₂ φ₁ φ₂ l * (σ 1) ^ 2 +
      dabAr2VarB t₁ t₂ φ₁ φ₂ l * (σ 2) ^ 2 + dabAr2VarC t₁ t₂ φ₁ φ₂ l * (σ 3) ^ 2 := by
  let Sset : Finset ℤ := Finset.Icc (t₂ + 1) (t₁ + (l : ℤ))
  let ξ (r : ℤ) : ℝ := principalDet 2 (dabAr2Coeff t₁ t₂ φ₁ φ₂) (t₁ + (l : ℤ)) r
  let innPart : Ω → ℝ := fun ω ↦ ∑ r ∈ Sset, (ξ r * dabAr2Sigma t₁ t₂ σ r) * e r ω
  let homPart : Ω → ℝ := (fun ω ↦ ξ t₂ * y t₂ ω) + fun ω ↦ (φ₂ 2 * ξ (t₂ + 1)) * y (t₂ - 1) ω
  have hSsub : ∀ r ∈ Sset, r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)) := fun r hr ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hy_decomp : y (t₁ + (l : ℤ)) =
      fun ω ↦ (∑ r ∈ Sset, ξ r * dabAr2Drift t₁ t₂ d r) + (innPart + homPart) ω := by
    ext ω; rw [hy_rep ω]; simp only [Pi.add_apply, innPart, homPart, ξ, Sset]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]; ring
  have hinn_mem : MemLp innPart 2 μ := by
    rw [show innPart = ∑ r ∈ Sset, fun ω ↦ (ξ r * dabAr2Sigma t₁ t₂ σ r) * e r ω from by
      ext ω; simp [innPart]]
    exact memLp_finsetSum' Sset fun r hr ↦ (he_mem r (hSsub r hr)).const_mul _
  have hhom_mem : MemLp homPart 2 μ := (hy0.const_mul _).add (hy1.const_mul _)
  have hcov_ih : cov[innPart, homPart; μ] = 0 := by
    dsimp only [innPart]
    rw [covariance_fun_sum_left' (fun r hr ↦ (he_mem r (hSsub r hr)).const_mul _) hhom_mem]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_mem := hSsub r hr; have hrt₂ : t₂ < r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [covariance_add_right ((he_mem r hr_mem).const_mul _) (hy0.const_mul _) (hy1.const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_comm (e r) (y t₂), covariance_comm (e r) (y (t₂ - 1)),
      hcausal t₂ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) r hr_mem hrt₂,
      hcausal (t₂ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) r hr_mem (by omega)]; ring
  have hVar_inn : Var[innPart; μ] =
      dabAr2VarA t₁ t₂ φ₁ φ₂ l * (σ 1) ^ 2 + dabAr2VarB t₁ t₂ φ₁ φ₂ l * (σ 2) ^ 2 := by
    rw [variance_weighted_uncorr_sum Sset (fun r ↦ ξ r * dabAr2Sigma t₁ t₂ σ r) e
        (fun r hr ↦ he_mem r (hSsub r hr)) (fun r hr ↦ he_var r (hSsub r hr)) he_uncorr,
      show Sset = Finset.Icc (t₂ + 1) t₁ ∪ Finset.Icc (t₁ + 1) (t₁ + (l : ℤ)) from by
        ext r; simp only [Sset, Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega), add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [dabAr2VarA_def, Finset.sum_mul]
      refine Finset.sum_nbij' (fun r : ℤ ↦ (r - t₁).toNat) (fun k : ℕ ↦ t₁ + (k : ℤ))
        (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ by omega) fun r hr ↦ by
          have := Finset.mem_Icc.mp hr
          rw [dabAr2Sigma_of_gt t₁ t₂ σ (by omega), mul_pow,
            show t₁ + (((r - t₁).toNat : ℕ) : ℤ) = r by omega]
    · rw [dabAr2VarB_def, Finset.sum_mul]
      refine Finset.sum_nbij' (fun r : ℤ ↦ t₁ - r) (fun k : ℤ ↦ t₁ - k)
        (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun r hr ↦ by
          have := Finset.mem_Icc.mp hr
          rw [dabAr2Sigma_of_mid t₁ t₂ σ this.2 (by omega), mul_pow, show t₁ - (t₁ - r) = r by ring]
  have hVar_hom : Var[homPart; μ] = dabAr2VarC t₁ t₂ φ₁ φ₂ l * (σ 3) ^ 2 := by
    obtain ⟨_, h1m, _, _, _, _, hden⟩ := ar2_stationarity_triangle hfac hlam₁ hlam₂
    have ht₂ : t₂ ∈ Finset.Icc t₂ (t₁ + (l : ℤ)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    obtain ⟨hvar, hcov⟩ := stationary_ar2_variance_and_lag1_cov hfac hlam₁ hlam₂ t₂ hy_t₂ hy1 hy2
      (he_mem t₂ ht₂) hstat_v1 hstat_v2 hstat_c (he_var t₂ ht₂)
      (hcausal (t₂ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t₂ ht₂ (by omega))
      (hcausal (t₂ - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t₂ ht₂ (by omega))
    rw [variance_add (hy0.const_mul _) (hy1.const_mul _), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right, hstat_v1, hcov, hvar, dabAr2VarC_def]
    dsimp only [ξ]
    have h1m_ne : 1 - φ₂ 3 ≠ 0 := h1m.ne'
    have hden_ne : (1 + φ₂ 3) * ((1 - φ₂ 3) ^ 2 - (φ₁ 3) ^ 2) ≠ 0 := hden.ne'
    field_simp [h1m_ne, hden_ne]; ring
  rw [hy_decomp, variance_const_add (hinn_mem.add hhom_mem).aestronglyMeasurable,
    variance_add hinn_mem hhom_mem, hcov_ih, mul_zero, add_zero, hVar_inn, hVar_hom]
/-- Time-varying unconditional variance of DAB-AR(`2; 2`) at `t₁ + l` (`t₂ < t₁`, `l : ℕ`). -/
theorem dabAr2_variance [IsProbabilityMeasure μ] {t₁ t₂ : ℤ} (ht : t₂ < t₁) (φ₁ φ₂ d σ : ℕ → ℝ)
    {lam₁ lam₂ : ℂ} (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} (l : ℕ)
    (hy_eq : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), ∀ ω,
      y r ω = dabAr2Drift t₁ t₂ d r + dabAr2Coeff t₁ t₂ φ₁ φ₂ 1 r * y (r - 1) ω +
        dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 r * y (r - 2) ω + dabAr2Sigma t₁ t₂ σ r * e r ω)
    (hy0 : MemLp (y t₂) 2 μ) (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ)
    (he_mem : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), MemLp (e r) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), Var[e r; μ] = 1)
    (he_uncorr : ∀ r₁ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
      ∀ r₂ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)), r₁ ≠ r₂ → cov[e r₁, e r₂; μ] = 0)
    (hcausal : ∀ s ∈ Finset.Icc (t₂ - 2) t₂, ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)),
      s < r → cov[y s, e r; μ] = 0) :
    Var[y (t₁ + (l : ℤ)); μ] = dabAr2VarA t₁ t₂ φ₁ φ₂ l * (σ 1) ^ 2 +
      dabAr2VarB t₁ t₂ φ₁ φ₂ l * (σ 2) ^ 2 + dabAr2VarC t₁ t₂ φ₁ φ₂ l * (σ 3) ^ 2 :=
  dabAr2_variance_core ht.le φ₁ φ₂ d σ hfac hlam₁ hlam₂ l
    (fun ω ↦ dabAr2_explicit_rep ht φ₁ φ₂ (y := fun r ↦ y r ω) (drift := dabAr2Drift t₁ t₂ d)
      (ε := fun r ↦ dabAr2Sigma t₁ t₂ σ r * e r ω) l fun r hr ↦ hy_eq r
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩)
        ω)
    (fun ω ↦ by
      simpa only [dabAr2Drift_def, dabAr2Coeff_one, dabAr2Coeff_two, dabAr2Sigma_def,
        not_lt_of_ge ht.le, lt_irrefl, ↓reduceIte] using
        hy_eq t₂ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ω)
    hy0 hy1 hy2 he_mem hstat_v1 hstat_v2 hstat_c he_var he_uncorr hcausal
/-- One-break specialization (`t₁ = t₂`, `φ₂ 1 = φ₂ 2`, `σ 1 = σ 2`) of DAB-AR(`2; 2`) variance. -/
theorem dabAr2_variance_oneBreak [IsProbabilityMeasure μ] (t₂ : ℤ) (φ₁ φ₂ d σ : ℕ → ℝ)
    (hφ₂ : φ₂ 1 = φ₂ 2) (hσ : σ 1 = σ 2) {lam₁ lam₂ : ℂ}
    (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} (l : ℕ)
    (hy_eq : ∀ r ∈ Finset.Icc t₂ (t₂ + (l : ℤ)), ∀ ω,
      y r ω = dabAr2Drift t₂ t₂ d r + dabAr2Coeff t₂ t₂ φ₁ φ₂ 1 r * y (r - 1) ω +
        dabAr2Coeff t₂ t₂ φ₁ φ₂ 2 r * y (r - 2) ω + dabAr2Sigma t₂ t₂ σ r * e r ω)
    (hy0 : MemLp (y t₂) 2 μ) (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ)
    (he_mem : ∀ r ∈ Finset.Icc t₂ (t₂ + (l : ℤ)), MemLp (e r) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : ∀ r ∈ Finset.Icc t₂ (t₂ + (l : ℤ)), Var[e r; μ] = 1)
    (he_uncorr : ∀ r₁ ∈ Finset.Icc (t₂ + 1) (t₂ + (l : ℤ)),
      ∀ r₂ ∈ Finset.Icc (t₂ + 1) (t₂ + (l : ℤ)), r₁ ≠ r₂ → cov[e r₁, e r₂; μ] = 0)
    (hcausal : ∀ s ∈ Finset.Icc (t₂ - 2) t₂, ∀ r ∈ Finset.Icc t₂ (t₂ + (l : ℤ)),
      s < r → cov[y s, e r; μ] = 0) :
    dabAr2VarB t₂ t₂ φ₁ φ₂ l = 0 ∧ Var[y (t₂ + (l : ℤ)); μ] =
      dabAr2VarA t₂ t₂ φ₁ φ₂ l * (σ 2) ^ 2 + dabAr2VarC t₂ t₂ φ₁ φ₂ l * (σ 3) ^ 2 := by
  have hcore := dabAr2_variance_core le_rfl φ₁ φ₂ d σ hfac hlam₁ hlam₂ l
    (fun ω ↦ by
      have hrep := dabAr2_explicit_rep_oneBreak t₂ φ₁ φ₂ (y := fun r ↦ y r ω)
        (drift := dabAr2Drift t₂ t₂ d) (ε := fun r ↦ dabAr2Sigma t₂ t₂ σ r * e r ω) l fun r hr ↦
          hy_eq r (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
            (Finset.mem_Icc.mp hr).2⟩) ω
      rwa [hφ₂] at hrep)
    (fun ω ↦ by
      simpa only [dabAr2Drift_def, dabAr2Coeff_one, dabAr2Coeff_two, dabAr2Sigma_def,
        lt_irrefl, ↓reduceIte] using hy_eq t₂ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ω)
    hy0 hy1 hy2 he_mem hstat_v1 hstat_v2 hstat_c he_var he_uncorr hcausal
  rw [dabAr2VarB_self, zero_mul, add_zero, hσ] at hcore; exact ⟨dabAr2VarB_self t₂ φ₁ φ₂ l, hcore⟩
/-- Zero-break specialization (`t₁ = t₂`, `l = 0`), recovering the stationary AR(2) variance. -/
theorem dabAr2_variance_zeroBreak [IsProbabilityMeasure μ] (t₂ : ℤ) (φ₁ φ₂ d σ : ℕ → ℝ)
    {lam₁ lam₂ : ℂ} (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ}
    (hy_eq : ∀ ω, y t₂ ω = dabAr2Drift t₂ t₂ d t₂ + dabAr2Coeff t₂ t₂ φ₁ φ₂ 1 t₂ * y (t₂ - 1) ω +
      dabAr2Coeff t₂ t₂ φ₁ φ₂ 2 t₂ * y (t₂ - 2) ω + dabAr2Sigma t₂ t₂ σ t₂ * e t₂ ω)
    (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ) (he0 : MemLp (e t₂) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : Var[e t₂; μ] = 1) (hcov1 : cov[y (t₂ - 1), e t₂; μ] = 0)
    (hcov2 : cov[y (t₂ - 2), e t₂; μ] = 0) :
    dabAr2VarA t₂ t₂ φ₁ φ₂ 0 = 0 ∧ dabAr2VarB t₂ t₂ φ₁ φ₂ 0 = 0 ∧
      Var[y t₂; μ] = (1 - φ₂ 3) * (σ 3) ^ 2 / ((1 + φ₂ 3) * ((1 - φ₂ 3) ^ 2 - (φ₁ 3) ^ 2)) :=
  ⟨dabAr2VarA_zero _ _ _ _, dabAr2VarB_self _ _ _ _,
    (stationary_ar2_variance_and_lag1_cov hfac hlam₁ hlam₂ t₂ (fun ω ↦ by
      simpa only [dabAr2Drift_def, dabAr2Coeff_one, dabAr2Coeff_two, dabAr2Sigma_def,
        lt_irrefl, ↓reduceIte] using hy_eq ω)
      hy1 hy2 he0 hstat_v1 hstat_v2 hstat_c he_var hcov1 hcov2).1⟩
private lemma sum_bool_flip_zero (i : Fin 4) {g : (Fin 4 → Bool) → ℝ}
    (hg : ∀ ω, g (Function.update ω i (!ω i)) = -g ω) : ∑ ω : Fin 4 → Bool, g ω = 0 := by
  let f : (Fin 4 → Bool) → (Fin 4 → Bool) := fun ω ↦ Function.update ω i (!ω i)
  have hf : Function.Involutive f := fun ω ↦ by ext j; by_cases h : j = i <;> simp [f, h]
  have hsum := hf.bijective.sum_comp g
  simp_rw [show ∀ ω, g (f ω) = -g ω from hg, Finset.sum_neg_distrib] at hsum; linarith
/-- Non-degenerate probability-space witness and erratum counterexample for the DAB-AR(`2; 2`)
variance formula on uniform `Ω = Fin 4 → Bool` (`Var[y 1; μ] = 1 ≠ 17 / 16`). -/
theorem dabAr2_variance_counterexample :
    let μ : Measure (Fin 4 → Bool) := ((16 : ENNReal)⁻¹) • Measure.count
    let φ₁ : ℕ → ℝ := fun _ ↦ 0
    let φ₂ : ℕ → ℝ := fun i ↦ if i = 1 then (1 / 4 : ℝ) else 0
    let σ : ℕ → ℝ := fun _ ↦ 1
    let sign : Fin 4 → (Fin 4 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else -1
    let e : ℤ → (Fin 4 → Bool) → ℝ := fun r ↦ sign ⟨min (r + 2).toNat 3, by omega⟩
    IsProbabilityMeasure μ ∧ Var[e 1; μ] = 1 ∧
      dabAr2VarA 1 0 φ₁ φ₂ 0 * (σ 1) ^ 2 + dabAr2VarB 1 0 φ₁ φ₂ 0 * (σ 2) ^ 2 +
          dabAr2VarC 1 0 φ₁ φ₂ 0 * (σ 3) ^ 2 = 1 ∧
      Var[e 1; μ] ≠ dabAr2VarA 1 0 φ₁ φ₂ 0 * (σ 1) ^ 2 + dabAr2VarB 1 0 φ₁ φ₂ 0 * (σ 2) ^ 2 +
          (((1 - φ₂ 3) * ((principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 0) ^ 2 +
              (φ₂ 1) ^ 2 * (principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 1) ^ 2) +
            2 * φ₁ 3 * principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 0 *
              (φ₂ 1 * principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 1)) /
          ((1 + φ₂ 3) * ((1 - φ₂ 3) ^ 2 - (φ₁ 3) ^ 2))) * (σ 3) ^ 2 := by
  intro μ φ₁ φ₂ σ sign e
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hint (f : (Fin 4 → Bool) → ℝ) : ∫ ω, f ω ∂μ = (16 : ℝ)⁻¹ * ∑ ω, f ω := by
    simp [μ, integral_smul_measure, integral_count]
  have hmem (f : (Fin 4 → Bool) → ℝ) : MemLp f 2 μ := MemLp.of_discrete
  have hrad_int (i : Fin 4) : ∫ ω, sign i ω ∂μ = 0 := by
    rw [hint, sum_bool_flip_zero i fun ω ↦ by simp [sign]; cases ω i <;> norm_num, mul_zero]
  have hrad_var (i : Fin 4) : Var[sign i; μ] = 1 := by
    rw [variance_eq_integral (hmem _).aemeasurable, hrad_int i]
    simp_rw [show ∀ ω, (sign i ω - 0) ^ 2 = 1 from fun ω ↦ by dsimp [sign]; cases ω i <;> norm_num]
    rw [hint, Finset.sum_const, Finset.card_univ]; norm_num
  have hrad_cov (i j : Fin 4) (hij : i ≠ j) : cov[sign i, sign j; μ] = 0 := by
    rw [covariance_eq_sub (hmem _) (hmem _), hrad_int i, hrad_int j, mul_zero, sub_zero, hint,
      sum_bool_flip_zero i fun ω ↦ by
        simp only [Pi.mul_apply, sign, Function.update_self, Function.update_of_ne hij.symm]
        cases ω i <;> cases ω j <;> norm_num, mul_zero]
  have hvar_eq := dabAr2_variance (μ := μ) (by omega : (0 : ℤ) < 1) φ₁ φ₂ (fun _ ↦ 0) σ
    (by simp [φ₁, φ₂] : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
      Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C (0 : ℂ) * Polynomial.X) * (1 - Polynomial.C (0 : ℂ) * Polynomial.X))
    (by simp) (by simp) (y := e) (e := e) 0
    (fun r hr ω ↦ by
      rcases (show r = 0 ∨ r = 1 by have := Finset.mem_Icc.mp hr; omega) with rfl | rfl <;>
        simp [dabAr2Drift, dabAr2Coeff, dabAr2Sigma, φ₁, φ₂, σ])
    (hmem _) (hmem _) (hmem _) (fun _ _ ↦ hmem _) (by simp only [e, hrad_var])
    (by simp only [e, hrad_var])
    (by dsimp only [e]; rw [hrad_cov _ _ (by decide), hrad_cov _ _ (by decide)])
    (fun _ _ ↦ hrad_var _) (fun r₁ hr₁ r₂ hr₂ _ ↦ by
      exfalso; have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
    (fun s hs r hr hsr ↦ hrad_cov _ _ fun h ↦ by
      have := Finset.mem_Icc.mp hs; have := Finset.mem_Icc.mp hr
      have := congrArg Fin.val h; dsimp at this; omega)
  have he1_var : Var[e 1; μ] = 1 := hrad_var _
  have hξ10 : principalDet 2 (dabAr2Coeff 1 0 φ₁ φ₂) 1 0 = 0 := by
    rw [show (1 : ℤ) = 0 + 1 by rfl, principalDet_one_step]; norm_num [dabAr2Coeff, φ₁]
  have hB1 : dabAr2VarB 1 0 φ₁ φ₂ 0 = 1 := by rw [dabAr2VarB_def]; norm_num [principalDet_self]
  refine ⟨hprob, he1_var, by simpa [he1_var] using hvar_eq.symm, ?_⟩
  rw [he1_var, dabAr2VarA_zero, hB1, hξ10, principalDet_self]; norm_num [φ₁, φ₂, σ]

/-! #### 6.2 Time-Varying Persistence -/

/-- Second-order (variance) shock persistence $P(x \mid e) = \mathrm{Var}(x) / \mathrm{Var}(e)$. -/
noncomputable def secondOrderPersistence (x e : Ω → ℝ) (μ : Measure Ω) : ℝ := Var[x; μ] / Var[e; μ]
/-- Definitional expansion of `secondOrderPersistence`. -/
theorem secondOrderPersistence_def (x e : Ω → ℝ) (μ : Measure Ω) :
    secondOrderPersistence x e μ = Var[x; μ] / Var[e; μ] := rfl
/-- First-order (mean) persistence $\mathbb{E}[x] / \varphi$ relative to drift $\varphi$. -/
noncomputable def firstOrderPersistence (x : Ω → ℝ) (d : ℝ) (μ : Measure Ω) : ℝ := (∫ ω, x ω ∂μ) / d
/-- Definitional expansion of `firstOrderPersistence`. -/
theorem firstOrderPersistence_def (x : Ω → ℝ) (d : ℝ) (μ : Measure Ω) :
    firstOrderPersistence x d μ = (∫ ω, x ω ∂μ) / d := rfl
/-- Zero-frequency spectral density $S_0 = \sigma^2 / (2\pi (1 - \phi_1 - \phi_2)^2)$ of a
time-invariant AR(2) process (Cogley and Sargent, 2002). -/
noncomputable def ar2ZeroFreqSpectrum (φ₁ φ₂ σSq : ℝ) : ℝ := σSq / (2 * Real.pi * (1 - φ₁ - φ₂) ^ 2)
/-- Definitional expansion of `ar2ZeroFreqSpectrum`. -/
theorem ar2ZeroFreqSpectrum_def (φ₁ φ₂ σSq : ℝ) :
    ar2ZeroFreqSpectrum φ₁ φ₂ σSq = σSq / (2 * Real.pi * (1 - φ₁ - φ₂) ^ 2) := rfl
/-- White noise achieves second-order persistence `1` whenever `Var[e; μ] > 0`. -/
theorem secondOrderPersistence_self {e : Ω → ℝ} (hpos : 0 < Var[e; μ]) :
    secondOrderPersistence e e μ = 1 := by rw [secondOrderPersistence_def, div_self hpos.ne']
/-- Second-order persistence is at least `1` for uncorrelated `y + e` with `Var[e; μ] > 0`. -/
theorem secondOrderPersistence_ge_one_of_add_uncorr [IsFiniteMeasure μ] {y e : Ω → ℝ}
    (hy : MemLp y 2 μ) (he : MemLp e 2 μ) (hcov : cov[y, e; μ] = 0) (hpos : 0 < Var[e; μ]) :
    1 ≤ secondOrderPersistence (fun ω ↦ y ω + e ω) e μ := by
  rw [secondOrderPersistence_def, variance_fun_add hy he, hcov, mul_zero, add_zero,
    le_div_iff₀ hpos, one_mul]; linarith [variance_nonneg y μ]
/-- Positivity of the AR(2) zero-frequency spectral density under the stationarity condition. -/
theorem ar2ZeroFreqSpectrum_pos {φ₁ φ₂ σSq : ℝ} {lam₁ lam₂ : ℂ}
    (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) (hσ : 0 < σSq) :
    0 < ar2ZeroFreqSpectrum φ₁ φ₂ σSq := by
  obtain ⟨_, _, _, hsub, _, _, _⟩ := ar2_stationarity_triangle hfac hlam₁ hlam₂
  exact div_pos hσ (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hsub))
/-- Time-varying second-order persistence of DAB-AR(`2; 2`) (`1 ≤ l`, `σ 1 ≠ 0`). -/
theorem dabAr2_secondOrderPersistence [IsProbabilityMeasure μ] {t₁ t₂ : ℤ} (ht : t₂ < t₁)
    (φ₁ φ₂ d σ : ℕ → ℝ) (hσ₁ : σ 1 ≠ 0) {lam₁ lam₂ : ℂ}
    (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ 3 : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ 3 : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hy_eq : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), ∀ ω,
      y r ω = dabAr2Drift t₁ t₂ d r + dabAr2Coeff t₁ t₂ φ₁ φ₂ 1 r * y (r - 1) ω +
        dabAr2Coeff t₁ t₂ φ₁ φ₂ 2 r * y (r - 2) ω + dabAr2Sigma t₁ t₂ σ r * e r ω)
    (hy0 : MemLp (y t₂) 2 μ) (hy1 : MemLp (y (t₂ - 1)) 2 μ) (hy2 : MemLp (y (t₂ - 2)) 2 μ)
    (he_mem : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), MemLp (e r) 2 μ)
    (hstat_v1 : Var[y (t₂ - 1); μ] = Var[y t₂; μ]) (hstat_v2 : Var[y (t₂ - 2); μ] = Var[y t₂; μ])
    (hstat_c : cov[y (t₂ - 1), y (t₂ - 2); μ] = cov[y t₂, y (t₂ - 1); μ])
    (he_var : ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)), Var[e r; μ] = 1)
    (he_uncorr : ∀ r₁ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)),
      ∀ r₂ ∈ Finset.Icc (t₂ + 1) (t₁ + (l : ℤ)), r₁ ≠ r₂ → cov[e r₁, e r₂; μ] = 0)
    (hcausal : ∀ s ∈ Finset.Icc (t₂ - 2) t₂, ∀ r ∈ Finset.Icc t₂ (t₁ + (l : ℤ)),
      s < r → cov[y s, e r; μ] = 0) :
    secondOrderPersistence (y (t₁ + (l : ℤ)))
        (fun ω ↦ dabAr2Sigma t₁ t₂ σ (t₁ + (l : ℤ)) * e (t₁ + (l : ℤ)) ω) μ =
      dabAr2VarA t₁ t₂ φ₁ φ₂ l + dabAr2VarB t₁ t₂ φ₁ φ₂ l * ((σ 2) ^ 2 / (σ 1) ^ 2) +
        dabAr2VarC t₁ t₂ φ₁ φ₂ l * ((σ 3) ^ 2 / (σ 1) ^ 2) := by
  have hvar := dabAr2_variance ht φ₁ φ₂ d σ hfac hlam₁ hlam₂ l hy_eq hy0 hy1 hy2 he_mem hstat_v1
    hstat_v2 hstat_c he_var he_uncorr hcausal
  have hveps : Var[fun ω ↦ dabAr2Sigma t₁ t₂ σ (t₁ + (l : ℤ)) * e (t₁ + (l : ℤ)) ω; μ] =
      (σ 1) ^ 2 := by
    rw [dabAr2Sigma_of_gt t₁ t₂ σ (by omega), variance_const_mul,
      he_var (t₁ + (l : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), mul_one]
  rw [secondOrderPersistence_def, hvar, hveps]
  have hσ1_sq : (σ 1) ^ 2 ≠ 0 := pow_ne_zero 2 hσ₁; field_simp [hσ1_sq]
/-- First-order (mean) persistence of a stationary AR(2) process with nonzero drift `d` and
zero-mean innovation equals `(1 - φ₁ - φ₂)⁻¹`. -/
theorem stationary_ar2_firstOrderPersistence [IsProbabilityMeasure μ] {φ₁ φ₂ d σ : ℝ} (hd : d ≠ 0)
    {lam₁ lam₂ : ℂ} (hfac : (1 : Polynomial ℂ) - Polynomial.C (φ₁ : ℂ) * Polynomial.X -
        Polynomial.C (φ₂ : ℂ) * Polynomial.X ^ 2 =
      (1 - Polynomial.C lam₁ * Polynomial.X) * (1 - Polynomial.C lam₂ * Polynomial.X))
    (hlam₁ : ‖lam₁‖ < 1) (hlam₂ : ‖lam₂‖ < 1) {y e : ℤ → Ω → ℝ} (t₂ : ℤ)
    (hy_eq : ∀ ω, y t₂ ω = d + φ₁ * y (t₂ - 1) ω + φ₂ * y (t₂ - 2) ω + σ * e t₂ ω)
    (hy1 : Integrable (y (t₂ - 1)) μ) (hy2 : Integrable (y (t₂ - 2)) μ) (he0 : Integrable (e t₂) μ)
    (hmean1 : ∫ ω, y (t₂ - 1) ω ∂μ = ∫ ω, y t₂ ω ∂μ)
    (hmean2 : ∫ ω, y (t₂ - 2) ω ∂μ = ∫ ω, y t₂ ω ∂μ) (he_mean : ∫ ω, e t₂ ω ∂μ = 0) :
    firstOrderPersistence (y t₂) d μ = (1 - φ₁ - φ₂)⁻¹ := by
  obtain ⟨_, _, _, hsub, _, _, _⟩ := ar2_stationarity_triangle hfac hlam₁ hlam₂
  have h12 : Integrable (fun ω ↦ d + φ₁ * y (t₂ - 1) ω) μ :=
    (integrable_const d).add (hy1.const_mul φ₁)
  have h123 : Integrable (fun ω ↦ d + φ₁ * y (t₂ - 1) ω + φ₂ * y (t₂ - 2) ω) μ :=
    h12.add (hy2.const_mul φ₂)
  have hint : ∫ ω, y t₂ ω ∂μ =
      d + φ₁ * (∫ ω, y (t₂ - 1) ω ∂μ) + φ₂ * (∫ ω, y (t₂ - 2) ω ∂μ) + σ * (∫ ω, e t₂ ω ∂μ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hy_eq), integral_add h123 (he0.const_mul σ),
      integral_add h12 (hy2.const_mul φ₂), integral_add (integrable_const d) (hy1.const_mul φ₁),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [hmean1, hmean2, he_mean, mul_zero, add_zero] at hint
  rw [firstOrderPersistence_def, div_eq_iff hd, eq_inv_mul_iff_mul_eq₀ hsub.ne']; linarith
end DabAr2Moments
end DabAr2
end Papers.arxiv_2110_06168
