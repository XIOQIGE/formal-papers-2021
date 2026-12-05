module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayBounds
public import Papers.arxiv_2108_11872.FastDecayComparison
public import Papers.arxiv_2108_11872.FastDecayExpSpectrum
public import Papers.arxiv_2108_11872.FastDecayPolyComparison
public import Papers.arxiv_2108_11872.FastDecayPolySpectrum
public import Papers.arxiv_2108_11872.InformalSummary
public import Papers.arxiv_2108_11872.LogGridComparison
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joint Non-Vacuity Witnesses for Main Comparison Theorems

Explicit diagonal Gaussian witnesses showing that all hypotheses of the main exponential-decay,
fast power-law decay, and logarithmic-grid slow power-law decay comparison theorems are jointly
satisfiable under standard Lean axioms. (The iterated asymptotic risk-limit witness lives in
`Papers/arxiv_2108_11872/NonVacuityRiskLimits.lean`.)

## Main declarations

- `Papers.arxiv_2108_11872.nonvacuity_exp_decay_comparison`: joint witness for
  `relSuboptimality_exp_decay_lower`, `informal_fast_decay_exp`, and `exp_decay_uMin_bound`.
- `Papers.arxiv_2108_11872.nonvacuity_poly_decay_comparison`: joint witness for
  `relSuboptimality_poly_decay_lower`, `informal_fast_decay_poly`, and `fast_poly_uMin_bound`.
- `Papers.arxiv_2108_11872.nonvacuity_slow_decay_log_grid`: joint witness for
  `relSuboptimality_slow_decay_log_grid` and `relSuboptimality_slow_decay_log_grid_of_not_mem`.

## Source correspondence

- Joint satisfiability verification for Theorems `thm:mainGDvsRidge_Upper:exp`,
  `thm:mainGDvsRidge_Upper:poly`, `thm:Informal`, and `thm:log-ridgeVsGD`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Shared Arithmetic and Diagonal Gaussian Model Helpers -/

private lemma inv_c64_le : (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤ 65 := by
  rw [inv_le_comm₀ c64_pos (by norm_num)]
  simpa only [one_div] using inv_65_le_c64

private lemma gaussian_square_optLam (r : ℕ) [NeZero r] (X : Matrix (Fin r) (Fin r) ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel r r X σ 1 hσ one_pos).optLam = σ ^ 2 := by
  rw [LinearRegressionModel.optLam_def]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  change σ ^ 2 * (r : ℝ) / (1 * (r : ℝ)) = σ ^ 2
  field_simp

private lemma not_mem_uniformGrid_of_half {lamMin δ : ℝ} {k j : ℕ} (hδ : 0 < δ) :
    lamMin + ((j : ℝ) + 1 / 2) * δ ∉
      (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) := by
  intro hmem
  obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
  have hmul : (m : ℝ) * δ = ((j : ℝ) + 1 / 2) * δ := by linarith
  have hcast : (m : ℝ) = (j : ℝ) + 1 / 2 := mul_right_cancel₀ hδ.ne' hmul
  have htwo : ((2 * m : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hnat : 2 * m = 2 * j + 1 := Nat.cast_inj.mp htwo
  omega

private lemma rpow_neg_antitone_fin {r : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Antitone (fun i : Fin r => ((i : ℕ) + 1 : ℝ) ^ (-α)) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]) (neg_nonpos.mpr hα)

private lemma exp_neg_antitone_fin {r : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Antitone (fun i : Fin r => Real.exp (-ρ * (i : ℝ))) := by
  intro i j hij
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (neg_nonpos.mpr hρ))

private lemma two_pow_lt_exp_nat (m : ℕ) (hm : m ≠ 0) : (2 : ℝ) ^ m < Real.exp (m : ℝ) := by
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ m < (Real.exp 1) ^ m := pow_lt_pow_left₀ he2 zero_le_two hm
  have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact hexp ▸ hpow

/-! ### Fast Exponential-Decay Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `relSuboptimality_exp_decay_lower`, `informal_fast_decay_exp`,
and `exp_decay_uMin_bound` on a `1024 × 1024` diagonal Gaussian regression model. -/
theorem nonvacuity_exp_decay_comparison :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin n → ℝ) × (Fin d → ℝ)))
      (lamMin σMin ρ eps δ η : ℝ) (k j : ℕ) (Γ : Finset ℝ),
      2 ≤ k ∧ 0 < lamMin ∧ δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      0 < ρ ∧ 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ))) ∧
      j ≤ k - 2 ∧ 0 < eps ∧ eps < 1 ∧ M.optLam = lamMin + ((j : ℝ) + eps) * δ ∧
      M.optLam < (2 * expDecayC ρ)⁻¹ ∧
      (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
        ((8 * Real.exp 1 / M.optLam) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) ∧
      M.ψ = 1 ∧ 0 < σMin ∧ σMin ≤ M.σ / Real.sqrt 2 ∧ lamMin = σMin ^ 2 * d / n ∧
      (∃ hr : 0 < M.sampleCov.rank,
        M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr one_pos⟩ ≤ M.optLam) ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      M.optLam ∉ Γ ∧ ρ ≤ 2 ∧ 0 < η ∧
      η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) ∧
      (expComparisonConst ρ / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2 ≤
        M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ∧
      (expComparisonConst ρ / scaledDist δ M.optLam Γ ^ 2) *
          ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
        M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ∧
      fastDecayUMin M η ≤ expDecayC ρ * M.optLam := by
  let r : ℕ := 1024
  let lamMin : ℝ := 1 / 1048576
  let σMin : ℝ := 1 / 1024
  let ρ : ℝ := 1
  let eps : ℝ := 1 / 2
  let k : ℕ := 2 ^ 52 + 1
  let j : ℕ := 2 ^ 33
  let δ : ℝ := (1 - lamMin) / (k - 1 : ℝ)
  let η : ℝ := (k * lamMin)⁻¹
  let Γ : Finset ℝ := (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ)
  let lamStar : ℝ := lamMin + ((j : ℝ) + eps) * δ
  have hk2 : 2 ≤ k := by dsimp [k]; norm_num
  have hlamMin0 : 0 < lamMin := by dsimp [lamMin]; norm_num
  have hδ0 : 0 < δ := by dsimp [δ, lamMin, k]; norm_num
  have hlamStar_band : 2 * lamMin < lamStar ∧ lamStar < 3 * lamMin := by
    dsimp [lamStar, lamMin, j, eps, δ, k]; norm_num
  have hlamStar0 : 0 < lamStar := by linarith
  let σ : ℝ := Real.sqrt lamStar
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hlamStar0
  let s : Fin r → ℝ := fun i => Real.exp (-ρ * (i : ℝ))
  have hs_pos : ∀ i : Fin r, 0 < s i := fun i => Real.exp_pos _
  have hs_anti : Antitone s := exp_neg_antitone_fin zero_le_one
  let X : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => Real.sqrt ((r : ℝ) * s i)
  let M : LinearRegressionModel r r ((Fin r → ℝ) × (Fin r → ℝ)) :=
    gaussianLinearModel r r X σ 1 hσ0 one_pos
  have hopt_val : M.optLam = lamStar := by
    rw [gaussian_square_optLam r X σ hσ0]; exact Real.sq_sqrt hlamStar0.le
  have hrank_eq : M.sampleCov.rank = r := diag_gaussian_rank r s hs_pos σ hσ0
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)) :=
    fun i => diag_gaussian_posEigenvalues r s hs_pos hs_anti σ hσ0 i
  have hψ : M.ψ = 1 := rfl
  have hσMin0 : 0 < σMin := by dsimp [σMin]; norm_num
  have hσMin_le : σMin ≤ M.σ / Real.sqrt 2 := by
    have hsq : σMin ^ 2 ≤ (M.σ / Real.sqrt 2) ^ 2 := by
      have hdiv : (M.σ / Real.sqrt 2) ^ 2 = M.σ ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
      have hMσ : M.σ ^ 2 = lamStar := Real.sq_sqrt hlamStar0.le
      have hlam_sq : σMin ^ 2 = lamMin := by dsimp [σMin, lamMin]; norm_num
      rw [hdiv, hMσ, hlam_sq]
      linarith [hlamStar_band.1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hσ0.le (Real.sqrt_nonneg 2)) hsq
  have hlamMin_dn : lamMin = σMin ^ 2 * r / r := by dsimp [lamMin, σMin, r]; norm_num
  have hC_lt : expDecayC ρ < 1930 := by
    rw [expDecayC_apply]
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp (ρ + 1) = (Real.exp 1) ^ 2 := by
      rw [show ρ + 1 = ((2 : ℕ) : ℝ) * 1 by dsimp [ρ]; norm_num, Real.exp_nat_mul]
    have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 :=
      pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le two_ne_zero
    have he2' : Real.exp (1 + ρ) = (Real.exp 1) ^ 2 := by
      rw [add_comm, he2]
    have hc65 := inv_c64_le
    have hc_pos : 0 < (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := inv_pos.mpr c64_pos
    rw [he2']
    nlinarith
  have hlam_lt : M.optLam < (2 * expDecayC ρ)⁻¹ := by
    have hinv : (1 / 3860 : ℝ) < (2 * expDecayC ρ)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) (by positivity [expDecayC_pos ρ])]
      linarith
    have hlam3 : lamStar < 1 / 3860 := by
      have : 3 * lamMin < 1 / 3860 := by dsimp [lamMin]; norm_num
      linarith
    rw [hopt_val]
    exact hlam3.trans hinv
  have hr_pos : 0 < M.sampleCov.rank := by rw [hrank_eq]; dsimp [r]; decide
  have h2_20 : (1 / M.optLam : ℝ) < Real.exp (20 : ℝ) := by
    have h1 : 1 / M.optLam < 1 / lamMin := by
      rw [hopt_val, div_lt_div_iff₀ hlamStar0 hlamMin0, one_mul, one_mul]
      linarith
    have h2 : 1 / lamMin = (2 : ℝ) ^ 20 := by dsimp [lamMin]; norm_num
    exact h1.trans (h2 ▸ two_pow_lt_exp_nat 20 (by norm_num))
  have hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank := by
    have hlog_lt : Real.log (1 / M.optLam) < 20 := by
      simpa only [Real.log_exp] using Real.log_lt_log (one_div_pos.mpr M.optLam_pos) h2_20
    rw [hrank_eq]
    have hr_cast : (21 : ℝ) ≤ (r : ℝ) := by dsimp [r]; norm_num
    dsimp [ρ]
    linarith
  have hsr : M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩ ≤ M.optLam := by
    rw [heig]
    have hexp_le : Real.exp (-ρ * ((M.sampleCov.rank - 1 : ℕ) : ℝ)) ≤ Real.exp (-20 : ℝ) := by
      apply Real.exp_le_exp.mpr
      rw [hrank_eq]
      dsimp [r, ρ]
      norm_num
    have hexp20 : Real.exp (-20 : ℝ) < lamMin := by
      have h2_20' : (2 : ℝ) ^ 20 < Real.exp (20 : ℝ) := two_pow_lt_exp_nat 20 (by norm_num)
      rw [Real.exp_neg]
      have hinv :=
        (inv_lt_inv₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20)).mpr h2_20'
      have hlam_eq : lamMin = ((2 : ℝ) ^ 20)⁻¹ := by dsimp [lamMin]; norm_num
      linarith
    linarith [hopt_val]
  have hnot_mem : M.optLam ∉ Γ := by
    rw [hopt_val]
    exact not_mem_uniformGrid_of_half hδ0
  have hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
      ((8 * Real.exp 1 / M.optLam) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) := by
    have hbranch1 : (1 / lamMin) * (64 * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) := by
      have h1p : 1 + 1 / M.optLam < Real.exp (21 : ℝ) := by
        have h21 : 1 + (2 : ℝ) ^ 20 < (2 : ℝ) ^ 21 := by norm_num
        have h20' : 1 / M.optLam < (2 : ℝ) ^ 20 := by
          have : 1 / lamMin = (2 : ℝ) ^ 20 := by dsimp [lamMin]; norm_num
          have h1 : 1 / M.optLam < 1 / lamMin := by
            rw [hopt_val, div_lt_div_iff₀ hlamStar0 hlamMin0, one_mul, one_mul]; linarith
          linarith
        exact (by linarith : 1 + 1 / M.optLam < (2 : ℝ) ^ 21).trans
          (two_pow_lt_exp_nat 21 (by norm_num))
      have hlog_lt : Real.log (1 + 1 / M.optLam) < 21 := by
        simpa only [Real.log_exp] using Real.log_lt_log (by positivity) h1p
      have hnum : (1 / lamMin) * (64 * 21) ≤ (k : ℝ) := by dsimp [lamMin, k]; norm_num
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_lt.le (by norm_num : (0 : ℝ) ≤ 64))
        (by positivity : 0 ≤ 1 / lamMin)
      linarith
    have hbranch2 : (1 / lamMin) * ((8 * Real.exp 1 / M.optLam) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) := by
      have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp_neg1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by dsimp [ρ]; norm_num)
      have hinv_opt : 1 / M.optLam < (2 : ℝ) ^ 20 := by
        have : 1 / lamMin = (2 : ℝ) ^ 20 := by dsimp [lamMin]; norm_num
        have h1 : 1 / M.optLam < 1 / lamMin := by
          rw [hopt_val, div_lt_div_iff₀ hlamStar0 hlamMin0, one_mul, one_mul]; linarith
        linarith
      have h8e : 8 * Real.exp 1 / M.optLam ≤ 24 * (2 : ℝ) ^ 20 := by
        rw [div_eq_mul_inv, show (24 : ℝ) * (2 : ℝ) ^ 20 = (8 * 3) * (2 : ℝ) ^ 20 by norm_num]
        exact mul_le_mul (by linarith) (by simpa [one_div] using hinv_opt.le)
          (by positivity) (by norm_num)
      have hfrac : (1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))) ≤ 2 * 65 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by linarith) inv_c64_le (inv_pos.mpr c64_pos).le (by norm_num)
      have hprod : (8 * Real.exp 1 / M.optLam) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ)))) ≤
          24 * (2 : ℝ) ^ 20 * (2 * 65) :=
        mul_le_mul h8e hfrac (div_nonneg (by positivity) c64_pos.le) (by positivity)
      have hfin : (1 / lamMin) * (24 * (2 : ℝ) ^ 20 * (2 * 65)) ≤ (k : ℝ) := by
        dsimp [lamMin, k]; norm_num
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1 / lamMin)]
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le hbranch1 hbranch2
  have hη0 : 0 < η := by dsimp [η, k]; positivity
  have hη_bound : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have hk2' : (1 / lamMin) * ((8 * Real.exp 1 / M.optLam) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hk_ge
    have hmul : (8 * Real.exp 1 / M.optLam) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ)))) ≤ (k : ℝ) * lamMin := by
      rw [← div_le_iff₀ hlamMin0]; exact hk2'.trans_eq' (by ring)
    have hinv : ((k : ℝ) * lamMin)⁻¹ ≤
        ((8 * Real.exp 1 / M.optLam) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ)))))⁻¹ :=
      inv_anti₀ (mul_pos (div_pos (by positivity) M.optLam_pos)
        (div_pos (by positivity) c64_pos)) hmul
    rw [show η = ((k : ℝ) * lamMin)⁻¹ from rfl]
    refine hinv.trans_eq ?_
    have hcne : 1 - Real.exp (-(1 / 64 : ℝ)) ≠ 0 := c64_pos.ne'
    have hopt_ne : M.optLam ≠ 0 := M.optLam_pos.ne'
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hρ_eq : Real.exp (-ρ) = (Real.exp ρ)⁻¹ := Real.exp_neg ρ
    have her_ne : Real.exp ρ ≠ 0 := (Real.exp_pos ρ).ne'
    have h1p : 1 + Real.exp ρ ≠ 0 := by positivity
    have h1pn : 1 + Real.exp (-ρ) ≠ 0 := by positivity
    rw [hρ_eq]; field_simp; ring
  have hj : j ≤ k - 2 := by dsimp [j, k]; norm_num
  have heps0 : 0 < eps := by dsimp [eps]; norm_num
  have heps1 : eps < 1 := by dsimp [eps]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hρ2 : ρ ≤ 2 := by dsimp [ρ]; norm_num
  have hlower := relSuboptimality_exp_decay_lower M hk2 hlamMin0 rfl rfl hρ0 hrank heig hj
    heps0.le heps1.le hopt_val hlam_lt hk_ge hψ
  have hinf := informal_fast_decay_exp M hσMin0 hσMin_le hlamMin_dn hψ hρ0 hr_pos hsr heig rfl
    rfl rfl hnot_mem hlam_lt hk_ge
  have hlam_half : M.optLam ≤ 1 / 2 := by
    have h4 : (4 : ℝ) < 2 * expDecayC ρ := by linarith [two_lt_expDecayC ρ]
    have hinv : (2 * expDecayC ρ)⁻¹ < (4 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) h4
    linarith
  have humin := (exp_decay_uMin_bound M hρ0 hρ2 hrank hlam_half heig hη0 hη_bound).2
  exact ⟨r, r, inferInstance, inferInstance, M, lamMin, σMin, ρ, eps, δ, η, k, j, Γ,
    hk2, hlamMin0, rfl, rfl, hρ0, hrank, heig, hj, heps0, heps1, hopt_val, hlam_lt, hk_ge, hψ,
    hσMin0, hσMin_le, hlamMin_dn, ⟨hr_pos, hsr⟩, rfl, hnot_mem, hρ2, hη0, hη_bound,
    hlower, hinf, humin⟩

/-! ### Fast Power-Law Decay Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `relSuboptimality_poly_decay_lower`, `informal_fast_decay_poly`,
and `fast_poly_uMin_bound` on a `1024 × 1024` diagonal Gaussian regression model. -/
theorem nonvacuity_poly_decay_comparison :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin n → ℝ) × (Fin d → ℝ)))
      (lamMin σMin α eps δ η : ℝ) (k j : ℕ) (Γ : Finset ℝ),
      2 ≤ k ∧ 0 < lamMin ∧ δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      1 < α ∧ M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) ∧
      j ≤ k - 2 ∧ 0 < eps ∧ eps < 1 ∧ M.optLam = lamMin + ((j : ℝ) + eps) * δ ∧
      M.optLam < (2 : ℝ) ^ (-(1 + 2 * α)) *
        (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) ∧
      (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
        (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) ∧
      M.ψ = 1 ∧ 0 < σMin ∧ σMin ≤ M.σ / Real.sqrt 2 ∧ lamMin = σMin ^ 2 * d / n ∧
      (∃ hr : 0 < M.sampleCov.rank,
        M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr one_pos⟩ ≤ M.optLam) ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      M.optLam ∉ Γ ∧ M.optLam ≤ (2 : ℝ) ^ (-α) ∧ 0 < η ∧
      η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * (2 : ℝ) ^ α)) * ((α - 1) / (α + 1)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) ∧
      (polyComparisonConst α / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2 ≤
        M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ∧
      (polyComparisonConst α / scaledDist δ M.optLam Γ ^ 2) *
          ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
        M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ∧
      fastDecayUMin M η ≤ fastPolyB α * M.optLam := by
  let r : ℕ := 1024
  let lamMin : ℝ := 1 / 1048576
  let σMin : ℝ := 1 / 1024
  let α : ℝ := 2
  let eps : ℝ := 1 / 2
  let k : ℕ := 2 ^ 52 + 1
  let j : ℕ := 2 ^ 33
  let δ : ℝ := (1 - lamMin) / (k - 1 : ℝ)
  let η : ℝ := (k * lamMin)⁻¹
  let Γ : Finset ℝ := (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ)
  let lamStar : ℝ := lamMin + ((j : ℝ) + eps) * δ
  have hk2 : 2 ≤ k := by dsimp [k]; norm_num
  have hlamMin0 : 0 < lamMin := by dsimp [lamMin]; norm_num
  have hδ0 : 0 < δ := by dsimp [δ, lamMin, k]; norm_num
  have hlamStar_band : 2 * lamMin < lamStar ∧ lamStar < 3 * lamMin := by
    dsimp [lamStar, lamMin, j, eps, δ, k]; norm_num
  have hlamStar0 : 0 < lamStar := by linarith
  let σ : ℝ := Real.sqrt lamStar
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hlamStar0
  let s : Fin r → ℝ := fun i => ((i : ℕ) + 1 : ℝ) ^ (-α)
  have hs_pos : ∀ i : Fin r, 0 < s i := fun i => by dsimp [s]; positivity
  have hs_anti : Antitone s := rpow_neg_antitone_fin (by dsimp [α]; norm_num)
  let X : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => Real.sqrt ((r : ℝ) * s i)
  let M : LinearRegressionModel r r ((Fin r → ℝ) × (Fin r → ℝ)) :=
    gaussianLinearModel r r X σ 1 hσ0 one_pos
  have hopt_val : M.optLam = lamStar := by
    rw [gaussian_square_optLam r X σ hσ0]; exact Real.sq_sqrt hlamStar0.le
  have hrank_eq : M.sampleCov.rank = r := diag_gaussian_rank r s hs_pos σ hσ0
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α) :=
    fun i => diag_gaussian_posEigenvalues r s hs_pos hs_anti σ hσ0 i
  have hψ : M.ψ = 1 := rfl
  have hσMin0 : 0 < σMin := by dsimp [σMin]; norm_num
  have hσMin_le : σMin ≤ M.σ / Real.sqrt 2 := by
    have hsq : σMin ^ 2 ≤ (M.σ / Real.sqrt 2) ^ 2 := by
      have hdiv : (M.σ / Real.sqrt 2) ^ 2 = M.σ ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]
      have hMσ : M.σ ^ 2 = lamStar := Real.sq_sqrt hlamStar0.le
      have hlam_sq : σMin ^ 2 = lamMin := by dsimp [σMin, lamMin]; norm_num
      rw [hdiv, hMσ, hlam_sq]
      linarith [hlamStar_band.1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hσ0.le (Real.sqrt_nonneg 2)) hsq
  have hlamMin_dn : lamMin = σMin ^ 2 * r / r := by dsimp [lamMin, σMin, r]; norm_num
  have hα : 1 < α := by dsimp [α]; norm_num
  have hlam_pow_eq : lamMin = (r : ℝ) ^ (-α) := by
    dsimp [lamMin, r, α]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank := by
    have h1 : lamMin ≤ M.optLam := by rw [hopt_val]; linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hlamMin0 h1 (by dsimp [α]; norm_num : -α⁻¹ ≤ 0)
    have hlamMin_inv : lamMin ^ (-α⁻¹) = (r : ℝ) := by
      rw [hlam_pow_eq, ← Real.rpow_mul (by dsimp [r]; norm_num)]
      dsimp [α]; norm_num
    rw [hrank_eq]
    linarith
  have hr_pos : 0 < M.sampleCov.rank := by rw [hrank_eq]; dsimp [r]; decide
  have hsr : M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩ ≤ M.optLam := by
    rw [heig]
    have hcast : ((M.sampleCov.rank - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
      rw [hrank_eq]; dsimp [r]; norm_num
    rw [hcast, ← hlam_pow_eq, hopt_val]
    linarith
  have hnot_mem : M.optLam ∉ Γ := by
    rw [hopt_val]
    exact not_mem_uniformGrid_of_half hδ0
  have hlam_lt : M.optLam < (2 : ℝ) ^ (-(1 + 2 * α)) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) := by
    have h2m5 : (2 : ℝ) ^ (-(1 + 2 * α)) = 1 / 32 := by
      dsimp [α]
      rw [show -(1 + 2 * (2 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    have hbr_le : 1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
        (42 : ℝ) ^ (3 : ℝ) := by
      have h210 : (2 : ℝ) ^ (4 + 3 * α) = 1024 := by
        dsimp [α]
        rw [show (4 + 3 * (2 : ℝ)) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have h42 : (42 : ℝ) ^ (3 : ℝ) = 74088 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h210, h42]
      linarith [inv_c64_le]
    have hbr_ge : (1 / 1764 : ℝ) ≤
        (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) := by
      have hc := inv_pos.mpr c64_pos
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_le
        (by dsimp [α]; norm_num : -α / (α + 1) ≤ 0)
      have hlhs : ((42 : ℝ) ^ (3 : ℝ)) ^ (-α / (α + 1)) = 1 / 1764 := by
        rw [← Real.rpow_mul (by norm_num)]
        dsimp [α]
        rw [show (3 : ℝ) * (-2 / (2 + 1)) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      linarith
    have hprod : (1 / 56448 : ℝ) ≤ (2 : ℝ) ^ (-(1 + 2 * α)) *
        (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) := by
      rw [h2m5]
      linarith
    have hlam_s : lamStar < 1 / 56448 := by
      have : 3 * lamMin < 1 / 56448 := by dsimp [lamMin]; norm_num
      linarith
    rw [hopt_val]
    exact hlam_s.trans_le hprod
  have hlam_le2 : M.optLam ≤ (2 : ℝ) ^ (-α) := by
    have h2m2 : (2 : ℝ) ^ (-α) = 1 / 4 := by
      dsimp [α]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      norm_num
    have h34 : 3 * lamMin ≤ 1 / 4 := by dsimp [lamMin]; norm_num
    rw [h2m2, hopt_val]
    linarith
  have hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
      (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) := by
    have hbranch1 : (1 / lamMin) * (64 * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) := by
      have h1p : 1 + 1 / M.optLam < Real.exp (21 : ℝ) := by
        have h20' : 1 / M.optLam < (2 : ℝ) ^ 20 := by
          have : 1 / lamMin = (2 : ℝ) ^ 20 := by dsimp [lamMin]; norm_num
          have h1 : 1 / M.optLam < 1 / lamMin := by
            rw [hopt_val, div_lt_div_iff₀ hlamStar0 hlamMin0, one_mul, one_mul]; linarith
          linarith
        have h21 : 1 + (2 : ℝ) ^ 20 < (2 : ℝ) ^ 21 := by norm_num
        exact (by linarith : 1 + 1 / M.optLam < (2 : ℝ) ^ 21).trans
          (two_pow_lt_exp_nat 21 (by norm_num))
      have hlog_lt : Real.log (1 + 1 / M.optLam) < 21 := by
        simpa only [Real.log_exp] using Real.log_lt_log (by positivity) h1p
      have hnum : (1 / lamMin) * (64 * 21) ≤ (k : ℝ) := by dsimp [lamMin, k]; norm_num
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_lt.le (by norm_num : (0 : ℝ) ≤ 64))
        (by positivity : 0 ≤ 1 / lamMin)
      linarith
    have hbranch2 : (1 / lamMin) * (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) := by
      have hlam_half : (1 / 1024 : ℝ) ≤ M.optLam ^ (1 - α⁻¹) := by
        have h1 : lamMin ≤ M.optLam := by rw [hopt_val]; linarith
        have hpow := Real.rpow_le_rpow hlamMin0.le h1 (by dsimp [α]; norm_num : 0 ≤ 1 - α⁻¹)
        have hl : lamMin ^ (1 - α⁻¹) = 1 / 1024 := by
          dsimp [lamMin, α]
          rw [show (1 / 1048576 : ℝ) = (1 / 1024 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have h2a : (2 : ℝ) ^ α = 4 := by
        dsimp [α]; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have ha_frac : (α + 1) / (α - 1) = 3 := by dsimp [α]; norm_num
      have hdiv_le : (17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹) ≤ 17 * 4 * 1024 := by
        rw [h2a, div_le_iff₀ (Real.rpow_pos_of_pos M.optLam_pos _)]
        nlinarith
      have hprod : ((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
          (17 * 4 * 1024) * 3 * 65 := by
        rw [ha_frac]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hdiv_le (by norm_num))
          inv_c64_le (inv_pos.mpr c64_pos).le (by norm_num)
      have hfin : (1 / lamMin) * ((17 * 4 * 1024) * 3 * 65) ≤ (k : ℝ) := by
        dsimp [lamMin, k]; norm_num
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1 / lamMin)]
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le hbranch1 hbranch2
  have hη0 : 0 < η := by dsimp [η, k]; positivity
  have hη_bound : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * (2 : ℝ) ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have hk2' : (1 / lamMin) * (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hk_ge
    have hmul : (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) * lamMin := by
      rw [← div_le_iff₀ hlamMin0]; exact hk2'.trans_eq' (by ring)
    have hinv : ((k : ℝ) * lamMin)⁻¹ ≤
        (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹)⁻¹ :=
      inv_anti₀ (mul_pos
        (mul_pos (div_pos (by positivity) (Real.rpow_pos_of_pos M.optLam_pos _))
          (div_pos (by linarith) (by linarith)))
        (inv_pos.mpr c64_pos)) hmul
    rw [show η = ((k : ℝ) * lamMin)⁻¹ from rfl]
    refine hinv.trans_eq ?_
    have hcne : 1 - Real.exp (-(1 / 64 : ℝ)) ≠ 0 := c64_pos.ne'
    have hopt_ne : M.optLam ^ (1 - α⁻¹) ≠ 0 := (Real.rpow_pos_of_pos M.optLam_pos _).ne'
    have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
    have hαp : α + 1 ≠ 0 := by linarith
    have hαm : α - 1 ≠ 0 := by linarith
    field_simp
  have hj : j ≤ k - 2 := by dsimp [j, k]; norm_num
  have heps0 : 0 < eps := by dsimp [eps]; norm_num
  have heps1 : eps < 1 := by dsimp [eps]; norm_num
  have hlower := relSuboptimality_poly_decay_lower M hk2 hlamMin0 rfl rfl hα hrank heig hj
    heps0.le heps1.le hopt_val hlam_lt hk_ge hψ
  have hinf := informal_fast_decay_poly M hσMin0 hσMin_le hlamMin_dn hψ hα hr_pos hsr heig rfl
    rfl rfl hnot_mem hlam_lt hk_ge
  have humin := (fast_poly_uMin_bound M hα hrank hlam_le2 heig hη0 hη_bound).2
  exact ⟨r, r, inferInstance, inferInstance, M, lamMin, σMin, α, eps, δ, η, k, j, Γ,
    hk2, hlamMin0, rfl, rfl, hα, hrank, heig, hj, heps0, heps1, hopt_val, hlam_lt, hk_ge, hψ,
    hσMin0, hσMin_le, hlamMin_dn, ⟨hr_pos, hsr⟩, rfl, hnot_mem, hlam_le2, hη0, hη_bound,
    hlower, hinf, humin⟩

/-! ### Slow Power-Law Log-Grid Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `relSuboptimality_slow_decay_log_grid` and
`relSuboptimality_slow_decay_log_grid_of_not_mem` on a diagonal Gaussian model. -/
theorem nonvacuity_slow_decay_log_grid :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin n → ℝ) × (Fin d → ℝ)))
      (lamMin σMin α eps δ η κ : ℝ) (k j : ℕ) (ℓ : ℤ) (Γ : Finset ℝ),
      0 < σMin ∧ σMin < M.σ / Real.sqrt 2 ∧ lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧
      M.optLam ≤ 1 ∧ 3 / lamMin ≤ (k : ℝ) ∧ δ = Real.log (1 / lamMin) / (k - 1 : ℝ) ∧
      η = (k * lamMin)⁻¹ ∧ 0 < α ∧ α < 1 ∧
      slowDecayLogGridRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) ∧
      j ≤ k - 2 ∧ 0 < eps ∧ eps < 1 ∧ Real.log M.optLam = -(((j : ℝ) + eps) * δ) ∧
      0 < κ ∧ κ < 1 ∧ (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ ∧ M.ψ = 1 ∧
      Γ = (Finset.range k).image (fun m : ℕ => Real.exp (-((m : ℝ) * δ))) ∧
      M.optLam ∉ Γ ∧ (∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ)) ∧
      1 < slowDecayLogGridRankThreshold α M.optLam k lamMin κ ∧
      (min (1 - κ) κ ^ 2 /
          (512 * scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
            Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
          (M.σ ^ 4 / σMin ^ 4) ≤
        M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ∧
      M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
        (20736 /
          (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
            Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
          (M.σ ^ 4 / σMin ^ 4) ∧
      ∃ κ' ∈ Set.Ioo (0 : ℝ) 1,
        1 < slowDecayLogGridRankThreshold α M.optLam k lamMin κ' ∧
        (slowDecayLogGridRankThreshold α M.optLam k lamMin κ' ≤ M.sampleCov.rank →
          (min (1 - κ') κ' ^ 2 /
              (512 * scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
                Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
              (M.σ ^ 4 / σMin ^ 4) ≤
            M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ∧
          M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
            (20736 /
              (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
                Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
              (M.σ ^ 4 / σMin ^ 4)) := by
  let lamMin : ℝ := 1 / 64
  let σMin : ℝ := 1 / 8
  let α : ℝ := 1 / 2
  let eps : ℝ := 1 / 3
  let κ : ℝ := 1 / 8
  let k : ℕ := 194
  let j : ℕ := 64
  let ℓ : ℤ := 12
  let δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  let η : ℝ := (k * lamMin)⁻¹
  let Γ : Finset ℝ := (Finset.range k).image (fun m : ℕ => Real.exp (-((m : ℝ) * δ)))
  let r : ℕ := Nat.ceil (slowDecayLogGridRankThreshold α (1 / 4) k lamMin κ) + 1
  let σ : ℝ := 1 / 2
  have hσ0 : 0 < σ := by dsimp [σ]; norm_num
  let s : Fin r → ℝ := fun i => ((i : ℕ) + 1 : ℝ) ^ (-α)
  have hs_pos : ∀ i : Fin r, 0 < s i := fun i => by dsimp [s]; positivity
  have hs_anti : Antitone s := rpow_neg_antitone_fin (by dsimp [α]; norm_num)
  let X : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => Real.sqrt ((r : ℝ) * s i)
  let M : LinearRegressionModel r r ((Fin r → ℝ) × (Fin r → ℝ)) :=
    gaussianLinearModel r r X σ 1 hσ0 one_pos
  have hopt_val : M.optLam = 1 / 4 := by
    rw [gaussian_square_optLam r X σ hσ0]; dsimp [σ]; norm_num
  have hrank_eq : M.sampleCov.rank = r := diag_gaussian_rank r s hs_pos σ hσ0
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α) :=
    fun i => diag_gaussian_posEigenvalues r s hs_pos hs_anti σ hσ0 i
  have hσMin0 : 0 < σMin := by dsimp [σMin]; norm_num
  have hσMin_lt : σMin < M.σ / Real.sqrt 2 := by
    have hsqrt : Real.sqrt 2 < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    change (1 / 8 : ℝ) * Real.sqrt 2 < 1 / 2
    linarith
  have hlamMin_dn : lamMin = σMin ^ 2 * (r : ℝ) / (r : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    dsimp [lamMin, σMin]
    field_simp; norm_num
  have hopt_le1 : M.optLam ≤ 1 := by rw [hopt_val]; norm_num
  have hk_ge : 3 / lamMin ≤ (k : ℝ) := by dsimp [lamMin, k]; norm_num
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hr_ge : slowDecayLogGridRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank := by
    rw [hopt_val, hrank_eq]
    have hc := Nat.le_ceil (slowDecayLogGridRankThreshold α (1 / 4) k lamMin κ)
    dsimp [r]
    push_cast
    linarith
  have hj : j ≤ k - 2 := by dsimp [j, k]; omega
  have heps0 : 0 < eps := by dsimp [eps]; norm_num
  have heps1 : eps < 1 := by dsimp [eps]; norm_num
  have hlog64 : Real.log (1 / lamMin) = 6 * Real.log 2 := by
    have hid : (1 / lamMin : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by dsimp [lamMin]; norm_num
    rw [hid, Real.log_pow]
    norm_num
  have hδ_eq : δ = 6 * Real.log 2 / 193 := by
    dsimp [δ, k]
    rw [hlog64]
    norm_num
  have hopt_eq : Real.log M.optLam = -(((j : ℝ) + eps) * δ) := by
    rw [hopt_val, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
      Real.log_pow, hδ_eq]
    dsimp [j, eps]
    ring
  have hκ0 : 0 < κ := by dsimp [κ]; norm_num
  have hκ1 : κ < 1 := by dsimp [κ]; norm_num
  have hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ := by
    rw [hopt_val]
    dsimp [η, k, lamMin, ℓ, κ]
    norm_num
  have hψ : M.ψ = 1 := rfl
  have hnot_mem : M.optLam ∉ Γ := by
    intro hmem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
    have hlog := congrArg Real.log hm
    rw [Real.log_exp, hopt_eq] at hlog
    have hδ_pos : 0 < δ := by
      rw [hδ_eq]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hm_eq : (m : ℝ) = (j : ℝ) + eps := by
      have : -((m : ℝ) * δ) = -(((j : ℝ) + eps) * δ) := hlog
      exact mul_right_cancel₀ hδ_pos.ne' (by linarith)
    have hthree : ((3 * m : ℕ) : ℝ) = ((3 * j + 1 : ℕ) : ℝ) := by
      dsimp [eps] at hm_eq
      push_cast
      rw [hm_eq]
      ring
    have hnat : 3 * m = 3 * j + 1 := Nat.cast_inj.mp hthree
    omega
  have hnot_nat : ∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ) := by
    intro m _ hEq
    rw [hdiv] at hEq
    have height : ((8 * m : ℕ) : ℝ) = ((8 * 12 + 1 : ℕ) : ℝ) := by
      dsimp [ℓ, κ] at hEq
      push_cast
      rw [← hEq]
      ring
    have hnat : 8 * m = 8 * 12 + 1 := Nat.cast_inj.mp height
    omega
  have hthr_gt1 : 1 < slowDecayLogGridRankThreshold α M.optLam k lamMin κ :=
    one_lt_slowDecayLogGridRankThreshold hα0 hα1 M.optLam_pos
  have hmain := relSuboptimality_slow_decay_log_grid M hσMin0 hσMin_lt hlamMin_dn hopt_le1
    hk_ge rfl rfl hα0 hα1 hr_ge heig hj heps0 heps1 hopt_eq hκ0 hκ1 hdiv hψ rfl
  have hnotmem_thm := relSuboptimality_slow_decay_log_grid_of_not_mem M hσMin0 hσMin_lt
    hlamMin_dn hopt_le1 hk_ge rfl rfl hα0 hα1 heig hψ rfl hnot_mem hnot_nat
  exact ⟨r, r, inferInstance, inferInstance, M, lamMin, σMin, α, eps, δ, η, κ, k, j, ℓ, Γ,
    hσMin0, hσMin_lt, hlamMin_dn, hopt_le1, hk_ge, rfl, rfl, hα0, hα1, hr_ge, heig, hj,
    heps0, heps1, hopt_eq, hκ0, hκ1, hdiv, hψ, rfl, hnot_mem, hnot_nat, hthr_gt1, hmain.1,
    hmain.2, hnotmem_thm⟩

end Papers.arxiv_2108_11872
