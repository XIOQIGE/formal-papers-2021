module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.GradientOptimization

/-!
# Concrete 2-User Witness Verification for MMSE Detection and OPT Algorithm

Joint intended-domain non-vacuity and concrete witness verification on the 2-user, 4-antenna
channel (`witnessH`, `witnessU`, `witnessSing`, `witnessV`) for deterministic and stochastic
MMSE detection (Eq. (9) and Lemma 2.4, lines 307–350), parametric RZF
(Eq. (53)), `ContDiff ℝ ⊤` smoothness of `mmseDetector`, `paramRZF`, and `optObjective`,
and Algorithm 1 power feasibility and monotone ascent (including history-dependent L-BFGS)
(`arXiv:2107.00853v6`).

## Main declarations

- **Concrete convergence tolerances**: `Papers.arxiv_2107_00853.witnessOptTolerances`.
- **MMSE and smoothness witnesses**:
  `Papers.arxiv_2107_00853.witness_isUnit_rowStackChannel_mul_conjTranspose`,
  `Papers.arxiv_2107_00853.witness_mseObjective_userMMSEDetector_le`,
  `Papers.arxiv_2107_00853.witness_stochastic_mse_mmseDetector_le_pinv`,
  `Papers.arxiv_2107_00853.witness_contDiff_mmseDetector`,
  `Papers.arxiv_2107_00853.witness_optInitReg_pos`,
  `Papers.arxiv_2107_00853.witness_contDiffAt_paramRZF`,
  `Papers.arxiv_2107_00853.witness_contDiffAt_optObjective`.
- **Algorithm 1 witnesses**:
  `Papers.arxiv_2107_00853.witness_optPrecoder_hasPerAntennaPower`,
  `Papers.arxiv_2107_00853.witness_optPrecoder_hasTotalPower`,
  `Papers.arxiv_2107_00853.witness_optPrecoder_zero_steps`,
  `Papers.arxiv_2107_00853.witness_optObjective_monotone`,
  `Papers.arxiv_2107_00853.witness_optObjective_monotone_steps`,
  `Papers.arxiv_2107_00853.witness_optLBFGSPrecoder_hasPerAntennaPower`,
  `Papers.arxiv_2107_00853.witness_optLBFGSPrecoder_hasTotalPower`,
  `Papers.arxiv_2107_00853.witness_optLBFGSPrecoder_zero_steps`,
  `Papers.arxiv_2107_00853.witness_optLBFGS_monotone`,
  `Papers.arxiv_2107_00853.witness_optLBFGS_monotone_steps`.

## Source correspondence

Instantiates the results of `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`) on the concrete non-degenerate 2-user, 4-transmit-antenna system from
`Defs.lean`:
- Section 2.1.4 (Known MMSE Detection, Eq. (9) and Lemma 2.4, lines 307–350):
  `witness_isUnit_rowStackChannel_mul_conjTranspose`, `witness_mseObjective_userMMSEDetector_le`,
  and `witness_stochastic_mse_mmseDetector_le_pinv`.
- Section 2.3.3 (Algorithm 1, lines 783–817, and Eq. (53), lines
  841–855): `witnessOptTolerances`, `witness_contDiff_mmseDetector`, `witness_optInitReg_pos`,
  `witness_contDiffAt_paramRZF`, `witness_contDiffAt_optObjective`,
  `witness_optPrecoder_hasPerAntennaPower`, `witness_optPrecoder_hasTotalPower`,
  `witness_optPrecoder_zero_steps`, `witness_optObjective_monotone`,
  `witness_optObjective_monotone_steps`, `witness_optLBFGSPrecoder_hasPerAntennaPower`,
  `witness_optLBFGSPrecoder_hasTotalPower`, `witness_optLBFGSPrecoder_zero_steps`,
  `witness_optLBFGS_monotone`, and `witness_optLBFGS_monotone_steps`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Concrete 2-user witness verification for MMSE, smoothness, and OPT -/

section OptimizationWitnesses

open MeasureTheory TauCeti.Probability

/-- Concrete convergence tolerances (`ε_g = 10⁻⁵`, `ε_c = 10⁻⁹`) for the gradient-based
optimization scheme. -/
@[expose]
def witnessOptTolerances : OptTolerances where
  gradTol := 1e-5
  changeTol := 1e-9
  gradTol_pos := by norm_num
  changeTol_pos := by norm_num

private lemma witness_truncSingVals_ne_zero :
    ∀ kl : Σ k : Fin 2, Fin (witnessL k),
      truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2 ≠ 0 := by
  rintro ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> simp

private lemma witness_truncRightSing_ne_zero :
    truncRightSing witnessV witnessL_le_witnessR ≠ 0 :=
  truncRightSing_ne_zero witnessL_le_witnessR witness_isUserReducedSVD ⟨⟨0, 0⟩⟩

private noncomputable def witnessVInv :
    Matrix (Fin 4) (Σ k : Fin 2, Fin (witnessR k)) ℂ :=
  Matrix.of fun t ⟨k, r⟩ ↦
    if k = 0 then
      (if r = 0 then ![1, 0, -(3 / 4), 0] t else ![0, 1, 0, 0] t)
    else
      (if r = 0 then ![0, 0, 5 / 4, 0] t else ![0, 0, 0, 1] t)

private lemma rowStackChannel_witnessV_mul_witnessVInv :
    rowStackChannel witnessV * witnessVInv = 1 := by
  ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
  fin_cases k₁ <;> fin_cases r₁ <;> fin_cases k₂ <;> fin_cases r₂ <;>
    simp only [witnessVInv, Matrix.mul_apply, Fin.sum_univ_four, rowStackChannel_apply,
      witnessV_apply, Matrix.of_apply, Matrix.one_apply, Sigma.mk.inj_iff, Fin.isValue,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] <;>
    norm_num

private lemma witnessVInv_mul_rowStackChannel_witnessV :
    witnessVInv * rowStackChannel witnessV = 1 := by
  ext t₁ t₂
  fin_cases t₁ <;> fin_cases t₂ <;>
    simp only [witnessVInv, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two,
      rowStackChannel_apply, witnessV_apply, Matrix.of_apply, Matrix.one_apply, Fin.isValue,
      ↓reduceIte] <;>
    norm_num

/-- Invertibility of the full stacked channel Gram matrix `H * Hᴴ` on the concrete 2-user,
4-transmit-antenna witness. -/
theorem witness_isUnit_rowStackChannel_mul_conjTranspose :
    IsUnit (rowStackChannel witnessH * (rowStackChannel witnessH)ᴴ) := by
  have hDecomp := witness_mainChannelDecomposition
  have hU_mul : globalLeftUnitary witnessU * (globalLeftUnitary witnessU)ᴴ = 1 :=
    mul_conjTranspose_eq_one hDecomp.2.1
  have hU_mul' : (globalLeftUnitary witnessU)ᴴ * globalLeftUnitary witnessU = 1 :=
    conjTranspose_mul_self_eq_one hDecomp.2.1
  have hU_unit : IsUnit (globalLeftUnitary witnessU) := ⟨⟨_, _, hU_mul, hU_mul'⟩, rfl⟩
  have hUH_unit : IsUnit (globalLeftUnitary witnessU)ᴴ := ⟨⟨_, _, hU_mul', hU_mul⟩, rfl⟩
  have hSing_ne : ∀ kr : Σ k : Fin 2, Fin (witnessR k), witnessSing kr.1 kr.2 ≠ 0 := by
    rintro ⟨k, r⟩
    fin_cases k <;> fin_cases r <;> simp [witnessSing_apply]
  have hS_unit : IsUnit (globalSingMatrix witnessSing) := by
    rw [globalSingMatrix_def]
    exact isUnit_real_diagonal hSing_ne
  have hSH : (globalSingMatrix witnessSing)ᴴ = globalSingMatrix witnessSing := by
    rw [globalSingMatrix_def]
    exact conjTranspose_real_diagonal fun (kr : Σ k : Fin 2, Fin (witnessR k)) ↦
      witnessSing kr.1 kr.2
  have hVVH_right :
      (rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ) *
        (witnessVInvᴴ * witnessVInv) = 1 := by
    calc (rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ) *
          (witnessVInvᴴ * witnessVInv)
        = rowStackChannel witnessV * (witnessVInv * rowStackChannel witnessV)ᴴ *
            witnessVInv := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = rowStackChannel witnessV * witnessVInv := by
          rw [witnessVInv_mul_rowStackChannel_witnessV, Matrix.conjTranspose_one, Matrix.mul_one]
      _ = 1 := rowStackChannel_witnessV_mul_witnessVInv
  have hVVH_left :
      (witnessVInvᴴ * witnessVInv) *
        (rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ) = 1 := by
    calc (witnessVInvᴴ * witnessVInv) *
          (rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ)
        = witnessVInvᴴ * (witnessVInv * rowStackChannel witnessV) *
            (rowStackChannel witnessV)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (rowStackChannel witnessV * witnessVInv)ᴴ := by
          rw [witnessVInv_mul_rowStackChannel_witnessV, Matrix.mul_one, Matrix.conjTranspose_mul]
      _ = 1 := by rw [rowStackChannel_witnessV_mul_witnessVInv, Matrix.conjTranspose_one]
  have hVVH_unit : IsUnit (rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ) :=
    ⟨⟨_, _, hVVH_right, hVVH_left⟩, rfl⟩
  rw [hDecomp.1]
  have hFactor :
      ((globalLeftUnitary witnessU)ᴴ * globalSingMatrix witnessSing *
          rowStackChannel witnessV) *
        ((globalLeftUnitary witnessU)ᴴ * globalSingMatrix witnessSing *
          rowStackChannel witnessV)ᴴ =
        (globalLeftUnitary witnessU)ᴴ *
          (globalSingMatrix witnessSing *
            ((rowStackChannel witnessV * (rowStackChannel witnessV)ᴴ) *
              (globalSingMatrix witnessSing)ᴴ)) *
          globalLeftUnitary witnessU := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hFactor, hSH]
  exact ((hUH_unit.mul (hS_unit.mul (hVVH_unit.mul hS_unit))).mul hU_unit)

/-- Global MMSE optimality instantiated on the concrete 2-user witness. -/
theorem witness_mseObjective_userMMSEDetector_le (k : Fin 2)
    (Gk : Matrix (Fin (witnessL k)) (Fin (witnessR k)) ℂ)
    (Wk : Matrix (Fin 4) (Fin (witnessL k)) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    mseObjective (userMMSEDetector (witnessH k) Wk σ) (witnessH k) Wk σ ≤
      mseObjective Gk (witnessH k) Wk σ :=
  mseObjective_userMMSEDetector_le Gk (witnessH k) Wk hσ

/-- Stochastic MMSE optimality under right-pseudoinverse precoding `W = H⁺` instantiated on the
concrete 2-user witness. -/
theorem witness_stochastic_mse_mmseDetector_le_pinv {σ : ℝ} (hσ : σ ≠ 0) :
    let W : Matrix (Fin 4) (Σ j : Fin 2, Fin (witnessR j)) ℂ :=
      zfMatrix (rowStackChannel witnessH)
    (∀ k j : Fin 2, j ≠ k → witnessH k * extractUserPrecoder W j = 0) ∧
      ∀ (k : Fin 2) (GBlk : ∀ j : Fin 2, Matrix (Fin (witnessR j)) (Fin (witnessR j)) ℂ),
        (∫ p : ((Σ j, Fin (witnessR j)) → ℂ) × ((Σ j, Fin (witnessR j)) → ℂ),
            ∑ r : Fin (witnessR k), Complex.normSq
              (mimoOutput (mmseDetector witnessH W σ) (rowStackChannel witnessH) W
                p.1 p.2 ⟨k, r⟩ - p.1 ⟨k, r⟩)
            ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (witnessR j)) → ℂ) 1).prod
              (properComplexGaussianMeasure (0 : (Σ j, Fin (witnessR j)) → ℂ)
                (((σ ^ 2 : ℝ) : ℂ) • 1)))) ≤
          (∫ p : ((Σ j, Fin (witnessR j)) → ℂ) × ((Σ j, Fin (witnessR j)) → ℂ),
            ∑ r : Fin (witnessR k), Complex.normSq
              (mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel witnessH) W
                p.1 p.2 ⟨k, r⟩ - p.1 ⟨k, r⟩)
            ∂((properComplexGaussianMeasure (0 : (Σ j, Fin (witnessR j)) → ℂ) 1).prod
              (properComplexGaussianMeasure (0 : (Σ j, Fin (witnessR j)) → ℂ)
                (((σ ^ 2 : ℝ) : ℂ) • 1)))) :=
  stochastic_mse_mmseDetector_le_pinv witnessH witness_isUnit_rowStackChannel_mul_conjTranspose hσ

/-- Smoothness (`ContDiff ℝ ⊤`) of `mmseDetector` instantiated on the concrete 2-user witness. -/
theorem witness_contDiff_mmseDetector {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiff ℝ ⊤
      (fun W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ ↦ mmseDetector witnessH W σ) :=
  contDiff_mmseDetector witnessH hσ

/-- Strict positivity of `optInitReg` instantiated on the concrete 2-user witness at
`σ = 1, P = 4`. -/
theorem witness_optInitReg_pos :
    ∀ kl : Σ k : Fin 2, Fin (witnessL k),
      0 < optInitReg
        (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
          truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (totalAntennas witnessL) 1 4 kl :=
  optInitReg_pos _ (by decide) one_ne_zero (by norm_num) witness_truncSingVals_ne_zero

private noncomputable def witnessInvGram
    (r : (Σ k : Fin 2, Fin (witnessL k)) → ℝ) :
    Matrix (Σ k : Fin 2, Fin (witnessL k)) (Σ k : Fin 2, Fin (witnessL k)) ℂ :=
  let a := r ⟨0, 0⟩
  let b := r ⟨1, 0⟩
  let det := (1 + a) * (1 + b) - 9 / 25
  Matrix.of fun kl₁ kl₂ ↦
    if kl₁ = ⟨0, 0⟩ then
      if kl₂ = ⟨0, 0⟩ then (((1 + b) / det : ℝ) : ℂ) else ((-(3 / 5) / det : ℝ) : ℂ)
    else
      if kl₂ = ⟨0, 0⟩ then ((-(3 / 5) / det : ℝ) : ℂ) else (((1 + a) / det : ℝ) : ℂ)

private lemma witness_gram_inv_eq {r : (Σ k : Fin 2, Fin (witnessL k)) → ℝ}
    (hr : ∀ kl, 0 < r kl) :
    (truncRightSing witnessV witnessL_le_witnessR *
        (truncRightSing witnessV witnessL_le_witnessR)ᴴ +
      Matrix.diagonal fun kl ↦ (r kl : ℂ))⁻¹ =
      witnessInvGram r := by
  have ha : 0 < r ⟨0, 0⟩ := hr ⟨0, 0⟩; have hb : 0 < r ⟨1, 0⟩ := hr ⟨1, 0⟩
  have hdetR : (1 + r ⟨0, 0⟩) * (1 + r ⟨1, 0⟩) - 9 / 25 ≠ 0 := by nlinarith
  have hdetC : (1 + (r ⟨0, 0⟩ : ℂ)) * (1 + (r ⟨1, 0⟩ : ℂ)) - 9 / 25 ≠ 0 := by
    intro h; apply hdetR; apply Complex.ofReal_injective; push_cast; exact h
  have h25 : ∀ x y : ℂ, (1 + x) * (1 + y) - 9 / 25 ≠ 0 →
      (1 + x) * (1 + y) * 25 - 9 ≠ 0 := fun x y h h0 ↦ h (by linear_combination h0 / 25)
  refine Matrix.inv_eq_left_inv ?_
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  fin_cases k₁ <;> fin_cases l₁ <;> fin_cases k₂ <;> fin_cases l₂ <;>
    simp only [witnessInvGram, Matrix.mul_apply, Fintype.sum_sigma, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_four, Matrix.add_apply,
      Matrix.conjTranspose_apply, truncRightSing_apply, witnessV_apply, witnessL_apply,
      Fin.isValue, ↓reduceIte, Matrix.diagonal_apply, Sigma.mk.inj_iff,
      Matrix.one_apply, RCLike.star_def]
  all_goals norm_num
  all_goals try simp only [map_ofNat]
  all_goals field_simp [hdetC]
  all_goals rw [div_eq_iff (h25 _ _ (by simpa [mul_comm] using hdetC))]
  all_goals ring

private lemma witness_paramUnnormRZF_eval {r : (Σ k : Fin 2, Fin (witnessL k)) → ℝ}
    (hr : ∀ kl, 0 < r kl) (t : Fin 4) (kl : Σ k : Fin 2, Fin (witnessL k)) :
    let a := r ⟨0, 0⟩
    let b := r ⟨1, 0⟩
    let det := (1 + a) * (1 + b) - 9 / 25
    paramUnnormRZF (truncRightSing witnessV witnessL_le_witnessR) r t kl =
      if kl = ⟨0, 0⟩ then
        if t = 0 then (((16 / 25 + b) / det : ℝ) : ℂ)
        else if t = 2 then ((-(12 / 25) / det : ℝ) : ℂ) else 0
      else
        if t = 0 then (((3 / 5 * a) / det : ℝ) : ℂ)
        else if t = 2 then (((4 / 5 * (1 + a)) / det : ℝ) : ℂ) else 0 := by
  rw [paramUnnormRZF_apply, witness_gram_inv_eq hr]
  rcases kl with ⟨k, l⟩
  fin_cases t <;> fin_cases k <;> fin_cases l <;>
    simp only [witnessInvGram, Matrix.mul_apply, Fintype.sum_sigma, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.conjTranspose_apply,
      truncRightSing_apply, witnessV_apply, witnessL_apply, Fin.isValue,
      Matrix.of_apply, Sigma.mk.inj_iff, RCLike.star_def]
  all_goals norm_num
  all_goals simp only [map_ofNat]
  all_goals ring

private lemma witness_unique_max_antenna :
    ∀ t : Fin 4, t ≠ 0 →
      antennaPowerSq (paramUnnormRZF (truncRightSing witnessV witnessL_le_witnessR)
        (optInitReg (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
          truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
          (totalAntennas witnessL) 1 4)) t <
        antennaPowerSq (paramUnnormRZF (truncRightSing witnessV witnessL_le_witnessR)
          (optInitReg (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
            truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
            (totalAntennas witnessL) 1 4)) 0 := by
  intro t ht
  set r₀ := optInitReg (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
    truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) (totalAntennas witnessL) 1 4
  have hr₀ : ∀ kl, 0 < r₀ kl := witness_optInitReg_pos
  have ha : r₀ ⟨0, 0⟩ = 1 / 8 := by simp [r₀, optInitReg_apply, totalAntennas_def]; norm_num
  have hb : r₀ ⟨1, 0⟩ = 1 / 2 := by simp [r₀, optInitReg_apply, totalAntennas_def]; norm_num
  simp only [antennaPowerSq_apply, Fintype.sum_sigma, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.sum_univ_two, Fin.isValue]
  rw [witness_paramUnnormRZF_eval hr₀ t ⟨0, 0⟩, witness_paramUnnormRZF_eval hr₀ t ⟨1, 0⟩,
    witness_paramUnnormRZF_eval hr₀ 0 ⟨0, 0⟩, witness_paramUnnormRZF_eval hr₀ 0 ⟨1, 0⟩, ha, hb]
  fin_cases t
  · exact absurd rfl ht
  · norm_num
  · norm_num
  · norm_num

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `paramRZF` at the witness initialization `optInitReg`
(where antenna `0` strictly maximizes row power). -/
theorem witness_contDiffAt_paramRZF :
    ContDiffAt ℝ ⊤ (fun r ↦ paramRZF (truncRightSing witnessV witnessL_le_witnessR) r 4)
      (optInitReg (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
        truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (totalAntennas witnessL) 1 4) :=
  contDiffAt_paramRZF_of_unique_max (truncRightSing witnessV witnessL_le_witnessR)
    witness_optInitReg_pos witness_truncRightSing_ne_zero witness_unique_max_antenna 4

/-- Smoothness (`ContDiffAt ℝ ⊤`) of the composite sum-SE objective `optObjective` at the
concrete 2-user witness initialization. -/
theorem witness_contDiffAt_optObjective :
    ContDiffAt ℝ ⊤ (optObjective (truncRightSing witnessV witnessL_le_witnessR) witnessH 1 4)
      (optInitReg (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
        truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (totalAntennas witnessL) 1 4) :=
  contDiffAt_optObjective_of_isUserReducedSVD witnessL_le_witnessR witness_isUserReducedSVD
    (by decide) (fun k l ↦ witness_truncSingVals_ne_zero ⟨k, l⟩) witness_optInitReg_pos
    witness_unique_max_antenna one_ne_zero (by norm_num)

/-- Per-antenna power feasibility of `optPrecoder` instantiated on the concrete 2-user witness. -/
theorem witness_optPrecoder_hasPerAntennaPower
    (dir : (((Σ k, Fin (witnessL k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (witnessL k)) → ℝ))
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (optPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
      (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      dir step witnessOptTolerances N σ P) P :=
  optPrecoder_hasPerAntennaPower witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ dir step witnessOptTolerances N σ hP

/-- Total power feasibility of `optPrecoder` instantiated on the concrete 2-user witness. -/
theorem witness_optPrecoder_hasTotalPower
    (dir : (((Σ k, Fin (witnessL k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (witnessL k)) → ℝ))
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (optPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
      (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      dir step witnessOptTolerances N σ P) P :=
  optPrecoder_hasTotalPower witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ dir step witnessOptTolerances N σ hP

/-- Zero-step coincidence of `optPrecoder` with `arzfPerAntennaPrecoder` on the concrete
2-user witness. -/
theorem witness_optPrecoder_zero_steps
    (dir : (((Σ k, Fin (witnessL k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (witnessL k)) → ℝ))
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (σ P : ℝ) :
    optPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        dir step witnessOptTolerances 0 σ P =
      arzfPerAntennaPrecoder (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (arzfBaselineRegParam (totalAntennas witnessL) σ P) P :=
  optPrecoder_zero_steps witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ dir step witnessOptTolerances σ P

/-- Unconditional positive-orthant preservation and monotonic improvement of `optObjective` on the
concrete 2-user witness for any iteration count `N` under `steepestAscentDir` and
`posLineSearchStep`. -/
theorem witness_optObjective_monotone (N : ℕ) :
    let V₀ := truncRightSing witnessV witnessL_le_witnessR
    let s₀ : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let J := optObjective V₀ witnessH 1 4
    let r₀ := optInitReg s₀ (totalAntennas witnessL) 1 4
    (∀ kl, 0 < optIterate J steepestAscentDir
      (posLineSearchStep J 1) witnessOptTolerances N r₀ kl) ∧
      J r₀ ≤ J (optIterate J steepestAscentDir
        (posLineSearchStep J 1) witnessOptTolerances N r₀) :=
  optIterate_pos_and_monotone_of_isUserReducedSVD witnessL_le_witnessR witness_isUserReducedSVD
    steepestAscentDir witnessOptTolerances N (by decide) one_ne_zero (by norm_num) zero_le_one
    (fun k l ↦ witness_truncSingVals_ne_zero ⟨k, l⟩)

/-- Step-wise monotonic improvement of `optObjective` on the concrete 2-user witness for
`m ≤ N` under `steepestAscentDir` and `posLineSearchStep`. -/
theorem witness_optObjective_monotone_steps {m N : ℕ} (hmn : m ≤ N) :
    let V₀ := truncRightSing witnessV witnessL_le_witnessR
    let s₀ : (Σ k : Fin 2, Fin (witnessL k)) → ℝ :=
      fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2
    let J := optObjective V₀ witnessH 1 4
    let r₀ := optInitReg s₀ (totalAntennas witnessL) 1 4
    J (optIterate J steepestAscentDir (posLineSearchStep J 1) witnessOptTolerances m r₀) ≤
      J (optIterate J steepestAscentDir (posLineSearchStep J 1) witnessOptTolerances N r₀) :=
  optObjective_monotone_steps witnessL_le_witnessR witness_isUserReducedSVD
    steepestAscentDir witnessOptTolerances hmn (by decide) one_ne_zero (by norm_num) zero_le_one
    (fun k l ↦ witness_truncSingVals_ne_zero ⟨k, l⟩)

/-- Per-antenna power feasibility of history-dependent L-BFGS `optLBFGSPrecoder` instantiated on
the concrete 2-user witness. -/
theorem witness_optLBFGSPrecoder_hasPerAntennaPower
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (mem N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (optLBFGSPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
      (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      step witnessOptTolerances mem N σ P) P :=
  optLBFGSPrecoder_hasPerAntennaPower witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ step witnessOptTolerances mem N σ hP

/-- Total power feasibility of history-dependent L-BFGS `optLBFGSPrecoder` instantiated on the
concrete 2-user witness. -/
theorem witness_optLBFGSPrecoder_hasTotalPower
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (mem N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (optLBFGSPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
      (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      step witnessOptTolerances mem N σ P) P :=
  optLBFGSPrecoder_hasTotalPower witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ step witnessOptTolerances mem N σ hP

/-- Zero-step coincidence of history-dependent L-BFGS `optLBFGSPrecoder` with
`arzfPerAntennaPrecoder` on the concrete 2-user witness. -/
theorem witness_optLBFGSPrecoder_zero_steps
    (step : ((Σ k, Fin (witnessL k)) → ℝ) → ((Σ k, Fin (witnessL k)) → ℝ) → ℝ)
    (mem : ℕ) (σ P : ℝ) :
    optLBFGSPrecoder witnessH (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        step witnessOptTolerances mem 0 σ P =
      arzfPerAntennaPrecoder (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
        (arzfBaselineRegParam (totalAntennas witnessL) σ P) P :=
  optLBFGSPrecoder_zero_steps witnessH (truncRightSing witnessV witnessL_le_witnessR)
    _ step witnessOptTolerances mem σ P

/-- Unconditional positive-orthant preservation and monotonic improvement of `optObjective` on the
concrete 2-user witness for any iteration count `N` under history-dependent L-BFGS
`optLBFGSIterate` and `posLineSearchStep`. -/
theorem witness_optLBFGS_monotone (mem N : ℕ) :
    let J := optObjective (truncRightSing witnessV witnessL_le_witnessR) witnessH 1 4
    let r₀ := optInitReg
      (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
        truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      (totalAntennas witnessL) 1 4
    (∀ kl, 0 < optLBFGSIterate J (posLineSearchStep J 1) witnessOptTolerances mem N r₀ kl) ∧
      J r₀ ≤ J (optLBFGSIterate J (posLineSearchStep J 1) witnessOptTolerances mem N r₀) :=
  optLBFGSIterate_pos_and_monotone_of_isUserReducedSVD witnessL_le_witnessR
    witness_isUserReducedSVD witnessOptTolerances mem N (by decide) one_ne_zero (by norm_num)
    zero_le_one (fun k l ↦ witness_truncSingVals_ne_zero ⟨k, l⟩)

/-- Step-wise monotonic improvement of `optObjective` on the concrete 2-user witness for `m ≤ N`
under history-dependent L-BFGS `optLBFGSIterate` and `posLineSearchStep`. -/
theorem witness_optLBFGS_monotone_steps (mem : ℕ) {m N : ℕ} (hmn : m ≤ N) :
    let J := optObjective (truncRightSing witnessV witnessL_le_witnessR) witnessH 1 4
    let r₀ := optInitReg
      (fun kl : Σ k : Fin 2, Fin (witnessL k) ↦
        truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
      (totalAntennas witnessL) 1 4
    J (optLBFGSIterate J (posLineSearchStep J 1) witnessOptTolerances mem m r₀) ≤
      J (optLBFGSIterate J (posLineSearchStep J 1) witnessOptTolerances mem N r₀) :=
  optLBFGSObjective_monotone_steps witnessL_le_witnessR witness_isUserReducedSVD
    witnessOptTolerances mem hmn (by decide) one_ne_zero (by norm_num) zero_le_one
    (fun k l ↦ witness_truncSingVals_ne_zero ⟨k, l⟩)

end OptimizationWitnesses

end Papers.arxiv_2107_00853
