module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, H. Vincent Poor, "Advantages
   of NOMA for Multi-User BackCom Networks", arXiv:2105.14830 (v1),
   https://arxiv.org/abs/2105.14830. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2105_14830.OFDMAModel
public import Papers.arxiv_2105_14830.QRDesign
public import Papers.arxiv_2105_14830.SDMAModel

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate System and Probability-Space Witnesses (`arXiv:2105.14830v1`)

Concrete, non-degenerate system and finite probability-space witnesses for `arXiv:2105.14830v1`:
- `benchmarkSystem` & `benchmarkSystem_feasible_and_noma_gt_oma`: `2 × 2 × 2` SDMA BackCom system
  with `α = 1 / 2`, `C_{\mathrm{SI}} = \mathrm{diag}(2, 1)`, and `omaSumRate < macSumCapacity`.
- `qrBenchmarkSystem` & `qrBenchmarkSystem_qr_and_feasible`: `3 × 2 × 2` SDMA BackCom system with
  `α = 1 / 2`, `σ² = 1 / 2`, `C_{\mathrm{SI}} = I_3`, QR factorization, and `(P3)` attainment.
- `qrStrictSuboptWitness` & `qrStrictSuboptWitness_strict_subopt`: `3 × 2 × 2` system with
  `α = 1 / 2`, `σ² = 1 / 2`, `C_{\mathrm{SI}} = I_3`, `qrSumRate = log₂ 4 < log₂ 5 =
  macSumCapacity`.
- `overloadedMACWitness` & `overloadedMACWitness_feasible_ker_and_pos_capacity`: `2 × 2 × 3`
  overloaded system (`α = 1 / 2`, `σ² = 1 / 2`, `C_{\mathrm{SI}} = I_2`), nontrivial kernel,
  upper-triangular singularity obstruction, and positive MAC sum capacity.
- `nondegenerateOFDMAWitness` & `nondegenerateOFDMAWitness_feasible_and_noma_gt_oma`: `3 × 2` OFDMA
  system (`α = 1 / 2`, `σ² = 1`, `h_{\mathrm{SI}} = ![1, 1, 1]`), `ofdmaOMASumRate <
  ofdmaMACSumCapacity`, and `0 < ofdmaNormalizedSumRate`.
- `sdma_downlinkInterference_expectation_witness` &
  `ofdma_downlinkInterference_expectation_witness`: finite Rademacher product probability-space
  instantiations of `integral_normSq_downlinkInterference` and
  `integral_normSq_ofdmaDownlinkInterference`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_14830

open scoped ComplexOrder Matrix

/-! ### Diagonal Pre-Whitening Helpers -/

private lemma preWhiteningMatrix_diagonal (sys : SDMABackComSystem)
    (d : Fin sys.N → ℝ) (hd : ∀ i, 0 < d i)
    (hcov : sys.noiseSICovariance = Matrix.diagonal fun i ↦ (d i : ℂ)) :
    sys.preWhiteningMatrix =
      Matrix.diagonal fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ) := by
  open scoped MatrixOrder in
  let S : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
    Matrix.diagonal fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)
  let W : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
    Matrix.diagonal fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ Complex.zero_le_real.mpr (Real.sqrt_nonneg (d i))
  have hS_sq : S * S = sys.noiseSICovariance := by
    rw [hcov, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
  have hsqrt : CFC.sqrt sys.noiseSICovariance = S :=
    (CFC.sqrt_eq_iff sys.noiseSICovariance S
      sys.posDef_noiseSICovariance.posSemidef.nonneg hS_psd.nonneg).mpr hS_sq
  have hWS : W * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne', Complex.ofReal_one]
  rw [SDMABackComSystem.preWhiteningMatrix_def, hsqrt]
  exact Matrix.inv_eq_left_inv hWS

private lemma whitenedChannelMatrix_of_half (sys : SDMABackComSystem)
    (hp : sys.power = 1) (hσ : sys.noiseVar = 1 / 2)
    (hα : sys.siFactor = 1 / 2) (hsi : sys.siCov = 1) :
    sys.preWhiteningMatrix = 1 ∧
      sys.whitenedChannelMatrix = Matrix.of fun i m ↦ sys.bdChannel m i := by
  have hcov : sys.noiseSICovariance = Matrix.diagonal fun _ : Fin sys.N ↦ ((1 : ℝ) : ℂ) := by
    rw [SDMABackComSystem.noiseSICovariance_def, hp, hσ, hα, hsi, Complex.ofReal_one,
      Matrix.diagonal_one, ← add_smul]
    norm_num
  have hpw : sys.preWhiteningMatrix = 1 := by
    rw [preWhiteningMatrix_diagonal sys (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hcov]
    simp [Matrix.diagonal_one]
  refine ⟨hpw, ?_⟩
  ext i m
  rw [SDMABackComSystem.whitenedChannelMatrix_apply,
    SDMABackComSystem.whitenedChannelVec_def, hpw, Matrix.one_mulVec, Matrix.of_apply]

/-! ### 1. SDMA NOMA vs. OMA Strict Separation Witness -/

/-- Non-degenerate `2 × 2 × 2` SDMA BackCom system with `α = 1 / 2`,
`C_{\mathrm{SI}} = \mathrm{diag}(2, 1)`, and non-collinear channel vectors. -/
@[expose, reducible]
def benchmarkSystem : SDMABackComSystem where
  N := 2
  K := 2
  M := 2
  power := 1
  noiseVar := 1
  siFactor := 1 / 2
  beamformer := ![ ![1, 0], ![0, 1] ]
  dlChannel := ![ ![2, 1 / 2], ![1 / 2, 2] ]
  bdChannel := ![ ![1, 1 / 2], ![1 / 2, 1] ]
  bdUserGain := ![ ![1 / 2, 1 / 4], ![1 / 4, 1 / 2] ]
  siCov := Matrix.diagonal ![2, 1]
  power_pos := by norm_num
  noiseVar_pos := by norm_num
  siFactor_nonneg := by norm_num
  siFactor_le_one := by norm_num
  siCov_posSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num

private lemma benchmarkSystem_det_formula (c₀ c₁ : ℝ) :
    (1 + c₀ • Matrix.vecMulVec (benchmarkSystem.whitenedChannelVec 0)
        (star (benchmarkSystem.whitenedChannelVec 0)) +
      c₁ • Matrix.vecMulVec (benchmarkSystem.whitenedChannelVec 1)
        (star (benchmarkSystem.whitenedChannelVec 1))).det =
      (((1 + c₀ / 2 + c₁ / 8) * (1 + c₀ / 6 + 2 * c₁ / 3) -
        (c₀ + c₁) ^ 2 / 12 : ℝ) : ℂ) := by
  have hpw : benchmarkSystem.preWhiteningMatrix =
      Matrix.diagonal fun i : Fin 2 ↦ (((Real.sqrt (![2, 3 / 2] i))⁻¹ : ℝ) : ℂ) := by
    refine preWhiteningMatrix_diagonal benchmarkSystem ![2, 3 / 2]
      (fun i ↦ by fin_cases i <;> norm_num) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SDMABackComSystem.noiseSICovariance_def, benchmarkSystem] <;> norm_num
  have hw : ∀ m i : Fin 2, benchmarkSystem.whitenedChannelVec m i =
      (if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt (3 / 2) : ℝ) : ℂ)⁻¹) *
        (if m = i then 1 else 1 / 2) := fun m i ↦ by
    rw [SDMABackComSystem.whitenedChannelVec_def, hpw, Matrix.mulVec_diagonal]
    fin_cases m <;> fin_cases i <;> simp
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3 : ((Real.sqrt (3 / 2) : ℝ) : ℂ)⁻¹ ^ 2 = (2 / 3 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.vecMulVec_apply, Pi.star_apply, hw, Fin.isValue, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    star_mul', star_inv₀, RCLike.star_def, Complex.conj_ofReal, star_one, star_div₀, star_ofNat]
  ring_nf
  simp only [hsq2, hsq3]
  push_cast
  ring

/-- Concrete feasibility, non-strict dominance, and strict NOMA-over-OMA rate dominance
`omaSumRate < macSumCapacity` on `benchmarkSystem`. -/
theorem benchmarkSystem_feasible_and_noma_gt_oma :
    let τ : Fin benchmarkSystem.K → ℝ := ![1, 1]
    let η : Fin benchmarkSystem.M → ℝ := ![1 / 2, 1 / 2]
    let θ : Fin benchmarkSystem.M → ℝ := ![1 / 2, 1 / 2]
    let s₀ : Fin benchmarkSystem.N → ℂ := ![1, 1]
    η ∈ benchmarkSystem.sdmaFeasibleSet τ ∧
      benchmarkSystem.omaSumRate 2 θ η s₀ ≤ benchmarkSystem.macSumCapacity 2 η s₀ ∧
      benchmarkSystem.omaSumRate 2 θ η s₀ < benchmarkSystem.macSumCapacity 2 η s₀ := by
  intro τ η θ s₀
  have hfeas : η ∈ benchmarkSystem.sdmaFeasibleSet τ := by
    refine ⟨fun k ↦ ?_, fun m ↦ by fin_cases m <;> norm_num [η]⟩
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases k <;> · simp only [benchmarkSystem, η, τ, dotProduct, Fin.sum_univ_two]; norm_num
  have hle : benchmarkSystem.omaSumRate 2 θ η s₀ ≤ benchmarkSystem.macSumCapacity 2 η s₀ :=
    benchmarkSystem.omaSumRate_le_macSumCapacity (by norm_num)
      (fun m ↦ by fin_cases m <;> norm_num [θ])
      (by simp only [Fin.sum_univ_two, θ]; norm_num) (fun m ↦ (hfeas.2 m).1) s₀
  have hmul_val : ∀ m : Fin 2, η m * ‖benchmarkSystem.bdChannel m ⬝ᵥ s₀‖ ^ 2 = 9 / 8 := fun m ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases m <;> · simp only [benchmarkSystem, η, s₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hcov0 : (1 + benchmarkSystem.macCovTerm η s₀ 0).det.re = 7 / 4 := by
    have h := benchmarkSystem_det_formula (9 / 8) 0
    simp only [SDMABackComSystem.macCovTerm_def, hmul_val 0, zero_smul, add_zero] at h ⊢
    rw [h, Complex.ofReal_re]; norm_num
  have hcov1 : (1 + benchmarkSystem.macCovTerm η s₀ 1).det.re = 121 / 64 := by
    have h := benchmarkSystem_det_formula 0 (9 / 8)
    simp only [SDMABackComSystem.macCovTerm_def, hmul_val 1, zero_smul, add_zero] at h ⊢
    rw [h, Complex.ofReal_re]; norm_num
  have hcov_tot : (1 + ∑ m : Fin 2, benchmarkSystem.macCovTerm η s₀ m).det.re = 2947 / 1024 := by
    rw [Fin.sum_univ_two]
    have h := benchmarkSystem_det_formula (9 / 8) (9 / 8)
    simp only [SDMABackComSystem.macCovTerm_def, hmul_val 0, hmul_val 1, ← add_assoc] at h ⊢
    rw [h, Complex.ofReal_re]; norm_num
  have homa_val : 2 * benchmarkSystem.omaSumRate 2 θ η s₀ = Real.logb 2 (847 / 256) := by
    rw [SDMABackComSystem.omaSumRate_def, Fin.sum_univ_two]
    have hθ_0 : θ 0 = 1 / 2 := rfl
    have hθ_1 : θ 1 = 1 / 2 := rfl
    rw [hθ_0, hθ_1, hcov0, hcov1,
      show 2 * ((1 / 2 : ℝ) * Real.logb 2 (7 / 4) + (1 / 2 : ℝ) * Real.logb 2 (121 / 64)) =
        Real.logb 2 (7 / 4) + Real.logb 2 (121 / 64) by ring,
      ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  have hmac_val :
      2 * benchmarkSystem.macSumCapacity 2 η s₀ = Real.logb 2 (8684809 / 1048576) := by
    rw [SDMABackComSystem.macSumCapacity_def, hcov_tot,
      show (2 : ℝ) * Real.logb 2 (2947 / 1024) = Real.logb 2 ((2947 / 1024 : ℝ) ^ 2) by
        rw [Real.logb_pow]; norm_num]
    norm_num
  have hlt2 : 2 * benchmarkSystem.omaSumRate 2 θ η s₀ <
      2 * benchmarkSystem.macSumCapacity 2 η s₀ := by
    rw [homa_val, hmac_val]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hfeas, hle, by linarith⟩

/-! ### 2. QR-SIC Benchmark and Ergodic Attainment Witness -/

/-- Non-degenerate `3 × 2 × 2` benchmark SDMA BackCom system (`M = 2 ≤ 3 = N`) with
`α = 1 / 2`, `σ² = 1 / 2`, and `C_{\mathrm{SI}} = I_3` (so `A_{\mathrm{SI}} = I_3` and
`W_{\mathrm{pw}} = I_3`), yielding `H̃ = Matrix.qrWitnessAFinThreeTwo.map Complex.ofReal`. -/
@[expose, reducible]
def qrBenchmarkSystem : SDMABackComSystem where
  N := 3
  K := 2
  M := 2
  power := 1
  noiseVar := 1 / 2
  siFactor := 1 / 2
  beamformer := ![ ![1, 0, 0], ![0, 1, 0] ]
  dlChannel := ![ ![2, 0, 0], ![0, 2, 0] ]
  bdChannel := ![ ![3, 0, 4], ![3, 2, 4] ]
  bdUserGain := ![ ![1 / 2, 1 / 4], ![1 / 4, 1 / 2] ]
  siCov := 1
  power_pos := by norm_num
  noiseVar_pos := by norm_num
  siFactor_nonneg := by norm_num
  siFactor_le_one := by norm_num
  siCov_posSemidef := Matrix.PosSemidef.one

/-- Concrete rectangular QR factorization, feasibility, rate dominance, and global attainment
witness on `qrBenchmarkSystem`. -/
theorem qrBenchmarkSystem_qr_and_feasible :
    let hMN : qrBenchmarkSystem.M ≤ qrBenchmarkSystem.N := by decide
    let Q : Matrix (Fin qrBenchmarkSystem.N) (Fin qrBenchmarkSystem.N) ℂ :=
      Matrix.qrWitnessQFinThree.map Complex.ofReal
    let R : Matrix (Fin qrBenchmarkSystem.N) (Fin qrBenchmarkSystem.M) ℂ :=
      Matrix.qrWitnessRFinThreeTwo.map Complex.ofReal
    let η : Fin qrBenchmarkSystem.M → ℝ := ![1 / 4, 1 / 4]
    let τ : Fin qrBenchmarkSystem.K → ℝ := ![1, 1]
    let s₀ : Fin qrBenchmarkSystem.N → ℂ := ![1, 1, 0]
    Q ∈ Matrix.unitaryGroup (Fin qrBenchmarkSystem.N) ℂ ∧
      R.IsUpperTriangularRect ∧
      (∀ m : Fin qrBenchmarkSystem.M, 0 ≤ R (Fin.castLE hMN m) m) ∧
      qrBenchmarkSystem.whitenedChannelMatrix = Q * R ∧
      η ∈ qrBenchmarkSystem.sdmaFeasibleSet τ ∧
      qrBenchmarkSystem.qrSumRate hMN R 2 η s₀ ≤ qrBenchmarkSystem.macSumCapacity 2 η s₀ ∧
      ∃ ηStar ∈ qrBenchmarkSystem.sdmaFeasibleSet τ,
        IsMaxOn (fun η' ↦ qrBenchmarkSystem.qrErgodicSumRate hMN R 2 η')
          (qrBenchmarkSystem.sdmaFeasibleSet τ) ηStar := by
  intro hMN Q R η τ s₀
  obtain ⟨_, hQu, hRr, hdiag, hA⟩ := Matrix.exists_rect_qr_witness_fin_three_two
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin qrBenchmarkSystem.N) ℂ := by
    change (Matrix.qrWitnessQFinThree.map Complex.ofReal : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Matrix.unitaryGroup (Fin 3) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    have hQQ : Matrix.qrWitnessQFinThree * Matrix.qrWitnessQFinThreeᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp hQu
    ext i j
    have hij := congrArg Complex.ofReal (congr_fun₂ hQQ i j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, Matrix.one_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
      at hij
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, Matrix.one_apply]
    split_ifs at hij ⊢ <;> exact hij
  have hR_ut : R.IsUpperTriangularRect := fun i j hij ↦ by
    change (Matrix.qrWitnessRFinThreeTwo i j : ℂ) = 0; rw [hRr.apply hij, Complex.ofReal_zero]
  have hR_diag : ∀ m : Fin qrBenchmarkSystem.M, 0 ≤ R (Fin.castLE hMN m) m := fun m ↦
    Complex.zero_le_real.mpr (hdiag m)
  obtain ⟨_, hH⟩ := whitenedChannelMatrix_of_half qrBenchmarkSystem rfl rfl rfl rfl
  have hQR : qrBenchmarkSystem.whitenedChannelMatrix = Q * R := by
    rw [hH]; ext i j
    have hij := congrArg Complex.ofReal (congr_fun₂ hA i j)
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul] at hij
    change (qrBenchmarkSystem.bdChannel j i : ℂ) =
      ∑ x : Fin 3, (Matrix.qrWitnessQFinThree i x : ℂ) * (Matrix.qrWitnessRFinThreeTwo x j : ℂ)
    rw [← hij]; fin_cases i <;> fin_cases j <;> simp [qrBenchmarkSystem]
  have hfeas : η ∈ qrBenchmarkSystem.sdmaFeasibleSet τ := by
    refine ⟨fun k ↦ ?_, fun m ↦ by fin_cases m <;> norm_num [η]⟩
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases k <;>
    · simp only [qrBenchmarkSystem, η, τ, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
  have hle : qrBenchmarkSystem.qrSumRate hMN R 2 η s₀ ≤ qrBenchmarkSystem.macSumCapacity 2 η s₀ :=
    qrBenchmarkSystem.qrSumRate_le_macSumCapacity hMN (by norm_num) hQ_unit hR_ut hQR
      (fun m ↦ (hfeas.2 m).1) s₀
  exact ⟨hQ_unit, hR_ut, hR_diag, hQR, hfeas, hle,
    qrBenchmarkSystem.exists_isMaxOn_qrErgodicSumRate hMN R 2 τ ⟨η, hfeas⟩⟩

/-! ### 3. Strict QR-SIC Suboptimality Witness -/

/-- Non-degenerate `3 × 2 × 2` SDMA BackCom system with `α = 1 / 2`, `σ² = 1 / 2`, and
`C_{\mathrm{SI}} = I_3` built from `Matrix.qrStrictSepTFinThreeTwo`, exhibiting strict
suboptimality `qrSumRate < macSumCapacity`. -/
@[expose, reducible]
def qrStrictSuboptWitness : SDMABackComSystem where
  N := 3
  K := 2
  M := 2
  power := 1
  noiseVar := 1 / 2
  siFactor := 1 / 2
  beamformer := ![ ![1, 0, 0], ![0, 1, 0] ]
  dlChannel := ![ ![2, 0, 0], ![0, 2, 0] ]
  bdChannel := ![ ![1, 0, 0], ![1, 1, 0] ]
  bdUserGain := ![ ![1 / 2, 1 / 2], ![1 / 2, 1 / 2] ]
  siCov := 1
  power_pos := by norm_num
  noiseVar_pos := by norm_num
  siFactor_nonneg := by norm_num
  siFactor_le_one := by norm_num
  siCov_posSemidef := Matrix.PosSemidef.one

/-- Concrete strict separation witness `qrSumRate = log₂ 4 < log₂ 5 = macSumCapacity` on
`qrStrictSuboptWitness`. -/
theorem qrStrictSuboptWitness_strict_subopt :
    let hMN : qrStrictSuboptWitness.M ≤ qrStrictSuboptWitness.N := by decide
    let Q : Matrix (Fin qrStrictSuboptWitness.N) (Fin qrStrictSuboptWitness.N) ℂ := 1
    let R : Matrix (Fin qrStrictSuboptWitness.N) (Fin qrStrictSuboptWitness.M) ℂ :=
      Matrix.qrStrictSepTFinThreeTwo.map Complex.ofReal
    let η : Fin qrStrictSuboptWitness.M → ℝ := ![1, 1]
    let τ : Fin qrStrictSuboptWitness.K → ℝ := ![2, 2]
    let s₀ : Fin qrStrictSuboptWitness.N → ℂ := ![1, 0, 1]
    Q ∈ Matrix.unitaryGroup (Fin qrStrictSuboptWitness.N) ℂ ∧
      R.IsUpperTriangularRect ∧
      (∀ m : Fin qrStrictSuboptWitness.M, 0 ≤ R (Fin.castLE hMN m) m) ∧
      qrStrictSuboptWitness.whitenedChannelMatrix = Q * R ∧
      η ∈ qrStrictSuboptWitness.sdmaFeasibleSet τ ∧
      qrStrictSuboptWitness.qrSumRate hMN R 2 η s₀ = Real.logb 2 4 ∧
      qrStrictSuboptWitness.macSumCapacity 2 η s₀ = Real.logb 2 5 ∧
      qrStrictSuboptWitness.qrSumRate hMN R 2 η s₀ <
        qrStrictSuboptWitness.macSumCapacity 2 η s₀ := by
  intro hMN Q R η τ s₀
  obtain ⟨hT_ut, hprod4, _, _, _⟩ := Matrix.strict_qr_logDet_separation_fin_three_two
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin qrStrictSuboptWitness.N) ℂ := Submonoid.one_mem _
  have hR_ut : R.IsUpperTriangularRect := fun i j hij ↦ by
    change (Matrix.qrStrictSepTFinThreeTwo i j : ℂ) = 0; rw [hT_ut.apply hij, Complex.ofReal_zero]
  have hR_diag : ∀ m : Fin qrStrictSuboptWitness.M, 0 ≤ R (Fin.castLE hMN m) m := fun m ↦ by
    fin_cases m <;> simp [R, Matrix.qrStrictSepTFinThreeTwo_apply]
  obtain ⟨_, hH⟩ := whitenedChannelMatrix_of_half qrStrictSuboptWitness rfl rfl rfl rfl
  have hH_eq : qrStrictSuboptWitness.whitenedChannelMatrix = R := by
    rw [hH]; ext i j; fin_cases i <;> fin_cases j <;> simp [qrStrictSuboptWitness, R]
  have hQR : qrStrictSuboptWitness.whitenedChannelMatrix = Q * R := by rw [hH_eq, Matrix.one_mul]
  have hfeas : η ∈ qrStrictSuboptWitness.sdmaFeasibleSet τ := by
    refine ⟨fun k ↦ ?_, fun m ↦ by fin_cases m <;> norm_num [η]⟩
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases k <;>
    · simp only [qrStrictSuboptWitness, η, τ, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
  have hbd_s0 : ∀ m : Fin qrStrictSuboptWitness.M,
      qrStrictSuboptWitness.bdChannel m ⬝ᵥ s₀ = 1 := fun m ↦ by
    fin_cases m <;> · simp only [qrStrictSuboptWitness, s₀, dotProduct,
      Fin.sum_univ_three]; norm_num
  have hqr_val : qrStrictSuboptWitness.qrSumRate hMN R 2 η s₀ = Real.logb 2 4 := by
    rw [SDMABackComSystem.qrSumRate_def]
    simp only [SDMABackComSystem.qrDeviceRate_def]
    have hη_eq : ∀ m : Fin 2, η m = 1 := fun m ↦ by fin_cases m <;> rfl
    have hnorm_eq : ∀ m : Fin 2, ‖R (Fin.castLE hMN m) m‖ ^ 2 =
        ‖Matrix.qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2 := fun m ↦ by
      fin_cases m <;> simp [R, Matrix.qrStrictSepTFinThreeTwo_apply, Fin.castLE]
    simp_rw [hbd_s0, hη_eq, hnorm_eq, norm_one, one_pow, mul_one, Real.logb, ← Finset.sum_div]
    rw [← Real.log_prod fun m _ ↦ by positivity, hprod4]
  have hmac_val : qrStrictSuboptWitness.macSumCapacity 2 η s₀ = Real.logb 2 5 := by
    rw [qrStrictSuboptWitness.macSumCapacity_eq_logb_det_re_one_add_mul 2
      (fun m ↦ (hfeas.2 m).1) s₀]
    have hD : qrStrictSuboptWitness.powerAllocDiag η s₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qrStrictSuboptWitness, η, s₀, dotProduct, Fin.sum_univ_three]
    rw [hH_eq, hD, Matrix.mul_one]
    have hmat : ((1 : Matrix (Fin 3) (Fin 3) ℂ) + R * Rᴴ) =
        Matrix.of ![![(3 : ℂ), 1, 0], ![1, 2, 0], ![0, 0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hmat, Matrix.det_fin_three]; norm_num
  have hlt : qrStrictSuboptWitness.qrSumRate hMN R 2 η s₀ <
      qrStrictSuboptWitness.macSumCapacity 2 η s₀ := by
    rw [hqr_val, hmac_val]; exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hQ_unit, hR_ut, hR_diag, hQR, hfeas, hqr_val, hmac_val, hlt⟩

/-! ### 4. Overloaded MAC Nullspace and Upper-Triangular Singularity Witness -/

/-- Non-degenerate overloaded `2 × 2 × 3` SDMA BackCom system (`N = 2 < 3 = M`) with
`α = 1 / 2`, `σ² = 1 / 2`, and `C_{\mathrm{SI}} = I_2`. -/
@[expose, reducible]
def overloadedMACWitness : SDMABackComSystem where
  N := 2
  K := 2
  M := 3
  power := 1
  noiseVar := 1 / 2
  siFactor := 1 / 2
  beamformer := ![ ![1, 0], ![0, 1] ]
  dlChannel := ![ ![2, 0], ![0, 2] ]
  bdChannel := ![ ![1, 0], ![0, 1], ![1, 1] ]
  bdUserGain := ![ ![1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![1 / 2, 1 / 2] ]
  siCov := 1
  power_pos := by norm_num
  noiseVar_pos := by norm_num
  siFactor_nonneg := by norm_num
  siFactor_le_one := by norm_num
  siCov_posSemidef := Matrix.PosSemidef.one

/-- Concrete feasibility, nontrivial right kernel, upper-triangular equalizer singularity
obstruction, and strictly positive MAC sum capacity on `overloadedMACWitness`. -/
theorem overloadedMACWitness_feasible_ker_and_pos_capacity :
    let η : Fin overloadedMACWitness.M → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let τ : Fin overloadedMACWitness.K → ℝ := ![1, 1]
    let s₀ : Fin overloadedMACWitness.N → ℂ := ![1, 0]
    overloadedMACWitness.N < overloadedMACWitness.M ∧
      η ∈ overloadedMACWitness.sdmaFeasibleSet τ ∧
      ((∃ v : Fin overloadedMACWitness.M → ℂ,
        v ≠ 0 ∧ overloadedMACWitness.whitenedChannelMatrix *ᵥ v = 0) ∧
        ∀ B : Matrix (Fin 3) (Fin 2) ℂ,
          (B * overloadedMACWitness.whitenedChannelMatrix).IsUpperTriangular →
            ∃ m : Fin 3, (B * overloadedMACWitness.whitenedChannelMatrix) m m = 0) ∧
      0 < overloadedMACWitness.macSumCapacity 2 η s₀ := by
  intro η τ s₀
  have hNM : overloadedMACWitness.N < overloadedMACWitness.M := by decide
  have hfeas : η ∈ overloadedMACWitness.sdmaFeasibleSet τ := by
    refine ⟨fun k ↦ ?_, fun m ↦ by fin_cases m <;> norm_num [η]⟩
    rw [Fin.sum_univ_three]
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dotProduct, Fin.sum_univ_two]
    fin_cases k <;> · simp only [overloadedMACWitness, η, τ]; norm_num
  have hker := overloadedMACWitness.overloaded_matrix_ker_nontrivial
    hNM overloadedMACWitness.whitenedChannelMatrix
  let θ : Fin overloadedMACWitness.M → ℝ := ![1, 0, 0]
  have homa := overloadedMACWitness.omaSumRate_le_macSumCapacity (b := 2) (by norm_num) (θ := θ)
    (fun m ↦ by fin_cases m <;> norm_num [θ])
    (by rw [Fin.sum_univ_three]; norm_num [θ]) (fun m ↦ (hfeas.2 m).1) s₀
  obtain ⟨hpw, _⟩ := whitenedChannelMatrix_of_half overloadedMACWitness rfl rfl rfl rfl
  have homa_pos : 0 < overloadedMACWitness.omaSumRate 2 θ η s₀ := by
    rw [overloadedMACWitness.omaSumRate_eq_sum_logb_one_add_normSq 2 θ η s₀, Fin.sum_univ_three]
    have hθ_val : θ (0 : Fin 3) = 1 ∧ θ (1 : Fin 3) = 0 ∧ θ (2 : Fin 3) = 0 := ⟨rfl, rfl, rfl⟩
    rw [hθ_val.1, hθ_val.2.1, hθ_val.2.2]
    simp only [one_mul, zero_mul, add_zero]
    refine Real.logb_pos (by norm_num) ?_
    have hbd_0 : overloadedMACWitness.bdChannel (0 : Fin 3) ⬝ᵥ s₀ = 1 := by
      simp only [overloadedMACWitness, s₀, dotProduct, Fin.sum_univ_two]; norm_num
    have hw_0 : ∑ i : Fin overloadedMACWitness.N,
        ‖overloadedMACWitness.whitenedChannelVec (0 : Fin 3) i‖ ^ 2 = 1 := by
      rw [SDMABackComSystem.whitenedChannelVec_def, hpw, Matrix.one_mulVec, Fin.sum_univ_two]
      norm_num
    rw [show η (0 : Fin 3) = 1 / 2 from rfl, hbd_0, hw_0]; norm_num
  exact ⟨hNM, hfeas, hker, lt_of_lt_of_le homa_pos homa⟩

/-! ### 5. OFDMA-NOMA vs. OFDMA-OMA Strict Separation Witness -/

/-- Non-degenerate `3 × 2` OFDMA BackCom system with `K = 3` subcarriers, `M = 2` BackCom
devices, `P₀ = 1`, `σ² = 1`, `α = 1 / 2`, and `h_{\mathrm{SI}} = ![1, 1, 1]`. -/
@[expose, reducible]
def nondegenerateOFDMAWitness : OFDMABackComSystem where
  K := 3
  M := 2
  power := 1
  noiseVar := 1
  siFactor := 1 / 2
  dlSubcarrierGain := ![2, 2, 2]
  fwdChannel := fun _ _ ↦ 1
  bdUserGain := fun _ _ ↦ 1 / 2
  bwdChannel := ![ ![1, 1, 2], ![1, 1, -1] ]
  siChannel := ![1, 1, 1]
  power_pos := by norm_num
  noiseVar_pos := by norm_num
  siFactor_nonneg := by norm_num
  siFactor_le_one := by norm_num

private lemma ofdmaWitness_det_formula (c₀ c₁ : ℝ) :
    let x : Fin nondegenerateOFDMAWitness.K → ℂ := ![1, Complex.I, -1]
    (1 + ((c₀ : ℂ) • Matrix.vecMulVec
        (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 0)
        (star (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 0)) +
      (c₁ : ℂ) • Matrix.vecMulVec
        (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 1)
        (star (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 1)))).det =
      (((1 + 4 * c₀) * (1 + 2 * c₁) : ℝ) : ℂ) := by
  intro x
  let w : ℂ := ((Real.sqrt (3 / 2) : ℝ) : ℂ)⁻¹
  have hscale : ∀ k : Fin 3,
      ofdmaWhiteningScale nondegenerateOFDMAWitness k = (Real.sqrt (3 / 2))⁻¹ := fun k ↦ by
    rw [ofdmaWhiteningScale_def, ofdmaSubcarrierNoiseVar_def]
    fin_cases k <;> simp <;> norm_num
  have hcol : ∀ (m : Fin 2) (k : Fin 3),
      ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x m k =
        if k = 0 then w else if k = 1 then w * Complex.I
        else (if m = 0 then -2 * w else w) := fun m k ↦ by
    rw [ofdmaEffectiveChannelCol_apply, ofdmaEffectiveChannelMatrix_def, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.diagonal_apply, Matrix.conjTranspose_apply, ofdmaWhitenedChannelMatrix_apply,
      ofdmaWhitenedSubcarrierVec_apply, hscale]
    fin_cases m <;> fin_cases k <;> simp [x, w] <;> ring
  have hw_star : star w = w := by simp [w, RCLike.star_def, Complex.conj_ofReal]
  have hp2 : w ^ 2 = (2 / 3 : ℂ) := by
    dsimp only [w]; rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp4 : w ^ 4 = (4 / 9 : ℂ) := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hp2]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, hcol, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide,
    star_mul', star_neg, hw_star, RCLike.star_def, Complex.conj_I, star_ofNat]
  ring_nf
  simp only [Complex.I_sq, hp2, hp4]
  push_cast
  ring

/-- Concrete feasibility, strict OFDMA-NOMA vs. OFDMA-OMA dominance, and strictly positive
subcarrier-normalized sum rate on `nondegenerateOFDMAWitness`. -/
theorem nondegenerateOFDMAWitness_feasible_and_noma_gt_oma :
    let τ : Fin nondegenerateOFDMAWitness.K → ℝ := ![1, 1, 1]
    let η : Fin nondegenerateOFDMAWitness.M → ℝ := ![1 / 2, 1 / 2]
    let θ : Fin nondegenerateOFDMAWitness.M → ℝ := ![1 / 2, 1 / 2]
    let x : Fin nondegenerateOFDMAWitness.K → ℂ := ![1, Complex.I, -1]
    η ∈ ofdmaFeasibleSet nondegenerateOFDMAWitness τ ∧
      ofdmaOMASumRate nondegenerateOFDMAWitness η θ x <
        ofdmaMACSumCapacity nondegenerateOFDMAWitness η x ∧
      0 < ofdmaNormalizedSumRate nondegenerateOFDMAWitness η x := by
  intro τ η θ x
  have hfeas : η ∈ ofdmaFeasibleSet nondegenerateOFDMAWitness τ := by
    refine ⟨fun m ↦ by fin_cases m <;> norm_num [η], fun k ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases k <;> · simp only [nondegenerateOFDMAWitness, η, τ]; norm_num
  have h0 : η 0 = 1 / 2 := rfl
  have h1 : η 1 = 1 / 2 := rfl
  have hnoma : ofdmaMACSumCapacity nondegenerateOFDMAWitness η x = Real.logb 2 6 := by
    rw [ofdmaMACSumCapacity_def, Fin.sum_univ_two, h0, h1]
    have h := ofdmaWitness_det_formula (1 / 2) (1 / 2)
    dsimp only [x] at h; rw [h, Complex.ofReal_re]; norm_num
  have hslot0 : (1 + (η 0 : ℂ) • Matrix.vecMulVec
      (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 0)
      (star (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 0))).det.re = 3 := by
    have h := ofdmaWitness_det_formula (1 / 2) 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    rw [h0, h, Complex.ofReal_re]; norm_num
  have hslot1 : (1 + (η 1 : ℂ) • Matrix.vecMulVec
      (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 1)
      (star (ofdmaEffectiveChannelCol nondegenerateOFDMAWitness x 1))).det.re = 2 := by
    have h := ofdmaWitness_det_formula 0 (1 / 2)
    simp only [Complex.ofReal_zero, zero_smul, zero_add] at h
    rw [h1, h, Complex.ofReal_re]; norm_num
  have homa : ofdmaOMASumRate nondegenerateOFDMAWitness η θ x = (1 / 2 : ℝ) * Real.logb 2 6 := by
    rw [ofdmaOMASumRate_def, Fin.sum_univ_two]
    have hθ0 : θ 0 = 1 / 2 := rfl
    have hθ1 : θ 1 = 1 / 2 := rfl
    rw [hθ0, hθ1, hslot0, hslot1, ← mul_add, ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog6_pos : 0 < Real.logb 2 6 := Real.logb_pos (by norm_num) (by norm_num)
  have hnorm_pos : 0 < ofdmaNormalizedSumRate nondegenerateOFDMAWitness η x := by
    rw [ofdmaNormalizedSumRate_def, hnoma,
      show (nondegenerateOFDMAWitness.K : ℝ) = 3 by norm_num [nondegenerateOFDMAWitness]]
    exact div_pos hlog6_pos (by norm_num)
  exact ⟨hfeas, by rw [homa, hnoma]; linarith, hnorm_pos⟩

/-! ### 6. Concrete Finite Probability-Space Downlink Interference Witnesses -/

private lemma rademacherPi_coord_properties {ι : Type} [Fintype ι] :
    let μ₀ : MeasureTheory.Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let P : MeasureTheory.Measure (ι → Bool) := MeasureTheory.Measure.pi fun _ : ι ↦ μ₀
    let rad : Bool → ℂ := fun b ↦ if b then 1 else -1
    ProbabilityTheory.iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ rad (ω i)) P ∧
      (∀ i : ι, MeasureTheory.MemLp (fun ω : ι → Bool ↦ rad (ω i)) 2 P) ∧
      (∀ i : ι, ∫ ω : ι → Bool, rad (ω i) ∂P = 0) ∧
      (∀ i : ι, ∫ ω : ι → Bool, ‖rad (ω i)‖ ^ 2 ∂P = 1) := by
  intro μ₀ P rad
  refine ⟨ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable rad).aemeasurable,
    fun i ↦ MeasureTheory.MemLp.of_bound
      ((measurable_of_countable rad).comp (measurable_pi_apply i)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp [rad]),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmap := (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ μ₀) i).map_eq
    have hint : ∫ ω : ι → Bool, rad (ω i) ∂P = ∫ b : Bool, rad b ∂μ₀ := by
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable rad).aestronglyMeasurable]
    rw [hint]
    simp only [μ₀, ProbabilityTheory.integral_bernoulliMeasure, rad, ↓reduceIte,
      Bool.false_eq_true, Complex.real_smul]
    norm_num
  · have hmap := (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ μ₀) i).map_eq
    have hint : ∫ ω : ι → Bool, ‖rad (ω i)‖ ^ 2 ∂P = ∫ b : Bool, ‖rad b‖ ^ 2 ∂μ₀ := by
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable (fun b : Bool ↦ ‖rad b‖ ^ 2)).aestronglyMeasurable]
    rw [hint]
    simp only [μ₀, ProbabilityTheory.integral_bernoulliMeasure, rad, ↓reduceIte,
      Bool.false_eq_true, norm_one, norm_neg, one_pow, smul_eq_mul]
    norm_num

private lemma rademacherSum_sdma_bundle (K M : ℕ) :
    let Ω := (Fin K ⊕ Fin M) → Bool
    let P : MeasureTheory.Measure Ω :=
      MeasureTheory.Measure.pi fun _ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let rad : Bool → ℂ := fun b ↦ if b then 1 else -1
    let x : Ω → Fin K → ℂ := fun ω j ↦ rad (ω (Sum.inl j))
    let s : Ω → Fin M → ℂ := fun ω m ↦ rad (ω (Sum.inr m))
    AEMeasurable x P ∧ AEMeasurable s P ∧
      ProbabilityTheory.iIndepFun (fun m ω ↦ s ω m) P ∧ ProbabilityTheory.IndepFun s x P ∧
      (∀ m, ∫ ω, s ω m ∂P = 0) ∧ (∀ m, ∫ ω, ‖s ω m‖ ^ 2 ∂P = 1) ∧
      (∀ j, ∫ ω, ‖x ω j‖ ^ 2 ∂P = 1) ∧
      (∀ j l, j ≠ l → ∫ ω, x ω j * star (x ω l) ∂P = 0) := by
  intro Ω P rad x s
  obtain ⟨hindep_all, _, hmean_all, hvar_all⟩ := rademacherPi_coord_properties (ι := Fin K ⊕ Fin M)
  have hx_meas : AEMeasurable x P := (Measurable.of_eval fun j ↦
    (measurable_of_countable rad).comp (measurable_pi_apply (Sum.inl j))).aemeasurable
  have hs_meas : AEMeasurable s P := (Measurable.of_eval fun m ↦
    (measurable_of_countable rad).comp (measurable_pi_apply (Sum.inr m))).aemeasurable
  have hsx_indep : ProbabilityTheory.IndepFun s x P := by
    let S : Finset (Fin K ⊕ Fin M) := Finset.univ.image Sum.inr
    let T : Finset (Fin K ⊕ Fin M) := Finset.univ.image Sum.inl
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    exact (hindep_all.indepFun_finset S T hST
      (fun i ↦ (measurable_of_countable rad).comp (measurable_pi_apply i))).comp
      (Measurable.of_eval fun m ↦
        measurable_pi_apply (⟨Sum.inr m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ : S))
      (Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨Sum.inl k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : T))
  refine ⟨hx_meas, hs_meas, hindep_all.precomp Sum.inr_injective, hsx_indep,
    fun m ↦ hmean_all (Sum.inr m), fun m ↦ hvar_all (Sum.inr m),
    fun j ↦ hvar_all (Sum.inl j), fun j l hjl ↦ ?_⟩
  have hind_star : ProbabilityTheory.IndepFun (fun ω ↦ x ω j) (fun ω ↦ star (x ω l)) P :=
    (hindep_all.indepFun (Sum.inl_injective.ne hjl)).comp measurable_id continuous_star.measurable
  rw [hind_star.integral_fun_mul_eq_mul_integral
    ((measurable_of_countable rad).comp (measurable_pi_apply (Sum.inl j))).aestronglyMeasurable
    (continuous_star.measurable.comp
      ((measurable_of_countable rad).comp (measurable_pi_apply (Sum.inl l)))).aestronglyMeasurable,
    hmean_all (Sum.inl j), zero_mul]

/-- Concrete finite Rademacher product probability-space witness instantiating
`SDMABackComSystem.integral_normSq_downlinkInterference` on `benchmarkSystem`, proving
all independence and moment hypotheses and obtaining the exact nonzero expected interference
power `25 / 128` at every downlink user. -/
theorem sdma_downlinkInterference_expectation_witness :
    let Ω := (Fin benchmarkSystem.K ⊕ Fin benchmarkSystem.M) → Bool
    let P : MeasureTheory.Measure Ω :=
      MeasureTheory.Measure.pi fun _ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let rad : Bool → ℂ := fun b ↦ if b then 1 else -1
    let x : Ω → Fin benchmarkSystem.K → ℂ := fun ω j ↦ rad (ω (Sum.inl j))
    let s : Ω → Fin benchmarkSystem.M → ℂ := fun ω m ↦ rad (ω (Sum.inr m))
    let η : Fin benchmarkSystem.M → ℝ := ![1 / 2, 1 / 2]
    MeasureTheory.IsProbabilityMeasure P ∧
      AEMeasurable x P ∧ AEMeasurable s P ∧
      ProbabilityTheory.iIndepFun (fun m ω ↦ s ω m) P ∧ ProbabilityTheory.IndepFun s x P ∧
      (∀ m, ∫ ω, s ω m ∂P = 0) ∧ (∀ m, ∫ ω, ‖s ω m‖ ^ 2 ∂P = 1) ∧
      (∀ j, ∫ ω, ‖x ω j‖ ^ 2 ∂P = 1) ∧
      (∀ j l, j ≠ l → ∫ ω, x ω j * star (x ω l) ∂P = 0) ∧
      (∀ k : Fin benchmarkSystem.K,
        ∫ ω, ‖benchmarkSystem.downlinkInterference η (x ω) (s ω) k‖ ^ 2 ∂P = 25 / 128 ∧
          0 < ∫ ω, ‖benchmarkSystem.downlinkInterference η (x ω) (s ω) k‖ ^ 2 ∂P) := by
  intro Ω P rad x s η
  obtain ⟨hx_meas, hs_meas, hs_indep, hsx_indep, hs_mean, hs_var, hx_norm, hx_orth⟩ :=
    rademacherSum_sdma_bundle benchmarkSystem.K benchmarkSystem.M
  refine ⟨inferInstance, hx_meas, hs_meas, hs_indep, hsx_indep, hs_mean, hs_var, hx_norm,
    hx_orth, fun k ↦ ?_⟩
  have heq := benchmarkSystem.integral_normSq_downlinkInterference (η := η)
    (fun m ↦ by fin_cases m <;> norm_num [η]) hx_meas hs_meas hs_indep hsx_indep
    hs_mean hs_var hx_norm hx_orth k
  have hval : benchmarkSystem.power * ∑ m : Fin benchmarkSystem.M,
      η m * ‖benchmarkSystem.bdUserGain m k‖ ^ 2 *
        ∑ j : Fin benchmarkSystem.K,
          ‖benchmarkSystem.bdChannel m ⬝ᵥ benchmarkSystem.beamformer j‖ ^ 2 = 25 / 128 := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dotProduct, Fin.sum_univ_two]
    fin_cases k <;> · simp only [benchmarkSystem, η]; norm_num
  rw [heq, hval]
  exact ⟨rfl, by norm_num⟩

/-- Concrete finite Rademacher product probability-space witness instantiating
`integral_normSq_ofdmaDownlinkInterference` on `nondegenerateOFDMAWitness`, proving
joint mutual independence and moment hypotheses and obtaining the exact nonzero expected
interference power `1 / 4` at every subcarrier. -/
theorem ofdma_downlinkInterference_expectation_witness :
    let Ω := (Fin nondegenerateOFDMAWitness.K ⊕ Fin nondegenerateOFDMAWitness.M) → Bool
    let P : MeasureTheory.Measure Ω :=
      MeasureTheory.Measure.pi fun _ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let rad : Bool → ℂ := fun b ↦ if b then 1 else -1
    let x : Fin nondegenerateOFDMAWitness.K → Ω → ℂ := fun k ω ↦ rad (ω (Sum.inl k))
    let s : Fin nondegenerateOFDMAWitness.M → Ω → ℂ := fun m ω ↦ rad (ω (Sum.inr m))
    let η : Fin nondegenerateOFDMAWitness.M → ℝ := ![1 / 2, 1 / 2]
    MeasureTheory.IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun (Sum.elim x s) P ∧
      (∀ k, MeasureTheory.MemLp (x k) 2 P) ∧ (∀ m, MeasureTheory.MemLp (s m) 2 P) ∧
      (∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂P = 1) ∧
      (∀ m, ∫ ω, s m ω ∂P = 0) ∧ (∀ m, ∫ ω, ‖s m ω‖ ^ 2 ∂P = 1) ∧
      (∀ k : Fin nondegenerateOFDMAWitness.K,
        ∫ ω, ‖ofdmaDownlinkInterference nondegenerateOFDMAWitness η
            (fun k' ↦ x k' ω) (fun m ↦ s m ω) k‖ ^ 2 ∂P = 1 / 4 ∧
          0 < ∫ ω, ‖ofdmaDownlinkInterference nondegenerateOFDMAWitness η
            (fun k' ↦ x k' ω) (fun m ↦ s m ω) k‖ ^ 2 ∂P) := by
  intro Ω P rad x s η
  obtain ⟨hindep_all, hmem_all, hmean_all, hvar_all⟩ :=
    rademacherPi_coord_properties
      (ι := Fin nondegenerateOFDMAWitness.K ⊕ Fin nondegenerateOFDMAWitness.M)
  have hIndep : ProbabilityTheory.iIndepFun (Sum.elim x s) P := by
    have hsum_eq : Sum.elim x s =
        fun (i : Fin nondegenerateOFDMAWitness.K ⊕ Fin nondegenerateOFDMAWitness.M)
          (ω : Ω) ↦ rad (ω i) := by ext i ω; cases i <;> rfl
    rw [hsum_eq]; exact hindep_all
  refine ⟨inferInstance, hIndep, fun k ↦ hmem_all (Sum.inl k), fun m ↦ hmem_all (Sum.inr m),
    fun k ↦ hvar_all (Sum.inl k), fun m ↦ hmean_all (Sum.inr m),
    fun m ↦ hvar_all (Sum.inr m), fun k ↦ ?_⟩
  have heq := integral_normSq_ofdmaDownlinkInterference nondegenerateOFDMAWitness (η := η)
    (fun m ↦ by fin_cases m <;> norm_num [η]) k hIndep
    (hmem_all (Sum.inl k)) (fun m ↦ hmem_all (Sum.inr m))
    (hvar_all (Sum.inl k)) (fun m ↦ hmean_all (Sum.inr m)) (fun m ↦ hvar_all (Sum.inr m))
  have hval : nondegenerateOFDMAWitness.power * ∑ m : Fin nondegenerateOFDMAWitness.M,
      η m * ‖nondegenerateOFDMAWitness.bdUserGain m k‖ ^ 2 *
        ‖nondegenerateOFDMAWitness.fwdChannel m k‖ ^ 2 = 1 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases k <;> · simp only [η]; norm_num
  rw [heq, hval]
  exact ⟨rfl, by norm_num⟩

end Papers.arxiv_2105_14830
