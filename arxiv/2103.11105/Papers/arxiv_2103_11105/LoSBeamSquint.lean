module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Chen, Da Chen, and Tao Jiang, "Beam-Squint Mitigating for Reconfigurable Intelligent Surface
Aided Wideband MmWave Communications", arXiv:2103.11105 (v1), https://arxiv.org/abs/2103.11105.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2103_11105.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# LoS Beam-Squint Analysis and Central-Subcarrier Phase Design

Formalizes Section III.B of `arXiv:2103.11105v1` on line-of-sight (LoS) RIS-aided wideband mmWave
systems inside `namespace Papers.arxiv_2103_11105`: effective LoS channel factorization,
per-subcarrier coherent array gain optimality over real phase vectors and diagonal unit-modulus
RIS matrices, exact phase-alignment characterization, concave-Jensen sum-rate upper bounds, and
central-frequency equivalence, strict odd-grid $\ell_1$ optimality, and strict $\ell_2$ optimality
of the central-subcarrier phase design.
-/

public section

open scoped Matrix ComplexConjugate
open PaperLib

namespace Papers.arxiv_2103_11105

/-! ### 1. Coherent Array Sum and LoS Effective Channel Gain -/

/-- Exact effective LoS channel vector factorization for `0 < M`. -/
theorem losChannel_mul_ris_mul_bsRis {M : ℕ} (hM : 0 < M) (N : ℕ)
    (αRu βRu αBR βBR : ℂ) (φRu φBR ψBR : ℝ) (φ : Fin M → ℝ) :
    losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR =
      (αRu * βRu * αBR * βBR * losArraySum M φBR φRu φ) •
        (((Real.sqrt N : ℝ) : ℂ) • (ulaCol N ψBR)ᴴ) := by
  rw [losUserChannel_def, bsRisChannel_def]
  ext i j; fin_cases i
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, ulaCol_apply]
  have hmid :
      ((ulaCol M φRu)ᴴ * risPhaseMatrix φ * (ulaCol M φBR * (ulaCol N ψBR)ᴴ)) 0 j =
        (((M : ℝ)⁻¹ : ℝ) : ℂ) * losArraySum M φBR φRu φ * star (ulaVec N ψBR j) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol (m : Fin M) :
        ((risPhaseMatrix φ * (ulaCol M φBR * (ulaCol N ψBR)ᴴ)) m j) =
          (risPhaseVec φ m * ulaVec M φBR m) * star (ulaVec N ψBR j) := by
      rw [risPhaseMatrix_def, Matrix.diagonal_mul, Matrix.mul_apply]; simp [mul_assoc]
    simp only [Matrix.conjTranspose_apply, ulaCol_apply, hcol, ← mul_assoc]
    rw [← Finset.sum_mul, losArraySum_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ulaVec_apply, ulaVec_apply, risPhaseVec_apply]
    have hinv : star (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) =
        (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg M)]
    have hexp :
        star (Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * φRu) * Complex.I)) *
          Complex.exp (↑(φ m) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * φBR) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [star_mul]
    calc _ = (star (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ)) *
            (star (Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * φRu) * Complex.I)) *
              Complex.exp (↑(φ m) * Complex.I) *
              Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * φBR) * Complex.I)) := by ring
      _ = _ := by rw [hinv, hexp]
  change ((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR *
      (((Real.sqrt M : ℝ) : ℂ) * αRu * βRu *
        ((ulaCol M φRu)ᴴ * risPhaseMatrix φ * (ulaCol M φBR * (ulaCol N ψBR)ᴴ)) 0 j) =
    αRu * βRu * αBR * βBR * losArraySum M φBR φRu φ *
      (((Real.sqrt N : ℝ) : ℂ) * star (ulaVec N ψBR j))
  rw [hmid]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsqrtMN :
      (((Real.sqrt (M * N) : ℝ) : ℂ) * (((Real.sqrt M : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ))) =
        ((Real.sqrt N : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_mul (Nat.cast_nonneg M)]
    congr 1
    rw [show Real.sqrt M * Real.sqrt N * (Real.sqrt M * (M : ℝ)⁻¹) =
        (Real.sqrt M * Real.sqrt M) * (M : ℝ)⁻¹ * Real.sqrt N by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg M), mul_inv_cancel₀ hM0, one_mul]
  calc _ = αRu * βRu * αBR * βBR * losArraySum M φBR φRu φ *
          ((((Real.sqrt (M * N) : ℝ) : ℂ) *
            (((Real.sqrt M : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ))) *
            star (ulaVec N ψBR j)) := by ring
    _ = _ := by rw [hsqrtMN]

/-- Exact LoS effective channel squared norm identity for `0 < M` and `0 < N`. -/
theorem rowNormSq_losChannel_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (αRu βRu αBR βBR : ℂ) (φRu φBR ψBR : ℝ) (φ : Fin M → ℝ) :
    rowNormSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) =
      (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 *
        ‖losArraySum M φBR φRu φ‖ ^ 2 := by
  rw [losChannel_mul_ris_mul_bsRis hM N αRu βRu αBR βBR φRu φBR ψBR φ, rowNormSq_def]
  have hula : ∑ n : Fin N, ‖ulaVec N ψBR n‖ ^ 2 = 1 := by
    simp only [ulaVec_apply, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N)), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, ulaCol_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, norm_star, Real.norm_of_nonneg (Real.sqrt_nonneg N), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.mul_sum, hula]; ring

/-- Unit-gain specialization of the LoS effective channel squared norm. -/
theorem rowNormSq_losChannel_unitGains {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {αRu βRu αBR βBR : ℂ}
    (hαRu : ‖αRu‖ = 1) (hβRu : ‖βRu‖ = 1) (hαBR : ‖αBR‖ = 1) (hβBR : ‖βBR‖ = 1)
    (φRu φBR ψBR : ℝ) (φ : Fin M → ℝ) :
    rowNormSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) =
      (N : ℝ) * ‖losArraySum M φBR φRu φ‖ ^ 2 := by
  rw [rowNormSq_losChannel_eq hM hN αRu βRu αBR βBR φRu φBR ψBR φ, hαRu, hβRu, hαBR, hβBR]; ring

/-- Exact LoS subcarrier achievable rate in terms of `‖losArraySum M φBR φRu φ‖ ^ 2`. -/
theorem losSubcarrierRate_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (P σSq : ℝ)
    (αRu βRu αBR βBR : ℂ) (φRu φBR ψBR : ℝ) (φ : Fin M → ℝ) :
    subcarrierRate P σSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) =
      Real.logb 2
        (1 + (P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq) *
          ‖losArraySum M φBR φRu φ‖ ^ 2) := by
  rw [subcarrierRate_def, rowNormSq_losChannel_eq hM hN]; ring_nf

/-! ### 2. Per-Subcarrier Coherent Gain Bound and Lemma 1 -/

/-- Triangle inequality bound `‖losArraySum M φBR φRu φ‖ ≤ M`. -/
theorem norm_losArraySum_le (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ) :
    ‖losArraySum M φBR φRu φ‖ ≤ M := by
  rw [losArraySum_def]; refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun m _ ↦ Complex.norm_exp_ofReal_mul_I _]; simp

/-- Squared coherent array gain bound `‖losArraySum M φBR φRu φ‖ ^ 2 ≤ M ^ 2`. -/
theorem normSq_losArraySum_le (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ) :
    ‖losArraySum M φBR φRu φ‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_losArraySum_le M φBR φRu φ) 2

/-- Applying `losOptPhase` plus any uniform offset `C` achieves squared array gain `M ^ 2`. -/
theorem normSq_losArraySum_losOptPhase_add_const (M : ℕ) (φBR φRu C : ℝ) :
    ‖losArraySum M φBR φRu (fun m ↦ losOptPhase φBR φRu m + C)‖ ^ 2 = (M : ℝ) ^ 2 := by
  rw [losArraySum_def]
  have hterm (m : Fin M) :
      Complex.exp
          (↑(2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + (losOptPhase φBR φRu m + C)) * Complex.I) =
        Complex.exp (↑C * Complex.I) := by
    congr 2; rw [losOptPhase_def]; push_cast; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Applying `losOptPhase` achieves exact coherent array gain `M ^ 2`. -/
@[simp]
theorem normSq_losArraySum_losOptPhase (M : ℕ) (φBR φRu : ℝ) :
    ‖losArraySum M φBR φRu (losOptPhase φBR φRu)‖ ^ 2 = (M : ℝ) ^ 2 := by
  simpa using normSq_losArraySum_losOptPhase_add_const M φBR φRu 0

/-- Global optimality of `losOptPhase` for subcarrier achievable rate over all phase vectors. -/
theorem losSubcarrierRate_le_losOptPhase {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : ℂ) (φRu φBR ψBR : ℝ) (φ : Fin M → ℝ) :
    subcarrierRate P σSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
      subcarrierRate P σSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix (losOptPhase φBR φRu) *
          bsRisChannel M N αBR βBR φBR ψBR) := by
  rw [losSubcarrierRate_eq hM hN, losSubcarrierRate_eq hM hN, normSq_losArraySum_losOptPhase]
  have hle := normSq_losArraySum_le M φBR φRu φ
  have hc : 0 ≤ P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq := by positivity
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hle hc])

/-- Global optimality of `risPhaseMatrix (losOptPhase φBR φRu)` over all diagonal unit-modulus
RIS matrices `Φ` satisfying `IsUnitModulusDiag Φ`. -/
theorem losSubcarrierRate_le_losOptPhase_diag {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : ℂ) (φRu φBR ψBR : ℝ)
    {Φ : Matrix (Fin M) (Fin M) ℂ} (hΦ : IsUnitModulusDiag Φ) :
    subcarrierRate P σSq
        (losUserChannel M αRu βRu φRu * Φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
      subcarrierRate P σSq
        (losUserChannel M αRu βRu φRu * risPhaseMatrix (losOptPhase φBR φRu) *
          bsRisChannel M N αBR βBR φBR ψBR) := by
  obtain ⟨φ, rfl⟩ := (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag Φ).mp hΦ
  exact losSubcarrierRate_le_losOptPhase hM hN hP hσ αRu βRu αBR βBR φRu φBR ψBR φ

/-- Maximizing subcarrier achievable rate over `S` is equivalent to maximizing
`‖losArraySum M φBR φRu φ‖ ^ 2` over `S`. -/
theorem argmax_losSubcarrierRate_iff_argmax_normSq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    {αRu βRu αBR βBR : ℂ}
    (hαRu : αRu ≠ 0) (hβRu : βRu ≠ 0) (hαBR : αBR ≠ 0) (hβBR : βBR ≠ 0)
    (φRu φBR ψBR : ℝ) (S : Set (Fin M → ℝ)) (φ₀ : Fin M → ℝ) :
    (∀ φ ∈ S,
      subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
        subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ₀ * bsRisChannel M N αBR βBR φBR ψBR)) ↔
      (∀ φ ∈ S, ‖losArraySum M φBR φRu φ‖ ^ 2 ≤ ‖losArraySum M φBR φRu φ₀‖ ^ 2) := by
  set c : ℝ := P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq
  have hc : 0 < c := by
    have := norm_pos_iff.mpr hαRu; have := norm_pos_iff.mpr hβRu
    have := norm_pos_iff.mpr hαBR; have := norm_pos_iff.mpr hβBR; positivity
  have hiff (φ : Fin M → ℝ) :
      subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
        subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ₀ *
            bsRisChannel M N αBR βBR φBR ψBR) ↔
        ‖losArraySum M φBR φRu φ‖ ^ 2 ≤ ‖losArraySum M φBR φRu φ₀‖ ^ 2 := by
    rw [losSubcarrierRate_eq hM hN, losSubcarrierRate_eq hM hN]
    change Real.logb 2 (1 + c * ‖losArraySum M φBR φRu φ‖ ^ 2) ≤
      Real.logb 2 (1 + c * ‖losArraySum M φBR φRu φ₀‖ ^ 2) ↔ _
    rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
    exact ⟨fun hle ↦ by nlinarith, fun hle ↦ by nlinarith⟩
  exact ⟨fun h φ hφ ↦ (hiff φ).mp (h φ hφ), fun h φ hφ ↦ (hiff φ).mpr (h φ hφ)⟩

/-- Upward implication of Lemma 1: zero coordinatewise phase distance implies array gain `M ^ 2`. -/
theorem losArraySum_eq_max_of_phaseDist_eq_zero (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ)
    (hzero : ∀ m : Fin M, |losOptPhase φBR φRu m - φ m| = 0) :
    ‖losArraySum M φBR φRu φ‖ ^ 2 = (M : ℝ) ^ 2 := by
  rw [show φ = losOptPhase φBR φRu from
      funext fun m ↦ (sub_eq_zero.mp (abs_eq_zero.mp (hzero m))).symm,
    normSq_losArraySum_losOptPhase]

/-- Exact phase-alignment characterization for `‖losArraySum M φBR φRu φ‖ ^ 2 = M ^ 2`. -/
theorem normSq_losArraySum_eq_sq_iff {M : ℕ} (hM : 0 < M) (φBR φRu : ℝ) (φ : Fin M → ℝ) :
    ‖losArraySum M φBR φRu φ‖ ^ 2 = (M : ℝ) ^ 2 ↔
      ∃ c : ℝ, ∀ m : Fin M, ∃ q : ℤ,
        2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m = c + 2 * Real.pi * q := by
  let θ : Fin M → ℝ := fun m ↦ 2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m
  let u : Fin M → ℂ := fun m ↦ Complex.exp (↑(θ m) * Complex.I)
  constructor
  · intro hsq
    change ‖∑ m : Fin M, u m‖ ^ 2 = (M : ℝ) ^ 2 at hsq
    set S : ℂ := ∑ m : Fin M, u m
    set μ : ℂ := (((M : ℝ)⁻¹ : ℝ) : ℂ) * S
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hexp (m : Fin M) : ‖u m - μ‖ ^ 2 = 1 - 2 * (u m * star μ).re + ‖μ‖ ^ 2 := by
      change ‖u m - μ‖ ^ 2 = 1 - 2 * (u m * (starRingEnd ℂ) μ).re + ‖μ‖ ^ 2
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]; ring
    have hre : (S * star μ).re = (M : ℝ)⁻¹ * ‖S‖ ^ 2 := by
      simp only [μ, star_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hμnorm : (M : ℝ) * ‖μ‖ ^ 2 = (M : ℝ)⁻¹ * ‖S‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)),
        mul_pow, ← mul_assoc]; congr 1; field_simp
    have hvar : ∑ m : Fin M, ‖u m - μ‖ ^ 2 = (M : ℝ) - (M : ℝ)⁻¹ * ‖S‖ ^ 2 := by
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        ← Complex.re_sum, ← Finset.sum_mul]
      rw [hre, hμnorm]; ring
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp
      (by rw [hvar, hsq]; field_simp; ring)
    let m0 : Fin M := ⟨0, hM⟩
    refine ⟨θ m0, fun m ↦ ?_⟩
    have hm : u m = μ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero m (Finset.mem_univ m))))
    have hm0 : u m0 = μ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero m0 (Finset.mem_univ m0))))
    obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hm.trans hm0.symm)
    refine ⟨q, ?_⟩
    have him : θ m = θ m0 + q * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.add_im] using congrArg Complex.im hq
    dsimp [θ] at him; linarith
  · rintro ⟨c, hc⟩
    rw [losArraySum_def]
    have hterm (m : Fin M) :
        Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m) * Complex.I) =
          Complex.exp (↑c * Complex.I) := by
      obtain ⟨q, hq⟩ := hc m; rw [hq]; push_cast
      rw [show ((c : ℂ) + 2 * (Real.pi : ℂ) * (q : ℂ)) * Complex.I =
          (c : ℂ) * Complex.I + (q : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### 3. Jensen Sum-Rate Upper Bound -/

/-- Concave-Jensen upper bound on the wideband LoS achievable sum rate. -/
theorem losSumRate_le_losRateUpperBound {K M N : ℕ} (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    {P σSq gainSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : Fin K → ℂ)
    (hgain : ∀ k : Fin K,
      ‖αRu k‖ ^ 2 * ‖βRu k‖ ^ 2 * ‖αBR k‖ ^ 2 * ‖βBR k‖ ^ 2 = gainSq)
    (φRu φBR ψBR : Fin K → ℝ) (φ : Fin M → ℝ) :
    sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k) (φRu k))
        (risPhaseMatrix φ)
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) ≤
      losRateUpperBound K M N P σSq gainSq φBR φRu φ := by
  have hgain_nonneg : 0 ≤ gainSq := by rw [← hgain ⟨0, hK⟩]; positivity
  let x : Fin K → ℝ := fun k ↦
    1 + (P * (N : ℝ) * gainSq / σSq) * ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2
  have hx_pos : ∀ k ∈ (Finset.univ : Finset (Fin K)), x k ∈ Set.Ioi (0 : ℝ) := by
    intro k _; rw [Set.mem_Ioi]; dsimp [x]; positivity
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K)) (by simp [mul_inv_cancel₀ hK0]) hx_pos
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmean_x : (K : ℝ)⁻¹ * ∑ k : Fin K, x k =
      1 + (P * (N : ℝ) * gainSq / (σSq * (K : ℝ))) *
        ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]
    rw [inv_mul_cancel₀ hK0]; ring
  rw [hmean_x] at hjensen
  rw [sumRate_def, losRateUpperBound_def]
  have hrate_eq (k : Fin K) :
      subcarrierRate P σSq
          (losUserChannel M (αRu k) (βRu k) (φRu k) * risPhaseMatrix φ *
            bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) =
        Real.log (x k) / Real.log 2 := by
    rw [losSubcarrierRate_eq hM hN,
      show P * (N : ℝ) * ‖αRu k‖ ^ 2 * ‖βRu k‖ ^ 2 * ‖αBR k‖ ^ 2 * ‖βBR k‖ ^ 2 =
        P * (N : ℝ) * gainSq by rw [← hgain k]; ring, Real.logb]
  have hmul := mul_le_mul_of_nonneg_right hjensen (inv_nonneg.mpr (Real.log_nonneg one_le_two))
  rw [show (1 / (K : ℝ)) * ∑ k : Fin K,
        subcarrierRate P σSq
          (losUserChannel M (αRu k) (βRu k) (φRu k) * risPhaseMatrix φ *
            bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) =
      ((K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (x k)) * (Real.log 2)⁻¹ by
    simp only [hrate_eq, div_eq_mul_inv, ← Finset.sum_mul]; ring, Real.logb, div_eq_mul_inv]
  exact hmul

/-- Unit-gain specialization of the Jensen sum-rate upper bound (`gainSq = 1`). -/
theorem losSumRate_unitGains_le_losRateUpperBound {K M N : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hN : 0 < N) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : Fin K → ℂ)
    (hαRu : ∀ k : Fin K, ‖αRu k‖ = 1) (hβRu : ∀ k : Fin K, ‖βRu k‖ = 1)
    (hαBR : ∀ k : Fin K, ‖αBR k‖ = 1) (hβBR : ∀ k : Fin K, ‖βBR k‖ = 1)
    (φRu φBR ψBR : Fin K → ℝ) (φ : Fin M → ℝ) :
    sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k) (φRu k))
        (risPhaseMatrix φ)
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) ≤
      losRateUpperBound K M N P σSq 1 φBR φRu φ :=
  losSumRate_le_losRateUpperBound hK hM hN hP hσ αRu βRu αBR βBR
    (fun k ↦ by rw [hαRu k, hβRu k, hαBR k, hβBR k]; norm_num) φRu φBR ψBR φ

/-- Physical delay-component specialization of the Jensen sum-rate upper bound with scalar path
gains `αRu αBR : ℂ` and subcarrier propagation delays `delayComponent`. -/
theorem losSumRate_le_losRateUpperBound_physical {K M N : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hN : 0 < N) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (fc fs τRu τBR : ℝ) (αRu αBR : ℂ)
    (φRu φBR ψBR : Fin K → ℝ) (φ : Fin M → ℝ) :
    sumRate K M N P σSq
        (fun k ↦
          losUserChannel M αRu (delayComponent τRu (subcarrierFreq fc fs K k)) (φRu k))
        (risPhaseMatrix φ)
        (fun k ↦
          bsRisChannel M N αBR (delayComponent τBR (subcarrierFreq fc fs K k))
            (φBR k) (ψBR k)) ≤
      losRateUpperBound K M N P σSq (‖αRu‖ ^ 2 * ‖αBR‖ ^ 2) φBR φRu φ := by
  have hdelay (τ f : ℝ) : ‖delayComponent τ f‖ = 1 := by
    rw [delayComponent_def, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  exact losSumRate_le_losRateUpperBound hK hM hN hP hσ _ _ _ _
    (fun k ↦ by rw [hdelay, hdelay]; ring) φRu φBR ψBR φ

/-- Maximizing `losRateUpperBound` over `S` is equivalent to maximizing mean squared array gain. -/
theorem argmax_losRateUpperBound_iff_argmax_meanGain {K M N : ℕ} (hK : 0 < K)
    {P σSq gainSq : ℝ} (hP : 0 < P) (hN : 0 < N) (hgain : 0 < gainSq) (hσ : 0 < σSq)
    (φBR φRu : Fin K → ℝ) (S : Set (Fin M → ℝ)) (φ₀ : Fin M → ℝ) :
    (∀ φ ∈ S,
      losRateUpperBound K M N P σSq gainSq φBR φRu φ ≤
        losRateUpperBound K M N P σSq gainSq φBR φRu φ₀) ↔
      (∀ φ ∈ S,
        (1 / (K : ℝ)) * ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 ≤
          (1 / (K : ℝ)) * ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ₀‖ ^ 2) := by
  set c : ℝ := P * (N : ℝ) * gainSq / (σSq * (K : ℝ))
  have hc : 0 < c := by positivity
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hiff (φ : Fin M → ℝ) :
      losRateUpperBound K M N P σSq gainSq φBR φRu φ ≤
        losRateUpperBound K M N P σSq gainSq φBR φRu φ₀ ↔
        (1 / (K : ℝ)) * ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 ≤
          (1 / (K : ℝ)) * ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ₀‖ ^ 2 := by
    rw [losRateUpperBound_def, losRateUpperBound_def]
    set s₁ := ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2
    set s₂ := ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ₀‖ ^ 2
    have hs₁ : 0 ≤ s₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs₂ : 0 ≤ s₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change Real.logb 2 (1 + c * s₁) ≤ Real.logb 2 (1 + c * s₂) ↔
      (1 / (K : ℝ)) * s₁ ≤ (1 / (K : ℝ)) * s₂
    rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
    have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
    refine ⟨fun hle ↦ mul_le_mul_of_nonneg_left (by nlinarith) (by positivity), fun hle ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle hKpos.le
    simp only [one_div, mul_inv_cancel_left₀ hK0] at hmul; nlinarith
  exact ⟨fun h φ hφ ↦ (hiff φ).mp (h φ hφ), fun h φ hφ ↦ (hiff φ).mpr (h φ hφ)⟩

/-! ### 4. Proposed Central-Subcarrier Phase Shift Design -/

private lemma optPhase_add_rev {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0)
    (fs θBR ϑRu : ℝ) {K M : ℕ} (m : Fin M) (k : Fin K) :
    losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m +
      losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) ϑRu) m =
      2 * centralLosPhase θBR ϑRu m := by
  have hsp (f θ : ℝ) : spatialAnglePhysical c fc f θ = spatialAngle fc f θ := by
    rw [spatialAnglePhysical_def, halfWavelength_def, spatialAngle_def]; field_simp
  have hfreq : subcarrierFreq fc fs K k + subcarrierFreq fc fs K k.rev = 2 * fc := by
    rw [subcarrierFreq_def, subcarrierFreq_def, Fin.val_rev, Nat.cast_sub k.2]; push_cast; ring
  rw [losOptPhase_def, losOptPhase_def, hsp, hsp, hsp, hsp,
    spatialAngle_def, spatialAngle_def, spatialAngle_def, spatialAngle_def, centralLosPhase_def]
  calc _ = (2 * Real.pi * (m.1 : ℝ) * (Real.sin ϑRu - Real.sin θBR) / (2 * fc)) *
          (subcarrierFreq fc fs K k + subcarrierFreq fc fs K k.rev) := by ring
    _ = 2 * (Real.pi * (m.1 : ℝ) * (Real.sin ϑRu - Real.sin θBR)) := by rw [hfreq]; field_simp

/-- Central-subcarrier phase identity (`\eqref{3.15}`): `centralLosPhase` equals the optimal
phase `losOptPhase` evaluated at the central carrier frequency `fc`. -/
theorem centralLosPhase_eq_optPhase_center {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0)
    (θBR ϑRu : ℝ) {M : ℕ} (m : Fin M) :
    centralLosPhase θBR ϑRu m =
      losOptPhase (spatialAnglePhysical c fc fc θBR) (spatialAnglePhysical c fc fc ϑRu) m := by
  rw [centralLosPhase_def, losOptPhase_def, spatialAnglePhysical_def, spatialAnglePhysical_def,
    halfWavelength_def]
  field_simp
  ring

/-- Arithmetic-mean derivation of `centralLosPhase` for `0 < K`, `c ≠ 0`, and `fc ≠ 0`. -/
theorem centralLosPhase_eq_mean_optPhase {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (m : Fin M) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m =
      centralLosPhase θBR ϑRu m := by
  let a : Fin K → ℝ := fun k ↦
    losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
      (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m
  have hrev : ∑ k : Fin K, a k.rev = ∑ k : Fin K, a k :=
    Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
  have hpair : ∑ k : Fin K, (a k + a k.rev) = (K : ℝ) * (2 * centralLosPhase θBR ϑRu m) := by
    simp [a, optPhase_add_rev hc hfc]
  rw [Finset.sum_add_distrib, hrev] at hpair
  change (1 / (K : ℝ)) * ∑ k : Fin K, a k = centralLosPhase θBR ϑRu m
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [show ∑ k : Fin K, a k = (K : ℝ) * centralLosPhase θBR ϑRu m by linarith]; field_simp

private lemma sum_abs_sub_symm_min {K : ℕ} (a : Fin K → ℝ) (μ : ℝ)
    (hsymm : ∀ k : Fin K, a k + a k.rev = 2 * μ) (y : ℝ) :
    ∑ k : Fin K, |a k - μ| ≤ ∑ k : Fin K, |a k - y| := by
  have hrev : ∑ k : Fin K, |a k.rev - y| = ∑ k : Fin K, |a k - y| :=
    Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
  have hpair (k : Fin K) : 2 * |a k - μ| ≤ |a k - y| + |a k.rev - y| := by
    rw [show a k - y = (a k - μ) + (μ - y) by ring,
      show a k.rev - y = -(a k - μ) + (μ - y) by linarith [hsymm k],
      show 2 * |a k - μ| = |(a k - μ + (μ - y)) - (-(a k - μ) + (μ - y))| by
        rw [show (a k - μ + (μ - y)) - (-(a k - μ) + (μ - y)) = (2 : ℝ) * (a k - μ) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      sub_eq_add_neg, ← abs_neg (-(a k - μ) + (μ - y))]
    exact abs_add_le _ _
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpair k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev] at hsum; linarith

private lemma strictMono_abs_sum_lt_of_lt (j : ℕ) (b : Fin (2 * j + 1) → ℝ)
    (hb : StrictMono b) {y : ℝ} (hy : y < b ⟨j, by omega⟩) :
    ∑ k : Fin (2 * j + 1), |b k - b ⟨j, by omega⟩| < ∑ k : Fin (2 * j + 1), |b k - y| := by
  set μ : ℝ := b ⟨j, by omega⟩
  have hsplit (f : Fin (2 * j + 1) → ℝ) :
      ∑ k : Fin (2 * j + 1), f k =
        (∑ i : Fin j, f ⟨i.1, by omega⟩) + ∑ i : Fin (j + 1), f ⟨j + i.1, by omega⟩ := by
    rw [← Fintype.sum_equiv (finCongr (by omega : j + (j + 1) = 2 * j + 1))
      (fun x ↦ f (finCongr (by omega : j + (j + 1) = 2 * j + 1) x)) f (fun _ ↦ rfl),
      Fin.sum_univ_add]; rfl
  have hle_lt : ∑ i : Fin j, (|b ⟨i.1, by omega⟩ - μ| - (μ - y)) ≤
      ∑ i : Fin j, |b ⟨i.1, by omega⟩ - y| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri := abs_add_le (b ⟨i.1, by omega⟩ - y) (y - μ)
    rw [show b ⟨i.1, by omega⟩ - y + (y - μ) = b ⟨i.1, by omega⟩ - μ by ring,
      abs_of_neg (sub_neg.mpr hy)] at htri; linarith
  have hle_ge : ∑ i : Fin (j + 1), (|b ⟨j + i.1, by omega⟩ - μ| + (μ - y)) ≤
      ∑ i : Fin (j + 1), |b ⟨j + i.1, by omega⟩ - y| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : μ ≤ b ⟨j + i.1, by omega⟩ := hb.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  rw [hsplit (fun k ↦ |b k - μ|), hsplit (fun k ↦ |b k - y|)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle_lt hle_ge
  have hpos : 0 < μ - y := sub_pos.mpr hy
  have hdiff : ((j + 1 : ℕ) : ℝ) * (μ - y) - (j : ℝ) * (μ - y) = μ - y := by push_cast; ring
  linarith

private lemma strictMono_abs_sum_lt (j : ℕ) (b : Fin (2 * j + 1) → ℝ)
    (hb : StrictMono b) {y : ℝ} (hy : y ≠ b ⟨j, by omega⟩) :
    ∑ k : Fin (2 * j + 1), |b k - b ⟨j, by omega⟩| < ∑ k : Fin (2 * j + 1), |b k - y| := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact strictMono_abs_sum_lt_of_lt j b hb hlt
  · let kMid : Fin (2 * j + 1) := ⟨j, by omega⟩
    have hmid_rev : kMid.rev = kMid := by ext; simp [kMid, Fin.val_rev]; omega
    let c : Fin (2 * j + 1) → ℝ := fun k ↦ -b k.rev
    have hc_mono : StrictMono c := fun _ _ h ↦ neg_lt_neg (hb (Fin.rev_lt_rev.mpr h))
    have hc_mid : c kMid = -b kMid := by dsimp [c]; rw [hmid_rev]
    have hstrict := strictMono_abs_sum_lt_of_lt j c hc_mono
      (by change -y < c kMid; rw [hc_mid]; exact neg_lt_neg hgt)
    change ∑ k, |c k - c kMid| < ∑ k, |c k - (-y)| at hstrict
    rw [hc_mid] at hstrict
    have hrew (z : ℝ) : ∑ k : Fin (2 * j + 1), |c k - (-z)| = ∑ k, |b k - z| := by
      simp_rw [show ∀ k, |c k - (-z)| = |b k.rev - z| from fun k ↦ by
        dsimp [c]; rw [show -b k.rev - -z = -(b k.rev - z) by ring, abs_neg]]
      exact Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
    rwa [hrew (b kMid), hrew y] at hstrict

private lemma sum_sq_sub_symm_min {K : ℕ} (a : Fin K → ℝ) (μ : ℝ)
    (hsymm : ∀ k : Fin K, a k + a k.rev = 2 * μ) (y : ℝ) :
    ∑ k : Fin K, (a k - y) ^ 2 = ∑ k : Fin K, (a k - μ) ^ 2 + (K : ℝ) * (y - μ) ^ 2 := by
  have hsum_a : ∑ k : Fin K, a k = (K : ℝ) * μ := by
    have hrev : ∑ k : Fin K, a k.rev = ∑ k : Fin K, a k :=
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)
    have hpair : ∑ k : Fin K, (a k + a k.rev) = (K : ℝ) * (2 * μ) := by simp [hsymm]
    rw [Finset.sum_add_distrib, hrev] at hpair; linarith
  have hident (k : Fin K) :
      (a k - y) ^ 2 = (a k - μ) ^ 2 - 2 * (y - μ) * (a k - μ) + (y - μ) ^ 2 := by ring
  simp only [hident, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_a]; ring

/-- Global $\ell_1$ optimality of `centralLosPhase` for each RIS element `m`. -/
theorem centralLosPhase_minimizes_l1 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (m : Fin M) (φm : ℝ) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m -
          centralLosPhase θBR ϑRu m| ≤
      (1 / (K : ℝ)) * ∑ k : Fin K,
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m - φm| :=
  mul_le_mul_of_nonneg_left
    (sum_abs_sub_symm_min _ _ (optPhase_add_rev hc hfc fs θBR ϑRu m) φm) (by positivity)

/-- Strict unique global $\ell_1$ optimality of `centralLosPhase` (`\eqref{2.14}`) on any odd
subcarrier grid `K = 2 * j + 1` under wideband beam squint (`0 < fs`,
`Real.sin ϑRu ≠ Real.sin θBR`, `0 < m.1`). -/
theorem centralLosPhase_strict_minimizes_l1_of_odd (j : ℕ)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) {fs : ℝ} (hfs : 0 < fs)
    {θBR ϑRu : ℝ} (hangle : Real.sin ϑRu ≠ Real.sin θBR)
    {M : ℕ} {m : Fin M} (hm : 0 < m.1) {φm : ℝ} (hφ : φm ≠ centralLosPhase θBR ϑRu m) :
    (1 / ((2 * j + 1 : ℕ) : ℝ)) * ∑ k : Fin (2 * j + 1),
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) ϑRu) m -
          centralLosPhase θBR ϑRu m| <
      (1 / ((2 * j + 1 : ℕ) : ℝ)) * ∑ k : Fin (2 * j + 1),
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) ϑRu) m - φm| := by
  let a : Fin (2 * j + 1) → ℝ := fun k ↦
    losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) θBR)
      (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) k) ϑRu) m
  let μ : ℝ := centralLosPhase θBR ϑRu m
  let s : ℝ :=
    Real.pi * (m.1 : ℝ) * (fs / (fc * ((2 * j + 1 : ℕ) : ℝ))) * (Real.sin ϑRu - Real.sin θBR)
  have ha_eq (k : Fin (2 * j + 1)) : a k = μ + s * ((k.1 : ℝ) - (j : ℝ)) := by
    dsimp [a, μ, s]
    rw [losOptPhase_def, spatialAnglePhysical_def, spatialAnglePhysical_def,
      halfWavelength_def, subcarrierFreq_def, centralLosPhase_def]; push_cast; field_simp; ring
  have ha_mid : a ⟨j, by omega⟩ = μ := by rw [ha_eq]; simp
  have hs_ne : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
      (div_ne_zero hfs.ne' (mul_ne_zero hfc (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))))
      (sub_ne_zero.mpr hangle)
  have hsum_lt : ∑ k : Fin (2 * j + 1), |a k - μ| < ∑ k : Fin (2 * j + 1), |a k - φm| := by
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have ha_mono : StrictMono (fun k ↦ -a k) := fun k₁ k₂ hk ↦ by
        dsimp only; rw [ha_eq k₁, ha_eq k₂]
        have : (k₁.1 : ℝ) < k₂.1 := Nat.cast_lt.mpr hk; nlinarith
      have hlt := strictMono_abs_sum_lt j (fun k ↦ -a k) ha_mono
        (by rw [ha_mid]; exact neg_inj.ne.mpr hφ)
      simpa [ha_mid, show ∀ x z : ℝ, |-x + z| = |x - z| from fun x z ↦ by
        rw [show -x + z = -(x - z) by ring, abs_neg]] using hlt
    · have ha_mono : StrictMono a := fun k₁ k₂ hk ↦ by
        rw [ha_eq k₁, ha_eq k₂]
        have : (k₁.1 : ℝ) < k₂.1 := Nat.cast_lt.mpr hk; nlinarith
      simpa [ha_mid] using strictMono_abs_sum_lt j a ha_mono (by rw [ha_mid]; exact hφ)
  exact mul_lt_mul_of_pos_left hsum_lt (by positivity)

/-- Global $\ell_1$ optimality of `centralLosPhase` summed over all `m : Fin M`. -/
theorem centralLosPhase_minimizes_sum_l1 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (φ : Fin M → ℝ) :
    ∑ m : Fin M, (1 / (K : ℝ)) * ∑ k : Fin K,
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m -
          centralLosPhase θBR ϑRu m| ≤
      ∑ m : Fin M, (1 / (K : ℝ)) * ∑ k : Fin K,
        |losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m - φ m| :=
  Finset.sum_le_sum fun m _ ↦ centralLosPhase_minimizes_l1 hK hc hfc fs θBR ϑRu m (φ m)

/-- Global $\ell_2$ optimality of `centralLosPhase` for each RIS element `m`. -/
theorem centralLosPhase_minimizes_l2 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (m : Fin M) (φm : ℝ) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        (losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m -
          centralLosPhase θBR ϑRu m) ^ 2 ≤
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m - φm) ^ 2 := by
  rw [sum_sq_sub_symm_min _ _ (optPhase_add_rev hc hfc fs θBR ϑRu m) φm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Strict unique global $\ell_2$ optimality of `centralLosPhase` when `0 < K` and
`φm ≠ centralLosPhase θBR ϑRu m`. -/
theorem centralLosPhase_strict_minimizes_l2 {K M : ℕ} (hK : 0 < K)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (m : Fin M)
    {φm : ℝ} (hφ : φm ≠ centralLosPhase θBR ϑRu m) :
    (1 / (K : ℝ)) * ∑ k : Fin K,
        (losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m -
          centralLosPhase θBR ϑRu m) ^ 2 <
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (losOptPhase (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) m - φm) ^ 2 := by
  rw [sum_sq_sub_symm_min _ _ (optPhase_add_rev hc hfc fs θBR ϑRu m) φm]
  have hextra : 0 < (K : ℝ) * (φm - centralLosPhase θBR ϑRu m) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hK) (sq_pos_of_ne_zero (sub_ne_zero.mpr hφ))
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hextra) (by positivity)

end Papers.arxiv_2103_11105
