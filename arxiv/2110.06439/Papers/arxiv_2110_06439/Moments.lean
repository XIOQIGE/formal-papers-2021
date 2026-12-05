module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import Papers.arxiv_2110_06439.Defs

/-!
# Complex Gaussian Moments, Sinc Phase-Noise Expectations & Second-Order Channel Moments

Formalizes the foundational expectation lemmas and Appendix A four-term decomposition
(`HWI.tex:214-247`, `HWI.tex:420-455`) for `arXiv:2110.06439v1`:
- Unit-modulus properties of USPA steering vectors and RIS phase-shift entries.
- First- through fourth-order moments of centered scalar circularly symmetric complex
  Gaussians `CN(0, v)` via `TauCeti.Probability` real Gaussian moments.
- Uniform phase-noise expectations `E[e^{j θ̂_n}] = sinc(k_r π)`, `E[|f_k(Θ̃)|^2] = c_k`, and
  `E[f_k(Θ̃) f_i^*(Θ̃)]`.
- Four-term expansion `v_{k_m} = √a_k (v_{k_m}^1 + v_{k_m}^2 + v_{k_m}^3 + v_{k_m}^4)`
  (compiled eq. (24) ``).
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Unit-Modulus Steering and Phase-Shift Lemmas -/

/-- Every entry of a USPA steering vector `a_Z(v^a, v^e)` has unit modulus. -/
theorem norm_uspaSteeringVector (d lam : ℝ) (Z : ℕ) (v_a v_e : ℝ) (i : Fin Z) :
    ‖uspaSteeringVector d lam Z v_a v_e i‖ = 1 := by
  rw [uspaSteeringVector_apply]
  have hcast :
      (2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) *
        ((((i.1 / Nat.sqrt Z : ℕ) : ℝ) : ℂ) * (Real.sin v_a : ℂ) * (Real.sin v_e : ℂ) +
          (((i.1 % Nat.sqrt Z : ℕ) : ℝ) : ℂ) * (Real.cos v_e : ℂ)) * Complex.I) =
      (((2 * Real.pi * d / lam *
        (((i.1 / Nat.sqrt Z : ℕ) : ℝ) * Real.sin v_a * Real.sin v_e +
          ((i.1 % Nat.sqrt Z : ℕ) : ℝ) * Real.cos v_e) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Conjugate product of a USPA steering vector entry with itself equals `1`. -/
theorem star_mul_uspaSteeringVector (d lam : ℝ) (Z : ℕ) (v_a v_e : ℝ) (i : Fin Z) :
    star (uspaSteeringVector d lam Z v_a v_e i) * uspaSteeringVector d lam Z v_a v_e i = 1 := by
  have h := norm_uspaSteeringVector d lam Z v_a v_e i
  have hsq : star (uspaSteeringVector d lam Z v_a v_e i) * uspaSteeringVector d lam Z v_a v_e i =
      (‖uspaSteeringVector d lam Z v_a v_e i‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsq, h]
  norm_num

/-- Every entry of `bsSteeringVec sys` has unit modulus. -/
@[simp]
theorem norm_bsSteeringVec (sys : SystemParams) (m : Fin sys.M) :
    ‖bsSteeringVec sys m‖ = 1 := by
  rw [bsSteeringVec_def]
  exact norm_uspaSteeringVector _ _ _ _ _ _

/-- Every entry of `risBsSteeringVec sys` has unit modulus. -/
@[simp]
theorem norm_risBsSteeringVec (sys : SystemParams) (n : Fin sys.N) :
    ‖risBsSteeringVec sys n‖ = 1 := by
  rw [risBsSteeringVec_def]
  exact norm_uspaSteeringVector _ _ _ _ _ _

/-- Every entry of `userRisSteeringVec sys k` has unit modulus. -/
@[simp]
theorem norm_userRisSteeringVec (sys : SystemParams) (k : Fin sys.K) (n : Fin sys.N) :
    ‖userRisSteeringVec sys k n‖ = 1 := by
  rw [userRisSteeringVec_def]
  exact norm_uspaSteeringVector _ _ _ _ _ _

/-- Simplified diagonal form of `f_k(Θ) = a_N^H(φ^a_{rb}, φ^e_{rb}) Θ h̄_k`. -/
theorem risAngleProj_risPhaseMatrix (sys : SystemParams) (k : Fin sys.K) (θ : Fin sys.N → ℝ) :
    risAngleProj sys k (risPhaseMatrix θ) =
      ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
        Complex.exp ((θ n : ℂ) * Complex.I) * userRisSteeringVec sys k n := by
  rw [risAngleProj_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro n' _ hne
    simp [Ne.symm hne]
  · intro h
    exact False.elim (h (Finset.mem_univ n))

/-- Simplified diagonal form of `f_k(Θ̃) = a_N^H(φ^a_{rb}, φ^e_{rb}) Θ̃ h̄_k`. -/
theorem risAngleProj_noisyRisPhaseMatrix (sys : SystemParams) (k : Fin sys.K)
    (θ θ_hat : Fin sys.N → ℝ) :
    risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) =
      ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n := by
  rw [risAngleProj_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro n' _ hne
    simp [Ne.symm hne]
  · intro h
    exact False.elim (h (Finset.mem_univ n))

/-- Continuity of `f_k(Θ̃)` with respect to the phase-noise vector `θ̂`. -/
theorem continuous_risAngleProj_noisy (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    Continuous fun t : Fin sys.N → ℝ ↦ risAngleProj sys k (noisyRisPhaseMatrix θ t) := by
  simp_rw [risAngleProj_noisyRisPhaseMatrix]
  fun_prop

/-- Factorization `H̄_{rb} Θ̃ h̄_k = a_M(ψ^a_{rb}, ψ^e_{rb}) f_k(Θ̃)`
(`HWI.tex`, compiled eq. (24) ``). -/
theorem losRisBs_mul_noisyPhase_mul_losUserRis (sys : SystemParams) (k : Fin sys.K)
    (θ θ_hat : Fin sys.N → ℝ) (m : Fin sys.M) :
    (∑ n : Fin sys.N, losRisBsChannel sys m n *
      Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n) =
    bsSteeringVec sys m * risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) := by
  rw [risAngleProj_noisyRisPhaseMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [losRisBsChannel_apply]
  ring

/-! ### 2. Complex Gaussian Scalar Moments (`CN(0, v)`) -/

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨⟩ ⟨⟩
    simp [Matrix.conjTranspose_apply]
  · simp only [Matrix.of_apply, Complex.star_def]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique]
    have hval : starRingEnd ℂ (x default) * (v : ℂ) * x default =
        ((v * Complex.normSq (x default) : ℝ) : ℂ) := by
      calc starRingEnd ℂ (x default) * (v : ℂ) * x default
          = (v : ℂ) * (x default * starRingEnd ℂ (x default)) := by ring
        _ = ((v * Complex.normSq (x default) : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.ofReal_mul]
    rw [hval]
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg hv (Complex.normSq_nonneg _), rfl⟩

/-- The real and imaginary parts of `Z ∼ CN(0, v)` (`0 ≤ v`) are independent `N(0, v/2)`. -/
theorem map_re_im_complexGaussian1D_zero {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D 0 v).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal) := by
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  have hm' : Measurable (fun z : ℂ ↦ (z.re, z.im)) :=
    (Complex.continuous_re.prodMk Complex.continuous_im).measurable
  rw [complexGaussian1D_def, Measure.map_map hm' hm]
  have h := map_re_im_sub_eval_properComplexGaussianMeasure
    (C := Matrix.of fun _ _ : Unit ↦ (v : ℂ))
    (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_unitMatrix_ofReal hv) ()
  simpa [Function.comp_def] using h

private lemma integral_id_gaussianReal_zero (w : ℝ≥0) :
    ∫ x : ℝ, x ∂gaussianReal 0 w = 0 := by
  simp

private lemma integral_pow_three_gaussianReal_zero (w : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 w = 0 := by
  have h := centralMoment_id_two_mul_add_one_gaussianReal 0 w 1
  simpa [centralMoment] using h

private lemma integral_pow_four_gaussianReal_zero (w : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 w = 3 * (w : ℝ) ^ 2 := by
  simpa using integral_sub_pow_four_gaussianReal 0 w

private lemma integrable_pow_gaussianReal (w : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 w) := by
  have hm : MemLp id (k : ℝ≥0) (gaussianReal 0 w) := memLp_id_gaussianReal (k : ℝ≥0)
  have hk0 : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi := hm.integrable_norm_rpow (ENNReal.coe_ne_zero.mpr hk0) ENNReal.coe_ne_top
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  simpa using hi

private lemma integral_prod_of_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f₁ f₂ : ℝ → ℝ) (c : E) :
    ∫ p : ℝ × ℝ, (f₁ p.1 * f₂ p.2) • c ∂(μ.prod μ) =
      ((∫ x, f₁ x ∂μ) * (∫ y, f₂ y ∂μ)) • c := by
  rw [integral_smul_const, integral_prod_mul, mul_smul]

private lemma integral_complexGaussian1D_via_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ} (hv : 0 ≤ v) (f : ℂ → E) (g : ℝ × ℝ → E)
    (hg : Continuous g) (hfg : ∀ z : ℂ, f z = g (z.re, z.im)) :
    ∫ z : ℂ, f z ∂complexGaussian1D 0 v =
      ∫ p : ℝ × ℝ, g p ∂((gaussianReal 0 (v / 2).toNNReal).prod
        (gaussianReal 0 (v / 2).toNNReal)) := by
  have hmap := map_re_im_complexGaussian1D_zero hv
  have hmeas : AEMeasurable (fun z : ℂ ↦ (z.re, z.im)) (complexGaussian1D 0 v) :=
    (Complex.continuous_re.prodMk Complex.continuous_im).aemeasurable
  have hint := integral_map hmeas hg.aestronglyMeasurable
  rw [hmap] at hint
  have hcomp : (fun z : ℂ ↦ g (z.re, z.im)) = f := funext fun z ↦ (hfg z).symm
  rw [hcomp] at hint
  exact hint.symm

private lemma integrable_prod_pow_smul_gaussianReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ℝ≥0) (k₁ k₂ : ℕ) (c : E) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ k₁ * p.2 ^ k₂) • c)
      ((gaussianReal 0 w).prod (gaussianReal 0 w)) := by
  have h₁ : Integrable (fun x : ℝ ↦ x ^ k₁) (gaussianReal 0 w) := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk
    · simp
    · exact integrable_pow_gaussianReal w k₁ hk
  have h₂ : Integrable (fun x : ℝ ↦ x ^ k₂) (gaussianReal 0 w) := by
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk
    · simp
    · exact integrable_pow_gaussianReal w k₂ hk
  exact (h₁.mul_prod h₂).smul_const c

private lemma integral_sq_gaussianReal_zero_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (v / 2).toNNReal = v / 2 := by
  rw [integral_sq_gaussianReal]
  simp [Real.coe_toNNReal _ (by positivity : 0 ≤ v / 2)]

private lemma integral_prod_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k₁ k₂ : ℕ) (c : E) :
    ∫ p : ℝ × ℝ, (p.1 ^ k₁ * p.2 ^ k₂) • c ∂(μ.prod μ) =
      ((∫ x, x ^ k₁ ∂μ) * (∫ y, y ^ k₂ ∂μ)) • c :=
  integral_prod_of_mul μ (fun x ↦ x ^ k₁) (fun y ↦ y ^ k₂) c

private lemma integral_pow_zero_gaussianReal (w : ℝ≥0) :
    ∫ x : ℝ, x ^ 0 ∂gaussianReal 0 w = 1 := by
  simp

private lemma integral_pow_one_gaussianReal_zero (w : ℝ≥0) :
    ∫ x : ℝ, x ^ 1 ∂gaussianReal 0 w = 0 := by
  simp

/-- Second complex moment `E[Z^2] = 0` for `Z ∼ CN(0, v)` (`0 ≤ v`). -/
theorem integral_sq_complexGaussian1D_zero {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, z ^ 2 ∂complexGaussian1D 0 v = 0 := by
  rw [integral_complexGaussian1D_via_prod hv _
    (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 * p.2 ^ 0) • (1 : ℂ) + (p.1 ^ 0 * p.2 ^ 2) • (-1 : ℂ) +
      (p.1 ^ 1 * p.2 ^ 1) • (2 * Complex.I))
    (by fun_prop) (fun z ↦ by
      apply Complex.ext <;> simp [sq] <;> ring)]
  set w := (v / 2).toNNReal
  have ha := integrable_prod_pow_smul_gaussianReal w 2 0 (1 : ℂ)
  have hb := integrable_prod_pow_smul_gaussianReal w 0 2 (-1 : ℂ)
  have hc := integrable_prod_pow_smul_gaussianReal w 1 1 (2 * Complex.I)
  rw [integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 0) • (1 : ℂ) + (p.1 ^ 0 * p.2 ^ 2) • (-1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 1 * p.2 ^ 1) • (2 * Complex.I)) (ha.add hb) hc,
    integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 0) • (1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 0 * p.2 ^ 2) • (-1 : ℂ)) ha hb]
  rw [integral_prod_pow_smul, integral_prod_pow_smul, integral_prod_pow_smul]
  rw [integral_pow_zero_gaussianReal, integral_pow_one_gaussianReal_zero,
    integral_sq_gaussianReal_zero_of_nonneg hv]
  simp

/-- Third-order moment `E[‖Z‖^2 Z] = 0` for `Z ∼ CN(0, v)` (`0 ≤ v`). -/
theorem integral_norm_sq_mul_complexGaussian1D_zero {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, (‖z‖ ^ 2 : ℂ) * z ∂complexGaussian1D 0 v = 0 := by
  rw [integral_complexGaussian1D_via_prod hv _
    (fun p : ℝ × ℝ ↦
      (p.1 ^ 3 * p.2 ^ 0) • (1 : ℂ) + (p.1 ^ 1 * p.2 ^ 2) • (1 : ℂ) +
      (p.1 ^ 2 * p.2 ^ 1) • Complex.I + (p.1 ^ 0 * p.2 ^ 3) • Complex.I)
    (by fun_prop) (fun z ↦ by
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hns : (‖z‖ ^ 2 : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hsq
      rw [hns]
      apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          pow_succ] <;>
        ring)]
  set w := (v / 2).toNNReal
  have ha := integrable_prod_pow_smul_gaussianReal w 3 0 (1 : ℂ)
  have hb := integrable_prod_pow_smul_gaussianReal w 1 2 (1 : ℂ)
  have hc := integrable_prod_pow_smul_gaussianReal w 2 1 Complex.I
  have hd := integrable_prod_pow_smul_gaussianReal w 0 3 Complex.I
  rw [integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 3 * p.2 ^ 0) • (1 : ℂ) + (p.1 ^ 1 * p.2 ^ 2) • (1 : ℂ) +
        (p.1 ^ 2 * p.2 ^ 1) • Complex.I)
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 0 * p.2 ^ 3) • Complex.I) ((ha.add hb).add hc) hd,
    integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 3 * p.2 ^ 0) • (1 : ℂ) + (p.1 ^ 1 * p.2 ^ 2) • (1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 1) • Complex.I) (ha.add hb) hc,
    integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 3 * p.2 ^ 0) • (1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 1 * p.2 ^ 2) • (1 : ℂ)) ha hb]
  rw [integral_prod_pow_smul, integral_prod_pow_smul, integral_prod_pow_smul,
    integral_prod_pow_smul]
  rw [integral_pow_one_gaussianReal_zero, integral_pow_three_gaussianReal_zero]
  simp

/-- Fourth-order modulus moment `E[‖Z‖^4] = 2 v^2` for `Z ∼ CN(0, v)` (`0 ≤ v`). -/
theorem integral_norm_pow_four_complexGaussian1D_zero {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ^ 4 ∂complexGaussian1D 0 v = 2 * v ^ 2 := by
  rw [integral_complexGaussian1D_via_prod hv _
    (fun p : ℝ × ℝ ↦
      (p.1 ^ 4 * p.2 ^ 0) • (1 : ℝ) + (p.1 ^ 2 * p.2 ^ 2) • (2 : ℝ) +
      (p.1 ^ 0 * p.2 ^ 4) • (1 : ℝ))
    (by fun_prop) (fun z ↦ by
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
        _ = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hsq]
        _ = (z.re ^ 4 * z.im ^ 0) • (1 : ℝ) + (z.re ^ 2 * z.im ^ 2) • (2 : ℝ) +
              (z.re ^ 0 * z.im ^ 4) • (1 : ℝ) := by simp [smul_eq_mul]; ring)]
  set w := (v / 2).toNNReal
  have ha := integrable_prod_pow_smul_gaussianReal w 4 0 (1 : ℝ)
  have hb := integrable_prod_pow_smul_gaussianReal w 2 2 (2 : ℝ)
  have hc := integrable_prod_pow_smul_gaussianReal w 0 4 (1 : ℝ)
  rw [integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 4 * p.2 ^ 0) • (1 : ℝ) + (p.1 ^ 2 * p.2 ^ 2) • (2 : ℝ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 0 * p.2 ^ 4) • (1 : ℝ)) (ha.add hb) hc,
    integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 4 * p.2 ^ 0) • (1 : ℝ))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 2) • (2 : ℝ)) ha hb]
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 w = 3 * (v / 2) ^ 2 := by
    rw [integral_pow_four_gaussianReal_zero]
    simp [w, Real.coe_toNNReal _ (by positivity : 0 ≤ v / 2)]
  rw [integral_prod_pow_smul, integral_prod_pow_smul, integral_prod_pow_smul]
  rw [integral_pow_zero_gaussianReal, integral_sq_gaussianReal_zero_of_nonneg hv, h4]
  simp only [smul_eq_mul]
  ring

/-- Quadratic real-part projection `E[(Re(w * star Z))^2] = (v / 2) ‖w‖^2` for `Z ∼ CN(0, v)`
(`HWI.tex`, compiled eq. (27) ``). -/
theorem integral_re_mul_star_sq_complexGaussian1D_zero (w : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ((w * star z).re) ^ 2 ∂complexGaussian1D 0 v = v / 2 * ‖w‖ ^ 2 := by
  rw [integral_complexGaussian1D_via_prod hv _
    (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 * p.2 ^ 0) • (w.re ^ 2) + (p.1 ^ 1 * p.2 ^ 1) • (2 * w.re * w.im) +
      (p.1 ^ 0 * p.2 ^ 2) • (w.im ^ 2))
    (by fun_prop) (fun z ↦ by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        mul_neg, sub_neg_eq_add, pow_zero, pow_one, one_mul, mul_one, smul_eq_mul]
      ring)]
  set ww := (v / 2).toNNReal
  have ha := integrable_prod_pow_smul_gaussianReal ww 2 0 (w.re ^ 2)
  have hb := integrable_prod_pow_smul_gaussianReal ww 1 1 (2 * w.re * w.im)
  have hc := integrable_prod_pow_smul_gaussianReal ww 0 2 (w.im ^ 2)
  rw [integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 0) • (w.re ^ 2) +
        (p.1 ^ 1 * p.2 ^ 1) • (2 * w.re * w.im))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 0 * p.2 ^ 2) • (w.im ^ 2)) (ha.add hb) hc,
    integral_add
      (f := fun p : ℝ × ℝ ↦ (p.1 ^ 2 * p.2 ^ 0) • (w.re ^ 2))
      (g := fun p : ℝ × ℝ ↦ (p.1 ^ 1 * p.2 ^ 1) • (2 * w.re * w.im)) ha hb]
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [integral_prod_pow_smul, integral_prod_pow_smul, integral_prod_pow_smul]
  rw [integral_pow_zero_gaussianReal, integral_pow_one_gaussianReal_zero,
    integral_sq_gaussianReal_zero_of_nonneg hv, hnorm]
  simp only [smul_eq_mul]
  ring

/-! ### 3. Uniform RIS Phase-Noise `sinc` Expectations -/

/-- Characteristic function of `U[-r, r]`: `E[e^{j t}] = sinc(r)` for all `0 ≤ r`
(`HWI.tex`, compiled eq. (14) & Appendix A). -/
theorem integral_exp_mul_I_uniformCentered {r : ℝ} (hr : 0 ≤ r) :
    ∫ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ∂uniformCentered r = (Real.sinc r : ℂ) := by
  rw [uniformCentered_def]
  split_ifs with hpos
  · have hcf := charFun_uniformMeasure (by linarith : -r < r) (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlhs : charFun (uniformMeasure (-r) r) 1 =
        ∫ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ∂uniformMeasure (-r) r := by
      simp [charFun]
    rw [← hlhs, hcf]
    have hsin : Complex.sin (r : ℂ) =
        (Complex.exp (Complex.I * r * 1) - Complex.exp (Complex.I * (-r : ℝ) * 1)) /
          (2 * Complex.I) := by
      rw [Complex.sin]
      have h1 : (-(r : ℂ) * Complex.I) = Complex.I * (-r : ℝ) * 1 := by push_cast; ring
      have h2 : ((r : ℂ) * Complex.I) = Complex.I * r * 1 := by ring
      rw [h1, h2]
      have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rw [Real.sinc_of_ne_zero hpos.ne', Complex.ofReal_div, Complex.ofReal_sin, hsin]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hr_c, hI]
    ring
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hpos) hr
    subst hr0
    simp

/-- Conjugate characteristic function `E[e^{-j t}] = sinc(r)` for `0 ≤ r`. -/
theorem integral_exp_neg_mul_I_uniformCentered {r : ℝ} (hr : 0 ≤ r) :
    ∫ t : ℝ, Complex.exp (-(t : ℂ) * Complex.I) ∂uniformCentered r = (Real.sinc r : ℂ) := by
  have hconj : (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I)) =
      (fun t : ℝ ↦ starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I))) := by
    funext t
    rw [← Complex.exp_conj]
    simp
  rw [hconj, integral_conj, integral_exp_mul_I_uniformCentered hr]
  simp

private lemma integrable_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_integrable {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x : α, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Pairwise phase-noise expectation `E[e^{j(θ̂_n - θ̂_{n'})}]`: `1` if `n = n'`,
and `sinc^2(r)` if `n ≠ n'`. -/
theorem integral_exp_sub_pi_uniformCentered {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (n n' : Fin N) :
    (∫ θ_hat : Fin N → ℝ,
      Complex.exp (((θ_hat n - θ_hat n' : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi fun _ : Fin N ↦ uniformCentered r) =
    if n = n' then 1 else ((Real.sinc r : ℂ) ^ 2) := by
  split_ifs with hnn'
  · subst hnn'
    simp
  · let f : Fin N → ℝ → ℂ := fun i t ↦
      if i = n then Complex.exp ((t : ℂ) * Complex.I)
      else if i = n' then Complex.exp (-(t : ℂ) * Complex.I)
      else 1
    have hprod : (fun θ_hat : Fin N → ℝ ↦
        Complex.exp (((θ_hat n - θ_hat n' : ℝ) : ℂ) * Complex.I)) =
        (fun θ_hat : Fin N → ℝ ↦ ∏ i : Fin N, f i (θ_hat i)) := by
      funext θ_hat
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
      have hn'mem : n' ∈ Finset.univ.erase n :=
        Finset.mem_erase.mpr ⟨Ne.symm hnn', Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase n) _ hn'mem]
      have hrest : ∏ i ∈ (Finset.univ.erase n).erase n', f i (θ_hat i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hi1 : i ≠ n' := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [f, hi1, hi2]
      rw [hrest]
      simp only [f, ↓reduceIte, Ne.symm hnn', mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod, integral_fintype_prod_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
    have hn'mem : n' ∈ Finset.univ.erase n :=
      Finset.mem_erase.mpr ⟨Ne.symm hnn', Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase n) _ hn'mem]
    have hrest : ∏ i ∈ (Finset.univ.erase n).erase n',
        ∫ t : ℝ, f i t ∂uniformCentered r = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi1 : i ≠ n' := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [f, hi1, hi2]
    rw [hrest]
    simp only [f, ↓reduceIte, Ne.symm hnn', mul_one, integral_exp_mul_I_uniformCentered hr,
      integral_exp_neg_mul_I_uniformCentered hr, sq]

/-- Cross-user phase-noise expectation `E[f_k(Θ̃) f_i^*(Θ̃)]`:
`sinc^2(k_r π) f_k(Θ) f_i^*(Θ) + (1 - sinc^2(k_r π)) (h̄_k^H h̄_i)`. -/
theorem integral_risAngleProj_mul_star (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) :
    (∫ θ_hat : Fin sys.N → ℝ,
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ θ_hat))
      ∂Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)) =
    ((Real.sinc (sys.k_r * Real.pi) ^ 2 : ℝ) : ℂ) *
      (risAngleProj sys k (risPhaseMatrix θ) * star (risAngleProj sys i (risPhaseMatrix θ))) +
    ((1 - Real.sinc (sys.k_r * Real.pi) ^ 2 : ℝ) : ℂ) *
      (∑ n : Fin sys.N, userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)) := by
  have hr : 0 ≤ sys.k_r * Real.pi := mul_nonneg hvalid.k_r_nonneg Real.pi_nonneg
  set μθ := Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)
  have hexp : ∀ θ_hat : Fin sys.N → ℝ,
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ θ_hat)) =
      ∑ n : Fin sys.N, ∑ n' : Fin sys.N,
        (star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
          userRisSteeringVec sys k n *
          risBsSteeringVec sys n' * Complex.exp (-(θ n' : ℂ) * Complex.I) *
          star (userRisSteeringVec sys i n')) *
        Complex.exp (((θ_hat n - θ_hat n' : ℝ) : ℂ) * Complex.I) := by
    intro θ_hat
    rw [risAngleProj_noisyRisPhaseMatrix, risAngleProj_noisyRisPhaseMatrix,
      star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (((θ n' + θ_hat n' : ℝ) : ℂ) * Complex.I) =
        (-(θ n' : ℂ) * Complex.I) + (-(θ_hat n' : ℂ) * Complex.I) := by
      simp [add_mul]
    have hdd : starRingEnd ℂ (starRingEnd ℂ (risBsSteeringVec sys n')) = risBsSteeringVec sys n' :=
      star_star _
    have hsub : Complex.exp (((θ_hat n - θ_hat n' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ_hat n : ℂ) * Complex.I) * Complex.exp (-(θ_hat n' : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hconj, hdd, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_add, hsub]
    ring
  simp_rw [hexp]
  have hint : ∀ n n' : Fin sys.N, Integrable (fun θ_hat : Fin sys.N → ℝ ↦
      (star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
        userRisSteeringVec sys k n *
        risBsSteeringVec sys n' * Complex.exp (-(θ n' : ℂ) * Complex.I) *
        star (userRisSteeringVec sys i n')) *
      Complex.exp (((θ_hat n - θ_hat n' : ℝ) : ℂ) * Complex.I)) μθ := by
    intro n n'
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ_hat ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_finset_sum_integrable _ _ fun n _ ↦
    integrable_finset_sum_aux _ _ fun n' _ ↦ hint n n']
  simp only [integral_finset_sum_integrable _ _ fun n' _ ↦ hint _ n', integral_const_mul]
  simp_rw [μθ, integral_exp_sub_pi_uniformCentered hr]
  have hdet : risAngleProj sys k (risPhaseMatrix θ) * star (risAngleProj sys i (risPhaseMatrix θ)) =
      ∑ n : Fin sys.N, ∑ n' : Fin sys.N,
        star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
          userRisSteeringVec sys k n *
          risBsSteeringVec sys n' * Complex.exp (-(θ n' : ℂ) * Complex.I) *
          star (userRisSteeringVec sys i n') := by
    rw [risAngleProj_risPhaseMatrix, risAngleProj_risPhaseMatrix, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp only [star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((θ n' : ℂ) * Complex.I) = -(θ n' : ℂ) * Complex.I := by simp
    have hdd : starRingEnd ℂ (starRingEnd ℂ (risBsSteeringVec sys n')) = risBsSteeringVec sys n' :=
      star_star _
    rw [hconj, hdd]
    ring
  rw [hdet, Finset.mul_sum]
  have hdiag : (∑ n : Fin sys.N, userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)) =
      ∑ n : Fin sys.N,
        star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
          userRisSteeringVec sys k n *
          risBsSteeringVec sys n * Complex.exp (-(θ n : ℂ) * Complex.I) *
          star (userRisSteeringVec sys i n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have ha : star (risBsSteeringVec sys n) * risBsSteeringVec sys n = 1 := by
      rw [risBsSteeringVec_def]
      exact star_mul_uspaSteeringVector _ _ _ _ _ _
    have he : Complex.exp ((θ n : ℂ) * Complex.I) * Complex.exp (-(θ n : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)
        = 1 * 1 * (userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)) := by ring
      _ = (star (risBsSteeringVec sys n) * risBsSteeringVec sys n) *
            (Complex.exp ((θ n : ℂ) * Complex.I) * Complex.exp (-(θ n : ℂ) * Complex.I)) *
            (userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)) := by rw [ha, he]
      _ = star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
            userRisSteeringVec sys k n *
            risBsSteeringVec sys n * Complex.exp (-(θ n : ℂ) * Complex.I) *
            star (userRisSteeringVec sys i n) := by ring
  rw [hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  simp only [↓reduceIte, mul_one, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hoff : (∑ n' ∈ Finset.univ.erase n,
      star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
        userRisSteeringVec sys k n *
        risBsSteeringVec sys n' * Complex.exp (-(θ n' : ℂ) * Complex.I) *
        star (userRisSteeringVec sys i n') *
        (if n = n' then (1 : ℂ) else (Real.sinc (sys.k_r * Real.pi) : ℂ) ^ 2)) =
      (Real.sinc (sys.k_r * Real.pi) : ℂ) ^ 2 *
      ∑ n' ∈ Finset.univ.erase n,
        star (risBsSteeringVec sys n) * Complex.exp ((θ n : ℂ) * Complex.I) *
          userRisSteeringVec sys k n *
          risBsSteeringVec sys n' * Complex.exp (-(θ n' : ℂ) * Complex.I) *
          star (userRisSteeringVec sys i n') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    have hne : n ≠ n' := Ne.symm (Finset.mem_erase.mp hn').1
    simp [hne, mul_comm]
  rw [hoff, Finset.mul_sum]
  ring

/-- `E[|f_k(Θ̃)|^2] = c_k = sinc^2(k_r π) |f_k(Θ)|^2 + (1 - sinc^2(k_r π)) N`
(`HWI.tex`, line 247). -/
theorem integral_risAngleProj_norm_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    (∫ θ_hat : Fin sys.N → ℝ,
      ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2
      ∂Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)) =
    phaseNoiseCoeff sys k θ := by
  have h := congrArg Complex.re (integral_risAngleProj_mul_star sys hvalid θ k k)
  have hrew : (fun θ_hat : Fin sys.N → ℝ ↦
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) *
        star (risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat))) =
      fun θ_hat : Fin sys.N → ℝ ↦
        (∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          userRisSteeringVec sys k n) *
        star (∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          userRisSteeringVec sys k n) := by
    funext θ_hat
    rw [risAngleProj_noisyRisPhaseMatrix]
  have hint_bnd : Integrable (fun θ_hat : Fin sys.N → ℝ ↦
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) *
        star (risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)))
      (Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)) := by
    rw [hrew]
    refine Integrable.of_bound (by fun_prop) ((sys.N : ℝ) ^ 2) (ae_of_all _ fun θ_hat ↦ ?_)
    have hb : ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          userRisSteeringVec sys k n‖ ≤ sys.N := by
      calc ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n‖
          ≤ ∑ n : Fin sys.N, ‖star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n‖ := norm_sum_le _ _
        _ = ∑ _n : Fin sys.N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [norm_mul, norm_star, norm_risBsSteeringVec, norm_userRisSteeringVec,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ = sys.N := by simp
    calc ‖(∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n) *
          star (∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n)‖
        = ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n‖ ^ 2 := by
          rw [norm_mul, norm_star, sq]
      _ ≤ (sys.N : ℝ) ^ 2 := by gcongr
  have hlhs : (∫ θ_hat : Fin sys.N → ℝ,
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) *
        star (risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat))
      ∂Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)).re =
      ∫ θ_hat : Fin sys.N → ℝ,
        ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2
        ∂Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi) := by
    have hre := integral_re
      (μ := Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)) hint_bnd
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun θ_hat ↦ ?_)
    dsimp only
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hlhs] at h
  rw [h, phaseNoiseCoeff_def]
  have hdet : (risAngleProj sys k (risPhaseMatrix θ) *
      star (risAngleProj sys k (risPhaseMatrix θ))).re =
      ‖risAngleProj sys k (risPhaseMatrix θ)‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum : (∑ n : Fin sys.N,
      userRisSteeringVec sys k n * star (userRisSteeringVec sys k n)) = (sys.N : ℂ) := by
    calc (∑ n : Fin sys.N, userRisSteeringVec sys k n * star (userRisSteeringVec sys k n))
        = ∑ _n : Fin sys.N, (1 : ℂ) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [mul_comm, userRisSteeringVec_def]
            exact star_mul_uspaSteeringVector _ _ _ _ _ _
      _ = (sys.N : ℂ) := by simp
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hdet]
  rw [hsum]
  simp

/-! ### 4. Four-Term Decomposition of `v_{k_m}` (`HWI.tex`, compiled eq. (24) ``) -/

/-- Cascaded RIS channel entry `v_{k_m} = (H_{rb} Θ̃ h_k)_m` (`HWI.tex`, line 420). -/
noncomputable def risChannelElem (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  ∑ n : Fin sys.N, risBsChannel sys ω₀ m n *
    Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisChannel sys ω₀ k n

theorem risChannelElem_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    risChannelElem sys θ ω₀ k m =
      ∑ n : Fin sys.N, risBsChannel sys ω₀ m n *
        Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisChannel sys ω₀ k n := by
  unfold risChannelElem; rfl

/-- Splits `combinedChannelVec` into direct Rayleigh and cascaded RIS components. -/
theorem combinedChannelVec_eq_direct_add_ris (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    combinedChannelVec sys θ ω₀ k m =
      directChannel sys ω₀ k m + risChannelElem sys θ ω₀ k m := by
  simp [combinedChannelVec_apply, risChannelElem]

/-- Normalized component `v_{k_m}^1 = √(ρ ε_k) a_{M,m} f_k(Θ̃)` (`HWI.tex`, compiled eq. (24)). -/
noncomputable def risComp1 (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * bsSteeringVec sys m *
    risAngleProj sys k (noisyRisPhaseMatrix θ ω₀.1)

/-- Unfolding lemma for `risComp1`. -/
theorem risComp1_apply (sys : SystemParams) (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    risComp1 sys θ ω₀ k m =
      (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * bsSteeringVec sys m *
        risAngleProj sys k (noisyRisPhaseMatrix θ ω₀.1) := by
  unfold risComp1; rfl

/-- Normalized component `v_{k_m}^2 = √ρ a_{M,m} ∑_n a_{N,n}^* e^{j(θ_n+θ̂_n)} h̃_{k,n}`
(`HWI.tex`, compiled eq. (24)). -/
noncomputable def risComp2 (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
    ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * ω₀.2.2.1 k n

/-- Unfolding lemma for `risComp2`. -/
theorem risComp2_apply (sys : SystemParams) (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    risComp2 sys θ ω₀ k m =
      (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
        ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * ω₀.2.2.1 k n := by
  unfold risComp2; rfl

/-- Normalized component `v_{k_m}^3 = √ε_k ∑_n [H̃_{rb}]_{mn} e^{j(θ_n+θ̂_n)} a_{N,n}(ψ_{kr})`
(`HWI.tex`, compiled eq. (24)). -/
noncomputable def risComp3 (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt (sys.ε k) : ℂ) *
    ∑ n : Fin sys.N, ω₀.2.1 m n *
      Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n

/-- Unfolding lemma for `risComp3`. -/
theorem risComp3_apply (sys : SystemParams) (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    risComp3 sys θ ω₀ k m =
      (Real.sqrt (sys.ε k) : ℂ) *
        ∑ n : Fin sys.N, ω₀.2.1 m n *
          Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n := by
  unfold risComp3; rfl

/-- Normalized component `v_{k_m}^4 = ∑_n [H̃_{rb}]_{mn} e^{j(θ_n+θ̂_n)} h̃_{k,n}`
(`HWI.tex`, compiled eq. (24)). -/
noncomputable def risComp4 (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  ∑ n : Fin sys.N, ω₀.2.1 m n *
    Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * ω₀.2.2.1 k n

/-- Unfolding lemma for `risComp4`. -/
theorem risComp4_apply (sys : SystemParams) (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    risComp4 sys θ ω₀ k m =
      ∑ n : Fin sys.N, ω₀.2.1 m n *
        Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * ω₀.2.2.1 k n := by
  unfold risComp4; rfl

/-- Appendix A four-term decomposition
`v_{k_m} = √a_k (v_{k_m}^1 + v_{k_m}^2 + v_{k_m}^3 + v_{k_m}^4)`
(`HWI.tex`, compiled eq. (24) ``). -/
theorem risChannelElem_eq_four_terms (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    risChannelElem sys θ ω₀ k m =
      (Real.sqrt (channelScale sys k) : ℂ) *
        (risComp1 sys θ ω₀ k m + risComp2 sys θ ω₀ k m +
          risComp3 sys θ ω₀ k m + risComp4 sys θ ω₀ k m) := by
  have hρ1 : 0 ≤ sys.ρ + 1 := by linarith [hvalid.ρ_nonneg]
  have hε1 : 0 ≤ sys.ε k + 1 := by linarith [hvalid.ε_nonneg k]
  have ha : Real.sqrt (channelScale sys k) =
      Real.sqrt sys.ν * Real.sqrt (sys.μ k) *
        (Real.sqrt (1 / (sys.ρ + 1)) * Real.sqrt (1 / (sys.ε k + 1))) := by
    rw [channelScale_def, div_eq_mul_inv,
      Real.sqrt_mul (mul_nonneg hvalid.ν_nonneg (hvalid.μ_nonneg k)),
      Real.sqrt_mul hvalid.ν_nonneg, Real.sqrt_inv, Real.sqrt_mul hρ1,
      one_div, Real.sqrt_inv, one_div, Real.sqrt_inv, mul_inv]
  have hsqrtρ : Real.sqrt (sys.ρ / (sys.ρ + 1)) =
      Real.sqrt sys.ρ * Real.sqrt (1 / (sys.ρ + 1)) := by
    rw [div_eq_mul_inv, Real.sqrt_mul hvalid.ρ_nonneg, one_div]
  have hsqrtε : Real.sqrt (sys.ε k / (sys.ε k + 1)) =
      Real.sqrt (sys.ε k) * Real.sqrt (1 / (sys.ε k + 1)) := by
    rw [div_eq_mul_inv, Real.sqrt_mul (hvalid.ε_nonneg k), one_div]
  have hsqrtρε : Real.sqrt (sys.ρ * sys.ε k) = Real.sqrt sys.ρ * Real.sqrt (sys.ε k) :=
    Real.sqrt_mul hvalid.ρ_nonneg _
  rw [risChannelElem, risComp1, risComp2, risComp3, risComp4]
  simp only [mul_assoc]
  rw [← losRisBs_mul_noisyPhase_mul_losUserRis sys k θ ω₀.1 m, ha]
  push_cast
  simp only [risBsChannel_apply, userRisChannel_apply, losRisBsChannel_apply,
    hsqrtρ, hsqrtε, hsqrtρε, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

end

end Papers.arxiv_2110_06439
