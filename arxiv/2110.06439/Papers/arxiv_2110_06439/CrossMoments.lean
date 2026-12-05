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

public import Papers.arxiv_2110_06439.Defs
public import Papers.arxiv_2110_06439.Moments
public import Papers.arxiv_2110_06439.GaussianTools
public import Papers.arxiv_2110_06439.ChannelMoments
public import Papers.arxiv_2110_06439.GaussianFourthMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cross-User Phase-Noise Moments & Appendix A.2 Component Projections

Formalizes cross-user phase-noise coefficients (`losUserInnerProd`, `phaseNoiseCrossFourthMoment`,
`phaseNoiseCrossCoeff`), the `RisSpace` component representations `rc1..rc4`, and Appendix A.2
compiled eqs. (33)–(36) (``–``) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Cross-User Phase-Noise Definitions & `k_r = 0` Collapses -/

/-- LoS user-to-RIS steering-vector inner product `\bar{h}_k^H \bar{h}_i`
(`HWI.tex`, compiled eq. (13) `` & compiled eq. (33) ``). -/
noncomputable def losUserInnerProd (sys : SystemParams) (k i : Fin sys.K) : ℂ :=
  ∑ n : Fin sys.N, star (userRisSteeringVec sys k n) * userRisSteeringVec sys i n

/-- Definitional unfolding lemma for `losUserInnerProd`. -/
theorem losUserInnerProd_def (sys : SystemParams) (k i : Fin sys.K) :
    losUserInnerProd sys k i =
      ∑ n : Fin sys.N, star (userRisSteeringVec sys k n) * userRisSteeringVec sys i n := by
  unfold losUserInnerProd; rfl

/-- Cross-user RIS phase-noise fourth moment `E[|f_k(\tilde{\Theta})|^2 |f_i(\tilde{\Theta})|^2]`
(`HWI.tex`, compiled eq. (13) `` & compiled eq. (31) ``). -/
noncomputable def phaseNoiseCrossFourthMoment (sys : SystemParams) (k i : Fin sys.K)
    (θ : Fin sys.N → ℝ) : ℝ :=
  ∫ θ_hat : Fin sys.N → ℝ,
    ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 *
      ‖risAngleProj sys i (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2
    ∂θNoiseMeas sys

/-- Definitional unfolding lemma for `phaseNoiseCrossFourthMoment`. -/
theorem phaseNoiseCrossFourthMoment_def (sys : SystemParams) (k i : Fin sys.K)
    (θ : Fin sys.N → ℝ) :
    phaseNoiseCrossFourthMoment sys k i θ =
      ∫ θ_hat : Fin sys.N → ℝ,
        ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 *
          ‖risAngleProj sys i (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2
        ∂θNoiseMeas sys := by unfold phaseNoiseCrossFourthMoment; rfl

/-- When `k_r = 0`, `phaseNoiseCrossFourthMoment` collapses to `c_k * c_i`. -/
theorem phaseNoiseCrossFourthMoment_of_kr_zero (sys : SystemParams) (hkr : sys.k_r = 0)
    (k i : Fin sys.K) (θ : Fin sys.N → ℝ) :
    phaseNoiseCrossFourthMoment sys k i θ =
      phaseNoiseCoeff sys k θ * phaseNoiseCoeff sys i θ := by
  rw [phaseNoiseCrossFourthMoment_def, integral_θNoiseMeas_of_kr_zero sys hkr]
  simp [phaseNoiseCoeff_def, hkr, risAngleProj_noisyRisPhaseMatrix, risAngleProj_risPhaseMatrix]

/-- Cross-user RIS phase-noise expectation
`E[\mathrm{Re}(f_k(\tilde{\Theta}) f_i^*(\tilde{\Theta}) \bar{h}_k^H \bar{h}_i)]`
(`HWI.tex`, compiled eq. (13) `` & compiled eq. (33) ``). -/
noncomputable def phaseNoiseCrossCoeff (sys : SystemParams) (k i : Fin sys.K)
    (θ : Fin sys.N → ℝ) : ℝ :=
  Real.sinc (sys.k_r * Real.pi) ^ 2 *
      (risAngleProj sys k (risPhaseMatrix θ) *
        star (risAngleProj sys i (risPhaseMatrix θ)) * losUserInnerProd sys k i).re +
    (1 - Real.sinc (sys.k_r * Real.pi) ^ 2) * ‖losUserInnerProd sys k i‖ ^ 2

/-- Definitional unfolding lemma for `phaseNoiseCrossCoeff`. -/
theorem phaseNoiseCrossCoeff_def (sys : SystemParams) (k i : Fin sys.K)
    (θ : Fin sys.N → ℝ) :
    phaseNoiseCrossCoeff sys k i θ =
      Real.sinc (sys.k_r * Real.pi) ^ 2 *
          (risAngleProj sys k (risPhaseMatrix θ) *
            star (risAngleProj sys i (risPhaseMatrix θ)) * losUserInnerProd sys k i).re +
        (1 - Real.sinc (sys.k_r * Real.pi) ^ 2) * ‖losUserInnerProd sys k i‖ ^ 2 := by
  unfold phaseNoiseCrossCoeff; rfl

/-- When `k_r = 0`, `phaseNoiseCrossCoeff` collapses to
`\mathrm{Re}(f_k(\Theta) f_i^*(\Theta) \bar{h}_k^H \bar{h}_i)`. -/
theorem phaseNoiseCrossCoeff_of_kr_zero (sys : SystemParams) (hkr : sys.k_r = 0)
    (k i : Fin sys.K) (θ : Fin sys.N → ℝ) :
    phaseNoiseCrossCoeff sys k i θ =
      (risAngleProj sys k (risPhaseMatrix θ) *
        star (risAngleProj sys i (risPhaseMatrix θ)) * losUserInnerProd sys k i).re := by
  simp [phaseNoiseCrossCoeff_def, hkr]

private lemma star_mul_self_eq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma int_mul {α E : Type*} [MeasurableSpace α] [NormedRing E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

private lemma memLp_lin_cgPi {ι : Type*} [Fintype ι] (b : ι → ℂ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ ∑ n : ι, b n * z n) p (cgPi ι) :=
  memLp_finset_sum_aux Finset.univ _ fun n _ ↦ (memLp_eval_cgPi n p hp).const_mul _

/-- Integrability of `‖f_k(Θ̃)‖^2 ‖f_i(Θ̃)‖^2` under `θNoiseMeas sys`. -/
lemma integrable_risAngleProj_sq_mul (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k i : Fin sys.K) :
    Integrable (fun t ↦ ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
      ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2) (θNoiseMeas sys) := by
  have hc : ∀ j, Continuous (fun t ↦ risAngleProj sys j (noisyRisPhaseMatrix θ t)) := fun j ↦ by
    simp only [risAngleProj_noisyRisPhaseMatrix]; fun_prop
  refine Integrable.of_bound (((hc k).norm.pow 2).mul ((hc i).norm.pow 2)).aestronglyMeasurable
    ((sys.N : ℝ) ^ 4) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
        ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
      ≤ (sys.N : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 := by
        gcongr <;> exact norm_risAngleProj_le sys _ θ t
    _ = (sys.N : ℝ) ^ 4 := by ring

/-- Exact cross phase-noise expectation identity for `phaseNoiseCrossCoeff`. -/
lemma integral_phaseNoiseCrossCoeff (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) :
    (∫ t : Fin sys.N → ℝ, (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) *
        losUserInnerProd sys k i).re ∂θNoiseMeas sys) =
      phaseNoiseCrossCoeff sys k i θ := by
  have hint : Integrable (fun t : Fin sys.N → ℝ ↦ risAngleProj sys k (noisyRisPhaseMatrix θ t) *
      star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i)
      (θNoiseMeas sys) := by
    have hcont : Continuous (fun t ↦ risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i) := by
      simp only [risAngleProj_noisyRisPhaseMatrix]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((sys.N : ℝ) * sys.N * ‖losUserInnerProd sys k i‖) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_star]
    gcongr <;> exact norm_risAngleProj_le sys _ θ t
  have hre := integral_re hint; simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_mul_const, θNoiseMeas_def, integral_risAngleProj_mul_star sys hvalid θ k i]
  have hstar : (∑ n : Fin sys.N, userRisSteeringVec sys k n * star (userRisSteeringVec sys i n)) =
      star (losUserInnerProd sys k i) := by
    rw [losUserInnerProd_def, star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hstar, add_mul, mul_assoc ((1 - Real.sinc (sys.k_r * Real.pi) ^ 2 : ℝ) : ℂ),
    star_mul_self_eq, Complex.add_re, mul_assoc (↑(Real.sinc (sys.k_r * Real.pi) ^ 2) : ℂ),
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re, phaseNoiseCrossCoeff_def]

/-! ### 2. `RisSpace` Four-Term Components `rc1..rc4` & Phase-Cancellation Helpers -/

private lemma bs_mul_star (sys : SystemParams) (m : Fin sys.M) :
    bsSteeringVec sys m * starRingEnd ℂ (bsSteeringVec sys m) = 1 := by
  rw [mul_comm, bsSteeringVec_def]
  exact star_mul_uspaSteeringVector _ _ _ _ _ _

private lemma exp_neg_mul_exp (x : ℝ) :
    Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]; simp

/-- Unitary cancellation `star (exp (j x)) * exp (j x) = 1`. -/
lemma star_exp_mul_exp (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg]; exact exp_neg_mul_exp x

/-- Normalized RIS component 1 viewed on `RisSpace sys`. -/
noncomputable def rc1 (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * bsSteeringVec sys m *
    risAngleProj sys k (noisyRisPhaseMatrix θ q.1)

/-- Definitional unfolding lemma for `rc1`. -/
theorem rc1_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    rc1 sys θ q k m = (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * bsSteeringVec sys m *
      risAngleProj sys k (noisyRisPhaseMatrix θ q.1) := by unfold rc1; rfl

/-- Normalized RIS component 2 viewed on `RisSpace sys`. -/
noncomputable def rc2 (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
    ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n

/-- Definitional unfolding lemma for `rc2`. -/
theorem rc2_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    rc2 sys θ q k m = (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m *
      ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n := by unfold rc2; rfl

/-- Normalized RIS component 3 viewed on `RisSpace sys`. -/
noncomputable def rc3 (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  (Real.sqrt (sys.ε k) : ℂ) * ∑ n : Fin sys.N, q.2.1 m n *
    Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n

/-- Definitional unfolding lemma for `rc3`. -/
theorem rc3_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    rc3 sys θ q k m = (Real.sqrt (sys.ε k) : ℂ) * ∑ n : Fin sys.N, q.2.1 m n *
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n := by
  unfold rc3; rfl

/-- Normalized RIS component 4 viewed on `RisSpace sys`. -/
noncomputable def rc4 (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) : ℂ :=
  ∑ n : Fin sys.N, q.2.1 m n * Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n

/-- Definitional unfolding lemma for `rc4`. -/
theorem rc4_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    rc4 sys θ q k m = ∑ n : Fin sys.N, q.2.1 m n *
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n := by unfold rc4; rfl

/-- `MemLp 4` for `rc1` on `risMeas sys`. -/
lemma memLp_rc1 (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun q : RisSpace sys ↦ rc1 sys θ q k m) 4 (risMeas sys) := by
  refine (memLp_top_of_bound (by simp only [rc1_def, risAngleProj_noisyRisPhaseMatrix]; fun_prop)
    (‖(Real.sqrt (sys.ρ * sys.ε k) : ℂ)‖ * sys.N) (ae_of_all _ fun q ↦ ?_)).mono_exponent
    (by simp)
  simpa [rc1_def, norm_mul, norm_bsSteeringVec] using
    mul_le_mul_of_nonneg_left (norm_risAngleProj_le sys k θ q.1)
      (norm_nonneg (Real.sqrt (sys.ρ * sys.ε k) : ℂ))

/-- `MemLp 4` for `rc2` on `risMeas sys`. -/
lemma memLp_rc2 (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun q : RisSpace sys ↦ rc2 sys θ q k m) 4 (risMeas sys) := by
  let _ : ENNReal.HolderTriple ⊤ 4 4 := ⟨by simp⟩
  simp_rw [rc2_def]
  exact (memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ((memLp_risExp sys θ n).const_mul
    (star (risBsSteeringVec sys n))).mul (memLp_rish sys k n 4 (by simp))).const_mul _

/-- `MemLp 4` for `rc3` on `risMeas sys`. -/
lemma memLp_rc3 (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun q : RisSpace sys ↦ rc3 sys θ q k m) 4 (risMeas sys) := by
  let _ : ENNReal.HolderTriple 4 ⊤ 4 := ⟨by simp⟩
  simp_rw [rc3_def]
  exact (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (((memLp_risH sys m n 4 (by simp)).mul (memLp_risExp sys θ n) :
      MemLp _ 4 (risMeas sys)).mul_const _)).const_mul _

/-- `MemLp 4` for `rc4` on `risMeas sys`. -/
lemma memLp_rc4 (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun q : RisSpace sys ↦ rc4 sys θ q k m) 4 (risMeas sys) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  let _ : ENNReal.HolderTriple 8 ⊤ 8 := ⟨by simp⟩
  simp_rw [rc4_def]
  exact memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ((memLp_risH sys m n 8 (by simp)).mul
    (memLp_risExp sys θ n) : MemLp _ 8 (risMeas sys)).mul (memLp_rish sys k n 8 (by simp))

/-- `MemLp 4` for `rc1` on `(risBsNlosMeas sys).prod (userRisNlosMeas sys)`. -/
lemma memLp_rc23_1 (sys : SystemParams) (θ t : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        rc1 sys θ (t, r.1, r.2) k m) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  simp_rw [rc1_def]; exact memLp_const _

/-- `MemLp 4` for `rc2` on `(risBsNlosMeas sys).prod (userRisNlosMeas sys)`. -/
lemma memLp_rc23_2 (sys : SystemParams) (θ t : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        rc2 sys θ (t, r.1, r.2) k m) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  simp_rw [rc2_def]
  exact (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (memLp_risProd_h sys k n 4 (by simp)).const_mul _).const_mul _

/-- `MemLp 4` for `rc3` on `(risBsNlosMeas sys).prod (userRisNlosMeas sys)`. -/
lemma memLp_rc23_3 (sys : SystemParams) (θ t : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        rc3 sys θ (t, r.1, r.2) k m) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  simp_rw [rc3_def]
  exact (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    ((memLp_risProd_H sys m n 4 (by simp)).mul_const _).mul_const _).const_mul _

/-- `MemLp 4` for `rc4` on `(risBsNlosMeas sys).prod (userRisNlosMeas sys)`. -/
lemma memLp_rc23_4 (sys : SystemParams) (θ t : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        rc4 sys θ (t, r.1, r.2) k m) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  simp_rw [rc4_def]
  exact memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    ((memLp_risProd_H sys m n 8 (by simp)).mul_const _).mul (memLp_risProd_h sys k n 8 (by simp))

/-- Four-term decomposition of `risChannelElem` in terms of `rc1..rc4`. -/
lemma risChannelElem_eq_rc (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (ω₀ : BaseSample sys) (j : Fin sys.K) (m : Fin sys.M) :
    risChannelElem sys θ ω₀ j m = (Real.sqrt (channelScale sys j) : ℂ) *
      (rc1 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m + rc2 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m +
        rc3 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m + rc4 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) j m) := by
  rw [risChannelElem_eq_four_terms sys hvalid, risComp1_apply, risComp2_apply,
    risComp3_apply, risComp4_apply, rc1_def, rc2_def, rc3_def, rc4_def]

/-- Oddness under a `MeasurePreserving` involution on `RisSpace sys` implies vanishing integral. -/
lemma integral_eq_zero_of_invol_ris (sys : SystemParams) (φ : RisSpace sys → RisSpace sys)
    (hφ : MeasurePreserving φ (risMeas sys) (risMeas sys)) (hφm : Measurable φ)
    (f : RisSpace sys → ℝ) (hfm : AEStronglyMeasurable f (risMeas sys))
    (hneg : ∀ q, f (φ q) = -f q) : (∫ q, f q ∂risMeas sys) = 0 := by
  have h := integral_measurePreserving hφ hφm f hfm; simp_rw [hneg, integral_neg] at h; linarith

private noncomputable def a13Vec (sys : SystemParams) (θ t : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) (n : Fin sys.N) : ℂ :=
  (Real.sqrt sys.ρ * sys.ε k : ℂ) * bsSteeringVec sys m *
    risAngleProj sys k (noisyRisPhaseMatrix θ t) *
    Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I)) * star (userRisSteeringVec sys k n)

private noncomputable def a24Vec (sys : SystemParams) (θ t : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) (m : Fin sys.M) (n : Fin sys.N) : ℂ :=
  (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m * (∑ n₁ : Fin sys.N, star (risBsSteeringVec sys n₁) *
    Complex.exp (((θ n₁ + t n₁ : ℝ) : ℂ) * Complex.I) * h k n₁) *
    Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I)) * star (h k n)

private lemma rc1_mul_star_rc3 (sys : SystemParams) (hvalid : sys.Valid) (θ : Fin sys.N → ℝ)
    (q : RisSpace sys) (k : Fin sys.K) (m : Fin sys.M) :
    rc1 sys θ q k m * star (rc3 sys θ q k m) =
      ∑ n : Fin sys.N, a13Vec sys θ q.1 k m n * star (q.2.1 m n) := by
  have hs : (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * (Real.sqrt (sys.ε k) : ℂ) =
      (Real.sqrt sys.ρ * sys.ε k : ℂ) := by
    rw [Real.sqrt_mul hvalid.ρ_nonneg]; push_cast
    rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hvalid.ε_nonneg k)]
  simp only [rc1_def, rc3_def, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, Finset.mul_sum, a13Vec]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← hs]; ring

private lemma rc2_mul_star_rc4 (sys : SystemParams) (θ : Fin sys.N → ℝ) (q : RisSpace sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    rc2 sys θ q k m * star (rc4 sys θ q k m) =
      ∑ n : Fin sys.N, a24Vec sys θ q.1 q.2.2 k m n * star (q.2.1 m n) := by
  simp only [rc2_def, rc4_def, star_sum, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Finset.mul_sum, a24Vec]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_risBs_re_pair (sys : SystemParams) (m : Fin sys.M) (α β : Fin sys.N → ℂ) :
    (∫ H : Fin sys.M → Fin sys.N → ℂ,
      (∑ n : Fin sys.N, α n * star (H m n)).re * (∑ n : Fin sys.N, β n * star (H m n)).re
      ∂risBsNlosMeas sys) = (1 / 2 : ℝ) * (∑ n : Fin sys.N, α n * star (β n)).re := by
  rw [risBsNlosMeas_def, integral_eval_pi_row m (fun Hm : Fin sys.N → ℂ ↦
    (∑ n, α n * star (Hm n)).re * (∑ n, β n * star (Hm n)).re) (by fun_prop),
    integral_re_mul_star_pair_pi]

private lemma integral_re_const_mul_sum_star_mul_sum {ι : Type*} [Fintype ι]
    (c : ℂ) (u v : ι → ℂ) :
    (∫ z : ι → ℂ, (c * (∑ n₁, u n₁ * star (z n₁)) * (∑ n₂, v n₂ * z n₂)).re ∂cgPi ι) =
      (c * ∑ n, u n * v n).re := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hint : Integrable (fun z : ι → ℂ ↦
      c * (∑ n₁, u n₁ * star (z n₁)) * (∑ n₂, v n₂ * z n₂)) (cgPi ι) :=
    ((int_mul (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
      (memLp_star (memLp_eval_cgPi n 2 (by simp))).const_mul (u n))
      (memLp_lin_cgPi v 2 (by simp))).const_mul c).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hre := integral_re hint; simp only [RCLike.re_to_complex] at hre; rw [hre]
  simp_rw [mul_assoc c]; rw [integral_const_mul, integral_sum_star_mul_sum_complexGaussianPi]

/-- Integrability of `\mathrm{Re}(f g^*) \mathrm{Re}(f' g'^*)` on `risMeas sys`. -/
lemma integrable_ris_re_prod {sys : SystemParams}
    (f g f' g' : RisSpace sys → ℂ) (hf : MemLp f 4 (risMeas sys)) (hg : MemLp g 4 (risMeas sys))
    (hf' : MemLp f' 4 (risMeas sys)) (hg' : MemLp g' 4 (risMeas sys)) :
    Integrable (fun q : RisSpace sys ↦ (f q * star (g q)).re * (f' q * star (g' q)).re)
      (risMeas sys) := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact int_mul (Complex.reCLM.comp_memLp' (hf.mul (memLp_star hg)))
    (Complex.reCLM.comp_memLp' (hf'.mul (memLp_star hg')))

/-- Integrability of `\mathrm{Re}(f g^*) \mathrm{Re}(f' g'^*)` on `(risBsNlosMeas sys).prod
(userRisNlosMeas sys)`. -/
lemma integrable_ris23_re_prod {sys : SystemParams}
    (f g f' g' : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) → ℂ)
    (hf : MemLp f 4 ((risBsNlosMeas sys).prod (userRisNlosMeas sys)))
    (hg : MemLp g 4 ((risBsNlosMeas sys).prod (userRisNlosMeas sys)))
    (hf' : MemLp f' 4 ((risBsNlosMeas sys).prod (userRisNlosMeas sys)))
    (hg' : MemLp g' 4 ((risBsNlosMeas sys).prod (userRisNlosMeas sys))) :
    Integrable (fun r ↦ (f r * star (g r)).re * (f' r * star (g' r)).re)
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact int_mul (Complex.reCLM.comp_memLp' (hf.mul (memLp_star hg)))
    (Complex.reCLM.comp_memLp' (hf'.mul (memLp_star hg')))

/-! ### 3. Appendix A.2 Component Cross-Projections (Compiled Eqs. (33)–(36)) -/

/-- Compiled eq. (33) (``):
`E[\mathrm{Re}(v^1_{k_m}(v^3_{k_m})^*) \mathrm{Re}(v^1_{i_m}(v^3_{i_m})^*)]`. -/
theorem integral_re_risComp13_mul_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, (risComp1 sys θ ω₀ k m * star (risComp3 sys θ ω₀ k m)).re *
        (risComp1 sys θ ω₀ i m * star (risComp3 sys θ ω₀ i m)).re ∂baseMeasure sys) =
      (sys.ρ * sys.ε i * sys.ε k / 2) * phaseNoiseCrossCoeff sys k i θ := by
  have hint := integrable_ris_re_prod _ _ _ _ (memLp_rc1 sys θ k m) (memLp_rc3 sys θ k m)
    (memLp_rc1 sys θ i m) (memLp_rc3 sys θ i m)
  simp_rw [risComp1_apply, risComp3_apply]
  change (∫ ω₀ : BaseSample sys,
      (rc1 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m *
        star (rc3 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m)).re *
      (rc1 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m *
        star (rc3 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m)).re ∂baseMeasure sys) = _
  rw [integral_baseMeasure_ris sys _ hint.1, integral_risMeas_θhH sys _ hint fun t ↦
    integrable_ris23_re_prod _ _ _ _ (memLp_rc23_1 sys θ t k m) (memLp_rc23_3 sys θ t k m)
      (memLp_rc23_1 sys θ t i m) (memLp_rc23_3 sys θ t i m)]
  have hH : ∀ (t : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ),
      (∫ H, (rc1 sys θ (t, H, h) k m * star (rc3 sys θ (t, H, h) k m)).re *
        (rc1 sys θ (t, H, h) i m * star (rc3 sys θ (t, H, h) i m)).re ∂risBsNlosMeas sys) =
      (sys.ρ * sys.ε i * sys.ε k / 2) * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re := by
    intro t h; simp_rw [rc1_mul_star_rc3 sys hvalid, integral_risBs_re_pair]
    have hs : (∑ n : Fin sys.N, a13Vec sys θ t k m n * star (a13Vec sys θ t i m n)) =
        ((sys.ρ * sys.ε i * sys.ε k : ℝ) : ℂ) * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
          star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i) := by
      simp only [a13Vec, losUserInnerProd_def, star_mul, Complex.star_def, Complex.conj_conj,
        ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsq : (Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ = (sys.ρ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvalid.ρ_nonneg]
      calc _ = ((Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ) * ((sys.ε i * sys.ε k : ℝ) : ℂ) *
            (bsSteeringVec sys m * starRingEnd ℂ (bsSteeringVec sys m)) *
            (Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
            (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
              starRingEnd ℂ (risAngleProj sys i (noisyRisPhaseMatrix θ t)) *
              (starRingEnd ℂ (userRisSteeringVec sys k n) * userRisSteeringVec sys i n)) := by
              push_cast; ring
        _ = _ := by rw [hsq, bs_mul_star, exp_neg_mul_exp]; push_cast; ring
    rw [hs, Complex.re_ofReal_mul]; ring
  simp_rw [hH, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_phaseNoiseCrossCoeff sys hvalid]

/-- Compiled eq. (34) (``):
`E[\mathrm{Re}(v^1_{k_m}(v^3_{k_m})^*) \mathrm{Re}(v^2_{i_m}(v^4_{i_m})^*)]` (holds for all
`k, i`). -/
theorem integral_re_risComp13_mul_24_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, (risComp1 sys θ ω₀ k m * star (risComp3 sys θ ω₀ k m)).re *
        (risComp2 sys θ ω₀ i m * star (risComp4 sys θ ω₀ i m)).re ∂baseMeasure sys) =
      (sys.ρ * sys.ε k / 2) * phaseNoiseCoeff sys k θ := by
  have hint := integrable_ris_re_prod _ _ _ _ (memLp_rc1 sys θ k m) (memLp_rc3 sys θ k m)
    (memLp_rc2 sys θ i m) (memLp_rc4 sys θ i m)
  simp_rw [risComp1_apply, risComp3_apply, risComp2_apply, risComp4_apply]
  change (∫ ω₀ : BaseSample sys,
      (rc1 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m *
        star (rc3 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m)).re *
      (rc2 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m *
        star (rc4 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m)).re ∂baseMeasure sys) = _
  rw [integral_baseMeasure_ris sys _ hint.1, integral_risMeas_θhH sys _ hint fun t ↦
    integrable_ris23_re_prod _ _ _ _ (memLp_rc23_1 sys θ t k m) (memLp_rc23_3 sys θ t k m)
      (memLp_rc23_2 sys θ t i m) (memLp_rc23_4 sys θ t i m)]
  let u₁ (t : Fin sys.N → ℝ) (n : Fin sys.N) :=
    risBsSteeringVec sys n * Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I))
  let u₂ (n : Fin sys.N) := star (userRisSteeringVec sys k n)
  have hH : ∀ (t : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ),
      (∫ H, (rc1 sys θ (t, H, h) k m * star (rc3 sys θ (t, H, h) k m)).re *
        (rc2 sys θ (t, H, h) i m * star (rc4 sys θ (t, H, h) i m)).re ∂risBsNlosMeas sys) =
      (sys.ρ * sys.ε k / 2) * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        (∑ n₁, u₁ t n₁ * star (h i n₁)) * (∑ n, u₂ n * h i n)).re := by
    intro t h; simp_rw [rc1_mul_star_rc3 sys hvalid, rc2_mul_star_rc4, integral_risBs_re_pair]
    have hs : (∑ n, a13Vec sys θ t k m n * star (a24Vec sys θ t h i m n)) =
        ((sys.ρ * sys.ε k : ℝ) : ℂ) * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
          (∑ n₁, u₁ t n₁ * star (h i n₁)) * (∑ n, u₂ n * h i n)) := by
      have hS₁ : star (∑ n₁, star (risBsSteeringVec sys n₁) *
            Complex.exp (((θ n₁ + t n₁ : ℝ) : ℂ) * Complex.I) * h i n₁) =
          ∑ n₁, u₁ t n₁ * star (h i n₁) := by
        simp only [u₁, star_sum, star_mul, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsq : (Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ = (sys.ρ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvalid.ρ_nonneg]
      simp only [a13Vec, a24Vec, star_mul, hS₁]
      simp only [u₂, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj, map_neg, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc _ = ((Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ) * (sys.ε k : ℂ) *
            (bsSteeringVec sys m * starRingEnd ℂ (bsSteeringVec sys m)) *
            (Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
            (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
              (∑ n₁, u₁ t n₁ * starRingEnd ℂ (h i n₁)) *
              (starRingEnd ℂ (userRisSteeringVec sys k n) * h i n)) := by
              push_cast; ring
        _ = _ := by rw [hsq, bs_mul_star, exp_neg_mul_exp]; push_cast; ring
    rw [hs, Complex.re_ofReal_mul]; ring
  have hh : ∀ t : Fin sys.N → ℝ, (∫ h, (sys.ρ * sys.ε k / 2) *
        (risAngleProj sys k (noisyRisPhaseMatrix θ t) * (∑ n₁, u₁ t n₁ * star (h i n₁)) *
          (∑ n, u₂ n * h i n)).re ∂userRisNlosMeas sys) =
      (sys.ρ * sys.ε k / 2) * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 := fun t ↦ by
    rw [userRisNlosMeas_def, integral_eval_pi_row i (fun hi : Fin sys.N → ℂ ↦
      (sys.ρ * sys.ε k / 2) * (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        (∑ n₁, u₁ t n₁ * star (hi n₁)) * (∑ n, u₂ n * hi n)).re) (by fun_prop),
      integral_const_mul, integral_re_const_mul_sum_star_mul_sum]
    have hstar : (∑ n, u₁ t n * u₂ n) = star (risAngleProj sys k (noisyRisPhaseMatrix θ t)) := by
      rw [risAngleProj_noisyRisPhaseMatrix, star_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [u₁, u₂, star_mul, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]; ring
    rw [hstar, mul_comm (risAngleProj _ _ _), star_mul_self_eq, Complex.ofReal_re]
  simp_rw [hH, hh, integral_const_mul, θNoiseMeas_def, integral_risAngleProj_norm_sq sys hvalid]

/-- Compiled eq. (35) (``):
`E[\mathrm{Re}(v^2_{k_m}(v^4_{k_m})^*) \mathrm{Re}(v^1_{i_m}(v^3_{i_m})^*)]` (holds for all
`k, i`). -/
theorem integral_re_risComp24_mul_13_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, (risComp2 sys θ ω₀ k m * star (risComp4 sys θ ω₀ k m)).re *
        (risComp1 sys θ ω₀ i m * star (risComp3 sys θ ω₀ i m)).re ∂baseMeasure sys) =
      (sys.ρ * sys.ε i / 2) * phaseNoiseCoeff sys i θ := by
  simp_rw [mul_comm ((risComp2 sys θ _ k m * _).re)]
  exact integral_re_risComp13_mul_24_eq sys hvalid θ i k m

/-- Compiled eq. (36) (``):
`E[\mathrm{Re}(v^2_{k_m}(v^4_{k_m})^*) \mathrm{Re}(v^2_{i_m}(v^4_{i_m})^*)]` (`k ≠ i`). -/
theorem integral_re_risComp24_mul_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) {k i : Fin sys.K} (hki : k ≠ i) (m : Fin sys.M) :
    (∫ ω₀, (risComp2 sys θ ω₀ k m * star (risComp4 sys θ ω₀ k m)).re *
        (risComp2 sys θ ω₀ i m * star (risComp4 sys θ ω₀ i m)).re ∂baseMeasure sys) =
      sys.ρ * (sys.N : ℝ) / 2 := by
  have hint := integrable_ris_re_prod _ _ _ _ (memLp_rc2 sys θ k m) (memLp_rc4 sys θ k m)
    (memLp_rc2 sys θ i m) (memLp_rc4 sys θ i m)
  simp_rw [risComp2_apply, risComp4_apply]
  change (∫ ω₀ : BaseSample sys,
      (rc2 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m *
        star (rc4 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) k m)).re *
      (rc2 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m *
        star (rc4 sys θ (ω₀.1, ω₀.2.1, ω₀.2.2.1) i m)).re ∂baseMeasure sys) = _
  rw [integral_baseMeasure_ris sys _ hint.1, integral_risMeas_θhH sys _ hint fun t ↦
    integrable_ris23_re_prod _ _ _ _ (memLp_rc23_2 sys θ t k m) (memLp_rc23_4 sys θ t k m)
      (memLp_rc23_2 sys θ t i m) (memLp_rc23_4 sys θ t i m)]
  let b (t : Fin sys.N → ℝ) (n : Fin sys.N) :=
    star (risBsSteeringVec sys n) * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)
  have hH : ∀ (t : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ),
      (∫ H, (rc2 sys θ (t, H, h) k m * star (rc4 sys θ (t, H, h) k m)).re *
        (rc2 sys θ (t, H, h) i m * star (rc4 sys θ (t, H, h) i m)).re ∂risBsNlosMeas sys) =
      (sys.ρ / 2) * ((∑ n₁, b t n₁ * h k n₁) * (∑ n₂, star (b t n₂) * star (h i n₂)) *
        (∑ n, star (h k n) * h i n)).re := by
    intro t h; simp_rw [rc2_mul_star_rc4, integral_risBs_re_pair]
    have hs : (∑ n, a24Vec sys θ t h k m n * star (a24Vec sys θ t h i m n)) =
        (sys.ρ : ℂ) * ((∑ n₁, b t n₁ * h k n₁) * (∑ n₂, star (b t n₂) * star (h i n₂)) *
          (∑ n, star (h k n) * h i n)) := by
      have hS₂ : star (∑ n₂, star (risBsSteeringVec sys n₂) *
            Complex.exp (((θ n₂ + t n₂ : ℝ) : ℂ) * Complex.I) * h i n₂) =
          ∑ n₂, star (b t n₂) * star (h i n₂) := by
        simp only [b, star_sum, star_mul, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsq : (Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ = (sys.ρ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvalid.ρ_nonneg]
      simp only [a24Vec, star_mul, hS₂]
      simp only [b, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj, map_neg, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc _ = ((Real.sqrt sys.ρ : ℂ) * Real.sqrt sys.ρ) *
            (bsSteeringVec sys m * starRingEnd ℂ (bsSteeringVec sys m)) *
            (Complex.exp (-(((θ n + t n : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
            ((∑ n₁, starRingEnd ℂ (risBsSteeringVec sys n₁) *
                Complex.exp (((θ n₁ + t n₁ : ℝ) : ℂ) * Complex.I) * h k n₁) *
              (∑ n₂, risBsSteeringVec sys n₂ *
                Complex.exp (-(((θ n₂ + t n₂ : ℝ) : ℂ) * Complex.I)) *
                starRingEnd ℂ (h i n₂)) *
              (starRingEnd ℂ (h k n) * h i n)) := by ring
        _ = _ := by rw [hsq, bs_mul_star, exp_neg_mul_exp]; ring
    rw [hs, Complex.re_ofReal_mul]; ring
  have hh : ∀ t : Fin sys.N → ℝ, (∫ h, (sys.ρ / 2) * ((∑ n₁, b t n₁ * h k n₁) *
        (∑ n₂, star (b t n₂) * star (h i n₂)) * (∑ n, star (h k n) * h i n)).re
        ∂userRisNlosMeas sys) = sys.ρ * (sys.N : ℝ) / 2 := fun t ↦ by
    rw [userRisNlosMeas_def, integral_eval_pair_pi (fun _ : Fin sys.K ↦ cgPi (Fin sys.N)) hki
      (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ (sys.ρ / 2) * ((∑ n₁, b t n₁ * p.1 n₁) *
        (∑ n₂, star (b t n₂) * star (p.2 n₂)) * (∑ n, star (p.1 n) * p.2 n)).re) (by fun_prop)]
    let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
    have hp_int : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ (sys.ρ / 2) *
        ((∑ n₁, b t n₁ * p.1 n₁) * (∑ n₂, star (b t n₂) * star (p.2 n₂)) *
          (∑ n, star (p.1 n) * p.2 n)).re) ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) := by
      have m1 : MemLp (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ ∑ n₁, b t n₁ * p.1 n₁) 4
          ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) :=
        memLp_comp_measurePreserving measurePreserving_fst (memLp_lin_cgPi (b t) 4 (by simp))
      have m2 : MemLp (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
          ∑ n₂, star (b t n₂) * star (p.2 n₂)) 4 ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) :=
        memLp_comp_measurePreserving measurePreserving_snd (memLp_finset_sum_aux Finset.univ _
          fun n _ ↦ (memLp_star (memLp_eval_cgPi n 4 (by simp))).const_mul (star (b t n)))
      have m3 : MemLp (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
          ∑ n, star (p.1 n) * p.2 n) 2 ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) :=
        memLp_finset_sum_aux Finset.univ _ fun n _ ↦ (memLp_comp_measurePreserving
          measurePreserving_fst (memLp_star (memLp_eval_cgPi n 4 (by simp)))).mul
          (memLp_comp_measurePreserving measurePreserving_snd (memLp_eval_cgPi n 4 (by simp)))
      exact (Complex.reCLM.integrable_comp (int_mul (m1.mul m2) m3)).const_mul (sys.ρ / 2)
    rw [integral_prod _ hp_int]
    have hhi : ∀ hk : Fin sys.N → ℂ, (∫ hi : Fin sys.N → ℂ, (sys.ρ / 2) *
        ((∑ n₁, b t n₁ * hk n₁) * (∑ n₂, star (b t n₂) * star (hi n₂)) *
          (∑ n, star (hk n) * hi n)).re ∂cgPi (Fin sys.N)) =
        (sys.ρ / 2) * ‖∑ n, b t n * hk n‖ ^ 2 := fun hk ↦ by
      rw [integral_const_mul, integral_re_const_mul_sum_star_mul_sum]
      have hst : (∑ n, star (b t n) * star (hk n)) = star (∑ n, b t n * hk n) := by
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [b, mul_comm]
      rw [hst, mul_comm _ (star _), star_mul_self_eq, Complex.ofReal_re]
    simp_rw [hhi, integral_const_mul, integral_norm_sq_sum_mul_complexGaussianPi
      (fun _ ↦ zero_le_one)]; simp [b, norm_exp_add_I']; ring
  simp_rw [hH, hh, integral_const, probReal_univ, one_smul]

end

end Papers.arxiv_2110_06439
