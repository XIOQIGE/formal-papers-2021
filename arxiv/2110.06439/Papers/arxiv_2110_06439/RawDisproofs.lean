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
public import Papers.arxiv_2110_06439.HwiDerivations
public import Papers.arxiv_2110_06439.GaussianFourthMoments
public import Papers.arxiv_2110_06439.ClosedFormRates
public import Papers.arxiv_2110_06439.CrossMoments
public import Papers.arxiv_2110_06439.CrossFourthMoments
public import Papers.arxiv_2110_06439.InterferenceMoments

/-!
# Counterexamples to Unedited Printed Formulas

Formalizes the unedited printed right-hand sides (`rawEq10Rhs`, `rawEq11Rhs`, `rawEq14Rhs`,
`rawEq24Rhs`, `rawZ1Rhs`, `rawZ2Rhs`) from `HWI.tex`
(`arXiv:2110.06439v1`) and proves 11 explicit counterexamples under `SystemParams.Valid`
and standard Lean axioms.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private lemma int_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma int_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma complex_norm_add_sq (a w : ℂ) :
    ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 + 2 * (a * star w).re := by
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [hns, star_add, add_mul, mul_add, Complex.add_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-! ### 1. Raw Printed Right-Hand Side Definitions (`HWI.tex`) -/

/-- Unedited right-hand side of compiled eq. (16) (``) in `HWI.tex:262-279`. -/
noncomputable def rawEq14Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) : ℝ :=
  let a_k := channelScale sys k
  let a_i := channelScale sys i
  let c_k := phaseNoiseCoeff sys k θ
  let c_i := phaseNoiseCoeff sys i θ
  let s := Real.sinc (sys.k_r * Real.pi) ^ 2
  let cross := s * (star (risAngleProj sys k (risPhaseMatrix θ)) *
      risAngleProj sys i (risPhaseMatrix θ) * losUserInnerProd sys k i).re +
    (1 - Real.sinc sys.k_r ^ 2) * (sys.N : ℝ)
  a_k ^ 2 * sys.ρ ^ 2 * sys.ε k ^ 2 * c_k ^ 2 +
    2 * a_k ^ 2 * sys.N * (sys.ρ ^ 2 * sys.N + sys.ε k ^ 2 * sys.N + sys.N + 1) +
    4 * sys.ρ * a_k ^ 2 * sys.ε k * sys.N * (sys.ρ + sys.ε k + 1) * c_k +
    4 * sys.ρ * a_k ^ 2 * sys.ε k * (sys.N : ℝ) ^ 2 +
    a_k * a_i * sys.N +
    a_k ^ 2 * (sys.ρ + sys.ε k) * (2 * sys.N * (sys.N + 1)) +
    2 * (sys.ξ k) ^ 2 +
    4 * sys.ξ k * a_k * (sys.ρ * sys.ε k * c_k + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
    sys.ξ i * sys.ξ k +
    a_k * sys.ξ i * (sys.ρ * sys.ε k * c_k + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
    a_k * a_i * sys.ρ * (sys.N : ℝ) ^ 2 +
    a_i * sys.ξ k * (sys.ρ * sys.ε i * c_i + sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
    a_k * a_i * (sys.ε k + 1) * sys.N * ((sys.ρ + 1) * sys.N + sys.ε i * (sys.N + 1)) +
    a_k * a_i * sys.ρ * (sys.N + sys.ε k * c_k) *
      (sys.ρ * sys.ε i * c_i + sys.ρ * sys.N + sys.ε i * sys.N) +
    2 * a_k ^ 2 * (sys.ε k + sys.ρ) * ((sys.N : ℝ) ^ 2 + sys.N) +
    a_k * a_i * sys.ρ * sys.N * ((sys.ε k ^ 2 + sys.ε i) * c_i + 2) +
    a_k * a_i * sys.ρ * sys.ε k * c_k +
    a_k * a_i * (2 * sys.ρ * sys.ε i * sys.ε k * cross + 4 * sys.ρ * sys.ε k * c_k)

/-- Unedited right-hand side of compiled eq. (12) (``) in `HWI.tex:222-229`. -/
noncomputable def rawEq10Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  let a_k := channelScale sys k
  let c_k := phaseNoiseCoeff sys k θ
  (sys.M : ℝ) ^ 2 * a_k ^ 2 * sys.ρ ^ 2 * sys.ε k ^ 2 * c_k ^ 2 +
    2 * a_k * sys.M * sys.ρ * sys.ε k * c_k *
      (sys.ξ k * (sys.M + 1) + a_k * (2 * sys.M + 2 * sys.M * sys.N * sys.ρ +
        sys.M * sys.N + sys.M * sys.N * sys.ε k + sys.N + sys.N * sys.ε k + 2)) +
    a_k ^ 2 * (sys.M : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 *
      (2 * sys.ρ ^ 2 + sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
    a_k ^ 2 * sys.M * (sys.N : ℝ) ^ 2 *
      (sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
    a_k * sys.M * sys.N * (sys.M + 1) *
      (a_k * (2 * sys.ρ + 2 * sys.ε k + 1) + 2 * sys.ξ k * (sys.ρ + sys.ε k + 1) +
        (sys.ξ k) ^ 2 * ((sys.M : ℝ) ^ 2 + sys.M))

/-- Unedited right-hand side of compiled eq. (13) (``) in `HWI.tex:231-239`. -/
noncomputable def rawEq11Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) : ℝ :=
  let a_k := channelScale sys k
  let a_i := channelScale sys i
  let c_k := phaseNoiseCoeff sys k θ
  let c_i := phaseNoiseCoeff sys i θ
  let s := Real.sinc (sys.k_r * Real.pi) ^ 2
  let cross := s * (star (risAngleProj sys k (risPhaseMatrix θ)) *
    risAngleProj sys i (risPhaseMatrix θ) * losUserInnerProd sys k i).re + (1 - s) * (sys.N : ℝ)
  (sys.M : ℝ) ^ 2 * a_k * a_i * sys.ρ ^ 2 * sys.ε k * sys.ε i * c_k * c_i +
    (sys.M : ℝ) * a_k * sys.ρ * sys.ε k * c_k *
      (a_i * (sys.ρ * sys.M * sys.N + sys.N * sys.ε i + sys.N + 2 * sys.M) + sys.ξ i) +
    (sys.M : ℝ) * a_i * sys.ρ * sys.ε i * c_i *
      (a_k * (sys.ρ * sys.M * sys.N + sys.N * sys.ε k + sys.N + 2 * sys.M) + sys.ξ k) +
    (sys.M : ℝ) * (sys.N : ℝ) ^ 2 * a_k * a_i *
      (sys.M * sys.ρ ^ 2 + sys.ρ * (sys.ε i + sys.ε k + 2) + (sys.ε k + 1) * (sys.ε i + 1)) +
    (sys.M : ℝ) ^ 2 * sys.N * a_k * a_i * (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
    2 * (sys.M : ℝ) ^ 2 * a_k * a_i * sys.ρ * sys.ε i * sys.ε k * cross +
    (sys.M : ℝ) * (a_i * sys.ξ k * sys.N * (sys.ρ + sys.ε i + 1) +
      a_k * sys.ξ i * sys.N * (sys.ρ + sys.ε k + 1) + sys.ξ i * sys.ξ k)

/-- Unedited right-hand side of the third identity in compiled eq. (29) (`HWI.tex:504`). -/
noncomputable def rawEq24Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (i : Fin sys.K)
    (m : Fin sys.M) : ℝ :=
  sys.ξ i * ∫ ω₀, ‖risChannelElem sys θ ω₀ i m‖ ^ 2 ∂baseMeasure sys

/-- Unedited right-hand side of compiled eq. (31) (``) in `HWI.tex:536-543`. -/
noncomputable def rawZ1Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) : ℝ :=
  sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
      (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ + sys.ρ * sys.N + sys.ε i * sys.N + 1) +
    sys.ρ * sys.N *
      (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ + sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
    sys.ε k * sys.N * (sys.ρ * sys.ε k * phaseNoiseCoeff sys i θ +
      sys.ρ * sys.N + sys.ε i * (sys.N + 1) + sys.N) +
    (sys.N : ℝ) * (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
      sys.ρ * sys.N + sys.ε i * (sys.N + 1) + sys.N + 1)

/-- Unedited right-hand side of compiled eq. (33) (``) in `HWI.tex:555-562`. -/
noncomputable def rawZ2Rhs (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) : ℝ :=
  (sys.ρ * sys.ε i * sys.ε k / 2) *
    (Real.sinc (sys.k_r * Real.pi) ^ 2 *
        (risAngleProj sys k (risPhaseMatrix θ) * losUserInnerProd sys k i *
          star (risAngleProj sys i (risPhaseMatrix θ))).re +
      (1 - Real.sinc (sys.k_r * Real.pi) ^ 2) * (sys.N : ℝ))

/-! ### 2. Single-User Counterexamples (Compiled Eqs. (12) & (16)) -/

private noncomputable def ceParams : SystemParams where
  M := 1; N := 1; K := 2; wavelength := 1; spacing := 0; ν := 0; ρ := 0
  μ := fun _ ↦ 0; ε := fun _ ↦ 0; ξ := fun _ ↦ 1
  ψ_rb_a := 0; ψ_rb_e := 0; φ_rb_a := 0; φ_rb_e := 0
  ψ_kr_a := fun _ ↦ 0; ψ_kr_e := fun _ ↦ 0
  p := fun _ ↦ 1; k_r := 0; k_u := 0; k_b := 0; σSq := 1

private lemma ceParams_valid : ceParams.Valid where
  wavelength_pos := zero_lt_one; spacing_nonneg := le_rfl; ν_nonneg := le_rfl; ρ_nonneg := le_rfl
  μ_nonneg _ := le_rfl; ε_nonneg _ := le_rfl; ξ_nonneg _ := zero_le_one; p_nonneg _ := zero_le_one
  k_r_nonneg := le_rfl; k_u_nonneg := le_rfl; k_b_nonneg := le_rfl; σSq_nonneg := zero_le_one

private lemma ceParams_risChannelElem_eq_zero (θ : Fin ceParams.N → ℝ)
    (ω₀ : BaseSample ceParams) (k : Fin ceParams.K) (m : Fin ceParams.M) :
    risChannelElem ceParams θ ω₀ k m = 0 := by
  have hν : ceParams.ν = 0 := rfl
  rw [risChannelElem_eq_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp only [risBsChannel_apply, hν, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- Counterexample showing the raw unedited printing of compiled eq. (16) (``) fails under
pure Rayleigh direct links (`ν = 0`, `ξ_k = 1`, `M = N = 1`, `K = 2`): the true fourth-order
cross-moment equals `1`, whereas `rawEq14Rhs` evaluates to `3`. -/
theorem exists_valid_raw_eq14_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (i k : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ i ≠ k ∧
      (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) ≠ rawEq14Rhs sys θ k i := by
  refine ⟨ceParams, fun _ ↦ 0, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
    ceParams_valid, by decide, ?_⟩
  have hν : ceParams.ν = 0 := rfl
  have hξ : ∀ j : Fin ceParams.K, ceParams.ξ j = 1 := fun _ ↦ rfl
  rw [integral_norm_sq_mul_combinedChannelVec_decomp ceParams ceParams_valid _ (by decide)]
  simp only [ceParams_risChannelElem_eq_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, integral_zero, rawEq14Rhs, channelScale_def,
    hν, hξ]
  norm_num

/-- Counterexample showing the raw unedited printing of compiled eq. (12) (``) fails
under pure Rayleigh direct links (`ν = 0`, `ξ_k = 1`, `M = N = 1`, `K = 2`): `expSignal` equals
`2`, whereas `rawEq10Rhs` evaluates to `0`. -/
theorem exists_valid_raw_eq10_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K),
      sys.Valid ∧ expSignal sys θ k ≠ rawEq10Rhs sys θ k := by
  refine ⟨ceParams, fun _ ↦ 0, ⟨0, by decide⟩, ceParams_valid, ?_⟩
  have hν : ceParams.ν = 0 := rfl
  have hξ : ceParams.ξ ⟨0, by decide⟩ = 1 := rfl
  have hsig : expSignal ceParams (fun _ ↦ 0) ⟨0, by decide⟩ = 2 := by
    rw [expSignal_def]
    have hsum : (fun ω₀ : BaseSample ceParams ↦
        (∑ m : Fin ceParams.M, ‖combinedChannelVec ceParams (fun _ ↦ 0) ω₀ ⟨0, by decide⟩ m‖ ^ 2) ^
          2) = fun ω₀ ↦ ‖combinedChannelVec ceParams (fun _ ↦ 0) ω₀ ⟨0, by decide⟩
          ⟨0, by decide⟩‖ ^ 4 := by
      funext ω₀
      rw [show (∑ m : Fin ceParams.M,
          ‖combinedChannelVec ceParams (fun _ ↦ 0) ω₀ ⟨0, by decide⟩ m‖ ^ 2) =
        ‖combinedChannelVec ceParams (fun _ ↦ 0) ω₀ ⟨0, by decide⟩ ⟨0, by decide⟩‖ ^ 2 from
        Fin.sum_univ_one _]
      ring
    rw [hsum, integral_norm_pow_four_combinedChannelVec_decomp ceParams ceParams_valid]
    simp only [ceParams_risChannelElem_eq_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_mul, add_zero, hξ]
    norm_num
  rw [hsig]
  simp only [rawEq10Rhs, channelScale_def, hν, zero_mul, zero_div]
  norm_num

private noncomputable def cePosAkParams : SystemParams where
  M := 2; N := 1; K := 1; wavelength := 1; spacing := 1; ν := 1; ρ := 0
  μ := fun _ ↦ 1; ε := fun _ ↦ 0; ξ := fun _ ↦ 1
  ψ_rb_a := 0; ψ_rb_e := 0; φ_rb_a := 0; φ_rb_e := 0; ψ_kr_a := fun _ ↦ 0; ψ_kr_e := fun _ ↦ 0
  p := fun _ ↦ 1; k_r := 0; k_u := 0; k_b := 0; σSq := 1

private lemma cePosAkParams_valid : cePosAkParams.Valid where
  wavelength_pos := zero_lt_one; spacing_nonneg := zero_le_one; ν_nonneg := zero_le_one
  ρ_nonneg := le_rfl; μ_nonneg _ := zero_le_one; ε_nonneg _ := le_rfl; ξ_nonneg _ := zero_le_one
  p_nonneg _ := zero_le_one; k_r_nonneg := le_rfl; k_u_nonneg := le_rfl
  k_b_nonneg := le_rfl; σSq_nonneg := zero_le_one

/-- Counterexample showing `rawEq10Rhs` fails even when `a_k > 0` and `k_r = 0` (`M = 2`, `N = 1`,
`\nu = \mu = \xi = 1`, `\rho = \varepsilon = 0`): `expSignal = 30 \neq 60 = rawEq10Rhs`. -/
theorem exists_valid_raw_eq10_pos_ak_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K), sys.Valid ∧
      0 < channelScale sys k ∧ sys.k_r = 0 ∧ expSignal sys θ k ≠ rawEq10Rhs sys θ k := by
  refine ⟨cePosAkParams, 0, ⟨0, by decide⟩, cePosAkParams_valid,
    by simp [channelScale_def, cePosAkParams], rfl, ?_⟩
  rw [expSignal_eq_of_kr_zero cePosAkParams cePosAkParams_valid rfl]
  simp [rawEq10Rhs, channelScale_def, cePosAkParams]; norm_num

private noncomputable def ceKrPosParams : SystemParams where
  M := 1; N := 2; K := 1; wavelength := 1; spacing := 1; ν := 1; ρ := 1
  μ := fun _ ↦ 1; ε := fun _ ↦ 1; ξ := fun _ ↦ 0
  ψ_rb_a := 0; ψ_rb_e := 0; φ_rb_a := 0; φ_rb_e := 0; ψ_kr_a := fun _ ↦ 0; ψ_kr_e := fun _ ↦ 0
  p := fun _ ↦ 1; k_r := 1; k_u := 0; k_b := 0; σSq := 1

private lemma ceKrPosParams_valid : ceKrPosParams.Valid where
  wavelength_pos := zero_lt_one; spacing_nonneg := zero_le_one; ν_nonneg := zero_le_one
  ρ_nonneg := zero_le_one; μ_nonneg _ := zero_le_one; ε_nonneg _ := zero_le_one
  ξ_nonneg _ := le_rfl; p_nonneg _ := zero_le_one; k_r_nonneg := zero_le_one
  k_u_nonneg := le_rfl; k_b_nonneg := le_rfl; σSq_nonneg := zero_le_one

private lemma ceKrPos_uspa_eq_one (n : Fin ceKrPosParams.N) :
    uspaSteeringVector 1 1 ceKrPosParams.N 0 0 n = 1 := by
  rw [uspaSteeringVector_apply]
  have hsq : Nat.sqrt ceKrPosParams.N = 1 := by
    rw [show ceKrPosParams.N = 2 from rfl]
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  simp [hsq, Nat.mod_one]

private lemma ceKrPos_risBs (n : Fin ceKrPosParams.N) :
    risBsSteeringVec ceKrPosParams n = 1 := by
  rw [risBsSteeringVec_def]; exact ceKrPos_uspa_eq_one n

private lemma ceKrPos_userRis (n : Fin ceKrPosParams.N) :
    userRisSteeringVec ceKrPosParams ⟨0, by decide⟩ n = 1 := by
  rw [userRisSteeringVec_def]; exact ceKrPos_uspa_eq_one n

/-- Counterexample showing `rawEq10Rhs` fails when `k_r > 0` (`M = 1, N = 2, k_r = 1`):
`4 < phaseNoiseFourthMoment`, contradicting `phaseNoiseFourthMoment = 4 = phaseNoiseCoeff ^ 2`. -/
theorem exists_valid_raw_eq10_kr_pos_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K),
      sys.Valid ∧ 0 < sys.k_r ∧ expSignal sys θ k ≠ rawEq10Rhs sys θ k := by
  refine ⟨ceKrPosParams, fun _ ↦ 0, ⟨0, by decide⟩, ceKrPosParams_valid,
    by simp [ceKrPosParams], fun h_eq ↦ ?_⟩
  rw [expSignal_eq ceKrPosParams ceKrPosParams_valid] at h_eq
  have hak : channelScale ceKrPosParams ⟨0, by decide⟩ = 1 / 4 := by
    simp [channelScale_def, ceKrPosParams]; norm_num
  have hM : (ceKrPosParams.M : ℝ) = 1 := by simp [ceKrPosParams]
  have hN : (ceKrPosParams.N : ℝ) = 2 := by simp [ceKrPosParams]
  have hck : phaseNoiseCoeff ceKrPosParams ⟨0, by decide⟩ (fun _ ↦ 0) = 2 := by
    rw [phaseNoiseCoeff_def, show Real.sinc (ceKrPosParams.k_r * Real.pi) = 0 from by
      simp [ceKrPosParams, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]]
    simp [hN]
  have hP4_4 : phaseNoiseFourthMoment ceKrPosParams ⟨0, by decide⟩ (fun _ ↦ 0) = 4 := by
    have hρ : ceKrPosParams.ρ = 1 := rfl; have hε : ceKrPosParams.ε ⟨0, by decide⟩ = 1 := rfl
    have hξ : ceKrPosParams.ξ ⟨0, by decide⟩ = 0 := rfl
    dsimp only [rawEq10Rhs] at h_eq
    simp only [hak, hM, hN, hρ, hε, hξ, hck] at h_eq; norm_num at h_eq; linarith
  let i0 : Fin ceKrPosParams.N := ⟨0, by decide⟩; let i1 : Fin ceKrPosParams.N := ⟨1, by decide⟩
  have hne : i0 ≠ i1 := by decide
  have huniv : (Finset.univ : Finset (Fin ceKrPosParams.N)) = {i0, i1} := by decide
  let f : (Fin ceKrPosParams.N → ℝ) → ℂ := fun t ↦
    risAngleProj ceKrPosParams ⟨0, by decide⟩ (noisyRisPhaseMatrix (fun _ ↦ 0) t)
  have hf_eq : ∀ t, f t = Complex.exp ((t i0 : ℂ) * Complex.I) +
      Complex.exp ((t i1 : ℂ) * Complex.I) := fun t ↦ by
    simp only [f, risAngleProj_noisyRisPhaseMatrix, huniv, Finset.sum_pair hne]
    simp [ceKrPos_risBs, ceKrPos_userRis]
  have hnorm2 : ∀ t, ‖f t‖ ^ 2 = 2 + 2 * Real.cos (t i0 - t i1) := fun t ↦ by
    rw [hf_eq, complex_norm_add_sq, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_add, show (t i0 : ℂ) * Complex.I + -((t i1 : ℂ) * Complex.I) =
        ((t i0 - t i1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]; ring
  let g : (Fin ceKrPosParams.N → ℝ) → ℝ := fun t ↦ (‖f t‖ ^ 2 - 2) ^ 2
  have hg_int : Integrable g (θNoiseMeas ceKrPosParams) :=
    (int_add (int_sub (integrable_risAngleProj_pow ceKrPosParams (fun _ ↦ 0) ⟨0, by decide⟩ 4)
      ((integrable_risAngleProj_pow ceKrPosParams (fun _ ↦ 0) ⟨0, by decide⟩ 2).const_mul 4))
      (integrable_const 4)).congr (ae_of_all _ fun t ↦ by dsimp only [g, f]; ring)
  have hg0 : (∫ t, g t ∂θNoiseMeas ceKrPosParams) = 0 := by
    rw [show g = fun t ↦ ‖f t‖ ^ 4 - 4 * ‖f t‖ ^ 2 + 4 from funext fun _ ↦ by dsimp [g]; ring,
      integral_add (int_sub (integrable_risAngleProj_pow _ _ _ 4)
        ((integrable_risAngleProj_pow _ _ _ 2).const_mul 4)) (integrable_const 4),
      integral_sub (integrable_risAngleProj_pow _ _ _ 4)
        ((integrable_risAngleProj_pow _ _ _ 2).const_mul 4), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← phaseNoiseFourthMoment_def, θNoiseMeas_def,
      integral_risAngleProj_norm_sq ceKrPosParams ceKrPosParams_valid, hP4_4, hck]; norm_num
  let I0 := Set.Ioo (-(Real.pi / 6)) (Real.pi / 6)
  let S : Set (Fin ceKrPosParams.N → ℝ) := Set.pi Set.univ fun _ ↦ I0
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hS_pos : 0 < (θNoiseMeas ceKrPosParams).real S := by
    have hsub : I0 ⊆ Set.Ioc (-Real.pi) Real.pi := fun x hx ↦
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    have huc : 0 < (uniformCentered Real.pi I0).toReal := by
      rw [uniformCentered_def]
      simp only [Real.pi_pos, ↓reduceIte, uniformMeasure_apply, Set.inter_eq_left.mpr hsub]
      dsimp only [I0]
      rw [Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      have hpi := Real.pi_pos; field_simp; norm_num
    rw [Measure.real_def, θNoiseMeas_def, show ceKrPosParams.k_r * Real.pi = Real.pi from by
      simp [ceKrPosParams], Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_pos fun _ _ ↦ huc
  have hle : (θNoiseMeas ceKrPosParams).real S ≤ ∫ t, g t ∂θNoiseMeas ceKrPosParams := by
    have h1 : ∀ t ∈ S, (1 : ℝ) ≤ g t := fun t ht ↦ by
      have ht0 := ht i0 (Set.mem_univ _); have ht1 := ht i1 (Set.mem_univ _)
      have hcos : 1 / 2 ≤ Real.cos (t i0 - t i1) := by
        rw [← Real.cos_abs (t i0 - t i1), ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (abs_le.mpr ⟨by linarith [ht0.1, ht1.2], by linarith [ht0.2, ht1.1]⟩)
      simp only [g, hnorm2]; nlinarith
    calc (θNoiseMeas ceKrPosParams).real S = ∫ _ in S, (1 : ℝ) ∂θNoiseMeas ceKrPosParams := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ t in S, g t ∂θNoiseMeas ceKrPosParams :=
          setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne) hg_int.integrableOn
            hS_meas h1
      _ ≤ ∫ t, g t ∂θNoiseMeas ceKrPosParams :=
          setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  linarith

/-! ### 3. Cross-User Counterexamples (Compiled Eqs. (13), (16), (29), (31), (33)) -/

private noncomputable def ceTwoUser (N : ℕ) (ρ ε k_r : ℝ) (ξ : Fin 2 → ℝ) : SystemParams where
  M := 1; N := N; K := 2; wavelength := 1; spacing := 0; ν := 1; ρ := ρ
  μ := fun _ ↦ 1; ε := fun _ ↦ ε; ξ := ξ
  ψ_rb_a := 0; ψ_rb_e := 0; φ_rb_a := 0; φ_rb_e := 0; ψ_kr_a := fun _ ↦ 0; ψ_kr_e := fun _ ↦ 0
  p := fun _ ↦ 1; k_r := k_r; k_u := 0; k_b := 0; σSq := 1

private lemma ceTwoUser_valid {N : ℕ} {ρ ε k_r : ℝ} {ξ : Fin 2 → ℝ} (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hkr0 : 0 ≤ k_r) (hξ : ∀ j, 0 ≤ ξ j) :
    (ceTwoUser N ρ ε k_r ξ).Valid where
  wavelength_pos := zero_lt_one; spacing_nonneg := le_rfl; ν_nonneg := zero_le_one
  ρ_nonneg := hρ; μ_nonneg _ := zero_le_one; ε_nonneg _ := hε; ξ_nonneg := hξ
  p_nonneg _ := zero_le_one; k_r_nonneg := hkr0; k_u_nonneg := le_rfl; k_b_nonneg := le_rfl
  σSq_nonneg := zero_le_one

private lemma ceTwoUser_risBs {N : ℕ} {ρ ε k_r : ℝ} {ξ : Fin 2 → ℝ}
    (n : Fin (ceTwoUser N ρ ε k_r ξ).N) :
    risBsSteeringVec (ceTwoUser N ρ ε k_r ξ) n = 1 := by
  rw [risBsSteeringVec_def, uspaSteeringVector_apply]; simp [ceTwoUser]

private lemma ceTwoUser_userRis {N : ℕ} {ρ ε k_r : ℝ} {ξ : Fin 2 → ℝ}
    (j : Fin (ceTwoUser N ρ ε k_r ξ).K) (n : Fin (ceTwoUser N ρ ε k_r ξ).N) :
    userRisSteeringVec (ceTwoUser N ρ ε k_r ξ) j n = 1 := by
  rw [userRisSteeringVec_def, uspaSteeringVector_apply]; simp [ceTwoUser]

private lemma ceTwoUser_proj {N : ℕ} {ρ ε k_r : ℝ} {ξ : Fin 2 → ℝ}
    (j : Fin (ceTwoUser N ρ ε k_r ξ).K) :
    risAngleProj (ceTwoUser N ρ ε k_r ξ) j
      (risPhaseMatrix (0 : Fin (ceTwoUser N ρ ε k_r ξ).N → ℝ)) = (N : ℂ) := by
  rw [risAngleProj_risPhaseMatrix]
  simp only [ceTwoUser_risBs, ceTwoUser_userRis, star_one, Pi.zero_apply,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

private lemma ceTwoUser_los {N : ℕ} {ρ ε k_r : ℝ} {ξ : Fin 2 → ℝ}
    (k i : Fin (ceTwoUser N ρ ε k_r ξ).K) :
    losUserInnerProd (ceTwoUser N ρ ε k_r ξ) k i = (N : ℂ) := by
  rw [losUserInnerProd_def]
  simp only [ceTwoUser_userRis, star_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; simp [ceTwoUser]

private lemma ceTwoUser_coeff_kr0 {N : ℕ} {ρ ε : ℝ} {ξ : Fin 2 → ℝ}
    (j : Fin (ceTwoUser N ρ ε 0 ξ).K) :
    phaseNoiseCoeff (ceTwoUser N ρ ε 0 ξ) j 0 = (N : ℝ) ^ 2 := by
  rw [phaseNoiseCoeff_def, ceTwoUser_proj]; simp [ceTwoUser]

private lemma ceTwoUser_coeff_kr1 {N : ℕ} {ρ ε : ℝ} {ξ : Fin 2 → ℝ}
    (j : Fin (ceTwoUser N ρ ε 1 ξ).K) :
    phaseNoiseCoeff (ceTwoUser N ρ ε 1 ξ) j 0 = (N : ℝ) := by
  have hs : Real.sinc ((ceTwoUser N ρ ε 1 ξ).k_r * Real.pi) = 0 := by
    simp [ceTwoUser, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
  rw [phaseNoiseCoeff_def, hs]; simp [ceTwoUser]

private lemma ceTwoUser_crossCoeff_kr1 {N : ℕ} {ρ ε : ℝ} {ξ : Fin 2 → ℝ}
    (k i : Fin (ceTwoUser N ρ ε 1 ξ).K) :
    phaseNoiseCrossCoeff (ceTwoUser N ρ ε 1 ξ) k i 0 = (N : ℝ) ^ 2 := by
  have hs : Real.sinc ((ceTwoUser N ρ ε 1 ξ).k_r * Real.pi) = 0 := by
    simp [ceTwoUser, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
  rw [phaseNoiseCrossCoeff_def, hs, ceTwoUser_los]; simp

/-- Counterexample showing `rawEq11Rhs` fails even when `k_r = 0` (`N = 1`, `ρ = 0`, `ε = 1`,
`ξ = 0`): `expInterf = 2 ≠ 7 / 4 = rawEq11Rhs`. -/
theorem exists_valid_raw_eq11_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K),
      sys.Valid ∧ k ≠ i ∧ expInterf sys θ k i ≠ rawEq11Rhs sys θ k i := by
  let sys := ceTwoUser 1 0 1 0 0
  have hv : sys.Valid := ceTwoUser_valid le_rfl zero_le_one le_rfl fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, hv, by decide, ?_⟩
  rw [expInterf_eq_of_kr_zero sys hv rfl 0 (by decide), rawEq11Rhs]
  rw [ceTwoUser_coeff_kr0, ceTwoUser_coeff_kr0, ceTwoUser_proj, ceTwoUser_proj, ceTwoUser_los]
  simp [sys, ceTwoUser, channelScale_def]

/-- Counterexample showing `rawEq11Rhs` fails when `k_r > 0` (`N = 2`, `ρ = 1`, `ε = 1`,
`k_r = 1`, `ξ = 0`): `rawEq11Rhs = 43 / 8 < 45 / 8 ≤ expInterf`. -/
theorem exists_valid_raw_eq11_kr_pos_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K),
      sys.Valid ∧ 0 < sys.k_r ∧ k ≠ i ∧ expInterf sys θ k i ≠ rawEq11Rhs sys θ k i := by
  let sys := ceTwoUser 2 1 1 1 0
  have hv : sys.Valid := ceTwoUser_valid zero_le_one zero_le_one zero_le_one fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, hv, by simp [sys, ceTwoUser], by decide, ?_⟩
  have h4nn : 0 ≤ phaseNoiseCrossFourthMoment sys ⟨0, by decide⟩ ⟨1, by decide⟩ 0 := by
    rw [phaseNoiseCrossFourthMoment_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsinc : Real.sinc (sys.k_r * Real.pi) = 0 := by
    simp [sys, ceTwoUser, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
  have h1 := expInterf_eq sys hv 0 (k := ⟨0, by decide⟩) (i := ⟨1, by decide⟩) (by decide)
  have hak : channelScale sys ⟨0, by decide⟩ = 1 / 4 := by
    rw [channelScale_def]; simp [sys, ceTwoUser]; norm_num
  have hai : channelScale sys ⟨1, by decide⟩ = 1 / 4 := by
    rw [channelScale_def]; simp [sys, ceTwoUser]; norm_num
  have hck : phaseNoiseCoeff sys ⟨0, by decide⟩ 0 = 2 := by
    simpa using ceTwoUser_coeff_kr1 (N := 2) (ρ := 1) (ε := 1) (ξ := 0) ⟨0, by decide⟩
  have hci : phaseNoiseCoeff sys ⟨1, by decide⟩ 0 = 2 := by
    simpa using ceTwoUser_coeff_kr1 (N := 2) (ρ := 1) (ε := 1) (ξ := 0) ⟨1, by decide⟩
  have hcr : phaseNoiseCrossCoeff sys ⟨0, by decide⟩ ⟨1, by decide⟩ 0 = 4 := by
    have h := ceTwoUser_crossCoeff_kr1 (N := 2) (ρ := 1) (ε := 1) (ξ := 0)
      ⟨0, by decide⟩ ⟨1, by decide⟩
    norm_num at h; exact h
  have hl : ‖losUserInnerProd sys ⟨0, by decide⟩ ⟨1, by decide⟩‖ ^ 2 = 4 := by
    rw [ceTwoUser_los]; norm_num
  have hexp_ge : 45 / 8 ≤ expInterf sys 0 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [h1, hak, hai, hck, hci, hcr, hl]
    have hM : (sys.M : ℝ) = 1 := by simp [sys, ceTwoUser]
    have hN : (sys.N : ℝ) = 2 := by simp [sys, ceTwoUser]
    have hρ : sys.ρ = 1 := rfl; have hεk : sys.ε ⟨0, by decide⟩ = 1 := rfl
    have hεi : sys.ε ⟨1, by decide⟩ = 1 := rfl; have hξk : sys.ξ ⟨0, by decide⟩ = 0 := rfl
    have hξi : sys.ξ ⟨1, by decide⟩ = 0 := rfl
    rw [hM, hN, hρ, hεk, hεi, hξk, hξi]; linarith
  have hraw : rawEq11Rhs sys 0 ⟨0, by decide⟩ ⟨1, by decide⟩ = 43 / 8 := by
    rw [rawEq11Rhs, hak, hai, hck, hci, hsinc, ceTwoUser_los]
    simp [sys, ceTwoUser]; norm_num
  linarith

/-- Counterexample showing `rawEq24Rhs` fails (`ξ_i` typo instead of `ξ_k`):
`0 ≠ 1 = rawEq24Rhs`. -/
theorem exists_valid_raw_eq24_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (i k : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ i ≠ k ∧
      (∫ ω₀, ‖directChannel sys ω₀ k m‖ ^ 2 * ‖risChannelElem sys θ ω₀ i m‖ ^ 2
        ∂baseMeasure sys) ≠ rawEq24Rhs sys θ i m := by
  let ξ : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 0 else 1
  let sys := ceTwoUser 1 0 0 0 ξ
  have hv : sys.Valid := ceTwoUser_valid le_rfl le_rfl le_rfl fun j ↦ by
    dsimp [ξ]; split_ifs <;> linarith
  refine ⟨sys, 0, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, hv, by decide, ?_⟩
  have hlhs : (∫ ω₀, ‖directChannel sys ω₀ ⟨0, by decide⟩ ⟨0, by decide⟩‖ ^ 2 *
      ‖risChannelElem sys 0 ω₀ ⟨1, by decide⟩ ⟨0, by decide⟩‖ ^ 2 ∂baseMeasure sys) = 0 := by
    have hξ0 : sys.ξ ⟨0, by decide⟩ = 0 := by simp [sys, ceTwoUser, ξ]
    simp [directChannel_apply, hξ0]
  have hrhs : rawEq24Rhs sys 0 ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by
    rw [rawEq24Rhs, integral_norm_sq_risChannelElem sys hv]
    simp [sys, ceTwoUser, ξ, channelScale_def]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample showing `rawZ1Rhs` fails (`N = 1`, `ρ = 1`, `ε = 1`, `k_r = 0`, `ξ = 0`):
true `compiled eq. (31)` equals `20`, whereas `rawZ1Rhs` evaluates to `19`. -/
theorem exists_valid_raw_z1_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ k ≠ i ∧
      (∫ ω₀, (‖risComp1 sys θ ω₀ k m‖ ^ 2 + ‖risComp2 sys θ ω₀ k m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ k m‖ ^ 2 + ‖risComp4 sys θ ω₀ k m‖ ^ 2) *
        (‖risComp1 sys θ ω₀ i m‖ ^ 2 + ‖risComp2 sys θ ω₀ i m‖ ^ 2 +
          ‖risComp3 sys θ ω₀ i m‖ ^ 2 + ‖risComp4 sys θ ω₀ i m‖ ^ 2) ∂baseMeasure sys) ≠
        rawZ1Rhs sys θ k i := by
  let sys := ceTwoUser 1 1 1 0 0
  have hv : sys.Valid := ceTwoUser_valid zero_le_one zero_le_one le_rfl fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, hv, by decide, ?_⟩
  rw [integral_sum_sq_risComp_eq sys hv 0 (by decide) ⟨0, by decide⟩,
    phaseNoiseCrossFourthMoment_of_kr_zero sys rfl, rawZ1Rhs,
    ceTwoUser_coeff_kr0, ceTwoUser_coeff_kr0, ceTwoUser_los]
  simp [sys, ceTwoUser]; norm_num

/-- Counterexample showing `rawZ2Rhs` fails when `k_r > 0` (`N = 2`, `ρ = 1`, `ε = 1`,
`k_r = 1`): true `compiled eq. (33)` equals `2`, whereas `rawZ2Rhs` evaluates to `1`. -/
theorem exists_valid_raw_z2_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ 0 < sys.k_r ∧ k ≠ i ∧
      (∫ ω₀, (risComp1 sys θ ω₀ k m * star (risComp3 sys θ ω₀ k m)).re *
        (risComp1 sys θ ω₀ i m * star (risComp3 sys θ ω₀ i m)).re ∂baseMeasure sys) ≠
        rawZ2Rhs sys θ k i := by
  let sys := ceTwoUser 2 1 1 1 0
  have hv : sys.Valid := ceTwoUser_valid zero_le_one zero_le_one zero_le_one fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, hv,
    by simp [sys, ceTwoUser], by decide, ?_⟩
  rw [integral_re_risComp13_mul_eq sys hv, rawZ2Rhs, ceTwoUser_crossCoeff_kr1]
  have hsinc : Real.sinc (sys.k_r * Real.pi) = 0 := by
    simp [sys, ceTwoUser, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
  rw [hsinc]; simp [sys, ceTwoUser]; norm_num

/-- Counterexample showing `rawEq14Rhs` fails for `i ≠ k` even with `ν > 0` and positive
channel scales (`M = N = 1`, `ρ = ε = ξ = 0`, `ν = μ = 1`):
`E[|g_{i_m}|^2 |g_{k_m}|^2] = 2 ≠ 6 = rawEq14Rhs`. -/
theorem exists_valid_raw_eq14_ne_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (i k : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ 0 < sys.ν ∧ 0 < channelScale sys k ∧ 0 < channelScale sys i ∧ i ≠ k ∧
      (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) ≠ rawEq14Rhs sys θ k i := by
  let sys := ceTwoUser 1 0 0 0 0
  have hv : sys.Valid := ceTwoUser_valid le_rfl le_rfl le_rfl fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, hv,
    by simp [sys, ceTwoUser],
    by rw [channelScale_def]; simp [sys, ceTwoUser],
    by rw [channelScale_def]; simp [sys, ceTwoUser],
    by decide, ?_⟩
  rw [integral_norm_sq_mul_combinedChannelVec_eq sys hv 0 ⟨1, by decide⟩ ⟨0, by decide⟩]
  simp [rawEq14Rhs, sys, ceTwoUser, channelScale_def]

/-- Counterexample showing `rawEq14Rhs` fails when `k_r > 0` and `0 < channelScale` (`M = N = 1`,
`ρ = ε = ν = μ = 1`, `k_r = 1`, `ξ = 0`, `i ≠ k`):
`E[|g_{i_m}|^2 |g_{k_m}|^2] = 7 / 4 < rawEq14Rhs`. -/
theorem exists_valid_raw_eq14_kr_pos_counterexample :
    ∃ (sys : SystemParams) (θ : Fin sys.N → ℝ) (i k : Fin sys.K) (m : Fin sys.M),
      sys.Valid ∧ 0 < channelScale sys k ∧ 0 < channelScale sys i ∧ 0 < sys.k_r ∧ i ≠ k ∧
      (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) ≠ rawEq14Rhs sys θ k i := by
  let sys := ceTwoUser 1 1 1 1 0
  have hv : sys.Valid := ceTwoUser_valid zero_le_one zero_le_one zero_le_one fun _ ↦ le_rfl
  refine ⟨sys, 0, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, hv,
    by rw [channelScale_def]; simp [sys, ceTwoUser],
    by rw [channelScale_def]; simp [sys, ceTwoUser],
    by simp [sys, ceTwoUser], by decide, ?_⟩
  rw [integral_norm_sq_mul_combinedChannelVec_eq sys hv 0 ⟨1, by decide⟩ ⟨0, by decide⟩]
  have hne : (⟨0, by decide⟩ : Fin sys.K) ≠ ⟨1, by decide⟩ := by decide
  have hu : (Finset.univ : Finset (Fin sys.N)) = {⟨0, by simp [sys, ceTwoUser]⟩} := by decide
  have hp4 : phaseNoiseCrossFourthMoment sys ⟨1, by decide⟩ ⟨0, by decide⟩ 0 = 1 := by
    rw [phaseNoiseCrossFourthMoment_def]
    have hnorm : ∀ (t : Fin sys.N → ℝ) (j : Fin sys.K),
        ‖risAngleProj sys j (noisyRisPhaseMatrix 0 t)‖ ^ 2 = 1 := fun t j ↦ by
      rw [risAngleProj_noisyRisPhaseMatrix, hu, Finset.sum_singleton]
      simp [Complex.norm_exp_ofReal_mul_I]
    simp_rw [hnorm]
    simp
  have hsinc_pi : Real.sinc (sys.k_r * Real.pi) = 0 := by
    simp [sys, ceTwoUser, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
  have hsinc_1 : Real.sinc sys.k_r ^ 2 ≤ 1 := by
    rw [show sys.k_r = 1 from rfl, Real.sinc_of_ne_zero one_ne_zero, div_one, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one 1)
  have hak : channelScale sys ⟨1, by decide⟩ = 1 / 4 := by
    rw [channelScale_def]; simp [sys, ceTwoUser]; norm_num
  have hai : channelScale sys ⟨0, by decide⟩ = 1 / 4 := by
    rw [channelScale_def]; simp [sys, ceTwoUser]; norm_num
  have hck : phaseNoiseCoeff sys ⟨1, by decide⟩ 0 = 1 := by
    simpa using ceTwoUser_coeff_kr1 (N := 1) (ρ := 1) (ε := 1) (ξ := 0) ⟨1, by decide⟩
  have hci : phaseNoiseCoeff sys ⟨0, by decide⟩ 0 = 1 := by
    simpa using ceTwoUser_coeff_kr1 (N := 1) (ρ := 1) (ε := 1) (ξ := 0) ⟨0, by decide⟩
  have hcc : phaseNoiseCrossCoeff sys ⟨1, by decide⟩ ⟨0, by decide⟩ 0 = 1 := by
    have h := ceTwoUser_crossCoeff_kr1 (N := 1) (ρ := 1) (ε := 1) (ξ := 0)
      ⟨1, by decide⟩ ⟨0, by decide⟩
    norm_num at h; exact h
  have hlos : ‖losUserInnerProd sys ⟨1, by decide⟩ ⟨0, by decide⟩‖ ^ 2 = 1 := by
    rw [ceTwoUser_los]; norm_num
  have hlhs_eq :
      (if (⟨0, by decide⟩ : Fin sys.K) = ⟨1, by decide⟩ then
        channelScale sys ⟨1, by decide⟩ ^ 2 *
          (sys.ρ ^ 2 * sys.ε ⟨1, by decide⟩ ^ 2 * phaseNoiseFourthMoment sys ⟨1, by decide⟩ 0 +
            4 * sys.ρ * sys.ε ⟨1, by decide⟩ * phaseNoiseCoeff sys ⟨1, by decide⟩ 0 *
              ((sys.N : ℝ) * (sys.ρ + sys.ε ⟨1, by decide⟩ + 1) + 2) +
            2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε ⟨1, by decide⟩ + 1) ^ 2 +
            2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε ⟨1, by decide⟩ + 1)) +
        4 * sys.ξ ⟨1, by decide⟩ * channelScale sys ⟨1, by decide⟩ *
          (sys.ρ * sys.ε ⟨1, by decide⟩ * phaseNoiseCoeff sys ⟨1, by decide⟩ 0 +
            sys.ρ * sys.N + sys.ε ⟨1, by decide⟩ * sys.N + sys.N) +
        2 * sys.ξ ⟨1, by decide⟩ ^ 2
      else
        sys.ξ ⟨0, by decide⟩ * sys.ξ ⟨1, by decide⟩ +
          sys.ξ ⟨0, by decide⟩ * channelScale sys ⟨1, by decide⟩ *
            (sys.ρ * sys.ε ⟨1, by decide⟩ * phaseNoiseCoeff sys ⟨1, by decide⟩ 0 +
              sys.ρ * sys.N + sys.ε ⟨1, by decide⟩ * sys.N + sys.N) +
          sys.ξ ⟨1, by decide⟩ * channelScale sys ⟨0, by decide⟩ *
            (sys.ρ * sys.ε ⟨0, by decide⟩ * phaseNoiseCoeff sys ⟨0, by decide⟩ 0 +
              sys.ρ * sys.N + sys.ε ⟨0, by decide⟩ * sys.N + sys.N) +
          channelScale sys ⟨1, by decide⟩ * channelScale sys ⟨0, by decide⟩ *
            (sys.ρ ^ 2 * sys.ε ⟨1, by decide⟩ * sys.ε ⟨0, by decide⟩ *
                phaseNoiseCrossFourthMoment sys ⟨1, by decide⟩ ⟨0, by decide⟩ 0 +
              2 * sys.ρ * sys.ε ⟨1, by decide⟩ * sys.ε ⟨0, by decide⟩ *
                phaseNoiseCrossCoeff sys ⟨1, by decide⟩ ⟨0, by decide⟩ 0 +
              sys.ρ * sys.ε ⟨1, by decide⟩ * phaseNoiseCoeff sys ⟨1, by decide⟩ 0 *
                (sys.ρ * sys.N + sys.ε ⟨0, by decide⟩ * sys.N + sys.N + 2) +
              sys.ρ * sys.ε ⟨0, by decide⟩ * phaseNoiseCoeff sys ⟨0, by decide⟩ 0 *
                (sys.ρ * sys.N + sys.ε ⟨1, by decide⟩ * sys.N + sys.N + 2) +
              (sys.N : ℝ) ^ 2 * (sys.ρ ^ 2 + sys.ρ * (sys.ε ⟨1, by decide⟩ +
                sys.ε ⟨0, by decide⟩ + 2) + (sys.ε ⟨1, by decide⟩ + 1) *
                (sys.ε ⟨0, by decide⟩ + 1)) +
              sys.N * (2 * sys.ρ + sys.ε ⟨1, by decide⟩ + sys.ε ⟨0, by decide⟩ + 1) +
              sys.ε ⟨1, by decide⟩ * sys.ε ⟨0, by decide⟩ *
                ‖losUserInnerProd sys ⟨1, by decide⟩ ⟨0, by decide⟩‖ ^ 2)) = 7 / 4 := by
    simp only [hne, ↓reduceIte]
    rw [hak, hai, hck, hci, hp4, hcc, hlos]
    have hN : (sys.N : ℝ) = 1 := by simp [sys, ceTwoUser]
    have hρ : sys.ρ = 1 := rfl
    have hε0 : sys.ε ⟨0, by decide⟩ = 1 := rfl
    have hε1 : sys.ε ⟨1, by decide⟩ = 1 := rfl
    have hξ0 : sys.ξ ⟨0, by decide⟩ = 0 := rfl
    have hξ1 : sys.ξ ⟨1, by decide⟩ = 0 := rfl
    rw [hN, hρ, hε0, hε1, hξ0, hξ1]
    norm_num
  have hrhs_ge : 33 / 8 ≤ rawEq14Rhs sys 0 ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    dsimp only [rawEq14Rhs]
    rw [hak, hai, hck, hci, hsinc_pi]
    have hN : (sys.N : ℝ) = 1 := by simp [sys, ceTwoUser]
    have hρ : sys.ρ = 1 := rfl
    have hε0 : sys.ε ⟨0, by decide⟩ = 1 := rfl
    have hε1 : sys.ε ⟨1, by decide⟩ = 1 := rfl
    have hξ0 : sys.ξ ⟨0, by decide⟩ = 0 := rfl
    have hξ1 : sys.ξ ⟨1, by decide⟩ = 0 := rfl
    rw [hN, hρ, hε0, hε1, hξ0, hξ1]
    linarith [hsinc_1]
  linarith

end

end Papers.arxiv_2110_06439
