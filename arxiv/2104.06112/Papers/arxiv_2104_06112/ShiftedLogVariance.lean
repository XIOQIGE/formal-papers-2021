module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.BenchmarkGenerators
public import Papers.arxiv_2104_06112.CauchyKL
public import Papers.arxiv_2104_06112.Defs
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration

/-!
# General Taylor-Variance Theorem and Shifted-Logarithm Asymptotic Variance

This module establishes the general delta-method asymptotic variance theorem for quasi-arithmetic
mean estimators `quasiArithEstimator` (`Y_n`) of the Cauchy distribution from a uniform
fourth-moment bound, and verifies Eq. (4.5) (`\label{main-var-ass}`) unconditionally for the
shifted logarithm benchmark family `shiftedLogGen γ` (`γ ∈ closedUHP`) of `arXiv:2104.06112v2`
under standard Lean axioms:

* Proves eventual `L²` integrability `eventually_memLp_of_uniform_fourth_moment` and the general
  asymptotic variance limit `tendsto_mul_complexVariance_of_uniform_fourth_moment` using
  holomorphic second-order `dslope` bounds on `genInv` together with fourth- and sixth-moment
  concentration of centered sample generator means under `HasExpMoment`.
* Proves `integrable_norm_sq_shiftedLogGen`,
  `eventually_memLp_quasiArithEstimator_shiftedLogGen`, and
  `tendsto_mul_complexVariance_shiftedLogGen` via multiplicative `L⁴` moment control of
  `Y_n + γ = exp(n⁻¹ ∑ uhpLog(X_j + γ))`.

## Main declarations

* `Papers.«arxiv-2104.06112».eventually_memLp_of_uniform_fourth_moment`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_of_uniform_fourth_moment`
* `Papers.«arxiv-2104.06112».integrable_norm_sq_shiftedLogGen`
* `Papers.«arxiv-2104.06112».eventually_memLp_quasiArithEstimator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_shiftedLogGen`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 386–395, Eq. (4.5) `\label{main-var-ass}`):
  general delta-method variance reduction and verification for `shiftedLogGen γ`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### Section 1: General Taylor-variance theorem from uniform fourth moments -/

private theorem measurable_genInv_of_generator {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : Measurable (genInv U f) := by
  classical
  intro B hB
  refine (hf.continuousOn_genInv.measurable_piecewise (g := fun _ ↦ (0 : ℂ))
    continuousOn_const hf.isOpen_image.measurableSet hB).congr (Set.ext fun w ↦ ?_)
  by_cases hw : w ∈ f '' U <;> simp [Set.piecewise, hw, genInv_of_not_mem_image]

private theorem aemeasurable_sampleGenMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} {θ : ℍ} (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω)) P := by
  simp_rw [sampleGenMean_apply]
  exact (Finset.univ.aemeasurable_fun_sum fun j _ ↦
    hf.measurable_ofReal.comp_aemeasurable (hLaw j.1).aemeasurable).const_mul (n : ℂ)⁻¹

private theorem aestronglyMeasurable_quasiArithEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} {θ : ℍ} (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) (n : ℕ) :
    AEStronglyMeasurable (quasiArithEstimator U f X n) P := by
  have hEq : quasiArithEstimator U f X n =
      fun ω ↦ genInv U f (sampleGenMean f (fun j : Fin n ↦ X j ω)) := by
    ext ω; rw [quasiArithEstimator_apply, sampleGenMean_apply]
  rw [hEq]
  exact ((measurable_genInv_of_generator hf).comp_aemeasurable
    (aemeasurable_sampleGenMean hf hLaw n)).aestronglyMeasurable

/-- Expresses the fourth power of the extended norm on `ℂ` via `ENNReal.ofReal`. -/
theorem enorm_pow_four_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 4 = ENNReal.ofReal (‖z‖ ^ 4) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z) 4]
  congr 1; change (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

/-- Shifts a fourth-moment `lintegral` bound from center `c` to center `d` on a probability
space. -/
theorem lintegral_enorm_sub_pow_four_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} (c d : ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbnd : ∫⁻ ω, ‖Z ω - c‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C₀) :
    ∫⁻ ω, ‖Z ω - d‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (8 * (C₀ + ‖c - d‖ ^ 4) + 1) := by
  have hpt : ∀ ω : Ω, ‖Z ω - d‖ₑ ^ 4 ≤
      ENNReal.ofReal 8 * (‖Z ω - c‖ₑ ^ 4 + ENNReal.ofReal (‖c - d‖ ^ 4)) := fun ω ↦ by
    have htri : ‖Z ω - d‖ ≤ ‖Z ω - c‖ + ‖c - d‖ := by
      rw [show Z ω - d = (Z ω - c) + (c - d) by ring]; exact norm_add_le _ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖Z ω - c‖ + ‖c - d‖) ^ 2 ≤ 2 * (‖Z ω - c‖ ^ 2 + ‖c - d‖ ^ 2) := by
      nlinarith [sq_nonneg (‖Z ω - c‖ - ‖c - d‖)]
    have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
    have h4 : (2 * (‖Z ω - c‖ ^ 2 + ‖c - d‖ ^ 2)) ^ 2 ≤ 8 * (‖Z ω - c‖ ^ 4 + ‖c - d‖ ^ 4) := by
      nlinarith [sq_nonneg (‖Z ω - c‖ ^ 2 - ‖c - d‖ ^ 2)]
    rw [enorm_pow_four_eq_ofReal, enorm_pow_four_eq_ofReal,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((show ‖Z ω - d‖ ^ 4 = (‖Z ω - d‖ ^ 2) ^ 2 by ring).le.trans (h3.trans h4))
  calc
    ∫⁻ ω, ‖Z ω - d‖ₑ ^ 4 ∂P
      ≤ ENNReal.ofReal 8 * ((∫⁻ ω, ‖Z ω - c‖ₑ ^ 4 ∂P) + ENNReal.ofReal (‖c - d‖ ^ 4)) :=
        (lintegral_mono hpt).trans_eq (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one])
    _ ≤ ENNReal.ofReal 8 * (ENNReal.ofReal C₀ + ENNReal.ofReal (‖c - d‖ ^ 4)) :=
        mul_le_mul_right (add_le_add_left hbnd _) _
    _ ≤ ENNReal.ofReal (8 * (C₀ + ‖c - d‖ ^ 4) + 1) := by
        rw [← ENNReal.ofReal_add hC₀ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem memLp_of_lintegral_enorm_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : AEStronglyMeasurable Z P)
    {C : ℝ} (hC : 0 ≤ C) (hbnd : ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C) :
    MemLp Z 4 P ∧ Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P ∧ ∫ ω, ‖Z ω‖ ^ 4 ∂P ≤ C := by
  have hen : ∀ ω : Ω, ‖‖Z ω‖ ^ 4‖ₑ = ‖Z ω‖ₑ ^ 4 := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (by positivity), enorm_pow_four_eq_ofReal]
  have hfin : HasFiniteIntegral (fun ω ↦ ‖Z ω‖ ^ 4) P := by
    rw [HasFiniteIntegral]; simp_rw [hen]; exact hbnd.trans_lt ENNReal.ofReal_lt_top
  have hint4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) P := ⟨hZ.norm.pow 4, hfin⟩
  have hmem4 : MemLp Z 4 P :=
    (MeasureTheory.integrable_norm_rpow_iff hZ (by norm_num) ENNReal.ofNat_ne_top).mp
      (by simpa using hint4)
  have hle : ∫ ω, ‖Z ω‖ ^ 4 ∂P ≤ C := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hint4.aestronglyMeasurable]
    simp_rw [← enorm_pow_four_eq_ofReal]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd).trans_eq (ENNReal.toReal_ofReal hC)
  exact ⟨hmem4, hint4, hle⟩

/-- Eventual `L²` integrability of `quasiArithEstimator U f X n` from a uniform fourth-moment
bound around `θ`. -/
theorem eventually_memLp_of_uniform_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P)
    (hfour : ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C) :
    ∀ᶠ n : ℕ in atTop, MemLp (quasiArithEstimator U f X n) 2 P := by
  rcases hfour with ⟨C, hC, hev⟩
  filter_upwards [hev] with n hn
  have hmeas : AEStronglyMeasurable (fun ω ↦ quasiArithEstimator U f X n ω - (θ : ℂ)) P :=
    (aestronglyMeasurable_quasiArithEstimator hf hLaw n).sub
      (aestronglyMeasurable_const (b := (θ : ℂ)))
  have hmem2 : MemLp (fun ω ↦ quasiArithEstimator U f X n ω - (θ : ℂ)) 2 P :=
    (memLp_of_lintegral_enorm_pow_four_le hmeas hC.le hn).1.mono_exponent (by norm_num)
  rw [show quasiArithEstimator U f X n =
    fun ω ↦ (quasiArithEstimator U f X n ω - (θ : ℂ)) + (θ : ℂ) by ext ω; ring]
  exact hmem2.add (memLp_const (θ : ℂ))

private theorem complexVariance_eq_integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    complexVariance Z P = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P := by
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hre_mem : MemLp (fun ω ↦ (Z ω).re) 2 P := Complex.reCLM.comp_memLp' hZ
  have him_mem : MemLp (fun ω ↦ (Z ω).im) 2 P := Complex.imCLM.comp_memLp' hZ
  have hre_eq : (∫ ω, (Z ω).re ∂P) = (∫ ω, Z ω ∂P).re := Complex.reCLM.integral_comp_comm hZ_int
  have him_eq : (∫ ω, (Z ω).im ∂P) = (∫ ω, Z ω ∂P).im := Complex.imCLM.integral_comp_comm hZ_int
  have hint_re : Integrable (fun ω ↦ ((Z ω).re - (∫ ω', Z ω' ∂P).re) ^ 2) P :=
    (hre_mem.sub (memLp_const _)).integrable_sq
  have hint_im : Integrable (fun ω ↦ ((Z ω).im - (∫ ω', Z ω' ∂P).im) ^ 2) P :=
    (him_mem.sub (memLp_const _)).integrable_sq
  rw [complexVariance_def, ProbabilityTheory.variance_eq_integral hre_mem.aemeasurable,
    ProbabilityTheory.variance_eq_integral him_mem.aemeasurable, hre_eq, him_eq,
    ← integral_add hint_re hint_im]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private theorem complexVariance_le_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    complexVariance Z P ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  have hre_mem : MemLp (fun ω ↦ (Z ω).re) 2 P := Complex.reCLM.comp_memLp' hZ
  have him_mem : MemLp (fun ω ↦ (Z ω).im) 2 P := Complex.imCLM.comp_memLp' hZ
  rw [complexVariance_def]
  refine (add_le_add (ProbabilityTheory.variance_le_expectation_sq hre_mem.aestronglyMeasurable)
    (ProbabilityTheory.variance_le_expectation_sq him_mem.aestronglyMeasurable)).trans_eq ?_
  simp_rw [Pi.pow_apply]; rw [← integral_add hre_mem.integrable_sq him_mem.integrable_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq])

private theorem complexVariance_const_add_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c L : ℂ) {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    complexVariance (fun ω ↦ c + L * Z ω) P = ‖L‖ ^ 2 * complexVariance Z P := by
  have hLZ : MemLp (fun ω ↦ c + L * Z ω) 2 P := (memLp_const c).add (hZ.const_mul L)
  rw [complexVariance_eq_integral_norm_sub_sq hLZ, complexVariance_eq_integral_norm_sub_sq hZ,
    integral_add (integrable_const c) ((hZ.integrable one_le_two).const_mul L),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  symm; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [show c + L * Z ω - (c + L * ∫ ω', Z ω' ∂P) = L * (Z ω - ∫ ω', Z ω' ∂P) by ring,
      norm_mul, mul_pow])

private theorem abs_complexVariance_add_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A R : Ω → ℂ}
    (hA : MemLp A 2 P) (hR : MemLp R 2 P) {η : ℝ} (hη : 0 < η) :
    |complexVariance (fun ω ↦ A ω + R ω) P - complexVariance A P| ≤
      η * complexVariance A P + (1 + η⁻¹) * ∫ ω, ‖R ω‖ ^ 2 ∂P := by
  let A' : Ω → ℂ := fun ω ↦ A ω - ∫ ω', A ω' ∂P
  let R' : Ω → ℂ := fun ω ↦ R ω - ∫ ω', R ω' ∂P
  have hA' : MemLp A' 2 P := hA.sub (memLp_const _)
  have hR' : MemLp R' 2 P := hR.sub (memLp_const _)
  have hAR : MemLp (fun ω ↦ A ω + R ω) 2 P := hA.add hR
  have hvar_sum : complexVariance (fun ω ↦ A ω + R ω) P = ∫ ω, ‖A' ω + R' ω‖ ^ 2 ∂P := by
    rw [complexVariance_eq_integral_norm_sub_sq hAR,
      integral_add (hA.integrable one_le_two) (hR.integrable one_le_two)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [A', R']; ring_nf)
  have hvar_R_le : ∫ ω, ‖R' ω‖ ^ 2 ∂P ≤ ∫ ω, ‖R ω‖ ^ 2 ∂P :=
    (complexVariance_eq_integral_norm_sub_sq hR).symm.trans_le
      (complexVariance_le_integral_norm_sq hR)
  have hint_AR' : Integrable (fun ω ↦ ‖A' ω + R' ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hA'.add hR').aestronglyMeasurable).mp (hA'.add hR')
  have hint_A' : Integrable (fun ω ↦ ‖A' ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hA'.aestronglyMeasurable).mp hA'
  have hint_R' : Integrable (fun ω ↦ ‖R' ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hR'.aestronglyMeasurable).mp hR'
  rw [hvar_sum, complexVariance_eq_integral_norm_sub_sq hA, ← integral_sub hint_AR' hint_A']
  have hyoung : ∀ x y : ℝ, 2 * |x * y| ≤ η * x ^ 2 + η⁻¹ * y ^ 2 := fun x y ↦ by
    rw [abs_mul, ← sq_abs x, ← sq_abs y]
    have h0 : 0 ≤ η * (|x| ^ 2 - 2 * |x| * (η⁻¹ * |y|) + (η⁻¹ * |y|) ^ 2) := by
      convert mul_nonneg hη.le (sq_nonneg (|x| - η⁻¹ * |y|)) using 1; ring
    have heq : η * (|x| ^ 2 - 2 * |x| * (η⁻¹ * |y|) + (η⁻¹ * |y|) ^ 2) =
        η * |x| ^ 2 - 2 * (|x| * |y|) + η⁻¹ * |y| ^ 2 := by field_simp [hη.ne']
    linarith
  have hpt : ∀ ω : Ω, |‖A' ω + R' ω‖ ^ 2 - ‖A' ω‖ ^ 2| ≤
      η * ‖A' ω‖ ^ 2 + (1 + η⁻¹) * ‖R' ω‖ ^ 2 := fun ω ↦ by
    let a := A' ω; let r := R' ω
    have hdiff : ‖a + r‖ ^ 2 - ‖a‖ ^ 2 =
        (r.re ^ 2 + r.im ^ 2) + (2 * (a.re * r.re) + 2 * (a.im * r.im)) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    have h1 := abs_add_le (r.re ^ 2 + r.im ^ 2) (2 * (a.re * r.re) + 2 * (a.im * r.im))
    have h1_nn : |r.re ^ 2 + r.im ^ 2| = r.re ^ 2 + r.im ^ 2 := abs_of_nonneg (by positivity)
    have h2 := abs_add_le (2 * (a.re * r.re)) (2 * (a.im * r.im))
    have h2a : |2 * (a.re * r.re)| = 2 * |a.re * r.re| := by rw [abs_mul, abs_of_pos two_pos]
    have h2b : |2 * (a.im * r.im)| = 2 * |a.im * r.im| := by rw [abs_mul, abs_of_pos two_pos]
    have hna : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnr : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change |‖a + r‖ ^ 2 - ‖a‖ ^ 2| ≤ η * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖r‖ ^ 2
    rw [hdiff, hna, hnr]
    linarith [h1, h1_nn, h2, h2a, h2b, hyoung a.re r.re, hyoung a.im r.im]
  calc
    |∫ ω, (‖A' ω + R' ω‖ ^ 2 - ‖A' ω‖ ^ 2) ∂P|
      ≤ η * (∫ ω, ‖A' ω‖ ^ 2 ∂P) + (1 + η⁻¹) * (∫ ω, ‖R' ω‖ ^ 2 ∂P) := by
        refine abs_integral_le_integral_abs.trans
          ((integral_mono (hint_AR'.sub hint_A').abs
            ((hint_A'.const_mul η).add (hint_R'.const_mul (1 + η⁻¹))) hpt).trans_eq ?_)
        simp only [Pi.add_apply]
        rw [integral_add (hint_A'.const_mul η) (hint_R'.const_mul (1 + η⁻¹)),
          integral_const_mul, integral_const_mul]
    _ ≤ η * (∫ ω, ‖A' ω‖ ^ 2 ∂P) + (1 + η⁻¹) * ∫ ω, ‖R ω‖ ^ 2 ∂P :=
        add_le_add_right (mul_le_mul_of_nonneg_left hvar_R_le (by positivity)) _

private theorem mul_complexVariance_sampleGenMean_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ}
    (hf2 : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 (cauchyUHP θ))
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * complexVariance (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω)) P =
      complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcomp_var : ∀ L : ℂ →L[ℝ] ℝ,
      (n : ℝ) * ProbabilityTheory.variance
        (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, L (f (X j ω : ℂ))) P =
      ProbabilityTheory.variance (fun x : ℝ ↦ L (f (x : ℂ))) (cauchyUHP θ) := fun L ↦ by
    let g : ℝ → ℝ := fun x ↦ L (f (x : ℂ))
    have hg_meas : Measurable g := L.continuous.measurable.comp hf.measurable_ofReal
    let Y : Fin n → Ω → ℝ := fun j ω ↦ g (X j.1 ω)
    have hY_indep : iIndepFun Y P :=
      ProbabilityTheory.Kernel.iIndepFun.comp (hIndep.precomp Fin.val_injective)
        (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hY_mem : ∀ j : Fin n, MemLp (Y j) 2 P :=
      fun j ↦ (hLaw j.1).memLp_fun_comp (L.comp_memLp' hf2)
    rw [ProbabilityTheory.variance_const_mul]
    change (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 *
      ProbabilityTheory.variance (fun ω ↦ ∑ j : Fin n, Y j ω) P) = _
    rw [show (fun ω ↦ ∑ j : Fin n, Y j ω) = ∑ j ∈ Finset.univ, Y j by ext ω; simp,
      ProbabilityTheory.IndepFun.variance_sum (fun j _ ↦ hY_mem j)
        (fun _ _ _ _ hij ↦ hY_indep.indepFun hij)]
    have hterm : ∀ j : Fin n, ProbabilityTheory.variance (Y j) P =
        ProbabilityTheory.variance g (cauchyUHP θ) := fun j ↦ by
      dsimp [Y]
      rw [← (hLaw j.1).map_eq,
        ProbabilityTheory.variance_map hg_meas.aemeasurable (hLaw j.1).aemeasurable]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [g]; field_simp [hn_pos.ne']
  have hre : (fun ω ↦ (sampleGenMean f (fun j : Fin n ↦ X j ω)).re) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Complex.reCLM (f (X j ω : ℂ)) := by
    ext ω; simp [sampleGenMean_apply, Complex.re_sum]
  have him : (fun ω ↦ (sampleGenMean f (fun j : Fin n ↦ X j ω)).im) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Complex.imCLM (f (X j ω : ℂ)) := by
    ext ω; simp [sampleGenMean_apply, Complex.im_sum]
  rw [complexVariance_def, complexVariance_def, hre, him, mul_add,
    hcomp_var Complex.reCLM, hcomp_var Complex.imCLM]; rfl

private theorem memLp_real_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 6 P) (k : ℕ) (hk6 : k ≤ 6) :
    Integrable (fun ω ↦ Z ω ^ k) P ∧ Integrable (fun ω ↦ |Z ω| ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hmemk : MemLp Z k P := hZ.mono_exponent (by exact_mod_cast hk6)
    have hint_abs : Integrable (fun ω ↦ |Z ω| ^ k) P := by
      simpa [Real.norm_eq_abs] using
        hmemk.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top k)
    exact ⟨hint_abs.mono' (hZ.aestronglyMeasurable.pow k)
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_pow]), hint_abs⟩

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    obtain ⟨hsum_int, hsum_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have hi_int := hf i (Finset.mem_cons_self i s)
    simp_rw [Finset.sum_cons]
    exact ⟨hi_int.add hsum_int, by rw [integral_add hi_int hsum_int, hsum_eq]⟩

private theorem integral_sum_pow_bounds_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hIndep : iIndepFun V P) (hMem6 : ∀ k : ℕ, MemLp (V k) 6 P)
    (hZero : ∀ k : ℕ, ∫ ω, V k ω ∂P = 0) {B : ℝ} (hB1 : 1 ≤ B)
    (hB_all : ∀ k : ℕ, ∫ ω, V k ω ^ 2 ∂P ≤ B ∧ ∫ ω, |V k ω| ^ 3 ∂P ≤ B ∧
      ∫ ω, V k ω ^ 4 ∂P ≤ B ∧ ∫ ω, V k ω ^ 6 ∂P ≤ B) (n : ℕ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n, V k ω) 6 P ∧
      ∫ ω, (∑ k ∈ Finset.range n, V k ω) ∂P = 0 ∧
      ∫ ω, (∑ k ∈ Finset.range n, V k ω) ^ 2 ∂P ≤ B * (n : ℝ) ∧
      ∫ ω, (∑ k ∈ Finset.range n, V k ω) ^ 4 ∂P ≤ 3 * B ^ 2 * (n : ℝ) ^ 2 ∧
      ∫ ω, (∑ k ∈ Finset.range n, V k ω) ^ 6 ∂P ≤ 35 * B ^ 3 * (n : ℝ) ^ 3 := by
  induction n with
  | zero =>
    refine ⟨memLp_const (0 : ℝ), by simp, by simp, ?_, ?_⟩ <;> simp
  | succ n ih =>
    rcases ih with ⟨hS_mem6, hS_zero, hS2, hS4, hS6⟩
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, V k ω
    have hS_zero' : ∫ ω, S ω ∂P = 0 := hS_zero
    have hS2' : ∫ ω, S ω ^ 2 ∂P ≤ B * (n : ℝ) := hS2
    have hS4' : ∫ ω, S ω ^ 4 ∂P ≤ 3 * B ^ 2 * (n : ℝ) ^ 2 := hS4
    have hS6' : ∫ ω, S ω ^ 6 ∂P ≤ 35 * B ^ 3 * (n : ℝ) ^ 3 := hS6
    have hV_mem6 := hMem6 n
    simp_rw [Finset.sum_range_succ]
    have hS_indep_V : S ⟂ᵢ[P] V n := by
      have h := hIndep.indepFun_finsetSum_of_notMem₀ (fun k ↦ (hMem6 k).aemeasurable)
        (s := Finset.range n) (i := n) (by simp)
      rwa [show S = ∑ k ∈ Finset.range n, V k by ext ω; simp [S]]
    have hbinom_int : ∀ m : ℕ, m ≤ 6 →
        (∫ ω, (S ω + V n ω) ^ m ∂P) =
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * ((∫ ω, S ω ^ k ∂P) * ∫ ω, V n ω ^ (m - k) ∂P) := fun m hm ↦ by
      have hterm : ∀ k ∈ Finset.range (m + 1),
          Integrable (fun ω ↦ S ω ^ k * V n ω ^ (m - k) * (m.choose k : ℝ)) P ∧
          (∫ ω, S ω ^ k * V n ω ^ (m - k) * (m.choose k : ℝ) ∂P) =
            (m.choose k : ℝ) * ((∫ ω, S ω ^ k ∂P) * ∫ ω, V n ω ^ (m - k) ∂P) := fun k hk ↦ by
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hSk : Integrable (fun ω ↦ S ω ^ k) P := (memLp_real_pow hS_mem6 k (hk_le.trans hm)).1
        have hVk : Integrable (fun ω ↦ V n ω ^ (m - k)) P :=
          (memLp_real_pow hV_mem6 (m - k) (by omega)).1
        have hind : (fun ω ↦ S ω ^ k) ⟂ᵢ[P] (fun ω ↦ V n ω ^ (m - k)) :=
          hS_indep_V.comp (continuous_pow k).measurable (continuous_pow (m - k)).measurable
        have heq_prod := hind.integral_fun_mul_eq_mul_integral
          hSk.aestronglyMeasurable hVk.aestronglyMeasurable
        refine ⟨(hind.integrable_mul hSk hVk).mul_const _, ?_⟩
        rw [integral_mul_const, heq_prod, mul_comm]
      rw [show (fun ω ↦ (S ω + V n ω) ^ m) = fun ω ↦
          ∑ k ∈ Finset.range (m + 1), S ω ^ k * V n ω ^ (m - k) * (m.choose k : ℝ) from
          funext fun ω ↦ add_pow (S ω) (V n ω) m,
        (integral_finset_sum_real _ fun k hk ↦ (hterm k hk).1).2]
      exact Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2
    have h0_pow : (∫ _ω : Ω, (1 : ℝ) ∂P) = 1 := by simp
    rcases hB_all n with ⟨hVB2, hVB3, hVB4, hVB6⟩
    change MemLp (fun ω ↦ S ω + V n ω) 6 P ∧ ∫ ω, (S ω + V n ω) ∂P = 0 ∧
      ∫ ω, (S ω + V n ω) ^ 2 ∂P ≤ B * ((n + 1 : ℕ) : ℝ) ∧
      ∫ ω, (S ω + V n ω) ^ 4 ∂P ≤ 3 * B ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (S ω + V n ω) ^ 6 ∂P ≤ 35 * B ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3
    refine ⟨hS_mem6.add hV_mem6, ?_, ?_, ?_, ?_⟩
    · have hS1 : Integrable S P := by
        simpa [pow_one] using (memLp_real_pow hS_mem6 1 (by omega)).1
      have hV1 : Integrable (V n) P := by
        simpa [pow_one] using (memLp_real_pow hV_mem6 1 (by omega)).1
      rw [integral_add hS1 hV1, hS_zero', hZero n, add_zero]
    · rw [hbinom_int 2 (by omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.choose, pow_zero, pow_one, h0_pow, hS_zero', hZero n]
      linarith
    · rw [hbinom_int 4 (by omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.choose, pow_zero, pow_one, h0_pow, hS_zero', hZero n]
      have hprod22 := mul_le_mul hS2' hVB2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      nlinarith
    · rw [hbinom_int 6 le_rfl]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.choose, pow_zero, pow_one, h0_pow, hS_zero', hZero n]
      have hS4_int : Integrable (fun ω ↦ S ω ^ 4) P := (memLp_real_pow hS_mem6 4 (by omega)).1
      have hS2_int : Integrable (fun ω ↦ S ω ^ 2) P := (memLp_real_pow hS_mem6 2 (by omega)).1
      have hS3_abs_int : Integrable (fun ω ↦ |S ω| ^ 3) P :=
        (memLp_real_pow hS_mem6 3 (by omega)).2
      have hS3_abs_le : |∫ ω, S ω ^ 3 ∂P| ≤ 2 * B ^ 2 * (n : ℝ) ^ 2 := by
        have hpt : ∀ ω : Ω, |S ω| ^ 3 ≤ (S ω ^ 4 + S ω ^ 2) / 2 := fun ω ↦ by
          have h4 : |S ω| ^ 4 = S ω ^ 4 := by
            calc |S ω| ^ 4 = (|S ω| ^ 2) ^ 2 := by ring
              _ = S ω ^ 4 := by rw [sq_abs]; ring
          nlinarith [sq_abs (S ω), mul_nonneg (sq_nonneg |S ω|) (sq_nonneg (|S ω| - 1))]
        calc
          |∫ ω, S ω ^ 3 ∂P| ≤ ((∫ ω, S ω ^ 4 ∂P) + ∫ ω, S ω ^ 2 ∂P) / 2 := by
            refine abs_integral_le_integral_abs.trans ?_
            simp_rw [abs_pow]
            refine (integral_mono hS3_abs_int ((hS4_int.add hS2_int).div_const 2) hpt).trans_eq ?_
            rw [integral_div]; simp only [Pi.add_apply]; rw [integral_add hS4_int hS2_int]
          _ ≤ (3 * B ^ 2 * (n : ℝ) ^ 2 + B * (n : ℝ)) / 2 :=
              div_le_div_of_nonneg_right (add_le_add hS4' hS2') (by norm_num)
          _ ≤ 2 * B ^ 2 * (n : ℝ) ^ 2 := by
              rcases Nat.eq_zero_or_pos n with rfl | hn_pos
              · simp
              · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
                have hBn : B * (n : ℝ) ≤ B ^ 2 * (n : ℝ) ^ 2 := by
                  have h1 : 1 ≤ B * (n : ℝ) := by nlinarith
                  nlinarith
                linarith
      have hV3_abs_le : |∫ ω, V n ω ^ 3 ∂P| ≤ B :=
        abs_integral_le_integral_abs.trans (by simp_rw [abs_pow]; exact hVB3)
      have hprod33 : (∫ ω, S ω ^ 3 ∂P) * (∫ ω, V n ω ^ 3 ∂P) ≤ 2 * B ^ 3 * (n : ℝ) ^ 2 := by
        have habs := mul_le_mul hS3_abs_le hV3_abs_le (abs_nonneg _) (by positivity)
        rw [← abs_mul] at habs
        exact (le_abs_self _).trans (habs.trans_eq (by ring))
      have hprod42 : (∫ ω, S ω ^ 4 ∂P) * (∫ ω, V n ω ^ 2 ∂P) ≤ 3 * B ^ 3 * (n : ℝ) ^ 2 :=
        (mul_le_mul hS4' hVB2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq
          (by ring)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
      have hB13 : B ≤ B ^ 3 := by nlinarith [sq_nonneg B]
      have hprod24 : (∫ ω, S ω ^ 2 ∂P) * (∫ ω, V n ω ^ 4 ∂P) ≤ B ^ 3 * (n : ℝ) := by
        have h1 := (mul_le_mul hS2' hVB4 (integral_nonneg fun _ ↦ by positivity)
          (by positivity)).trans_eq (by ring : B * (n : ℝ) * B = B ^ 2 * (n : ℝ))
        exact h1.trans (mul_le_mul_of_nonneg_right hB23 hn0)
      have hexp3 : 35 * B ^ 3 * ((n : ℝ) + 1) ^ 3 =
          35 * B ^ 3 * (n : ℝ) ^ 3 + 105 * (B ^ 3 * (n : ℝ) ^ 2) +
            105 * (B ^ 3 * (n : ℝ)) + 35 * B ^ 3 := by ring
      have hB3_nn : 0 ≤ B ^ 3 := by positivity
      linarith [hexp3, mul_nonneg hB3_nn (sq_nonneg (n : ℝ)), mul_nonneg hB3_nn hn0]

private theorem sampleGenMean_fourth_and_sixth_moment_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ C₄ > 0, ∃ C₆ > 0, ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ)) 4 P ∧
      Integrable (fun ω ↦ ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ)‖ ^ 6) P ∧
      ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ)‖ ^ 4 ∂P ≤ C₄ / (n : ℝ) ^ 2 ∧
      ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ)‖ ^ 6 ∂P ≤ C₆ / (n : ℝ) ^ 3 := by
  let w₀ : ℂ := f (θ : ℂ)
  have hf_meas := hf.measurable_ofReal
  have hf_mem6 : MemLp (fun x : ℝ ↦ f (x : ℂ) - w₀) 6 (cauchyUHP θ) :=
    (hexp.memLp (p := 6) hf_meas.aestronglyMeasurable ENNReal.ofNat_ne_top).sub (memLp_const w₀)
  have hf_int6 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ) - w₀‖ ^ 6) (cauchyUHP θ) := by
    simpa using hf_mem6.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hf_zero : ∫ x : ℝ, (f (x : ℂ) - w₀) ∂cauchyUHP θ = 0 := by
    rw [integral_sub (hexp.integrable hf_meas.aestronglyMeasurable) (integrable_const w₀),
      hexp.integral_eq hf, integral_const, probReal_univ, one_smul, sub_self]
  let B : ℝ := 1 + ∫ x : ℝ, ‖f (x : ℂ) - w₀‖ ^ 6 ∂cauchyUHP θ
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [integral_nonneg (μ := cauchyUHP θ) fun x : ℝ ↦
      pow_nonneg (norm_nonneg (f (x : ℂ) - w₀)) 6]
  have hcomp_bounds : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z : ℂ, |L z| ≤ ‖z‖) → ∀ n : ℕ,
      MemLp (fun ω ↦ ∑ k ∈ Finset.range n, L (f (X k ω : ℂ) - w₀)) 6 P ∧
      ∫ ω, (∑ k ∈ Finset.range n, L (f (X k ω : ℂ) - w₀)) ^ 4 ∂P ≤ 3 * B ^ 2 * (n : ℝ) ^ 2 ∧
      ∫ ω, (∑ k ∈ Finset.range n, L (f (X k ω : ℂ) - w₀)) ^ 6 ∂P ≤ 35 * B ^ 3 * (n : ℝ) ^ 3 := by
    intro L hL n
    let g : ℝ → ℝ := fun x ↦ L (f (x : ℂ) - w₀)
    have hg_meas : Measurable g := L.continuous.measurable.comp (hf_meas.sub measurable_const)
    let V : ℕ → Ω → ℝ := fun k ω ↦ g (X k ω)
    have hV_indep : iIndepFun V P :=
      ProbabilityTheory.Kernel.iIndepFun.comp hIndep (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hV_mem6 : ∀ k : ℕ, MemLp (V k) 6 P :=
      fun k ↦ (hLaw k).memLp_fun_comp (L.comp_memLp' hf_mem6)
    have hV_zero : ∀ k : ℕ, ∫ ω, V k ω ∂P = 0 := fun k ↦ by
      change ∫ ω, (g ∘ X k) ω ∂P = 0
      rw [(hLaw k).integral_comp hg_meas.aestronglyMeasurable]
      simpa [g, hf_zero] using L.integral_comp_comm (hf_mem6.integrable (by norm_num))
    have hpow_le_dom : ∀ x : ℝ, ∀ p : ℕ, 1 ≤ p → p ≤ 6 →
        |g x| ^ p ≤ 1 + ‖f (x : ℂ) - w₀‖ ^ 6 := fun x p _ hp6 ↦ by
      have hp_le : |g x| ^ p ≤ ‖f (x : ℂ) - w₀‖ ^ p := pow_le_pow_left₀ (abs_nonneg _) (hL _) p
      have h6_nn : 0 ≤ ‖f (x : ℂ) - w₀‖ ^ 6 := pow_nonneg (norm_nonneg _) 6
      by_cases h1 : ‖f (x : ℂ) - w₀‖ ≤ 1
      · linarith [pow_le_one₀ (n := p) (norm_nonneg _) h1]
      · push Not at h1; linarith [pow_le_pow_right₀ h1.le hp6]
    have hB_all : ∀ k : ℕ, ∫ ω, V k ω ^ 2 ∂P ≤ B ∧ ∫ ω, |V k ω| ^ 3 ∂P ≤ B ∧
        ∫ ω, V k ω ^ 4 ∂P ≤ B ∧ ∫ ω, V k ω ^ 6 ∂P ≤ B := fun k ↦ by
      have hf6_comp : Integrable (fun ω ↦ ‖f (X k ω : ℂ) - w₀‖ ^ 6) P :=
        (hLaw k).integrable_fun_comp hf_int6
      have hdom_k := (integrable_const (1 : ℝ)).add hf6_comp
      have hint_dom_eq : ∫ ω, ((1 : ℝ) + ‖f (X k ω : ℂ) - w₀‖ ^ 6) ∂P = B := by
        rw [integral_add (integrable_const (1 : ℝ)) hf6_comp, integral_const, probReal_univ,
          one_smul]
        change 1 + ∫ ω, ((fun x : ℝ ↦ ‖f (x : ℂ) - w₀‖ ^ 6) ∘ X k) ω ∂P = B
        rw [(hLaw k).integral_comp hf_int6.aestronglyMeasurable]
      have hbound_p : ∀ p : ℕ, 1 ≤ p → p ≤ 6 → ∫ ω, |V k ω| ^ p ∂P ≤ B := fun p hp hp6 ↦ by
        rw [← hint_dom_eq]
        exact integral_mono (memLp_real_pow (hV_mem6 k) p hp6).2 hdom_k
          fun ω ↦ hpow_le_dom (X k ω) p hp hp6
      refine ⟨by simpa [sq_abs] using hbound_p 2 (by omega) (by omega),
        hbound_p 3 (by omega) (by omega), ?_, ?_⟩
      · have h4 : ∀ u : ℝ, |u| ^ 4 = u ^ 4 := fun u ↦ by
          calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
            _ = u ^ 4 := by rw [sq_abs]; ring
        simpa [h4] using hbound_p 4 (by omega) (by omega)
      · have h6 : ∀ u : ℝ, |u| ^ 6 = u ^ 6 := fun u ↦ by
          calc |u| ^ 6 = (|u| ^ 2) ^ 3 := by ring
            _ = u ^ 6 := by rw [sq_abs]; ring
        simpa [h6] using hbound_p 6 (by omega) (by omega)
    have hall := integral_sum_pow_bounds_of_iIndepFun hV_indep hV_mem6 hV_zero hB1 hB_all n
    exact ⟨hall.1, hall.2.2.2.1, hall.2.2.2.2⟩
  refine ⟨12 * B ^ 2, by positivity, 280 * B ^ 3, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hre_mem6, hre4, hre6⟩ := hcomp_bounds Complex.reCLM Complex.abs_re_le_norm n
  obtain ⟨him_mem6, him4, him6⟩ := hcomp_bounds Complex.imCLM Complex.abs_im_le_norm n
  let S_c : Ω → ℂ := fun ω ↦ ∑ k ∈ Finset.range n, (f (X k ω : ℂ) - w₀)
  have hdiff_eq : ∀ ω : Ω, sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀ =
      (n : ℂ)⁻¹ * S_c ω := fun ω ↦ by
    have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [S_c]
    rw [sampleGenMean_apply, Fin.sum_univ_eq_sum_range (fun k ↦ f (X k ω : ℂ)) n,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne_c]
  have hSc_mem6 : MemLp S_c 6 P := by
    rw [show S_c = fun ω ↦
        ((∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀) : ℝ) : ℂ) +
        ((∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀) : ℝ) : ℂ) * Complex.I by
      ext ω; apply Complex.ext <;> simp [S_c, Complex.re_sum, Complex.im_sum]]
    exact (Complex.ofRealCLM.comp_memLp' hre_mem6).add
      ((Complex.ofRealCLM.comp_memLp' him_mem6).mul_const Complex.I)
  have hmean_mem6 : MemLp (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀) 6 P := by
    rw [funext hdiff_eq]; exact hSc_mem6.const_mul (n : ℂ)⁻¹
  have hmean_mem4 : MemLp (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀) 4 P :=
    hmean_mem6.mono_exponent (by norm_num)
  have hint_mean4 : Integrable
      (fun ω ↦ ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 4) P := by
    simpa using hmean_mem4.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hint_mean6 : Integrable
      (fun ω ↦ ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 6) P := by
    simpa using hmean_mem6.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hre4_int := (memLp_real_pow hre_mem6 4 (by omega)).1
  have him4_int := (memLp_real_pow him_mem6 4 (by omega)).1
  have hre6_int := (memLp_real_pow hre_mem6 6 (by omega)).1
  have him6_int := (memLp_real_pow him_mem6 6 (by omega)).1
  have hnorm_Sc_sq : ∀ ω : Ω, ‖S_c ω‖ ^ 2 =
      (∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)) ^ 2 +
      (∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)) ^ 2 := fun ω ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [S_c, Complex.re_sum, Complex.im_sum, sq]
  have hbnd4 : ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 4 ∂P ≤
      12 * B ^ 2 / (n : ℝ) ^ 2 := by
    have hpt4 : ∀ ω : Ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 4 ≤
        2 / (n : ℝ) ^ 4 *
          ((∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)) ^ 4 +
           (∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)) ^ 4) := fun ω ↦ by
      rw [hdiff_eq ω, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
        show ‖S_c ω‖ ^ 4 = (‖S_c ω‖ ^ 2) ^ 2 by ring, hnorm_Sc_sq ω]
      set u := ∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)
      set v := ∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)
      exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u ^ 2 - v ^ 2)] :
        (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4)) (by positivity)).trans_eq (by ring)
    calc
      ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 4 ∂P
        ≤ 2 / (n : ℝ) ^ 4 *
            ((∫ ω, (∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)) ^ 4 ∂P) +
             ∫ ω, (∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)) ^ 4 ∂P) := by
          refine (integral_mono hint_mean4 ((hre4_int.add him4_int).const_mul _) hpt4).trans_eq ?_
          rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hre4_int him4_int]
      _ ≤ 2 / (n : ℝ) ^ 4 * (3 * B ^ 2 * (n : ℝ) ^ 2 + 3 * B ^ 2 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hre4 him4) (by positivity)
      _ = 12 * B ^ 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
  have hbnd6 : ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 6 ∂P ≤
      280 * B ^ 3 / (n : ℝ) ^ 3 := by
    have hpt6 : ∀ ω : Ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 6 ≤
        4 / (n : ℝ) ^ 6 *
          ((∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)) ^ 6 +
           (∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)) ^ 6) := fun ω ↦ by
      rw [hdiff_eq ω, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
        show ‖S_c ω‖ ^ 6 = (‖S_c ω‖ ^ 2) ^ 3 by ring, hnorm_Sc_sq ω]
      set u := ∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)
      set v := ∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)
      have hcube : (u ^ 2 + v ^ 2) ^ 3 ≤ 4 * (u ^ 6 + v ^ 6) := by
        have hid : 4 * (u ^ 6 + v ^ 6) - (u ^ 2 + v ^ 2) ^ 3 =
            3 * (u ^ 2 + v ^ 2) * (u ^ 2 - v ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u ^ 2 - v ^ 2)]
      exact (mul_le_mul_of_nonneg_left hcube (by positivity)).trans_eq (by ring)
    calc
      ∫ ω, ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀‖ ^ 6 ∂P
        ≤ 4 / (n : ℝ) ^ 6 *
            ((∫ ω, (∑ k ∈ Finset.range n, Complex.reCLM (f (X k ω : ℂ) - w₀)) ^ 6 ∂P) +
             ∫ ω, (∑ k ∈ Finset.range n, Complex.imCLM (f (X k ω : ℂ) - w₀)) ^ 6 ∂P) := by
          refine (integral_mono hint_mean6 ((hre6_int.add him6_int).const_mul _) hpt6).trans_eq ?_
          rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hre6_int him6_int]
      _ ≤ 4 / (n : ℝ) ^ 6 * (35 * B ^ 3 * (n : ℝ) ^ 3 + 35 * B ^ 3 * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hre6 him6) (by positivity)
      _ = 280 * B ^ 3 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']; ring
  exact ⟨hmean_mem4, hint_mean6, hbnd4, hbnd6⟩

private theorem exists_quadratic_taylor_genInv {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) :
    ∃ δ > 0, ∃ M > 0, Metric.closedBall (f (θ : ℂ)) δ ⊆ f '' U ∧
      ∀ w ∈ Metric.closedBall (f (θ : ℂ)) δ,
        ‖genInv U f w - (θ : ℂ) - (deriv f (θ : ℂ))⁻¹ * (w - f (θ : ℂ))‖ ≤
          M * ‖w - f (θ : ℂ)‖ ^ 2 := by
  let w₀ : ℂ := f (θ : ℂ)
  let L : ℂ := (deriv f (θ : ℂ))⁻¹
  have hθU : (θ : ℂ) ∈ U := hf.coe_mem_domain θ
  have hnhds : f '' U ∈ 𝓝 w₀ := hf.isOpen_image.mem_nhds ⟨(θ : ℂ), hθU, rfl⟩
  let g₁ : ℂ → ℂ := dslope (genInv U f) w₀
  have hg₁_diff : DifferentiableOn ℂ g₁ (f '' U) :=
    (Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn_genInv
  let g₂ : ℂ → ℂ := dslope g₁ w₀
  have hg₂_diff : DifferentiableOn ℂ g₂ (f '' U) :=
    (Complex.differentiableOn_dslope hnhds).mpr hg₁_diff
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ δ).exists_bound_of_continuousOn
    (hg₂_diff.continuousOn.mono hball_sub)
  let M : ℝ := max B 1
  have hg_w0 : genInv U f w₀ = (θ : ℂ) := genInv_apply_image hf.injOn hθU
  have hg₁_w0 : g₁ w₀ = L := by
    dsimp [g₁, L]; rw [dslope_same]; exact (hf.hasDerivAt_genInv hθU).deriv
  refine ⟨δ, hδ_pos, M, lt_of_lt_of_le zero_lt_one (le_max_right B 1), hball_sub, fun w hw ↦ ?_⟩
  by_cases hne : w = w₀
  · subst hne; simp [hg_w0, w₀]
  · have hsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
    have hId : genInv U f w - (θ : ℂ) - L * (w - w₀) = g₂ w * (w - w₀) ^ 2 := by
      have hd2 : g₂ w = (g₁ w - g₁ w₀) / (w - w₀) := by
        dsimp [g₂]; rw [dslope_of_ne g₁ hne, slope_def_field]
      have hd1 : g₁ w = (genInv U f w - (θ : ℂ)) / (w - w₀) := by
        dsimp [g₁]; rw [dslope_of_ne (genInv U f) hne, slope_def_field, hg_w0]
      rw [hd2, hd1, hg₁_w0]; field_simp [hsub_ne]
    rw [hId, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((hB w hw).trans (le_max_left B 1)) (sq_nonneg _)

/-- General delta-method asymptotic variance theorem Eq. (4.5) (`\label{main-var-ass}`) from
`IsQuasiArithmeticGenerator`, `HasExpMoment`, and a uniform fourth-moment bound on `Y_n - θ`. -/
theorem tendsto_mul_complexVariance_of_uniform_fourth_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {θ : ℍ} (hexp : HasExpMoment θ f) {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P)
    (hfour : ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance (quasiArithEstimator U f X n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2)) := by
  let w₀ : ℂ := f (θ : ℂ)
  let L : ℂ := (deriv f (θ : ℂ))⁻¹
  let V : ℝ := complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) / ‖deriv f (θ : ℂ)‖ ^ 2
  have hV_nonneg : 0 ≤ V := div_nonneg (complexVariance_nonneg _ _) (sq_nonneg _)
  have hf2 : MemLp (fun x : ℝ ↦ f (x : ℂ)) 2 (cauchyUHP θ) :=
    hexp.memLp (p := 2) hf.measurable_ofReal.aestronglyMeasurable ENNReal.ofNat_ne_top
  obtain ⟨δ, hδ_pos, M_t, hMt_pos, _, hTay_pt⟩ := exists_quadratic_taylor_genInv hf θ
  obtain ⟨C₄, hC₄_pos, C₆, hC₆_pos, hmom⟩ :=
    sampleGenMean_fourth_and_sixth_moment_bounds hf hexp hIndep hLaw
  rcases hfour with ⟨C_Y, hCY_pos, hev_Y⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_Y
  let N₁ : ℕ := max N₀ 1
  let A_lin : ℕ → Ω → ℂ := fun n ω ↦ (θ : ℂ) + L * (sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀)
  let R_rem : ℕ → Ω → ℂ := fun n ω ↦
    quasiArithEstimator U f X n ω - (θ : ℂ) - L * (sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀)
  have hA_var : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * complexVariance (A_lin n) P = V := fun n hn ↦ by
    have hmean_mem2 : MemLp (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀) 2 P :=
      (hmom n hn).1.mono_exponent (by norm_num)
    have hshift : complexVariance (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀) P =
        complexVariance (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω)) P := by
      have hm' := (aemeasurable_sampleGenMean hf hLaw n).aestronglyMeasurable
      rw [complexVariance_def, complexVariance_def]
      simpa [Complex.sub_re, Complex.sub_im] using congrArg₂ (· + ·)
        (ProbabilityTheory.variance_sub_const
          (Complex.continuous_re.comp_aestronglyMeasurable hm') w₀.re)
        (ProbabilityTheory.variance_sub_const
          (Complex.continuous_im.comp_aestronglyMeasurable hm') w₀.im)
    rw [complexVariance_const_add_mul (θ : ℂ) L hmean_mem2, hshift, ← mul_assoc,
      mul_comm (n : ℝ) (‖L‖ ^ 2), mul_assoc,
      mul_complexVariance_sampleGenMean_eq hf hf2 hIndep hLaw hn]
    dsimp [L, V]; rw [norm_inv, inv_pow, inv_mul_eq_div]
  have hrem_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖R_rem n ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    let c₁ : ℝ := M_t ^ 2 * C₄ + 2 * ‖L‖ ^ 2 * C₄ / δ ^ 2
    let c₂ : ℝ := C_Y + C₆ / δ ^ 6
    have htend0 : Tendsto (fun n : ℕ ↦ c₁ * ((1 : ℝ) / (n : ℝ)) +
        c₂ * ((1 : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using (hinv_n.const_mul c₁).add (hinv_sqrt.const_mul c₂)
    refine squeeze_zero' ?_ ?_ htend0
    · filter_upwards [Filter.eventually_ge_atTop N₁] with n _
      exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ sq_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
      have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      let W : Ω → ℂ := fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω)
      let D : Ω → ℂ := fun ω ↦ quasiArithEstimator U f X n ω - (θ : ℂ)
      have hD_meas : AEStronglyMeasurable D P :=
        (aestronglyMeasurable_quasiArithEstimator hf hLaw n).sub
          (aestronglyMeasurable_const (b := (θ : ℂ)))
      obtain ⟨hD_mem4, hD_int4, hD_le4⟩ :=
        memLp_of_lintegral_enorm_pow_four_le hD_meas hCY_pos.le (hN₀ n hn0)
      obtain ⟨hW_mem4, hW_int6, hW_le4_raw, hW_le6⟩ := hmom n hn1
      have hW_le4 : ∫ ω, ‖W ω - w₀‖ ^ 4 ∂P ≤ C₄ / (n : ℝ) ^ 2 := hW_le4_raw
      have hW_int4 : Integrable (fun ω ↦ ‖W ω - w₀‖ ^ 4) P :=
        hW_mem4.integrable_norm_pow (by norm_num)
      have hD_mem2 : MemLp D 2 P := hD_mem4.mono_exponent (by norm_num)
      have hW_mem2 : MemLp (fun ω ↦ W ω - w₀) 2 P := hW_mem4.mono_exponent (by norm_num)
      have hR_mem2 : MemLp (R_rem n) 2 P := hD_mem2.sub (hW_mem2.const_mul L)
      have hR_int2 : Integrable (fun ω ↦ ‖R_rem n ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hR_mem2.aestronglyMeasurable).mp hR_mem2
      let Ev : Set Ω := {ω | ‖W ω - w₀‖ ≤ δ}
      let b : ℝ := (n : ℝ) * Real.sqrt (n : ℝ)
      have hb_pos : 0 < b := mul_pos hn_pos hsqrt_pos
      let kW : ℝ := M_t ^ 2 + 2 * ‖L‖ ^ 2 / δ ^ 2
      have hkW_nn : 0 ≤ kW := by dsimp [kW]; positivity
      have hind_int : Integrable (Evᶜ.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator₀
          ((((aemeasurable_sampleGenMean hf hLaw n).sub_const w₀).norm
            ).nullMeasurableSet_preimage measurableSet_Iic).compl
      let dom12 : Ω → ℝ := fun ω ↦ kW * ‖W ω - w₀‖ ^ 4 + b⁻¹ * ‖D ω‖ ^ 4
      let dom : Ω → ℝ := fun ω ↦ dom12 ω + b * Evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
      have hdom12_int : Integrable dom12 P := (hW_int4.const_mul kW).add (hD_int4.const_mul b⁻¹)
      have hdom_int : Integrable dom P := hdom12_int.add (hind_int.const_mul b)
      have hpt : ∀ ω : Ω, ‖R_rem n ω‖ ^ 2 ≤ dom ω := fun ω ↦ by
        by_cases hω : ω ∈ Ev
        · have hw_ball : W ω ∈ Metric.closedBall w₀ δ := by
            rw [Metric.mem_closedBall, dist_eq_norm]; exact hω
          have hR_eq : R_rem n ω = genInv U f (W ω) - (θ : ℂ) - L * (W ω - w₀) := by
            dsimp [R_rem, W]; rw [quasiArithEstimator_apply, sampleGenMean_apply]
          have hsq : ‖R_rem n ω‖ ^ 2 ≤ M_t ^ 2 * ‖W ω - w₀‖ ^ 4 := by
            rw [hR_eq]
            exact (pow_le_pow_left₀ (norm_nonneg _) (hTay_pt (W ω) hw_ball) 2).trans_eq (by ring)
          dsimp [dom, dom12, kW]; rw [Set.indicator_of_notMem (by simp [hω])]
          linarith [show 0 ≤ (2 * ‖L‖ ^ 2 / δ ^ 2) * ‖W ω - w₀‖ ^ 4 by positivity,
            show 0 ≤ b⁻¹ * ‖D ω‖ ^ 4 by positivity]
        · have hgt : δ < ‖W ω - w₀‖ := not_le.mp hω
          have hR_tri : ‖R_rem n ω‖ ^ 2 ≤ 2 * ‖D ω‖ ^ 2 + 2 * ‖L‖ ^ 2 * ‖W ω - w₀‖ ^ 2 := by
            have h1 : ‖R_rem n ω‖ ≤ ‖D ω‖ + ‖L‖ * ‖W ω - w₀‖ := by
              dsimp [R_rem, D, W]; exact (norm_sub_le _ _).trans (by rw [norm_mul])
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖D ω‖ - ‖L‖ * ‖W ω - w₀‖)]
          have hD_young : 2 * ‖D ω‖ ^ 2 ≤ b⁻¹ * ‖D ω‖ ^ 4 + b := by
            have hdiv : 2 * ‖D ω‖ ^ 2 ≤ (‖D ω‖ ^ 4 + b ^ 2) / b := by
              rw [le_div_iff₀ hb_pos]; linarith [sq_nonneg (‖D ω‖ ^ 2 - b)]
            exact hdiv.trans_eq (by field_simp [hb_pos.ne'])
          have hW_mark : ‖W ω - w₀‖ ^ 2 ≤ ‖W ω - w₀‖ ^ 4 / δ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
            nlinarith [pow_le_pow_left₀ hδ_pos.le hgt.le 2, sq_nonneg ‖W ω - w₀‖]
          have hW_term :=
            (mul_le_mul_of_nonneg_left hW_mark (by positivity : 0 ≤ 2 * ‖L‖ ^ 2)).trans_eq
              (by ring : 2 * ‖L‖ ^ 2 * (‖W ω - w₀‖ ^ 4 / δ ^ 2) =
                (2 * ‖L‖ ^ 2 / δ ^ 2) * ‖W ω - w₀‖ ^ 4)
          dsimp [dom, dom12, kW]; rw [Set.indicator_of_mem hω, mul_one]
          linarith [show 0 ≤ M_t ^ 2 * ‖W ω - w₀‖ ^ 4 by positivity]
      have hprob_Evc : ∫ ω, Evᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P ≤
          (C₆ / δ ^ 6) / (n : ℝ) ^ 3 := by
        have hind_le : ∀ ω : Ω, Evᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤
            ‖W ω - w₀‖ ^ 6 / δ ^ 6 := fun ω ↦ by
          by_cases hω : ω ∈ Evᶜ
          · rw [Set.indicator_of_mem hω, le_div_iff₀ (pow_pos hδ_pos 6), one_mul]
            exact pow_le_pow_left₀ hδ_pos.le (not_le.mp hω).le 6
          · rw [Set.indicator_of_notMem hω]; positivity
        exact ((integral_mono hind_int (hW_int6.div_const _) hind_le).trans_eq
          (integral_div _ _)).trans
          ((div_le_div_of_nonneg_right hW_le6 (by positivity)).trans_eq (by ring))
      have hint_le : ∫ ω, ‖R_rem n ω‖ ^ 2 ∂P ≤
          kW * (C₄ / (n : ℝ) ^ 2) + b⁻¹ * C_Y + b * ((C₆ / δ ^ 6) / (n : ℝ) ^ 3) := by
        calc
          ∫ ω, ‖R_rem n ω‖ ^ 2 ∂P ≤ ∫ ω, dom ω ∂P := integral_mono hR_int2 hdom_int hpt
          _ = kW * (∫ ω, ‖W ω - w₀‖ ^ 4 ∂P) + b⁻¹ * (∫ ω, ‖D ω‖ ^ 4 ∂P) +
              b * (∫ ω, Evᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P) := by
              rw [show dom = fun ω ↦ dom12 ω + b * Evᶜ.indicator (fun _ ↦ (1 : ℝ)) ω from rfl,
                integral_add hdom12_int (hind_int.const_mul b),
                show dom12 = fun ω ↦ kW * ‖W ω - w₀‖ ^ 4 + b⁻¹ * ‖D ω‖ ^ 4 from rfl,
                integral_add (hW_int4.const_mul kW) (hD_int4.const_mul b⁻¹),
                integral_const_mul, integral_const_mul, integral_const_mul]
          _ ≤ kW * (C₄ / (n : ℝ) ^ 2) + b⁻¹ * C_Y + b * ((C₆ / δ ^ 6) / (n : ℝ) ^ 3) := by
              linarith [mul_le_mul_of_nonneg_left hW_le4 hkW_nn,
                mul_le_mul_of_nonneg_left hD_le4 (inv_nonneg.mpr hb_pos.le),
                mul_le_mul_of_nonneg_left hprob_Evc hb_pos.le]
      refine (mul_le_mul_of_nonneg_left hint_le hn_pos.le).trans_eq ?_
      have hsq_sqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp [b, kW, c₁, c₂]; field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [hsq_sqrt]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (V + 1))
  have hη_pos : 0 < η := by positivity
  have hev_rem := (Metric.tendsto_nhds.mp hrem_tend) (ε / (2 * (1 + η⁻¹))) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop N₁, hev_rem] with n hn hrem_lt
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))] at hrem_lt
  have hD_meas : AEStronglyMeasurable (fun ω ↦ quasiArithEstimator U f X n ω - (θ : ℂ)) P :=
    (aestronglyMeasurable_quasiArithEstimator hf hLaw n).sub
      (aestronglyMeasurable_const (b := (θ : ℂ)))
  have hD_mem2 : MemLp (fun ω ↦ quasiArithEstimator U f X n ω - (θ : ℂ)) 2 P :=
    (memLp_of_lintegral_enorm_pow_four_le hD_meas hCY_pos.le (hN₀ n hn0)).1.mono_exponent
      (by norm_num)
  have hW_mem2 : MemLp (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω) - w₀) 2 P :=
    (hmom n hn1).1.mono_exponent (by norm_num)
  have hA_mem2 : MemLp (A_lin n) 2 P := (memLp_const (θ : ℂ)).add (hW_mem2.const_mul L)
  have hR_mem2 : MemLp (R_rem n) 2 P := hD_mem2.sub (hW_mem2.const_mul L)
  change dist ((n : ℝ) * complexVariance (quasiArithEstimator U f X n) P) V < ε
  rw [Real.dist_eq, show quasiArithEstimator U f X n = fun ω ↦ A_lin n ω + R_rem n ω by
    ext ω; dsimp [A_lin, R_rem]; ring, ← hA_var n hn1, ← mul_sub, abs_mul, abs_of_pos hn_pos]
  have hmul := mul_le_mul_of_nonneg_left (abs_complexVariance_add_sub_le hA_mem2 hR_mem2 hη_pos)
    hn_pos.le
  rw [mul_add, ← mul_assoc, mul_comm (n : ℝ) η, mul_assoc, hA_var n hn1,
    ← mul_assoc, mul_comm (n : ℝ) (1 + η⁻¹), mul_assoc] at hmul
  have hηV : η * V < ε / 2 := by
    dsimp [η]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hrem_prod : (1 + η⁻¹) * ((n : ℝ) * ∫ ω, ‖R_rem n ω‖ ^ 2 ∂P) < ε / 2 :=
    (lt_div_iff₀' (by positivity : 0 < 1 + η⁻¹)).mp
      (by simpa [div_div, mul_comm (2 : ℝ)] using hrem_lt)
  linarith

/-! ### Section 2: Shifted logarithm family `shiftedLogGen γ` (`γ ∈ closedUHP`) -/

/-- Second-order upper bound `exp (-v) ≤ 1 - v + v ^ 2 / 2` for `0 ≤ v`. -/
theorem exp_neg_le_one_sub_add_half_sq {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  let q : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (t - 1 + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - r + 1) (t - 1) t := by
      simpa using (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).sub (hasDerivAt_id t)).add_const 1
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).neg.exp).congr_deriv (by dsimp; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hq_mono : MonotoneOn q (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hq_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hq_deriv t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by rw [(hq_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hq0 := hq_mono (le_rfl : (0 : ℝ) ≤ 0) hv hv
  simp only [q, zero_pow (by omega : 2 ≠ 0), zero_div, sub_zero, zero_add, neg_zero,
    Real.exp_zero] at hq0
  linarith

private theorem exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp |u| := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    let g : ℝ → ℝ := fun t ↦ 1 + t + (t ^ 2 / 2) * Real.exp t - Real.exp t
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (1 + (t - 1) * Real.exp t + (t ^ 2 / 2) * Real.exp t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact ((h1.add (hp.mul (Real.hasDerivAt_exp t))).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        fun t _ ↦ by
          rw [(hg_deriv t).deriv]
          have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
          linarith [show 0 ≤ (t ^ 2 / 2) * Real.exp t by positivity]
    have hg0 := hg_mono (le_rfl : (0 : ℝ) ≤ 0) hu hu
    simp only [g, add_zero, zero_pow (by omega : 2 ≠ 0), zero_div, zero_mul, Real.exp_zero,
      sub_self] at hg0
    linarith
  · push Not at hu
    have hq := exp_neg_le_one_sub_add_half_sq (v := -u) (by linarith)
    rw [neg_neg, neg_sq] at hq
    nlinarith [Real.one_le_exp (abs_nonneg u), sq_nonneg u]

/-- Factorizes the `lintegral` of a finite product of measurable functions of independent
random variables. -/
theorem lintegral_prod_fin_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX_meas : ∀ k : ℕ, AEMeasurable (X k) P) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∏ j : Fin n, g (X j.1 ω) ∂P = ∏ j : Fin n, ∫⁻ ω, g (X j.1 ω) ∂P := by
  let Z : Fin n → Ω → ℝ≥0∞ := fun j ω ↦ g (X j.1 ω)
  have hZ_indep : iIndepFun Z P :=
    ProbabilityTheory.Kernel.iIndepFun.comp (hIndep.precomp Fin.val_injective)
      (fun _ ↦ g) (fun _ ↦ hg)
  have hZ_meas : ∀ j : Fin n, AEMeasurable (Z j) P := fun j ↦ hg.comp_aemeasurable (hX_meas j.1)
  have hfin : ∀ s : Finset (Fin n), ∫⁻ ω, ∏ j ∈ s, Z j ω ∂P = ∏ j ∈ s, ∫⁻ ω, Z j ω ∂P := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      simp only [Finset.prod_cons, ← ih]
      simpa [Finset.prod_apply] using lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (hZ_meas j) (s.aemeasurable_prod fun i _ ↦ hZ_meas i)
        (hZ_indep.indepFun_finsetProd_of_notMem₀ hZ_meas hj).symm
  exact hfin Finset.univ

private theorem uniform_fourth_moment_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ)
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (θ : ℂ)‖ₑ ^ 4
        ∂P ≤ ENNReal.ofReal C := by
  have hf := isQuasiArithmeticGenerator_shiftedLogGen hγ
  have hexp := hasExpMoment_shiftedLogGen hγ θ
  rcases hasExpMoment_iff.mp hexp with ⟨lam, hlam_pos, hint_exp⟩
  let N₀ : ℕ := max 1 (⌈8 / lam⌉₊ + 1)
  let μ_re : ℝ := (shiftedLogGen γ (θ : ℂ)).re
  let K₁ : ℝ := (4 / lam ^ 2) * ∫ x : ℝ, Real.exp (lam * ‖shiftedLogGen γ (x : ℂ)‖) ∂cauchyUHP θ
  have hK₁_nonneg : 0 ≤ K₁ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  let C_shift : ℝ := Real.exp (4 * |μ_re| + 16 * K₁)
  let C : ℝ := 8 * (C_shift + ‖-γ - (θ : ℂ)‖ ^ 4) + 1
  refine ⟨C, by dsimp [C, C_shift]; positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn_lam : 8 / lam ≤ (n : ℝ) := by
    have hceil : ⌈8 / lam⌉₊ + 1 ≤ n := le_trans (le_max_right 1 _) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 / lam⌉₊ ≤ n))
  let t : ℝ := 4 / (n : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ lam / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ hn_pos two_pos]; linarith [(div_le_iff₀ hlam_pos).mp hn_lam]
  let g : ℝ → ℝ := fun x ↦ Real.exp (t * Real.log ‖(x : ℂ) + γ‖)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (Real.measurable_log.comp
      (continuous_norm.comp (Complex.continuous_ofReal.add continuous_const)).measurable))
  have hg_le_exp : ∀ x : ℝ, g x ≤ Real.exp (lam * ‖shiftedLogGen γ (x : ℂ)‖) := fun x ↦ by
    apply Real.exp_le_exp.mpr
    have habs : |Real.log ‖(x : ℂ) + γ‖| ≤ ‖shiftedLogGen γ (x : ℂ)‖ := by
      rw [shiftedLogGen_apply, ← re_uhpLog]; exact Complex.abs_re_le_norm _
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log ‖(x : ℂ) + γ‖)) ht_pos.le
    have h2 := mul_le_mul ht_le habs (abs_nonneg _) (by positivity)
    nlinarith [norm_nonneg (shiftedLogGen γ (x : ℂ))]
  have hg_int : Integrable g (cauchyUHP θ) :=
    hint_exp.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hg_le_exp x)
  have hg_exp_bound : ∫ x : ℝ, g x ∂cauchyUHP θ ≤ Real.exp (t * μ_re + t ^ 2 * K₁) := by
    let Lf : ℝ → ℝ := fun x ↦ (shiftedLogGen γ (x : ℂ)).re
    have hLf_eq : ∀ x : ℝ, Lf x = Real.log ‖(x : ℂ) + γ‖ := fun x ↦ by
      dsimp [Lf]; rw [shiftedLogGen_apply, re_uhpLog]
    have hf_int := hexp.integrable hf.measurable_ofReal.aestronglyMeasurable
    have hLf_int : Integrable Lf (cauchyUHP θ) := Complex.reCLM.integrable_comp hf_int
    have hLf_mean : ∫ x : ℝ, Lf x ∂cauchyUHP θ = μ_re := by
      rw [show Lf = fun x : ℝ ↦ Complex.reCLM (shiftedLogGen γ (x : ℂ)) from rfl,
        Complex.reCLM.integral_comp_comm hf_int, hexp.integral_eq hf]; rfl
    let E_dom : ℝ → ℝ := fun x ↦ (4 / lam ^ 2) * Real.exp (lam * ‖shiftedLogGen γ (x : ℂ)‖)
    have hE_int : Integrable E_dom (cauchyUHP θ) := hint_exp.const_mul (4 / lam ^ 2)
    have hpt : ∀ x : ℝ, g x ≤ (1 + t * Lf x) + t ^ 2 * E_dom x := fun x ↦ by
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * Lf x)
      rw [show g x = Real.exp (t * Lf x) by dsimp [g]; rw [hLf_eq x]]
      have habs_L : |Lf x| ≤ ‖shiftedLogGen γ (x : ℂ)‖ := Complex.abs_re_le_norm _
      have hfac := Real.pow_div_factorial_le_exp
        (x := (lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖) (by positivity) 2
      rw [Nat.factorial_two, Nat.cast_ofNat] at hfac
      have hfac' : lam ^ 2 * ‖shiftedLogGen γ (x : ℂ)‖ ^ 2 ≤
          8 * Real.exp ((lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖) := by ring_nf at hfac ⊢; linarith
      have hsq1 : Lf x ^ 2 ≤ ‖shiftedLogGen γ (x : ℂ)‖ ^ 2 := by
        rw [← sq_abs (Lf x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_L 2
      have hL_sq : Lf x ^ 2 / 2 ≤
          (4 / lam ^ 2) * Real.exp ((lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hlam_pos)]
        linarith [mul_le_mul_of_nonneg_left hsq1 (sq_pos_of_pos hlam_pos).le]
      have hexp_half : Real.exp |t * Lf x| ≤
          Real.exp ((lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖) := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul ht_le habs_L (abs_nonneg _) (by positivity))
      have hsq_term : ((t * Lf x) ^ 2 / 2) * Real.exp |t * Lf x| ≤ t ^ 2 * E_dom x := by
        calc
          ((t * Lf x) ^ 2 / 2) * Real.exp |t * Lf x|
            = t ^ 2 * ((Lf x ^ 2 / 2) * Real.exp |t * Lf x|) := by ring
          _ ≤ t ^ 2 * (((4 / lam ^ 2) * Real.exp ((lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖)) *
                Real.exp ((lam / 2) * ‖shiftedLogGen γ (x : ℂ)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hL_sq hexp_half (Real.exp_pos _).le (by positivity)) (sq_nonneg t)
          _ = t ^ 2 * E_dom x := by
              dsimp [E_dom]; rw [mul_assoc (4 / lam ^ 2), ← Real.exp_add]; ring_nf
      linarith
    have h1L_int : Integrable (fun x : ℝ ↦ (1 : ℝ) + t * Lf x) (cauchyUHP θ) :=
      (integrable_const (1 : ℝ)).add (hLf_int.const_mul t)
    have hdom_int : Integrable (fun x : ℝ ↦ (1 + t * Lf x) + t ^ 2 * E_dom x) (cauchyUHP θ) :=
      h1L_int.add (hE_int.const_mul (t ^ 2))
    refine (integral_mono hg_int hdom_int hpt).trans ?_
    rw [integral_add h1L_int (hE_int.const_mul (t ^ 2)),
      integral_add (integrable_const (1 : ℝ)) (hLf_int.const_mul t),
      integral_const, probReal_univ, one_smul, integral_const_mul, hLf_mean, integral_const_mul]
    dsimp [E_dom, K₁]; rw [integral_const_mul]
    linarith [Real.add_one_le_exp (t * μ_re + t ^ 2 * K₁)]
  have hae_shift : ∀ᵐ ω ∂P,
      ‖quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (-γ)‖ₑ ^ 4 =
        ∏ j : Fin n, ENNReal.ofReal (g (X j.1 ω)) := by
    filter_upwards [ae_forall_ofReal_ne_of_hasLaw (fun j : Fin n ↦ hLaw j.1) (-γ)] with ω hω
    obtain ⟨hq_slit, hfq⟩ := quasiArithTuple_mem_closedUHPSlit hf hn_pos_nat hω
    have hY_eq_tuple : quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω =
        quasiArithTuple (shiftedLogDomain γ) (shiftedLogGen γ) (fun j : Fin n ↦ X j ω) := by
      rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply]
    have hq_dom : quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω + γ ∈
        uhpLogDomain := by
      rw [hY_eq_tuple]; exact mem_shiftedLogDomain_iff.mp (hf.subset_domain hq_slit)
    have hexp_eq : quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω + γ =
        Complex.exp (sampleGenMean (shiftedLogGen γ) (fun j : Fin n ↦ X j ω)) := by
      rw [← exp_uhpLog hq_dom, ← shiftedLogGen_apply, hY_eq_tuple, hfq]
    have hnorm_eq :
        ‖quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (-γ)‖ ^ 4 =
          ∏ j : Fin n, g (X j.1 ω) := by
      rw [sub_neg_eq_add, hexp_eq, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat,
        sampleGenMean_apply]
      have hre_mean : (4 : ℝ) * ((n : ℂ)⁻¹ * ∑ j : Fin n, shiftedLogGen γ (X j ω : ℂ)).re =
          ∑ j : Fin n, t * Real.log ‖(X j ω : ℂ) + γ‖ := by
        rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
          shiftedLogGen_apply, re_uhpLog]
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [t]; ring
      rw [hre_mean, Real.exp_sum]
    rw [enorm_pow_four_eq_ofReal, hnorm_eq,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hprod_lint :
      ∫⁻ ω, ‖quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (-γ)‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal C_shift := by
    rw [lintegral_congr_ae hae_shift,
      lintegral_prod_fin_of_iIndepFun hIndep (fun k ↦ (hLaw k).aemeasurable)
        hg_meas.ennreal_ofReal]
    have hfac : ∀ j : Fin n, ∫⁻ ω, ENNReal.ofReal (g (X j.1 ω)) ∂P =
        ENNReal.ofReal (∫ x : ℝ, g x ∂cauchyUHP θ) := fun j ↦ by
      rw [(hLaw j.1).lintegral_comp hg_meas.ennreal_ofReal.aemeasurable,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) n]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (∫ x : ℝ, g x ∂cauchyUHP θ) ^ n
        ≤ Real.exp ((n : ℝ) * (t * μ_re + t ^ 2 * K₁)) :=
          (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hg_exp_bound n).trans_eq
            (Real.exp_nat_mul _ n).symm
      _ = Real.exp (4 * μ_re + 16 * K₁ / (n : ℝ)) := by
          congr 1; dsimp [t]; field_simp [hn_pos.ne']; ring
      _ ≤ C_shift := Real.exp_le_exp.mpr (by
          linarith [le_abs_self μ_re,
            div_le_self (by positivity : 0 ≤ 16 * K₁) (Nat.one_le_cast.mpr hn1)])
  exact lintegral_enorm_sub_pow_four_shift (-γ) (θ : ℂ)
    (by dsimp [C_shift]; positivity) hprod_lint

/-- Square-integrability of the shifted logarithm generator `shiftedLogGen γ` (`γ ∈ closedUHP`)
under every Cauchy distribution `cauchyUHP θ`. -/
theorem integrable_norm_sq_shiftedLogGen {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ) :
    Integrable (fun x : ℝ ↦ ‖shiftedLogGen γ (x : ℂ)‖ ^ 2) (cauchyUHP θ) := by
  have hmem := (hasExpMoment_shiftedLogGen hγ θ).memLp (p := 2)
    (isQuasiArithmeticGenerator_shiftedLogGen hγ).measurable_ofReal.aestronglyMeasurable
    ENNReal.ofNat_ne_top
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Eventual `L²` integrability of the quasi-arithmetic mean estimator generated by
`shiftedLogGen γ` (`γ ∈ closedUHP`) for i.i.d. `cauchyUHP θ` samples. -/
theorem eventually_memLp_quasiArithEstimator_shiftedLogGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℂ} (hγ : γ ∈ closedUHP) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᶠ n : ℕ in atTop,
      MemLp (quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n) 2 P := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact eventually_memLp_of_uniform_fourth_moment (isQuasiArithmeticGenerator_shiftedLogGen hγ)
    hLaw (uniform_fourth_moment_shiftedLogGen hγ θ hIndep hLaw)

/-- Unconditional verification of Eq. (4.5) (`\label{main-var-ass}`) for the shifted logarithm
generator family `shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem tendsto_mul_complexVariance_shiftedLogGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℂ} (hγ : γ ∈ closedUHP) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        complexVariance (quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ shiftedLogGen γ (x : ℂ)) (cauchyUHP θ) /
        ‖deriv (shiftedLogGen γ) (θ : ℂ)‖ ^ 2)) := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_of_uniform_fourth_moment
    (isQuasiArithmeticGenerator_shiftedLogGen hγ) (hasExpMoment_shiftedLogGen hγ θ) hIndep hLaw
    (uniform_fourth_moment_shiftedLogGen hγ θ hIndep hLaw)

end Papers.arxiv_2104_06112
