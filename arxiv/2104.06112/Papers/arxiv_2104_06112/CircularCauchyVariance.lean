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

public import Papers.arxiv_2104_06112.CircularCauchy
public import Papers.arxiv_2104_06112.OneStepVariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2104_06112.BenchmarkGenerators
import Papers.arxiv_2104_06112.BenchmarkVariance
import Papers.arxiv_2104_06112.OneStepCLT
import Papers.arxiv_2104_06112.OneStepTail
import Papers.arxiv_2104_06112.ShiftedLogVariance

/-!
# Asymptotic Variance and MSE Efficiency for the Circular Cauchy Distribution (Theorem 5.3)

This module proves Theorem 5.3 (`\label{Var-CR-cc}`) of Section 5 and Section 6.4 in
`arXiv:2104.06112v2` under standard Lean axioms for the UHP-clamped circular one-step estimator
`clampedCircularOneStep` (`Ŵ_n`):

* **Linearization MSE vanishing (`tendsto_mul_mse_clampedCircularOneStep_linearization`)**:
  Proves `lim_{n → ∞} n E[‖Ŵ_n - w - φ_α'(θ) (Z_n - θ)‖²] = 0` under Eq. (4.5), using the
  uniform integrability of `n ‖Z_n - θ‖²` (`exists_setIntegral_norm_oneStepEstimator_sub_sq_le`),
  the quadratic local remainder bound on `{‖Z_n - θ‖ ≤ ε}`, and the global linear clamping bound
  on `{ε < ‖Z_n - θ‖}`.
* **Theorem 5.3 MSE & variance efficiency (`\label{Var-CR-cc}`, lines 451–453, 928–960)**:
  Deduces `lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²` via the conformal Fisher identity
  `four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq`, shows the scaled bias vanishes
  (`lim_{n → ∞} n ‖E[Ŵ_n] - w‖² = 0`), and establishes both exact asymptotic variance efficiency
  `lim_{n → ∞} n Var(Ŵ_n) = (1 - ‖w‖²)²` and `limsup n Var(Ŵ_n) ≤ (1 - ‖w‖²)²`.
* **Unconditional benchmark Theorem 5.3 specializations**: Discharges Eq. (4.5) for
  `shiftedLogGen γ` (`γ ∈ closedUHP`), `cayleyGen β` (`β : ℍ`), and `shiftedInvGen γ` (`γ : ℍ`).

## Main declarations

* `Papers.«arxiv-2104.06112».tendsto_mul_mse_clampedCircularOneStep_linearization`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».limsup_mul_complexVariance_clampedCircularOneStep_le`
* `Papers.«arxiv-2104.06112».var_efficiency_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_clampedCircularOneStep_shiftedLogGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_clampedCircularOneStep_shiftedLogGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_clampedCircularOneStep_cayleyGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_clampedCircularOneStep_cayleyGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_mse_clampedCircularOneStep_shiftedInvGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_clampedCircularOneStep_shiftedInvGen`

## Source correspondence

* Section 5 (`2-LDP-GM-revision.tex`, lines 451–453) & Section 6.4 (lines 928–960):
  Theorem 5.3 (`\label{Var-CR-cc}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

private theorem integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, g ω ∂P
  have hg1 : Integrable g P := hg.integrable one_le_two
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := by
    simpa [Real.rpow_two] using hg.integrable_norm_rpow'
  have hsub_sq : ∀ ω : Ω, (g ω - m) ^ 2 = g ω ^ 2 - 2 * m * g ω + m ^ 2 := fun ω ↦ by ring
  have hint_nonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hcomb : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω + m ^ 2) P :=
    (hg2.sub (hg1.const_mul (2 * m))).add (integrable_const _)
  have heq : (∫ ω, (g ω - m) ^ 2 ∂P) = (∫ ω, g ω ^ 2 ∂P) - 2 * m * m + m ^ 2 := by
    simp_rw [hsub_sq]
    rw [integral_add (f := fun ω ↦ g ω ^ 2 - 2 * m * g ω) (g := fun _ ↦ m ^ 2)
        (hg2.sub (hg1.const_mul (2 * m))) (integrable_const _),
      integral_sub (f := fun ω ↦ g ω ^ 2) (g := fun ω ↦ 2 * m * g ω)
        hg2 (hg1.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

private theorem sq_add_le_and_ge_of_delta {a b c δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hup : c ≤ a + b) (hdn : a ≤ c + b) :
    (1 - δ) * a ^ 2 - (δ⁻¹ + 1) * b ^ 2 ≤ c ^ 2 ∧
      c ^ 2 ≤ (1 + δ) * a ^ 2 + (δ⁻¹ + 1) * b ^ 2 := by
  have h2ab : 2 * a * b ≤ δ * a ^ 2 + δ⁻¹ * b ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 =
        δ * a ^ 2 + δ⁻¹ * b ^ 2 - 2 * a * b := by
      have hs_sq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
      have hmul : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ0).ne'
      calc (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2
        _ = Real.sqrt δ ^ 2 * a ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (a * b) +
            (Real.sqrt δ)⁻¹ ^ 2 * b ^ 2 := by ring
        _ = δ * a ^ 2 + δ⁻¹ * b ^ 2 - 2 * a * b := by
            rw [inv_pow, hs_sq, hmul]; ring
    linarith
  constructor
  · rcases le_total a b with hab | hba
    · have h1 : (1 - δ) * a ^ 2 ≤ (1 - δ) * b ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hab) (by linarith)
      have h2 : (1 - δ) * b ^ 2 ≤ (δ⁻¹ + 1) * b ^ 2 := by
        have : 1 - δ ≤ δ⁻¹ + 1 := by linarith [inv_pos.mpr hδ0]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg b)
      nlinarith [sq_nonneg c]
    · have hsq : (a - b) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith [hsq, h2ab]
  · have hsq : c ^ 2 ≤ (a + b) ^ 2 := sq_le_sq' (by linarith) hup
    nlinarith [hsq, h2ab]

private theorem circular_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    IsProbabilityMeasure P ∧
      iIndepFun (fun k ω ↦ circularToRealObs α (Xtilde k ω)) P ∧
      ∀ k, HasLaw (fun ω ↦ circularToRealObs α (Xtilde k ω))
        (cauchyUHP (mobiusFromDiscUHP α hw)) P := by
  have : IsProbabilityMeasure (circularCauchyMeasure w) :=
    isProbabilityMeasure_circularCauchyMeasure hw
  exact ⟨(hlaw 0).isProbabilityMeasure,
    hind.comp (fun _ ↦ circularToRealObs α) (fun _ ↦ measurable_circularToRealObs α),
    fun k ↦ hasLaw_circularToRealObs α hw (hlaw k)⟩

/-- **Linearization MSE vanishing (Section 6.4, line 953)**:
`lim_{n → ∞} n E[‖Ŵ_n - w - φ_α'(θ) (Z_n - θ)‖²] = 0` under Eq. (4.5). -/
theorem tendsto_mul_mse_clampedCircularOneStep_linearization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP (mobiusFromDiscUHP α hw)))
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (hmem : ∀ᶠ n in atTop, MemLp
      (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP (mobiusFromDiscUHP α hw)) /
        ‖deriv f (mobiusFromDiscUHP α hw : ℂ)‖ ^ 2))) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ ω, ‖clampedCircularOneStep α U f Xtilde n ω - w -
        deriv (mobiusToDisc α) (mobiusFromDiscUHP α hw : ℂ) *
          (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω -
            (mobiusFromDiscUHP α hw : ℂ))‖ ^ 2 ∂P) atTop (𝓝 0) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  let K : ℝ := 4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
    2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2
  have hθ_ne : (θ : ℂ) ≠ starRingEnd ℂ (α : ℂ) :=
    sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg θ.im_pos.le α)
  have hK_pos : 0 < K := by
    have hd_pos : 0 < ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hθ_ne)
    dsimp [K]; positivity
  let L' : ℂ := deriv (mobiusToDisc α) (θ : ℂ)
  let L : ℝ := ‖L'‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  let R : ℕ → Ω → ℂ := fun n ω ↦
    clampedCircularOneStep α U f Xtilde n ω - w - L' * (oneStepEstimator U f X n ω - (θ : ℂ))
  let Zsq : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw_X j).aemeasurable) hmem
  have hW_Lp : ∀ n : ℕ, MemLp (clampedCircularOneStep α U f Xtilde n) 2 P := fun n ↦
    memLp_clampedCircularOneStep α hf (fun j ↦ (hlaw j).aemeasurable) n
  have hmse_Z := tendsto_mul_mse_oneStepEstimator hf θ hint2 hind_X hlaw_X hmem hvar
  rw [Metric.tendsto_nhds]
  intro δ hδ
  simp only [Real.dist_eq, sub_zero]
  let ε : ℝ := min (min 1 θ.im) (Real.sqrt (δ / (3 * (K ^ 2 + 1) * (4 * θ.im ^ 2 + 2))))
  have hε_pos : 0 < ε := lt_min (lt_min one_pos θ.im_pos) (Real.sqrt_pos.mpr (by positivity))
  have hε_le_1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_im : ε ≤ θ.im := (min_le_left _ _).trans (min_le_right _ _)
  have hε_sq_le : ε ^ 2 ≤ δ / (3 * (K ^ 2 + 1) * (4 * θ.im ^ 2 + 2)) := by
    have h1 : ε ≤ Real.sqrt (δ / (3 * (K ^ 2 + 1) * (4 * θ.im ^ 2 + 2))) := min_le_right _ _
    exact (pow_le_pow_left₀ hε_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hKε_lt : K ^ 2 * ε ^ 2 * (4 * θ.im ^ 2 + 1) < δ / 3 := by
    have h1 : K ^ 2 * ε ^ 2 * (4 * θ.im ^ 2 + 1) ≤
        K ^ 2 * (δ / (3 * (K ^ 2 + 1) * (4 * θ.im ^ 2 + 2))) * (4 * θ.im ^ 2 + 1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_sq_le (sq_nonneg K))
        (by positivity)
    have h2 : K ^ 2 * (δ / (3 * (K ^ 2 + 1) * (4 * θ.im ^ 2 + 2))) * (4 * θ.im ^ 2 + 1) =
        (δ / 3) * ((K ^ 2 / (K ^ 2 + 1)) * ((4 * θ.im ^ 2 + 1) / (4 * θ.im ^ 2 + 2))) := by
      have hden1 : K ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : 4 * θ.im ^ 2 + 2 ≠ 0 := by positivity
      field_simp [hden1, hden2]
    have hk_lt : K ^ 2 / (K ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    have him_lt : (4 * θ.im ^ 2 + 1) / (4 * θ.im ^ 2 + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have hprod_lt : (K ^ 2 / (K ^ 2 + 1)) * ((4 * θ.im ^ 2 + 1) / (4 * θ.im ^ 2 + 2)) < 1 := by
      calc (K ^ 2 / (K ^ 2 + 1)) * ((4 * θ.im ^ 2 + 1) / (4 * θ.im ^ 2 + 2))
        _ ≤ (K ^ 2 / (K ^ 2 + 1)) * 1 := mul_le_mul_of_nonneg_left him_lt.le (by positivity)
        _ = K ^ 2 / (K ^ 2 + 1) := mul_one _
        _ < 1 := hk_lt
    nlinarith [h1, h2, hprod_lt, hδ]
  obtain ⟨M, hM_pos, hM_tail⟩ := exists_setIntegral_norm_oneStepEstimator_sub_sq_le
    hf θ hint2 hind_X hlaw_X hmem hvar (by positivity : 0 < δ / (3 * ((K + L) ^ 2 + 1)))
  have hmse_bnd : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P ≤ 4 * θ.im ^ 2 + 1 :=
    (hmse_Z.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hprob_tend : Tendsto
      (fun n : ℕ ↦ P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) atTop (𝓝 0) :=
    tendsto_measureReal_oneStepEstimator_sub_gt hf θ hint2 hind_X hlaw_X hε_pos
  have hprob_lt : ∀ᶠ n : ℕ in atTop,
      ((K + L) ^ 2 * M) * P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} < δ / 3 := by
    have hmul := (tendsto_const_nhds (x := (K + L) ^ 2 * M)).mul hprob_tend
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hZ_Lp, hM_tail, hmse_bnd, hprob_lt] with n hZn hn_tail hn_mse hn_prob
  have hZ_sub_Lp : MemLp (fun ω ↦ oneStepEstimator U f X n ω - (θ : ℂ)) 2 P :=
    hZn.sub (memLp_const _)
  have hR_Lp : MemLp (R n) 2 P :=
    ((hW_Lp n).sub (memLp_const _)).sub (hZ_sub_Lp.const_mul _)
  have hR_sq_int : Integrable (fun ω ↦ (n : ℝ) * ‖R n ω‖ ^ 2) P := by
    have h0 : Integrable (fun ω ↦ ‖R n ω‖ ^ 2) P := by
      simpa [Real.rpow_two] using hR_Lp.integrable_norm_rpow'
    exact h0.const_mul (n : ℝ)
  have hZ_sq_int : Integrable (Zsq n) P := by
    have h0 : Integrable (fun ω ↦ ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2) P := by
      simpa [Real.rpow_two] using hZ_sub_Lp.integrable_norm_rpow'
    exact h0.const_mul (n : ℝ)
  let S_hi : Set Ω := {ω | M ≤ Zsq n ω}
  let S_tail : Set Ω := {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}
  have hS_hi_nm : NullMeasurableSet S_hi P :=
    nullMeasurableSet_le aemeasurable_const hZ_sq_int.aestronglyMeasurable.aemeasurable
  have hS_tail_nm : NullMeasurableSet S_tail P :=
    nullMeasurableSet_lt aemeasurable_const hZ_sub_Lp.aestronglyMeasurable.aemeasurable.norm
  have hpt : ∀ ω : Ω, (n : ℝ) * ‖R n ω‖ ^ 2 ≤
      K ^ 2 * ε ^ 2 * Zsq n ω +
        (K + L) ^ 2 * S_hi.indicator (Zsq n) ω +
        ((K + L) ^ 2 * M) * S_tail.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have h1_nn : 0 ≤ K ^ 2 * ε ^ 2 * Zsq n ω := by dsimp [Zsq]; positivity
    have h2_nn : 0 ≤ (K + L) ^ 2 * S_hi.indicator (Zsq n) ω :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ by dsimp [Zsq]; positivity) ω)
    have h3_nn : 0 ≤ ((K + L) ^ 2 * M) * S_tail.indicator (fun _ ↦ (1 : ℝ)) ω :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    by_cases hle : ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ ε
    · have hrem := norm_clampedCircularOneStep_sub_deriv_mul_le_of_le α U f Xtilde hw n ω
        (hle.trans hε_le_im)
      have hmin : min 1 ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ ε :=
        (min_le_right _ _).trans hle
      have hR_le : ‖R n ω‖ ≤ K * ε * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := by
        change ‖clampedCircularOneStep α U f Xtilde n ω - w -
            L' * (oneStepEstimator U f X n ω - (θ : ℂ))‖ ≤ _
        calc ‖clampedCircularOneStep α U f Xtilde n ω - w -
              L' * (oneStepEstimator U f X n ω - (θ : ℂ))‖
          _ ≤ K * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ *
              min 1 ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := hrem
          _ ≤ K * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ * ε :=
            mul_le_mul_of_nonneg_left hmin (mul_nonneg hK_pos.le (norm_nonneg _))
          _ = K * ε * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := by ring
      have hsq : ‖R n ω‖ ^ 2 ≤ K ^ 2 * ε ^ 2 * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hR_le 2).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
      have hmul' : (n : ℝ) * ‖R n ω‖ ^ 2 ≤ K ^ 2 * ε ^ 2 * Zsq n ω := by
        dsimp [Zsq]; linarith [hmul]
      linarith
    · have hgt : ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := lt_of_not_ge hle
      have hrem_g := norm_clampedCircularOneStep_sub_deriv_mul_le_global α U f Xtilde hw n ω
      have hR_le : ‖R n ω‖ ≤ (K + L) * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := hrem_g
      have hsq : ‖R n ω‖ ^ 2 ≤ (K + L) ^ 2 * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hR_le 2).trans_eq (by ring)
      have hmul : (n : ℝ) * ‖R n ω‖ ^ 2 ≤ (K + L) ^ 2 * Zsq n ω := by
        dsimp [Zsq]
        have := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
        linarith
      by_cases hhi : M ≤ Zsq n ω
      · have hind_hi : S_hi.indicator (Zsq n) ω = Zsq n ω := Set.indicator_of_mem hhi _
        rw [hind_hi]; linarith
      · have hlo : Zsq n ω < M := lt_of_not_ge hhi
        have hind_tail : S_tail.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem hgt _
        rw [hind_tail, mul_one]
        have hm2 : (K + L) ^ 2 * Zsq n ω ≤ (K + L) ^ 2 * M :=
          mul_le_mul_of_nonneg_left hlo.le (sq_nonneg _)
        linarith
  have hind1 : Integrable (fun ω ↦ K ^ 2 * ε ^ 2 * Zsq n ω) P := hZ_sq_int.const_mul _
  have hind2 : Integrable (fun ω ↦ (K + L) ^ 2 * S_hi.indicator (Zsq n) ω) P :=
    (hZ_sq_int.indicator₀ hS_hi_nm).const_mul _
  have hind3 : Integrable (fun ω ↦ ((K + L) ^ 2 * M) * S_tail.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator₀ hS_tail_nm).const_mul _
  have hind_eq_hi : ∫ ω, S_hi.indicator (Zsq n) ω ∂P = ∫ ω in S_hi, Zsq n ω ∂P := by
    rcases hS_hi_nm with ⟨T, hTm, hST⟩
    rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set hST), integral_indicator hTm,
      setIntegral_congr_set hST.symm]
  have hind_eq_tail :
      ∫ ω, S_tail.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S_tail := by
    rcases hS_tail_nm with ⟨T, hTm, hST⟩
    rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set hST), integral_indicator hTm,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_congr hST.symm]
  have hint_le : (n : ℝ) * ∫ ω, ‖R n ω‖ ^ 2 ∂P ≤
      K ^ 2 * ε ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) +
        (K + L) ^ 2 * (∫ ω in S_hi, Zsq n ω ∂P) + ((K + L) ^ 2 * M) * P.real S_tail := by
    have hm1 : (n : ℝ) * ∫ ω, ‖R n ω‖ ^ 2 ∂P = ∫ ω, (n : ℝ) * ‖R n ω‖ ^ 2 ∂P :=
      (integral_const_mul (n : ℝ) (fun ω ↦ ‖R n ω‖ ^ 2)).symm
    have h12 : Integrable (fun ω ↦ K ^ 2 * ε ^ 2 * Zsq n ω +
        (K + L) ^ 2 * S_hi.indicator (Zsq n) ω) P := hind1.add hind2
    have h123 : Integrable (fun ω ↦ (K ^ 2 * ε ^ 2 * Zsq n ω +
        (K + L) ^ 2 * S_hi.indicator (Zsq n) ω) +
        ((K + L) ^ 2 * M) * S_tail.indicator (fun _ ↦ (1 : ℝ)) ω) P := h12.add hind3
    have hm := integral_mono hR_sq_int h123 hpt
    have h_i1 : ∫ ω, K ^ 2 * ε ^ 2 * Zsq n ω ∂P =
        K ^ 2 * ε ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) := by
      dsimp [Zsq]
      rw [integral_const_mul, integral_const_mul]
    have h_i2 : ∫ ω, (K + L) ^ 2 * S_hi.indicator (Zsq n) ω ∂P =
        (K + L) ^ 2 * ∫ ω in S_hi, Zsq n ω ∂P := by
      rw [integral_const_mul, hind_eq_hi]
    have h_i3 : ∫ ω, ((K + L) ^ 2 * M) * S_tail.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ((K + L) ^ 2 * M) * P.real S_tail := by
      rw [integral_const_mul, hind_eq_tail]
    rw [integral_add h12 hind3, integral_add hind1 hind2, h_i1, h_i2, h_i3] at hm
    linarith [hm, hm1]
  have ht1 : K ^ 2 * ε ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) <
      δ / 3 := by
    have hm := mul_le_mul_of_nonneg_left hn_mse (by positivity : 0 ≤ K ^ 2 * ε ^ 2)
    linarith [hm, hKε_lt]
  have ht2 : (K + L) ^ 2 * (∫ ω in S_hi, Zsq n ω ∂P) < δ / 3 := by
    have hm := mul_le_mul_of_nonneg_left hn_tail (sq_nonneg (K + L))
    have hlt : (K + L) ^ 2 * (δ / (3 * ((K + L) ^ 2 + 1))) < δ / 3 := by
      have heq : (K + L) ^ 2 * (δ / (3 * ((K + L) ^ 2 + 1))) =
          (δ / 3) * ((K + L) ^ 2 / ((K + L) ^ 2 + 1)) := by
        have hden : (K + L) ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hden]
      have hfrac : (K + L) ^ 2 / ((K + L) ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr
        (lt_add_one _)
      nlinarith [heq, hfrac, hδ]
    linarith [hm, hlt]
  have hnonneg : 0 ≤ (n : ℝ) * ∫ ω, ‖R n ω‖ ^ 2 ∂P :=
    mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [abs_of_nonneg hnonneg]
  change (n : ℝ) * ∫ ω, ‖R n ω‖ ^ 2 ∂P < δ
  linarith

/-- **Theorem 5.3 exact MSE limit (`\label{Var-CR-cc}`, Section 5 & Section 6.4, line 956)**:
`lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²` under Eq. (4.5). -/
theorem tendsto_mul_mse_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP (mobiusFromDiscUHP α hw)))
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (hmem : ∀ᶠ n in atTop, MemLp
      (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP (mobiusFromDiscUHP α hw)) /
        ‖deriv f (mobiusFromDiscUHP α hw : ℂ)‖ ^ 2))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖clampedCircularOneStep α U f Xtilde n ω - w‖ ^ 2 ∂P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  let L' : ℂ := deriv (mobiusToDisc α) (θ : ℂ)
  let L : ℝ := ‖L'‖
  have hconf : 4 * θ.im ^ 2 * L ^ 2 = (1 - ‖w‖ ^ 2) ^ 2 := by
    dsimp [θ, L, L']
    rw [coe_mobiusFromDiscUHP α hw]
    exact four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq α hw
  have hZ_mse := tendsto_mul_mse_oneStepEstimator hf θ hint2 hind_X hlaw_X hmem hvar
  have hR_mse := tendsto_mul_mse_clampedCircularOneStep_linearization α hf hw hint2 hind hlaw
    hmem hvar
  have hA_lim : Tendsto
      (fun n : ℕ ↦ L ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P))
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
    have hmul := (tendsto_const_nhds (x := L ^ 2)).mul hZ_mse
    rwa [show L ^ 2 * (4 * θ.im ^ 2) = (1 - ‖w‖ ^ 2) ^ 2 by linarith] at hmul
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw_X j).aemeasurable) hmem
  have hW_Lp : ∀ n : ℕ, MemLp (clampedCircularOneStep α U f Xtilde n) 2 P := fun n ↦
    memLp_clampedCircularOneStep α hf (fun j ↦ (hlaw j).aemeasurable) n
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : ℝ := (1 - ‖w‖ ^ 2) ^ 2
  let δ : ℝ := min (ε / (4 * (V + 1))) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδV : δ * V < ε / 4 := by
    have h1 : δ ≤ ε / (4 * (V + 1)) := min_le_left _ _
    have hV_nn : 0 ≤ V := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right h1 hV_nn
    have hlt : (ε / (4 * (V + 1))) * V < ε / 4 := by
      have heq : (ε / (4 * (V + 1))) * V = (ε / 4) * (V / (V + 1)) := by
        have hden : V + 1 ≠ 0 := by positivity
        field_simp [hden]
      have hfrac : V / (V + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      nlinarith [heq, hfrac, hε]
    linarith
  have hev_A : ∀ᶠ n : ℕ in atTop,
      |L ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) - V| <
        ε / 4 := (Metric.tendsto_nhds.mp hA_lim) (ε / 4) (by positivity)
  have hev_B : ∀ᶠ n : ℕ in atTop,
      (δ⁻¹ + 1) *
          ((n : ℝ) * ∫ ω, ‖clampedCircularOneStep α U f Xtilde n ω - w -
            L' * (oneStepEstimator U f X n ω - (θ : ℂ))‖ ^ 2 ∂P) < ε / 4 := by
    have hmul := (tendsto_const_nhds (x := δ⁻¹ + 1)).mul hR_mse
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hZ_Lp, hev_A, hev_B] with n hZn hn_A hn_B
  let Wc : Ω → ℂ := fun ω ↦ clampedCircularOneStep α U f Xtilde n ω - w
  let Ac : Ω → ℂ := fun ω ↦ L' * (oneStepEstimator U f X n ω - (θ : ℂ))
  let Bc : Ω → ℂ := fun ω ↦ Wc ω - Ac ω
  have hWc_Lp : MemLp Wc 2 P := (hW_Lp n).sub (memLp_const w)
  have hAc_Lp : MemLp Ac 2 P := (hZn.sub (memLp_const (θ : ℂ))).const_mul L'
  have hBc_Lp : MemLp Bc 2 P := hWc_Lp.sub hAc_Lp
  have hWc_int : Integrable (fun ω ↦ ‖Wc ω‖ ^ 2) P := hWc_Lp.norm.integrable_sq
  have hAc_int : Integrable (fun ω ↦ ‖Ac ω‖ ^ 2) P := hAc_Lp.norm.integrable_sq
  have hBc_int : Integrable (fun ω ↦ ‖Bc ω‖ ^ 2) P := hBc_Lp.norm.integrable_sq
  have hpt_both : ∀ ω : Ω,
      (1 - δ) * ‖Ac ω‖ ^ 2 - (δ⁻¹ + 1) * ‖Bc ω‖ ^ 2 ≤ ‖Wc ω‖ ^ 2 ∧
        ‖Wc ω‖ ^ 2 ≤ (1 + δ) * ‖Ac ω‖ ^ 2 + (δ⁻¹ + 1) * ‖Bc ω‖ ^ 2 := fun ω ↦ by
    refine sq_add_le_and_ge_of_delta (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ_pos hδ_le1
      ?_ ?_
    · have h := norm_add_le (Ac ω) (Bc ω)
      simpa [Bc] using h
    · have h := norm_sub_le (Wc ω) (Bc ω)
      simpa [Bc] using h
  have hI_lo : (1 - δ) * (∫ ω, ‖Ac ω‖ ^ 2 ∂P) - (δ⁻¹ + 1) * (∫ ω, ‖Bc ω‖ ^ 2 ∂P) ≤
      ∫ ω, ‖Wc ω‖ ^ 2 ∂P := by
    have h_lo_int : Integrable (fun ω ↦ (1 - δ) * ‖Ac ω‖ ^ 2 - (δ⁻¹ + 1) * ‖Bc ω‖ ^ 2) P :=
      (hAc_int.const_mul (1 - δ)).sub (hBc_int.const_mul (δ⁻¹ + 1))
    have hm := integral_mono h_lo_int hWc_int fun ω ↦ (hpt_both ω).1
    rw [integral_sub (hAc_int.const_mul (1 - δ)) (hBc_int.const_mul (δ⁻¹ + 1)),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hI_hi : ∫ ω, ‖Wc ω‖ ^ 2 ∂P ≤
      (1 + δ) * (∫ ω, ‖Ac ω‖ ^ 2 ∂P) + (δ⁻¹ + 1) * (∫ ω, ‖Bc ω‖ ^ 2 ∂P) := by
    have h_hi_int : Integrable (fun ω ↦ (1 + δ) * ‖Ac ω‖ ^ 2 + (δ⁻¹ + 1) * ‖Bc ω‖ ^ 2) P :=
      (hAc_int.const_mul (1 + δ)).add (hBc_int.const_mul (δ⁻¹ + 1))
    have hm := integral_mono hWc_int h_hi_int fun ω ↦ (hpt_both ω).2
    rw [integral_add (hAc_int.const_mul (1 + δ)) (hBc_int.const_mul (δ⁻¹ + 1)),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have heq_A : (n : ℝ) * ∫ ω, ‖Ac ω‖ ^ 2 ∂P =
      L ^ 2 * ((n : ℝ) * ∫ ω, ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 ∂P) := by
    have heq_pt : ∀ ω : Ω, ‖Ac ω‖ ^ 2 = L ^ 2 * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ^ 2 :=
      fun ω ↦ by dsimp [Ac, L]; rw [norm_mul, mul_pow]
    simp_rw [heq_pt, integral_const_mul]; ring
  let nA : ℝ := (n : ℝ) * ∫ ω, ‖Ac ω‖ ^ 2 ∂P
  let nB : ℝ := (n : ℝ) * ∫ ω, ‖Bc ω‖ ^ 2 ∂P
  let nW : ℝ := (n : ℝ) * ∫ ω, ‖Wc ω‖ ^ 2 ∂P
  have hn_lo : nA - δ * nA - (δ⁻¹ + 1) * nB ≤ nW := by
    have hm := mul_le_mul_of_nonneg_left hI_lo (Nat.cast_nonneg n)
    have hm' : (1 - δ) * nA - (δ⁻¹ + 1) * nB ≤ nW := by dsimp [nA, nB, nW]; linarith
    rw [sub_mul, one_mul] at hm'
    exact hm'
  have hn_hi : nW ≤ nA + δ * nA + (δ⁻¹ + 1) * nB := by
    have hm := mul_le_mul_of_nonneg_left hI_hi (Nat.cast_nonneg n)
    have hm' : nW ≤ (1 + δ) * nA + (δ⁻¹ + 1) * nB := by dsimp [nA, nB, nW]; linarith
    rw [add_mul, one_mul] at hm'
    exact hm'
  have hnA_abs : |nA - V| < ε / 4 := by dsimp [nA]; rwa [heq_A]
  have hnB_lt : (δ⁻¹ + 1) * nB < ε / 4 := hn_B
  have hδnA : δ * nA < δ * V + δ * (ε / 4) := by
    have h := (abs_lt.mp hnA_abs).2
    nlinarith [hδ_pos]
  have hδε : δ * (ε / 4) ≤ ε / 4 := mul_le_of_le_one_left (by positivity) hδ_le1
  rw [Real.dist_eq, abs_lt]
  have hdiff_A := abs_lt.mp hnA_abs
  constructor
  · change -(ε) < nW - V
    linarith [hn_lo, hdiff_A.1, hδnA, hδV, hδε, hnB_lt]
  · change nW - V < ε
    linarith [hn_hi, hdiff_A.2, hδnA, hδV, hδε, hnB_lt]

/-- **Theorem 5.3 exact asymptotic variance limit (`\label{Var-CR-cc}`, Section 5 & Section 6.4)**:
`lim_{n → ∞} n Var(Ŵ_n) = (1 - ‖w‖²)²` under Eq. (4.5). -/
theorem tendsto_mul_complexVariance_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP (mobiusFromDiscUHP α hw)))
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (hmem : ∀ᶠ n in atTop, MemLp
      (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP (mobiusFromDiscUHP α hw)) /
        ‖deriv f (mobiusFromDiscUHP α hw : ℂ)‖ ^ 2))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance (clampedCircularOneStep α U f Xtilde n) P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  have hW_mse := tendsto_mul_mse_clampedCircularOneStep α hf hw hint2 hind hlaw hmem hvar
  have hR_mse := tendsto_mul_mse_clampedCircularOneStep_linearization α hf hw hint2 hind hlaw
    hmem hvar
  have hZ_mse := tendsto_mul_mse_oneStepEstimator hf θ hint2 hind_X hlaw_X hmem hvar
  have hZ_var := tendsto_mul_complexVariance_oneStepEstimator hf θ hint2 hind_X hlaw_X hmem hvar
  have hZ_Lp := eventually_memLp_oneStepEstimator hf θ (fun j ↦ (hlaw_X j).aemeasurable) hmem
  have hW_Lp : ∀ n : ℕ, MemLp (clampedCircularOneStep α U f Xtilde n) 2 P := fun n ↦
    memLp_clampedCircularOneStep α hf (fun j ↦ (hlaw j).aemeasurable) n
  have hZ_bias : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ‖(∫ ω, oneStepEstimator U f X n ω ∂P) - (θ : ℂ)‖ ^ 2) atTop (𝓝 0) := by
    have hdiff := hZ_mse.sub hZ_var
    rw [sub_self] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [hZ_Lp] with n hZn
    have hdec := integral_norm_sub_sq_eq_complexVariance_add hZn (θ : ℂ)
    have hmul := congrArg (fun t : ℝ ↦ (n : ℝ) * t) hdec
    linarith
  have hW_bias : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ‖(∫ ω, clampedCircularOneStep α U f Xtilde n ω ∂P) - w‖ ^ 2) atTop (𝓝 0) := by
    let L' : ℂ := deriv (mobiusToDisc α) (θ : ℂ)
    let L : ℝ := ‖L'‖
    have hupper : Tendsto (fun n : ℕ ↦
        2 * L ^ 2 * ((n : ℝ) * ‖(∫ ω, oneStepEstimator U f X n ω ∂P) - (θ : ℂ)‖ ^ 2) +
          2 * ((n : ℝ) * ∫ ω, ‖clampedCircularOneStep α U f Xtilde n ω - w -
            L' * (oneStepEstimator U f X n ω - (θ : ℂ))‖ ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := 2 * L ^ 2)).mul hZ_bias).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hR_mse)
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) ?_ hupper
    filter_upwards [hZ_Lp] with n hZn
    let mW : ℂ := ∫ ω, clampedCircularOneStep α U f Xtilde n ω ∂P
    let mZ : ℂ := ∫ ω, oneStepEstimator U f X n ω ∂P
    let R : Ω → ℂ := fun ω ↦
      clampedCircularOneStep α U f Xtilde n ω - w - L' * (oneStepEstimator U f X n ω - (θ : ℂ))
    have hW_int : Integrable (clampedCircularOneStep α U f Xtilde n) P :=
      (hW_Lp n).integrable one_le_two
    have hZ_int : Integrable (oneStepEstimator U f X n) P := hZn.integrable one_le_two
    have hZ_sub_int : Integrable (fun ω ↦ oneStepEstimator U f X n ω - (θ : ℂ)) P :=
      hZ_int.sub (integrable_const _)
    have hm_eq : mW - w = L' * (mZ - (θ : ℂ)) + ∫ ω, R ω ∂P := by
      have hid : (fun ω ↦ L' * (oneStepEstimator U f X n ω - (θ : ℂ)) + R ω) =
          fun ω ↦ clampedCircularOneStep α U f Xtilde n ω - w := by
        ext ω; dsimp [R]; ring
      have hL_int : Integrable (fun ω ↦ L' * (oneStepEstimator U f X n ω - (θ : ℂ))) P :=
        hZ_sub_int.const_mul L'
      have hR_int : Integrable R P := ((hW_int.sub (integrable_const w)).sub hL_int)
      have h1 : ∫ ω, (L' * (oneStepEstimator U f X n ω - (θ : ℂ)) + R ω) ∂P =
          L' * (mZ - (θ : ℂ)) + ∫ ω, R ω ∂P := by
        rw [integral_add hL_int hR_int, integral_const_mul,
          integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul]
      have h2 : ∫ ω, (clampedCircularOneStep α U f Xtilde n ω - w) ∂P = mW - w := by
        rw [integral_sub hW_int (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [hid, h2] at h1
      exact h1
    have hnorm_le : ‖mW - w‖ ≤ L * ‖mZ - (θ : ℂ)‖ + ∫ ω, ‖R ω‖ ∂P := by
      rw [hm_eq]
      calc ‖L' * (mZ - (θ : ℂ)) + ∫ ω, R ω ∂P‖
        _ ≤ ‖L' * (mZ - (θ : ℂ))‖ + ‖∫ ω, R ω ∂P‖ := norm_add_le _ _
        _ ≤ L * ‖mZ - (θ : ℂ)‖ + ∫ ω, ‖R ω‖ ∂P := by
          rw [norm_mul]; exact add_le_add_right (norm_integral_le_integral_norm R) _
    have hR_Lp : MemLp R 2 P :=
      ((hW_Lp n).sub (memLp_const _)).sub ((hZn.sub (memLp_const _)).const_mul _)
    have hR_norm_Lp : MemLp (fun ω ↦ ‖R ω‖) 2 P := hR_Lp.norm
    have hjensen : (∫ ω, ‖R ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂P := by
      simpa using integral_sq_ge_sq_integral hR_norm_Lp
    have hsq1 : ‖mW - w‖ ^ 2 ≤ 2 * (L * ‖mZ - (θ : ℂ)‖) ^ 2 + 2 * (∫ ω, ‖R ω‖ ∂P) ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h2 : (L * ‖mZ - (θ : ℂ)‖ + ∫ ω, ‖R ω‖ ∂P) ^ 2 ≤
          2 * (L * ‖mZ - (θ : ℂ)‖) ^ 2 + 2 * (∫ ω, ‖R ω‖ ∂P) ^ 2 := by
        nlinarith [sq_nonneg (L * ‖mZ - (θ : ℂ)‖ - ∫ ω, ‖R ω‖ ∂P)]
      exact hp.trans h2
    have hsq2 : ‖mW - w‖ ^ 2 ≤ 2 * L ^ 2 * ‖mZ - (θ : ℂ)‖ ^ 2 + 2 * ∫ ω, ‖R ω‖ ^ 2 ∂P := by
      linarith [hsq1, hjensen, show (L * ‖mZ - (θ : ℂ)‖) ^ 2 = L ^ 2 * ‖mZ - (θ : ℂ)‖ ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hsq2 (Nat.cast_nonneg n)
    linarith
  have hdiff := hW_mse.sub hW_bias
  rw [sub_zero] at hdiff
  refine hdiff.congr fun n ↦ ?_
  have hdec := integral_norm_sub_sq_eq_complexVariance_add (hW_Lp n) w
  have hmul := congrArg (fun t : ℝ ↦ (n : ℝ) * t) hdec
  linarith

/-- **Theorem 5.3 `limsup` inequality (`\label{Var-CR-cc}`, line 452)**:
`limsup_{n → ∞} ((n : ℝ) * complexVariance (clampedCircularOneStep α U f Xtilde n) P) ≤`
`(1 - ‖w‖²)²`. -/
theorem limsup_mul_complexVariance_clampedCircularOneStep_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP (mobiusFromDiscUHP α hw)))
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (hmem : ∀ᶠ n in atTop, MemLp
      (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP (mobiusFromDiscUHP α hw)) /
        ‖deriv f (mobiusFromDiscUHP α hw : ℂ)‖ ^ 2))) :
    atTop.limsup (fun n : ℕ ↦ (n : ℝ) * complexVariance (clampedCircularOneStep α U f Xtilde n) P) ≤
      (1 - ‖w‖ ^ 2) ^ 2 :=
  (tendsto_mul_complexVariance_clampedCircularOneStep
    α hf hw hint2 hind hlaw hmem hvar).limsup_eq.le

/-- **Theorem 5.3 (`\label{Var-CR-cc}`, combined printed statement)**:
`limsup_{n → ∞} n Var(Ŵ_n) ≤ (1 - ‖w‖²)²` and `lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²`. -/
theorem var_efficiency_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hint2 : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ 2) (cauchyUHP (mobiusFromDiscUHP α hw)))
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (hmem : ∀ᶠ n in atTop, MemLp
      (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) 2 P)
    (hvar : Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator U f (fun k ω ↦ circularToRealObs α (Xtilde k ω)) n) P) atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP (mobiusFromDiscUHP α hw)) /
        ‖deriv f (mobiusFromDiscUHP α hw : ℂ)‖ ^ 2))) :
    atTop.limsup (fun n : ℕ ↦ (n : ℝ) * complexVariance (clampedCircularOneStep α U f Xtilde n) P) ≤
        (1 - ‖w‖ ^ 2) ^ 2 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖clampedCircularOneStep α U f Xtilde n ω - w‖ ^ 2 ∂P)
        atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) :=
  ⟨limsup_mul_complexVariance_clampedCircularOneStep_le α hf hw hint2 hind hlaw hmem hvar,
    tendsto_mul_mse_clampedCircularOneStep α hf hw hint2 hind hlaw hmem hvar⟩

/-- Unconditional Theorem 5.3 MSE efficiency (`lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²`)
for `shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem tendsto_mul_mse_clampedCircularOneStep_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {γ : ℂ} (hγ : γ ∈ closedUHP) {w : ℂ} (hw : w ∈ openUnitDisc)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * ∫ ω,
          ‖clampedCircularOneStep α (shiftedLogDomain γ) (shiftedLogGen γ) Xtilde n ω - w‖ ^ 2 ∂P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_mse_clampedCircularOneStep α (isQuasiArithmeticGenerator_shiftedLogGen hγ) hw
    (integrable_norm_sq_shiftedLogGen hγ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedLogGen hγ hind_X hlaw_X)
    (tendsto_mul_complexVariance_shiftedLogGen hγ hind_X hlaw_X)

/-- Unconditional Theorem 5.3 variance efficiency (`lim_{n → ∞} n Var(Ŵ_n) = (1 - ‖w‖²)²`)
for `shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem tendsto_mul_complexVariance_clampedCircularOneStep_shiftedLogGen {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (α : ℍ) {γ : ℂ} (hγ : γ ∈ closedUHP) {w : ℂ}
    (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          complexVariance
            (clampedCircularOneStep α (shiftedLogDomain γ) (shiftedLogGen γ) Xtilde n) P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_complexVariance_clampedCircularOneStep α
    (isQuasiArithmeticGenerator_shiftedLogGen hγ) hw (integrable_norm_sq_shiftedLogGen hγ θ)
    hind hlaw (eventually_memLp_quasiArithEstimator_shiftedLogGen hγ hind_X hlaw_X)
    (tendsto_mul_complexVariance_shiftedLogGen hγ hind_X hlaw_X)

/-- Unconditional Theorem 5.3 MSE efficiency (`lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²`)
for `cayleyGen β` (`β : ℍ`). -/
theorem tendsto_mul_mse_clampedCircularOneStep_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α β : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * ∫ ω,
          ‖clampedCircularOneStep α {z : ℂ | -(3 * β.im / 4) < z.im}
            (cayleyGen β) Xtilde n ω - w‖ ^ 2 ∂P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_mse_clampedCircularOneStep α (isQuasiArithmeticGenerator_cayleyGen β) hw
    (integrable_norm_sq_cayleyGen β θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_cayleyGen β hind_X hlaw_X)
    (tendsto_mul_complexVariance_cayleyGen β hind_X hlaw_X)

/-- Unconditional Theorem 5.3 variance efficiency (`lim_{n → ∞} n Var(Ŵ_n) = (1 - ‖w‖²)²`)
for `cayleyGen β` (`β : ℍ`). -/
theorem tendsto_mul_complexVariance_clampedCircularOneStep_cayleyGen {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (α β : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          complexVariance
            (clampedCircularOneStep α {z : ℂ | -(3 * β.im / 4) < z.im}
              (cayleyGen β) Xtilde n) P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_complexVariance_clampedCircularOneStep α
    (isQuasiArithmeticGenerator_cayleyGen β) hw (integrable_norm_sq_cayleyGen β θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_cayleyGen β hind_X hlaw_X)
    (tendsto_mul_complexVariance_cayleyGen β hind_X hlaw_X)

/-- Unconditional Theorem 5.3 MSE efficiency (`lim_{n → ∞} n E[‖Ŵ_n - w‖²] = (1 - ‖w‖²)²`)
for `shiftedInvGen γ` (`γ : ℍ`). -/
theorem tendsto_mul_mse_clampedCircularOneStep_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α γ : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * ∫ ω,
          ‖clampedCircularOneStep α {z : ℂ | -(3 * γ.im / 4) < z.im}
            (shiftedInvGen γ) Xtilde n ω - w‖ ^ 2 ∂P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_mse_clampedCircularOneStep α (isQuasiArithmeticGenerator_shiftedInvGen γ) hw
    (integrable_norm_sq_shiftedInvGen γ θ) hind hlaw
    (eventually_memLp_quasiArithEstimator_shiftedInvGen γ hind_X hlaw_X)
    (tendsto_mul_complexVariance_shiftedInvGen γ hind_X hlaw_X)

/-- Unconditional Theorem 5.3 variance efficiency (`lim_{n → ∞} n Var(Ŵ_n) = (1 - ‖w‖²)²`)
for `shiftedInvGen γ` (`γ : ℍ`). -/
theorem tendsto_mul_complexVariance_clampedCircularOneStep_shiftedInvGen {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (α γ : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          complexVariance
            (clampedCircularOneStep α {z : ℂ | -(3 * γ.im / 4) < z.im}
              (shiftedInvGen γ) Xtilde n) P)
      atTop (𝓝 ((1 - ‖w‖ ^ 2) ^ 2)) := by
  rcases circular_setup α hw hind hlaw with ⟨_, hind_X, hlaw_X⟩
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  exact tendsto_mul_complexVariance_clampedCircularOneStep α
    (isQuasiArithmeticGenerator_shiftedInvGen γ) hw (integrable_norm_sq_shiftedInvGen γ θ)
    hind hlaw (eventually_memLp_quasiArithEstimator_shiftedInvGen γ hind_X hlaw_X)
    (tendsto_mul_complexVariance_shiftedInvGen γ hind_X hlaw_X)

end Papers.arxiv_2104_06112
