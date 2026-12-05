module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SicOrder.Basic
public import Papers.arxiv_2103_08871.AchievableRate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Monoid

/-!
# DAC Resolution Monotonicity, Infinite-Bit Convergence, and Path-Loss Model

This module formalizes the analytical properties established in the Abstract and Section V of Dai,
Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`), together with an intended-domain joint
non-vacuity witness on Section V's multi-user massive MIMO system configuration:

1. **Strict DAC resolution scaling**: `aqnmDistortionFactor` is strictly decreasing in the number
   of DAC quantization bits $b \in \mathbb{N}$ (`aqnmDistortionFactor_strictAnti`), and
   `aqnmLinearGain` $\alpha(b) = 1 - \rho(b)$ is strictly increasing (`aqnmLinearGain_strictMono`)
   with $\alpha(b) < 1$ for every finite $b$.
2. **Monotonicity of closed-form SINR and achievable rates in DAC bits**: `closedFormSINR`,
   `closedFormUserRate`, and `closedFormSumRate` are strictly increasing on $\alpha \in [0, 1]$
   under positive transmit power, AWGN variance, and path losses
   (`strictMonoOn_closedFormSINR_gain`), inducing strict monotonicity in the DAC bit resolution
   $b \in \mathbb{N}$ (`closedFormUserRate_strictMono_bits`, `closedFormSumRate_strictMono_bits`).
3. **Ideal infinite-resolution DAC benchmark and $b \to \infty$ convergence**: `idealDACSINR`,
   `idealDACUserRate`, and `idealDACSumRate` capture the ideal perfect-DAC limit ($\alpha = 1$,
   $I_k^{\mathrm{DAC}} = 0$); every finite bit depth $b$ achieves strictly smaller rate
   (`closedFormUserRate_lt_idealDACUserRate`, `closedFormSumRate_lt_idealDACSumRate`), and as
   $b \to \infty$, both per-user and sum closed-form rates converge to their ideal perfect-DAC
   benchmarks (`tendsto_closedFormUserRate_atTop_idealDACUserRate`,
   `tendsto_closedFormSumRate_atTop_idealDACSumRate`).
4. **Large-scale distance-dependent path-loss model**: `largeScalePathLoss`
   $PL(D) = PL_0 (D / D_0)^{-\kappa}$ (via `InformationTheory.largeScalePathLoss`) satisfies
   reference normalization at $D = D_0$, strict positivity, and strict antitone decay in link
   distance $D > 0$.
5. **Intended-domain joint non-vacuity**: `sectionV_joint_nonvacuity` instantiates Theorem 1,
   ergodic-rate integrability, continuous and discrete RIS phase optimization (including
   discrete-below-continuous global optimum ordering), clamped (`adaptivePSOTrajectory`) and literal
   unclamped Algorithm 2 (`unclampedAdaptivePSOTrajectory`) adaptive PSO monotonicity, and
   DAC-resolution convergence simultaneously on Section V's concrete massive MIMO parameters
   ($M = 64, N = 16, K = 6, B = 2, K_G = 1, K_k = 10$).

## Main declarations

* `Papers.arxiv_2103_08871.aqnmDistortionFactor_strictAnti` and
  `Papers.arxiv_2103_08871.aqnmLinearGain_strictMono`.
* `Papers.arxiv_2103_08871.strictMonoOn_closedFormSINR_gain`,
  `Papers.arxiv_2103_08871.closedFormUserRate_mono_bits`,
  `Papers.arxiv_2103_08871.closedFormSumRate_mono_bits`,
  `Papers.arxiv_2103_08871.closedFormUserRate_strictMono_bits`, and
  `Papers.arxiv_2103_08871.closedFormSumRate_strictMono_bits`.
* `Papers.arxiv_2103_08871.idealDACSINR`,
  `Papers.arxiv_2103_08871.idealDACUserRate`,
  `Papers.arxiv_2103_08871.idealDACSumRate`,
  `Papers.arxiv_2103_08871.closedFormSumRate_lt_idealDACSumRate`,
  `Papers.arxiv_2103_08871.tendsto_closedFormUserRate_atTop_idealDACUserRate`, and
  `Papers.arxiv_2103_08871.tendsto_closedFormSumRate_atTop_idealDACSumRate`.
* `Papers.arxiv_2103_08871.largeScalePathLoss` and
  `Papers.arxiv_2103_08871.largeScalePathLoss_strictAntiOn`.
* `Papers.arxiv_2103_08871.sectionV_joint_nonvacuity`.

## Source correspondence

* Section II, Table I & asymptotic AQNM law (`IRS-DAC.tex:246–263`):
  `aqnmDistortionFactor_strictAnti` and `aqnmLinearGain_strictMono`.
* Abstract & Section V, Fig. 3 discussion (``, `IRS-DAC.tex:92, 686–698`):
  `closedFormUserRate_strictMono_bits`, `closedFormSumRate_strictMono_bits`, `idealDACSINR`,
  `idealDACUserRate`, `idealDACSumRate`, `closedFormSumRate_lt_idealDACSumRate`,
  `tendsto_closedFormUserRate_atTop_idealDACUserRate`, and
  `tendsto_closedFormSumRate_atTop_idealDACSumRate`.
* Section V, Eq. (25) (`IRS-DAC.tex:659–665`, large-scale path-loss model):
  `largeScalePathLoss`, `largeScalePathLoss_pos`, and `largeScalePathLoss_strictAntiOn`.
* Section V simulation benchmark (`IRS-DAC.tex:666–670`, $M = 64, N = 16, K = 6, B = 2, b = 1,
  K_G = 1, K_k = 10$): `sectionV_joint_nonvacuity`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix Topology

/-! ### Strict Monotonicity of AQNM Distortion and Linear Gain -/

/-- One-step strict decrease `aqnmDistortionFactor (b + 1) < aqnmDistortionFactor b` across both
the Table I tabulated regime (`0 ≤ b ≤ 5`) and the exponential AQNM regime (`b ≥ 6`). -/
theorem aqnmDistortionFactor_succ_lt (b : ℕ) :
    aqnmDistortionFactor (b + 1) < aqnmDistortionFactor b := by
  match b with
  | 0 => norm_num [aqnmDistortionFactor_zero, aqnmDistortionFactor_one]
  | 1 => norm_num [aqnmDistortionFactor_one, aqnmDistortionFactor_two]
  | 2 => norm_num [aqnmDistortionFactor_two, aqnmDistortionFactor_three]
  | 3 => norm_num [aqnmDistortionFactor_three, aqnmDistortionFactor_four]
  | 4 => norm_num [aqnmDistortionFactor_four, aqnmDistortionFactor_five]
  | 5 =>
    rw [aqnmDistortionFactor_of_six_le (by norm_num : 6 ≤ (6 : ℕ)), aqnmDistortionFactor_five]
    have hsqrt : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpref : Real.sqrt 3 * Real.pi / 2 < 4 := by
      have hmul : Real.sqrt 3 * Real.pi < 2 * 4 :=
        mul_lt_mul'' hsqrt hpi (Real.sqrt_nonneg 3) Real.pi_pos.le
      linarith
    have hpow : (2 : ℝ) ^ (-(2 * ((6 : ℕ) : ℝ))) = 1 / 4096 := by norm_num
    rw [hpow]
    linarith
  | n + 6 =>
    rw [aqnmDistortionFactor_of_six_le (by omega : 6 ≤ n + 7),
      aqnmDistortionFactor_of_six_le (by omega : 6 ≤ n + 6)]
    have hpref_pos : 0 < Real.sqrt 3 * Real.pi / 2 := by positivity
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    push_cast
    linarith

/-- The AQNM distortion factor `ρ(b)` is strictly decreasing in the DAC quantization bit resolution
`b : ℕ`. -/
theorem aqnmDistortionFactor_strictAnti : StrictAnti aqnmDistortionFactor :=
  strictAnti_nat_of_succ_lt aqnmDistortionFactor_succ_lt

/-- The AQNM linear gain `α(b) = 1 - ρ(b)` is strictly increasing in the DAC quantization bit
resolution `b : ℕ`. -/
theorem aqnmLinearGain_strictMono : StrictMono aqnmLinearGain := by
  intro b₁ b₂ hb
  rw [aqnmLinearGain_def, aqnmLinearGain_def]
  linarith [aqnmDistortionFactor_strictAnti hb]

/-- For every finite bit resolution `b : ℕ` (including `b = 0`), `aqnmLinearGain b < 1`. -/
theorem aqnmLinearGain_lt_one_all (b : ℕ) : aqnmLinearGain b < 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num [aqnmLinearGain_def]
  · exact aqnmLinearGain_lt_one hb

/-! ### Monotonicity of Closed-Form SINR and Rates with Respect to DAC Resolution -/

@[simp]
private lemma closedFormSINR_gain_zero {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ) (β : Fin K → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) :
    closedFormSINR M N P 0 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k = 0 := by
  rw [closedFormSINR_def, dacNoisePowerTerm_def]
  simp

private lemma closedFormSINR_eq_div_alpha_sq {K : ℕ} (M N : ℕ) (P : ℝ) {α : ℝ} (hα : 0 < α)
    (σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      (P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
        (P * ∑ i ∈ Finset.univ.erase k,
            interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
              (φ_u k) (φ_u i) θ +
          P * ((1 - α) / α) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k +
          (σ_sq / α ^ 2) * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  have hαne : α ≠ 0 := hα.ne'
  rw [closedFormSINR_def, dacNoisePowerTerm_def]
  field_simp [hαne]

/-- Under positive dimensions, transmit power `P > 0`, AWGN variance `σ_sq > 0`, and path losses
`ε, β_j > 0`, `closedFormSINR` is strictly increasing in the AQNM linear gain `α ∈ [0, 1]`. -/
theorem strictMonoOn_closedFormSINR_gain {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    StrictMonoOn
      (fun α ↦ closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)
      (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hS : 0 < signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ :=
    signalPowerTerm_pos hM hN hε (hβ k) hKG (hKu k) spacingRatio φ_r (φ_u k) θ
  have hI : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
        (φ_u k) (φ_u i) θ :=
    Finset.sum_nonneg fun i _ ↦
      interferencePowerTerm_nonneg M N hε.le (hβ_nn k) (hβ_nn i) hKG (hKu k) (hKu i)
        spacingRatio φ_r (φ_u k) (φ_u i) θ
  have hC : 0 ≤ dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k :=
    dacQuantNoiseCoeff_nonneg M N hε.le hβ_nn hKG hKu spacingRatio φ_r φ_u θ k
  have hN_awgn : 0 < awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ :=
    awgnNoiseTerm_pos hM hN hK hε hβ hKG hKu spacingRatio φ_r φ_u θ
  have hα₂_pos : 0 < α₂ := lt_of_le_of_lt hα₁.1 hlt
  rcases eq_or_lt_of_le hα₁.1 with rfl | hα₁_pos
  · rw [closedFormSINR_gain_zero, closedFormSINR_def]
    have hdac := dacNoisePowerTerm_nonneg M N hα₂.1 hα₂.2 hε.le hβ_nn hKG hKu
      spacingRatio φ_r φ_u θ k
    exact div_pos (by positivity)
      (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (by positivity) hI) (mul_nonneg hP.le hdac))
        (mul_pos hσ hN_awgn))
  · rw [closedFormSINR_eq_div_alpha_sq M N P hα₁_pos,
      closedFormSINR_eq_div_alpha_sq M N P hα₂_pos]
    have hfrac_le : (1 - α₂) / α₂ ≤ (1 - α₁) / α₁ := by
      have h1 : (1 - α₂) / α₂ = 1 / α₂ - 1 := by field_simp [hα₂_pos.ne']
      have h2 : (1 - α₁) / α₁ = 1 / α₁ - 1 := by field_simp [hα₁_pos.ne']
      rw [h1, h2]
      linarith [one_div_lt_one_div_of_lt hα₁_pos hlt]
    have hdac_le :
        P * ((1 - α₂) / α₂) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k ≤
          P * ((1 - α₁) / α₁) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_le hP.le) hC
    have hsq_lt : α₁ ^ 2 < α₂ ^ 2 := sq_lt_sq' (by linarith) hlt
    have hawgn_lt :
        (σ_sq / α₂ ^ 2) * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ <
          (σ_sq / α₁ ^ 2) * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hσ (sq_pos_of_pos hα₁_pos) hsq_lt) hN_awgn
    have h1_α₂ : 0 ≤ (1 - α₂) / α₂ := div_nonneg (sub_nonneg.mpr hα₂.2) hα₂_pos.le
    have hden₂_pos : 0 <
        P * ∑ i ∈ Finset.univ.erase k,
            interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
              (φ_u k) (φ_u i) θ +
          P * ((1 - α₂) / α₂) * dacQuantNoiseCoeff M N ε β K_G K_u spacingRatio φ_r φ_u θ k +
          (σ_sq / α₂ ^ 2) * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hP.le hI) (mul_nonneg (mul_nonneg hP.le h1_α₂) hC))
        (mul_pos (div_pos hσ (sq_pos_of_pos hα₂_pos)) hN_awgn)
    exact div_lt_div_of_pos_left (mul_pos hP hS) hden₂_pos (by linarith)

/-- Non-strict monotonicity of `closedFormSINR` on `α ∈ [0, 1]` when `0 ≤ P` and `0 < σ_sq`. -/
theorem monotoneOn_closedFormSINR_gain {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    MonotoneOn
      (fun α ↦ closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)
      (Set.Icc 0 1) := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · intro α₁ _ α₂ _ _
    dsimp only
    rw [closedFormSINR_def, closedFormSINR_def]
    simp
  · exact (strictMonoOn_closedFormSINR_gain hM hN hK hP_pos hσ hε hβ hKG hKu
      spacingRatio φ_r φ_u θ k).monotoneOn

/-- Strict monotonicity of `closedFormUserRate` with respect to the DAC quantization bit resolution
`b : ℕ` when `P > 0` and `σ_sq > 0`. -/
theorem closedFormUserRate_strictMono_bits {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    StrictMono (fun b : ℕ ↦
      closedFormUserRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  intro b₁ b₂ hb
  dsimp only
  rw [closedFormUserRate_def, closedFormUserRate_def]
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hsinr_lt := strictMonoOn_closedFormSINR_gain hM hN hK hP hσ hε hβ hKG hKu
    spacingRatio φ_r φ_u θ k
    ⟨aqnmLinearGain_nonneg b₁, aqnmLinearGain_le_one b₁⟩
    ⟨aqnmLinearGain_nonneg b₂, aqnmLinearGain_le_one b₂⟩
    (aqnmLinearGain_strictMono hb)
  have hsinr_nn := closedFormSINR_nonneg M N hP.le (aqnmLinearGain_nonneg b₁)
    (aqnmLinearGain_le_one b₁) hσ.le hε.le hβ_nn hKG hKu spacingRatio φ_r φ_u θ k
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- Strict monotonicity of `closedFormSumRate` with respect to the DAC quantization bit resolution
`b : ℕ` when `P > 0` and `σ_sq > 0`. -/
theorem closedFormSumRate_strictMono_bits {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    StrictMono (fun b : ℕ ↦
      closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  intro b₁ b₂ hb
  dsimp only
  rw [closedFormSumRate_def, closedFormSumRate_def]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    closedFormUserRate_strictMono_bits hM hN hK hP hσ hε hβ hKG hKu spacingRatio φ_r φ_u θ k hb

/-- Monotonicity of `closedFormUserRate` in `b : ℕ` when `0 ≤ P` and `0 < σ_sq`. -/
theorem closedFormUserRate_mono_bits {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    Monotone (fun b : ℕ ↦
      closedFormUserRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  intro b₁ b₂ hb
  dsimp only
  rw [closedFormUserRate_def, closedFormUserRate_def]
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hle : aqnmLinearGain b₁ ≤ aqnmLinearGain b₂ := aqnmLinearGain_strictMono.monotone hb
  have hsinr_le := monotoneOn_closedFormSINR_gain hM hN hK hP hσ hε hβ hKG hKu
    spacingRatio φ_r φ_u θ k
    ⟨aqnmLinearGain_nonneg b₁, aqnmLinearGain_le_one b₁⟩
    ⟨aqnmLinearGain_nonneg b₂, aqnmLinearGain_le_one b₂⟩ hle
  have hsinr_nn := closedFormSINR_nonneg M N hP (aqnmLinearGain_nonneg b₁)
    (aqnmLinearGain_le_one b₁) hσ.le hε.le hβ_nn hKG hKu spacingRatio φ_r φ_u θ k
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Monotonicity of `closedFormSumRate` in `b : ℕ` when `0 ≤ P` and `0 < σ_sq`. -/
theorem closedFormSumRate_mono_bits {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    Monotone (fun b : ℕ ↦
      closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  intro b₁ b₂ hb
  dsimp only
  rw [closedFormSumRate_def, closedFormSumRate_def]
  exact Finset.sum_le_sum fun k _ ↦
    closedFormUserRate_mono_bits hM hN hK hP hσ hε hβ hKG hKu spacingRatio φ_r φ_u θ k hb

/-! ### Ideal Infinite-Resolution DAC Benchmark and `b → ∞` Convergence -/

/-- Ideal perfect-DAC effective SINR (`α = 1`, zero quantization noise `I_k^{DAC} = 0`). -/
def idealDACSINR {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  (P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
    (P * ∑ i ∈ Finset.univ.erase k,
        interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
          (φ_u k) (φ_u i) θ +
      σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ)

/-- Ideal perfect-DAC per-user closed-form achievable rate (`b → ∞` benchmark). -/
def idealDACUserRate {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  Real.logb 2 (1 + idealDACSINR M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)

/-- Ideal perfect-DAC downlink sum achievable rate across all `K` users (`b → ∞` benchmark). -/
def idealDACSumRate {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, idealDACUserRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k

/-- At unit AQNM gain `α = 1`, `closedFormSINR` coincides with `idealDACSINR`. -/
@[simp]
theorem closedFormSINR_one_eq_idealDACSINR {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ) (β : Fin K → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) :
    closedFormSINR M N P 1 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      idealDACSINR M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  rw [closedFormSINR_def, dacNoisePowerTerm_def]
  simp [idealDACSINR]

/-- At unit AQNM gain `α = 1`, `closedFormUserRate` coincides with `idealDACUserRate`. -/
@[simp]
theorem closedFormUserRate_one_eq_idealDACUserRate {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ)
    (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ)
    (θ : Fin N → ℝ) (k : Fin K) :
    closedFormUserRate M N P 1 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      idealDACUserRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  rw [closedFormUserRate_def, closedFormSINR_one_eq_idealDACSINR]
  rfl

/-- At unit AQNM gain `α = 1`, `closedFormSumRate` coincides with `idealDACSumRate`. -/
@[simp]
theorem closedFormSumRate_one_eq_idealDACSumRate {K : ℕ} (M N : ℕ) (P σ_sq ε : ℝ)
    (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ)
    (θ : Fin N → ℝ) :
    closedFormSumRate M N P 1 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ =
      idealDACSumRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ := by
  rw [closedFormSumRate_def, idealDACSumRate]
  exact Finset.sum_congr rfl fun k _ ↦
    closedFormUserRate_one_eq_idealDACUserRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k

/-- Every finite DAC resolution `b : ℕ` achieves strictly smaller per-user rate than the ideal
infinite-resolution DAC benchmark when `P > 0` and `σ_sq > 0`. -/
theorem closedFormUserRate_lt_idealDACUserRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (b : ℕ) (k : Fin K) :
    closedFormUserRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k <
      idealDACUserRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
  rw [← closedFormUserRate_one_eq_idealDACUserRate, closedFormUserRate_def, closedFormUserRate_def]
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hsinr_lt := strictMonoOn_closedFormSINR_gain hM hN hK hP hσ hε hβ hKG hKu
    spacingRatio φ_r φ_u θ k
    ⟨aqnmLinearGain_nonneg b, aqnmLinearGain_le_one b⟩ ⟨zero_le_one, le_rfl⟩
    (aqnmLinearGain_lt_one_all b)
  have hsinr_nn := closedFormSINR_nonneg M N hP.le (aqnmLinearGain_nonneg b)
    (aqnmLinearGain_le_one b) hσ.le hε.le hβ_nn hKG hKu spacingRatio φ_r φ_u θ k
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- Every finite DAC resolution `b : ℕ` achieves strictly smaller sum rate than the ideal
infinite-resolution DAC benchmark when `P > 0` and `σ_sq > 0`. -/
theorem closedFormSumRate_lt_idealDACSumRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (b : ℕ) :
    closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ <
      idealDACSumRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ := by
  rw [closedFormSumRate_def, idealDACSumRate]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    closedFormUserRate_lt_idealDACUserRate hM hN hK hP hσ hε hβ hKG hKu spacingRatio φ_r φ_u θ b k

/-- As the DAC resolution `b → ∞`, the closed-form per-user achievable rate converges to the ideal
perfect-DAC rate `idealDACUserRate`. -/
theorem tendsto_closedFormUserRate_atTop_idealDACUserRate
    {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    Tendsto (fun b : ℕ ↦
      closedFormUserRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)
      atTop (nhds (idealDACUserRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)) := by
  rw [← closedFormUserRate_one_eq_idealDACUserRate]
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hintf : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
        (φ_u k) (φ_u i) θ :=
    Finset.sum_nonneg fun i _ ↦
      interferencePowerTerm_nonneg M N hε.le (hβ_nn k) (hβ_nn i) hKG (hKu k) (hKu i)
        spacingRatio φ_r (φ_u k) (φ_u i) θ
  have hawgn : 0 < awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ :=
    awgnNoiseTerm_pos hM hN hK hε hβ hKG hKu spacingRatio φ_r φ_u θ
  have hden1_pos : 0 <
      (1 : ℝ) ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
          interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
            (φ_u k) (φ_u i) θ +
        P * dacNoisePowerTerm M N 1 ε β K_G K_u spacingRatio φ_r φ_u θ k +
        σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ := by
    have hdac1 : dacNoisePowerTerm M N 1 ε β K_G K_u spacingRatio φ_r φ_u θ k = 0 := by
      rw [dacNoisePowerTerm_def]
      ring
    rw [hdac1]
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hσ hawgn)
  have hnum_cont : Continuous (fun α : ℝ ↦
      α ^ 2 * P * signalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) := by
    fun_prop
  have hden_cont : Continuous (fun α : ℝ ↦
      α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
          interferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
            (φ_u k) (φ_u i) θ +
        P * dacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
        σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
    simp_rw [dacNoisePowerTerm_def]
    fun_prop
  have hsinr_contAt : ContinuousAt (fun α : ℝ ↦
      closedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) 1 := by
    simp_rw [closedFormSINR_def]
    exact hnum_cont.continuousAt.div hden_cont.continuousAt hden1_pos.ne'
  have h1_pos : 0 < 1 + closedFormSINR M N P 1 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k := by
    have hnn := closedFormSINR_nonneg M N hP zero_le_one le_rfl hσ.le hε.le hβ_nn hKG hKu
      spacingRatio φ_r φ_u θ k
    linarith
  have hsinr_lim : Tendsto (fun b : ℕ ↦
      closedFormSINR M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)
      atTop (nhds (closedFormSINR M N P 1 σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)) :=
    hsinr_contAt.tendsto.comp tendsto_aqnmLinearGain_atTop
  simp_rw [closedFormUserRate_def, Real.logb]
  exact ((tendsto_const_nhds.add hsinr_lim).log h1_pos.ne').div_const (Real.log 2)

/-- As the DAC resolution `b → ∞`, the closed-form sum achievable rate converges to the ideal
perfect-DAC sum rate `idealDACSumRate`. -/
theorem tendsto_closedFormSumRate_atTop_idealDACSumRate
    {K M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    {P σ_sq ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hε : 0 < ε) (hβ : ∀ j, 0 < β j)
    (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) :
    Tendsto (fun b : ℕ ↦
      closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ)
      atTop (nhds (idealDACSumRate M N P σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ)) := by
  simp_rw [closedFormSumRate_def]
  rw [idealDACSumRate]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    tendsto_closedFormUserRate_atTop_idealDACUserRate hM hN hK hP hσ hε hβ hKG hKu
      spacingRatio φ_r φ_u θ k

/-! ### Large-Scale Distance-Dependent Path-Loss Model (Eq. 25) -/

/-- Large-scale distance-dependent path loss `PL(D) = PL₀ * (D / D₀) ^ (-κ)` for reference path
loss `PL₀` at reference distance `D₀`, link length `D`, and path-loss exponent `κ`, expressed via
`InformationTheory.largeScalePathLoss`. -/
def largeScalePathLoss (PL₀ D D₀ κ : ℝ) : ℝ :=
  InformationTheory.largeScalePathLoss PL₀ (D / D₀) κ

/-- Definitional unfolding of `largeScalePathLoss`. -/
theorem largeScalePathLoss_def (PL₀ D D₀ κ : ℝ) :
    largeScalePathLoss PL₀ D D₀ κ = PL₀ * (D / D₀) ^ (-κ) := by
  exact InformationTheory.largeScalePathLoss_def PL₀ (D / D₀) κ

/-- At the reference distance `D = D₀ > 0`, `largeScalePathLoss PL₀ D₀ D₀ κ = PL₀`. -/
@[simp]
theorem largeScalePathLoss_self {D₀ : ℝ} (hD₀ : 0 < D₀) (PL₀ κ : ℝ) :
    largeScalePathLoss PL₀ D₀ D₀ κ = PL₀ := by
  rw [largeScalePathLoss_def, div_self hD₀.ne', Real.one_rpow, mul_one]

/-- Strict positivity of `largeScalePathLoss` for positive `PL₀`, `D`, and `D₀`. -/
theorem largeScalePathLoss_pos {PL₀ D D₀ : ℝ} (hPL₀ : 0 < PL₀) (hD : 0 < D) (hD₀ : 0 < D₀)
    (κ : ℝ) :
    0 < largeScalePathLoss PL₀ D D₀ κ := by
  exact InformationTheory.largeScalePathLoss_pos hPL₀ (div_pos hD hD₀) κ

/-- Strict antitone decay of `largeScalePathLoss` in link distance `D ∈ (0, ∞)` when `PL₀ > 0`,
`D₀ > 0`, and path-loss exponent `κ > 0`. -/
theorem largeScalePathLoss_strictAntiOn {PL₀ D₀ κ : ℝ}
    (hPL₀ : 0 < PL₀) (hD₀ : 0 < D₀) (hκ : 0 < κ) :
    StrictAntiOn (fun D ↦ largeScalePathLoss PL₀ D D₀ κ) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  dsimp only
  rw [largeScalePathLoss_def, largeScalePathLoss_def]
  refine mul_lt_mul_of_pos_left ?_ hPL₀
  have h1 : 0 < D₁ / D₀ := div_pos hD₁ hD₀
  have h2 : 0 < D₂ / D₀ := div_pos hD₂ hD₀
  have hdiv_lt : D₁ / D₀ < D₂ / D₀ := div_lt_div_of_pos_right hlt hD₀
  rw [Real.rpow_neg h2.le, Real.rpow_neg h1.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1 κ) (Real.rpow_lt_rpow h1.le hdiv_lt hκ)

/-! ### Section V Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on Section V's multi-user massive MIMO and PSO benchmark
configuration (`M = 64` BS antennas, `N = 16` RIS elements, `K = 6` users, `B = 2` discrete RIS
phase bits, `L = 100` PSO particles, `v_max = paperMaxVelocity = 2π`, `c₁ = c₂ = 1.49`, initial
inertia state `st₀ = ⟨0.9, 0⟩`, `K_G = 1`, `K_k = 10`, half-wavelength spacing `d / λ = 1 / 2`,
and distance-based path losses from `largeScalePathLoss` with `PL₀ = 10 ^ (-3)`, `D₀ = 1`,
`κ = 2.8`), certifying simultaneously:
1. $L^1$ integrability of the exact ergodic per-user rate integrand for every DAC bit depth
   $b \in \mathbb{N}$;
2. Theorem 1's identity between `mullenZhangApproxUserRate` on `canonicalScatteringMeasure 64 16 6`
   and `closedFormUserRate`;
3. Attainment of global sum-rate maximizers over both `continuousPhaseSet 16` and
   `discretePhaseSet 16 2`;
4. Nonempty feasible swarm initialization together with monotone sum-rate ascent, continuous and
   discrete `gbest` feasibility, and inertia-interval `[0.1, 1.1]` invariance along
   `adaptivePSOTrajectory`;
5. Strict monotonicity of `closedFormSumRate` in the DAC bit depth $b \in \mathbb{N}$, strict
   positivity at $b = 1$, and convergence to `idealDACSumRate` as $b \to \infty$;
6. Discrete-below-continuous global optimum ordering between `discretePhaseSet 16 2` and
   `continuousPhaseSet 16` for every $b \in \mathbb{N}$;
7. Monotone sum-rate ascent and continuous/discrete `gbest` feasibility along the literal unclamped
   Algorithm 2 trajectory `unclampedAdaptivePSOTrajectory` for every $b \in \mathbb{N}$. -/
theorem sectionV_joint_nonvacuity :
    let M : ℕ := 64
    let N : ℕ := 16
    let K : ℕ := 6
    let B : ℕ := 2
    let L : ℕ := 100
    let st₀ : AdaptiveInertiaRule := { ω := 9 / 10, c := 0 }
    let PL₀ : ℝ := (1 / 1000 : ℝ)
    let ε : ℝ := largeScalePathLoss PL₀ (Real.sqrt 29) 1 (14 / 5)
    let β : Fin K → ℝ := fun _ ↦ largeScalePathLoss PL₀ (Real.sqrt 156029) 1 (14 / 5)
    let K_G : ℝ := 1
    let K_u : Fin K → ℝ := fun _ ↦ 10
    let P : ℝ := 1
    let σ_sq : ℝ := (10 : ℝ) ^ (-13.4 : ℝ)
    let d_lam : ℝ := 1 / 2
    let φ_r : ℝ := Real.pi / 6
    let φ_t : ℝ := Real.pi / 4
    let φ_u : Fin K → ℝ := fun k ↦ (k : ℝ) * (Real.pi / 6)
    (∀ (b : ℕ) (θ : Fin N → ℝ) (k : Fin K),
      Integrable (fun ω ↦
        Real.logb 2 (1 + conditionalSINR P (aqnmLinearGain b) σ_sq
          (realizedCascadedF ε β K_G K_u d_lam φ_r φ_t φ_u θ
            (canonicalGtilde ω) (canonicalHtilde ω)) k))
        (canonicalScatteringMeasure M N K)) ∧
    (∀ (b : ℕ) (θ : Fin N → ℝ) (k : Fin K),
      mullenZhangApproxUserRate (canonicalScatteringMeasure M N K)
          P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_t φ_u θ
          canonicalGtilde canonicalHtilde k =
        closedFormUserRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u θ k) ∧
    (∃ θ_c ∈ continuousPhaseSet N,
      IsMaxOn (closedFormSumRate M N P (aqnmLinearGain 1) σ_sq ε β K_G K_u d_lam φ_r φ_u)
        (continuousPhaseSet N) θ_c) ∧
    (∃ θ_d ∈ discretePhaseSet N B,
      IsMaxOn (closedFormSumRate M N P (aqnmLinearGain 1) σ_sq ε β K_G K_u d_lam φ_r φ_u)
        (discretePhaseSet N B) θ_d) ∧
    ((∃ X₀ : Fin L → Fin N → ℝ, ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) ∧
      ∀ (b : ℕ) (r₁ r₂ : ℕ → Fin L → ℝ) {X₀ : Fin L → Fin N → ℝ},
        (∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) →
        ∀ (V₀ : Fin L → Fin N → ℝ),
        let R_sum := closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u
        Monotone (fun t ↦ R_sum
          (adaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
            r₁ r₂ X₀ V₀ st₀ t).1.gbest) ∧
        (∀ t : ℕ, (adaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
            r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈ continuousPhaseSet N) ∧
        (∀ t : ℕ, circleQuantizedPSOPhase N B
          (adaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
            r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈ discretePhaseSet N B) ∧
        (∀ t : ℕ, (adaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
            r₁ r₂ X₀ V₀ st₀ t).2.ω ∈ Set.Icc (1 / 10) (11 / 10))) ∧
    (∀ θ : Fin N → ℝ,
      0 < closedFormSumRate M N P (aqnmLinearGain 1) σ_sq ε β K_G K_u d_lam φ_r φ_u θ ∧
      StrictMono (fun b : ℕ ↦
        closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u θ) ∧
      Tendsto (fun b : ℕ ↦
        closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u θ)
        atTop (nhds (idealDACSumRate M N P σ_sq ε β K_G K_u d_lam φ_r φ_u θ))) ∧
    (∀ b : ℕ,
      ∃ θ_c ∈ continuousPhaseSet N, ∃ θ_d ∈ discretePhaseSet N B,
        IsMaxOn (closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u)
          (continuousPhaseSet N) θ_c ∧
        IsMaxOn (closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u)
          (discretePhaseSet N B) θ_d ∧
        closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u θ_d ≤
          closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u θ_c) ∧
    (∀ (b : ℕ) (r₁ r₂ : ℕ → Fin L → ℝ) {X₀ : Fin L → Fin N → ℝ},
      (∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) →
      ∀ (V₀ : Fin L → Fin N → ℝ),
      let R_sum := closedFormSumRate M N P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u
      Monotone (fun t ↦ R_sum
        (unclampedAdaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
          r₁ r₂ X₀ V₀ st₀ t).1.gbest) ∧
      (∀ t : ℕ, (unclampedAdaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
          r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈ continuousPhaseSet N) ∧
      (∀ t : ℕ, circleQuantizedPSOPhase N B
        (unclampedAdaptivePSOTrajectory R_sum paperMaxVelocity (149 / 100) (149 / 100)
          r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈ discretePhaseSet N B)) := by
  intro M N K B L st₀ PL₀ ε β K_G K_u P σ_sq d_lam φ_r φ_t φ_u
  have hM : 0 < M := by decide
  have hN : 0 < N := by decide
  have hK : 0 < K := by decide
  have hP : 0 < P := by norm_num [P]
  have hσ : 0 < σ_sq := Real.rpow_pos_of_pos (by norm_num) (-13.4 : ℝ)
  have hε : 0 < ε :=
    largeScalePathLoss_pos (by norm_num [PL₀]) (Real.sqrt_pos.mpr (by norm_num))
      zero_lt_one (14 / 5)
  have hβ : ∀ j : Fin K, 0 < β j := fun _ ↦
    largeScalePathLoss_pos (by norm_num [PL₀]) (Real.sqrt_pos.mpr (by norm_num))
      zero_lt_one (14 / 5)
  have hKG : 0 ≤ K_G := by norm_num [K_G]
  have hKu : ∀ j : Fin K, 0 ≤ K_u j := fun _ ↦ by norm_num [K_u]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b θ k
    exact integrable_ergodicUserRate_integrand hP.le (aqnmLinearGain_nonneg b)
      (aqnmLinearGain_le_one b) hσ ε β K_G K_u d_lam φ_r φ_t φ_u θ
      (hasLaw_canonicalGtildeVec M N K) (hasLaw_canonicalHtilde_apply M N K) k
  · intro b θ k
    exact canonical_mullenZhangApproxUserRate_eq_closedFormUserRate
      P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_t φ_u θ
      hε.le (fun j ↦ (hβ j).le) hKG hKu k
  · exact exists_isMaxOn_closedFormSumRate_continuousPhaseSet
      hM hN hK hP.le (aqnmLinearGain_nonneg 1) (aqnmLinearGain_le_one 1) hσ
      hε hβ hKG hKu d_lam φ_r φ_u
  · exact exists_isMaxOn_closedFormSumRate_discretePhaseSet
      M N B P (aqnmLinearGain 1) σ_sq ε β K_G K_u d_lam φ_r φ_u
  · refine ⟨⟨fun _ _ ↦ 0, fun _ ↦ mem_continuousPhaseSet_iff.mpr fun _ ↦
        ⟨le_rfl, Real.two_pi_pos.le⟩⟩, ?_⟩
    intro b r₁ r₂ X₀ hX₀ V₀
    have hpso := monotone_adaptivePSO_closedFormSumRate (M := M) B P (aqnmLinearGain b) σ_sq ε β
      K_G K_u d_lam φ_r φ_u paperMaxVelocity (149 / 100) (149 / 100) r₁ r₂ hX₀ V₀ st₀
    have hω₀ : st₀.ω ∈ Set.Icc (1 / 10) (11 / 10) := ⟨by norm_num [st₀], by norm_num [st₀]⟩
    exact ⟨hpso.1, hpso.2.1, hpso.2.2,
      adaptivePSOTrajectory_ω_mem_Icc _ paperMaxVelocity (149 / 100) (149 / 100) r₁ r₂ X₀ V₀ hω₀⟩
  · intro θ
    have hsm := closedFormSumRate_strictMono_bits hM hN hK hP hσ hε hβ hKG hKu d_lam φ_r φ_u θ
    have h0 : closedFormSumRate M N P (aqnmLinearGain 0) σ_sq ε β K_G K_u d_lam φ_r φ_u θ = 0 := by
      have hg0 : aqnmLinearGain 0 = 0 := by norm_num [aqnmLinearGain_def]
      rw [hg0, closedFormSumRate_def]
      simp_rw [closedFormUserRate_def, closedFormSINR_gain_zero]
      simp [Real.logb_one]
    have hpos1 : 0 < closedFormSumRate M N P (aqnmLinearGain 1) σ_sq ε β K_G K_u d_lam φ_r φ_u θ :=
      by linarith [hsm zero_lt_one]
    exact ⟨hpos1, hsm,
      tendsto_closedFormSumRate_atTop_idealDACSumRate
        hM hN hK hP.le hσ hε hβ hKG hKu d_lam φ_r φ_u θ⟩
  · intro b
    obtain ⟨θ_c, hθ_c_mem, hθ_c_max⟩ := exists_isMaxOn_closedFormSumRate_continuousPhaseSet
      hM hN hK hP.le (aqnmLinearGain_nonneg b) (aqnmLinearGain_le_one b) hσ
      hε hβ hKG hKu d_lam φ_r φ_u
    obtain ⟨θ_d, hθ_d_mem, hθ_d_max⟩ := exists_isMaxOn_closedFormSumRate_discretePhaseSet
      M N B P (aqnmLinearGain b) σ_sq ε β K_G K_u d_lam φ_r φ_u
    exact ⟨θ_c, hθ_c_mem, θ_d, hθ_d_mem, hθ_c_max, hθ_d_max,
      isMaxOn_closedFormSumRate_discretePhaseSet_le_continuousPhaseSet hθ_d_mem hθ_c_max⟩
  · intro b r₁ r₂ X₀ hX₀ V₀
    have hpso := monotone_unclampedAdaptivePSO_closedFormSumRate (M := M) B P (aqnmLinearGain b)
      σ_sq ε β K_G K_u d_lam φ_r φ_u paperMaxVelocity (149 / 100) (149 / 100) r₁ r₂ hX₀ V₀ st₀
    exact ⟨hpso.1, hpso.2.1, hpso.2.2⟩

end Papers.arxiv_2103_08871

end
