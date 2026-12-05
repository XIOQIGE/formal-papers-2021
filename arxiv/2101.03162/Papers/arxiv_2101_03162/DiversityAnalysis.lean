module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03162.ConvolutionAsymptotics
public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.HighSNRIntegrals
public import Papers.arxiv_2101_03162.SmallGainAsymptotics
public import Papers.arxiv_2101_03162.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine

/-!
# High-SNR Multi-Bit BER, Diversity Order, Coding Gain, and Quantization Penalty

Formalizes Section 4 (`RIS_TWCL.tex` lines 253–348, `\label{fx}`,
`\label{pe2}`, `\label{pe5}`, Proposition 2, Eqs. (24), (27), (30)–(32)) of Trigui, Agbogla,
Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with
Phase Errors* (`arXiv:2101.03162v1`), under standard Lean axioms (`combinedAmplitudePDF`,
`sqrtSNRPDF`, `asympBER_multiBit`, `diversityOrder`, `codingGain`, `asympBER_infiniteRes`,
`quantizationPenalty`, literal printed-formula comparisons, and $N = 5$ witnesses). Literal
Eq. (24) has $2$ and $\ln(\rho x)^N$ (negative for odd $N$, $x < \rho^{-1}$, off by $(-2)^N$);
literal Eqs. (27) and (31) have $2\sqrt{\pi}(N + 1)$ instead of $4 N \sqrt{\pi}$ (factor
$(N + 1)/(2 N)$ for $N \ge 2$); literal Eq. (32) inherits $(N + 1)/(2 N)$ at $L = 2$ and omits
$N$ for $L > 2$.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2101_03162

private lemma tan_pi_div_pos_of_gt_two {L : ℝ} (hL : 2 < L) : 0 < Real.tan (Real.pi / L) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos (by linarith))
    (div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL)
private lemma multiBit_pre_pos (N : ℕ) {L : ℝ} (hL : 2 < L) :
    0 < (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N :=
  pow_pos (div_pos (mul_pos (mul_pos two_pos (by linarith)) (tan_pi_div_pos_of_gt_two hL))
    Real.pi_pos) N
private lemma multiBit_core_pos {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 1 < ρ) :
    0 < (Real.log ρ) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ))) := by
  have := Real.log_pos hρ; have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ)); positivity
private lemma rpow_neg_inv_mul_rpow {C ρ d : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hd : d ≠ 0) :
    (C ^ (-1 / d) * ρ) ^ (-d) = C * ρ ^ (-d) := by
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hC _).le hρ.le, ← Real.rpow_mul hC.le,
    show (-1 / d) * -d = 1 by field_simp [hd], Real.rpow_one]

/-! ### Section 1: Combined-amplitude and square-root SNR densities -/

/-- PDF of the combined RIS channel amplitude for `L > 2` via `N`-fold convolution. -/
def combinedAmplitudePDF (L : ℝ) (N : ℕ) (y : ℝ) : ℝ := iterPositiveConv (elementGainPDF L) N y
/-- Defining equation for `combinedAmplitudePDF`. -/
theorem combinedAmplitudePDF_def (L : ℝ) (N : ℕ) (y : ℝ) :
    combinedAmplitudePDF L N y = iterPositiveConv (elementGainPDF L) N y := (rfl)
/-- Borel measurability of `combinedAmplitudePDF L N`. -/
@[fun_prop] theorem measurable_combinedAmplitudePDF (L : ℝ) (N : ℕ) :
    Measurable (combinedAmplitudePDF L N) := funext (combinedAmplitudePDF_def L N) ▸
  measurable_iterPositiveConv (measurable_elementGainPDF L) N
/-- Nonnegativity of `combinedAmplitudePDF L N` for `2 < L`. -/
theorem combinedAmplitudePDF_nonneg {L : ℝ} (hL : 2 < L) (N : ℕ) (y : ℝ) :
    0 ≤ combinedAmplitudePDF L N y := iterPositiveConv_nonneg (elementGainPDF_nonneg hL) N y
/-- Vanishing of `combinedAmplitudePDF L N` on `(-∞, 0]`. -/
@[simp] theorem combinedAmplitudePDF_of_nonpos (L : ℝ) (N : ℕ) {y : ℝ} (hy : y ≤ 0) :
    combinedAmplitudePDF L N y = 0 :=
  iterPositiveConv_of_nonpos (fun _ hz ↦ elementGainPDF_of_nonpos hz) N hy
/-- Unit normalization of `combinedAmplitudePDF L N` on `(0, ∞)` for `2 < L` and `1 ≤ N`. -/
theorem integral_Ioi_combinedAmplitudePDF_eq_one {L : ℝ} (hL : 2 < L) {N : ℕ} (hN : 1 ≤ N) :
    ∫ y in Set.Ioi (0 : ℝ), combinedAmplitudePDF L N y = 1 :=
  integral_Ioi_iterPositiveConv_eq_one (measurable_elementGainPDF L) (elementGainPDF_nonneg hL)
    (fun _ hz ↦ elementGainPDF_of_nonpos hz) (integral_Ioi_elementGainPDF_eq_one hL) hN
/-- PDF of the square-root instantaneous SNR `sqrtSNR ρ ...` at `ρ > 0` for `L > 2`. -/
def sqrtSNRPDF (L ρ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 < ρ then (Real.sqrt ρ)⁻¹ * combinedAmplitudePDF L N (x / Real.sqrt ρ) else 0
/-- Defining equation for `sqrtSNRPDF`. -/
theorem sqrtSNRPDF_def (L ρ : ℝ) (N : ℕ) (x : ℝ) : sqrtSNRPDF L ρ N x =
    if 0 < ρ then (Real.sqrt ρ)⁻¹ * combinedAmplitudePDF L N (x / Real.sqrt ρ) else 0 := (rfl)
/-- Evaluation of `sqrtSNRPDF` for `0 < ρ`. -/
@[simp] theorem sqrtSNRPDF_of_pos {L ρ : ℝ} (N : ℕ) (hρ : 0 < ρ) (x : ℝ) :
    sqrtSNRPDF L ρ N x = (Real.sqrt ρ)⁻¹ * combinedAmplitudePDF L N (x / Real.sqrt ρ) := by
  rw [sqrtSNRPDF_def, ite_eq_left hρ]
/-- Vanishing of `sqrtSNRPDF` for `ρ ≤ 0`. -/
@[simp] theorem sqrtSNRPDF_of_nonpos {L ρ : ℝ} (N : ℕ) (hρ : ρ ≤ 0) (x : ℝ) :
    sqrtSNRPDF L ρ N x = 0 := by rw [sqrtSNRPDF_def, ite_eq_right (not_lt.mpr hρ)]
/-- Borel measurability of `sqrtSNRPDF L ρ N`. -/
@[fun_prop] theorem measurable_sqrtSNRPDF (L ρ : ℝ) (N : ℕ) : Measurable (sqrtSNRPDF L ρ N) := by
  rw [funext (sqrtSNRPDF_def L ρ N)]; by_cases hρ : 0 < ρ <;> simp only [hρ, ite_true, ite_false]
  · exact measurable_const.mul
      ((measurable_combinedAmplitudePDF L N).comp (measurable_id.div_const _))
  · exact measurable_const
/-- Nonnegativity of `sqrtSNRPDF L ρ N` for `2 < L`. -/
theorem sqrtSNRPDF_nonneg {L : ℝ} (hL : 2 < L) (ρ : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ sqrtSNRPDF L ρ N x := by
  rw [sqrtSNRPDF_def]; split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ρ)) (combinedAmplitudePDF_nonneg hL N _)
  · exact le_rfl

/-- Exact law of `combinedAmplitude` in a multi-bit (`2 < L`) RIS channel with `1 ≤ N`. -/
theorem hasLaw_combinedAmplitude_multiBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hN : 1 ≤ N)
    [ch : IsRISPhaseErrorChannel P L h g θ] : ProbabilityTheory.HasLaw
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))
      (volume.withDensity fun y ↦ ENNReal.ofReal (combinedAmplitudePDF L N y)) P := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦
    elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  have hsum := hasLaw_sum_iterPositiveConv (measurable_elementGainPDF L)
    (elementGainPDF_nonneg hL) (fun _ hz ↦ elementGainPDF_of_nonpos hz)
    (integral_Ioi_elementGainPDF_eq_one hL) hN
    (by simpa [Z, elementGain_def] using
      iIndepFun_elementGain (P := P) (L := L) (h := h) (g := g) (θ := θ))
    fun i ↦ ⟨(proposition1_hasPDF_channel_elementGain
      (P := P) (h := h) (g := g) (θ := θ) hL i).1.aemeasurable,
      (proposition1_hasPDF_channel_elementGain (P := P) (h := h) (g := g) (θ := θ) hL i).2⟩
  rwa [show (fun ω ↦ ∑ i, Z i ω) = fun ω ↦
      combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) from
    funext fun ω ↦ by simp [Z, combinedAmplitude_def]] at hsum
/-- `HasPDF` characterization of `combinedAmplitude` for `2 < L` and `1 ≤ N`. -/
theorem hasPDF_combinedAmplitude_multiBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hN : 1 ≤ N)
    [ch : IsRISPhaseErrorChannel P L h g θ] : MeasureTheory.HasPDF
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) P ∧
      P.map (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) =
        volume.withDensity fun y ↦ ENNReal.ofReal (combinedAmplitudePDF L N y) :=
  let hlaw := hasLaw_combinedAmplitude_multiBit (P := P) (h := h) (g := g) (θ := θ) hL hN
  ⟨TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_combinedAmplitudePDF L N).ennreal_ofReal.aemeasurable hlaw, hlaw.map_eq⟩

/-- Exact law of `sqrtSNR` in a multi-bit (`2 < L`) RIS channel for `1 ≤ N` and `0 < ρ`. -/
theorem hasLaw_sqrtSNR_multiBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hN : 1 ≤ N) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P L h g θ] : ProbabilityTheory.HasLaw
      (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))
      (volume.withDensity fun x ↦ ENNReal.ofReal (sqrtSNRPDF L ρ N x)) P := by
  have hsqrt := Real.sqrt_pos.mpr hρ
  let Y : Ω → ℝ := fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)
  have hlawY := hasLaw_combinedAmplitude_multiBit (P := P) (h := h) (g := g) (θ := θ) hL hN
  have hae : (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) =ᵐ[P]
      fun ω ↦ 0 + Real.sqrt ρ * Y ω := by
    filter_upwards [ae_sqrtSNR_eq hρ.le hL.le (P := P) (h := h) (g := g) (θ := θ)] with ω hω
    simpa [Y, zero_add] using hω
  have hmeas : Measurable (fun y : ℝ ↦ 0 + Real.sqrt ρ * y) := by fun_prop
  refine ⟨(hmeas.comp_aemeasurable hlawY.aemeasurable).congr hae.symm, ?_⟩
  rw [Measure.map_congr hae]; change P.map ((fun y : ℝ ↦ 0 + Real.sqrt ρ * y) ∘ Y) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlawY.aemeasurable, hlawY.map_eq,
    TauCeti.Probability.map_affine_withDensity_volume (a := 0) (b := Real.sqrt ρ) _ hsqrt.ne']
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hsqrt, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt.le)]; simp only [sqrtSNRPDF_of_pos N hρ]
/-- `HasPDF` characterization of `sqrtSNR` for `2 < L`, `1 ≤ N`, and `0 < ρ`. -/
theorem hasPDF_sqrtSNR_multiBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hN : 1 ≤ N) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P L h g θ] : MeasureTheory.HasPDF
      (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) P ∧
      P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (sqrtSNRPDF L ρ N x) :=
  let hlaw := hasLaw_sqrtSNR_multiBit (P := P) (h := h) (g := g) (θ := θ) hL hN hρ
  ⟨TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_sqrtSNRPDF L ρ N).ennreal_ofReal.aemeasurable hlaw, hlaw.map_eq⟩
/-- Repaired small-argument asymptotic of `sqrtSNRPDF` as `x → 0+` for `2 < L`, `0 < ρ`,
`1 ≤ N`. -/
theorem tendsto_sqrtSNRPDF_div_nhdsGT_zero {L ρ : ℝ} {N : ℕ}
    (hL : 2 < L) (hρ : 0 < ρ) (hN : 1 ≤ N) : Tendsto (fun x : ℝ ↦ sqrtSNRPDF L ρ N x /
      ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) * (-Real.log (x / Real.sqrt ρ)) ^ N /
        Real.Gamma (2 * (N : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C₀, hC₀, happrox⟩ := exists_abs_elementGainPDF_sub_le hL
  have hsqrt := Real.sqrt_pos.mpr hρ
  have hcont : ContinuousAt (fun x : ℝ ↦ x / Real.sqrt ρ) 0 := by fun_prop
  have hscale : Tendsto (fun x : ℝ ↦ x / Real.sqrt ρ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact div_pos hx hsqrt)
  refine ((tendsto_iterPositiveConv_div_nhdsGT_zero (measurable_elementGainPDF L)
    (asympCoeff_pos hL) hC₀ happrox hN).comp hscale).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _; dsimp only [Function.comp_apply]
  rw [sqrtSNRPDF_of_pos N hρ, combinedAmplitudePDF_def,
    show (asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) * (-Real.log (x / Real.sqrt ρ)) ^ N /
        Real.Gamma (2 * (N : ℝ)) = (Real.sqrt ρ)⁻¹ * ((asympCoeff L) ^ N /
        Real.Gamma (2 * (N : ℝ)) * (x / Real.sqrt ρ) ^ (2 * N - 1) *
          (-Real.log (x / Real.sqrt ρ)) ^ N) by
      rw [div_pow, div_pow, ← show (Real.sqrt ρ) ^ (2 * N - 1) * Real.sqrt ρ = ρ ^ N by
        rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega, pow_mul, Real.sq_sqrt hρ.le]]
      field_simp [hsqrt.ne'],
    mul_div_mul_left _ _ (inv_ne_zero hsqrt.ne')]
/-- Literal printed small-argument square-root SNR PDF formula. -/
def literalSqrtSNRPDF (L ρ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (2 * L * Real.tan (Real.pi / L) / (ρ * Real.pi)) ^ N *
    (x ^ (2 * N - 1) * (Real.log (ρ * x)) ^ N / Real.Gamma (2 * (N : ℝ)))
/-- Defining equation for `literalSqrtSNRPDF`. -/
theorem literalSqrtSNRPDF_def (L ρ : ℝ) (N : ℕ) (x : ℝ) : literalSqrtSNRPDF L ρ N x =
    (2 * L * Real.tan (Real.pi / L) / (ρ * Real.pi)) ^ N *
      (x ^ (2 * N - 1) * (Real.log (ρ * x)) ^ N / Real.Gamma (2 * (N : ℝ))) := (rfl)
/-- For odd `N`, `2 < L`, `0 < ρ`, and `0 < x < ρ⁻¹`, `literalSqrtSNRPDF L ρ N x < 0`. -/
theorem literalSqrtSNRPDF_neg_of_odd {L ρ x : ℝ} {N : ℕ} (hN : Odd N)
    (hL : 2 < L) (hρ : 0 < ρ) (hx0 : 0 < x) (hx1 : x < ρ⁻¹) :
    literalSqrtSNRPDF L ρ N x < 0 := by
  have := tan_pi_div_pos_of_gt_two hL; have : 0 < L := by linarith
  have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN.pos
  have hG := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))
  have hrx : ρ * x < 1 := (mul_lt_mul_of_pos_left hx1 hρ).trans_eq (mul_inv_cancel₀ hρ.ne')
  rw [literalSqrtSNRPDF_def]; exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hx0 _) (hN.pow_neg (Real.log_neg (mul_pos hρ hx0) hrx))) hG)
/-- `sqrtSNRPDF L ρ N x / literalSqrtSNRPDF L ρ N x → (-2 : ℝ) ^ N` as `x → 0+`. -/
theorem tendsto_sqrtSNRPDF_div_literalSqrtSNRPDF {L ρ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hL : 2 < L) (hρ : 0 < ρ) : Tendsto (fun x : ℝ ↦
      sqrtSNRPDF L ρ N x / literalSqrtSNRPDF L ρ N x) (𝓝[>] 0) (𝓝 ((-2 : ℝ) ^ N)) := by
  have := tan_pi_div_pos_of_gt_two hL; have : 0 < L := by linarith
  have hsqrt := Real.sqrt_pos.mpr hρ
  have hnl : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.log (Real.sqrt ρ) / (-Real.log x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hnl)
  have h2 : Tendsto (fun x : ℝ ↦ -1 + Real.log ρ / (-Real.log x)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add (tendsto_const_nhds.div_atTop hnl)
  have hmul := ((h1.div h2 (by norm_num)).pow N).const_mul ((2 : ℝ) ^ N)
  rw [show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, ← mul_pow,
    show (2 : ℝ) * (-1) = -2 by norm_num] at hmul
  have hratio : Tendsto (fun x : ℝ ↦ ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) *
      (-Real.log (x / Real.sqrt ρ)) ^ N / Real.Gamma (2 * (N : ℝ))) /
      literalSqrtSNRPDF L ρ N x) (𝓝[>] 0) (𝓝 ((-2 : ℝ) ^ N)) := by
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr hρ))] with x hx
    have hrx : ρ * x < 1 := (mul_lt_mul_of_pos_left (hx.2.trans_le (min_le_right _ _))
      hρ).trans_eq (mul_inv_cancel₀ hρ.ne')
    have hlogx : Real.log x ≠ 0 := (Real.log_neg hx.1 (hx.2.trans_le (min_le_left _ _))).ne
    have hlogrx : Real.log (ρ * x) ≠ 0 := (Real.log_neg (mul_pos hρ hx.1) hrx).ne
    have hG := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))).ne'
    have hpre : (2 * L * Real.tan (Real.pi / L) / (ρ * Real.pi)) ^ N ≠ 0 := by positivity
    dsimp only [Pi.div_apply]; rw [literalSqrtSNRPDF_def, show asympCoeff L / ρ =
        2 * (2 * L * Real.tan (Real.pi / L) / (ρ * Real.pi)) by rw [asympCoeff_def]; ring,
      mul_pow, ← show -Real.log (x / Real.sqrt ρ) / Real.log (ρ * x) =
        (1 + Real.log (Real.sqrt ρ) / (-Real.log x)) / (-1 + Real.log ρ / (-Real.log x)) by
        rw [show -Real.log (x / Real.sqrt ρ) = (-Real.log x) * (1 + Real.log (Real.sqrt ρ) /
            (-Real.log x)) by rw [Real.log_div hx.1.ne' hsqrt.ne']; field_simp [hlogx]; ring,
          show Real.log (ρ * x) = (-Real.log x) * (-1 + Real.log ρ / (-Real.log x)) by
            rw [Real.log_mul hρ.ne' hx.1.ne']; field_simp [hlogx]; ring,
          mul_div_mul_left _ _ (neg_ne_zero.mpr hlogx)], div_pow]
    field_simp [hG, pow_ne_zero (2 * N - 1) hx.1.ne', hpre, pow_ne_zero N hlogrx]
  have hprod := (tendsto_sqrtSNRPDF_div_nhdsGT_zero hL hρ hN).mul hratio; rw [one_mul] at hprod
  refine hprod.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hsqrt] with x hx
  have hlog_div : Real.log (x / Real.sqrt ρ) ≠ 0 :=
    (Real.log_neg (div_pos hx.1 hsqrt) ((div_lt_one hsqrt).mpr hx.2)).ne
  exact div_mul_div_cancel₀ (div_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero N (div_pos (asympCoeff_pos hL) hρ).ne') (pow_ne_zero (2 * N - 1) hx.1.ne'))
    (pow_ne_zero N (neg_ne_zero.mpr hlog_div)))
    (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))).ne')
/-- For `1 ≤ N`, `(-2 : ℝ) ^ N ≠ 1`. -/
theorem neg_two_pow_ne_one {N : ℕ} (hN : 1 ≤ N) : (-2 : ℝ) ^ N ≠ 1 := by
  intro h; have h1 := congrArg abs h; rw [abs_pow, abs_neg, abs_of_pos two_pos, abs_one] at h1
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by simpa using pow_le_pow_right₀ one_le_two hN
  linarith

/-! ### Section 2: High-SNR BER asymptotic for `L > 2` -/

/-- Repaired high-SNR asymptotic BPSK BER formula for multi-bit (`L > 2`) quantized RIS. -/
def asympBER_multiBit (N : ℕ) (L ρ : ℝ) : ℝ := (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N *
  ((Real.log ρ) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) /
    (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ))
/-- Defining equation for `asympBER_multiBit`. -/
theorem asympBER_multiBit_def (N : ℕ) (L ρ : ℝ) : asympBER_multiBit N L ρ =
    (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi *
        Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ)) := (rfl)
/-- Strict positivity of `asympBER_multiBit N L ρ` for `1 ≤ N`, `2 < L`, and `1 < ρ`. -/
theorem asympBER_multiBit_pos {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ} (hL : 2 < L) (hρ : 1 < ρ) :
    0 < asympBER_multiBit N L ρ :=
  asympBER_multiBit_def N L ρ ▸ mul_pos (mul_pos (multiBit_pre_pos N hL)
    (multiBit_core_pos hN hρ)) (Real.rpow_pos_of_pos (zero_lt_one.trans hρ) _)
/-- Exact `(0, ∞)` integral representation of `avgBER` against `combinedAmplitudePDF L N`. -/
theorem multiBit_avgBER_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (hN : 1 ≤ N) (hρ : 0 ≤ ρ)
    [ch : IsRISPhaseErrorChannel P L h g θ] : avgBER P ρ h g θ = ∫ y in Set.Ioi (0 : ℝ),
      (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * combinedAmplitudePDF L N y := by
  have hae : (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) / 2) =ᵐ[P]
      fun ω ↦ TauCeti.Real.erfc (Real.sqrt ρ *
        combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) / 2 := by
    filter_upwards [ae_sqrtSNR_eq hρ hL.le (P := P) (h := h) (g := g) (θ := θ)] with ω hω
    rw [hω]
  have hlaw := hasLaw_combinedAmplitude_multiBit (P := P) (h := h) (g := g) (θ := θ) hL hN
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ TauCeti.Real.erfc (Real.sqrt ρ * y) / 2)
      (volume.withDensity fun y ↦ ENNReal.ofReal (combinedAmplitudePDF L N y)) :=
    ((TauCeti.Real.continuous_erfc.measurable.comp
      (measurable_const.mul measurable_id)).div_const 2).aestronglyMeasurable
  rw [avgBER_def, integral_congr_ae hae,
    ← integral_map (f := fun y : ℝ ↦ TauCeti.Real.erfc (Real.sqrt ρ * y) / 2)
      hlaw.aemeasurable (hlaw.map_eq ▸ hmeas), hlaw.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_combinedAmplitudePDF L N).aemeasurable
      (ae_of_all _ (combinedAmplitudePDF_nonneg hL N)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; rw [smul_eq_mul, mul_comm]
  · intro y hy; rw [combinedAmplitudePDF_of_nonpos L N (not_lt.mp hy), zero_smul]
/-- **Exact High-SNR BER Asymptotic for Multi-Bit Quantization (`2 < L`)**. -/
theorem tendsto_multiBit_avgBER_div_asympBER_multiBit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun ρ : ℝ ↦ avgBER P ρ h g θ / asympBER_multiBit N L ρ) atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀, happrox⟩ := exists_abs_elementGainPDF_sub_le hL
  have hA := asympCoeff_pos hL; have hLpos : 0 < L := by linarith
  obtain ⟨C, hC, hasymp⟩ := exists_abs_iterPositiveConv_sub_le (measurable_elementGainPDF L)
    hA hC₀ happrox hN
  have htail : ∀ y > 0, combinedAmplitudePDF L N y ≤
      (L ^ N / ((N - 1).factorial : ℝ)) * y ^ (N - 1) * Real.exp (-2 * y) := fun y hy ↦ by
    rw [combinedAmplitudePDF_def]
    exact (iterPositiveConv_le_gamma_tail (measurable_elementGainPDF L) (elementGainPDF_nonneg hL)
      hLpos (fun z hz ↦ elementGainPDF_le_mul_exp hL hz) hN hy).trans_eq (by ring)
  refine (tendsto_ber_integral_of_log_asymp hN (div_pos (pow_pos hA N)
    (Real.Gamma_pos_of_pos (by positivity))) hC (div_pos (pow_pos hLpos N)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))) two_pos (measurable_combinedAmplitudePDF L N)
    (combinedAmplitudePDF_nonneg hL N) hasymp htail).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  rw [multiBit_avgBER_eq_integral (P := P) (h := h) (g := g) (θ := θ) hL hN hρ,
    asympBER_multiBit_def, ← show (asympCoeff L / 2) ^ N =
      (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N by rw [asympCoeff_def]; congr 1; ring,
    div_pow, div_pow]; congr 1; ring
/-- Literal printed high-SNR asymptotic BER formula for `L > 2`. -/
def literalAsympBER_multiBit (N : ℕ) (L ρ : ℝ) : ℝ :=
  (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
    Real.Gamma ((N : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi * ((N : ℝ) + 1) *
      Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ))
/-- Defining equation for `literalAsympBER_multiBit`. -/
theorem literalAsympBER_multiBit_def (N : ℕ) (L ρ : ℝ) : literalAsympBER_multiBit N L ρ =
    (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi * ((N : ℝ) + 1) *
        Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ)) := (rfl)
/-- At `N = 1`, `literalAsympBER_multiBit 1 L ρ` agrees with `asympBER_multiBit 1 L ρ`. -/
theorem literalAsympBER_multiBit_one_eq (L ρ : ℝ) :
    literalAsympBER_multiBit 1 L ρ = asympBER_multiBit 1 L ρ := by
  rw [literalAsympBER_multiBit_def, asympBER_multiBit_def]
  simp only [Nat.cast_one, pow_one]; ring
private lemma asympBER_multiBit_div_literal {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ}
    (hL : 2 < L) (hρ : 1 < ρ) :
    asympBER_multiBit N L ρ / literalAsympBER_multiBit N L ρ = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  have := (multiBit_pre_pos N hL).ne'; have := (Real.log_pos hρ).ne'
  have : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN : 0 < (N : ℝ)).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))).ne'
  have := (Real.rpow_pos_of_pos (zero_lt_one.trans hρ) (-(N : ℝ))).ne'
  rw [asympBER_multiBit_def, literalAsympBER_multiBit_def]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
/-- For `1 ≤ N` and `2 < L`, `avgBER / literalAsympBER_multiBit` converges to
`(N + 1) / (2 * N)`. -/
theorem tendsto_multiBit_avgBER_div_literalAsympBER {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun ρ : ℝ ↦ avgBER P ρ h g θ / literalAsympBER_multiBit N L ρ)
      atTop (𝓝 (((N : ℝ) + 1) / (2 * (N : ℝ)))) := by
  have hmul := (tendsto_multiBit_avgBER_div_asympBER_multiBit (P := P) (h := h) (g := g) (θ := θ)
    hN hL).mul_const (((N : ℝ) + 1) / (2 * (N : ℝ)))
  rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  rw [← asympBER_multiBit_div_literal hN hL hρ,
    div_mul_div_cancel₀ (asympBER_multiBit_pos hN hL hρ).ne']
/-- For `2 ≤ N`, `(N + 1) / (2 * N) < 1` (hence `≠ 1`). -/
theorem add_one_div_two_mul_lt_one {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_lt_one (by linarith)]; linarith

/-! ### Section 3: Diversity order and coding gain -/

/-- Strict positivity of `avgBER` on a probability space for a.e. measurable channels. -/
theorem avgBER_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (ρ : ℝ) {h g θE : Fin N → Ω → ℝ} (hh : ∀ i, AEMeasurable (h i) P)
    (hg : ∀ i, AEMeasurable (g i) P) (hθ : ∀ i, AEMeasurable (θE i) P) :
    0 < avgBER P ρ h g θE := by
  rw [avgBER_def, integral_pos_iff_support_of_nonneg
    (fun ω ↦ div_nonneg (TauCeti.Real.erfc_pos _).le zero_le_two)
    (integrable_erfc_sqrtSNR_div_two P ρ hh hg hθ), show Function.support (fun ω ↦
      TauCeti.Real.erfc (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θE i ω)) / 2) =
      Set.univ from Set.ext fun ω ↦ by simp [(TauCeti.Real.erfc_pos _).ne'], measure_univ]
  exact zero_lt_one
/-- Channel-typeclass specialization of `avgBER_pos`. -/
theorem avgBER_pos_of_channel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (ρ L : ℝ) {h g θE : Fin N → Ω → ℝ} [ch : IsRISPhaseErrorChannel P L h g θE] :
    0 < avgBER P ρ h g θE :=
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P
  avgBER_pos P ρ (fun i ↦ (ch.law_h i).aemeasurable)
    (fun i ↦ (ch.law_g i).aemeasurable) (fun i ↦ (ch.law_theta i).aemeasurable)
/-- Diversity order `N / 2` for 1-bit quantization (`L = 2`) and `N` for `L > 2`. -/
def diversityOrder (N : ℕ) (L : ℝ) : ℝ := if L = 2 then (N : ℝ) / 2 else (N : ℝ)
/-- Defining equation for `diversityOrder`. -/
theorem diversityOrder_def (N : ℕ) (L : ℝ) :
    diversityOrder N L = if L = 2 then (N : ℝ) / 2 else (N : ℝ) := (rfl)
/-- Diversity order at `L = 2`. -/
@[simp] theorem diversityOrder_two (N : ℕ) : diversityOrder N 2 = (N : ℝ) / 2 := by
  rw [diversityOrder_def, ite_eq_left rfl]
/-- Diversity order for `L > 2`. -/
theorem diversityOrder_of_gt_two (N : ℕ) {L : ℝ} (hL : 2 < L) :
    diversityOrder N L = (N : ℝ) := by rw [diversityOrder_def, ite_eq_right hL.ne']
private lemma tendsto_neg_log_div_log_of_asymp {f : ℝ → ℝ} (c d : ℝ) (k : ℕ) (hc : 0 < c)
    (hf_pos : ∀ ρ : ℝ, 0 < f ρ)
    (hf_asymp : Tendsto (fun ρ : ℝ ↦ f ρ / (c * (Real.log ρ) ^ k * ρ ^ (-d))) atTop (𝓝 1)) :
    Tendsto (fun ρ : ℝ ↦ -Real.log (f ρ) / Real.log ρ) atTop (𝓝 d) := by
  have hlog_q : Tendsto (fun ρ : ℝ ↦ Real.log (f ρ / (c * (Real.log ρ) ^ k * ρ ^ (-d))))
      atTop (𝓝 0) := by simpa [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hf_asymp
  have ht3 : Tendsto (fun ρ : ℝ ↦ (k : ℝ) * (Real.log (Real.log ρ) / Real.log ρ))
      atTop (𝓝 0) := by simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop).const_mul (k : ℝ)
  refine (((((tendsto_const_nhds (x := d)).sub (hlog_q.div_atTop Real.tendsto_log_atTop)).sub
    ((tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop)).sub ht3).mono_right
      (by simp)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  have hρ_pos := zero_lt_one.trans hρ; have hlog := Real.log_pos hρ
  rw [Real.log_div (hf_pos ρ).ne' (by positivity),
    Real.log_mul (mul_pos hc (pow_pos hlog k)).ne' (Real.rpow_pos_of_pos hρ_pos _).ne',
    Real.log_mul hc.ne' (pow_pos hlog k).ne', Real.log_pow, Real.log_rpow hρ_pos]
  field_simp [hlog.ne']; ring
/-- Diversity order for 1-bit (`L = 2`) quantized RIS: `-log (avgBER) / log ρ → N / 2`. -/
theorem proposition2_diversityOrder_oneBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    Tendsto (fun ρ : ℝ ↦ -Real.log (avgBER P ρ h g θ) / Real.log ρ) atTop (𝓝 ((N : ℝ) / 2)) := by
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + 1 / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1)
  refine tendsto_neg_log_div_log_of_asymp ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ((N : ℝ) / 2) 0 (by positivity)
    (fun ρ ↦ avgBER_pos_of_channel P ρ 2)
    ((tendsto_oneBit_avgBER_div_asympBER_oneBit (P := P) (h := h) (g := g) (θ := θ) hN).congr' ?_)
  filter_upwards with ρ; rw [asympBER_oneBit_def, pow_zero, mul_one]; congr 1; ring
/-- Diversity order for multi-bit (`L > 2`) quantized RIS: `-log (avgBER) / log ρ → N`. -/
theorem proposition2_diversityOrder_multiBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun ρ : ℝ ↦ -Real.log (avgBER P ρ h g θ) / Real.log ρ) atTop (𝓝 (N : ℝ)) := by
  have := multiBit_pre_pos N hL
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))
  refine tendsto_neg_log_div_log_of_asymp
    ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ))))
    (N : ℝ) N (by positivity) (fun ρ ↦ avgBER_pos_of_channel P ρ L)
    ((tendsto_multiBit_avgBER_div_asympBER_multiBit
      (P := P) (h := h) (g := g) (θ := θ) hN hL).congr' ?_)
  filter_upwards with ρ; rw [asympBER_multiBit_def]; congr 1; ring
/-- Unified diversity order limit: `-log (avgBER) / log ρ → diversityOrder N L`. -/
theorem proposition2_diversityOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : L = 2 ∨ 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] : Tendsto
      (fun ρ : ℝ ↦ -Real.log (avgBER P ρ h g θ) / Real.log ρ) atTop (𝓝 (diversityOrder N L)) := by
  rcases hL with rfl | hL
  · exact diversityOrder_two N ▸
      proposition2_diversityOrder_oneBit (P := P) (h := h) (g := g) (θ := θ) hN
  · exact diversityOrder_of_gt_two N hL ▸
      proposition2_diversityOrder_multiBit (P := P) (h := h) (g := g) (θ := θ) hN hL
/-- Natural-number quantization-level corollary of `proposition2_diversityOrder` for `2 ≤ L`. -/
theorem proposition2_diversityOrder_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N L : ℕ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : 2 ≤ L)
    [ch : IsRISPhaseErrorChannel P (L : ℝ) h g θ] : Tendsto (fun ρ : ℝ ↦
      -Real.log (avgBER P ρ h g θ) / Real.log ρ) atTop (𝓝 (diversityOrder N (L : ℝ))) :=
  proposition2_diversityOrder (P := P) (h := h) (g := g) (θ := θ) hN
    ((eq_or_lt_of_le (by exact_mod_cast hL : (2 : ℝ) ≤ (L : ℝ))).imp Eq.symm id)
/-- Repaired high-SNR coding gain for `L = 2` and `L > 2`. -/
def codingGain (N : ℕ) (L ρ : ℝ) : ℝ :=
  if L = 2 then ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ^ (-2 / (N : ℝ))
  else ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
    Real.Gamma ((N : ℝ) + 1 / 2) /
    (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ))))) ^ (-1 / (N : ℝ))
/-- Defining equation for `codingGain`. -/
theorem codingGain_def (N : ℕ) (L ρ : ℝ) : codingGain N L ρ = if L = 2 then
      ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ^ (-2 / (N : ℝ))
    else ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ))))) ^ (-1 / (N : ℝ)) := (rfl)
/-- Coding gain at `L = 2`. -/
@[simp] theorem codingGain_two (N : ℕ) (ρ : ℝ) : codingGain N 2 ρ =
    ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ^ (-2 / (N : ℝ)) := by
  rw [codingGain_def, ite_eq_left rfl]
/-- Coding gain for `L > 2`. -/
theorem codingGain_of_gt_two (N : ℕ) {L : ℝ} (hL : 2 < L) (ρ : ℝ) : codingGain N L ρ =
    ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ))))) ^ (-1 / (N : ℝ)) := by
  rw [codingGain_def, ite_eq_right hL.ne']
/-- Strict positivity of `codingGain N L ρ` for `1 ≤ N`, `L = 2 ∨ 2 < L`, and `1 < ρ`. -/
theorem codingGain_pos {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ} (hL : L = 2 ∨ 2 < L) (hρ : 1 < ρ) :
    0 < codingGain N L ρ := by
  rcases hL with rfl | hL
  · rw [codingGain_two]; have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + 1 / 2)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1)
    exact Real.rpow_pos_of_pos (by positivity) _
  · rw [codingGain_of_gt_two N hL]; exact Real.rpow_pos_of_pos
      (mul_pos (multiBit_pre_pos N hL) (multiBit_core_pos hN hρ)) _
/-- Exact identity `(codingGain N 2 ρ * ρ) ^ (-diversityOrder N 2) = asympBER_oneBit N ρ`. -/
theorem codingGain_two_mul_rpow_eq {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    (codingGain N 2 ρ * ρ) ^ (-diversityOrder N 2) = asympBER_oneBit N ρ := by
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + 1 / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1)
  rw [codingGain_two, diversityOrder_two, asympBER_oneBit_def]
  simpa [show -1 / ((N : ℝ) / 2) = -2 / (N : ℝ) by ring,
    show -((N : ℝ) / 2) = -(N : ℝ) / 2 by ring] using
    rpow_neg_inv_mul_rpow (C := (2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) (ρ := ρ) (d := (N : ℝ) / 2)
      (by positivity) hρ (by positivity)
/-- Exact identity `(codingGain N L ρ * ρ) ^ (-diversityOrder N L) = asympBER_multiBit N L ρ`. -/
theorem codingGain_gt_two_mul_rpow_eq {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ}
    (hL : 2 < L) (hρ : 1 < ρ) :
    (codingGain N L ρ * ρ) ^ (-diversityOrder N L) = asympBER_multiBit N L ρ := by
  rw [codingGain_of_gt_two N hL, diversityOrder_of_gt_two N hL, asympBER_multiBit_def]
  exact rpow_neg_inv_mul_rpow (mul_pos (multiBit_pre_pos N hL) (multiBit_core_pos hN hρ))
    (zero_lt_one.trans hρ) (by positivity)
/-- Coding-gain asymptotic: `avgBER / (codingGain N L ρ * ρ) ^ (-diversityOrder N L) → 1`. -/
theorem proposition2_codingGain_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hL : L = 2 ∨ 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] : Tendsto (fun ρ : ℝ ↦
      avgBER P ρ h g θ / (codingGain N L ρ * ρ) ^ (-diversityOrder N L)) atTop (𝓝 1) := by
  rcases hL with rfl | hL
  · refine (tendsto_oneBit_avgBER_div_asympBER_oneBit (P := P) (h := h) (g := g)
      (θ := θ) hN).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ; rw [codingGain_two_mul_rpow_eq hN hρ]
  · refine (tendsto_multiBit_avgBER_div_asympBER_multiBit (P := P) (h := h) (g := g)
      (θ := θ) hN hL).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
    rw [codingGain_gt_two_mul_rpow_eq hN hL hρ]
/-- Literal printed coding gain formula carrying `2 * √π * (N + 1)` in the `L ≠ 2` branch. -/
def literalCodingGain (N : ℕ) (L ρ : ℝ) : ℝ :=
  if L = 2 then ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ^ (-2 / (N : ℝ))
  else ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
    Real.Gamma ((N : ℝ) + 1 / 2) /
    (2 * Real.sqrt Real.pi * ((N : ℝ) + 1) * Real.Gamma (2 * (N : ℝ))))) ^ (-1 / (N : ℝ))
/-- Defining equation for `literalCodingGain`. -/
theorem literalCodingGain_def (N : ℕ) (L ρ : ℝ) : literalCodingGain N L ρ = if L = 2 then
      ((2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1))) ^ (-2 / (N : ℝ))
    else ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * ((Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi * ((N : ℝ) + 1) *
        Real.Gamma (2 * (N : ℝ))))) ^ (-1 / (N : ℝ)) := (rfl)
/-- At `N = 1`, `literalCodingGain 1 L ρ` agrees with `codingGain 1 L ρ`. -/
theorem literalCodingGain_one_eq (L ρ : ℝ) : literalCodingGain 1 L ρ = codingGain 1 L ρ := by
  rw [literalCodingGain_def, codingGain_def]; split_ifs
  · rfl
  · simp only [Nat.cast_one, pow_one]; congr 1; ring
/-- For `2 ≤ N` and `2 < L`, `avgBER / (literalCodingGain N L ρ * ρ) ^ (-diversityOrder N L)`
converges to `(N + 1) / (2 * N)`. -/
theorem tendsto_avgBER_div_literalCodingGain_multiBit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 2 ≤ N) (hL : 2 < L)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    Tendsto (fun ρ : ℝ ↦
      avgBER P ρ h g θ / (literalCodingGain N L ρ * ρ) ^ (-diversityOrder N L))
      atTop (𝓝 (((N : ℝ) + 1) / (2 * (N : ℝ)))) := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN; have := multiBit_pre_pos N hL
  refine (tendsto_multiBit_avgBER_div_literalAsympBER
    (P := P) (h := h) (g := g) (θ := θ) hN1 hL).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
  have := Real.log_pos hρ; have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (N : ℝ))
  rw [literalCodingGain_def, ite_eq_right hL.ne', diversityOrder_of_gt_two N hL,
    literalAsympBER_multiBit_def, rpow_neg_inv_mul_rpow (by positivity)
      (zero_lt_one.trans hρ) (by positivity)]

/-! ### Section 4: Infinite-resolution benchmark and quantization penalty -/

/-- Infinite-resolution asymptotic BPSK BER benchmark obtained as `L → ∞`. -/
def asympBER_infiniteRes (N : ℕ) (ρ : ℝ) : ℝ :=
  (2 : ℝ) ^ N * ((Real.log ρ) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) /
    (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ))
/-- Defining equation for `asympBER_infiniteRes`. -/
theorem asympBER_infiniteRes_def (N : ℕ) (ρ : ℝ) : asympBER_infiniteRes N ρ =
    (2 : ℝ) ^ N * ((Real.log ρ) ^ N * Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * (N : ℝ)))) * ρ ^ (-(N : ℝ)) := (rfl)
/-- Strict positivity of `asympBER_infiniteRes N ρ` for `1 ≤ N` and `1 < ρ`. -/
theorem asympBER_infiniteRes_pos {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 1 < ρ) :
    0 < asympBER_infiniteRes N ρ :=
  asympBER_infiniteRes_def N ρ ▸ mul_pos (mul_pos (pow_pos two_pos N)
    (multiBit_core_pos hN hρ)) (Real.rpow_pos_of_pos (zero_lt_one.trans hρ) _)
private lemma asympBER_multiBit_div_infiniteRes {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ} (hρ : 1 < ρ) :
    asympBER_multiBit N L ρ / asympBER_infiniteRes N ρ =
      (L * Real.tan (Real.pi / L) / Real.pi) ^ N := by
  rw [asympBER_multiBit_def, asympBER_infiniteRes_def,
    show (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N =
      (2 : ℝ) ^ N * (L * Real.tan (Real.pi / L) / Real.pi) ^ N by rw [← mul_pow]; congr 1; ring,
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos (zero_lt_one.trans hρ) _).ne',
    mul_div_mul_right _ _ (multiBit_core_pos hN hρ).ne',
    mul_div_cancel_left₀ _ (pow_ne_zero N two_ne_zero)]
/-- Limit as `L → ∞` of `asympBER_multiBit N L ρ` equals `asympBER_infiniteRes N ρ`. -/
theorem tendsto_asympBER_multiBit_atTop_L (N : ℕ) (ρ : ℝ) :
    Tendsto (fun L : ℝ ↦ asympBER_multiBit N L ρ) atTop (𝓝 (asympBER_infiniteRes N ρ)) := by
  have hslope : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.tan_zero, Real.cos_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)).tendsto_slope_zero
  have hpi_L : Tendsto (fun L : ℝ ↦ Real.pi / L) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact (div_pos Real.pi_pos hL).ne')
  have hlim : Tendsto (fun L : ℝ ↦ 2 * L * Real.tan (Real.pi / L) / Real.pi) atTop (𝓝 2) := by
    have h2 := (hslope.comp hpi_L).const_mul (2 : ℝ); rw [mul_one] at h2
    refine h2.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    dsimp only [Function.comp_apply]; field_simp [hL.ne', Real.pi_ne_zero]
  simpa only [asympBER_multiBit_def, asympBER_infiniteRes_def] using
    ((hlim.pow N).mul_const _).mul_const (ρ ^ (-(N : ℝ)))
/-- Quantization penalty `10 * logb 10 (asympBER / asympBER_infiniteRes)` in decibels. -/
def quantizationPenalty (N : ℕ) (L ρ : ℝ) : ℝ :=
  if L = 2 then 10 * Real.logb 10 (asympBER_oneBit N ρ / asympBER_infiniteRes N ρ)
  else 10 * Real.logb 10 (asympBER_multiBit N L ρ / asympBER_infiniteRes N ρ)
/-- Defining equation for `quantizationPenalty`. -/
theorem quantizationPenalty_def (N : ℕ) (L ρ : ℝ) : quantizationPenalty N L ρ =
    if L = 2 then 10 * Real.logb 10 (asympBER_oneBit N ρ / asympBER_infiniteRes N ρ)
    else 10 * Real.logb 10 (asympBER_multiBit N L ρ / asympBER_infiniteRes N ρ) := (rfl)
/-- Quantization penalty at `L = 2`. -/
@[simp] theorem quantizationPenalty_two (N : ℕ) (ρ : ℝ) : quantizationPenalty N 2 ρ =
    10 * Real.logb 10 (asympBER_oneBit N ρ / asympBER_infiniteRes N ρ) := by
  rw [quantizationPenalty_def, ite_eq_left rfl]
/-- Quantization penalty for `L > 2`. -/
theorem quantizationPenalty_of_gt_two (N : ℕ) {L : ℝ} (hL : 2 < L) (ρ : ℝ) :
    quantizationPenalty N L ρ =
      10 * Real.logb 10 (asympBER_multiBit N L ρ / asympBER_infiniteRes N ρ) := by
  rw [quantizationPenalty_def, ite_eq_right hL.ne']
/-- Exact simplified formula for `quantizationPenalty N 2 ρ` when `1 ≤ N` and `1 < ρ`. -/
theorem quantizationPenalty_two_eq {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 1 < ρ) :
    quantizationPenalty N 2 ρ = 10 * Real.logb 10 (ρ ^ ((N : ℝ) / 2) / (Real.log ρ) ^ N *
      (Real.Gamma ((N : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (2 * N) / Real.sqrt Real.pi)) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hρ_pos := zero_lt_one.trans hρ; have hlog := (Real.log_pos hρ).ne'
  have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'; have hGN := (Real.Gamma_pos_of_pos hN_pos).ne'
  have hGhalf := (Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)).ne'
  have hG2N : Real.Gamma (2 * (N : ℝ)) = Real.Gamma (N : ℝ) * Real.Gamma ((N : ℝ) + 1 / 2) *
      (2 : ℝ) ^ (2 * N) / (2 * Real.sqrt Real.pi) := by
    have h1 := Real.Gamma_mul_Gamma_add_half (N : ℝ)
    rw [Real.rpow_sub two_pos, Real.rpow_one,
      show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      div_eq_mul_inv] at h1
    field_simp [hpi] at h1 ⊢; rw [show ((2 * N : ℕ) : ℝ) = (N : ℝ) * 2 by push_cast; ring] at h1
    linarith [h1, show (N : ℝ) + 1 / 2 = ((N : ℝ) * 2 + 1) / 2 by ring]
  rw [quantizationPenalty_two, asympBER_oneBit_def, asympBER_infiniteRes_def]; congr 2
  rw [show ρ ^ (-(N : ℝ) / 2) = ρ ^ ((N : ℝ) / 2) * ρ ^ (-(N : ℝ)) by
      rw [← Real.rpow_add hρ_pos]; congr 1; ring, hG2N, Real.Gamma_add_one hN_pos.ne',
    show (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]]
  field_simp [hN_pos.ne', hpi, hGN, hGhalf, pow_ne_zero (N - 1) two_ne_zero, hlog,
    (Real.rpow_pos_of_pos hρ_pos (-(N : ℝ))).ne']; norm_num
/-- Exact simplified formula for `quantizationPenalty N L ρ` for `1 ≤ N`, `2 < L`, `1 < ρ`. -/
theorem quantizationPenalty_of_gt_two_eq {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ}
    (hL : 2 < L) (hρ : 1 < ρ) : quantizationPenalty N L ρ =
      10 * (N : ℝ) * Real.logb 10 (L * Real.tan (Real.pi / L) / Real.pi) := by
  rw [quantizationPenalty_of_gt_two N hL, asympBER_multiBit_div_infiniteRes hN hρ,
    Real.logb_pow]; ring
/-- Strict positivity of `quantizationPenalty N L ρ` for `1 ≤ N`, `2 < L`, and `1 < ρ`. -/
theorem quantizationPenalty_pos {N : ℕ} (hN : 1 ≤ N) {L ρ : ℝ} (hL : 2 < L) (hρ : 1 < ρ) :
    0 < quantizationPenalty N L ρ := by
  rw [quantizationPenalty_of_gt_two_eq hN hL hρ]
  have hlt : 1 < L * Real.tan (Real.pi / L) / Real.pi := by
    rw [one_lt_div Real.pi_pos]
    calc Real.pi = L * (Real.pi / L) := by field_simp [show L ≠ 0 by linarith]
      _ < L * Real.tan (Real.pi / L) := mul_lt_mul_of_pos_left (Real.lt_tan
          (div_pos Real.pi_pos (by linarith)) (div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL))
          (by linarith)
  have := Real.logb_pos (by norm_num : (1 : ℝ) < 10) hlt; have : 0 < (N : ℝ) := by positivity
  positivity
/-- High-SNR dB comparison of actual multi-bit average BERs on `canonicalRISMeasure`. -/
theorem tendsto_canonicalRIS_logb_avgBER_ratio {N : ℕ} (hN : 1 ≤ N) {L₁ L₂ : ℝ}
    (hL₁ : 2 < L₁) (hL₂ : 2 < L₂) : Tendsto (fun ρ : ℝ ↦ 10 * Real.logb 10
      (avgBER (canonicalRISMeasure N L₁) ρ (canonicalChannelH N) (canonicalChannelG N)
        (canonicalPhaseErr N) / avgBER (canonicalRISMeasure N L₂) ρ (canonicalChannelH N)
        (canonicalChannelG N) (canonicalPhaseErr N)))
      atTop (𝓝 (quantizationPenalty N L₁ 2 - quantizationPenalty N L₂ 2)) := by
  let P₁ := canonicalRISMeasure N L₁; let P₂ := canonicalRISMeasure N L₂
  let h := canonicalChannelH N; let g := canonicalChannelG N; let θ := canonicalPhaseErr N
  have : IsRISPhaseErrorChannel P₁ L₁ h g θ := isRISPhaseErrorChannel_canonical N (by linarith)
  have : IsRISPhaseErrorChannel P₂ L₂ h g θ := isRISPhaseErrorChannel_canonical N (by linarith)
  let r₁ := L₁ * Real.tan (Real.pi / L₁) / Real.pi
  let r₂ := L₂ * Real.tan (Real.pi / L₂) / Real.pi
  have hr₁ : 0 < r₁ := div_pos (mul_pos (by linarith) (tan_pi_div_pos_of_gt_two hL₁)) Real.pi_pos
  have hr₂ : 0 < r₂ := div_pos (mul_pos (by linarith) (tan_pi_div_pos_of_gt_two hL₂)) Real.pi_pos
  have hratio_lim : Tendsto (fun ρ : ℝ ↦ avgBER P₁ ρ h g θ / avgBER P₂ ρ h g θ)
      atTop (𝓝 (r₁ ^ N / r₂ ^ N)) := by
    have hprod := ((tendsto_multiBit_avgBER_div_asympBER_multiBit (P := P₁) (h := h) (g := g)
      (θ := θ) hN hL₁).div (tendsto_multiBit_avgBER_div_asympBER_multiBit (P := P₂) (h := h)
      (g := g) (θ := θ) hN hL₂) one_ne_zero).mul_const (r₁ ^ N / r₂ ^ N)
    rw [div_one, one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
    rw [Pi.div_apply, ← show asympBER_multiBit N L₁ ρ / asympBER_multiBit N L₂ ρ =
        r₁ ^ N / r₂ ^ N by rw [← div_div_div_cancel_right₀ (asympBER_infiniteRes_pos hN hρ).ne',
          asympBER_multiBit_div_infiniteRes hN hρ, asympBER_multiBit_div_infiniteRes hN hρ]]
    field_simp [(asympBER_multiBit_pos hN hL₁ hρ).ne', (asympBER_multiBit_pos hN hL₂ hρ).ne',
      (avgBER_pos_of_channel P₂ ρ L₂).ne']
  have hcont : ContinuousAt (fun x : ℝ ↦ 10 * Real.logb 10 x) (r₁ ^ N / r₂ ^ N) :=
    continuousAt_const.mul ((Real.continuousAt_log (div_pos (pow_pos hr₁ N)
      (pow_pos hr₂ N)).ne').div_const (Real.log 10))
  simpa [Function.comp_def, show 10 * Real.logb 10 (r₁ ^ N / r₂ ^ N) =
      quantizationPenalty N L₁ 2 - quantizationPenalty N L₂ 2 by
    rw [quantizationPenalty_of_gt_two_eq hN hL₁ one_lt_two,
      quantizationPenalty_of_gt_two_eq hN hL₂ one_lt_two,
      Real.logb_div (pow_pos hr₁ N).ne' (pow_pos hr₂ N).ne', Real.logb_pow, Real.logb_pow]
    dsimp only [r₁, r₂]; ring] using hcont.tendsto.comp hratio_lim
/-- Literal printed quantization penalty carrying `(N + 1) / (2 * N)` at `L = 2` and omitting
the outer factor `N` for `L > 2`. -/
def literalQuantizationPenalty (N : ℕ) (L ρ : ℝ) : ℝ :=
  if L = 2 then 10 * Real.logb 10 (ρ ^ ((N : ℝ) / 2) / (Real.log ρ) ^ N *
    (Real.Gamma ((N : ℝ) / 2 + 1 / 2) * ((N : ℝ) + 1) * (2 : ℝ) ^ (2 * N - 1) /
      ((N : ℝ) * Real.sqrt Real.pi)))
  else 10 * Real.logb 10 (L * Real.tan (Real.pi / L) / Real.pi)
/-- Defining equation for `literalQuantizationPenalty`. -/
theorem literalQuantizationPenalty_def (N : ℕ) (L ρ : ℝ) : literalQuantizationPenalty N L ρ =
    if L = 2 then 10 * Real.logb 10 (ρ ^ ((N : ℝ) / 2) / (Real.log ρ) ^ N *
      (Real.Gamma ((N : ℝ) / 2 + 1 / 2) * ((N : ℝ) + 1) * (2 : ℝ) ^ (2 * N - 1) /
        ((N : ℝ) * Real.sqrt Real.pi)))
    else 10 * Real.logb 10 (L * Real.tan (Real.pi / L) / Real.pi) := (rfl)
/-- At `N = 1`, `literalQuantizationPenalty 1 L ρ = quantizationPenalty 1 L ρ`. -/
theorem literalQuantizationPenalty_one_eq {L ρ : ℝ} (hL : L = 2 ∨ 2 < L) (hρ : 1 < ρ) :
    literalQuantizationPenalty 1 L ρ = quantizationPenalty 1 L ρ := by
  rcases hL with rfl | hL
  · rw [literalQuantizationPenalty_def, ite_eq_left rfl, quantizationPenalty_two_eq le_rfl hρ]
    norm_num
  · rw [literalQuantizationPenalty_def, ite_eq_right hL.ne',
      quantizationPenalty_of_gt_two_eq le_rfl hL hρ]; norm_num
/-- For `2 ≤ N` and `1 < ρ`, `literalQuantizationPenalty N 2 ρ` differs from
`quantizationPenalty N 2 ρ` by `10 * logb 10 ((N + 1) / (2 * N)) < 0`. -/
theorem literalQuantizationPenalty_two_ne {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 1 < ρ) :
    literalQuantizationPenalty N 2 ρ - quantizationPenalty N 2 ρ =
      10 * Real.logb 10 (((N : ℝ) + 1) / (2 * (N : ℝ))) ∧
      literalQuantizationPenalty N 2 ρ - quantizationPenalty N 2 ρ < 0 ∧
      literalQuantizationPenalty N 2 ρ ≠ quantizationPenalty N 2 ρ := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN; have hN_pos : 0 < (N : ℝ) := by positivity
  have := zero_lt_one.trans hρ; have := Real.log_pos hρ; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have := Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + 1 / 2)
  have hdiff : literalQuantizationPenalty N 2 ρ - quantizationPenalty N 2 ρ =
      10 * Real.logb 10 (((N : ℝ) + 1) / (2 * (N : ℝ))) := by
    rw [literalQuantizationPenalty_def, ite_eq_left rfl, quantizationPenalty_two_eq hN1 hρ,
      show ρ ^ ((N : ℝ) / 2) / (Real.log ρ) ^ N * (Real.Gamma ((N : ℝ) / 2 + 1 / 2) *
        ((N : ℝ) + 1) * (2 : ℝ) ^ (2 * N - 1) / ((N : ℝ) * Real.sqrt Real.pi)) =
        (((N : ℝ) + 1) / (2 * (N : ℝ))) * (ρ ^ ((N : ℝ) / 2) / (Real.log ρ) ^ N *
          (Real.Gamma ((N : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (2 * N) / Real.sqrt Real.pi)) by
        rw [show (2 : ℝ) ^ (2 * N) = 2 * (2 : ℝ) ^ (2 * N - 1) by
          conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, pow_succ, mul_comm]]
        field_simp [hN_pos.ne', hpi.ne'], Real.logb_mul (by positivity) (by positivity)]; ring
  have hneg : literalQuantizationPenalty N 2 ρ - quantizationPenalty N 2 ρ < 0 := hdiff ▸
    mul_neg_of_pos_of_neg (by norm_num) (Real.logb_neg (by norm_num) (by positivity)
      (add_one_div_two_mul_lt_one hN))
  exact ⟨hdiff, hneg, sub_ne_zero.mp hneg.ne⟩
/-- For `2 ≤ N`, `2 < L`, and `1 < ρ`, `quantizationPenalty N L ρ` equals
`N * literalQuantizationPenalty N L ρ` with strictly positive `literalQuantizationPenalty`. -/
theorem literalQuantizationPenalty_gt_two_ne {N : ℕ} (hN : 2 ≤ N) {L ρ : ℝ}
    (hL : 2 < L) (hρ : 1 < ρ) :
    quantizationPenalty N L ρ = (N : ℝ) * literalQuantizationPenalty N L ρ ∧
      0 < literalQuantizationPenalty N L ρ ∧
      literalQuantizationPenalty N L ρ ≠ quantizationPenalty N L ρ := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN; have hN_pos : 0 < (N : ℝ) := by positivity
  have hrel : quantizationPenalty N L ρ = (N : ℝ) * literalQuantizationPenalty N L ρ := by
    rw [quantizationPenalty_of_gt_two_eq hN1 hL hρ, literalQuantizationPenalty_def,
      ite_eq_right hL.ne']; ring
  have hlit := pos_of_mul_pos_right (hrel ▸ quantizationPenalty_pos hN1 hL hρ) hN_pos.le
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact ⟨hrel, hlit, by nlinarith⟩

/-! ### Section 5: Concrete `N = 5` non-vacuity witnesses -/

/-- Concrete `N = 5`, `L = 2` (1-bit) high-SNR BER asymptotic on `canonicalRISMeasure 5 2`. -/
theorem canonical_five_oneBit_avgBER_asymp : Tendsto (fun ρ : ℝ ↦
    avgBER (canonicalRISMeasure 5 2) ρ (canonicalChannelH 5) (canonicalChannelG 5)
      (canonicalPhaseErr 5) / asympBER_oneBit 5 ρ) atTop (𝓝 1) :=
  have := isRISPhaseErrorChannel_canonical 5 (by norm_num : (0 : ℝ) < 2)
  tendsto_oneBit_avgBER_div_asympBER_oneBit (by decide)
/-- Concrete `N = 5`, `L = 2` (1-bit) diversity order `5 / 2` on `canonicalRISMeasure 5 2`. -/
theorem canonical_five_oneBit_diversityOrder : Tendsto (fun ρ : ℝ ↦
    -Real.log (avgBER (canonicalRISMeasure 5 2) ρ (canonicalChannelH 5) (canonicalChannelG 5)
      (canonicalPhaseErr 5)) / Real.log ρ) atTop (𝓝 (5 / 2 : ℝ)) := by
  have := isRISPhaseErrorChannel_canonical 5 (by norm_num : (0 : ℝ) < 2)
  simpa using proposition2_diversityOrder (P := canonicalRISMeasure 5 2)
    (h := canonicalChannelH 5) (g := canonicalChannelG 5) (θ := canonicalPhaseErr 5)
    (by decide) (Or.inl rfl)
/-- Concrete `N = 5`, `L = 3` (multi-bit) high-SNR BER asymptotic on `canonicalRISMeasure 5 3`. -/
theorem canonical_five_threeLevel_avgBER_asymp : Tendsto (fun ρ : ℝ ↦
    avgBER (canonicalRISMeasure 5 3) ρ (canonicalChannelH 5) (canonicalChannelG 5)
      (canonicalPhaseErr 5) / asympBER_multiBit 5 3 ρ) atTop (𝓝 1) :=
  have := isRISPhaseErrorChannel_canonical 5 (by norm_num : (0 : ℝ) < 3)
  tendsto_multiBit_avgBER_div_asympBER_multiBit (by decide) (by norm_num)
/-- Concrete `N = 5`, `L = 3` (multi-bit) full diversity order `5` on `canonicalRISMeasure 5 3`. -/
theorem canonical_five_threeLevel_diversityOrder : Tendsto (fun ρ : ℝ ↦
    -Real.log (avgBER (canonicalRISMeasure 5 3) ρ (canonicalChannelH 5) (canonicalChannelG 5)
      (canonicalPhaseErr 5)) / Real.log ρ) atTop (𝓝 (5 : ℝ)) := by
  have := isRISPhaseErrorChannel_canonical 5 (by norm_num : (0 : ℝ) < 3)
  simpa [diversityOrder_of_gt_two 5 (by norm_num : (2 : ℝ) < 3)] using
    proposition2_diversityOrder (P := canonicalRISMeasure 5 3) (h := canonicalChannelH 5)
      (g := canonicalChannelG 5) (θ := canonicalPhaseErr 5) (by decide) (Or.inr (by norm_num))

end Papers.arxiv_2101_03162
