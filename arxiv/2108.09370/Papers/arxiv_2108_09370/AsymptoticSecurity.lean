module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, Laszlo B. Kish,
   "Nonlinearity Attack against the Kirchhoff-Law-Johnson-Noise (KLJN) Secure Key Exchange
   Protocol", arXiv:2108.09370, https://arxiv.org/abs/2108.09370. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_09370.Defs
public import Papers.arxiv_2108_09370.IdealSecurity
public import Papers.arxiv_2108_09370.NonlinearityAttack
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Asymptotic Nonlinearity Attack Consistency and Low-Temperature Defense (`arXiv:2108.09370`)

Formalizes the finite-sample and asymptotic security theorems from the Abstract (`paper.md:10`),
Section 1.5 (`paper.md:75`), Section 2 (`paper.md:94-98`), Section 3 (`paper.md:130-164`,
Equation (6), Table 1, Figures 4-5), and Section 4 (`paper.md:180-185`) of Chamon and Kish
(`arXiv:2108.09370`).

## Main results

* `Papers.arxiv_2108_09370.eveBitError_add_eveCorrectProb`: `ε + p = 1` (Equation (6)).
* `Papers.arxiv_2108_09370.eveBitError_le_variance_div`: finite-sample Chebyshev upper bound
  `ε(γ) ≤ Var(P_w) / (γ · 𝔼[P_w]^2)` whenever `𝔼[P_w]_{HL} > 0` and `γ > 0`.
* `Papers.arxiv_2108_09370.tendsto_eveCorrectProb_one_of_powerFlowFactor_pos` and
  `tendsto_eveBitError_zero_of_powerFlowFactor_pos`: asymptotic full key recovery
  `p(γ) → 1` and `ε(γ) → 0` as `γ → ∞` whenever `4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) > 0`
  (covering `D_2`, `D_3`, `D_{2,3}`, and the paper's benchmark configurations).
* `Papers.arxiv_2108_09370.tendsto_eveCorrectProb_zero_of_powerFlowFactor_neg`: inverse-key
  recovery (`p(γ) → 0`, `ε(γ) → 1` as `γ → ∞`) when negative cubic coefficients reverse the
  direction of the `HL` power flow (`paper.md:98`).
* `Papers.arxiv_2108_09370.tendsto_rmsRelativeDistortion_zero` and
  `tendsto_rescaled_expectedPower_zero`: vanishing relative nonlinear distortion and vanishing
  rescaled power-flow bias as `T_eff → 0^+` (`paper.md:75`).
* `Papers.arxiv_2108_09370.tendsto_eveCorrectProb_half_as_tempEff_zero` and
  `tendsto_eveBitError_half_as_tempEff_zero`: low-temperature defense — for every fixed sample
  size `γ > 0` and nonlinear amplifier `nl` with `A ≠ 0`, `p(γ, T_eff) → 1 / 2` and
  `ε(γ, T_eff) → 1 / 2` as `T_eff → 0^+` (`paper.md:10,75,161,182`).
* `Papers.arxiv_2108_09370.tendsto_rescaled_channel_expectation_diff_zero`: weak convergence
  of the rescaled `HL` and `LH` multi-sample channel distributions to the identical ideal Gaussian
  law as `T_eff → 0^+`.
* `Papers.arxiv_2108_09370.paper_benchmarks_nonvacuous` and
  `paper_negCubic_reversal_witness`: unconditional non-degenerate joint-hypothesis witnesses on
  the paper's physical parameter scales.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

public section

namespace Papers.arxiv_2108_09370

/-! ### Basic probability bounds and Equation (6) -/

/-- Equation (6) (`paper.md:158`): Eve's bit error and correct-guessing probability sum to `1`. -/
theorem eveBitError_add_eveCorrectProb (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveBitError p nl γ + eveCorrectProb p nl γ = 1 := by
  rw [eveBitError_eq]
  ring

/-- Eve's correct-guessing probability lies in `[0, 1]`. -/
theorem eveCorrectProb_mem_Icc (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    0 ≤ eveCorrectProb p nl γ ∧ eveCorrectProb p nl γ ≤ 1 := by
  rw [eveCorrectProb_eq_HL, eveCorrectProbHL_eq]
  refine ⟨measureReal_nonneg, ?_⟩
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Eve's bit error probability lies in `[0, 1]`. -/
theorem eveBitError_mem_Icc (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    0 ≤ eveBitError p nl γ ∧ eveBitError p nl γ ≤ 1 := by
  have ⟨h0, h1⟩ := eveCorrectProb_mem_Icc p nl γ
  rw [eveBitError_eq]
  constructor <;> linarith

/-! ### Square-integrability of nonlinear channel power and Chebyshev error bound -/

private lemma abs_nonlinearOutput_le (nl : NonlinearityParams) (u : ℝ) :
    |nonlinearOutput nl u| ≤
      |nl.gain| * (1 + |nl.quadCoeff| + |nl.cubicCoeff|) * (1 + |u| ^ 3) := by
  have hu1 : |u| ≤ 1 + |u| ^ 3 := by
    by_cases h : |u| ≤ 1
    · have : 0 ≤ |u| ^ 3 := by positivity
      linarith
    · push Not at h
      have hsq : |u| ≤ |u| ^ 2 := by nlinarith
      have hcb : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith
      linarith
  have hu2 : |u| ^ 2 ≤ 1 + |u| ^ 3 := by
    by_cases h : |u| ≤ 1
    · have : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
      have : 0 ≤ |u| ^ 3 := by positivity
      linarith
    · push Not at h
      have hcb : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith [abs_nonneg u]
      linarith
  have hu3 : |u| ^ 3 ≤ 1 + |u| ^ 3 := by linarith
  rw [nonlinearOutput_eq, abs_mul]
  have htri : |u + nl.quadCoeff * u ^ 2 + nl.cubicCoeff * u ^ 3| ≤
      |u| + |nl.quadCoeff| * |u| ^ 2 + |nl.cubicCoeff| * |u| ^ 3 := by
    calc |u + nl.quadCoeff * u ^ 2 + nl.cubicCoeff * u ^ 3|
        ≤ |u + nl.quadCoeff * u ^ 2| + |nl.cubicCoeff * u ^ 3| := abs_add_le _ _
      _ ≤ (|u| + |nl.quadCoeff * u ^ 2|) + |nl.cubicCoeff * u ^ 3| := by
          gcongr; exact abs_add_le _ _
      _ = |u| + |nl.quadCoeff| * |u| ^ 2 + |nl.cubicCoeff| * |u| ^ 3 := by
          simp [abs_mul, abs_pow]
  have hbound : |u| + |nl.quadCoeff| * |u| ^ 2 + |nl.cubicCoeff| * |u| ^ 3 ≤
      (1 + |nl.quadCoeff| + |nl.cubicCoeff|) * (1 + |u| ^ 3) := by
    have hB : 0 ≤ |nl.quadCoeff| := abs_nonneg _
    have hC : 0 ≤ |nl.cubicCoeff| := abs_nonneg _
    nlinarith
  calc |nl.gain| * |u + nl.quadCoeff * u ^ 2 + nl.cubicCoeff * u ^ 3|
      ≤ |nl.gain| * ((1 + |nl.quadCoeff| + |nl.cubicCoeff|) * (1 + |u| ^ 3)) :=
        mul_le_mul_of_nonneg_left (htri.trans hbound) (abs_nonneg _)
    _ = |nl.gain| * (1 + |nl.quadCoeff| + |nl.cubicCoeff|) * (1 + |u| ^ 3) := by ring

private lemma integrable_nonlinearOutput_pow_four (v : ℝ≥0) (nl : NonlinearityParams) :
    Integrable (fun u : ℝ ↦ nonlinearOutput nl u ^ 4) (gaussianReal 0 v) := by
  set K : ℝ := |nl.gain| * (1 + |nl.quadCoeff| + |nl.cubicCoeff|)
  have hK : 0 ≤ K := by positivity
  have h12 : Integrable (fun u : ℝ ↦ u ^ 12) (gaussianReal 0 v) :=
    integrable_pow_gaussianReal v 12
  have hdom : Integrable (fun u : ℝ ↦ (16 * K ^ 4) * (1 + u ^ 12)) (gaussianReal 0 v) :=
    ((integrable_const (1 : ℝ)).add h12).const_mul (16 * K ^ 4)
  refine hdom.mono' ((continuous_nonlinearOutput nl).pow 4).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_pow]
  have hbase : |nonlinearOutput nl u| ≤ K * (1 + |u| ^ 3) := abs_nonlinearOutput_le nl u
  have hpow4 : |nonlinearOutput nl u| ^ 4 ≤ (K * (1 + |u| ^ 3)) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) hbase 4
  have h16 : (1 + |u| ^ 3) ^ 4 ≤ 16 * (1 + u ^ 12) := by
    have haux : (1 + |u| ^ 3) ^ 2 ≤ 2 * (1 + |u| ^ 6) := by
      have hsq : 0 ≤ (1 - |u| ^ 3) ^ 2 := sq_nonneg _
      nlinarith
    have haux2 : (1 + |u| ^ 6) ^ 2 ≤ 2 * (1 + |u| ^ 12) := by
      have hsq : 0 ≤ (1 - |u| ^ 6) ^ 2 := sq_nonneg _
      nlinarith
    have h12eq : |u| ^ 12 = u ^ 12 := by
      have : |u| ^ 12 = (|u| ^ 2) ^ 6 := by ring
      rw [this, sq_abs]
      ring
    have hstep1 : (1 + |u| ^ 3) ^ 4 ≤ (2 * (1 + |u| ^ 6)) ^ 2 := by
      have : (1 + |u| ^ 3) ^ 4 = ((1 + |u| ^ 3) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg _) haux 2
    have hstep2 : (2 * (1 + |u| ^ 6)) ^ 2 ≤ 8 * (1 + |u| ^ 12) := by nlinarith
    rw [h12eq] at hstep2
    have hu12 : 0 ≤ u ^ 12 := by positivity
    linarith
  calc |nonlinearOutput nl u| ^ 4
      ≤ (K * (1 + |u| ^ 3)) ^ 4 := hpow4
    _ = K ^ 4 * (1 + |u| ^ 3) ^ 4 := by ring
    _ ≤ K ^ 4 * (16 * (1 + u ^ 12)) := mul_le_mul_of_nonneg_left h16 (by positivity)
    _ = (16 * K ^ 4) * (1 + u ^ 12) := by ring

/-- The instantaneous nonlinear wire power belongs to `L^2(noiseLaw p R_A R_B)`, so its variance
is finite. -/
theorem memLp_nonlinearWirePower (p : KLJNParams) (nl : NonlinearityParams)
    {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    MemLp (fun x : ℝ × ℝ ↦ nonlinearWirePower nl R_A R_B x.1 x.2) 2 (noiseLaw p R_A R_B) := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  rw [memLp_two_iff_integrable_sq
    (continuous_nonlinearWirePower nl R_A R_B).aestronglyMeasurable]
  set vA := p.johnsonVarianceNNReal R_A
  set vB := p.johnsonVarianceNNReal R_B
  have hA4 : Integrable (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.1 ^ 4) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact (integrable_nonlinearOutput_pow_four vA nl).comp_fst (gaussianReal 0 vB)
  have hB4 : Integrable (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.2 ^ 4) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact (integrable_nonlinearOutput_pow_four vB nl).comp_snd (gaussianReal 0 vA)
  have hUA : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 vA) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod, vA]⟩
  have hUB : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 vB) (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod, vB]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (noiseLaw p R_A R_B) := by
    rw [noiseLaw_eq]
    exact indepFun_prod measurable_id measurable_id
  have hA2 : Integrable (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.1 ^ 2) (noiseLaw p R_A R_B) :=
    integrable_nonlinearOutput_sq_of_hasLaw hUA nl
  have hB2 : Integrable (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.2 ^ 2) (noiseLaw p R_A R_B) :=
    integrable_nonlinearOutput_sq_of_hasLaw hUB nl
  have hind2 : IndepFun (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.1 ^ 2)
      (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.2 ^ 2) (noiseLaw p R_A R_B) :=
    hind.comp ((measurable_nonlinearOutput nl).pow_const 2)
      ((measurable_nonlinearOutput nl).pow_const 2)
  have hAB2 : Integrable (fun x : ℝ × ℝ ↦ nonlinearOutput nl x.1 ^ 2 * nonlinearOutput nl x.2 ^ 2)
      (noiseLaw p R_A R_B) := hind2.integrable_mul hA2 hB2
  set c₁ : ℝ := 3 * (R_B / (R_A + R_B) ^ 2) ^ 2
  set c₂ : ℝ := 3 * (R_A / (R_A + R_B) ^ 2) ^ 2
  set c₃ : ℝ := 3 * ((R_A - R_B) / (R_A + R_B) ^ 2) ^ 2
  have hdom : Integrable (fun x : ℝ × ℝ ↦
      c₁ * nonlinearOutput nl x.1 ^ 4 + c₂ * nonlinearOutput nl x.2 ^ 4 +
        c₃ * (nonlinearOutput nl x.1 ^ 2 * nonlinearOutput nl x.2 ^ 2)) (noiseLaw p R_A R_B) :=
    ((hA4.const_mul c₁).add (hB4.const_mul c₂)).add (hAB2.const_mul c₃)
  refine hdom.mono' ((continuous_nonlinearWirePower nl R_A R_B).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), nonlinearWirePower_eq, wirePower_eq]
  set a : ℝ := (R_B / (R_A + R_B) ^ 2) * nonlinearOutput nl x.1 ^ 2
  set b : ℝ := (-R_A / (R_A + R_B) ^ 2) * nonlinearOutput nl x.2 ^ 2
  set c : ℝ := ((R_A - R_B) / (R_A + R_B) ^ 2) * (nonlinearOutput nl x.1 * nonlinearOutput nl x.2)
  have hsplit : (R_B * nonlinearOutput nl x.1 ^ 2 - R_A * nonlinearOutput nl x.2 ^ 2 +
      (R_A - R_B) * (nonlinearOutput nl x.1 * nonlinearOutput nl x.2)) / (R_A + R_B) ^ 2 =
      a + b + c := by
    dsimp only [a, b, c]
    field_simp [hsum]
    ring
  rw [hsplit]
  have h3sq : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    have h1 : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    linarith
  have ha2 : 3 * a ^ 2 = c₁ * nonlinearOutput nl x.1 ^ 4 := by dsimp only [a, c₁]; ring
  have hb2 : 3 * b ^ 2 = c₂ * nonlinearOutput nl x.2 ^ 4 := by dsimp only [b, c₂]; ring
  have hc2 : 3 * c ^ 2 = c₃ * (nonlinearOutput nl x.1 ^ 2 * nonlinearOutput nl x.2 ^ 2) := by
    dsimp only [c, c₃]; ring
  linarith

/-- Finite-sample Chebyshev upper bound on Eve's bit error probability (Sections 2-3, Equation (6),
Table 1, `paper.md:106-158`): whenever `𝔼[P_w]_{HL} > 0` and `γ > 0`,
`ε(γ) ≤ Var(P_w)_{HL} / (γ · 𝔼[P_w]_{HL}^2)`. -/
theorem eveBitError_le_variance_div (p : KLJNParams) (nl : NonlinearityParams)
    {γ : ℕ} (hγ : 0 < γ)
    (hmean_pos : 0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow)) :
    eveBitError p nl γ ≤
      Var[fun x : ℝ × ℝ ↦ nonlinearWirePower nl p.resHigh p.resLow x.1 x.2;
          noiseLaw p p.resHigh p.resLow] /
        ((γ : ℝ) * (∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
          ∂(noiseLaw p p.resHigh p.resLow)) ^ 2) := by
  have : Nonempty (Fin γ) := ⟨⟨0, hγ⟩⟩
  set f : ℝ × ℝ → ℝ := fun x ↦ nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
  set ν : Measure (ℝ × ℝ) := noiseLaw p p.resHigh p.resLow
  set μ : ℝ := ∫ x, f x ∂ν
  have hf : MemLp f 2 ν := memLp_nonlinearWirePower p nl p.resHigh_pos p.resLow_pos
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin γ) hf hmean_pos
  have hsub : {ω : Fin γ → ℝ × ℝ | sampleAvgPower nl p.resHigh p.resLow ω ≤ 0} ⊆
      {ω : Fin γ → ℝ × ℝ | μ ≤ |(∑ j : Fin γ, f (ω j)) / (Fintype.card (Fin γ) : ℝ) - μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sampleAvgPower_eq] at hω ⊢
    rw [Fintype.card_fin]
    have hdiff : μ ≤ μ - (∑ j : Fin γ, f (ω j)) / (γ : ℝ) := by linarith
    have habs : μ - (∑ j : Fin γ, f (ω j)) / (γ : ℝ) ≤
        |(∑ j : Fin γ, f (ω j)) / (γ : ℝ) - μ| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hdiff.trans habs
  have hmeas_pos : MeasurableSet {ω : Fin γ → ℝ × ℝ |
      0 < sampleAvgPower nl p.resHigh p.resLow ω} :=
    (measurable_sampleAvgPower nl p.resHigh p.resLow γ) measurableSet_Ioi
  have hcompl : {ω : Fin γ → ℝ × ℝ | sampleAvgPower nl p.resHigh p.resLow ω ≤ 0} =
      {ω : Fin γ → ℝ × ℝ | 0 < sampleAvgPower nl p.resHigh p.resLow ω}ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have herr_eq : eveBitError p nl γ =
      (sampleLaw p p.resHigh p.resLow γ).real
        {ω | sampleAvgPower nl p.resHigh p.resLow ω ≤ 0} := by
    rw [eveBitError_eq, eveCorrectProb_eq_HL, eveCorrectProbHL_eq, hcompl,
        probReal_compl_eq_one_sub hmeas_pos]
  rw [herr_eq, sampleLaw_eq]
  have hle_enn : (Measure.pi fun _ : Fin γ ↦ ν)
      {ω | sampleAvgPower nl p.resHigh p.resLow ω ≤ 0} ≤
      ENNReal.ofReal (Var[f; ν] / (Fintype.card (Fin γ) * μ ^ 2)) :=
    (measure_mono hsub).trans hcheb
  have hle_real : ((Measure.pi fun _ : Fin γ ↦ ν).real
      {ω | sampleAvgPower nl p.resHigh p.resLow ω ≤ 0}) ≤
      Var[f; ν] / (Fintype.card (Fin γ) * μ ^ 2) := by
    have hnn : 0 ≤ Var[f; ν] / (Fintype.card (Fin γ) * μ ^ 2) := by
      have hv : 0 ≤ Var[f; ν] := variance_nonneg _ _
      positivity
    rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  simpa [Fintype.card_fin] using hle_real

/-- Asymptotic bit-error decay `ε(γ) → 0` as `γ → ∞` whenever `A ≠ 0` and
`4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) > 0` (Sections 2-3, Table 1, `paper.md:94-98,130`). -/
theorem tendsto_eveBitError_zero_of_powerFlowFactor_pos (p : KLJNParams)
    {nl : NonlinearityParams} (hgain : nl.gain ≠ 0)
    (hfac : 0 < powerFlowFactor p nl p.resHigh p.resLow) :
    Tendsto (fun γ : ℕ ↦ eveBitError p nl γ) atTop (𝓝 0) := by
  have hmean_pos : 0 < ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow) :=
    (expected_nonlinearWirePower_HL_pos_iff p hgain).mpr hfac
  set C : ℝ :=
    Var[fun x : ℝ × ℝ ↦ nonlinearWirePower nl p.resHigh p.resLow x.1 x.2;
        noiseLaw p p.resHigh p.resLow] /
      (∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
        ∂(noiseLaw p p.resHigh p.resLow)) ^ 2
  have hupper : Tendsto (fun γ : ℕ ↦ C / (γ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun γ ↦ (eveBitError_mem_Icc p nl γ).1
  · filter_upwards [eventually_gt_atTop 0] with γ hγ
    have hle := eveBitError_le_variance_div p nl hγ hmean_pos
    simpa only [C, div_div, mul_comm (γ : ℝ)] using hle

/-- Asymptotic full key recovery `p(γ) → 1` as `γ → ∞` whenever `A ≠ 0` and
`4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) > 0` (Sections 2-3, Table 1, `paper.md:94-98,130`). -/
theorem tendsto_eveCorrectProb_one_of_powerFlowFactor_pos (p : KLJNParams)
    {nl : NonlinearityParams} (hgain : nl.gain ≠ 0)
    (hfac : 0 < powerFlowFactor p nl p.resHigh p.resLow) :
    Tendsto (fun γ : ℕ ↦ eveCorrectProb p nl γ) atTop (𝓝 1) := by
  have h0 := tendsto_eveBitError_zero_of_powerFlowFactor_pos p hgain hfac
  have h1 : Tendsto (fun γ : ℕ ↦ 1 - eveBitError p nl γ) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  simp only [sub_zero] at h1
  refine h1.congr fun γ ↦ ?_
  rw [eveBitError_eq]
  ring

/-- Asymptotic key recovery `p(γ) → 1` for Case `D_2` (`B ≠ 0`, `C = 0`, `A ≠ 0`)
(`paper.md:114,130`). -/
theorem tendsto_eveCorrectProb_one_D2 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hB : nl.quadCoeff ≠ 0) (hC : nl.cubicCoeff = 0) :
    Tendsto (fun γ : ℕ ↦ eveCorrectProb p nl γ) atTop (𝓝 1) := by
  apply tendsto_eveCorrectProb_one_of_powerFlowFactor_pos p hgain
  exact (expected_nonlinearWirePower_HL_pos_iff p hgain).mp
    (expected_nonlinearWirePower_HL_pos_D2 p hgain hB hC).1

/-- Asymptotic key recovery `p(γ) → 1` for Case `D_3` (`B = 0`, `C > 0`, `A ≠ 0`)
(`paper.md:115,130`). -/
theorem tendsto_eveCorrectProb_one_D3 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hB : nl.quadCoeff = 0) (hC : 0 < nl.cubicCoeff) :
    Tendsto (fun γ : ℕ ↦ eveCorrectProb p nl γ) atTop (𝓝 1) := by
  apply tendsto_eveCorrectProb_one_of_powerFlowFactor_pos p hgain
  exact (expected_nonlinearWirePower_HL_pos_iff p hgain).mp
    (expected_nonlinearWirePower_HL_pos_D3 p hgain hB hC).1

/-- Asymptotic key recovery `p(γ) → 1` for Case `D_{2,3}` (`C ≥ 0`, `(B, C) ≠ (0, 0)`, `A ≠ 0`)
(`paper.md:116,130`). -/
theorem tendsto_eveCorrectProb_one_D23 (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hC_nonneg : 0 ≤ nl.cubicCoeff)
    (hBC : nl.quadCoeff ≠ 0 ∨ nl.cubicCoeff ≠ 0) :
    Tendsto (fun γ : ℕ ↦ eveCorrectProb p nl γ) atTop (𝓝 1) := by
  apply tendsto_eveCorrectProb_one_of_powerFlowFactor_pos p hgain
  exact (expected_nonlinearWirePower_HL_pos_iff p hgain).mp
    (expected_nonlinearWirePower_HL_pos_D23 p hgain hC_nonneg hBC).1

/-- Negative-coefficient inverse-key recovery (`paper.md:98`): whenever `A ≠ 0` and
`4 B^2 + 6 C + 15 C^2 κ (R_H + R_L) < 0`, Eve's positive-power guess probability converges to `0`
(`ε(γ) → 1`), so testing the inverted key recovers the true key with probability tending to `1`. -/
theorem tendsto_eveCorrectProb_zero_of_powerFlowFactor_neg (p : KLJNParams)
    {nl : NonlinearityParams} (hgain : nl.gain ≠ 0)
    (hfac : powerFlowFactor p nl p.resHigh p.resLow < 0) :
    Tendsto (fun γ : ℕ ↦ eveCorrectProb p nl γ) atTop (𝓝 0) := by
  have hmean_neg : ∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
      ∂(noiseLaw p p.resHigh p.resLow) < 0 :=
    (expected_nonlinearWirePower_HL_neg_iff p hgain).mpr hfac
  set f : ℝ × ℝ → ℝ := fun x ↦ nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
  set ν : Measure (ℝ × ℝ) := noiseLaw p p.resHigh p.resLow
  set μ : ℝ := ∫ x, f x ∂ν
  have hf : MemLp f 2 ν := memLp_nonlinearWirePower p nl p.resHigh_pos p.resLow_pos
  have hpos_negμ : 0 < -μ := neg_pos.mpr hmean_neg
  set C : ℝ := Var[f; ν] / (-μ) ^ 2
  have hupper : Tendsto (fun γ : ℕ ↦ C / (γ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun γ ↦ (eveCorrectProb_mem_Icc p nl γ).1
  · filter_upwards [eventually_gt_atTop 0] with γ hγ
    have : Nonempty (Fin γ) := ⟨⟨0, hγ⟩⟩
    have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin γ) hf hpos_negμ
    have hsub : {ω : Fin γ → ℝ × ℝ | 0 < sampleAvgPower nl p.resHigh p.resLow ω} ⊆
        {ω : Fin γ → ℝ × ℝ |
          -μ ≤ |(∑ j : Fin γ, f (ω j)) / (Fintype.card (Fin γ) : ℝ) - μ|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sampleAvgPower_eq] at hω ⊢
      rw [Fintype.card_fin]
      have h1 : -μ ≤ (∑ j : Fin γ, f (ω j)) / (γ : ℝ) - μ := by linarith
      exact h1.trans (le_abs_self _)
    rw [eveCorrectProb_eq_HL, eveCorrectProbHL_eq, sampleLaw_eq]
    have hle_enn : (Measure.pi fun _ : Fin γ ↦ ν)
        {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω} ≤
        ENNReal.ofReal (Var[f; ν] / (Fintype.card (Fin γ) * (-μ) ^ 2)) :=
      (measure_mono hsub).trans hcheb
    have hnn : 0 ≤ Var[f; ν] / (Fintype.card (Fin γ) * (-μ) ^ 2) := by
      have hv : 0 ≤ Var[f; ν] := variance_nonneg _ _
      positivity
    have hle_real : ((Measure.pi fun _ : Fin γ ↦ ν).real
        {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω}) ≤
        Var[f; ν] / (Fintype.card (Fin γ) * (-μ) ^ 2) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    simpa only [C, Fintype.card_fin, div_div, mul_comm (γ : ℝ)] using hle_real

/-! ### Low-temperature / low-voltage defense: approaching perfect security as `T_eff → 0^+` -/

/-- Section 1.5 (`paper.md:75`): as the effective temperature `T_eff → 0^+`, the dimensionless
RMS relative nonlinear distortion vanishes for every resistor `R > 0`. -/
theorem tendsto_rmsRelativeDistortion_zero (p : KLJNParams) (nl : NonlinearityParams)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ ↦
      if hT : 0 < T then
        rmsRelativeDistortion
          (gaussianReal 0 ((p.withTemp T hT).johnsonVarianceNNReal R)) nl id
      else 0) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun T : ℝ ↦
      Real.sqrt (3 * nl.quadCoeff ^ 2 * (4 * p.boltzmann * T * p.bandwidth * R) +
        15 * nl.cubicCoeff ^ 2 * (4 * p.boltzmann * T * p.bandwidth * R) ^ 2)) := by
    fun_prop
  have hlim : Tendsto (fun T : ℝ ↦
      Real.sqrt (3 * nl.quadCoeff ^ 2 * (4 * p.boltzmann * T * p.bandwidth * R) +
        15 * nl.cubicCoeff ^ 2 * (4 * p.boltzmann * T * p.bandwidth * R) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hTpos : 0 < T := hT
  simp only [hTpos, ↓reduceDIte]
  set pT := p.withTemp T hTpos
  have hv : 0 < (pT.johnsonVarianceNNReal R : ℝ) := by
    rw [pT.coe_johnsonVarianceNNReal hR]
    exact pT.johnsonVariance_pos hR
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (pT.johnsonVarianceNNReal R))
      (gaussianReal 0 (pT.johnsonVarianceNNReal R)) := ⟨aemeasurable_id, by simp⟩
  rw [rmsRelativeDistortion_of_hasLaw hv hlaw nl, pT.coe_johnsonVarianceNNReal hR,
      KLJNParams.johnsonVariance_eq, KLJNParams.noiseScale_withTemp]

/-- Rescaled expected power flow `𝔼[P_w]_{HL}(T) / (4 k T Δf_B)` vanishes linearly (`O(T)`) as
`T_eff → 0^+` (`paper.md:10,75,161`). -/
theorem tendsto_rescaled_expectedPower_zero (p : KLJNParams) (nl : NonlinearityParams) :
    Tendsto (fun T : ℝ ↦
      if hT : 0 < T then
        (∫ x, nonlinearWirePower nl p.resHigh p.resLow x.1 x.2
          ∂(noiseLaw (p.withTemp T hT) p.resHigh p.resLow)) /
          (p.withTemp T hT).noiseScale
      else 0) (𝓝[>] 0) (𝓝 0) := by
  set c : ℝ := 4 * p.boltzmann * p.bandwidth
  have hcont : Continuous (fun T : ℝ ↦
      nl.gain ^ 2 * (c * T) * p.resHigh * p.resLow * (p.resHigh - p.resLow) /
        (p.resHigh + p.resLow) ^ 2 *
        (4 * nl.quadCoeff ^ 2 + 6 * nl.cubicCoeff +
          15 * nl.cubicCoeff ^ 2 * (c * T) * (p.resHigh + p.resLow))) := by
    fun_prop
  have hlim : Tendsto (fun T : ℝ ↦
      nl.gain ^ 2 * (c * T) * p.resHigh * p.resLow * (p.resHigh - p.resLow) /
        (p.resHigh + p.resLow) ^ 2 *
        (4 * nl.quadCoeff ^ 2 + 6 * nl.cubicCoeff +
          15 * nl.cubicCoeff ^ 2 * (c * T) * (p.resHigh + p.resLow))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hTpos : 0 < T := hT
  simp only [hTpos, ↓reduceDIte]
  set pT := p.withTemp T hTpos
  have hκ_eq : pT.noiseScale = c * T := by
    rw [KLJNParams.noiseScale_withTemp]
    dsimp only [c]
    ring
  have hκ_ne : pT.noiseScale ≠ 0 := pT.noiseScale_pos.ne'
  rw [expected_nonlinearWirePower_noiseLaw pT nl p.resHigh_pos p.resLow_pos,
      powerFlowFactor_eq, ← hκ_eq]
  field_simp [hκ_ne]

/-! ### Rescaled channel representation and Dominated Convergence proofs as `T_eff → 0^+` -/

/-- Rescaled nonlinear transfer function `u ↦ A (u + s B u^2 + s^2 C u^3)` satisfying
`nonlinearOutput nl (s * u) = s * rescaledOutput nl s u`. -/
def rescaledOutput (nl : NonlinearityParams) (s u : ℝ) : ℝ :=
  nl.gain * (u + s * nl.quadCoeff * u ^ 2 + s ^ 2 * nl.cubicCoeff * u ^ 3)

private lemma nonlinearOutput_mul_eq_rescaled (nl : NonlinearityParams) (s u : ℝ) :
    nonlinearOutput nl (s * u) = s * rescaledOutput nl s u := by
  rw [nonlinearOutput_eq]
  unfold rescaledOutput
  ring

private lemma rescaledOutput_zero (nl : NonlinearityParams) (u : ℝ) :
    rescaledOutput nl 0 u = nonlinearOutput (NonlinearityParams.ideal nl.gain) u := by
  unfold rescaledOutput
  rw [nonlinearOutput_linear (NonlinearityParams.ideal_quadCoeff nl.gain)
        (NonlinearityParams.ideal_cubicCoeff nl.gain), NonlinearityParams.ideal_gain]
  ring

/-- Rescaled `γ`-sample average wire power evaluated on unit-scale noise `ω` at noise amplitude
`s = √κ`. -/
noncomputable def rescaledSampleAvgPower (nl : NonlinearityParams) (R_A R_B : ℝ) (s : ℝ)
    {γ : ℕ} (ω : Fin γ → ℝ × ℝ) : ℝ :=
  (∑ i : Fin γ, wirePower R_A R_B (rescaledOutput nl s (ω i).1)
    (rescaledOutput nl s (ω i).2)) / (γ : ℝ)

private lemma continuous_rescaledSampleAvgPower_scale (nl : NonlinearityParams) (R_A R_B : ℝ)
    {γ : ℕ} (ω : Fin γ → ℝ × ℝ) :
    Continuous (fun s : ℝ ↦ rescaledSampleAvgPower nl R_A R_B s ω) := by
  unfold rescaledSampleAvgPower rescaledOutput
  simp_rw [wirePower_eq]
  fun_prop

private lemma measurable_rescaledSampleAvgPower_omega (nl : NonlinearityParams) (R_A R_B : ℝ)
    (s : ℝ) (γ : ℕ) :
    Measurable (fun ω : Fin γ → ℝ × ℝ ↦ rescaledSampleAvgPower nl R_A R_B s ω) := by
  unfold rescaledSampleAvgPower rescaledOutput
  simp_rw [wirePower_eq]
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have h1 : Measurable (fun ω : Fin γ → ℝ × ℝ ↦ (ω i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable (fun ω : Fin γ → ℝ × ℝ ↦ (ω i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  fun_prop

private lemma sampleAvgPower_scale_eq (nl : NonlinearityParams) (R_A R_B : ℝ) (s : ℝ)
    {γ : ℕ} (ω : Fin γ → ℝ × ℝ) :
    sampleAvgPower nl R_A R_B (fun i ↦ (s * (ω i).1, s * (ω i).2)) =
      s ^ 2 * rescaledSampleAvgPower nl R_A R_B s ω := by
  rw [sampleAvgPower_eq]
  unfold rescaledSampleAvgPower
  have hterm : ∀ i : Fin γ,
      nonlinearWirePower nl R_A R_B (s * (ω i).1) (s * (ω i).2) =
        s ^ 2 * wirePower R_A R_B (rescaledOutput nl s (ω i).1)
          (rescaledOutput nl s (ω i).2) := by
    intro i
    rw [nonlinearWirePower_eq, nonlinearOutput_mul_eq_rescaled, nonlinearOutput_mul_eq_rescaled,
        wirePower_eq, wirePower_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]

private lemma unitTemp_pos (p : KLJNParams) : 0 < 1 / (4 * p.boltzmann * p.bandwidth) := by
  have hk := p.boltzmann_pos
  have hf := p.bandwidth_pos
  positivity

private lemma measurePreserving_scale_sampleLaw (p : KLJNParams) (T : ℝ) (hT : 0 < T)
    {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (γ : ℕ) :
    MeasurePreserving
      (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦
        (Real.sqrt (4 * p.boltzmann * T * p.bandwidth) * (ω i).1,
         Real.sqrt (4 * p.boltzmann * T * p.bandwidth) * (ω i).2))
      (sampleLaw (p.withTemp (1 / (4 * p.boltzmann * p.bandwidth)) (unitTemp_pos p)) R_A R_B γ)
      (sampleLaw (p.withTemp T hT) R_A R_B γ) := by
  set p₀ := p.withTemp (1 / (4 * p.boltzmann * p.bandwidth)) (unitTemp_pos p)
  set s := Real.sqrt (4 * p.boltzmann * T * p.bandwidth)
  have hκ0 : p₀.noiseScale = 1 := by
    rw [KLJNParams.noiseScale_withTemp]
    have hk := p.boltzmann_pos.ne'
    have hf := p.bandwidth_pos.ne'
    field_simp [hk, hf]
  have hs2 : s ^ 2 = (p.withTemp T hT).noiseScale := by
    dsimp only [s]
    rw [Real.sq_sqrt (by
      have hk := p.boltzmann_pos
      have hf := p.bandwidth_pos
      positivity), KLJNParams.noiseScale_withTemp]
  have hscale_gauss : ∀ {R : ℝ}, 0 < R →
      MeasurePreserving (fun u : ℝ ↦ s * u)
        (gaussianReal 0 (p₀.johnsonVarianceNNReal R))
        (gaussianReal 0 ((p.withTemp T hT).johnsonVarianceNNReal R)) := by
    intro R hR
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, p₀.coe_johnsonVarianceNNReal hR,
      (p.withTemp T hT).coe_johnsonVarianceNNReal hR, KLJNParams.johnsonVariance_eq, hκ0, hs2]
    ring
  have hpair : MeasurePreserving (fun x : ℝ × ℝ ↦ (s * x.1, s * x.2))
      (noiseLaw p₀ R_A R_B) (noiseLaw (p.withTemp T hT) R_A R_B) := by
    rw [noiseLaw_eq, noiseLaw_eq]
    exact (hscale_gauss hA).prod (hscale_gauss hB)
  rw [sampleLaw_eq, sampleLaw_eq]
  refine ⟨Measurable.of_eval (fun i ↦ hpair.measurable.comp (measurable_pi_apply i)), ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin γ ↦ noiseLaw p₀ R_A R_B)
    (f := fun _ : Fin γ ↦ fun x : ℝ × ℝ ↦ (s * x.1, s * x.2))
    (fun _ ↦ hpair.measurable.aemeasurable)
  rw [hpi]
  simp only [hpair.map_eq]

/-- Low-temperature defense (Abstract `paper.md:10`, Section 1.5 `paper.md:75`, Section 3
`paper.md:161`, Section 4 `paper.md:182`): for every fixed sample size `γ > 0` and every
nonlinear amplifier `(A, B, C)` with `A ≠ 0`, decreasing the effective temperature `T_eff → 0^+`
drives Eve's power-flow guessing probability `p(γ, T_eff)` to perfect security `1 / 2`. -/
theorem tendsto_eveCorrectProb_half_as_tempEff_zero (p : KLJNParams)
    {nl : NonlinearityParams} (hgain : nl.gain ≠ 0) {γ : ℕ} (hγ : 0 < γ) :
    Tendsto
      (fun T : ℝ ↦ if hT : 0 < T then eveCorrectProb (p.withTemp T hT) nl γ else 1 / 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  set p₀ : KLJNParams := p.withTemp (1 / (4 * p.boltzmann * p.bandwidth)) (unitTemp_pos p)
  set P₀ : Measure (Fin γ → ℝ × ℝ) := sampleLaw p₀ p.resHigh p.resLow γ
  set s : ℝ → ℝ := fun T ↦ Real.sqrt (4 * p.boltzmann * T * p.bandwidth)
  set F : ℝ → (Fin γ → ℝ × ℝ) → ℝ := fun T ↦
    Set.indicator {ω | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω}
      (1 : (Fin γ → ℝ × ℝ) → ℝ)
  set f₀ : (Fin γ → ℝ × ℝ) → ℝ :=
    Set.indicator {ω | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω}
      (1 : (Fin γ → ℝ × ℝ) → ℝ)
  have hzero_eq : ∀ ω : Fin γ → ℝ × ℝ,
      rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω =
        sampleAvgPower (NonlinearityParams.ideal nl.gain) p.resHigh p.resLow ω := by
    intro ω
    rw [sampleAvgPower_eq]
    unfold rescaledSampleAvgPower
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nonlinearWirePower_eq, rescaledOutput_zero, rescaledOutput_zero]
  have hP₀_zero : P₀ {ω | rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω = 0} = 0 := by
    have hset : {ω : Fin γ → ℝ × ℝ | rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω = 0} =
        {ω : Fin γ → ℝ × ℝ |
          sampleAvgPower (NonlinearityParams.ideal nl.gain) p.resHigh p.resLow ω = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hzero_eq]
    rw [hset]
    exact idealSampleAvgPower_eq_zero_measure_zero p₀ p.resHigh_pos p.resLow_pos
      (by simpa [NonlinearityParams.ideal_gain] using hgain)
      (NonlinearityParams.ideal_quadCoeff nl.gain)
      (NonlinearityParams.ideal_cubicCoeff nl.gain) hγ
  have hf₀_int : ∫ ω, f₀ ω ∂P₀ = 1 / 2 := by
    have hmeas0 : MeasurableSet
        {ω : Fin γ → ℝ × ℝ | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω} :=
      (measurable_rescaledSampleAvgPower_omega nl p.resHigh p.resLow 0 γ) measurableSet_Ioi
    dsimp only [f₀]
    rw [integral_indicator_one hmeas0]
    have hset : {ω : Fin γ → ℝ × ℝ | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω} =
        {ω : Fin γ → ℝ × ℝ |
          0 < sampleAvgPower (NonlinearityParams.ideal nl.gain) p.resHigh p.resLow ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hzero_eq]
    rw [hset]
    have hid := eveCorrectProbHL_ideal p₀ (nl := NonlinearityParams.ideal nl.gain)
      (by simpa [NonlinearityParams.ideal_gain] using hgain)
      (NonlinearityParams.ideal_quadCoeff nl.gain)
      (NonlinearityParams.ideal_cubicCoeff nl.gain) hγ
    rw [eveCorrectProbHL_eq] at hid
    simpa [P₀, p₀] using hid
  have hs_tendsto : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous s := by unfold s; fun_prop
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [s] using h0
  have hdct : Tendsto (fun T ↦ ∫ ω, F T ω ∂P₀) (𝓝[>] 0) (𝓝 (∫ ω, f₀ ω ∂P₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun T ↦ ?_
      exact (aestronglyMeasurable_const (b := (1 : ℝ))).indicator
        ((measurable_rescaledSampleAvgPower_omega nl p.resHigh p.resLow (s T) γ)
          measurableSet_Ioi)
    · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_
      dsimp only [F]
      by_cases hmem : 0 < rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω
      · simp [hmem]
      · simp [hmem]
    · have hae : ∀ᵐ ω ∂P₀, rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω ≠ 0 := by
        rw [ae_iff]
        simpa using hP₀_zero
      filter_upwards [hae] with ω hω
      have hcont_ω : Tendsto (fun T ↦ rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω)
          (𝓝[>] 0) (𝓝 (rescaledSampleAvgPower nl p.resHigh p.resLow 0 ω)) :=
        ((continuous_rescaledSampleAvgPower_scale nl p.resHigh p.resLow ω).tendsto 0).comp
          hs_tendsto
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · have hev : ∀ᶠ T in 𝓝[>] 0, rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω < 0 :=
          hcont_ω.eventually (Iio_mem_nhds hneg)
        have hf0_val : f₀ ω = 0 := by
          dsimp only [f₀]
          simp [not_lt.mpr hneg.le]
        rw [hf0_val]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with T hT
        dsimp only [F]
        simp [not_lt.mpr hT.le]
      · have hev : ∀ᶠ T in 𝓝[>] 0, 0 < rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω :=
          hcont_ω.eventually (Ioi_mem_nhds hpos)
        have hf0_val : f₀ ω = 1 := by
          dsimp only [f₀]
          simp [hpos]
        rw [hf0_val]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with T hT
        dsimp only [F]
        simp [hT]
  rw [hf₀_int] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hTpos : 0 < T := hT
  simp only [hTpos, ↓reduceDIte, eveCorrectProb_eq_HL, eveCorrectProbHL_eq,
    KLJNParams.withTemp_resHigh, KLJNParams.withTemp_resLow]
  have hs_pos : 0 < s T := Real.sqrt_pos.mpr (by
    have hk := p.boltzmann_pos
    have hf := p.bandwidth_pos
    positivity)
  have hmp := measurePreserving_scale_sampleLaw p T hTpos p.resHigh_pos p.resLow_pos γ
  have hmeas_T : MeasurableSet {ω : Fin γ → ℝ × ℝ |
      0 < sampleAvgPower nl p.resHigh p.resLow ω} :=
    (measurable_sampleAvgPower nl p.resHigh p.resLow γ) measurableSet_Ioi
  have hpre : (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ (s T * (ω i).1, s T * (ω i).2)) ⁻¹'
      {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω} =
      {ω | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sampleAvgPower_scale_eq,
      mul_pos_iff_of_pos_left (sq_pos_of_pos hs_pos)]
  have hmeas_res : MeasurableSet
      {ω : Fin γ → ℝ × ℝ | 0 < rescaledSampleAvgPower nl p.resHigh p.resLow (s T) ω} :=
    (measurable_rescaledSampleAvgPower_omega nl p.resHigh p.resLow (s T) γ) measurableSet_Ioi
  dsimp only [F]
  rw [integral_indicator_one hmeas_res, ← hpre, Measure.real, Measure.real]
  exact congrArg ENNReal.toReal (hmp.measure_preimage hmeas_T.nullMeasurableSet)

/-- Low-temperature bit-error convergence: for every fixed `γ > 0` and `nl` with `A ≠ 0`, Eve's
bit error `ε(γ, T_eff) = 1 - p(γ, T_eff)` converges to `1 / 2` as `T_eff → 0^+`
(Equation (6), Figure 4, `paper.md:158-161`). -/
theorem tendsto_eveBitError_half_as_tempEff_zero (p : KLJNParams)
    {nl : NonlinearityParams} (hgain : nl.gain ≠ 0) {γ : ℕ} (hγ : 0 < γ) :
    Tendsto
      (fun T : ℝ ↦ if hT : 0 < T then eveBitError (p.withTemp T hT) nl γ else 1 / 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hp := tendsto_eveCorrectProb_half_as_tempEff_zero p hgain hγ
  have hsub : Tendsto
      (fun T : ℝ ↦ 1 - if hT : 0 < T then eveCorrectProb (p.withTemp T hT) nl γ else 1 / 2)
      (𝓝[>] 0) (𝓝 (1 - 1 / 2)) :=
    tendsto_const_nhds.sub hp
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hsub
  refine hsub.congr fun T ↦ ?_
  by_cases hT : 0 < T
  · simp [hT, eveBitError_eq]
  · simp [hT]; norm_num

/-- Rescaled `γ`-sample wire observable map `((U_{w,i}/√κ, I_{w,i}/√κ))_{i < γ}` evaluated on raw
noise samples `ω`. -/
noncomputable def rescaledWireTranscript (p : KLJNParams) (nl : NonlinearityParams)
    (R_A R_B : ℝ) {γ : ℕ} (ω : Fin γ → ℝ × ℝ) : Fin γ → ℝ × ℝ :=
  fun i ↦
    let s := Real.sqrt p.noiseScale
    (nonlinearWireVoltage nl R_A R_B (ω i).1 (ω i).2 / s,
     nonlinearWireCurrent nl R_A R_B (ω i).1 (ω i).2 / s)

private lemma rescaledWireTranscript_scale_eq (p : KLJNParams) (T : ℝ) (hT : 0 < T)
    (nl : NonlinearityParams) (R_A R_B : ℝ) {γ : ℕ} (ω : Fin γ → ℝ × ℝ) :
    let s := Real.sqrt (4 * p.boltzmann * T * p.bandwidth)
    rescaledWireTranscript (p.withTemp T hT) nl R_A R_B (fun i ↦ (s * (ω i).1, s * (ω i).2)) =
      fun i ↦
        (wireVoltage R_A R_B (rescaledOutput nl s (ω i).1) (rescaledOutput nl s (ω i).2),
         wireCurrent R_A R_B (rescaledOutput nl s (ω i).1) (rescaledOutput nl s (ω i).2)) := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    have hk := p.boltzmann_pos
    have hf := p.bandwidth_pos
    positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  ext i
  · unfold rescaledWireTranscript
    dsimp only
    rw [KLJNParams.noiseScale_withTemp, nonlinearWireVoltage_eq,
        nonlinearOutput_mul_eq_rescaled, nonlinearOutput_mul_eq_rescaled,
        wireVoltage_eq, wireVoltage_eq]
    change (R_B * (s * rescaledOutput nl s (ω i).1) + R_A * (s * rescaledOutput nl s (ω i).2)) /
      (R_A + R_B) / s = _
    field_simp [hs_ne]
  · unfold rescaledWireTranscript
    dsimp only
    rw [KLJNParams.noiseScale_withTemp, nonlinearWireCurrent_eq,
        nonlinearOutput_mul_eq_rescaled, nonlinearOutput_mul_eq_rescaled,
        wireCurrent_eq, wireCurrent_eq]
    change (s * rescaledOutput nl s (ω i).1 - s * rescaledOutput nl s (ω i).2) /
      (R_A + R_B) / s = _
    field_simp [hs_ne]

/-- Weak convergence to perfect indistinguishability as `T_eff → 0^+`: for every fixed sample size
`γ` and every bounded continuous test function `f : (Fin γ → ℝ × ℝ) → ℝ`, the difference between
Eve's expected test outputs under `HL` and `LH` on the rescaled channel transcript
`((U_{w,i}/√κ, I_{w,i}/√κ))_{i < γ}` vanishes as `T_eff → 0^+` (`paper.md:10,75,161`). -/
theorem tendsto_rescaled_channel_expectation_diff_zero (p : KLJNParams)
    (nl : NonlinearityParams) (γ : ℕ)
    (f : (Fin γ → ℝ × ℝ) → ℝ) (hf_cont : Continuous f) (M : ℝ) (hf_bd : ∀ y, |f y| ≤ M) :
    Tendsto (fun T : ℝ ↦
      if hT : 0 < T then
        (∫ ω, f (rescaledWireTranscript (p.withTemp T hT) nl p.resHigh p.resLow ω)
          ∂(sampleLaw (p.withTemp T hT) p.resHigh p.resLow γ)) -
        (∫ ω, f (rescaledWireTranscript (p.withTemp T hT) nl p.resLow p.resHigh ω)
          ∂(sampleLaw (p.withTemp T hT) p.resLow p.resHigh γ))
      else 0) (𝓝[>] 0) (𝓝 0) := by
  set p₀ : KLJNParams := p.withTemp (1 / (4 * p.boltzmann * p.bandwidth)) (unitTemp_pos p)
  set s : ℝ → ℝ := fun T ↦ Real.sqrt (4 * p.boltzmann * T * p.bandwidth)
  have hs_tendsto : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous s := by unfold s; fun_prop
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [s] using h0
  have hside : ∀ {R_A R_B : ℝ}, 0 < R_A → 0 < R_B →
      Tendsto (fun T : ℝ ↦
        if hT : 0 < T then
          ∫ ω, f (rescaledWireTranscript (p.withTemp T hT) nl R_A R_B ω)
            ∂(sampleLaw (p.withTemp T hT) R_A R_B γ)
        else 0) (𝓝[>] 0)
        (𝓝 (∫ y, f (fun i ↦ (nl.gain * (y i).1, nl.gain * (y i).2))
          ∂(idealSampleWireLaw p₀ R_A R_B γ))) := by
    intro R_A R_B hA hB
    set G : ℝ → (Fin γ → ℝ × ℝ) → ℝ := fun T ω ↦
      f (fun i ↦ (wireVoltage R_A R_B (rescaledOutput nl (s T) (ω i).1)
                    (rescaledOutput nl (s T) (ω i).2),
                  wireCurrent R_A R_B (rescaledOutput nl (s T) (ω i).1)
                    (rescaledOutput nl (s T) (ω i).2)))
    set g₀ : (Fin γ → ℝ × ℝ) → ℝ := fun ω ↦
      f (fun i ↦ (wireVoltage R_A R_B (rescaledOutput nl 0 (ω i).1)
                    (rescaledOutput nl 0 (ω i).2),
                  wireCurrent R_A R_B (rescaledOutput nl 0 (ω i).1)
                    (rescaledOutput nl 0 (ω i).2)))
    have hlim_P₀ : Tendsto (fun T ↦ ∫ ω, G T ω ∂(sampleLaw p₀ R_A R_B γ)) (𝓝[>] 0)
        (𝓝 (∫ ω, g₀ ω ∂(sampleLaw p₀ R_A R_B γ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
        (integrable_const M) ?_
      · refine Eventually.of_forall fun T ↦ Continuous.aestronglyMeasurable ?_
        refine hf_cont.comp (continuous_pi fun i ↦ Continuous.prodMk ?_ ?_)
        · simp_rw [wireVoltage_eq]; unfold rescaledOutput; fun_prop
        · simp_rw [wireCurrent_eq]; unfold rescaledOutput; fun_prop
      · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        exact hf_bd _
      · refine Eventually.of_forall fun ω ↦ ?_
        have hcont_s : Continuous (fun r : ℝ ↦
            f (fun i ↦ (wireVoltage R_A R_B (rescaledOutput nl r (ω i).1)
                          (rescaledOutput nl r (ω i).2),
                        wireCurrent R_A R_B (rescaledOutput nl r (ω i).1)
                          (rescaledOutput nl r (ω i).2)))) := by
          refine hf_cont.comp (continuous_pi fun i ↦ Continuous.prodMk ?_ ?_)
          · simp_rw [wireVoltage_eq]; unfold rescaledOutput; fun_prop
          · simp_rw [wireCurrent_eq]; unfold rescaledOutput; fun_prop
        exact (hcont_s.tendsto 0).comp hs_tendsto
    have hg₀_eq : ∫ ω, g₀ ω ∂(sampleLaw p₀ R_A R_B γ) =
        ∫ y, f (fun i ↦ (nl.gain * (y i).1, nl.gain * (y i).2))
          ∂(idealSampleWireLaw p₀ R_A R_B γ) := by
      rw [idealSampleWireLaw_eq]
      have hmeas_map : Measurable
          (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ wireObservableCLM R_A R_B (ω i)) :=
        Measurable.of_eval fun i ↦
          (wireObservableCLM R_A R_B).continuous.measurable.comp (measurable_pi_apply i)
      have hf_scaled_cont : Continuous
          (fun y : Fin γ → ℝ × ℝ ↦ f (fun i ↦ (nl.gain * (y i).1, nl.gain * (y i).2))) :=
        hf_cont.comp (continuous_pi fun i ↦ Continuous.prodMk
          (continuous_const.mul (continuous_fst.comp (continuous_apply i)))
          (continuous_const.mul (continuous_snd.comp (continuous_apply i))))
      rw [integral_map hmeas_map.aemeasurable hf_scaled_cont.aestronglyMeasurable]
      congr 1
      ext ω
      dsimp only [g₀]
      congr 1
      ext i <;>
      · rw [rescaledOutput_zero, rescaledOutput_zero,
            nonlinearOutput_linear (NonlinearityParams.ideal_quadCoeff nl.gain)
              (NonlinearityParams.ideal_cubicCoeff nl.gain),
            nonlinearOutput_linear (NonlinearityParams.ideal_quadCoeff nl.gain)
              (NonlinearityParams.ideal_cubicCoeff nl.gain),
            NonlinearityParams.ideal_gain, wireObservableCLM_apply]
        simp only [wireVoltage_eq, wireCurrent_eq]
        ring
    rw [hg₀_eq] at hlim_P₀
    refine hlim_P₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hTpos : 0 < T := hT
    simp only [hTpos, ↓reduceDIte]
    have hmp := measurePreserving_scale_sampleLaw p T hTpos hA hB γ
    have hcont_trans : Continuous
        (fun ω : Fin γ → ℝ × ℝ ↦
          f (rescaledWireTranscript (p.withTemp T hTpos) nl R_A R_B ω)) := by
      unfold rescaledWireTranscript
      refine hf_cont.comp (continuous_pi fun i ↦ Continuous.prodMk ?_ ?_)
      · simp_rw [nonlinearWireVoltage_eq, wireVoltage_eq]; fun_prop
      · simp_rw [nonlinearWireCurrent_eq, wireCurrent_eq]; fun_prop
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_trans.aestronglyMeasurable]
    congr 1
    ext ω
    exact congrArg f (rescaledWireTranscript_scale_eq p T hTpos nl R_A R_B ω).symm
  have hHL := hside p.resHigh_pos p.resLow_pos
  have hLH := hside p.resLow_pos p.resHigh_pos
  have heq_lim :
      (∫ y, f (fun i ↦ (nl.gain * (y i).1, nl.gain * (y i).2))
        ∂(idealSampleWireLaw p₀ p.resHigh p.resLow γ)) =
      (∫ y, f (fun i ↦ (nl.gain * (y i).1, nl.gain * (y i).2))
        ∂(idealSampleWireLaw p₀ p.resLow p.resHigh γ)) := by
    have heq := idealSampleWireLaw_HL_eq_LH p₀ γ
    simp only [p₀, KLJNParams.withTemp_resHigh, KLJNParams.withTemp_resLow] at heq
    rw [heq]
  have hdiff := hHL.sub hLH
  rw [heq_lim, sub_self] at hdiff
  refine hdiff.congr fun T ↦ ?_
  by_cases hT : 0 < T <;> simp [hT]

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Concrete negative-cubic parameter witness `B = 0`, `C = -10^(-4)` demonstrating
negative-coefficient power-flow reversal (`paper.md:98`) on the paper's physical benchmark scale
`paperParams`. -/
noncomputable def paperNegCubic : NonlinearityParams :=
  NonlinearityParams.orderThree 1 (-(1 : ℝ) / 10000)

/-- Unconditional joint-hypothesis witness on the paper's exact Figure 3 physical parameters
(`paperParams`, `paperD2`, `paperD3`, `paperD23`): all positivity, ordering, non-vanishing, and
asymptotic key-recovery conclusions hold simultaneously on concrete intended-domain objects. -/
theorem paper_benchmarks_nonvacuous :
    (0 < ∫ x, nonlinearWirePower paperD2 paperParams.resHigh paperParams.resLow x.1 x.2
      ∂(noiseLaw paperParams paperParams.resHigh paperParams.resLow)) ∧
    (0 < ∫ x, nonlinearWirePower paperD3 paperParams.resHigh paperParams.resLow x.1 x.2
      ∂(noiseLaw paperParams paperParams.resHigh paperParams.resLow)) ∧
    (0 < ∫ x, nonlinearWirePower paperD23 paperParams.resHigh paperParams.resLow x.1 x.2
      ∂(noiseLaw paperParams paperParams.resHigh paperParams.resLow)) ∧
    Tendsto (fun γ : ℕ ↦ eveCorrectProb paperParams paperD2 γ) atTop (𝓝 1) ∧
    Tendsto (fun γ : ℕ ↦ eveCorrectProb paperParams paperD3 γ) atTop (𝓝 1) ∧
    Tendsto (fun γ : ℕ ↦ eveCorrectProb paperParams paperD23 γ) atTop (𝓝 1) := by
  have hD2 := expected_nonlinearWirePower_HL_pos_D2 paperParams (nl := paperD2)
    (by simp) (by simp) (by simp)
  have hD3 := expected_nonlinearWirePower_HL_pos_D3 paperParams (nl := paperD3)
    (by simp) (by simp) (by simp)
  have hD23 := expected_nonlinearWirePower_HL_pos_D23 paperParams (nl := paperD23)
    (by simp) (by simp; norm_num) (Or.inl (by simp))
  exact ⟨hD2.1, hD3.1, hD23.1,
    tendsto_eveCorrectProb_one_D2 paperParams (by simp) (by simp) (by simp),
    tendsto_eveCorrectProb_one_D3 paperParams (by simp) (by simp) (by simp),
    tendsto_eveCorrectProb_one_D23 paperParams (by simp) (by simp; norm_num) (Or.inl (by simp))⟩

/-- Unconditional non-degenerate witness for negative-coefficient power-flow reversal
(`paper.md:98`) on `paperParams` with `paperNegCubic` (`B = 0`, `C = -10^(-4)`):
`𝔼[P_w]_{HL} < 0`, `𝔼[P_w]_{LH} > 0`, and Eve's positive-power guess probability converges to `0`
as `γ → ∞`. -/
theorem paper_negCubic_reversal_witness :
    (∫ x, nonlinearWirePower paperNegCubic paperParams.resHigh paperParams.resLow x.1 x.2
      ∂(noiseLaw paperParams paperParams.resHigh paperParams.resLow) < 0) ∧
    (0 < ∫ x, nonlinearWirePower paperNegCubic paperParams.resLow paperParams.resHigh x.1 x.2
      ∂(noiseLaw paperParams paperParams.resLow paperParams.resHigh)) ∧
    Tendsto (fun γ : ℕ ↦ eveCorrectProb paperParams paperNegCubic γ) atTop (𝓝 0) := by
  have hgain : paperNegCubic.gain ≠ 0 := by unfold paperNegCubic; simp
  have hB : paperNegCubic.quadCoeff = 0 := by unfold paperNegCubic; simp
  have hC_neg : paperNegCubic.cubicCoeff < 0 := by unfold paperNegCubic; simp; norm_num
  have hC_gt : -2 / (5 * paperParams.noiseScale *
      (paperParams.resHigh + paperParams.resLow)) < paperNegCubic.cubicCoeff := by
    unfold paperNegCubic
    rw [NonlinearityParams.orderThree_cubicCoeff, paperParams_noiseScale,
        paperParams_resHigh, paperParams_resLow]
    norm_num
  have hrev := expected_nonlinearWirePower_HL_neg_of_neg_cubic paperParams hgain hB hC_neg hC_gt
  have hfac : powerFlowFactor paperParams paperNegCubic
      paperParams.resHigh paperParams.resLow < 0 :=
    (expected_nonlinearWirePower_HL_neg_iff paperParams hgain).mp hrev.1
  exact ⟨hrev.1, hrev.2,
    tendsto_eveCorrectProb_zero_of_powerFlowFactor_neg paperParams hgain hfac⟩

end Papers.arxiv_2108_09370

end
