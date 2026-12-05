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
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ideal KLJN Circuit Laws and Unconditional Security (`arXiv:2108.09370`)

Formalizes the ideal (linear, Gaussian thermal noise) KLJN secure key exchange properties from
Section 1.4 (`paper.md:33-64`, Equations (1)-(2), Figure 2) and Section 3 (`paper.md:112-128`) of
Chamon and Kish (`arXiv:2108.09370`).

## Main results

* `Papers.arxiv_2108_09370.idealMeanSquareVoltage_three_levels`: ordering `LL < LH = HL < HH`
  of the three mean-square wire voltage levels (Section 1.4, Figure 2, `paper.md:56-61`).
* `Papers.arxiv_2108_09370.expected_wireVoltage_sq_of_hasLaw` and
  `expected_wireVoltage_sq_noiseLaw`: derivation of Equation (1) (`U_w^2 = 4 k T_eff R_p Δf_B`)
  from Kirchhoff's laws and independent Gaussian Johnson noise sources.
* `Papers.arxiv_2108_09370.expected_wirePower_of_hasLaw`: vanishing mean power flow
  `⟨I_w U_w⟩ = 0` in the ideal linear KLJN loop (second law of thermodynamics).
* `Papers.arxiv_2108_09370.idealWireLaw_eq_prod`: exact factorization of the joint law of
  `(U_w, I_w)` into independent centered Gaussians with variances `4 k T_eff R_p Δf_B` and
  `4 k T_eff Δf_B / (R_A + R_B)`.
* `Papers.arxiv_2108_09370.idealWireLaw_HL_eq_LH`,
  `idealSampleWireLaw_HL_eq_LH`, and `ideal_unconditional_security`: statistical
  indistinguishability of `HL` and `LH` in the ideal linear regime (Section 3, `paper.md:121`),
  yielding zero distinguishing advantage and exact guessing probability `1 / 2` for every
  measurable eavesdropper strategy.
* `Papers.arxiv_2108_09370.eveCorrectProb_ideal` and `eveBitError_ideal`: Eve's power-flow
  attack achieves exact probability `p = 1 / 2` and bit error `ε = 1 / 2` in the ideal regime.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

namespace Papers.arxiv_2108_09370

/-! ### Three mean-square voltage levels (Section 1.4, Equations (1)-(2), Figure 2) -/

/-- The `LH` and `HL` bit situations produce identical ideal mean-square wire voltages
(Section 1.4, `paper.md:56`). -/
theorem idealMeanSquareVoltage_LH_eq_HL (p : KLJNParams) :
    idealMeanSquareVoltage p bitLH = idealMeanSquareVoltage p bitHL := by
  rw [idealMeanSquareVoltage_eq, idealMeanSquareVoltage_eq]
  simp only [bitLH_fst, bitLH_snd, bitHL_fst, bitHL_snd,
    KLJNParams.resistorOf_low, KLJNParams.resistorOf_high]
  rw [parallelResistance_comm]

/-- The `LL` bit situation has strictly lower mean-square wire voltage than `LH` (`paper.md:56`). -/
theorem idealMeanSquareVoltage_LL_lt_LH (p : KLJNParams) :
    idealMeanSquareVoltage p bitLL < idealMeanSquareVoltage p bitLH := by
  rw [idealMeanSquareVoltage_eq, idealMeanSquareVoltage_eq]
  simp only [bitLL_fst, bitLL_snd, bitLH_fst, bitLH_snd,
    KLJNParams.resistorOf_low, KLJNParams.resistorOf_high]
  exact mul_lt_mul_of_pos_left (parallelResistance_LL_lt_LH p.resLow_pos p.resLow_lt_resHigh)
    p.noiseScale_pos

/-- The `HL` bit situation has strictly lower mean-square wire voltage than `HH` (`paper.md:56`). -/
theorem idealMeanSquareVoltage_HL_lt_HH (p : KLJNParams) :
    idealMeanSquareVoltage p bitHL < idealMeanSquareVoltage p bitHH := by
  rw [idealMeanSquareVoltage_eq, idealMeanSquareVoltage_eq]
  simp only [bitHL_fst, bitHL_snd, bitHH_fst, bitHH_snd,
    KLJNParams.resistorOf_low, KLJNParams.resistorOf_high]
  rw [parallelResistance_comm p.resHigh p.resLow]
  exact mul_lt_mul_of_pos_left (parallelResistance_LH_lt_HH p.resLow_pos p.resLow_lt_resHigh)
    p.noiseScale_pos

/-- Section 1.4 (`paper.md:56`, Figure 2): the four bit situations `HH`, `LL`, `LH`, `HL` produce
three distinct mean-square wire voltage levels ordered `LL < LH = HL < HH`. -/
theorem idealMeanSquareVoltage_three_levels (p : KLJNParams) :
    idealMeanSquareVoltage p bitLL < idealMeanSquareVoltage p bitLH ∧
    idealMeanSquareVoltage p bitLH = idealMeanSquareVoltage p bitHL ∧
    idealMeanSquareVoltage p bitHL < idealMeanSquareVoltage p bitHH :=
  ⟨idealMeanSquareVoltage_LL_lt_LH p,
   idealMeanSquareVoltage_LH_eq_HL p,
   idealMeanSquareVoltage_HL_lt_HH p⟩

/-! ### Moment identities on arbitrary probability spaces with independent Gaussian sources -/

private lemma integrable_pow_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hmem : MemLp X k P := by
    have h0 : MemLp id k (gaussianReal 0 v) := memLp_id_gaussianReal (k : ℝ≥0)
    have hmap : MemLp id k (P.map X) := hX.map_eq.symm ▸ h0
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hX.aemeasurable).mp hmap
  cases k with
  | zero =>
    have : IsProbabilityMeasure P := by
      have h1 : P Set.univ = 1 := by
        have hmap := hX.map_eq
        have h2 : (P.map X) Set.univ = 1 := by rw [hmap]; exact measure_univ
        rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ] at h2
        simpa using h2
      exact ⟨h1⟩
    simp
  | succ n =>
    have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ (n + 1)) P :=
      hmem.integrable_norm_pow (Nat.succ_ne_zero n)
    refine hnorm.mono' (hX.aemeasurable.aestronglyMeasurable.pow (n + 1)) ?_
    filter_upwards with ω
    simp [Real.norm_eq_abs]

private lemma integral_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ ω, id (X ω) ∂P = ∫ x, id x ∂(P.map X) :=
    (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [hX.map_eq] at h1
  exact h1.trans (integral_id_gaussianReal (μ := (0 : ℝ)) (v := v))

private lemma integral_sq_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have h1 : ∫ ω, (fun x : ℝ ↦ x ^ 2) (X ω) ∂P = ∫ x, x ^ 2 ∂(P.map X) :=
    (integral_map hX.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [hX.map_eq, TauCeti.Probability.integral_sq_gaussianReal] at h1
  simpa using h1

private lemma integral_linear_comb_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} (c₁ c₂ c₃ : ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    ∫ ω, (c₁ * f ω + c₂ * g ω + c₃ * h ω) ∂P =
      c₁ * (∫ ω, f ω ∂P) + c₂ * (∫ ω, g ω ∂P) + c₃ * (∫ ω, h ω ∂P) := by
  have h1 : Integrable (fun ω ↦ c₁ * f ω) P := hf.const_mul c₁
  have h2 : Integrable (fun ω ↦ c₂ * g ω) P := hg.const_mul c₂
  have h3 : Integrable (fun ω ↦ c₃ * h ω) P := hh.const_mul c₃
  have h12 : Integrable (fun ω ↦ c₁ * f ω + c₂ * g ω) P := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_quadratic_form_of_indep_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_A U_B : Ω → ℝ} {vA vB : ℝ≥0} (c₁ c₂ c₃ : ℝ)
    (hUA : HasLaw U_A (gaussianReal 0 vA) P) (hUB : HasLaw U_B (gaussianReal 0 vB) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, (c₁ * U_A ω ^ 2 + c₂ * (U_A ω * U_B ω) + c₃ * U_B ω ^ 2) ∂P =
      c₁ * (vA : ℝ) + c₃ * (vB : ℝ) := by
  have hsqA : Integrable (fun ω ↦ U_A ω ^ 2) P := integrable_pow_of_hasLaw_gaussian hUA 2
  have hsqB : Integrable (fun ω ↦ U_B ω ^ 2) P := integrable_pow_of_hasLaw_gaussian hUB 2
  have h1A : Integrable U_A P := by simpa using integrable_pow_of_hasLaw_gaussian hUA 1
  have h1B : Integrable U_B P := by simpa using integrable_pow_of_hasLaw_gaussian hUB 1
  have hAB : Integrable (fun ω ↦ U_A ω * U_B ω) P := hind.integrable_mul h1A h1B
  have hmul : ∫ ω, U_A ω * U_B ω ∂P = (∫ ω, U_A ω ∂P) * (∫ ω, U_B ω ∂P) :=
    hind.integral_fun_mul_eq_mul_integral hUA.aemeasurable.aestronglyMeasurable
      hUB.aemeasurable.aestronglyMeasurable
  rw [integral_linear_comb_three c₁ c₂ c₃ hsqA hAB hsqB, hmul,
      integral_of_hasLaw_gaussian hUA, integral_of_hasLaw_gaussian hUB,
      integral_sq_of_hasLaw_gaussian hUA, integral_sq_of_hasLaw_gaussian hUB]
  ring

/-- Equation (1) (`paper.md:46`): for independent centered Gaussian thermal noise voltages
`U_A ~ N(0, 4 k T_eff R_A Δf_B)` and `U_B ~ N(0, 4 k T_eff R_B Δf_B)` on any probability space,
the mean-square wire voltage equals `4 k T_eff R_p Δf_B`. -/
theorem expected_wireVoltage_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : KLJNParams) {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    {U_A U_B : Ω → ℝ}
    (hUA : HasLaw U_A (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) P)
    (hUB : HasLaw U_B (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, wireVoltage R_A R_B (U_A ω) (U_B ω) ^ 2 ∂P =
      p.noiseScale * parallelResistance R_A R_B := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  have hexp : (fun ω ↦ wireVoltage R_A R_B (U_A ω) (U_B ω) ^ 2) =
      fun ω ↦ ((R_B / (R_A + R_B)) ^ 2) * U_A ω ^ 2 +
        (2 * R_A * R_B / (R_A + R_B) ^ 2) * (U_A ω * U_B ω) +
        ((R_A / (R_A + R_B)) ^ 2) * U_B ω ^ 2 := by
    ext ω
    rw [wireVoltage_eq]
    field_simp [hsum]
    ring
  rw [hexp, integral_quadratic_form_of_indep_gaussian _ _ _ hUA hUB hind,
      p.coe_johnsonVarianceNNReal hA, p.coe_johnsonVarianceNNReal hB,
      KLJNParams.johnsonVariance_eq, KLJNParams.johnsonVariance_eq, parallelResistance_eq]
  field_simp [hsum]
  ring

/-- Mean-square wire current `𝔼[I_w^2] = 4 k T_eff Δf_B / (R_A + R_B)` in the ideal linear KLJN
circuit. -/
theorem expected_wireCurrent_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : KLJNParams) {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    {U_A U_B : Ω → ℝ}
    (hUA : HasLaw U_A (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) P)
    (hUB : HasLaw U_B (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, wireCurrent R_A R_B (U_A ω) (U_B ω) ^ 2 ∂P =
      p.noiseScale / (R_A + R_B) := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  have hexp : (fun ω ↦ wireCurrent R_A R_B (U_A ω) (U_B ω) ^ 2) =
      fun ω ↦ (1 / (R_A + R_B) ^ 2) * U_A ω ^ 2 +
        (-2 / (R_A + R_B) ^ 2) * (U_A ω * U_B ω) +
        (1 / (R_A + R_B) ^ 2) * U_B ω ^ 2 := by
    ext ω
    rw [wireCurrent_eq]
    field_simp [hsum]
    ring
  rw [hexp, integral_quadratic_form_of_indep_gaussian _ _ _ hUA hUB hind,
      p.coe_johnsonVarianceNNReal hA, p.coe_johnsonVarianceNNReal hB,
      KLJNParams.johnsonVariance_eq, KLJNParams.johnsonVariance_eq]
  field_simp [hsum]

/-- Vanishing ideal mean power flow `𝔼[I_w U_w] = 0` in the linear KLJN loop at thermal
equilibrium (Section 1.3 and Section 2, `paper.md:31,89`). -/
theorem expected_wirePower_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : KLJNParams) {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    {U_A U_B : Ω → ℝ}
    (hUA : HasLaw U_A (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) P)
    (hUB : HasLaw U_B (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, wirePower R_A R_B (U_A ω) (U_B ω) ∂P = 0 := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  have hexp : (fun ω ↦ wirePower R_A R_B (U_A ω) (U_B ω)) =
      fun ω ↦ (R_B / (R_A + R_B) ^ 2) * U_A ω ^ 2 +
        ((R_A - R_B) / (R_A + R_B) ^ 2) * (U_A ω * U_B ω) +
        (-R_A / (R_A + R_B) ^ 2) * U_B ω ^ 2 := by
    ext ω
    rw [wirePower_eq]
    field_simp [hsum]
    ring
  rw [hexp, integral_quadratic_form_of_indep_gaussian _ _ _ hUA hUB hind,
      p.coe_johnsonVarianceNNReal hA, p.coe_johnsonVarianceNNReal hB,
      KLJNParams.johnsonVariance_eq, KLJNParams.johnsonVariance_eq]
  field_simp [hsum]
  ring

private lemma hasLaw_fst_noiseLaw (p : KLJNParams) (R_A R_B : ℝ) :
    HasLaw Prod.fst (gaussianReal 0 (p.johnsonVarianceNNReal R_A)) (noiseLaw p R_A R_B) := by
  rw [noiseLaw_eq]
  exact ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩

private lemma hasLaw_snd_noiseLaw (p : KLJNParams) (R_A R_B : ℝ) :
    HasLaw Prod.snd (gaussianReal 0 (p.johnsonVarianceNNReal R_B)) (noiseLaw p R_A R_B) := by
  rw [noiseLaw_eq]
  exact ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩

private lemma indepFun_fst_snd_noiseLaw (p : KLJNParams) (R_A R_B : ℝ) :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (noiseLaw p R_A R_B) := by
  rw [noiseLaw_eq]
  exact indepFun_prod measurable_id measurable_id

/-- Canonical `noiseLaw` form of Equation (1): `𝔼[U_w^2] = 4 k T_eff R_p Δf_B` (`paper.md:46`). -/
theorem expected_wireVoltage_sq_noiseLaw (p : KLJNParams) {R_A R_B : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) :
    ∫ x, wireVoltage R_A R_B x.1 x.2 ^ 2 ∂(noiseLaw p R_A R_B) =
      p.noiseScale * parallelResistance R_A R_B :=
  expected_wireVoltage_sq_of_hasLaw p hA hB
    (hasLaw_fst_noiseLaw p R_A R_B) (hasLaw_snd_noiseLaw p R_A R_B)
    (indepFun_fst_snd_noiseLaw p R_A R_B)

/-- Canonical `noiseLaw` form of vanishing ideal power flow `𝔼[I_w U_w] = 0`. -/
theorem expected_wirePower_noiseLaw (p : KLJNParams) {R_A R_B : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) :
    ∫ x, wirePower R_A R_B x.1 x.2 ∂(noiseLaw p R_A R_B) = 0 :=
  expected_wirePower_of_hasLaw p hA hB
    (hasLaw_fst_noiseLaw p R_A R_B) (hasLaw_snd_noiseLaw p R_A R_B)
    (indepFun_fst_snd_noiseLaw p R_A R_B)

/-! ### Exact ideal joint Gaussian law and unconditional security of `HL` vs `LH` -/

private lemma integral_strongDual_prod_gaussianReal (v₁ v₂ : ℝ≥0)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ x, L x ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = 0 := by
  have hL : ∀ x : ℝ × ℝ, L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
    intro x
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h1id : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 v₁) :=
    (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl
  have h2id : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 v₂) :=
    (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl
  have h1 : Integrable (fun x : ℝ × ℝ ↦ x.1) ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) :=
    h1id.comp_fst (gaussianReal 0 v₂)
  have h2 : Integrable (fun x : ℝ × ℝ ↦ x.2) ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) :=
    h2id.comp_snd (gaussianReal 0 v₁)
  have hfun : (fun x : ℝ × ℝ ↦ L x) = fun x ↦ L (1, 0) * x.1 + L (0, 1) * x.2 := funext hL
  rw [hfun, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
  have hf : ∫ x : ℝ × ℝ, x.1 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = 0 := by
    have hmap : ∫ x : ℝ × ℝ, id x.1 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) =
        ∫ t, id t ∂(((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    simp only [Measure.map_fst_prod, measure_univ, one_smul] at hmap
    exact hmap.trans (integral_id_gaussianReal (μ := (0 : ℝ)) (v := v₁))
  have hs : ∫ x : ℝ × ℝ, x.2 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = 0 := by
    have hmap : ∫ x : ℝ × ℝ, id x.2 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) =
        ∫ t, id t ∂(((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
    simp only [Measure.map_snd_prod, measure_univ, one_smul] at hmap
    exact hmap.trans (integral_id_gaussianReal (μ := (0 : ℝ)) (v := v₂))
  rw [hf, hs]
  ring

private lemma variance_strongDual_prod_gaussianReal (v₁ v₂ : ℝ≥0)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    Var[L; (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)] =
      L (1, 0) ^ 2 * (v₁ : ℝ) + L (0, 1) ^ 2 * (v₂ : ℝ) := by
  have hL1 : MemLp (L.comp (.inl ℝ ℝ ℝ)) 2 (gaussianReal 0 v₁) :=
    IsGaussian.memLp_dual (gaussianReal 0 v₁) (L.comp (.inl ℝ ℝ ℝ)) 2 (by simp)
  have hL2 : MemLp (L.comp (.inr ℝ ℝ ℝ)) 2 (gaussianReal 0 v₂) :=
    IsGaussian.memLp_dual (gaussianReal 0 v₂) (L.comp (.inr ℝ ℝ ℝ)) 2 (by simp)
  rw [variance_dual_prod' hL1 hL2,
      variance_continuousLinearMap_gaussianReal (L.comp (.inl ℝ ℝ ℝ)),
      variance_continuousLinearMap_gaussianReal (L.comp (.inr ℝ ℝ ℝ))]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Real.coe_toNNReal _ (sq_nonneg _)]

/-- Exact joint Gaussian factorization of the ideal channel observables `(U_w, I_w)`: under
independent Johnson thermal noise sources, `U_w` and `I_w` are independent centered Gaussians with
variances `4 k T_eff R_p Δf_B` and `4 k T_eff Δf_B / (R_A + R_B)`. -/
theorem idealWireLaw_eq_prod (p : KLJNParams) {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    idealWireLaw p R_A R_B =
      (gaussianReal 0 (p.noiseScale * parallelResistance R_A R_B).toNNReal).prod
        (gaussianReal 0 (p.noiseScale / (R_A + R_B)).toNNReal) := by
  have hsum : R_A + R_B ≠ 0 := (add_pos hA hB).ne'
  set vA := p.johnsonVarianceNNReal R_A
  set vB := p.johnsonVarianceNNReal R_B
  set vU := (p.noiseScale * parallelResistance R_A R_B).toNNReal
  set vI := (p.noiseScale / (R_A + R_B)).toNNReal
  set μ : Measure (ℝ × ℝ) := (gaussianReal 0 vA).prod (gaussianReal 0 vB)
  set ν : Measure (ℝ × ℝ) := (gaussianReal 0 vU).prod (gaussianReal 0 vI)
  have hLHS : idealWireLaw p R_A R_B = μ.map (wireObservableCLM R_A R_B) := by
    rw [idealWireLaw_eq, noiseLaw_eq]
  rw [hLHS]
  have : IsGaussian μ := inferInstance
  have : IsGaussian (μ.map (wireObservableCLM R_A R_B)) :=
    isGaussian_map (wireObservableCLM R_A R_B)
  have : IsGaussian ν := inferInstance
  apply Measure.ext_of_charFunDual
  ext L
  rw [IsGaussian.charFunDual_eq L, IsGaussian.charFunDual_eq L]
  have hmean_lhs : (μ.map (wireObservableCLM R_A R_B))[L] = 0 := by
    rw [integral_map (wireObservableCLM R_A R_B).continuous.measurable.aemeasurable
          L.continuous.aestronglyMeasurable]
    exact integral_strongDual_prod_gaussianReal vA vB (L.comp (wireObservableCLM R_A R_B))
  have hmean_rhs : ν[L] = 0 := integral_strongDual_prod_gaussianReal vU vI L
  have hvar_lhs : Var[L; μ.map (wireObservableCLM R_A R_B)] =
      Var[L.comp (wireObservableCLM R_A R_B); μ] :=
    variance_map L.continuous.measurable.aemeasurable
      (wireObservableCLM R_A R_B).continuous.measurable.aemeasurable
  have hvar_eq : Var[L; μ.map (wireObservableCLM R_A R_B)] = Var[L; ν] := by
    rw [hvar_lhs, variance_strongDual_prod_gaussianReal vA vB (L.comp (wireObservableCLM R_A R_B)),
        variance_strongDual_prod_gaussianReal vU vI L]
    have hT1 : (L.comp (wireObservableCLM R_A R_B)) (1, 0) =
        L (1, 0) * (R_B / (R_A + R_B)) + L (0, 1) * (1 / (R_A + R_B)) := by
      simp only [ContinuousLinearMap.comp_apply, wireObservableCLM_apply, wireVoltage_eq,
        wireCurrent_eq]
      have hdecomp : ((R_B * 1 + R_A * 0) / (R_A + R_B), (1 - 0) / (R_A + R_B)) =
          (R_B / (R_A + R_B)) • ((1 : ℝ), (0 : ℝ)) +
            (1 / (R_A + R_B)) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      ring
    have hT2 : (L.comp (wireObservableCLM R_A R_B)) (0, 1) =
        L (1, 0) * (R_A / (R_A + R_B)) - L (0, 1) * (1 / (R_A + R_B)) := by
      simp only [ContinuousLinearMap.comp_apply, wireObservableCLM_apply, wireVoltage_eq,
        wireCurrent_eq]
      have hdecomp : ((R_B * 0 + R_A * 1) / (R_A + R_B), (0 - 1) / (R_A + R_B)) =
          (R_A / (R_A + R_B)) • ((1 : ℝ), (0 : ℝ)) +
            (-(1 / (R_A + R_B))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [neg_div]
      rw [hdecomp, map_add, map_smul, map_smul]
      ring
    have hvU : (vU : ℝ) = p.noiseScale * parallelResistance R_A R_B :=
      Real.coe_toNNReal _ (mul_pos p.noiseScale_pos (parallelResistance_pos hA hB)).le
    have hvI : (vI : ℝ) = p.noiseScale / (R_A + R_B) :=
      Real.coe_toNNReal _ (div_pos p.noiseScale_pos (add_pos hA hB)).le
    rw [hT1, hT2, hvU, hvI, p.coe_johnsonVarianceNNReal hA, p.coe_johnsonVarianceNNReal hB,
        KLJNParams.johnsonVariance_eq, KLJNParams.johnsonVariance_eq, parallelResistance_eq]
    field_simp [hsum]
    ring
  have hint_lhs : Integrable L (μ.map (wireObservableCLM R_A R_B)) :=
    IsGaussian.integrable_dual (μ.map (wireObservableCLM R_A R_B)) L
  have hint_rhs : Integrable L ν := IsGaussian.integrable_dual ν L
  have hc_lhs : ∫ x, Complex.ofReal (L x) ∂(μ.map (wireObservableCLM R_A R_B)) =
      Complex.ofReal (∫ x, L x ∂(μ.map (wireObservableCLM R_A R_B))) :=
    Complex.ofRealCLM.integral_comp_comm hint_lhs
  have hc_rhs : ∫ x, Complex.ofReal (L x) ∂ν = Complex.ofReal (∫ x, L x ∂ν) :=
    Complex.ofRealCLM.integral_comp_comm hint_rhs
  rw [hc_lhs, hc_rhs, hmean_lhs, hmean_rhs, hvar_eq]

/-- Section 3 (`paper.md:121`): in the ideal linear KLJN regime, the joint distribution of the
wire observables `(U_w, I_w)` under `HL` equals its distribution under `LH`. -/
theorem idealWireLaw_HL_eq_LH (p : KLJNParams) :
    idealWireLaw p p.resHigh p.resLow = idealWireLaw p p.resLow p.resHigh := by
  rw [idealWireLaw_eq_prod p p.resHigh_pos p.resLow_pos,
      idealWireLaw_eq_prod p p.resLow_pos p.resHigh_pos,
      parallelResistance_comm, add_comm p.resHigh p.resLow]

/-- Joint law of `γ` independent ideal channel observations `((U_{w,i}, I_{w,i}))_{i < γ}`
on `Fin γ → ℝ × ℝ`. -/
noncomputable def idealSampleWireLaw (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    Measure (Fin γ → ℝ × ℝ) :=
  (sampleLaw p R_A R_B γ).map (fun ω i ↦ wireObservableCLM R_A R_B (ω i))

/-- Pushforward formula for `idealSampleWireLaw`. -/
theorem idealSampleWireLaw_eq (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    idealSampleWireLaw p R_A R_B γ =
      (sampleLaw p R_A R_B γ).map (fun ω i ↦ wireObservableCLM R_A R_B (ω i)) := by
  rfl

/-- `idealSampleWireLaw` factors as the `γ`-fold product of `idealWireLaw`. -/
theorem idealSampleWireLaw_eq_pi (p : KLJNParams) (R_A R_B : ℝ) (γ : ℕ) :
    idealSampleWireLaw p R_A R_B γ = Measure.pi (fun _ : Fin γ ↦ idealWireLaw p R_A R_B) := by
  unfold idealSampleWireLaw
  rw [sampleLaw_eq]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin γ ↦ noiseLaw p R_A R_B)
    (f := fun _ : Fin γ ↦ wireObservableCLM R_A R_B)
    (fun _ ↦ (wireObservableCLM R_A R_B).continuous.measurable.aemeasurable)
  rw [hpi]
  simp only [idealWireLaw_eq]

/-- Multi-sample ideal statistical indistinguishability: for every sample size `γ`, the joint
distribution of `γ` i.i.d. wire observations `((U_{w,i}, I_{w,i}))_{i < γ}` under `HL` is
identical to that under `LH` (Section 3, `paper.md:121`). -/
theorem idealSampleWireLaw_HL_eq_LH (p : KLJNParams) (γ : ℕ) :
    idealSampleWireLaw p p.resHigh p.resLow γ = idealSampleWireLaw p p.resLow p.resHigh γ := by
  rw [idealSampleWireLaw_eq_pi, idealSampleWireLaw_eq_pi, idealWireLaw_HL_eq_LH]

/-- Unconditional (information-theoretic) security of the ideal linear KLJN scheme (Section 1.3
and Section 3, `paper.md:29-31,121`): for every sample size `γ` and every measurable eavesdropper
decision rule `D : (Fin γ → ℝ × ℝ) → Bool`, Eve has zero distinguishing advantage between `HL`
and `LH`, and her uniform-prior guessing probability is identically `1 / 2`. -/
theorem ideal_unconditional_security (p : KLJNParams) (γ : ℕ)
    (D : (Fin γ → ℝ × ℝ) → Bool) (hD : Measurable D) :
    (idealSampleWireLaw p p.resHigh p.resLow γ).real {y | D y = true} =
      (idealSampleWireLaw p p.resLow p.resHigh γ).real {y | D y = true} ∧
    ((idealSampleWireLaw p p.resHigh p.resLow γ).real {y | D y = true} +
      (idealSampleWireLaw p p.resLow p.resHigh γ).real {y | D y = false}) / 2 = 1 / 2 := by
  have heq := idealSampleWireLaw_HL_eq_LH p γ
  have : IsProbabilityMeasure (idealWireLaw p p.resLow p.resHigh) := by
    rw [idealWireLaw_eq_prod p p.resLow_pos p.resHigh_pos]
    infer_instance
  have : IsProbabilityMeasure (idealSampleWireLaw p p.resLow p.resHigh γ) := by
    rw [idealSampleWireLaw_eq_pi]
    infer_instance
  refine ⟨by rw [heq], ?_⟩
  rw [heq]
  set μ := idealSampleWireLaw p p.resLow p.resHigh γ
  have hS : MeasurableSet {y | D y = true} := hD (MeasurableSet.singleton true)
  have hcompl : {y | D y = false} = {y | D y = true}ᶜ := by
    ext y
    cases D y <;> simp
  rw [hcompl, probReal_compl_eq_one_sub hS]
  ring

/-! ### Zero-measure boundary and exact `1 / 2` ideal power-flow guessing probability -/

private lemma measurePreserving_pi_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    {f : α → β} (hf : MeasurePreserving f μ ν) (γ : ℕ) :
    MeasurePreserving (fun ω : Fin γ → α ↦ fun i ↦ f (ω i))
      (Measure.pi (fun _ : Fin γ ↦ μ)) (Measure.pi (fun _ : Fin γ ↦ ν)) := by
  refine ⟨Measurable.of_eval (fun i ↦ hf.measurable.comp (measurable_pi_apply i)), ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin γ ↦ μ) (f := fun _ : Fin γ ↦ f)
    (fun _ ↦ hf.measurable.aemeasurable)
  rw [hpi]
  simp only [hf.map_eq]

/-- For nondegenerate independent centered Gaussian pairs `(X_i, Y_i)`, the bilinear sum
`∑ i, X_i * Y_i` vanishes with probability zero whenever `γ > 0`. -/
theorem measure_sum_mul_eq_zero_gaussian {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {γ : ℕ} (hγ : 0 < γ) :
    (Measure.pi (fun _ : Fin γ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)))
      {y | ∑ i : Fin γ, (y i).1 * (y i).2 = 0} = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hγ.ne'
  have : NullSingletonClass (gaussianReal 0 v₁) := nullSingletonClass_gaussianReal hv₁
  have : NullSingletonClass (gaussianReal 0 v₂) := nullSingletonClass_gaussianReal hv₂
  set ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
  set S : Set (Fin (n + 1) → ℝ × ℝ) := {y | ∑ i : Fin (n + 1), (y i).1 * (y i).2 = 0}
  have hS : MeasurableSet S := by
    have hm : Measurable (fun y : Fin (n + 1) → ℝ × ℝ ↦ ∑ i : Fin (n + 1), (y i).1 * (y i).2) := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (measurable_fst.comp (measurable_pi_apply i)).mul
        (measurable_snd.comp (measurable_pi_apply i))
    exact hm (MeasurableSet.singleton 0)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) (0 : Fin (n + 1))
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) (0 : Fin (n + 1))).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet]
  set T : Set ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) := e.symm ⁻¹' S
  have hT : MeasurableSet T := e.symm.measurable hS
  rw [Measure.prod_apply_symm hT]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hT)).mpr ?_
  filter_upwards with z
  set rem : ℝ := ∑ j : Fin n, (z j).1 * (z j).2
  have hslice : (fun x : ℝ × ℝ ↦ (x, z)) ⁻¹' T = {x : ℝ × ℝ | x.1 * x.2 + rem = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, S]
    have hsum_eq :
        ∑ i : Fin (n + 1), (e.symm (x, z) i).1 * (e.symm (x, z) i).2 = x.1 * x.2 + rem := by
      rw [Fin.sum_univ_succAbove (fun i : Fin (n + 1) ↦ (e.symm (x, z) i).1 * (e.symm (x, z) i).2)
        (0 : Fin (n + 1))]
      simp [e, MeasurableEquiv.piFinSuccAbove, rem]
    rw [hsum_eq]
  rw [hslice]
  have hslice_meas : MeasurableSet {x : ℝ × ℝ | x.1 * x.2 + rem = 0} := by
    have hm : Measurable (fun x : ℝ × ℝ ↦ x.1 * x.2 + rem) :=
      (measurable_fst.mul measurable_snd).add measurable_const
    exact hm (MeasurableSet.singleton 0)
  change ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) {x : ℝ × ℝ | x.1 * x.2 + rem = 0} = 0
  rw [Measure.prod_apply hslice_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hslice_meas)).mpr ?_
  have hne0 : ∀ᵐ u ∂(gaussianReal 0 v₁), u ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with u hu
  have hfiber : Prod.mk u ⁻¹' {x : ℝ × ℝ | x.1 * x.2 + rem = 0} = {-rem / u} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [eq_div_iff hu]
      linarith
    · intro h
      rw [h, mul_div_cancel₀ _ hu]
      ring
  rw [hfiber]
  exact measure_singleton (-rem / u)

/-- For nondegenerate independent centered Gaussian pairs `(X_i, Y_i)`, the probability that the
sum `∑ i, X_i * Y_i` is strictly positive equals `1 / 2` whenever `γ > 0`. -/
theorem measureReal_sum_mul_pos_gaussian {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {γ : ℕ} (hγ : 0 < γ) :
    (Measure.pi (fun _ : Fin γ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂))).real
      {y | 0 < ∑ i : Fin γ, (y i).1 * (y i).2} = 1 / 2 := by
  set ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
  set μ : Measure (Fin γ → ℝ × ℝ) := Measure.pi (fun _ : Fin γ ↦ ν)
  set S : (Fin γ → ℝ × ℝ) → ℝ := fun y ↦ ∑ i : Fin γ, (y i).1 * (y i).2
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_fst.comp (measurable_pi_apply i)).mul
      (measurable_snd.comp (measurable_pi_apply i))
  have hflip1 : MeasurePreserving (fun x : ℝ × ℝ ↦ (x.1, -x.2)) ν ν := by
    have hneg : MeasurePreserving (fun t : ℝ ↦ -t) (gaussianReal 0 v₂) (gaussianReal 0 v₂) :=
      ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v₂)⟩
    exact (MeasurePreserving.id (gaussianReal 0 v₁)).prod hneg
  have hflip : MeasurePreserving (fun y : Fin γ → ℝ × ℝ ↦ fun i ↦ ((y i).1, -(y i).2)) μ μ :=
    measurePreserving_pi_map hflip1 γ
  have hpos_eq_neg : μ {y | 0 < S y} = μ {y | S y < 0} := by
    have hpre : (fun y : Fin γ → ℝ × ℝ ↦ fun i ↦ ((y i).1, -(y i).2)) ⁻¹' {y | S y < 0} =
        {y | 0 < S y} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, mul_neg, Finset.sum_neg_distrib,
        neg_lt_zero]
    rw [← hpre]
    exact hflip.measure_preimage (hS_meas measurableSet_Iio).nullMeasurableSet
  have hzero : μ {y | S y = 0} = 0 := measure_sum_mul_eq_zero_gaussian hv₁ hv₂ hγ
  have hunion : ({y | 0 < S y} ∪ {y | S y < 0}) ∪ {y | S y = 0} = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (S y) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint {y | 0 < S y} {y | S y < 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  have hdisj2 : Disjoint ({y | 0 < S y} ∪ {y | S y < 0}) {y | S y = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have hsum_meas : μ {y | 0 < S y} + μ {y | S y < 0} = 1 := by
    have h1 := measure_union (μ := μ) hdisj2 (hS_meas (MeasurableSet.singleton 0))
    rw [hunion, measure_univ, hzero, add_zero,
        measure_union (μ := μ) hdisj1 (hS_meas measurableSet_Iio)] at h1
    exact h1.symm
  rw [← hpos_eq_neg] at hsum_meas
  have hreal : μ.real {y | 0 < S y} + μ.real {y | 0 < S y} = 1 := by
    have hfin : μ {y | 0 < S y} ≠ ⊤ := measure_ne_top μ _
    have h1 := congrArg ENNReal.toReal hsum_meas
    rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h1
    exact h1
  linarith

/-- In the ideal linear regime (`B = 0`, `C = 0`, `A ≠ 0`), the sample-average wire power equals
zero with probability zero whenever `γ > 0`. -/
theorem idealSampleAvgPower_eq_zero_measure_zero (p : KLJNParams) {R_A R_B : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hquad : nl.quadCoeff = 0) (hcubic : nl.cubicCoeff = 0)
    {γ : ℕ} (hγ : 0 < γ) :
    sampleLaw p R_A R_B γ {ω | sampleAvgPower nl R_A R_B ω = 0} = 0 := by
  set vU := (p.noiseScale * parallelResistance R_A R_B).toNNReal
  set vI := (p.noiseScale / (R_A + R_B)).toNNReal
  have hvU : vU ≠ 0 := by
    intro h
    have h0 : (vU : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _ (mul_pos p.noiseScale_pos (parallelResistance_pos hA hB)).le] at h0
    exact (mul_pos p.noiseScale_pos (parallelResistance_pos hA hB)).ne' h0
  have hvI : vI ≠ 0 := by
    intro h
    have h0 : (vI : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _ (div_pos p.noiseScale_pos (add_pos hA hB)).le] at h0
    exact (div_pos p.noiseScale_pos (add_pos hA hB)).ne' h0
  have hmap_law : idealSampleWireLaw p R_A R_B γ =
      Measure.pi (fun _ : Fin γ ↦ (gaussianReal 0 vU).prod (gaussianReal 0 vI)) := by
    rw [idealSampleWireLaw_eq_pi, idealWireLaw_eq_prod p hA hB]
  have hγ_ne : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hγ.ne'
  have hA2_ne : nl.gain ^ 2 ≠ 0 := pow_ne_zero 2 hgain
  have hpre : (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ wireObservableCLM R_A R_B (ω i)) ⁻¹'
      {y | ∑ i : Fin γ, (y i).1 * (y i).2 = 0} =
      {ω | sampleAvgPower nl R_A R_B ω = 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sampleAvgPower_eq, div_eq_zero_iff,
      hγ_ne, or_false]
    have hterm : ∀ i : Fin γ, nonlinearWirePower nl R_A R_B (ω i).1 (ω i).2 =
        nl.gain ^ 2 * ((wireObservableCLM R_A R_B (ω i)).1 *
          (wireObservableCLM R_A R_B (ω i)).2) := by
      intro i
      rw [nonlinearWirePower_eq, nonlinearOutput_linear hquad hcubic,
          nonlinearOutput_linear hquad hcubic, wirePower_eq_mul, wireObservableCLM_apply]
      simp only [wireVoltage_eq, wireCurrent_eq]
      ring
    simp_rw [hterm, ← Finset.mul_sum, mul_eq_zero, hA2_ne, false_or]
  have hmeas_map : Measurable (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ wireObservableCLM R_A R_B (ω i)) :=
    Measurable.of_eval fun i ↦
      (wireObservableCLM R_A R_B).continuous.measurable.comp (measurable_pi_apply i)
  have hset_meas : MeasurableSet {y : Fin γ → ℝ × ℝ | ∑ i : Fin γ, (y i).1 * (y i).2 = 0} := by
    have hm : Measurable (fun y : Fin γ → ℝ × ℝ ↦ ∑ i : Fin γ, (y i).1 * (y i).2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))
    exact hm (MeasurableSet.singleton 0)
  rw [← hpre, ← Measure.map_apply hmeas_map hset_meas]
  change idealSampleWireLaw p R_A R_B γ {y | ∑ i : Fin γ, (y i).1 * (y i).2 = 0} = 0
  rw [hmap_law]
  exact measure_sum_mul_eq_zero_gaussian hvU hvI hγ

/-- In the ideal linear regime (`B = 0`, `C = 0`, `A ≠ 0`), Eve's conditional probability of
correctly guessing `HL` via the power-flow test is identically `1 / 2` for every `γ > 0`. -/
theorem eveCorrectProbHL_ideal (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hquad : nl.quadCoeff = 0) (hcubic : nl.cubicCoeff = 0)
    {γ : ℕ} (hγ : 0 < γ) :
    eveCorrectProbHL p nl γ = 1 / 2 := by
  rw [eveCorrectProbHL_eq]
  set vU := (p.noiseScale * parallelResistance p.resHigh p.resLow).toNNReal
  set vI := (p.noiseScale / (p.resHigh + p.resLow)).toNNReal
  have hvU : vU ≠ 0 := by
    intro h
    have h0 : (vU : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _
      (mul_pos p.noiseScale_pos (parallelResistance_pos p.resHigh_pos p.resLow_pos)).le] at h0
    exact (mul_pos p.noiseScale_pos (parallelResistance_pos p.resHigh_pos p.resLow_pos)).ne' h0
  have hvI : vI ≠ 0 := by
    intro h
    have h0 : (vI : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _
      (div_pos p.noiseScale_pos (add_pos p.resHigh_pos p.resLow_pos)).le] at h0
    exact (div_pos p.noiseScale_pos (add_pos p.resHigh_pos p.resLow_pos)).ne' h0
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hA2_pos : 0 < nl.gain ^ 2 := sq_pos_of_ne_zero hgain
  have hpre : (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ wireObservableCLM p.resHigh p.resLow (ω i)) ⁻¹'
      {y | 0 < ∑ i : Fin γ, (y i).1 * (y i).2} =
      {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sampleAvgPower_eq,
      div_pos_iff_of_pos_right hγ_pos]
    have hterm : ∀ i : Fin γ, nonlinearWirePower nl p.resHigh p.resLow (ω i).1 (ω i).2 =
        nl.gain ^ 2 * ((wireObservableCLM p.resHigh p.resLow (ω i)).1 *
          (wireObservableCLM p.resHigh p.resLow (ω i)).2) := by
      intro i
      rw [nonlinearWirePower_eq, nonlinearOutput_linear hquad hcubic,
          nonlinearOutput_linear hquad hcubic, wirePower_eq_mul, wireObservableCLM_apply]
      simp only [wireVoltage_eq, wireCurrent_eq]
      ring
    simp_rw [hterm, ← Finset.mul_sum, mul_pos_iff_of_pos_left hA2_pos]
  have hmeas_map : Measurable
      (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ wireObservableCLM p.resHigh p.resLow (ω i)) :=
    Measurable.of_eval fun i ↦
      (wireObservableCLM p.resHigh p.resLow).continuous.measurable.comp (measurable_pi_apply i)
  have hset_meas : MeasurableSet {y : Fin γ → ℝ × ℝ | 0 < ∑ i : Fin γ, (y i).1 * (y i).2} := by
    have hm : Measurable (fun y : Fin γ → ℝ × ℝ ↦ ∑ i : Fin γ, (y i).1 * (y i).2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_fst.comp (measurable_pi_apply i)).mul
          (measurable_snd.comp (measurable_pi_apply i))
    exact hm measurableSet_Ioi
  rw [← hpre, Measure.real, ← Measure.map_apply hmeas_map hset_meas]
  change (idealSampleWireLaw p p.resHigh p.resLow γ).real
    {y | 0 < ∑ i : Fin γ, (y i).1 * (y i).2} = 1 / 2
  rw [idealSampleWireLaw_eq_pi, idealWireLaw_eq_prod p p.resHigh_pos p.resLow_pos]
  exact measureReal_sum_mul_pos_gaussian hvU hvI hγ

/-- Exact Alice-Bob swap symmetry of Eve's conditional guessing probabilities:
`eveCorrectProbLH p nl γ = eveCorrectProbHL p nl γ` for all parameters `p`, `nl`, `γ`. -/
theorem eveCorrectProbLH_eq_HL (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveCorrectProbLH p nl γ = eveCorrectProbHL p nl γ := by
  rw [eveCorrectProbLH_eq, eveCorrectProbHL_eq]
  have hswap1 : MeasurePreserving Prod.swap (noiseLaw p p.resLow p.resHigh)
      (noiseLaw p p.resHigh p.resLow) := by
    rw [noiseLaw_eq, noiseLaw_eq]
    exact Measure.measurePreserving_swap
  have hswap : MeasurePreserving (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ (ω i).swap)
      (sampleLaw p p.resLow p.resHigh γ) (sampleLaw p p.resHigh p.resLow γ) := by
    rw [sampleLaw_eq, sampleLaw_eq]
    exact measurePreserving_pi_map hswap1 γ
  have hpre : (fun ω : Fin γ → ℝ × ℝ ↦ fun i ↦ (ω i).swap) ⁻¹'
      {ω | 0 < sampleAvgPower nl p.resHigh p.resLow ω} =
      {ω | sampleAvgPower nl p.resLow p.resHigh ω < 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sampleAvgPower_eq]
    have hterm : ∀ i : Fin γ,
        nonlinearWirePower nl p.resHigh p.resLow (ω i).swap.1 (ω i).swap.2 =
          -nonlinearWirePower nl p.resLow p.resHigh (ω i).1 (ω i).2 :=
      fun i ↦ nonlinearWirePower_swap nl p.resLow p.resHigh (ω i).1 (ω i).2
    simp_rw [hterm, Finset.sum_neg_distrib, neg_div, neg_pos]
  have hmeas_set : MeasurableSet {ω : Fin γ → ℝ × ℝ |
      0 < sampleAvgPower nl p.resHigh p.resLow ω} :=
    (measurable_sampleAvgPower nl p.resHigh p.resLow γ) measurableSet_Ioi
  rw [← hpre, Measure.real, Measure.real, hswap.measure_preimage hmeas_set.nullMeasurableSet]

/-- Overall guessing probability equals the conditional `HL` guessing probability. -/
theorem eveCorrectProb_eq_HL (p : KLJNParams) (nl : NonlinearityParams) (γ : ℕ) :
    eveCorrectProb p nl γ = eveCorrectProbHL p nl γ := by
  rw [eveCorrectProb_eq, eveCorrectProbLH_eq_HL]
  ring

/-- In the ideal linear regime (`B = 0`, `C = 0`, `A ≠ 0`), Eve's power-flow attack achieves
exact guessing probability `p = 1 / 2` for every sample size `γ > 0` (`paper.md:121,161`). -/
theorem eveCorrectProb_ideal (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hquad : nl.quadCoeff = 0) (hcubic : nl.cubicCoeff = 0)
    {γ : ℕ} (hγ : 0 < γ) :
    eveCorrectProb p nl γ = 1 / 2 := by
  rw [eveCorrectProb_eq_HL]
  exact eveCorrectProbHL_ideal p hgain hquad hcubic hγ

/-- In the ideal linear regime (`B = 0`, `C = 0`, `A ≠ 0`), Eve's bit error probability is
identically `ε = 1 / 2` for every sample size `γ > 0` (Equation (6), `paper.md:158,161`). -/
theorem eveBitError_ideal (p : KLJNParams) {nl : NonlinearityParams}
    (hgain : nl.gain ≠ 0) (hquad : nl.quadCoeff = 0) (hcubic : nl.cubicCoeff = 0)
    {γ : ℕ} (hγ : 0 < γ) :
    eveBitError p nl γ = 1 / 2 := by
  rw [eveBitError_eq, eveCorrectProb_ideal p hgain hquad hcubic hγ]
  norm_num

end Papers.arxiv_2108_09370

end
