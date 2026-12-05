module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, "Random Number
   Generator, Zero-Crossing, and Nonlinearity Attacks against the Kirchhoff-Law-Johnson-Noise
   (KLJN) Secure Key Exchange Protocol", arXiv:2112.09052, https://arxiv.org/abs/2112.09052.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2112_09052.Defs
public import Papers.arxiv_2112_09052.IdealSecurity

import CslibFrontier.Probability.PMF.Bool
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilateral Parameter Knowledge Attack against KLJN (`arXiv:2112.09052`)

Formalization of the bilateral compromised-RNG attacks in Sections 2.1 and 3.2
(`main.tex:132-143, 198-238`), proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2112_09052.bilateral_distinct_states_power_eq_zero` and
  `Papers.arxiv_2112_09052.bilateral_exact_attack_identifies_state_ae`: under full-precision
  measurement of `P_w = U_w I_w` (Eq. `\ref{Pw}`), Eve uniquely identifies the true resistor
  configuration among `{HH, LL, HL, LH}` with probability `1` from a single sample.
- `Papers.arxiv_2112_09052.wirePower_pos_prob_eq_half`,
  `Papers.arxiv_2112_09052.wirePower_neg_prob_eq_half`, and
  `Papers.arxiv_2112_09052.wirePower_zero_prob_eq_zero`: the instantaneous power direction
  (1-bit resolution, `main.tex:142, 205`) is unbiased Bernoulli(`1/2`) in every resistor state.
- `Papers.arxiv_2112_09052.statePowerDirection_HL_indep_LH`: the 1-bit power-flow directions of
  the two secure states `HL` and `LH` are statistically independent.
- `Papers.arxiv_2112_09052.bilateral_oneBit_survival_prob_eq` and
  `Papers.arxiv_2112_09052.bilateral_oneBit_crack_prob_eq`: across `n` independent Nyquist
  samples, the secure key bit remains uncracked with exact probability `1 / 2^n` (Eq.
  `\ref{probability}`, Fig. `\ref{log_securecases}`) and is cracked with exact probability
  `1 - 1 / 2^n` (Fig. `\ref{log_crack}`).
- `Papers.arxiv_2112_09052.pmf_iid_bitstrings_collision_prob`,
  `Papers.arxiv_2112_09052.pmf_iid_bitstrings_crack_prob`, and
  `Papers.arxiv_2112_09052.uniformList_collision_prob`: discrete `Cslib.Probability.PMF.iid`
  and `Cslib.BitString.uniformList` formulations of Eq. `\ref{probability}`.
- `Papers.arxiv_2112_09052.bilateral_oneBit_survival_tendsto_zero` and
  `Papers.arxiv_2112_09052.bilateral_oneBit_crack_tendsto_one`: exponential convergence of the
  survival probability to `0` and the cracking probability to `1` as `n → ∞`.
- `Papers.arxiv_2112_09052.quantizedSurvivalProb_bounds`,
  `Papers.arxiv_2112_09052.quantizedSurvivalProb_at_sample`, and
  `Papers.arxiv_2112_09052.demoCircuit_survival_exponent`: quantized time scaling
  `P(t) ≈ 1 / 2^{t/τ} = 1 / 2^{1000 t}` (Eq. `\ref{poft}`, `main.tex:220-224`).
-/

public section

namespace Papers.arxiv_2112_09052

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-! ### Auxiliary Gaussian Zero-Set and Sign-Probability Lemmas -/

private lemma gaussianReal_singleton_eq_zero {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal 0 v {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 hv (Real.volume_singleton (a := x))

private lemma gaussianReal_quadratic_eq_zero {v : ℝ≥0} (hv : v ≠ 0)
    {a b d : ℝ} (ha : a ≠ 0) :
    gaussianReal 0 v {x : ℝ | a * x ^ 2 + b * x + d = 0} = 0 := by
  set t : ℝ := b ^ 2 - 4 * a * d
  set x₁ : ℝ := (-b + Real.sqrt t) / (2 * a)
  set x₂ : ℝ := (-b - Real.sqrt t) / (2 * a)
  have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hsub : {x : ℝ | a * x ^ 2 + b * x + d = 0} ⊆ ({x₁, x₂} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hsq : (2 * a * x + b) ^ 2 = t := by
      simp only [t]
      linear_combination 4 * a * hx
    have ht_nn : 0 ≤ t := by
      rw [← hsq]
      exact sq_nonneg _
    have hsq' : (2 * a * x + b) ^ 2 = (Real.sqrt t) ^ 2 := by
      rw [hsq, Real.sq_sqrt ht_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · left
      simp only [x₁]
      rw [eq_div_iff h2a]
      linear_combination hpos
    · right
      simp only [Set.mem_singleton_iff, x₂]
      rw [eq_div_iff h2a]
      linear_combination hneg
  have hpair : gaussianReal 0 v ({x₁, x₂} : Set ℝ) = 0 := by
    rw [← Set.singleton_union]
    exact measure_union_null (gaussianReal_singleton_eq_zero hv x₁)
      (gaussianReal_singleton_eq_zero hv x₂)
  exact measure_mono_null hsub hpair

private lemma gaussianReal_Ioi_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ioi 0) = 1 / 2 := by
  have hneg : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi 0) := by
    have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    calc
      gaussianReal 0 v (Set.Iio 0)
          = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0) := by rw [hpre]
      _ = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)) (Set.Ioi 0) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      _ = gaussianReal 0 v (Set.Ioi 0) := by rw [hmap]
  have huniv : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi (0 : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    exact lt_trichotomy x 0
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx2 with rfl | hx2
    · exact lt_irrefl _ hx1
    · exact lt_asymm hx1 hx2
  have hd2 : Disjoint ({0} : Set ℝ) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_singleton_iff] at hx1
    subst hx1
    exact lt_irrefl _ hx2
  have hsum : gaussianReal 0 v (Set.Iio 0) + gaussianReal 0 v (Set.Ioi 0) = 1 := by
    have h1 : gaussianReal 0 v Set.univ = 1 := measure_univ
    rw [← huniv, measure_union hd1 (measurableSet_singleton 0 |>.union measurableSet_Ioi),
      measure_union hd2 measurableSet_Ioi, gaussianReal_singleton_eq_zero hv 0, zero_add] at h1
    exact h1
  rw [hneg] at hsum
  have htwo : 2 * gaussianReal 0 v (Set.Ioi 0) = 1 := by
    rw [two_mul]
    exact hsum
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  exact htwo

private lemma gaussianReal_Iio_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Iio 0) = 1 / 2 := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext x; simp
  calc
    gaussianReal 0 v (Set.Iio 0)
        = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0) := by rw [hpre]
    _ = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)) (Set.Ioi 0) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    _ = gaussianReal 0 v (Set.Ioi 0) := by rw [hmap]
    _ = 1 / 2 := gaussianReal_Ioi_zero_eq_half hv

private lemma half_mul_half_add_half_mul_half :
    ((1 : ℝ≥0∞) / 2) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2 := by
  rw [← two_mul, ← mul_assoc]
  have h2 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
  rw [h2, one_mul]

private lemma gaussianReal_prod_mul_pos_eq_half {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) {p : ℝ × ℝ | 0 < p.1 * p.2} = 1 / 2 := by
  have hset : {p : ℝ × ℝ | 0 < p.1 * p.2} =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp [mul_pos_iff]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact lt_asymm hx1 hx2
  rw [hset, measure_union hdisj (measurableSet_Iio.prod measurableSet_Iio),
    Measure.prod_prod, Measure.prod_prod,
    gaussianReal_Ioi_zero_eq_half hv₁, gaussianReal_Ioi_zero_eq_half hv₂,
    gaussianReal_Iio_zero_eq_half hv₁, gaussianReal_Iio_zero_eq_half hv₂]
  exact half_mul_half_add_half_mul_half

private lemma gaussianReal_prod_mul_neg_eq_half {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) {p : ℝ × ℝ | p.1 * p.2 < 0} = 1 / 2 := by
  have hset : {p : ℝ × ℝ | p.1 * p.2 < 0} =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp [mul_neg_iff]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact lt_asymm hx1 hx2
  rw [hset, measure_union hdisj (measurableSet_Iio.prod measurableSet_Ioi),
    Measure.prod_prod, Measure.prod_prod,
    gaussianReal_Ioi_zero_eq_half hv₁, gaussianReal_Ioi_zero_eq_half hv₂,
    gaussianReal_Iio_zero_eq_half hv₁, gaussianReal_Iio_zero_eq_half hv₂]
  exact half_mul_half_add_half_mul_half

private lemma gaussianReal_prod_mul_eq_zero {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) {p : ℝ × ℝ | p.1 * p.2 = 0} = 0 := by
  have hset : {p : ℝ × ℝ | p.1 * p.2 = 0} =
      (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
    ext ⟨x, y⟩
    simp [mul_eq_zero]
  rw [hset]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, gaussianReal_singleton_eq_zero hv₁ 0, zero_mul]
  · rw [Measure.prod_prod, gaussianReal_singleton_eq_zero hv₂ 0, mul_zero]

/-! ### Section 2.1: Full-Precision Bilateral Attack (`main.tex:132-141`) -/

/-- Exact consistency of Eve's bilateral attack: when Eve knows all four noise sources, her
hypothetical power flow for the true state `s` identically equals the measured wire power
(`main.tex:134-141`, Eq. `\ref{Pw}`). -/
theorem bilateral_true_state_power_eq (c : KLJNCircuit) (s : KLJNState)
    (u : NoiseChannel → ℝ) :
    stateWirePower c s u =
      wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1)) (u (.bob, s.2)) :=
  stateWirePower_eq c s u

private lemma bilateral_distinct_power_eq_zero_of_channel {Ω : Type*} [MeasurableSpace Ω]
    {c : KLJNCircuit} {P : Measure Ω} {u : NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseSnapshot c P u) {s₁ s₂ : KLJNState} (ch : NoiseChannel)
    (hpoly : ∃ (a : ℝ) (b d : (({x : NoiseChannel // x ≠ ch}) → ℝ) → ℝ),
      a ≠ 0 ∧ Measurable b ∧ Measurable d ∧
      ∀ (v : NoiseChannel → ℝ),
        stateWirePower c s₁ v - stateWirePower c s₂ v =
          a * (v ch) ^ 2 + b (fun i ↦ v i.1) * (v ch) + d (fun i ↦ v i.1)) :
    P {ω | stateWirePower c s₁ (fun i ↦ u i ω) = stateWirePower c s₂ (fun i ↦ u i ω)} = 0 := by
  have hprob : IsProbabilityMeasure P := h.isProb
  rcases hpoly with ⟨a, b, d, ha, hb, hd, hform⟩
  let S : Finset NoiseChannel := Finset.univ.erase ch
  let T : Finset NoiseChannel := {ch}
  have hST : Disjoint S T := by simp [S, T]
  have hind_fin : IndepFun (fun ω (i : S) ↦ u i.1 ω) (fun ω (i : T) ↦ u i.1 ω) P :=
    h.indep.indepFun_finset₀ S T hST (fun i ↦ (h.law i).aemeasurable)
  let projS : (S → ℝ) → ({x : NoiseChannel // x ≠ ch} → ℝ) :=
    fun f i ↦ f ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
  let projT : (T → ℝ) → ℝ := fun f ↦ f ⟨ch, Finset.mem_singleton_self ch⟩
  have hprojS : Measurable projS :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hprojT : Measurable projT := measurable_pi_apply _
  have hind : IndepFun (fun ω (i : {x : NoiseChannel // x ≠ ch}) ↦ u i.1 ω) (u ch) P :=
    hind_fin.comp hprojS hprojT
  have hmeasR : AEMeasurable (fun ω (i : {x : NoiseChannel // x ≠ ch}) ↦ u i.1 ω) P :=
    AEMeasurable.of_eval fun i ↦ (h.law i.1).aemeasurable
  have hmeasX : AEMeasurable (u ch) P := (h.law ch).aemeasurable
  have hjoint : P.map (fun ω ↦ ((fun i : {x : NoiseChannel // x ≠ ch} ↦ u i.1 ω), u ch ω)) =
      (P.map (fun ω (i : {x : NoiseChannel // x ≠ ch}) ↦ u i.1 ω)).prod
        (gaussianReal 0 (c.johnsonVar ch.2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmeasR hmeasX).mp hind, (h.law ch).map_eq]
  let E : Set (({x : NoiseChannel // x ≠ ch} → ℝ) × ℝ) :=
    {p | a * p.2 ^ 2 + b p.1 * p.2 + d p.1 = 0}
  have hE_meas : MeasurableSet E := by
    have hf : Measurable (fun p : ({x : NoiseChannel // x ≠ ch} → ℝ) × ℝ ↦
        a * p.2 ^ 2 + b p.1 * p.2 + d p.1) :=
      ((measurable_const.mul (measurable_snd.pow_const 2)).add
        ((hb.comp measurable_fst).mul measurable_snd)).add (hd.comp measurable_fst)
    exact hf (measurableSet_singleton 0)
  have hpre : {ω | stateWirePower c s₁ (fun i ↦ u i ω) = stateWirePower c s₂ (fun i ↦ u i ω)} =
      (fun ω ↦ ((fun i : {x : NoiseChannel // x ≠ ch} ↦ u i.1 ω), u ch ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    rw [← sub_eq_zero, hform (fun i ↦ u i ω)]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hmeasR.prodMk hmeasX) hE_meas, hjoint,
    Measure.prod_apply hE_meas]
  have hzero : ∀ r : {x : NoiseChannel // x ≠ ch} → ℝ,
      gaussianReal 0 (c.johnsonVar ch.2) (Prod.mk r ⁻¹' E) = 0 := by
    intro r
    have hslice : Prod.mk r ⁻¹' E = {x : ℝ | a * x ^ 2 + b r * x + d r = 0} := rfl
    rw [hslice]
    exact gaussianReal_quadratic_eq_zero (c.johnsonVar_ne_zero ch.2) ha
  simp [hzero]

/-- For any two distinct resistor configurations `s₁ ≠ s₂`, under independent Gaussian Johnson
noise the hypothetical power waveforms `P_{s₁}` and `P_{s₂}` collide with probability `0` at any
single sample (`main.tex:134-141`). -/
theorem bilateral_distinct_states_power_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u)
    {s₁ s₂ : KLJNState} (hne : s₁ ≠ s₂) :
    P {ω | stateWirePower c s₁ (fun i ↦ u i ω) = stateWirePower c s₂ (fun i ↦ u i ω)} = 0 := by
  have hsum1 : c.res s₁.1 + c.res s₁.2 ≠ 0 := ne_of_gt (c.res_add_pos s₁.1 s₁.2)
  have hsum2 : c.res s₂.1 + c.res s₂.2 ≠ 0 := ne_of_gt (c.res_add_pos s₂.1 s₂.2)
  by_cases h1 : s₁.1 ≠ s₂.1
  · let ch : NoiseChannel := (.alice, s₁.1)
    have hnot : ch ≠ (.alice, s₂.1) ∧ ch ≠ (.bob, s₂.2) := by
      refine ⟨?_, by simp [ch]⟩
      intro heq
      exact h1 (Prod.mk.inj heq).2
    refine bilateral_distinct_power_eq_zero_of_channel h ch ?_
    let a : ℝ := c.res s₁.2 / (c.res s₁.1 + c.res s₁.2) ^ 2
    let idxB1 : {x : NoiseChannel // x ≠ ch} := ⟨(.bob, s₁.2), by simp [ch]⟩
    let idxA2 : {x : NoiseChannel // x ≠ ch} := ⟨(.alice, s₂.1), Ne.symm hnot.1⟩
    let idxB2 : {x : NoiseChannel // x ≠ ch} := ⟨(.bob, s₂.2), Ne.symm hnot.2⟩
    let b : ({x : NoiseChannel // x ≠ ch} → ℝ) → ℝ :=
      fun r ↦ (c.res s₁.1 - c.res s₁.2) * r idxB1 / (c.res s₁.1 + c.res s₁.2) ^ 2
    let d : ({x : NoiseChannel // x ≠ ch} → ℝ) → ℝ :=
      fun r ↦ (-c.res s₁.1 * (r idxB1) ^ 2) / (c.res s₁.1 + c.res s₁.2) ^ 2 -
        ((c.res s₂.2 * r idxA2 + c.res s₂.1 * r idxB2) * (r idxA2 - r idxB2)) /
          (c.res s₂.1 + c.res s₂.2) ^ 2
    refine ⟨a, b, d, ?_, by fun_prop, by fun_prop, fun v ↦ ?_⟩
    · exact div_ne_zero (c.res_ne_zero s₁.2) (pow_ne_zero 2 hsum1)
    · rw [stateWirePower_eq, wirePower_eq_ratio hsum1, stateWirePower_eq,
        wirePower_eq_ratio hsum2]
      simp only [a, b, d, ch, idxB1, idxA2, idxB2]
      ring
  · push Not at h1
    have h2 : s₁.2 ≠ s₂.2 := by
      intro heq
      exact hne (Prod.ext h1 heq)
    let ch : NoiseChannel := (.bob, s₁.2)
    have hnot : ch ≠ (.alice, s₂.1) ∧ ch ≠ (.bob, s₂.2) := by
      refine ⟨by simp [ch], ?_⟩
      intro heq
      exact h2 (Prod.mk.inj heq).2
    refine bilateral_distinct_power_eq_zero_of_channel h ch ?_
    let a : ℝ := -c.res s₁.1 / (c.res s₁.1 + c.res s₁.2) ^ 2
    let idxA1 : {x : NoiseChannel // x ≠ ch} := ⟨(.alice, s₁.1), by simp [ch]⟩
    let idxA2 : {x : NoiseChannel // x ≠ ch} := ⟨(.alice, s₂.1), Ne.symm hnot.1⟩
    let idxB2 : {x : NoiseChannel // x ≠ ch} := ⟨(.bob, s₂.2), Ne.symm hnot.2⟩
    let b : ({x : NoiseChannel // x ≠ ch} → ℝ) → ℝ :=
      fun r ↦ (c.res s₁.1 - c.res s₁.2) * r idxA1 / (c.res s₁.1 + c.res s₁.2) ^ 2
    let d : ({x : NoiseChannel // x ≠ ch} → ℝ) → ℝ :=
      fun r ↦ (c.res s₁.2 * (r idxA1) ^ 2) / (c.res s₁.1 + c.res s₁.2) ^ 2 -
        ((c.res s₂.2 * r idxA2 + c.res s₂.1 * r idxB2) * (r idxA2 - r idxB2)) /
          (c.res s₂.1 + c.res s₂.2) ^ 2
    refine ⟨a, b, d, ?_, by fun_prop, by fun_prop, fun v ↦ ?_⟩
    · exact div_ne_zero (neg_ne_zero.mpr (c.res_ne_zero s₁.1)) (pow_ne_zero 2 hsum1)
    · rw [stateWirePower_eq, wirePower_eq_ratio hsum1, stateWirePower_eq,
        wirePower_eq_ratio hsum2]
      simp only [a, b, d, ch, idxA1, idxA2, idxB2]
      ring

/-- Almost-sure single-sample state recovery under the full-precision bilateral attack
(`main.tex:134-141`): for any true state `s₀`, Eve's exact power comparison matches `s` if and
only if `s = s₀` almost surely. -/
theorem bilateral_exact_attack_identifies_state_ae {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u)
    (s₀ : KLJNState) :
    ∀ᵐ ω ∂P, ∀ s : KLJNState,
      stateWirePower c s (fun i ↦ u i ω) = stateWirePower c s₀ (fun i ↦ u i ω) ↔ s = s₀ := by
  have hbad : ∀ s : KLJNState, s ≠ s₀ →
      ∀ᵐ ω ∂P, stateWirePower c s (fun i ↦ u i ω) ≠ stateWirePower c s₀ (fun i ↦ u i ω) := by
    intro s hs
    rw [ae_iff]
    simpa [not_not] using bilateral_distinct_states_power_eq_zero h hs
  have hall : ∀ᵐ ω ∂P, ∀ s : KLJNState, s ≠ s₀ →
      stateWirePower c s (fun i ↦ u i ω) ≠ stateWirePower c s₀ (fun i ↦ u i ω) :=
    ae_all_iff.mpr (fun s ↦ by
      by_cases hs : s = s₀
      · exact Eventually.of_forall fun _ hne ↦ absurd hs hne
      · exact (hbad s hs).mono fun _ hne _ ↦ hne)
  exact hall.mono fun ω hω s ↦ ⟨fun heq ↦ by_contra fun hne ↦ hω s hne heq, fun heq ↦ by rw [heq]⟩

/-! ### Sections 2.1 & 3.2: 1-Bit Resolution Bilateral Attack (`main.tex:142, 205-237`) -/

/-- The instantaneous power flow `P_w = U_w I_w` is strictly positive (Alice → Bob) with exact
probability `1/2` (`main.tex:205`). -/
theorem wirePower_pos_prob_eq_half {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    P {ω | 0 < wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω)} = 1 / 2 := by
  have hjoint := wire_joint_hasLaw h
  have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 * p.2} :=
    (measurable_fst.mul measurable_snd) measurableSet_Ioi
  have hpre : {ω | 0 < wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω)} =
      {ω | 0 < wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω) *
        wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω)} := by
    ext ω; simp [wirePower_eq_mul]
  rw [hpre, hjoint.measure_eq hmeas]
  exact gaussianReal_prod_mul_pos_eq_half (wireVoltageVar_ne_zero c s) (wireCurrentVar_ne_zero c s)

/-- The instantaneous power flow `P_w = U_w I_w` is strictly negative (Bob → Alice) with exact
probability `1/2` (`main.tex:205`). -/
theorem wirePower_neg_prob_eq_half {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    P {ω | wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω) < 0} = 1 / 2 := by
  have hjoint := wire_joint_hasLaw h
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 < 0} :=
    (measurable_fst.mul measurable_snd) measurableSet_Iio
  have hpre : {ω | wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω) < 0} =
      {ω | wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω) *
        wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω) < 0} := by
    ext ω; simp [wirePower_eq_mul]
  rw [hpre, hjoint.measure_eq hmeas]
  exact gaussianReal_prod_mul_neg_eq_half (wireVoltageVar_ne_zero c s) (wireCurrentVar_ne_zero c s)

/-- The instantaneous power flow `P_w = U_w I_w` vanishes with probability `0`. -/
theorem wirePower_zero_prob_eq_zero {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {s : KLJNState} {P : Measure Ω} {uA uB : Ω → ℝ} (h : IsJohnsonNoisePair c s P uA uB) :
    P {ω | wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω) = 0} = 0 := by
  have hjoint := wire_joint_hasLaw h
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = 0} :=
    (measurable_fst.mul measurable_snd) (measurableSet_singleton 0)
  have hpre : {ω | wirePower (c.res s.1) (c.res s.2) (uA ω) (uB ω) = 0} =
      {ω | wireVoltage (c.res s.1) (c.res s.2) (uA ω) (uB ω) *
        wireCurrent (c.res s.1) (c.res s.2) (uA ω) (uB ω) = 0} := by
    ext ω; simp [wirePower_eq_mul]
  rw [hpre, hjoint.measure_eq hmeas]
  exact gaussianReal_prod_mul_eq_zero (wireVoltageVar_ne_zero c s) (wireCurrentVar_ne_zero c s)

/-- In any state `s`, the 1-bit power-flow direction equals `true` (`+1`) with probability `1/2`. -/
theorem statePowerDirection_true_prob {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    P {ω | statePowerDirection c s (fun ch ↦ u ch ω) = true} = 1 / 2 := by
  have hset : {ω | statePowerDirection c s (fun ch ↦ u ch ω) = true} =
      {ω | 0 < wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1) ω) (u (.bob, s.2) ω)} := by
    ext ω
    simp [statePowerDirection_eq, stateWirePower_eq, powerDirection_eq_true_iff]
  rw [hset]
  exact wirePower_pos_prob_eq_half (h.pair s)

/-- In any state `s`, the 1-bit power-flow direction equals `false` (`-1`) with
probability `1/2`. -/
theorem statePowerDirection_false_prob {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) (s : KLJNState) :
    P {ω | statePowerDirection c s (fun ch ↦ u ch ω) = false} = 1 / 2 := by
  have hset : {ω | statePowerDirection c s (fun ch ↦ u ch ω) = false} =
      {ω | wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1) ω) (u (.bob, s.2) ω) < 0} ∪
      {ω | wirePower (c.res s.1) (c.res s.2) (u (.alice, s.1) ω) (u (.bob, s.2) ω) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, statePowerDirection_eq, stateWirePower_eq,
      powerDirection_eq_false_iff, le_iff_lt_or_eq]
  rw [hset]
  have h0 : P {ω | wirePower (c.res s.1) (c.res s.2)
      (u (.alice, s.1) ω) (u (.bob, s.2) ω) = 0} = 0 :=
    wirePower_zero_prob_eq_zero (h.pair s)
  have hneg : P {ω | wirePower (c.res s.1) (c.res s.2)
      (u (.alice, s.1) ω) (u (.bob, s.2) ω) < 0} = 1 / 2 :=
    wirePower_neg_prob_eq_half (h.pair s)
  apply le_antisymm
  · calc
      P _ ≤ P {ω | wirePower (c.res s.1) (c.res s.2)
              (u (.alice, s.1) ω) (u (.bob, s.2) ω) < 0} +
            P {ω | wirePower (c.res s.1) (c.res s.2)
              (u (.alice, s.1) ω) (u (.bob, s.2) ω) = 0} :=
        measure_union_le _ _
      _ = 1 / 2 := by rw [hneg, h0, add_zero]
  · rw [← hneg]
    exact measure_mono Set.subset_union_left

private lemma measurable_powerDirection_of_state (c : KLJNCircuit) (s : KLJNState) :
    Measurable (fun p : ℝ × ℝ ↦ powerDirection (wirePower (c.res s.1) (c.res s.2) p.1 p.2)) := by
  classical
  have hsum : c.res s.1 + c.res s.2 ≠ 0 := ne_of_gt (c.res_add_pos s.1 s.2)
  have hp : Measurable (fun p : ℝ × ℝ ↦ wirePower (c.res s.1) (c.res s.2) p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ wirePower (c.res s.1) (c.res s.2) p.1 p.2) =
        fun p ↦ ((c.res s.2 * p.1 + c.res s.1 * p.2) * (p.1 - p.2)) /
          (c.res s.1 + c.res s.2) ^ 2 := by
      funext p; exact wirePower_eq_ratio hsum p.1 p.2
    rw [heq]
    fun_prop
  have hd : Measurable powerDirection := by
    intro t _
    have hsub : powerDirection ⁻¹' t =
        (if true ∈ t then Set.Ioi (0 : ℝ) else ∅) ∪
          (if false ∈ t then Set.Iic (0 : ℝ) else ∅) := by
      ext x
      cases hx : powerDirection x
      · have hle : x ≤ 0 := (powerDirection_eq_false_iff x).mp hx
        have hnot : ¬ 0 < x := not_lt.mpr hle
        by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;> simp [hx, hle, hnot, ht, hf]
      · have hlt : 0 < x := (powerDirection_eq_true_iff x).mp hx
        have hnot : ¬ x ≤ 0 := not_le.mpr hlt
        by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;> simp [hx, hlt, hnot, ht, hf]
    rw [hsub]
    apply MeasurableSet.union
    · split_ifs
      · exact measurableSet_Ioi
      · exact MeasurableSet.empty
    · split_ifs
      · exact measurableSet_Iic
      · exact MeasurableSet.empty
  exact hd.comp hp

private lemma measurable_statePowerDirection (c : KLJNCircuit) (s : KLJNState) :
    Measurable (fun v : NoiseChannel → ℝ ↦ statePowerDirection c s v) := by
  have hproj : Measurable (fun v : NoiseChannel → ℝ ↦ (v (.alice, s.1), v (.bob, s.2))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hcomp := (measurable_powerDirection_of_state c s).comp hproj
  have heq : ((fun p : ℝ × ℝ ↦ powerDirection (wirePower (c.res s.1) (c.res s.2) p.1 p.2)) ∘
      fun v : NoiseChannel → ℝ ↦ (v (.alice, s.1), v (.bob, s.2))) =
      fun v ↦ statePowerDirection c s v := by
    funext v
    simp only [Function.comp_apply, statePowerDirection_eq, stateWirePower_eq]
  rwa [heq] at hcomp

/-- Independence of the two secure 1-bit power-flow directions (`HL` and `LH`): since `P_{HL}`
depends on `(U_{H,A}, U_{L,B})` and `P_{LH}` depends on `(U_{L,A}, U_{H,B})`, their 1-bit
directions are independent unbiased bits (`main.tex:210-221`). -/
theorem statePowerDirection_HL_indep_LH {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) :
    IndepFun (fun ω ↦ statePowerDirection c stateHL (fun ch ↦ u ch ω))
      (fun ω ↦ statePowerDirection c stateLH (fun ch ↦ u ch ω)) P := by
  have hind := (h.indep.indepFun_prodMk_prodMk₀ (fun ch ↦ (h.law ch).aemeasurable)
    (.alice, .high) (.bob, .low) (.alice, .low) (.bob, .high)
    (by decide) (by decide) (by decide) (by decide)).comp
    (measurable_powerDirection_of_state c stateHL)
    (measurable_powerDirection_of_state c stateLH)
  have h1 : ((fun p : ℝ × ℝ ↦ powerDirection (wirePower (c.res stateHL.1) (c.res stateHL.2)
      p.1 p.2)) ∘ fun ω ↦ (u (.alice, .high) ω, u (.bob, .low) ω)) =
      fun ω ↦ statePowerDirection c stateHL (fun ch ↦ u ch ω) := by
    funext ω; simp only [Function.comp_apply, statePowerDirection_eq, stateWirePower_eq]
  have h2 : ((fun p : ℝ × ℝ ↦ powerDirection (wirePower (c.res stateLH.1) (c.res stateLH.2)
      p.1 p.2)) ∘ fun ω ↦ (u (.alice, .low) ω, u (.bob, .high) ω)) =
      fun ω ↦ statePowerDirection c stateLH (fun ch ↦ u ch ω) := by
    funext ω; simp only [Function.comp_apply, statePowerDirection_eq, stateWirePower_eq]
  rwa [h1, h2] at hind

/-- Single-step collision probability for the two secure 1-bit power-flow directions is
exact `1/2`. -/
theorem bilateral_oneBit_singleStep_collision_prob {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {P : Measure Ω} {u : NoiseChannel → Ω → ℝ} (h : IsKLJNNoiseSnapshot c P u) :
    P {ω | statePowerDirection c stateHL (fun ch ↦ u ch ω) =
        statePowerDirection c stateLH (fun ch ↦ u ch ω)} = 1 / 2 := by
  have hprob : IsProbabilityMeasure P := h.isProb
  let bHL : Ω → Bool := fun ω ↦ statePowerDirection c stateHL (fun ch ↦ u ch ω)
  let bLH : Ω → Bool := fun ω ↦ statePowerDirection c stateLH (fun ch ↦ u ch ω)
  have hmHL : AEMeasurable bHL P :=
    (measurable_statePowerDirection c stateHL).comp_aemeasurable
      (AEMeasurable.of_eval fun ch ↦ (h.law ch).aemeasurable)
  have hmLH : AEMeasurable bLH P :=
    (measurable_statePowerDirection c stateLH).comp_aemeasurable
      (AEMeasurable.of_eval fun ch ↦ (h.law ch).aemeasurable)
  have hind : IndepFun bHL bLH P := statePowerDirection_HL_indep_LH h
  have hjoint : P.map (fun ω ↦ (bHL ω, bLH ω)) = (P.map bHL).prod (P.map bLH) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmHL hmLH).mp hind
  let diag : Set (Bool × Bool) := {p | p.1 = p.2}
  have hdiag : diag = ({true} ×ˢ {true}) ∪ ({false} ×ˢ {false}) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [diag]
  have hdisj : Disjoint ({true} ×ˢ {true} : Set (Bool × Bool)) ({false} ×ˢ {false}) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨ha', _⟩
    simp only [Set.mem_singleton_iff] at ha ha'
    rw [ha] at ha'
    exact Bool.noConfusion ha'
  have hpre : {ω | bHL ω = bLH ω} = (fun ω ↦ (bHL ω, bLH ω)) ⁻¹' diag := rfl
  change P {ω | bHL ω = bLH ω} = 1 / 2
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hmHL.prodMk hmLH) (MeasurableSet.of_discrete),
    hjoint, hdiag, measure_union hdisj MeasurableSet.of_discrete,
    Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply_of_aemeasurable hmHL MeasurableSet.of_discrete,
    Measure.map_apply_of_aemeasurable hmLH MeasurableSet.of_discrete,
    Measure.map_apply_of_aemeasurable hmHL MeasurableSet.of_discrete,
    Measure.map_apply_of_aemeasurable hmLH MeasurableSet.of_discrete]
  have h1 : P (bHL ⁻¹' {true}) = 1 / 2 := statePowerDirection_true_prob h stateHL
  have h2 : P (bLH ⁻¹' {true}) = 1 / 2 := statePowerDirection_true_prob h stateLH
  have h3 : P (bHL ⁻¹' {false}) = 1 / 2 := statePowerDirection_false_prob h stateHL
  have h4 : P (bLH ⁻¹' {false}) = 1 / 2 := statePowerDirection_false_prob h stateLH
  rw [h1, h2, h3, h4]
  exact half_mul_half_add_half_mul_half

/-- Exact `n`-step survival probability for the 1-bit bilateral attack against KLJN
(`main.tex:213`, Eq. `\ref{probability}`, Fig. `\ref{log_securecases}`): across `n` independent
Nyquist samples, the `HL` and `LH` 1-bit power-flow sequences match on every sample with exact
probability `(1/2)^n`. -/
theorem bilateral_oneBit_survival_prob_eq {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    P {ω | ∀ j : Fin n,
        statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
          statePowerDirection c stateLH (fun ch ↦ u j ch ω)} = (1 / 2 : ℝ≥0∞) ^ n := by
  let matchBit : (NoiseChannel → ℝ) → Bool :=
    fun v ↦ decide (statePowerDirection c stateHL v = statePowerDirection c stateLH v)
  have hmeas_match : Measurable matchBit := by
    have hp : Measurable (fun v : NoiseChannel → ℝ ↦
        (statePowerDirection c stateHL v, statePowerDirection c stateLH v)) :=
      (measurable_statePowerDirection c stateHL).prodMk (measurable_statePowerDirection c stateLH)
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ decide (p.1 = p.2))).comp hp
  have hind : iIndepFun (fun (j : Fin n) ω ↦ matchBit (fun ch ↦ u j ch ω)) P :=
    h.iIndepFun_timeSlices.comp (fun _ ↦ matchBit) (fun _ ↦ hmeas_match)
  have hset : {ω | ∀ j : Fin n,
      statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
        statePowerDirection c stateLH (fun ch ↦ u j ch ω)} =
      ⋂ j ∈ (Finset.univ : Finset (Fin n)),
        (fun ω ↦ matchBit (fun ch ↦ u j ch ω)) ⁻¹' {true} := by
    ext ω
    simp [matchBit]
  rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hstep : ∀ j : Fin n,
      P ((fun ω ↦ matchBit (fun ch ↦ u j ch ω)) ⁻¹' {true}) = 1 / 2 := by
    intro j
    have hpre : (fun ω ↦ matchBit (fun ch ↦ u j ch ω)) ⁻¹' {true} =
        {ω | statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
          statePowerDirection c stateLH (fun ch ↦ u j ch ω)} := by
      ext ω; simp [matchBit]
    rw [hpre]
    exact bilateral_oneBit_singleStep_collision_prob (h.snapshot j)
  simp [hstep]

/-- Real-valued `n`-step survival probability `P = 1 / 2^n` (`main.tex:213`, Eq.
`\ref{probability}`). -/
theorem bilateral_oneBit_survival_prob_toReal {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    P.real {ω | ∀ j : Fin n,
        statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
          statePowerDirection c stateLH (fun ch ↦ u j ch ω)} = 1 / (2 : ℝ) ^ n := by
  rw [Measure.real, bilateral_oneBit_survival_prob_eq h, ENNReal.toReal_pow, ENNReal.toReal_div]
  norm_num
  rw [one_div_pow, one_div]

/-- Exact `n`-step cracking probability for the 1-bit bilateral attack (`main.tex:226-237`,
Fig. `\ref{log_crack}`): Eve distinguishes `HL` from `LH` within `n` Nyquist samples with exact
probability `1 - 1 / 2^n`. -/
theorem bilateral_oneBit_crack_prob_eq {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    P {ω | ∃ j : Fin n,
        statePowerDirection c stateHL (fun ch ↦ u j ch ω) ≠
          statePowerDirection c stateLH (fun ch ↦ u j ch ω)} = 1 - (1 / 2 : ℝ≥0∞) ^ n := by
  have hprob : IsProbabilityMeasure P := h.isProb
  let matchAll : Ω → Bool := fun ω ↦
    decide (∀ j : Fin n,
      statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
        statePowerDirection c stateLH (fun ch ↦ u j ch ω))
  have hmAll : AEMeasurable matchAll P := by
    have hslice : AEMeasurable (fun ω (j : Fin n) (ch : NoiseChannel) ↦ u j ch ω) P :=
      AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun ch ↦ (h.law j ch).aemeasurable
    have hf : Measurable (fun v : Fin n → NoiseChannel → ℝ ↦
        fun j : Fin n ↦ (statePowerDirection c stateHL (v j),
          statePowerDirection c stateLH (v j))) :=
      Measurable.of_eval fun j ↦
        ((measurable_statePowerDirection c stateHL).comp (measurable_pi_apply j)).prodMk
          ((measurable_statePowerDirection c stateLH).comp (measurable_pi_apply j))
    exact ((Measurable.of_discrete
      (f := fun g : Fin n → Bool × Bool ↦
        decide (∀ j, (g j).1 = (g j).2))).comp hf).comp_aemeasurable hslice
  have hcompl : {ω | ∃ j : Fin n,
      statePowerDirection c stateHL (fun ch ↦ u j ch ω) ≠
        statePowerDirection c stateLH (fun ch ↦ u j ch ω)} =
      matchAll ⁻¹' {false} := by
    ext ω
    simp [matchAll]
  have htrue : {ω | ∀ j : Fin n,
      statePowerDirection c stateHL (fun ch ↦ u j ch ω) =
        statePowerDirection c stateLH (fun ch ↦ u j ch ω)} =
      matchAll ⁻¹' {true} := by
    ext ω
    simp [matchAll]
  have hadd : P (matchAll ⁻¹' {true}) + P (matchAll ⁻¹' {false}) = 1 := by
    rw [← Measure.map_apply_of_aemeasurable hmAll MeasurableSet.of_discrete,
      ← Measure.map_apply_of_aemeasurable hmAll MeasurableSet.of_discrete,
      ← measure_union (by simp) MeasurableSet.of_discrete]
    have hu : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b; cases b <;> simp
    rw [hu, Measure.map_apply_of_aemeasurable hmAll MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hsurv : P (matchAll ⁻¹' {true}) = (1 / 2 : ℝ≥0∞) ^ n := by
    rw [← htrue]
    exact bilateral_oneBit_survival_prob_eq h
  have hfin : ((1 / 2 : ℝ≥0∞) ^ n) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [hcompl]
  rw [hsurv, add_comm] at hadd
  exact ENNReal.eq_sub_of_add_eq hfin hadd

/-- Real-valued `n`-step cracking probability `1 - 1 / 2^n` (`main.tex:226-237`,
Fig. `\ref{log_crack}`). -/
theorem bilateral_oneBit_crack_prob_toReal {Ω : Type*} [MeasurableSpace Ω] {c : KLJNCircuit}
    {n : ℕ} {P : Measure Ω} {u : Fin n → NoiseChannel → Ω → ℝ}
    (h : IsKLJNNoiseProcess c n P u) :
    P.real {ω | ∃ j : Fin n,
        statePowerDirection c stateHL (fun ch ↦ u j ch ω) ≠
          statePowerDirection c stateLH (fun ch ↦ u j ch ω)} = 1 - 1 / (2 : ℝ) ^ n := by
  have hle : ((1 / 2 : ℝ≥0∞) ^ n) ≤ 1 := by
    calc
      ((1 / 2 : ℝ≥0∞) ^ n) ≤ (1 : ℝ≥0∞) ^ n := by
        gcongr
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      _ = 1 := one_pow n
  rw [Measure.real, bilateral_oneBit_crack_prob_eq h,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_div]
  norm_num
  rw [one_div_pow, one_div]

/-! ### Discrete `CslibFrontier` Bitstring Formulations of Eq. `\ref{probability}` -/

/-- Two independent i.i.d. uniform binary sequences of length `n` sampled via
`Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n` run identically for
`n` steps with exact probability `1 / 2^n` (`main.tex:210-216`, Eq. `\ref{probability}`). -/
theorem pmf_iid_bitstrings_collision_prob (n : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).bind
      fun b₁ ↦ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).map
        fun b₂ ↦ decide (b₁ = b₂)) true = (1 / 2 : ℝ≥0∞) ^ n := by
  let μ := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n
  have hμ_val : ∀ b : Fin n → Bool, μ b = (1 / 2 : ℝ≥0∞) ^ n := by
    intro b
    simp only [μ, Cslib.Probability.PMF.iid_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
  have hinner : ∀ b₁ : Fin n → Bool,
      (μ.map fun b₂ ↦ decide (b₁ = b₂)) true = (1 / 2 : ℝ≥0∞) ^ n := by
    intro b₁
    rw [PMF.map_apply, tsum_eq_single b₁]
    · simp [hμ_val b₁]
    · intro b₂ hb₂
      have hne : true ≠ decide (b₁ = b₂) := by simp [hb₂.symm]
      simp only [hne, ↓reduceIte]
  change (μ.bind fun b₁ ↦ μ.map fun b₂ ↦ decide (b₁ = b₂)) true = (1 / 2 : ℝ≥0∞) ^ n
  rw [PMF.bind_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Complementary discrete cracking probability: two independent uniform binary sequences of
length `n` differ at some index with exact probability `1 - 1 / 2^n` (`main.tex:226-237`). -/
theorem pmf_iid_bitstrings_crack_prob (n : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).bind
      fun b₁ ↦ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).map
        fun b₂ ↦ decide (b₁ ≠ b₂)) true = 1 - (1 / 2 : ℝ≥0∞) ^ n := by
  let p : PMF Bool :=
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).bind
      fun b₁ ↦ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).map
        fun b₂ ↦ decide (b₁ = b₂)
  have hnot : (p.map (fun b ↦ !b)) true = 1 - p true := by
    simpa [PMF.map_id] using Cslib.Probability.PMF.map_not_true p id
  have hmap : p.map (fun b ↦ !b) =
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).bind
        fun b₁ ↦ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) n).map
          fun b₂ ↦ decide (b₁ ≠ b₂) := by
    simp only [p, PMF.map_bind, PMF.map_comp]
    congr 1
  rw [← hmap, hnot]
  exact congrArg (1 - ·) (pmf_iid_bitstrings_collision_prob n)

/-- Equivalent `Cslib.BitString.uniformList` formulation of Eq. `\ref{probability}`: two
independent uniform `n`-bit lists agree with exact probability `1 / 2^n`. -/
theorem uniformList_collision_prob (n : ℕ) :
    ((Cslib.BitString.uniformList n).bind fun w₁ ↦
      (Cslib.BitString.uniformList n).map fun w₂ ↦ decide (w₁ = w₂)) true =
      (1 / 2 : ℝ≥0∞) ^ n := by
  have hinner : ∀ w₁ : List Bool, w₁.length = n →
      ((Cslib.BitString.uniformList n).map fun w₂ ↦ decide (w₁ = w₂)) true =
        (1 / 2 : ℝ≥0∞) ^ n := by
    intro w₁ hw₁
    rw [PMF.map_apply, tsum_eq_single w₁]
    · simp only [decide_true, ↓reduceIte, Cslib.BitString.uniformList]
      rw [PMF.map_apply, tsum_eq_single (fun i : Fin n ↦ w₁.get (i.cast hw₁.symm))]
      · have hofFn : (List.ofFn fun i : Fin n ↦ w₁.get (i.cast hw₁.symm)) = w₁ := by
          apply List.ext_getElem
          · simp [hw₁]
          · intro i hi1 hi2
            simp
        simp only [hofFn, ↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        simp [one_div, ENNReal.inv_pow]
      · intro r hr
        have hne : w₁ ≠ List.ofFn r := by
          intro heq
          apply hr
          funext i
          subst heq
          simp
        simp [hne]
    · intro w₂ hw₂
      have hne : ¬ (true = decide (w₁ = w₂)) := by simp [hw₂.symm]
      simp [hne]
  rw [PMF.bind_apply]
  have hterm : ∀ w₁ : List Bool,
      Cslib.BitString.uniformList n w₁ *
        ((Cslib.BitString.uniformList n).map fun w₂ ↦ decide (w₁ = w₂)) true =
      Cslib.BitString.uniformList n w₁ * (1 / 2 : ℝ≥0∞) ^ n := by
    intro w₁
    by_cases hsup : w₁ ∈ (Cslib.BitString.uniformList n).support
    · rw [hinner w₁ (Cslib.BitString.length_of_mem_support_uniformList hsup)]
    · rw [PMF.mem_support_iff, not_not] at hsup
      simp [hsup]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Exponential Decay and Quantized Time Scaling (Eq. `\ref{poft}`, `main.tex:218-224`) -/

/-- Exponential decay of the survival probability `1 / 2^n → 0` as `n → ∞` (`main.tex:218`). -/
theorem bilateral_oneBit_survival_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) = fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n := by
    funext n; rw [one_div_pow]
  rw [hrew]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Exponential convergence of Eve's cracking probability `1 - 1 / 2^n → 1` as `n → ∞`
(`main.tex:218-237`). -/
theorem bilateral_oneBit_crack_tendsto_one :
    Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub bilateral_oneBit_survival_tendsto_zero

/-- Quantized step survival probability `P(t) = 1 / 2^{⌊t / τ⌋}` at elapsed time `t ≥ 0`
(`main.tex:220-224`, Eq. `\ref{poft}`). -/
noncomputable def quantizedSurvivalProb (c : KLJNCircuit) (t : ℝ) : ℝ :=
  1 / (2 : ℝ) ^ Nat.floor (t / c.nyquistTimeStep)

/-- Exact equality `P(n τ) = 1 / 2^n` at integer Nyquist sampling instants `t = n τ`
(`main.tex:213-224`, Eqs. `\ref{probability}` and `\ref{poft}`). -/
theorem quantizedSurvivalProb_at_sample (c : KLJNCircuit) (n : ℕ) :
    quantizedSurvivalProb c ((n : ℝ) * c.nyquistTimeStep) = 1 / (2 : ℝ) ^ n := by
  unfold quantizedSurvivalProb
  rw [mul_div_cancel_right₀ _ (ne_of_gt c.nyquistTimeStep_pos), Nat.floor_natCast]

/-- Exact quantization bounds for Eq. `\ref{poft}` (`main.tex:221-224`): for every `t ≥ 0`,
`1 / 2^{t/τ} ≤ P(t) < 2 / 2^{t/τ}`, explaining the `≈` in `P(t) ≈ 1 / 2^{t/τ}`. -/
theorem quantizedSurvivalProb_bounds (c : KLJNCircuit) {t : ℝ} (ht : 0 ≤ t) :
    1 / (2 : ℝ) ^ (t / c.nyquistTimeStep) ≤ quantizedSurvivalProb c t ∧
      quantizedSurvivalProb c t < 2 / (2 : ℝ) ^ (t / c.nyquistTimeStep) := by
  have hq_nn : 0 ≤ t / c.nyquistTimeStep := div_nonneg ht (le_of_lt c.nyquistTimeStep_pos)
  set q : ℝ := t / c.nyquistTimeStep
  set n : ℕ := Nat.floor q
  have hle : (n : ℝ) ≤ q := Nat.floor_le hq_nn
  have hlt : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrpow_nat : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  unfold quantizedSurvivalProb
  change 1 / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ n ∧ 1 / (2 : ℝ) ^ n < 2 / (2 : ℝ) ^ q
  constructor
  · have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ q := by
      rw [← hrpow_nat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    exact one_div_le_one_div_of_le h2npos hpow
  · have hpow : (2 : ℝ) ^ q < (2 : ℝ) ^ ((n : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_add (by norm_num), hrpow_nat, Real.rpow_one] at hpow
    rw [div_lt_div_iff₀ h2npos h2pos]
    linarith

/-- For the Section 3.1/3.2 demonstration circuit (`Δf_B = 500 Hz`, `τ = 10⁻³ s`), the continuous
scaling curve of Eq. `\ref{poft}` (`main.tex:221`) is `1 / 2^{t/τ} = 1 / 2^{1000 t}`. -/
theorem demoCircuit_survival_exponent (t : ℝ) :
    1 / (2 : ℝ) ^ (t / demoCircuit.nyquistTimeStep) = 1 / (2 : ℝ) ^ (1000 * t) := by
  rw [demoCircuit_nyquistTimeStep]
  congr 2
  ring

end Papers.arxiv_2112_09052
