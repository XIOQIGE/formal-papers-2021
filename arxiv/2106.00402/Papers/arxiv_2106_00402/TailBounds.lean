module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StochasticDomination.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2106_00402.OneStep
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Tail Bounds, Lemma 3, and Dominating Law

This module proves the round-1 unhappiness probability, geometric odd-round tail decay,
almost-sure finite termination, the sharp repairs of Lemma 3 (``), and
the shifted dominating law `frugalDomMeasure` with its excess-integral and variance bounds
(`arXiv:2106.00402`, Section 2).

## Main definitions

- `frugalP`, `frugalQ`, `frugalMu`, `frugalMixProb` — the two-step probability constants
  and rate parameter $\mu = -\log(1 - 1 / (2^6 e^5))$.
- `frugalDomMeasure` — dominating probability measure $(1 - p_0) \delta_1 + p_0 (1 + 2 E_\mu)$
  on `ℝ`.

## Main results

- `frugalLaw_round1_unhappy`, `frugalTauVertex_tail_odd`, `ae_frugalTauVertex_ne_top`,
  `ae_frugalTau_ne_top` — round-1 unhappiness, geometric decay, and almost-sure finiteness.
- `frugal_third_lemma_outside_unit_open`, `frugal_third_lemma_int`,
  `frugal_third_lemma_shifted`, and `frugal_third_lemma_domMeasure` — sharp repairs of Lemma 3.
- `memLp_id_frugalDomMeasure`, `integral_max_sub_frugalDomMeasure`,
  `variance_id_frugalDomMeasure_le` — moment and variance bounds for `frugalDomMeasure`.
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section Constants

/-- Two-step happiness probability lower bound `p = 1 / (2^6 * e^5)`. -/
noncomputable def frugalP : ℝ :=
  1 / (2 ^ 6 * Real.exp 5)

/-- Two-step unhappiness contraction factor `q = 1 - 1 / (2^6 * e^5)`. -/
noncomputable def frugalQ : ℝ :=
  1 - frugalP

/-- Rate parameter `μ = -log(1 - 1 / (2^6 * e^5))` from Theorem 2 and Lemma 3. -/
noncomputable def frugalMu : ℝ :=
  -Real.log frugalQ

/-- Mixture probability `p₀ = (1 - e⁻¹) / q` for the shifted dominating law. -/
noncomputable def frugalMixProb : ℝ :=
  (1 - (Real.exp 1)⁻¹) / frugalQ

/-- Explicit formula for `frugalP`. -/
theorem frugalP_eq : frugalP = 1 / (2 ^ 6 * Real.exp 5) := by rfl

/-- Explicit formula for `frugalQ`. -/
theorem frugalQ_eq : frugalQ = 1 - 1 / (2 ^ 6 * Real.exp 5) := by rfl

/-- Explicit formula for `frugalMu`. -/
theorem frugalMu_eq : frugalMu = -Real.log (1 - 1 / (2 ^ 6 * Real.exp 5)) := by rfl

/-- Explicit formula for `frugalMixProb`. -/
theorem frugalMixProb_eq : frugalMixProb = (1 - (Real.exp 1)⁻¹) / frugalQ := by rfl

/-- `0 < frugalP`. -/
theorem frugalP_pos : 0 < frugalP := by
  rw [frugalP_eq]
  positivity

/-- `frugalP ≤ 1 / 64`. -/
theorem frugalP_le_inv64 : frugalP ≤ 1 / 64 := by
  rw [frugalP_eq]
  have hexp : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
  have hden : (64 : ℝ) ≤ 2 ^ 6 * Real.exp 5 := by linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- `frugalP < e⁻¹`. -/
theorem frugalP_lt_inv_exp : frugalP < (Real.exp 1)⁻¹ := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) he
  linarith [frugalP_le_inv64]

/-- `0 < frugalQ`. -/
theorem frugalQ_pos : 0 < frugalQ := by
  change 0 < 1 - frugalP
  linarith [frugalP_le_inv64]

/-- `frugalQ < 1`. -/
theorem frugalQ_lt_one : frugalQ < 1 := by
  change 1 - frugalP < 1
  linarith [frugalP_pos]

/-- `63 / 64 ≤ frugalQ`. -/
theorem frugalQ_ge : (63 / 64 : ℝ) ≤ frugalQ := by
  change 63 / 64 ≤ 1 - frugalP
  linarith [frugalP_le_inv64]

/-- `0 < frugalMu`. -/
theorem frugalMu_pos : 0 < frugalMu := by
  change 0 < -Real.log frugalQ
  rw [neg_pos]
  exact Real.log_neg frugalQ_pos frugalQ_lt_one

/-- `exp (-frugalMu) = frugalQ`. -/
theorem exp_neg_frugalMu : Real.exp (-frugalMu) = frugalQ := by
  change Real.exp (-(-Real.log frugalQ)) = frugalQ
  rw [neg_neg, Real.exp_log frugalQ_pos]

/-- `exp (-(frugalMu / 2) * x) = frugalQ ^ (x / 2)`. -/
theorem exp_neg_half_frugalMu_mul (x : ℝ) :
    Real.exp (-(frugalMu / 2) * x) = frugalQ ^ (x / 2) := by
  rw [Real.rpow_def_of_pos frugalQ_pos, ← exp_neg_frugalMu, Real.log_exp]
  congr 1
  ring

/-- `1 - e⁻¹ < frugalQ`. -/
theorem one_sub_inv_exp_lt_frugalQ : 1 - (Real.exp 1)⁻¹ < frugalQ := by
  change 1 - (Real.exp 1)⁻¹ < 1 - frugalP
  linarith [frugalP_lt_inv_exp]

/-- `1 - e⁻¹ ≤ frugalQ ^ 2`. -/
theorem one_sub_inv_exp_le_frugalQ_sq : 1 - (Real.exp 1)⁻¹ ≤ frugalQ ^ 2 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) he
  have hq := frugalQ_ge
  nlinarith

/-- `0 < frugalMixProb`. -/
theorem frugalMixProb_pos : 0 < frugalMixProb := by
  change 0 < (1 - (Real.exp 1)⁻¹) / frugalQ
  have h1 : (Real.exp 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  exact div_pos (by linarith) frugalQ_pos

/-- `frugalMixProb < 1`. -/
theorem frugalMixProb_lt_one : frugalMixProb < 1 := by
  change (1 - (Real.exp 1)⁻¹) / frugalQ < 1
  rw [div_lt_one frugalQ_pos]
  exact one_sub_inv_exp_lt_frugalQ

/-- `frugalMu ≤ 2 * (1 - frugalMixProb)`, giving the uniform Lai–Robbins bound for all `n ≥ 1`. -/
theorem frugalMu_le_two_mul_one_sub_mixProb : frugalMu ≤ 2 * (1 - frugalMixProb) := by
  have hmu_le : frugalMu ≤ 1 / 63 := by
    have hlog : frugalMu = Real.log frugalQ⁻¹ := by
      change -Real.log frugalQ = Real.log frugalQ⁻¹
      rw [Real.log_inv]
    rw [hlog]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr frugalQ_pos)
    have hinv_le : frugalQ⁻¹ ≤ 64 / 63 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 63 / 64) frugalQ_ge
      norm_num at this
      exact this
    linarith
  have h1mp : (1 / 4 : ℝ) < 1 - frugalMixProb := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he
    have hdiff : 1 - frugalMixProb = ((Real.exp 1)⁻¹ - frugalP) / frugalQ := by
      change 1 - (1 - (Real.exp 1)⁻¹) / (1 - frugalP) = ((Real.exp 1)⁻¹ - frugalP) / (1 - frugalP)
      have hqne : (1 - frugalP : ℝ) ≠ 0 := frugalQ_pos.ne'
      field_simp [hqne]
      ring
    rw [hdiff, lt_div_iff₀ frugalQ_pos]
    have hq1 := frugalQ_lt_one
    have hp := frugalP_le_inv64
    linarith
  linarith

end Constants

section TailBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact round-1 unhappiness probability (Section 2, line 496):
`P(v ∈ U_1) = 1 - (1 - 1 / k) ^ deg(v)`. -/
theorem frugalLaw_round1_unhappy {k : ℕ} (hk0 : 0 < k) (v : V) :
    (frugalLaw G k hk0).real {ω | ¬ isHappy G (ω 0) v} =
      1 - (1 - 1 / (k : ℝ)) ^ G.degree v := by
  classical
  have hmap : (frugalLaw G k hk0).map (fun ω ↦ ω 0) =
      (frugalInitPMF (V := V) k hk0).toMeasure := by
    rw [frugalLaw_eq_markovChainLaw]
    exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  have hpre : {ω : ℕ → (V → Fin k) | ¬ isHappy G (ω 0) v} =
      (fun ω ↦ ω 0) ⁻¹' {c : V → Fin k | ¬ isHappy G c v} := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    hmap]
  change (frugalInitPMF (V := V) k hk0).toMeasure.real {c : V → Fin k | ¬ isHappy G c v} = _
  have hcompl :
      {c : V → Fin k | ¬ isHappy G c v} = {c : V → Fin k | isHappy G c v}ᶜ := rfl
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  congr 1
  let _ : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  rw [frugalInitPMF_eq_pi, pmf_pi_prob_isHappy]
  have hunif (i : Fin k) :
      (Cslib.Probability.PMF.uniformOfFintype (Fin k) i).toReal = (k : ℝ)⁻¹ := by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp_rw [hunif, Finset.prod_const, SimpleGraph.card_neighborFinset_eq_degree, one_div]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  rw [mul_inv_cancel₀ hk_ne, one_mul]

/-- Round-1 unhappiness upper bound (Section 2, line 498): `P(v ∈ U_1) ≤ 1 - e⁻¹`. -/
theorem frugalLaw_round1_unhappy_le {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω 0) v} ≤ 1 - (Real.exp 1)⁻¹ := by
  rw [frugalLaw_round1_unhappy]
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
  · have hdeg0 : G.degree v = 0 := by
      have := G.degree_le_maxDegree v
      omega
    rw [hdeg0, pow_zero]
    have hinv_le : (Real.exp 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.exp_pos 1)]
      exact Real.one_le_exp zero_le_one
    linarith
  · have hge2 : 2 ≤ k := hk2
    have hdeg_le : G.degree v ≤ k - 1 := by
      have := G.degree_le_maxDegree v
      omega
    have hpow : (Real.exp 1)⁻¹ ≤ (1 - 1 / (k : ℝ)) ^ G.degree v :=
      (one_sub_inv_pow_sub_one_ge_inv_exp hge2).trans
        (pow_le_pow_of_le_one (one_sub_inv_nonneg_of_two_le hge2) one_sub_inv_le_one hdeg_le)
    linarith

/-- Geometric decay of odd-round unhappiness probabilities under the Frugal strategy. -/
theorem frugalLaw_unhappy_odd_le {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) (m : ℕ) :
    (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (2 * m)) v} ≤
      (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := by
  induction m with
  | zero =>
    simpa using frugalLaw_round1_unhappy_le G hk v
  | succ n ih =>
    have hstep : (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (2 * n + 2)) v} ≤
        frugalQ * (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (2 * n)) v} :=
      frugal_two_step_unhappy_contraction G hk v (2 * n)
    have heq : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq, pow_succ]
    calc
      (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (2 * n + 2)) v}
        ≤ frugalQ * (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (2 * n)) v} := hstep
      _ ≤ frugalQ * ((1 - (Real.exp 1)⁻¹) * frugalQ ^ n) :=
          mul_le_mul_of_nonneg_left ih frugalQ_pos.le
      _ = (1 - (Real.exp 1)⁻¹) * (frugalQ ^ n * frugalQ) := by ring

/-- Exact odd-round tail bound for `frugalTauVertex`:
`P(τ_v > 2m + 1) ≤ (1 - e⁻¹) * q^m`. -/
theorem frugalTauVertex_tail_odd {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) (m : ℕ) :
    (frugalLaw G k (by omega)).real
        {ω | ((2 * m + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} ≤
      (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := by
  have hk0 : 0 < k := by omega
  have hcongr :
      (frugalLaw G k hk0) {ω | ((2 * m + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} =
        (frugalLaw G k hk0) {ω | ¬ isHappy G (ω (2 * m)) v} := by
    refine measure_congr ?_
    filter_upwards [ae_frugalTauVertex_gt_iff_unhappy G k hk0 v (2 * m + 1) (by omega)] with ω hω
    simpa only [Nat.add_sub_cancel] using hω
  rw [Measure.real, hcongr]
  exact frugalLaw_unhappy_odd_le G hk v m

/-- Almost sure finiteness of `frugalTauVertex` under `k ≥ Δ + 1`. -/
theorem ae_frugalTauVertex_ne_top {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)), frugalTauVertex G k v ω ≠ ⊤ := by
  have hk0 : 0 < k := by omega
  let P := frugalLaw G k hk0
  have hle_all (m : ℕ) :
      P.real {ω | frugalTauVertex G k v ω = ⊤} ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := by
    refine (measureReal_mono ?_).trans (frugalTauVertex_tail_odd G hk v m)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]
    exact ENat.natCast_lt_top _
  have htend : Filter.Tendsto (fun m : ℕ ↦ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one frugalQ_pos.le frugalQ_lt_one).const_mul
      (1 - (Real.exp 1)⁻¹)
  have hreal0 : P.real {ω | frugalTauVertex G k v ω = ⊤} ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hle_all)
  have hreal_eq0 : P.real {ω | frugalTauVertex G k v ω = ⊤} = 0 :=
    le_antisymm hreal0 measureReal_nonneg
  have hmeas0 : P {ω | frugalTauVertex G k v ω = ⊤} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hreal_eq0 |>.resolve_right (measure_ne_top P _)
  exact ae_iff.mpr (by simpa using hmeas0)

/-- Almost sure finiteness of `frugalTau = max_v τ_v` under `k ≥ Δ + 1`. -/
theorem ae_frugalTau_ne_top {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)), frugalTau G k ω ≠ ⊤ := by
  have hall : ∀ᵐ ω ∂(frugalLaw G k (by omega)), ∀ v : V, frugalTauVertex G k v ω ≠ ⊤ :=
    ae_all_iff.mpr fun v ↦ ae_frugalTauVertex_ne_top G hk v
  filter_upwards [hall] with ω hω
  rw [frugalTau_eq_sup, ne_eq, Finset.sup_eq_top_iff]
  rintro ⟨v, _, hv⟩
  exact hω v hv

/-- Almost surely, `frugalTauVertexReal G k v ω` casts back to `frugalTauVertex G k v ω` and is
at least `1`. -/
theorem ae_frugalTauVertex_eq_toNat {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)),
      frugalTauVertex G k v ω = ((frugalTauVertex G k v ω).toNat : ℕ∞) ∧
        1 ≤ (frugalTauVertex G k v ω).toNat := by
  filter_upwards [ae_frugalTauVertex_ne_top G hk v] with ω hω
  have hcoe : ((frugalTauVertex G k v ω).toNat : ℕ∞) = frugalTauVertex G k v ω :=
    ENat.natCast_toNat hω
  have h1 : (1 : ℕ∞) ≤ ((frugalTauVertex G k v ω).toNat : ℕ∞) := by
    rw [hcoe]
    exact one_le_frugalTauVertex G k v ω
  exact ⟨hcoe.symm, by exact_mod_cast h1⟩

/-- Almost surely on a nonempty graph, `frugalTauReal` equals the maximum of
`frugalTauVertexReal` over all vertices. -/
theorem ae_frugalTauReal_eq_sup' [Nonempty V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)),
      frugalTauReal G k ω =
        Finset.univ.sup' Finset.univ_nonempty (fun v ↦ frugalTauVertexReal G k v ω) := by
  have hall : ∀ᵐ ω ∂(frugalLaw G k (by omega)), ∀ v : V, frugalTauVertex G k v ω ≠ ⊤ :=
    ae_all_iff.mpr fun v ↦ ae_frugalTauVertex_ne_top G hk v
  filter_upwards [hall, ae_frugalTau_ne_top G hk] with ω hv hτ
  rw [frugalTauReal_eq_toNat]
  apply le_antisymm
  · obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v ↦ frugalTauVertex G k v ω)
    have hsup_eq : frugalTau G k ω = frugalTauVertex G k v ω := by
      rw [frugalTau_eq_sup]
      apply le_antisymm
      · refine Finset.sup_le (f := fun u ↦ frugalTauVertex G k u ω) fun u _ ↦ ?_
        rw [← hv_eq]
        exact Finset.le_sup' (fun w ↦ frugalTauVertex G k w ω) (Finset.mem_univ u)
      · exact Finset.le_sup (f := fun u ↦ frugalTauVertex G k u ω) (Finset.mem_univ v)
    rw [hsup_eq, ← frugalTauVertexReal_eq_toNat]
    exact Finset.le_sup' (fun u ↦ frugalTauVertexReal G k u ω) (Finset.mem_univ v)
  · refine Finset.sup'_le _ _ fun v _ ↦ ?_
    rw [frugalTauVertexReal_eq_toNat]
    have hle : frugalTauVertex G k v ω ≤ frugalTau G k ω := by
      rw [frugalTau_eq_sup]
      exact Finset.le_sup (f := fun u ↦ frugalTauVertex G k u ω) (Finset.mem_univ v)
    have hnat : (frugalTauVertex G k v ω).toNat ≤ (frugalTau G k ω).toNat :=
      ENat.toNat_le_toNat hle hτ
    exact_mod_cast hnat

/-- For any real `t ≥ 0` and integer `n = ⌊t⌋₊`, `t < frugalTauVertexReal` agrees a.s. with
`(n : ℕ∞) < frugalTauVertex`. -/
theorem ae_lt_frugalTauVertexReal_iff_floor {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(frugalLaw G k (by omega)),
      (t < frugalTauVertexReal G k v ω) ↔ (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω := by
  filter_upwards [ae_frugalTauVertex_eq_toNat G hk v] with ω ⟨hcoe, _⟩
  rw [frugalTauVertexReal_eq_toNat, hcoe, Nat.cast_lt]
  exact (Nat.floor_lt ht).symm

/-- **Sharp Repair 1 of Lemma 3 (``)**:
`P(τ_v > t) ≤ P(2 E_μ > t)` holds for every real `t ∉ (0, 1)` (i.e. `t ≤ 0` or `1 ≤ t`),
and in particular for every integer `t : ℤ`. -/
theorem frugal_third_lemma_outside_unit_open {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V)
    {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    (frugalLaw G k (by omega)).real {ω | t < frugalTauVertexReal G k v ω} ≤
      ((expMeasure frugalMu).map (2 * ·)).real (Set.Ioi t) := by
  have hk0 : 0 < k := by omega
  have hscale : (expMeasure frugalMu).map (2 * ·) = expMeasure (frugalMu / 2) :=
    TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2)
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  rw [hscale, TauCeti.Probability.measureReal_Ioi_expMeasure hrate]
  rcases ht with hle0 | hge1
  · rcases eq_or_lt_of_le hle0 with rfl | hlt0
    · simp only [le_refl, ite_eq_left, mul_zero, neg_zero, Real.exp_zero]
      exact measureReal_le_one
    · rw [ite_eq_right (not_le.mpr hlt0)]
      exact measureReal_le_one
  · have ht0 : 0 ≤ t := by linarith
    rw [ite_eq_left ht0]
    have hcongr :
        (frugalLaw G k hk0).real {ω | t < frugalTauVertexReal G k v ω} =
          (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω} := by
      rw [Measure.real, Measure.real]
      congr 1
      exact measure_congr (ae_lt_frugalTauVertexReal_iff_floor G hk v ht0)
    rw [hcongr]
    have hexp_eq : Real.exp (-(frugalMu / 2 * t)) = frugalQ ^ (t / 2) := by
      rw [show -(frugalMu / 2 * t) = -(frugalMu / 2) * t by ring]
      exact exp_neg_half_frugalMu_mul t
    rw [hexp_eq]
    have hn1 : 1 ≤ Nat.floor t := Nat.le_floor (by exact_mod_cast hge1)
    have hlt_succ : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    rcases Nat.even_or_odd (Nat.floor t) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have hsub : (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω} ≤
          (frugalLaw G k hk0).real {ω | ((2 * r + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        refine lt_of_le_of_lt ?_ hω
        exact_mod_cast (by omega : 2 * r + 1 ≤ Nat.floor t)
      have htail := hsub.trans (frugalTauVertex_tail_odd G hk v r)
      have hexp_lt : t / 2 ≤ (r : ℝ) + 2 := by
        have hfl : (Nat.floor t : ℝ) = 2 * (r : ℝ) + 2 := by
          have : Nat.floor t = 2 * r + 2 := by omega
          exact_mod_cast this
        linarith
      calc
        (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω}
          ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ r := htail
        _ ≤ frugalQ ^ 2 * frugalQ ^ r :=
            mul_le_mul_of_nonneg_right one_sub_inv_exp_le_frugalQ_sq (pow_nonneg frugalQ_pos.le _)
        _ = frugalQ ^ (r + 2) := by rw [pow_add, mul_comm]
        _ = frugalQ ^ (((r : ℝ) + 2)) := by rw [← Real.rpow_natCast]; norm_cast
        _ ≤ frugalQ ^ (t / 2) :=
            Real.rpow_le_rpow_of_exponent_ge frugalQ_pos frugalQ_lt_one.le hexp_lt
    · have htail :
          (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω} ≤
            (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := by
        rw [hm]
        exact frugalTauVertex_tail_odd G hk v m
      have hexp_lt : t / 2 ≤ (m : ℝ) + 1 := by
        have hfl : (Nat.floor t : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        linarith
      calc
        (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω}
          ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := htail
        _ ≤ frugalQ * frugalQ ^ m :=
            mul_le_mul_of_nonneg_right one_sub_inv_exp_lt_frugalQ.le (pow_nonneg frugalQ_pos.le _)
        _ = frugalQ ^ (m + 1) := by rw [pow_succ, mul_comm]
        _ = frugalQ ^ (((m : ℝ) + 1)) := by rw [← Real.rpow_natCast]; norm_cast
        _ ≤ frugalQ ^ (t / 2) :=
            Real.rpow_le_rpow_of_exponent_ge frugalQ_pos frugalQ_lt_one.le hexp_lt

/-- **Integer-threshold form of Lemma 3 (``)**:
`P(τ_v > n) ≤ P(2 E_μ > n)` for every integer `n : ℤ`. -/
theorem frugal_third_lemma_int {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) (n : ℤ) :
    (frugalLaw G k (by omega)).real {ω | (n : ℝ) < frugalTauVertexReal G k v ω} ≤
      ((expMeasure frugalMu).map (2 * ·)).real (Set.Ioi (n : ℝ)) := by
  refine frugal_third_lemma_outside_unit_open G hk v ?_
  by_cases hn : n ≤ 0
  · exact Or.inl (by exact_mod_cast hn)
  · exact Or.inr (by exact_mod_cast (by omega : 1 ≤ n))

/-- **Sharp Repair 2 of Lemma 3 (``)**:
On the entire real line `ℝ`, the 0-indexed recoloring time `τ_v - 1` is stochastically
dominated by `2 E_μ`. -/
theorem frugal_third_lemma_shifted {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    Cslib.Probability.StochasticallyDominates
      ((expMeasure frugalMu).map (2 * ·))
      ((frugalLaw G k (by omega)).map fun ω ↦ frugalTauVertexReal G k v ω - 1) := by
  have hk0 : 0 < k := by omega
  have hscale : (expMeasure frugalMu).map (2 * ·) = expMeasure (frugalMu / 2) :=
    TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2)
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hmeas : Measurable (fun ω ↦ frugalTauVertexReal G k v ω - 1) :=
    (measurable_frugalTauVertexReal G k v).sub measurable_const
  have _ : IsProbabilityMeasure
      ((frugalLaw G k hk0).map fun ω ↦ frugalTauVertexReal G k v ω - 1) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [hscale, Cslib.Probability.stochasticallyDominates_real_iff_Ioi]
  intro t
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  change ((frugalLaw G k hk0).map fun ω ↦ frugalTauVertexReal G k v ω - 1).real (Set.Ioi t) ≤
    (expMeasure (frugalMu / 2)).real (Set.Ioi t)
  rw [map_measureReal_apply hmeas measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_expMeasure hrate]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have hpre : (fun ω ↦ frugalTauVertexReal G k v ω - 1) ⁻¹' Set.Ioi t =
        {ω | t + 1 < frugalTauVertexReal G k v ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hpre]
    let m := Nat.floor (t / 2)
    have hsub :
        (frugalLaw G k hk0).real {ω | t + 1 < frugalTauVertexReal G k v ω} ≤
          (frugalLaw G k hk0).real {ω | ((2 * m + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} := by
      have hcongr :
          (frugalLaw G k hk0).real {ω | t + 1 < frugalTauVertexReal G k v ω} =
            (frugalLaw G k hk0).real
              {ω | (Nat.floor (t + 1) : ℕ∞) < frugalTauVertex G k v ω} := by
        rw [Measure.real, Measure.real]
        congr 1
        exact measure_congr (ae_lt_frugalTauVertexReal_iff_floor G hk v (by linarith))
      rw [hcongr]
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine lt_of_le_of_lt ?_ hω
      have hm_le : (m : ℝ) ≤ t / 2 := Nat.floor_le (by linarith)
      have h2m : ((2 * m + 1 : ℕ) : ℝ) ≤ t + 1 := by
        push_cast
        linarith
      exact_mod_cast Nat.le_floor h2m
    have hlt_succ : t / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / 2)
    have hexp_eq : Real.exp (-(frugalMu / 2 * t)) = frugalQ ^ (t / 2) := by
      rw [show -(frugalMu / 2 * t) = -(frugalMu / 2) * t by ring]
      exact exp_neg_half_frugalMu_mul t
    rw [hexp_eq]
    calc
      (frugalLaw G k hk0).real {ω | t + 1 < frugalTauVertexReal G k v ω}
        ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := hsub.trans (frugalTauVertex_tail_odd G hk v m)
      _ ≤ frugalQ * frugalQ ^ m :=
          mul_le_mul_of_nonneg_right one_sub_inv_exp_lt_frugalQ.le (pow_nonneg frugalQ_pos.le _)
      _ = frugalQ ^ (m + 1) := by rw [pow_succ, mul_comm]
      _ = frugalQ ^ ((m : ℝ) + 1) := by rw [← Real.rpow_natCast]; norm_cast
      _ ≤ frugalQ ^ (t / 2) :=
          Real.rpow_le_rpow_of_exponent_ge frugalQ_pos frugalQ_lt_one.le hlt_succ.le
  · rw [ite_eq_right ht]
    exact measureReal_le_one

end TailBounds

section DominatingLaw

/-- Dominating probability measure on `ℝ` for `frugalTauVertexReal`:
`(1 - p₀) • δ₁ + p₀ • (expMeasure (μ / 2)).map (1 + ·)`. -/
noncomputable def frugalDomMeasure : Measure ℝ :=
  ENNReal.ofReal (1 - frugalMixProb) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal frugalMixProb • (expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x)

/-- Formula for `frugalDomMeasure`. -/
theorem frugalDomMeasure_eq :
    frugalDomMeasure =
      ENNReal.ofReal (1 - frugalMixProb) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal frugalMixProb • (expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x) := by
  rfl

instance instIsProbabilityMeasureFrugalDomMeasure : IsProbabilityMeasure frugalDomMeasure := by
  constructor
  rw [frugalDomMeasure_eq, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hmap : ((expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x)) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_const_add 1) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [hmap, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by linarith [frugalMixProb_lt_one])
    frugalMixProb_pos.le]
  norm_num

/-- Exact real survival function of `frugalDomMeasure`. -/
theorem frugalDomMeasure_real_Ioi (t : ℝ) :
    frugalDomMeasure.real (Set.Ioi t) =
      if t < 1 then 1 else frugalMixProb * Real.exp (-(frugalMu / 2) * (t - 1)) := by
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hpre : (fun x : ℝ ↦ 1 + x) ⁻¹' Set.Ioi t = Set.Ioi (t - 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hexp_tail :
      ((expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x)).real (Set.Ioi t) =
        if 1 ≤ t then Real.exp (-(frugalMu / 2) * (t - 1)) else 1 := by
    rw [map_measureReal_apply (measurable_const_add 1) measurableSet_Ioi, hpre,
      TauCeti.Probability.measureReal_Ioi_expMeasure hrate]
    by_cases ht : 1 ≤ t
    · rw [ite_eq_left (by linarith : 0 ≤ t - 1), ite_eq_left ht]
      congr 1
      ring
    · rw [ite_eq_right (by linarith : ¬ 0 ≤ t - 1), ite_eq_right ht]
  have hadd : frugalDomMeasure.real (Set.Ioi t) =
      (1 - frugalMixProb) * (Measure.dirac (1 : ℝ)).real (Set.Ioi t) +
        frugalMixProb * ((expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x)).real (Set.Ioi t) := by
    rw [frugalDomMeasure_eq, Measure.real, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [frugalMixProb_lt_one]),
      ENNReal.toReal_ofReal frugalMixProb_pos.le]
    rfl
  rw [hadd, hexp_tail]
  by_cases ht : t < 1
  · have hdirac : (Measure.dirac (1 : ℝ)).real (Set.Ioi t) = 1 := by
      rw [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem ht,
        Pi.one_apply, ENNReal.toReal_one]
    rw [hdirac, ite_eq_right (not_le.mpr ht), ite_eq_left ht]
    ring
  · have hdirac : (Measure.dirac (1 : ℝ)).real (Set.Ioi t) = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem ht,
        ENNReal.toReal_zero]
    rw [hdirac, ite_eq_left (not_lt.mp ht), ite_eq_right ht]
    ring

/-- **Sharp Repair 3 of Lemma 3 (``)**:
On the entire real line `ℝ`, `frugalDomMeasure` stochastically dominates the law of
`frugalTauVertexReal G k v`. -/
theorem frugal_third_lemma_domMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) :
    Cslib.Probability.StochasticallyDominates frugalDomMeasure
      ((frugalLaw G k (by omega)).map (frugalTauVertexReal G k v)) := by
  have hk0 : 0 < k := by omega
  have hmeas := measurable_frugalTauVertexReal G k v
  have _ : IsProbabilityMeasure ((frugalLaw G k hk0).map (frugalTauVertexReal G k v)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [Cslib.Probability.stochasticallyDominates_real_iff_Ioi]
  intro t
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  change ((frugalLaw G k hk0).map (frugalTauVertexReal G k v)).real (Set.Ioi t) ≤
    frugalDomMeasure.real (Set.Ioi t)
  rw [map_measureReal_apply hmeas measurableSet_Ioi, frugalDomMeasure_real_Ioi]
  by_cases ht : t < 1
  · rw [ite_eq_left ht]
    exact measureReal_le_one
  · rw [ite_eq_right ht]
    have ht1 : 1 ≤ t := not_lt.mp ht
    let m := Nat.floor ((t - 1) / 2)
    have hsub :
        (frugalLaw G k hk0).real ((frugalTauVertexReal G k v) ⁻¹' Set.Ioi t) ≤
          (frugalLaw G k hk0).real {ω | ((2 * m + 1 : ℕ) : ℕ∞) < frugalTauVertex G k v ω} := by
      have hcongr :
          (frugalLaw G k hk0).real ((frugalTauVertexReal G k v) ⁻¹' Set.Ioi t) =
            (frugalLaw G k hk0).real {ω | (Nat.floor t : ℕ∞) < frugalTauVertex G k v ω} := by
        rw [Measure.real, Measure.real]
        congr 1
        exact measure_congr (ae_lt_frugalTauVertexReal_iff_floor G hk v (by linarith))
      rw [hcongr]
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine lt_of_le_of_lt ?_ hω
      have hm_le : (m : ℝ) ≤ (t - 1) / 2 := Nat.floor_le (by linarith)
      have h2m : ((2 * m + 1 : ℕ) : ℝ) ≤ t := by
        push_cast
        linarith
      exact_mod_cast Nat.le_floor h2m
    have hlt : (t - 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one ((t - 1) / 2)
    have hdom_eq : frugalMixProb * Real.exp (-(frugalMu / 2) * (t - 1)) =
        (1 - (Real.exp 1)⁻¹) * frugalQ ^ ((t - 1) / 2 - 1) := by
      rw [exp_neg_half_frugalMu_mul]
      change ((1 - (Real.exp 1)⁻¹) / frugalQ) * frugalQ ^ ((t - 1) / 2) = _
      rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub frugalQ_pos, Real.rpow_one]
    rw [hdom_eq]
    have hexp_le : (t - 1) / 2 - 1 ≤ (m : ℝ) := by linarith
    have h1e_pos : (0 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
      have hinv : (Real.exp 1)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (Real.exp_pos 1)]
        exact Real.one_le_exp zero_le_one
      linarith
    calc
      (frugalLaw G k hk0).real ((frugalTauVertexReal G k v) ⁻¹' Set.Ioi t)
        ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ m := hsub.trans (frugalTauVertex_tail_odd G hk v m)
      _ = (1 - (Real.exp 1)⁻¹) * frugalQ ^ (m : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (1 - (Real.exp 1)⁻¹) * frugalQ ^ ((t - 1) / 2 - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge frugalQ_pos frugalQ_lt_one.le hexp_le) h1e_pos

/-- Helper: integration against `frugalDomMeasure`. -/
private theorem integrable_frugalDomMeasure_iff {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f frugalDomMeasure ↔
      Integrable (fun x : ℝ ↦ f (1 + x)) (expMeasure (frugalMu / 2)) := by
  have h1 : 0 < 1 - frugalMixProb := by linarith [frugalMixProb_lt_one]
  have h2 : 0 < frugalMixProb := frugalMixProb_pos
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  rw [frugalDomMeasure_eq, integrable_add_measure,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr h1).ne' ENNReal.ofReal_ne_top,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr h2).ne' ENNReal.ofReal_ne_top,
    integrable_map_measure hf.aestronglyMeasurable (measurable_const_add 1).aemeasurable]
  have hdir : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac eNorm_lt_top
  simp only [hdir, true_and]
  rfl

private theorem integral_frugalDomMeasure {f : ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun x : ℝ ↦ f (1 + x)) (expMeasure (frugalMu / 2))) :
    ∫ x, f x ∂frugalDomMeasure =
      (1 - frugalMixProb) * f 1 +
        frugalMixProb * ∫ x, f (1 + x) ∂(expMeasure (frugalMu / 2)) := by
  have h1 : 0 < 1 - frugalMixProb := by linarith [frugalMixProb_lt_one]
  have h2 : 0 < frugalMixProb := frugalMixProb_pos
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hint_dirac : Integrable f (ENNReal.ofReal (1 - frugalMixProb) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_map : Integrable f
      (ENNReal.ofReal frugalMixProb • (expMeasure (frugalMu / 2)).map (fun x : ℝ ↦ 1 + x)) := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_const_add 1).aemeasurable).mpr hint
  rw [frugalDomMeasure_eq, integral_add_measure hint_dirac hint_map,
    integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_map (measurable_const_add 1).aemeasurable hf.aestronglyMeasurable]
  simp [ENNReal.toReal_ofReal h1.le, ENNReal.toReal_ofReal h2.le]

/-- The identity function belongs to `L²(frugalDomMeasure)`. -/
theorem memLp_id_frugalDomMeasure : MemLp id 2 frugalDomMeasure := by
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) frugalDomMeasure := by
    rw [integrable_frugalDomMeasure_iff (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)]
    have hexp_expand : (fun x : ℝ ↦ (1 + x) ^ 2) =
        fun x : ℝ ↦ 1 + (2 : ℝ) * x + x ^ 2 := by
      ext x
      ring
    rw [hexp_expand]
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure (frugalMu / 2)) := integrable_const 1
    have h1 : Integrable (fun x : ℝ ↦ (2 : ℝ) * x) (expMeasure (frugalMu / 2)) := by
      simpa using (TauCeti.Probability.integrable_pow_expMeasure hrate 1).const_mul 2
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure (frugalMu / 2)) :=
      TauCeti.Probability.integrable_pow_expMeasure hrate 2
    exact (h0.add h1).add h2
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  simpa using hsq

/-- Exact truncated excess integral `∫ max(x - a, 0) ∂frugalDomMeasure` for `a ≥ 1`. -/
theorem integral_max_sub_frugalDomMeasure {a : ℝ} (ha : 1 ≤ a) :
    ∫ x, max (x - a) 0 ∂frugalDomMeasure =
      frugalMixProb * (2 / frugalMu) * Real.exp (-(frugalMu / 2) * (a - 1)) := by
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hmeas_max : Measurable (fun x : ℝ ↦ max (x - a) 0) :=
    (measurable_id.sub measurable_const).max measurable_const
  let s : ℝ := a - 1
  have hs0 : 0 ≤ s := by linarith
  have hint_exp : Integrable (fun x : ℝ ↦ max (1 + x - a) 0) (expMeasure (frugalMu / 2)) := by
    have h1 : Integrable (fun x : ℝ ↦ |x| + |a - 1|) (expMeasure (frugalMu / 2)) := by
      have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (frugalMu / 2)) := by
        simpa using TauCeti.Probability.integrable_pow_expMeasure hrate 1
      exact hid.abs.add (integrable_const _)
    refine h1.mono' ((measurable_const.add measurable_id |>.sub measurable_const).max
      measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have h1' : 1 + x - a ≤ |x| + |a - 1| := by
      have := le_abs_self x
      have := neg_le_abs (a - 1)
      linarith
    exact max_le h1' (by positivity)
  rw [integral_frugalDomMeasure hmeas_max hint_exp]
  have hmax1 : max (1 - a) 0 = 0 := max_eq_right (by linarith)
  rw [hmax1, mul_zero, zero_add]
  have hshift : ∫ x, max (1 + x - a) 0 ∂(expMeasure (frugalMu / 2)) =
      (2 / frugalMu) * Real.exp (-(frugalMu / 2) * s) := by
    have hr := hrate
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    simp only [smul_eq_mul]
    have heq_on :
        ∫ x in Set.Ioi (0 : ℝ), frugalMu / 2 * Real.exp (-(frugalMu / 2 * x)) *
            max (1 + x - a) 0 =
          ∫ x in Set.Ioi s, frugalMu / 2 * Real.exp (-(frugalMu / 2 * x)) * (x - s) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1
      funext x
      by_cases hxs : s < x
      · have hx0 : 0 < x := lt_of_le_of_lt hs0 hxs
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hxs]
        have hpos : 0 ≤ 1 + x - a := by dsimp only [s] at hxs; linarith
        rw [max_eq_left hpos]
        dsimp only [s]
        ring
      · rw [Set.indicator_of_notMem (s := Set.Ioi s) hxs]
        by_cases hx0 : 0 < x
        · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hx0]
          have hle : 1 + x - a ≤ 0 := by dsimp only [s] at hxs; linarith
          rw [max_eq_right hle, mul_zero]
        · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hx0]
    rw [heq_on, ← integral_indicator measurableSet_Ioi]
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ (Set.Ioi s).indicator
        (fun y ↦ frugalMu / 2 * Real.exp (-(frugalMu / 2 * y)) * (y - s)) x) s
    rw [← htrans]
    have hsimp :
        (fun x : ℝ ↦ (Set.Ioi s).indicator
          (fun y ↦ frugalMu / 2 * Real.exp (-(frugalMu / 2 * y)) * (y - s)) (x + s)) =
        fun x : ℝ ↦ Real.exp (-(frugalMu / 2) * s) *
          (Set.Ioi (0 : ℝ)).indicator
            (fun y ↦ frugalMu / 2 * Real.exp (-(frugalMu / 2 * y)) * y) x := by
      funext x
      by_cases hx0 : 0 < x
      · have hxs : s < x + s := by linarith
        rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx0]
        have hexp_add : Real.exp (-(frugalMu / 2 * (x + s))) =
            Real.exp (-(frugalMu / 2) * s) * Real.exp (-(frugalMu / 2 * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_add]
        ring
      · have hxs : ¬ s < x + s := by linarith
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx0, mul_zero]
    rw [hsimp, integral_const_mul, integral_indicator measurableSet_Ioi]
    have hmean := TauCeti.Probability.integral_id_expMeasure hr
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at hmean
    simp only [smul_eq_mul] at hmean
    rw [hmean]
    have hinv : (frugalMu / 2)⁻¹ = 2 / frugalMu := by field_simp [frugalMu_pos.ne']
    rw [hinv, mul_comm]
  rw [hshift]
  dsimp only [s]
  ring

/-- Variance upper bound for `frugalDomMeasure`: `Var[id; frugalDomMeasure] ≤ 4 / μ^2`. -/
theorem variance_id_frugalDomMeasure_le :
    variance id frugalDomMeasure ≤ 4 / frugalMu ^ 2 := by
  have hrate : 0 < frugalMu / 2 := half_pos frugalMu_pos
  have _ : IsProbabilityMeasure (expMeasure (frugalMu / 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hshift_var : variance id frugalDomMeasure =
      variance (fun x : ℝ ↦ x - 1) frugalDomMeasure :=
    (variance_sub_const measurable_id.aestronglyMeasurable 1).symm
  rw [hshift_var]
  have hmeas_sub : Measurable (fun x : ℝ ↦ x - 1) := measurable_id.sub measurable_const
  have hL2_sub : MemLp (fun x : ℝ ↦ x - 1) 2 frugalDomMeasure :=
    memLp_id_frugalDomMeasure.sub (memLp_const 1)
  rw [variance_eq_sub hL2_sub]
  have hint1 : Integrable (fun x : ℝ ↦ 1 + x - 1) (expMeasure (frugalMu / 2)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hrate 1
  have hint2 : Integrable (fun x : ℝ ↦ (1 + x - 1) ^ 2) (expMeasure (frugalMu / 2)) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hrate 2
  have hmean : ∫ x, (x - 1) ∂frugalDomMeasure = frugalMixProb * (2 / frugalMu) := by
    rw [integral_frugalDomMeasure hmeas_sub hint1]
    simp only [sub_self, mul_zero, zero_add, add_sub_cancel_left]
    rw [TauCeti.Probability.integral_id_expMeasure hrate]
    field_simp [frugalMu_pos.ne']
  have hsq : ∫ x, (x - 1) ^ 2 ∂frugalDomMeasure = frugalMixProb * (8 / frugalMu ^ 2) := by
    rw [integral_frugalDomMeasure (hmeas_sub.pow_const 2) hint2]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, add_sub_cancel_left]
    rw [TauCeti.Probability.integral_sq_expMeasure hrate]
    field_simp [frugalMu_pos.ne']
    ring
  change (∫ x, (x - 1) ^ 2 ∂frugalDomMeasure) - (∫ x, (x - 1) ∂frugalDomMeasure) ^ 2 ≤ _
  rw [hsq, hmean]
  have hsq_nonneg : (0 : ℝ) ≤ (1 - frugalMixProb) ^ 2 := sq_nonneg _
  have hmu2 : (0 : ℝ) < frugalMu ^ 2 := sq_pos_of_pos frugalMu_pos
  have hfactor :
      4 / frugalMu ^ 2 -
        (frugalMixProb * (8 / frugalMu ^ 2) - (frugalMixProb * (2 / frugalMu)) ^ 2) =
        (4 / frugalMu ^ 2) * (1 - frugalMixProb) ^ 2 := by
    field_simp [frugalMu_pos.ne']
    ring
  have hdiff_nonneg : (0 : ℝ) ≤ (4 / frugalMu ^ 2) * (1 - frugalMixProb) ^ 2 := by positivity
  linarith

end DominatingLaw

end Papers.arxiv_2106_00402
