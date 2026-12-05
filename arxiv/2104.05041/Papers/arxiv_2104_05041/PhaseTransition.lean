module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05041.NormalMixture

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Phase Transition and Bipartite Bernoulli Example

Formalizes Corollary 3.2 (``, `explain_phase_transition.tex`, lines 179–203)
and Example 3.3 (`Bernoulli_example.tex`, lines 1–63) of Rukuang Huang, *A Phase Transition
Phenomenon for Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Conditional group-edge probability bounds (`condGroupEdgeProb_le_sum`,
   `le_condGroupEdgeProb_of_mem`)**:
   `p_{s(i₀) t(j)} ≤ p(c_j) ≤ ∑_{i ∈ Q} p_{s(i) t(j)}` for any `i₀ ∈ Q`.
2. **Corollary 3.2 (``)**:
   - `corollary_asymptotic_pos_var_seq_counterexample` and
     `corollary_asymptotic_zero_edge_counterexample`: Part 1's upper bound `p_{kl} = O(d^{-β})`
     allows sub-critical positive edge probabilities `p_{kl} = d^{-2}` (with `σ^2(c) > 0` for
     every `d ≥ 2` and `c`) where `|ℙ(P^Q < 1) - ℙ(N > 0)| ≥ 1/2 - d^{-1} ↛ 0`, as well as
     the degenerate case `p_{kl} = 0`.
   - `tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero`: under the non-degeneracy
     bound `b d^{-β} ≤ p_{kl} ≤ B d^{-β}` (`0 < b ≤ B`, `β ∈ (0, 1)`, `Q` nonempty),
     `lim_{d → ∞} |ℙ(P^Q < 1) - ℙ(N > 0)| = 0`.
   - `tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero`: under only the upper bound
     `p_{kl} ≤ B d^{-β}` (`0 < B`, `β ∈ (0, 1)`) and uniform drift separation
     `d^{β - 1} ∑_{j=1}^d (ξ_j - 1) p(c_j) → μ(c) ∈ (-∞, m) ∪ (M, ∞)` (`m < 0 < M`),
     `lim_{d → ∞} |ℙ(P^Q < 1) - ℙ(μ(C^Q) > 0)| = 0`.
3. **Example 3.3 (`bipartite_bernoulli_phase_transition`, `bernoulli_table_one_threshold`,
   `bernoulli_figure_one_threshold`)**:
   In a bipartite Bernoulli network (`K = L = 1`) with `p d^β → A > 0` (`β ∈ (0, 1)`) and
   `(1 / d) ∑_{j=1}^d (ξ_j - 1) → E ≠ 0`, `ℙ(P^Q < 1) → 1` if `E > 0` and `ℙ(P^Q < 1) → 0` if
   `E < 0`, together with the exact Table 1 (`d = 100,000`, `ns < 50,000` vs `ns > 50,000`) and
   Figure 1 (`d = 10`, `ns < 5` vs `ns > 5`) thresholds.

## Main declarations

* `Papers.arxiv_2104_05041.corollary_asymptotic_pos_var_seq_counterexample`,
  `Papers.arxiv_2104_05041.corollary_asymptotic_zero_edge_counterexample`: positive-variance
  asymptotic-sequence and zero-edge counterexamples showing a lower bound `b d^{-β} ≤ p_{kl}` is
  required in Corollary 3.2 Part 1.
* `Papers.arxiv_2104_05041.tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero`,
  `Papers.arxiv_2104_05041.tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero`:
  Corollary 3.2 Parts 1 and 2 (``).
* `Papers.arxiv_2104_05041.bipartite_bernoulli_phase_transition`,
  `Papers.arxiv_2104_05041.bernoulli_table_one_threshold`,
  `Papers.arxiv_2104_05041.bernoulli_figure_one_threshold`: Example 3.3, Table 1, and Figure 1
  thresholds.

## Source correspondence

* `explain_phase_transition.tex`: Corollary 3.2
  (``, lines 179–203).
* `Bernoulli_example.tex`: Example 3.3 (lines 1–63).

## Formalization notes

See `Papers/arxiv_2104_05041/README.md` regarding the non-degeneracy lower bound
`b d^{-β} ≤ p_{kl}` required in Corollary 3.2 Part 1 (``).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-! ### 1. Conditional Group-Edge Probability Bounds -/

section GroupEdgeBounds

private lemma prod_one_sub_le_one {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      have hx1 : 0 ≤ 1 - a x := sub_nonneg.mpr (ha1 x (Finset.mem_insert_self x s))
      have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
      exact ((mul_le_mul_of_nonneg_left hih hx1).trans_eq (mul_one _)).trans
        (sub_le_self 1 (ha0 x (Finset.mem_insert_self x s)))

private lemma one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
      have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
      have hprod_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
        prod_one_sub_le_one s (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
      have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
      have hstep : 1 - (1 - a x) * ∏ i ∈ s, (1 - a i) =
          a x + (1 - a x) * (1 - ∏ i ∈ s, (1 - a i)) := by ring
      rw [hstep]
      nlinarith

private lemma prod_one_sub_le_one_sub_of_mem {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∏ i ∈ s, (1 - a i) ≤ 1 - a i₀ := by
  classical
  rw [← Finset.mul_prod_erase s _ hi₀]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (ha1 i₀ hi₀))
    (prod_one_sub_le_one (s.erase i₀)
      (fun i hi ↦ ha0 i (Finset.mem_of_mem_erase hi))
      (fun i hi ↦ ha1 i (Finset.mem_of_mem_erase hi)))

/-- Upper bound `p(c_j) ≤ ∑_{i ∈ Q} p_{s(i) t(j)}`. -/
theorem condGroupEdgeProb_le_sum (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    condGroupEdgeProb params Q c j ≤ ∑ i : Q, params.p (c.1 i) (c.2 j) := by
  rw [condGroupEdgeProb_def]
  exact one_sub_prod_one_sub_le_sum Finset.univ
    (fun i _ ↦ params.hp_nonneg _ _) (fun i _ ↦ params.hp_le_one _ _)

/-- Lower bound `p_{s(i₀) t(j)} ≤ p(c_j)` for any `i₀ ∈ Q`. -/
theorem le_condGroupEdgeProb_of_mem (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) (i₀ : Q) :
    params.p (c.1 i₀) (c.2 j) ≤ condGroupEdgeProb params Q c j := by
  rw [condGroupEdgeProb_def]
  have h := prod_one_sub_le_one_sub_of_mem Finset.univ
    (a := fun i : Q ↦ params.p (c.1 i) (c.2 j))
    (fun i _ ↦ params.hp_nonneg _ _) (fun i _ ↦ params.hp_le_one _ _) (Finset.mem_univ i₀)
  linarith

end GroupEdgeBounds

/-! ### 2. Corollary 3.2: Counterexamples and Asymptotic Normal Mixture Convergence -/

section Corollary32

/-- **Counterexample to unguarded Corollary 3.2 (`explain_phase_transition.tex`, line 181)**:
when `p_{kl} = 0` for all `k, l` (which satisfies `p_{kl} = O(d^{-β})`), `σ^2(c) = 0` for every
configuration `c`, `ℙ(P^Q < 1) = 1`, whereas `normalMixturePosProb params Q = 0`, so
`|ℙ(P^Q < 1) - ℙ(N > 0)| = 1` for every `d`. -/
theorem corollary_asymptotic_zero_edge_counterexample (params : RiskParams)
    (hp0 : ∀ k l, params.p k l = 0) (Q : Finset (Fin params.q)) :
    (∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L), configVar params Q c = 0) ∧
    (sbmJointMeasure params).real
      {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} = 1 ∧
    normalMixturePosProb params Q = 0 := by
  have hp_edge0 : ∀ c j, condGroupEdgeProb params Q c j = 0 := fun c j ↦ by
    have hle := condGroupEdgeProb_le_sum params Q c j
    simp only [hp0, Finset.sum_const_zero] at hle
    exact le_antisymm hle (condGroupEdgeProb_nonneg params Q c j)
  refine ⟨fun c ↦ by simp [configVar_def, hp_edge0], ?_, ?_⟩
  · have hsub : {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} ⊆
        {ω : SBMOmega params | ∃ i ∈ Q, ∃ j, ω.2.2 i j = true} := by
      intro ω hge
      by_contra hno
      have hall0 : ∀ j : Fin params.d, groupEdgeInd Q ω.2.2 j = 0 := fun j ↦
        (groupEdgeInd_eq_zero_iff Q ω.2.2 j).mpr fun i hi ↦
          Bool.eq_false_iff.mpr fun htrue ↦ hno ⟨i, hi, j, htrue⟩
      have hpk0 : networkPKParam params Q ω.2.2 = 0 := by simp [networkPKParam_def, hall0]
      linarith [show (1 : ℝ) ≤ networkPKParam params Q ω.2.2 from hge]
    have hnull_ge : (sbmJointMeasure params).real
        {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc (sbmJointMeasure params).real
              {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2}
          ≤ (sbmJointMeasure params).real
              {ω : SBMOmega params | ∃ i ∈ Q, ∃ j, ω.2.2 i j = true} := measureReal_mono hsub
        _ ≤ ∑ i ∈ Q, ∑ j : Fin params.d,
              (sbmJointMeasure params).real {ω : SBMOmega params | ω.2.2 i j = true} := by
            have hunion : {ω : SBMOmega params | ∃ i ∈ Q, ∃ j, ω.2.2 i j = true} =
                ⋃ i ∈ Q, ⋃ j : Fin params.d, {ω : SBMOmega params | ω.2.2 i j = true} := by
              ext ω; simp
            rw [hunion]
            exact (measureReal_biUnion_finset_le Q _).trans
              (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
        _ = 0 := by simp [sbm_edge_prob, hp0]
    have hcompl : {ω : SBMOmega params | networkPKParam params Q ω.2.2 < 1} =
        {ω : SBMOmega params | 1 ≤ networkPKParam params Q ω.2.2}ᶜ := by
      ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, hnull_ge, sub_zero]
  · exact normalMixturePosProb_eq_zero_of_mean_var_zero params Q fun c ↦
      ⟨by simp [configMean_def, hp_edge0], by simp [configVar_def, hp_edge0]⟩

/-- **Positive-variance asymptotic-sequence counterexample to unguarded Corollary 3.2 Part 1
(`explain_phase_transition.tex`, lines 181–184)**: there exists a sequence of valid stochastic
block models `(params d, Q d)` with `|Q d| = 1`, `1/4 ≤ |ξ_j - 1| ≤ 2`, strictly positive edge
probabilities `0 < p_{kl} = d^{-2} ≤ d^{-1/2}`, and strictly positive conditional variance
`σ^2(c) > 0` for every `d ≥ 2` and every configuration `c`, yet
`|ℙ(P^Q < 1) - ℙ(N > 0)| ≥ 1/2 - d^{-1}` for every `d ≥ 2` and therefore does not converge
to `0`. -/
theorem corollary_asymptotic_pos_var_seq_counterexample :
    ∃ (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q)),
      (∀ d, 2 ≤ d → (params d).d = d) ∧
      (∀ d, (Q d).Nonempty ∧ (Q d).card = 1) ∧
      (∀ d j, (1 / 4 : ℝ) ≤ |invObjectLoadRatio (params d) j - 1| ∧
        |invObjectLoadRatio (params d) j - 1| ≤ 2) ∧
      (∀ d, 2 ≤ d → ∀ k l, 0 < (params d).p k l ∧
        (params d).p k l ≤ 1 * (d : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ d, 2 ≤ d →
        ∀ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
          0 < configVar (params d) (Q d) c) ∧
      (∀ d : ℕ, 2 ≤ d →
        (1 / 2 : ℝ) - (d : ℝ)⁻¹ ≤
          |(sbmJointMeasure (params d)).real
              {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
            normalMixturePosProb (params d) (Q d)|) ∧
      ¬ Tendsto (fun d : ℕ ↦
        |(sbmJointMeasure (params d)).real
            {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
          normalMixturePosProb (params d) (Q d)|) atTop (𝓝 0) := by
  let params : ℕ → RiskParams := fun d ↦
    { q := 1, d := max d 2, K := 1, L := 1
      hq := ⟨by decide⟩, hd := ⟨by omega⟩, hK := ⟨by decide⟩, hL := ⟨by decide⟩
      lam := 1, hlam := by norm_num
      c := fun _ ↦ 1 / 2, hc := fun _ ↦ by norm_num
      mu := fun _ ↦ 1, hmu := fun _ ↦ by norm_num
      w := fun _ ↦ 1, hw_nonneg := fun _ ↦ by norm_num, hw_sum := by simp
      v := fun _ ↦ 1, hv_nonneg := fun _ ↦ by norm_num, hv_sum := by simp
      p := fun _ _ ↦ (((max d 2 : ℕ) : ℝ) ^ 2)⁻¹
      hp_nonneg := fun _ _ ↦ by positivity
      hp_le_one := fun _ _ ↦ by
        have h2 : (2 : ℝ) ≤ ((max d 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 2
        exact inv_le_one_of_one_le₀ (by nlinarith) }
  let Q : ∀ d, Finset (Fin (params d).q) := fun d ↦ {⟨0, NeZero.pos (params d).q⟩}
  have hξ : ∀ d j, invObjectLoadRatio (params d) j = 1 / 2 := fun d j ↦ by
    simp [invObjectLoadRatio_def, params]
  have hp_cfg : ∀ d, 2 ≤ d →
      ∀ (c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L))
        (j : Fin (params d).d),
        condGroupEdgeProb (params d) (Q d) c j = ((d : ℝ) ^ 2)⁻¹ := fun d hd c j ↦ by
    have hcard : Fintype.card (Q d) = 1 := by simp [Q]
    rw [condGroupEdgeProb_def]
    have hconst : ∀ i : Q d, 1 - (params d).p (c.1 i) (c.2 j) = 1 - ((d : ℝ) ^ 2)⁻¹ := fun _ ↦ by
      change 1 - (((max d 2 : ℕ) : ℝ) ^ 2)⁻¹ = 1 - ((d : ℝ) ^ 2)⁻¹
      rw [Nat.max_eq_left hd]
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard, pow_one]
    ring
  have hvar_pos : ∀ d, 2 ≤ d →
      ∀ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
        0 < configVar (params d) (Q d) c := fun d hd c ↦ by
    rw [configVar_def]
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, (params d).hd.pos⟩, Finset.mem_univ _⟩
    rw [hξ d j, hp_cfg d hd c j]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hp_pos : (0 : ℝ) < ((d : ℝ) ^ 2)⁻¹ := by positivity
    have hp_lt1 : ((d : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have h1p : (0 : ℝ) < 1 - ((d : ℝ) ^ 2)⁻¹ := sub_pos.mpr hp_lt1
    have hsq : (0 : ℝ) < ((1 / 2 : ℝ) - 1) ^ 2 := by norm_num
    positivity
  have hdiff_ge : ∀ d : ℕ, 2 ≤ d →
      (1 / 2 : ℝ) - (d : ℝ)⁻¹ ≤
        |(sbmJointMeasure (params d)).real
            {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
          normalMixturePosProb (params d) (Q d)| := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_cast : ((params d).d : ℝ) = (d : ℝ) := by
      change ((max d 2 : ℕ) : ℝ) = (d : ℝ); rw [Nat.max_eq_left hd]
    have hmix_le : normalMixturePosProb (params d) (Q d) ≤ 1 / 2 := by
      rw [normalMixturePosProb_eq_sum_cdf (params d) (Q d) (hvar_pos d hd)]
      calc ∑ c, typeConfigQProb (params d) (Q d) c *
              cdf (gaussianReal 0 1)
                (configMean (params d) (Q d) c / configStd (params d) (Q d) c)
          ≤ ∑ c, typeConfigQProb (params d) (Q d) c * (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left ?_ (typeConfigQProb_nonneg (params d) (Q d) c)
            have hmean_neg : configMean (params d) (Q d) c ≤ 0 := by
              rw [configMean_def]
              refine Finset.sum_nonpos fun j _ ↦ ?_
              rw [hξ d j, hp_cfg d hd c j]
              have hp_nn : (0 : ℝ) ≤ ((d : ℝ) ^ 2)⁻¹ := by positivity
              nlinarith
            have hratio_le : configMean (params d) (Q d) c / configStd (params d) (Q d) c ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hmean_neg
                (configStd_pos_of_configVar_pos (hvar_pos d hd c)).le
            calc cdf (gaussianReal 0 1)
                    (configMean (params d) (Q d) c / configStd (params d) (Q d) c)
                ≤ cdf (gaussianReal 0 1) 0 := ProbabilityTheory.monotone_cdf _ hratio_le
              _ = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
        _ = 1 / 2 := by rw [← Finset.sum_mul, sum_typeConfigQProb, one_mul]
    have : IsProbabilityMeasure (sbmJointMeasure (params d)) :=
      isProbabilityMeasure_sbmJointMeasure (params d)
    have hge_le : (sbmJointMeasure (params d)).real
        {ω : SBMOmega (params d) | 1 ≤ networkPKParam (params d) (Q d) ω.2.2} ≤ (d : ℝ)⁻¹ := by
      have hsub : {ω : SBMOmega (params d) | 1 ≤ networkPKParam (params d) (Q d) ω.2.2} ⊆
          {ω : SBMOmega (params d) | ∃ i ∈ Q d, ∃ j, ω.2.2 i j = true} := by
        intro ω hge
        by_contra hno
        have hall0 : ∀ j : Fin (params d).d, groupEdgeInd (Q d) ω.2.2 j = 0 := fun j ↦
          (groupEdgeInd_eq_zero_iff (Q d) ω.2.2 j).mpr fun i hi ↦
            Bool.eq_false_iff.mpr fun htrue ↦ hno ⟨i, hi, j, htrue⟩
        have hpk0 : networkPKParam (params d) (Q d) ω.2.2 = 0 := by
          simp [networkPKParam_def, hall0]
        linarith [show (1 : ℝ) ≤ networkPKParam (params d) (Q d) ω.2.2 from hge]
      calc (sbmJointMeasure (params d)).real
              {ω : SBMOmega (params d) | 1 ≤ networkPKParam (params d) (Q d) ω.2.2}
          ≤ (sbmJointMeasure (params d)).real
              {ω : SBMOmega (params d) | ∃ i ∈ Q d, ∃ j, ω.2.2 i j = true} := measureReal_mono hsub
        _ ≤ ∑ i ∈ Q d, ∑ j : Fin (params d).d,
              (sbmJointMeasure (params d)).real {ω : SBMOmega (params d) | ω.2.2 i j = true} := by
            have hunion : {ω : SBMOmega (params d) | ∃ i ∈ Q d, ∃ j, ω.2.2 i j = true} =
                ⋃ i ∈ Q d, ⋃ j : Fin (params d).d,
                  {ω : SBMOmega (params d) | ω.2.2 i j = true} := by
              ext ω; simp
            rw [hunion]
            exact (measureReal_biUnion_finset_le (Q d) _).trans
              (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
        _ = (d : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
            have hedge : ∀ i j,
                (sbmJointMeasure (params d)).real {ω : SBMOmega (params d) | ω.2.2 i j = true} =
                  ((d : ℝ) ^ 2)⁻¹ := fun i j ↦ by
              rw [sbm_edge_prob]
              change ∑ _k : Fin 1, ∑ _l : Fin 1, (((max d 2 : ℕ) : ℝ) ^ 2)⁻¹ * 1 * 1 = _
              simp [Nat.max_eq_left hd]
            simp [hedge, Q, hd_cast]
        _ = (d : ℝ)⁻¹ := by field_simp [hd_pos.ne']
    have hprob_ge : 1 - (d : ℝ)⁻¹ ≤ (sbmJointMeasure (params d)).real
        {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} := by
      have hcompl : {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} =
          {ω : SBMOmega (params d) | 1 ≤ networkPKParam (params d) (Q d) ω.2.2}ᶜ := by
        ext ω; simp
      rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      linarith
    exact (by linarith : (1 / 2 : ℝ) - (d : ℝ)⁻¹ ≤
      (sbmJointMeasure (params d)).real
          {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
        normalMixturePosProb (params d) (Q d)).trans (le_abs_self _)
  refine ⟨params, Q, fun _ hd ↦ Nat.max_eq_left hd,
    fun _ ↦ ⟨Finset.singleton_nonempty _, Finset.card_singleton _⟩, ?_, ?_, hvar_pos, hdiff_ge, ?_⟩
  · intro d j; rw [hξ d j]; norm_num
  · intro d hd _ _
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    change 0 < (((max d 2 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      (((max d 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 * (d : ℝ) ^ (-(1 / 2 : ℝ))
    rw [Nat.max_eq_left hd, one_mul]
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hd_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  · intro htend
    obtain ⟨d, hd4, hlt⟩ :=
      ((eventually_ge_atTop 4).and ((tendsto_order.mp htend).2 (1 / 4) (by norm_num))).exists
    have hge := hdiff_ge d (by omega)
    have hinv : (d : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
      norm_num; exact_mod_cast hd4
    linarith

/-- Helper lower bound on `configVar` and upper bound on `∑ j, standardizedBernThirdMoment`
when `p_lo ≤ p(c_j) ≤ 1 / 2` and `D₁ ≤ |ξ_j - 1| ≤ D₂`. -/
private lemma configVar_and_thirdMoment_bounds (params : RiskParams) (Q : Finset (Fin params.q))
    {D₁ D₂ p_lo : ℝ} (hD₁ : 0 < D₁) (hp_lo : 0 < p_lo)
    (hξ_lo : ∀ j, D₁ ≤ |invObjectLoadRatio params j - 1|)
    (hξ_hi : ∀ j, |invObjectLoadRatio params j - 1| ≤ D₂)
    (hp_ge : ∀ c j, p_lo ≤ condGroupEdgeProb params Q c j)
    (hp_half : ∀ c j, condGroupEdgeProb params Q c j ≤ 1 / 2)
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    (1 / 2 : ℝ) * D₁ ^ 2 * p_lo * (params.d : ℝ) ≤ configVar params Q c ∧
    ∑ j : Fin params.d, standardizedBernThirdMoment params Q c j ≤
      (D₂ ^ 3 / D₁ ^ 2) / configStd params Q c := by
  have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁
    ((hξ_lo ⟨0, NeZero.pos params.d⟩).trans (hξ_hi ⟨0, NeZero.pos params.d⟩))
  have hvar_ge : (1 / 2 : ℝ) * D₁ ^ 2 * p_lo * (params.d : ℝ) ≤ configVar params Q c := by
    rw [configVar_def]
    calc (1 / 2 : ℝ) * D₁ ^ 2 * p_lo * (params.d : ℝ)
        = ∑ _j : Fin params.d, D₁ ^ 2 * p_lo * (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) ^ 2 *
            condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hξ2 : D₁ ^ 2 ≤ (invObjectLoadRatio params j - 1) ^ 2 := by
            rw [← sq_abs (invObjectLoadRatio params j - 1)]
            exact pow_le_pow_left₀ hD₁.le (hξ_lo j) 2
          exact mul_le_mul (mul_le_mul hξ2 (hp_ge c j) hp_lo.le (sq_nonneg _))
            (by linarith [hp_half c j]) (by norm_num)
            (mul_nonneg (sq_nonneg _) (condGroupEdgeProb_nonneg params Q c j))
  have hd_pos : (0 : ℝ) < params.d := Nat.cast_pos.mpr (NeZero.pos params.d)
  have hσ_pos : 0 < configStd params Q c := configStd_pos_of_configVar_pos
    (lt_of_lt_of_le (by positivity) hvar_ge)
  refine ⟨hvar_ge, ?_⟩
  simp_rw [standardizedBernThirdMoment_def]
  calc ∑ j : Fin params.d, (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
        (condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j) ^ 3 +
          (1 - condGroupEdgeProb params Q c j) * condGroupEdgeProb params Q c j ^ 3)
      ≤ ∑ j : Fin params.d, ((D₂ ^ 3 / D₁ ^ 2) / configStd params Q c ^ 3) *
          ((invObjectLoadRatio params j - 1) ^ 2 *
            condGroupEdgeProb params Q c j * (1 - condGroupEdgeProb params Q c j)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set pj := condGroupEdgeProb params Q c j
        have hp0 : 0 ≤ pj := condGroupEdgeProb_nonneg params Q c j
        have hp1 : pj ≤ 1 := condGroupEdgeProb_le_one params Q c j
        have hpoly : pj * (1 - pj) ^ 3 + (1 - pj) * pj ^ 3 ≤ pj * (1 - pj) := by
          have hfac : pj * (1 - pj) ^ 3 + (1 - pj) * pj ^ 3 =
              pj * (1 - pj) * (1 - 2 * pj * (1 - pj)) := by ring
          rw [hfac]; nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
        have hξ3 : |invObjectLoadRatio params j - 1| ^ 3 ≤
            (D₂ ^ 3 / D₁ ^ 2) * (invObjectLoadRatio params j - 1) ^ 2 := by
          have h1 : |invObjectLoadRatio params j - 1| ^ 3 ≤ D₂ ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (hξ_hi j) 3
          have h2 : D₁ ^ 2 ≤ (invObjectLoadRatio params j - 1) ^ 2 := by
            rw [← sq_abs (invObjectLoadRatio params j - 1)]
            exact pow_le_pow_left₀ hD₁.le (hξ_lo j) 2
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hD₁)]
          nlinarith [pow_pos hD₁ 2, pow_pos hD₂ 3]
        calc (|invObjectLoadRatio params j - 1| ^ 3 / configStd params Q c ^ 3) *
              (pj * (1 - pj) ^ 3 + (1 - pj) * pj ^ 3)
            ≤ (((D₂ ^ 3 / D₁ ^ 2) * (invObjectLoadRatio params j - 1) ^ 2) /
                configStd params Q c ^ 3) * (pj * (1 - pj)) :=
              mul_le_mul (div_le_div_of_nonneg_right hξ3 (pow_nonneg hσ_pos.le 3)) hpoly
                (add_nonneg (mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) 3))
                  (mul_nonneg (sub_nonneg.mpr hp1) (pow_nonneg hp0 3)))
                (by positivity)
          _ = ((D₂ ^ 3 / D₁ ^ 2) / configStd params Q c ^ 3) *
                ((invObjectLoadRatio params j - 1) ^ 2 * pj * (1 - pj)) := by ring
    _ = ((D₂ ^ 3 / D₁ ^ 2) / configStd params Q c ^ 3) * configVar params Q c := by
        rw [← Finset.mul_sum]; rfl
    _ = (D₂ ^ 3 / D₁ ^ 2) / configStd params Q c := by
        rw [← configStd_sq]; field_simp [hσ_pos.ne']

/-- **Corollary 3.2, Part 1 (``, `explain_phase_transition.tex`, lines 181–184)**:
under the stochastic block model with fixed nonempty group size `1 ≤ |Q(d)| ≤ Q_max`,
`b d^{-β} ≤ p_{kl}(d) ≤ B d^{-β}` (`0 < b ≤ B`, `β ∈ (0, 1)`), and
`0 < D₁ ≤ |ξ_j(d) - 1| ≤ D₂`, `lim_{d → ∞} |ℙ(P^Q < 1) - ℙ(N > 0)| = 0`. -/
theorem tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero
    (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q))
    (hd_eq : ∀ᶠ d : ℕ in atTop, (params d).d = d)
    {Q_max : ℕ} (hQ_ne : ∀ d, (Q d).Nonempty) (hQ_le : ∀ d, (Q d).card ≤ Q_max)
    {β b B D₁ D₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hb : 0 < b) (hB : b ≤ B) (hD₁ : 0 < D₁)
    (hp_lo : ∀ᶠ d : ℕ in atTop, ∀ k l, b * (d : ℝ) ^ (-β) ≤ (params d).p k l)
    (hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l, (params d).p k l ≤ B * (d : ℝ) ^ (-β))
    (hξ_lo : ∀ᶠ d : ℕ in atTop, ∀ j, D₁ ≤ |invObjectLoadRatio (params d) j - 1|)
    (hξ_hi : ∀ᶠ d : ℕ in atTop, ∀ j, |invObjectLoadRatio (params d) j - 1| ≤ D₂) :
    Tendsto (fun d : ℕ ↦
      |(sbmJointMeasure (params d)).real
          {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
        normalMixturePosProb (params d) (Q d)|) atTop (𝓝 0) := by
  have hB_pos : 0 < B := lt_of_lt_of_le hb hB
  have h_rpow_neg : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have h_half_ev : ∀ᶠ d : ℕ in atTop, (Q_max : ℝ) * B * (d : ℝ) ^ (-β) ≤ 1 / 2 := by
    have hlim : Tendsto (fun d : ℕ ↦ (Q_max : ℝ) * B * (d : ℝ) ^ (-β)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul h_rpow_neg)
    exact ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have h_rpow_half : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-((1 - β) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  let C_const : ℝ := (47 / 5 : ℝ) * (D₂ ^ 3 / D₁ ^ 2) / Real.sqrt ((1 / 2 : ℝ) * D₁ ^ 2 * b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul h_rpow_half :
      Tendsto (fun d : ℕ ↦ C_const * (d : ℝ) ^ (-((1 - β) / 2))) atTop (𝓝 0))
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1, hd_eq, hp_lo, hp_hi, hξ_lo, hξ_hi, h_half_ev] with
    d hd1 hdeq hplo hphi hξlo hξhi hhalf
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_lo_pos : 0 < b * (d : ℝ) ^ (-β) := mul_pos hb (rpow_pos_of_pos hd_pos _)
  obtain ⟨i₀, hi₀⟩ := hQ_ne d
  have hp_ge : ∀ c j, b * (d : ℝ) ^ (-β) ≤ condGroupEdgeProb (params d) (Q d) c j := fun c j ↦
    (hplo _ _).trans (le_condGroupEdgeProb_of_mem (params d) (Q d) c j ⟨i₀, hi₀⟩)
  have hp_half : ∀ c j, condGroupEdgeProb (params d) (Q d) c j ≤ 1 / 2 := fun c j ↦ by
    calc condGroupEdgeProb (params d) (Q d) c j
        ≤ ∑ i : Q d, (params d).p (c.1 i) (c.2 j) := condGroupEdgeProb_le_sum (params d) (Q d) c j
      _ ≤ ∑ _i : Q d, B * (d : ℝ) ^ (-β) := Finset.sum_le_sum fun _ _ ↦ hphi _ _
      _ = ((Q d).card : ℝ) * (B * (d : ℝ) ^ (-β)) := by simp
      _ ≤ (Q_max : ℝ) * B * (d : ℝ) ^ (-β) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ_le d))
            (mul_nonneg hB_pos.le (rpow_nonneg hd_pos.le _))
      _ ≤ 1 / 2 := hhalf
  have hvar_ge_all : ∀ c, ((1 / 2 : ℝ) * D₁ ^ 2 * b) * ((d : ℝ) ^ ((1 - β) / 2)) ^ 2 ≤
      configVar (params d) (Q d) c := fun c ↦ by
    have hbnd := (configVar_and_thirdMoment_bounds (params d) (Q d) hD₁ hp_lo_pos
      hξlo hξhi hp_ge hp_half c).1
    rw [show ((params d).d : ℝ) = (d : ℝ) by rw [hdeq]] at hbnd
    have hprod_eq : (1 / 2 : ℝ) * D₁ ^ 2 * (b * (d : ℝ) ^ (-β)) * (d : ℝ) =
        ((1 / 2 : ℝ) * D₁ ^ 2 * b) * ((d : ℝ) ^ ((1 - β) / 2)) ^ 2 := by
      rw [← rpow_natCast ((d : ℝ) ^ ((1 - β) / 2)) 2, ← rpow_mul hd_pos.le]
      rw [show ((1 - β) / 2) * (2 : ℕ) = -β + 1 by push_cast; ring, rpow_add hd_pos, rpow_one]
      ring
    rwa [hprod_eq] at hbnd
  have hvar_pos : ∀ c, 0 < configVar (params d) (Q d) c := fun c ↦
    lt_of_lt_of_le (by positivity) (hvar_ge_all c)
  have hσ_lb : ∀ c, Real.sqrt ((1 / 2 : ℝ) * D₁ ^ 2 * b) * (d : ℝ) ^ ((1 - β) / 2) ≤
      configStd (params d) (Q d) c := fun c ↦ by
    rw [← Real.sqrt_sq (rpow_nonneg hd_pos.le ((1 - β) / 2)), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (hvar_ge_all c)
  have hD₂_nonneg : 0 ≤ D₂ := (abs_nonneg _).trans (hξhi ⟨0, NeZero.pos _⟩)
  refine (abs_prob_networkPKParam_lt_one_sub_normalMixture_le (params d) (Q d) hvar_pos).trans ?_
  calc (47 / 5 : ℝ) * ∑ c, typeConfigQProb (params d) (Q d) c *
          ∑ j : Fin (params d).d, standardizedBernThirdMoment (params d) (Q d) c j
      ≤ (47 / 5 : ℝ) * ∑ c, typeConfigQProb (params d) (Q d) c *
          ((D₂ ^ 3 / D₁ ^ 2) /
            (Real.sqrt ((1 / 2 : ℝ) * D₁ ^ 2 * b) * (d : ℝ) ^ ((1 - β) / 2))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (typeConfigQProb_nonneg (params d) (Q d) c)
        exact (configVar_and_thirdMoment_bounds (params d) (Q d) hD₁ hp_lo_pos
          hξlo hξhi hp_ge hp_half c).2.trans
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) (rpow_pos_of_pos hd_pos _)) (hσ_lb c))
    _ = C_const * (d : ℝ) ^ (-((1 - β) / 2)) := by
        rw [← Finset.sum_mul, sum_typeConfigQProb, one_mul]
        dsimp only [C_const]
        rw [rpow_neg hd_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
        ring

/-- **Corollary 3.2, Part 2 (``, `explain_phase_transition.tex`, lines 187–202)**:
under only the upper bound `p_{kl} ≤ B d^{-β}` (`0 < B`, `β ∈ (0, 1)`) and uniform drift separation
`d^{β - 1} ∑_{j=1}^d (ξ_j - 1) p(c_j) → μ_lim d c ∈ (-∞, m) ∪ (M, ∞)` (`m < 0 < M`),
`lim_{d → ∞} |ℙ(P^Q < 1) - ℙ(μ(C^Q) > 0)| = 0`. No separate lower bound on `p_{kl}` is needed: the
uniform drift separation forces `p_{kl} ≥ b d^{-β}` for all sufficiently large `d`. -/
theorem tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero
    (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q))
    (hd_eq : ∀ᶠ d : ℕ in atTop, (params d).d = d)
    {Q_max : ℕ} (hQ_ne : ∀ d, (Q d).Nonempty) (hQ_le : ∀ d, (Q d).card ≤ Q_max)
    {β B D₁ D₂ m M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hB : 0 < B) (hD₁ : 0 < D₁) (hm : m < 0) (hM : 0 < M)
    (hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l, (params d).p k l ≤ B * (d : ℝ) ^ (-β))
    (hξ_lo : ∀ᶠ d : ℕ in atTop, ∀ j, D₁ ≤ |invObjectLoadRatio (params d) j - 1|)
    (hξ_hi : ∀ᶠ d : ℕ in atTop, ∀ j, |invObjectLoadRatio (params d) j - 1| ≤ D₂)
    (μ_lim : ∀ d, ((Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L)) → ℝ)
    (hμ_gap : ∀ d c, μ_lim d c < m ∨ M < μ_lim d c)
    (hμ_unif : Tendsto (fun d : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty fun c ↦
        |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c - μ_lim d c|) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦
      |(sbmJointMeasure (params d)).real
          {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
        (sbmJointMeasure (params d)).real
          {ω : SBMOmega (params d) | 0 < μ_lim d (typeConfigQ (Q d) ω)}|) atTop (𝓝 0) := by
  classical
  have hprob_mu : ∀ d,
      (sbmJointMeasure (params d)).real
        {ω : SBMOmega (params d) | 0 < μ_lim d (typeConfigQ (Q d) ω)} =
      ∑ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
        if 0 < μ_lim d c then typeConfigQProb (params d) (Q d) c else 0 := fun d ↦
    sbm_prob_typeConfigQ_pred (params d) (Q d) (fun c ↦ 0 < μ_lim d c)
  simp_rw [hprob_mu]
  have hQ_max_pos : 0 < Q_max := lt_of_lt_of_le (hQ_ne 0).card_pos (hQ_le 0)
  have hB_pos : 0 < B := hB
  let B_cfg : ℝ := (Q_max : ℝ) * B
  have hB_cfg_pos : 0 < B_cfg := mul_pos (Nat.cast_pos.mpr hQ_max_pos) hB_pos
  let δ : ℝ := min (M / 2) ((-m) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have h_unif_ev : ∀ᶠ d : ℕ in atTop,
      ∀ c, |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c - μ_lim d c| ≤ δ := by
    filter_upwards [(tendsto_order.mp hμ_unif).2 δ hδ_pos] with d hd c
    exact (Finset.le_sup' _ (Finset.mem_univ c)).trans hd.le
  let K_scale : ℝ := δ / (D₂ * Real.sqrt B_cfg)
  have hD₂_pos : 0 < D₂ := by
    obtain ⟨d₀, hd₀_lo, hd₀_hi⟩ := Eventually.exists (hξ_lo.and hξ_hi)
    exact lt_of_lt_of_le hD₁ ((hd₀_lo ⟨0, NeZero.pos _⟩).trans (hd₀_hi ⟨0, NeZero.pos _⟩))
  let b : ℝ := δ / (D₂ * (Q_max : ℝ))
  have hb : 0 < b := div_pos hδ_pos (mul_pos hD₂_pos (Nat.cast_pos.mpr hQ_max_pos))
  have hp_lo : ∀ᶠ d : ℕ in atTop, ∀ k l, b * (d : ℝ) ^ (-β) ≤ (params d).p k l := by
    filter_upwards [eventually_ge_atTop 1, hd_eq, hξ_hi, h_unif_ev] with d hd1 hdeq hξhi hunif k l
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_cast : ((params d).d : ℝ) = (d : ℝ) := by rw [hdeq]
    let c_kl : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L) :=
      (fun _ ↦ k, fun _ ↦ l)
    have habs_ge : δ ≤ |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c_kl| := by
      have habs_unif := abs_le.mp (hunif c_kl)
      rcases hμ_gap d c_kl with hneg | hpos
      · have hle : (d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c_kl ≤ -δ := by
          linarith [min_le_right (M / 2) ((-m) / 2)]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hge : δ ≤ (d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c_kl := by
          linarith [min_le_left (M / 2) ((-m) / 2)]
        rw [abs_of_nonneg (by linarith)]; exact hge
    have habs_le : |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c_kl| ≤
        (d : ℝ) ^ β * (D₂ * (Q_max : ℝ)) * (params d).p k l := by
      rw [abs_mul, abs_of_pos (rpow_pos_of_pos hd_pos (β - 1)), configMean_def]
      calc (d : ℝ) ^ (β - 1) *
            |∑ j : Fin (params d).d,
              (invObjectLoadRatio (params d) j - 1) * condGroupEdgeProb (params d) (Q d) c_kl j|
          ≤ (d : ℝ) ^ (β - 1) *
              ∑ j : Fin (params d).d,
                |(invObjectLoadRatio (params d) j - 1) *
                  condGroupEdgeProb (params d) (Q d) c_kl j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (rpow_nonneg hd_pos.le _)
        _ ≤ (d : ℝ) ^ (β - 1) *
              ∑ _j : Fin (params d).d, D₂ * ((Q_max : ℝ) * (params d).p k l) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (rpow_nonneg hd_pos.le _)
            rw [abs_mul, abs_of_nonneg (condGroupEdgeProb_nonneg (params d) (Q d) c_kl j)]
            have hpc : condGroupEdgeProb (params d) (Q d) c_kl j ≤
                (Q_max : ℝ) * (params d).p k l := by
              calc condGroupEdgeProb (params d) (Q d) c_kl j
                  ≤ ∑ _i : Q d, (params d).p k l :=
                    condGroupEdgeProb_le_sum (params d) (Q d) c_kl j
                _ = ((Q d).card : ℝ) * (params d).p k l := by simp
                _ ≤ (Q_max : ℝ) * (params d).p k l :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ_le d))
                      ((params d).hp_nonneg k l)
            exact mul_le_mul (hξhi j) hpc (condGroupEdgeProb_nonneg _ _ _ _) hD₂_pos.le
        _ = (d : ℝ) ^ (β - 1) * (d : ℝ) * (D₂ * (Q_max : ℝ) * (params d).p k l) := by
            simp [hd_cast]; ring
        _ = (d : ℝ) ^ β * (D₂ * (Q_max : ℝ)) * (params d).p k l := by
            have hrp : (d : ℝ) ^ (β - 1) * (d : ℝ) = (d : ℝ) ^ β := by
              rw [sub_eq_add_neg, rpow_add hd_pos, rpow_neg_one, mul_assoc,
                inv_mul_cancel₀ hd_pos.ne', mul_one]
            rw [hrp]; ring
    have hpow : (d : ℝ) ^ (-β) * (d : ℝ) ^ β = 1 := by
      rw [← rpow_add hd_pos, neg_add_cancel, rpow_zero]
    have hcomb : δ ≤ (d : ℝ) ^ β * (D₂ * (Q_max : ℝ)) * (params d).p k l :=
      habs_ge.trans habs_le
    dsimp only [b]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hD₂_pos (Nat.cast_pos.mpr hQ_max_pos))]
    have := mul_le_mul_of_nonneg_left hcomb (rpow_nonneg hd_pos.le (-β))
    calc δ * (d : ℝ) ^ (-β) = (d : ℝ) ^ (-β) * δ := mul_comm _ _
      _ ≤ (d : ℝ) ^ (-β) * ((d : ℝ) ^ β * (D₂ * (Q_max : ℝ)) * (params d).p k l) := this
      _ = ((d : ℝ) ^ (-β) * (d : ℝ) ^ β) * ((params d).p k l * (D₂ * (Q_max : ℝ))) := by ring
      _ = (params d).p k l * (D₂ * (Q_max : ℝ)) := by rw [hpow, one_mul]
  have hbB : b ≤ B := by
    obtain ⟨d, hd1, hlo, hhi⟩ := ((eventually_ge_atTop 1).and (hp_lo.and hp_hi)).exists
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < (d : ℝ) ^ (-β) := rpow_pos_of_pos hd_pos (-β)
    have h1 := hlo ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩
    have h2 := hhi ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩
    exact le_of_mul_le_mul_right (h1.trans h2) hpow_pos
  have hpart1 := tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero
    params Q hd_eq hQ_ne hQ_le hβ0 hβ1 hb hbB hD₁ hp_lo hp_hi hξ_lo hξ_hi
  have hK_pos : 0 < K_scale := div_pos hδ_pos (mul_pos hD₂_pos (Real.sqrt_pos.mpr hB_cfg_pos))
  have h_scale_top : Tendsto (fun d : ℕ ↦ K_scale * (d : ℝ) ^ ((1 - β) / 2)) atTop atTop :=
    Tendsto.const_mul_atTop hK_pos
      ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  let errMix : ℕ → ℝ := fun d ↦
    max (1 - cdf (gaussianReal 0 1) (K_scale * (d : ℝ) ^ ((1 - β) / 2)))
      (cdf (gaussianReal 0 1) (-(K_scale * (d : ℝ) ^ ((1 - β) / 2))))
  have herrMix_lim : Tendsto errMix atTop (𝓝 0) := by
    have htop : Tendsto (fun d : ℕ ↦
        1 - cdf (gaussianReal 0 1) (K_scale * (d : ℝ) ^ ((1 - β) / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).comp h_scale_top)
    have hbot : Tendsto (fun d : ℕ ↦
        cdf (gaussianReal 0 1) (-(K_scale * (d : ℝ) ^ ((1 - β) / 2)))) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)).comp
        (tendsto_neg_atTop_atBot.comp h_scale_top)
    simpa [errMix] using htop.max hbot
  have h_half_ev : ∀ᶠ d : ℕ in atTop, B_cfg * (d : ℝ) ^ (-β) ≤ 1 / 2 := by
    have hlim : Tendsto (fun d : ℕ ↦ B_cfg * (d : ℝ) ^ (-β)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop)
    exact ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hpart2 : Tendsto (fun d : ℕ ↦
      |normalMixturePosProb (params d) (Q d) -
        ∑ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
          if 0 < μ_lim d c then typeConfigQProb (params d) (Q d) c else 0|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herrMix_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1, hd_eq, hp_lo, hp_hi, hξ_lo, hξ_hi,
      h_unif_ev, h_half_ev] with d hd1 hdeq hplo hphi hξlo hξhi hunif hhalf
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_cast : ((params d).d : ℝ) = (d : ℝ) := by rw [hdeq]
    obtain ⟨i₀, hi₀⟩ := hQ_ne d
    have hp_lo_pos : 0 < b * (d : ℝ) ^ (-β) := mul_pos hb (rpow_pos_of_pos hd_pos _)
    have hp_ge : ∀ c j, b * (d : ℝ) ^ (-β) ≤ condGroupEdgeProb (params d) (Q d) c j := fun c j ↦
      (hplo _ _).trans (le_condGroupEdgeProb_of_mem (params d) (Q d) c j ⟨i₀, hi₀⟩)
    have hp_le_B : ∀ c j, condGroupEdgeProb (params d) (Q d) c j ≤ B_cfg * (d : ℝ) ^ (-β) :=
      fun c j ↦ by
        calc condGroupEdgeProb (params d) (Q d) c j
            ≤ ∑ i : Q d, (params d).p (c.1 i) (c.2 j) :=
              condGroupEdgeProb_le_sum (params d) (Q d) c j
          _ ≤ ∑ _i : Q d, B * (d : ℝ) ^ (-β) := Finset.sum_le_sum fun _ _ ↦ hphi _ _
          _ = ((Q d).card : ℝ) * (B * (d : ℝ) ^ (-β)) := by simp
          _ ≤ B_cfg * (d : ℝ) ^ (-β) := by
              dsimp only [B_cfg]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ_le d))
                (mul_nonneg hB_pos.le (rpow_nonneg hd_pos.le _))
    have hvar_pos : ∀ c, 0 < configVar (params d) (Q d) c := fun c ↦ by
      rw [configVar_def]
      refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, NeZero.pos _⟩, Finset.mem_univ _⟩
      have hξ2 : 0 < (invObjectLoadRatio (params d) j - 1) ^ 2 := by
        rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le hD₁ (hξlo j))
      have hpj_pos : 0 < condGroupEdgeProb (params d) (Q d) c j :=
        lt_of_lt_of_le hp_lo_pos (hp_ge c j)
      have h1p : 0 < 1 - condGroupEdgeProb (params d) (Q d) c j := by linarith [hp_le_B c j]
      positivity
    have hσ_pos : ∀ c, 0 < configStd (params d) (Q d) c := fun c ↦
      configStd_pos_of_configVar_pos (hvar_pos c)
    have hσ_le : ∀ c, configStd (params d) (Q d) c ≤
        D₂ * Real.sqrt B_cfg * (d : ℝ) ^ ((1 - β) / 2) := fun c ↦ by
      have hvar_le : configVar (params d) (Q d) c ≤
          (D₂ * Real.sqrt B_cfg * (d : ℝ) ^ ((1 - β) / 2)) ^ 2 := by
        rw [configVar_def]
        calc ∑ j : Fin (params d).d, (invObjectLoadRatio (params d) j - 1) ^ 2 *
              condGroupEdgeProb (params d) (Q d) c j * (1 - condGroupEdgeProb (params d) (Q d) c j)
            ≤ ∑ _j : Fin (params d).d, D₂ ^ 2 * (B_cfg * (d : ℝ) ^ (-β)) * 1 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hξ2 : (invObjectLoadRatio (params d) j - 1) ^ 2 ≤ D₂ ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξhi j) 2
              exact mul_le_mul (mul_le_mul hξ2 (hp_le_B c j)
                (condGroupEdgeProb_nonneg (params d) (Q d) c j) (sq_nonneg D₂))
                (sub_le_self 1 (condGroupEdgeProb_nonneg (params d) (Q d) c j))
                (sub_nonneg.mpr (condGroupEdgeProb_le_one (params d) (Q d) c j)) (by positivity)
          _ = ((params d).d : ℝ) * (D₂ ^ 2 * (B_cfg * (d : ℝ) ^ (-β))) := by simp
          _ = (D₂ * Real.sqrt B_cfg * (d : ℝ) ^ ((1 - β) / 2)) ^ 2 := by
              rw [hd_cast, mul_pow, mul_pow, Real.sq_sqrt hB_cfg_pos.le,
                ← rpow_natCast ((d : ℝ) ^ ((1 - β) / 2)) 2, ← rpow_mul hd_pos.le,
                show ((1 - β) / 2) * (2 : ℕ) = 1 - β by push_cast; ring,
                sub_eq_add_neg, rpow_add hd_pos, rpow_one]; ring
      exact (Real.sqrt_le_sqrt hvar_le).trans_eq (Real.sqrt_sq (by positivity))
    have hpow_inv : (d : ℝ) ^ (1 - β) * (d : ℝ) ^ (β - 1) = 1 := by
      rw [← rpow_add hd_pos, show (1 - β) + (β - 1) = 0 by ring, rpow_zero]
    have hscale_div :
        (δ * (d : ℝ) ^ (1 - β)) / (D₂ * Real.sqrt B_cfg * (d : ℝ) ^ ((1 - β) / 2)) =
          K_scale * (d : ℝ) ^ ((1 - β) / 2) := by
      dsimp only [K_scale]
      rw [show (d : ℝ) ^ (1 - β) = (d : ℝ) ^ ((1 - β) / 2) * (d : ℝ) ^ ((1 - β) / 2) by
        rw [← rpow_add hd_pos]; congr 1; ring]
      have hnz : (d : ℝ) ^ ((1 - β) / 2) ≠ 0 := (rpow_pos_of_pos hd_pos _).ne'
      field_simp [hD₂_pos.ne', (Real.sqrt_pos.mpr hB_cfg_pos).ne', hnz]
    have hcfg_err : ∀ c,
        |cdf (gaussianReal 0 1) (configMean (params d) (Q d) c / configStd (params d) (Q d) c) -
          (if 0 < μ_lim d c then (1 : ℝ) else 0)| ≤ errMix d := by
      intro c
      have habs_mean := abs_le.mp (hunif c)
      have hdiv_ge : K_scale * (d : ℝ) ^ ((1 - β) / 2) ≤
          (δ * (d : ℝ) ^ (1 - β)) / configStd (params d) (Q d) c :=
        hscale_div.symm.trans_le
          (div_le_div_of_nonneg_left (by positivity) (hσ_pos c) (hσ_le c))
      by_cases hpos : 0 < μ_lim d c
      · simp only [hpos, ↓reduceIte]
        have hM_lt : M < μ_lim d c := (hμ_gap d c).resolve_left (by linarith)
        have hscaled : δ ≤ (d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c := by
          linarith [min_le_left (M / 2) ((-m) / 2)]
        have hmean_ge : δ * (d : ℝ) ^ (1 - β) ≤ configMean (params d) (Q d) c := by
          have := mul_le_mul_of_nonneg_right hscaled (rpow_nonneg hd_pos.le (1 - β))
          calc δ * (d : ℝ) ^ (1 - β) ≤ _ := this
            _ = configMean (params d) (Q d) c * ((d : ℝ) ^ (1 - β) * (d : ℝ) ^ (β - 1)) := by ring
            _ = configMean (params d) (Q d) c := by rw [hpow_inv, mul_one]
        have hratio_ge := hdiv_ge.trans (div_le_div_of_nonneg_right hmean_ge (hσ_pos c).le)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _))]
        exact (sub_le_sub_left (ProbabilityTheory.monotone_cdf _ hratio_ge) 1).trans
          (le_max_left _ _)
      · simp only [hpos, ↓reduceIte]
        have hm_gt : μ_lim d c < m := (hμ_gap d c).resolve_right (by linarith)
        have hscaled : (d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c ≤ -δ := by
          linarith [min_le_right (M / 2) ((-m) / 2)]
        have hmean_le : configMean (params d) (Q d) c ≤ -(δ * (d : ℝ) ^ (1 - β)) := by
          have := mul_le_mul_of_nonneg_right hscaled (rpow_nonneg hd_pos.le (1 - β))
          calc configMean (params d) (Q d) c
              = configMean (params d) (Q d) c * ((d : ℝ) ^ (1 - β) * (d : ℝ) ^ (β - 1)) := by
                rw [hpow_inv, mul_one]
            _ = ((d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c) * (d : ℝ) ^ (1 - β) := by ring
            _ ≤ (-δ) * (d : ℝ) ^ (1 - β) := this
            _ = -(δ * (d : ℝ) ^ (1 - β)) := by ring
        have hratio_le : configMean (params d) (Q d) c / configStd (params d) (Q d) c ≤
            -(K_scale * (d : ℝ) ^ ((1 - β) / 2)) :=
          ((div_le_div_of_nonneg_right hmean_le (hσ_pos c).le).trans_eq (neg_div _ _)).trans
            (neg_le_neg hdiv_ge)
        rw [sub_zero, abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)]
        exact (ProbabilityTheory.monotone_cdf _ hratio_le).trans (le_max_right _ _)
    rw [normalMixturePosProb_eq_sum_cdf (params d) (Q d) hvar_pos, ← Finset.sum_sub_distrib]
    calc |∑ c, (typeConfigQProb (params d) (Q d) c *
            cdf (gaussianReal 0 1) (configMean (params d) (Q d) c / configStd (params d) (Q d) c) -
          if 0 < μ_lim d c then typeConfigQProb (params d) (Q d) c else 0)|
        ≤ ∑ c, |typeConfigQProb (params d) (Q d) c *
            cdf (gaussianReal 0 1) (configMean (params d) (Q d) c / configStd (params d) (Q d) c) -
          if 0 < μ_lim d c then typeConfigQProb (params d) (Q d) c else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, typeConfigQProb (params d) (Q d) c * errMix d := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hite : (if 0 < μ_lim d c then typeConfigQProb (params d) (Q d) c else 0) =
              typeConfigQProb (params d) (Q d) c * (if 0 < μ_lim d c then (1 : ℝ) else 0) := by
            split_ifs <;> ring
          rw [hite, ← mul_sub, abs_mul, abs_of_nonneg (typeConfigQProb_nonneg (params d) (Q d) c)]
          exact mul_le_mul_of_nonneg_left (hcfg_err c) (typeConfigQProb_nonneg (params d) (Q d) c)
      _ = errMix d := by rw [← Finset.sum_mul, sum_typeConfigQProb, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hpart1.add hpart2) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ abs_sub_le _ _ _)

end Corollary32

/-! ### 3. Example 3.3: Bipartite Bernoulli Network, Table 1, and Figure 1 Thresholds -/

section Example33

private lemma one_sub_one_sub_pow_eq_mul_sum (p : ℝ) (k : ℕ) :
    1 - (1 - p) ^ k = p * ∑ i ∈ Finset.range k, (1 - p) ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- **Example 3.3 (`Bernoulli_example.tex`, lines 1–21)**: in a bipartite Bernoulli network
(`K = 1, L = 1`) with constant group size `|Q(d)| = q_card ≥ 1`, edge probability `p(d) =
p_{0,0}(d)` satisfying `p(d) d^β → A > 0` (`β ∈ (0, 1)`), `0 < D₁ ≤ |ξ_j(d) - 1| ≤ D₂`, and
`(1 / d) ∑_{j=1}^d (ξ_j(d) - 1) → E ≠ 0`, `ℙ(P^Q < 1) → 1` if `E > 0` and `ℙ(P^Q < 1) → 0`
if `E < 0`. -/
theorem bipartite_bernoulli_phase_transition
    (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q))
    (hd_eq : ∀ᶠ d : ℕ in atTop, (params d).d = d)
    (hK1 : ∀ d, (params d).K = 1) (hL1 : ∀ d, (params d).L = 1)
    {q_card : ℕ} (hq_pos : 1 ≤ q_card) (hQ_card : ∀ d, (Q d).card = q_card)
    {β A D₁ D₂ E : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hD₁ : 0 < D₁)
    (hE_ne : E ≠ 0)
    (hp_lim : Tendsto (fun d : ℕ ↦
      (params d).p ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ * (d : ℝ) ^ β) atTop (𝓝 A))
    (hξ_lo : ∀ᶠ d : ℕ in atTop, ∀ j, D₁ ≤ |invObjectLoadRatio (params d) j - 1|)
    (hξ_hi : ∀ᶠ d : ℕ in atTop, ∀ j, |invObjectLoadRatio (params d) j - 1| ≤ D₂)
    (hξ_mean : Tendsto (fun d : ℕ ↦
      (d : ℝ)⁻¹ * ∑ j : Fin (params d).d, (invObjectLoadRatio (params d) j - 1))
      atTop (𝓝 E)) :
    Tendsto (fun d : ℕ ↦
      (sbmJointMeasure (params d)).real
        {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1})
      atTop (𝓝 (if 0 < E then 1 else 0)) := by
  let p_edge : ℕ → ℝ := fun d ↦ (params d).p ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩
  have hp_eq : ∀ d k l, (params d).p k l = p_edge d := fun d k l ↦ by
    have hk : k = ⟨0, NeZero.pos _⟩ := Fin.ext (by have := k.isLt; have := hK1 d; dsimp; omega)
    have hl : l = ⟨0, NeZero.pos _⟩ := Fin.ext (by have := l.isLt; have := hL1 d; dsimp; omega)
    rw [hk, hl]
  have hQ_ne : ∀ d, (Q d).Nonempty := fun d ↦ Finset.card_pos.mp (by rw [hQ_card d]; omega)
  have hQ_le : ∀ d, (Q d).card ≤ q_card := fun d ↦ (hQ_card d).le
  have hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l, (params d).p k l ≤ (2 * A) * (d : ℝ) ^ (-β) := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hp_lim).2 (2 * A) (by linarith)]
      with d hd1 hd k l
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [hp_eq d k l, rpow_neg hd_pos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (rpow_pos_of_pos hd_pos β)).mpr hd.le
  have hp_zero : Tendsto p_edge atTop (𝓝 0) := by
    have hmul : Tendsto (fun d : ℕ ↦ (p_edge d * (d : ℝ) ^ β) * (d : ℝ) ^ (-β))
        atTop (𝓝 (A * 0)) :=
      hp_lim.mul ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [mul_assoc, ← rpow_add hd_pos, add_neg_cancel, rpow_zero, mul_one]
  have hgeom_lim : Tendsto (fun d : ℕ ↦ ∑ i ∈ Finset.range q_card, (1 - p_edge d) ^ i)
      atTop (𝓝 (q_card : ℝ)) := by
    have haux : ∀ k : ℕ, Tendsto (fun d : ℕ ↦ ∑ i ∈ Finset.range k, (1 - p_edge d) ^ i)
        atTop (𝓝 (k : ℝ)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          simp only [Finset.sum_range_succ, Nat.cast_succ]
          exact ih.add (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).pow k)
    exact haux q_card
  have hpc_lim : Tendsto (fun d : ℕ ↦ (1 - (1 - p_edge d) ^ q_card) * (d : ℝ) ^ β)
      atTop (𝓝 (A * (q_card : ℝ))) := by
    have heq : (fun d : ℕ ↦ (1 - (1 - p_edge d) ^ q_card) * (d : ℝ) ^ β) =
        fun d : ℕ ↦ (p_edge d * (d : ℝ) ^ β) * ∑ i ∈ Finset.range q_card, (1 - p_edge d) ^ i := by
      ext d; rw [one_sub_one_sub_pow_eq_mul_sum]; ring
    rw [heq]; exact hp_lim.mul hgeom_lim
  let μ0 : ℝ := A * (q_card : ℝ) * E
  have hμ0_ne : μ0 ≠ 0 := mul_ne_zero (mul_ne_zero hA.ne' (by positivity)) hE_ne
  let m : ℝ := -(|μ0| / 2)
  let M : ℝ := |μ0| / 2
  have hm : m < 0 := by dsimp only [m]; have := abs_pos.mpr hμ0_ne; linarith
  have hM : 0 < M := by dsimp only [M]; have := abs_pos.mpr hμ0_ne; linarith
  have hμ_gap : ∀ d (c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L)),
      μ0 < m ∨ M < μ0 := fun _ _ ↦ by
    rcases lt_or_gt_of_ne hμ0_ne with hneg | hpos
    · left; dsimp only [m]; rw [abs_of_neg hneg]; linarith
    · right; dsimp only [M]; rw [abs_of_pos hpos]; linarith
  have hpc_eq : ∀ d (c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L))
      (j : Fin (params d).d),
      condGroupEdgeProb (params d) (Q d) c j = 1 - (1 - p_edge d) ^ q_card := fun d c j ↦ by
    rw [condGroupEdgeProb_def]; simp [hp_eq, hQ_card d]
  have hμ_unif : Tendsto (fun d : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty fun c ↦
        |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c - μ0|) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun d : ℕ ↦
        |((1 - (1 - p_edge d) ^ q_card) * (d : ℝ) ^ β) *
          ((d : ℝ)⁻¹ * ∑ j : Fin (params d).d, (invObjectLoadRatio (params d) j - 1)) - μ0|)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hpc_lim.mul hξ_mean))
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hconst : ∀ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
        |(d : ℝ) ^ (β - 1) * configMean (params d) (Q d) c - μ0| =
        |((1 - (1 - p_edge d) ^ q_card) * (d : ℝ) ^ β) *
          ((d : ℝ)⁻¹ * ∑ j : Fin (params d).d, (invObjectLoadRatio (params d) j - 1)) - μ0| := by
      intro c
      congr 2
      rw [configMean_def]
      simp_rw [hpc_eq d c, ← Finset.sum_mul]
      rw [show (d : ℝ) ^ (β - 1) = (d : ℝ) ^ β * (d : ℝ)⁻¹ by
        rw [sub_eq_add_neg, rpow_add hd_pos, rpow_neg_one]]
      ring
    simp_rw [hconst]
    exact (Finset.sup'_const Finset.univ_nonempty _).symm
  have hcor := tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero
    params Q hd_eq hQ_ne hQ_le hβ0 hβ1 (by positivity) hD₁ hm hM
    hp_hi hξ_lo hξ_hi (fun _ _ ↦ μ0) hμ_gap hμ_unif
  have htarget_eq : ∀ d,
      (sbmJointMeasure (params d)).real {ω : SBMOmega (params d) | 0 < μ0} =
      if 0 < E then 1 else 0 := fun d ↦ by
    have hpos_iff : 0 < μ0 ↔ 0 < E := mul_pos_iff_of_pos_left (mul_pos hA (by positivity))
    by_cases hE : 0 < E
    · simp [hE, hpos_iff.mpr hE]
    · simp [hE, show ¬(0 < μ0) from fun h ↦ hE (hpos_iff.mp h)]
  simp_rw [htarget_eq] at hcor
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hcor)

private lemma bernoulli_binary_threshold_aux (params : RiskParams) {m : ℕ} (hm : 0 < m)
    (hd : params.d = 2 * m) (hlam : params.lam = 1) (hmu : ∀ j, params.mu j = 1)
    (hc : ∀ j, params.c j = 95 / 100 ∨ params.c j = 105 / 100)
    [DecidablePred fun j : Fin params.d ↦ params.c j = 95 / 100] :
    let ns : ℕ := (Finset.univ.filter fun j : Fin params.d ↦ params.c j = 95 / 100).card
    ((1 / ((2 * m : ℕ) : ℝ)) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      ((m : ℝ) - (ns : ℝ)) / ((20 * m : ℕ) : ℝ)) ∧
    (0 < (1 / ((2 * m : ℕ) : ℝ)) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) ↔
      ns < m) ∧
    ((1 / ((2 * m : ℕ) : ℝ)) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) < 0 ↔
      m < ns) := by
  intro ns
  have hsplit : ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      (∑ _j ∈ Finset.univ.filter (fun j : Fin params.d ↦ params.c j = 95 / 100),
        (-(5 / 100 : ℝ))) +
      (∑ _j ∈ Finset.univ.filter (fun j : Fin params.d ↦ ¬params.c j = 95 / 100),
        (5 / 100 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin params.d ↦ params.c j = 95 / 100)]
    refine congr_arg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [invObjectLoadRatio_def, (Finset.mem_filter.mp hj).2, hlam, hmu j]; norm_num
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [invObjectLoadRatio_def, (hc j).resolve_left (Finset.mem_filter.mp hj).2, hlam, hmu j]
      norm_num
  have hns_le : ns ≤ params.d := by
    simpa [ns] using Finset.card_filter_le (Finset.univ : Finset (Fin params.d))
      (fun j ↦ params.c j = 95 / 100)
  have hcard2 :
      (Finset.univ.filter (fun j : Fin params.d ↦ ¬params.c j = 95 / 100)).card =
        params.d - ns := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin params.d))) (p := fun j ↦ params.c j = 95 / 100)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    dsimp only [ns]; omega
  have hsum : ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      ((2 * m : ℝ) - 2 * (ns : ℝ)) * (5 / 100 : ℝ) := by
    rw [hsplit, Finset.sum_const, Finset.sum_const, hcard2, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub hns_le, show (params.d : ℝ) = 2 * m by exact_mod_cast hd]
    dsimp only [ns]; ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hval : (1 / ((2 * m : ℕ) : ℝ)) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      ((m : ℝ) - (ns : ℝ)) / ((20 * m : ℕ) : ℝ) := by
    rw [hsum]; push_cast; field_simp [hm_pos.ne']; ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < ((20 * m : ℕ) : ℝ)), sub_pos,
      Nat.cast_lt]
  · rw [hval, div_lt_iff₀ (by positivity : (0 : ℝ) < ((20 * m : ℕ) : ℝ)), zero_mul, sub_lt_zero,
      Nat.cast_lt]

/-- **Table 1 threshold in Example 3.3 (`Bernoulli_example.tex`, lines 22–30)**:
for a `RiskParams` instance with `d = 100,000`, `λ = 1`, `μ_j = 1`, and `c_j ∈ {0.95, 1.05}`,
letting `ns` be the number of objects with `c_j = 0.95`,
`(1 / 100,000) ∑_{j=1}^d (ξ_j - 1) = (50,000 - ns) / 1,000,000`, which is strictly positive iff
`ns < 50,000` and strictly negative iff `ns > 50,000`. -/
theorem bernoulli_table_one_threshold (params : RiskParams) (hd : params.d = 100000)
    (hlam : params.lam = 1) (hmu : ∀ j, params.mu j = 1)
    (hc : ∀ j, params.c j = 95 / 100 ∨ params.c j = 105 / 100)
    [DecidablePred fun j : Fin params.d ↦ params.c j = 95 / 100] :
    let ns : ℕ := (Finset.univ.filter fun j : Fin params.d ↦ params.c j = 95 / 100).card
    ((1 / 100000 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      ((50000 : ℝ) - (ns : ℝ)) / 1000000) ∧
    (0 < (1 / 100000 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) ↔
      ns < 50000) ∧
    ((1 / 100000 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) < 0 ↔
      50000 < ns) := by
  simpa only [show ((2 * 50000 : ℕ) : ℝ) = 100000 by norm_num,
    show ((20 * 50000 : ℕ) : ℝ) = 1000000 by norm_num, Nat.cast_ofNat] using
    bernoulli_binary_threshold_aux params (m := 50000) (by norm_num) hd hlam hmu hc

/-- **Figure 1 threshold in Example 3.3 (`Bernoulli_example.tex`, line 52)**:
for a `RiskParams` instance with `d = 10`, `λ = 1`, `μ_j = 1`, and `c_j ∈ {0.95, 1.05}`,
letting `ns` be the number of objects with `c_j = 0.95`,
`(1 / 10) ∑_{j=1}^d (ξ_j - 1) = (5 - ns) / 100`, which is strictly positive iff `ns < 5` and
strictly negative iff `ns > 5`. -/
theorem bernoulli_figure_one_threshold (params : RiskParams) (hd : params.d = 10)
    (hlam : params.lam = 1) (hmu : ∀ j, params.mu j = 1)
    (hc : ∀ j, params.c j = 95 / 100 ∨ params.c j = 105 / 100)
    [DecidablePred fun j : Fin params.d ↦ params.c j = 95 / 100] :
    let ns : ℕ := (Finset.univ.filter fun j : Fin params.d ↦ params.c j = 95 / 100).card
    ((1 / 10 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) =
      ((5 : ℝ) - (ns : ℝ)) / 100) ∧
    (0 < (1 / 10 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) ↔
      ns < 5) ∧
    ((1 / 10 : ℝ) * ∑ j : Fin params.d, (invObjectLoadRatio params j - 1) < 0 ↔
      5 < ns) := by
  simpa only [show ((2 * 5 : ℕ) : ℝ) = 10 by norm_num,
    show ((20 * 5 : ℕ) : ℝ) = 100 by norm_num, Nat.cast_ofNat] using
    bernoulli_binary_threshold_aux params (m := 5) (by norm_num) hd hlam hmu hc

end Example33

end Papers.arxiv_2104_05041
