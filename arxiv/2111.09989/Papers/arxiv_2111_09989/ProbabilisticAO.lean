module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.ProbabilisticCons
public import Papers.arxiv_2111_09989.UpperBound

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Optimal Probabilistic Sampling Rules (Sections 5.4–5.6 and Appendix D)

This module formalizes Sections 5.4, 5.5, and 5.6 and Appendix D of Tsopelakos and Fellouris,
"Sequential anomaly detection with sampling constraints" (`arXiv:2111.09989v2`), under standard
Lean axioms:

- **Section 5.4 & Appendix D (`Theorem 5.3`, `Corollary 5.1`, `Proposition 5.1`)**:
  - `isExpConsistent_of_cStarSharp_le`: exponential consistency of any probabilistic sampling rule
    whose marginals dominate `cStarSharp`.
  - `isExpDecaying_sampleFreq_lt_of_isProbabilisticRule`: exponential decay of `P_A(π_i^R(n) < ρ)`
    for any `ρ < c_i^R(A)` under an exponentially consistent probabilistic rule.
  - `isAsymptoticallyOptimal_of_cStarSharp_le`, `theorem_5_3_sharp`, `theorem_5_3_paper`:
    Theorem 5.3.
  - `corollary_5_1_sharp`, `corollary_5_1_paper`: Corollary 5.1.
  - `optBernoulliRule`, `optimalExpectedTimeENNReal_lt_top_eventually`,
    `theorem_5_1_sharp_unconditional`, `optimalExpectedTime_asympEq_sharp`,
    `optimalExpectedTime_asympEq_paper`: unconditional eventual finiteness and first-order
    asymptotic equivalence for `𝒥_A(α, β, K)` on every `AnomalySpace`.
  - `proposition_5_1_sharp`, `proposition_5_1_paper`: Proposition 5.1
    characterizing when `c_i^R(A) = c_i^*(A)` is forced.
- **Section 5.5 (`\eqref{Q_equiv}`, `Corollary 5.2`, `Proposition 5.2`)**:
  - `fullSampling_asympEq_iff_sharp`, `fullSampling_asympEq_iff_paper`: equivalence
    `𝒥_A(α, β, K) ~ 𝒥_A(α, β, M) ↔ Q_A ≤ K`.
  - `corollary_5_2_sharp`, `corollary_5_2_paper`: achieving full-sampling first-order performance
    without sampling all sources at every step when `Q_A < M` and `K ∈ [Q_A, M)`.
  - `proposition_5_2_sharp`, `proposition_5_2_paper`: Proposition 5.2.
- **Section 5.6 (Bernoulli, Chernoff, and simple random sample rules)**:
  - `exists_bernoulliRule_asymptoticallyOptimal_sharp`: existence of an asymptotically optimal
    Bernoulli sampling rule for every `K > 0`.
  - `exists_chernoffRule_asymptoticallyOptimal_sharp`: existence of an asymptotically optimal
    Chernoff sampling rule for every integer `1 ≤ K ≤ M`.
  - `simpleRandomSampleKernel`, `samplingMarginal_simpleRandomSampleKernel`,
    `isChernoffRule_simpleRandomSample`: uniform fixed-size sampling kernel with marginals `K / M`.
-/

open MeasureTheory Filter Topology

public section

namespace Papers.arxiv_2111_09989

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Private Helpers -/

section Helpers

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma measureReal_mono' {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω} (h : s ⊆ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

private lemma measureReal_union_le' {μ : Measure Ω} [IsFiniteMeasure μ] (s t : Set Ω) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
      (measure_union_le s t)

private lemma asympRateFilter_le_arbitrary' (l u : ℕ) (r : ℝ) :
    asympRateFilter l u r ≤ arbitraryAsympFilter := by
  rw [asympRateFilter_def]; split_ifs
  · exact le_rfl
  · exact asympFilter_le_arbitraryAsympFilter r

private lemma eventually_Ioo_pairs' :
    ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [arbitraryAsympFilter_def]
  exact Filter.Eventually.and
    (Filter.tendsto_fst.eventually (Ioo_mem_nhdsGT zero_lt_one))
    (Filter.tendsto_snd.eventually (Ioo_mem_nhdsGT zero_lt_one))

private lemma eventually_asympNumer_pos' (l u : ℕ) (r : ℝ) :
    ∀ᶠ p : ℝ × ℝ in asympRateFilter l u r, 0 < asympNumer l u p.1 p.2 := by
  filter_upwards [eventually_Ioo_pairs'.filter_mono (asympRateFilter_le_arbitrary' l u r)]
    with p ⟨hp1, hp2⟩
  rw [asympNumer_def]; split_ifs
  · exact abs_pos.mpr (Real.log_neg (lt_min hp1.1 hp2.1) ((min_le_left _ _).trans_lt hp1.2)).ne
  · exact abs_pos.mpr (Real.log_neg hp2.1 hp2.2).ne

private lemma cStarSharp_eq_cStar_of_slope {prob : AnomalyProblem 𝕊} {A : Finset (Fin prob.M)}
    {r K : ℝ} (hr : 0 < r)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A)
    (i : Fin prob.M) :
    cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i =
      cStar prob.l prob.u prob.anomKL prob.nullKL A r K i := by
  have hx := xOptSharp_eq_xOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  have hy := yOptSharp_eq_yOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  rw [cStarSharp_def, hx, hy, liftSampling_xyOpt_eq_cStar]

private lemma asympDenomSharp_eq_asympDenom_of_slope {prob : AnomalyProblem 𝕊}
    {A : Finset (Fin prob.M)} {r K : ℝ} (hr : 0 < r)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A) :
    asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K =
      asympDenom prob.l prob.u prob.anomKL prob.nullKL A r K := by
  have hx := xOptSharp_eq_xOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  have hy := yOptSharp_eq_yOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  rw [asympDenomSharp_def, asympDenom_def, hx, hy]

private lemma fullSamplingThresholdSharp_eq_paper_of_slope {prob : AnomalyProblem 𝕊}
    {A : Finset (Fin prob.M)} {r : ℝ} (hr : 0 < r)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A) :
    fullSamplingThresholdSharp prob.l prob.u prob.anomKL prob.nullKL A r =
      fullSamplingThreshold prob.l prob.u prob.anomKL prob.nullKL A r := by
  have hx := xOptSharp_eq_xOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := (prob.M : ℝ))
  have hy := yOptSharp_eq_yOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := (prob.M : ℝ))
  rw [fullSamplingThresholdSharp_def, fullSamplingThreshold_def, hx, hy]

end Helpers

/-! ### Section 5.4 & Appendix D: Theorem 5.3 and Corollary 5.1 -/

section Theorem53

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Exponential consistency part of **Theorem 5.3**: any probabilistic
sampling rule whose marginals satisfy `c_i^R(D) ≥ cStarSharp ... D r K i` for all admissible `D`
and all `i` is exponentially consistent. -/
theorem isExpConsistent_of_cStarSharp_le {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hge : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i) :
    IsExpConsistent prob S R := by
  have hmem_pos : ∀ D ∈ prob.admissibleSets,
      0 < xOptSharp prob.l prob.u prob.anomKL prob.nullKL D r K →
      ∀ i ∈ D, 0 < samplingMarginal q D i := fun D hD hx i hi ↦ by
    have hcpos : 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i := by
      rw [cStarSharp_of_mem _ _ _ _ hi]
      exact div_pos (mul_pos hx (minAnomKL_pos ⟨i, hi⟩ prob.anomKL_pos)) (prob.anomKL_pos i)
    exact hcpos.trans_le (hge D hD i)
  have hnotMem_pos : ∀ D ∈ prob.admissibleSets,
      0 < yOptSharp prob.l prob.u prob.anomKL prob.nullKL D r K →
      ∀ j ∉ D, 0 < samplingMarginal q D j := fun D hD hy j hj ↦ by
    have hcpos : 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K j := by
      rw [cStarSharp_of_notMem _ _ _ _ hj]
      have hAc : Dᶜ.Nonempty := ⟨j, Finset.mem_compl.mpr hj⟩
      exact div_pos (mul_pos hy (minNullKL_pos hAc prob.nullKL_pos)) (prob.nullKL_pos j)
    exact hcpos.trans_le (hge D hD j)
  refine theorem_4_1 hprob ?_
  rw [probabilisticConsCond_def]
  split_ifs with hlu
  · intro D hD
    rcases xOptSharp_pos_or_yOptSharp_pos prob.hl_le prob.hu_le prob.hl_eq hD
        prob.anomKL_pos prob.nullKL_pos hr hK with hx | hy
    · exact Or.inl (hmem_pos D hD hx)
    · exact Or.inr (hnotMem_pos D hD hy)
  · intro D hD
    refine ⟨fun hlD i hi ↦ hmem_pos D hD
        (xOptSharp_pos_of_l_lt_card prob.hu_le hD prob.anomKL_pos prob.nullKL_pos hr hK hlD) i hi,
      fun hDu j hj ↦ hnotMem_pos D hD
        (yOptSharp_pos_of_card_lt_u prob.hu_le hD prob.anomKL_pos prob.nullKL_pos hr hK hDu) j hj⟩

/-- Exponential decay of sampling-frequency deficits under an exponentially consistent
probabilistic sampling rule (Appendix D): for `0 < c_i^R(A)` and `ρ < c_i^R(A)`, the probability
`P_A(π_i^R(n) < ρ)` decays exponentially in `n`. -/
theorem isExpDecaying_sampleFreq_lt_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hcons : IsExpConsistentUnder prob S R A) (i : Fin prob.M)
    (hc : 0 < samplingMarginal q A i) {ρ : ℝ} (hρ : ρ < samplingMarginal q A i) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let c : ℝ := samplingMarginal q A i
  let ε : ℝ := (c - ρ) / 2
  have hε : 0 < ε := by dsimp only [ε, c]; linarith
  let δ : ℝ := min (1 / 2 : ℝ) ((c - ρ) / (2 * c))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_mul : c * δ ≤ ε := by
    have h1 : δ ≤ (c - ρ) / (2 * c) := min_le_right _ _
    have h2 : c * δ ≤ c * ((c - ρ) / (2 * c)) := mul_le_mul_of_nonneg_left h1 hc.le
    have hcne : c ≠ 0 := hc.ne'
    have h3 : c * ((c - ρ) / (2 * c)) = ε := by dsimp only [ε]; field_simp
    linarith
  rw [isExpConsistentUnder_def] at hcons
  rcases hcons with ⟨C, hC, d, hd, hcons_bd⟩
  let N₀ : ℕ := Nat.ceil (2 / δ) + 2
  have hdecay_cons : IsExpDecaying (fun n ↦ C * Real.exp (-(d * δ / 2) * (n : ℝ))) :=
    ⟨C, hC, d * δ / 2, by positivity, fun _ _ ↦ le_rfl⟩
  have hdecay_az := isExpDecaying_abs_centeredSampleFreq_ge hprob hA i hε
  refine isExpDecaying_of_eventually_le (hdecay_cons.add hdecay_az) ?_
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_le_δn : 2 ≤ δ * (n : ℝ) := by
    have h1 : 2 / δ ≤ (n : ℝ) :=
      (Nat.le_ceil (2 / δ)).trans (Nat.cast_le.mpr (by omega))
    have h2 : 2 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    linarith
  let k : ℕ := Nat.floor (δ * (n : ℝ))
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_le_δn : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_le_n : k ≤ n := Nat.cast_le.mp (hk_le_δn.trans (by nlinarith))
  have hk_ge_half : (δ / 2) * (n : ℝ) ≤ (k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (δ * (n : ℝ))
    linarith
  have hsub : {ω | sampleFreq R i n ω < ρ} ⊆
      {ω | (k : WithTop ℕ) < consistencyTime prob S R A ω} ∪
        {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|} := by
    intro ω hfr
    by_cases hgt : (k : WithTop ℕ) < consistencyTime prob S R A ω
    · exact Or.inl hgt
    · right
      have hle_k : consistencyTime prob S R A ω ≤ (k : WithTop ℕ) := le_of_not_gt hgt
      have hdec_eq : ∀ m : ℕ, k ≤ m → paperDecisionRule prob S R m ω = A :=
        (consistencyTime_le_iff prob S R A hk_ge1 ω).mp hle_k
      have hsub_Icc : Finset.Icc (k + 1) n ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_left (by omega)
      have hnn : ∀ m ∈ Finset.Icc 1 n,
          0 ≤ samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i := fun m _ ↦
        samplingMarginal_nonneg
          (hprob.nonneg (paperDecisionRule_mem_admissibleSets prob S R _ ω)) i
      have hsum_ge : ((n - k : ℕ) : ℝ) * c ≤
          ∑ m ∈ Finset.Icc 1 n,
            samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i := by
        calc ((n - k : ℕ) : ℝ) * c
            = ((Finset.Icc (k + 1) n).card : ℝ) * c := by
              congr 1; rw [Nat.card_Icc]; congr 1; omega
          _ = ∑ _m ∈ Finset.Icc (k + 1) n, c := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ m ∈ Finset.Icc (k + 1) n,
                samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm_lo := (Finset.mem_Icc.mp hm).1
              rw [hdec_eq (m - 1) (by omega)]
          _ ≤ ∑ m ∈ Finset.Icc 1 n,
                samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun m hm _ ↦ hnn m hm
      have havg_ge : (1 - δ) * c ≤
          (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n,
            samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i := by
        have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
        have h1 : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by rw [hsub_cast]; linarith
        have h2 : (1 - δ) * (n : ℝ) * c ≤
            ∑ m ∈ Finset.Icc 1 n,
              samplingMarginal q (paperDecisionRule prob S R (m - 1) ω) i :=
          (mul_le_mul_of_nonneg_right h1 hc.le).trans hsum_ge
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
        nlinarith
      have hdecomp := sampleFreq_sub_centeredSampleFreq prob S R q i n ω
      have hfr' : sampleFreq R i n ω < ρ := hfr
      have hneg : ε ≤ -centeredSampleFreq prob S R q i n ω := by
        dsimp only [ε] at hδ_mul ⊢
        linarith
      exact hneg.trans (neg_le_abs _)
  have hcons_term : (S.meas A).real {ω | (k : WithTop ℕ) < consistencyTime prob S R A ω} ≤
      C * Real.exp (-(d * δ / 2) * (n : ℝ)) := by
    refine (hcons_bd k hk_ge1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    nlinarith
  calc (S.meas A).real {ω | sampleFreq R i n ω < ρ}
      ≤ (S.meas A).real ({ω | (k : WithTop ℕ) < consistencyTime prob S R A ω} ∪
          {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|}) := measureReal_mono' hsub
    _ ≤ (S.meas A).real {ω | (k : WithTop ℕ) < consistencyTime prob S R A ω} +
          (S.meas A).real {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|} :=
        measureReal_union_le' _ _
    _ ≤ C * Real.exp (-(d * δ / 2) * (n : ℝ)) +
          (S.meas A).real {ω | ε ≤ |centeredSampleFreq prob S R q i n ω|} :=
        add_le_add hcons_term le_rfl

/-- Asymptotic optimality part of **Theorem 5.3**: if a probabilistic
sampling rule satisfies both `c_i^R(D) ≥ cStarSharp ... D r K i` and `∑ i, c_i^R(D) ≤ K` for
every admissible `D`, then `(R, T^R, Δ^R)` is asymptotically optimal under `P_A` simultaneously
for every `A ∈ 𝒫_{l, u}`. -/
theorem isAsymptoticallyOptimal_of_cStarSharp_le {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hge : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i)
    (hsum : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K) :
    IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r := by
  have hcons := isExpConsistent_of_cStarSharp_le hprob hr hK hge
  rw [isExpConsistent_def] at hcons
  rw [isAsymptoticallyOptimal_def]
  intro A hA
  refine theorem_5_2_sharp prob S hprob.isSamplingRule hA hr hK ?_ ?_
  · exact Filter.Eventually.of_forall fun p ↦
      satisfiesSamplingConstraint_of_isProbabilisticRule prob S hprob hsum
        (isStoppingRule_paperStoppingRule prob S hprob.isSamplingRule p.1 p.2)
  · intro i hi ρ hρ
    have hc : 0 < samplingMarginal q A i := hi.trans_le (hge A hA i)
    have hρ' : ρ < samplingMarginal q A i := hρ.2.trans_le (hge A hA i)
    exact (isExpDecaying_sampleFreq_lt_of_isProbabilisticRule
      hprob hA (hcons A hA) i hc hρ').summable fun _ ↦ measureReal_nonneg

/-- **Theorem 5.3 (sharp repaired version)**: if a probabilistic sampling
rule `R` satisfies `c_i^R(D) ≥ cStarSharp ... D r K i` for every admissible `D` and `i`, then `R`
is exponentially consistent; if additionally `∑ i, c_i^R(D) ≤ K` for every admissible `D`, then
`T^R` is asymptotically optimal under `P_A` for every `A ∈ 𝒫_{l, u}`. -/
theorem theorem_5_3_sharp {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hge : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i) :
    IsExpConsistent prob S R ∧
      ((∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K) →
        IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r) :=
  ⟨isExpConsistent_of_cStarSharp_le hprob hr hK hge,
   fun hsum ↦ isAsymptoticallyOptimal_of_cStarSharp_le hprob hr hK hge hsum⟩

/-- **Theorem 5.3 (paper statement with `cStar` under the boundary slope conditions)**: under the
slope conditions ensuring `cStarSharp = cStar` on every admissible subset, domination of `cStar`
yields exponential consistency and, together with the total-budget condition `∑ i, c_i^R(D) ≤ K`,
asymptotic optimality. -/
theorem theorem_5_3_paper {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hlow : ∀ D ∈ prob.admissibleSets, D.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL D ≤ klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D)
    (hup : ∀ D ∈ prob.admissibleSets, D.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D ≤ anomBudget prob.anomKL D)
    (hge : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      cStar prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i) :
    IsExpConsistent prob S R ∧
      ((∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K) →
        IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r) := by
  refine theorem_5_3_sharp hprob hr hK fun D hD i ↦ ?_
  rw [cStarSharp_eq_cStar_of_slope hr (hlow D hD) (hup D hD)]
  exact hge D hD i

/-- **Corollary 5.1 (sharp repaired version)**: any probabilistic sampling
rule whose marginals equal `cStarSharp ... D r K i` on every admissible `D` is exponentially
consistent and asymptotically optimal under `P_A` for every `A ∈ 𝒫_{l, u}`. -/
theorem corollary_5_1_sharp {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (heq : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      samplingMarginal q D i = cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) :
    IsExpConsistent prob S R ∧
      IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r := by
  have h53 := theorem_5_3_sharp hprob hr hK (fun D hD i ↦ (heq D hD i).ge)
  refine ⟨h53.1, h53.2 fun D hD ↦ ?_⟩
  simp_rw [heq D hD]
  exact sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD prob.anomKL_pos prob.nullKL_pos hr

/-- **Corollary 5.1 (paper statement with `cStar` under the boundary slope conditions)**: under
the slope conditions ensuring `cStarSharp = cStar`, matching `cStar` identically yields
exponential consistency and asymptotic optimality. -/
theorem corollary_5_1_paper {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hlow : ∀ D ∈ prob.admissibleSets, D.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL D ≤ klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D)
    (hup : ∀ D ∈ prob.admissibleSets, D.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D ≤ anomBudget prob.anomKL D)
    (heq : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      samplingMarginal q D i = cStar prob.l prob.u prob.anomKL prob.nullKL D r K i) :
    IsExpConsistent prob S R ∧
      IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r := by
  refine corollary_5_1_sharp hprob hr hK fun D hD i ↦ ?_
  rw [heq D hD i, cStarSharp_eq_cStar_of_slope hr (hlow D hD) (hup D hD)]

end Theorem53

/-! ### Unconditional Finiteness and Unconditional Theorem 5.1 -/

section Unconditional

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Concrete asymptotically optimal Bernoulli sampling rule realizing `cStarSharp` marginals on
any `AnomalySpace`. -/
noncomputable def optBernoulliRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (r K : ℝ) : ℕ → Ω → Finset (Fin prob.M) :=
  bernoulliRule prob S (fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i)

/-- Definitional unfolding of `optBernoulliRule`. -/
theorem optBernoulliRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (r K : ℝ) :
    optBernoulliRule prob S r K =
      bernoulliRule prob S
        (fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) := by
  rfl

/-- `optBernoulliRule prob S r K` is a valid Bernoulli sampling rule with `cStarSharp`
marginals. -/
theorem isBernoulliRule_optBernoulliRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    IsBernoulliRule prob S (optBernoulliRule prob S r K)
      (fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) :=
  isBernoulliRule_bernoulliRule prob S fun _ hD i ↦
    cStarSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hD
      prob.anomKL_pos prob.nullKL_pos hr hK.le i

private lemma optBernoulliRule_summable_and_samp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    let R := optBernoulliRule prob S r K
    IsSamplingRule prob S R ∧
      (∀ᶠ p : ℝ × ℝ in asympRateFilter prob.l prob.u r,
        SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K) ∧
      (∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
        ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
          Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) := by
  have hB := isBernoulliRule_optBernoulliRule prob S hr hK
  rw [isBernoulliRule_def] at hB
  have hprob : IsProbabilisticRule prob S (optBernoulliRule prob S r K)
      (bernoulliKernel fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) := hB.2
  have hmarg : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      samplingMarginal
        (bernoulliKernel fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) D i =
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i := fun D _ i ↦
    samplingMarginal_bernoulliKernel _ D i
  have hcons := (corollary_5_1_sharp hprob hr hK hmarg).1
  rw [isExpConsistent_def] at hcons
  have hsumK : ∀ D ∈ prob.admissibleSets,
      ∑ i : Fin prob.M, samplingMarginal
        (bernoulliKernel fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) D i ≤
        K := fun D hD ↦ by
    simp_rw [hmarg D hD]
    exact sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD prob.anomKL_pos prob.nullKL_pos hr
  refine ⟨hprob.isSamplingRule, Filter.Eventually.of_forall fun p ↦
    satisfiesSamplingConstraint_of_isProbabilisticRule prob S hprob hsumK
      (isStoppingRule_paperStoppingRule prob S hprob.isSamplingRule p.1 p.2), ?_⟩
  intro i hi ρ hρ
  have hc : 0 < samplingMarginal
      (bernoulliKernel fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) A i := by
    rw [hmarg A hA i]; exact hi
  have hρ' : ρ < samplingMarginal
      (bernoulliKernel fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) A i := by
    rw [hmarg A hA i]; exact hρ.2
  exact (isExpDecaying_sampleFreq_lt_of_isProbabilisticRule hprob hA (hcons A hA) i hc hρ').summable
    fun _ ↦ measureReal_nonneg

/-- **Unconditional eventual finiteness** of `optimalExpectedTimeENNReal`: on every
`AnomalySpace`, for every admissible `A`, `r > 0`, and `K > 0`, `𝒥_A(α, β, K) < ∞` eventually
along `asympRateFilter prob.l prob.u r`. -/
theorem optimalExpectedTimeENNReal_lt_top_eventually (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∀ᶠ p in asympRateFilter prob.l prob.u r,
      optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤ := by
  obtain ⟨hR, hsamp, hsum⟩ := optBernoulliRule_summable_and_samp prob S hA hr hK
  exact optimalExpectedTimeENNReal_finite_of_summable prob S hR hA hr hK hsamp hsum

/-- **Unconditional sharp Theorem 5.1**: drops the finiteness assumption from `theorem_5_1_sharp`
using `optBernoulliRule`. -/
theorem theorem_5_1_sharp_unconditional (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) :=
  theorem_5_1_sharp prob S hA hr hK
    (optimalExpectedTimeENNReal_lt_top_eventually prob S hA hr hK)

/-- **Unconditional first-order asymptotic equivalence** (`arxiv.tex:764-765`): for every
`AnomalySpace`, every admissible `A`, `r > 0`, and `K > 0`,
`𝒥_A(α, β, K) ~ asympNumer / asympDenomSharp`. -/
theorem optimalExpectedTime_asympEq_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := by
  obtain ⟨hR, hsamp, hsum⟩ := optBernoulliRule_summable_and_samp prob S hA hr hK
  exact optimalExpectedTime_asympEq_of_summable prob S hR hA hr hK hsamp hsum

/-- Paper-formula version of `optimalExpectedTime_asympEq_sharp` under the boundary slope
conditions at `A`. -/
theorem optimalExpectedTime_asympEq_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenom prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := by
  rw [← asympDenomSharp_eq_asympDenom_of_slope hr hlow hup]
  exact optimalExpectedTime_asympEq_sharp prob S hA hr hK

end Unconditional

/-! ### Proposition 5.1 -/

section Proposition51

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- **Proposition 5.1 (sharp repaired version)**: every probabilistic
sampling rule satisfying `∑ i, c_i^R(D) ≤ K` and `c_i^R(D) ≥ cStarSharp ... D r K i` is forced to
have `c_i^R(A) = cStarSharp ... A r K i` for every `i` if and only if
`xOptSharp * K̂_A + yOptSharp * Ǩ_A = K`. -/
theorem proposition_5_1_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ)) :
    (∀ (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ),
      IsProbabilisticRule prob S R q →
      (∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K) →
      (∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i) →
      ∀ i : Fin prob.M,
        samplingMarginal q A i = cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i) ↔
      xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * anomBudget prob.anomKL A +
        yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * nullBudget prob.nullKL A = K := by
  constructor
  · intro hforall
    by_contra hne
    have hle := xOptSharp_mul_add_yOptSharp_mul_le_K prob.hl_le prob.hu_le prob.hl_eq hA
      prob.anomKL_pos prob.nullKL_pos hr (K := K)
    have hlt_K : ∑ i : Fin prob.M,
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i < K := by
      rw [sum_cStarSharp_eq]
      exact lt_of_le_of_ne hle hne
    have hlt_M : ∑ i : Fin prob.M,
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i <
        ∑ _i : Fin prob.M, (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hlt_K.trans_le hKM
    obtain ⟨i₀, _, hi₀_lt⟩ := Finset.exists_lt_of_sum_lt hlt_M
    let δ : ℝ :=
      min (1 - cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀)
        (K - ∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact div_pos (lt_min (sub_pos.mpr hi₀_lt) (sub_pos.mpr hlt_K)) two_pos
    have hδ_le1 : δ ≤ 1 - cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀ := by
      have h1 : min (1 - cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀)
          (K - ∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i) ≤
          1 - cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀ := min_le_left _ _
      dsimp only [δ]; linarith
    have hδ_leK : δ ≤
        K - ∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i := by
      have h1 : min (1 - cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀)
          (K - ∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i) ≤
          K - ∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i :=
        min_le_right _ _
      dsimp only [δ]; linarith
    let c : Finset (Fin prob.M) → Fin prob.M → ℝ := fun D i ↦
      if D = A ∧ i = i₀ then cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i₀ + δ
      else cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i
    have hc_Icc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1 := by
      intro D hD i
      have hbase := cStarSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hD
        prob.anomKL_pos prob.nullKL_pos hr hK.le i
      dsimp only [c]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩
        exact ⟨by linarith [hbase.1], by linarith⟩
      · exact hbase
    have hB := isBernoulliRule_bernoulliRule prob S hc_Icc
    rw [isBernoulliRule_def] at hB
    have hsum_c : ∀ D ∈ prob.admissibleSets,
        ∑ i : Fin prob.M, samplingMarginal (bernoulliKernel c) D i ≤ K := fun D hD ↦ by
      simp_rw [samplingMarginal_bernoulliKernel]
      by_cases hDA : D = A
      · subst hDA
        have hsum_eq : ∑ i : Fin prob.M, c D i =
            (∑ i : Fin prob.M, cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i) + δ := by
          have hpt : ∀ i : Fin prob.M, c D i =
              cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i +
                (if i = i₀ then δ else 0) := fun i ↦ by
            dsimp only [c]; split_ifs <;> simp_all
          simp_rw [hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      · have hpt : ∀ i : Fin prob.M, c D i =
            cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i := fun i ↦ by
          dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hDA]
        simp_rw [hpt]
        exact sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD
          prob.anomKL_pos prob.nullKL_pos hr
    have hge_c : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i ≤
          samplingMarginal (bernoulliKernel c) D i := fun D _ i ↦ by
      rw [samplingMarginal_bernoulliKernel]
      dsimp only [c]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩; linarith
      · exact le_rfl
    have heq := hforall (bernoulliRule prob S c) (bernoulliKernel c) hB.2 hsum_c hge_c i₀
    rw [samplingMarginal_bernoulliKernel] at heq
    dsimp only [c] at heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h] at heq
    linarith
  · intro hsat R q _ hsum hge i
    have hsum_cstar : ∑ j : Fin prob.M,
        cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K j = K := by
      rw [sum_cStarSharp_eq]; exact hsat
    have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin prob.M)),
        0 ≤ samplingMarginal q A j -
          cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K j := fun j _ ↦
      sub_nonneg.mpr (hge A hA j)
    have hsum_diff_eq : ∑ j : Fin prob.M,
        (samplingMarginal q A j -
          cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K j) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hdiff_nn)
      rw [Finset.sum_sub_distrib, hsum_cstar]
      linarith [hsum A hA]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_diff_eq i (Finset.mem_univ i)
    linarith

/-- **Proposition 5.1 (paper statement with `cStar` under the boundary slope conditions)**. -/
theorem proposition_5_1_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ))
    (hlow : ∀ D ∈ prob.admissibleSets, D.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL D ≤ klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D)
    (hup : ∀ D ∈ prob.admissibleSets, D.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL D * nullBudget prob.nullKL D ≤ anomBudget prob.anomKL D) :
    (∀ (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ),
      IsProbabilisticRule prob S R q →
      (∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K) →
      (∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
        cStar prob.l prob.u prob.anomKL prob.nullKL D r K i ≤ samplingMarginal q D i) →
      ∀ i : Fin prob.M,
        samplingMarginal q A i = cStar prob.l prob.u prob.anomKL prob.nullKL A r K i) ↔
      xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * anomBudget prob.anomKL A +
        yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * nullBudget prob.nullKL A = K := by
  have hx := xOptSharp_eq_xOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    (hlow A hA) (hup A hA) (K := K)
  have hy := yOptSharp_eq_yOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    (hlow A hA) (hup A hA) (K := K)
  have hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i =
        cStar prob.l prob.u prob.anomKL prob.nullKL D r K i := fun D hD i ↦
    cStarSharp_eq_cStar_of_slope hr (hlow D hD) (hup D hD) i
  rw [← hx, ← hy, ← proposition_5_1_sharp prob S hA hr hK hKM]
  constructor
  · intro h R q hprob hsum hge i
    rw [hc A hA i]
    exact h R q hprob hsum (fun D hD j ↦ by rw [← hc D hD j]; exact hge D hD j) i
  · intro h R q hprob hsum hge i
    rw [← hc A hA i]
    exact h R q hprob hsum (fun D hD j ↦ by rw [hc D hD j]; exact hge D hD j) i

end Proposition51

/-! ### Section 5.5: Full Sampling Performance (`Q_A`, Corollary 5.2, Proposition 5.2) -/

section FullSampling

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- **Full-sampling asymptotic equivalence (`\eqref{Q_equiv}`, sharp repaired version)**:
for `0 < K ≤ M`, `𝒥_A(α, β, K) ~ 𝒥_A(α, β, M)` along `asympRateFilter l u r` if and only if
`Q_A^* ≤ K`. -/
theorem fullSampling_asympEq_iff_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ)) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ optimalExpectedTime prob S A p.1 p.2 (prob.M : ℝ))
      (asympRateFilter prob.l prob.u r) ↔
      fullSamplingThresholdSharp prob.l prob.u prob.anomKL prob.nullKL A r ≤ K := by
  have hM_pos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
  have hJK := optimalExpectedTime_asympEq_sharp prob S hA hr hK
  have hJM := optimalExpectedTime_asympEq_sharp prob S hA hr hM_pos
  have hdK_pos := asympDenomSharp_pos prob hA hr hK
  have hdM_pos := asympDenomSharp_pos prob hA hr hM_pos
  rw [← asympDenomSharp_eq_M_iff prob.hl_le prob.hu_le prob.hl_eq hA prob.anomKL_pos
    prob.nullKL_pos hr hKM]
  constructor
  · intro heq
    have hratio : AsympEq
        (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
          asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
        (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
          asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r (prob.M : ℝ))
        (asympRateFilter prob.l prob.u r) :=
      hJK.symm.trans (heq.trans hJM)
    rw [asympEq_def] at hratio
    have hconst : Tendsto
        (fun _ : ℝ × ℝ ↦ asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r (prob.M : ℝ) /
          asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
        (asympRateFilter prob.l prob.u r) (𝓝 1) := by
      refine hratio.congr' ?_
      filter_upwards [eventually_asympNumer_pos' prob.l prob.u r] with p hp
      have hp_ne : asympNumer prob.l prob.u p.1 p.2 ≠ 0 := hp.ne'
      have hdK_ne : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K ≠ 0 := hdK_pos.ne'
      have hdM_ne : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r (prob.M : ℝ) ≠ 0 :=
        hdM_pos.ne'
      field_simp
    have : (asympRateFilter prob.l prob.u r).NeBot := neBot_asympRateFilter (Or.inr hr)
    have hdiv_one : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r (prob.M : ℝ) /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K = 1 :=
      tendsto_const_nhds_iff.mp hconst
    exact ((div_eq_one_iff_eq hdK_pos.ne').mp hdiv_one).symm
  · intro hden_eq
    rw [hden_eq] at hJK
    exact hJK.trans hJM.symm

/-- Paper-formula version of `fullSampling_asympEq_iff_sharp` under the boundary slope conditions
at `A`. -/
theorem fullSampling_asympEq_iff_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ))
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ optimalExpectedTime prob S A p.1 p.2 (prob.M : ℝ))
      (asympRateFilter prob.l prob.u r) ↔
      fullSamplingThreshold prob.l prob.u prob.anomKL prob.nullKL A r ≤ K := by
  rw [← fullSamplingThresholdSharp_eq_paper_of_slope hr hlow hup]
  exact fullSampling_asympEq_iff_sharp prob S hA hr hK hKM

/-- **Corollary 5.2 (sharp repaired version, unnamed Corollary in Section 5.5)**: if `Q_A^* < M`
and `K ∈ [Q_A^*, M)`, then there exists a probabilistic sampling rule `(R, q)` whose policy
`(R, T^R, Δ^R)` eventually lies in `𝒞(α, β, l, u, K)`, achieves the full-sampling first-order
asymptotic performance `E_A[T^R] ~ 𝒥_A(α, β, M)`, and satisfies `c_i^R(A) < 1` for some source
`i`. -/
theorem corollary_5_2_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r)
    (hK : K ∈ Set.Ico (fullSamplingThresholdSharp prob.l prob.u prob.anomKL prob.nullKL A r)
      (prob.M : ℝ)) :
    ∃ (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ),
      IsProbabilisticRule prob S R q ∧
      (∀ᶠ p : ℝ × ℝ in asympRateFilter prob.l prob.u r,
        SatisfiesErrorConstraints prob S (paperStoppingRule prob S R p.1 p.2)
          (paperDecisionRule prob S R) p.1 p.2 ∧
        SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K) ∧
      AsympEq
        (fun p : ℝ × ℝ ↦
          (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A)).toReal)
        (fun p : ℝ × ℝ ↦ optimalExpectedTime prob S A p.1 p.2 (prob.M : ℝ))
        (asympRateFilter prob.l prob.u r) ∧
      ∃ i : Fin prob.M, samplingMarginal q A i < 1 := by
  have h1Q := one_le_fullSamplingThresholdSharp prob.hl_le prob.hu_le prob.hl_eq hA
    prob.anomKL_pos prob.nullKL_pos hr
  have hK_pos : 0 < K := by linarith [hK.1]
  let c : Finset (Fin prob.M) → Fin prob.M → ℝ :=
    fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i
  let R := optBernoulliRule prob S r K
  let q := bernoulliKernel c
  have hB := isBernoulliRule_optBernoulliRule prob S hr hK_pos
  rw [isBernoulliRule_def] at hB
  have hprob : IsProbabilisticRule prob S R q := hB.2
  have hmarg : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      samplingMarginal q D i = c D i := fun D _ i ↦ samplingMarginal_bernoulliKernel c D i
  have hsumK : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K :=
    fun D hD ↦ by
      simp_rw [hmarg D hD]
      exact sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD
        prob.anomKL_pos prob.nullKL_pos hr
  have hao := (corollary_5_1_sharp hprob hr hK_pos hmarg).2
  rw [isAsymptoticallyOptimal_def] at hao
  have haoA := hao A hA
  rw [isAsymptoticallyOptimalUnder_def] at haoA
  have hfull := (fullSampling_asympEq_iff_sharp prob S hA hr hK_pos hK.2.le).mpr hK.1
  have hlt_M : ∑ i : Fin prob.M, samplingMarginal q A i < ∑ _i : Fin prob.M, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (hsumK A hA).trans_lt hK.2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt hlt_M
  refine ⟨R, q, hprob, ?_, haoA.trans hfull, ⟨i₀, hi₀⟩⟩
  filter_upwards [eventually_Ioo_pairs'.filter_mono (asympRateFilter_le_arbitrary' prob.l prob.u r)]
    with p ⟨hp1, hp2⟩
  exact ⟨satisfiesErrorConstraints_paperStoppingRule prob S hprob.isSamplingRule
      hp1.1 hp1.2 hp2.1 hp2.2,
    satisfiesSamplingConstraint_of_isProbabilisticRule prob S hprob hsumK
      (isStoppingRule_paperStoppingRule prob S hprob.isSamplingRule p.1 p.2)⟩

/-- **Corollary 5.2 (paper statement under the boundary slope conditions at `A`)**. -/
theorem corollary_5_2_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A)
    (hK : K ∈ Set.Ico (fullSamplingThreshold prob.l prob.u prob.anomKL prob.nullKL A r)
      (prob.M : ℝ)) :
    ∃ (R : ℕ → Ω → Finset (Fin prob.M)) (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ),
      IsProbabilisticRule prob S R q ∧
      (∀ᶠ p : ℝ × ℝ in asympRateFilter prob.l prob.u r,
        SatisfiesErrorConstraints prob S (paperStoppingRule prob S R p.1 p.2)
          (paperDecisionRule prob S R) p.1 p.2 ∧
        SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K) ∧
      AsympEq
        (fun p : ℝ × ℝ ↦
          (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A)).toReal)
        (fun p : ℝ × ℝ ↦ optimalExpectedTime prob S A p.1 p.2 (prob.M : ℝ))
        (asympRateFilter prob.l prob.u r) ∧
      ∃ i : Fin prob.M, samplingMarginal q A i < 1 := by
  rw [← fullSamplingThresholdSharp_eq_paper_of_slope hr hlow hup] at hK
  exact corollary_5_2_sharp prob S hA hr hK

/-- **Proposition 5.2 (sharp repaired version)**: for every admissible
`A ∈ 𝒫_{l, u}` and `r > 0`, `1 ≤ Q_A^*` and
`xOptSharp * K̂_A + yOptSharp * Ǩ_A = K ↔ K ≤ Q_A^*`. -/
theorem proposition_5_2_sharp (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) :
    1 ≤ fullSamplingThresholdSharp prob.l prob.u prob.anomKL prob.nullKL A r ∧
      (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * anomBudget prob.anomKL A +
          yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * nullBudget prob.nullKL A = K ↔
        K ≤ fullSamplingThresholdSharp prob.l prob.u prob.anomKL prob.nullKL A r) :=
  ⟨one_le_fullSamplingThresholdSharp prob.hl_le prob.hu_le prob.hl_eq hA
      prob.anomKL_pos prob.nullKL_pos hr,
   xOptSharp_mul_add_yOptSharp_mul_eq_K_iff prob.hl_le prob.hu_le prob.hl_eq hA
      prob.anomKL_pos prob.nullKL_pos hr⟩

/-- **Proposition 5.2 (paper-formula version)**: for every admissible
`A ∈ 𝒫_{l, u}` and `r > 0`, `1 ≤ Q_A` and `xOpt * K̂_A + yOpt * Ǩ_A = K ↔ K ≤ Q_A`. -/
theorem proposition_5_2_paper (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) :
    1 ≤ fullSamplingThreshold prob.l prob.u prob.anomKL prob.nullKL A r ∧
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * anomBudget prob.anomKL A +
          yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * nullBudget prob.nullKL A = K ↔
        K ≤ fullSamplingThreshold prob.l prob.u prob.anomKL prob.nullKL A r) :=
  ⟨one_le_fullSamplingThreshold prob.hl_le prob.hu_le prob.hl_eq hA
      prob.anomKL_pos prob.nullKL_pos hr,
   xOpt_mul_add_yOpt_mul_eq_K_iff prob.hl_le prob.hu_le prob.hl_eq hA
      prob.anomKL_pos prob.nullKL_pos hr⟩

end FullSampling

/-! ### Section 5.6: Asymptotically Optimal Bernoulli, Chernoff, and Simple Random Sample Rules -/

section Section56

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- **Section 5.6 (Bernoulli rule)**: for every `r > 0` and `K > 0`, there exists a Bernoulli
sampling rule `R` with total marginal sum `≤ K` that is exponentially consistent and
asymptotically optimal under `P_A` simultaneously for every `A ∈ 𝒫_{l, u}`. -/
theorem exists_bernoulliRule_asymptoticallyOptimal_sharp (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ (R : ℕ → Ω → Finset (Fin prob.M)) (c : Finset (Fin prob.M) → Fin prob.M → ℝ),
      IsBernoulliRule prob S R c ∧
      (∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, c D i ≤ K) ∧
      IsExpConsistent prob S R ∧
      IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K r := by
  let c : Finset (Fin prob.M) → Fin prob.M → ℝ :=
    fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r K i
  have hB := isBernoulliRule_optBernoulliRule prob S hr hK
  have hB' := hB
  rw [isBernoulliRule_def] at hB'
  have hmarg : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M,
      samplingMarginal (bernoulliKernel c) D i = c D i := fun D _ i ↦
    samplingMarginal_bernoulliKernel c D i
  have hcor := corollary_5_1_sharp hB'.2 hr hK hmarg
  exact ⟨optBernoulliRule prob S r K, c, hB,
    fun D hD ↦ sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD
      prob.anomKL_pos prob.nullKL_pos hr,
    hcor.1, hcor.2⟩

/-- **Section 5.6 (Chernoff rule)**: for every `r > 0` and every integer `1 ≤ K ≤ M`, there exists
a Chernoff sampling rule `(R, q)` sampling exactly `K` sources at every time step that is
exponentially consistent and asymptotically optimal under `P_A` simultaneously for every
`A ∈ 𝒫_{l, u}`. -/
theorem exists_chernoffRule_asymptoticallyOptimal_sharp (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {r : ℝ} (hr : 0 < r) {K : ℕ} (hK1 : 1 ≤ K) (hKM : K ≤ prob.M) :
    ∃ (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
      (R : ℕ → Ω → Finset (Fin prob.M)),
      IsChernoffRule prob S R q (K : ℝ) ∧
      IsExpConsistent prob S R ∧
      IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) (K : ℝ) r := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  let c : Finset (Fin prob.M) → Fin prob.M → ℝ :=
    fun D i ↦ cStarSharp prob.l prob.u prob.anomKL prob.nullKL D r (K : ℝ) i
  have hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1 :=
    fun D hD i ↦ cStarSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hD
      prob.anomKL_pos prob.nullKL_pos hr hK_pos.le i
  have hsum : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, c D i ≤ (K : ℝ) :=
    fun D hD ↦ sum_cStarSharp_le_K prob.hl_le prob.hu_le prob.hl_eq hD
      prob.anomKL_pos prob.nullKL_pos hr
  obtain ⟨q, R, hC, hge⟩ := exists_chernoffRule prob S hKM hc hsum
  have hC' := hC
  rw [isChernoffRule_def] at hC'
  have h53 := theorem_5_3_sharp hC'.1 hr hK_pos hge
  refine ⟨q, R, hC, h53.1, h53.2 fun D hD ↦ ?_⟩
  rw [sum_samplingMarginal_of_isChernoffRule hC hD]

/-- Simple random sample kernel (`arxiv.tex:923-925`): uniform distribution over all `k`-element
subsets of `Fin M`, independent of the current decision `D`. -/
noncomputable def simpleRandomSampleKernel (M k : ℕ) :
    Finset (Fin M) → Finset (Fin M) → ℝ :=
  fun B _ ↦ if B.card = k then (1 : ℝ) / (Nat.choose M k : ℝ) else 0

/-- Definitional unfolding of `simpleRandomSampleKernel`. -/
theorem simpleRandomSampleKernel_def (M k : ℕ) (B D : Finset (Fin M)) :
    simpleRandomSampleKernel M k B D =
      if B.card = k then (1 : ℝ) / (Nat.choose M k : ℝ) else 0 := by rfl

/-- Nonnegativity of `simpleRandomSampleKernel`. -/
theorem simpleRandomSampleKernel_nonneg (M k : ℕ) (B D : Finset (Fin M)) :
    0 ≤ simpleRandomSampleKernel M k B D := by
  rw [simpleRandomSampleKernel_def]
  split_ifs <;> positivity

/-- Normalization `∑ B, simpleRandomSampleKernel M k B D = 1` for every `k ≤ M`. -/
theorem sum_simpleRandomSampleKernel {M k : ℕ} (hk : k ≤ M) (D : Finset (Fin M)) :
    ∑ B : Finset (Fin M), simpleRandomSampleKernel M k B D = 1 := by
  simp_rw [simpleRandomSampleKernel_def]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (Finset.univ.filter fun B : Finset (Fin M) ↦ B.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin M)) := by
    ext B
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < (Nat.choose M k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  field_simp

/-- Every marginal of `simpleRandomSampleKernel M k` equals `k / M` for `0 < M` and `k ≤ M`. -/
theorem samplingMarginal_simpleRandomSampleKernel {M k : ℕ} (hM : 0 < M) (hk : k ≤ M)
    (D : Finset (Fin M)) (i : Fin M) :
    samplingMarginal (simpleRandomSampleKernel M k) D i = (k : ℝ) / (M : ℝ) := by
  have hsymm : ∀ j : Fin M,
      samplingMarginal (simpleRandomSampleKernel M k) D j =
        samplingMarginal (simpleRandomSampleKernel M k) D i := fun j ↦ by
    simp_rw [samplingMarginal_def, simpleRandomSampleKernel_def]
    let e : Equiv.Perm (Fin M) := Equiv.swap j i
    refine Finset.sum_nbij (fun B ↦ B.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      exact Finset.mem_map.mpr ⟨j, hB, by simp [e]⟩
    · intro B₁ _ B₂ _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq (e x)
      simpa [Finset.mem_map] using hx
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      refine ⟨B.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_map.mpr ⟨i, hB, by simp [e]⟩
      · ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
    · intro B _
      simp [Finset.card_map]
  have hsum_eq : ∑ j : Fin M, samplingMarginal (simpleRandomSampleKernel M k) D j = (k : ℝ) := by
    rw [sum_samplingMarginal_eq_sum_card]
    calc ∑ B : Finset (Fin M), (B.card : ℝ) * simpleRandomSampleKernel M k B D
        = ∑ B : Finset (Fin M), (k : ℝ) * simpleRandomSampleKernel M k B D := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [simpleRandomSampleKernel_def]
          split_ifs with hBk
          · rw [hBk]
          · simp
      _ = (k : ℝ) * ∑ B : Finset (Fin M), simpleRandomSampleKernel M k B D := by
          rw [← Finset.mul_sum]
      _ = (k : ℝ) := by rw [sum_simpleRandomSampleKernel hk D, mul_one]
  have hconst : ∑ j : Fin M, samplingMarginal (simpleRandomSampleKernel M k) D j =
      (M : ℝ) * samplingMarginal (simpleRandomSampleKernel M k) D i := by
    simp_rw [hsymm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [eq_div_iff hM_ne]
  linarith

/-- The probabilistic rule driven by `simpleRandomSampleKernel prob.M k` is a Chernoff sampling
rule of size `k` with uniform marginals `k / M`. -/
theorem isChernoffRule_simpleRandomSample (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {k : ℕ} (hk : k ≤ prob.M) :
    IsChernoffRule prob S (probabilisticRule prob S (simpleRandomSampleKernel prob.M k))
        (simpleRandomSampleKernel prob.M k) (k : ℝ) ∧
      ∀ D : Finset (Fin prob.M), ∀ i : Fin prob.M,
        samplingMarginal (simpleRandomSampleKernel prob.M k) D i = (k : ℝ) / (prob.M : ℝ) := by
  refine ⟨?_, fun D i ↦ samplingMarginal_simpleRandomSampleKernel prob.pos_M hk D i⟩
  rw [isChernoffRule_def]
  refine ⟨isProbabilisticRule_probabilisticRule prob S
      (fun _ _ B ↦ simpleRandomSampleKernel_nonneg prob.M k B _)
      (fun D _ ↦ sum_simpleRandomSampleKernel hk D), ?_⟩
  intro D _ B hBk
  rw [simpleRandomSampleKernel_def,
    ite_eq_right_iff.mpr fun h ↦ absurd (by exact_mod_cast h) hBk]

end Section56

end Papers.arxiv_2111_09989
