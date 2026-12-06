module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveConsistencyBounds
public import Papers.arxiv_2104_04047.AdaptiveNullTypeI
public import Papers.arxiv_2104_04047.AdaptivePlantedConsistency

/-!
# Asymptotic Power of the Adaptive Hypergraphic Scan Test and $3$-Uniform Witness

This module formalizes the full asymptotic power of the adaptive (modified) hypergraphic scan test
$\widehat{T}_n$ under rank-1 null heterogeneity (Theorem 3.1, `main.tex:387–391`) by combining the
adaptive null Type I error bound (`rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero`) and planted
adaptive edge-estimator consistency (`rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at`),
and constructs a concrete $3$-uniform intended-domain witness jointly satisfying all hypotheses of
Theorem 3.1.

## Main declarations

- `Papers.arxiv_2104_04047.thm3_adaptiveScanTest_asymptotically_powerful`: asymptotic power
  $\phi_{N_k}(\widehat{T}_{n_k}) \to 0$ of the adaptive scan test at threshold $1 + \epsilon / 3$
  under rank-1 null heterogeneity, $n_k = o(N_k)$, uniform signal separation
  $1 + c \le \rho_{k, S}$ ($c > 0$), $\min_{|S| = n_k} \rho_{k, S} \mathbb{E}_0[A_{D^*_S}] \to
  \infty$, and the above-boundary signal condition `hCond3`.
- `Papers.arxiv_2104_04047.exists_detectable_hypergraph_model_m3`: concrete $3$-uniform
  intended-domain witness ($m = 3$, $N_k = (k + 500)^4$, $n_k = k + 500$,
  $W_{k, i} = 1 / (k + 500)$, $\delta_3 = 1 / 2$, $\rho_{k, S} = (k + 500)^3$) jointly
  satisfying all hypotheses of `thm3_adaptiveScanTest_asymptotically_powerful` and hence achieving
  asymptotic power.

## Source correspondence

- `main.tex`:
  - Section 3 (Theorem 3.1, `main.tex:387–523`):
    `thm3_adaptiveScanTest_asymptotically_powerful`, `exists_detectable_hypergraph_model_m3`.

## Formalization Notes

- For $m \ge 4$, the diagonal excess of $(W_D)^m / m!$ over $\mathbb{E}_0[A_D]$ introduces a
  relative positive bias of order $1 / |D|$ (at least $6 / n$ for $m = 4$ and $n \approx |D|$),
  which dominates $\rho_{k, S} - 1$ near the detection boundary when $\rho_{k, S} \to 1$ slowly.
  For example, when $m = 4$, $n_k = M_k^2$, $N_k = M_k^4$, $W_{k,i} \equiv 1/2$, and
  $\rho_{k,S} = 1 + 1 / n_k$, all literal hypotheses of Theorem 3.1 (`main.tex:387–391`)
  hold yet $\widehat{T}_{n_k} \to 0$ in $\mathbb{P}_{S_0}$-probability so the planted risk tends
  to $1$ and `IsAsymptoticallyPowerful` fails (`thm3_literal_counterexample_m4` in
  `AdaptiveCounterexample.lean`). Adding the sharp constant separation $1 + c \le \rho_{k, S}$
  ($c > 0$) repairs Theorem 3.1 for all $m \ge 2$ under the paper's qualitative
  `RankOneHeterogeneityCond` (vanishing local alternatives $\rho_{k, S} \to 1$ would require
  quantitative bias and concentration control of order $o_P(\rho_{k, S} - 1)$ beyond
  `RankOneHeterogeneityCond`), and `thm3_polyWeightExample_3_4` in `AdaptiveWitness.lean` verifies
  all hypotheses on the paper's heterogeneous weight family `polyWeightExample 3 4`
  (`main.tex:367`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

/-! ### Asymptotic power of the adaptive scan test and $m = 3$ witness -/

section AdaptivePowerAndWitness

private lemma min_klRate_sub_one_le_four_mul_sq_div {ρ : ℝ} (hρ : 1 < ρ) :
    min (klRate (ρ - 1)) ρ ≤ 4 * ((ρ - 1) ^ 2 / ρ) := by
  by_cases hρ2 : ρ ≤ 2
  · refine ((min_le_left _ _).trans (klRate_le_sq (by linarith))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (ρ - 1)]
  · push Not at hρ2
    refine (min_le_right _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith

private lemma plantedMeasure_real_subsetScanStat_optimalSignalSubset_lt_le_exp {m N n : ℕ}
    (p : Hyperedge m N → unitInterval) {S : Finset (Fin N)} {ρ ε : ℝ} (hm : 1 ≤ m)
    (hS : S.card = n) (hnN : n < N) (hρ : 1 < ρ)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) (hε0 : 0 < ε)
    (hCond3 : 1 + ε ≤ maxSubsetSignalRatio p S * klRate (ρ - 1)) :
    (plantedMeasure p S ρ).real {ω | subsetScanStat p (optimalSignalSubset p S) ω < 1 + ε / 2} ≤
      Real.exp (-(((1 - Real.sqrt ((1 + ε / 2) / (1 + ε))) ^ 2 / 8) *
        min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
          (ρ * nullExpectedEdges p (optimalSignalSubset p S)))) := by
  let D := optimalSignalSubset p S
  have hkl_pos : 0 < klRate (ρ - 1) := klRate_pos (by linarith)
  have hmax_pos : 0 < maxSubsetSignalRatio p S := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hkl_pos.le]
  rcases card_optimalSignalSubset_ge_m p hmax_pos with ⟨hmD, hDN, hexp_pos⟩
  have hDS : D ⊆ S := optimalSignalSubset_subset p S
  have hDn : D.card ≤ n := hS ▸ optimalSignalSubset_card_le p S
  let α : ℝ := (1 + ε / 2) / (1 + ε)
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let β : ℝ := Real.sqrt α
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hα_pos
  have hβ_lt_one : β < 1 := by simpa using Real.sqrt_lt_sqrt hα_pos.le hα_lt_one
  have hβ_sq : β ^ 2 = α := Real.sq_sqrt hα_pos.le
  rcases existsUnique_nonneg_klRate_eq (mul_pos hα_pos hkl_pos).le with ⟨x, ⟨hx0, hx_eq⟩, _⟩
  have hx_pos : 0 < x := by
    rcases hx0.eq_or_lt with rfl | hgt
    · rw [klRate_zero] at hx_eq
      linarith [mul_pos hα_pos hkl_pos]
    · exact hgt
  have hx_le_β : x ≤ β * (ρ - 1) := by
    have hkl_le : klRate x ≤ klRate (β * (ρ - 1)) := by
      rw [hx_eq, ← hβ_sq]
      exact sq_mul_klRate_le_klRate_mul hβ_pos.le hβ_lt_one.le (by linarith)
    by_contra hlt
    push Not at hlt
    linarith [strictMonoOn_klRate_Ici (mul_nonneg hβ_pos.le (by linarith)) hx0 hlt]
  let r : ℝ := 1 + x
  have hr_lt_ρ : r < ρ := by dsimp only [r]; nlinarith
  let δ : ℝ := 1 - r / ρ
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr_lt_ρ)
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    have : 0 < r / ρ := div_pos (by dsimp only [r]; linarith) (by linarith)
    linarith
  have hsub : {ω : HypergraphSample m N | subsetScanStat p D ω < 1 + ε / 2} ⊆
      {ω : HypergraphSample m N | subEdgeCount D ω ≤ (1 - δ) * (ρ * nullExpectedEdges p D)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hgt
    push Not at hgt
    have h1δ : (1 - δ) * (ρ * nullExpectedEdges p D) = r * nullExpectedEdges p D := by
      dsimp only [δ]; field_simp [show ρ ≠ 0 by linarith]; ring
    rw [h1δ] at hgt
    have hmax_ge : x ≤ max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0 :=
      le_max_of_le_left
        (by have := (lt_div_iff₀ hexp_pos).mpr hgt; dsimp only [r] at this; linarith)
    have hkl_ge :
        α * klRate (ρ - 1) ≤ klRate (max (subEdgeCount D ω / nullExpectedEdges p D - 1) 0) := by
      rw [← hx_eq]; exact monotoneOn_klRate_Ici hx0 (le_max_right _ _) hmax_ge
    have hTD_ge : 1 + ε / 2 ≤ subsetScanStat p D ω := by
      rw [subsetScanStat_def, subsetSignalRatio_optimalSignalSubset p S]
      have h1 : 1 + ε / 2 ≤ maxSubsetSignalRatio p S * (α * klRate (ρ - 1)) := by
        calc 1 + ε / 2 = α * (1 + ε) := by dsimp only [α]; rw [div_mul_cancel₀ _ (by linarith)]
          _ ≤ α * (maxSubsetSignalRatio p S * klRate (ρ - 1)) :=
            mul_le_mul_of_nonneg_left hCond3 hα_pos.le
          _ = maxSubsetSignalRatio p S * (α * klRate (ρ - 1)) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left hkl_ge hmax_pos.le)
    linarith
  have hchernoff := (measureReal_mono hsub).trans
    (plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate p hDS (by linarith) hρ1
      hδ_pos.le hδ_lt_one)
  have hδ_ge : (1 - β) * (ρ - 1) / ρ ≤ δ := by
    dsimp only [δ, r]
    rw [div_le_iff₀ (by linarith)]
    have hcancel : (1 - (1 + x) / ρ) * ρ = ρ - 1 - x := by
      field_simp [show ρ ≠ 0 by linarith]; ring
    rw [hcancel]
    linarith
  have hc_pos : 0 < (1 - β) ^ 2 / 8 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have hkl_neg : ((1 - β) ^ 2 / 8) * min (klRate (ρ - 1)) ρ ≤ ρ * klRate (-δ) := by
    have hquad : δ ^ 2 / 2 ≤ klRate (-δ) := sq_div_two_le_klRate_neg hδ_pos.le hδ_lt_one
    have hδ_sq : ((1 - β) * (ρ - 1) / ρ) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hδ_ge 2
    calc ((1 - β) ^ 2 / 8) * min (klRate (ρ - 1)) ρ
      _ ≤ ((1 - β) ^ 2 / 8) * (4 * ((ρ - 1) ^ 2 / ρ)) :=
        mul_le_mul_of_nonneg_left (min_klRate_sub_one_le_four_mul_sq_div hρ) hc_pos.le
      _ = ρ * (((1 - β) * (ρ - 1) / ρ) ^ 2 / 2) := by field_simp [show ρ ≠ 0 by linarith]; ring
      _ ≤ ρ * (δ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ_sq (by norm_num)) (by linarith)
      _ ≤ ρ * klRate (-δ) := mul_le_mul_of_nonneg_left hquad (by linarith)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm.trans hmD)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((hm.trans hmD).trans hDn)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_Nn_pos : 0 < Real.log ((N : ℝ) / (n : ℝ)) :=
    Real.log_pos ((one_lt_div hn_pos).mpr (by exact_mod_cast hnN))
  have hD_log_ge : (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) ≤
      (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
    mul_le_mul (by exact_mod_cast hmD)
      (Real.log_le_log (div_pos hN_pos hn_pos)
        (div_le_div_of_nonneg_left hN_pos.le hD_pos (by exact_mod_cast hDn)))
      hlog_Nn_pos.le hD_pos.le
  have hexp_kl_ge : (1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) ≤
      nullExpectedEdges p D * klRate (ρ - 1) := by
    have hden_pos : 0 < (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
      mul_pos hD_pos (Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN)))
    have hsig_eq : maxSubsetSignalRatio p S =
        nullExpectedEdges p D / ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
      rw [← subsetSignalRatio_optimalSignalSubset p S]
      exact subsetSignalRatio_eq_nullExpectedEdges_div p hmD
    rw [hsig_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hCond3
    exact (by ring : (1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) =
      (1 + ε) * ((m : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))).trans_le
      ((mul_le_mul_of_nonneg_left hD_log_ge (by linarith)).trans hCond3)
  have hmin_ge :
      min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ))) (ρ * nullExpectedEdges p D) ≤
        nullExpectedEdges p D * min (klRate (ρ - 1)) ρ := by
    rw [mul_min_of_nonneg _ _ hexp_pos.le, mul_comm (nullExpectedEdges p D) ρ]
    exact min_le_min_right (ρ * nullExpectedEdges p D) hexp_kl_ge
  refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
  change -(ρ * nullExpectedEdges p D) * klRate (-δ) ≤
    -(((1 - β) ^ 2 / 8) *
      min ((1 + ε) * (m : ℝ) * Real.log ((N : ℝ) / (n : ℝ))) (ρ * nullExpectedEdges p D))
  have := (mul_le_mul_of_nonneg_left hmin_ge hc_pos.le).trans
    ((by ring : ((1 - β) ^ 2 / 8) * (nullExpectedEdges p D * min (klRate (ρ - 1)) ρ) =
      nullExpectedEdges p D * (((1 - β) ^ 2 / 8) * min (klRate (ρ - 1)) ρ)).trans_le
      (mul_le_mul_of_nonneg_left hkl_neg hexp_pos.le))
  linarith

private lemma card_pow_le_const_mul_choose {m d : ℕ} (hmd : 2 * m ≤ d) :
    (d : ℝ) ^ m ≤ ((2 * (m : ℝ)) ^ m * (m.factorial : ℝ)) * (d.choose m : ℝ) := by
  have hnat : d ^ m ≤ (2 * m) ^ m * (m.factorial * d.choose m) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have hind : ∀ k ≤ m, d ^ k ≤ (2 * m) ^ k * d.descFactorial k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ', pow_succ']
        have hstep : d ≤ (2 * m) * (d - k) := by
          have hm1 : 1 ≤ m := by omega
          calc
            d ≤ 2 * (d - k) := by omega
            _ ≤ (2 * m) * (d - k) := Nat.mul_le_mul_right _ (by omega)
        calc
          d * d ^ k ≤ ((2 * m) * (d - k)) * ((2 * m) ^ k * d.descFactorial k) :=
              Nat.mul_le_mul hstep (ih (Nat.le_of_succ_le hk))
          _ = (2 * m) * (2 * m) ^ k * ((d - k) * d.descFactorial k) := by ring
    exact hind m le_rfl
  have hcast : ((d ^ m : ℕ) : ℝ) ≤ (((2 * m) ^ m * (m.factorial * d.choose m) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

private lemma eventually_adaptiveSubsetScanStat_ge_of_nullExpectedEdges_lt_regFloorVal
    {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {δm : ℝ}
    (hn : ∀ k, m ≤ n k ∧ n k < N k) (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges m S, ρ k S * (rankOneProb (m := m) (W k) e : ℝ) ≤ 1)
    {ε : ℝ} (τ₁ : ℝ) {δ₂ : ℝ} (hε0 : 0 < ε)
    (hδ₂_pos : 0 < δ₂) (hδ₂_le : δ₂ ≤ min (1 / 2) (ε / (12 * (1 + ε))))
    (hCond3_1 : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + (5 / 6) * ε ≤
        maxSubsetSignalRatio (rankOneProb (m := m) (W k)) S * klRate (ρ k S - 1)) :
    ∀ᶠ k in Filter.atTop,
      ∀ (S : Finset (Fin (N k))), S.card = n k → ∀ (ω : HypergraphSample m (N k)),
        let p := rankOneProb (m := m) (W k)
        let D := optimalSignalSubset p S
        nullExpectedEdges p D < regFloorVal m (N k) D →
        |adaptiveEdgeEstimator D ω / nullExpectedEdges p D - 1| ≤ min (1 / 2) τ₁ →
        (1 - δ₂) * (ρ k S * nullExpectedEdges p D) ≤ subEdgeCount D ω →
        1 + ε / 3 ≤ adaptiveSubsetScanStat D ω := by
  have hm1 : 1 ≤ m := by omega
  have hδ₂_half : δ₂ ≤ 1 / 2 := hδ₂_le.trans (min_le_left _ _)
  have hδ₂_eps : δ₂ ≤ ε / (12 * (1 + ε)) := hδ₂_le.trans (min_le_right _ _)
  let Cm : ℝ := (2 * (m : ℝ)) ^ m * (m.factorial : ℝ)
  have hCm_pos : 0 < Cm := by
    dsimp only [Cm]
    exact mul_pos (pow_pos (by positivity) m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  let cSlope : ℝ := δ₂ * ((m - 1 : ℕ) : ℝ) / 2
  have hcSlope_pos : 0 < cSlope := by
    dsimp only [cSlope]
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let cLog : ℝ := (2 * (m : ℝ)) * (1 + δ₂ / 2)
  have hcLog_pos : 0 < cLog := by
    dsimp only [cLog]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  let cConst : ℝ :=
    |Real.log ((1 - δ₂) / (2 * Cm))| + |(δ₂ / 2) * Real.log (1 + (5 / 6) * ε)|
  have hcConst_nonneg : 0 ≤ cConst := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let S₀ : ℝ := max 1 (2 * cLog / cSlope + (cConst + 1) / cSlope)
  have hS₀_ge1 : 1 ≤ S₀ := le_max_left _ _
  have hS₀_ge_rhs : 2 * cLog / cSlope + (cConst + 1) / cSlope ≤ S₀ := le_max_right _ _
  let L₀ : ℝ := S₀ ^ 2
  have hL₀_ge1 : 1 ≤ L₀ := one_le_pow₀ hS₀_ge1
  have hNoN_atTop : Filter.Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ k in Filter.atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦
        div_pos (Nat.cast_pos.mpr (hm1.trans (hn k).1))
          (Nat.cast_pos.mpr (by have := (hn k).2; omega))
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)).congr
      fun k ↦ inv_div (n k : ℝ) (N k : ℝ)
  have hNoN_large : ∀ᶠ k in Filter.atTop, Real.exp L₀ ≤ (N k : ℝ) / (n k : ℝ) :=
    Filter.tendsto_atTop.mp hNoN_atTop (Real.exp L₀)
  have hn_large : ∀ᶠ k in Filter.atTop, (2 * (m : ℝ)) ^ (m + 1) ≤ (n k : ℝ) :=
    Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn_top) ((2 * (m : ℝ)) ^ (m + 1))
  have hRank1_ge1 : ∀ᶠ k in Filter.atTop,
      1 ≤ (N k : ℝ) ^ (m - 1) * (wMin (W k)) ^ m := by
    have hhn1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
      Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
    have hbr2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhn1
    have hRank_unfold := hRank1
    rw [rankOneHeterogeneityCond_def] at hRank_unfold
    have hexp_le : (m : ℝ) - 1 - δm ≤ (m : ℝ) - 1 := by
      have h1 := hRank_unfold.1; split_ifs at h1
      · linarith
      · linarith [h1.1]
    filter_upwards [hRank1.eventually_wMin_pos,
      hbr2.eventually (gt_mem_nhds zero_lt_one)] with k hwMin hlt1
    have hN0 : 0 < N k := by have := (hn k).2; omega
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN0
    have hw_ge1 : 1 ≤ (wMax (W k) / wMin (W k)) ^ m :=
      one_le_pow₀ ((one_le_div hwMin).mpr
        ((wMin_le (W k) ⟨0, hN0⟩).trans (le_wMax (W k) ⟨0, hN0⟩)))
    have hden_pos : 0 < (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) :=
      mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)
    have h1_le_den : 1 ≤ (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) := by
      have hdiv_lt : (wMax (W k) / wMin (W k)) ^ m /
          ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)) < 1 := hlt1
      have hmul_lt := (div_lt_one hden_pos).mp hdiv_lt
      linarith
    have hNn_ge1 : (1 : ℝ) ≤ (N k : ℝ) / (n k : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (hn k).2.le)
    have hrpow_le : ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ (N k : ℝ) ^ (m - 1) := by
      calc
        ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)
          ≤ ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_le hNn_ge1 hexp_le
        _ = ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := by
            rw [← Real.rpow_natCast ((N k : ℝ) / (n k : ℝ)) (m - 1), Nat.cast_sub hm1, Nat.cast_one]
        _ ≤ (N k : ℝ) ^ (m - 1) :=
            pow_le_pow_left₀ (div_nonneg hN_pos.le hn_pos.le)
              (div_le_self hN_pos.le (by exact_mod_cast hm1.trans (hn k).1)) (m - 1)
    calc
      (1 : ℝ) ≤ (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) := h1_le_den
      _ ≤ (wMin (W k)) ^ m * (N k : ℝ) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg hwMin.le m)
      _ = (N k : ℝ) ^ (m - 1) * (wMin (W k)) ^ m := mul_comm _ _
  filter_upwards [rank1lemma1_card_optimalSignalSubset_ge hm W hn hn_top hnoN hRank1,
    hRank1.eventually_wMin_pos, hNoN_large, hn_large, hRank1_ge1] with
    k hcard hwMin_pos hNoN_exp hn_big hNwMin1
  intro S hS ω p D hfl hcons_ok hsub_ge
  let μ₀ := nullExpectedEdges p D
  let freg := regFloorVal m (N k) D
  let ρ₀ := ρ k S
  let R := (N k : ℝ) / (D.card : ℝ)
  let L := Real.log R
  let ε₁ := (5 / 6) * ε
  have hρ₀ : 1 < ρ₀ := (hρ k S hS).1
  have hkl_pos : 0 < klRate (ρ₀ - 1) := klRate_pos (by linarith)
  have hCond3_1' : 1 + ε₁ ≤ maxSubsetSignalRatio p S * klRate (ρ₀ - 1) := hCond3_1 k S hS
  have hmax_pos : 0 < maxSubsetSignalRatio p S := by
    by_contra hle; push Not at hle
    have hmul : maxSubsetSignalRatio p S * klRate (ρ₀ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hkl_pos.le
    have hneg : maxSubsetSignalRatio p S * klRate (ρ₀ - 1) < 1 + ε₁ :=
      hmul.trans_lt (by dsimp only [ε₁]; positivity)
    exact not_lt_of_ge hCond3_1' hneg
  rcases card_optimalSignalSubset_ge_m p hmax_pos with ⟨hmD, hDN, hμ₀_pos⟩
  have hDn : D.card ≤ n k := hS ▸ optimalSignalSubset_card_le p S
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hmD)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
  have hR_ge_NoN : (N k : ℝ) / (n k : ℝ) ≤ R :=
    div_le_div_of_nonneg_left hN_pos.le hD_pos (by exact_mod_cast hDn)
  have hR_ge_exp : Real.exp L₀ ≤ R := hNoN_exp.trans hR_ge_NoN
  have hL_ge_L₀ : L₀ ≤ L := by
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos L₀) hR_ge_exp
  have hL_ge1 : 1 ≤ L := hL₀_ge1.trans hL_ge_L₀
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hden_pos : 0 < (D.card : ℝ) * L := mul_pos hD_pos hL_pos
  have hfreg_pos : 0 < freg := hμ₀_pos.trans hfl
  have hreg_le_freg : freg ≤ regAdaptiveEdgeEstimator D ω := by
    dsimp only [freg]; rw [regFloorVal_def, regAdaptiveEdgeEstimator_def]
    exact le_max_right _ _
  have hreg_pos : 0 < regAdaptiveEdgeEstimator D ω := hfreg_pos.trans_le hreg_le_freg
  have hreg_le_2freg : regAdaptiveEdgeEstimator D ω ≤ 2 * freg := by
    have habs := abs_le.mp hcons_ok
    have h12 : min (1 / 2 : ℝ) τ₁ ≤ 1 / 2 := min_le_left _ _
    have hdiv_le : adaptiveEdgeEstimator D ω / μ₀ ≤ 2 := by linarith only [habs.2, h12]
    have hest_le : adaptiveEdgeEstimator D ω ≤ 2 * μ₀ := (div_le_iff₀ hμ₀_pos).mp hdiv_le
    have hfl_le : regFloorVal m (N k) D ≤ 2 * freg := by
      change freg ≤ 2 * freg; linarith only [hfreg_pos]
    rw [regAdaptiveEdgeEstimator_def, ← regFloorVal_def]
    exact max_le (hest_le.trans (by linarith only [hfl])) hfl_le
  have hρ₀_sq_ge : (1 + ε₁) * R ^ (m - 1) / L ^ (2 * m - 1) ≤ ρ₀ ^ 2 := by
    have hsig_eq : maxSubsetSignalRatio p S = μ₀ / ((D.card : ℝ) * L) := by
      rw [← subsetSignalRatio_optimalSignalSubset p S]
      exact subsetSignalRatio_eq_nullExpectedEdges_div p hmD
    rw [hsig_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hCond3_1'
    have h1 : (1 + ε₁) * ((D.card : ℝ) * L) ≤ freg * klRate (ρ₀ - 1) :=
      hCond3_1'.trans (mul_le_mul_of_nonneg_right hfl.le hkl_pos.le)
    have hfreg_fac :
        freg = ((D.card : ℝ) * L) *
          (((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * L ^ (2 * m - 1)) := by
      dsimp only [freg, L, R]; rw [regFloorVal_def]
      have hD_pow : (D.card : ℝ) ^ m = (D.card : ℝ) * (D.card : ℝ) ^ (m - 1) := by
        calc (D.card : ℝ) ^ m = (D.card : ℝ) ^ ((m - 1) + 1) := by congr 1; omega
          _ = (D.card : ℝ) * (D.card : ℝ) ^ (m - 1) := by rw [pow_succ']
      have hL_pow :
          (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ (2 * m) =
            Real.log ((N k : ℝ) / (D.card : ℝ)) *
              (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ (2 * m - 1) := by
        calc
          (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ (2 * m)
            = (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ ((2 * m - 1) + 1) := by congr 1; omega
          _ = Real.log ((N k : ℝ) / (D.card : ℝ)) *
                (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ (2 * m - 1) := by rw [pow_succ']
      rw [hD_pow, hL_pow, div_pow]
      ring
    rw [hfreg_fac] at h1
    have h2 :
        1 + ε₁ ≤ ((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * L ^ (2 * m - 1) * klRate (ρ₀ - 1) := by
      have h1' :
          ((D.card : ℝ) * L) * (1 + ε₁) ≤
            ((D.card : ℝ) * L) *
              (((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * L ^ (2 * m - 1) * klRate (ρ₀ - 1)) := by
        linarith only [h1]
      exact le_of_mul_le_mul_left h1' hden_pos
    have hR_inv : ((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * R ^ (m - 1) = 1 := by
      dsimp only [R]; rw [← mul_pow, div_mul_div_cancel₀ hN_pos.ne', div_self hD_pos.ne', one_pow]
    have h3 : (1 + ε₁) * R ^ (m - 1) ≤ L ^ (2 * m - 1) * klRate (ρ₀ - 1) := by
      calc
        (1 + ε₁) * R ^ (m - 1)
          ≤ (((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * L ^ (2 * m - 1) * klRate (ρ₀ - 1)) *
              R ^ (m - 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (((D.card : ℝ) / (N k : ℝ)) ^ (m - 1) * R ^ (m - 1)) *
              (L ^ (2 * m - 1) * klRate (ρ₀ - 1)) := by ring
        _ = L ^ (2 * m - 1) * klRate (ρ₀ - 1) := by rw [hR_inv, one_mul]
    have h4 : (1 + ε₁) * R ^ (m - 1) / L ^ (2 * m - 1) ≤ klRate (ρ₀ - 1) :=
      (div_le_iff₀ (pow_pos hL_pos _)).mpr (by linarith only [h3])
    have h5 : klRate (ρ₀ - 1) ≤ ρ₀ ^ 2 := by
      have hkl_sq := klRate_le_sq (by linarith only [hρ₀] : 0 ≤ ρ₀ - 1)
      have hsq_le : (ρ₀ - 1) ^ 2 ≤ ρ₀ ^ 2 := by
        have hpos1 : 0 ≤ ρ₀ - 1 := by linarith only [hρ₀]
        have hle1 : ρ₀ - 1 ≤ ρ₀ := by linarith only
        exact pow_le_pow_left₀ hpos1 hle1 2
      exact hkl_sq.trans hsq_le
    exact h4.trans h5
  have hfreg_le_μ₀ : freg ≤ Cm * L ^ (2 * m) * μ₀ := by
    have hD_ge_2m : 2 * m ≤ D.card := by
      have hD_rpow := hcard S hS
      have h2m_rpow : (2 * (m : ℝ)) ≤ (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) := by
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlt := Real.rpow_le_rpow (by positivity) hn_big
          (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
        have hcancel : ((2 * (m : ℝ)) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = 2 * (m : ℝ) := by
          rw [← Real.rpow_natCast (2 * (m : ℝ)) (m + 1), ← Real.rpow_mul (by positivity)]
          have hmul1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 := by
            push_cast; field_simp [hm1_pos.ne']
          rw [hmul1, Real.rpow_one]
        rwa [hcancel] at hlt
      have : ((2 * m : ℕ) : ℝ) ≤ (D.card : ℝ) := by
        push_cast; exact h2m_rpow.trans hD_rpow
      exact_mod_cast this
    have hch := card_pow_le_const_mul_choose hD_ge_2m
    have hμ₀_ge : (D.card.choose m : ℝ) * (wMin (W k)) ^ m ≤ μ₀ :=
      nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (W k) D
    dsimp only [freg, L, R]
    rw [regFloorVal_def, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hN_pos (m - 1))]
    calc
      (D.card : ℝ) ^ m * (Real.log ((N k : ℝ) / (D.card : ℝ))) ^ (2 * m)
        ≤ (Cm * (D.card.choose m : ℝ)) * L ^ (2 * m) :=
            mul_le_mul_of_nonneg_right hch (pow_nonneg hL_pos.le _)
      _ = (Cm * L ^ (2 * m)) * (D.card.choose m : ℝ) * 1 := by ring
      _ ≤ (Cm * L ^ (2 * m)) * (D.card.choose m : ℝ) *
            ((N k : ℝ) ^ (m - 1) * (wMin (W k)) ^ m) :=
            mul_le_mul_of_nonneg_left hNwMin1 (by positivity)
      _ = Cm * L ^ (2 * m) * ((D.card.choose m : ℝ) * (wMin (W k)) ^ m) *
            (N k : ℝ) ^ (m - 1) := by ring
      _ ≤ Cm * L ^ (2 * m) * μ₀ * (N k : ℝ) ^ (m - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμ₀_ge (mul_nonneg hCm_pos.le (pow_nonneg hL_pos.le _)))
              (pow_nonneg hN_pos.le _)
  have h1δ_pos : 0 < 1 - δ₂ := by linarith only [hδ₂_half]
  have hρ₀_pos : 0 < ρ₀ := by linarith only [hρ₀]
  have h1ε₁_pos : 0 < 1 + ε₁ := by dsimp only [ε₁]; linarith only [hε0]
  let u := ((1 - δ₂) * ρ₀ * μ₀) / (2 * freg)
  have hu_pos : 0 < u :=
    div_pos (mul_pos (mul_pos h1δ_pos hρ₀_pos) hμ₀_pos) (mul_pos zero_lt_two hfreg_pos)
  have hlog_u_sub1 : (1 - δ₂) * Real.log ρ₀ ≤ Real.log u - 1 := by
    have h1 : (1 - δ₂) / (2 * Cm * L ^ (2 * m)) ≤ (1 - δ₂) * μ₀ / (2 * freg) := by
      have hden1_pos : 0 < 2 * Cm * L ^ (2 * m) :=
        mul_pos (mul_pos zero_lt_two hCm_pos) (pow_pos hL_pos _)
      have hden2_pos : 0 < 2 * freg := mul_pos zero_lt_two hfreg_pos
      rw [div_le_div_iff₀ hden1_pos hden2_pos]
      calc
        (1 - δ₂) * (2 * freg)
          ≤ (1 - δ₂) * (2 * (Cm * L ^ (2 * m) * μ₀)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfreg_le_μ₀ zero_le_two)
                h1δ_pos.le
        _ = (1 - δ₂) * μ₀ * (2 * Cm * L ^ (2 * m)) := by ring
    have hlog_u :
        Real.log ((1 - δ₂) / (2 * Cm)) - (2 * (m : ℝ)) * Real.log L + Real.log ρ₀ ≤
          Real.log u := by
      have hrew : (1 - δ₂) / (2 * Cm * L ^ (2 * m)) =
          ((1 - δ₂) / (2 * Cm)) / L ^ (2 * m) := by ring
      have hlog_lhs_pos : 0 < ((1 - δ₂) / (2 * Cm)) / L ^ (2 * m) :=
        div_pos (div_pos h1δ_pos (mul_pos zero_lt_two hCm_pos)) (pow_pos hL_pos _)
      have hlog1 := Real.log_le_log hlog_lhs_pos (hrew ▸ h1)
      rw [Real.log_div (div_pos h1δ_pos (mul_pos zero_lt_two hCm_pos)).ne' (pow_pos hL_pos _).ne',
        Real.log_pow] at hlog1
      have hu_eq : u = ((1 - δ₂) * μ₀ / (2 * freg)) * ρ₀ := by dsimp only [u]; ring
      rw [hu_eq, Real.log_mul
        (div_pos (mul_pos h1δ_pos hμ₀_pos) (mul_pos zero_lt_two hfreg_pos)).ne' hρ₀_pos.ne']
      push_cast at hlog1
      linarith only [hlog1]
    have hlog_ρ :
        Real.log (1 + ε₁) + ((m - 1 : ℕ) : ℝ) * L - ((2 * m - 1 : ℕ) : ℝ) * Real.log L ≤
          2 * Real.log ρ₀ := by
      have hR_pos : 0 < R := div_pos hN_pos hD_pos
      have hlog_lhs_pos : 0 < (1 + ε₁) * R ^ (m - 1) / L ^ (2 * m - 1) :=
        div_pos (mul_pos h1ε₁_pos (pow_pos hR_pos _)) (pow_pos hL_pos _)
      have hlog2 := Real.log_le_log hlog_lhs_pos hρ₀_sq_ge
      rw [Real.log_div (mul_pos h1ε₁_pos (pow_pos hR_pos _)).ne' (pow_pos hL_pos _).ne',
        Real.log_mul h1ε₁_pos.ne' (pow_pos hR_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog2
      have hlogR_eq : Real.log R = L := rfl
      rw [hlogR_eq] at hlog2
      push_cast at hlog2
      linarith only [hlog2]
    have hlogL_le_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
      have hsq : L = (Real.sqrt L) ^ 2 := (Real.sq_sqrt hL_pos.le).symm
      have h1 : Real.log L = 2 * Real.log (Real.sqrt L) := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow]; norm_num
      have h2 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      linarith only [h1, h2]
    have hsqrt_ge : 2 * cLog / cSlope + (cConst + 1) / cSlope ≤ Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hL_ge_L₀
      rw [Real.sqrt_sq (le_trans zero_le_one hS₀_ge1)] at h1
      exact hS₀_ge_rhs.trans h1
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).mpr hL_ge1
    have hL_ge_lin : 1 ≤ cSlope * L - cLog * Real.log L - cConst := by
      have hL_mul :
          (2 * cLog / cSlope) * Real.sqrt L + (cConst + 1) / cSlope ≤ L := by
        have hpos_div : 0 ≤ (cConst + 1) / cSlope :=
          div_nonneg (by linarith only [hcConst_nonneg]) hcSlope_pos.le
        calc
          (2 * cLog / cSlope) * Real.sqrt L + (cConst + 1) / cSlope
            ≤ (2 * cLog / cSlope) * Real.sqrt L + ((cConst + 1) / cSlope) * Real.sqrt L :=
                add_le_add_right (le_mul_of_one_le_right hpos_div hsqrt_ge1) _
          _ = (2 * cLog / cSlope + (cConst + 1) / cSlope) * Real.sqrt L := by ring
          _ ≤ Real.sqrt L * Real.sqrt L :=
                mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg L)
          _ = L := Real.mul_self_sqrt hL_pos.le
      have hscaled : 2 * cLog * Real.sqrt L + (cConst + 1) ≤ cSlope * L := by
        have h1 := mul_le_mul_of_nonneg_left hL_mul hcSlope_pos.le
        have h2 :
            cSlope * ((2 * cLog / cSlope) * Real.sqrt L + (cConst + 1) / cSlope) =
              2 * cLog * Real.sqrt L + (cConst + 1) := by
          field_simp [hcSlope_pos.ne']
        linarith only [h1, h2]
      have h3 : cLog * Real.log L ≤ 2 * cLog * Real.sqrt L := by
        have h := mul_le_mul_of_nonneg_left hlogL_le_sqrt hcLog_pos.le
        linarith only [h]
      linarith only [hscaled, h3]
    have hcomb :
        cSlope * L - cLog * Real.log L - cConst ≤
          Real.log u - (1 - δ₂) * Real.log ρ₀ := by
      have hhalf := mul_le_mul_of_nonneg_left hlog_ρ (by linarith only [hδ₂_pos] : 0 ≤ δ₂ / 2)
      have habs1 : -cConst ≤ Real.log ((1 - δ₂) / (2 * Cm)) + (δ₂ / 2) * Real.log (1 + ε₁) := by
        have ha1 := neg_abs_le (Real.log ((1 - δ₂) / (2 * Cm)))
        have ha2 := neg_abs_le ((δ₂ / 2) * Real.log (1 + ε₁))
        change -( |Real.log ((1 - δ₂) / (2 * Cm))| + |(δ₂ / 2) * Real.log (1 + ε₁)| ) ≤ _
        linarith only [ha1, ha2]
      have h2m_ge : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : ((2 * m - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * m) 1
        simpa using this
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have h2m_logL :
          ((2 * m - 1 : ℕ) : ℝ) * (δ₂ / 2) * Real.log L ≤
            (2 * (m : ℝ)) * (δ₂ / 2) * Real.log L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2m_ge (by linarith only [hδ₂_pos])) hlogL_nn
      have hlin_comb :
          (δ₂ / 2) * (((m - 1 : ℕ) : ℝ) * L) -
            (2 * (m : ℝ)) * (1 + δ₂ / 2) * Real.log L +
            (Real.log ((1 - δ₂) / (2 * Cm)) + (δ₂ / 2) * Real.log (1 + ε₁)) ≤
          Real.log u - (1 - δ₂) * Real.log ρ₀ := by
        have hsum :
            (Real.log ((1 - δ₂) / (2 * Cm)) - (2 * (m : ℝ)) * Real.log L + Real.log ρ₀) +
              (δ₂ / 2) *
                (Real.log (1 + ε₁) + ((m - 1 : ℕ) : ℝ) * L -
                  ((2 * m - 1 : ℕ) : ℝ) * Real.log L) ≤
              Real.log u + (δ₂ / 2) * (2 * Real.log ρ₀) :=
          add_le_add hlog_u hhalf
        linarith only [hsum, h2m_logL]
      have h_id :
          cSlope * L - cLog * Real.log L =
            (δ₂ / 2) * (((m - 1 : ℕ) : ℝ) * L) -
              (2 * (m : ℝ)) * (1 + δ₂ / 2) * Real.log L := by
        dsimp only [cSlope, cLog]; ring
      rw [h_id]
      linarith only [habs1, hlin_comb]
    linarith only [hL_ge_lin, hcomb]
  have hu_ge1 : 1 ≤ u := by
    have hlogρ_nonneg : 0 ≤ Real.log ρ₀ := Real.log_nonneg hρ₀.le
    have hprod_nn : 0 ≤ (1 - δ₂) * Real.log ρ₀ := mul_nonneg h1δ_pos.le hlogρ_nonneg
    have hlogu_ge1 : 1 ≤ Real.log u := by linarith only [hlog_u_sub1, hprod_nn]
    exact (Real.one_le_exp zero_le_one).trans
      ((Real.exp_le_exp.mpr hlogu_ge1).trans_eq (Real.exp_log hu_pos))
  let v := ((1 - δ₂) * (ρ₀ * μ₀)) / regAdaptiveEdgeEstimator D ω
  have hv_ge_u : u ≤ v := by
    dsimp only [u, v]
    have hrew : (1 - δ₂) * ρ₀ * μ₀ = (1 - δ₂) * (ρ₀ * μ₀) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (mul_nonneg h1δ_pos.le (mul_nonneg hρ₀_pos.le hμ₀_pos.le))
      hreg_pos hreg_le_2freg
  have hv_ge1 : 1 ≤ v := hu_ge1.trans hv_ge_u
  have hdiv_ge_v : v ≤ subEdgeCount D ω / regAdaptiveEdgeEstimator D ω :=
    div_le_div_of_nonneg_right hsub_ge hreg_pos.le
  have hkl_mono : klRate (v - 1) ≤
      klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0) :=
    monotoneOn_klRate_Ici (sub_nonneg.mpr hv_ge1) (le_max_right _ _)
      (le_max_of_le_left (sub_le_sub_right hdiv_ge_v 1))
  have hkl_v : (1 - δ₂) * (ρ₀ * μ₀) * (Real.log u - 1) ≤
      regAdaptiveEdgeEstimator D ω * klRate (v - 1) := by
    rw [klRate_apply, sub_add_cancel]
    have hlog_vu : Real.log u ≤ Real.log v := Real.log_le_log hu_pos hv_ge_u
    have hav : regAdaptiveEdgeEstimator D ω * v = (1 - δ₂) * (ρ₀ * μ₀) :=
      mul_div_cancel₀ _ hreg_pos.ne'
    have h1 : (1 - δ₂) * (ρ₀ * μ₀) * (Real.log u - 1) ≤
        (1 - δ₂) * (ρ₀ * μ₀) * (Real.log v - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_vu])
        (mul_nonneg h1δ_pos.le (mul_nonneg hρ₀_pos.le hμ₀_pos.le))
    have h2 :
        (1 - δ₂) * (ρ₀ * μ₀) * (Real.log v - 1) =
          regAdaptiveEdgeEstimator D ω * (v * Real.log v - v) := by
      rw [← hav]; ring
    have h3 : regAdaptiveEdgeEstimator D ω * (v * Real.log v - v) ≤
        regAdaptiveEdgeEstimator D ω * (v * Real.log v - (v - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only) hreg_pos.le
    exact h1.trans (h2.trans_le h3)
  have hkl_ρ₀ : klRate (ρ₀ - 1) ≤ ρ₀ * Real.log ρ₀ := by
    rw [klRate_apply, sub_add_cancel]; linarith only [hρ₀]
  have hconst_ge : 1 + ε / 3 ≤ (1 - δ₂) ^ 2 * (1 + ε₁) := by
    have hsq_ge : 1 - 2 * δ₂ ≤ (1 - δ₂) ^ 2 := by
      have hsq : 0 ≤ δ₂ ^ 2 := sq_nonneg δ₂
      have hid : (1 - δ₂) ^ 2 = 1 - 2 * δ₂ + δ₂ ^ 2 := by ring
      linarith only [hsq, hid]
    have hprod_ge : (1 - 2 * δ₂) * (1 + ε₁) ≤ (1 - δ₂) ^ 2 * (1 + ε₁) :=
      mul_le_mul_of_nonneg_right hsq_ge h1ε₁_pos.le
    have h2δ_le : 2 * δ₂ * (1 + ε₁) ≤ ε / 3 := by
      have h1 : δ₂ * (12 * (1 + ε)) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ₂_eps
      have h2 : 1 + ε₁ ≤ 1 + ε := by dsimp only [ε₁]; linarith only [hε0]
      have h3 : δ₂ * (1 + ε₁) ≤ δ₂ * (1 + ε) := mul_le_mul_of_nonneg_left h2 hδ₂_pos.le
      calc
        2 * δ₂ * (1 + ε₁) = 2 * (δ₂ * (1 + ε₁)) := by ring
        _ ≤ 2 * (δ₂ * (1 + ε)) := mul_le_mul_of_nonneg_left h3 zero_le_two
        _ = (δ₂ * (12 * (1 + ε))) / 6 := by ring
        _ ≤ ε / 6 := div_le_div_of_nonneg_right h1 (by norm_num)
        _ ≤ ε / 3 := by linarith only [hε0]
    have hexp : (1 - 2 * δ₂) * (1 + ε₁) = 1 + ε₁ - 2 * δ₂ * (1 + ε₁) := by ring
    change 1 + ε / 3 ≤ _
    have hε1' : ε₁ = 5 / 6 * ε := rfl
    linarith only [hprod_ge, h2δ_le, hexp, hε1', hε0]
  have hnum_ge : (1 + ε / 3) * ((D.card : ℝ) * L) ≤
      regAdaptiveEdgeEstimator D ω *
        klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0) := by
    have h1 : (1 + ε / 3) * ((D.card : ℝ) * L) ≤
        (1 - δ₂) ^ 2 * (μ₀ * (ρ₀ * Real.log ρ₀)) := by
      calc
        (1 + ε / 3) * ((D.card : ℝ) * L)
          ≤ ((1 - δ₂) ^ 2 * (1 + ε₁)) * ((D.card : ℝ) * L) :=
              mul_le_mul_of_nonneg_right hconst_ge hden_pos.le
        _ = (1 - δ₂) ^ 2 * ((1 + ε₁) * ((D.card : ℝ) * L)) := by ring
        _ ≤ (1 - δ₂) ^ 2 * (μ₀ * klRate (ρ₀ - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hsig_eq : maxSubsetSignalRatio p S = μ₀ / ((D.card : ℝ) * L) := by
                rw [← subsetSignalRatio_optimalSignalSubset p S]
                exact subsetSignalRatio_eq_nullExpectedEdges_div p hmD
              rw [hsig_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hCond3_1'
              exact hCond3_1'
        _ ≤ (1 - δ₂) ^ 2 * (μ₀ * (ρ₀ * Real.log ρ₀)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_ρ₀ hμ₀_pos.le) (sq_nonneg _)
    have h2 : (1 - δ₂) ^ 2 * (μ₀ * (ρ₀ * Real.log ρ₀)) ≤
        (1 - δ₂) * (ρ₀ * μ₀) * (Real.log u - 1) := by
      calc
        (1 - δ₂) ^ 2 * (μ₀ * (ρ₀ * Real.log ρ₀))
          = (1 - δ₂) * (ρ₀ * μ₀) * ((1 - δ₂) * Real.log ρ₀) := by ring
        _ ≤ (1 - δ₂) * (ρ₀ * μ₀) * (Real.log u - 1) :=
              mul_le_mul_of_nonneg_left hlog_u_sub1
                (mul_nonneg h1δ_pos.le (mul_nonneg hρ₀_pos.le hμ₀_pos.le))
    exact h1.trans (h2.trans (hkl_v.trans (mul_le_mul_of_nonneg_left hkl_mono hreg_pos.le)))
  rw [adaptiveSubsetScanStat_def, le_div_iff₀ hden_pos]
  exact hnum_ge

/-- **Asymptotic power of the adaptive scan test** (Theorem 3.1 of Yuan–Shang,
`main.tex:387–391`, with uniform signal separation): under rank-1 null heterogeneity
(`RankOneHeterogeneityCond`), $n_k = o(N_k)$, uniform signal separation $1 + c \le \rho_{k, S}$
($c > 0$), $\min_{|S| = n_k} \rho_{k, S} \mathbb{E}_0[A_{D^*_S}] \to \infty$, and the
above-boundary signal condition `hCond3`, the adaptive scan test $\widehat{T}_{n_k}$ at threshold
$1 + \epsilon / 3$ is asymptotically powerful. -/
theorem thm3_adaptiveScanTest_asymptotically_powerful {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {δm : ℝ}
    (hn : ∀ k, m ≤ n k ∧ n k < N k) (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges m S, ρ k S * (rankOneProb (m := m) (W k) e : ℝ) ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hρ_sep : ∀ k (S : Finset (Fin (N k))), S.card = n k → 1 + c ≤ ρ k S)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (hSignal : Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := m) (W k))
        (optimalSignalSubset (rankOneProb (m := m) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε0 : 0 < ε)
    (hCond3 : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := m) (W k)) S * klRate (ρ k S - 1)) :
    IsAsymptoticallyPowerful (fun k ↦ rankOneProb (m := m) (W k)) n ρ
      (fun k ↦ adaptiveScanTest (n k) (1 + ε / 3)) := by
  rw [isAsymptoticallyPowerful_iff]
  have hm1 : 1 ≤ m := by omega
  let p := fun k ↦ rankOneProb (m := m) (W k)
  -- Step 1: Adaptive Type I error tends to 0
  have hTypeI :=
    rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero hm W hn hn_top hnoN hRank1 hε0
  -- Step 2: Worst-case adaptive Type II error tends to 0
  have hexists_S : ∀ k, ∃ S : Finset (Fin (N k)), S.card = n k ∧
      maxTypeIIError (p k) (n k) (ρ k) (adaptiveScanTest (n k) (1 + ε / 3)) =
        (plantedMeasure (p k) S (ρ k S)).real {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 0} := by
    intro k
    rcases Finset.exists_subset_card_eq
      (by simp [(hn k).2.le] : n k ≤ (Finset.univ : Finset (Fin (N k))).card) with ⟨S₀, _, hS₀⟩
    let A := (fun S : Finset (Fin (N k)) ↦
      (plantedMeasure (p k) S (ρ k S)).real {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 0}) ''
      {S : Finset (Fin (N k)) | S.card = n k}
    rcases (Set.toFinite A).isCompact.sSup_mem ⟨_, ⟨S₀, hS₀, rfl⟩⟩ with ⟨S, hS, hEq⟩
    refine ⟨S, hS, ?_⟩
    rw [maxTypeIIError_def]
    exact hEq.symm
  choose S_max hS_card hS_eq using hexists_S
  let ε₁ : ℝ := (5 / 6) * ε
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
  let c₁ : ℝ := (1 - Real.sqrt ((1 + ε₁ / 2) / (1 + ε₁))) ^ 2 / 8
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have h1 : (1 + ε₁ / 2) / (1 + ε₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : Real.sqrt ((1 + ε₁ / 2) / (1 + ε₁)) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by positivity) h1
    exact div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  let δ₂ : ℝ := min (1 / 2) (min (c / (2 * (1 + c))) (ε / (12 * (1 + ε))))
  have hδ₂_pos : 0 < δ₂ :=
    lt_min (by norm_num) (lt_min (div_pos hc (by positivity)) (div_pos hε0 (by positivity)))
  have hδ₂_half : δ₂ ≤ 1 / 2 := min_le_left _ _
  have hδ₂_lt1 : δ₂ < 1 := hδ₂_half.trans_lt (by norm_num)
  have hδ₂_c : δ₂ ≤ c / (2 * (1 + c)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂_eps : δ₂ ≤ ε / (12 * (1 + ε)) := (min_le_right _ _).trans (min_le_right _ _)
  let c₂ : ℝ := δ₂ ^ 2 / 2
  have hc₂_pos : 0 < c₂ := div_pos (sq_pos_of_pos hδ₂_pos) (by norm_num)
  let α : ℝ := (1 + ε / 3) / (1 + ε₁ / 2)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    rw [div_lt_one (by positivity)]
    dsimp only [ε₁]; linarith
  let β : ℝ := Real.sqrt α
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hα_pos
  have hβ_lt1 : β < 1 := by simpa using Real.sqrt_lt_sqrt hα_pos.le hα_lt1
  have hβ_sq : β ^ 2 = α := Real.sq_sqrt hα_pos.le
  let τ₁ : ℝ :=
    min (1 / 2) (min ((1 - β) / 2) (min ((1 - β) * (c / 2) / (2 + c)) ((1 - δ₂) / 2)))
  have hτ₁_pos : 0 < τ₁ := by
    refine lt_min (by norm_num) (lt_min (by linarith) (lt_min ?_ (by linarith)))
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hcons1 := rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at hm W ρ hn hn_top hnoN
    hRank1 hρ S_max hS_card hτ₁_pos
  let sigInf : ℕ → ℝ := fun k ↦ sInf ((fun S ↦ ρ k S *
    nullExpectedEdges (p k) (optimalSignalSubset (p k) S)) ''
    {S : Finset (Fin (N k)) | S.card = n k})
  have hNoN_atTop : Filter.Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ k in Filter.atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦
        div_pos (Nat.cast_pos.mpr (hm1.trans (hn k).1))
          (Nat.cast_pos.mpr (by have := (hn k).2; omega))
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)).congr
      fun k ↦ inv_div (n k : ℝ) (N k : ℝ)
  have hlog_atTop :
      Filter.Tendsto (fun k ↦ (1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)))
        Filter.atTop Filter.atTop := by
    have hc_pos : 0 < (1 + ε₁) * (m : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hm1)
    simpa [mul_assoc] using (Real.tendsto_log_atTop.comp hNoN_atTop).const_mul_atTop hc_pos
  have hmin_atTop :
      Filter.Tendsto (fun k ↦
          min ((1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))
        Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ by
      filter_upwards [Filter.tendsto_atTop.mp hlog_atTop M, Filter.tendsto_atTop.mp hSignal M] with
        k hk1 hk2
      exact le_min hk1 hk2
  have hexp1_tendsto :
      Filter.Tendsto (fun k ↦
          Real.exp (-(c₁ * min ((1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))))
        Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hmin_atTop.const_mul_atTop hc₁_pos))
  have hexp2_tendsto :
      Filter.Tendsto (fun k ↦ Real.exp (-(c₂ * sigInf k))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hSignal.const_mul_atTop hc₂_pos))
  have hCond3_1_all : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + ε₁ ≤ maxSubsetSignalRatio (p k) S * klRate (ρ k S - 1) := fun k S hS ↦
    (by dsimp only [ε₁]; linarith : 1 + ε₁ ≤ 1 + ε).trans (hCond3 k S hS)
  have hFloorEvent :=
    eventually_adaptiveSubsetScanStat_ge_of_nullExpectedEdges_lt_regFloorVal hm W ρ hn hn_top
      hnoN hRank1 hρ τ₁ hε0 hδ₂_pos (le_min hδ₂_half hδ₂_eps) hCond3_1_all
  have hTypeII :
      Filter.Tendsto (fun k ↦ maxTypeIIError (p k) (n k) (ρ k) (adaptiveScanTest (n k) (1 + ε / 3)))
        Filter.atTop (nhds 0) := by
    have hsum1 : Filter.Tendsto (fun k ↦
        ((plantedMeasure (p k) (S_max k) (ρ k (S_max k))).real {ω |
          |adaptiveEdgeEstimator (optimalSignalSubset (p k) (S_max k)) ω /
            nullExpectedEdges (p k) (optimalSignalSubset (p k) (S_max k)) - 1| > τ₁} +
        Real.exp
          (-(c₁ * min ((1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k)))) +
        Real.exp (-(c₂ * sigInf k)))
        Filter.atTop (nhds 0) := by
      have h1 := (hcons1.add hexp1_tendsto).add hexp2_tendsto
      rwa [add_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun k ↦ maxTypeIIError_nonneg (p k) (n k) (ρ k) _)
      ?_ hsum1
    filter_upwards [hFloorEvent] with k hfl_ev
    rw [hS_eq k]
    let S := S_max k
    have hS : S.card = n k := hS_card k
    let D := optimalSignalSubset (p k) S
    have hDn : D.card ≤ n k := hS ▸ optimalSignalSubset_card_le (p k) S
    have hCond3_1 : 1 + ε₁ ≤ maxSubsetSignalRatio (p k) S * klRate (ρ k S - 1) :=
      hCond3_1_all k S hS
    have hkl_pos : 0 < klRate (ρ k S - 1) := klRate_pos (by linarith [(hρ k S hS).1])
    have hmax_pos : 0 < maxSubsetSignalRatio (p k) S := by
      by_contra hle
      push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle hkl_pos.le]
    rcases card_optimalSignalSubset_ge_m (p k) hmax_pos with ⟨hmD, hDN, hexp_pos⟩
    have hsub : {ω : HypergraphSample m (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 0} ⊆
        ({ω | |adaptiveEdgeEstimator D ω / nullExpectedEdges (p k) D - 1| > τ₁} ∪
         {ω | subsetScanStat (p k) D ω < 1 + ε₁ / 2}) ∪
        {ω | subEdgeCount D ω ≤ (1 - δ₂) * (ρ k S * nullExpectedEdges (p k) D)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, adaptiveScanTest_eq_zero_iff] at hω
      have hAD_lt : adaptiveSubsetScanStat D ω < 1 + ε / 3 :=
        (le_adaptiveScanStat hDn ω).trans_lt hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, gt_iff_lt, not_or, not_lt, not_le] at hnot
      rcases hnot with ⟨⟨hcons_ok, hTD_ge⟩, hsub_gt⟩
      by_cases hfl : regFloorVal m (N k) D ≤ nullExpectedEdges (p k) D
      · have habs := abs_le.mp hcons_ok
        have hτ₁_half : τ₁ ≤ 1 / 2 := min_le_left _ _
        have hτ₁_β : τ₁ ≤ (1 - β) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hτ₁_c : τ₁ ≤ (1 - β) * (c / 2) / (2 + c) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hest_pos : 0 < adaptiveEdgeEstimator D ω :=
          (mul_pos (by norm_num) hexp_pos).trans_le
            ((le_div_iff₀ hexp_pos).mp
              (by linarith [habs.1] :
                1 / 2 ≤ adaptiveEdgeEstimator D ω / nullExpectedEdges (p k) D))
        have hreg_pos : 0 < regAdaptiveEdgeEstimator D ω :=
          hest_pos.trans_le (adaptiveEdgeEstimator_le_regAdaptiveEdgeEstimator D ω)
        have hreg_le : regAdaptiveEdgeEstimator D ω ≤ (1 + τ₁) * nullExpectedEdges (p k) D := by
          rw [regAdaptiveEdgeEstimator_def]
          rw [regFloorVal_def] at hfl
          exact max_le ((div_le_iff₀ hexp_pos).mp (by linarith [habs.2]))
            (hfl.trans (by nlinarith [hτ₁_pos, hexp_pos]))
        have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hmD)
        let L := Real.log ((N k : ℝ) / (D.card : ℝ))
        have hlog_pos : 0 < L :=
          Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
        have hden_pos : 0 < (D.card : ℝ) * L := mul_pos hD_pos hlog_pos
        let μ₀ := nullExpectedEdges (p k) D
        let μ₁ := (1 + τ₁) * μ₀
        have hμ₁_pos : 0 < μ₁ := mul_pos (by linarith) hexp_pos
        let y := subEdgeCount D ω / μ₀
        let u := y - 1
        have hρ_low : 1 + c / 2 ≤ (1 - δ₂) * ρ k S := by
          have h1 : δ₂ * (2 * (1 + c)) ≤ c := (le_div_iff₀ (by positivity)).mp hδ₂_c
          have h2 : (1 - δ₂) * (1 + c) ≤ (1 - δ₂) * ρ k S :=
            mul_le_mul_of_nonneg_left (hρ_sep k S hS) (by linarith only [hδ₂_lt1])
          nlinarith only [h1, h2]
        have hy_gt : 1 + c / 2 < y := by
          have h1 : (1 + c / 2) * μ₀ < subEdgeCount D ω :=
            (mul_le_mul_of_nonneg_right hρ_low hexp_pos.le).trans_lt
              (by simpa [mul_assoc] using hsub_gt)
          exact (lt_div_iff₀ hexp_pos).mpr h1
        have hu_gt : c / 2 < u := by dsimp only [u]; linarith only [hy_gt]
        have hu_pos : 0 < u := by linarith only [hu_gt, hc]
        have hβu_le : 1 + β * u ≤ subEdgeCount D ω / μ₁ := by
          have hdiv_eq : subEdgeCount D ω / μ₁ = y / (1 + τ₁) := by
            dsimp only [y, μ₁]; rw [mul_comm (1 + τ₁) μ₀, ← div_div]
          rw [hdiv_eq, le_div_iff₀ (by linarith only [hτ₁_pos])]
          have hy_eq : y = 1 + u := by dsimp only [u]; ring
          rw [hy_eq]
          have hτ_c_mul : τ₁ * (2 + c) ≤ (1 - β) * (c / 2) :=
            (le_div_iff₀ (by linarith only [hc])).mp hτ₁_c
          have hτ_u_mul : τ₁ * (u - c / 2) ≤ ((1 - β) / 2) * (u - c / 2) :=
            mul_le_mul_of_nonneg_right hτ₁_β (by linarith only [hu_gt])
          have hβ_lt : β * u ≤ u := mul_le_of_le_one_left hu_pos.le hβ_lt1.le
          have hτ_lin : τ₁ * (1 + u) ≤ (1 - β) * u := by
            have hsplit : τ₁ * (1 + u) = τ₁ * ((2 + c) / 2) + τ₁ * (u - c / 2) := by ring
            have hhalf_c :
                τ₁ * ((2 + c) / 2) ≤ ((1 - β) / 2) * (c / 2) := by linarith only [hτ_c_mul]
            have halg_u :
                ((1 - β) / 2) * (c / 2) + ((1 - β) / 2) * (u - c / 2) = ((1 - β) / 2) * u := by
              ring
            have hhalf_le : ((1 - β) / 2) * u ≤ (1 - β) * u := by nlinarith only [hβ_lt1, hu_pos]
            linarith only [hsplit, hhalf_c, hτ_u_mul, halg_u, hhalf_le]
          have hexp_mul :
              (1 + β * u) * (1 + τ₁) =
                1 + u + τ₁ * (1 + u) - (1 - β) * u - τ₁ * (u - β * u) := by ring
          have hnonneg_tail : 0 ≤ τ₁ * (u - β * u) :=
            mul_nonneg hτ₁_pos.le (by linarith only [hβ_lt])
          linarith only [hexp_mul, hτ_lin, hnonneg_tail]
        have hkl_step1 :
            α * klRate (max (y - 1) 0) ≤ klRate (max (subEdgeCount D ω / μ₁ - 1) 0) := by
          have hmax_y : max (y - 1) 0 = u := max_eq_left hu_pos.le
          rw [hmax_y, ← hβ_sq]
          exact (sq_mul_klRate_le_klRate_mul hβ_pos.le hβ_lt1.le hu_pos.le).trans
            (monotoneOn_klRate_Ici (mul_nonneg hβ_pos.le hu_pos.le) (le_max_right _ _)
              (le_max_of_le_left (by linarith)))
        have hkl_step2 :
            (1 + ε / 3) * ((D.card : ℝ) * L) ≤
              regAdaptiveEdgeEstimator D ω *
                klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0) := by
          have hTD_mul :
              (1 + ε₁ / 2) * ((D.card : ℝ) * L) ≤ μ₀ * klRate (max (y - 1) 0) := by
            rw [subsetScanStat_eq_nullExpectedEdges_mul_klRate_div (p k) hmD ω,
              le_div_iff₀ hden_pos] at hTD_ge
            exact hTD_ge
          have hne : 1 + ε₁ / 2 ≠ 0 := by positivity
          have hα_mul :
              (1 + ε / 3) * ((D.card : ℝ) * L) =
                α * ((1 + ε₁ / 2) * ((D.card : ℝ) * L)) := by
            dsimp only [α]
            field_simp [hne]
          calc
            (1 + ε / 3) * ((D.card : ℝ) * L)
              = α * ((1 + ε₁ / 2) * ((D.card : ℝ) * L)) := hα_mul
            _ ≤ α * (μ₀ * klRate (max (y - 1) 0)) :=
                mul_le_mul_of_nonneg_left hTD_mul hα_pos.le
            _ = μ₀ * (α * klRate (max (y - 1) 0)) := by ring
            _ ≤ μ₀ * klRate (max (subEdgeCount D ω / μ₁ - 1) 0) :=
                mul_le_mul_of_nonneg_left hkl_step1 hexp_pos.le
            _ ≤ μ₁ * klRate (max (subEdgeCount D ω / μ₁ - 1) 0) :=
                mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_left hexp_pos.le (by linarith [hτ₁_pos]))
                  (klRate_nonneg (le_max_right _ _))
            _ ≤ regAdaptiveEdgeEstimator D ω *
                  klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0) :=
                antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω)
                  hreg_pos hreg_le
        have hAD_ge : 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω := by
          rw [adaptiveSubsetScanStat_def, le_div_iff₀ hden_pos]
          exact hkl_step2
        linarith
      · push Not at hfl
        have hcons_min :
            |adaptiveEdgeEstimator D ω / nullExpectedEdges (p k) D - 1| ≤ min (1 / 2) τ₁ :=
          le_min (hcons_ok.trans (min_le_left _ _)) hcons_ok
        have hAD_ge := hfl_ev S hS ω hfl hcons_min hsub_gt.le
        linarith
    have hinf_le : sigInf k ≤ ρ k S * nullExpectedEdges (p k) D := by
      refine csInf_le ⟨0, ?_⟩ ⟨S, hS, rfl⟩
      rintro _ ⟨S', hS', rfl⟩
      exact mul_nonneg (by linarith [(hρ k S' hS').1]) (nullExpectedEdges_nonneg (p k) _)
    have hS_bound1 := plantedMeasure_real_subsetScanStat_optimalSignalSubset_lt_le_exp (p k) hm1 hS
      (hn k).2 (hρ k S hS).1 (hρ k S hS).2 hε₁_pos hCond3_1
    have hexp1_le : (plantedMeasure (p k) S (ρ k S)).real
        {ω | subsetScanStat (p k) D ω < 1 + ε₁ / 2} ≤
        Real.exp
          (-(c₁ * min ((1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) (sigInf k))) := by
      refine hS_bound1.trans (Real.exp_le_exp.mpr ?_)
      have hmin_le :=
        min_le_min_left ((1 + ε₁) * (m : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) hinf_le
      have := mul_le_mul_of_nonneg_left hmin_le hc₁_pos.le
      dsimp only [c₁] at this ⊢; linarith
    have hS_bound2 := plantedMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate (p k)
      (optimalSignalSubset_subset (p k) S) (by linarith [(hρ k S hS).1]) (hρ k S hS).2
      hδ₂_pos.le hδ₂_lt1
    have hexp2_le : (plantedMeasure (p k) S (ρ k S)).real
        {ω | subEdgeCount D ω ≤ (1 - δ₂) * (ρ k S * nullExpectedEdges (p k) D)} ≤
        Real.exp (-(c₂ * sigInf k)) := by
      refine hS_bound2.trans (Real.exp_le_exp.mpr ?_)
      have hkl_neg : c₂ ≤ klRate (-δ₂) := sq_div_two_le_klRate_neg hδ₂_pos.le hδ₂_lt1
      have h1 : c₂ * sigInf k ≤ ρ k S * nullExpectedEdges (p k) D * klRate (-δ₂) := by
        calc
          c₂ * sigInf k ≤ c₂ * (ρ k S * nullExpectedEdges (p k) D) :=
              mul_le_mul_of_nonneg_left hinf_le hc₂_pos.le
          _ ≤ klRate (-δ₂) * (ρ k S * nullExpectedEdges (p k) D) :=
              mul_le_mul_of_nonneg_right hkl_neg (mul_nonneg (by linarith [(hρ k S hS).1])
                (nullExpectedEdges_nonneg (p k) _))
          _ = ρ k S * nullExpectedEdges (p k) D * klRate (-δ₂) := by ring
      linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add_right hexp1_le _)) hexp2_le)
  simpa [testRisk_def] using hTypeI.add hTypeII

/-- **Concrete $3$-uniform intended-domain witness**: exhibits an explicit sequence of
$3$-uniform rank-1 random hypergraph models ($m = 3$, $N_k = (k + 500)^4$, $n_k = k + 500$,
$W_{k, i} = 1 / (k + 500)$, $\delta_3 = 1 / 2$, $\rho_{k, S} = (k + 500)^3$)
jointly satisfying all standing rank-1 heterogeneity, uniform separation,
signal-strength, and above-boundary conditions of `thm3_adaptiveScanTest_asymptotically_powerful`,
and therefore achieving asymptotic power `IsAsymptoticallyPowerful` for every
$\varepsilon \in (0, 1)$. -/
theorem exists_detectable_hypergraph_model_m3 :
    ∃ (N n : ℕ → ℕ) (W : ∀ k, Fin (N k) → unitInterval) (δm : ℝ)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ) (c : ℝ),
      (∀ k, 3 ≤ n k ∧ n k < N k) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0) ∧
      RankOneHeterogeneityCond (m := 3) W n δm ∧
      (0 < c ∧ ∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 + c ≤ ρ k S ∧ ∀ e ∈ subHyperedges 3 S, ρ k S * (rankOneProb (m := 3) (W k) e : ℝ) ≤ 1) ∧
      Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
        nullExpectedEdges (rankOneProb (m := 3) (W k))
          (optimalSignalSubset (rankOneProb (m := 3) (W k)) S)) ''
        {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ k (S : Finset (Fin (N k))), S.card = n k →
          1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1)) ∧
        IsAsymptoticallyPowerful (fun k ↦ rankOneProb (m := 3) (W k)) n ρ
          (fun k ↦ adaptiveScanTest (n k) (1 + ε / 3))) := by
  let n : ℕ → ℕ := fun k ↦ k + 500
  let N : ℕ → ℕ := fun k ↦ (k + 500) ^ 4
  let wVal : ℕ → unitInterval := fun k ↦
    ⟨1 / ((k : ℝ) + 500),
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩⟩
  let W : ∀ k, Fin (N k) → unitInterval := fun k _ ↦ wVal k
  let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ ((k : ℝ) + 500) ^ 3
  have hn_cast : ∀ k, (n k : ℝ) = (k : ℝ) + 500 := fun k ↦ by dsimp [n]; push_cast; ring
  have hN_cast : ∀ k, (N k : ℝ) = ((k : ℝ) + 500) ^ 4 := fun k ↦ by dsimp [N]; push_cast; ring
  have hwMin_eq : ∀ k, wMin (W k) = 1 / ((k : ℝ) + 500) := fun k ↦ by
    have hN : 0 < N k := by dsimp [N]; positivity
    have hi₀ : (1 / ((k : ℝ) + 500)) ∈ Set.range (fun i : Fin (N k) ↦ (W k i : ℝ)) :=
      Set.mem_range_self ⟨0, hN⟩
    rw [wMin_def]
    refine le_antisymm (csInf_le (Set.toFinite _).bddBelow hi₀) (le_csInf ⟨_, hi₀⟩ ?_)
    rintro _ ⟨_, rfl⟩; exact le_rfl
  have hwMax_eq : ∀ k, wMax (W k) = 1 / ((k : ℝ) + 500) := fun k ↦ by
    have hN : 0 < N k := by dsimp [N]; positivity
    have hi₀ : (1 / ((k : ℝ) + 500)) ∈ Set.range (fun i : Fin (N k) ↦ (W k i : ℝ)) :=
      Set.mem_range_self ⟨0, hN⟩
    rw [wMax_def]
    refine le_antisymm (csSup_le ⟨_, hi₀⟩ ?_) (le_csSup (Set.toFinite _).bddAbove hi₀)
    rintro _ ⟨_, rfl⟩; exact le_rfl
  have hn_top : Filter.Tendsto n Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ by dsimp [n]; omega⟩
  have hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0) := by
    have hEq : (fun k ↦ (n k : ℝ) / (N k : ℝ)) = fun k : ℕ ↦ 1 / ((k : ℝ) + 500) ^ 3 := by
      ext k; rw [hn_cast, hN_cast]; field_simp [show (k : ℝ) + 500 ≠ 0 by positivity]
    rw [hEq]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_right atTop 500 tendsto_natCast_atTop_atTop))
  have hRank1 : RankOneHeterogeneityCond (m := 3) W n (1 / 2) := by
    rw [rankOneHeterogeneityCond_def]
    have hNotEven : ¬Even 3 := by decide
    refine ⟨by simp [hNotEven]; norm_num,
      Eventually.of_forall fun k ↦ by rw [hwMin_eq k]; positivity, ?_⟩
    have hbound :
        Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 500) ^ (3 / 4 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          (Filter.tendsto_atTop_add_const_right atTop 500 tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) ?_ hbound
    · rw [hwMin_eq k, hwMax_eq k]
      have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
      have hN_pos : (0 : ℝ) < (N k : ℝ) := by rw [hN_cast]; positivity
      exact div_nonneg (by positivity)
        (le_min (Real.rpow_nonneg hn_pos.le _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hN_pos.le hn_pos.le) _)))
    refine Eventually.of_forall fun k ↦ ?_
    rw [hwMin_eq k, hwMax_eq k]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 500 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hNn_eq : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 500) ^ 3 := by
      rw [hN_cast, hn_cast]; field_simp [show (k : ℝ) + 500 ≠ 0 by positivity]
    rw [hNn_eq, hn_cast, div_self (by positivity), one_pow]
    push_cast
    rw [show (3 : ℝ) / ((3 : ℝ) + 1) = 3 / 4 by norm_num,
      show (3 : ℝ) - 1 - 1 / 2 = 3 / 2 by norm_num]
    have hmin_ge :
        ((k : ℝ) + 500) ^ (3 / 4 : ℝ) ≤
          min (((k : ℝ) + 500) ^ (3 / 4 : ℝ))
            ((1 / ((k : ℝ) + 500)) ^ 3 * (((k : ℝ) + 500) ^ 3) ^ (3 / 2 : ℝ)) := by
      refine le_min le_rfl ?_
      have hpos : 0 < (k : ℝ) + 500 := by positivity
      calc
        ((k : ℝ) + 500) ^ (3 / 4 : ℝ)
          ≤ ((k : ℝ) + 500) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (1 / ((k : ℝ) + 500)) ^ 3 * (((k : ℝ) + 500) ^ 3) ^ (3 / 2 : ℝ) := by
            have h1 : (((k : ℝ) + 500) ^ 3) ^ (3 / 2 : ℝ) = ((k : ℝ) + 500) ^ (9 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((k : ℝ) + 500) 3, ← Real.rpow_mul hpos.le]; norm_num
            rw [h1, one_div, inv_pow, ← Real.rpow_natCast ((k : ℝ) + 500) 3,
              ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
            norm_num
    have hpos34 : 0 < ((k : ℝ) + 500) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) (3 / 4 : ℝ)
    exact div_le_div_of_nonneg_left zero_le_one hpos34 hmin_ge
  have hchoose3 : ∀ x : ℕ, x.choose 3 * 6 = x * (x - 1) * (x - 2) := by
    intro x
    have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
    have hfact : (3 : ℕ).factorial = 6 := by decide
    rw [hfact] at hdf
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
    calc
      x.choose 3 * 6 = 6 * x.choose 3 := mul_comm _ _
      _ = (x - 2) * ((x - 1) * x) := hdf.symm
      _ = x * (x - 1) * (x - 2) := by ring
  have hlog_ge_499 : ∀ k : ℕ, 499 / 500 ≤ Real.log ((k : ℝ) + 500) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 500 := by positivity
    have hk500 : (500 : ℝ) ≤ (k : ℝ) + 500 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_le : ((k : ℝ) + 500)⁻¹ ≤ 1 / 500 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 500) hk500).trans_eq (by norm_num)
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hk_pos)
    rw [Real.log_inv] at h1
    linarith
  have hρ_sep : ∀ k (S : Finset (Fin (N k))), S.card = n k → 1 + (1 : ℝ) ≤ ρ k S := by
    intro k S _
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 500 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [ρ]
    exact (by norm_num : (1 : ℝ) + 1 ≤ 2).trans
      (hk2.trans (le_self_pow₀ (by linarith only [hk2]) (by decide : 3 ≠ 0)))
  have hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges 3 S, ρ k S * (rankOneProb (m := 3) (W k) e : ℝ) ≤ 1 := by
    intro k S hS
    refine ⟨by linarith [hρ_sep k S hS], fun e _ ↦ ?_⟩
    dsimp only [ρ, W, wVal]
    rw [coe_rankOneProb]
    have hprod :
        (∏ _i ∈ (e : Finset (Fin (N k))), (1 / ((k : ℝ) + 500))) =
          (1 / ((k : ℝ) + 500)) ^ 3 := by
      rw [Finset.prod_const, card_coe_hyperedge]
    change ((k : ℝ) + 500) ^ 3 *
      (∏ _i ∈ (e : Finset (Fin (N k))), (1 / ((k : ℝ) + 500))) ≤ 1
    rw [hprod]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 500 := by positivity
    field_simp [hk_pos.ne']
    exact le_rfl
  have hexp_eval : ∀ k (D : Finset (Fin (N k))),
      nullExpectedEdges (rankOneProb (m := 3) (W k)) D =
        (D.card.choose 3 : ℝ) * (1 / ((k : ℝ) + 500)) ^ 3 := by
    intro k D
    rw [nullExpectedEdges_def]
    have hterm : ∀ e ∈ subHyperedges 3 D,
        (rankOneProb (m := 3) (W k) e : ℝ) = (1 / ((k : ℝ) + 500)) ^ 3 := by
      intro e _
      dsimp only [W, wVal]
      rw [coe_rankOneProb, Finset.prod_const, card_coe_hyperedge]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_subHyperedges, nsmul_eq_mul]
  have hCond3_all : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := by
    intro ε hε k S hS
    have hk_pos : (0 : ℝ) < (k : ℝ) + 500 := by positivity
    have hlog_k_pos : 0 < Real.log ((k : ℝ) + 500) := by linarith [hlog_ge_499 k]
    have hS3 : 3 ≤ S.card := by rw [hS]; dsimp [n]; omega
    have hmax_ge :
        (1 / 27 : ℝ) / (((k : ℝ) + 500) * (3 * Real.log ((k : ℝ) + 500))) ≤
          maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S := by
      rw [maxSubsetSignalRatio_def]
      have hsup := le_csSup
        ((S.powerset.finite_toSet.image (fun D : Finset (Fin (N k)) ↦
          subsetSignalRatio (rankOneProb (m := 3) (W k)) D)).bddAbove)
        (Set.mem_image_of_mem _ (Finset.mem_powerset.mpr Finset.Subset.rfl))
      refine le_trans ?_ hsup
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hS3, hexp_eval, hS, hn_cast, hN_cast]
      have hNn_eq : ((k : ℝ) + 500) ^ 4 / ((k : ℝ) + 500) = ((k : ℝ) + 500) ^ 3 := by
        field_simp [hk_pos.ne']
      rw [hNn_eq, Real.log_pow]
      push_cast
      have hch_ge : ((n k : ℝ) / 3) ^ 3 ≤ ((n k).choose 3 : ℝ) := by
        have h1 : 27 * ((n k).choose 3) ≥ (n k) ^ 3 := by
          have hc3 := hchoose3 (n k)
          have hnk500 : 500 ≤ n k := by dsimp only [n]; omega
          have hd1 : n k ≤ 2 * (n k - 1) := by omega
          have hd2 : n k ≤ 2 * (n k - 2) := by omega
          have hmul2 : 2 * (n k) ^ 3 ≤ 9 * ((n k).choose 3 * 6) := by
            calc
              2 * (n k) ^ 3 = 2 * (n k * n k * n k) := by ring
              _ ≤ 2 * (n k * (2 * (n k - 1)) * (2 * (n k - 2))) :=
                  Nat.mul_le_mul_left 2
                    (Nat.mul_le_mul (Nat.mul_le_mul_left (n k) hd1) hd2)
              _ = 8 * (n k * (n k - 1) * (n k - 2)) := by ring
              _ ≤ 9 * (n k * (n k - 1) * (n k - 2)) := Nat.mul_le_mul_right _ (by omega)
              _ = 9 * ((n k).choose 3 * 6) := by rw [hc3]
          omega
        have h2 : ((n k : ℝ) ^ 3) ≤ 27 * ((n k).choose 3 : ℝ) := by exact_mod_cast h1
        linarith only [h2, show ((n k : ℝ) / 3) ^ 3 = (n k : ℝ) ^ 3 / 27 by ring]
      rw [hn_cast] at hch_ge
      have hexp_ge27 : 1 / 27 ≤ ((n k).choose 3 : ℝ) * (1 / ((k : ℝ) + 500)) ^ 3 := by
        calc
          (1 / 27 : ℝ) = (((k : ℝ) + 500) / 3) ^ 3 * (1 / ((k : ℝ) + 500)) ^ 3 := by
            field_simp [hk_pos.ne']; ring
          _ ≤ ((n k).choose 3 : ℝ) * (1 / ((k : ℝ) + 500)) ^ 3 :=
            mul_le_mul_of_nonneg_right hch_ge (by positivity)
      exact div_le_div_of_nonneg_right hexp_ge27 (by positivity)
    have hkl_ge :
        ((k : ℝ) + 500) ^ 3 * Real.log ((k : ℝ) + 500) ≤ klRate (ρ k S - 1) := by
      dsimp only [ρ]
      rw [klRate_apply, sub_add_cancel, Real.log_pow]
      push_cast
      have h2log : 1 ≤ 2 * Real.log ((k : ℝ) + 500) := by linarith [hlog_ge_499 k]
      have hcube_pos : 0 < ((k : ℝ) + 500) ^ 3 := by positivity
      nlinarith
    have hprod_ge :
        ((k : ℝ) + 500) ^ 2 / 81 ≤
          maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := by
      have hden_pos : 0 < ((k : ℝ) + 500) * (3 * Real.log ((k : ℝ) + 500)) := by positivity
      have hmax_nn : 0 ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S :=
        le_trans (by positivity) hmax_ge
      calc
        ((k : ℝ) + 500) ^ 2 / 81
          = ((1 / 27 : ℝ) / (((k : ℝ) + 500) * (3 * Real.log ((k : ℝ) + 500)))) *
              (((k : ℝ) + 500) ^ 3 * Real.log ((k : ℝ) + 500)) := by
            field_simp [hk_pos.ne', (by positivity : (3 * Real.log ((k : ℝ) + 500)) ≠ 0)]; norm_num
        _ ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) :=
            mul_le_mul hmax_ge hkl_ge (by positivity) hmax_nn
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h500 : (2 : ℝ) ≤ ((k : ℝ) + 500) ^ 2 / 81 := by
      have hsq : (162 : ℝ) ≤ ((k : ℝ) + 500) ^ 2 := by nlinarith
      linarith
    linarith [hε.2]
  have hn_lt_N : ∀ k, 3 ≤ n k ∧ n k < N k := fun k ↦
    ⟨by dsimp only [n]; omega, by
      dsimp only [n, N]
      have hk3 : 2 ≤ (k + 500) ^ 3 := by
        have hsq : 1 ≤ (k + 500) ^ 2 := one_le_pow₀ (by omega : 1 ≤ k + 500)
        calc
          2 ≤ k + 500 := by omega
          _ = (k + 500) * 1 := by ring
          _ ≤ (k + 500) * (k + 500) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (k + 500) ^ 3 := by ring
      calc
        k + 500 < (k + 500) * 2 := by omega
        _ ≤ (k + 500) * (k + 500) ^ 3 := Nat.mul_le_mul_left _ hk3
        _ = (k + 500) ^ 4 := by ring⟩
  have hSignal : Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := 3) (W k))
        (optimalSignalSubset (rankOneProb (m := 3) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop := by
    have hk500 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 500) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right atTop (500 : ℝ) tendsto_natCast_atTop_atTop
    have hlower_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 500) ^ (1 / 4 : ℝ) - 2) ^ 3) / 6)
          Filter.atTop Filter.atTop := by
      have hrpow :
          Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 500) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop := by
        simpa [Function.comp_def] using
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hk500
      have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 500) ^ (1 / 4 : ℝ) - 2)
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right atTop (-2) hrpow
      have hpow3 :
          Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ) + 500) ^ (1 / 4 : ℝ) - 2) ^ 3)
            Filter.atTop Filter.atTop := by
        simpa [Function.comp_def] using (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp h1
      exact hpow3.atTop_div_const (by norm_num)
    refine Filter.tendsto_atTop_mono' _ ?_ hlower_tendsto
    filter_upwards [rank1lemma1_card_optimalSignalSubset_ge (by decide : 2 ≤ 3) W
      hn_lt_N hn_top hnoN hRank1] with k hcard
    rcases Finset.exists_subset_card_eq
      (by simp [(hn_lt_N k).2.le] : n k ≤ (Finset.univ : Finset (Fin (N k))).card) with ⟨S₀, _, hS₀⟩
    refine le_csInf ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    dsimp only
    let D := optimalSignalSubset (rankOneProb (m := 3) (W k)) S
    have hD_low : ((k : ℝ) + 500) ^ (1 / 4 : ℝ) ≤ (D.card : ℝ) := by
      have := hcard S hS
      rw [hn_cast] at this
      simpa [show (1 : ℝ) / ((3 : ℝ) + 1) = 1 / 4 by norm_num] using this
    have hD3 : 3 ≤ D.card := by
      have h2_le : (2 : ℝ) < ((k : ℝ) + 500) ^ (1 / 4 : ℝ) := by
        have h16 : (16 : ℝ) < (k : ℝ) + 500 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hlt := Real.rpow_lt_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) < 1 / 4)
        have h16_eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [h16_eq] at hlt
      have : (2 : ℝ) < (D.card : ℝ) := h2_le.trans_le hD_low
      exact_mod_cast (show 2 < D.card by exact_mod_cast this)
    rw [hexp_eval]
    dsimp only [ρ]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 500 := by positivity
    have hprod_id :
        ((k : ℝ) + 500) ^ 3 * ((D.card.choose 3 : ℝ) * (1 / ((k : ℝ) + 500)) ^ 3) =
          (D.card.choose 3 : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hprod_id]
    have hch_ge : (((D.card : ℝ) - 2) ^ 3) / 6 ≤ (D.card.choose 3 : ℝ) := by
      have h1 : 6 * (D.card.choose 3) ≥ (D.card - 2) ^ 3 := by
        have hc3 := hchoose3 D.card
        have hd1 : D.card - 2 ≤ D.card - 1 := by omega
        have hd2 : D.card - 2 ≤ D.card := by omega
        calc
          (D.card - 2) ^ 3 = (D.card - 2) * (D.card - 2) * (D.card - 2) := by ring
          _ ≤ D.card * (D.card - 1) * (D.card - 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul hd2 hd1) le_rfl
          _ = D.card.choose 3 * 6 := hc3.symm
          _ = 6 * D.card.choose 3 := by ring
      have h2 : ((D.card - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * (D.card.choose 3 : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 2 ≤ D.card), Nat.cast_ofNat] at h2
      linarith
    have hsub_nn : 0 ≤ ((k : ℝ) + 500) ^ (1 / 4 : ℝ) - 2 := by
      have h16 : (16 : ℝ) ≤ (k : ℝ) + 500 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hle := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h16_eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hsub_nn (by linarith) 3) (by norm_num)).trans hch_ge
  refine ⟨N, n, W, 1 / 2, ρ, 1, hn_lt_N, hn_top, hnoN, hRank1,
    ⟨zero_lt_one, fun k S hS ↦ ⟨hρ_sep k S hS, (hρ k S hS).2⟩⟩, hSignal, fun ε hε ↦ ?_⟩
  refine ⟨hCond3_all ε hε, ?_⟩
  exact thm3_adaptiveScanTest_asymptotically_powerful (by decide : 2 ≤ 3) W ρ
    hn_lt_N hn_top hρ zero_lt_one hρ_sep hnoN hRank1 hSignal hε.1 (hCond3_all ε hε)

end AdaptivePowerAndWitness

end Papers.arxiv_2104_04047
