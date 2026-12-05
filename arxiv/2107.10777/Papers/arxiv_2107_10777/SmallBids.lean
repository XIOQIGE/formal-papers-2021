module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.SmallBidsOptimality
public import Papers.arxiv_2107_10777.SingleValuedRun
public import Papers.arxiv_2107_10777.RankingRun

/-!
# Optimal Budget-Oblivious Algorithm for `SMALL` Adwords and Cross-Model Reductions

Worst-case fake-money bounds, asymptotic `(1 - 1/e - o(1))`-competitiveness of Algorithm
$\mathcal{A}_3$ on `SMALL` instances under `AdwordsNoSurpassing`,
exact cross-hierarchy reductions (Algorithm $\mathcal{A}_3 \to \mathcal{A}_2 \to \mathrm{RANKING}$,
`ms.tex` line 333; `Adwords.tex` line 49), and a contended, query-dependent coprime-bid (`{2, 5}`)
infinite `SMALL` witness with positive fake money (`Adwords.tex`, Section `\ref{sec.Alg-Small}`).

## Main declarations

- `svMatching_unit_eq_rankingEconRun`, `adwMatching_singleValued_eq_svMatching`,
  `adwMatching_unit_eq_rankingEconRun`.
- `adwFakeMoney_le_smallBidRatio_mul`, `adwFakeMoney_div_le_sum_div_le_smallBidRatio`.
- `adwSmall_expected_realMoney`, `adwSmall_expected_realMoney_ratio`,
  `adwSmall_expected_feasibleWeight`, `adwSmall_expected_feasibleWeight_ratio`.
- `adwSmall_tendsto_fakeMoney_ratio_zero`, `adwSmall_asymptotic_competitive`.
- `adwordsNoSurpassing_of_univ_fin2_queryOnly`, `adwSmallWitnessE`, `adwSmallWitnessBid`,
  `adwSmallWitnessB`, `adwSmallWitnessP`, `adwSmallWitnessArrival`, `adwSmallWitness_properties`,
  `adwSmallWitness_fakeMoney_pos`, `adwSmallWitness_asymptotic_competitive`.

## Source correspondence

- Cross-hierarchy reductions (`ms.tex`, line 333; `Adwords.tex`, line 49):
  `svMatching_unit_eq_rankingEconRun`, `adwMatching_singleValued_eq_svMatching`,
  `adwMatching_unit_eq_rankingEconRun`.
- `\label{sec.Alg-Small}`, `\label{thm.Adwords-small}` (`Adwords.tex`, lines 336–366):
  `adwFakeMoney_div_le_sum_div_le_smallBidRatio`, `adwSmall_expected_realMoney`,
  `adwSmall_tendsto_fakeMoney_ratio_zero`, `adwSmall_asymptotic_competitive`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

section CrossHierarchyReductions

/-- **Reduction $\mathcal{A}_2 \to \mathrm{RANKING}$ (`ms.tex`, line 333)**: on unit-bid,
unit-capacity instances (`b = 1`, `k = 1`), Algorithm $\mathcal{A}_2$ produces the exact same
matching as `rankingEconRun`. -/
theorem svMatching_unit_eq_rankingEconRun {B S : Type*} [Fintype B] [Fintype S] (tie : S → ℕ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (w : S → ℝ) :
    svMatching tie E (fun _ ↦ 1) (fun _ ↦ 1) w ρ = rankingEconRun tie w E ρ := by
  rw [ ← svMatchingAt_card, rankingEconRun_eq_rankingPrefixState]
  suffices h : ∀ (m : ℕ) (hm : m ≤ Fintype.card B),
      svMatchingAt tie E (fun _ ↦ 1) (fun _ ↦ 1) w ρ m =
        (rankingPrefixState tie (fun j ↦ 1 - rankPrice w j) E ρ (∅, Finset.univ) m hm).1 from
    h (Fintype.card B) le_rfl
  intro m hm; induction m with
  | zero => simp
  | succ s ih =>
    have hs : s < Fintype.card B := hm
    let st := rankingPrefixState tie (fun j ↦ 1 - rankPrice w j) E ρ (∅, Finset.univ) s hs.le
    obtain ⟨_, _, hT⟩ := rankingPrefixState_invariant tie (fun j ↦ 1 - rankPrice w j) E ρ s hs.le
    rw [svMatchingAt_succ_of_lt _ _ _ _ _ _ hs, rankingPrefixState_succ, ih hs.le, svStep_def,
      svStepChoice_def]
    have hset : {j : S | j ∈ {j' : S | (ρ ⟨s, hs⟩, j') ∈ E} ∧
          0 < 1 - (matchedQueriesFor st.1 j).card} =
        {j : S | (ρ ⟨s, hs⟩, j) ∈ E ∧ j ∈ st.2} := by
      ext j
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      rw [hT j]
      refine ⟨fun hpos e he heq ↦ ?_, fun hall ↦ ?_⟩
      · subst heq
        have hmem : e.1 ∈ matchedQueriesFor st.1 e.2 := mem_matchedQueriesFor.mpr he
        have hc : 1 ≤ (matchedQueriesFor st.1 e.2).card := Finset.card_pos.mpr ⟨e.1, hmem⟩
        omega
      · have hempty : matchedQueriesFor st.1 j = ∅ := by
          ext q; simp only [mem_matchedQueriesFor, Finset.notMem_empty, iff_false]
          exact fun hq ↦ hall (q, j) hq rfl
        simp [hempty]
    have hch : chooseBest tie {j : S | j ∈ {j' : S | (ρ ⟨s, hs⟩, j') ∈ E} ∧
          0 < 1 - (matchedQueriesFor st.1 j).card} (svEffectiveBid (fun _ ↦ 1) w) =
        chooseBest tie {j : S | (ρ ⟨s, hs⟩, j) ∈ E ∧ j ∈ st.2} (fun j ↦ 1 - rankPrice w j) :=
      chooseBest_congr tie (fun j ↦ by simp only [hset]) fun j _ ↦ by
        simp [svEffectiveBid_def]
    rw [hch, rankingStep_def]
    rcases chooseBest tie {j : S | (ρ ⟨s, hs⟩, j) ∈ E ∧ j ∈ st.2}
        (fun j ↦ 1 - rankPrice w j) with _ | j
    · rfl
    · dsimp only
      let _ := Classical.decEq (B × S)
      split_ifs with hmem
      · ext x; simp [hmem]
      · ext x; simp

/-- **Reduction $\mathcal{A}_3 \to \mathcal{A}_2$**: on any `SINGLE-VALUED` instance with positive
bids `b : A → ℕ` (`∀ j, 0 < b j`) and capacities `k : A → ℕ` (`B j = k j * b j`), Algorithm
$\mathcal{A}_3$ produces the exact same matching as Algorithm $\mathcal{A}_2$, with zero fake money
and real money equal to `svWeight`. -/
theorem adwMatching_singleValued_eq_svMatching {Q A : Type*} [Fintype Q] [Fintype A]
    (tie : A → ℕ) (E : Set (Q × A)) {b : A → ℕ} (hb : ∀ j : A, 0 < b j) (k : A → ℕ)
    (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) :
    adwMatching tie E (fun _ j ↦ b j) (fun j ↦ k j * b j) ρ w = svMatching tie E b k w ρ ∧
      adwFakeMoney tie E (fun _ j ↦ b j) (fun j ↦ k j * b j) ρ w = 0 ∧
      adwRealMoney tie E (fun _ j ↦ b j) (fun j ↦ k j * b j) ρ w = svWeight tie E b k w ρ := by
  let bid : Q → A → ℕ := fun _ j ↦ b j
  let B : A → ℕ := fun j ↦ k j * b j
  have hAt : ∀ m : ℕ, adwMatchingAt tie E bid B ρ w m = svMatchingAt tie E b k w ρ m := by
    intro m; induction m with
    | zero => rw [adwMatchingAt_zero, svMatchingAt_zero]
    | succ s ih =>
      by_cases hs : s < Fintype.card Q
      · rw [show adwMatchingAt tie E bid B ρ w (s + 1) =
              adwStep tie E bid B w (ρ ⟨s, hs⟩) (adwMatchingAt tie E bid B ρ w s) from
            adwMatchingAt_succ tie E bid B ρ w ⟨s, hs⟩,
          svMatchingAt_succ_of_lt _ _ _ _ _ _ hs, ih, adwStep_def, svStep_def, adwStepChoice_def,
          svStepChoice_def]
        have hch : chooseBest tie {j : A | (ρ ⟨s, hs⟩, j) ∈ E ∧
              0 < adwLeftoverOf B bid (svMatchingAt tie E b k w ρ s) j}
              (fun j ↦ (bid (ρ ⟨s, hs⟩) j : ℝ) * (1 - rankPrice w j)) =
            chooseBest tie {j : A | j ∈ {j' : A | (ρ ⟨s, hs⟩, j') ∈ E} ∧
              0 < k j - (matchedQueriesFor (svMatchingAt tie E b k w ρ s) j).card}
              (svEffectiveBid b w) := by
          refine chooseBest_congr tie (fun j ↦ ?_) fun j _ ↦ ?_
          · simp only [Set.mem_ofPred_eq]
            refine and_congr_right fun _ ↦ ?_
            rw [adwLeftoverOf_def]
            have hsum : (∑ _i ∈ matchedQueriesFor (svMatchingAt tie E b k w ρ s) j, bid _i j) =
                (matchedQueriesFor (svMatchingAt tie E b k w ρ s) j).card * b j := by
              simp [bid]
            rw [hsum]; dsimp only [B]
            rw [← Nat.sub_mul]
            exact ⟨fun hp ↦ Nat.pos_of_mul_pos_right hp, fun hp ↦ Nat.mul_pos hp (hb j)⟩
          · rw [svEffectiveBid_def]
        rw [hch]
        rcases chooseBest tie {j : A | j ∈ {j' : A | (ρ ⟨s, hs⟩, j') ∈ E} ∧
            0 < k j - (matchedQueriesFor (svMatchingAt tie E b k w ρ s) j).card}
            (svEffectiveBid b w) with _ | j <;> rfl
      · rw [adwMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.not_lt.mp hs),
          svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.not_lt.mp hs), ih]
  have hM : adwMatching tie E bid B ρ w = svMatching tie E b k w ρ := by
    rw [adwMatching_def, hAt, svMatchingAt_card]
  have hdeg : ∀ j : A, (matchedQueriesFor (svMatching tie E b k w ρ) j).card ≤ k j := fun j ↦
    (isOfflineBMatching_iff.mp (isOfflineBMatching_svMatching tie E b k w ρ)).2 j
  refine ⟨hM, ?_, ?_⟩
  · rw [adwFakeMoney_def, hM, adwFakeMoneyOf_def]
    refine Finset.sum_eq_zero fun j _ ↦ Nat.sub_eq_zero_of_le ?_
    simp only [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right (b j) (hdeg j)
  · rw [adwRealMoney_def, hM, adwRealMoneyOf_def, svWeight_def, singleValuedWeight_def,
      sum_queryMatching_eq_sum_fiber (svMatching tie E b k w ρ) (fun _ j ↦ b j)]
    refine Finset.sum_congr rfl fun j _ ↦ min_eq_right ?_
    simp only [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right (b j) (hdeg j)

/-- **Reduction $\mathcal{A}_3 \to \mathrm{RANKING}$ (`Adwords.tex`, line 49)**: when Algorithm
$\mathcal{A}_3$ is run on an `OBM` instance (`bid = 1`, `B = 1`), it reduces to `rankingEconRun`
with zero fake money and real money equal to matching cardinality. -/
theorem adwMatching_unit_eq_rankingEconRun {B S : Type*} [Fintype B] [Fintype S] (tie : S → ℕ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (w : S → ℝ) :
    adwMatching tie E (fun _ _ ↦ 1) (fun _ ↦ 1) ρ w = rankingEconRun tie w E ρ ∧
      adwFakeMoney tie E (fun _ _ ↦ 1) (fun _ ↦ 1) ρ w = 0 ∧
      adwRealMoney tie E (fun _ _ ↦ 1) (fun _ ↦ 1) ρ w = (rankingEconRun tie w E ρ).card := by
  obtain ⟨hM, hF, hR⟩ := adwMatching_singleValued_eq_svMatching tie E
    (b := fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun _ ↦ 1) ρ w
  simp only [mul_one] at hM hF hR
  have hSV := svMatching_unit_eq_rankingEconRun tie E ρ w
  refine ⟨hM.trans hSV, hF, ?_⟩
  rw [hR, svWeight_def, hSV, singleValuedWeight_def]; simp

end CrossHierarchyReductions

private lemma adwordsWeight_pos_of_complete {Q A : Type*} [Finite A] [Nonempty A]
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    {P : Finset (Q × A)} (hcomp : IsCompleteAdwordsMatching E bid B P) :
    0 < (adwordsWeight bid P : ℝ) := by
  let _ := Fintype.ofFinite A; obtain ⟨j₀⟩ := ‹Nonempty A›
  have hBpos := (isGeneralAdwordsInstance_iff.mp hinst).2.1 j₀
  have hle : B j₀ ≤ adwordsWeight bid P := by
    rw [adwordsWeight_eq_sum_budget hcomp]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
  exact_mod_cast lt_of_lt_of_le hBpos hle

section PerInstanceSmallBounds

variable {Q A : Type*} [Fintype Q] [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

private lemma sum_maxBidMinusOne_le_smallBidRatio_mul (hinst : IsGeneralAdwordsInstance E bid B)
    {P : Finset (Q × A)} (hcomp : IsCompleteAdwordsMatching E bid B P) :
    (∑ j : A, (maxBidMinusOne E bid j : ℝ)) ≤
      smallBidRatio E bid B * (adwordsWeight bid P : ℝ) := by
  have hBpos := (isGeneralAdwordsInstance_iff.mp hinst).2.1
  have hP : (adwordsWeight bid P : ℝ) = ∑ j : A, (B j : ℝ) := by
    exact_mod_cast adwordsWeight_eq_sum_budget hcomp
  rw [hP, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    (div_le_iff₀ (by exact_mod_cast hBpos j)).mp (div_le_smallBidRatio E bid B j)

/-- Worst-case fake-money bound: `(W_f : ℝ) ≤ μ(I) * w(P)`. -/
theorem adwFakeMoney_le_smallBidRatio_mul (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    {P : Finset (Q × A)} (hcomp : IsCompleteAdwordsMatching E bid B P) (w : A → ℝ) :
    (adwFakeMoney tie E bid B ρ w : ℝ) ≤ smallBidRatio E bid B * (adwordsWeight bid P : ℝ) := by
  exact (show (adwFakeMoney tie E bid B ρ w : ℝ) ≤ ∑ j : A, (maxBidMinusOne E bid j : ℝ) from by
    exact_mod_cast adwFakeMoney_le_sum_maxBidMinusOne tie E bid B ρ w).trans
    (sum_maxBidMinusOne_le_smallBidRatio_mul E bid B hinst hcomp)

/-- Exact displayed inequality chain of `\label{thm.Adwords-small}` (`Adwords.tex`, lines 352–356):
`W_f / w(P) ≤ (∑_j maxBidMinusOne_j) / (∑_j B_j) ≤ μ(I)` and `E[W_f] / w(P) ≤ μ(I)`. -/
theorem adwFakeMoney_div_le_sum_div_le_smallBidRatio [Nonempty A] (tie : A → ℕ)
    (hinst : IsGeneralAdwordsInstance E bid B) {P : Finset (Q × A)}
    (hcomp : IsCompleteAdwordsMatching E bid B P) (w : A → ℝ) :
    (adwFakeMoney tie E bid B ρ w : ℝ) / (adwordsWeight bid P : ℝ) ≤
        (∑ j : A, (maxBidMinusOne E bid j : ℝ)) / (∑ j : A, (B j : ℝ)) ∧
      (∑ j : A, (maxBidMinusOne E bid j : ℝ)) / (∑ j : A, (B j : ℝ)) ≤ smallBidRatio E bid B ∧
      (∫ w', (adwFakeMoney tie E bid B ρ w' : ℝ) ∂rankMeasure A) / (adwordsWeight bid P : ℝ) ≤
        smallBidRatio E bid B := by
  have hPpos := adwordsWeight_pos_of_complete E bid B hinst hcomp
  have hPeq : (adwordsWeight bid P : ℝ) = ∑ j : A, (B j : ℝ) := by
    exact_mod_cast adwordsWeight_eq_sum_budget hcomp
  have h1 : (adwFakeMoney tie E bid B ρ w : ℝ) / (adwordsWeight bid P : ℝ) ≤
      (∑ j : A, (maxBidMinusOne E bid j : ℝ)) / (∑ j : A, (B j : ℝ)) := by
    rw [← hPeq]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast adwFakeMoney_le_sum_maxBidMinusOne tie E bid B ρ w) hPpos.le
  have h2 : (∑ j : A, (maxBidMinusOne E bid j : ℝ)) / (∑ j : A, (B j : ℝ)) ≤
      smallBidRatio E bid B := by
    rw [← hPeq, div_le_iff₀ hPpos]
    exact sum_maxBidMinusOne_le_smallBidRatio_mul E bid B hinst hcomp
  have hexp : ∫ w', (adwFakeMoney tie E bid B ρ w' : ℝ) ∂rankMeasure A ≤
      smallBidRatio E bid B * (adwordsWeight bid P : ℝ) :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall
        (adwFakeMoney_le_smallBidRatio_mul E bid B ρ tie hinst hcomp))).trans
      (by simp [Measure.real])
  exact ⟨h1, h2, (div_le_iff₀ hPpos).mpr hexp⟩

/-- **Expected real-money lower bound**: under `AdwordsNoSurpassing`,
`E[W] ≥ (1 - e⁻¹ - μ(I)) * w(P)`. -/
theorem adwSmall_expected_realMoney (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hcomp : IsCompleteAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹ - smallBidRatio E bid B) * (adwordsWeight bid P : ℝ) ≤
      ∫ w, (adwRealMoney tie E bid B ρ w : ℝ) ∂rankMeasure A := by
  have htot := adwLemma_of_tie E bid B ρ tie hinst hns hcomp
  rw [integral_add (integrable_adwRealMoney tie E bid B ρ)
    (integrable_adwFakeMoney tie E bid B ρ)] at htot
  have hfake : ∫ w, (adwFakeMoney tie E bid B ρ w : ℝ) ∂rankMeasure A ≤
      smallBidRatio E bid B * (adwordsWeight bid P : ℝ) :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall
        (adwFakeMoney_le_smallBidRatio_mul E bid B ρ tie hinst hcomp))).trans
      (by simp [Measure.real])
  linarith

/-- Ratio form of `adwSmall_expected_realMoney`: `1 - e⁻¹ - μ(I) ≤ E[W] / w(P)`. -/
theorem adwSmall_expected_realMoney_ratio [Nonempty A] (tie : A → ℕ)
    (hinst : IsGeneralAdwordsInstance E bid B) (hns : AdwordsNoSurpassing E bid B ρ)
    {P : Finset (Q × A)} (hcomp : IsCompleteAdwordsMatching E bid B P) :
    1 - (Real.exp 1)⁻¹ - smallBidRatio E bid B ≤
      (∫ w, (adwRealMoney tie E bid B ρ w : ℝ) ∂rankMeasure A) / (adwordsWeight bid P : ℝ) := by
  exact (le_div_iff₀ (adwordsWeight_pos_of_complete E bid B hinst hcomp)).mpr
    (adwSmall_expected_realMoney E bid B ρ tie hinst hns hcomp)

/-- Whole-edge budget-feasible matching bound: `adwFeasibleMatching` achieves expected weight
`≥ (1 - e⁻¹ - 2 * μ(I)) * w(P)`. -/
theorem adwSmall_expected_feasibleWeight (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hcomp : IsCompleteAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹ - 2 * smallBidRatio E bid B) * (adwordsWeight bid P : ℝ) ≤
      ∫ w, (adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) : ℝ) ∂rankMeasure A := by
  have hreal := adwSmall_expected_realMoney E bid B ρ tie hinst hns hcomp
  have hsum := sum_maxBidMinusOne_le_smallBidRatio_mul E bid B hinst hcomp
  let c : ℝ := smallBidRatio E bid B * (adwordsWeight bid P : ℝ)
  have hpw : ∀ w : A → ℝ, (adwRealMoney tie E bid B ρ w : ℝ) - c ≤
      (adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) : ℝ) := fun w ↦ by
    have hnat := adwRealMoney_sub_adwordsWeight_feasible_le tie E bid B ρ w
    have hle : (adwRealMoney tie E bid B ρ w : ℝ) ≤
        (adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) : ℝ) +
          ∑ j : A, (maxBidMinusOne E bid j : ℝ) := by
      exact_mod_cast (by omega : adwRealMoney tie E bid B ρ w ≤
        adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) + ∑ j : A, maxBidMinusOne E bid j)
    linarith
  have hint := integral_mono (f := fun w ↦ (adwRealMoney tie E bid B ρ w : ℝ) - c)
    ((integrable_adwRealMoney tie E bid B ρ).sub (integrable_const c))
    (integrable_adwordsWeight_adwFeasibleMatching tie E bid B ρ) hpw
  rw [integral_sub (integrable_adwRealMoney tie E bid B ρ) (integrable_const c),
    integral_const] at hint
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint
  dsimp [c] at hint; linarith

/-- Ratio form of `adwSmall_expected_feasibleWeight`. -/
theorem adwSmall_expected_feasibleWeight_ratio [Nonempty A] (tie : A → ℕ)
    (hinst : IsGeneralAdwordsInstance E bid B) (hns : AdwordsNoSurpassing E bid B ρ)
    {P : Finset (Q × A)} (hcomp : IsCompleteAdwordsMatching E bid B P) :
    1 - (Real.exp 1)⁻¹ - 2 * smallBidRatio E bid B ≤
      (∫ w, (adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) : ℝ) ∂rankMeasure A) /
        (adwordsWeight bid P : ℝ) := by
  exact (le_div_iff₀ (adwordsWeight_pos_of_complete E bid B hinst hcomp)).mpr
    (adwSmall_expected_feasibleWeight E bid B ρ tie hinst hns hcomp)

end PerInstanceSmallBounds

section AsymptoticSmall

variable {ι : Type*} [Preorder ι] {Q A : ι → Type*} [∀ ν, Fintype (Q ν)] [∀ ν, Fintype (A ν)]
  [∀ ν, Nonempty (A ν)]

/-- Along any indexed `SMALL` sequence with `smallBidRatio → 0`, expected fake-money ratio
`E[W_f] / w(P)` converges to `0` (`Adwords.tex`, line 364). -/
theorem adwSmall_tendsto_fakeMoney_ratio_zero (tie : ∀ ν, A ν → ℕ)
    (E : ∀ ν, Set (Q ν × A ν)) (bid : ∀ ν, Q ν → A ν → ℕ) (B : ∀ ν, A ν → ℕ)
    (P : ∀ ν, Finset (Q ν × A ν)) (ρ : ∀ ν, Fin (Fintype.card (Q ν)) ≃ Q ν)
    (hinst : ∀ ν, IsGeneralAdwordsInstance (E ν) (bid ν) (B ν))
    (hcomp : ∀ ν, IsCompleteAdwordsMatching (E ν) (bid ν) (B ν) (P ν))
    (hsmall : Filter.Tendsto (fun ν ↦ smallBidRatio (E ν) (bid ν) (B ν)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun ν ↦
      (∫ w, (adwFakeMoney (tie ν) (E ν) (bid ν) (B ν) (ρ ν) w : ℝ) ∂rankMeasure (A ν)) /
        (adwordsWeight (bid ν) (P ν) : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun ν ↦ div_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun ν ↦ ?_) hsmall
  exact (adwFakeMoney_div_le_sum_div_le_smallBidRatio (E ν) (bid ν) (B ν) (ρ ν) (tie ν)
    (hinst ν) (hcomp ν) (fun _ ↦ 1)).2.2

/-- **Conditional Theorem `\label{thm.Adwords-small}` (asymptotic `SMALL` regime)**: under
`AdwordsNoSurpassing` and `smallBidRatio → 0`, Algorithm $\mathcal{A}_3$ achieves asymptotic
competitive ratio `≥ 1 - e⁻¹` both in real money and via `adwFeasibleMatching`, while using
budget-oblivious, prefix-causal online decisions. -/
theorem adwSmall_asymptotic_competitive (tie : ∀ ν, A ν → ℕ)
    (E : ∀ ν, Set (Q ν × A ν)) (bid : ∀ ν, Q ν → A ν → ℕ) (B : ∀ ν, A ν → ℕ)
    (P : ∀ ν, Finset (Q ν × A ν)) (ρ : ∀ ν, Fin (Fintype.card (Q ν)) ≃ Q ν)
    (hinst : ∀ ν, IsGeneralAdwordsInstance (E ν) (bid ν) (B ν))
    (hcomp : ∀ ν, IsCompleteAdwordsMatching (E ν) (bid ν) (B ν) (P ν))
    (hns : ∀ ν, AdwordsNoSurpassing (E ν) (bid ν) (B ν) (ρ ν))
    (hsmall : Filter.Tendsto (fun ν ↦ smallBidRatio (E ν) (bid ν) (B ν)) Filter.atTop (nhds 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ ν in Filter.atTop,
        1 - (Real.exp 1)⁻¹ - ε ≤
          (∫ w, (adwRealMoney (tie ν) (E ν) (bid ν) (B ν) (ρ ν) w : ℝ) ∂rankMeasure (A ν)) /
            (adwordsWeight (bid ν) (P ν) : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ ν in Filter.atTop,
        1 - (Real.exp 1)⁻¹ - ε ≤
          (∫ w, (adwordsWeight (bid ν)
            (adwFeasibleMatching (tie ν) (E ν) (bid ν) (B ν) (ρ ν) w) : ℝ) ∂rankMeasure (A ν)) /
            (adwordsWeight (bid ν) (P ν) : ℝ)) ∧
      (∀ ν (w : A ν → ℝ) (i : Q ν),
        IsBudgetObliviousStep (adwStepChoice (tie ν) (E ν) (bid ν) w i)) ∧
      (∀ ν, IsOnlineAdwordsAlg (fun (w : A ν → ℝ) (E' : Set (Q ν × A ν)) bid' B' ρ' ↦
        adwFeasibleMatching (tie ν) E' bid' B' ρ' w)) := by
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_,
    fun ν w i ↦ isBudgetObliviousStep_adwStepChoice (tie ν) (E ν) (bid ν) w i,
    fun ν ↦ isOnlineAdwordsAlg_adwFeasibleMatching (Q := Q ν) (tie ν)⟩
  · filter_upwards [(Metric.tendsto_nhds.mp hsmall) ε hε] with ν hν
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (smallBidRatio_nonneg (E ν) (bid ν) (B ν))] at hν
    linarith [adwSmall_expected_realMoney_ratio (E ν) (bid ν) (B ν) (ρ ν) (tie ν)
      (hinst ν) (hns ν) (hcomp ν)]
  · filter_upwards [(Metric.tendsto_nhds.mp hsmall) (ε / 2) (half_pos hε)] with ν hν
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (smallBidRatio_nonneg (E ν) (bid ν) (B ν))] at hν
    linarith [adwSmall_expected_feasibleWeight_ratio (E ν) (bid ν) (B ν) (ρ ν) (tie ν)
      (hinst ν) (hns ν) (hcomp ν)]

end AsymptoticSmall

section SmallSequenceWitness

private lemma card_filter_Ico_fin (n a d : ℕ) (h : a + d ≤ n) :
    (Finset.univ.filter fun q : Fin n ↦ a ≤ q.val ∧ q.val < a + d).card = d := by
  let f : Fin d → Fin n := fun i ↦ ⟨a + i.val, by omega⟩
  have hf : Function.Injective f := fun i₁ i₂ heq ↦ Fin.ext <| by
    have hv : a + i₁.val = a + i₂.val := congrArg Fin.val heq
    omega
  have hbij : (Finset.univ.filter fun q : Fin n ↦ a ≤ q.val ∧ q.val < a + d) =
      (Finset.univ : Finset (Fin d)).map ⟨f, hf⟩ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨q.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; dsimp [f]; omega⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- **Unconditional No-Surpassing on complete 2-bidder query-dependent instances**: on `Q × Fin 2`
with `E = Set.univ` and positive query-dependent bids `bid q _ = c q` (`0 < c q`),
`AdwordsNoSurpassing` holds for every budget vector `B` and arrival order `ρ`. -/
theorem adwordsNoSurpassing_of_univ_fin2_queryOnly {Q : Type*} [Fintype Q] {c : Q → ℕ}
    (hc : ∀ q : Q, 0 < c q) (B : Fin 2 → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    AdwordsNoSurpassing (Set.univ : Set (Q × Fin 2)) (fun q _ ↦ c q) B ρ := by
  let E : Set (Q × Fin 2) := Set.univ
  let bid : Q → Fin 2 → ℕ := fun q _ ↦ c q
  let tie := canonicalTie (Fin 2)
  rw [adwordsNoSurpassing_iff]; intro j t _ w _ _ hstrict l _ hLpos
  by_cases hlj : l = j
  · subst hlj; exact le_rfl
  by_contra hgt; rw [not_le] at hgt
  have hc_pos : ∀ q : Q, (0 : ℝ) < (c q : ℝ) := fun q ↦ Nat.cast_pos.mpr (hc q)
  have hp_lt : rankPrice w l < rankPrice w j := by
    have hmul := lt_of_mul_lt_mul_left hgt (hc_pos (ρ t)).le; linarith
  have hL_eq : ∀ m ≤ Fintype.card Q,
      adwLeftoverWithoutAt tie E bid B ρ j w m l = adwLeftoverAt tie E bid B ρ w m l := by
    intro m hm; induction m with
    | zero => simp [adwLeftoverWithoutAt_def, hlj]
    | succ s ih =>
      have hs : s < Fintype.card Q := Nat.lt_of_succ_le hm
      let ts : Fin (Fintype.card Q) := ⟨s, hs⟩
      have ihs := ih hs.le
      have hj0 : adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w s j = 0 := by
        rw [← adwLeftoverWithoutAt_def]; exact adwLeftoverWithoutAt_self tie E bid B ρ j w s
      have hfin2 : ∀ x : Fin 2, x = l ∨ x = j := fun x ↦ by
        fin_cases x <;> fin_cases l <;> fin_cases j <;> simp_all
      by_cases hLs : adwLeftoverAt tie E bid B ρ w s l = 0
      · have hL's : adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w s l = 0 := by
          rw [← adwLeftoverWithoutAt_def, ihs, hLs]
        have hnone' : adwStepChoice tie E bid w (ρ ts)
            (adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w s) = none := by
          rw [adwStepChoice_def, chooseBest_eq_none_iff]; intro x hx
          rcases hfin2 x with rfl | rfl <;> [exact absurd hx.2 (by simp [hL's]);
            exact absurd hx.2 (by simp [hj0])]
        have hL_next : adwLeftoverAt tie E bid B ρ w (ts.val + 1) l = 0 := by
          have hanti := adwLeftoverAt_antitone tie E bid B ρ w (Nat.le_succ s) l
          rw [hLs] at hanti
          change adwLeftoverAt tie E bid B ρ w (s + 1) l = 0
          exact Nat.eq_zero_of_le_zero hanti
        rw [adwLeftoverWithoutAt_def, show s + 1 = ts.val + 1 from rfl,
          adwLeftoverAt_succ_none _ _ _ _ _ w ts hnone', show ts.val = s from rfl, hL's, hL_next]
      · have hLs_pos : 0 < adwLeftoverAt tie E bid B ρ w s l := Nat.pos_of_ne_zero hLs
        have hL's_pos : 0 < adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w s l := by
          rw [← adwLeftoverWithoutAt_def, ihs]; exact hLs_pos
        have hsome' : adwStepChoice tie E bid w (ρ ts)
            (adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w s) = some l := by
          rw [adwStepChoice_def]
          exact chooseBest_eq_some_of_forall_lt tie ⟨trivial, hL's_pos⟩ fun x hx hxl ↦ by
            rcases hfin2 x with rfl | rfl
            · exact absurd rfl hxl
            · exact absurd hx.2 (by simp [hj0])
        have hsome : adwStepChoice tie E bid w (ρ ts)
            (adwLeftoverAt tie E bid B ρ w s) = some l := by
          rw [adwStepChoice_def]
          exact chooseBest_eq_some_of_forall_lt tie ⟨trivial, hLs_pos⟩ fun x _ hxl ↦ by
            rcases hfin2 x with rfl | rfl
            · exact absurd rfl hxl
            · exact mul_lt_mul_of_pos_left (by linarith) (hc_pos (ρ ts))
        rw [adwLeftoverWithoutAt_def, show s + 1 = ts.val + 1 from rfl,
          adwLeftoverAt_succ_some_self _ _ _ _ _ w ts hsome',
          adwLeftoverAt_succ_some_self _ _ _ _ _ w ts hsome,
          show ts.val = s from rfl, ← adwLeftoverWithoutAt_def, ihs]
  have hL'_t : 0 < adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w t.val l := by
    rw [← adwLeftoverWithoutAt_def, hL_eq t.val t.isLt.le]; exact hLpos
  have hj0_t : adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w t.val j = 0 := by
    rw [← adwLeftoverWithoutAt_def]; exact adwLeftoverWithoutAt_self tie E bid B ρ j w t.val
  have hsome_t : adwStepChoice tie E bid w (ρ t)
      (adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w t.val) = some l := by
    rw [adwStepChoice_def]
    exact chooseBest_eq_some_of_forall_lt tie ⟨trivial, hL'_t⟩ fun x hx hxl ↦ by
      have hfin2 : x = l ∨ x = j := by fin_cases x <;> fin_cases l <;> fin_cases j <;> simp_all
      rcases hfin2 with rfl | rfl
      · exact absurd rfl hxl
      · exact absurd hx.2 (by simp [hj0_t])
  have hu_t := adwUtility_eq_of_chooseBest_some tie E bid (adwBudgetWithout B j) ρ w t hsome_t
  rw [adwUtilityWithout_def, hu_t] at hstrict
  dsimp only [bid] at hstrict hgt; linarith

/-- Complete contended bipartite graph on `4 * (ν + 2)` queries and `2` bidders for the `ν`-th
`SMALL` witness. -/
def adwSmallWitnessE (ν : ℕ) : Set (Fin (4 * (ν + 2)) × Fin 2) := Set.univ

/-- Non-constant query-dependent coprime bid profile `{2, 5}` (`2` on the first `2 * (ν + 2)`
queries and `5` on the remaining `2 * (ν + 2)` queries). -/
def adwSmallWitnessBid (ν : ℕ) (q : Fin (4 * (ν + 2))) (_j : Fin 2) : ℕ :=
  if q.val < 2 * (ν + 2) then 2 else 5

/-- Symmetric advertiser budget `7 * (ν + 2)` for the `ν`-th `SMALL` witness. -/
def adwSmallWitnessB (ν : ℕ) (_j : Fin 2) : ℕ := 7 * (ν + 2)

private def adwSmallWitnessTarget (ν : ℕ) (q : Fin (4 * (ν + 2))) : Fin 2 :=
  if q.val < ν + 2 ∨ (2 * (ν + 2) ≤ q.val ∧ q.val < 3 * (ν + 2)) then 0 else 1

private def adwSmallWitnessEmb (ν : ℕ) : Fin (4 * (ν + 2)) ↪ Fin (4 * (ν + 2)) × Fin 2 :=
  ⟨fun q ↦ (q, adwSmallWitnessTarget ν q), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Complete offline Adwords matching on `adwSmallWitnessE ν` allocating `ν + 2` bid-`2` queries and
`ν + 2` bid-`5` queries to each bidder. -/
def adwSmallWitnessP (ν : ℕ) : Finset (Fin (4 * (ν + 2)) × Fin 2) :=
  Finset.univ.map (adwSmallWitnessEmb ν)

/-- Standard arrival equivalence `Fin (Fintype.card (Fin (4 * (ν + 2)))) ≃ Fin (4 * (ν + 2))`. -/
def adwSmallWitnessArrival (ν : ℕ) :
    Fin (Fintype.card (Fin (4 * (ν + 2)))) ≃ Fin (4 * (ν + 2)) :=
  finCongr (Fintype.card_fin _)

/-- Joint verification of all `SMALL` and `AdwordsNoSurpassing` hypotheses on the contended,
query-dependent `{2, 5}`-bid sequence `adwSmallWitness*`, with `smallBidRatio = 4 / (7 * (ν + 2))`
strictly positive and converging to `0` as the query count diverges. -/
theorem adwSmallWitness_properties :
    (∀ ν : ℕ, IsGeneralAdwordsInstance (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
        (adwSmallWitnessB ν)) ∧
      (∀ ν : ℕ, IsCompleteAdwordsMatching (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
        (adwSmallWitnessB ν) (adwSmallWitnessP ν)) ∧
      (∀ ν : ℕ, AdwordsNoSurpassing (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
        (adwSmallWitnessB ν) (adwSmallWitnessArrival ν)) ∧
      (∀ (ν : ℕ) (q : Fin (4 * (ν + 2))),
        (q, (0 : Fin 2)) ∈ adwSmallWitnessE ν ∧ (q, (1 : Fin 2)) ∈ adwSmallWitnessE ν) ∧
      (∀ (ν : ℕ) (j : Fin 2),
        adwSmallWitnessBid ν ⟨0, by omega⟩ j = 2 ∧
          adwSmallWitnessBid ν ⟨2 * (ν + 2), by omega⟩ j = 5) ∧
      (∀ ν : ℕ, smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν) (adwSmallWitnessB ν) =
        4 / (7 * ((ν : ℝ) + 2))) ∧
      (∀ ν : ℕ, 0 < smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
        (adwSmallWitnessB ν)) ∧
      Filter.Tendsto (fun ν : ℕ ↦ Fintype.card (Fin (4 * (ν + 2)))) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun ν : ℕ ↦
        smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν) (adwSmallWitnessB ν))
        Filter.atTop (nhds 0) := by
  have hgen : ∀ ν : ℕ, IsGeneralAdwordsInstance (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
      (adwSmallWitnessB ν) := fun ν ↦ by
    rw [isGeneralAdwordsInstance_iff]
    refine ⟨fun q _ _ ↦ ?_, fun _ ↦ by dsimp [adwSmallWitnessB]; omega, fun q _ _ ↦ ?_⟩ <;>
      (dsimp [adwSmallWitnessBid, adwSmallWitnessB]; split_ifs <;> omega)
  have hcomp : ∀ ν : ℕ, IsCompleteAdwordsMatching (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
      (adwSmallWitnessB ν) (adwSmallWitnessP ν) := fun ν ↦ by
    let n := 4 * (ν + 2)
    let I0 : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ 0 ≤ q.val ∧ q.val < 0 + (ν + 2)
    let I1 : Finset (Fin n) :=
      Finset.univ.filter fun q : Fin n ↦ (ν + 2) ≤ q.val ∧ q.val < (ν + 2) + (ν + 2)
    let I2 : Finset (Fin n) :=
      Finset.univ.filter fun q : Fin n ↦ 2 * (ν + 2) ≤ q.val ∧ q.val < 2 * (ν + 2) + (ν + 2)
    let I3 : Finset (Fin n) :=
      Finset.univ.filter fun q : Fin n ↦ 3 * (ν + 2) ≤ q.val ∧ q.val < 3 * (ν + 2) + (ν + 2)
    have hc0 : I0.card = ν + 2 := card_filter_Ico_fin n 0 (ν + 2) (by omega)
    have hc1 : I1.card = ν + 2 := card_filter_Ico_fin n (ν + 2) (ν + 2) (by omega)
    have hc2 : I2.card = ν + 2 := card_filter_Ico_fin n (2 * (ν + 2)) (ν + 2) (by omega)
    have hc3 : I3.card = ν + 2 := card_filter_Ico_fin n (3 * (ν + 2)) (ν + 2) (by omega)
    have hmemP : ∀ (q : Fin n) (j : Fin 2),
        (q, j) ∈ adwSmallWitnessP ν ↔ adwSmallWitnessTarget ν q = j := fun q j ↦ by
      simp only [adwSmallWitnessP, Finset.mem_map, Finset.mem_univ, true_and, adwSmallWitnessEmb]
      refine ⟨fun ⟨q', hq'⟩ ↦ ?_, fun h ↦ ⟨q, Prod.ext rfl h⟩⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hq'
      exact h2
    rw [isCompleteAdwordsMatching_iff]
    refine ⟨isQueryMatching_iff.mpr ⟨fun _ _ ↦ trivial, fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩, fun j ↦ ?_⟩
    · have h1 := (hmemP e₁.1 e₁.2).mp he₁
      have h2 := (hmemP e₂.1 e₂.2).mp he₂
      exact Prod.ext hq (h1.symm.trans (hq ▸ h2))
    · fin_cases j <;> dsimp
      · have hfib : matchedQueriesFor (adwSmallWitnessP ν) 0 = I0 ∪ I2 := by
          ext q; rw [mem_matchedQueriesFor, hmemP, Finset.mem_union]
          simp only [I0, I2, Finset.mem_filter, Finset.mem_univ, true_and, adwSmallWitnessTarget]
          by_cases h : q.val < ν + 2 ∨ (2 * (ν + 2) ≤ q.val ∧ q.val < 3 * (ν + 2))
          · simp only [h, ↓reduceIte, true_iff]
            rcases h with h0 | ⟨h2a, h2b⟩
            · exact Or.inl ⟨Nat.zero_le _, by omega⟩
            · exact Or.inr ⟨h2a, by omega⟩
          · simp only [h, ↓reduceIte, Fin.reduceEq, false_iff]
            rintro (⟨_, h0⟩ | ⟨h2a, h2b⟩) <;> exact h (by omega)
        have hdisj : Disjoint I0 I2 := by
          rw [Finset.disjoint_left]; intro q h0 h2
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hfib, Finset.sum_union hdisj,
          Finset.sum_congr rfl fun q hq ↦ show adwSmallWitnessBid ν q 0 = 2 by
            have := (Finset.mem_filter.mp hq).2; simp [adwSmallWitnessBid, show q.val < 2 * (ν + 2)
              by omega],
          Finset.sum_congr rfl fun q hq ↦ show adwSmallWitnessBid ν q 0 = 5 by
            have := (Finset.mem_filter.mp hq).2; simp [adwSmallWitnessBid,
              show ¬ q.val < 2 * (ν + 2) by omega],
          Finset.sum_const, Finset.sum_const, hc0, hc2, smul_eq_mul, smul_eq_mul]
        dsimp [adwSmallWitnessB]; omega
      · have hfib : matchedQueriesFor (adwSmallWitnessP ν) 1 = I1 ∪ I3 := by
          ext q; rw [mem_matchedQueriesFor, hmemP, Finset.mem_union]
          simp only [I1, I3, Finset.mem_filter, Finset.mem_univ, true_and, adwSmallWitnessTarget]
          have hq_bound : q.val < 4 * (ν + 2) := q.isLt
          by_cases h : q.val < ν + 2 ∨ (2 * (ν + 2) ≤ q.val ∧ q.val < 3 * (ν + 2))
          · simp only [h, ↓reduceIte, Fin.reduceEq, false_iff]
            rintro (⟨h1a, h1b⟩ | ⟨h3a, _⟩) <;> omega
          · simp only [h, ↓reduceIte, true_iff]
            by_cases hlt2 : q.val < 2 * (ν + 2)
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
        have hdisj : Disjoint I1 I3 := by
          rw [Finset.disjoint_left]; intro q h1 h3
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
        rw [hfib, Finset.sum_union hdisj,
          Finset.sum_congr rfl fun q hq ↦ show adwSmallWitnessBid ν q 1 = 2 by
            have := (Finset.mem_filter.mp hq).2; simp [adwSmallWitnessBid, show q.val < 2 * (ν + 2)
              by omega],
          Finset.sum_congr rfl fun q hq ↦ show adwSmallWitnessBid ν q 1 = 5 by
            have := (Finset.mem_filter.mp hq).2; simp [adwSmallWitnessBid,
              show ¬ q.val < 2 * (ν + 2) by omega],
          Finset.sum_const, Finset.sum_const, hc1, hc3, smul_eq_mul, smul_eq_mul]
        dsimp [adwSmallWitnessB]; omega
  have hns : ∀ ν : ℕ, AdwordsNoSurpassing (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
      (adwSmallWitnessB ν) (adwSmallWitnessArrival ν) := fun ν ↦
    adwordsNoSurpassing_of_univ_fin2_queryOnly
      (c := fun q : Fin (4 * (ν + 2)) ↦ if q.val < 2 * (ν + 2) then 2 else 5)
      (fun _ ↦ by split_ifs <;> omega) (adwSmallWitnessB ν) (adwSmallWitnessArrival ν)
  have hmu : ∀ ν : ℕ, smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
      (adwSmallWitnessB ν) = 4 / (7 * ((ν : ℝ) + 2)) := fun ν ↦ by
    have hm : ∀ j : Fin 2, maxBidMinusOne (adwSmallWitnessE ν) (adwSmallWitnessBid ν) j = 4 :=
      fun j ↦ le_antisymm
        (maxBidMinusOne_le_iff.mpr fun q _ ↦ by
          dsimp [adwSmallWitnessBid]; split_ifs <;> omega)
        (by
          have hle := sub_one_le_maxBidMinusOne (adwSmallWitnessBid ν)
            (i := ⟨2 * (ν + 2), by omega⟩) (j := j) (by trivial : _ ∈ adwSmallWitnessE ν)
          simpa [adwSmallWitnessBid] using hle)
    refine le_antisymm ((smallBidRatio_le_iff (by positivity)).mpr fun j ↦ ?_) ?_
    · rw [hm j]; dsimp [adwSmallWitnessB]; push_cast; exact le_rfl
    · have h0 := div_le_smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
        (adwSmallWitnessB ν) 0
      rw [hm 0] at h0; dsimp [adwSmallWitnessB] at h0; push_cast at h0; exact h0
  have hcard_top : Filter.Tendsto (fun ν : ℕ ↦ Fintype.card (Fin (4 * (ν + 2))))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b, fun ν hν ↦ ?_⟩; simp; omega
  have htend : Filter.Tendsto (fun ν : ℕ ↦
      smallBidRatio (adwSmallWitnessE ν) (adwSmallWitnessBid ν) (adwSmallWitnessB ν))
      Filter.atTop (nhds 0) := by
    simp_rw [hmu]; rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨⌈4 / (7 * ε)⌉₊, fun ν hν ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h1 : 4 / (7 * ε) < ((ν : ℝ) + 2) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈4 / (7 * ε)⌉₊ < ν + 2))
    have h2 := (div_lt_iff₀ (by positivity)).mp h1
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  exact ⟨hgen, hcomp, hns, fun _ _ ↦ ⟨trivial, trivial⟩,
    fun ν j ↦ ⟨by simp [adwSmallWitnessBid], by simp [adwSmallWitnessBid]⟩,
    hmu, fun ν ↦ by rw [hmu ν]; positivity, hcard_top, htend⟩

/-- On the initial member `ν = 0` of `adwSmallWitness*` and rank vector `w = ![1/4, 3/4] ∈ (0,1]^2`,
Algorithm $\mathcal{A}_3$ incurs strictly positive fake money (`W_f = 4 > 0`). -/
theorem adwSmallWitness_fakeMoney_pos :
    let w : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    (∀ j : Fin 2, w j ∈ Set.Ioc (0 : ℝ) 1) ∧
      adwFakeMoney (canonicalTie (Fin 2)) (adwSmallWitnessE 0) (adwSmallWitnessBid 0)
        (adwSmallWitnessB 0) (adwSmallWitnessArrival 0) w = 4 := by
  let E := adwSmallWitnessE 0; let bid := adwSmallWitnessBid 0
  let B := adwSmallWitnessB 0; let ρ := adwSmallWitnessArrival 0
  let tie := canonicalTie (Fin 2); let w : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  refine ⟨fun j ↦ by fin_cases j <;> simp <;> norm_num, ?_⟩
  have hp : rankPrice w 0 < rankPrice w 1 := by
    rw [rankPrice_lt_iff]; simp [w]; norm_num
  have hstep0 : ∀ (s : ℕ) (hs : s < Fintype.card (Fin 8)),
      0 < adwLeftoverAt tie E bid B ρ w s 0 →
      adwStepChoice tie E bid w (ρ ⟨s, hs⟩) (adwLeftoverAt tie E bid B ρ w s) = some 0 := by
    intro s hs hpos; rw [adwStepChoice_def]
    refine chooseBest_eq_some_of_forall_lt tie ⟨trivial, hpos⟩ fun l _ hne ↦ ?_
    obtain rfl : l = 1 := by fin_cases l <;> simp_all
    have hbid_eq : bid (ρ ⟨s, hs⟩) 1 = bid (ρ ⟨s, hs⟩) 0 := rfl
    have hbpos : (0 : ℝ) < (bid (ρ ⟨s, hs⟩) 0 : ℝ) := by
      dsimp [bid, adwSmallWitnessBid]; split_ifs <;> norm_num
    rw [hbid_eq]; exact mul_lt_mul_of_pos_left (by linarith) hbpos
  have hstep1 : ∀ (s : ℕ) (hs : s < Fintype.card (Fin 8)),
      adwLeftoverAt tie E bid B ρ w s 0 = 0 →
      0 < adwLeftoverAt tie E bid B ρ w s 1 →
      adwStepChoice tie E bid w (ρ ⟨s, hs⟩) (adwLeftoverAt tie E bid B ρ w s) = some 1 := by
    intro s hs h0 h1; rw [adwStepChoice_def]
    refine chooseBest_eq_some_of_forall_lt tie ⟨trivial, h1⟩ fun l hl hne ↦ ?_
    obtain rfl : l = 0 := by fin_cases l <;> simp_all
    exact absurd hl.2 (by simp [h0])
  have hl_succ0 : ∀ (s : ℕ) (hs : s < Fintype.card (Fin 8)),
      0 < adwLeftoverAt tie E bid B ρ w s 0 →
      adwLeftoverAt tie E bid B ρ w (s + 1) 0 =
        adwLeftoverAt tie E bid B ρ w s 0 -
          min (adwLeftoverAt tie E bid B ρ w s 0) (if s < 4 then 2 else 5) ∧
      adwLeftoverAt tie E bid B ρ w (s + 1) 1 = adwLeftoverAt tie E bid B ρ w s 1 := by
    intro s hs hpos
    let ts : Fin (Fintype.card (Fin 8)) := ⟨s, hs⟩
    have hch := hstep0 s hs hpos
    refine ⟨?_, adwLeftoverAt_succ_some_ne _ _ _ _ _ w ts (by decide : (1 : Fin 2) ≠ 0) hch⟩
    rw [show s + 1 = ts.val + 1 from rfl, adwLeftoverAt_succ_some_self _ _ _ _ _ w ts hch]
    rfl
  have hl_succ1 : ∀ (s : ℕ) (hs : s < Fintype.card (Fin 8)),
      adwLeftoverAt tie E bid B ρ w s 0 = 0 →
      0 < adwLeftoverAt tie E bid B ρ w s 1 →
      adwLeftoverAt tie E bid B ρ w (s + 1) 0 = 0 ∧
      adwLeftoverAt tie E bid B ρ w (s + 1) 1 =
        adwLeftoverAt tie E bid B ρ w s 1 -
          min (adwLeftoverAt tie E bid B ρ w s 1) (if s < 4 then 2 else 5) := by
    intro s hs h0 h1
    let ts : Fin (Fintype.card (Fin 8)) := ⟨s, hs⟩
    have hch := hstep1 s hs h0 h1
    refine ⟨(adwLeftoverAt_succ_some_ne _ _ _ _ _ w ts (by decide : (0 : Fin 2) ≠ 1) hch).trans h0,
      ?_⟩
    rw [show s + 1 = ts.val + 1 from rfl, adwLeftoverAt_succ_some_self _ _ _ _ _ w ts hch]
    rfl
  have hL0 : adwLeftoverAt tie E bid B ρ w 0 0 = 14 ∧ adwLeftoverAt tie E bid B ρ w 0 1 = 14 :=
    ⟨adwLeftoverAt_zero tie E bid B ρ w 0, adwLeftoverAt_zero tie E bid B ρ w 1⟩
  have hL1 : adwLeftoverAt tie E bid B ρ w 1 0 = 12 ∧ adwLeftoverAt tie E bid B ρ w 1 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 0 (by decide) (by rw [hL0.1]; decide)
    rw [hL0.1] at a; rw [hL0.2] at b; exact ⟨a, b⟩
  have hL2 : adwLeftoverAt tie E bid B ρ w 2 0 = 10 ∧ adwLeftoverAt tie E bid B ρ w 2 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 1 (by decide) (by rw [hL1.1]; decide)
    rw [hL1.1] at a; rw [hL1.2] at b; exact ⟨a, b⟩
  have hL3 : adwLeftoverAt tie E bid B ρ w 3 0 = 8 ∧ adwLeftoverAt tie E bid B ρ w 3 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 2 (by decide) (by rw [hL2.1]; decide)
    rw [hL2.1] at a; rw [hL2.2] at b; exact ⟨a, b⟩
  have hL4 : adwLeftoverAt tie E bid B ρ w 4 0 = 6 ∧ adwLeftoverAt tie E bid B ρ w 4 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 3 (by decide) (by rw [hL3.1]; decide)
    rw [hL3.1] at a; rw [hL3.2] at b; exact ⟨a, b⟩
  have hL5 : adwLeftoverAt tie E bid B ρ w 5 0 = 1 ∧ adwLeftoverAt tie E bid B ρ w 5 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 4 (by decide) (by rw [hL4.1]; decide)
    rw [hL4.1] at a; rw [hL4.2] at b; exact ⟨a, b⟩
  have hL6 : adwLeftoverAt tie E bid B ρ w 6 0 = 0 ∧ adwLeftoverAt tie E bid B ρ w 6 1 = 14 := by
    obtain ⟨a, b⟩ := hl_succ0 5 (by decide) (by rw [hL5.1]; decide)
    rw [hL5.1] at a; rw [hL5.2] at b; exact ⟨a, b⟩
  have hL7 : adwLeftoverAt tie E bid B ρ w 7 0 = 0 ∧ adwLeftoverAt tie E bid B ρ w 7 1 = 9 := by
    obtain ⟨a, b⟩ := hl_succ1 6 (by decide) hL6.1 (by rw [hL6.2]; decide)
    rw [hL6.2] at b; exact ⟨a, b⟩
  have hc0 : adwStepChoice tie E bid w (ρ ⟨0, by decide⟩) (adwLeftoverAt tie E bid B ρ w 0) =
      some 0 := hstep0 0 (by decide) (by rw [hL0.1]; decide)
  have hc1 : adwStepChoice tie E bid w (ρ ⟨1, by decide⟩) (adwLeftoverAt tie E bid B ρ w 1) =
      some 0 := hstep0 1 (by decide) (by rw [hL1.1]; decide)
  have hc2 : adwStepChoice tie E bid w (ρ ⟨2, by decide⟩) (adwLeftoverAt tie E bid B ρ w 2) =
      some 0 := hstep0 2 (by decide) (by rw [hL2.1]; decide)
  have hc3 : adwStepChoice tie E bid w (ρ ⟨3, by decide⟩) (adwLeftoverAt tie E bid B ρ w 3) =
      some 0 := hstep0 3 (by decide) (by rw [hL3.1]; decide)
  have hc4 : adwStepChoice tie E bid w (ρ ⟨4, by decide⟩) (adwLeftoverAt tie E bid B ρ w 4) =
      some 0 := hstep0 4 (by decide) (by rw [hL4.1]; decide)
  have hc5 : adwStepChoice tie E bid w (ρ ⟨5, by decide⟩) (adwLeftoverAt tie E bid B ρ w 5) =
      some 0 := hstep0 5 (by decide) (by rw [hL5.1]; decide)
  have hc6 : adwStepChoice tie E bid w (ρ ⟨6, by decide⟩) (adwLeftoverAt tie E bid B ρ w 6) =
      some 1 := hstep1 6 (by decide) hL6.1 (by rw [hL6.2]; decide)
  have hc7 : adwStepChoice tie E bid w (ρ ⟨7, by decide⟩) (adwLeftoverAt tie E bid B ρ w 7) =
      some 1 := hstep1 7 (by decide) hL7.1 (by rw [hL7.2]; decide)
  have hfib0 : matchedQueriesFor (adwMatching tie E bid B ρ w) 0 = {0, 1, 2, 3, 4, 5} := by
    ext q; rw [mem_matchedQueriesFor]
    have hqρ : ρ ⟨q.val, by simp [q.isLt]⟩ = q := Fin.ext rfl
    rw [← hqρ, adwMatching_mem_iff]
    fin_cases q
    · exact iff_of_true hc0 (by decide)
    · exact iff_of_true hc1 (by decide)
    · exact iff_of_true hc2 (by decide)
    · exact iff_of_true hc3 (by decide)
    · exact iff_of_true hc4 (by decide)
    · exact iff_of_true hc5 (by decide)
    · rw [show (⟨6, _⟩ : Fin (Fintype.card (Fin 8))) = ⟨6, by decide⟩ from rfl]
      change adwStepChoice tie E bid w (ρ ⟨6, by decide⟩) (adwLeftoverAt tie E bid B ρ w 6) =
        some 0 ↔ (6 : Fin 8) ∈ {0, 1, 2, 3, 4, 5}
      rw [hc6]; decide
    · change adwStepChoice tie E bid w (ρ ⟨7, by decide⟩) (adwLeftoverAt tie E bid B ρ w 7) =
        some 0 ↔ (7 : Fin 8) ∈ {0, 1, 2, 3, 4, 5}
      rw [hc7]; decide
  have hfib1 : matchedQueriesFor (adwMatching tie E bid B ρ w) 1 = {6, 7} := by
    ext q; rw [mem_matchedQueriesFor]
    have hqρ : ρ ⟨q.val, by simp [q.isLt]⟩ = q := Fin.ext rfl
    rw [← hqρ, adwMatching_mem_iff]
    fin_cases q
    · change adwStepChoice tie E bid w (ρ ⟨0, by decide⟩) (adwLeftoverAt tie E bid B ρ w 0) =
        some 1 ↔ (0 : Fin 8) ∈ {6, 7}
      rw [hc0]; decide
    · change adwStepChoice tie E bid w (ρ ⟨1, by decide⟩) (adwLeftoverAt tie E bid B ρ w 1) =
        some 1 ↔ (1 : Fin 8) ∈ {6, 7}
      rw [hc1]; decide
    · change adwStepChoice tie E bid w (ρ ⟨2, by decide⟩) (adwLeftoverAt tie E bid B ρ w 2) =
        some 1 ↔ (2 : Fin 8) ∈ {6, 7}
      rw [hc2]; decide
    · change adwStepChoice tie E bid w (ρ ⟨3, by decide⟩) (adwLeftoverAt tie E bid B ρ w 3) =
        some 1 ↔ (3 : Fin 8) ∈ {6, 7}
      rw [hc3]; decide
    · change adwStepChoice tie E bid w (ρ ⟨4, by decide⟩) (adwLeftoverAt tie E bid B ρ w 4) =
        some 1 ↔ (4 : Fin 8) ∈ {6, 7}
      rw [hc4]; decide
    · change adwStepChoice tie E bid w (ρ ⟨5, by decide⟩) (adwLeftoverAt tie E bid B ρ w 5) =
        some 1 ↔ (5 : Fin 8) ∈ {6, 7}
      rw [hc5]; decide
    · exact iff_of_true hc6 (by decide)
    · exact iff_of_true hc7 (by decide)
  change adwFakeMoney tie E bid B ρ w = 4
  rw [adwFakeMoney_def, adwFakeMoneyOf_def, Fin.sum_univ_two, hfib0, hfib1]
  decide

/-- Concrete instantiation of `adwSmall_asymptotic_competitive` on `adwSmallWitness*`. -/
theorem adwSmallWitness_asymptotic_competitive :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ ν : ℕ in Filter.atTop,
        1 - (Real.exp 1)⁻¹ - ε ≤
          (∫ w, (adwRealMoney (canonicalTie (Fin 2)) (adwSmallWitnessE ν) (adwSmallWitnessBid ν)
            (adwSmallWitnessB ν) (adwSmallWitnessArrival ν) w : ℝ) ∂rankMeasure (Fin 2)) /
            (adwordsWeight (adwSmallWitnessBid ν) (adwSmallWitnessP ν) : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ ν : ℕ in Filter.atTop,
        1 - (Real.exp 1)⁻¹ - ε ≤
          (∫ w, (adwordsWeight (adwSmallWitnessBid ν)
            (adwFeasibleMatching (canonicalTie (Fin 2)) (adwSmallWitnessE ν)
              (adwSmallWitnessBid ν) (adwSmallWitnessB ν) (adwSmallWitnessArrival ν) w) : ℝ)
            ∂rankMeasure (Fin 2)) /
            (adwordsWeight (adwSmallWitnessBid ν) (adwSmallWitnessP ν) : ℝ)) := by
  obtain ⟨hgen, hcomp, hns, _, _, _, _, _, htend⟩ := adwSmallWitness_properties
  have h := adwSmall_asymptotic_competitive (fun _ ↦ canonicalTie (Fin 2))
    adwSmallWitnessE adwSmallWitnessBid adwSmallWitnessB adwSmallWitnessP adwSmallWitnessArrival
    hgen hcomp hns htend
  exact ⟨h.1, h.2.1⟩

end SmallSequenceWitness

end Papers.arxiv_2107_10777
