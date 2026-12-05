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

public import Papers.arxiv_2107_10777.SingleValuedThreshold

/-!
# Competitive Analysis of Algorithm $\mathcal{A}_2$ for Single-Valued Adwords

Completion of the $(1 - 1/e)$ randomized competitive analysis and budget-obliviousness guarantee
for Algorithm $\mathcal{A}_2$ on `SINGLE-VALUED` Adwords in `arXiv:2107.10777`:

1. **Threshold rank and Claim `\label{claim.alpha}`**: defines `svThresholdRank z = 1 + log (1 - z)`
   solving `exp (w - 1) = 1 - z` on `[0, 1 - e⁻¹]`, and proves `svDegree_ge_card_thresholdRank`,
   `svDegree_ge_card_thresholdRank_of_isJStar`, `svRevenue_ge_card_thresholdRank`, and
   `svRevenue_ge_card_thresholdRank_of_isJStar`.
2. **$j$-star expected contribution bound**: splits `rankMeasure A` at
   coordinate `j` via `integral_rankMeasure_split` and integrates the conditional revenue bound to
   establish `svSubStarContribution_ge` and `svStarContribution_ge`.
3. **Main competitive-ratio and budget-obliviousness theorems**:
`svExpectedWeight_ge_of_isOfflineBMatching`,
   `svExpectedWeight_ge_of_isCompleteBMatching`, `svCompetitiveRatio_complete`,
   `svCompetitiveRatio_offline`, and the bundled headline theorem `svMainTheorem`.
4. **Non-degenerate heterogeneous multi-bidder witness**: `svWitness_competitive` on `Fin 5 × Fin 2`
   with distinct bids `b = (2, 5)`, distinct capacities `k = (2, 3)` (`k > 1`), cross-bidder
   contention, and weight `19`.

## Main declarations

- `svThresholdRank`, `svThresholdRank_mem_Icc`.
- `svDegree_ge_card_thresholdRank`, `svDegree_ge_card_thresholdRank_of_isJStar`,
  `svRevenue_ge_card_thresholdRank`, `svRevenue_ge_card_thresholdRank_of_isJStar`.
- `svSubStarContribution_ge`, `svStarContribution_ge`.
- `svExpectedWeight_ge_of_isOfflineBMatching`, `svExpectedWeight_ge_of_isCompleteBMatching`,
  `svCompetitiveRatio_complete`, `svCompetitiveRatio_offline`, `svMainTheorem`.
- `svWitness_competitive`.

## Source correspondence

- `\label{claim.alpha}` (`Single-Valued.tex`, lines 221–232): `svThresholdRank`,
  `svThresholdRank_mem_Icc`, `svDegree_ge_card_thresholdRank`,
  `svDegree_ge_card_thresholdRank_of_isJStar`, `svRevenue_ge_card_thresholdRank`,
  `svRevenue_ge_card_thresholdRank_of_isJStar`.
- `\label{lem.star}` (`Single-Valued.tex`, lines 209–263): `svSubStarContribution_ge`,
  `svStarContribution_ge`.
- `\label{thm.Single}`, `\label{rem.complete-matching}` (`Single-Valued.tex`, lines 340–353;
  `Prelim.tex`, lines 54–57): `svExpectedWeight_ge_of_isOfflineBMatching`,
  `svExpectedWeight_ge_of_isCompleteBMatching`, `svCompetitiveRatio_complete`,
  `svCompetitiveRatio_offline`, `svMainTheorem`, `svWitness_competitive`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Threshold Rank and Claim `\label{claim.alpha}` -/

section ThresholdRankAndAlpha

/-- Threshold rank `w_l = 1 + log (1 - z)` solving `exp (w_l - 1) = 1 - z` for
`z ∈ [0, 1 - e⁻¹]`. -/
def svThresholdRank (z : ℝ) : ℝ :=
  1 + Real.log (1 - z)

/-- Definitional unfolding of `svThresholdRank`. -/
theorem svThresholdRank_def (z : ℝ) : svThresholdRank z = 1 + Real.log (1 - z) := by rfl

/-- For `z ∈ [0, 1 - e⁻¹]`, `svThresholdRank z ∈ [0, 1]` and
`exp (svThresholdRank z - 1) = 1 - z`. -/
theorem svThresholdRank_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 - (Real.exp 1)⁻¹)) :
    svThresholdRank z ∈ Set.Icc (0 : ℝ) 1 ∧ Real.exp (svThresholdRank z - 1) = 1 - z := by
  have hsubPos : 0 < 1 - z := by linarith [hz.2, inv_pos.mpr (Real.exp_pos 1)]
  have hlog : -1 ≤ Real.log (1 - z) := by
    rw [← Real.log_exp (-1), Real.exp_neg]
    exact Real.log_le_log (inv_pos.mpr (Real.exp_pos 1)) (by linarith [hz.2])
  exact ⟨⟨by rw [svThresholdRank_def]; linarith,
    by rw [svThresholdRank_def]; linarith [Real.log_nonpos hsubPos.le (by linarith [hz.1])]⟩,
    by rw [svThresholdRank_def, add_sub_cancel_left, Real.exp_log hsubPos]⟩

section ClaimAlpha

variable {Q A : Type*} [Fintype Q] [Fintype A]
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)

/-- Claim `\label{claim.alpha}` (degree form for partial `j`-stars `IsSubJStar`): advertiser `j`'s
final degree `svDegree` is at least the number of star indices `l` with `w j < svThresholdRank z_l`,
where `z_l = svTruncThreshold ... j (iSeq l) / b j`. -/
theorem svDegree_ge_card_thresholdRank {w : A → ℝ} (hw : ∀ a, w a ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} (hwj : 0 ≤ w j) (hbj : 0 < b j)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {m : ℕ} {iSeq : Fin m → Q}
    (hsub : IsSubJStar E k j m iSeq) :
    (Finset.univ.filter fun l ↦
        w j < svThresholdRank (svTruncThreshold tie E b k w ρ j (iSeq l) / (b j : ℝ))).card ≤
      svDegree tie E b k w ρ j := by
  classical
  obtain ⟨hm, hiInj, hiE⟩ := isSubJStar_iff.mp hsub
  by_cases hfull : svDegree tie E b k w ρ j = k j
  · rw [hfull]
    exact (Finset.card_filter_le _ _).trans (by simpa using hm)
  · have hdegLt : svDegree tie E b k w ρ j < k j :=
      lt_of_le_of_ne (svDegree_le tie E b k w ρ j) hfull
    have hkjPos : 0 < k j := lt_of_le_of_lt (Nat.zero_le _) hdegLt
    rw [svDegree_def, ← Finset.card_image_of_injective _ hiInj]
    refine Finset.card_le_card fun q hq ↦ ?_
    obtain ⟨l, hlS, rfl⟩ := Finset.mem_image.mp hq
    have hbjPos : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr hbj
    let z := svTruncThreshold tie E b k w ρ j (iSeq l) / (b j : ℝ)
    have hU := svTruncThreshold_mem_Icc tie E b k hw ρ j (iSeq l)
    have hTh := svThresholdRank_mem_Icc ⟨div_nonneg hU.1 hbjPos.le,
      (div_le_iff₀ hbjPos).mpr (by simpa [mul_comm] using hU.2)⟩
    have huLt : svTruncThreshold tie E b k w ρ j (iSeq l) < (b j : ℝ) * (1 - (Real.exp 1)⁻¹) := by
      have hexp0 : (Real.exp 1)⁻¹ < Real.exp (svThresholdRank z - 1) := by
        rw [← Real.exp_neg]
        exact Real.exp_lt_exp.mpr (by linarith [lt_of_le_of_lt hwj (Finset.mem_filter.mp hlS).2])
      exact ((div_lt_iff₀ hbjPos).mp (by rw [hTh.2] at hexp0; linarith)).trans_eq (mul_comm _ _)
    have hutLtEb : svUtilityWithout tie E b k w ρ j (iSeq l) < svEffectiveBid b w j := by
      have hutEq : svUtilityWithout tie E b k w ρ j (iSeq l) =
          svTruncThreshold tie E b k w ρ j (iSeq l) := by
        rw [svTruncThreshold_def] at huLt ⊢
        rcases le_total (svUtilityWithout tie E b k w ρ j (iSeq l))
            ((b j : ℝ) * (1 - (Real.exp 1)⁻¹)) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at huLt
          exact absurd huLt (lt_irrefl _)
      have hzLtP : z < 1 - rankPrice w j := by
        rw [rankPrice_def]
        linarith [hTh.2 ▸ Real.exp_lt_exp.mpr
          (by linarith [(Finset.mem_filter.mp hlS).2] : w j - 1 < svThresholdRank z - 1)]
      rw [hutEq, svEffectiveBid_def]
      simpa [z, div_mul_cancel₀ _ hbjPos.ne', mul_comm] using mul_lt_mul_of_pos_right hzLtP hbjPos
    let t := ρ.symm (iSeq l)
    have ht : ρ t = iSeq l := ρ.apply_symm_apply (iSeq l)
    have hnoSurp := (svNoSurpassing_iff tie E b k w ρ j).mp
      (svNoSurpassing_of_injOn tie E b k w ρ j heb) t fun a ha ↦ by
        rw [svNeighborMultisetWithout_eq_svNeighborMultiset] at ha
        have hle := (svUtility_step_spec tie (svWithoutBidderEdges E j) b
          (svWithoutBidderCap k j) w ρ t).1 a ha
        rw [ht, svUtility_def, ← svMatchingWithout_def, ← svUtilityWithout_def] at hle
        exact lt_of_le_of_lt hle hutLtEb
    have hjAv : j ∈ svNeighborMultiset tie E b k w ρ t := by
      rw [mem_svNeighborMultiset_iff, ht]
      refine ⟨hiE l, lt_of_le_of_lt (Finset.card_le_card fun q hq ↦ ?_)
        (svDegree_def tie E b k w ρ j ▸ hdegLt)⟩
      rw [mem_matchedQueriesFor] at hq ⊢
      exact svMatchingAt_subset_svMatching tie E b k w ρ t.isLt.le hq
    obtain ⟨a0, ha0S, ha0E, ha0U⟩ := (svUtility_step_spec tie E b k w ρ t).2.1 ⟨j, hjAv⟩
    have ha0Pos : 0 < k a0 :=
      lt_of_le_of_lt (Nat.zero_le _) ((mem_svNeighborMultiset_iff tie E b k w ρ t a0).mp ha0S).2
    have ha0Eq : a0 = j := heb ha0Pos hkjPos (le_antisymm (hnoSurp a0 ha0S)
      (ha0U ▸ (svUtility_step_spec tie E b k w ρ t).1 j hjAv))
    subst ha0Eq
    exact mem_matchedQueriesFor.mpr (ht ▸ ha0E)

/-- Claim `\label{claim.alpha}` (degree form for a full `j`-star `IsJStar`). -/
theorem svDegree_ge_card_thresholdRank_of_isJStar {w : A → ℝ} (hw : ∀ a, w a ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} (hwj : 0 ≤ w j) (hbj : 0 < b j)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {iSeq : Fin (k j) → Q}
    (hstar : IsJStar E k j iSeq) :
    (Finset.univ.filter fun l ↦
        w j < svThresholdRank (svTruncThreshold tie E b k w ρ j (iSeq l) / (b j : ℝ))).card ≤
      svDegree tie E b k w ρ j := by
  exact svDegree_ge_card_thresholdRank tie E b k hw ρ hwj hbj heb hstar.isSubJStar

/-- Claim `\label{claim.alpha}` (revenue form for partial `j`-stars `IsSubJStar`):
`svRevenue ... j ≥ |S(w j)| * (b j * rankPrice w j)`. -/
theorem svRevenue_ge_card_thresholdRank {w : A → ℝ} (hw : ∀ a, w a ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} (hwj : 0 ≤ w j) (hbj : 0 < b j)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {m : ℕ} {iSeq : Fin m → Q}
    (hsub : IsSubJStar E k j m iSeq) :
    ((Finset.univ.filter fun l ↦
        w j < svThresholdRank (svTruncThreshold tie E b k w ρ j (iSeq l) / (b j : ℝ))).card : ℝ) *
      ((b j : ℝ) * rankPrice w j) ≤ svRevenue tie E b k w ρ j := by
  rw [svRevenue_def, svMatchingRevenue_def, ← svDegree_def]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (svDegree_ge_card_thresholdRank tie E b k hw ρ hwj hbj heb hsub))
    (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le)

/-- Claim `\label{claim.alpha}` (revenue form for a full `j`-star `IsJStar`). -/
theorem svRevenue_ge_card_thresholdRank_of_isJStar {w : A → ℝ} (hw : ∀ a, w a ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} (hwj : 0 ≤ w j) (hbj : 0 < b j)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {iSeq : Fin (k j) → Q}
    (hstar : IsJStar E k j iSeq) :
    ((Finset.univ.filter fun l ↦
        w j < svThresholdRank (svTruncThreshold tie E b k w ρ j (iSeq l) / (b j : ℝ))).card : ℝ) *
      ((b j : ℝ) * rankPrice w j) ≤ svRevenue tie E b k w ρ j := by
  exact svRevenue_ge_card_thresholdRank tie E b k hw ρ hwj hbj heb hstar.isSubJStar

end ClaimAlpha

end ThresholdRankAndAlpha

/-! ### $j$-Star Contribution Lower Bound -/

section StarBound

variable {Q A : Type*} [Fintype Q] [Fintype A]

private lemma intervalIntegrable_svRevenue_mergeRankCoord [DecidableEq A]
    (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (j : A)
    (wRest : {a : A // a ≠ j} → ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ svRevenue tie E b k (mergeRankCoord j x wRest) ρ j) volume 0 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ svRevenue tie E b k (mergeRankCoord j x wRest) ρ j) := by
    simp_rw [svRevenue_def]
    exact (isDiscreteMeasurable_svMatching_of_measurable tie E b k
      (fun a ↦ (measurable_pi_apply a).comp
        ((measurable_mergeRankCoord j).comp (measurable_id.prodMk measurable_const)))
      ρ).measurable_real (F := fun M x ↦ svMatchingRevenue b (mergeRankCoord j x wRest) M j)
      fun _ ↦ by
        simp_rw [svMatchingRevenue_def, rankPrice_def, mergeRankCoord_self]
        exact measurable_const.mul (measurable_const.mul (measurable_id.sub measurable_const).exp)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((Fintype.card Q : ℝ) * (b j : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (svRevenue_nonneg tie E b k _ ρ j), svRevenue_def, svMatchingRevenue_def]
  exact mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_le_of_le_one_right
    (Nat.cast_nonneg _) (rankPrice_le_one_of_le_one (by rw [mergeRankCoord_self]; exact hx.2)))
    (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos _ j).le) (Nat.cast_nonneg _)

private lemma intervalIntegrable_if_lt_exp (c t : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ c * (if x < t then Real.exp (x - 1) else 0)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  refine Integrable.of_bound (measurable_const.mul (Measurable.ite
    (measurableSet_lt measurable_id measurable_const) (measurable_id.sub measurable_const).exp
    measurable_const)).aestronglyMeasurable |c| ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg c) ?_
  split_ifs <;> [exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
    (Real.exp_le_one_iff.mpr (by linarith [hx.2])); simp]

omit [Fintype Q] [Fintype A] in
private lemma injective_svEffectiveBid_mergeRankCoord [DecidableEq A] (b : A → ℕ) {j : A}
    {wRest : {a : A // a ≠ j} → ℝ}
    (hwPair : Pairwise fun a₁ a₂ : {a : A // a ≠ j} ↦
      (b a₁.1 : ℝ) * (1 - rankPrice wRest a₁) ≠ (b a₂.1 : ℝ) * (1 - rankPrice wRest a₂))
    {x : ℝ} (hxNB : x ∉ ⋃ a : {a : A // a ≠ j},
      {y : ℝ | (b j : ℝ) * (1 - Real.exp (y - 1)) = (b a.1 : ℝ) * (1 - rankPrice wRest a)}) :
    Function.Injective (svEffectiveBid b (mergeRankCoord j x wRest)) := by
  intro a₁ a₂ heq
  by_contra hne
  by_cases h1 : a₁ = j
  · have h2 : a₂ ≠ j := fun h ↦ hne (h1.trans h.symm)
    refine hxNB (Set.mem_iUnion.mpr ⟨⟨a₂, h2⟩, ?_⟩)
    rw [h1] at heq
    simpa [svEffectiveBid_def, rankPrice_def, mergeRankCoord_self, mergeRankCoord_of_ne h2]
      using heq
  · by_cases h2 : a₂ = j
    · refine hxNB (Set.mem_iUnion.mpr ⟨⟨a₁, h1⟩, ?_⟩)
      rw [h2] at heq
      simpa [svEffectiveBid_def, rankPrice_def, mergeRankCoord_self, mergeRankCoord_of_ne h1] using
        heq.symm
    · refine hwPair (show (⟨a₁, h1⟩ : {a : A // a ≠ j}) ≠ ⟨a₂, h2⟩ from
        fun h ↦ hne (congrArg Subtype.val h)) ?_
      simpa [svEffectiveBid_def, rankPrice_def, mergeRankCoord_of_ne h1, mergeRankCoord_of_ne h2]
        using heq

private lemma svSubStar_inner_bound [DecidableEq A] (tie : A → ℕ) (E : Set (Q × A)) {b : A → ℕ}
    (k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} (hbj : 0 < b j) {m : ℕ}
    {iSeq : Fin m → Q} (hsub : IsSubJStar E k j m iSeq)
    {wRest : {a : A // a ≠ j} → ℝ} (hwIoc : ∀ a, wRest a ∈ Set.Ioc (0 : ℝ) 1)
    (hwPair : Pairwise fun a₁ a₂ : {a : A // a ≠ j} ↦
      (b a₁.1 : ℝ) * (1 - rankPrice wRest a₁) ≠ (b a₂.1 : ℝ) * (1 - rankPrice wRest a₂)) :
    (m : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) -
        ∑ l, svTruncThreshold tie E b k (mergeRankCoord j 0 wRest) ρ j (iSeq l) ≤
      ∫ x in (0 : ℝ)..1, svRevenue tie E b k (mergeRankCoord j x wRest) ρ j := by
  have hbjPos : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr hbj
  let w₀ := mergeRankCoord j 0 wRest
  let z : Fin m → ℝ := fun l ↦ svTruncThreshold tie E b k w₀ ρ j (iSeq l) / (b j : ℝ)
  let wTh : Fin m → ℝ := fun l ↦ svThresholdRank (z l)
  have hwThP : ∀ l, wTh l ∈ Set.Icc (0 : ℝ) 1 ∧ Real.exp (wTh l - 1) = 1 - z l := fun l ↦
    have hU := svTruncThreshold_mem_Icc tie E b k (fun a ↦ by
      by_cases haj : a = j
      · subst haj; simp [w₀]
      · simp [w₀, mergeRankCoord_of_ne haj, (hwIoc ⟨a, haj⟩).2]) ρ j (iSeq l)
    svThresholdRank_mem_Icc ⟨div_nonneg hU.1 hbjPos.le,
      (div_le_iff₀ hbjPos).mpr (by simpa [mul_comm] using hU.2)⟩
  have haeBad : ∀ᵐ x ∂volume, x ∉ ⋃ a : {a : A // a ≠ j}, {y : ℝ |
      (b j : ℝ) * (1 - Real.exp (y - 1)) = (b a.1 : ℝ) * (1 - rankPrice wRest a)} := by
    simp only [ae_iff, not_not]
    refine measure_iUnion_null fun a ↦ Set.Countable.measure_zero
      (Set.Subsingleton.countable fun x hx y hy ↦ by
        have he : Real.exp (x - 1) = Real.exp (y - 1) := by have := hx.trans hy.symm; nlinarith
        linarith [Real.exp_injective he]) volume
  have hAeIoc : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      (∑ l, (b j : ℝ) * (if x < wTh l then Real.exp (x - 1) else 0)) ≤
        svRevenue tie E b k (mergeRankCoord j x wRest) ρ j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae haeBad] with x hx hxNB
    let wx := mergeRankCoord j x wRest
    have hrev := svRevenue_ge_card_thresholdRank tie E b k (fun a ↦ by
        by_cases haj : a = j
        · subst haj; simpa [wx] using hx.2
        · simpa [wx, mergeRankCoord_of_ne haj] using (hwIoc ⟨a, haj⟩).2) ρ
      (by rw [mergeRankCoord_self]; exact hx.1.le)
      hbj (injective_svEffectiveBid_mergeRankCoord b hwPair hxNB).injOn hsub
    have hthEq : ∀ l, svTruncThreshold tie E b k wx ρ j (iSeq l) =
        svTruncThreshold tie E b k w₀ ρ j (iSeq l) := fun l ↦
      svTruncThreshold_mergeRankCoord_eq tie E b k ρ j (iSeq l) x 0 wRest
    have hcEq : ((Finset.univ.filter fun l ↦ wx j < svThresholdRank
        (svTruncThreshold tie E b k wx ρ j (iSeq l) / (b j : ℝ))).card : ℝ) *
          ((b j : ℝ) * rankPrice wx j) =
        ∑ l, (b j : ℝ) * (if x < wTh l then Real.exp (x - 1) else 0) := by
      simp only [rankPrice_def, mergeRankCoord_self, wx, hthEq]
      change ((Finset.univ.filter fun l ↦ x < wTh l).card : ℝ) *
        ((b j : ℝ) * Real.exp (x - 1)) = _
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    exact hcEq ▸ hrev
  have hmono : ∫ x in (0 : ℝ)..1, ∑ l, (b j : ℝ) * (if x < wTh l then Real.exp (x - 1) else 0) ≤
      ∫ x in (0 : ℝ)..1, svRevenue tie E b k (mergeRankCoord j x wRest) ρ j := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by
        convert IntervalIntegrable.sum Finset.univ
          (fun l _ ↦ intervalIntegrable_if_lt_exp (b j : ℝ) (wTh l)) with x
        simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_svRevenue_mergeRankCoord tie E b k ρ j wRest)) hAeIoc
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ intervalIntegrable_if_lt_exp _ (wTh l)] at hmono
  have ht : ∀ l, (∫ x in (0 : ℝ)..1, (b j : ℝ) * (if x < wTh l then Real.exp (x - 1) else 0)) =
      (b j : ℝ) * (1 - (Real.exp 1)⁻¹) - svTruncThreshold tie E b k w₀ ρ j (iSeq l) := fun l ↦ by
    rw [intervalIntegral.integral_const_mul, integral_exp_sub_one_indicator_Iio (hwThP l).1,
      (hwThP l).2]
    have hz : (b j : ℝ) * z l = svTruncThreshold tie E b k w₀ ρ j (iSeq l) :=
      mul_div_cancel₀ _ hbjPos.ne'
    linarith
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hmono
  linarith

/-- Partial `j`-star lower bound generalizing `\label{lem.star}` to `m ≤ k j` distinct neighbors
of `j` (`IsSubJStar`). -/
theorem svSubStarContribution_ge (tie : A → ℕ) (E : Set (Q × A)) {b : A → ℕ}
    (hb : ∀ a, 0 < b a) (k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} {m : ℕ}
    {iSeq : Fin m → Q} (hsub : IsSubJStar E k j m iSeq) :
    (m : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ svSubStarContribution tie E b k ρ j m iSeq := by
  classical
  have hTconst : ∀ l wRest, (fun x : ℝ ↦
      svTruncThreshold tie E b k (mergeRankCoord j x wRest) ρ j (iSeq l)) =
      fun _ ↦ svTruncThreshold tie E b k (mergeRankCoord j 0 wRest) ρ j (iSeq l) := fun l wRest ↦
    funext fun x ↦ svTruncThreshold_mergeRankCoord_eq tie E b k ρ j (iSeq l) x 0 wRest
  have hintT : ∀ l, Integrable (fun wRest : {a : A // a ≠ j} → ℝ ↦
      svTruncThreshold tie E b k (mergeRankCoord j 0 wRest) ρ j (iSeq l))
      (rankMeasure {a : A // a ≠ j}) := fun l ↦ by
    have hsp := ((measurePreserving_splitRankCoord j).symm.integrable_comp_emb
      (splitRankCoordEquiv j).symm.measurableEmbedding).mpr
      (integrable_svTruncThreshold tie E b k ρ j (iSeq l))
    simpa [show (fun wRest ↦ svTruncThreshold tie E b k (mergeRankCoord j 0 wRest) ρ j (iSeq l)) =
        fun wRest ↦ ∫ x, svTruncThreshold tie E b k (mergeRankCoord j x wRest) ρ j (iSeq l)
          ∂TauCeti.Probability.uniformMeasure 0 1 from funext fun wRest ↦ by
      rw [hTconst l wRest, integral_const, probReal_univ, one_smul]] using hsp.integral_prod_right
  have hintSum := integrable_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) ↦ hintT l
  have hRevBound : (m : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) -
      ∑ l, ∫ w, svTruncThreshold tie E b k w ρ j (iSeq l) ∂rankMeasure A ≤
      ∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A := by
    have hsp := ((measurePreserving_splitRankCoord j).symm.integrable_comp_emb
      (splitRankCoordEquiv j).symm.measurableEmbedding).mpr (integrable_svRevenue tie E b k ρ j)
    have hmono := integral_mono_ae
      ((integrable_const ((m : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹))).sub hintSum)
      (by simpa [TauCeti.Probability.integral_uniformMeasure zero_le_one]
        using hsp.integral_prod_right)
      (by
        filter_upwards [ae_rankMeasure_mem_Ioc (A := {a : A // a ≠ j}),
          ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne (Q := Unit) (A := {a : A // a ≠ j})
            (fun _ a ↦ (b a.1 : ℝ)) fun _ a ↦ Nat.cast_pos.mpr (hb a.1)] with wRest hw1 hw2
        exact svSubStar_inner_bound tie E k ρ (hb j) hsub hw1 (hw2 ()))
    rw [integral_rankMeasure_split j (integrable_svRevenue tie E b k ρ j)]
    simp_rw [Pi.sub_apply] at hmono
    rwa [integral_sub (integrable_const _) hintSum, integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun l _ ↦ hintT l, show ∑ l, ∫ wRest,
        svTruncThreshold tie E b k (mergeRankCoord j 0 wRest) ρ j (iSeq l)
        ∂rankMeasure {a : A // a ≠ j} = ∑ l, ∫ w, svTruncThreshold tie E b k w ρ j (iSeq l)
        ∂rankMeasure A from Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_rankMeasure_split j (integrable_svTruncThreshold tie E b k ρ j (iSeq l))]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun wRest ↦ by
        rw [hTconst l wRest, intervalIntegral.integral_const, sub_zero, one_smul])).symm]
      at hmono
  have hUtBound : ∑ l, ∫ w, svTruncThreshold tie E b k w ρ j (iSeq l) ∂rankMeasure A ≤
      ∑ l, ∫ w, svUtility tie E b k w ρ (iSeq l) ∂rankMeasure A :=
    Finset.sum_le_sum fun l _ ↦ integral_mono_ae
      (integrable_svTruncThreshold tie E b k ρ j (iSeq l)) (integrable_svUtility tie E b k ρ _)
      (by
        filter_upwards [ae_rankMeasure_mem_Ioc (A := A),
          ae_rankMeasure_injective_svEffectiveBid hb] with w hw1 heb
        exact svTruncThreshold_le_svUtility tie E b k (fun a ↦ (hw1 a).2) ρ j (iSeq l) heb.injOn)
  rw [svSubStarContribution_def]
  linarith

/-- Lemma `\label{lem.star}`: for any `j`-star `X_j = (j; i_1, ..., i_{k_j})` (`IsJStar`),
`(k j : ℝ) * (b j : ℝ) * (1 - e⁻¹) ≤ svStarContribution ... j iSeq`. -/
theorem svStarContribution_ge (tie : A → ℕ) (E : Set (Q × A)) {b : A → ℕ} (hb : ∀ a, 0 < b a)
    (k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) {j : A} {iSeq : Fin (k j) → Q}
    (hstar : IsJStar E k j iSeq) :
    (k j : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ svStarContribution tie E b k ρ j iSeq := by
  rw [svStarContribution_def, ← svSubStarContribution_def]
  exact svSubStarContribution_ge tie E hb k ρ hstar.isSubJStar

end StarBound

/-! ### Main Competitive-Ratio Theorems and Multi-Bidder Witness -/

section MainTheorems

variable {Q A : Type*} [Fintype Q] [Fintype A]

/-- Remark `\label{rem.complete-matching}` / general offline $b$-matching lower bound: for any
feasible offline $b$-matching `P`, Algorithm $\mathcal{A}_2$ achieves expected weight at least
`(1 - e⁻¹) * singleValuedWeight b P`. -/
theorem svExpectedWeight_ge_of_isOfflineBMatching (tie : A → ℕ) {E : Set (Q × A)}
    {b k : A → ℕ} (hb : ∀ j, 0 < b j) {P : Finset (Q × A)} (hP : IsOfflineBMatching E k P)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    (1 - (Real.exp 1)⁻¹) * (singleValuedWeight b P : ℝ) ≤
      ∫ w, (svWeight tie E b k w ρ : ℝ) ∂rankMeasure A := by
  classical
  obtain ⟨hQM, hCap⟩ := isOfflineBMatching_iff.mp hP
  have hQME := (isQueryMatching_iff.mp hQM).1
  have hstar : ∀ j : A, ((matchedQueriesFor P j).card : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      (∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A) +
        ∑ i ∈ matchedQueriesFor P j, ∫ w, svUtility tie E b k w ρ i ∂rankMeasure A := fun j ↦ by
    let eqv := (matchedQueriesFor P j).equivFin
    have hsub : IsSubJStar E k j (matchedQueriesFor P j).card (fun l ↦ (eqv.symm l).1) :=
      isSubJStar_iff.mpr ⟨hCap j, fun _ _ h ↦ eqv.symm.injective (Subtype.ext h),
        fun l ↦ hQME _ (mem_matchedQueriesFor.mp (eqv.symm l).2)⟩
    have hbound := svSubStarContribution_ge tie E hb k ρ hsub
    rw [svSubStarContribution_def, Equiv.sum_comp eqv.symm (fun q : matchedQueriesFor P j ↦
      ∫ w, svUtility tie E b k w ρ q.1 ∂rankMeasure A)] at hbound
    rw [Finset.sum_coe_sort (matchedQueriesFor P j)
      (fun q ↦ ∫ w, svUtility tie E b k w ρ q ∂rankMeasure A)] at hbound
    exact hbound
  have hsumAll := Finset.sum_le_sum (s := (Finset.univ : Finset A)) fun j _ ↦ hstar j
  rw [Finset.sum_add_distrib] at hsumAll
  have huLe : ∑ j : A, ∑ i ∈ matchedQueriesFor P j,
        ∫ w, svUtility tie E b k w ρ i ∂rankMeasure A ≤
      ∑ i : Q, ∫ w, svUtility tie E b k w ρ i ∂rankMeasure A :=
    sum_matchedQueriesFor_le_sum_univ hQM fun i ↦ integral_nonneg_of_ae (by
      filter_upwards [ae_rankMeasure_mem_Ioc] with w hw
      exact svUtility_nonneg tie E b k (fun a ↦ (hw a).2) ρ i)
  have hW : (1 - (Real.exp 1)⁻¹) * (singleValuedWeight b P : ℝ) =
      ∑ j : A, ((matchedQueriesFor P j).card : ℝ) * (b j : ℝ) * (1 - (Real.exp 1)⁻¹) := by
    rw [singleValuedWeight_def, sum_queryMatching_eq_sum_fiber P fun _ j ↦ b j, Nat.cast_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_const, smul_eq_mul, Nat.cast_mul]
      ring
  rw [svExpectedWeight_eq_sum_svUtility_add_sum_svRevenue]
  linarith

/-- Theorem `\label{thm.Single}` (expected-weight form for complete offline $b$-matchings). -/
theorem svExpectedWeight_ge_of_isCompleteBMatching (tie : A → ℕ) {E : Set (Q × A)}
    {b k : A → ℕ} (hb : ∀ j, 0 < b j) {P : Finset (Q × A)} (hP : IsCompleteBMatching E k P)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    (1 - (Real.exp 1)⁻¹) * (singleValuedWeight b P : ℝ) ≤
      ∫ w, (svWeight tie E b k w ρ : ℝ) ∂rankMeasure A := by
  exact svExpectedWeight_ge_of_isOfflineBMatching tie hb hP.isOfflineBMatching ρ

/-- Theorem `\label{thm.Single}`: under `IsSingleValuedParams b k`, `[Nonempty A]`, and a complete
offline $b$-matching `P`, Algorithm $\mathcal{A}_2$ achieves competitive ratio at least `1 - e⁻¹`
and its per-query selection rule is budget-oblivious. -/
theorem svCompetitiveRatio_complete [Nonempty A] {E : Set (Q × A)} {b k : A → ℕ}
    (hbk : IsSingleValuedParams b k) {P : Finset (Q × A)} (hP : IsCompleteBMatching E k P)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    1 - (Real.exp 1)⁻¹ ≤ (∫ w, (svWeight (canonicalTie A) E b k w ρ : ℝ) ∂rankMeasure A) /
        (singleValuedWeight b P : ℝ) ∧
    ∀ (w : A → ℝ) (neighbors : Set A),
      IsBudgetObliviousStep (svStepChoice (canonicalTie A) b w neighbors) := by
  obtain ⟨hb, hk⟩ := isSingleValuedParams_iff.mp hbk
  have hj₀ : A := Classical.arbitrary A
  have hwPos : (0 : ℝ) < (singleValuedWeight b P : ℝ) := Nat.cast_pos.mpr (by
    rw [singleValuedWeight_eq_sum_mul b hP]
    exact lt_of_lt_of_le (Nat.mul_pos (hk hj₀) (hb hj₀))
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j * b j)) (Finset.mem_univ hj₀)))
  exact ⟨(le_div_iff₀ hwPos).mpr
    (svExpectedWeight_ge_of_isCompleteBMatching (canonicalTie A) hb hP ρ),
    fun w neighbors ↦ isBudgetObliviousStep_svStepChoice (canonicalTie A) b w neighbors⟩

/-- Competitive-ratio bound for arbitrary positive-weight offline $b$-matchings. -/
theorem svCompetitiveRatio_offline {E : Set (Q × A)} {b k : A → ℕ} (hb : ∀ j, 0 < b j)
    {P : Finset (Q × A)} (hP : IsOfflineBMatching E k P) (hW : 0 < singleValuedWeight b P)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    1 - (Real.exp 1)⁻¹ ≤ (∫ w, (svWeight (canonicalTie A) E b k w ρ : ℝ) ∂rankMeasure A) /
        (singleValuedWeight b P : ℝ) := by
  exact (le_div_iff₀ (Nat.cast_pos.mpr hW)).mpr
    (svExpectedWeight_ge_of_isOfflineBMatching (canonicalTie A) hb hP ρ)

/-- Bundled headline theorem for Algorithm $\mathcal{A}_2$: under
`IsSingleValuedParams b k`, `[Nonempty A]`, and any complete offline $b$-matching `P`, Algorithm
$\mathcal{A}_2$ achieves `(1 - e⁻¹)` competitive ratio, produces a feasible offline $b$-matching
in every run, satisfies online prefix causality, and uses a budget-oblivious step rule. -/
theorem svMainTheorem [Nonempty A] (tie : A → ℕ) {E : Set (Q × A)} {b k : A → ℕ}
    (hbk : IsSingleValuedParams b k) {P : Finset (Q × A)} (hP : IsCompleteBMatching E k P)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    1 - (Real.exp 1)⁻¹ ≤
        (∫ w, (svWeight tie E b k w ρ : ℝ) ∂rankMeasure A) / (singleValuedWeight b P : ℝ) ∧
      (∀ w : A → ℝ, IsOfflineBMatching E k (svMatching tie E b k w ρ)) ∧
      (∀ (w : A → ℝ) (E' : Set (Q × A)) (ρ' : Fin (Fintype.card Q) ≃ Q) (m : ℕ),
        (∀ t : Fin (Fintype.card Q), t.val < m →
          ρ t = ρ' t ∧ ∀ j : A, ((ρ t, j) ∈ E ↔ (ρ' t, j) ∈ E')) →
        ∀ t : Fin (Fintype.card Q), t.val < m → ∀ j : A,
          ((ρ t, j) ∈ svMatching tie E b k w ρ ↔
            (ρ' t, j) ∈ svMatching tie E' b k w ρ')) ∧
      (∀ (w : A → ℝ) (neighbors : Set A),
        IsBudgetObliviousStep (svStepChoice tie b w neighbors)) := by
  obtain ⟨hb, hk⟩ := isSingleValuedParams_iff.mp hbk
  have hj₀ : A := Classical.arbitrary A
  have hwPos : (0 : ℝ) < (singleValuedWeight b P : ℝ) := Nat.cast_pos.mpr (by
    rw [singleValuedWeight_eq_sum_mul b hP]
    exact lt_of_lt_of_le (Nat.mul_pos (hk hj₀) (hb hj₀))
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j * b j)) (Finset.mem_univ hj₀)))
  exact ⟨(le_div_iff₀ hwPos).mpr (svExpectedWeight_ge_of_isCompleteBMatching tie hb hP ρ),
    fun w ↦ isOfflineBMatching_svMatching tie E b k w ρ,
    fun w _ _ m hpref ↦ (svMatching_prefix_causal tie b k w m hpref).2,
    fun w neighbors ↦ isBudgetObliviousStep_svStepChoice tie b w neighbors⟩

/-! ### Non-Degenerate Multi-Bidder Witness -/

/-- Non-degenerate heterogeneous two-bidder intended-domain witness on `Fin 5` queries with
distinct bids `b = (2, 5)`, distinct capacities `k = (2, 3)` (`k j > 1`), cross-bidder contention,
and weight `19`, jointly satisfying `IsSingleValuedParams` and `IsCompleteBMatching` and
instantiating `svMainTheorem`. -/
theorem svWitness_competitive :
    let b : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 5
    let k : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 3
    let E : Set (Fin 5 × Fin 2) :=
      {e : Fin 5 × Fin 2 |
        (e.1.val < 2 ∧ e.2 = 0) ∨ (2 ≤ e.1.val ∧ e.2 = 1) ∨ (e.1 = 1 ∧ e.2 = 1)}
    let P : Finset (Fin 5 × Fin 2) := {(0, 0), (1, 0), (2, 1), (3, 1), (4, 1)}
    b 0 ≠ b 1 ∧ (∀ j : Fin 2, 1 < k j) ∧
      IsSingleValuedParams b k ∧ IsCompleteBMatching E k P ∧ singleValuedWeight b P = 19 ∧
      1 - (Real.exp 1)⁻¹ ≤
        (∫ w, (svWeight (canonicalTie (Fin 2)) E b k w (Equiv.refl (Fin 5)) : ℝ)
          ∂rankMeasure (Fin 2)) / 19 := by
  intro b k E P
  have hbNe : b 0 ≠ b 1 := by decide
  have hkGt : ∀ j : Fin 2, 1 < k j := fun j ↦ by fin_cases j <;> decide
  have hbk : IsSingleValuedParams b k := by
    rw [isSingleValuedParams_iff]
    exact ⟨fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  have hP : IsCompleteBMatching E k P := by
    rw [isCompleteBMatching_iff, isQueryMatching_iff]
    refine ⟨⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩, fun j ↦ ?_⟩
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · have h0 : matchedQueriesFor P 0 = {0, 1} := by
        ext q
        simp only [mem_matchedQueriesFor, P, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        fin_cases q <;> decide
      have h1 : matchedQueriesFor P 1 = {2, 3, 4} := by
        ext q
        simp only [mem_matchedQueriesFor, P, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        fin_cases q <;> decide
      fin_cases j <;> simp [h0, h1, k]
  have hW : singleValuedWeight b P = 19 := by
    rw [singleValuedWeight_eq_sum_mul b hP, Fin.sum_univ_two]
    norm_num [b, k]
  have hmain := svMainTheorem (canonicalTie (Fin 2)) hbk hP (Equiv.refl (Fin 5))
  exact ⟨hbNe, hkGt, hbk, hP, hW, by simpa [hW] using hmain.1⟩

end MainTheorems

end Papers.arxiv_2107_10777
