module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banafsheh Behzad, Bhavana Bheem, Daniela
   Elizondo, Deyana Marsh, Susan Martonosi, "Prevalence and Propagation of Fake News",
   arXiv:2106.09586 (v1), https://arxiv.org/abs/2106.09586, DOI:
   https://doi.org/10.1080/2330443X.2023.2190368. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09586.Model
public import Mathlib.Topology.Order.LocalExtr

/-!
# Optimal Single-Reader Article Selection

This module formalizes Section 3.1 (`FakeNews_arXiv.tex:136–167`) of Behzad, Bheem, Elizondo,
Marsh, and Martonosi (`arXiv:2106.09586v1`), solving the constrained optimization problems faced by
a malicious agent targeting a single reader with political belief `B ∈ [-1, 1]` over the feasible
bias-truth region `|b| + t ≤ 1`, `b ∈ [-1, 1]`, `t ∈ [0, 1]`.

## Main declarations

- `Papers.arxiv_2106_09586.sharingProb_not_isLocalMax`,
  `Papers.arxiv_2106_09586.sharingProb_not_isLocalMaxOn_interior`: `sharingProb` has no local
  maximum on `ℝ × ℝ` and no local maximum on the interior `|b| + t < 1` of `feasibleRegion`, so
  constrained maximizers lie on the boundary `|b| + t = 1`.
- `Papers.arxiv_2106_09586.singleReaderOptBias`,
  `Papers.arxiv_2106_09586.singleReaderOptTruth`,
  `Papers.arxiv_2106_09586.singleReaderOpt_mem_and_isMaxOn`,
  `Papers.arxiv_2106_09586.sharingProb_le_singleReaderOpt`,
  `Papers.arxiv_2106_09586.sharingProb_eq_singleReaderOpt_iff`: piecewise optimal article
  parameters (split at `|B| = 1 / 2`) achieving the unique global maximum of `sharingProb` over
  `feasibleRegion` and along `t = 1 - |b|`.
- `Papers.arxiv_2106_09586.sharingProb_zeroBias_le_one`,
  `Papers.arxiv_2106_09586.sharingProb_zeroTruth_le_belief`: boundary optima along `b = 0`
  (`t = 1`) and `t = 0` (`b = B`).
- `Papers.arxiv_2106_09586.fixedTruthOptBias`,
  `Papers.arxiv_2106_09586.sharingProb_fixedTruth_not_isLocalMaxOn`,
  `Papers.arxiv_2106_09586.sharingProb_le_fixedTruthOptBias`,
  `Papers.arxiv_2106_09586.sharingProb_eq_fixedTruthOptBias_iff`: optimal article bias for
  fixed truthfulness `t` (`B` when `t + |B| ≤ 1`, and the endpoint `±(1 - t)` matching the sign
  of `B` when `t + |B| > 1`, where the cross-section is strictly monotone and has no local
  maximum away from the optimal endpoint).
- `Papers.arxiv_2106_09586.sharingProb_le_fixedBias_opt`: optimal truthfulness `t = 1 - |b|`
  for fixed article bias `b`.
- `Papers.arxiv_2106_09586.singleReader_nonvacuity_witness`: joint satisfiability witness on
  intended-domain parameters from Table 2, Table 3, and Figure 1 of `arXiv:2106.09586v1`.

## Source correspondence

Formalizes Section 3 (`FakeNews_arXiv.tex:123–167`) and Section 3.1
(`FakeNews_arXiv.tex:136–167`) of `FakeNews_arXiv.tex` (`arXiv:2106.09586v1`).

## Formalization Notes

The Section 2 parameter positivity conditions `0 < fₗ, fᵣ` and `0 < kₗ, kᵣ` left implicit in
`FakeNews_arXiv.tex:89–103` are stated explicitly in the optimization theorems below.
-/

public section

namespace Papers.arxiv_2106_09586

section NoInteriorLocalMax

/-- The unconstrained function `(b, t) ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B` has no local maximum
anywhere on `ℝ × ℝ` when parameters are positive (Section 3.1). -/
theorem sharingProb_not_isLocalMax {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b t B : ℝ) :
    ¬ IsLocalMax (fun x : ℝ × ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 B) (b, t) := by
  intro hmax
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hball⟩ := hmax
  let y : ℝ × ℝ := (b, t + ε / 2)
  have hdist : dist y (b, t) < ε := by
    change max (dist b b) (dist (t + ε / 2) t) < ε
    rw [dist_self, Real.dist_eq]
    have hpos : 0 ≤ ε / 2 := by positivity
    rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_nonneg hpos]
    exact max_lt hε (half_lt_self hε)
  have hle := hball hdist
  have hlt : sharingProb fₗ fᵣ kₗ kᵣ b t B < sharingProb fₗ fᵣ kₗ kᵣ b (t + ε / 2) B :=
    sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b B (by linarith)
  exact not_lt_of_ge hle hlt

/-- No point `(b, t) ∈ feasibleRegion` with `|b| + t < 1` can be a local maximizer of
`sharingProb` relative to `feasibleRegion` (Section 3.1). -/
theorem sharingProb_not_isLocalMaxOn_interior {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t : ℝ} (hmem : (b, t) ∈ feasibleRegion) (hlt : |b| + t < 1) (B : ℝ) :
    ¬ IsLocalMaxOn (fun x : ℝ × ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 B) feasibleRegion (b, t) := by
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hball⟩ := hmax
  let δ : ℝ := min (ε / 2) (1 - (|b| + t))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hlt)
  have ht0 : 0 ≤ t := (mem_feasibleRegion_iff_nonneg b t).mp hmem |>.2
  have hy_mem : (b, t + δ) ∈ feasibleRegion := by
    rw [mem_feasibleRegion_iff_nonneg]
    refine ⟨?_, by linarith⟩
    have hδ_le : δ ≤ 1 - (|b| + t) := min_le_right _ _
    linarith
  have hy_dist : dist (b, t + δ) (b, t) < ε := by
    change max (dist b b) (dist (t + δ) t) < ε
    rw [dist_self, Real.dist_eq, show t + δ - t = δ by ring, abs_of_nonneg hδ_pos.le]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    exact max_lt hε (lt_of_le_of_lt hδ_le (half_lt_self hε))
  have hle := hball hy_dist hy_mem
  have hlt_val : sharingProb fₗ fᵣ kₗ kᵣ b t B < sharingProb fₗ fᵣ kₗ kᵣ b (t + δ) B :=
    sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b B (by linarith)
  exact not_lt_of_ge hle hlt_val

/-- Every global maximizer `(b, t) ∈ feasibleRegion` of `sharingProb` lies on the upper boundary
`|b| + t = 1` (`t = 1 - |b|`). -/
theorem eq_one_sub_abs_of_isMaxOn {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (hmem : (b, t) ∈ feasibleRegion)
    (hmax : IsMaxOn (fun x : ℝ × ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 B)
      feasibleRegion (b, t)) :
    t = 1 - |b| := by
  have hle : |b| + t ≤ 1 := (mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1
  by_contra hne
  have hlt : |b| + t < 1 := lt_of_le_of_ne hle (fun h ↦ hne (by linarith))
  exact sharingProb_not_isLocalMaxOn_interior hfₗ hfᵣ hkₗ hkᵣ hmem hlt B hmax.isLocalMaxOn

end NoInteriorLocalMax

section GlobalOptimalPair

/-- Optimal article bias `b*(B)` for a single reader of political belief `B`, splitting at
`|B| = 1 / 2` (Section 3.1). -/
noncomputable def singleReaderOptBias (B : ℝ) : ℝ :=
  if B ≥ 1 / 2 then B - 1 / 2
  else if B ≤ -1 / 2 then B + 1 / 2
  else 0

/-- Optimal article truthfulness `t*(B) = 1 - |b*(B)|` for a single reader of belief `B`
(Section 3.1). -/
noncomputable def singleReaderOptTruth (B : ℝ) : ℝ :=
  1 - |singleReaderOptBias B|

/-- Unfolding formula for `singleReaderOptBias`. -/
lemma singleReaderOptBias_def (B : ℝ) :
    singleReaderOptBias B =
      if B ≥ 1 / 2 then B - 1 / 2 else if B ≤ -1 / 2 then B + 1 / 2 else 0 := by
  unfold singleReaderOptBias
  rfl

/-- Unfolding formula for `singleReaderOptTruth`. -/
lemma singleReaderOptTruth_def (B : ℝ) :
    singleReaderOptTruth B = 1 - |singleReaderOptBias B| := by
  unfold singleReaderOptTruth
  rfl

/-- Branch formula for `singleReaderOptBias` when `B ≥ 1 / 2`. -/
lemma singleReaderOptBias_of_ge_half {B : ℝ} (hB : 1 / 2 ≤ B) :
    singleReaderOptBias B = -1 / 2 + B := by
  unfold singleReaderOptBias
  split_ifs
  · ring
  · linarith

/-- Branch formula for `singleReaderOptTruth` when `B ≥ 1 / 2`. -/
lemma singleReaderOptTruth_of_ge_half {B : ℝ} (hB : 1 / 2 ≤ B) :
    singleReaderOptTruth B = 3 / 2 - B := by
  unfold singleReaderOptTruth
  rw [singleReaderOptBias_of_ge_half hB, abs_of_nonneg (by linarith)]
  ring

/-- Branch formula for `singleReaderOptBias` when `B ≤ -1 / 2`. -/
lemma singleReaderOptBias_of_le_neg_half {B : ℝ} (hB : B ≤ -1 / 2) :
    singleReaderOptBias B = 1 / 2 + B := by
  unfold singleReaderOptBias
  split_ifs
  · linarith
  · ring

/-- Branch formula for `singleReaderOptTruth` when `B ≤ -1 / 2`. -/
lemma singleReaderOptTruth_of_le_neg_half {B : ℝ} (hB : B ≤ -1 / 2) :
    singleReaderOptTruth B = 3 / 2 + B := by
  unfold singleReaderOptTruth
  rw [singleReaderOptBias_of_le_neg_half hB, abs_of_nonpos (by linarith)]
  ring

/-- Branch formula for `singleReaderOptBias` when `|B| < 1 / 2`. -/
lemma singleReaderOptBias_of_abs_lt_half {B : ℝ} (hB : |B| < 1 / 2) :
    singleReaderOptBias B = 0 := by
  have hlt1 : ¬ (B ≥ 1 / 2) := not_le.mpr (abs_lt.mp hB).2
  have hlt2 : ¬ (B ≤ -1 / 2) := by linarith [(abs_lt.mp hB).1]
  unfold singleReaderOptBias
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hlt2)]

/-- Branch formula for `singleReaderOptTruth` when `|B| < 1 / 2`. -/
lemma singleReaderOptTruth_of_abs_lt_half {B : ℝ} (hB : |B| < 1 / 2) :
    singleReaderOptTruth B = 1 := by
  unfold singleReaderOptTruth
  rw [singleReaderOptBias_of_abs_lt_half hB, abs_zero, sub_zero]

/-- Reflection symmetry of the optimal single-reader bias. -/
lemma singleReaderOptBias_neg (B : ℝ) :
    singleReaderOptBias (-B) = -singleReaderOptBias B := by
  rcases le_or_gt (1 / 2) B with hB1 | hB1
  · have hneg : -B ≤ -1 / 2 := by linarith
    rw [singleReaderOptBias_of_ge_half hB1, singleReaderOptBias_of_le_neg_half hneg]
    ring
  · rcases le_or_gt B (-1 / 2) with hB2 | hB2
    · have hpos : 1 / 2 ≤ -B := by linarith
      rw [singleReaderOptBias_of_le_neg_half hB2, singleReaderOptBias_of_ge_half hpos]
      ring
    · have habs : |B| < 1 / 2 := abs_lt.mpr ⟨by linarith, hB1⟩
      have habs_neg : |-B| < 1 / 2 := by rwa [abs_neg]
      rw [singleReaderOptBias_of_abs_lt_half habs, singleReaderOptBias_of_abs_lt_half habs_neg,
        neg_zero]

/-- Reflection symmetry of the optimal single-reader truthfulness. -/
lemma singleReaderOptTruth_neg (B : ℝ) :
    singleReaderOptTruth (-B) = singleReaderOptTruth B := by
  unfold singleReaderOptTruth
  rw [singleReaderOptBias_neg, abs_neg]

/-- The optimal single-reader pair `(singleReaderOptBias B, singleReaderOptTruth B)` lies on the
upper boundary `|b| + t = 1`. -/
lemma singleReaderOpt_on_boundary (B : ℝ) :
    |singleReaderOptBias B| + singleReaderOptTruth B = 1 := by
  unfold singleReaderOptTruth
  ring

/-- For `B ∈ [-1, 1]`, the optimal single-reader pair belongs to `feasibleRegion`. -/
theorem singleReaderOpt_mem_feasibleRegion {B : ℝ} (hB : B ∈ Set.Icc (-1 : ℝ) 1) :
    (singleReaderOptBias B, singleReaderOptTruth B) ∈ feasibleRegion := by
  rw [mem_feasibleRegion_iff_nonneg, singleReaderOpt_on_boundary]
  refine ⟨le_rfl, ?_⟩
  rcases le_or_gt (1 / 2) B with h1 | h1
  · rw [singleReaderOptTruth_of_ge_half h1]
    linarith [hB.2]
  · rcases le_or_gt B (-1 / 2) with h2 | h2
    · rw [singleReaderOptTruth_of_le_neg_half h2]
      linarith [hB.1]
    · rw [singleReaderOptTruth_of_abs_lt_half (abs_lt.mpr ⟨by linarith, h1⟩)]
      norm_num

private lemma quadObj_boundary_le_singleReaderOpt (b B : ℝ) :
    (1 - |b| - (b - B) ^ 2 ≤
      singleReaderOptTruth B - (singleReaderOptBias B - B) ^ 2) ∧
    (1 - |b| - (b - B) ^ 2 =
      singleReaderOptTruth B - (singleReaderOptBias B - B) ^ 2 ↔
        b = singleReaderOptBias B) := by
  rcases le_or_gt (1 / 2) B with hB1 | hB1
  · rw [singleReaderOptBias_of_ge_half hB1, singleReaderOptTruth_of_ge_half hB1]
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]
      have hdiff : (3 / 2 - B - (-1 / 2 + B - B) ^ 2) - (1 - b - (b - B) ^ 2) =
          (b - (-1 / 2 + B)) ^ 2 := by ring
      constructor
      · linarith [sq_nonneg (b - (-1 / 2 + B))]
      · constructor
        · intro heq
          have hsq0 : (b - (-1 / 2 + B)) ^ 2 = 0 := by linarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        · rintro rfl
          linarith
    · rw [abs_of_neg hb]
      have hdiff : (3 / 2 - B - (-1 / 2 + B - B) ^ 2) - (1 + b - (b - B) ^ 2) =
          b ^ 2 + (2 * B + 1) * (-b) + (B - 1 / 2) ^ 2 := by ring
      have hpos : 0 < b ^ 2 + (2 * B + 1) * (-b) + (B - 1 / 2) ^ 2 := by
        have h1 : 0 < b ^ 2 := sq_pos_of_ne_zero hb.ne
        have h2 : 0 ≤ (2 * B + 1) * (-b) := mul_nonneg (by linarith) (by linarith)
        have h3 : 0 ≤ (B - 1 / 2) ^ 2 := sq_nonneg _
        linarith
      constructor
      · linarith
      · constructor
        · intro heq
          linarith
        · intro heq
          linarith
  · rcases le_or_gt B (-1 / 2) with hB2 | hB2
    · rw [singleReaderOptBias_of_le_neg_half hB2, singleReaderOptTruth_of_le_neg_half hB2]
      rcases le_or_gt b 0 with hb | hb
      · rw [abs_of_nonpos hb]
        have hdiff : (3 / 2 + B - (1 / 2 + B - B) ^ 2) - (1 + b - (b - B) ^ 2) =
            (b - (1 / 2 + B)) ^ 2 := by ring
        constructor
        · linarith [sq_nonneg (b - (1 / 2 + B))]
        · constructor
          · intro heq
            have hsq0 : (b - (1 / 2 + B)) ^ 2 = 0 := by linarith
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          · rintro rfl
            linarith
      · rw [abs_of_pos hb]
        have hdiff : (3 / 2 + B - (1 / 2 + B - B) ^ 2) - (1 - b - (b - B) ^ 2) =
            b ^ 2 + (1 - 2 * B) * b + (B + 1 / 2) ^ 2 := by ring
        have hpos : 0 < b ^ 2 + (1 - 2 * B) * b + (B + 1 / 2) ^ 2 := by
          have h1 : 0 < b ^ 2 := sq_pos_of_ne_zero hb.ne'
          have h2 : 0 ≤ (1 - 2 * B) * b := mul_nonneg (by linarith) hb.le
          have h3 : 0 ≤ (B + 1 / 2) ^ 2 := sq_nonneg _
          linarith
        constructor
        · linarith
        · constructor
          · intro heq
            linarith
          · intro heq
            linarith
    · have habs : |B| < 1 / 2 := abs_lt.mpr ⟨by linarith, hB1⟩
      rw [singleReaderOptBias_of_abs_lt_half habs, singleReaderOptTruth_of_abs_lt_half habs]
      rcases le_or_gt 0 b with hb | hb
      · rw [abs_of_nonneg hb]
        have hdiff : (1 - (0 - B) ^ 2) - (1 - b - (b - B) ^ 2) =
            b ^ 2 + (1 - 2 * B) * b := by ring
        have h2 : 0 ≤ (1 - 2 * B) * b := mul_nonneg (by linarith) hb
        constructor
        · linarith [sq_nonneg b]
        · constructor
          · intro heq
            have hsum0 : b ^ 2 + (1 - 2 * B) * b = 0 := by linarith
            have hsq0 : b ^ 2 = 0 := by nlinarith [sq_nonneg b]
            exact sq_eq_zero_iff.mp hsq0
          · rintro rfl
            ring
      · rw [abs_of_neg hb]
        have hdiff : (1 - (0 - B) ^ 2) - (1 + b - (b - B) ^ 2) =
            b ^ 2 + (1 + 2 * B) * (-b) := by ring
        have hpos : 0 < b ^ 2 + (1 + 2 * B) * (-b) := by
          have h1 : 0 < b ^ 2 := sq_pos_of_ne_zero hb.ne
          have h2 : 0 ≤ (1 + 2 * B) * (-b) := mul_nonneg (by linarith) (by linarith)
          linarith
        constructor
        · linarith
        · constructor
          · intro heq
            linarith
          · intro heq
            linarith

/-- Upper bound along `feasibleRegion`: for any `B : ℝ` and any feasible article
`(b, t) ∈ feasibleRegion`, `sharingProb` is bounded above by the value at
`(singleReaderOptBias B, singleReaderOptTruth B)` (which lies in `feasibleRegion` when
`B ∈ [-1, 1]`; see `singleReaderOpt_mem_and_isMaxOn`) (Section 3.1). -/
theorem sharingProb_le_singleReaderOpt {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (hmem : (b, t) ∈ feasibleRegion) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B ≤
      sharingProb fₗ fᵣ kₗ kᵣ (singleReaderOptBias B) (singleReaderOptTruth B) B := by
  rw [sharingProb_le_iff_le_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hbt : t ≤ 1 - |b| := by linarith [(mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1]
  have hbound := (quadObj_boundary_le_singleReaderOpt b B).1
  linarith

/-- Global constrained optimality (`IsMaxOn`) for a single reader: for `B ∈ [-1, 1]`,
`(singleReaderOptBias B, singleReaderOptTruth B)` lies in `feasibleRegion` and maximizes
`sharingProb` over `feasibleRegion` (Section 3.1). -/
theorem singleReaderOpt_mem_and_isMaxOn {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {B : ℝ} (hB : B ∈ Set.Icc (-1 : ℝ) 1) :
    (singleReaderOptBias B, singleReaderOptTruth B) ∈ feasibleRegion ∧
      IsMaxOn (fun x : ℝ × ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 B)
        feasibleRegion (singleReaderOptBias B, singleReaderOptTruth B) :=
  ⟨singleReaderOpt_mem_feasibleRegion hB,
    fun _ hx ↦ sharingProb_le_singleReaderOpt hfₗ hfᵣ hkₗ hkᵣ hx⟩

/-- Uniqueness of the global single-reader constrained maximizer over `feasibleRegion`
(Section 3.1). -/
theorem sharingProb_eq_singleReaderOpt_iff {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (hmem : (b, t) ∈ feasibleRegion) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B =
        sharingProb fₗ fᵣ kₗ kᵣ (singleReaderOptBias B) (singleReaderOptTruth B) B ↔
      b = singleReaderOptBias B ∧ t = singleReaderOptTruth B := by
  rw [sharingProb_eq_iff_eq_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hbt : t ≤ 1 - |b| := by linarith [(mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1]
  obtain ⟨hle, heq_iff⟩ := quadObj_boundary_le_singleReaderOpt b B
  constructor
  · intro heq
    have hb_eq : 1 - |b| - (b - B) ^ 2 =
        singleReaderOptTruth B - (singleReaderOptBias B - B) ^ 2 := by linarith
    have hb : b = singleReaderOptBias B := heq_iff.mp hb_eq
    have ht : t = 1 - |b| := by linarith
    refine ⟨hb, ?_⟩
    rw [ht, hb]
    rfl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Explicit boundary optimization along `t = 1 - |b|` for `b ∈ [-1, 1]` (Section 3.1). -/
theorem sharingProb_boundary_le_singleReaderOpt {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) (B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) B ≤
      sharingProb fₗ fᵣ kₗ kᵣ (singleReaderOptBias B) (singleReaderOptTruth B) B := by
  refine sharingProb_le_singleReaderOpt hfₗ hfᵣ hkₗ hkᵣ ?_
  rw [mem_feasibleRegion_iff_nonneg]
  refine ⟨by ring_nf; rfl, ?_⟩
  linarith [abs_le.mpr hb]

end GlobalOptimalPair

section BoundaryAndConstrainedSlices

/-- Along the unbiased boundary `b = 0` (`t ∈ [0, 1]`), propagation is uniquely maximized at
`t = 1` (Section 3.1). -/
theorem sharingProb_zeroBias_le_one {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ 0 t B ≤ sharingProb fₗ fᵣ kₗ kᵣ 0 1 B ∧
      (sharingProb fₗ fᵣ kₗ kᵣ 0 t B = sharingProb fₗ fᵣ kₗ kᵣ 0 1 B ↔ t = 1) := by
  constructor
  · exact (sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ 0 B).monotone ht.2
  · exact (sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ 0 B).injective.eq_iff

/-- Along the zero-truthfulness boundary `t = 0`, propagation is uniquely maximized at `b = B`
(Section 3.1). -/
theorem sharingProb_zeroTruth_le_belief {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (b B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b 0 B ≤ sharingProb fₗ fᵣ kₗ kᵣ B 0 B ∧
      (sharingProb fₗ fᵣ kₗ kᵣ b 0 B = sharingProb fₗ fᵣ kₗ kᵣ B 0 B ↔ b = B) := by
  rw [sharingProb_le_iff_le_quad hfₗ hfᵣ hkₗ hkᵣ,
    sharingProb_eq_iff_eq_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hsq : (b - B) ^ 2 ≥ 0 := sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro h
      have h0 : (b - B) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rintro rfl
      ring

/-- Optimal article bias `b*(t, B)` for fixed truthfulness `t ∈ [0, 1]` and reader belief
`B ∈ [-1, 1]` under the constraint `|b| + t ≤ 1` (Section 3.1). -/
noncomputable def fixedTruthOptBias (t B : ℝ) : ℝ :=
  if t + |B| ≤ 1 then B
  else if 0 ≤ B then 1 - t
  else -(1 - t)

/-- Unfolding formula for `fixedTruthOptBias`. -/
lemma fixedTruthOptBias_def (t B : ℝ) :
    fixedTruthOptBias t B =
      if t + |B| ≤ 1 then B else if 0 ≤ B then 1 - t else -(1 - t) := by
  unfold fixedTruthOptBias
  rfl

/-- When `t + |B| ≤ 1`, the optimal bias for fixed truthfulness `t` equals `B`. -/
@[simp]
lemma fixedTruthOptBias_of_add_abs_le {t B : ℝ} (h : t + |B| ≤ 1) :
    fixedTruthOptBias t B = B := by
  unfold fixedTruthOptBias
  exact ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

/-- When `t + |B| > 1` and `0 ≤ B`, the optimal bias for fixed `t` is the positive boundary
`1 - t`. -/
@[simp]
lemma fixedTruthOptBias_of_pos_of_one_lt {t B : ℝ} (h : 1 < t + |B|) (hB : 0 ≤ B) :
    fixedTruthOptBias t B = 1 - t := by
  unfold fixedTruthOptBias
  rw [ite_eq_right_iff.mpr (fun hle ↦ absurd h (not_lt.mpr hle)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn)]

/-- When `t + |B| > 1` and `B < 0`, the optimal bias for fixed `t` is the negative boundary
`-(1 - t)`. -/
@[simp]
lemma fixedTruthOptBias_of_neg_of_one_lt {t B : ℝ} (h : 1 < t + |B|) (hB : B < 0) :
    fixedTruthOptBias t B = -(1 - t) := by
  unfold fixedTruthOptBias
  rw [ite_eq_right_iff.mpr (fun hle ↦ absurd h (not_lt.mpr hle)),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hB))]

/-- In the constrained boundary case `t + |B| > 1`, `|fixedTruthOptBias t B| = 1 - t` for
`t ≤ 1`. -/
lemma abs_fixedTruthOptBias_of_one_lt {t B : ℝ} (ht : t ≤ 1) (h : 1 < t + |B|) :
    |fixedTruthOptBias t B| = 1 - t := by
  rcases le_or_gt 0 B with hB | hB
  · rw [fixedTruthOptBias_of_pos_of_one_lt h hB, abs_of_nonneg (sub_nonneg.mpr ht)]
  · rw [fixedTruthOptBias_of_neg_of_one_lt h hB, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht)]

/-- For any `t ∈ [0, 1]` and `B : ℝ`, `(fixedTruthOptBias t B, t)` belongs to `feasibleRegion`. -/
theorem fixedTruthOptBias_mem_feasibleRegion {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (B : ℝ) :
    (fixedTruthOptBias t B, t) ∈ feasibleRegion := by
  rw [mem_feasibleRegion_iff_nonneg]
  refine ⟨?_, ht.1⟩
  rcases le_or_gt (t + |B|) 1 with h | h
  · rw [fixedTruthOptBias_of_add_abs_le h]
    linarith
  · rw [abs_fixedTruthOptBias_of_one_lt ht.2 h]
    linarith

/-- When `t + |B| > 1` and `B > 0`, `b ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B` is strictly increasing on
`[-(1 - t), 1 - t]` (no interior local maximum along the feasible cross-section). -/
theorem sharingProb_fixedTruth_strictMonoOn_of_pos {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {t B : ℝ} (h : 1 < t + |B|) (hB : 0 < B) :
    StrictMonoOn (fun b ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) (Set.Icc (-(1 - t)) (1 - t)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [sharingProb_lt_iff_lt_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hB_gt : 1 - t < B := by
    rw [abs_of_pos hB] at h
    linarith
  have h1 : b₁ < B := lt_of_le_of_lt hb₁.2 hB_gt
  have h2 : b₂ < B := lt_of_le_of_lt hb₂.2 hB_gt
  have hsq : (b₂ - B) ^ 2 < (b₁ - B) ^ 2 := by
    have hdiff : (b₁ - B) ^ 2 - (b₂ - B) ^ 2 = (b₂ - b₁) * (2 * B - b₁ - b₂) := by ring
    have hpos : 0 < (b₂ - b₁) * (2 * B - b₁ - b₂) := by nlinarith
    linarith
  linarith

/-- When `t + |B| > 1` and `B < 0`, `b ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B` is strictly decreasing on
`[-(1 - t), 1 - t]` (no interior local maximum along the feasible cross-section). -/
theorem sharingProb_fixedTruth_strictAntiOn_of_neg {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {t B : ℝ} (h : 1 < t + |B|) (hB : B < 0) :
    StrictAntiOn (fun b ↦ sharingProb fₗ fᵣ kₗ kᵣ b t B) (Set.Icc (-(1 - t)) (1 - t)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [sharingProb_lt_iff_lt_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hB_lt : B < -(1 - t) := by
    rw [abs_of_neg hB] at h
    linarith
  have h1 : B < b₁ := lt_of_lt_of_le hB_lt hb₁.1
  have h2 : B < b₂ := lt_of_lt_of_le hB_lt hb₂.1
  have hsq : (b₁ - B) ^ 2 < (b₂ - B) ^ 2 := by
    have hdiff : (b₂ - B) ^ 2 - (b₁ - B) ^ 2 = (b₂ - b₁) * (b₁ + b₂ - 2 * B) := by ring
    have hpos : 0 < (b₂ - b₁) * (b₁ + b₂ - 2 * B) := by nlinarith
    linarith
  linarith

/-- When `t + |B| > 1`, the fixed-truthfulness cross-section
`b' ↦ sharingProb fₗ fᵣ kₗ kᵣ b' t B` has no local maximum on `[-(1 - t), 1 - t]` away from the
optimal endpoint `fixedTruthOptBias t B` (Section 3.1). -/
theorem sharingProb_fixedTruth_not_isLocalMaxOn {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (h : 1 < t + |B|) (hb : b ∈ Set.Icc (-(1 - t)) (1 - t))
    (hne : b ≠ fixedTruthOptBias t B) :
    ¬ IsLocalMaxOn (fun b' : ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ b' t B)
      (Set.Icc (-(1 - t)) (1 - t)) b := by
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hball⟩ := hmax
  have hB_ne : B ≠ 0 := by
    intro h0
    subst h0
    rw [abs_zero, add_zero] at h
    linarith [hb.1, hb.2]
  rcases le_or_gt 0 B with hB0 | hB0
  · have hB : 0 < B := lt_of_le_of_ne hB0 hB_ne.symm
    have hopt : fixedTruthOptBias t B = 1 - t := fixedTruthOptBias_of_pos_of_one_lt h hB0
    have hne_end : b ≠ 1 - t := hopt ▸ hne
    have hlt_end : b < 1 - t := lt_of_le_of_ne hb.2 hne_end
    let δ : ℝ := min (ε / 2) ((1 - t) - b)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hlt_end)
    have hb'_mem : b + δ ∈ Set.Icc (-(1 - t)) (1 - t) :=
      ⟨by linarith [hb.1], by linarith [min_le_right (ε / 2) ((1 - t) - b)]⟩
    have hb'_dist : dist (b + δ) b < ε := by
      rw [Real.dist_eq, show b + δ - b = δ by ring, abs_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hle := hball hb'_dist hb'_mem
    have hlt := sharingProb_fixedTruth_strictMonoOn_of_pos hfₗ hfᵣ hkₗ hkᵣ h hB
      hb hb'_mem (by linarith)
    exact not_lt_of_ge hle hlt
  · have hopt : fixedTruthOptBias t B = -(1 - t) := fixedTruthOptBias_of_neg_of_one_lt h hB0
    have hne_end : -(1 - t) ≠ b := (hopt ▸ hne).symm
    have hlt_end : -(1 - t) < b := lt_of_le_of_ne hb.1 hne_end
    let δ : ℝ := min (ε / 2) (b - -(1 - t))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hlt_end)
    have hb'_mem : b - δ ∈ Set.Icc (-(1 - t)) (1 - t) :=
      ⟨by linarith [min_le_right (ε / 2) (b - -(1 - t))], by linarith [hb.2]⟩
    have hb'_dist : dist (b - δ) b < ε := by
      rw [Real.dist_eq, show b - δ - b = -δ by ring, abs_neg, abs_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hle := hball hb'_dist hb'_mem
    have hlt := sharingProb_fixedTruth_strictAntiOn_of_neg hfₗ hfᵣ hkₗ hkᵣ h hB0
      hb'_mem hb (by linarith)
    exact not_lt_of_ge hle hlt

/-- Fixed-truthfulness optimality: for fixed `t ∈ [0, 1]` and any feasible bias `b` with
`(b, t) ∈ feasibleRegion`, `sharingProb` is maximized at `fixedTruthOptBias t B`
(Section 3.1). -/
theorem sharingProb_le_fixedTruthOptBias {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (hmem : (b, t) ∈ feasibleRegion) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B ≤
      sharingProb fₗ fᵣ kₗ kᵣ (fixedTruthOptBias t B) t B := by
  rw [sharingProb_le_iff_le_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hbt : |b| + t ≤ 1 := (mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1
  have hb_abs : |b| ≤ 1 - t := by linarith
  have hb_icc : -(1 - t) ≤ b ∧ b ≤ 1 - t := abs_le.mp hb_abs
  rcases le_or_gt (t + |B|) 1 with h | h
  · rw [fixedTruthOptBias_of_add_abs_le h]
    linarith [sq_nonneg (b - B)]
  · rcases le_or_gt 0 B with hB | hB
    · rw [fixedTruthOptBias_of_pos_of_one_lt h hB]
      rw [abs_of_nonneg hB] at h
      have hdiff : (b - B) ^ 2 - (1 - t - B) ^ 2 = (1 - t - b) * (2 * B - (1 - t) - b) := by
        ring
      have hpos : 0 ≤ (1 - t - b) * (2 * B - (1 - t) - b) := by nlinarith
      linarith
    · rw [fixedTruthOptBias_of_neg_of_one_lt h hB]
      rw [abs_of_neg hB] at h
      have hdiff : (b - B) ^ 2 - (-(1 - t) - B) ^ 2 =
          (b - (-(1 - t))) * (b + (-(1 - t)) - 2 * B) := by ring
      have hpos : 0 ≤ (b - (-(1 - t))) * (b + (-(1 - t)) - 2 * B) := by nlinarith
      linarith

/-- Uniqueness of the optimal bias `fixedTruthOptBias t B` for fixed truthfulness `t`
(Section 3.1). -/
theorem sharingProb_eq_fixedTruthOptBias_iff {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t B : ℝ} (hmem : (b, t) ∈ feasibleRegion) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B =
        sharingProb fₗ fᵣ kₗ kᵣ (fixedTruthOptBias t B) t B ↔
      b = fixedTruthOptBias t B := by
  rw [sharingProb_eq_iff_eq_quad hfₗ hfᵣ hkₗ hkᵣ]
  have hbt : |b| + t ≤ 1 := (mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1
  have hb_abs : |b| ≤ 1 - t := by linarith
  have hb_icc : -(1 - t) ≤ b ∧ b ≤ 1 - t := abs_le.mp hb_abs
  constructor
  · intro heq
    have hsq : (b - B) ^ 2 = (fixedTruthOptBias t B - B) ^ 2 := by linarith
    rcases le_or_gt (t + |B|) 1 with h | h
    · rw [fixedTruthOptBias_of_add_abs_le h] at hsq ⊢
      have h0 : (b - B) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rcases le_or_gt 0 B with hB | hB
      · rw [fixedTruthOptBias_of_pos_of_one_lt h hB] at hsq ⊢
        rw [abs_of_nonneg hB] at h
        have hmul : (1 - t - b) * (2 * B - (1 - t) - b) = 0 := by linarith
        have hnz : 2 * B - (1 - t) - b ≠ 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · linarith
        · exact absurd h0 hnz
      · rw [fixedTruthOptBias_of_neg_of_one_lt h hB] at hsq ⊢
        rw [abs_of_neg hB] at h
        have hmul : (b - (-(1 - t))) * (b + (-(1 - t)) - 2 * B) = 0 := by linarith
        have hnz : b + (-(1 - t)) - 2 * B ≠ 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · linarith
        · exact absurd h0 hnz
  · rintro rfl
    rfl

/-- Fixed-bias truthfulness optimality: for any fixed bias `b ∈ [-1, 1]` and any feasible
truthfulness `t` (`(b, t) ∈ feasibleRegion`), sharing probability is uniquely maximized at
`t = 1 - |b|` (Section 3.1). -/
theorem sharingProb_le_fixedBias_opt {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t : ℝ} (hmem : (b, t) ∈ feasibleRegion) (B : ℝ) :
    sharingProb fₗ fᵣ kₗ kᵣ b t B ≤ sharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) B ∧
      (sharingProb fₗ fᵣ kₗ kᵣ b t B = sharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) B ↔
        t = 1 - |b|) := by
  have hbt : t ≤ 1 - |b| := by linarith [(mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1]
  have hmono := sharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b B
  exact ⟨hmono.monotone hbt, hmono.injective.eq_iff⟩

end BoundaryAndConstrainedSlices

section NonVacuity

/-- Intended-domain joint satisfiability witness using Table 2 fitted parameters
(`fₗ = 0.010`, `fᵣ = 0.007`, `kₗ = 4.465`, `kᵣ = 5.581`) and moderate vs. extreme conservative
beliefs (`B₁ = 0.45`, `B₂ = 0.857` from Figure 1 and Table 3). -/
theorem singleReader_nonvacuity_witness :
    let fₗ : ℝ := 1 / 100
    let fᵣ : ℝ := 7 / 1000
    let kₗ : ℝ := 4465 / 1000
    let kᵣ : ℝ := 5581 / 1000
    0 < fₗ ∧ fₗ ≤ 1 ∧ 0 < fᵣ ∧ fᵣ ≤ 1 ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (singleReaderOptBias (45 / 100), singleReaderOptTruth (45 / 100)) = (0, 1) ∧
      (singleReaderOptBias (857 / 1000), singleReaderOptTruth (857 / 1000)) =
        (357 / 1000, 643 / 1000) ∧
      IsMaxOn (fun x : ℝ × ℝ ↦ sharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 (857 / 1000))
        feasibleRegion (357 / 1000, 643 / 1000) ∧
      (fixedTruthOptBias (1 / 10) (857 / 1000), (1 / 10 : ℝ)) ∈ feasibleRegion ∧
      0 < sharingProb fₗ fᵣ kₗ kᵣ (357 / 1000) (643 / 1000) (857 / 1000) ∧
      sharingProb fₗ fᵣ kₗ kᵣ (357 / 1000) (643 / 1000) (857 / 1000) <
        1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [singleReaderOptBias_of_abs_lt_half (by norm_num),
      singleReaderOptTruth_of_abs_lt_half (by norm_num)]
  · rw [singleReaderOptBias_of_ge_half (by norm_num),
      singleReaderOptTruth_of_ge_half (by norm_num)]
    norm_num
  · have hpair : (singleReaderOptBias (857 / 1000), singleReaderOptTruth (857 / 1000)) =
        (357 / 1000, 643 / 1000) := by
      rw [singleReaderOptBias_of_ge_half (by norm_num),
        singleReaderOptTruth_of_ge_half (by norm_num)]
      norm_num
    rw [← hpair]
    exact (singleReaderOpt_mem_and_isMaxOn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (B := 857 / 1000) (by norm_num)).2
  · exact fixedTruthOptBias_mem_feasibleRegion (t := 1 / 10) (by norm_num) (857 / 1000)
  · exact sharingProb_pos (by norm_num) (by norm_num) _ _ _ _ _
  · exact sharingProb_lt_one (by norm_num) (by norm_num) _ _ _ _ _

end NonVacuity

end Papers.arxiv_2106_09586
