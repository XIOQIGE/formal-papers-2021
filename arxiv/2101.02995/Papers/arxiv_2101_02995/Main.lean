module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Papers.arxiv_2101_02995.SecondMomentAsymp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Density Theorem for Digraph Derangement-to-Permutation Ratios

Assembles the first-moment asymptotics, parameter selection (`cycleRatioSeries`), and second-moment
concentration estimates for the random subgraph `G_{k, ℓ}(edgeCount p k ℓ)` of the directed cycle
blow-up `cycleBlowup k ℓ` to prove convergence in probability of the ratio `X / Y` and deduce that
the set of derangement-to-permutation ratios of nonempty finite digraphs is dense in `[0, 1 / 2]`.

## Main declarations

- `Papers.«arxiv-2101.02995».tendsto_randomSubgraphMeasure_ratio_close`: convergence in probability
  under `randomSubgraphMeasure k ℓ (edgeCount p k ℓ)` of the ratio `derangementPermRatio` to `r` as
  `k → ∞`.
- `Papers.«arxiv-2101.02995».exists_ratio_close_in_cycleBlowup`: for any `r ∈ (0, 1 / 2)` and
  `ε > 0`, explicit parameters `k ≥ 1`, `ℓ ≥ 2`, and a loopless subgraph
  `ofArcFinset E ≤ cycleBlowup k ℓ` whose derangement-to-permutation ratio lies within `ε` of `r`.
- `Papers.«arxiv-2101.02995».Icc_half_subset_closure_derangementPermRatioSet`: main density
  theorem establishing `Set.Icc (0 : ℝ) (1 / 2) ⊆ closure derangementPermRatioSet`.
- `Papers.«arxiv-2101.02995».Icc_half_subset_closure_derangementPermRatioSet_inter`: intersected
  closure statement `Set.Icc (0 : ℝ) (1 / 2) ⊆ closure (derangementPermRatioSet ∩ Set.Icc 0 (1/2))`.
- `Papers.«arxiv-2101.02995».dense_subtype_derangementPermRatioSet`: topological density in the
  subspace `Set.Icc (0 : ℝ) (1 / 2)`.
- `Papers.«arxiv-2101.02995».dense_derangementPermRatioSet_Icc`: explicit `∀ r ∈ [0, 1 / 2],
  ∀ ε > 0` approximation statement by a nonempty loopless finite digraph `G : Digraph (Fin n)`
  with `0 < n` and `|derangementPermRatio G - r| < ε`.
- `Papers.«arxiv-2101.02995».exists_seq_derangementPermRatio_tendsto`: sequential formulation
  producing for every `r ∈ [0, 1 / 2]` a sequence of nonempty loopless finite digraphs `G k` whose
  derangement-to-permutation ratios converge to `r` as `k → ∞`.
- `Papers.«arxiv-2101.02995».main_nonempty_loopless_witnesses`: non-vacuity sanity witnesses for
  endpoint ratios `0`, `1 / 2`, and an interior approximation near `1 / 3`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`):
  - Theorem `\label{thm:main}` (Introduction, lines 283–285; outline at line 292; second-moment
    concentration in probability at lines 365–369):
    `tendsto_randomSubgraphMeasure_ratio_close`,
    `exists_ratio_close_in_cycleBlowup`,
    `Icc_half_subset_closure_derangementPermRatioSet`,
    `Icc_half_subset_closure_derangementPermRatioSet_inter`,
    `dense_subtype_derangementPermRatioSet`,
    `dense_derangementPermRatioSet_Icc`,
    `exists_seq_derangementPermRatio_tendsto`,
    `main_nonempty_loopless_witnesses`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

private lemma ratio_abs_sub_lt_of_bounds {r ε δ μ q : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_le : δ ≤ ε / 4) (hμ_nn : 0 ≤ μ) (hdiff : |μ - r| < ε / 4)
    (hrmax : μ < 3 / 4)
    (hlo : ((1 - δ) / (1 + δ)) * μ ≤ q)
    (hhi : q ≤ ((1 + δ) / (1 - δ)) * μ) :
    |q - r| < ε := by
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hstep_hi : q - μ ≤ (2 * δ / (1 - δ)) * μ := by
    have hcoeff : (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) := by
      field_simp [h1mδ.ne']; ring
    calc
      q - μ ≤ ((1 + δ) / (1 - δ)) * μ - 1 * μ := by linarith
      _ = ((1 + δ) / (1 - δ) - 1) * μ := (sub_mul _ _ _).symm
      _ = (2 * δ / (1 - δ)) * μ := by rw [hcoeff]
  have hstep_lo : -(2 * δ / (1 - δ) * μ) ≤ q - μ := by
    have hcoeff : 1 - (1 - δ) / (1 + δ) = 2 * δ / (1 + δ) := by
      field_simp [h1pδ.ne']; ring
    have hdiv_le : 2 * δ / (1 + δ) ≤ 2 * δ / (1 - δ) :=
      div_le_div_of_nonneg_left (by positivity) h1mδ (by linarith)
    have hmul_le : (2 * δ / (1 + δ)) * μ ≤ (2 * δ / (1 - δ)) * μ :=
      mul_le_mul_of_nonneg_right hdiv_le hμ_nn
    have hsub : μ - q ≤ (2 * δ / (1 - δ)) * μ := by
      calc
        μ - q ≤ 1 * μ - ((1 - δ) / (1 + δ)) * μ := by linarith
        _ = (1 - (1 - δ) / (1 + δ)) * μ := (sub_mul _ _ _).symm
        _ = (2 * δ / (1 + δ)) * μ := by rw [hcoeff]
        _ ≤ (2 * δ / (1 - δ)) * μ := hmul_le
    linarith
  have hδ_mul : (2 * δ / (1 - δ)) * μ < 3 * ε / 4 := by
    have h2δ_le : 2 * δ / (1 - δ) ≤ 4 * δ := by
      rw [div_le_iff₀ h1mδ]
      nlinarith [hδ₀.le]
    have hprod_le : (2 * δ / (1 - δ)) * μ ≤ ε * μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ_nn
    have hr_bound : ε * μ < ε * (3 / 4) := mul_lt_mul_of_pos_left hrmax hε
    linarith [hprod_le.trans_lt hr_bound]
  have hclose1 : |q - μ| ≤ (2 * δ / (1 - δ)) * μ := abs_le.mpr ⟨hstep_lo, hstep_hi⟩
  have htri : |q - r| ≤ |q - μ| + |μ - r| := abs_sub_le _ _ _
  linarith

/-- Convergence in probability of the derangement-to-permutation ratio under the uniform `m`-arc
random subgraph measure `randomSubgraphMeasure k ℓ (edgeCount p k ℓ)`: for any target
`r ∈ (0, 1 / 2)` with `cycleRatioSeries ℓ (1 / p) = 1 / r` (`2 ≤ ℓ`, `0 < p < 1`) and any
`ε > 0`, the probability that a random subgraph `E` lies in
`subgraphsWithEdges k ℓ (edgeCount p k ℓ)`, has positive permutation count, and satisfies
`|derangementPermRatio (ofArcFinset E) - r| < ε` converges to `1` as `k → ∞`. -/
theorem tendsto_randomSubgraphMeasure_ratio_close {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 2)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hseries : cycleRatioSeries ℓ (1 / p) = 1 / r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun k ↦ (randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          0 < permCount (ofArcFinset E) ∧
          |derangementPermRatio (ofArcFinset E) - r| < ε})
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδ₀ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ₁ : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_right _ _
  have hratio_lim :
      Filter.Tendsto
        (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
          unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ))
        Filter.atTop (nhds r) := by
    have hlim := unifExpect_derangementRV_div_permRV_tendsto hℓ hp₀ hp₁
    rwa [hseries, one_div_one_div] at hlim
  have hdiff_ev :
      ∀ᶠ k in Filter.atTop,
        |unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
            unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) - r| < ε / 4 :=
    (hratio_lim.eventually (Metric.ball_mem_nhds r (by positivity : (0 : ℝ) < ε / 4))).mono
      fun _ hk ↦ by simpa [Real.dist_eq] using hk
  have hr_ev :
      ∀ᶠ k in Filter.atTop,
        unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
            unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) < 3 / 4 :=
    (hratio_lim.eventually (Iio_mem_nhds (by linarith : r < 3 / 4))).mono fun _ h ↦ h
  have htol : (1 : ℝ) < 1 + δ ^ 2 * (η / 2) := by
    have hpos : 0 < δ ^ 2 * (η / 2) := by positivity
    linarith
  have hX2_ev := (unifExpect_derangementRV_sq_div_sq_tendsto hℓ hp₀ hp₁).eventually
    (Iio_mem_nhds htol)
  have hY2_ev := (unifExpect_permRV_sq_div_sq_tendsto hℓ hp₀ hp₁).eventually
    (Iio_mem_nhds htol)
  have hev : ∀ᶠ k in Filter.atTop,
      dist ((randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          0 < permCount (ofArcFinset E) ∧
          |derangementPermRatio (ofArcFinset E) - r| < ε}) 1 < η := by
    filter_upwards [eventually_unifExpect_derangementRV_ge hℓ hp₀ hp₁,
      eventually_unifExpect_permRV_ge hℓ hp₀ hp₁,
      hX2_ev, hY2_ev, hdiff_ev, hr_ev] with k hX_ge hY_ge hX2 hY2 hdiff hrmax
    have hm_hi : edgeCount p k ℓ ≤ k ^ 2 * ℓ := edgeCount_le hp₁.le k ℓ
    have := isProbabilityMeasure_randomSubgraphMeasure hm_hi
    have hF_pos : 0 < cycleRatioSeries ℓ (1 / p) := by rw [hseries]; positivity
    have hX_pos : 0 < unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (firstMomentScale_pos hp₀ k ℓ)) hX_ge
    have hY_pos : 0 < unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) :=
      lt_of_lt_of_le (mul_pos (by norm_num)
        (mul_pos (firstMomentScale_pos hp₀ k ℓ) hF_pos)) hY_ge
    have hgood := randomSubgraphMeasure_ratio_close_ge hm_hi (derangementRV k ℓ) (permRV k ℓ)
      hδ₀ hδ₁ hX_pos hY_pos hX2 hY2
    have hsub :
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          |derangementRV k ℓ E - unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ)| ≤
            δ * unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) ∧
          |permRV k ℓ E - unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)| ≤
            δ * unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) ∧
          0 < permRV k ℓ E ∧
          ((1 - δ) / (1 + δ)) *
              (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
                unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ≤
            derangementRV k ℓ E / permRV k ℓ E ∧
          derangementRV k ℓ E / permRV k ℓ E ≤
            ((1 + δ) / (1 - δ)) *
              (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
                unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ))} ⊆
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          0 < permCount (ofArcFinset E) ∧
          |derangementPermRatio (ofArcFinset E) - r| < ε} := by
      rintro E ⟨hEΩ, _, _, hY_pos_E, hlo, hhi⟩
      have hperm_pos : 0 < permCount (ofArcFinset E) := by
        rw [permRV_def] at hY_pos_E
        exact Nat.cast_pos.mp hY_pos_E
      have hratio_eq :
          derangementRV k ℓ E / permRV k ℓ E = derangementPermRatio (ofArcFinset E) := by
        rw [derangementRV_def, permRV_def, derangementPermRatio_def]
      refine ⟨hEΩ, hperm_pos, ?_⟩
      rw [← hratio_eq]
      exact ratio_abs_sub_lt_of_bounds hε hδ₀ hδ_half hδ_le
        (div_nonneg hX_pos.le hY_pos.le) hdiff hrmax hlo hhi
    have hgt : 1 - η < (randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          0 < permCount (ofArcFinset E) ∧
          |derangementPermRatio (ofArcFinset E) - r| < ε} :=
      lt_of_lt_of_le hgood (MeasureTheory.measureReal_mono hsub)
    have hle1 : (randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
        {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
          0 < permCount (ofArcFinset E) ∧
          |derangementPermRatio (ofArcFinset E) - r| < ε} ≤ 1 :=
      MeasureTheory.measureReal_le_one
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith
  exact Filter.eventually_atTop.mp hev

/-- For any target `r ∈ (0, 1 / 2)` and tolerance `ε > 0`, there exist `1 ≤ k`, `2 ≤ ℓ`, and a
subgraph `ofArcFinset E` of `cycleBlowup k ℓ` (hence loopless) whose derangement-to-permutation
ratio satisfies `|derangementPermRatio (ofArcFinset E) - r| < ε`. -/
theorem exists_ratio_close_in_cycleBlowup {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k ℓ : ℕ) (E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))),
      1 ≤ k ∧ 2 ≤ ℓ ∧ ofArcFinset E ≤ cycleBlowup k ℓ ∧
        (ofArcFinset E).IsLoopless ∧
        |derangementPermRatio (ofArcFinset E) - r| < ε := by
  obtain ⟨ℓ, p, hℓ, hp₀, hp₁, hseries⟩ := exists_params_cycleRatioSeries_eq hr₀ hr₁
  have htend := tendsto_randomSubgraphMeasure_ratio_close hr₀ hr₁ hℓ hp₀ hp₁ hseries hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hdist := hN k (le_max_left N 1)
  rw [Real.dist_eq] at hdist
  have hprob_pos : (1 / 2 : ℝ) < (randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
      {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
        0 < permCount (ofArcFinset E) ∧
        |derangementPermRatio (ofArcFinset E) - r| < ε} := by
    linarith [(abs_sub_lt_iff.mp hdist).2]
  have hne : (randomSubgraphMeasure k ℓ (edgeCount p k ℓ)).real
      {E | E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ) ∧
        0 < permCount (ofArcFinset E) ∧
        |derangementPermRatio (ofArcFinset E) - r| < ε} ≠ 0 := by linarith
  obtain ⟨E, hEΩ, _, hclose⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero hne
  have hE_sub : E ⊆ cycleBlowupArcs k ℓ := (mem_subgraphsWithEdges_iff.mp hEΩ).1
  have hle : ofArcFinset E ≤ cycleBlowup k ℓ :=
    (ofArcFinset_mono hE_sub).trans_eq (ofArcFinset_cycleBlowupArcs k ℓ)
  exact ⟨k, ℓ, E, hk1, hℓ, hle, (isLoopless_cycleBlowup hℓ).anti hle, hclose⟩

/-- The set of derangement-to-permutation ratios of nonempty finite digraphs is dense in
`[0, 1 / 2]`, i.e. `Set.Icc (0 : ℝ) (1 / 2) ⊆ closure derangementPermRatioSet`. -/
theorem Icc_half_subset_closure_derangementPermRatioSet :
    Set.Icc (0 : ℝ) (1 / 2) ⊆ closure derangementPermRatioSet := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · exact subset_closure zero_mem_derangementPermRatioSet
  rcases eq_or_lt_of_le hr.2 with rfl | hr₁
  · exact subset_closure half_mem_derangementPermRatioSet
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, ℓ, E, hk1, hℓ, _, _, hclose⟩ := exists_ratio_close_in_cycleBlowup hr₀ hr₁ hε
  have : Nonempty (Fin k × Fin ℓ) := ⟨(⟨0, hk1⟩, ⟨0, by omega⟩)⟩
  refine ⟨derangementPermRatio (ofArcFinset E), mem_derangementPermRatioSet_of_finite _, ?_⟩
  simpa [Real.dist_eq, abs_sub_comm] using hclose

/-- The set of derangement-to-permutation ratios lying in `[0, 1 / 2]` has closure containing
`[0, 1 / 2]`. -/
theorem Icc_half_subset_closure_derangementPermRatioSet_inter :
    Set.Icc (0 : ℝ) (1 / 2) ⊆ closure (derangementPermRatioSet ∩ Set.Icc (0 : ℝ) (1 / 2)) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · exact subset_closure ⟨zero_mem_derangementPermRatioSet, by norm_num, by norm_num⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hr₁
  · exact subset_closure ⟨half_mem_derangementPermRatioSet, by norm_num, le_rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let ε' : ℝ := min ε (min r (1 / 2 - r))
  have hε' : 0 < ε' := lt_min hε (lt_min hr₀ (sub_pos.mpr hr₁))
  obtain ⟨k, ℓ, E, hk1, hℓ, _, _, hclose⟩ := exists_ratio_close_in_cycleBlowup hr₀ hr₁ hε'
  have : Nonempty (Fin k × Fin ℓ) := ⟨(⟨0, hk1⟩, ⟨0, by omega⟩)⟩
  have hclose_ε : |derangementPermRatio (ofArcFinset E) - r| < ε :=
    lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose_lo : |derangementPermRatio (ofArcFinset E) - r| < r :=
    lt_of_lt_of_le hclose ((min_le_right _ _).trans (min_le_left _ _))
  have hclose_hi : |derangementPermRatio (ofArcFinset E) - r| < 1 / 2 - r :=
    lt_of_lt_of_le hclose ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_Icc : derangementPermRatio (ofArcFinset E) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [(abs_sub_lt_iff.mp hclose_lo).2], by linarith [(abs_sub_lt_iff.mp hclose_hi).1]⟩
  refine ⟨derangementPermRatio (ofArcFinset E),
    ⟨mem_derangementPermRatioSet_of_finite _, hmem_Icc⟩, ?_⟩
  simpa [Real.dist_eq, abs_sub_comm] using hclose_ε

/-- Topological density of the derangement-to-permutation ratios inside the subspace
`Set.Icc (0 : ℝ) (1 / 2)`. -/
theorem dense_subtype_derangementPermRatioSet :
    Dense {x : Set.Icc (0 : ℝ) (1 / 2) | (x : ℝ) ∈ derangementPermRatioSet} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, ⟨hq_mem, hq_Icc⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (Icc_half_subset_closure_derangementPermRatioSet_inter x.2) ε hε
  exact ⟨⟨q, hq_Icc⟩, hq_mem, hdist⟩

/-- Explicit `ε`-approximation formulation of the main density theorem: every `r ∈ [0, 1 / 2]`
can be approximated arbitrarily closely by the derangement-to-permutation ratio of a nonempty
loopless finite digraph `G : Digraph (Fin n)` (`0 < n`). -/
theorem dense_derangementPermRatioSet_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : Digraph (Fin n)), 0 < n ∧ G.IsLoopless ∧
      |derangementPermRatio G - r| < ε := by
  have hmem := Metric.mem_closure_iff.mp
    (Icc_half_subset_closure_derangementPermRatioSet hr) ε hε
  obtain ⟨q, hq, hdist⟩ := hmem
  obtain ⟨n, G, hn, hloopless, rfl⟩ := mem_derangementPermRatioSet_iff_loopless.mp hq
  exact ⟨n, G, hn, hloopless, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩

/-- Sequential formulation of the main density theorem: for every `r ∈ [0, 1 / 2]`, there exists
a sequence of nonempty loopless finite digraphs `G k : Digraph (Fin (n k))` (`0 < n k`) whose
derangement-to-permutation ratios converge to `r` as `k → ∞`. -/
theorem exists_seq_derangementPermRatio_tendsto {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ (n : ℕ → ℕ) (G : ∀ k : ℕ, Digraph (Fin (n k))),
      (∀ k : ℕ, 0 < n k) ∧
      (∀ k : ℕ, (G k).IsLoopless) ∧
      Filter.Tendsto (fun k : ℕ ↦ derangementPermRatio (G k)) Filter.atTop (nhds r) := by
  have hstep : ∀ k : ℕ, ∃ (n : ℕ) (G : Digraph (Fin n)),
      0 < n ∧ G.IsLoopless ∧ |derangementPermRatio G - r| < 1 / ((k : ℝ) + 1) :=
    fun k ↦ dense_derangementPermRatioSet_Icc hr (by positivity)
  choose n G hn hloopless hclose using hstep
  refine ⟨n, G, hn, hloopless, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hclose k).trans (lt_of_le_of_lt ?_ hN)
  gcongr

/-- Non-vacuity sanity witnesses for the main density theorem: both endpoints `0` and `1 / 2` lie
in `derangementPermRatioSet`, and there is a nonempty loopless finite digraph whose ratio lies
within `1 / 10` of `1 / 3`. -/
theorem main_nonempty_loopless_witnesses :
    (0 : ℝ) ∈ derangementPermRatioSet ∧
    (1 / 2 : ℝ) ∈ derangementPermRatioSet ∧
    ∃ (n : ℕ) (G : Digraph (Fin n)), 0 < n ∧ G.IsLoopless ∧
      |derangementPermRatio G - 1 / 3| < 1 / 10 :=
  ⟨zero_mem_derangementPermRatioSet, half_mem_derangementPermRatioSet,
    dense_derangementPermRatioSet_Icc ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

end Papers.arxiv_2101_02995
