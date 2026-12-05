module

public import Papers.arxiv_2108_05091.KKTOptimality

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Deriv

/-!
# Non-Concavity Counterexamples, Argmax Discrepancies, and Repaired Optimality

Counterexamples and repaired global optimality characterizations for Section III.A of Ioannis
Tzortzis and Marios M. Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain
Systems: A Distributionally Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `exists_argmax_momentOverlapBound_ne_argmax_commonArea`: non-degenerate interior two-model box
  witness where an argmax of `momentOverlapBound` attains `1` while the Gaussian pairwise common
  area is strictly below `1`, together with the repaired sandwich inequalities.
- `not_concaveOn_momentOverlapBound_subbox`, `exists_isAFDKKTPoint_not_isMaxOn_threeModelBox`:
  non-concavity of `momentOverlapBound` on a positive two-model box and non-sufficiency of
  `IsAFDKKTPoint` on a non-degenerate three-model box.
- `sSup_momentOverlapBound_afdBox_eq_sSup_kkt`, `isMaxOn_and_isAFDKKTPoint_of_common_mean`,
  `isMaxOn_box_of_concaveOn_of_boxKKT`, `exists_strictConcave_boxKKT_isMaxOn_witness`:
  global maximum characterization as the supremum over KKT points, explicit common-mean optimum,
  and general concave box KKT sufficiency.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`, Section III.A):
- Lines 258–261: `exists_argmax_momentOverlapBound_ne_argmax_commonArea`.
- Lines 262, 282, 303: `not_concaveOn_momentOverlapBound_subbox`,
  `exists_isAFDKKTPoint_not_isMaxOn_threeModelBox`, `sSup_momentOverlapBound_afdBox_eq_sSup_kkt`,
  `isMaxOn_and_isAFDKKTPoint_of_common_mean`, `isMaxOn_box_of_concaveOn_of_boxKKT`,
  `exists_strictConcave_boxKKT_isMaxOn_witness`.

## Formalization Notes

- **Upper-bound maximizer versus common-area maximizer (Section III.A, lines 258–261)**: An argmax
  of `momentOverlapBound` on `afdBox` can achieve `1` per pair even when the corresponding Gaussian
  measures are non-identical (for example, equal means with distinct standard deviations), yielding
  strict inequality in the inner common-area maximization
  (`exists_argmax_momentOverlapBound_ne_argmax_commonArea`).
- **Non-concavity of `momentOverlapBound` and KKT non-sufficiency (Section III.A, lines 262, 282,
  303)**: `momentOverlapBound` is not concave even on small positive boxes
  (`not_concaveOn_momentOverlapBound_subbox`), and first-order KKT points need not maximize
  `momentOverlapBound` (`exists_isAFDKKTPoint_not_isMaxOn_threeModelBox`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2108_05091

/-! ### 1. Upper-Bound vs. Common-Area Argmax Discrepancy -/

section ArgmaxDiscrepancy

/-- On the non-degenerate interior two-model box $[1/5, 3/10]^2 \times [1/10, 1/5]^2 \subseteq
[0, 3/4]^4$, the point `p_star = (![1/4, 1/4], ![1/10, 1/5])` globally maximizes
`momentOverlapBound` (attaining `1`), whereas the Gaussian pairwise common area at `p_star` is
strictly below `1` (the true supremum on the box), while satisfying the sandwich inequalities. -/
theorem exists_argmax_momentOverlapBound_ne_argmax_commonArea :
    let α : Fin 2 → ℝ := ![1 / 5, 1 / 5]
    let β : Fin 2 → ℝ := ![3 / 10, 3 / 10]
    let γ : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let δ : Fin 2 → ℝ := ![1 / 5, 1 / 5]
    let p_star : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 / 4, 1 / 4], ![1 / 10, 1 / 5])
    (∀ j, α j < β j ∧ 0 < γ j ∧ γ j < δ j ∧ α j ∈ Set.Icc (0 : ℝ) (3 / 4) ∧
      β j ∈ Set.Icc (0 : ℝ) (3 / 4)) ∧
    p_star ∈ afdBox α β γ δ ∧
    IsMaxOn (fun p ↦ momentOverlapBound p.1 p.2) (afdBox α β γ δ) p_star ∧
    momentOverlapBound p_star.1 p_star.2 = 1 ∧
    pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j)) <
      sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
        afdBox α β γ δ) ∧
    sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
      afdBox α β γ δ) = 1 ∧
    (pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j)) ≤
      sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
        afdBox α β γ δ) ∧
    sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
      afdBox α β γ δ) ≤ momentOverlapBound p_star.1 p_star.2) := by
  intro α β γ δ p_star
  have hgeom : ∀ j : Fin 2, α j < β j ∧ 0 < γ j ∧ γ j < δ j ∧
      α j ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ β j ∈ Set.Icc (0 : ℝ) (3 / 4) := by
    intro j; fin_cases j <;> norm_num [α, β, γ, δ]
  have hp_mem : p_star ∈ afdBox α β γ δ :=
    mem_afdBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num [p_star, α, β, γ, δ]
  have hp_val : momentOverlapBound p_star.1 p_star.2 = 1 := by
    rw [momentOverlapBound_def, Fin.sum_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp only [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [momentOverlapPair_eq_one_iff] <;> norm_num [p_star]
  have hp_max : IsMaxOn (fun p ↦ momentOverlapBound p.1 p.2) (afdBox α β γ δ) p_star := by
    intro p _; dsimp only; rw [hp_val]
    have hle := momentOverlapBound_le_choose_two p.1 p.2
    norm_num at hle; exact hle
  have hbox_eq_one : sSup ((fun p ↦ pairwiseCommonArea
      (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' afdBox α β γ δ) = 1 := by
    refine le_antisymm (csSup_le ⟨_, ⟨p_star, hp_mem, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨p, _, rfl⟩
      have hle := pairwiseCommonArea_le_choose_two (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))
      norm_num at hle; exact hle
    · have hp₀_mem : ((![1 / 4, 1 / 4] : Fin 2 → ℝ), (![1 / 10, 1 / 10] : Fin 2 → ℝ)) ∈
          afdBox α β γ δ :=
        mem_afdBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num [α, β, γ, δ]
      have hp₀_val : pairwiseCommonArea
          (fun j : Fin 2 ↦ gaussianStdMeasure ((![1 / 4, 1 / 4] : Fin 2 → ℝ) j)
            ((![1 / 10, 1 / 10] : Fin 2 → ℝ) j)) = 1 := by
        have heq := (pairwiseCommonArea_eq_choose_two_iff
          (fun j : Fin 2 ↦ gaussianStdMeasure ((![1 / 4, 1 / 4] : Fin 2 → ℝ) j)
            ((![1 / 10, 1 / 10] : Fin 2 → ℝ) j))).mpr fun i j ↦ by
          fin_cases i <;> fin_cases j <;> rfl
        norm_num at heq; exact heq
      have hbdd : BddAbove ((fun p ↦ pairwiseCommonArea
          (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' afdBox α β γ δ) := ⟨1, by
        rintro _ ⟨p, _, rfl⟩
        have hle := pairwiseCommonArea_le_choose_two (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))
        norm_num at hle; exact hle⟩
      rw [← hp₀_val]; exact le_csSup hbdd ⟨_, hp₀_mem, rfl⟩
  have hp_lt : pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j)) < 1 := by
    have hle : pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j)) ≤ 1 := by
      have h := pairwiseCommonArea_le_choose_two
        (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j))
      norm_num at h; exact h
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have heq' : pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j)) =
        ((1 + 1 : ℕ).choose 2 : ℝ) := by norm_num; exact heq
    have hpair := (pairwiseCommonArea_eq_choose_two_iff
      (fun j ↦ gaussianStdMeasure (p_star.1 j) (p_star.2 j))).mp heq' 0 1
    have hσ := ((gaussianStdMeasure_ext_iff (by norm_num [p_star])
      (by norm_num [p_star])).mp hpair).2
    norm_num [p_star] at hσ
  refine ⟨hgeom, hp_mem, hp_max, hp_val, hbox_eq_one ▸ hp_lt, hbox_eq_one, ?_⟩
  rw [hbox_eq_one, hp_val]; exact ⟨hp_lt.le, le_rfl⟩

end ArgmaxDiscrepancy

/-! ### 2. Non-Concavity Counterexamples and Repaired Optimality Theorems -/

section NonConcavityAndRepairedOptimality

private lemma momentOverlapBound_fin2_eq (m₀ m₁ s : ℝ) :
    momentOverlapBound ![m₀, m₁] (fun _ ↦ s) = momentOverlapPair m₀ s m₁ s := by
  rw [momentOverlapBound_def, Fin.sum_univ_two]
  simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]

private lemma momentOverlapBound_fin3_eq (a b c s : ℝ) :
    momentOverlapBound ![a, b, c] (fun _ ↦ s) =
      momentOverlapPair a s b s + momentOverlapPair a s c s + momentOverlapPair b s c s := by
  rw [momentOverlapBound_def, Fin.sum_univ_three]
  simp [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide, add_assoc]

/-- Non-concavity of `momentOverlapBound` on `afdBox α β γ δ` over the positive two-model subbox
$[1/10, 7/10]^2 \times [1/40, 1/20]^2 \subseteq [0, 3/4]^4$ with $\sigma = 1/20$
($\sigma^2 = 0.0025$). -/
theorem not_concaveOn_momentOverlapBound_subbox :
    let α : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let β : Fin 2 → ℝ := ![7 / 10, 7 / 10]
    let γ : Fin 2 → ℝ := ![1 / 40, 1 / 40]
    let δ : Fin 2 → ℝ := ![1 / 20, 1 / 20]
    (∀ j, α j < β j ∧ 0 < γ j ∧ γ j < δ j ∧ α j ∈ Set.Icc (0 : ℝ) (3 / 4) ∧
      β j ∈ Set.Icc (0 : ℝ) (3 / 4)) ∧
    ¬ ConcaveOn ℝ (afdBox α β γ δ)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ momentOverlapBound p.1 p.2) := by
  intro α β γ δ
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [α, β, γ, δ], fun hconc ↦ ?_⟩
  let pA : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![3 / 10, 1 / 10], ![1 / 20, 1 / 20])
  let pB : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![7 / 10, 1 / 10], ![1 / 20, 1 / 20])
  have hpA : pA ∈ afdBox α β γ δ :=
    mem_afdBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num [pA, α, β, γ, δ]
  have hpB : pB ∈ afdBox α β γ δ :=
    mem_afdBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num [pB, α, β, γ, δ]
  have hineq := hconc.2 hpA hpB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : ((1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB) =
      ((![1 / 2, 1 / 10] : Fin 2 → ℝ), (![1 / 20, 1 / 20] : Fin 2 → ℝ)) := by
    ext j <;> fin_cases j <;> norm_num [pA, pB]
  have hs : (![1 / 20, 1 / 20] : Fin 2 → ℝ) = fun _ ↦ 1 / 20 := by
    ext j; fin_cases j <;> rfl
  rw [hmid] at hineq
  change (1 / 2 : ℝ) * momentOverlapBound pA.1 pA.2 + (1 / 2 : ℝ) * momentOverlapBound pB.1 pB.2 ≤
    momentOverlapBound ![1 / 2, 1 / 10] ![1 / 20, 1 / 20] at hineq
  dsimp [pA, pB] at hineq
  rw [hs, momentOverlapBound_fin2_eq, momentOverlapBound_fin2_eq, momentOverlapBound_fin2_eq,
    momentOverlapPair_def, momentOverlapPair_def, momentOverlapPair_def] at hineq
  norm_num at hineq

/-- Non-sufficiency of `IsAFDKKTPoint` for maximizing `momentOverlapBound` on a non-degenerate
three-model box inside $(0, 3/4)$: an interior coordinatewise minimizer along the middle mean
coordinate $m_1^* \in (1/50, 1/2)$ paired with $(\mu_0 = 1/50, \mu_2 = 1/2)$ and $\sigma = \delta$
satisfies `IsAFDKKTPoint` yet is strictly suboptimal on `afdBox α β γ δ`. -/
theorem exists_isAFDKKTPoint_not_isMaxOn_threeModelBox :
    let α : Fin 3 → ℝ := ![1 / 100, 1 / 50, 1 / 2]
    let β : Fin 3 → ℝ := ![1 / 50, 1 / 2, 3 / 5]
    let γ : Fin 3 → ℝ := ![1 / 100000, 1 / 100000, 1 / 100000]
    let δ : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    (∀ j, α j < β j ∧ 0 < γ j ∧ γ j < δ j ∧ α j ∈ Set.Icc (0 : ℝ) (3 / 4) ∧
      β j ∈ Set.Icc (0 : ℝ) (3 / 4)) ∧
    ∃ (μ σ lamMu sMu lamSigma sSigma : Fin 3 → ℝ),
      (μ, σ) ∈ afdBox α β γ δ ∧
      IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma ∧
      ¬ IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ, σ) := by
  intro α β γ δ
  have hgeom : ∀ j : Fin 3, α j < β j ∧ 0 < γ j ∧ γ j < δ j ∧
      α j ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ β j ∈ Set.Icc (0 : ℝ) (3 / 4) := by
    intro j; fin_cases j <;> norm_num [α, β, γ, δ]
  let σ : Fin 3 → ℝ := δ
  have hσ_eq : σ = fun _ ↦ (1 / 20 : ℝ) := by ext j; fin_cases j <;> rfl
  have hσ_pos : ∀ j : Fin 3, 0 < σ j := fun j ↦ by fin_cases j <;> norm_num [σ, δ]
  let μ_base : Fin 3 → ℝ := ![1 / 50, 1 / 7, 1 / 2]
  let g : ℝ → ℝ := fun t ↦ momentOverlapBound (Function.update μ_base 1 t) σ
  have hg_cont : ContinuousOn g (Set.Icc (1 / 50 : ℝ) (1 / 2)) := by
    intro t _
    have hd := hasDerivAt_momentOverlapBound_mu (Function.update μ_base 1 t) σ hσ_pos 1
    refine hd.continuousAt.congr (Filter.Eventually.of_forall fun s ↦ ?_) |>.continuousWithinAt
    dsimp [g]; rw [Function.update_idem]
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / 7, by norm_num⟩ hg_cont
  have hval_eq : ∀ t : ℝ, g t =
      momentOverlapPair (1 / 50) (1 / 20) t (1 / 20) +
        momentOverlapPair (1 / 50) (1 / 20) (1 / 2) (1 / 20) +
        momentOverlapPair t (1 / 20) (1 / 2) (1 / 20) := fun t ↦ by
    have hupd : Function.update μ_base 1 t = ![1 / 50, t, 1 / 2] := by
      ext k; fin_cases k <;> simp [μ_base]
    dsimp [g]; rw [hupd, hσ_eq, momentOverlapBound_fin3_eq]
  have hval_left : g (1 / 50) = 2679 / 1277 := by
    rw [hval_eq]; simp only [momentOverlapPair_def]; norm_num
  have hval_mid : g (1 / 7) = 44129753833 / 21792997229 := by
    rw [hval_eq]; simp only [momentOverlapPair_def]; norm_num
  have hval_right : g (1 / 2) = 2679 / 1277 := by
    rw [hval_eq]; simp only [momentOverlapPair_def]; norm_num
  have hmin_mid : g m₁ ≤ g (1 / 7) := hm₁_min (by norm_num : (1 / 7 : ℝ) ∈ Set.Icc (1 / 50) (1 / 2))
  have hm₁_lt_left : g m₁ < g (1 / 50) := by linarith [hval_mid, hval_left]
  have hm₁_ne_left : m₁ ≠ 1 / 50 := fun h ↦ lt_irrefl _ (h ▸ hm₁_lt_left)
  have hm₁_ne_right : m₁ ≠ 1 / 2 := fun h ↦ by linarith [h ▸ hmin_mid, hval_right, hval_mid]
  have hm₁_Ioo : m₁ ∈ Set.Ioo (1 / 50 : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne hm₁_mem.1 (Ne.symm hm₁_ne_left), lt_of_le_of_ne hm₁_mem.2 hm₁_ne_right⟩
  let μ : Fin 3 → ℝ := Function.update μ_base 1 m₁
  have hμ0 : μ 0 = 1 / 50 := by simp [μ, μ_base]
  have hμ1 : μ 1 = m₁ := by simp [μ]
  have hμ2 : μ 2 = 1 / 2 := by simp [μ, μ_base]
  have hμ_mem : (μ, σ) ∈ afdBox α β γ δ := mem_afdBox_iff.mpr fun k ↦ by
    fin_cases k
    · norm_num [hμ0, α, β, σ, γ, δ]
    · exact ⟨by simpa [hμ1, α, β] using hm₁_mem, by norm_num [σ, γ, δ]⟩
    · norm_num [hμ2, α, β, σ, γ, δ]
  have hg_eq : (fun t ↦ momentOverlapBound (Function.update μ 1 t) σ) = g := by
    ext t; dsimp [g]; congr 1; ext k; fin_cases k <;> simp [μ, μ_base]
  have hpart1 : afdPartialMu μ σ 1 = 0 := by
    have hmin_loc : IsLocalMin g m₁ := hm₁_min.isLocalMin (Icc_mem_nhds hm₁_Ioo.1 hm₁_Ioo.2)
    have hderiv1 : HasDerivAt g (afdPartialMu μ σ 1) m₁ := by
      rw [← hg_eq, ← hμ1]; exact hasDerivAt_momentOverlapBound_mu μ σ hσ_pos 1
    exact hmin_loc.hasDerivAt_eq_zero hderiv1
  have hμ_pos : ∀ k : Fin 3, 0 < μ k := fun k ↦
    lt_of_lt_of_le (by fin_cases k <;> norm_num [α]) (mem_afdBox_iff.mp hμ_mem k).1.1
  have hpart0_nn : 0 ≤ afdPartialMu μ σ 0 := by
    rw [afdPartialMu_def]; refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hμ_ge : μ 0 ≤ μ i := by
      fin_cases i <;> [exact absurd rfl hi0; (change μ 0 ≤ μ 1; rw [hμ0, hμ1]; exact hm₁_mem.1);
        (change μ 0 ≤ μ 2; rw [hμ0, hμ2]; norm_num)]
    have h1 : 0 ≤ μ i - μ 0 := sub_nonneg.mpr hμ_ge
    have := hμ_pos 0; have := hμ_pos i; positivity
  have hpart2_np : afdPartialMu μ σ 2 ≤ 0 := by
    rw [afdPartialMu_def]; refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi2 : i ≠ 2 := Finset.ne_of_mem_erase hi
    have hμ_le : μ i ≤ μ 2 := by
      fin_cases i <;> [(change μ 0 ≤ μ 2; rw [hμ0, hμ2]; norm_num);
        (change μ 1 ≤ μ 2; rw [hμ1, hμ2]; exact hm₁_mem.2); exact absurd rfl hi2]
    have h2 : 0 ≤ μ i ^ 2 + μ i * μ 2 + σ i ^ 2 + σ 2 ^ 2 := by
      have := hμ_pos i; have := hμ_pos 2; positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ_le) h2) (sq_nonneg _)
  have hpart_sig_nn : ∀ j : Fin 3, 0 ≤ afdPartialSigma μ σ j := fun j ↦ by
    rw [afdPartialSigma_def]; exact Finset.sum_nonneg fun _ _ ↦ by have := hσ_pos j; positivity
  let lamMu : Fin 3 → ℝ := ![afdPartialMu μ σ 0, 0, 0]
  let sMu : Fin 3 → ℝ := ![0, 0, -afdPartialMu μ σ 2]
  let lamSigma : Fin 3 → ℝ := afdPartialSigma μ σ
  let sSigma : Fin 3 → ℝ := 0
  have hkkt : IsAFDKKTPoint α β γ δ μ σ lamMu sMu lamSigma sSigma := by
    rw [isAFDKKTPoint_iff_partials α β γ δ μ σ lamMu sMu lamSigma sSigma hσ_pos]
    refine ⟨fun j ↦ by fin_cases j <;> simp [lamMu, sMu, hpart1],
      fun _ ↦ by simp [lamSigma, sSigma], fun j ↦ ?_, fun j ↦ ?_,
      fun j ↦ ⟨by simp [σ], by simp [σ], hpart_sig_nn j⟩,
      fun j ↦ by fin_cases j <;> exact ⟨by norm_num [σ, δ, γ], by simp [sSigma], le_rfl⟩⟩
    · fin_cases j
      · exact ⟨by norm_num [hμ0, β], by norm_num [hμ0, β], hpart0_nn⟩
      · exact ⟨by change μ 1 - β 1 ≤ 0; linarith [hm₁_mem.2, show β 1 = 1 / 2 from rfl],
          by change lamMu 1 * (μ 1 - β 1) = 0; simp [lamMu], le_rfl⟩
      · exact ⟨by norm_num [hμ2, β], by simp [lamMu], le_rfl⟩
    · fin_cases j
      · exact ⟨by norm_num [hμ0, α], by simp [sMu], le_rfl⟩
      · exact ⟨by change μ 1 - α 1 ≥ 0; linarith [hm₁_mem.1, show α 1 = 1 / 50 from rfl],
          by change sMu 1 * (-μ 1 + α 1) = 0; simp [sMu], le_rfl⟩
      · exact ⟨by norm_num [hμ2, α], by norm_num [hμ2, α], neg_nonneg.mpr hpart2_np⟩
  refine ⟨hgeom, μ, σ, lamMu, sMu, lamSigma, sSigma, hμ_mem, hkkt, fun hmax ↦ ?_⟩
  let q : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (Function.update μ_base 1 (1 / 50), σ)
  have hq_mem : q ∈ afdBox α β γ δ := mem_afdBox_iff.mpr fun k ↦ by
    fin_cases k <;> (simp [q, μ_base, σ, α, β, γ, δ]; norm_num)
  have hq_le : momentOverlapBound q.1 q.2 ≤ momentOverlapBound μ σ := hmax hq_mem
  have hval_q : momentOverlapBound q.1 q.2 = g (1 / 50) := rfl
  have hval_mu : momentOverlapBound μ σ = g m₁ := rfl
  rw [hval_q, hval_mu] at hq_le; linarith [hm₁_lt_left]

/-- **Repaired global optimality characterization**: the global maximum of `momentOverlapBound`
on any nonempty positive box `afdBox α β γ δ` equals the supremum of `momentOverlapBound` over
the nonempty set of KKT points on `afdBox α β γ δ`. -/
theorem sSup_momentOverlapBound_afdBox_eq_sSup_kkt {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ)
    (hαβ : ∀ j, α j ≤ β j) (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j) :
    let K := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      p ∈ afdBox α β γ δ ∧
      ∃ lamMu sMu lamSigma sSigma, IsAFDKKTPoint α β γ δ p.1 p.2 lamMu sMu lamSigma sSigma}
    K.Nonempty ∧
    sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) =
      sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' K) := by
  intro K
  obtain ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt⟩ :=
    exists_isMaxOn_and_isAFDKKTPoint_afdBox α β γ δ hαβ hγ hγδ
  have hK_ne : K.Nonempty := ⟨(μ_star, σ_star), hmem, lamMu, sMu, lamSigma, sSigma, hkkt⟩
  refine ⟨hK_ne, le_antisymm ?_ ?_⟩
  · have hbdd_K : BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' K) :=
      ⟨((n_f + 1).choose 2 : ℝ), by
        rintro _ ⟨q, _, rfl⟩; exact momentOverlapBound_le_choose_two q.1 q.2⟩
    refine csSup_le (((afdBox_nonempty_iff α β γ δ).mpr ⟨hαβ, hγδ⟩).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (hmax hq).trans (le_csSup hbdd_K
      ⟨(μ_star, σ_star), ⟨hmem, lamMu, sMu, lamSigma, sSigma, hkkt⟩, rfl⟩)
  · have hbdd_box : BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
      ⟨((n_f + 1).choose 2 : ℝ), by
        rintro _ ⟨q, _, rfl⟩; exact momentOverlapBound_le_choose_two q.1 q.2⟩
    exact csSup_le (hK_ne.image _) fun _ ⟨q, hq, hEq⟩ ↦
      hEq ▸ le_csSup hbdd_box ⟨q, hq.1, rfl⟩

/-- **Explicit common-mean optimum**: when a common mean `m` lies in `[α j, β j]` for every `j`,
for any feasible `σ_star` in `[γ j, δ j]` (`γ j > 0`), `((fun _ ↦ m), σ_star)` is a zero-multiplier
KKT point achieving the universal maximum `(n_f + 1).choose 2` of `momentOverlapBound` on
`afdBox α β γ δ`. -/
theorem isMaxOn_and_isAFDKKTPoint_of_common_mean {n_f : ℕ}
    (α β γ δ : Fin (n_f + 1) → ℝ) (hγ : ∀ j, 0 < γ j)
    {m : ℝ} (hm : ∀ j, m ∈ Set.Icc (α j) (β j))
    {σ_star : Fin (n_f + 1) → ℝ} (hσ : ∀ j, σ_star j ∈ Set.Icc (γ j) (δ j)) :
    let μ_star : Fin (n_f + 1) → ℝ := fun _ ↦ m
    (μ_star, σ_star) ∈ afdBox α β γ δ ∧
    IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
    momentOverlapBound μ_star σ_star = ((n_f + 1).choose 2 : ℝ) ∧
    IsAFDKKTPoint α β γ δ μ_star σ_star 0 0 0 0 := by
  intro μ_star
  have hmem : (μ_star, σ_star) ∈ afdBox α β γ δ := mem_afdBox_iff.mpr fun j ↦ ⟨hm j, hσ j⟩
  have hσ_pos : ∀ j, 0 < σ_star j := fun j ↦ lt_of_lt_of_le (hγ j) (hσ j).1
  have hval : momentOverlapBound μ_star σ_star = ((n_f + 1).choose 2 : ℝ) := by
    have hch : pairwiseCommonArea (fun _ : Fin (n_f + 1) ↦ gaussianStdMeasure 0 1) =
        ((n_f + 1).choose 2 : ℝ) := by
      rw [pairwiseCommonArea_eq_choose_two_iff]
      intro _ _; rfl
    rw [momentOverlapBound_def, ← hch, pairwiseCommonArea_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [probTvDist_self, sub_zero, momentOverlapPair_eq_one_iff]
    have := hσ_pos i; positivity
  have hmax : IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) :=
    fun q _ ↦ by dsimp only; rw [hval]; exact momentOverlapBound_le_choose_two q.1 q.2
  have hkkt : IsAFDKKTPoint α β γ δ μ_star σ_star 0 0 0 0 := by
    rw [isAFDKKTPoint_iff_partials α β γ δ μ_star σ_star 0 0 0 0 hσ_pos]
    exact ⟨fun _ ↦ by simp [afdPartialMu_def, μ_star],
      fun _ ↦ by simp [afdPartialSigma_def, μ_star],
      fun j ↦ ⟨by linarith [(hm j).2], by simp, le_rfl⟩,
      fun j ↦ ⟨by linarith [(hm j).1], by simp, le_rfl⟩,
      fun j ↦ ⟨by linarith [(hσ j).2], by simp, le_rfl⟩,
      fun j ↦ ⟨by linarith [(hσ j).1], by simp, le_rfl⟩⟩
  exact ⟨hmem, hmax, hval, hkkt⟩

/-- **General concave box KKT sufficiency**: for any differentiable function `F` that is
`ConcaveOn` over a product box `B = {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}`, the linear-box KKT
conditions are sufficient for global maximization `IsMaxOn F B x_star`. -/
theorem isMaxOn_box_of_concaveOn_of_boxKKT {n : ℕ}
    (a b : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ)
    (hconc : ConcaveOn ℝ {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)} F)
    {x_star lam s : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ F x_star)
    (hx_mem : ∀ j, x_star j ∈ Set.Icc (a j) (b j))
    (hlam_nn : ∀ j, 0 ≤ lam j) (hs_nn : ∀ j, 0 ≤ s j)
    (hlam_cs : ∀ j, lam j * (x_star j - b j) = 0)
    (hs_cs : ∀ j, s j * (a j - x_star j) = 0)
    (hstat : ∀ j, deriv (fun t ↦ F (Function.update x_star j t)) (x_star j) + s j - lam j = 0) :
    IsMaxOn F {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)} x_star := by
  classical
  let B : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)}
  intro y hy
  let φ : ℝ → ℝ := fun t ↦ F (x_star + t • (y - x_star))
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_star + t • (y - x_star) ∈ B := fun t ht ↦ by
    have hcombo : (1 - t) • x_star + t • y = x_star + t • (y - x_star) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [← hcombo]
    exact hconc.1 hx_mem hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ α β hα hβ hsum ↦ by
      have haff : x_star + (α * t₁ + β * t₂) • (y - x_star) =
          α • (x_star + t₁ • (y - x_star)) + β • (x_star + t₂ • (y - x_star)) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc x_star j + (α * t₁ + β * t₂) * (y j - x_star j)
          _ = (α + β) * x_star j + (α * t₁ + β * t₂) * (y j - x_star j) := by rw [hsum, one_mul]
          _ = α * (x_star j + t₁ * (y j - x_star j)) + β * (x_star j + t₂ * (y j - x_star j)) := by
              ring
      change α * φ t₁ + β * φ t₂ ≤ φ (α * t₁ + β * t₂)
      dsimp [φ]; rw [haff]; exact hconc.2 (hseg_mem t₁ ht₁) (hseg_mem t₂ ht₂) hα hβ hsum⟩
  have hφ_deriv : HasDerivAt φ ((fderiv ℝ F x_star) (y - x_star)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x_star + t • (y - x_star)) (y - x_star) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x_star)).const_add x_star
    have hcomp : HasFDerivAt F (fderiv ℝ F x_star) (x_star + (0 : ℝ) • (y - x_star)) := by
      simpa using hdiff.hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 hline
  have hderiv_coord : ∀ j : Fin n,
      (fderiv ℝ F x_star) (Pi.single j (1 : ℝ)) = lam j - s j := fun j ↦ by
    have hcomp : HasFDerivAt F (fderiv ℝ F x_star) (Function.update x_star j (x_star j)) := by
      simpa using hdiff.hasFDerivAt
    have heq : deriv (fun t ↦ F (Function.update x_star j t)) (x_star j) =
        (fderiv ℝ F x_star) (Pi.single j (1 : ℝ)) :=
      (hcomp.comp_hasDerivAt (x_star j) (hasDerivAt_update x_star j (x_star j))).deriv
    linarith [hstat j]
  have hsum_single : y - x_star = ∑ j : Fin n, (y j - x_star j) • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hφ'_nonpos : (fderiv ℝ F x_star) (y - x_star) ≤ 0 := by
    have hφ'_val : (fderiv ℝ F x_star) (y - x_star) =
        ∑ j : Fin n, (y j - x_star j) * (lam j - s j) := by
      conv_lhs => rw [hsum_single]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hderiv_coord j]
    rw [hφ'_val]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hlam_term : (y j - x_star j) * lam j ≤ 0 := by
      have hxb : (y j - x_star j) * lam j = (y j - b j) * lam j - lam j * (x_star j - b j) := by
        ring
      rw [hxb, hlam_cs j, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy j).2) (hlam_nn j)
    have hs_term : 0 ≤ (y j - x_star j) * s j := by
      have hxa : (y j - x_star j) * s j = (y j - a j) * s j + s j * (a j - x_star j) := by
        ring
      rw [hxa, hs_cs j, add_zero]
      exact mul_nonneg (sub_nonneg.mpr (hy j).1) (hs_nn j)
    linarith
  have hslope := hφ_conc.slope_le_of_hasDerivAt (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one hφ_deriv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hφ0 : φ 0 = F x_star := by simp [φ, zero_smul, add_zero]
  have hφ1 : φ 1 = F y := by simp [φ, one_smul, add_sub_cancel]
  change F y ≤ F x_star; linarith

private lemma neg_sq_sub_strictConcave_diff {c u v x y : ℝ} (huv : u + v = 1) :
    -((u * x + v * y) - c) ^ 2 - (u * (-(x - c) ^ 2) + v * (-(y - c) ^ 2)) =
      u * v * (x - y) ^ 2 := by
  have hv : v = 1 - u := by linarith
  subst hv; ring

/-- Concrete strictly concave quadratic witness illustrating `isMaxOn_box_of_concaveOn_of_boxKKT`
on `[0, 1] × [0, 1]`. -/
theorem exists_strictConcave_boxKKT_isMaxOn_witness :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let F : (Fin 2 → ℝ) → ℝ := fun x ↦ -(x 0 - 1 / 2) ^ 2 - (x 1 - 2) ^ 2
    let x_star : Fin 2 → ℝ := ![1 / 2, 1]
    let lam : Fin 2 → ℝ := ![0, 2]
    let s : Fin 2 → ℝ := ![0, 0]
    StrictConcaveOn ℝ {x : Fin 2 → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)} F ∧
    IsMaxOn F {x : Fin 2 → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)} x_star ∧
    (∀ j, x_star j ∈ Set.Icc (a j) (b j)) ∧
    (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 ≤ s j) ∧
    (∀ j, lam j * (x_star j - b j) = 0) ∧
    (∀ j, s j * (a j - x_star j) = 0) ∧
    (∀ j, deriv (fun t ↦ F (Function.update x_star j t)) (x_star j) + s j - lam j = 0) := by
  intro a b F x_star lam s
  let B : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ j, x j ∈ Set.Icc (a j) (b j)}
  have hB_conv : Convex ℝ B := fun x hx y hy u v hu hv huv j ↦
    convex_Icc (a j) (b j) (hx j) (hy j) hu hv huv
  have hsc : StrictConcaveOn ℝ B F := ⟨hB_conv, fun x _ y _ hxy u v hu hv huv ↦ by
    have hdiff_ne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra h; push Not at h; apply hxy; ext j; fin_cases j <;> simp [h]
    have h0_nn : 0 ≤ -((u * x 0 + v * y 0) - 1 / 2) ^ 2 -
        (u * (-(x 0 - 1 / 2) ^ 2) + v * (-(y 0 - 1 / 2) ^ 2)) := by
      rw [neg_sq_sub_strictConcave_diff huv]; positivity
    have h1_nn : 0 ≤ -((u * x 1 + v * y 1) - 2) ^ 2 -
        (u * (-(x 1 - 2) ^ 2) + v * (-(y 1 - 2) ^ 2)) := by
      rw [neg_sq_sub_strictConcave_diff huv]; positivity
    change u * (-(x 0 - 1 / 2) ^ 2 - (x 1 - 2) ^ 2) +
        v * (-(y 0 - 1 / 2) ^ 2 - (y 1 - 2) ^ 2) <
      -((u * x 0 + v * y 0) - 1 / 2) ^ 2 - ((u * x 1 + v * y 1) - 2) ^ 2
    rcases hdiff_ne with hne0 | hne1
    · have h0_pos : 0 < -((u * x 0 + v * y 0) - 1 / 2) ^ 2 -
          (u * (-(x 0 - 1 / 2) ^ 2) + v * (-(y 0 - 1 / 2) ^ 2)) := by
        rw [neg_sq_sub_strictConcave_diff huv]
        exact mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
      linarith
    · have h1_pos : 0 < -((u * x 1 + v * y 1) - 2) ^ 2 -
          (u * (-(x 1 - 2) ^ 2) + v * (-(y 1 - 2) ^ 2)) := by
        rw [neg_sq_sub_strictConcave_diff huv]
        exact mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne1))
      linarith⟩
  have hdiff : DifferentiableAt ℝ F x_star :=
    (((differentiableAt_apply 0 x_star).sub_const _).pow 2).neg.sub
      (((differentiableAt_apply 1 x_star).sub_const _).pow 2)
  have hx_mem : ∀ j, x_star j ∈ Set.Icc (a j) (b j) := fun j ↦ by
    fin_cases j <;> norm_num [x_star, a, b]
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hlam_cs : ∀ j, lam j * (x_star j - b j) = 0 := fun j ↦ by
    fin_cases j <;> norm_num [lam, x_star, b]
  have hs_cs : ∀ j, s j * (a j - x_star j) = 0 := fun j ↦ by
    fin_cases j <;> norm_num [s, a, x_star]
  have hstat : ∀ j,
      deriv (fun t ↦ F (Function.update x_star j t)) (x_star j) + s j - lam j = 0 := fun j ↦ by
    fin_cases j
    · have hfun : (fun t ↦ F (Function.update x_star 0 t)) =
          fun t ↦ -(t - 1 / 2) ^ 2 - (1 - 2 : ℝ) ^ 2 := by ext t; simp [F, x_star]
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (1 / 2 - 1 / 2)) (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).fun_pow 2
      have hd : HasDerivAt (fun t : ℝ ↦ -(t - 1 / 2) ^ 2 - (1 - 2 : ℝ) ^ 2) 0 (1 / 2) := by
        simpa using h1.neg.sub_const ((1 - 2 : ℝ) ^ 2)
      change deriv (fun t ↦ F (Function.update x_star 0 t)) (x_star 0) + s 0 - lam 0 = 0
      rw [hfun]; simp only [x_star, s, lam, Matrix.cons_val_zero]; rw [hd.deriv]; norm_num
    · have hfun : (fun t ↦ F (Function.update x_star 1 t)) = fun t ↦ -(t - 2) ^ 2 := by
        ext t; dsimp [F]
        rw [show Function.update x_star 1 t 0 = 1 / 2 from rfl,
          show Function.update x_star 1 t 1 = t from rfl]; ring
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - 2) ^ 2) (2 * (1 - 2)) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (2 : ℝ)).fun_pow 2
      have hd : HasDerivAt (fun t : ℝ ↦ -(t - 2) ^ 2) 2 1 := by
        convert (by simpa [Pi.neg_def] using h1.neg :
          HasDerivAt (fun t : ℝ ↦ -(t - 2) ^ 2) (-(2 * (1 - 2))) 1) using 1; norm_num
      change deriv (fun t ↦ F (Function.update x_star 1 t)) (x_star 1) + s 1 - lam 1 = 0
      rw [hfun, show x_star 1 = 1 from rfl, show s 1 = 0 from rfl, show lam 1 = 2 from rfl,
        hd.deriv]; norm_num
  exact ⟨hsc, isMaxOn_box_of_concaveOn_of_boxKKT a b F hsc.concaveOn hdiff hx_mem hlam_nn hs_nn
    hlam_cs hs_cs hstat, hx_mem, hlam_nn, hs_nn, hlam_cs, hs_cs, hstat⟩

end NonConcavityAndRepairedOptimality

end Papers.arxiv_2108_05091
