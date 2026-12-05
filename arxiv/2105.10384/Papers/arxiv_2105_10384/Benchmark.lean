module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid B. Sokolinsky, Irina M.
   Sokolinskaya, "FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
   Computing Systems", arXiv:2105.10384 (v1), https://arxiv.org/abs/2105.10384, DOI:
   https://doi.org/10.1007/978-3-030-81691-9_12. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10384.Defs
public import Papers.arxiv_2105_10384.Algorithms
import Papers.arxiv_2105_10384.Geometry
import Papers.arxiv_2105_10384.Polytope

/-!
# Figure 1 Non-Vacuity Benchmark Instantiation for FRaGenLP

Explicit non-vacuity benchmark instantiation on the Figure 1 (``) parameters
(`n = 2`, `α = 200`, `θ = 100`, `ρ = 50`, `sMin = 100`, `lMax = 7 / 20`, `aMax = 1000`,
`bMax = 10000`) for sequential Algorithm 1 and parallel master--slave Algorithm 2.

## Main declarations

- `Papers.arxiv_2105_10384.fig1Candidate`,
  `Papers.arxiv_2105_10384.fig1Candidate_def`: explicit candidate inequality
  `((80, -60), 9500)` for Figure 1.
- `Papers.arxiv_2105_10384.fig1_benchmark_valid`: acceptance and support-constraint
  dissimilarity of `fig1Candidate`.
- `Papers.arxiv_2105_10384.fig1Candidate_inCandidateBox`: membership of `fig1Candidate` in
  Formula `(6)`'s candidate parameter box.
- `Papers.arxiv_2105_10384.fig1_supportConstraints_pairwiseDissimilar`: pairwise dissimilarity of
  the `2 * 2 + 1 = 5` support constraints under Figure 1 thresholds.
- `Papers.arxiv_2105_10384.fig1_seqGenerate_benchmark`: end-to-end instantiation of sequential
  and single-slave parallel generation on `[fig1Candidate]`.
- `Papers.arxiv_2105_10384.fig1_boundary_distH_eq_rho_witness`: boundary tangency witness at
  `b = 7000` (`distH = ρ = 50`).
- `Papers.arxiv_2105_10384.n3_closedBall_subset_feasibleSet_witness`: end-to-end `n = 3`
  non-vacuity witness for inner-ball containment and optimality.

## Source correspondence

Formalizes the concrete 2-dimensional benchmark parameters from Figure 1 (``,
`21_CCIS-LPP_Generator.tex`, lines 143--148) and Formula `(6)` (line 87) of Leonid B. Sokolinsky
and Irina M. Sokolinskaya, *FRaGenLP: A Generator of Random Linear Programming Problems for
Cluster Computing Systems*, `arXiv:2105.10384v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_10384

open PaperLib
open scoped RealInnerProductSpace

noncomputable section

/-- Explicit concrete random inequality `(a, b)` with `a = (80, -60)` and `b = 9500` for the
2-dimensional benchmark parameters of Figure 1 (`n = 2`, `d = 5`, `α = 200`, `θ = 100`, `ρ = 50`,
`sMin = 100`, `lMax = 7 / 20`). -/
def fig1Candidate : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (WithLp.toLp 2 ![80, -60], 9500)

theorem fig1Candidate_def :
    fig1Candidate = (WithLp.toLp 2 ![80, -60], 9500) := by
  delta fig1Candidate; rfl

private theorem not_like_fig1_of_inner_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} {bu bv : ℝ}
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hinner : ⟪u, v⟫ ≤ (4 / 5 : ℝ) * (‖u‖ * ‖v‖)) :
    ¬ likeConstraint (7 / 20) 100 u bu v bv := by
  intro hlike
  rw [likeConstraint_def, parallelMeasure_def] at hlike
  set e₁ : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
  set e₂ : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hdot : ⟪e₁, e₂⟫ ≤ 4 / 5 := by
    dsimp [e₁, e₂]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
    have hinv_nonneg : 0 ≤ (‖u‖ * ‖v‖)⁻¹ := inv_nonneg.mpr hprod_pos.le
    calc
      ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫) = (‖u‖ * ‖v‖)⁻¹ * ⟪u, v⟫ := by rw [mul_inv]; ring
      _ ≤ (‖u‖ * ‖v‖)⁻¹ * ((4 / 5 : ℝ) * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hinner hinv_nonneg
      _ = 4 / 5 := by field_simp [hprod_pos.ne']
  have hsq_ge : (2 / 5 : ℝ) ≤ ‖e₁ - e₂‖ ^ 2 := by
    rw [norm_sub_pow_two_real, he₁, he₂]
    linarith
  have hsq_lt : ‖e₁ - e₂‖ ^ 2 < (7 / 20 : ℝ) ^ 2 := by
    have hlt : ‖e₁ - e₂‖ < 7 / 20 := hlike.1
    nlinarith [norm_nonneg (e₁ - e₂)]
  norm_num at hsq_lt
  linarith

private theorem one_le_four_fifths_sqrt_two : (1 : ℝ) ≤ (4 / 5 : ℝ) * Real.sqrt 2 := by
  have hsq : (1 : ℝ) ^ 2 ≤ ((4 / 5 : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

private theorem norm_fig1Candidate_fst : ‖fig1Candidate.1‖ = 100 := by
  rw [fig1Candidate_def]; dsimp only
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80, -60]
  have ha0 : a 0 = 80 := rfl
  have ha1 : a 1 = -60 := rfl
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [ha0, ha1, Real.norm_eq_abs, sq_abs]
  have h100 : (80 : ℝ) ^ 2 + (-60 : ℝ) ^ 2 = 100 ^ 2 := by norm_num
  rw [h100, Real.sqrt_sq (by norm_num)]

private theorem inner_fig1Candidate_fst_center : ⟪fig1Candidate.1, center 2 200⟫ = 2000 := by
  rw [fig1Candidate_def]; dsimp only
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80, -60]
  have ha0 : a 0 = 80 := rfl
  have ha1 : a 1 = -60 := rfl
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ha0, ha1]; norm_num

private theorem fig1Candidate_fst_dissimilar (b : ℝ) :
    dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 2 200) fig1Candidate.1 b := by
  have hnorm_a : ‖fig1Candidate.1‖ = 100 := norm_fig1Candidate_fst
  rw [fig1Candidate_def] at hnorm_a ⊢; dsimp only at hnorm_a ⊢
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80, -60]
  have ha0 : a 0 = 80 := rfl
  have ha1 : a 1 = -60 := rfl
  rw [dissimilarToConstraints_def, supportConstraintsList_def]
  simp only [List.mem_ofFn, forall_exists_index]
  rintro _ i rfl
  fin_cases i
  · rw [supportConstraint_def]; dsimp only
    apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm_a]
    simp [EuclideanSpace.single, ha0, ha1]; norm_num
  · rw [supportConstraint_def]; dsimp only
    apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm_a]
    simp [EuclideanSpace.single, ha0, ha1]; norm_num
  · rw [supportConstraint_def]; dsimp only
    apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm_a]
    simp [EuclideanSpace.single, ha0, ha1]; norm_num
  · rw [supportConstraint_def]; dsimp only
    apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm_a]
    simp [EuclideanSpace.single, ha0, ha1]; norm_num
  · set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    have h4 : (supportConstraint 2 200 ⟨4, by decide⟩).1 = u := by
      rw [supportConstraint_def]; simp [u]
    have hnorm_u : ‖u‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [u]; norm_num
    rw [h4]
    apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num)
      (by rw [hnorm_u]; positivity)
    rw [PiLp.inner_apply, Fin.sum_univ_two, hnorm_a, hnorm_u]
    simp only [u, RCLike.inner_apply, conj_trivial, ha0, ha1]
    nlinarith [one_le_four_fifths_sqrt_two]

/-- Non-vacuity benchmark instantiation (``): under the Figure 1 parameters
`n = 2`, `d = 5`, `α = 200`, `θ = 100`, `ρ = 50`, `sMin = 100`, `lMax = 7 / 20`, the explicit
constraint `fig1Candidate = ((80, -60), 9500)` satisfies `acceptRandomConstraint 2 200 100 50` and
`dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 2 200)`. -/
theorem fig1_benchmark_valid :
    acceptRandomConstraint 2 200 100 50 fig1Candidate.1 fig1Candidate.2 ∧
      dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 2 200)
        fig1Candidate.1 fig1Candidate.2 := by
  refine ⟨?_, fig1Candidate_fst_dissimilar fig1Candidate.2⟩
  have hinner_ah : ⟪fig1Candidate.1, center 2 200⟫ = 2000 := inner_fig1Candidate_fst_center
  have hnorm_a : ‖fig1Candidate.1‖ = 100 := norm_fig1Candidate_fst
  rw [fig1Candidate_def] at hinner_ah hnorm_a ⊢; dsimp only at hinner_ah hnorm_a ⊢
  set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80, -60]
  have ha0 : a 0 = 80 := rfl
  have ha1 : a 1 = -60 := rfl
  rw [acceptRandomConstraint_def]
  refine ⟨by linarith, ⟨?_, ?_⟩, ?_⟩
  · rw [distH_def, hinner_ah, hnorm_a]; norm_num
  · rw [distH_def, hinner_ah, hnorm_a]; norm_num
  · rw [projHyperplane_def, hinner_ah, hnorm_a, objectiveVal_eq_sum, objectiveVal_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ha0, ha1]; norm_num

/-- `fig1Candidate` lies in the Formula `(6)` parameter box `[-a_max, a_max]^2 × [-b_max, b_max]`
for the Figure 1 parameters `a_max = 1000` and `b_max = 10000`. -/
theorem fig1Candidate_inCandidateBox :
    inCandidateBox 2 1000 10000 fig1Candidate := by
  rw [inCandidateBox_def, fig1Candidate_def]
  dsimp only
  refine ⟨fun j ↦ ?_, by norm_num⟩
  fin_cases j
  · change |(80 : ℝ)| ≤ 1000; norm_num
  · change |(-60 : ℝ)| ≤ 1000; norm_num

/-- Non-vacuity witness for the support-constraint dissimilarity hypothesis in `seqGenerate_sound`
and `parallelGenerate_sound`: the 5 support constraints for `n = 2`, `α = 200` are pairwise
dissimilar under `lMax = 7 / 20` and `sMin = 100`. -/
theorem fig1_supportConstraints_pairwiseDissimilar :
    PairwiseDissimilar (7 / 20) 100 (supportConstraintsList 2 200) :=
  supportConstraintsList_pairwiseDissimilar_of_le_seven_tenths (by omega) 200 100 (by norm_num)

/-- End-to-end non-vacuity benchmark instantiation on the Figure 1 parameters (`n = 2`, `d = 1`,
`α = 200`, `θ = 100`, `ρ = 50`, `sMin = 100`, `lMax = 7 / 20`) with candidate `[fig1Candidate]`:
both `seqGenerate` and single-slave `parallelGenerate` produce the same LP with
`totalConstraints 2 1` pairwise dissimilar constraints, contain the inner closed ball of radius
`50` around `center 2 200`, and attain an optimal solution. -/
theorem fig1_seqGenerate_benchmark :
    let lp := seqGenerate 2 1 200 100 50 100 (7 / 20) [fig1Candidate]
    parallelGenerate 2 1 200 100 50 100 (7 / 20) [[fig1Candidate]] = lp ∧
      lp.constraints = supportConstraintsList 2 200 ++ [fig1Candidate] ∧
      lp.constraints.length = totalConstraints 2 1 ∧
      PairwiseDissimilar (7 / 20) 100 lp.constraints ∧
      Metric.closedBall (center 2 200) 50 ⊆ lp.feasibleSet ∧
      ∃ x : EuclideanSpace ℝ (Fin 2), lp.isOptimal x := by
  intro lp
  have hvalid := fig1_benchmark_valid
  have hnorm_sign : normalizeSign (center 2 200) fig1Candidate.1 fig1Candidate.2 =
      fig1Candidate := by
    rw [normalizeSign_def]
    exact ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ((acceptRandomConstraint_def ..).mp hvalid.1).1)
  have hcons : lp.constraints = supportConstraintsList 2 200 ++ [fig1Candidate] := by
    dsimp only [lp]
    rw [seqGenerate_def, List.foldl_cons, List.foldl_nil, seqStep_def]
    dsimp only
    rw [hnorm_sign, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (0 : ℕ) < 1)),
      ite_eq_left_of_eq_true _ _ (eq_true hvalid)]
  have hpar_eq :
      parallelGenerate 2 1 200 100 50 100 (7 / 20) [[fig1Candidate]] = lp := by
    simpa only [List.map_cons, List.map_nil] using
      parallelGenerate_single_slave_eq_seqGenerate 2 1 200 100 50 100 (7 / 20) [fig1Candidate]
  have hlen : lp.constraints.length = totalConstraints 2 1 := by
    rw [hcons, List.length_append, length_supportConstraintsList, List.length_singleton,
      totalConstraints_def]
  have hpw : PairwiseDissimilar (7 / 20) 100 lp.constraints :=
    (seqGenerate_sound 2 1 200 100 50 100 (7 / 20) [fig1Candidate]).2.2.2.2.1
      fig1_supportConstraints_pairwiseDissimilar
  have hball : Metric.closedBall (center 2 200) 50 ⊆ lp.feasibleSet := by
    refine seqGenerate_closedBall_subset_feasibleSet 1 100 100 (7 / 20) (by norm_num) (by norm_num)
      ?_ [fig1Candidate]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    norm_num
    linarith
  have hopt : ∃ x : EuclideanSpace ℝ (Fin 2), lp.isOptimal x :=
    seqGenerate_exists_isOptimal 1 100 50 100 (7 / 20) (by norm_num) (by norm_num) [fig1Candidate]
  exact ⟨hpar_eq, hcons, hlen, hpw, hball, hopt⟩

/-- Boundary tangency non-vacuity witness for Figure 1 (`n = 2`, `α = 200`, `θ = 100`, `ρ = 50`,
`aMax = 1000`, `bMax = 10000`, `lMax = 7 / 20`, `sMin = 100`): taking `a = (80, -60)` and
`b = 7000` achieves `distH (center 2 200) a b = 50 = ρ`, so the inner ball of radius `50` lies
inside `{x | ⟪a, x⟫ ≤ b}` while `InnerProductSpace.hyperplane a b` meets the closed ball. -/
theorem fig1_boundary_distH_eq_rho_witness :
    let a : EuclideanSpace ℝ (Fin 2) := fig1Candidate.1
    let b : ℝ := 7000
    inCandidateBox 2 1000 10000 (a, b) ∧
      ⟪a, center 2 200⟫ ≤ b ∧
      distH (center 2 200) a b = 50 ∧
      distH (center 2 200) a b ≤ 100 ∧
      objectiveVal 2 100 (center 2 200) <
        objectiveVal 2 100 (projHyperplane (center 2 200) a b) ∧
      dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 2 200) a b ∧
      Metric.closedBall (center 2 200) 50 ⊆ {x | ⟪a, x⟫ ≤ b} ∧
      ¬ Disjoint (InnerProductSpace.hyperplane a b) (Metric.closedBall (center 2 200) 50) := by
  intro a b
  have hinner_ah : ⟪a, center 2 200⟫ = 2000 := inner_fig1Candidate_fst_center
  have hnorm_a : ‖a‖ = 100 := norm_fig1Candidate_fst
  have hle : ⟪a, center 2 200⟫ ≤ b := by dsimp only [b]; linarith
  have hdist : distH (center 2 200) a b = 50 := by
    dsimp only [b]; rw [distH_def, hinner_ah, hnorm_a]; norm_num
  have hbox : inCandidateBox 2 1000 10000 (a, b) := by
    rw [inCandidateBox_def]; dsimp only [a, b]
    rw [fig1Candidate_def]; dsimp only
    refine ⟨fun j ↦ ?_, by norm_num⟩
    fin_cases j
    · change |(80 : ℝ)| ≤ 1000; norm_num
    · change |(-60 : ℝ)| ≤ 1000; norm_num
  have hobj :
      objectiveVal 2 100 (center 2 200) <
        objectiveVal 2 100 (projHyperplane (center 2 200) a b) := by
    dsimp only [a, b] at hinner_ah hnorm_a ⊢
    rw [fig1Candidate_def] at hinner_ah hnorm_a ⊢; dsimp only at hinner_ah hnorm_a ⊢
    set a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80, -60]
    have ha0 : a₀ 0 = 80 := rfl
    have ha1 : a₀ 1 = -60 := rfl
    rw [projHyperplane_def, hinner_ah, hnorm_a, objectiveVal_eq_sum, objectiveVal_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ha0, ha1]; norm_num
  have hdiss : dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 2 200) a b :=
    fig1Candidate_fst_dissimilar b
  have hball : Metric.closedBall (center 2 200) 50 ⊆ {x | ⟪a, x⟫ ≤ b} :=
    fun _ hx ↦ closedBall_subset_halfspace_of_distH_ge hle hdist.ge hx
  have hndisj :
      ¬ Disjoint (InnerProductSpace.hyperplane a b) (Metric.closedBall (center 2 200) 50) :=
    not_disjoint_hyperplane_closedBall_of_distH_eq (by norm_num) hdist
  exact ⟨hbox, hle, hdist, by linarith, hobj, hdiss, hball, hndisj⟩

/-- End-to-end 3-dimensional non-vacuity witness (`n = 3`, `d = 1`, `α = 200`, `θ = 100`, `ρ = 50`,
`sMin = 100`, `lMax = 7 / 20`) with candidate `c₃ = ((80, -60, 0), 9500)`: `seqGenerate` accepts
`c₃`, produces `totalConstraints 3 1` pairwise dissimilar constraints, contains the inner ball
`Metric.closedBall (center 3 200) 50`, and attains an optimal solution. -/
theorem n3_closedBall_subset_feasibleSet_witness :
    let c₃ : EuclideanSpace ℝ (Fin 3) × ℝ := (WithLp.toLp 2 ![80, -60, 0], 9500)
    let lp := seqGenerate 3 1 200 100 50 100 (7 / 20) [c₃]
    lp.constraints = supportConstraintsList 3 200 ++ [c₃] ∧
      lp.constraints.length = totalConstraints 3 1 ∧
      PairwiseDissimilar (7 / 20) 100 lp.constraints ∧
      Metric.closedBall (center 3 200) 50 ⊆ lp.feasibleSet ∧
      ∃ x : EuclideanSpace ℝ (Fin 3), lp.isOptimal x := by
  intro c₃ lp
  set a₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![80, -60, 0]
  have ha0 : a₃ 0 = 80 := rfl
  have ha1 : a₃ 1 = -60 := rfl
  have ha2 : a₃ 2 = 0 := rfl
  have hc3_1 : c₃.1 = a₃ := rfl
  have hc3_2 : c₃.2 = 9500 := rfl
  have hinner_ah : ⟪a₃, center 3 200⟫ = 2000 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [ha0, ha1, ha2]; norm_num
  have hnorm_a : ‖a₃‖ = 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [ha0, ha1, ha2, Real.norm_eq_abs, sq_abs]
    have h100 : (80 : ℝ) ^ 2 + (-60 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 100 ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
  have hacc : acceptRandomConstraint 3 200 100 50 c₃.1 c₃.2 := by
    rw [hc3_1, hc3_2, acceptRandomConstraint_def]
    refine ⟨by linarith, ⟨?_, ?_⟩, ?_⟩
    · rw [distH_def, hinner_ah, hnorm_a]; norm_num
    · rw [distH_def, hinner_ah, hnorm_a]; norm_num
    · rw [projHyperplane_def, hinner_ah, hnorm_a, objectiveVal_eq_sum, objectiveVal_eq_sum,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [ha0, ha1, ha2]; norm_num
  have hdiss : dissimilarToConstraints (7 / 20) 100 (supportConstraintsList 3 200) c₃.1 c₃.2 := by
    rw [hc3_1, hc3_2, dissimilarToConstraints_def, supportConstraintsList_def]
    simp only [List.mem_ofFn, forall_exists_index]
    rintro _ i rfl
    fin_cases i
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]; norm_num
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]; norm_num
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]; norm_num
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]; norm_num
    · rw [supportConstraint_def]; dsimp only
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num) (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a]
      simp [EuclideanSpace.single, ha0, ha1, ha2]
    · set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
      have h6 : (supportConstraint 3 200 ⟨6, by decide⟩).1 = u := by
        rw [supportConstraint_def]; simp [u]
      have hnorm_u : ‖u‖ = Real.sqrt 3 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [u]; norm_num
      have h1_le_sqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      rw [h6]
      apply not_like_fig1_of_inner_le (by rw [hnorm_a]; norm_num)
        (by rw [hnorm_u]; positivity)
      rw [PiLp.inner_apply, Fin.sum_univ_three, hnorm_a, hnorm_u]
      simp only [u, RCLike.inner_apply, conj_trivial, ha0, ha1, ha2]
      nlinarith
  have hnorm_sign : normalizeSign (center 3 200) c₃.1 c₃.2 = c₃ := by
    rw [normalizeSign_def]
    exact ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ((acceptRandomConstraint_def ..).mp hacc).1)
  have hcons : lp.constraints = supportConstraintsList 3 200 ++ [c₃] := by
    dsimp only [lp]
    rw [seqGenerate_def, List.foldl_cons, List.foldl_nil, seqStep_def]
    dsimp only
    rw [hnorm_sign, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (0 : ℕ) < 1)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hacc, hdiss⟩)]
  have hlen : lp.constraints.length = totalConstraints 3 1 := by
    rw [hcons, List.length_append, length_supportConstraintsList, List.length_singleton,
      totalConstraints_def]
  have hpw : PairwiseDissimilar (7 / 20) 100 lp.constraints := by
    refine seqGenerate_pairwiseDissimilar 1 200 100 50 100 (by omega) ?_ [c₃]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hball : Metric.closedBall (center 3 200) 50 ⊆ lp.feasibleSet :=
    seqGenerate_closedBall_subset_feasibleSet_of_three_le
      1 100 100 (7 / 20) (by omega) (by norm_num) (by norm_num) [c₃]
  have hopt : ∃ x : EuclideanSpace ℝ (Fin 3), lp.isOptimal x :=
    seqGenerate_exists_isOptimal 1 100 50 100 (7 / 20) (by norm_num) (by norm_num) [c₃]
  exact ⟨hcons, hlen, hpw, hball, hopt⟩

end

end Papers.arxiv_2105_10384
