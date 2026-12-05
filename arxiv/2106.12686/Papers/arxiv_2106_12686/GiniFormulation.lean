module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Alem, Aakil M. Caunhye, Alfredo
   Moreno, "Revisiting Gini for equitable humanitarian logistics", arXiv:2106.12686,
   https://arxiv.org/abs/2106.12686. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12686.Defs
public import PaperLib.Optimization.Convex.LorenzCurve.Basic
public import PaperLib.Optimization.Convex.LorenzCurve.Linearization

/-!
# Lorenz-Curve Gini Formulation and Two-Stage DEC Equivalence (`arXiv:2106.12686`)

Exact mathematical equivalence between the discrete Lorenz-curve Gini objective, its big-$M$
permutation-matrix linearization, and the deterministic equivalent mixed-integer program (`Gini`)
for Douglas Alem, Aakil M. Caunhye, and Alfredo Moreno, *Revisiting Gini for equitable
humanitarian logistics* (`arXiv:2106.12686`, `main.tex`), in
`namespace Papers.arxiv_2106_12686` under standard Lean axioms.

## Main declarations

- **Discrete Lorenz curve & trapezoid quadrature**: `ReliefProblem.activeAreaCoverageTuple`,
  `ReliefProblem.scenarioLorenzCurve`, `ReliefProblem.scenarioLorenzCurve_isConvexLorenzCurve`,
  `ReliefProblem.scenarioEquityUtility_eq_giniEquityUtility`,
  `ReliefProblem.scenarioGini_eq_discreteGini`, `ReliefProblem.scenarioGini_eq_lorenzGini`,
  `ReliefProblem.integral_scenarioLorenzCurve_subinterval`,
  `ReliefProblem.scenarioGini_eq_trapezoid_sum`, `ReliefProblem.scenarioGini_nonneg`,
  `ReliefProblem.scenarioGini_le_one_sub_inv`, `ReliefProblem.scenarioGini_le_one`,
  `ReliefProblem.scenarioEquityObj_nonneg`, `ReliefProblem.scenarioEquityObj_le_effectiveness`,
  `ReliefProblem.scenarioEquityObj_le_one`.
- **Big-$M$ rank linearization exactness**: `percentileValue_eq_rank_div_of_isBinaryRankMatrix`,
  `percentileValue_mem_Icc_of_isBinaryRankMatrix`, `percentileValue_eq_rank_div`,
  `percentileValue_mem_Icc`, `ReliefProblem.isScenarioBinaryRanked_iff_isBinaryRankMatrix`,
  `ReliefProblem.isScenarioLPRanked_iff_isLPFractionalRankMatrix`,
  `ReliefProblem.isGiniScenarioLinearized_iff_isBigMSorted_one`,
  `ReliefProblem.isSummedNonlinearRanked_iff_isSummedRanked`,
  `ReliefProblem.IsGiniScenarioLinearized.eq_sortedAreaCoverage`,
  `ReliefProblem.IsGiniScenarioLinearized.giniLinearScenarioObj_eq_scenarioEquityUtility`,
  `ReliefProblem.IsGiniScenarioLinearized.giniLinearScenarioObj_eq_scenarioEquityObj`,
  `ReliefProblem.exists_isScenarioBinaryRanked_isGiniScenarioLinearized`,
  `ReliefProblem.exists_isGiniScenarioLinearized_iff_isSummedNonlinearRanked`.
- **Two-stage stochastic program vs. deterministic equivalent (`Gini`)**:
  `ReliefProblem.recourseValue_bddAbove`, `ReliefProblem.scenarioEquityObj_le_recourseValue`,
  `ReliefProblem.twoStageObjective_le_expectedRecourse`,
  `ReliefProblem.exists_giniDEC_of_twoStageFeasible`,
  `ReliefProblem.twoStageFeasible_of_giniDEC`,
  `ReliefProblem.exists_giniDECFeasible_obj_iff_twoStageFeasible`,
  `ReliefProblem.exists_giniDEC_attaining_recourse`.

## Source correspondence (`main.tex`)

- Sec. 2 (``, ``–``): two-stage stochastic
  program recourse value bounds and equivalence with the deterministic equivalent MIP (`Gini`).
- Sec. 3 (``, ``): continuous/piecewise-linear Lorenz curve
  `scenarioLorenzCurve`, subinterval trapezoid area, trapezoid summation formula for $G_s$,
  percentile value uniqueness, exactness (uniqueness, existence, and bilinear equivalence) of
  the unit big-$M$ rank linearization, and equivalence of the two-stage nonlinear model with
  the deterministic equivalent MIP `Gini`.

## Formalization Notes (`arXiv:2106.12686`)

Uses the repaired summed nonlinear ranking constraint `ReliefProblem.IsSummedNonlinearRanked`
(summing over $a \in A_s$ on both sides) in
`exists_isGiniScenarioLinearized_iff_isSummedNonlinearRanked`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_12686

open PaperLib.Optimization

/-! ### Percentile Value Identities for Binary Rank Matrices -/

section PercentileValues

/-- When row `a ∈ S` of a binary rank matrix `O` has `O a j₀ = 1`, its percentile value equals
`(j₀ + 1) / m`. -/
theorem percentileValue_eq_rank_div_of_isBinaryRankMatrix
    {A : Type*} {m : ℕ} {S : Finset A} {O : A → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : A} (ha : a ∈ S) {j₀ : Fin m} (hj₀ : O a j₀ = 1) :
    percentileValue O a = ((j₀.val : ℝ) + 1) / (m : ℝ) := by
  rw [percentileValue_apply,
    ← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ ((j.val : ℝ) + 1) * O a j)
      (Finset.mem_univ j₀)]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, ((j.val : ℝ) + 1) * O a j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hO.eq_zero_of_rank_ne ha hj₀ (Finset.mem_erase.mp hj).1, mul_zero]
  rw [hj₀, mul_one, hrest, add_zero]

/-- For every element `a ∈ S` of a binary rank matrix `O` on `S × Fin m`, its percentile value
lies in `[1 / m, 1]`. -/
theorem percentileValue_mem_Icc_of_isBinaryRankMatrix
    {A : Type*} {m : ℕ} {S : Finset A} {O : A → Fin m → ℝ}
    (hO : IsBinaryRankMatrix S O) {a : A} (ha : a ∈ S) :
    percentileValue O a ∈ Set.Icc (1 / (m : ℝ)) 1 := by
  obtain ⟨j₀, hj₀, -⟩ := hO.existsUnique_rank ha
  rw [percentileValue_eq_rank_div_of_isBinaryRankMatrix hO ha hj₀]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos j₀)
  refine ⟨div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ j₀.val by positivity])
    hm_pos.le, (div_le_one hm_pos).mpr ?_⟩
  exact_mod_cast j₀.isLt

/-- Under `prob.IsScenarioBinaryRanked s Os`, if active area `a` has `Os a j₀ = 1`, its percentile
value equals `(j₀ + 1) / |A_s|`. -/
theorem percentileValue_eq_rank_div
    {N A L R S : Type*} [Fintype R] [Fintype A]
    {prob : ReliefProblem N A L R S} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os) {a : A} (ha : a ∈ prob.activeAreas s)
    {j₀ : Fin (prob.activeAreas s).card} (hj₀ : Os a j₀ = 1) :
    percentileValue Os a = ((j₀.val : ℝ) + 1) / ((prob.activeAreas s).card : ℝ) := by
  have hO' : IsBinaryRankMatrix (prob.activeAreas s) Os := by
    rw [isBinaryRankMatrix_iff]
    exact ⟨hO.2.2, hO.1, hO.2.1⟩
  exact percentileValue_eq_rank_div_of_isBinaryRankMatrix hO' ha hj₀

/-- Under `prob.IsScenarioBinaryRanked s Os`, every active area `a ∈ A_s` has percentile value in
`[1 / |A_s|, 1]`. -/
theorem percentileValue_mem_Icc
    {N A L R S : Type*} [Fintype R] [Fintype A]
    {prob : ReliefProblem N A L R S} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os) {a : A} (ha : a ∈ prob.activeAreas s) :
    percentileValue Os a ∈ Set.Icc (1 / ((prob.activeAreas s).card : ℝ)) 1 := by
  have hO' : IsBinaryRankMatrix (prob.activeAreas s) Os := by
    rw [isBinaryRankMatrix_iff]
    exact ⟨hO.2.2, hO.1, hO.2.1⟩
  exact percentileValue_mem_Icc_of_isBinaryRankMatrix hO' ha

end PercentileValues

namespace ReliefProblem

/-! ### Section 3.1: Discrete Lorenz Curve and Trapezoid Quadrature on Active Areas -/

section DiscreteLorenzOnActiveAreas

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]

/-- Tuple of demand coverages `i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s`
indexed by `Fin (prob.activeAreas s).card`. -/
@[expose] noncomputable def activeAreaCoverageTuple (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : Fin (prob.activeAreas s).card → ℝ :=
  fun i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s

/-- Definitional unfolding lemma for `activeAreaCoverageTuple`. -/
lemma activeAreaCoverageTuple_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    prob.activeAreaCoverageTuple Xs s =
      fun i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s := rfl

/-- Pointwise evaluation of `activeAreaCoverageTuple`. -/
@[simp, grind =]
lemma activeAreaCoverageTuple_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) (i : Fin (prob.activeAreas s).card) :
    prob.activeAreaCoverageTuple Xs s i =
      prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s := rfl

/-- Piecewise-linear interpolated discrete Lorenz curve $\mathcal{L}_s : \mathbb{R} \to \mathbb{R}$
constructed from active-area demand coverages in scenario `s`. -/
@[expose] noncomputable def scenarioLorenzCurve (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : ℝ → ℝ :=
  discreteLorenzCurve (prob.activeAreaCoverageTuple Xs s)

/-- Definitional unfolding lemma for `scenarioLorenzCurve`. -/
lemma scenarioLorenzCurve_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioLorenzCurve Xs s =
      discreteLorenzCurve (prob.activeAreaCoverageTuple Xs s) := rfl

/-- Pointwise evaluation of `scenarioLorenzCurve`. -/
@[simp, grind =]
lemma scenarioLorenzCurve_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) (p : ℝ) :
    prob.scenarioLorenzCurve Xs s p =
      discreteLorenzCurve (prob.activeAreaCoverageTuple Xs s) p := rfl

/-- `sortedAreaCoverage` coincides with `sortedOnFinset` on `prob.activeAreas s`. -/
theorem sortedAreaCoverage_eq_sortedOnFinset (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    prob.sortedAreaCoverage Xs s =
      sortedOnFinset (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s) := by
  rw [sortedAreaCoverage_def, sortedOnFinset_def]

/-- `scenarioEquityUtility` equals `giniEquityUtility` applied to `activeAreaCoverageTuple`. -/
theorem scenarioEquityUtility_eq_giniEquityUtility (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioEquityUtility Xs s =
      giniEquityUtility (prob.activeAreaCoverageTuple Xs s) := by
  rw [scenarioEquityUtility_apply, giniEquityUtility_def, sortedAreaCoverage_def,
    activeAreaCoverageTuple_def]

/-- `giniLinearScenarioObj` evaluated at `sortedAreaCoverage` equals `scenarioEquityUtility`. -/
theorem giniLinearScenarioObj_sortedAreaCoverage (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    giniLinearScenarioObj (prob.sortedAreaCoverage Xs s) =
      prob.scenarioEquityUtility Xs s := by
  rw [giniLinearScenarioObj_apply, scenarioEquityUtility_apply]

/-- The piecewise-linear Lorenz curve `scenarioLorenzCurve` is continuous on `[0, 1]`. -/
theorem continuousOn_scenarioLorenzCurve (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    ContinuousOn (prob.scenarioLorenzCurve Xs s) (Set.Icc 0 1) :=
  continuousOn_discreteLorenzCurve _

section WellPosedScenarioLorenz

variable [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
include hwell

/-- The entries of `activeAreaCoverageTuple` sum to total scenario effectiveness $U_s$. -/
theorem sum_activeAreaCoverageTuple_eq_effectiveness
    (Xs : R → A → N → ℝ) (s : S) :
    ∑ i : Fin (prob.activeAreas s).card, prob.activeAreaCoverageTuple Xs s i =
      prob.effectiveness Xs s := by
  rw [← TauCeti.sum_incSort (prob.activeAreaCoverageTuple Xs s)]
  exact sum_sortedAreaCoverage_eq_effectiveness hwell Xs s

/-- `scenarioGini` equals `discreteGini` applied to `activeAreaCoverageTuple`. -/
theorem scenarioGini_eq_discreteGini (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioGini Xs s = discreteGini (prob.activeAreaCoverageTuple Xs s) := by
  rw [scenarioGini_def, discreteGini_def,
    sum_activeAreaCoverageTuple_eq_effectiveness hwell Xs s,
    scenarioEquityUtility_eq_giniEquityUtility]

/-- When $U_s > 0$, the discrete Gini coefficient $G_s$ equals twice the area between the line of
perfect equity and the piecewise-linear Lorenz curve $\mathcal{L}_s$ on $[0, 1]$. -/
theorem scenarioGini_eq_lorenzGini (Xs : R → A → N → ℝ) (s : S)
    (heff : 0 < prob.effectiveness Xs s) :
    prob.scenarioGini Xs s = lorenzGini (prob.scenarioLorenzCurve Xs s) := by
  rw [scenarioGini_eq_discreteGini hwell, scenarioLorenzCurve_def]
  have hsum : ∑ i : Fin (prob.activeAreas s).card, prob.activeAreaCoverageTuple Xs s i ≠ 0 := by
    rw [sum_activeAreaCoverageTuple_eq_effectiveness hwell Xs s]
    exact heff.ne'
  exact (lorenzGini_discreteLorenzCurve_eq_discreteGini (activeAreas_card_pos hwell s) hsum).symm

/-- Subinterval trapezoid area under `scenarioLorenzCurve` on `[j / |A_s|, (j + 1) / |A_s|]`. -/
theorem integral_scenarioLorenzCurve_subinterval
    (Xs : R → A → N → ℝ) (s : S)
    (j : Fin (prob.activeAreas s).card) :
    let m : ℝ := (prob.activeAreas s).card
    let Z := prob.sortedAreaCoverage Xs s
    ∫ p in ((j.val : ℝ) / m)..(((j.val : ℝ) + 1) / m), prob.scenarioLorenzCurve Xs s p =
      ((∑ j' : Fin (prob.activeAreas s).card with j'.val < j.val, Z j') +
        (∑ j' : Fin (prob.activeAreas s).card with j'.val ≤ j.val, Z j')) /
        (2 * m * prob.effectiveness Xs s) := by
  dsimp only
  rw [scenarioLorenzCurve_def, integral_discreteLorenzCurve_subinterval _ j.isLt,
    lorenzKnot_def, lorenzKnot_def, sum_activeAreaCoverageTuple_eq_effectiveness hwell Xs s]
  have hle_filter :
      (Finset.univ.filter fun j' : Fin (prob.activeAreas s).card ↦ j'.val < j.val + 1) =
        Finset.univ.filter fun j' : Fin (prob.activeAreas s).card ↦ j'.val ≤ j.val := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hle_filter, ← add_div, div_div, sortedAreaCoverage_def, activeAreaCoverageTuple_def,
    mul_comm (prob.effectiveness Xs s)]

/-- Trapezoid quadrature formula expressing $G_s$ in terms of cumulative sums of the sorted
active-area coverages $Z = \mathrm{sortedAreaCoverage}\ Xs\ s$ when $U_s > 0$. -/
theorem scenarioGini_eq_trapezoid_sum
    (Xs : R → A → N → ℝ) (s : S) (heff : 0 < prob.effectiveness Xs s) :
    let Z := prob.sortedAreaCoverage Xs s
    prob.scenarioGini Xs s =
      1 - (1 / (((prob.activeAreas s).card : ℝ) * prob.effectiveness Xs s)) *
        (Z ⟨0, activeAreas_card_pos hwell s⟩ +
          ∑ j : Fin (prob.activeAreas s).card with 0 < j.val,
            ((∑ j' : Fin (prob.activeAreas s).card with j'.val < j.val, Z j') +
              (∑ j' : Fin (prob.activeAreas s).card with j'.val ≤ j.val, Z j'))) := by
  dsimp only
  have hm_pos : 0 < (prob.activeAreas s).card := activeAreas_card_pos hwell s
  rw [scenarioGini_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h heff.ne'),
    scenarioEquityUtility_apply,
    trapezoid_weighted_orderStat_sum hm_pos (prob.sortedAreaCoverage Xs s)]
  have hm_ne : ((prob.activeAreas s).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hm_ne, heff.ne']

section FeasibleLorenzBounds

variable {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
  (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
include hfeas

/-- For any feasible allocation with $U_s > 0$, `scenarioLorenzCurve` is a convex Lorenz curve on
$[0, 1]$. -/
theorem scenarioLorenzCurve_isConvexLorenzCurve (heff : 0 < prob.effectiveness Xs s) :
    IsConvexLorenzCurve (prob.scenarioLorenzCurve Xs s) := by
  rw [scenarioLorenzCurve_def]
  have hsum : 0 < ∑ i : Fin (prob.activeAreas s).card, prob.activeAreaCoverageTuple Xs s i := by
    rw [sum_activeAreaCoverageTuple_eq_effectiveness hwell Xs s]
    exact heff
  exact isConvexLorenzCurve_discreteLorenzCurve (activeAreas_card_pos hwell s)
    (fun i ↦ areaCoverage_nonneg hwell hfeas _) hsum

/-- For any feasible allocation with $U_s > 0$, `scenarioLorenzCurve` is a Lorenz curve on
$[0, 1]$. -/
theorem scenarioLorenzCurve_isLorenzCurve (heff : 0 < prob.effectiveness Xs s) :
    IsLorenzCurve (prob.scenarioLorenzCurve Xs s) :=
  (scenarioLorenzCurve_isConvexLorenzCurve hwell hfeas heff).isLorenzCurve

/-- The scenario Gini coefficient is nonnegative for any feasible allocation. -/
theorem scenarioGini_nonneg : 0 ≤ prob.scenarioGini Xs s := by
  rw [scenarioGini_eq_discreteGini hwell]
  exact discreteGini_nonneg fun i ↦ areaCoverage_nonneg hwell hfeas _

/-- Tight finite-population upper bound $G_s \le 1 - 1 / |A_s|$ for any feasible allocation. -/
theorem scenarioGini_le_one_sub_inv :
    prob.scenarioGini Xs s ≤ 1 - 1 / ((prob.activeAreas s).card : ℝ) := by
  rw [scenarioGini_eq_discreteGini hwell]
  exact discreteGini_le_one_sub_inv (activeAreas_card_pos hwell s)
    fun i ↦ areaCoverage_nonneg hwell hfeas _

/-- Global upper bound $G_s \le 1$ for any feasible allocation. -/
theorem scenarioGini_le_one : prob.scenarioGini Xs s ≤ 1 := by
  rw [scenarioGini_eq_discreteGini hwell]
  exact discreteGini_le_one fun i ↦ areaCoverage_nonneg hwell hfeas _

/-- The nonlinear scenario equity-effectiveness objective $U_s (1 - G_s)$ is nonnegative. -/
theorem scenarioEquityObj_nonneg : 0 ≤ prob.scenarioEquityObj Xs s := by
  rw [scenarioEquityObj_apply]
  exact mul_nonneg (effectiveness_nonneg hwell hfeas)
    (sub_nonneg.mpr (scenarioGini_le_one hwell hfeas))

/-- The nonlinear scenario equity-effectiveness objective never exceeds effectiveness $U_s$. -/
theorem scenarioEquityObj_le_effectiveness :
    prob.scenarioEquityObj Xs s ≤ prob.effectiveness Xs s := by
  rw [scenarioEquityObj_apply]
  exact mul_le_of_le_one_right (effectiveness_nonneg hwell hfeas)
    (sub_le_self 1 (scenarioGini_nonneg hwell hfeas))

/-- The nonlinear scenario equity-effectiveness objective is at most `1`. -/
theorem scenarioEquityObj_le_one : prob.scenarioEquityObj Xs s ≤ 1 :=
  (scenarioEquityObj_le_effectiveness hwell hfeas).trans (effectiveness_le_one hwell hfeas)

end FeasibleLorenzBounds

end WellPosedScenarioLorenz

end DiscreteLorenzOnActiveAreas

/-! ### Section 3.2: Exactness of the Big-$M$ Rank Linearization -/

section BigMLinearizationExactness

variable {N A L R S : Type*} [Fintype R] [Fintype A]

/-- Equivalence between `prob.IsScenarioBinaryRanked s Os` and
`IsBinaryRankMatrix (prob.activeAreas s) Os`. -/
theorem isScenarioBinaryRanked_iff_isBinaryRankMatrix
    (prob : ReliefProblem N A L R S) (s : S)
    (Os : A → Fin (prob.activeAreas s).card → ℝ) :
    prob.IsScenarioBinaryRanked s Os ↔
      IsBinaryRankMatrix (prob.activeAreas s) Os := by
  rw [isScenarioBinaryRanked_iff, isBinaryRankMatrix_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩⟩

/-- Equivalence between `prob.IsScenarioLPRanked s Os` and
`IsLPFractionalRankMatrix (prob.activeAreas s) Os`. -/
theorem isScenarioLPRanked_iff_isLPFractionalRankMatrix
    (prob : ReliefProblem N A L R S) (s : S)
    (Os : A → Fin (prob.activeAreas s).card → ℝ) :
    prob.IsScenarioLPRanked s Os ↔
      IsLPFractionalRankMatrix (prob.activeAreas s) Os := by
  rw [isScenarioLPRanked_iff, isLPFractionalRankMatrix_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩⟩

section WithLocations

variable [Fintype N]

/-- Equivalence between `prob.IsGiniScenarioLinearized Xs s Os Zs` and unit big-$M$ sorting
`IsBigMSorted (prob.activeAreas s) 1 (fun a ↦ prob.areaCoverage Xs a s) Os Zs`. -/
theorem isGiniScenarioLinearized_iff_isBigMSorted_one
    (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) (s : S)
    (Os : A → Fin (prob.activeAreas s).card → ℝ)
    (Zs : Fin (prob.activeAreas s).card → ℝ) :
    prob.IsGiniScenarioLinearized Xs s Os Zs ↔
      IsBigMSorted (prob.activeAreas s) 1 (fun a ↦ prob.areaCoverage Xs a s) Os Zs := by
  rw [isGiniScenarioLinearized_iff, isBigMSorted_one_iff]

/-- Equivalence between `prob.IsSummedNonlinearRanked Xs s Os` and
`IsSummedRanked (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s) Os`. -/
theorem isSummedNonlinearRanked_iff_isSummedRanked
    (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) (s : S)
    (Os : A → Fin (prob.activeAreas s).card → ℝ) :
    prob.IsSummedNonlinearRanked Xs s Os ↔
      IsSummedRanked (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s) Os := by
  rw [isSummedNonlinearRanked_iff, isSummedRanked_iff]

/-- **Uniqueness:** any `Zs` satisfying `prob.IsGiniScenarioLinearized Xs s Os Zs` for a binary
rank matrix `Os` equals the sorted active-area coverage vector `prob.sortedAreaCoverage Xs s`. -/
theorem IsGiniScenarioLinearized.eq_sortedAreaCoverage
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os)
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs) :
    Zs = prob.sortedAreaCoverage Xs s := by
  have hO' := (prob.isScenarioBinaryRanked_iff_isBinaryRankMatrix s Os).mp hO
  have hZ' := (prob.isGiniScenarioLinearized_iff_isBigMSorted_one Xs s Os Zs).mp hZ
  rw [sortedAreaCoverage_eq_sortedOnFinset]
  exact hZ'.eq_sortedOnFinset hO'

/-- Under a binary rank matrix `Os` and `IsGiniScenarioLinearized`, the linearized scenario
objective `giniLinearScenarioObj Zs` equals `prob.scenarioEquityUtility Xs s`. -/
theorem IsGiniScenarioLinearized.giniLinearScenarioObj_eq_scenarioEquityUtility
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os)
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs) :
    giniLinearScenarioObj Zs = prob.scenarioEquityUtility Xs s := by
  rw [hZ.eq_sortedAreaCoverage hO, giniLinearScenarioObj_sortedAreaCoverage]

/-- Under a binary rank matrix `Os` and `IsGiniScenarioLinearized` for a feasible allocation of a
well-posed instance, `giniLinearScenarioObj Zs` equals the nonlinear scenario objective
$U_s (1 - G_s)$. -/
theorem IsGiniScenarioLinearized.giniLinearScenarioObj_eq_scenarioEquityObj
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os)
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs) :
    giniLinearScenarioObj Zs = prob.scenarioEquityObj Xs s := by
  rw [hZ.giniLinearScenarioObj_eq_scenarioEquityUtility hO, scenarioEquityObj_apply,
    effectiveness_mul_one_sub_scenarioGini hwell hfeas]

/-- **Existence:** for any feasible scenario allocation `Xs` of a well-posed instance, there
exists a binary rank matrix `Os` realizing `prob.sortedAreaCoverage Xs s` in the linearized
constraints. -/
theorem exists_isScenarioBinaryRanked_isGiniScenarioLinearized
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs) :
    ∃ Os : A → Fin (prob.activeAreas s).card → ℝ,
      prob.IsScenarioBinaryRanked s Os ∧
        prob.IsGiniScenarioLinearized Xs s Os (prob.sortedAreaCoverage Xs s) := by
  obtain ⟨Os, hO, hZ⟩ := exists_isBinaryRankMatrix_isBigMSorted_sortedOnFinset
    (S := prob.activeAreas s) (M := 1) (c := fun a ↦ prob.areaCoverage Xs a s)
    fun a _ ↦ ⟨areaCoverage_nonneg hwell hfeas a, areaCoverage_le_one hwell hfeas a⟩
  refine ⟨Os, (prob.isScenarioBinaryRanked_iff_isBinaryRankMatrix s Os).mpr hO, ?_⟩
  rw [isGiniScenarioLinearized_iff_isBigMSorted_one, sortedAreaCoverage_eq_sortedOnFinset]
  exact hZ

/-- **Nonlinear-to-Linearized Equivalence:** given a binary rank matrix `Os` for a feasible
allocation of a well-posed instance, there exists `Zs` satisfying the big-$M$ linearization iff
`Os` satisfies the summed nonlinear ranking constraint. -/
theorem exists_isGiniScenarioLinearized_iff_isSummedNonlinearRanked
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os) :
    (∃ Zs : Fin (prob.activeAreas s).card → ℝ,
      prob.IsGiniScenarioLinearized Xs s Os Zs) ↔
      prob.IsSummedNonlinearRanked Xs s Os := by
  simp_rw [prob.isGiniScenarioLinearized_iff_isBigMSorted_one Xs s Os]
  rw [prob.isSummedNonlinearRanked_iff_isSummedRanked Xs s Os]
  exact exists_isBigMSorted_iff_isSummedRanked
    ((prob.isScenarioBinaryRanked_iff_isBinaryRankMatrix s Os).mp hO)
    fun a _ ↦ ⟨areaCoverage_nonneg hwell hfeas a, areaCoverage_le_one hwell hfeas a⟩

end WithLocations

end BigMLinearizationExactness

/-! ### Section 3.3: Two-Stage Nonlinear Model vs. Deterministic Equivalent MIP `Gini` -/

section TwoStageDECEquivalence

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N] [Fintype S]

/-- For any well-posed problem, first-stage decision `d`, and scenario `s`, the set of feasible
second-stage scenario equity-effectiveness values in `recourseValue` is bounded above by `1`. -/
theorem recourseValue_bddAbove
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    (d : FirstStageDecision L R N) (s : S) :
    BddAbove { v : ℝ | ∃ Xs : R → A → N → ℝ,
      prob.IsScenarioAllocationFeasible d.P s Xs ∧ v = prob.scenarioEquityObj Xs s } := by
  refine ⟨1, ?_⟩
  rintro v ⟨Xs, hfeas, rfl⟩
  exact scenarioEquityObj_le_one hwell hfeas

/-- Every feasible scenario allocation has nonlinear objective bounded above by `recourseValue`. -/
theorem scenarioEquityObj_le_recourseValue
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible d.P s Xs) :
    prob.scenarioEquityObj Xs s ≤ prob.recourseValue d s := by
  rw [recourseValue_def]
  exact le_csSup (recourseValue_bddAbove hwell d s) ⟨Xs, hfeas, rfl⟩

/-- Any second-stage feasible recourse policy `X` has expected two-stage objective bounded above by
the expected recourse value $\sum_{s \in S} \pi_s Q(\mathbf{Y}, \mathbf{P}, s)$. -/
theorem twoStageObjective_le_expectedRecourse
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    (hX : prob.IsSecondStageFeasible d X) :
    prob.twoStageObjective X ≤ ∑ s, prob.prob s * prob.recourseValue d s := by
  rw [twoStageObjective_apply]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (scenarioEquityObj_le_recourseValue hwell (hX s))
      (hwell.prob_nonneg s)

section WithFacilitySizes

variable [Fintype L]

/-- **Forward Equivalence (Two-Stage Nonlinear to `Gini` DEC):** for any first-stage feasible `d`
and second-stage feasible `X` of a well-posed instance, there exist `O` and `Z` feasible for
`IsGiniDECFeasible` with matching objective `prob.giniDECObjective Z = prob.twoStageObjective X`. -/
theorem exists_giniDEC_of_twoStageFeasible
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    (hd : prob.IsFirstStageFeasible d) (hX : prob.IsSecondStageFeasible d X) :
    ∃ (O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ)
      (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ),
      prob.IsGiniDECFeasible d X O Z ∧
        prob.giniDECObjective Z = prob.twoStageObjective X := by
  have hex : ∀ s : S, ∃ Os : A → Fin (prob.activeAreas s).card → ℝ,
      prob.IsScenarioBinaryRanked s Os ∧
        prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s Os
          (prob.sortedAreaCoverage (fun r a n ↦ X r a n s) s) :=
    fun s ↦ exists_isScenarioBinaryRanked_isGiniScenarioLinearized hwell (hX s)
  let O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ := fun s ↦ (hex s).choose
  let Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ :=
    fun s ↦ prob.sortedAreaCoverage (fun r a n ↦ X r a n s) s
  have hO : ∀ s : S, prob.IsScenarioBinaryRanked s (O s) := fun s ↦ (hex s).choose_spec.1
  have hZ : ∀ s : S, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s) :=
    fun s ↦ (hex s).choose_spec.2
  refine ⟨O, Z, ⟨hd, hX, hO, hZ⟩, ?_⟩
  rw [giniDECObjective_apply, twoStageObjective_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(hZ s).giniLinearScenarioObj_eq_scenarioEquityObj hwell (hX s) (hO s)]

/-- **Converse Equivalence (`Gini` DEC to Two-Stage Nonlinear):** any feasible solution
`(d, X, O, Z)` of `IsGiniDECFeasible` yields first- and second-stage feasibility, identical
objective value `prob.twoStageObjective X = prob.giniDECObjective Z`, and the expected-recourse
upper bound `prob.giniDECObjective Z ≤ ∑ s, prob.prob s * prob.recourseValue d s`. -/
theorem twoStageFeasible_of_giniDEC
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    {O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ}
    {Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ}
    (hDEC : prob.IsGiniDECFeasible d X O Z) :
    prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧
      prob.twoStageObjective X = prob.giniDECObjective Z ∧
      prob.giniDECObjective Z ≤ ∑ s, prob.prob s * prob.recourseValue d s := by
  obtain ⟨hd, hX, hO, hZ⟩ := hDEC
  have hobj : prob.twoStageObjective X = prob.giniDECObjective Z := by
    rw [twoStageObjective_apply, giniDECObjective_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(hZ s).giniLinearScenarioObj_eq_scenarioEquityObj hwell (hX s) (hO s)]
  exact ⟨hd, hX, hobj, hobj ▸ twoStageObjective_le_expectedRecourse hwell hX⟩

/-- Exact objective-level equivalence between the two-stage nonlinear formulation and the
deterministic equivalent MIP `Gini` for fixed `(d, X)`. -/
theorem exists_giniDECFeasible_obj_iff_twoStageFeasible
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ) (v : ℝ) :
    (∃ (O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ)
      (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ),
      prob.IsGiniDECFeasible d X O Z ∧ prob.giniDECObjective Z = v) ↔
    (prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧
      prob.twoStageObjective X = v) := by
  constructor
  · rintro ⟨O, Z, hDEC, rfl⟩
    obtain ⟨hd, hX, hobj, -⟩ := twoStageFeasible_of_giniDEC hwell hDEC
    exact ⟨hd, hX, hobj⟩
  · rintro ⟨hd, hX, rfl⟩
    exact exists_giniDEC_of_twoStageFeasible hwell hd hX

/-- **Recourse Attainment in `Gini` DEC:** if `Xs_opt s` is feasible and attains
`prob.recourseValue d s` in every scenario `s`, then `X r a n s := Xs_opt s r a n` extends to a
feasible `Gini` DEC solution `(d, X, O, Z)` whose objective attains the expected recourse value
$\sum_{s \in S} \pi_s Q(\mathbf{Y}, \mathbf{P}, s)$. -/
theorem exists_giniDEC_attaining_recourse
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} (hd : prob.IsFirstStageFeasible d)
    (Xs_opt : S → R → A → N → ℝ)
    (hfeas_opt : ∀ s, prob.IsScenarioAllocationFeasible d.P s (Xs_opt s))
    (hattain : ∀ s, prob.scenarioEquityObj (Xs_opt s) s = prob.recourseValue d s) :
    ∃ (X : R → A → N → S → ℝ)
      (O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ)
      (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ),
      prob.IsGiniDECFeasible d X O Z ∧
        prob.giniDECObjective Z = ∑ s, prob.prob s * prob.recourseValue d s := by
  let X : R → A → N → S → ℝ := fun r a n s ↦ Xs_opt s r a n
  have hX : prob.IsSecondStageFeasible d X := fun s ↦ hfeas_opt s
  obtain ⟨O, Z, hDEC, hobj⟩ := exists_giniDEC_of_twoStageFeasible hwell hd hX
  refine ⟨X, O, Z, hDEC, ?_⟩
  rw [hobj, twoStageObjective_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hattain s]

end WithFacilitySizes

end TwoStageDECEquivalence

end ReliefProblem

end Papers.arxiv_2106_12686
