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
# Valid Inequalities, Cluster-Based Lorenz Curve (`GiniC`), and Benchmarks (`arXiv:2106.12686`)

Formalization of Sections 3.1, 3.2, and 4.2 of Douglas Alem, Aakil M. Caunhye, and Alfredo
Moreno, *Revisiting Gini for equitable humanitarian logistics* (`arXiv:2106.12686`,
`main.tex`), inside `namespace Papers.arxiv_2106_12686` under
standard Lean axioms:

1. **Upper-bounding Lorenz valid inequality (`\eqref{valI}`, Sec. 3.1)**:
   `upperBoundingLorenzArea`, `upperBoundingLorenzArea_eq`, `two_mul_upperBoundingLorenzArea_eq`,
   `ReliefProblem.isScenarioValISatisfied_of_linearized`,
   `ReliefProblem.exists_valIBounds_and_satisfied`,
   `ReliefProblem.giniLinearScenarioObj_le_effectiveness_of_valI`, and
   `ReliefProblem.giniDECObjective_le_spObjective_of_valI`.
2. **Cluster-based Lorenz curve (`GiniC`, Sec. 3.2)**:
   `ReliefProblem.clusterEquityUtility`, `ReliefProblem.clusterGini`,
   `ReliefProblem.effectiveness_mul_one_sub_clusterGini`,
   `ReliefProblem.IsGiniCScenarioLinearized.eq_incSort_clusterCoverage`,
   `ReliefProblem.IsGiniCScenarioLinearized.giniLinearScenarioObj_eq_clusterEquityUtility`,
   `ReliefProblem.exists_isGiniCScenarioBinaryRanked_isGiniCScenarioLinearized`,
   `ReliefProblem.exists_giniC_of_twoStageFeasible`, `ReliefProblem.twoStageFeasible_of_giniC`,
   singleton-cluster equivalence (`ReliefProblem.giniDECFeasible_to_giniCFeasible_singleton`,
   `ReliefProblem.giniCFeasible_to_giniDECFeasible_singleton`), and factorial search-space
   reduction (`ReliefProblem.IsValidScenarioClustering.card_le`,
   `ReliefProblem.IsValidScenarioClustering.factorial_le`,
   `ReliefProblem.IsValidScenarioClustering.factorial_lt`).
3. **Benchmark comparisons (`SP` and `GMD`, Sec. 4.2)**:
   `ReliefProblem.giniDECObjective_le_spObjective`, `ReliefProblem.gmdMinimalAux`,
   `ReliefProblem.isGMDAuxFeasible_gmdMinimalAux`,
   `ReliefProblem.gmdLinearObjective_le_gmdMinimalAux`,
   `ReliefProblem.gmdLinearObjective_gmdMinimalAux_eq`, and
   `ReliefProblem.mandellGiniRepaired_eq_scenarioGini_of_uniform_shares`.

## Source correspondence (`main.tex`)

- **Sec. 3.1 (``)**: three-trapezoid upper-bounding Lorenz area formula, validity
  of `\eqref{valI}` for integer solutions, existential bound construction, and LP-relaxation
  tightening `giniDECObjective Z ≤ spObjective X`.
- **Sec. 3.2 (`GiniC`)**: cluster-based equity utility and discrete Gini coefficient, big-$M$
  ranking exactness for `GiniC`, exact equivalence with `Gini` when `A_s = A` and `k_s = |A|`,
  and search-space reduction from `|A_s|!` to `k_s!`.
- **Sec. 4.2 (``)**: dominance of `SP` effectiveness over `Gini`
  equity-effectiveness, optimality of `gmdMinimalAux` for linearized `GMD`, exact equivalence
  with the repaired Mandell (1991) Gini formulation, and reduction to the Lorenz-curve discrete
  Gini under uniform equity unit shares $\rho_{as} = 1 / |A|$.

## Formalization Notes (`arXiv:2106.12686`)

Uses the repaired Mandell (1991) Gini formula `ReliefProblem.mandellGiniRepaired` (with
$\rho_{a's} c_{as} - \rho_{as} c_{a's}$ matching the linearized `GMD` constraints); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_12686

open PaperLib.Optimization

/-! ### Private Bridge Helpers -/

section PrivateBridges

private lemma isScenarioBinaryRanked_to_isBinaryRankMatrix
    {N A L R S : Type*} [Fintype R] [Fintype A]
    {prob : ReliefProblem N A L R S} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os) :
    IsBinaryRankMatrix (prob.activeAreas s) Os := by
  rw [ReliefProblem.isScenarioBinaryRanked_iff] at hO
  rw [isBinaryRankMatrix_iff]
  exact ⟨hO.2.2, hO.1, hO.2.1⟩

private lemma isGiniScenarioLinearized_to_isBigMSorted
    {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs) :
    IsBigMSorted (prob.activeAreas s) 1 (fun a ↦ prob.areaCoverage Xs a s) Os Zs := by
  rw [ReliefProblem.isGiniScenarioLinearized_iff] at hZ
  exact (isBigMSorted_one_iff _ _ _ _).mpr hZ

private lemma zs_eq_sortedOnFinset_of_linearized
    {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os)
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs) :
    Zs = sortedOnFinset (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s) :=
  (isGiniScenarioLinearized_to_isBigMSorted hZ).eq_sortedOnFinset
    (isScenarioBinaryRanked_to_isBinaryRankMatrix hO)

private lemma isGiniCScenarioBinaryRanked_to_isBinaryRankMatrix
    {k : ℕ} {Os : Fin k → Fin k → ℝ} (hO : IsGiniCScenarioBinaryRanked Os) :
    IsBinaryRankMatrix (Finset.univ : Finset (Fin k)) Os := by
  rw [isGiniCScenarioBinaryRanked_iff] at hO
  rw [isBinaryRankMatrix_iff]
  exact ⟨fun w _ j ↦ hO.2.2 w j, fun w _ ↦ hO.1 w, hO.2.1⟩

private lemma isBinaryRankMatrix_to_isGiniCScenarioBinaryRanked
    {k : ℕ} {Os : Fin k → Fin k → ℝ}
    (hO : IsBinaryRankMatrix (Finset.univ : Finset (Fin k)) Os) :
    IsGiniCScenarioBinaryRanked Os := by
  rw [isBinaryRankMatrix_iff] at hO
  rw [isGiniCScenarioBinaryRanked_iff]
  exact ⟨fun w ↦ hO.2.1 w (Finset.mem_univ w), hO.2.2,
    fun w j ↦ hO.1 w (Finset.mem_univ w) j⟩

private lemma isGiniCScenarioLinearized_to_isBigMSorted
    {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {k : ℕ} {B : Fin k → Finset A} {Os : Fin k → Fin k → ℝ} {Zs : Fin k → ℝ}
    (hZ : prob.IsGiniCScenarioLinearized Xs s B Os Zs) :
    IsBigMSorted (Finset.univ : Finset (Fin k)) 1
      (fun w ↦ prob.clusterCoverage Xs (B w) s) Os Zs := by
  rw [ReliefProblem.isGiniCScenarioLinearized_iff] at hZ
  rw [isBigMSorted_one_iff]
  exact ⟨fun w _ j ↦ hZ.1 w j, fun w _ j ↦ hZ.2.1 w j, hZ.2.2.1, hZ.2.2.2⟩

private lemma isBigMSorted_to_isGiniCScenarioLinearized
    {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {k : ℕ} {B : Fin k → Finset A} {Os : Fin k → Fin k → ℝ} {Zs : Fin k → ℝ}
    (hZ : IsBigMSorted (Finset.univ : Finset (Fin k)) 1
      (fun w ↦ prob.clusterCoverage Xs (B w) s) Os Zs) :
    prob.IsGiniCScenarioLinearized Xs s B Os Zs := by
  rw [isBigMSorted_one_iff] at hZ
  rw [ReliefProblem.isGiniCScenarioLinearized_iff]
  exact ⟨fun w j ↦ hZ.1 w (Finset.mem_univ w) j,
    fun w j ↦ hZ.2.1 w (Finset.mem_univ w) j, hZ.2.2.1, hZ.2.2.2⟩

end PrivateBridges

/-! ### Section 3.1: Valid Inequality Based on an Upper-Bounding Lorenz Curve -/

section UpperBoundingLorenz

/-- Sum of the areas of the three trapezoids underneath the upper-bounding secant Lorenz curve
with lowest coverage `hL`, highest coverage `hU`, total effectiveness `U`, and `m` active areas. -/
noncomputable def upperBoundingLorenzArea (m : ℕ) (hL hU U : ℝ) : ℝ :=
  (1 / (2 * U * m)) * hL + ((m - 2 : ℝ) / (2 * U * m)) * (hL + U - hU) +
    (1 / (2 * U * m)) * (U - hU + U)

/-- Definitional unfolding lemma for `upperBoundingLorenzArea`. -/
lemma upperBoundingLorenzArea_def (m : ℕ) (hL hU U : ℝ) :
    upperBoundingLorenzArea m hL hU U =
      (1 / (2 * U * m)) * hL + ((m - 2 : ℝ) / (2 * U * m)) * (hL + U - hU) +
        (1 / (2 * U * m)) * (U - hU + U) := by
  rw [upperBoundingLorenzArea]

/-- Pointwise evaluation lemma for `upperBoundingLorenzArea`. -/
@[simp, grind =]
lemma upperBoundingLorenzArea_apply (m : ℕ) (hL hU U : ℝ) :
    upperBoundingLorenzArea m hL hU U =
      (1 / (2 * U * m)) * hL + ((m - 2 : ℝ) / (2 * U * m)) * (hL + U - hU) +
        (1 / (2 * U * m)) * (U - hU + U) := by
  rw [upperBoundingLorenzArea]

/-- Algebraic simplification of `upperBoundingLorenzArea` when `U ≠ 0` and `(m : ℝ) ≠ 0`. -/
theorem upperBoundingLorenzArea_eq {m : ℕ} (hm : (m : ℝ) ≠ 0) {U : ℝ} (hU_ne : U ≠ 0)
    (hL hU : ℝ) :
    upperBoundingLorenzArea m hL hU U =
      (1 / (2 * (m : ℝ) * U)) * ((m : ℝ) * U + ((m : ℝ) - 1) * (hL - hU)) := by
  rw [upperBoundingLorenzArea_apply, ← three_trapezoid_secant_identity m hL hU U]
  field_simp [hm, hU_ne]
  ring

/-- Twice the three-trapezoid upper-bounding Lorenz area equals
`(1 / (m * U)) * (m * U + (m - 1) * (hL - hU))` when `U ≠ 0` and `(m : ℝ) ≠ 0`. -/
theorem two_mul_upperBoundingLorenzArea_eq {m : ℕ} (hm : (m : ℝ) ≠ 0) {U : ℝ} (hU_ne : U ≠ 0)
    (hL hU : ℝ) :
    2 * upperBoundingLorenzArea m hL hU U =
      (1 / ((m : ℝ) * U)) * ((m : ℝ) * U + ((m : ℝ) - 1) * (hL - hU)) := by
  rw [upperBoundingLorenzArea_eq hm hU_ne hL hU]
  field_simp [hm, hU_ne]

namespace ReliefProblem

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N] [Fintype S]

/-- **Validity of `\eqref{valI}` under linearized binary ranking**: when `0 ≤ hL`, `0 ≤ hU`,
`Zs 0 ≤ hL`, and `hU ≤ Zs (|A_s| - 1)`, any binary-ranked linearized vector `Zs` satisfies the
secant valid inequality `prob.IsScenarioValISatisfied Xs s Zs hL hU`. -/
theorem isScenarioValISatisfied_of_linearized
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {Xs : R → A → N → ℝ} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ}
    {Zs : Fin (prob.activeAreas s).card → ℝ}
    (hO : prob.IsScenarioBinaryRanked s Os)
    (hZ : prob.IsGiniScenarioLinearized Xs s Os Zs)
    {hL hU : ℝ} (_hhL0 : 0 ≤ hL) (_hhU0 : 0 ≤ hU)
    (hhL : Zs ⟨0, activeAreas_card_pos hwell s⟩ ≤ hL)
    (hhU : hU ≤ Zs ⟨(prob.activeAreas s).card - 1,
      Nat.sub_lt (activeAreas_card_pos hwell s) Nat.one_pos⟩) :
    prob.IsScenarioValISatisfied Xs s Zs hL hU := by
  rw [isScenarioValISatisfied_iff]
  have hZ_sort : Zs = sortedOnFinset (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s) :=
    zs_eq_sortedOnFinset_of_linearized hO hZ
  have hsumZ : ∑ j : Fin (prob.activeAreas s).card, Zs j = prob.effectiveness Xs s := by
    rw [hZ_sort, sum_sortedOnFinset, effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s]
  rw [← hsumZ]
  exact secantLorenz_ineq (activeAreas_card_pos hwell s)
    (hZ_sort ▸ sortedOnFinset_monotone _ _) hhL hhU

/-- **Existence of valid bounds `(hL, hU)` for `\eqref{valI}`**: for every well-posed instance
and feasible scenario allocation `Xs`, there exist `hL, hU ≥ 0` satisfying
`prob.IsScenarioValIBounds Xs s hL hU` and simultaneously satisfying `prob.IsScenarioValISatisfied
Xs s Zs hL hU` for every binary-ranked linearized `(Os, Zs)`. -/
theorem exists_valIBounds_and_satisfied
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs) :
    ∃ hL hU : ℝ, prob.IsScenarioValIBounds Xs s hL hU ∧
      ∀ (Os : A → Fin (prob.activeAreas s).card → ℝ)
        (Zs : Fin (prob.activeAreas s).card → ℝ),
        prob.IsScenarioBinaryRanked s Os →
        prob.IsGiniScenarioLinearized Xs s Os Zs →
        prob.IsScenarioValISatisfied Xs s Zs hL hU := by
  let S_act := prob.activeAreas s
  let c : A → ℝ := fun a ↦ prob.areaCoverage Xs a s
  have hS : 0 < S_act.card := activeAreas_card_pos hwell s
  let hL : ℝ := sortedOnFinset S_act c ⟨0, hS⟩
  let hU : ℝ := sortedOnFinset S_act c ⟨S_act.card - 1, Nat.sub_lt hS Nat.one_pos⟩
  have hval := secantLorenz_valid_sortedOnFinset hS c
  have hhL0 : 0 ≤ hL := sortedOnFinset_nonneg (fun a _ ↦ areaCoverage_nonneg hwell hfeas a) ⟨0, hS⟩
  have hhU0 : 0 ≤ hU := sortedOnFinset_nonneg (fun a _ ↦ areaCoverage_nonneg hwell hfeas a) _
  refine ⟨hL, hU, ⟨hhL0, hhU0, fun a ha ↦ (hval.1 a ha).1, fun a ha ↦ (hval.1 a ha).2⟩, ?_⟩
  intro Os Zs hO hZ
  have hZ_eq : Zs = sortedOnFinset S_act c := zs_eq_sortedOnFinset_of_linearized hO hZ
  rw [isScenarioValISatisfied_iff, hZ_eq, effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s]
  exact hval.2

/-- **Scenario-level LP-relaxation tightening**: if `hL ≤ c_a ≤ hU` for all `a ∈ A_s` and `Zs`
satisfies `\eqref{valI}`, then `giniLinearScenarioObj Zs ≤ prob.effectiveness Xs s`. -/
theorem giniLinearScenarioObj_le_effectiveness_of_valI
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {Xs : R → A → N → ℝ} {s : S} {Zs : Fin (prob.activeAreas s).card → ℝ}
    {hL hU : ℝ}
    (hb : prob.IsScenarioValIBounds Xs s hL hU)
    (hsat : prob.IsScenarioValISatisfied Xs s Zs hL hU) :
    giniLinearScenarioObj Zs ≤ prob.effectiveness Xs s := by
  rw [isScenarioValIBounds_iff] at hb
  rw [isScenarioValISatisfied_iff] at hsat
  rw [giniLinearScenarioObj_apply, effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s]
  exact lorenz_obj_le_sum_of_secant (activeAreas_card_pos hwell s) rfl
    (fun a ha ↦ ⟨hb.2.2.1 a ha, hb.2.2.2 a ha⟩)
    (by rwa [← effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s])

/-- **Expected LP-relaxation tightening**: when every scenario admits `(hL_s, hU_s)` satisfying
`IsScenarioValIBounds` and `IsScenarioValISatisfied` (in particular for any LP-relaxation
solution of `Gini` augmented with `\eqref{valI}`), the linearized objective `giniDECObjective Z`
never exceeds the `SP` effectiveness objective `spObjective X`. -/
theorem giniDECObjective_le_spObjective_of_valI
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {X : R → A → N → S → ℝ}
    {Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ}
    (hval : ∀ s : S, ∃ hL hU : ℝ,
      prob.IsScenarioValIBounds (fun r a n ↦ X r a n s) s hL hU ∧
      prob.IsScenarioValISatisfied (fun r a n ↦ X r a n s) s (Z s) hL hU) :
    prob.giniDECObjective Z ≤ prob.spObjective X := by
  rw [giniDECObjective_apply, spObjective_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  obtain ⟨hL, hU, hb, hsat⟩ := hval s
  exact mul_le_mul_of_nonneg_left
    (giniLinearScenarioObj_le_effectiveness_of_valI hwell hb hsat) (hwell.prob_nonneg s)

end ReliefProblem

end UpperBoundingLorenz

/-! ### Section 3.2: Cluster-Based Lorenz Curve (`GiniC`) -/

section ClusterLorenzGiniC

namespace ReliefProblem

variable {N A L R S : Type*} [Fintype R] [Fintype A]

section ClusterDefs

variable [Fintype N]

/-- Cluster-based scenario equity-weighted utility $U_s (1 - G^{\mathrm{C}}_s)$ computed from
cluster coverages `w ↦ prob.clusterCoverage Xs (B w) s`. -/
noncomputable def clusterEquityUtility (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) : ℝ :=
  giniEquityUtility (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s)

/-- Definitional unfolding lemma for `clusterEquityUtility`. -/
lemma clusterEquityUtility_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.clusterEquityUtility Xs s B =
      giniEquityUtility (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) := by
  rw [clusterEquityUtility]

/-- Pointwise evaluation lemma for `clusterEquityUtility`. -/
@[simp, grind =]
lemma clusterEquityUtility_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.clusterEquityUtility Xs s B =
      giniEquityUtility (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) := by
  rw [clusterEquityUtility]

/-- Cluster-based discrete Gini coefficient $G^{\mathrm{C}}_s$ over cluster coverages
`w ↦ prob.clusterCoverage Xs (B w) s`. -/
noncomputable def clusterGini (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) : ℝ :=
  discreteGini (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s)

/-- Definitional unfolding lemma for `clusterGini`. -/
lemma clusterGini_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.clusterGini Xs s B =
      discreteGini (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) := by
  rw [clusterGini]

/-- Pointwise evaluation lemma for `clusterGini`. -/
@[simp, grind =]
lemma clusterGini_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.clusterGini Xs s B =
      discreteGini (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) := by
  rw [clusterGini]

/-- Product identity $U_s (1 - G^{\mathrm{C}}_s) = \mathrm{clusterEquityUtility}$ for any
valid scenario clustering and feasible allocation of a well-posed instance. -/
theorem effectiveness_mul_one_sub_clusterGini
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
    {k : ℕ} {B : Fin k → Finset A}
    (hclust : prob.IsValidScenarioClustering s B) :
    prob.effectiveness Xs s * (1 - prob.clusterGini Xs s B) =
      prob.clusterEquityUtility Xs s B := by
  have hsum : ∑ w : Fin k, prob.clusterCoverage Xs (B w) s = prob.effectiveness Xs s :=
    sum_clusterCoverage_eq_effectiveness hwell hclust Xs
  by_cases heff : prob.effectiveness Xs s = 0
  · have hcov0 : ∀ w : Fin k, prob.clusterCoverage Xs (B w) s = 0 := fun w ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦
        clusterCoverage_nonneg hwell hfeas (B w')).mp (hsum.trans heff) w (Finset.mem_univ w)
    have hfun0 : (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) = 0 := funext hcov0
    rw [heff, zero_mul, clusterEquityUtility_apply, hfun0, giniEquityUtility_def,
      TauCeti.incSort_eq_self_of_monotone (fun _ _ _ ↦ le_rfl)]
    simp
  · rw [← hsum, clusterGini_apply, clusterEquityUtility_apply]
    exact mul_one_sub_discreteGini_eq_giniEquityUtility (hsum.symm ▸ heff)

/-- **Uniqueness of `GiniC` big-$M$ linearization**: under `IsGiniCScenarioBinaryRanked Os` and
`IsGiniCScenarioLinearized Xs s B Os Zs`, `Zs` equals the ascending sort of cluster coverages. -/
theorem IsGiniCScenarioLinearized.eq_incSort_clusterCoverage
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {k : ℕ} {B : Fin k → Finset A} {Os : Fin k → Fin k → ℝ} {Zs : Fin k → ℝ}
    (hO : IsGiniCScenarioBinaryRanked Os)
    (hZ : prob.IsGiniCScenarioLinearized Xs s B Os Zs) :
    Zs = TauCeti.incSort (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) := by
  have hO' := isGiniCScenarioBinaryRanked_to_isBinaryRankMatrix hO
  have hZ' := isGiniCScenarioLinearized_to_isBigMSorted hZ
  let τ : Equiv.Perm (Fin k) :=
    ⟨fun j ↦ (rankEquivOfBinaryMatrix hO' j).1,
     fun w ↦ (rankEquivOfBinaryMatrix hO').symm ⟨w, Finset.mem_univ w⟩,
     fun j ↦ by simp, fun w ↦ by simp⟩
  exact (hZ'.eq_incSort_rankEquiv hO').trans
    (TauCeti.incSort_comp_perm (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) τ)

/-- Under `IsGiniCScenarioBinaryRanked Os` and `IsGiniCScenarioLinearized`, the linearized
scenario objective `giniLinearScenarioObj Zs` equals `prob.clusterEquityUtility Xs s B`. -/
theorem IsGiniCScenarioLinearized.giniLinearScenarioObj_eq_clusterEquityUtility
    {prob : ReliefProblem N A L R S} {Xs : R → A → N → ℝ} {s : S}
    {k : ℕ} {B : Fin k → Finset A} {Os : Fin k → Fin k → ℝ} {Zs : Fin k → ℝ}
    (hO : IsGiniCScenarioBinaryRanked Os)
    (hZ : prob.IsGiniCScenarioLinearized Xs s B Os Zs) :
    giniLinearScenarioObj Zs = prob.clusterEquityUtility Xs s B := by
  rw [hZ.eq_incSort_clusterCoverage hO, giniLinearScenarioObj_apply,
    clusterEquityUtility_apply, giniEquityUtility_def]

/-- Under `IsGiniCScenarioBinaryRanked Os` and `IsGiniCScenarioLinearized` for a valid
clustering and feasible allocation of a well-posed instance, `giniLinearScenarioObj Zs` equals
$U_s (1 - G^{\mathrm{C}}_s)$. -/
theorem IsGiniCScenarioLinearized.giniLinearScenarioObj_eq_effectiveness_mul_one_sub_clusterGini
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
    {k : ℕ} {B : Fin k → Finset A}
    (hclust : prob.IsValidScenarioClustering s B)
    {Os : Fin k → Fin k → ℝ} {Zs : Fin k → ℝ}
    (hO : IsGiniCScenarioBinaryRanked Os)
    (hZ : prob.IsGiniCScenarioLinearized Xs s B Os Zs) :
    giniLinearScenarioObj Zs =
      prob.effectiveness Xs s * (1 - prob.clusterGini Xs s B) := by
  rw [hZ.giniLinearScenarioObj_eq_clusterEquityUtility hO,
    effectiveness_mul_one_sub_clusterGini hwell hfeas hclust]

/-- **Existence of `GiniC` big-$M$ linearization**: for any feasible scenario allocation `Xs`
of a well-posed instance, there exists a binary permutation matrix `Os` realizing the ascending
sort of cluster coverages in `IsGiniCScenarioLinearized`. -/
theorem exists_isGiniCScenarioBinaryRanked_isGiniCScenarioLinearized
    [Fintype S] {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
    (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
    {k : ℕ} (B : Fin k → Finset A) :
    ∃ Os : Fin k → Fin k → ℝ,
      IsGiniCScenarioBinaryRanked Os ∧
        prob.IsGiniCScenarioLinearized Xs s B Os
          (TauCeti.incSort (fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s)) := by
  let eUniv : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
    ⟨fun w ↦ ⟨w, Finset.mem_univ w⟩, fun w ↦ w.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨Os, hO, hZ⟩ := exists_isBinaryRankMatrix_isBigMSorted
    (S := (Finset.univ : Finset (Fin k))) (M := 1)
    (c := fun w : Fin k ↦ prob.clusterCoverage Xs (B w) s) eUniv
    fun w _ ↦ ⟨clusterCoverage_nonneg hwell hfeas (B w), clusterCoverage_le_one hwell hfeas (B w)⟩
  exact ⟨Os, isBinaryRankMatrix_to_isGiniCScenarioBinaryRanked hO,
    isBigMSorted_to_isGiniCScenarioLinearized hZ⟩

end ClusterDefs

private lemma validScenarioClustering_singleton
    {prob : ReliefProblem N A L R S}
    {k : S → ℕ} (e : ∀ s : S, Fin (k s) ≃ prob.activeAreas s)
    {B : ∀ s : S, Fin (k s) → Finset A}
    (hB : ∀ s w, B s w = {(e s w).1}) (s : S) :
    prob.IsValidScenarioClustering s (B s) := by
  classical
  rw [isValidScenarioClustering_iff]
  refine ⟨⟨?_, fun w₁ _ w₂ _ hne ↦ ?_⟩, fun w ↦ by rw [hB s w]; exact Finset.singleton_nonempty _⟩
  · ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hB s, Finset.mem_singleton]
    refine ⟨?_, fun ha ↦ ⟨(e s).symm ⟨a, ha⟩, ?_⟩⟩
    · rintro ⟨w, rfl⟩
      exact (e s w).2
    · exact (congrArg Subtype.val ((e s).apply_symm_apply ⟨a, ha⟩)).symm
  · dsimp only [Function.onFun]
    rw [hB s w₁, hB s w₂, Finset.disjoint_singleton]
    exact fun h ↦ hne ((e s).injective (Subtype.ext h))

/-- **Singleton-cluster equivalence (`Gini` to `GiniC`, Sec. 3.2)**: when `A_s = A` and
`k_s = |A|` for every scenario `s`, partitioning `A` into singleton clusters `B s w = {(e s w).1}`
maps every `IsGiniDECFeasible` solution `(d, X, O, Z)` to an `IsGiniCFeasible` solution with
identical expected objective `prob.giniCObjective Z_C = prob.giniDECObjective Z`. -/
theorem giniDECFeasible_to_giniCFeasible_singleton
    [Fintype L] [Fintype N] [Fintype S]
    {prob : ReliefProblem N A L R S}
    (hactive : ∀ s : S, prob.activeAreas s = Finset.univ)
    {k : S → ℕ} (hk : ∀ s : S, k s = Fintype.card A)
    (e : ∀ s : S, Fin (k s) ≃ prob.activeAreas s)
    {B : ∀ s : S, Fin (k s) → Finset A}
    (hB : ∀ s w, B s w = {(e s w).1})
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    {O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ}
    {Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ}
    (hDEC : prob.IsGiniDECFeasible d X O Z) :
    ∃ (O_C : ∀ s : S, Fin (k s) → Fin (k s) → ℝ) (Z_C : ∀ s : S, Fin (k s) → ℝ),
      prob.IsGiniCFeasible B d X O_C Z_C ∧ prob.giniCObjective Z_C = prob.giniDECObjective Z := by
  have hcard : ∀ s : S, k s = (prob.activeAreas s).card := fun s ↦ by
    rw [hk s, hactive s, Finset.card_univ]
  let O_C : ∀ s : S, Fin (k s) → Fin (k s) → ℝ :=
    fun s w j ↦ O s (e s w).1 (finCongr (hcard s) j)
  let Z_C : ∀ s : S, Fin (k s) → ℝ :=
    fun s j ↦ Z s (finCongr (hcard s) j)
  obtain ⟨hd, hX, hO, hZ⟩ := hDEC
  have hcov : ∀ s w,
      prob.clusterCoverage (fun r a n ↦ X r a n s) (B s w) s =
        prob.areaCoverage (fun r a n ↦ X r a n s) (e s w).1 s := fun s w ↦ by
    rw [clusterCoverage_apply, hB s w, Finset.sum_singleton]
  refine ⟨O_C, Z_C, ⟨hd, hX, validScenarioClustering_singleton e hB, fun s ↦ ?_,
    fun s ↦ ?_⟩, ?_⟩
  · rw [isGiniCScenarioBinaryRanked_iff]
    refine ⟨fun w ↦ ?_, fun j ↦ ?_, fun w j ↦ (hO s).2.2 (e s w).1 (e s w).2 _⟩
    · dsimp only [O_C]
      rw [Fintype.sum_equiv (finCongr (hcard s))
        (fun j ↦ O s (e s w).1 (finCongr (hcard s) j))
        (fun j' ↦ O s (e s w).1 j') (fun _ ↦ rfl)]
      exact (hO s).1 (e s w).1 (e s w).2
    · dsimp only [O_C]
      rw [Fintype.sum_equiv (e s)
        (fun w ↦ O s (e s w).1 (finCongr (hcard s) j))
        (fun a : prob.activeAreas s ↦ O s a.1 (finCongr (hcard s) j)) (fun _ ↦ rfl),
        Finset.sum_coe_sort (prob.activeAreas s) (fun a ↦ O s a (finCongr (hcard s) j))]
      exact (hO s).2.1 _
  · rw [isGiniCScenarioLinearized_iff]
    refine ⟨fun w j ↦ ?_, fun w j ↦ ?_, fun i j hij ↦ (hZ s).2.2.1 hij,
      fun j ↦ (hZ s).2.2.2 _⟩
    · dsimp only [O_C, Z_C]; rw [hcov s w]; exact (hZ s).1 (e s w).1 (e s w).2 _
    · dsimp only [O_C, Z_C]; rw [hcov s w]; exact (hZ s).2.1 (e s w).1 (e s w).2 _
  · rw [giniCObjective_apply, giniDECObjective_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [giniLinearScenarioObj_apply, giniLinearScenarioObj_apply, congrArg Nat.cast (hcard s)]
    congr 1
    exact Fintype.sum_equiv (finCongr (hcard s))
      (fun j ↦ (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j.val : ℝ)) * Z_C s j)
      (fun j' ↦ (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j'.val : ℝ)) * Z s j')
      fun _ ↦ rfl

/-- **Singleton-cluster equivalence (`GiniC` to `Gini`, Sec. 3.2)**: under singleton clusters
`B s w = {(e s w).1}` with `A_s = A` and `k_s = |A|`, every `IsGiniCFeasible` solution maps back
to an `IsGiniDECFeasible` solution with identical expected objective
`prob.giniDECObjective Z = prob.giniCObjective Z_C`. -/
theorem giniCFeasible_to_giniDECFeasible_singleton
    [Fintype L] [Fintype N] [Fintype S]
    {prob : ReliefProblem N A L R S}
    (hactive : ∀ s : S, prob.activeAreas s = Finset.univ)
    {k : S → ℕ} (hk : ∀ s : S, k s = Fintype.card A)
    (e : ∀ s : S, Fin (k s) ≃ prob.activeAreas s)
    {B : ∀ s : S, Fin (k s) → Finset A}
    (hB : ∀ s w, B s w = {(e s w).1})
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    {O_C : ∀ s : S, Fin (k s) → Fin (k s) → ℝ}
    {Z_C : ∀ s : S, Fin (k s) → ℝ}
    (hC : prob.IsGiniCFeasible B d X O_C Z_C) :
    ∃ (O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ)
      (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ),
      prob.IsGiniDECFeasible d X O Z ∧ prob.giniDECObjective Z = prob.giniCObjective Z_C := by
  classical
  have hcard : ∀ s : S, (prob.activeAreas s).card = k s := fun s ↦ by
    rw [hactive s, Finset.card_univ, hk s]
  let O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ :=
    fun s a j ↦ if ha : a ∈ prob.activeAreas s then
      O_C s ((e s).symm ⟨a, ha⟩) (finCongr (hcard s) j) else 0
  let Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ :=
    fun s j ↦ Z_C s (finCongr (hcard s) j)
  obtain ⟨hd, hX, _, hOC, hZC⟩ := hC
  have hcov : ∀ s (a : prob.activeAreas s),
      prob.areaCoverage (fun r a n ↦ X r a n s) a.1 s =
        prob.clusterCoverage (fun r a n ↦ X r a n s) (B s ((e s).symm a)) s := fun s a ↦ by
    rw [clusterCoverage_apply, hB s _, Finset.sum_singleton]
    exact congrArg (fun b : prob.activeAreas s ↦
      prob.areaCoverage (fun r a n ↦ X r a n s) b.1 s) ((e s).apply_symm_apply a).symm
  refine ⟨O, Z, ⟨hd, hX, fun s ↦ ?_, fun s ↦ ?_⟩, ?_⟩
  · rw [isScenarioBinaryRanked_iff]
    refine ⟨fun a ha ↦ ?_, fun j ↦ ?_, fun a ha j ↦ ?_⟩
    · simp only [O, ha, ↓reduceDIte]
      rw [Fintype.sum_equiv (finCongr (hcard s))
        (fun j ↦ O_C s ((e s).symm ⟨a, ha⟩) (finCongr (hcard s) j))
        (fun j' ↦ O_C s ((e s).symm ⟨a, ha⟩) j') (fun _ ↦ rfl)]
      exact (hOC s).1 _
    · have hcol : ∑ a ∈ prob.activeAreas s, O s a j =
          ∑ a : prob.activeAreas s, O_C s ((e s).symm a) (finCongr (hcard s) j) := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [O, a.2, ↓reduceDIte]
      rw [hcol, Fintype.sum_equiv (e s).symm
        (fun a : prob.activeAreas s ↦ O_C s ((e s).symm a) (finCongr (hcard s) j))
        (fun w ↦ O_C s w (finCongr (hcard s) j)) (fun _ ↦ rfl)]
      exact (hOC s).2.1 _
    · simp only [O, ha, ↓reduceDIte]; exact (hOC s).2.2 _ _
  · rw [isGiniScenarioLinearized_iff]
    refine ⟨fun a ha j ↦ ?_, fun a ha j ↦ ?_, fun i j hij ↦ (hZC s).2.2.1 hij,
      fun j ↦ (hZC s).2.2.2 _⟩
    · simp only [O, Z, ha, ↓reduceDIte]; rw [hcov s ⟨a, ha⟩]; exact (hZC s).1 _ _
    · simp only [O, Z, ha, ↓reduceDIte]; rw [hcov s ⟨a, ha⟩]; exact (hZC s).2.1 _ _
  · rw [giniDECObjective_apply, giniCObjective_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [giniLinearScenarioObj_apply, giniLinearScenarioObj_apply, congrArg Nat.cast (hcard s)]
    congr 1
    exact Fintype.sum_equiv (finCongr (hcard s))
      (fun j ↦ (2 * ((k s : ℝ)) - 1 - 2 * (j.val : ℝ)) * Z s j)
      (fun j' ↦ (2 * ((k s : ℝ)) - 1 - 2 * (j'.val : ℝ)) * Z_C s j')
      fun _ ↦ rfl

/-- **Cluster count bound**: in any valid scenario clustering `B : Fin k → Finset A`, the number
of clusters satisfies `k ≤ (prob.activeAreas s).card`. -/
theorem IsValidScenarioClustering.card_le
    {prob : ReliefProblem N A L R S} {s : S} {k : ℕ} {B : Fin k → Finset A}
    (hclust : prob.IsValidScenarioClustering s B) :
    k ≤ (prob.activeAreas s).card := by
  let f : Fin k → A := fun w ↦ (hclust.nonempty w).choose
  have hf_mem : ∀ w ∈ (Finset.univ : Finset (Fin k)), f w ∈ prob.activeAreas s := fun w _ ↦
    hclust.subset w (hclust.nonempty w).choose_spec
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin k)) := fun w₁ _ w₂ _ h ↦ by
    by_contra hne
    have hmem2 : f w₁ ∈ B w₂ := h ▸ (hclust.nonempty w₂).choose_spec
    exact Finset.disjoint_left.mp (hclust.disjoint hne)
      (hclust.nonempty w₁).choose_spec hmem2
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := prob.activeAreas s)
    (f := f) hf_mem hf_inj

/-- **Factorial search-space reduction (weak bound)**: any valid scenario clustering
`B : Fin k → Finset A` explores `k! ≤ |A_s|!` cluster rankings. -/
theorem IsValidScenarioClustering.factorial_le
    {prob : ReliefProblem N A L R S} {s : S} {k : ℕ} {B : Fin k → Finset A}
    (hclust : prob.IsValidScenarioClustering s B) :
    k.factorial ≤ (prob.activeAreas s).card.factorial :=
  Nat.factorial_le hclust.card_le

/-- **Factorial search-space reduction (strict bound)**: whenever `k < |A_s|` and `2 ≤ |A_s|`,
a valid scenario clustering `B : Fin k → Finset A` strictly reduces the ranking search space
`k! < |A_s|!`. -/
theorem IsValidScenarioClustering.factorial_lt
    {prob : ReliefProblem N A L R S} {s : S} {k : ℕ} {B : Fin k → Finset A}
    (_hclust : prob.IsValidScenarioClustering s B)
    (hk_lt : k < (prob.activeAreas s).card)
    (hm2 : 2 ≤ (prob.activeAreas s).card) :
    k.factorial < (prob.activeAreas s).card.factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hm_pos : 0 < (prob.activeAreas s).card := by omega
    have hmul : 2 * 1 ≤ (prob.activeAreas s).card * ((prob.activeAreas s).card - 1).factorial :=
      Nat.mul_le_mul hm2 (Nat.factorial_pos _)
    rw [Nat.factorial_zero, ← Nat.mul_factorial_pred hm_pos.ne']
    omega
  · have hk1_le : k + 1 ≤ (prob.activeAreas s).card := hk_lt
    have hk_pos : 0 < k.factorial := Nat.factorial_pos k
    have hstep : k.factorial < (k + 1).factorial := by
      rw [Nat.factorial_succ]
      nlinarith
    exact lt_of_lt_of_le hstep (Nat.factorial_le hk1_le)

end ReliefProblem

end ClusterLorenzGiniC

/-! ### Section 4.2: Benchmark Comparisons (`SP` and `GMD`) -/

section BenchmarksSPAndGMD

namespace ReliefProblem

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]

/-- **`SP` dominates `Gini` in expected objective**: for any well-posed instance and feasible
`Gini` DEC solution `(d, X, O, Z)`, `prob.giniDECObjective Z ≤ prob.spObjective X`. -/
theorem giniDECObjective_le_spObjective
    [Fintype L] [Fintype S]
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    {O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ}
    {Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ}
    (hDEC : prob.IsGiniDECFeasible d X O Z) :
    prob.giniDECObjective Z ≤ prob.spObjective X := by
  obtain ⟨_, _, hO, hZ⟩ := hDEC
  rw [giniDECObjective_apply, spObjective_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hZ_eq : Z s = sortedOnFinset (prob.activeAreas s)
      (fun a ↦ prob.areaCoverage (fun r a n ↦ X r a n s) a s) :=
    zs_eq_sortedOnFinset_of_linearized (hO s) (hZ s)
  have hscen : giniLinearScenarioObj (Z s) ≤
      prob.effectiveness (fun r a n ↦ X r a n s) s := by
    rw [hZ_eq, giniLinearScenarioObj_apply, sortedOnFinset_def, ← giniEquityUtility_def,
      effectiveness_eq_sum_activeAreas_areaCoverage hwell]
    refine (giniEquityUtility_le_sum _).trans_eq ?_
    rw [← Finset.sum_attach (prob.activeAreas s)
      (fun a ↦ prob.areaCoverage (fun r a n ↦ X r a n s) a s)]
    exact Fintype.sum_equiv (prob.activeAreas s).equivFin.symm _ _ fun _ ↦ rfl
  exact mul_le_mul_of_nonneg_left hscen (hwell.prob_nonneg s)

/-- Minimal auxiliary variable values $t^*_{aa's} = |\rho_{a's} \mathrm{areaCoverage}_{as} -
\rho_{as} \mathrm{areaCoverage}_{a's}|$ attaining equality in the linearized `GMD` constraints. -/
noncomputable def gmdMinimalAux (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (a a' : A) (s : S) : ℝ :=
  |prob.equityUnitShare a' s * prob.areaCoverage (fun r a n ↦ X r a n s) a s -
    prob.equityUnitShare a s * prob.areaCoverage (fun r a n ↦ X r a n s) a' s|

/-- Definitional unfolding lemma for `gmdMinimalAux`. -/
lemma gmdMinimalAux_def (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (a a' : A) (s : S) :
    prob.gmdMinimalAux X a a' s =
      |prob.equityUnitShare a' s * prob.areaCoverage (fun r a n ↦ X r a n s) a s -
        prob.equityUnitShare a s * prob.areaCoverage (fun r a n ↦ X r a n s) a' s| := by
  rw [gmdMinimalAux]

/-- Pointwise evaluation lemma for `gmdMinimalAux`. -/
@[simp, grind =]
lemma gmdMinimalAux_apply (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (a a' : A) (s : S) :
    prob.gmdMinimalAux X a a' s =
      |prob.equityUnitShare a' s * prob.areaCoverage (fun r a n ↦ X r a n s) a s -
        prob.equityUnitShare a s * prob.areaCoverage (fun r a n ↦ X r a n s) a' s| := by
  rw [gmdMinimalAux]

/-- Any first-stage feasible `d` and second-stage feasible `X` extend to a feasible `GMD`
solution `(d, X, prob.gmdMinimalAux X)`. -/
theorem isGMDAuxFeasible_gmdMinimalAux
    [Fintype L]
    {prob : ReliefProblem N A L R S}
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    (hd : prob.IsFirstStageFeasible d) (hX : prob.IsSecondStageFeasible d X) :
    prob.IsGMDAuxFeasible d X (prob.gmdMinimalAux X) := by
  rw [isGMDAuxFeasible_iff]
  refine ⟨hd, hX, fun s ↦ ?_⟩
  rw [isGMDAuxScenarioFeasible_iff_abs_le]
  intro a a'
  exact le_rfl

/-- For any `GMD`-feasible auxiliary variables `t`, `prob.gmdMinimalAux X` achieves at least
as large a `GMD` objective value (`prob.gmdLinearObjective X t ≤
prob.gmdLinearObjective X (prob.gmdMinimalAux X)`). -/
theorem gmdLinearObjective_le_gmdMinimalAux [LinearOrder A]
    [Fintype L] [Fintype S]
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ} {t : A → A → S → ℝ}
    (hGMD : prob.IsGMDAuxFeasible d X t) :
    prob.gmdLinearObjective X t ≤ prob.gmdLinearObjective X (prob.gmdMinimalAux X) := by
  classical
  rw [isGMDAuxFeasible_iff] at hGMD
  rw [gmdLinearObjective_apply, gmdLinearObjective_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hs := (prob.isGMDAuxScenarioFeasible_iff_abs_le _ _ _).mp (hGMD.2.2 s)
  have hsum_le :
      ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), prob.gmdMinimalAux X a a' s ≤
        ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), t a a' s :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦ hs a a'
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsum_le _) (hwell.prob_nonneg s)

/-- Exact equivalence between the linearized `GMD` objective at `prob.gmdMinimalAux X` and the
expected repaired Mandell (1991) effectiveness-equity objective $\sum_s \pi_s U_s (1 - G_s)$. -/
theorem gmdLinearObjective_gmdMinimalAux_eq [LinearOrder A]
    [Fintype S]
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    (hX : prob.IsSecondStageFeasible d X) :
    prob.gmdLinearObjective X (prob.gmdMinimalAux X) =
      ∑ s, prob.prob s * (prob.effectiveness (fun r a n ↦ X r a n s) s *
        (1 - prob.mandellGiniRepaired (fun r a n ↦ X r a n s) s)) := by
  classical
  rw [gmdLinearObjective_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  by_cases heff : prob.effectiveness (fun r a n ↦ X r a n s) s = 0
  · have hcov0 : ∀ a : A, prob.areaCoverage (fun r a n ↦ X r a n s) a s = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
        areaCoverage_nonneg hwell (hX s) a').mp
        ((effectiveness_eq_sum_areaCoverage prob (fun r a n ↦ X r a n s) s).symm.trans heff)
        a (Finset.mem_univ a)
    have haux0 :
        ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), prob.gmdMinimalAux X a a' s = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ by
        rw [gmdMinimalAux_apply, hcov0 a, hcov0 a']
        simp
    rw [heff, haux0, sub_zero, zero_mul]
  · rw [mandellGiniRepaired_apply]
    simp only [gmdMinimalAux_apply]
    field_simp [heff]

/-- **Reduction of Mandell's `GMD` to the Lorenz-curve discrete Gini under uniform shares**:
when `A_s = A` and every area has uniform equity unit share $\rho_{as} = 1 / |A|$, the repaired
Mandell Gini coefficient equals `prob.scenarioGini Xs s`. -/
theorem mandellGiniRepaired_eq_scenarioGini_of_uniform_shares [LinearOrder A]
    [Fintype S]
    {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
    (Xs : R → A → N → ℝ) (s : S)
    (hactive : prob.activeAreas s = Finset.univ)
    (hunif : ∀ a : A, prob.equityUnitShare a s = 1 / (Fintype.card A : ℝ)) :
    prob.mandellGiniRepaired Xs s = prob.scenarioGini Xs s := by
  classical
  by_cases heff : prob.effectiveness Xs s = 0
  · rw [mandellGiniRepaired_apply, scenarioGini_apply, heff, div_zero, zero_mul,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · let m : ℕ := Fintype.card A
    have hcard : (prob.activeAreas s).card = m := by rw [hactive, Finset.card_univ]
    have hm_pos : 0 < m := hcard ▸ activeAreas_card_pos hwell s
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    let e : Fin m ≃ A := (Fintype.equivFin A).symm
    let x : Fin m → ℝ := fun i ↦ prob.areaCoverage Xs (e i) s
    have hx_sum : ∑ i : Fin m, x i = prob.effectiveness Xs s := by
      rw [Fintype.sum_equiv e x (fun a ↦ prob.areaCoverage Xs a s) (fun _ ↦ rfl),
        ← effectiveness_eq_sum_areaCoverage]
    let x' : Fin (prob.activeAreas s).card → ℝ := fun i ↦ x (finCongr hcard i)
    have hx'_sum : ∑ i : Fin (prob.activeAreas s).card, x' i = prob.effectiveness Xs s := by
      rw [Fintype.sum_equiv (finCongr hcard) x' x (fun _ ↦ rfl), hx_sum]
    let σ : Equiv.Perm (Fin (prob.activeAreas s).card) :=
      (prob.activeAreas s).equivFin.symm.trans
        ((Equiv.subtypeUnivEquiv (fun a ↦ hactive ▸ Finset.mem_univ a)).trans
          (e.symm.trans (finCongr hcard).symm))
    have hmem_e : ∀ a : A, a ∈ prob.activeAreas s := fun a ↦ by
      rw [hactive]; exact Finset.mem_univ a
    have hsort : prob.sortedAreaCoverage Xs s = TauCeti.incSort x' := by
      have harg : (fun i : Fin (prob.activeAreas s).card ↦
          prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s) = x' ∘ σ := by
        ext i
        have hsub : ((prob.activeAreas s).equivFin.symm i) =
            ⟨e (finCongr hcard (σ i)), hmem_e _⟩ := by
          apply Subtype.ext
          dsimp only [σ, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        dsimp only [Function.comp_apply, x', x]
        exact congrArg (fun b : prob.activeAreas s ↦ prob.areaCoverage Xs b.1 s) hsub
      rw [sortedAreaCoverage_def, harg, TauCeti.incSort_comp_perm]
    have hscen_eq : prob.scenarioGini Xs s = discreteGini x' := by
      rw [scenarioGini_apply, discreteGini_def, hx'_sum,
        ite_eq_right_iff.mpr (fun h ↦ absurd h heff),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heff),
        scenarioEquityUtility_apply, giniEquityUtility_def, hsort]
    have hdouble :
        ∑ a : A, ∑ a' : A, |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| =
          2 * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
            |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| := by
      have hsplit : ∀ a a' : A,
          |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| =
            (if a < a' then |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| else 0) +
            (if a' < a then |prob.areaCoverage Xs a' s - prob.areaCoverage Xs a s| else 0) := by
        intro a a'
        rcases lt_trichotomy a a' with hlt | rfl | hgt
        · simp [hlt, not_lt_of_gt hlt]
        · simp
        · simp [hgt, not_lt_of_gt hgt, abs_sub_comm]
      have hsum_split :
          ∑ a : A, ∑ a' : A, |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| =
            (∑ a : A, ∑ a' : A,
              if a < a' then |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| else 0) +
            (∑ a : A, ∑ a' : A,
              if a' < a then |prob.areaCoverage Xs a' s - prob.areaCoverage Xs a s| else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a' _ ↦ hsplit a a'
      have hswap :
          (∑ a : A, ∑ a' : A,
              if a' < a then |prob.areaCoverage Xs a' s - prob.areaCoverage Xs a s| else 0) =
            ∑ a : A, ∑ a' : A,
              if a < a' then |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| else 0 :=
        Finset.sum_comm
      rw [hsum_split, hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_filter]
    have hpair_x' :
        ∑ i : Fin (prob.activeAreas s).card, ∑ j : Fin (prob.activeAreas s).card, |x' i - x' j| =
          ∑ a : A, ∑ a' : A, |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s| := by
      rw [Fintype.sum_equiv (finCongr hcard)
        (fun i : Fin (prob.activeAreas s).card ↦
          ∑ j : Fin (prob.activeAreas s).card, |x' i - x' j|)
        (fun i : Fin m ↦ ∑ j : Fin m, |x i - x j|)
        (fun i : Fin (prob.activeAreas s).card ↦ Fintype.sum_equiv (finCongr hcard)
          (fun j : Fin (prob.activeAreas s).card ↦ |x' i - x' j|)
          (fun j : Fin m ↦ |x (finCongr hcard i) - x j|) (fun _ ↦ rfl))]
      rw [Fintype.sum_equiv e
        (fun i : Fin m ↦ ∑ j : Fin m, |x i - x j|)
        (fun a : A ↦ ∑ a' : A, |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s|)
        (fun i : Fin m ↦ Fintype.sum_equiv e
          (fun j : Fin m ↦ |x i - x j|)
          (fun a' : A ↦ |x i - prob.areaCoverage Xs a' s|)
          (fun _ ↦ rfl))]
    have hmandell :
        prob.mandellGiniRepaired Xs s =
          (1 / prob.effectiveness Xs s) * ((1 / (m : ℝ)) *
            ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
              |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s|) := by
      rw [mandellGiniRepaired_apply]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [hunif a', hunif a, ← mul_sub, abs_mul,
        abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg m))]
    rw [hmandell, hscen_eq, discreteGini_eq_mean_diff (activeAreas_card_pos hwell s)
      (hx'_sum.symm ▸ heff), hx'_sum, hpair_x', hdouble, congrArg Nat.cast hcard]
    generalize (∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
      |prob.areaCoverage Xs a s - prob.areaCoverage Xs a' s|) = S_abs
    generalize prob.effectiveness Xs s = U at heff ⊢
    field_simp [hm_ne, heff]

end ReliefProblem

end BenchmarksSPAndGMD

end Papers.arxiv_2106_12686
