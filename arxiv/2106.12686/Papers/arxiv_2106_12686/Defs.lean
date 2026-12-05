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

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Statistics.Clustering.KMeans

/-!
# Revisiting Gini for Equitable Humanitarian Logistics: Core Definitions (`arXiv:2106.12686`)

Core problem instances, decision variables, two-stage constraints, coverage and discrete Gini
metrics, linearized MILP/LP models, upper-bounding Lorenz valid inequalities, cluster-based
Lorenz models (`GiniC`), and benchmarks (`SP`, `GMD`) for Douglas Alem, Aakil M. Caunhye, and
Alfredo Moreno, *Revisiting Gini for equitable humanitarian logistics* (`arXiv:2106.12686`,
`main.tex`), in `namespace Papers.arxiv_2106_12686`.

## Main declarations

- **Two-stage**: `ReliefProblem`, `FirstStageDecision`, `ReliefProblem.totalScenarioDemand`,
  `ReliefProblem.IsWellPosed`, `ReliefProblem.IsFirstStageFeasible`,
  `ReliefProblem.IsFirstStageLPFeasible`, `ReliefProblem.IsScenarioAllocationFeasible`,
  `ReliefProblem.IsSecondStageFeasible`, `ReliefProblem.scenarioEquityObj`,
  `ReliefProblem.recourseValue`, `ReliefProblem.twoStageObjective`.
- **Coverage & Gini**: `ReliefProblem.demandFraction`, `ReliefProblem.areaCoverage`,
  `ReliefProblem.effectiveness`, `ReliefProblem.activeAreas`, `ReliefProblem.equityUnitShare`,
  `ReliefProblem.sortedAreaCoverage`, `ReliefProblem.scenarioEquityUtility`,
  `ReliefProblem.scenarioGini`, `demandFraction_nonneg`, `sum_demandFraction_eq_one`,
  `equityUnitShare_eq_sum_demandFraction`, `equityUnitShare_nonneg`, `sum_equityUnitShare_eq_one`,
  `equityUnitShare_pos_iff_mem_activeAreas`, `activeAreas_nonempty`, `activeAreas_card_pos`,
  `effectiveness_eq_sum_areaCoverage`, `areaCoverage_eq_zero_of_not_mem_activeAreas`,
  `effectiveness_eq_sum_activeAreas_areaCoverage`, `areaCoverage_nonneg`,
  `areaCoverage_le_equityUnitShare`, `areaCoverage_le_one`, `effectiveness_nonneg`,
  `effectiveness_le_one`, `effectiveness_mul_one_sub_scenarioGini`.
- **Models & `\eqref{valI}`**: `percentileValue`, `giniLinearScenarioObj`,
  `ReliefProblem.IsScenarioBinaryRanked`, `ReliefProblem.IsScenarioLPRanked`,
  `ReliefProblem.IsLiteralNonlinearRanked`, `ReliefProblem.IsSummedNonlinearRanked`,
  `ReliefProblem.IsGiniScenarioLinearized`, `ReliefProblem.giniDECObjective`,
  `ReliefProblem.IsGiniDECFeasible`, `ReliefProblem.IsGiniLPFeasible`,
  `ReliefProblem.IsScenarioValIBounds`, `ReliefProblem.IsScenarioValISatisfied`,
  `ReliefProblem.IsValidScenarioClustering`, `ReliefProblem.clusterCoverage`,
  `ReliefProblem.clusterCoverage_nonneg`, `ReliefProblem.clusterCoverage_le_one`,
  `IsGiniCScenarioBinaryRanked`, `ReliefProblem.IsGiniCScenarioLinearized`,
  `ReliefProblem.IsGiniCFeasible`, `ReliefProblem.giniCObjective`, `ReliefProblem.spObjective`,
  `ReliefProblem.IsGMDAuxScenarioFeasible`, `ReliefProblem.IsGMDAuxFeasible`,
  `ReliefProblem.gmdLinearObjective`, `ReliefProblem.mandellGiniPrinted`,
  `ReliefProblem.mandellGiniRepaired`.

## Source correspondence (`main.tex`)

Sec. 2 (``, ``–``): `ReliefProblem`,
`FirstStageDecision`, `totalScenarioDemand`, `IsWellPosed`, `IsFirstStageFeasible` (modeling
`\eqref{eq:prep2}` with $\theta^{\min}_n$ as displayed), `IsFirstStageLPFeasible`,
`IsScenarioAllocationFeasible`, `IsSecondStageFeasible`, `scenarioEquityObj`, `recourseValue`,
`twoStageObjective`. Sec. 3 (``, ``): `demandFraction`,
`areaCoverage`, `effectiveness`, `activeAreas`, `sortedAreaCoverage`, `scenarioEquityUtility`,
`scenarioGini`, `percentileValue`, `IsScenarioBinaryRanked`, `IsScenarioLPRanked`,
`IsLiteralNonlinearRanked`, `IsSummedNonlinearRanked`, `IsGiniScenarioLinearized` (dropping the
vacuous `a ∈ A_s` binder on monotone `Zs`), `giniLinearScenarioObj`, `giniDECObjective`,
`IsGiniDECFeasible`, `IsGiniLPFeasible`. Sec. 3.1 (``): `IsScenarioValIBounds`,
`IsScenarioValISatisfied`. Sec. 3.2 (`GiniC`): `IsValidScenarioClustering`, `clusterCoverage`,
`IsGiniCScenarioBinaryRanked`, `IsGiniCScenarioLinearized`, `IsGiniCFeasible`, `giniCObjective`.
Sec. 4.2 (``): `equityUnitShare`, `spObjective`,
`IsGMDAuxScenarioFeasible`, `IsGMDAuxFeasible`, `gmdLinearObjective`, `mandellGiniPrinted`,
`mandellGiniRepaired`.

## Formalization Notes (`arXiv:2106.12686`)

1. **Nonlinear ranking (Sec. 3)**: Printed $\sum_{r, n} u_{ras} X_{rans} O_{ajs} \le \sum_{r, n}
   u_{ras} X_{rans} O_{a, j + 1, s}$ omits $\sum_{a \in A_s}$ (`IsLiteralNonlinearRanked` vs.
   `IsSummedNonlinearRanked`).
2. **Mandell (1991) index (Sec. 4.2)**: Displayed formula prints $\rho_{a's}$ in both terms of
   $|\rho_{a's} \dots - \rho_{a's} \dots|$ (`mandellGiniPrinted` vs. `mandellGiniRepaired`).
-/

@[expose] public section

namespace Papers.arxiv_2106_12686

/-! ### Core Structures (`ReliefProblem`, `FirstStageDecision`) -/

/-- Parameters of a two-stage stochastic humanitarian location-allocation problem with RF
locations `N`, disaster-prone areas `A`, facility sizes `L`, aid types `R`, and scenarios `S`. -/
@[ext]
structure ReliefProblem (N A L R S : Type*) where
  /-- Storage capacity $\kappa^{\mathrm{resp}}_{\ell n}$ (volume) of RF size `ℓ` at `n`. -/
  κResp : L → N → ℝ
  /-- Fixed opening cost $c^{\mathrm{o}}_{\ell n}$ of establishing RF size `ℓ` at `n`. -/
  cOpen : L → N → ℝ
  /-- Storage volume $\rho_r$ required per unit of relief aid `r`. -/
  ρVol : R → ℝ
  /-- Unit prepositioning cost $c^{\mathrm{p}}_{rn}$ of relief aid `r` at location `n`. -/
  cPrep : R → N → ℝ
  /-- Minimum total prepositioning quantity $\theta^{\min}_n$ at an opened RF at `n`. -/
  θMin : N → ℝ
  /-- Maximum available prepositioning quantity $\theta^{\max}_r$ of relief aid `r`. -/
  θMax : R → ℝ
  /-- Unit trip shipping cost $c^{\mathrm{d}}_{an}$ from RF location `n` to area `a`. -/
  cShip : A → N → ℝ
  /-- Capacity $\kappa^{\mathrm{v}}$ (in volume) of a delivery vehicle. -/
  κVeh : ℝ
  /-- Pre-disaster financial budget $\eta$ for facility opening and prepositioning. -/
  ηPre : ℝ
  /-- Post-disaster financial budget $\eta'$ for relief aid distribution in each scenario. -/
  ηPost : ℝ
  /-- Victim demand $d_{ras}$ for relief aid `r` in area `a` under scenario `s`. -/
  demand : R → A → S → ℝ
  /-- Occurrence probability $\pi_s$ of scenario `s`. -/
  prob : S → ℝ

/-- First-stage (here-and-now) location and prepositioning decisions for RF sizes `L`, relief aid
types `R`, and candidate locations `N`. -/
@[ext]
structure FirstStageDecision (L R N : Type*) where
  /-- Location-size indicator $Y_{\ell n}$ in `{0, 1}` (or `[0, 1]` in LP relaxations). -/
  Y : L → N → ℝ
  /-- Quantity $P_{rn}$ of relief aid `r` prepositioned at location `n`. -/
  P : R → N → ℝ

/-! ### Scenario-Independent Utilities (`percentileValue`, `giniLinearScenarioObj`, `GiniC`) -/

section GiniModelsCommon
/-- Percentile value $p_{as} = (\sum_j (j + 1) O_{aj}) / m$ of entity `a` under assignment `O`. -/
noncomputable def percentileValue {A : Type*} {m : ℕ} (O : A → Fin m → ℝ) (a : A) : ℝ :=
  (∑ j : Fin m, ((j.val : ℝ) + 1) * O a j) / (m : ℝ)
lemma percentileValue_def {A : Type*} {m : ℕ} (O : A → Fin m → ℝ) :
    percentileValue O = fun a ↦ (∑ j : Fin m, ((j.val : ℝ) + 1) * O a j) / (m : ℝ) := rfl
@[simp, grind =] lemma percentileValue_apply {A : Type*} {m : ℕ} (O : A → Fin m → ℝ) (a : A) :
    percentileValue O a = (∑ j : Fin m, ((j.val : ℝ) + 1) * O a j) / (m : ℝ) := rfl

/-- Linearized scenario equity-effectiveness objective
$(1 / m) \sum_{j = 0}^{m - 1} (2 m - 1 - 2 j) Z_j$ over ranked coverages `Z : Fin m → ℝ`. -/
noncomputable def giniLinearScenarioObj {m : ℕ} (Z : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j
lemma giniLinearScenarioObj_def {m : ℕ} : giniLinearScenarioObj (m := m) =
    fun Z ↦ (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j := rfl
@[simp, grind =] lemma giniLinearScenarioObj_apply {m : ℕ} (Z : Fin m → ℝ) :
    giniLinearScenarioObj Z =
      (1 / (m : ℝ)) * ∑ j : Fin m, (2 * (m : ℝ) - 1 - 2 * (j.val : ℝ)) * Z j := rfl

/-- Binary permutation-matrix constraints on cluster-to-rank assignment variables `Os` in `GiniC`:
row sums `1`, column sums `1`, and binary values `{0, 1}`. -/
def IsGiniCScenarioBinaryRanked {k : ℕ} (Os : Fin k → Fin k → ℝ) : Prop :=
  (∀ w : Fin k, ∑ j : Fin k, Os w j = 1) ∧ (∀ j : Fin k, ∑ w : Fin k, Os w j = 1) ∧
    (∀ w j : Fin k, Os w j = 0 ∨ Os w j = 1)
lemma isGiniCScenarioBinaryRanked_def {k : ℕ} (Os : Fin k → Fin k → ℝ) :
    IsGiniCScenarioBinaryRanked Os = ((∀ w : Fin k, ∑ j : Fin k, Os w j = 1) ∧
      (∀ j : Fin k, ∑ w : Fin k, Os w j = 1) ∧ (∀ w j : Fin k, Os w j = 0 ∨ Os w j = 1)) := rfl
@[simp, grind =] lemma isGiniCScenarioBinaryRanked_iff {k : ℕ} (Os : Fin k → Fin k → ℝ) :
    IsGiniCScenarioBinaryRanked Os ↔ (∀ w : Fin k, ∑ j : Fin k, Os w j = 1) ∧
      (∀ j : Fin k, ∑ w : Fin k, Os w j = 1) ∧ (∀ w j : Fin k, Os w j = 0 ∨ Os w j = 1) :=
  Iff.rfl
end GiniModelsCommon

namespace ReliefProblem

/-! ### Section 2: First-Stage Feasibility -/

section FirstStage
variable {N A L R S : Type*} [Fintype L] [Fintype R] [Fintype N]
  (prob : ReliefProblem N A L R S) (d : FirstStageDecision L R N)

/-- Mixed-integer first-stage feasibility of `d` for `prob` (with the printed vacuous `R`
quantifier in the minimum-prepositioning constraint). -/
def IsFirstStageFeasible : Prop :=
  (∀ n, ∑ r, prob.ρVol r * d.P r n ≤ ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧
    (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧
    (R → ∀ n : N, prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧
    ((∑ r, ∑ n, prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, d.Y ℓ n = 0 ∨ d.Y ℓ n = 1) ∧ (∀ r n, 0 ≤ d.P r n)
lemma isFirstStageFeasible_def : prob.IsFirstStageFeasible d = ((∀ n, ∑ r, prob.ρVol r * d.P r n ≤
    ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧ (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧ (R → ∀ n : N,
    prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧ ((∑ r, ∑ n,
    prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, d.Y ℓ n = 0 ∨ d.Y ℓ n = 1) ∧ (∀ r n, 0 ≤ d.P r n)) := rfl
@[simp, grind =] lemma isFirstStageFeasible_iff : prob.IsFirstStageFeasible d ↔ (∀ n, ∑ r,
    prob.ρVol r * d.P r n ≤ ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧ (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧
    (R → ∀ n : N, prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧
    ((∑ r, ∑ n, prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, d.Y ℓ n = 0 ∨ d.Y ℓ n = 1) ∧ (∀ r n, 0 ≤ d.P r n) := Iff.rfl

/-- Linear-programming relaxation of first-stage feasibility (`0 ≤ d.Y ℓ n ≤ 1`). -/
def IsFirstStageLPFeasible : Prop :=
  (∀ n, ∑ r, prob.ρVol r * d.P r n ≤ ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧
    (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧
    (R → ∀ n : N, prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧
    ((∑ r, ∑ n, prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, 0 ≤ d.Y ℓ n ∧ d.Y ℓ n ≤ 1) ∧ (∀ r n, 0 ≤ d.P r n)
lemma isFirstStageLPFeasible_def : prob.IsFirstStageLPFeasible d = ((∀ n, ∑ r, prob.ρVol r * d.P r n
    ≤ ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧ (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧ (R → ∀ n : N,
    prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧ ((∑ r, ∑ n,
    prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, 0 ≤ d.Y ℓ n ∧ d.Y ℓ n ≤ 1) ∧ (∀ r n, 0 ≤ d.P r n)) := rfl
@[simp, grind =] lemma isFirstStageLPFeasible_iff : prob.IsFirstStageLPFeasible d ↔ (∀ n, ∑ r,
    prob.ρVol r * d.P r n ≤ ∑ ℓ, prob.κResp ℓ n * d.Y ℓ n) ∧ (∀ r, ∑ n, d.P r n ≤ prob.θMax r) ∧
    (R → ∀ n : N, prob.θMin n * (∑ ℓ, d.Y ℓ n) ≤ ∑ r', d.P r' n) ∧ (∀ n, ∑ ℓ, d.Y ℓ n ≤ 1) ∧
    ((∑ r, ∑ n, prob.cPrep r n * d.P r n) + (∑ ℓ, ∑ n, prob.cOpen ℓ n * d.Y ℓ n) ≤ prob.ηPre) ∧
    (∀ ℓ n, 0 ≤ d.Y ℓ n ∧ d.Y ℓ n ≤ 1) ∧ (∀ r n, 0 ≤ d.P r n) := Iff.rfl

/-- Every mixed-integer first-stage feasible decision satisfies the first-stage LP relaxation. -/
theorem IsFirstStageFeasible.isFirstStageLPFeasible {prob : ReliefProblem N A L R S}
    {d : FirstStageDecision L R N} (h : prob.IsFirstStageFeasible d) :
    prob.IsFirstStageLPFeasible d := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ℓ n ↦ ?_, h.2.2.2.2.2.2⟩
  rcases h.2.2.2.2.2.1 ℓ n with h | h <;> simp [h]
end FirstStage

/-! ### Demand Fractions, Active Areas, Equity Shares, and Ranking/Clustering -/

section DemandAndAreas

variable {N A L R S : Type*} [Fintype R] [Fintype A]

/-- Total victim demand $\sum_{r \in R} \sum_{a \in A} d_{ras}$ in scenario `s`. -/
def totalScenarioDemand (P : ReliefProblem N A L R S) (s : S) : ℝ := ∑ r, ∑ a, P.demand r a s
lemma totalScenarioDemand_def (P : ReliefProblem N A L R S) :
    P.totalScenarioDemand = fun s ↦ ∑ r, ∑ a, P.demand r a s := rfl
@[simp, grind =] lemma totalScenarioDemand_apply (P : ReliefProblem N A L R S) (s : S) :
    P.totalScenarioDemand s = ∑ r, ∑ a, P.demand r a s := rfl

section
variable (prob : ReliefProblem N A L R S)

/-- Fraction $u_{ras} = d_{ras} / \sum_{r', a'} d_{r'a's}$ (totalized to `0` at zero demand). -/
noncomputable def demandFraction (r : R) (a : A) (s : S) : ℝ :=
  prob.demand r a s / prob.totalScenarioDemand s
lemma demandFraction_def :
    prob.demandFraction = fun r a s ↦ prob.demand r a s / prob.totalScenarioDemand s := rfl
@[simp, grind =] lemma demandFraction_apply (r : R) (a : A) (s : S) :
    prob.demandFraction r a s = prob.demand r a s / prob.totalScenarioDemand s := rfl

/-- Active disaster-prone areas $A_s = \{a \in A : 0 < \sum_{r \in R} d_{ras}\}$ in `s`. -/
noncomputable def activeAreas (s : S) : Finset A := by
  classical exact Finset.univ.filter (fun a ↦ 0 < ∑ r, prob.demand r a s)
lemma activeAreas_def (s : S) : prob.activeAreas s =
    (by classical exact Finset.univ.filter (fun a ↦ 0 < ∑ r, prob.demand r a s)) := rfl
@[simp, grind =] lemma mem_activeAreas_iff (s : S) (a : A) :
    a ∈ prob.activeAreas s ↔ 0 < ∑ r, prob.demand r a s := by
  classical rw [activeAreas_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- Equity unit share $\rho_{as} = (\sum_r u_{ras}) / (\sum_{r', a'} u_{r'a's})$ of area `a`. -/
noncomputable def equityUnitShare (a : A) (s : S) : ℝ :=
  (∑ r, prob.demandFraction r a s) / (∑ r', ∑ a', prob.demandFraction r' a' s)
lemma equityUnitShare_def : prob.equityUnitShare =
    fun a s ↦ (∑ r, prob.demandFraction r a s) / (∑ r', ∑ a', prob.demandFraction r' a' s) := rfl
@[simp, grind =] lemma equityUnitShare_apply (a : A) (s : S) : prob.equityUnitShare a s =
    (∑ r, prob.demandFraction r a s) / (∑ r', ∑ a', prob.demandFraction r' a' s) := rfl

section
variable (s : S) (Os : A → Fin (prob.activeAreas s).card → ℝ)
/-- Binary permutation-matrix assignment constraints for active areas in scenario `s`. -/
def IsScenarioBinaryRanked : Prop :=
  (∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
    (∀ a ∈ prob.activeAreas s, ∀ j, Os a j = 0 ∨ Os a j = 1)
lemma isScenarioBinaryRanked_def : prob.IsScenarioBinaryRanked s Os =
    ((∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
      (∀ a ∈ prob.activeAreas s, ∀ j, Os a j = 0 ∨ Os a j = 1)) := rfl
@[simp, grind =] lemma isScenarioBinaryRanked_iff : prob.IsScenarioBinaryRanked s Os ↔
    (∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
      (∀ a ∈ prob.activeAreas s, ∀ j, Os a j = 0 ∨ Os a j = 1) := Iff.rfl

/-- Continuous doubly stochastic (`[0, 1]`) relaxation of `IsScenarioBinaryRanked`. -/
def IsScenarioLPRanked : Prop :=
  (∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
    (∀ a ∈ prob.activeAreas s, ∀ j, 0 ≤ Os a j ∧ Os a j ≤ 1)
lemma isScenarioLPRanked_def : prob.IsScenarioLPRanked s Os =
    ((∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
      (∀ a ∈ prob.activeAreas s, ∀ j, 0 ≤ Os a j ∧ Os a j ≤ 1)) := rfl
@[simp, grind =] lemma isScenarioLPRanked_iff : prob.IsScenarioLPRanked s Os ↔
    (∀ a ∈ prob.activeAreas s, ∑ j, Os a j = 1) ∧ (∀ j, ∑ a ∈ prob.activeAreas s, Os a j = 1) ∧
      (∀ a ∈ prob.activeAreas s, ∀ j, 0 ≤ Os a j ∧ Os a j ≤ 1) := Iff.rfl
end

/-- Valid scenario-`s` clustering `B : Fin k → Finset A` partitioning `prob.activeAreas s` into
pairwise disjoint nonempty clusters. -/
def IsValidScenarioClustering (s : S) {k : ℕ} (B : Fin k → Finset A) : Prop := by
  classical exact ProbabilityTheory.IsClusterPartition (prob.activeAreas s) Finset.univ B ∧
    ∀ w : Fin k, (B w).Nonempty
lemma isValidScenarioClustering_def (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.IsValidScenarioClustering s B = ((by classical
      exact ProbabilityTheory.IsClusterPartition (prob.activeAreas s) Finset.univ B) ∧
      ∀ w : Fin k, (B w).Nonempty) := rfl
@[simp, grind =] lemma isValidScenarioClustering_iff (s : S) {k : ℕ} (B : Fin k → Finset A) :
    prob.IsValidScenarioClustering s B ↔ ((by classical
      exact ProbabilityTheory.IsClusterPartition (prob.activeAreas s) Finset.univ B) ∧
      ∀ w : Fin k, (B w).Nonempty) := Iff.rfl
end

/-- Every binary ranking satisfies the doubly stochastic LP ranking constraints. -/
theorem IsScenarioBinaryRanked.isScenarioLPRanked {prob : ReliefProblem N A L R S} {s : S}
    {Os : A → Fin (prob.activeAreas s).card → ℝ} (h : prob.IsScenarioBinaryRanked s Os) :
    prob.IsScenarioLPRanked s Os := by
  refine ⟨h.1, h.2.1, fun a ha j ↦ ?_⟩; rcases h.2.2 a ha j with h | h <;> simp [h]

section ClusteringProj
variable {prob : ReliefProblem N A L R S} {s : S} {k : ℕ} {B : Fin k → Finset A}
/-- Extracts `ProbabilityTheory.IsClusterPartition` under any `[DecidableEq A]` instance. -/
lemma IsValidScenarioClustering.isClusterPartition [DecidableEq A]
    (h : prob.IsValidScenarioClustering s B) :
    ProbabilityTheory.IsClusterPartition (prob.activeAreas s) Finset.univ B := by convert h.1
/-- Every cluster `B w` in a valid scenario clustering is a subset of `prob.activeAreas s`. -/
lemma IsValidScenarioClustering.subset (h : prob.IsValidScenarioClustering s B) (w : Fin k) :
    B w ⊆ prob.activeAreas s := by classical exact h.1.subset (Finset.mem_univ w)
/-- Distinct clusters in a valid scenario clustering are disjoint. -/
lemma IsValidScenarioClustering.disjoint (h : prob.IsValidScenarioClustering s B) {w₁ w₂ : Fin k}
    (hne : w₁ ≠ w₂) : Disjoint (B w₁) (B w₂) := by
  classical exact h.1.disjoint (Finset.mem_univ w₁) (Finset.mem_univ w₂) hne
/-- Every cluster in a valid scenario clustering is nonempty. -/
lemma IsValidScenarioClustering.nonempty (h : prob.IsValidScenarioClustering s B) (w : Fin k) :
    (B w).Nonempty := h.2 w
/-- Summing a function over `prob.activeAreas s` decomposes over any valid scenario clustering. -/
theorem IsValidScenarioClustering.sum_eq (h : prob.IsValidScenarioClustering s B) {M : Type*}
    [AddCommMonoid M] (f : A → M) : ∑ a ∈ prob.activeAreas s, f a = ∑ w, ∑ a ∈ B w, f a := by
  classical exact h.1.sum_biUnion f
end ClusteringProj

end DemandAndAreas

/-! ### Well-Posedness and Demand-Fraction Identities -/

section WellPosedness

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype S]

/-- Well-posedness assumptions on a `ReliefProblem`: positive scenario probabilities summing to
`1`, positive vehicle capacity, nonnegative volumes and demands, and positive scenario demand. -/
def IsWellPosed (P : ReliefProblem N A L R S) : Prop :=
  (∀ s, 0 < P.prob s) ∧ (∑ s, P.prob s = 1) ∧ 0 < P.κVeh ∧
    (∀ r, 0 ≤ P.ρVol r) ∧ (∀ r a s, 0 ≤ P.demand r a s) ∧ (∀ s, 0 < P.totalScenarioDemand s)
lemma isWellPosed_def (P : ReliefProblem N A L R S) : P.IsWellPosed =
    ((∀ s, 0 < P.prob s) ∧ (∑ s, P.prob s = 1) ∧ 0 < P.κVeh ∧ (∀ r, 0 ≤ P.ρVol r) ∧
      (∀ r a s, 0 ≤ P.demand r a s) ∧ (∀ s, 0 < P.totalScenarioDemand s)) := rfl
@[simp, grind =] lemma isWellPosed_iff (P : ReliefProblem N A L R S) : P.IsWellPosed ↔
    (∀ s, 0 < P.prob s) ∧ (∑ s, P.prob s = 1) ∧ 0 < P.κVeh ∧ (∀ r, 0 ≤ P.ρVol r) ∧
      (∀ r a s, 0 ≤ P.demand r a s) ∧ (∀ s, 0 < P.totalScenarioDemand s) := Iff.rfl

section
variable {P : ReliefProblem N A L R S} (h : P.IsWellPosed)
include h
/-- Every scenario has strictly positive probability in a well-posed instance. -/
lemma IsWellPosed.prob_pos (s : S) : 0 < P.prob s := h.1 s
/-- Every scenario has nonnegative probability in a well-posed instance. -/
lemma IsWellPosed.prob_nonneg (s : S) : 0 ≤ P.prob s := (h.prob_pos s).le
/-- Scenario probabilities sum to `1` in a well-posed instance. -/
lemma IsWellPosed.sum_prob_eq_one : ∑ s, P.prob s = 1 := h.2.1
/-- Vehicle capacity is strictly positive in a well-posed instance. -/
lemma IsWellPosed.κVeh_pos : 0 < P.κVeh := h.2.2.1
/-- Every relief aid type has nonnegative volume in a well-posed instance. -/
lemma IsWellPosed.ρVol_nonneg (r : R) : 0 ≤ P.ρVol r := h.2.2.2.1 r
/-- Every demand entry is nonnegative in a well-posed instance. -/
lemma IsWellPosed.demand_nonneg (r : R) (a : A) (s : S) : 0 ≤ P.demand r a s := h.2.2.2.2.1 r a s
/-- Every scenario has strictly positive total demand in a well-posed instance. -/
lemma IsWellPosed.totalScenarioDemand_pos (s : S) : 0 < P.totalScenarioDemand s := h.2.2.2.2.2 s
/-- Every scenario has nonzero total demand in a well-posed instance. -/
lemma IsWellPosed.totalScenarioDemand_ne_zero (s : S) : P.totalScenarioDemand s ≠ 0 :=
  (h.totalScenarioDemand_pos s).ne'
end

section
variable {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
include hwell

/-- Demand fractions are nonnegative in any well-posed instance. -/
lemma demandFraction_nonneg (r : R) (a : A) (s : S) : 0 ≤ prob.demandFraction r a s := by
  rw [demandFraction_apply]
  exact div_nonneg (hwell.demand_nonneg r a s) (hwell.totalScenarioDemand_pos s).le
/-- Demand fractions in any scenario sum to `1` in a well-posed instance. -/
theorem sum_demandFraction_eq_one (s : S) : ∑ r, ∑ a, prob.demandFraction r a s = 1 := by
  simp only [demandFraction_apply, ← Finset.sum_div, ← totalScenarioDemand_apply]
  exact div_self (hwell.totalScenarioDemand_ne_zero s)
/-- In a well-posed instance, `equityUnitShare a s` equals `∑ r, prob.demandFraction r a s`. -/
theorem equityUnitShare_eq_sum_demandFraction (a : A) (s : S) :
    prob.equityUnitShare a s = ∑ r, prob.demandFraction r a s := by
  rw [equityUnitShare_apply, sum_demandFraction_eq_one hwell s, div_one]
/-- Equity unit shares are nonnegative in any well-posed instance. -/
lemma equityUnitShare_nonneg (a : A) (s : S) : 0 ≤ prob.equityUnitShare a s := by
  rw [equityUnitShare_eq_sum_demandFraction hwell a s]
  exact Finset.sum_nonneg fun r _ ↦ demandFraction_nonneg hwell r a s
/-- Equity unit shares across all areas sum to `1` in every scenario of a well-posed instance. -/
theorem sum_equityUnitShare_eq_one (s : S) : ∑ a, prob.equityUnitShare a s = 1 := by
  simp_rw [equityUnitShare_eq_sum_demandFraction hwell _ s]
  rw [Finset.sum_comm]; exact sum_demandFraction_eq_one hwell s
/-- An area has strictly positive equity unit share in scenario `s` iff it is an active area. -/
theorem equityUnitShare_pos_iff_mem_activeAreas (a : A) (s : S) :
    0 < prob.equityUnitShare a s ↔ a ∈ prob.activeAreas s := by
  rw [equityUnitShare_eq_sum_demandFraction hwell a s, mem_activeAreas_iff]
  simp only [demandFraction_apply, ← Finset.sum_div]
  exact div_pos_iff_of_pos_right (hwell.totalScenarioDemand_pos s)

/-- Every scenario of a well-posed instance has at least one active area. -/
theorem activeAreas_nonempty (s : S) : (prob.activeAreas s).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ a : A, ∑ r, prob.demand r a s = 0 := fun a ↦ by
    have ha : a ∉ prob.activeAreas s := hne ▸ Finset.notMem_empty a
    rw [mem_activeAreas_iff, not_lt] at ha
    exact le_antisymm ha (Finset.sum_nonneg fun r _ ↦ hwell.demand_nonneg r a s)
  have htot : prob.totalScenarioDemand s = 0 := by
    rw [totalScenarioDemand_apply, Finset.sum_comm]; exact Finset.sum_eq_zero fun a _ ↦ hzero a
  exact hwell.totalScenarioDemand_ne_zero s htot
/-- The active area set has strictly positive cardinality in every scenario of a well-posed
instance. -/
theorem activeAreas_card_pos (s : S) : 0 < (prob.activeAreas s).card :=
  (activeAreas_nonempty hwell s).card_pos
/-- In a well-posed instance, any valid scenario clustering has `0 < k` clusters. -/
theorem IsValidScenarioClustering.k_pos {s : S} {k : ℕ} {B : Fin k → Finset A}
    (h : prob.IsValidScenarioClustering s B) : 0 < k := by
  classical
  obtain ⟨a, ha⟩ := activeAreas_nonempty hwell s
  obtain ⟨w, -, -⟩ := h.1.exists_mem_of_mem ha; exact Fin.pos w
end

end WellPosedness

/-! ### Second-Stage Allocations, Coverage, Gini, Ranking, Valid Inequality, GiniC, and GMD -/

section AreaCoverage

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]

section
variable (prob : ReliefProblem N A L R S)

/-- Second-stage feasibility of scenario allocation `Xs` in scenario `s` relative to `P_prep`. -/
def IsScenarioAllocationFeasible (P_prep : R → N → ℝ) (s : S) (Xs : R → A → N → ℝ) : Prop :=
  (∀ r n, ∑ a, Xs r a n * prob.demand r a s ≤ P_prep r n) ∧ (∀ r a, ∑ n, Xs r a n ≤ 1) ∧
    (∑ r, ∑ a, ∑ n, prob.cShip a n * (prob.ρVol r / prob.κVeh) *
      prob.demand r a s * Xs r a n ≤ prob.ηPost) ∧ (∀ r a n, 0 ≤ Xs r a n)
lemma isScenarioAllocationFeasible_def (P_prep : R → N → ℝ) (s : S) (Xs : R → A → N → ℝ) :
    prob.IsScenarioAllocationFeasible P_prep s Xs = ((∀ r n, ∑ a, Xs r a n * prob.demand r a s ≤
      P_prep r n) ∧ (∀ r a, ∑ n, Xs r a n ≤ 1) ∧ (∑ r, ∑ a, ∑ n, prob.cShip a n *
      (prob.ρVol r / prob.κVeh) * prob.demand r a s * Xs r a n ≤ prob.ηPost) ∧
      (∀ r a n, 0 ≤ Xs r a n)) := rfl
@[simp, grind =] lemma isScenarioAllocationFeasible_iff (P_prep : R → N → ℝ) (s : S)
    (Xs : R → A → N → ℝ) : prob.IsScenarioAllocationFeasible P_prep s Xs ↔
    (∀ r n, ∑ a, Xs r a n * prob.demand r a s ≤ P_prep r n) ∧ (∀ r a, ∑ n, Xs r a n ≤ 1) ∧
      (∑ r, ∑ a, ∑ n, prob.cShip a n * (prob.ρVol r / prob.κVeh) *
        prob.demand r a s * Xs r a n ≤ prob.ηPost) ∧ (∀ r a n, 0 ≤ Xs r a n) := Iff.rfl

/-- Second-stage feasibility of full recourse policy `X : R → A → N → S → ℝ` relative to `d`. -/
def IsSecondStageFeasible (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ) : Prop :=
  ∀ s, prob.IsScenarioAllocationFeasible d.P s (fun r a n ↦ X r a n s)
lemma isSecondStageFeasible_def (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ) :
    prob.IsSecondStageFeasible d X =
      ∀ s, prob.IsScenarioAllocationFeasible d.P s (fun r a n ↦ X r a n s) := rfl
@[simp, grind =] lemma isSecondStageFeasible_iff (d : FirstStageDecision L R N)
    (X : R → A → N → S → ℝ) : prob.IsSecondStageFeasible d X ↔
      ∀ s, prob.IsScenarioAllocationFeasible d.P s (fun r a n ↦ X r a n s) := Iff.rfl

/-- Demand coverage $\sum_{r, n} u_{ras} X_{rans}$ achieved at area `a` in scenario `s`. -/
noncomputable def areaCoverage (Xs : R → A → N → ℝ) (a : A) (s : S) : ℝ :=
  ∑ r, ∑ n, prob.demandFraction r a s * Xs r a n
lemma areaCoverage_def :
    prob.areaCoverage = fun Xs a s ↦ ∑ r, ∑ n, prob.demandFraction r a s * Xs r a n := rfl
@[simp, grind =] lemma areaCoverage_apply (Xs : R → A → N → ℝ) (a : A) (s : S) :
    prob.areaCoverage Xs a s = ∑ r, ∑ n, prob.demandFraction r a s * Xs r a n := rfl

/-- Overall scenario effectiveness $U_s = \sum_{r, a, n} u_{ras} X_{rans}$. -/
noncomputable def effectiveness (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  ∑ r, ∑ a, ∑ n, prob.demandFraction r a s * Xs r a n
lemma effectiveness_def :
    prob.effectiveness = fun Xs s ↦ ∑ r, ∑ a, ∑ n, prob.demandFraction r a s * Xs r a n := rfl
@[simp, grind =] lemma effectiveness_apply (Xs : R → A → N → ℝ) (s : S) :
    prob.effectiveness Xs s = ∑ r, ∑ a, ∑ n, prob.demandFraction r a s * Xs r a n := rfl
/-- Total scenario effectiveness is the sum of area coverages across all areas `a : A`. -/
theorem effectiveness_eq_sum_areaCoverage (Xs : R → A → N → ℝ) (s : S) :
    prob.effectiveness Xs s = ∑ a, prob.areaCoverage Xs a s := by
  simp only [effectiveness_apply, areaCoverage_apply]; exact Finset.sum_comm

/-- Active-area demand coverages sorted in nondecreasing order via `TauCeti.incSort`. -/
noncomputable def sortedAreaCoverage (Xs : R → A → N → ℝ) (s : S) :
    Fin (prob.activeAreas s).card → ℝ :=
  TauCeti.incSort (fun i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s)
lemma sortedAreaCoverage_def (Xs : R → A → N → ℝ) (s : S) : prob.sortedAreaCoverage Xs s =
    TauCeti.incSort (fun i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s) :=
  rfl
@[simp, grind =] lemma sortedAreaCoverage_apply (Xs : R → A → N → ℝ) (s : S)
    (j : Fin (prob.activeAreas s).card) : prob.sortedAreaCoverage Xs s j =
    TauCeti.incSort (fun i ↦ prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s) j :=
  rfl
/-- The sorted active-area coverages are monotone nondecreasing. -/
lemma sortedAreaCoverage_monotone (Xs : R → A → N → ℝ) (s : S) :
    Monotone (prob.sortedAreaCoverage Xs s) := TauCeti.incSort_monotone _

/-- Scenario equity-weighted utility $U_s (1 - G_s)$ computed from sorted active-area coverages. -/
noncomputable def scenarioEquityUtility (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  (1 / ((prob.activeAreas s).card : ℝ)) * ∑ j : Fin (prob.activeAreas s).card,
    (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j.val : ℝ)) * prob.sortedAreaCoverage Xs s j
lemma scenarioEquityUtility_def (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioEquityUtility Xs s = (1 / ((prob.activeAreas s).card : ℝ)) *
      ∑ j : Fin (prob.activeAreas s).card, (2 * ((prob.activeAreas s).card : ℝ) - 1 -
        2 * (j.val : ℝ)) * prob.sortedAreaCoverage Xs s j := rfl
@[simp, grind =] lemma scenarioEquityUtility_apply (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioEquityUtility Xs s = (1 / ((prob.activeAreas s).card : ℝ)) *
      ∑ j : Fin (prob.activeAreas s).card, (2 * ((prob.activeAreas s).card : ℝ) - 1 -
        2 * (j.val : ℝ)) * prob.sortedAreaCoverage Xs s j := rfl

/-- Discrete Lorenz-curve Gini coefficient $G_s$ in scenario `s`, returning `0` when `U_s = 0`. -/
noncomputable def scenarioGini (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  if prob.effectiveness Xs s = 0 then 0
  else 1 - prob.scenarioEquityUtility Xs s / prob.effectiveness Xs s
lemma scenarioGini_def (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioGini Xs s = if prob.effectiveness Xs s = 0 then 0
      else 1 - prob.scenarioEquityUtility Xs s / prob.effectiveness Xs s := rfl
@[simp, grind =] lemma scenarioGini_apply (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioGini Xs s = if prob.effectiveness Xs s = 0 then 0
      else 1 - prob.scenarioEquityUtility Xs s / prob.effectiveness Xs s := rfl

section
variable (Xs : R → A → N → ℝ) (s : S) (Os : A → Fin (prob.activeAreas s).card → ℝ)
/-- Literal unsummed nonlinear ranking constraint from Section 3 of `arXiv:2106.12686v1`. -/
def IsLiteralNonlinearRanked : Prop :=
  ∀ a ∈ prob.activeAreas s, ∀ j : Fin (prob.activeAreas s).card,
    ∀ hj : j.val + 1 < (prob.activeAreas s).card,
      prob.areaCoverage Xs a s * Os a j ≤ prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩
lemma isLiteralNonlinearRanked_def : prob.IsLiteralNonlinearRanked Xs s Os =
    (∀ a ∈ prob.activeAreas s, ∀ j, ∀ hj : j.val + 1 < (prob.activeAreas s).card,
      prob.areaCoverage Xs a s * Os a j ≤ prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩) := rfl
@[simp, grind =] lemma isLiteralNonlinearRanked_iff : prob.IsLiteralNonlinearRanked Xs s Os ↔
    ∀ a ∈ prob.activeAreas s, ∀ j, ∀ hj : j.val + 1 < (prob.activeAreas s).card,
      prob.areaCoverage Xs a s * Os a j ≤ prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩ :=
  Iff.rfl

/-- Repaired summed nonlinear ranking constraint requiring $\sum_{a \in A_s} \mathrm{areaCoverage}\
a\ s \cdot O_{ajs}$ to be nondecreasing in `j`. -/
def IsSummedNonlinearRanked : Prop :=
  ∀ j : Fin (prob.activeAreas s).card, ∀ hj : j.val + 1 < (prob.activeAreas s).card,
    ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a j ≤
      ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩
lemma isSummedNonlinearRanked_def : prob.IsSummedNonlinearRanked Xs s Os =
    (∀ j, ∀ hj : j.val + 1 < (prob.activeAreas s).card,
      ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a j ≤
        ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩) := rfl
@[simp, grind =] lemma isSummedNonlinearRanked_iff : prob.IsSummedNonlinearRanked Xs s Os ↔
    ∀ j, ∀ hj : j.val + 1 < (prob.activeAreas s).card,
      ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a j ≤
        ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s * Os a ⟨j.val + 1, hj⟩ := Iff.rfl

/-- Linearized big-M ranking and monotonicity constraints for `Gini` in scenario `s`. -/
def IsGiniScenarioLinearized (Zs : Fin (prob.activeAreas s).card → ℝ) : Prop :=
  (∀ a ∈ prob.activeAreas s, ∀ j, Zs j ≤ prob.areaCoverage Xs a s + 1 - Os a j) ∧
    (∀ a ∈ prob.activeAreas s, ∀ j, prob.areaCoverage Xs a s - 1 + Os a j ≤ Zs j) ∧
    Monotone Zs ∧ (∀ j, 0 ≤ Zs j)
lemma isGiniScenarioLinearized_def (Zs : Fin (prob.activeAreas s).card → ℝ) :
    prob.IsGiniScenarioLinearized Xs s Os Zs =
      ((∀ a ∈ prob.activeAreas s, ∀ j, Zs j ≤ prob.areaCoverage Xs a s + 1 - Os a j) ∧
        (∀ a ∈ prob.activeAreas s, ∀ j, prob.areaCoverage Xs a s - 1 + Os a j ≤ Zs j) ∧
        Monotone Zs ∧ (∀ j, 0 ≤ Zs j)) := rfl
@[simp, grind =] lemma isGiniScenarioLinearized_iff (Zs : Fin (prob.activeAreas s).card → ℝ) :
    prob.IsGiniScenarioLinearized Xs s Os Zs ↔
      (∀ a ∈ prob.activeAreas s, ∀ j, Zs j ≤ prob.areaCoverage Xs a s + 1 - Os a j) ∧
        (∀ a ∈ prob.activeAreas s, ∀ j, prob.areaCoverage Xs a s - 1 + Os a j ≤ Zs j) ∧
        Monotone Zs ∧ (∀ j, 0 ≤ Zs j) := Iff.rfl
end

/-- Bounding constraints on auxiliary variables `hL, hU : ℝ` for `\eqref{valI}`. -/
def IsScenarioValIBounds (Xs : R → A → N → ℝ) (s : S) (hL hU : ℝ) : Prop :=
  0 ≤ hL ∧ 0 ≤ hU ∧ (∀ a ∈ prob.activeAreas s, hL ≤ prob.areaCoverage Xs a s) ∧
    (∀ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s ≤ hU)
lemma isScenarioValIBounds_def (Xs : R → A → N → ℝ) (s : S) (hL hU : ℝ) :
    prob.IsScenarioValIBounds Xs s hL hU = (0 ≤ hL ∧ 0 ≤ hU ∧ (∀ a ∈ prob.activeAreas s,
      hL ≤ prob.areaCoverage Xs a s) ∧ (∀ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s ≤ hU)) :=
  rfl
@[simp, grind =] lemma isScenarioValIBounds_iff (Xs : R → A → N → ℝ) (s : S) (hL hU : ℝ) :
    prob.IsScenarioValIBounds Xs s hL hU ↔ 0 ≤ hL ∧ 0 ≤ hU ∧ (∀ a ∈ prob.activeAreas s,
      hL ≤ prob.areaCoverage Xs a s) ∧ (∀ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s ≤ hU) :=
  Iff.rfl

/-- Upper-bounding Lorenz valid inequality `\eqref{valI}` in scenario `s`. -/
def IsScenarioValISatisfied (Xs : R → A → N → ℝ) (s : S)
    (Zs : Fin (prob.activeAreas s).card → ℝ) (hL hU : ℝ) : Prop :=
  ∑ j : Fin (prob.activeAreas s).card, (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j.val : ℝ))
      * Zs j ≤ ((prob.activeAreas s).card : ℝ) * prob.effectiveness Xs s +
      (((prob.activeAreas s).card : ℝ) - 1) * (hL - hU)
lemma isScenarioValISatisfied_def (Xs : R → A → N → ℝ) (s : S)
    (Zs : Fin (prob.activeAreas s).card → ℝ) (hL hU : ℝ) :
    prob.IsScenarioValISatisfied Xs s Zs hL hU = (∑ j : Fin (prob.activeAreas s).card,
      (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j.val : ℝ)) * Zs j ≤
      ((prob.activeAreas s).card : ℝ) * prob.effectiveness Xs s +
        (((prob.activeAreas s).card : ℝ) - 1) * (hL - hU)) := rfl
@[simp, grind =] lemma isScenarioValISatisfied_iff (Xs : R → A → N → ℝ) (s : S)
    (Zs : Fin (prob.activeAreas s).card → ℝ) (hL hU : ℝ) :
    prob.IsScenarioValISatisfied Xs s Zs hL hU ↔ ∑ j : Fin (prob.activeAreas s).card,
      (2 * ((prob.activeAreas s).card : ℝ) - 1 - 2 * (j.val : ℝ)) * Zs j ≤
      ((prob.activeAreas s).card : ℝ) * prob.effectiveness Xs s +
        (((prob.activeAreas s).card : ℝ) - 1) * (hL - hU) := Iff.rfl

/-- Aggregate demand coverage $\sum_{a \in B_{ws}} \mathrm{areaCoverage}\ a\ s$ for `Bw`. -/
noncomputable def clusterCoverage (Xs : R → A → N → ℝ) (Bw : Finset A) (s : S) : ℝ :=
  ∑ a ∈ Bw, prob.areaCoverage Xs a s
lemma clusterCoverage_def (Xs : R → A → N → ℝ) (Bw : Finset A) (s : S) :
    prob.clusterCoverage Xs Bw s = ∑ a ∈ Bw, prob.areaCoverage Xs a s := rfl
@[simp, grind =] lemma clusterCoverage_apply (Xs : R → A → N → ℝ) (Bw : Finset A) (s : S) :
    prob.clusterCoverage Xs Bw s = ∑ a ∈ Bw, prob.areaCoverage Xs a s := rfl

/-- Linearized big-M ranking and monotonicity constraints for cluster coverages in `GiniC`. -/
def IsGiniCScenarioLinearized (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A)
    (Os : Fin k → Fin k → ℝ) (Zs : Fin k → ℝ) : Prop :=
  (∀ w j, Zs j ≤ prob.clusterCoverage Xs (B w) s + 1 - Os w j) ∧
    (∀ w j, prob.clusterCoverage Xs (B w) s - 1 + Os w j ≤ Zs j) ∧ Monotone Zs ∧ ∀ j, 0 ≤ Zs j
lemma isGiniCScenarioLinearized_def (Xs : R → A → N → ℝ) (s : S) {k : ℕ} (B : Fin k → Finset A)
    (Os : Fin k → Fin k → ℝ) (Zs : Fin k → ℝ) : prob.IsGiniCScenarioLinearized Xs s B Os Zs =
    ((∀ w j, Zs j ≤ prob.clusterCoverage Xs (B w) s + 1 - Os w j) ∧ (∀ w j,
      prob.clusterCoverage Xs (B w) s - 1 + Os w j ≤ Zs j) ∧ Monotone Zs ∧ ∀ j, 0 ≤ Zs j) := rfl
@[simp, grind =] lemma isGiniCScenarioLinearized_iff (Xs : R → A → N → ℝ) (s : S) {k : ℕ}
    (B : Fin k → Finset A) (Os : Fin k → Fin k → ℝ) (Zs : Fin k → ℝ) :
    prob.IsGiniCScenarioLinearized Xs s B Os Zs ↔
      (∀ w j, Zs j ≤ prob.clusterCoverage Xs (B w) s + 1 - Os w j) ∧ (∀ w j,
        prob.clusterCoverage Xs (B w) s - 1 + Os w j ≤ Zs j) ∧ Monotone Zs ∧ ∀ j, 0 ≤ Zs j :=
  Iff.rfl

/-- Pairwise absolute-difference linearization constraints for `ts : A → A → ℝ` in `GMD`. -/
def IsGMDAuxScenarioFeasible (Xs : R → A → N → ℝ) (s : S) (ts : A → A → ℝ) : Prop :=
  ∀ a a' : A, prob.equityUnitShare a s * prob.areaCoverage Xs a' s -
      prob.equityUnitShare a' s * prob.areaCoverage Xs a s ≤ ts a a' ∧
    prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
      prob.equityUnitShare a s * prob.areaCoverage Xs a' s ≤ ts a a'
lemma isGMDAuxScenarioFeasible_def (Xs : R → A → N → ℝ) (s : S) (ts : A → A → ℝ) :
    prob.IsGMDAuxScenarioFeasible Xs s ts = (∀ a a' : A, prob.equityUnitShare a s *
      prob.areaCoverage Xs a' s - prob.equityUnitShare a' s * prob.areaCoverage Xs a s ≤ ts a a' ∧
      prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a s * prob.areaCoverage Xs a' s ≤ ts a a') := rfl
@[simp, grind =] lemma isGMDAuxScenarioFeasible_iff (Xs : R → A → N → ℝ) (s : S)
    (ts : A → A → ℝ) : prob.IsGMDAuxScenarioFeasible Xs s ts ↔ ∀ a a' : A,
      prob.equityUnitShare a s * prob.areaCoverage Xs a' s -
        prob.equityUnitShare a' s * prob.areaCoverage Xs a s ≤ ts a a' ∧
      prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a s * prob.areaCoverage Xs a' s ≤ ts a a' := Iff.rfl

/-- Equivalence between `IsGMDAuxScenarioFeasible` and the pairwise absolute-value bound. -/
theorem isGMDAuxScenarioFeasible_iff_abs_le (Xs : R → A → N → ℝ) (s : S) (ts : A → A → ℝ) :
    prob.IsGMDAuxScenarioFeasible Xs s ts ↔ ∀ a a' : A,
      |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a s * prob.areaCoverage Xs a' s| ≤ ts a a' := by
  refine ⟨fun h a a' ↦ abs_le.mpr ?_, fun h a a' ↦ ?_⟩
  · have ha := h a a'; exact ⟨by linarith [ha.1], ha.2⟩
  · have ha := abs_le.mp (h a a'); exact ⟨by linarith [ha.1], ha.2⟩
end

section
variable {prob : ReliefProblem N A L R S} {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
  (h : prob.IsScenarioAllocationFeasible P_prep s Xs)
include h
/-- Stock capacity bound $\sum_a X_{rans} d_{ras} \le P_{rn}$. -/
lemma IsScenarioAllocationFeasible.capacity1 (r : R) (n : N) :
    ∑ a, Xs r a n * prob.demand r a s ≤ P_prep r n := h.1 r n
/-- Assignment sum bound $\sum_n X_{rans} \le 1$. -/
lemma IsScenarioAllocationFeasible.capacity2 (r : R) (a : A) : ∑ n, Xs r a n ≤ 1 := h.2.1 r a
/-- Post-disaster shipping budget constraint from `IsScenarioAllocationFeasible`. -/
lemma IsScenarioAllocationFeasible.budget1 : ∑ r, ∑ a, ∑ n, prob.cShip a n *
    (prob.ρVol r / prob.κVeh) * prob.demand r a s * Xs r a n ≤ prob.ηPost := h.2.2.1
/-- Nonnegativity $0 \le X_{rans}$ from `IsScenarioAllocationFeasible`. -/
lemma IsScenarioAllocationFeasible.nonneg (r : R) (a : A) (n : N) : 0 ≤ Xs r a n := h.2.2.2 r a n
end

/-- The literal unsummed ranking constraint implies the summed nonlinear ranking constraint. -/
lemma IsLiteralNonlinearRanked.isSummedNonlinearRanked {prob : ReliefProblem N A L R S}
    {Xs : R → A → N → ℝ} {s : S} {Os : A → Fin (prob.activeAreas s).card → ℝ}
    (h : prob.IsLiteralNonlinearRanked Xs s Os) : prob.IsSummedNonlinearRanked Xs s Os :=
  fun j hj ↦ Finset.sum_le_sum fun a ha ↦ h a ha j hj

section
variable [LinearOrder A] (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) (s : S)
/-- Literal displayed Mandell (1991) Gini formula from Section 4.2 of `arXiv:2106.12686v1`,
using $\rho_{a's}$ in both terms inside the absolute value (totalized to `0` at `U_s = 0`). -/
noncomputable def mandellGiniPrinted : ℝ := by
  classical exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
    |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
      prob.equityUnitShare a' s * prob.areaCoverage Xs a' s|
lemma mandellGiniPrinted_def : prob.mandellGiniPrinted Xs s = (by classical
    exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
      |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a' s * prob.areaCoverage Xs a' s|) := rfl
@[simp, grind =] lemma mandellGiniPrinted_apply : prob.mandellGiniPrinted Xs s = (by classical
    exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
      |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a' s * prob.areaCoverage Xs a' s|) := rfl

/-- Repaired Mandell (1991) Gini formula matching the linearized `GMD` constraints (totalized to
`0` at `U_s = 0`). -/
noncomputable def mandellGiniRepaired : ℝ := by
  classical exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
    |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
      prob.equityUnitShare a s * prob.areaCoverage Xs a' s|
lemma mandellGiniRepaired_def : prob.mandellGiniRepaired Xs s = (by classical
    exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
      |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a s * prob.areaCoverage Xs a' s|) := rfl
@[simp, grind =] lemma mandellGiniRepaired_apply : prob.mandellGiniRepaired Xs s = (by classical
    exact (1 / prob.effectiveness Xs s) * ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·),
      |prob.equityUnitShare a' s * prob.areaCoverage Xs a s -
        prob.equityUnitShare a s * prob.areaCoverage Xs a' s|) := rfl
end
end AreaCoverage

/-! ### Coverage, Effectiveness, Gini, and Cluster Coverage Bounds -/

section CoverageBounds
variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N] [Fintype S]
  {prob : ReliefProblem N A L R S} (hwell : prob.IsWellPosed)
include hwell

/-- Inactive areas have zero demand coverage in any well-posed instance. -/
theorem areaCoverage_eq_zero_of_not_mem_activeAreas {a : A} {s : S} (ha : a ∉ prob.activeAreas s)
    (Xs : R → A → N → ℝ) : prob.areaCoverage Xs a s = 0 := by
  rw [mem_activeAreas_iff, not_lt] at ha
  have hsum : ∑ r, prob.demand r a s = 0 :=
    le_antisymm ha (Finset.sum_nonneg fun r _ ↦ hwell.demand_nonneg r a s)
  have hd : ∀ r, prob.demand r a s = 0 := fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hwell.demand_nonneg r' a s).mp hsum r
      (Finset.mem_univ r)
  simp [areaCoverage_apply, demandFraction_apply, hd]

/-- Total scenario effectiveness equals the sum of area coverages restricted to active areas. -/
theorem effectiveness_eq_sum_activeAreas_areaCoverage (Xs : R → A → N → ℝ) (s : S) :
    prob.effectiveness Xs s = ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s := by
  rw [effectiveness_eq_sum_areaCoverage]; symm
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
    areaCoverage_eq_zero_of_not_mem_activeAreas hwell ha Xs

/-- The sorted active-area coverages sum to total scenario effectiveness in any well-posed
instance. -/
theorem sum_sortedAreaCoverage_eq_effectiveness (Xs : R → A → N → ℝ) (s : S) :
    ∑ j : Fin (prob.activeAreas s).card, prob.sortedAreaCoverage Xs s j =
      prob.effectiveness Xs s := by
  rw [sortedAreaCoverage_def, TauCeti.sum_incSort,
    effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s,
    ← Finset.sum_attach (prob.activeAreas s) (fun a ↦ prob.areaCoverage Xs a s)]
  exact Fintype.sum_equiv (prob.activeAreas s).equivFin.symm _ _ fun _ ↦ rfl

/-- Cluster coverages over any valid scenario clustering sum to total scenario effectiveness. -/
theorem sum_clusterCoverage_eq_effectiveness {s : S} {k : ℕ} {B : Fin k → Finset A}
    (hclust : prob.IsValidScenarioClustering s B) (Xs : R → A → N → ℝ) :
    ∑ w : Fin k, prob.clusterCoverage Xs (B w) s = prob.effectiveness Xs s := by
  simp_rw [clusterCoverage_apply]
  rw [← hclust.sum_eq, ← effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s]

section FeasibleBounds
variable {P_prep : R → N → ℝ} {s : S} {Xs : R → A → N → ℝ}
  (hfeas : prob.IsScenarioAllocationFeasible P_prep s Xs)
include hfeas

/-- Area coverage is nonnegative for any feasible scenario allocation of a well-posed instance. -/
lemma areaCoverage_nonneg (a : A) : 0 ≤ prob.areaCoverage Xs a s := by
  rw [areaCoverage_apply]; exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (demandFraction_nonneg hwell r a s) (hfeas.nonneg r a n)
/-- Area coverage at `a` never exceeds `prob.equityUnitShare a s` under feasible allocations. -/
theorem areaCoverage_le_equityUnitShare (a : A) :
    prob.areaCoverage Xs a s ≤ prob.equityUnitShare a s := by
  rw [areaCoverage_apply, equityUnitShare_eq_sum_demandFraction hwell a s]
  refine Finset.sum_le_sum fun r _ ↦ ?_; rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (demandFraction_nonneg hwell r a s) (hfeas.capacity2 r a)
/-- Area coverage lies below `1` for any feasible scenario allocation of a well-posed instance. -/
theorem areaCoverage_le_one (a : A) : prob.areaCoverage Xs a s ≤ 1 :=
  (areaCoverage_le_equityUnitShare hwell hfeas a).trans
    ((Finset.single_le_sum (fun a' _ ↦ equityUnitShare_nonneg hwell a' s)
      (Finset.mem_univ a)).trans_eq (sum_equityUnitShare_eq_one hwell s))
/-- Scenario effectiveness is nonnegative for any feasible allocation of a well-posed instance. -/
lemma effectiveness_nonneg : 0 ≤ prob.effectiveness Xs s := by
  rw [effectiveness_eq_sum_areaCoverage]
  exact Finset.sum_nonneg fun a _ ↦ areaCoverage_nonneg hwell hfeas a
/-- Scenario effectiveness is at most `1` for any feasible allocation of a well-posed instance. -/
theorem effectiveness_le_one : prob.effectiveness Xs s ≤ 1 := by
  rw [effectiveness_eq_sum_areaCoverage]
  exact (Finset.sum_le_sum fun a _ ↦ areaCoverage_le_equityUnitShare hwell hfeas a).trans_eq
    (sum_equityUnitShare_eq_one hwell s)

/-- Trade-off identity $U_s (1 - G_s) = \mathrm{scenarioEquityUtility}$ for any feasible
scenario allocation of a well-posed instance, including the `U_s = 0` boundary case. -/
theorem effectiveness_mul_one_sub_scenarioGini :
    prob.effectiveness Xs s * (1 - prob.scenarioGini Xs s) = prob.scenarioEquityUtility Xs s := by
  rw [scenarioGini_apply]; split_ifs with heff
  · have hcov_zero : ∀ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s = 0 := by
      have hsum : ∑ a ∈ prob.activeAreas s, prob.areaCoverage Xs a s = 0 := by
        rw [← effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s, heff]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        areaCoverage_nonneg hwell hfeas a).mp hsum
    have hsort_zero : prob.sortedAreaCoverage Xs s = 0 := by
      rw [sortedAreaCoverage_def]
      have harg : (fun i : Fin (prob.activeAreas s).card ↦
          prob.areaCoverage Xs ((prob.activeAreas s).equivFin.symm i).1 s) = 0 := by
        ext i; exact hcov_zero _ ((prob.activeAreas s).equivFin.symm i).2
      rw [harg]; exact TauCeti.incSort_eq_self_of_monotone monotone_const
    rw [heff, zero_mul, scenarioEquityUtility_apply, hsort_zero]; simp
  · field_simp [heff]; ring

/-- Cluster coverage is nonnegative for any feasible allocation of a well-posed instance. -/
lemma clusterCoverage_nonneg (Bw : Finset A) : 0 ≤ prob.clusterCoverage Xs Bw s := by
  rw [clusterCoverage_apply]; exact Finset.sum_nonneg fun a _ ↦ areaCoverage_nonneg hwell hfeas a
/-- Cluster coverage never exceeds scenario effectiveness for any feasible allocation. -/
theorem clusterCoverage_le_effectiveness (Bw : Finset A) :
    prob.clusterCoverage Xs Bw s ≤ prob.effectiveness Xs s := by
  rw [clusterCoverage_apply, effectiveness_eq_sum_areaCoverage]
  exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ areaCoverage_nonneg hwell hfeas a
/-- Cluster coverage is at most `1` for any cluster subset (in particular when `Bw ⊆
prob.activeAreas s`) under a feasible scenario allocation of a well-posed instance. -/
theorem clusterCoverage_le_one (Bw : Finset A) : prob.clusterCoverage Xs Bw s ≤ 1 :=
  (clusterCoverage_le_effectiveness hwell hfeas Bw).trans (effectiveness_le_one hwell hfeas)
end FeasibleBounds
end CoverageBounds

/-! ### Full Multi-Scenario Feasibility Predicates and Expected Objectives -/

section FullModels
variable {N A L R S : Type*} [Fintype L] [Fintype R] [Fintype A] [Fintype N]
section
variable (prob : ReliefProblem N A L R S)
section
variable (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
  (O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ)
  (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ)

/-- Full MILP feasibility of `(d, X, O, Z)` for the Gini deterministic equivalent (`Gini`). -/
def IsGiniDECFeasible : Prop :=
  prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧ (∀ s,
    prob.IsScenarioBinaryRanked s (O s)) ∧
    (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s))
lemma isGiniDECFeasible_def : prob.IsGiniDECFeasible d X O Z = (prob.IsFirstStageFeasible d ∧
    prob.IsSecondStageFeasible d X ∧ (∀ s, prob.IsScenarioBinaryRanked s (O s)) ∧
    (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s))) := rfl
@[simp, grind =] lemma isGiniDECFeasible_iff : prob.IsGiniDECFeasible d X O Z ↔
    prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧ (∀ s,
      prob.IsScenarioBinaryRanked s (O s)) ∧
      (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s)) := Iff.rfl

/-- Full continuous LP-relaxation feasibility of `(d, X, O, Z)` for `Gini`. -/
def IsGiniLPFeasible : Prop :=
  prob.IsFirstStageLPFeasible d ∧ prob.IsSecondStageFeasible d X ∧ (∀ s,
    prob.IsScenarioLPRanked s (O s)) ∧
    (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s))
lemma isGiniLPFeasible_def : prob.IsGiniLPFeasible d X O Z = (prob.IsFirstStageLPFeasible d ∧
    prob.IsSecondStageFeasible d X ∧ (∀ s, prob.IsScenarioLPRanked s (O s)) ∧
    (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s))) := rfl
@[simp, grind =] lemma isGiniLPFeasible_iff : prob.IsGiniLPFeasible d X O Z ↔
    prob.IsFirstStageLPFeasible d ∧ prob.IsSecondStageFeasible d X ∧ (∀ s,
      prob.IsScenarioLPRanked s (O s)) ∧
      (∀ s, prob.IsGiniScenarioLinearized (fun r a n ↦ X r a n s) s (O s) (Z s)) := Iff.rfl
end

/-- Full MILP feasibility of `(d, X, O, Z)` relative to scenario clusterings `B` in `GiniC`. -/
def IsGiniCFeasible {k : S → ℕ} (B : ∀ s : S, Fin (k s) → Finset A)
    (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
    (O : ∀ s : S, Fin (k s) → Fin (k s) → ℝ) (Z : ∀ s : S, Fin (k s) → ℝ) : Prop :=
  prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧
    (∀ s, prob.IsValidScenarioClustering s (B s)) ∧ (∀ s, IsGiniCScenarioBinaryRanked (O s)) ∧
    (∀ s, prob.IsGiniCScenarioLinearized (fun r a n ↦ X r a n s) s (B s) (O s) (Z s))
lemma isGiniCFeasible_def {k : S → ℕ} (B : ∀ s : S, Fin (k s) → Finset A)
    (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
    (O : ∀ s : S, Fin (k s) → Fin (k s) → ℝ) (Z : ∀ s : S, Fin (k s) → ℝ) :
    prob.IsGiniCFeasible B d X O Z = (prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X
      ∧ (∀ s, prob.IsValidScenarioClustering s (B s)) ∧ (∀ s, IsGiniCScenarioBinaryRanked (O s)) ∧
      (∀ s, prob.IsGiniCScenarioLinearized (fun r a n ↦ X r a n s) s (B s) (O s) (Z s))) := rfl
@[simp, grind =] lemma isGiniCFeasible_iff {k : S → ℕ} (B : ∀ s : S, Fin (k s) → Finset A)
    (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
    (O : ∀ s : S, Fin (k s) → Fin (k s) → ℝ) (Z : ∀ s : S, Fin (k s) → ℝ) :
    prob.IsGiniCFeasible B d X O Z ↔ prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X
      ∧ (∀ s, prob.IsValidScenarioClustering s (B s)) ∧ (∀ s, IsGiniCScenarioBinaryRanked (O s)) ∧
      (∀ s, prob.IsGiniCScenarioLinearized (fun r a n ↦ X r a n s) s (B s) (O s) (Z s)) :=
  Iff.rfl

/-- Full feasibility of `(d, X, t)` in the linearized Gini mean difference (`GMD`) benchmark. -/
def IsGMDAuxFeasible (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
    (t : A → A → S → ℝ) : Prop :=
  prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧
    ∀ s, prob.IsGMDAuxScenarioFeasible (fun r a n ↦ X r a n s) s (fun a a' ↦ t a a' s)
lemma isGMDAuxFeasible_def (d : FirstStageDecision L R N) (X : R → A → N → S → ℝ)
    (t : A → A → S → ℝ) : prob.IsGMDAuxFeasible d X t = (prob.IsFirstStageFeasible d ∧
      prob.IsSecondStageFeasible d X ∧
      ∀ s, prob.IsGMDAuxScenarioFeasible (fun r a n ↦ X r a n s) s (fun a a' ↦ t a a' s)) := rfl
@[simp, grind =] lemma isGMDAuxFeasible_iff (d : FirstStageDecision L R N)
    (X : R → A → N → S → ℝ) (t : A → A → S → ℝ) : prob.IsGMDAuxFeasible d X t ↔
    prob.IsFirstStageFeasible d ∧ prob.IsSecondStageFeasible d X ∧
      ∀ s, prob.IsGMDAuxScenarioFeasible (fun r a n ↦ X r a n s) s (fun a a' ↦ t a a' s) :=
  Iff.rfl
end

/-- Every MILP-feasible solution of `Gini` satisfies its LP relaxation. -/
theorem IsGiniDECFeasible.isGiniLPFeasible {prob : ReliefProblem N A L R S}
    {d : FirstStageDecision L R N} {X : R → A → N → S → ℝ}
    {O : ∀ s : S, A → Fin (prob.activeAreas s).card → ℝ}
    {Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ}
    (h : prob.IsGiniDECFeasible d X O Z) : prob.IsGiniLPFeasible d X O Z :=
  ⟨h.1.isFirstStageLPFeasible, h.2.1, fun s ↦ (h.2.2.1 s).isScenarioLPRanked, h.2.2.2⟩
end FullModels

section Objectives
variable {N A L R S : Type*}

/-- Expected objective $\sum_{s \in S} \pi_s \cdot \mathrm{giniLinearScenarioObj}(Z_s)$ of
`Gini`. -/
noncomputable def giniDECObjective [Fintype R] [Fintype A] [Fintype S]
    (prob : ReliefProblem N A L R S) (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ) : ℝ :=
  ∑ s, prob.prob s * giniLinearScenarioObj (Z s)
lemma giniDECObjective_def [Fintype R] [Fintype A] [Fintype S] (prob : ReliefProblem N A L R S) :
    prob.giniDECObjective = fun Z ↦ ∑ s, prob.prob s * giniLinearScenarioObj (Z s) := rfl
@[simp, grind =] lemma giniDECObjective_apply [Fintype R] [Fintype A] [Fintype S]
    (prob : ReliefProblem N A L R S) (Z : ∀ s : S, Fin (prob.activeAreas s).card → ℝ) :
    prob.giniDECObjective Z = ∑ s, prob.prob s * giniLinearScenarioObj (Z s) := rfl

/-- Expected objective $\sum_{s \in S} \pi_s \cdot \mathrm{giniLinearScenarioObj}(Z_s)$ of
`GiniC`. -/
noncomputable def giniCObjective [Fintype S] (prob : ReliefProblem N A L R S) {k : S → ℕ}
    (Z : ∀ s : S, Fin (k s) → ℝ) : ℝ := ∑ s, prob.prob s * giniLinearScenarioObj (Z s)
lemma giniCObjective_def [Fintype S] (prob : ReliefProblem N A L R S) {k : S → ℕ}
    (Z : ∀ s : S, Fin (k s) → ℝ) :
    prob.giniCObjective Z = ∑ s, prob.prob s * giniLinearScenarioObj (Z s) := rfl
@[simp, grind =] lemma giniCObjective_apply [Fintype S] (prob : ReliefProblem N A L R S)
    {k : S → ℕ} (Z : ∀ s : S, Fin (k s) → ℝ) :
    prob.giniCObjective Z = ∑ s, prob.prob s * giniLinearScenarioObj (Z s) := rfl

section
variable [Fintype R] [Fintype A] [Fintype N]

/-- Nonlinear scenario objective $U_s (1 - G_s)$ in `\eqref{eq:recourse}`. -/
noncomputable def scenarioEquityObj (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  prob.effectiveness Xs s * (1 - prob.scenarioGini Xs s)
lemma scenarioEquityObj_def (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioEquityObj Xs s = prob.effectiveness Xs s * (1 - prob.scenarioGini Xs s) := rfl
@[simp, grind =] lemma scenarioEquityObj_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    prob.scenarioEquityObj Xs s = prob.effectiveness Xs s * (1 - prob.scenarioGini Xs s) := rfl

/-- Second-stage recourse value $Q(\mathbf{Y}, \mathbf{P}, s) = \sup \{ U_s(1 - G_s) \mid
X_{\cdot\cdot\cdot s} \text{ feasible}\}$ in `\eqref{eq:recourse}`. -/
noncomputable def recourseValue (prob : ReliefProblem N A L R S)
    (d : FirstStageDecision L R N) (s : S) : ℝ :=
  sSup { v : ℝ | ∃ Xs : R → A → N → ℝ,
    prob.IsScenarioAllocationFeasible d.P s Xs ∧ v = prob.scenarioEquityObj Xs s }
lemma recourseValue_def (prob : ReliefProblem N A L R S)
    (d : FirstStageDecision L R N) (s : S) :
    prob.recourseValue d s = sSup { v : ℝ | ∃ Xs : R → A → N → ℝ,
      prob.IsScenarioAllocationFeasible d.P s Xs ∧ v = prob.scenarioEquityObj Xs s } := rfl
end

section
variable [Fintype R] [Fintype A] [Fintype N] [Fintype S]

/-- Expected two-stage effectiveness-equity objective $\sum_{s \in S} \pi_s U_s (1 - G_s)$ in
`\eqref{eq:priori}`–`\eqref{eq:recourse}`. -/
noncomputable def twoStageObjective (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) : ℝ :=
  ∑ s, prob.prob s * prob.scenarioEquityObj (fun r a n ↦ X r a n s) s
lemma twoStageObjective_def (prob : ReliefProblem N A L R S) (X : R → A → N → S → ℝ) :
    prob.twoStageObjective X =
      ∑ s, prob.prob s * prob.scenarioEquityObj (fun r a n ↦ X r a n s) s := rfl
@[simp, grind =] lemma twoStageObjective_apply (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) :
    prob.twoStageObjective X =
      ∑ s, prob.prob s * prob.scenarioEquityObj (fun r a n ↦ X r a n s) s := rfl

/-- Expected effectiveness objective $\sum_{s \in S} \pi_s U_s$ of `SP`. -/
noncomputable def spObjective (prob : ReliefProblem N A L R S) (X : R → A → N → S → ℝ) : ℝ :=
  ∑ s, prob.prob s * prob.effectiveness (fun r a n ↦ X r a n s) s
lemma spObjective_def (prob : ReliefProblem N A L R S) : prob.spObjective =
    fun X ↦ ∑ s, prob.prob s * prob.effectiveness (fun r a n ↦ X r a n s) s := rfl
@[simp, grind =] lemma spObjective_apply (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) :
    prob.spObjective X = ∑ s, prob.prob s * prob.effectiveness (fun r a n ↦ X r a n s) s := rfl

/-- Expected objective $\sum_{s \in S} \pi_s (U_s - \sum_{a < a'} t_{aa's})$ of `GMD`. -/
noncomputable def gmdLinearObjective [LinearOrder A] (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (t : A → A → S → ℝ) : ℝ := by
  classical exact ∑ s, prob.prob s * (prob.effectiveness (fun r a n ↦ X r a n s) s -
    ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), t a a' s)
lemma gmdLinearObjective_def [LinearOrder A] (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (t : A → A → S → ℝ) : prob.gmdLinearObjective X t =
    (by classical exact ∑ s, prob.prob s * (prob.effectiveness (fun r a n ↦ X r a n s) s -
      ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), t a a' s)) := rfl
@[simp, grind =] lemma gmdLinearObjective_apply [LinearOrder A] (prob : ReliefProblem N A L R S)
    (X : R → A → N → S → ℝ) (t : A → A → S → ℝ) : prob.gmdLinearObjective X t =
    (by classical exact ∑ s, prob.prob s * (prob.effectiveness (fun r a n ↦ X r a n s) s -
      ∑ a : A, ∑ a' ∈ Finset.univ.filter (a < ·), t a a' s)) := rfl
end
end Objectives

end ReliefProblem
end Papers.arxiv_2106_12686
