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

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Serrana Region Case Study, Post-Hoc Evaluation, and Errata Witnesses (`arXiv:2106.12686`)

Formalization of the Brazilian Serrana region (Rio de Janeiro state) humanitarian logistics
case study, Appendix A input data tables, post-hoc out-of-sample evaluation formulas, and
compiling counterexamples for the two typographical errata in Douglas Alem, Aakil M. Caunhye,
and Alfredo Moreno, *Revisiting Gini for equitable humanitarian logistics* (`arXiv:2106.12686`,
`main.tex`), proved under standard Lean axioms in
`namespace Papers.arxiv_2106_12686`.

## Main declarations

- **Serrana case study & Appendix A data**: `SerranaArea`, `SerranaAid`, `SerranaSize`,
  `SerranaScenario`, `serranaVictims`, `serranaCapResp`, `serranaCostOpen`,
  `serranaAidLength`, `serranaAidCoverage`, `serranaAidVol`, `serranaAidThetaMax`,
  `serranaAidCostPrep`, `serranaDist`, `serranaClusterCount`, `serranaProblem`,
  `serranaProblem_isWellPosed`, `serranaSampleFirstStage`, `serranaSampleFirstStage_feasible`,
  `serranaSampleAllocation`, `serranaSampleAllocation_feasible`,
  `serranaSampleAllocation_effectiveness_pos`.
- **Post-hoc evaluation (`\eqref{eq:G}`, `\eqref{eq:U}`)**: `evalRankCoverage`,
  `evalSortedRank`, `evalScenarioGini`, `evalScenarioEffectiveness`,
  `evalScenarioEffectiveness_eq_effectiveness`, `evalScenarioGini_eq_scenarioGini`.
- **Source discrepancy counterexamples**: `erratumExampleProblem`,
  `erratumExampleProblem_isWellPosed`, `erratumExampleFirstStage`,
  `erratumExampleFirstStage_feasible`, `erratumProportionalAllocation`,
  `erratumProportionalAllocation_feasible`, `erratumExampleRanking`,
  `erratumExampleRanking_isBinaryRanked`, `erratum_literal_nonlinear_ranking_infeasible`,
  `erratum_proportional_literal_ranking_infeasible`,
  `erratum_proportional_summed_ranking_feasible`,
  `erratum_mandell_printed_nonzero_at_proportional`.

## Source correspondence (`main.tex`)

- Sec. 4.1 (``) & Appendix A (``, Tables
  `tab:sto_victims`, `tab:facilities`, `sec:aid`, `table:distance`): `SerranaArea`,
  `SerranaAid`, `SerranaSize`, `SerranaScenario`, `serranaVictims`, `serranaCapResp`,
  `serranaCostOpen`, `serranaAidLength`, `serranaAidCoverage`, `serranaAidVol`,
  `serranaAidThetaMax`, `serranaAidCostPrep`, `serranaDist`, `serranaClusterCount`,
  `serranaProblem`, `serranaProblem_isWellPosed`, and feasible witness decisions.
- Sec. 4.4 (``, `\eqref{eq:G}`, `\eqref{eq:U}`): `evalRankCoverage`,
  `evalSortedRank`, `evalScenarioGini`, `evalScenarioEffectiveness`, and their exactness
  theorems `evalScenarioEffectiveness_eq_effectiveness` and `evalScenarioGini_eq_scenarioGini`.

## Formalization Notes (`arXiv:2106.12686`)

1. **Sec. 3 (``) unsummed nonlinear ranking**: Verified infeasible on
   `erratumExampleProblem` whenever all active areas receive strictly positive coverage
   (`erratum_literal_nonlinear_ranking_infeasible`), including at the feasible proportional
   allocation (`erratum_proportional_literal_ranking_infeasible`), while `erratumExampleRanking`
   satisfies the repaired summed constraint (`erratum_proportional_summed_ranking_feasible`).
2. **Sec. 4.2 (``) Mandell (1991) index**: Verified on
   `erratumExampleProblem` that the proportional allocation has zero repaired Gini index
   (`mandellGiniRepaired = 0`) while the printed expression with repeated $\rho_{a's}$ yields
   `3 / 8 > 0` (`erratum_mandell_printed_nonzero_at_proportional`).
-/

public section

open PaperLib.Optimization

namespace Papers.arxiv_2106_12686

/-! ### Section 4.1 & Appendix A: Brazilian Serrana Region Case Study -/

section SerranaCaseStudy

/-- The 13 disaster-prone municipalities of the Serrana region in Rio de Janeiro state, ordered
as in Appendix A (`0`: Teresópolis, `1`: Petrópolis, `2`: Nova Friburgo, `3`: São José do
Vale do Rio Preto, `4`: Bom Jardim, `5`: Sumidouro, `6`: Areal, `7`: Santa Maria Madalena,
`8`: Sapucaia, `9`: São Sebastião do Alto, `10`: Cordeiro, `11`: Macuco, `12`: Três Rios). -/
abbrev SerranaArea := Fin 13

/-- The 6 relief aid item types (`0`: water, `1`: food, `2`: hygiene kits, `3`: cleaning kits,
`4`: dormitory kits, `5`: mattress). -/
abbrev SerranaAid := Fin 6

/-- The 4 response facility sizes (`0`: very large, `1`: large, `2`: medium, `3`: small). -/
abbrev SerranaSize := Fin 4

/-- The 18 historical disaster scenarios (`0`..`17` corresponding to 2000–2013 and 2015–2018;
index `11` is the January 2011 Serrana Megadisaster). -/
abbrev SerranaScenario := Fin 18

/-- Number of homeless and displaced victims by municipality and historical scenario from Table
`tab:sto_victims` (blank cells for Sumidouro 2009, Sapucaia 2009, and Cordeiro 2011 are `0`). -/
def serranaVictims : SerranaArea → SerranaScenario → ℕ :=
  ![![0, 10028, 10763, 0, 0, 0, 1777, 2500, 0, 112, 53400, 49000, 10162, 111, 0, 102372, 0, 0],
    ![0, 10642, 0, 1512, 103372, 130000, 0, 30125, 45000, 22200, 78500, 70000, 20000, 152277,
      104, 135583, 0, 15695],
    ![0, 0, 0, 0, 8, 2006, 0, 80000, 0, 0, 0, 180000, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 747, 0, 0, 0, 20682, 0, 0, 0, 0, 0, 8263],
    ![0, 0, 0, 0, 0, 0, 0, 1456, 0, 0, 0, 12380, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 11000, 0, 0, 17034, 20000, 370, 0, 0, 0, 0, 3000],
    ![0, 0, 0, 0, 0, 0, 0, 206, 0, 0, 130, 7000, 0, 0, 0, 0, 0, 185],
    ![0, 0, 0, 0, 0, 0, 0, 3243, 6000, 1204, 288, 14049, 18321, 0, 0, 0, 185, 3],
    ![0, 0, 0, 0, 0, 0, 0, 613, 0, 0, 5210, 1520, 4500, 0, 0, 815, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 570, 0, 0, 0, 8906, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 2724, 0, 0, 0, 0, 1200, 0, 0, 0, 0, 0],
    ![0, 0, 0, 36, 1000, 400, 0, 784, 409, 213, 0, 115, 0, 0, 0, 0, 0, 0],
    ![2116, 0, 0, 0, 57, 0, 0, 1054, 300, 35240, 0, 2000, 25000, 0, 0, 0, 5006, 0]]

/-- Definitional unfolding of `serranaVictims`. -/
theorem serranaVictims_def : serranaVictims =
    ![![0, 10028, 10763, 0, 0, 0, 1777, 2500, 0, 112, 53400, 49000, 10162, 111, 0, 102372, 0, 0],
      ![0, 10642, 0, 1512, 103372, 130000, 0, 30125, 45000, 22200, 78500, 70000, 20000, 152277,
        104, 135583, 0, 15695],
      ![0, 0, 0, 0, 8, 2006, 0, 80000, 0, 0, 0, 180000, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 747, 0, 0, 0, 20682, 0, 0, 0, 0, 0, 8263],
      ![0, 0, 0, 0, 0, 0, 0, 1456, 0, 0, 0, 12380, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 11000, 0, 0, 17034, 20000, 370, 0, 0, 0, 0, 3000],
      ![0, 0, 0, 0, 0, 0, 0, 206, 0, 0, 130, 7000, 0, 0, 0, 0, 0, 185],
      ![0, 0, 0, 0, 0, 0, 0, 3243, 6000, 1204, 288, 14049, 18321, 0, 0, 0, 185, 3],
      ![0, 0, 0, 0, 0, 0, 0, 613, 0, 0, 5210, 1520, 4500, 0, 0, 815, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 570, 0, 0, 0, 8906, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 2724, 0, 0, 0, 0, 1200, 0, 0, 0, 0, 0],
      ![0, 0, 0, 36, 1000, 400, 0, 784, 409, 213, 0, 115, 0, 0, 0, 0, 0, 0],
      ![2116, 0, 0, 0, 57, 0, 0, 1054, 300, 35240, 0, 2000, 25000, 0, 0, 0, 5006, 0]] := by
  rw [serranaVictims]

/-- Storage capacities $\kappa^{\mathrm{resp}}_{\ell n}$ (in $\mathrm{m}^3$) by facility size and
municipality from Table `tab:facilities`. -/
def serranaCapResp : SerranaSize → SerranaArea → ℝ :=
  ![![114096, 114096, 114096, 34514, 34514, 34514, 34514, 34514, 34514, 34514, 34514, 34514,
      34514],
    ![74123, 74123, 74123, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434],
    ![48180, 48180, 48180, 14582, 14582, 14582, 14583, 14582, 14584, 14582, 14585, 14582, 14586],
    ![26873, 39973, 47250, 5430, 3250, 5250, 1838, 4810, 1368, 2338, 716, 263, 9251]]

/-- Definitional unfolding of `serranaCapResp`. -/
theorem serranaCapResp_def : serranaCapResp =
    ![![114096, 114096, 114096, 34514, 34514, 34514, 34514, 34514, 34514, 34514, 34514, 34514,
        34514],
      ![74123, 74123, 74123, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434, 22434],
      ![48180, 48180, 48180, 14582, 14582, 14582, 14583, 14582, 14584, 14582, 14585, 14582, 14586],
      ![26873, 39973, 47250, 5430, 3250, 5250, 1838, 4810, 1368, 2338, 716, 263, 9251]] := by
  rw [serranaCapResp]

/-- Fixed opening costs $c^{\mathrm{o}}_{\ell n}$ (in BRL) by facility size and municipality
from Table `tab:facilities`. -/
def serranaCostOpen : SerranaSize → SerranaArea → ℝ :=
  ![![16635197, 16635197, 16635197, 5032141, 5032141, 5032141, 5032141, 5032141, 5032141,
      5032141, 5032141, 5032141, 5032141],
    ![10807133, 10807133, 10807133, 3270877, 3270877, 3270877, 3270877, 3270877, 3270877,
      3270877, 3270877, 3270877, 3270877],
    ![7024644, 7024644, 7024644, 2126056, 2126056, 2126056, 2126201, 2126056, 2126347, 2126056,
      2126493, 2126056, 2126639],
    ![3918083, 5828063, 6889050, 791694, 473850, 765450, 267980, 701298, 199454, 340880,
      104393, 38345, 1348796]]

/-- Definitional unfolding of `serranaCostOpen`. -/
theorem serranaCostOpen_def : serranaCostOpen =
    ![![16635197, 16635197, 16635197, 5032141, 5032141, 5032141, 5032141, 5032141, 5032141,
        5032141, 5032141, 5032141, 5032141],
      ![10807133, 10807133, 10807133, 3270877, 3270877, 3270877, 3270877, 3270877, 3270877,
        3270877, 3270877, 3270877, 3270877],
      ![7024644, 7024644, 7024644, 2126056, 2126056, 2126056, 2126201, 2126056, 2126347, 2126056,
        2126493, 2126056, 2126639],
      ![3918083, 5828063, 6889050, 791694, 473850, 765450, 267980, 701298, 199454, 340880,
        104393, 38345, 1348796]] := by
  rw [serranaCostOpen]

/-- Supply duration $\mathrm{length}_r$ (in days) per relief aid type from Table `sec:aid`. -/
def serranaAidLength : SerranaAid → ℕ := ![7, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `serranaAidLength`. -/
theorem serranaAidLength_def : serranaAidLength = ![7, 1, 1, 1, 1, 1] := by
  rw [serranaAidLength]

/-- Number of people $\mathrm{coverage}_r$ served by one unit of aid `r` from Table `sec:aid`. -/
def serranaAidCoverage : SerranaAid → ℕ := ![1, 4, 4, 4, 1, 1]

/-- Definitional unfolding of `serranaAidCoverage`. -/
theorem serranaAidCoverage_def : serranaAidCoverage = ![1, 4, 4, 4, 1, 1] := by
  rw [serranaAidCoverage]

/-- Unit storage volume $\rho_r$ (in $\mathrm{m}^3$) per relief aid type from Table `sec:aid`. -/
def serranaAidVol : SerranaAid → ℝ := ![0.005, 0.04, 0.04, 0.03, 0.03, 0.017]

/-- Definitional unfolding of `serranaAidVol`. -/
theorem serranaAidVol_def : serranaAidVol = ![0.005, 0.04, 0.04, 0.03, 0.03, 0.017] := by
  rw [serranaAidVol]

/-- Maximum prepositioning quantity $\theta^{\max}_r$ (in units) from Table `sec:aid`. -/
def serranaAidThetaMax : SerranaAid → ℝ := ![19691500, 188140, 188140, 188140, 752560, 752560]

/-- Definitional unfolding of `serranaAidThetaMax`. -/
theorem serranaAidThetaMax_def :
    serranaAidThetaMax = ![19691500, 188140, 188140, 188140, 752560, 752560] := by
  rw [serranaAidThetaMax]

/-- Unit prepositioning cost $c^{\mathrm{p}}_{rn}$ (in BRL) from Table `sec:aid`. -/
def serranaAidCostPrep : SerranaAid → ℝ := ![16, 261, 190, 142, 143, 238]

/-- Definitional unfolding of `serranaAidCostPrep`. -/
theorem serranaAidCostPrep_def : serranaAidCostPrep = ![16, 261, 190, 142, 143, 238] := by
  rw [serranaAidCostPrep]

/-- Pairwise road distances $\mathrm{dist}_{an}$ (in km) between municipality centroids from
Table `table:distance`. -/
def serranaDist : SerranaArea → SerranaArea → ℝ :=
  ![![0, 67.6, 77.1, 39.4, 92.4, 63.2, 55.4, 162, 85, 150, 117, 129, 80.4],
    ![67.6, 0, 127, 69.9, 143, 113, 40.1, 220, 93.9, 208, 168, 180, 69.4],
    ![77.1, 127, 0, 92.8, 22.5, 45.4, 119, 91.7, 84.4, 80.5, 47.3, 59.4, 126],
    ![39.4, 69.9, 92.8, 0, 103, 55.2, 27.4, 156, 34.1, 144, 111, 123, 47.2],
    ![92.4, 143, 22.5, 103, 0, 51.8, 129, 69.5, 92.2, 58.3, 25, 37.1, 134],
    ![63.2, 113, 45.4, 55.2, 51.8, 0, 81.3, 105, 41.2, 93.5, 60.3, 72.4, 82.8],
    ![55.4, 40.1, 119, 27.4, 129, 81.3, 0, 175, 49.6, 164, 135, 143, 24.5],
    ![162, 220, 91.7, 156, 69.5, 105, 175, 0, 126, 22.3, 49.6, 34.4, 167],
    ![85, 93.9, 84.4, 34.1, 92.2, 41.2, 49.6, 126, 0, 115, 85.5, 93.5, 50.6],
    ![150, 208, 80.5, 144, 58.3, 93.5, 164, 22.3, 115, 0, 36.4, 21.2, 156],
    ![117, 168, 47.3, 111, 25, 60.3, 135, 49.6, 85.5, 36.4, 0, 17.6, 127],
    ![129, 180, 59.4, 123, 37.1, 72.4, 143, 34.4, 93.5, 21.2, 17.6, 0, 135],
    ![80.4, 69.4, 126, 47.2, 134, 82.8, 24.5, 167, 50.6, 156, 127, 135, 0]]

/-- Definitional unfolding of `serranaDist`. -/
theorem serranaDist_def : serranaDist =
    ![![0, 67.6, 77.1, 39.4, 92.4, 63.2, 55.4, 162, 85, 150, 117, 129, 80.4],
      ![67.6, 0, 127, 69.9, 143, 113, 40.1, 220, 93.9, 208, 168, 180, 69.4],
      ![77.1, 127, 0, 92.8, 22.5, 45.4, 119, 91.7, 84.4, 80.5, 47.3, 59.4, 126],
      ![39.4, 69.9, 92.8, 0, 103, 55.2, 27.4, 156, 34.1, 144, 111, 123, 47.2],
      ![92.4, 143, 22.5, 103, 0, 51.8, 129, 69.5, 92.2, 58.3, 25, 37.1, 134],
      ![63.2, 113, 45.4, 55.2, 51.8, 0, 81.3, 105, 41.2, 93.5, 60.3, 72.4, 82.8],
      ![55.4, 40.1, 119, 27.4, 129, 81.3, 0, 175, 49.6, 164, 135, 143, 24.5],
      ![162, 220, 91.7, 156, 69.5, 105, 175, 0, 126, 22.3, 49.6, 34.4, 167],
      ![85, 93.9, 84.4, 34.1, 92.2, 41.2, 49.6, 126, 0, 115, 85.5, 93.5, 50.6],
      ![150, 208, 80.5, 144, 58.3, 93.5, 164, 22.3, 115, 0, 36.4, 21.2, 156],
      ![117, 168, 47.3, 111, 25, 60.3, 135, 49.6, 85.5, 36.4, 0, 17.6, 127],
      ![129, 180, 59.4, 123, 37.1, 72.4, 143, 34.4, 93.5, 21.2, 17.6, 0, 135],
      ![80.4, 69.4, 126, 47.2, 134, 82.8, 24.5, 167, 50.6, 156, 127, 135, 0]] := by
  rw [serranaDist]

/-- Elbow-selected cluster counts $(k_1, \dots, k_{18})$ per scenario for `GiniC` from
Section 4.1. -/
def serranaClusterCount : SerranaScenario → ℕ :=
  ![1, 1, 1, 2, 2, 3, 1, 3, 3, 3, 3, 3, 3, 2, 1, 2, 2, 3]

/-- Definitional unfolding of `serranaClusterCount`. -/
theorem serranaClusterCount_def :
    serranaClusterCount = ![1, 1, 1, 2, 2, 3, 1, 3, 3, 3, 3, 3, 3, 2, 1, 2, 2, 3] := by
  rw [serranaClusterCount]

/-- Complete two-stage stochastic humanitarian logistics problem instance for the Brazilian
Serrana region (`13` areas/locations, `4` facility sizes, `6` relief aids, `18` equiprobable
scenarios). -/
noncomputable def serranaProblem :
    ReliefProblem SerranaArea SerranaArea SerranaSize SerranaAid SerranaScenario where
  κResp := serranaCapResp
  cOpen := serranaCostOpen
  ρVol := serranaAidVol
  cPrep r _ := serranaAidCostPrep r
  θMin _ := 1
  θMax := serranaAidThetaMax
  cShip a n := (3.59 / 2.5) * serranaDist a n
  κVeh := 12
  ηPre := 26206190
  ηPost := 23415
  demand r a s :=
    (Nat.ceil (((serranaAidLength r : ℝ) / (serranaAidCoverage r : ℝ)) *
      (serranaVictims a s : ℝ)) : ℝ)
  prob _ := 1 / 18

/-- Definitional unfolding of `serranaProblem`. -/
theorem serranaProblem_def : serranaProblem = {
    κResp := serranaCapResp
    cOpen := serranaCostOpen
    ρVol := serranaAidVol
    cPrep := fun r _ ↦ serranaAidCostPrep r
    θMin := fun _ ↦ 1
    θMax := serranaAidThetaMax
    cShip := fun a n ↦ (3.59 / 2.5) * serranaDist a n
    κVeh := 12
    ηPre := 26206190
    ηPost := 23415
    demand := fun r a s ↦
      (Nat.ceil (((serranaAidLength r : ℝ) / (serranaAidCoverage r : ℝ)) *
        (serranaVictims a s : ℝ)) : ℝ)
    prob := fun _ ↦ 1 / 18 } := by
  rw [serranaProblem]

private lemma serrana_totalScenarioDemand_pos_of_victims {a : SerranaArea}
    {s : SerranaScenario} (hv : 0 < serranaVictims a s) :
    0 < serranaProblem.totalScenarioDemand s := by
  rw [ReliefProblem.totalScenarioDemand_apply]
  have hd : 0 < serranaProblem.demand 0 a s := by
    dsimp [serranaProblem, serranaAidLength, serranaAidCoverage]
    have hpos : (0 : ℝ) < ((7 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (serranaVictims a s : ℝ) := by
      have : (0 : ℝ) < (serranaVictims a s : ℝ) := Nat.cast_pos.mpr hv
      norm_num
      exact hv
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr hpos)
  have hsum_a : 0 < ∑ a' : SerranaArea, serranaProblem.demand 0 a' s :=
    Finset.sum_pos' (fun a' _ ↦ Nat.cast_nonneg _) ⟨a, Finset.mem_univ a, hd⟩
  exact Finset.sum_pos' (fun r _ ↦ Finset.sum_nonneg fun a' _ ↦ Nat.cast_nonneg _)
    ⟨0, Finset.mem_univ 0, hsum_a⟩

/-- The Serrana region case-study problem `serranaProblem` is well-posed. -/
theorem serranaProblem_isWellPosed : serranaProblem.IsWellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; dsimp [serranaProblem]; norm_num
  · dsimp [serranaProblem]; norm_num
  · dsimp [serranaProblem]; norm_num
  · intro r; fin_cases r <;> dsimp [serranaProblem, serranaAidVol] <;> norm_num
  · intro r a s; dsimp [serranaProblem]; exact Nat.cast_nonneg _
  · intro s
    fin_cases s
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 12) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 0) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 7) (by decide)
    · exact serrana_totalScenarioDemand_pos_of_victims (a := 1) (by decide)

/-- Non-trivial first-stage witness for `serranaProblem`: establish a small response facility
(`ℓ = 3`) at Macuco (`n = 11`, fixed cost BRL `38,345`, capacity `263` m³) and preposition `10`
units of water (`r = 0`, volume `0.05` m³, cost BRL `160`). -/
def serranaSampleFirstStage : FirstStageDecision SerranaSize SerranaAid SerranaArea where
  Y ℓ n := if ℓ = 3 ∧ n = 11 then 1 else 0
  P r n := if r = 0 ∧ n = 11 then 10 else 0

/-- Definitional unfolding of `serranaSampleFirstStage`. -/
theorem serranaSampleFirstStage_def : serranaSampleFirstStage = {
    Y := fun ℓ n ↦ if ℓ = 3 ∧ n = 11 then 1 else 0
    P := fun r n ↦ if r = 0 ∧ n = 11 then 10 else 0 } := by
  rw [serranaSampleFirstStage]

/-- `serranaSampleFirstStage` satisfies all mixed-integer first-stage constraints of
`serranaProblem`. -/
theorem serranaSampleFirstStage_feasible :
    serranaProblem.IsFirstStageFeasible serranaSampleFirstStage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 11
    · subst hn
      have hP : ∑ r : SerranaAid, serranaProblem.ρVol r * serranaSampleFirstStage.P r 11 =
          serranaProblem.ρVol 0 * 10 := by
        simp [serranaSampleFirstStage]
      have hY : ∑ ℓ : SerranaSize, serranaProblem.κResp ℓ 11 * serranaSampleFirstStage.Y ℓ 11 =
          serranaProblem.κResp 3 11 := by
        simp [serranaSampleFirstStage]
      rw [hP, hY]
      dsimp [serranaProblem, serranaAidVol, serranaCapResp]
      norm_num
    · have hP : ∑ r : SerranaAid, serranaProblem.ρVol r * serranaSampleFirstStage.P r n = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [serranaSampleFirstStage, hn]
      have hY : ∑ ℓ : SerranaSize, serranaProblem.κResp ℓ n * serranaSampleFirstStage.Y ℓ n = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ by simp [serranaSampleFirstStage, hn]
      rw [hP, hY]
  · intro r
    by_cases hr : r = 0
    · subst hr
      have hP : ∑ n : SerranaArea, serranaSampleFirstStage.P 0 n = 10 := by
        simp [serranaSampleFirstStage]
      rw [hP]
      dsimp [serranaProblem, serranaAidThetaMax]
      norm_num
    · have hP : ∑ n : SerranaArea, serranaSampleFirstStage.P r n = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by simp [serranaSampleFirstStage, hr]
      rw [hP]
      fin_cases r <;> dsimp [serranaProblem, serranaAidThetaMax] <;> norm_num
  · intro _ n
    by_cases hn : n = 11
    · subst hn
      have hY : ∑ ℓ : SerranaSize, serranaSampleFirstStage.Y ℓ 11 = 1 := by
        simp [serranaSampleFirstStage]
      have hP : ∑ r' : SerranaAid, serranaSampleFirstStage.P r' 11 = 10 := by
        simp [serranaSampleFirstStage]
      rw [hY, hP]
      dsimp [serranaProblem]
      norm_num
    · have hY : ∑ ℓ : SerranaSize, serranaSampleFirstStage.Y ℓ n = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ by simp [serranaSampleFirstStage, hn]
      have hP : ∑ r' : SerranaAid, serranaSampleFirstStage.P r' n = 0 :=
        Finset.sum_eq_zero fun r' _ ↦ by simp [serranaSampleFirstStage, hn]
      rw [hY, hP]
      simp
  · intro n
    by_cases hn : n = 11
    · subst hn; simp [serranaSampleFirstStage]
    · have hY : ∑ ℓ : SerranaSize, serranaSampleFirstStage.Y ℓ n = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ by simp [serranaSampleFirstStage, hn]
      rw [hY]; norm_num
  · have hP : ∑ r : SerranaAid, ∑ n : SerranaArea,
        serranaProblem.cPrep r n * serranaSampleFirstStage.P r n =
        serranaProblem.cPrep 0 11 * 10 := by
      rw [Finset.sum_eq_single 0]
      · simp [serranaSampleFirstStage]
      · intro r _ hr
        exact Finset.sum_eq_zero fun n _ ↦ by simp [serranaSampleFirstStage, hr]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hY : ∑ ℓ : SerranaSize, ∑ n : SerranaArea,
        serranaProblem.cOpen ℓ n * serranaSampleFirstStage.Y ℓ n =
        serranaProblem.cOpen 3 11 := by
      rw [Finset.sum_eq_single 3]
      · simp [serranaSampleFirstStage]
      · intro ℓ _ hℓ
        exact Finset.sum_eq_zero fun n _ ↦ by simp [serranaSampleFirstStage, hℓ]
      · intro h3; exact absurd (Finset.mem_univ _) h3
    rw [hP, hY]
    dsimp [serranaProblem, serranaAidCostPrep, serranaCostOpen]
    norm_num
  · intro ℓ n
    dsimp [serranaSampleFirstStage]
    split_ifs <;> simp
  · intro r n
    dsimp [serranaSampleFirstStage]
    split_ifs <;> norm_num

/-- Non-trivial second-stage allocation witness in the January 2011 Megadisaster scenario
(`s = 11`), serving `10 / 805` of Macuco's (`a = 11`) water (`r = 0`) demand from Macuco's
local facility (`n = 11`). -/
noncomputable def serranaSampleAllocation : SerranaAid → SerranaArea → SerranaArea → ℝ :=
  fun r a n ↦ if r = 0 ∧ a = 11 ∧ n = 11 then 10 / 805 else 0

/-- Definitional unfolding of `serranaSampleAllocation`. -/
theorem serranaSampleAllocation_def : serranaSampleAllocation =
    fun r a n ↦ if r = 0 ∧ a = 11 ∧ n = 11 then 10 / 805 else 0 := by
  ext r a n
  rw [serranaSampleAllocation]

private lemma serrana_demand_water_macuco_2011 :
    serranaProblem.demand 0 11 11 = 805 := by
  have hv : serranaVictims 11 11 = 115 := by decide
  dsimp [serranaProblem, serranaAidLength, serranaAidCoverage]
  rw [hv]
  norm_num

/-- `serranaSampleAllocation` is feasible in scenario `2011` (`s = 11`) relative to
`serranaSampleFirstStage`. -/
theorem serranaSampleAllocation_feasible :
    serranaProblem.IsScenarioAllocationFeasible serranaSampleFirstStage.P 11
      serranaSampleAllocation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r n
    by_cases hrn : r = 0 ∧ n = 11
    · rcases hrn with ⟨rfl, rfl⟩
      have hsum : ∑ a : SerranaArea, serranaSampleAllocation 0 a 11 * serranaProblem.demand 0 a 11 =
          (10 / 805 : ℝ) * serranaProblem.demand 0 11 11 := by
        rw [Finset.sum_eq_single 11]
        · simp [serranaSampleAllocation]
        · intro a _ ha; simp [serranaSampleAllocation, ha]
        · intro h11; exact absurd (Finset.mem_univ _) h11
      rw [hsum, serrana_demand_water_macuco_2011]
      dsimp [serranaSampleFirstStage]
      norm_num
    · have hsum : ∑ a : SerranaArea, serranaSampleAllocation r a n * serranaProblem.demand r a 11 =
          0 := Finset.sum_eq_zero fun a _ ↦ by
        simp only [serranaSampleAllocation, mul_eq_zero]
        left; split_ifs with h
        · exact False.elim (hrn ⟨h.1, h.2.2⟩)
        · rfl
      rw [hsum]
      dsimp [serranaSampleFirstStage]
      split_ifs <;> norm_num
  · intro r a
    by_cases hra : r = 0 ∧ a = 11
    · rcases hra with ⟨rfl, rfl⟩
      have hsum : ∑ n : SerranaArea, serranaSampleAllocation 0 11 n = 10 / 805 := by
        simp [serranaSampleAllocation]
      rw [hsum]; norm_num
    · have hsum : ∑ n : SerranaArea, serranaSampleAllocation r a n = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by
          dsimp [serranaSampleAllocation]; split_ifs with h
          · exact False.elim (hra ⟨h.1, h.2.1⟩)
          · rfl
      rw [hsum]; norm_num
  · have hship : ∑ r : SerranaAid, ∑ a : SerranaArea, ∑ n : SerranaArea,
        serranaProblem.cShip a n * (serranaProblem.ρVol r / serranaProblem.κVeh) *
          serranaProblem.demand r a 11 * serranaSampleAllocation r a n = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦
        Finset.sum_eq_zero fun n _ ↦ ?_
      dsimp [serranaSampleAllocation]
      split_ifs with h
      · rcases h with ⟨_, rfl, rfl⟩
        have hd0 : serranaDist 11 11 = 0 := by
          dsimp [serranaDist]; norm_num
        simp [serranaProblem, hd0]
      · simp
    rw [hship]
    dsimp [serranaProblem]
    norm_num
  · intro r a n
    dsimp [serranaSampleAllocation]
    split_ifs <;> norm_num

/-- `serranaSampleAllocation` achieves strictly positive overall effectiveness in scenario `2011`
(`s = 11`). -/
theorem serranaSampleAllocation_effectiveness_pos :
    0 < serranaProblem.effectiveness serranaSampleAllocation 11 := by
  rw [ReliefProblem.effectiveness_apply]
  have hterm : 0 < serranaProblem.demandFraction 0 11 11 * serranaSampleAllocation 0 11 11 := by
    rw [ReliefProblem.demandFraction_apply, serrana_demand_water_macuco_2011]
    have htot : 0 < serranaProblem.totalScenarioDemand 11 :=
      serranaProblem_isWellPosed.totalScenarioDemand_pos 11
    have hxs : serranaSampleAllocation 0 11 11 = 10 / 805 := by simp [serranaSampleAllocation]
    rw [hxs]
    positivity
  have hnonneg : ∀ r : SerranaAid, ∀ a : SerranaArea, ∀ n : SerranaArea,
      0 ≤ serranaProblem.demandFraction r a 11 * serranaSampleAllocation r a n := fun r a n ↦
    mul_nonneg (ReliefProblem.demandFraction_nonneg serranaProblem_isWellPosed r a 11)
      (serranaSampleAllocation_feasible.nonneg r a n)
  exact Finset.sum_pos' (fun r _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦
      hnonneg r a n)
    ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun n _ ↦ hnonneg 0 a n)
      ⟨11, Finset.mem_univ 11, Finset.sum_pos' (fun n _ ↦ hnonneg 0 11 n)
        ⟨11, Finset.mem_univ 11, hterm⟩⟩⟩

end SerranaCaseStudy

/-! ### Section 4.4: Post-Hoc Effectiveness and Gini Evaluation Formulas -/

section PostHocEvaluation

variable {N A L R S : Type*} [Fintype R] [Fintype A] [Fintype N]

/-- Step 1 of Section 4.4: post-hoc ranked area coverage
$X^{\mathrm{rank}}_{as'} = \sum_{r \in R, n \in N} u_{ras'} X^*_{rans'}$. -/
noncomputable def evalRankCoverage (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (a : A) (s : S) : ℝ :=
  prob.areaCoverage Xs a s

/-- Definitional unfolding of `evalRankCoverage`. -/
theorem evalRankCoverage_def (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) :
    evalRankCoverage prob Xs = fun a s ↦ prob.areaCoverage Xs a s := by
  ext a s
  rw [evalRankCoverage]

/-- Pointwise evaluation of `evalRankCoverage`. -/
@[simp, grind =]
theorem evalRankCoverage_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (a : A) (s : S) :
    evalRankCoverage prob Xs a s = prob.areaCoverage Xs a s := by
  rw [evalRankCoverage]

/-- Step 2 of Section 4.4: ascending ranked sequence $(Z^*_{1s'}, \dots, Z^*_{|A_{s'}|s'})$ of
active-area coverages in scenario `s`. -/
noncomputable def evalSortedRank (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : Fin (prob.activeAreas s).card → ℝ :=
  prob.sortedAreaCoverage Xs s

/-- Definitional unfolding of `evalSortedRank`. -/
theorem evalSortedRank_def (prob : ReliefProblem N A L R S) (Xs : R → A → N → ℝ) (s : S) :
    evalSortedRank prob Xs s = prob.sortedAreaCoverage Xs s := by
  rw [evalSortedRank]

/-- Pointwise evaluation of `evalSortedRank`. -/
@[simp, grind =]
theorem evalSortedRank_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) (j : Fin (prob.activeAreas s).card) :
    evalSortedRank prob Xs s j = prob.sortedAreaCoverage Xs s j := by
  rw [evalSortedRank]

/-- Step 3 (`\eqref{eq:G}`) of Section 4.4: post-hoc Gini coefficient evaluated directly from the
trapezoid cumulative-sum formula over `evalSortedRank` (totalized to `0` at zero demand). -/
noncomputable def evalScenarioGini (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  if h : 0 < (prob.activeAreas s).card ∧
      ∑ a ∈ prob.activeAreas s, evalRankCoverage prob Xs a s ≠ 0 then
    let Z := evalSortedRank prob Xs s
    let trap := Z ⟨0, h.1⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin (prob.activeAreas s).card ↦
        0 < j.val), ((∑ i : Fin (prob.activeAreas s).card with i.val < j.val, Z i) +
          (∑ i : Fin (prob.activeAreas s).card with i.val ≤ j.val, Z i))
    1 - trap / (((prob.activeAreas s).card : ℝ) *
      ∑ a ∈ prob.activeAreas s, evalRankCoverage prob Xs a s)
  else 0

/-- Definitional unfolding of `evalScenarioGini`. -/
theorem evalScenarioGini_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    evalScenarioGini prob Xs s =
      if h : 0 < (prob.activeAreas s).card ∧
          ∑ a ∈ prob.activeAreas s, evalRankCoverage prob Xs a s ≠ 0 then
        let Z := evalSortedRank prob Xs s
        let trap := Z ⟨0, h.1⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin (prob.activeAreas s).card ↦
            0 < j.val), ((∑ i : Fin (prob.activeAreas s).card with i.val < j.val, Z i) +
              (∑ i : Fin (prob.activeAreas s).card with i.val ≤ j.val, Z i))
        1 - trap / (((prob.activeAreas s).card : ℝ) *
          ∑ a ∈ prob.activeAreas s, evalRankCoverage prob Xs a s)
      else 0 := by
  rw [evalScenarioGini]

/-- Step 3 (`\eqref{eq:U}`) of Section 4.4: post-hoc scenario effectiveness
$U^*_{s'} = \sum_{a \in A} X^{\mathrm{rank}}_{as'}$. -/
noncomputable def evalScenarioEffectiveness (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) : ℝ :=
  ∑ a : A, evalRankCoverage prob Xs a s

/-- Definitional unfolding of `evalScenarioEffectiveness`. -/
theorem evalScenarioEffectiveness_def (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    evalScenarioEffectiveness prob Xs s = ∑ a : A, evalRankCoverage prob Xs a s := by
  rw [evalScenarioEffectiveness]

/-- Pointwise evaluation of `evalScenarioEffectiveness`. -/
@[simp, grind =]
theorem evalScenarioEffectiveness_apply (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    evalScenarioEffectiveness prob Xs s = ∑ a : A, evalRankCoverage prob Xs a s := by
  rw [evalScenarioEffectiveness]

/-- Equation `\eqref{eq:U}` agrees identically with `ReliefProblem.effectiveness`. -/
theorem evalScenarioEffectiveness_eq_effectiveness (prob : ReliefProblem N A L R S)
    (Xs : R → A → N → ℝ) (s : S) :
    evalScenarioEffectiveness prob Xs s = prob.effectiveness Xs s := by
  rw [evalScenarioEffectiveness_apply, prob.effectiveness_eq_sum_areaCoverage Xs s]
  rfl

/-- Equation `\eqref{eq:G}` agrees identically with `ReliefProblem.scenarioGini` on every scenario
of a well-posed instance (including the zero-effectiveness boundary case). -/
theorem evalScenarioGini_eq_scenarioGini [Fintype S] {prob : ReliefProblem N A L R S}
    (hwell : prob.IsWellPosed) (Xs : R → A → N → ℝ) (s : S) :
    evalScenarioGini prob Xs s = prob.scenarioGini Xs s := by
  have hsum_eq : ∑ a ∈ prob.activeAreas s, evalRankCoverage prob Xs a s =
      prob.effectiveness Xs s := by
    simp_rw [evalRankCoverage_apply]
    exact (ReliefProblem.effectiveness_eq_sum_activeAreas_areaCoverage hwell Xs s).symm
  have hcard : 0 < (prob.activeAreas s).card := ReliefProblem.activeAreas_card_pos hwell s
  rw [evalScenarioGini_def, ReliefProblem.scenarioGini_apply]
  split_ifs with h1 h2 h3
  · exfalso; apply h1.2; rw [hsum_eq]; exact h2
  · dsimp only
    rw [evalSortedRank_def, trapezoid_weighted_orderStat_sum h1.1 (prob.sortedAreaCoverage Xs s),
      hsum_eq, ReliefProblem.scenarioEquityUtility_apply]
    have hm_ne : ((prob.activeAreas s).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.1.ne'
    field_simp [hm_ne, h2]
  · rfl
  · exfalso; apply h1; rw [hsum_eq]; exact ⟨hcard, h3⟩

end PostHocEvaluation

/-! ### Source Discrepancy Counterexamples (`arXiv:2106.12686`, Sec. 3 & Sec. 4.2) -/

section SourceErrata

/-- Minimal 2-area, 1-location, 1-size, 1-aid, 1-scenario well-posed problem with unequal area
demands (`d_{0,0,0} = 1`, `d_{0,1,0} = 3`, so `equityUnitShare 0 0 = 1/4` and
`equityUnitShare 1 0 = 3/4`) exhibiting both typographical errata in `arXiv:2106.12686`. -/
def erratumExampleProblem : ReliefProblem (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  κResp _ _ := 10
  cOpen _ _ := 0
  ρVol _ := 1
  cPrep _ _ := 0
  θMin _ := 0
  θMax _ := 10
  cShip _ _ := 0
  κVeh := 1
  ηPre := 10
  ηPost := 10
  demand _ a _ := if a = 0 then 1 else 3
  prob _ := 1

/-- Definitional unfolding of `erratumExampleProblem`. -/
theorem erratumExampleProblem_def : erratumExampleProblem = {
    κResp := fun _ _ ↦ 10
    cOpen := fun _ _ ↦ 0
    ρVol := fun _ ↦ 1
    cPrep := fun _ _ ↦ 0
    θMin := fun _ ↦ 0
    θMax := fun _ ↦ 10
    cShip := fun _ _ ↦ 0
    κVeh := 1
    ηPre := 10
    ηPost := 10
    demand := fun _ a _ ↦ if a = 0 then 1 else 3
    prob := fun _ ↦ 1 } := by
  rw [erratumExampleProblem]

/-- `erratumExampleProblem` is well-posed. -/
theorem erratumExampleProblem_isWellPosed : erratumExampleProblem.IsWellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; dsimp [erratumExampleProblem]; norm_num
  · simp [erratumExampleProblem]
  · dsimp [erratumExampleProblem]; norm_num
  · intro _; dsimp [erratumExampleProblem]; norm_num
  · intro _ a _; dsimp [erratumExampleProblem]; split_ifs <;> norm_num
  · intro _
    simp [ReliefProblem.totalScenarioDemand_apply, erratumExampleProblem, Fin.sum_univ_two]
    norm_num

/-- Feasible first-stage decision for `erratumExampleProblem` opening the single facility and
prepositioning `4` units (enough to cover 100% of demand). -/
def erratumExampleFirstStage : FirstStageDecision (Fin 1) (Fin 1) (Fin 1) where
  Y _ _ := 1
  P _ _ := 4

/-- `erratumExampleFirstStage` is mixed-integer first-stage feasible for `erratumExampleProblem`. -/
theorem erratumExampleFirstStage_feasible :
    erratumExampleProblem.IsFirstStageFeasible erratumExampleFirstStage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [erratumExampleProblem, erratumExampleFirstStage]; norm_num
  · intro _; simp [erratumExampleProblem, erratumExampleFirstStage]; norm_num
  · intro _ _; simp [erratumExampleProblem, erratumExampleFirstStage]
  · intro _; simp [erratumExampleFirstStage]
  · simp [erratumExampleProblem, erratumExampleFirstStage]
  · intro _ _; exact Or.inr rfl
  · intro _ _; dsimp [erratumExampleFirstStage]; norm_num

/-- Proportional allocation covering `1 / 2` of each area's demand in `erratumExampleProblem`,
giving `areaCoverage = 1 / 8 = (1 / 2) * equityUnitShare 0 0` at area `0` and
`areaCoverage = 3 / 8 = (1 / 2) * equityUnitShare 1 0` at area `1`. -/
noncomputable def erratumProportionalAllocation : Fin 1 → Fin 2 → Fin 1 → ℝ :=
  fun _ _ _ ↦ 1 / 2

/-- `erratumProportionalAllocation` is second-stage feasible for `erratumExampleFirstStage`. -/
theorem erratumProportionalAllocation_feasible :
    erratumExampleProblem.IsScenarioAllocationFeasible erratumExampleFirstStage.P 0
      erratumProportionalAllocation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _
    simp [erratumExampleProblem, erratumExampleFirstStage, erratumProportionalAllocation,
      Fin.sum_univ_two]
    norm_num
  · intro _ _; simp [erratumProportionalAllocation]; norm_num
  · simp [erratumExampleProblem, erratumProportionalAllocation]
  · intro _ _ _; dsimp [erratumProportionalAllocation]; norm_num

private lemma erratumExampleProblem_activeAreas_eq :
    erratumExampleProblem.activeAreas 0 = Finset.univ := by
  ext a
  fin_cases a <;> simp [ReliefProblem.mem_activeAreas_iff, erratumExampleProblem]

private lemma erratumExampleProblem_card_activeAreas :
    (erratumExampleProblem.activeAreas 0).card = 2 := by
  rw [erratumExampleProblem_activeAreas_eq]
  simp

private lemma erratumExampleProblem_equityUnitShare_zero :
    erratumExampleProblem.equityUnitShare 0 0 = 1 / 4 := by
  rw [ReliefProblem.equityUnitShare_eq_sum_demandFraction erratumExampleProblem_isWellPosed]
  simp [ReliefProblem.demandFraction_apply, ReliefProblem.totalScenarioDemand_apply,
    erratumExampleProblem, Fin.sum_univ_two]
  norm_num

private lemma erratumExampleProblem_equityUnitShare_one :
    erratumExampleProblem.equityUnitShare 1 0 = 3 / 4 := by
  rw [ReliefProblem.equityUnitShare_eq_sum_demandFraction erratumExampleProblem_isWellPosed]
  simp [ReliefProblem.demandFraction_apply, ReliefProblem.totalScenarioDemand_apply,
    erratumExampleProblem, Fin.sum_univ_two]
  norm_num

private lemma erratumProportional_areaCoverage_zero :
    erratumExampleProblem.areaCoverage erratumProportionalAllocation 0 0 = 1 / 8 := by
  simp [ReliefProblem.areaCoverage_apply, ReliefProblem.demandFraction_apply,
    ReliefProblem.totalScenarioDemand_apply, erratumExampleProblem,
    erratumProportionalAllocation, Fin.sum_univ_two]
  norm_num

private lemma erratumProportional_areaCoverage_one :
    erratumExampleProblem.areaCoverage erratumProportionalAllocation 1 0 = 3 / 8 := by
  simp [ReliefProblem.areaCoverage_apply, ReliefProblem.demandFraction_apply,
    ReliefProblem.totalScenarioDemand_apply, erratumExampleProblem,
    erratumProportionalAllocation, Fin.sum_univ_two]
  norm_num

private lemma erratumProportional_effectiveness :
    erratumExampleProblem.effectiveness erratumProportionalAllocation 0 = 1 / 2 := by
  rw [erratumExampleProblem.effectiveness_eq_sum_areaCoverage, Fin.sum_univ_two,
    erratumProportional_areaCoverage_zero, erratumProportional_areaCoverage_one]
  norm_num

/-- **Erratum 1 (Section 3, ``)**: Whenever both active areas in `erratumExampleProblem`
receive strictly positive coverage, no binary ranking matrix `Os` can satisfy the printed
unsummed nonlinear constraint `IsLiteralNonlinearRanked` (since each active area `a` would have
to occupy rank `1` simultaneously, contradicting `∑_{a ∈ A_s} O_{a,1,s} = 1`). -/
theorem erratum_literal_nonlinear_ranking_infeasible
    (Xs : Fin 1 → Fin 2 → Fin 1 → ℝ)
    (hcov : ∀ a ∈ erratumExampleProblem.activeAreas 0,
      0 < erratumExampleProblem.areaCoverage Xs a 0)
    (Os : Fin 2 → Fin (erratumExampleProblem.activeAreas 0).card → ℝ)
    (hOs : erratumExampleProblem.IsScenarioBinaryRanked 0 Os) :
    ¬ erratumExampleProblem.IsLiteralNonlinearRanked Xs 0 Os := by
  intro hlit
  have hcard : (erratumExampleProblem.activeAreas 0).card = 2 :=
    erratumExampleProblem_card_activeAreas
  let j₀ : Fin (erratumExampleProblem.activeAreas 0).card := ⟨0, by omega⟩
  let j₁ : Fin (erratumExampleProblem.activeAreas 0).card := ⟨1, by omega⟩
  have hj01 : j₀.val + 1 < (erratumExampleProblem.activeAreas 0).card := j₁.isLt
  have hj1_eq : (⟨j₀.val + 1, hj01⟩ : Fin (erratumExampleProblem.activeAreas 0).card) = j₁ :=
    Fin.ext rfl
  have hsum_ranks : ∀ a : Fin 2, Os a j₀ + Os a j₁ = 1 := fun a ↦ by
    have ha : a ∈ erratumExampleProblem.activeAreas 0 := by
      rw [erratumExampleProblem_activeAreas_eq]; exact Finset.mem_univ a
    have hrow := hOs.1 a ha
    have huniv : (Finset.univ : Finset (Fin (erratumExampleProblem.activeAreas 0).card)) =
        {j₀, j₁} := by
      ext j
      have hjlt : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt hcard
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Fin.ext_iff, j₀, j₁]
      omega
    have hne : j₀ ≠ j₁ := by simp [Fin.ext_iff, j₀, j₁]
    rw [huniv, Finset.sum_pair hne] at hrow
    exact hrow
  have hrank_one : ∀ a : Fin 2, Os a j₁ = 1 := fun a ↦ by
    have ha : a ∈ erratumExampleProblem.activeAreas 0 := by
      rw [erratumExampleProblem_activeAreas_eq]; exact Finset.mem_univ a
    have hca : 0 < erratumExampleProblem.areaCoverage Xs a 0 := hcov a ha
    have hineq := hlit a ha j₀ hj01
    rw [hj1_eq] at hineq
    rcases hOs.2.2 a ha j₁ with h0 | h1
    · have h0' : Os a j₀ = 1 := by linarith [hsum_ranks a]
      rw [h0, h0'] at hineq
      linarith
    · exact h1
  have hcol := hOs.2.1 j₁
  rw [erratumExampleProblem_activeAreas_eq, Fin.sum_univ_two, hrank_one 0, hrank_one 1] at hcol
  norm_num at hcol

/-- Specialization of `erratum_literal_nonlinear_ranking_infeasible` to the feasible proportional
allocation `erratumProportionalAllocation`. -/
theorem erratum_proportional_literal_ranking_infeasible
    (Os : Fin 2 → Fin (erratumExampleProblem.activeAreas 0).card → ℝ)
    (hOs : erratumExampleProblem.IsScenarioBinaryRanked 0 Os) :
    ¬ erratumExampleProblem.IsLiteralNonlinearRanked erratumProportionalAllocation 0 Os := by
  refine erratum_literal_nonlinear_ranking_infeasible erratumProportionalAllocation (fun a _ ↦ ?_)
    Os hOs
  fin_cases a
  · change 0 < erratumExampleProblem.areaCoverage erratumProportionalAllocation 0 0
    rw [erratumProportional_areaCoverage_zero]; norm_num
  · change 0 < erratumExampleProblem.areaCoverage erratumProportionalAllocation 1 0
    rw [erratumProportional_areaCoverage_one]; norm_num

/-- Identity permutation matrix on `Fin 2 × Fin (erratumExampleProblem.activeAreas 0).card`,
assigning area `0` (coverage `1/8`) to rank `0` and area `1` (coverage `3/8`) to rank `1`. -/
def erratumExampleRanking : Fin 2 → Fin (erratumExampleProblem.activeAreas 0).card → ℝ :=
  fun a j ↦ if a.val = j.val then 1 else 0

/-- `erratumExampleRanking` is a valid binary ranking matrix on
`erratumExampleProblem.activeAreas 0`. -/
theorem erratumExampleRanking_isBinaryRanked :
    erratumExampleProblem.IsScenarioBinaryRanked 0 erratumExampleRanking := by
  have hcard : (erratumExampleProblem.activeAreas 0).card = 2 :=
    erratumExampleProblem_card_activeAreas
  let j₀ : Fin (erratumExampleProblem.activeAreas 0).card := ⟨0, by omega⟩
  let j₁ : Fin (erratumExampleProblem.activeAreas 0).card := ⟨1, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (erratumExampleProblem.activeAreas 0).card)) =
      {j₀, j₁} := by
    ext j
    have hjlt : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt hcard
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, j₀, j₁]
    omega
  have hne : j₀ ≠ j₁ := by simp [Fin.ext_iff, j₀, j₁]
  refine ⟨fun a _ ↦ ?_, fun j ↦ ?_, fun a _ j ↦ ?_⟩
  · rw [huniv, Finset.sum_pair hne]
    fin_cases a <;> simp [erratumExampleRanking, j₀, j₁]
  · rw [erratumExampleProblem_activeAreas_eq, Fin.sum_univ_two]
    have hjlt : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt hcard
    have hj : j = j₀ ∨ j = j₁ := by
      simp only [Fin.ext_iff, j₀, j₁]; omega
    rcases hj with rfl | rfl <;> simp [erratumExampleRanking, j₀, j₁]
  · dsimp [erratumExampleRanking]; split_ifs <;> simp

/-- Under the repaired summed nonlinear ranking constraint `IsSummedNonlinearRanked`, the
feasible proportional allocation `erratumProportionalAllocation` admits the valid binary ranking
`erratumExampleRanking`. -/
theorem erratum_proportional_summed_ranking_feasible :
    erratumExampleProblem.IsSummedNonlinearRanked erratumProportionalAllocation 0
      erratumExampleRanking := by
  intro j hj
  have hcard : (erratumExampleProblem.activeAreas 0).card = 2 :=
    erratumExampleProblem_card_activeAreas
  have hj_lt : j.val + 1 < 2 := Nat.lt_of_lt_of_eq hj hcard
  have hj0 : j.val = 0 := by omega
  have hsum_univ : ∀ f : Fin 2 → ℝ, ∑ a ∈ erratumExampleProblem.activeAreas 0, f a = f 0 + f 1 :=
    fun f ↦ by rw [erratumExampleProblem_activeAreas_eq, Fin.sum_univ_two]
  have hterm0 : ∑ a ∈ erratumExampleProblem.activeAreas 0,
      erratumExampleProblem.areaCoverage erratumProportionalAllocation a 0 *
        erratumExampleRanking a j = 1 / 8 := by
    rw [hsum_univ, erratumProportional_areaCoverage_zero, erratumProportional_areaCoverage_one]
    simp [erratumExampleRanking, hj0]
  have hterm1 : ∑ a ∈ erratumExampleProblem.activeAreas 0,
      erratumExampleProblem.areaCoverage erratumProportionalAllocation a 0 *
        erratumExampleRanking a ⟨j.val + 1, hj⟩ = 3 / 8 := by
    rw [hsum_univ, erratumProportional_areaCoverage_zero, erratumProportional_areaCoverage_one]
    simp [erratumExampleRanking, hj0]
  rw [hterm0, hterm1]
  norm_num

/-- **Erratum 2 (Section 4.2, ``)**: At the perfectly proportional
allocation `erratumProportionalAllocation` (`areaCoverage = (1 / 2) * equityUnitShare`), the
repaired Mandell (1991) index `mandellGiniRepaired` vanishes identically, whereas the printed
formula `mandellGiniPrinted` (with repeated $\rho_{a's}$) is strictly positive (`3 / 8`). -/
theorem erratum_mandell_printed_nonzero_at_proportional :
    erratumExampleProblem.mandellGiniRepaired erratumProportionalAllocation 0 = 0 ∧
      0 < erratumExampleProblem.mandellGiniPrinted erratumProportionalAllocation 0 := by
  have hfilter0 : (Finset.univ.filter fun a' : Fin 2 ↦ (0 : Fin 2) < a') = {1} := by
    ext a'; fin_cases a' <;> simp
  have hfilter1 : (Finset.univ.filter fun a' : Fin 2 ↦ (1 : Fin 2) < a') = ∅ := by
    ext a'; fin_cases a' <;> simp
  constructor
  · rw [ReliefProblem.mandellGiniRepaired_apply, Fin.sum_univ_two, hfilter0, hfilter1]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [erratumExampleProblem_equityUnitShare_zero, erratumExampleProblem_equityUnitShare_one,
      erratumProportional_areaCoverage_zero, erratumProportional_areaCoverage_one]
    norm_num
  · rw [ReliefProblem.mandellGiniPrinted_apply, Fin.sum_univ_two, hfilter0, hfilter1]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    rw [erratumExampleProblem_equityUnitShare_one, erratumProportional_areaCoverage_zero,
      erratumProportional_areaCoverage_one, erratumProportional_effectiveness]
    norm_num

end SourceErrata

end Papers.arxiv_2106_12686
