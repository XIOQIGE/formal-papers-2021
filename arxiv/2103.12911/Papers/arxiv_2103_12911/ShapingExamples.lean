module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2103_12911.SocialShaping

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadratic Social Shaping Benchmarks and Counterexamples

Formalization of the Section 3 statement-discrepancy counterexamples and the Section 5.1
four-agent and three-agent quadratic numerical benchmarks from Yijun Chen, Razibul Islam,
Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
*"Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems"*
(`arXiv:2103.12911v1`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_12911`:

- **Section 3 statement-discrepancy counterexamples**:
  `not_unique_quadraticAllocation_of_zero_curvature`,
  `not_unique_and_not_resilient_quadraticPrice_of_zero_capacity`,
  `example3_refutes_transposed_antitonicity`.
- **Section 5.1 Example 2 (four-agent quadratic benchmark)**:
  `example2Curvature`, `example2Valuation1`, `example2Valuation2`, `example2Resource30`,
  `quadraticEquilibriumPrice_example2_neg`,
  `staticTradeCompetitiveEquilibrium_example2_price_zero`,
  `quadraticEquilibriumPrice_example2_anti_supply`, `quadraticEquilibriumPrice_example2_lt`.
- **Section 5.1 Example 3 (three-agent social shaping benchmark)**:
  `example3Resource`, `example3Curvature`, `example3Valuation`,
  `example3_mem_shapingParameterSet`, `quadraticEquilibriumPrice_example3_bounds`,
  `quadraticEquilibriumPrice_example3_curvature_bounds`.

## Source correspondence

- Section 3 (``): sharpness counterexamples documenting the repaired hypotheses
  in Assumption 1 (`line 341`), `` (`line 356`), and Theorem 3 (``,
  `lines 362–418`).
- Section 5.1 (``): Example 2 (`lines 590–612`, comparing negative MAS-SALD
  equilibrium prices at high capacity against nonnegative MAS-SALTD prices and verifying
  valuation monotonicity and capacity antitonicity) and Example 3 (`lines 619–644`, verifying
  membership in `\mathscr{S}_\ast` and equilibrium price bounds below `21 ≤ 42`).
-/

public section

namespace Papers.arxiv_2103_12911

/-! ### Sharpness and statement-discrepancy counterexamples -/

/-- On two agents with `a = 1` (`∑ i, a i = 2 > 0`), `b = 0` (`∀ i, 0 ≤ b i`), and `k = 1`
(`∀ i, 0 ≤ k i`), `quadraticUtility k b` fails to be strictly concave on `[0, ∞)` and the distinct
allocations `![0, 2] ≠ ![2, 0]` both form competitive equilibria at `lam = 1`, showing that
strict curvature `0 < b i` is required for allocation uniqueness. -/
theorem not_unique_quadraticAllocation_of_zero_curvature :
    let a : Fin 2 → ℝ := 1
    let k : Fin 2 → ℝ := 1
    let b : Fin 2 → ℝ := 0
    0 < ∑ i : Fin 2, a i ∧ (∀ i : Fin 2, 0 ≤ b i) ∧ (∀ i : Fin 2, 0 ≤ k i) ∧
      ¬ StrictConcaveOn ℝ (Set.Ici 0) (quadraticUtility k b 0) ∧
      (![(0 : ℝ), 2] ≠ ![(2 : ℝ), 0]) ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a 1 ![(0 : ℝ), 2] ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a 1 ![(2 : ℝ), 0] := by
  refine ⟨by norm_num, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro hsc
    have hlt := hsc.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, quadraticUtility_apply, Pi.zero_apply, Pi.one_apply] at hlt
    norm_num at hlt
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · rw [isStaticLoadCompetitiveEquilibrium_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i <;>
      exact ⟨by norm_num, fun xi _ ↦ by
        simp only [staticLoadPayoff_apply, quadraticUtility_apply, Pi.zero_apply, Pi.one_apply]
        linarith⟩
  · rw [isStaticLoadCompetitiveEquilibrium_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i <;>
      exact ⟨by norm_num, fun xi _ ↦ by
        simp only [staticLoadPayoff_apply, quadraticUtility_apply, Pi.zero_apply, Pi.one_apply]
        linarith⟩

/-- On two agents with strictly positive parameters `b = 4`, `k = 40`, and
`(40, 40, 4, 4) ∈ shapingParameterSet 2 0 42`, zero aggregate capacity `C = 0` — both for balanced
nonzero endowments `a = ![1, -1]` and for nonnegative zero endowments `a = 0` — admits distinct
competitive equilibrium prices `lam = 40` and `lam = 50` at allocation `x = 0`, with `50 > 42`
violating social resilience. -/
theorem not_unique_and_not_resilient_quadraticPrice_of_zero_capacity :
    let k : Fin 2 → ℝ := fun _ ↦ 40
    let b : Fin 2 → ℝ := fun _ ↦ 4
    (∀ i : Fin 2, 0 < b i) ∧ (∀ i : Fin 2, 0 < k i) ∧
      ((40 : ℝ), 40, 4, 4) ∈ shapingParameterSet (Fintype.card (Fin 2)) 0 42 ∧
      IsSociallyAdmissible 40 40 4 4 k b ∧
      (![(1 : ℝ), -1] ≠ 0) ∧ (∑ i : Fin 2, ![(1 : ℝ), -1] i = 0) ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) ![(1 : ℝ), -1] 40 0 ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) ![(1 : ℝ), -1] 50 0 ∧
      (∀ i : Fin 2, 0 ≤ (0 : Fin 2 → ℝ) i) ∧ (∑ i : Fin 2, (0 : Fin 2 → ℝ) i = 0) ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) 0 40 0 ∧
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) 0 50 0 ∧
      ((40 : ℝ) ≠ 50) ∧ ¬ ((50 : ℝ) ≤ 42) := by
  intro k b
  have hb : ∀ i : Fin 2, 0 < b i := fun _ ↦ by norm_num [b]
  have hce (a : Fin 2 → ℝ) (ha : ∑ i : Fin 2, a i = 0) {lam : ℝ} (hlam : 40 ≤ lam) :
      IsStaticLoadCompetitiveEquilibrium (quadraticUtility k b) a lam 0 := by
    rw [isStaticLoadCompetitiveEquilibrium_quadraticUtility_iff_max hb]
    have hmax (i : Fin 2) : max 0 ((k i - lam) / b i) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by dsimp only [k]; linarith) (by norm_num [b]))
    exact ⟨fun i ↦ (hmax i).symm, by simp [hmax, ha]⟩
  refine ⟨hb, fun _ ↦ by norm_num [k], ?_, ?_, ?_, by simp,
    hce _ (by simp) le_rfl, hce _ (by simp) (by norm_num),
    fun _ ↦ le_rfl, by simp,
    hce _ (by simp) le_rfl, hce _ (by simp) (by norm_num),
    by norm_num, by norm_num⟩
  · rw [mem_shapingParameterSet_iff]
    norm_num
  · rw [isSociallyAdmissible_iff]
    intro _
    norm_num [k, b]
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0

/-! ### Four-agent quadratic benchmark (Example 2) -/

/-- Curvature vector `(2, 5, 3, 4)` of the four-agent quadratic benchmark. -/
def example2Curvature : Fin 4 → ℝ := ![2, 5, 3, 4]

lemma example2Curvature_def : example2Curvature = ![(2 : ℝ), 5, 3, 4] := by rfl

/-- First marginal valuation vector `(21, 17, 23, 13)` (`PM.1`) of the four-agent quadratic
benchmark. -/
def example2Valuation1 : Fin 4 → ℝ := ![21, 17, 23, 13]

lemma example2Valuation1_def : example2Valuation1 = ![(21 : ℝ), 17, 23, 13] := by rfl

/-- Second marginal valuation vector `(25, 22, 24, 14)` (`PM.2`) of the four-agent quadratic
benchmark. -/
def example2Valuation2 : Fin 4 → ℝ := ![25, 22, 24, 14]

lemma example2Valuation2_def : example2Valuation2 = ![(25 : ℝ), 22, 24, 14] := by rfl

/-- Symmetric four-agent endowment `(15 / 2, 15 / 2, 15 / 2, 15 / 2)` with aggregate resource
capacity `C = 30 ∈ (0, 40)`. -/
noncomputable def example2Resource30 : Fin 4 → ℝ := ![15 / 2, 15 / 2, 15 / 2, 15 / 2]

lemma example2Resource30_def :
    example2Resource30 = ![(15 : ℝ) / 2, 15 / 2, 15 / 2, 15 / 2] := by rfl

/-- At aggregate capacity `C = 30 ∈ (0, 40)`, the four-agent MAS-SALD equilibrium price for
`(example2Valuation1, example2Curvature)` equals `-311 / 77 < 0`, whereas every MAS-SALTD
competitive equilibrium price for the same economy is nonnegative. -/
theorem quadraticEquilibriumPrice_example2_neg :
    ∑ i : Fin 4, example2Resource30 i = 30 ∧
      quadraticEquilibriumPrice example2Resource30 example2Valuation1 example2Curvature =
        -311 / 77 ∧
      quadraticEquilibriumPrice example2Resource30 example2Valuation1 example2Curvature < 0 ∧
      ∀ lam : ℝ, ∀ x e : Fin 4 → ℝ,
        IsStaticTradeCompetitiveEquilibrium
          (quadraticUtility example2Valuation1 example2Curvature) example2Resource30 lam x e →
          0 ≤ lam := by
  have hsum : ∑ i : Fin 4, example2Resource30 i = 30 := by
    simp [Fin.sum_univ_four, example2Resource30]
    norm_num
  have hb : ∀ i : Fin 4, 0 < example2Curvature i := fun i ↦ by
    fin_cases i <;> norm_num [example2Curvature]
  have hcf : (∑ j : Fin 4, example2Valuation1 j / example2Curvature j -
      ∑ j : Fin 4, example2Resource30 j) / (∑ j : Fin 4, 1 / example2Curvature j) = -311 / 77 := by
    simp [Fin.sum_univ_four, example2Valuation1, example2Curvature, example2Resource30]
    norm_num
  have hprice : quadraticEquilibriumPrice example2Resource30 example2Valuation1 example2Curvature =
      -311 / 77 := by
    rw [quadraticEquilibriumPrice_eq_closedForm (by linarith) hb (fun i ↦ ?_), hcf]
    rw [hcf]
    fin_cases i <;> norm_num [example2Valuation1]
  refine ⟨hsum, hprice, by linarith, fun lam x e htrade ↦
    nonneg_price_of_staticTradeCompetitiveEquilibrium htrade⟩

/-- At aggregate capacity `C = 30`, the four-agent MAS-SALTD model for `(PM.1)` admits a
competitive equilibrium at price `0`, and every MAS-SALTD competitive equilibrium price for this
economy equals `0` (`max 0 (-311 / 77) = 0`). -/
theorem staticTradeCompetitiveEquilibrium_example2_price_zero :
    (∃ x e : Fin 4 → ℝ,
      IsStaticTradeCompetitiveEquilibrium
        (quadraticUtility example2Valuation1 example2Curvature) example2Resource30 0 x e) ∧
      ∀ lam : ℝ, ∀ x e : Fin 4 → ℝ,
        IsStaticTradeCompetitiveEquilibrium
          (quadraticUtility example2Valuation1 example2Curvature) example2Resource30 lam x e →
          lam = 0 := by
  obtain ⟨hsum, hprice, _, _⟩ := quadraticEquilibriumPrice_example2_neg
  have ha : 0 < ∑ i : Fin 4, example2Resource30 i := by linarith
  have hb : ∀ i : Fin 4, 0 < example2Curvature i := fun i ↦ by
    fin_cases i <;> norm_num [example2Curvature]
  have hmax : max 0
      (quadraticEquilibriumPrice example2Resource30 example2Valuation1 example2Curvature) = 0 := by
    rw [hprice]
    norm_num
  refine ⟨?_, fun lam x e hce ↦ ?_⟩
  · simpa only [hmax] using
      exists_staticTradeCompetitiveEquilibrium_quadratic_max_price
        (k := example2Valuation1) ha hb
  · rw [price_eq_max_zero_of_staticTradeCompetitiveEquilibrium_quadratic ha hb hce, hmax]

/-- For every four-agent endowment `a : Fin 4 → ℝ` with `0 < ∑ i, a i`, shifting valuations from
`example2Valuation1` (`PM.1`) to `example2Valuation2` (`PM.2`) strictly increases the MAS-SALD
competitive equilibrium price. -/
theorem quadraticEquilibriumPrice_example2_lt {a : Fin 4 → ℝ} (ha : 0 < ∑ i : Fin 4, a i) :
    quadraticEquilibriumPrice a example2Valuation1 example2Curvature <
      quadraticEquilibriumPrice a example2Valuation2 example2Curvature := by
  refine quadraticEquilibriumPrice_lt_of_forall_lt ha (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> norm_num [example2Curvature]
  · fin_cases i <;> norm_num [example2Valuation1, example2Valuation2]

/-- For any four-agent endowments `a₁, a₂ : Fin 4 → ℝ` with `0 < ∑ i, a₁ i ≤ ∑ i, a₂ i`, both the
MAS-SALD and MAS-SALTD competitive equilibrium prices for `(PM.1)` and `(PM.2)` are antitone in
aggregate capacity. -/
theorem quadraticEquilibriumPrice_example2_anti_supply {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : 0 < ∑ i : Fin 4, a₁ i) (ha₁₂ : ∑ i : Fin 4, a₁ i ≤ ∑ i : Fin 4, a₂ i) :
    quadraticEquilibriumPrice a₂ example2Valuation1 example2Curvature ≤
        quadraticEquilibriumPrice a₁ example2Valuation1 example2Curvature ∧
      max 0 (quadraticEquilibriumPrice a₂ example2Valuation1 example2Curvature) ≤
        max 0 (quadraticEquilibriumPrice a₁ example2Valuation1 example2Curvature) ∧
      quadraticEquilibriumPrice a₂ example2Valuation2 example2Curvature ≤
        quadraticEquilibriumPrice a₁ example2Valuation2 example2Curvature ∧
      max 0 (quadraticEquilibriumPrice a₂ example2Valuation2 example2Curvature) ≤
        max 0 (quadraticEquilibriumPrice a₁ example2Valuation2 example2Curvature) := by
  have hb : ∀ i : Fin 4, 0 < example2Curvature i := fun i ↦ by
    fin_cases i <;> norm_num [example2Curvature]
  exact ⟨quadraticEquilibriumPrice_anti_supply ha₁ ha₁₂ hb,
    max_zero_quadraticEquilibriumPrice_anti_supply ha₁ ha₁₂ hb,
    quadraticEquilibriumPrice_anti_supply ha₁ ha₁₂ hb,
    max_zero_quadraticEquilibriumPrice_anti_supply ha₁ ha₁₂ hb⟩

/-! ### Three-agent social shaping benchmark (Example 3) -/

/-- Three-agent resource endowment `(6, 6, 6)` with aggregate capacity `C = 18` for the social
shaping benchmark. -/
def example3Resource : Fin 3 → ℝ := ![6, 6, 6]

lemma example3Resource_def : example3Resource = ![(6 : ℝ), 6, 6] := by rfl

/-- Fixed curvature vector `(4, 5, 6)` of the three-agent social shaping benchmark. -/
def example3Curvature : Fin 3 → ℝ := ![4, 5, 6]

lemma example3Curvature_def : example3Curvature = ![(4 : ℝ), 5, 6] := by rfl

/-- Fixed valuation vector `(44, 46, 48)` of the three-agent curvature-variation benchmark. -/
def example3Valuation : Fin 3 → ℝ := ![44, 46, 48]

lemma example3Valuation_def : example3Valuation = ![(44 : ℝ), 46, 48] := by rfl

/-- The bound tuple `(40, 50, 4, 6)` belongs to `shapingParameterSet 3 18 42` for the three-agent
benchmark with capacity `C = 18` and price ceiling `lamDag = 42`. -/
theorem example3_mem_shapingParameterSet :
    ((40 : ℝ), 50, 4, 6) ∈ shapingParameterSet 3 18 42 := by
  rw [mem_shapingParameterSet_iff]
  norm_num

/-- On the three-agent social shaping benchmark (`C = 18`, `lamDag = 42`, `b = ![4, 5, 6]`),
socially admissible valuations `k' = ![40, 40, 40]` and `k = ![50, 50, 50]` satisfy
`∀ i, k' i ≤ k i` while yielding exact equilibrium prices `400 / 37` and `770 / 37`, refuting the
transposed antitonicity inequality `quadraticEquilibriumPrice a k b ≤
quadraticEquilibriumPrice a k' b`. -/
theorem example3_refutes_transposed_antitonicity :
    let k' : Fin 3 → ℝ := ![40, 40, 40]
    let k : Fin 3 → ℝ := ![50, 50, 50]
    0 < ∑ i : Fin 3, example3Resource i ∧
      ((40 : ℝ), 50, 4, 6) ∈
        shapingParameterSet (Fintype.card (Fin 3)) (∑ i : Fin 3, example3Resource i) 42 ∧
      IsSociallyAdmissible 40 50 4 6 k' example3Curvature ∧
      IsSociallyAdmissible 40 50 4 6 k example3Curvature ∧
      (∀ i : Fin 3, k' i ≤ k i) ∧
      quadraticEquilibriumPrice example3Resource k' example3Curvature = 400 / 37 ∧
      quadraticEquilibriumPrice example3Resource k example3Curvature = 770 / 37 ∧
      ¬ (quadraticEquilibriumPrice example3Resource k example3Curvature ≤
          quadraticEquilibriumPrice example3Resource k' example3Curvature) := by
  intro k' k
  have hsum : ∑ i : Fin 3, example3Resource i = 18 := by
    simp [Fin.sum_univ_three, example3Resource]
    norm_num
  have ha : 0 < ∑ i : Fin 3, example3Resource i := by linarith
  have hS : ((40 : ℝ), 50, 4, 6) ∈
      shapingParameterSet (Fintype.card (Fin 3)) (∑ i : Fin 3, example3Resource i) 42 := by
    simpa [hsum] using example3_mem_shapingParameterSet
  have hadm' : IsSociallyAdmissible 40 50 4 6 k' example3Curvature := by
    rw [isSociallyAdmissible_iff]
    intro i; fin_cases i <;> norm_num [k', example3Curvature]
  have hadm : IsSociallyAdmissible 40 50 4 6 k example3Curvature := by
    rw [isSociallyAdmissible_iff]
    intro i; fin_cases i <;> norm_num [k, example3Curvature]
  have hprice' : quadraticEquilibriumPrice example3Resource k' example3Curvature = 400 / 37 := by
    rw [quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet ha hS hadm']
    simp [Fin.sum_univ_three, k', example3Curvature, example3Resource]
    norm_num
  have hprice : quadraticEquilibriumPrice example3Resource k example3Curvature = 770 / 37 := by
    rw [quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet ha hS hadm]
    simp [Fin.sum_univ_three, k, example3Curvature, example3Resource]
    norm_num
  refine ⟨ha, hS, hadm', hadm, fun i ↦ by fin_cases i <;> norm_num [k', k], hprice', hprice, ?_⟩
  rw [hprice, hprice']
  norm_num

/-- For every valuation `k : Fin 3 → ℝ` satisfying
`IsSociallyAdmissible 40 50 4 6 k example3Curvature`, the three-agent equilibrium price lies in
`[0, 770 / 37]` (strictly below `21 ≤ 42`). -/
theorem quadraticEquilibriumPrice_example3_bounds {k : Fin 3 → ℝ}
    (hadm : IsSociallyAdmissible 40 50 4 6 k example3Curvature) :
    0 ≤ quadraticEquilibriumPrice example3Resource k example3Curvature ∧
      quadraticEquilibriumPrice example3Resource k example3Curvature ≤ 770 / 37 ∧
      (770 : ℝ) / 37 < 21 := by
  obtain ⟨ha, hS, _, hadm50, _, _, hprice50, _⟩ := example3_refutes_transposed_antitonicity
  have hbounds := quadraticEquilibriumPrice_bounds_of_mem_shapingParameterSet ha hS hadm
  have hle : quadraticEquilibriumPrice example3Resource k example3Curvature ≤
      quadraticEquilibriumPrice example3Resource ![(50 : ℝ), 50, 50] example3Curvature :=
    quadraticEquilibriumPrice_mono_of_mem_shapingParameterSet ha hS hadm hadm50 fun i ↦ by
      have hi := (isSociallyAdmissible_iff.mp hadm i).1.2
      fin_cases i <;> simpa using hi
  exact ⟨hbounds.1, hprice50 ▸ hle, by norm_num⟩

/-- Across all curvature profiles `b : Fin 3 → ℝ` satisfying
`IsSociallyAdmissible 40 50 4 6 example3Valuation b` with fixed valuation `(44, 46, 48)`, the
three-agent equilibrium price satisfies `0 ≤ lam ≤ 24 ≤ 42`. -/
theorem quadraticEquilibriumPrice_example3_curvature_bounds {b : Fin 3 → ℝ}
    (hadm : IsSociallyAdmissible 40 50 4 6 example3Valuation b) :
    0 ≤ quadraticEquilibriumPrice example3Resource example3Valuation b ∧
      quadraticEquilibriumPrice example3Resource example3Valuation b ≤ 24 := by
  have hsum : ∑ i : Fin 3, example3Resource i = 18 := by
    simp [Fin.sum_univ_three, example3Resource]
    norm_num
  have ha : 0 < ∑ i : Fin 3, example3Resource i := by linarith
  have hS : ((40 : ℝ), 50, 4, 6) ∈
      shapingParameterSet (Fintype.card (Fin 3)) (∑ i : Fin 3, example3Resource i) 42 := by
    simpa [hsum] using example3_mem_shapingParameterSet
  have hnonneg := (quadraticEquilibriumPrice_bounds_of_mem_shapingParameterSet ha hS hadm).1
  refine ⟨hnonneg, ?_⟩
  rw [quadraticEquilibriumPrice_eq_closedForm_of_mem_shapingParameterSet ha hS hadm, hsum]
  have hb_ge (i : Fin 3) : 4 ≤ b i := (isSociallyAdmissible_iff.mp hadm i).2.1
  have hb_pos (i : Fin 3) : 0 < b i := by linarith [hb_ge i]
  have hden_pos : 0 < ∑ i : Fin 3, 1 / b i :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hb_pos i)) Finset.univ_nonempty
  have hden_upper : ∑ i : Fin 3, 1 / b i ≤ 3 / 4 := by
    calc ∑ i : Fin 3, 1 / b i
        ≤ ∑ _i : Fin 3, (1 / (4 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le (by norm_num) (hb_ge i)
      _ = 3 / 4 := by simp; norm_num
  have hnum_upper : ∑ i : Fin 3, example3Valuation i / b i ≤ 48 * ∑ i : Fin 3, 1 / b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hk_le : example3Valuation i ≤ 48 := by fin_cases i <;> norm_num [example3Valuation]
    calc example3Valuation i / b i
        ≤ 48 / b i := div_le_div_of_nonneg_right hk_le (hb_pos i).le
      _ = 48 * (1 / b i) := by ring
  rw [div_le_iff₀ hden_pos]
  linarith

end Papers.arxiv_2103_12911

end
