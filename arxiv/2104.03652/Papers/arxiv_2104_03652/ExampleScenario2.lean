module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_03652.Framework

/-!
# Scenario 2: Multiple Feasible Catalog Items and Dynamic Cutoff Propagation

Complete formalization of Scenario 2 of the mixed categorical constraint-propagation benchmark
(`arXiv:2104.03652v5`, Sections 4.1 and 4.3.1):

1. **Problem data and catalog**: optimality tolerance `scenario2Tol` (`10⁻⁶`), cutoff cube-root
   bound `scenario2ThreeMinus` (`∛(27 - 10⁻⁶)`), six-item categorical property catalog
   `scenario2PropMap`, discrete formulation `scenario2DiscreteProblem`, property-space formulation
   `scenario2Problem`, and syntax trees `scenario2ObjExpr`, `scenario2C1Lhs`, `scenario2C1Rhs`,
   `scenario2C1Expr`, and `scenario2Hc4C1`.
2. **Feasible set and global optimum**: exact two-point discrete and property-space feasibility
   characterizations (`scenario2_isDiscreteFeasible_iff`, `scenario2_feasibleSet_eq_pair`) and
   unique global optimality of the sixth catalog item `(1, -1)` at `x = 3` with optimal value `1`
   (`scenario2_isDiscreteGlobalMin`, `scenario2_isGlobalMin`, `scenario2_not_isGlobalMin_item2`,
   `scenario2_globalMinVal`).
3. **Phase-by-phase propagation, stationarity, and convergence**: exact box contractions across all
   `HC4Revise`, `CLUTCH`, incumbent upper-bounding, and dynamic objective-cutoff phases,
   simultaneous constraint-only fixed-point stationarity with three surviving catalog items,
   branching-free reduction to the optimal singleton, and finite-step `frameworkRun` convergence to
   exact incumbent `((1 : ℝ) : EReal)` under verified strategies `scenario2Strategies`.

## Main declarations

- `scenario2Tol`, `scenario2ThreeMinus`, `scenario2ThreeMinus_cube`, `scenario2ThreeMinus_bounds`,
  `scenario2PropMap`, `scenario2BoxX`, `scenario2BoxY`, `scenario2JointBox`,
  `scenario2DiscreteProblem`, `scenario2Problem`, `scenario2ObjExpr`, `scenario2C1Lhs`,
  `scenario2C1Rhs`, `scenario2C1Expr`, `scenario2Hc4C1`, `scenario2Hc4C1_eq_hc4ReviseEq`.
- `scenario2_isDiscreteFeasible_iff`, `scenario2_feasibleSet_eq_pair`,
  `scenario2_isDiscreteGlobalMin`, `scenario2_isGlobalMin`, `scenario2_not_isGlobalMin_item2`,
  `scenario2_globalMinVal`.
- `scenario2_phaseB_hc4`, `scenario2_phaseB_catalog_mem_iff`, `scenario2_phaseC_clutch`,
  `scenario2_row3_hc4`, `scenario2_row3_constraint_fixedPoint`, `scenario2_upperBound_item2`,
  `scenario2_phaseD_cutoff`, `scenario2_phaseD_catalog_mem_iff`, `scenario2_phaseE_clutch`,
  `scenario2_phaseF_hc4`, `scenario2_branchingFree_trace`, `scenario2UpperBound`,
  `scenario2UpperBound_isUpperBoundRule`, `scenario2Strategies`, `scenario2Strategies_specs`,
  `scenario2_frameworkRun_eq`, `scenario2_frameworkRun_terminates`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{sec:results}`, `\label{sec:results-scenario2}`:
  `scenario2Tol`, `scenario2ThreeMinus`, `scenario2ThreeMinus_cube`, `scenario2ThreeMinus_bounds`,
  `scenario2DiscreteProblem`, `scenario2Problem`, `scenario2ObjExpr`, `scenario2C1Lhs`,
  `scenario2C1Rhs`, `scenario2C1Expr`, `scenario2Hc4C1`, `scenario2Hc4C1_eq_hc4ReviseEq`,
  `scenario2_isDiscreteFeasible_iff`, `scenario2_feasibleSet_eq_pair`,
  `scenario2_isDiscreteGlobalMin`, `scenario2_isGlobalMin`, `scenario2_not_isGlobalMin_item2`,
  `scenario2_globalMinVal`, `scenario2_row3_constraint_fixedPoint`, `scenario2_upperBound_item2`,
  `scenario2_branchingFree_trace`, `scenario2UpperBound`, `scenario2UpperBound_isUpperBoundRule`,
  `scenario2Strategies`, `scenario2Strategies_specs`, `scenario2_frameworkRun_eq`,
  `scenario2_frameworkRun_terminates`.
- `\label{tab:scenario2-catalog}`: `scenario2PropMap`.
- `\label{tab:scenario2-phases}`, `\label{fig:scenario2}`: `scenario2BoxX`, `scenario2BoxY`,
  `scenario2JointBox`, `scenario2_phaseB_hc4`, `scenario2_phaseB_catalog_mem_iff`,
  `scenario2_phaseC_clutch`, `scenario2_row3_hc4`, `scenario2_phaseD_cutoff`,
  `scenario2_phaseD_catalog_mem_iff`, `scenario2_phaseE_clutch`, `scenario2_phaseF_hc4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Tolerance, cutoff cube-root bound, and six-item catalog -/

/-- Optimality tolerance `10⁻⁶` for the second mixed categorical benchmark scenario. -/
noncomputable def scenario2Tol : ℝ := (1 : ℝ) / 1000000
theorem scenario2Tol_def : scenario2Tol = (1 : ℝ) / 1000000 := by rfl
theorem scenario2Tol_pos : 0 < scenario2Tol := by rw [scenario2Tol_def]; norm_num

/-- Dynamic objective-cutoff upper bound `Real.signedCbrt (27 - scenario2Tol)` on the first
categorical property coordinate after discovering incumbent value `27`. -/
noncomputable def scenario2ThreeMinus : ℝ := Real.signedCbrt (27 - scenario2Tol)
theorem scenario2ThreeMinus_def : scenario2ThreeMinus = Real.signedCbrt (27 - scenario2Tol) := by
  rfl

/-- Exact cube identity `scenario2ThreeMinus ^ 3 = 27 - scenario2Tol`. -/
@[simp] theorem scenario2ThreeMinus_cube : scenario2ThreeMinus ^ 3 = 27 - scenario2Tol := by
  rw [scenario2ThreeMinus_def, Real.signedCbrt_pow_three]

/-- Sharp enclosure `1 < scenario2ThreeMinus ∧ scenario2ThreeMinus < 3` separating the optimal
property value `1` from the suboptimal feasible property value `3`. -/
theorem scenario2ThreeMinus_bounds : 1 < scenario2ThreeMinus ∧ scenario2ThreeMinus < 3 := by
  rw [scenario2ThreeMinus_def]
  have hlo : (1 : ℝ) < 27 - scenario2Tol := by rw [scenario2Tol_def]; norm_num
  have hhi : 27 - scenario2Tol < (3 : ℝ) ^ 3 := by rw [scenario2Tol_def]; norm_num
  exact ⟨by simpa only [Real.signedCbrt_one] using Real.strictMono_signedCbrt hlo,
    by simpa only [Real.signedCbrt_cube] using Real.strictMono_signedCbrt hhi⟩

/-- Six-item categorical property map assigning `(y₁, y₂)` pairs `(4, -8)`, `(3, 2)`, `(7, -3)`,
`(14, 8)`, `(19, -8)`, and `(1, -1)` to indices `0, …, 5 : Fin 6`. -/
def scenario2PropMap : Fin 6 → Fin 2 → ℝ
  | 0 => fun j ↦ if j = 0 then 4 else -8
  | 1 => fun j ↦ if j = 0 then 3 else 2
  | 2 => fun j ↦ if j = 0 then 7 else -3
  | 3 => fun j ↦ if j = 0 then 14 else 8
  | 4 => fun j ↦ if j = 0 then 19 else -8
  | 5 => fun j ↦ if j = 0 then 1 else -1

theorem scenario2PropMap_def (u : Fin 6) (j : Fin 2) :
    scenario2PropMap u j = match u with
      | 0 => if j = 0 then 4 else -8 | 1 => if j = 0 then 3 else 2
      | 2 => if j = 0 then 7 else -3 | 3 => if j = 0 then 14 else 8
      | 4 => if j = 0 then 19 else -8 | 5 => if j = 0 then 1 else -1 := by
  fin_cases u <;> rfl

@[simp] theorem scenario2PropMap_zero_zero : scenario2PropMap 0 0 = 4 := by rfl
@[simp] theorem scenario2PropMap_zero_one : scenario2PropMap 0 1 = -8 := by rfl
@[simp] theorem scenario2PropMap_one_zero : scenario2PropMap 1 0 = 3 := by rfl
@[simp] theorem scenario2PropMap_one_one : scenario2PropMap 1 1 = 2 := by rfl
@[simp] theorem scenario2PropMap_two_zero : scenario2PropMap 2 0 = 7 := by rfl
@[simp] theorem scenario2PropMap_two_one : scenario2PropMap 2 1 = -3 := by rfl
@[simp] theorem scenario2PropMap_three_zero : scenario2PropMap 3 0 = 14 := by rfl
@[simp] theorem scenario2PropMap_three_one : scenario2PropMap 3 1 = 8 := by rfl
@[simp] theorem scenario2PropMap_four_zero : scenario2PropMap 4 0 = 19 := by rfl
@[simp] theorem scenario2PropMap_four_one : scenario2PropMap 4 1 = -8 := by rfl
@[simp] theorem scenario2PropMap_five_zero : scenario2PropMap 5 0 = 1 := by rfl
@[simp] theorem scenario2PropMap_five_one : scenario2PropMap 5 1 = -1 := by rfl

/-! ### Coordinate boxes, problem formulation, and syntax trees -/

/-- One-dimensional continuous variable box `[lo, hi]` in `Fin 1 → ℝ`. -/
def scenario2BoxX (lo hi : ℝ) (h : lo ≤ hi) : NonemptyInterval (Fin 1 → ℝ) :=
  ⟨⟨fun _ ↦ lo, fun _ ↦ hi⟩, fun _ ↦ h⟩
theorem scenario2BoxX_def (lo hi : ℝ) (h : lo ≤ hi) :
    scenario2BoxX lo hi h = ⟨⟨fun _ ↦ lo, fun _ ↦ hi⟩, fun _ ↦ h⟩ := by rfl
@[simp] theorem scenario2BoxX_fst (lo hi : ℝ) (h : lo ≤ hi) (i : Fin 1) :
    (scenario2BoxX lo hi h).fst i = lo := by rfl
@[simp] theorem scenario2BoxX_snd (lo hi : ℝ) (h : lo ≤ hi) (i : Fin 1) :
    (scenario2BoxX lo hi h).snd i = hi := by rfl
@[simp, grind =] theorem scenario2BoxX_mem_iff {lo hi : ℝ} {h : lo ≤ hi} {x : Fin 1 → ℝ} :
    x ∈ scenario2BoxX lo hi h ↔ lo ≤ x 0 ∧ x 0 ≤ hi := by
  rw [scenario2BoxX_def, NonemptyInterval.mem_def, Pi.le_def, Pi.le_def]
  exact ⟨fun ⟨hl, hu⟩ ↦ ⟨hl 0, hu 0⟩,
    fun ⟨hl, hu⟩ ↦ ⟨fun i ↦ by fin_cases i; exact hl, fun i ↦ by fin_cases i; exact hu⟩⟩

/-- Two-dimensional categorical property box `[y1Lo, y1Hi] × [y2Lo, y2Hi]` in `Fin 2 → ℝ`. -/
def scenario2BoxY (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi) (h2 : y2Lo ≤ y2Hi) :
    NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun j ↦ if j = 0 then y1Lo else y2Lo, fun j ↦ if j = 0 then y1Hi else y2Hi⟩,
    fun j ↦ by fin_cases j <;> simp [h1, h2]⟩
theorem scenario2BoxY_def (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi) (h2 : y2Lo ≤ y2Hi) :
    scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2 =
      ⟨⟨fun j ↦ if j = 0 then y1Lo else y2Lo, fun j ↦ if j = 0 then y1Hi else y2Hi⟩,
        fun j ↦ by fin_cases j <;> simp [h1, h2]⟩ := by rfl
@[simp] theorem scenario2BoxY_fst_zero (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi)
    (h2 : y2Lo ≤ y2Hi) : (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2).fst 0 = y1Lo := by rfl
@[simp] theorem scenario2BoxY_fst_one (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi)
    (h2 : y2Lo ≤ y2Hi) : (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2).fst 1 = y2Lo := by rfl
@[simp] theorem scenario2BoxY_snd_zero (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi)
    (h2 : y2Lo ≤ y2Hi) : (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2).snd 0 = y1Hi := by rfl
@[simp] theorem scenario2BoxY_snd_one (y1Lo y1Hi y2Lo y2Hi : ℝ) (h1 : y1Lo ≤ y1Hi)
    (h2 : y2Lo ≤ y2Hi) : (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2).snd 1 = y2Hi := by rfl
@[simp, grind =] theorem scenario2BoxY_mem_iff {y1Lo y1Hi y2Lo y2Hi : ℝ}
    {h1 : y1Lo ≤ y1Hi} {h2 : y2Lo ≤ y2Hi} {y : Fin 2 → ℝ} :
    y ∈ scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2 ↔
      (y1Lo ≤ y 0 ∧ y 0 ≤ y1Hi) ∧ (y2Lo ≤ y 1 ∧ y 1 ≤ y2Hi) := by
  rw [scenario2BoxY_def, NonemptyInterval.mem_def, Pi.le_def, Pi.le_def]
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨hl 0, hu 0⟩, ⟨hl 1, hu 1⟩⟩, fun ⟨⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption

/-- Joint continuous-property box `[xLo, xHi] × [y1Lo, y1Hi] × [y2Lo, y2Hi]` in
`Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))`. -/
def scenario2JointBox (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  (scenario2BoxX xLo xHi hx : Interval (Fin 1 → ℝ)).prod
    (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2 : Interval (Fin 2 → ℝ))
theorem scenario2JointBox_def (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 =
      (scenario2BoxX xLo xHi hx : Interval (Fin 1 → ℝ)).prod
        (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2 : Interval (Fin 2 → ℝ)) := by rfl
@[simp, grind =] theorem scenario2JointBox_mem_iff {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi}
    {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    z ∈ scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 ↔
      (xLo ≤ z.1 0 ∧ z.1 0 ≤ xHi) ∧
        ((y1Lo ≤ z.2 0 ∧ z.2 0 ≤ y1Hi) ∧ (y2Lo ≤ z.2 1 ∧ z.2 1 ≤ y2Hi)) := by
  rw [scenario2JointBox_def, Interval.mem_prod_iff]
  exact and_congr scenario2BoxX_mem_iff scenario2BoxY_mem_iff

/-- Discrete six-item catalog problem minimizing `y₁ ^ 3` subject to `2 * y₁ = x - y₂ ^ 2` over
`x ∈ [0, 16]` and `(y₁, y₂) ∈ [0, 20] × [-10, 10]`. -/
def scenario2DiscreteProblem : DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 6) where
  boxX := scenario2BoxX 0 16 (by norm_num)
  boxY := scenario2BoxY 0 20 (-10) 10 (by norm_num) (by norm_num)
  obj := fun _ y ↦ (y 0) ^ 3
  constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
  cLo := fun _ ↦ 0
  cHi := fun _ ↦ 0
  items := Finset.univ
  propMap := scenario2PropMap

theorem scenario2DiscreteProblem_def :
    scenario2DiscreteProblem =
      { boxX := scenario2BoxX 0 16 (by norm_num)
        boxY := scenario2BoxY 0 20 (-10) 10 (by norm_num) (by norm_num)
        obj := fun _ y ↦ (y 0) ^ 3, constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
        cLo := fun _ ↦ 0, cHi := fun _ ↦ 0
        items := Finset.univ, propMap := scenario2PropMap } := by rfl
@[simp] theorem scenario2DiscreteProblem_boxX :
    scenario2DiscreteProblem.boxX = scenario2BoxX 0 16 (by norm_num) := by rfl
@[simp] theorem scenario2DiscreteProblem_boxY :
    scenario2DiscreteProblem.boxY =
      scenario2BoxY 0 20 (-10) 10 (by norm_num) (by norm_num) := by rfl
@[simp] theorem scenario2DiscreteProblem_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario2DiscreteProblem.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario2DiscreteProblem_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario2DiscreteProblem.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario2DiscreteProblem_cLo (k : Fin 1) :
    scenario2DiscreteProblem.cLo k = 0 := by rfl
@[simp] theorem scenario2DiscreteProblem_cHi (k : Fin 1) :
    scenario2DiscreteProblem.cHi k = 0 := by rfl
@[simp] theorem scenario2DiscreteProblem_items :
    scenario2DiscreteProblem.items = Finset.univ := by rfl
@[simp] theorem scenario2DiscreteProblem_propMap :
    scenario2DiscreteProblem.propMap = scenario2PropMap := by rfl

/-- Property-space `MixedCategoricalProblem` associated to `scenario2DiscreteProblem`. -/
noncomputable def scenario2Problem : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1) :=
  scenario2DiscreteProblem.toMixedProblem
theorem scenario2Problem_def :
    scenario2Problem = scenario2DiscreteProblem.toMixedProblem := by rfl
@[simp] theorem scenario2Problem_boxX :
    scenario2Problem.boxX = scenario2BoxX 0 16 (by norm_num) := by rfl
@[simp] theorem scenario2Problem_boxY :
    scenario2Problem.boxY = scenario2BoxY 0 20 (-10) 10 (by norm_num) (by norm_num) := by rfl
@[simp] theorem scenario2Problem_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario2Problem.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario2Problem_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario2Problem.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario2Problem_cLo (k : Fin 1) : scenario2Problem.cLo k = 0 := by rfl
@[simp] theorem scenario2Problem_cHi (k : Fin 1) : scenario2Problem.cHi k = 0 := by rfl
theorem scenario2Problem_initialBox :
    scenario2Problem.initialBox =
      scenario2JointBox 0 16 0 20 (-10) 10 (by norm_num) (by norm_num) (by norm_num) := by rfl
@[simp] theorem scenario2Problem_mem_catalog_iff {y : Fin 2 → ℝ} :
    y ∈ scenario2Problem.catalog ↔ ∃ u : Fin 6, scenario2PropMap u = y := by
  classical rw [scenario2Problem_def, DiscreteCatalogProblem.toMixedProblem_catalog]; simp

/-- Objective syntax tree `y₁ ^ 3` over `Fin 1 ⊕ Fin 2`. -/
def scenario2ObjExpr : IntervalExpr (Fin 1 ⊕ Fin 2) := .cube (.var (Sum.inr 0))
theorem scenario2ObjExpr_def :
    scenario2ObjExpr = .cube (.var (Sum.inr (0 : Fin 2))) := by rfl
@[simp] theorem scenario2ObjExpr_eval (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario2ObjExpr.eval (Sum.elim x y) = scenario2Problem.obj x y := by
  simp [scenario2ObjExpr_def]

/-- Left-hand syntax tree `2 * y₁` of the equality constraint `2 * y₁ = x - y₂ ^ 2`. -/
def scenario2C1Lhs : IntervalExpr (Fin 1 ⊕ Fin 2) := .mul (.const 2) (.var (Sum.inr 0))
theorem scenario2C1Lhs_def :
    scenario2C1Lhs = .mul (.const 2) (.var (Sum.inr (0 : Fin 2))) := by rfl

/-- Right-hand syntax tree `x - y₂ ^ 2` of the equality constraint `2 * y₁ = x - y₂ ^ 2`. -/
def scenario2C1Rhs : IntervalExpr (Fin 1 ⊕ Fin 2) :=
  .sub (.var (Sum.inl 0)) (.sq (.var (Sum.inr 1)))
theorem scenario2C1Rhs_def :
    scenario2C1Rhs = .sub (.var (Sum.inl (0 : Fin 1))) (.sq (.var (Sum.inr (1 : Fin 2)))) := by rfl

/-- Residual syntax tree `2 * y₁ - (x - y₂ ^ 2)` representing the equality constraint. -/
def scenario2C1Expr : IntervalExpr (Fin 1 ⊕ Fin 2) := .sub scenario2C1Lhs scenario2C1Rhs
theorem scenario2C1Expr_def : scenario2C1Expr = .sub scenario2C1Lhs scenario2C1Rhs := by rfl
@[simp] theorem scenario2C1Expr_eval (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario2C1Expr.eval (Sum.elim x y) = scenario2Problem.constr x y 0 := by
  simp [scenario2C1Expr_def, scenario2C1Lhs_def, scenario2C1Rhs_def]

/-- Forward-backward `HC4Revise` contractor for the nonlinear equality constraint of
`scenario2Problem`. -/
noncomputable def scenario2Hc4C1 (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  hc4ConstraintsContractor scenario2Problem [(0, scenario2C1Expr)] B
theorem scenario2Hc4C1_def (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    scenario2Hc4C1 B = hc4ConstraintsContractor scenario2Problem [(0, scenario2C1Expr)] B := by rfl
theorem scenario2Hc4C1_isContractor :
    IsContractor scenario2Problem.constraintSet scenario2Hc4C1 := by
  refine isContractor_hc4ConstraintsContractor scenario2Problem ?_
  rintro p hp x y; simp only [List.mem_singleton] at hp; rcases hp with rfl
  exact scenario2C1Expr_eval x y

/-! ### Feasible set and global optimum -/

/-- Exact discrete feasibility characterization for `scenario2DiscreteProblem`: the only feasible
pairs `(x, u)` are `(fun _ ↦ 10, 1)` (second catalog item `(3, 2)`) and `(fun _ ↦ 3, 5)` (sixth
catalog item `(1, -1)`). -/
theorem scenario2_isDiscreteFeasible_iff {x : Fin 1 → ℝ} {u : Fin 6} :
    scenario2DiscreteProblem.IsDiscreteFeasible x u ↔
      (x = (fun _ ↦ 10) ∧ u = 1) ∨ (x = (fun _ ↦ 3) ∧ u = 5) := by
  rw [DiscreteCatalogProblem.isDiscreteFeasible_iff]
  simp only [scenario2DiscreteProblem_boxX, scenario2DiscreteProblem_boxY,
    scenario2DiscreteProblem_cLo, scenario2DiscreteProblem_cHi, scenario2DiscreteProblem_constr,
    scenario2DiscreteProblem_items, scenario2DiscreteProblem_propMap, scenario2BoxX_mem_iff,
    scenario2BoxY_mem_iff, Finset.mem_univ, and_true]
  refine ⟨fun ⟨⟨hx0, hx16⟩, _, hc⟩ ↦ ?_, ?_⟩
  · obtain ⟨hc1, hc2⟩ := hc 0
    have hxeq : x 0 = 2 * scenario2PropMap u 0 + (scenario2PropMap u 1) ^ 2 := by linarith
    fin_cases u
    · norm_num at hxeq; linarith
    · norm_num at hxeq; exact Or.inl ⟨funext fun i ↦ by fin_cases i; exact hxeq, rfl⟩
    · norm_num at hxeq; linarith
    · norm_num at hxeq; linarith
    · norm_num at hxeq; linarith
    · norm_num at hxeq; exact Or.inr ⟨funext fun i ↦ by fin_cases i; exact hxeq, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num⟩

/-- Exact two-element characterization of the property-space feasible set of `scenario2Problem`. -/
theorem scenario2_feasibleSet_eq_pair :
    scenario2Problem.feasibleSet =
      {((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1),
        ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5)} := by
  ext ⟨x, y⟩
  rw [MixedCategoricalProblem.mem_feasibleSet_iff, scenario2Problem_def,
    ← scenario2DiscreteProblem.exists_isDiscreteFeasible_iff_isFeasible]
  simp only [scenario2_isDiscreteFeasible_iff, scenario2DiscreteProblem_propMap, mem_insert_iff,
    mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, heq⟩ ↦ h.elim (fun ⟨hx, hu⟩ ↦ Or.inl ⟨hx, heq ▸ hu ▸ rfl⟩)
      (fun ⟨hx, hu⟩ ↦ Or.inr ⟨hx, heq ▸ hu ▸ rfl⟩),
    fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ ⟨1, Or.inl ⟨hx, rfl⟩, hy.symm⟩)
      (fun ⟨hx, hy⟩ ↦ ⟨5, Or.inr ⟨hx, rfl⟩, hy.symm⟩)⟩

/-- `(fun _ ↦ 3, 5)` is a discrete global minimizer of `scenario2DiscreteProblem`. -/
theorem scenario2_isDiscreteGlobalMin :
    scenario2DiscreteProblem.IsDiscreteGlobalMin (fun _ ↦ 3) 5 := by
  rw [DiscreteCatalogProblem.isDiscreteGlobalMin_iff]
  refine ⟨scenario2_isDiscreteFeasible_iff.2 (Or.inr ⟨rfl, rfl⟩), fun x' u' h' ↦ ?_⟩
  rcases scenario2_isDiscreteFeasible_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- `(fun _ ↦ 3, scenario2PropMap 5)` is a property-space global minimizer of `scenario2Problem`. -/
theorem scenario2_isGlobalMin :
    scenario2Problem.IsGlobalMin (fun _ ↦ 3) (scenario2PropMap 5) :=
  (scenario2DiscreteProblem.isDiscreteGlobalMin_iff_isGlobalMin.1 scenario2_isDiscreteGlobalMin).2

/-- The second feasible point `(fun _ ↦ 10, scenario2PropMap 1)` (objective value `27`) is not a
global minimizer of `scenario2Problem`. -/
theorem scenario2_not_isGlobalMin_item2 :
    ¬ scenario2Problem.IsGlobalMin (fun _ ↦ 10) (scenario2PropMap 1) := by
  intro hmin
  have hle := hmin.2 (fun _ ↦ 3) (scenario2PropMap 5) scenario2_isGlobalMin.1
  norm_num at hle

/-- The global minimum value of `scenario2Problem` is `((1 : ℝ) : EReal)`. -/
theorem scenario2_globalMinVal : scenario2Problem.globalMinVal = ((1 : ℝ) : EReal) := by
  rw [scenario2Problem.globalMinVal_eq_coe_of_isGlobalMin scenario2_isGlobalMin]; norm_num

/-! ### `HC4Revise` equality equivalence and closed-form propagation helpers -/

private def jointNE (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨⟨((scenario2BoxX xLo xHi hx).fst, (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).fst),
    ((scenario2BoxX xLo xHi hx).snd, (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).snd)⟩,
   ⟨(scenario2BoxX xLo xHi hx).fst_le_snd,
    (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).fst_le_snd⟩⟩

private lemma coe_jointNE (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 := by
  rw [scenario2JointBox_def, Interval.coe_prod_coe]; rfl

private lemma scenario2C1Lhs_propagate_ofEndpoints {env : Fin 1 ⊕ Fin 2 → Interval ℝ}
    {a b rL rU : ℝ} (hab : a ≤ b) (hr : rL ≤ rU) (ha : 2 * a ≤ rL) (hb : rU ≤ 2 * b)
    (henv : env (Sum.inr 0) = Interval.ofEndpoints a b hab) :
    scenario2C1Lhs.propagate env (Interval.ofEndpoints rL rU hr) =
        Function.update env (Sum.inr 0)
          (Interval.ofEndpoints (rL / 2) (rU / 2) (by linarith)) ∧
      scenario2C1Lhs.evalInterval
          (Function.update env (Sum.inr 0)
            (Interval.ofEndpoints (rL / 2) (rU / 2) (by linarith))) =
        Interval.ofEndpoints rL rU hr := by
  rw [scenario2C1Lhs_def]
  dsimp only [IntervalExpr.propagate_mul, IntervalExpr.evalInterval_mul,
    IntervalExpr.evalInterval_const, IntervalExpr.evalInterval_var]
  have hw_mem : rL / 2 ∈ env (Sum.inr 0) := by
    rw [henv, Interval.mem_ofEndpoints_iff]; constructor <;> linarith
  have h2_mem : (2 : ℝ) ∈ projMulLeft (Interval.ofEndpoints rL rU hr) (Interval.pure 2)
      (env (Sum.inr 0)) :=
    mem_projMulLeft (Interval.mem_pure_self 2) hw_mem
      (Interval.mem_ofEndpoints_iff.2 ⟨by linarith, by linarith⟩)
  have hmax : max a (rL / 2) = rL / 2 := max_eq_right (by linarith)
  have hmin : min b (rU / 2) = rU / 2 := min_eq_right (by linarith)
  have hinf_le : max a (rL / 2) ≤ min b (rU / 2) := by linarith
  have hinf : Interval.ofEndpoints a b hab ⊓
      Interval.ofEndpoints (rL / 2) (rU / 2) (by linarith) =
      Interval.ofEndpoints (rL / 2) (rU / 2) (by linarith) := by
    rw [Interval.inf_ofEndpoints_of_le _ _ hinf_le]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨hmax, hmin⟩
  have hmr : projMulRight (Interval.ofEndpoints rL rU hr) (Interval.pure 2) (env (Sum.inr 0)) =
      Interval.ofEndpoints (rL / 2) (rU / 2) (by linarith) := by
    rw [projMulRight_pure_pos (by norm_num : (0 : ℝ) < 2) hr, henv, hinf]
  rw [IntervalExpr.propagate_const_of_mem _ h2_mem, IntervalExpr.propagate_var, hmr, henv, hinf]
  refine ⟨rfl, ?_⟩
  rw [Function.update_self, Interval.realMul_pure_pos_left (by norm_num : (0 : ℝ) ≤ 2)]
  exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by ring, by ring⟩

/-- Residual `[0, 0]` inequality propagation `scenario2Hc4C1` coincides identically with two-sided
equation propagation `hc4ReviseEq scenario2C1Lhs scenario2C1Rhs`. -/
theorem scenario2Hc4C1_eq_hc4ReviseEq (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    scenario2Hc4C1 B =
      sumBoxToInterval (hc4ReviseEq scenario2C1Lhs scenario2C1Rhs (intervalToSumBox B)) := by
  rw [scenario2Hc4C1_def, hc4ConstraintsContractor_def, List.foldl_cons, List.foldl_nil,
    scenario2Problem_cLo, scenario2Problem_cHi]
  congr 1
  cases hB : intervalToSumBox B with
  | bot => simp
  | coe s =>
    rw [hc4ReviseIcc_def, hc4ReviseEq_def, scenario2C1Expr_def]
    let env := (s : Interval (Fin 1 ⊕ Fin 2 → ℝ)).coord
    let a := s.fst (Sum.inr 0); let b := s.snd (Sum.inr 0)
    have hab : a ≤ b := s.fst_le_snd (Sum.inr 0)
    have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints a b hab := rfl
    have hev₁ : scenario2C1Lhs.evalInterval env =
        Interval.ofEndpoints (2 * a) (2 * b) (by linarith) := by
      rw [scenario2C1Lhs_def]
      simp only [IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
        IntervalExpr.evalInterval_var, henv_y0,
        Interval.realMul_pure_pos_left (by norm_num : (0 : ℝ) ≤ 2)]
    have hev₂_ne : scenario2C1Rhs.evalInterval env ≠ ⊥ :=
      Interval.ne_bot_of_mem_interval (scenario2C1Rhs.mem_evalInterval fun v ↦
        Interval.mem_coord_of_mem (show s.fst ∈ (s : Interval _) from ⟨le_rfl, s.fst_le_snd⟩) v)
    cases hI₂ : scenario2C1Rhs.evalInterval env with
    | bot => exact absurd hI₂ hev₂_ne
    | coe t₂ =>
      let u := t₂.fst; let v := t₂.snd
      have huv : u ≤ v := t₂.fst_le_snd
      have ht₂ : (t₂ : Interval ℝ) = Interval.ofEndpoints u v huv := rfl
      dsimp only [IntervalExpr.evalInterval_sub, IntervalExpr.propagate_sub]
      rw [hev₁, hI₂, ht₂]
      by_cases hle : max (2 * a) u ≤ min (2 * b) v
      · have h1 : 2 * a ≤ v := (le_max_left _ _).trans (hle.trans (min_le_right _ _))
        have h2 : u ≤ 2 * b := (le_max_right _ _).trans (hle.trans (min_le_left _ _))
        have h0_le : max (2 * a - v) 0 ≤ min (2 * b - u) 0 := by
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have htarg : projIcc 0 0 (Interval.ofEndpoints (2 * a) (2 * b) (by linarith) -
            Interval.ofEndpoints u v huv) = Interval.ofEndpoints 0 0 le_rfl := by
          rw [Interval.sub_ofEndpoints, projIcc_of_le le_rfl,
            Interval.inf_ofEndpoints_of_le _ _ h0_le]
          exact Interval.ofEndpoints_eq_ofEndpoints_iff.2
            ⟨max_eq_right (by linarith), min_eq_right (by linarith)⟩
        have hroot := Interval.inf_ofEndpoints_of_le (by linarith : 2 * a ≤ 2 * b) huv hle
        have hpsl : projSubLeft (Interval.ofEndpoints 0 0 le_rfl)
            (Interval.ofEndpoints (2 * a) (2 * b) (by linarith))
            (Interval.ofEndpoints u v huv) =
            Interval.ofEndpoints (max (2 * a) u) (min (2 * b) v) hle := by
          rw [projSubLeft_def, Interval.add_ofEndpoints]
          have hadd : Interval.ofEndpoints (0 + u) (0 + v) (add_le_add le_rfl huv) =
              Interval.ofEndpoints u v huv :=
            Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨zero_add u, zero_add v⟩
          rw [hadd, hroot]
        obtain ⟨hpLhs, hevLhs⟩ := scenario2C1Lhs_propagate_ofEndpoints hab hle
          (le_max_left _ _) (min_le_left _ _) henv_y0
        have hpsr : projSubRight (Interval.ofEndpoints 0 0 le_rfl)
            (Interval.ofEndpoints (max (2 * a) u) (min (2 * b) v) hle)
            (Interval.ofEndpoints u v huv) =
            Interval.ofEndpoints (max (2 * a) u) (min (2 * b) v) hle := by
          rw [projSubRight_def, Interval.sub_ofEndpoints]
          have hsub : Interval.ofEndpoints (max (2 * a) u - 0) (min (2 * b) v - 0)
              (sub_le_sub hle le_rfl) =
              Interval.ofEndpoints (max (2 * a) u) (min (2 * b) v) hle :=
            Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨sub_zero _, sub_zero _⟩
          rw [hsub, inf_eq_right.2 (Interval.ofEndpoints_le_ofEndpoints_iff.2
            ⟨le_max_right _ _, min_le_right _ _⟩)]
        rw [htarg, hroot, hpsl, hpLhs, hevLhs, hpsr]
      · have hlt : min (2 * b) v < max (2 * a) u := not_le.1 hle
        have h0_lt : min (2 * b - u) 0 < max (2 * a - v) 0 := by
          rcases lt_max_iff.1 hlt with h1 | h1
          · rcases min_lt_iff.1 h1 with h2 | h2
            · linarith [hab]
            · exact lt_of_le_of_lt (min_le_right _ _)
                (lt_of_lt_of_le (by linarith) (le_max_left _ _))
          · rcases min_lt_iff.1 h1 with h2 | h2
            · exact lt_of_lt_of_le
                (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (le_max_right _ _)
            · linarith [huv]
        have htarg : projIcc 0 0 (Interval.ofEndpoints (2 * a) (2 * b) (by linarith) -
            Interval.ofEndpoints u v huv) = ⊥ := by
          rw [Interval.sub_ofEndpoints, projIcc_of_le le_rfl,
            Interval.inf_ofEndpoints_eq_bot_of_lt _ _ h0_lt]
        have hroot := Interval.inf_ofEndpoints_eq_bot_of_lt (by linarith : 2 * a ≤ 2 * b) huv hlt
        have hp_bot : scenario2C1Lhs.propagate env ⊥ = fun _ ↦ ⊥ := by
          rw [scenario2C1Lhs_def, IntervalExpr.propagate_mul, projMulLeft_bot_left,
            IntervalExpr.propagate_const_of_notMem _ (fun h ↦ by cases h)]
          dsimp only [IntervalExpr.evalInterval_const]
          rw [projMulRight_bot_left, IntervalExpr.propagate_var]
          ext w; by_cases hw : w = Sum.inr 0 <;> simp [hw]
        rw [htarg, hroot, projSubLeft_bot_left, hp_bot]
        have hl : Interval.pi (scenario2C1Rhs.propagate (fun _ ↦ ⊥)
            (projSubRight ⊥ (scenario2C1Lhs.evalInterval fun _ ↦ ⊥)
              (Interval.ofEndpoints u v huv))) = ⊥ :=
          Interval.pi_eq_bot_iff.2 ⟨Sum.inl 0, le_bot_iff.1 (scenario2C1Rhs.propagate_le _ _ _)⟩
        have hr : Interval.pi (scenario2C1Rhs.propagate (fun _ ↦ ⊥) ⊥) = ⊥ :=
          Interval.pi_eq_bot_iff.2 ⟨Sum.inl 0, le_bot_iff.1 (scenario2C1Rhs.propagate_le _ _ _)⟩
        rw [hl, hr]

private lemma sumBoxToInterval_pi_eq_jointBox {env : Fin 1 ⊕ Fin 2 → Interval ℝ}
    {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ} (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi)
    (hx0 : env (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx)
    (hy0 : env (Sum.inr 0) = Interval.ofEndpoints y1Lo y1Hi hy1)
    (hy1' : env (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2) :
    sumBoxToInterval (Interval.pi env) =
      scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 := by
  let B := scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2
  have : Nonempty (Fin 1 ⊕ Fin 2) := ⟨Sum.inl 0⟩
  have hpi : Interval.pi env = intervalToSumBox B := by
    rw [← Interval.pi_coord (intervalToSumBox B)]; congr 1; ext v
    rcases v with i | j
    · fin_cases i; exact hx0
    · fin_cases j; exacts [hy0, hy1']
  rw [hpi, sumBoxToInterval_intervalToSumBox]

private lemma projSq_zero_sq {k c d : ℝ} (hk : 0 ≤ k) (hc : c ≤ 0) (hd : 0 ≤ d) :
    projSq (Interval.ofEndpoints 0 (k ^ 2) (sq_nonneg k))
        (Interval.ofEndpoints c d (hc.trans hd)) =
      Interval.ofEndpoints (max c (-k)) (min d k)
        ((max_le hc (neg_nonpos.2 hk)).trans (le_min hd hk)) := by
  rw [projSq_ofEndpoints_of_nonneg _ (sq_nonneg k)]
  have hsqrt0 : Real.sqrt (max 0 0) = 0 := by simp
  have hsqrtk : Real.sqrt (k ^ 2) = k := Real.sqrt_sq hk
  have hl_le : max c (-Real.sqrt (k ^ 2)) ≤ min d (-Real.sqrt (max 0 0)) := by
    rw [hsqrt0, hsqrtk, neg_zero, min_eq_right hd]; exact max_le hc (neg_nonpos.2 hk)
  have hr_le : max c (Real.sqrt (max 0 0)) ≤ min d (Real.sqrt (k ^ 2)) := by
    rw [hsqrt0, hsqrtk, max_eq_right hc]; exact le_min hd hk
  rw [Interval.inf_ofEndpoints_of_le _ _ hl_le, Interval.inf_ofEndpoints_of_le _ _ hr_le,
    Interval.sup_ofEndpoints]
  refine Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨?_, ?_⟩
  · rw [hsqrt0, hsqrtk, max_eq_right hc]; exact min_eq_left (max_le hc (neg_nonpos.2 hk))
  · rw [hsqrt0, hsqrtk, neg_zero, min_eq_right hd]; exact max_eq_right (le_min hd hk)

private lemma scenario2Hc4C1_jointBox {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi)
    {sqLo sqHi rLo rHi xLo' xHi' sLo' sHi' y2Lo' y2Hi' : ℝ}
    (hsq : sqLo ≤ sqHi) (hr : rLo ≤ rHi) (hx' : xLo' ≤ xHi') (hs' : sLo' ≤ sHi')
    (hy2' : y2Lo' ≤ y2Hi')
    (hsq_eq : Interval.realSq (Interval.ofEndpoints y2Lo y2Hi hy2) =
      Interval.ofEndpoints sqLo sqHi hsq)
    (hrLo : rLo = max (2 * y1Lo) (xLo - sqHi)) (hrHi : rHi = min (2 * y1Hi) (xHi - sqLo))
    (hxLo' : xLo' = max xLo (rLo + sqLo)) (hxHi' : xHi' = min xHi (rHi + sqHi))
    (hsLo' : sLo' = max sqLo (xLo' - rHi)) (hsHi' : sHi' = min sqHi (xHi' - rLo))
    (hproj_y2 : projSq (Interval.ofEndpoints sLo' sHi' hs')
        (Interval.ofEndpoints y2Lo y2Hi hy2) = Interval.ofEndpoints y2Lo' y2Hi' hy2') :
    scenario2Hc4C1 (scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      scenario2JointBox xLo' xHi' (rLo / 2) (rHi / 2) y2Lo' y2Hi'
        hx' (by linarith) hy2' := by
  rw [scenario2Hc4C1_eq_hc4ReviseEq, ← coe_jointNE, intervalToSumBox_coe, hc4ReviseEq_def]
  let s := nonemptyIntervalToSumBox (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2)
  let env := (s : Interval (Fin 1 ⊕ Fin 2 → ℝ)).coord
  have henv_x0 : env (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := rfl
  have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints y1Lo y1Hi hy1 := rfl
  have henv_y1 : env (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := rfl
  have hev₁ : scenario2C1Lhs.evalInterval env =
      Interval.ofEndpoints (2 * y1Lo) (2 * y1Hi) (by linarith) := by
    rw [scenario2C1Lhs_def]
    simp only [IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, henv_y0,
      Interval.realMul_pure_pos_left (by norm_num : (0 : ℝ) ≤ 2)]
  have hev₂ : scenario2C1Rhs.evalInterval env =
      Interval.ofEndpoints (xLo - sqHi) (xHi - sqLo) (sub_le_sub hx hsq) := by
    rw [scenario2C1Rhs_def]
    simp only [IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_var,
      IntervalExpr.evalInterval_sq, henv_x0, henv_y1, hsq_eq, Interval.sub_ofEndpoints]
  have hroot : scenario2C1Lhs.evalInterval env ⊓ scenario2C1Rhs.evalInterval env =
      Interval.ofEndpoints rLo rHi hr := by
    rw [hev₁, hev₂, Interval.inf_ofEndpoints_of_le _ _ (by linarith)]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨hrLo.symm, hrHi.symm⟩
  obtain ⟨hpLhs, _⟩ := scenario2C1Lhs_propagate_ofEndpoints hy1 hr
    (by rw [hrLo]; exact le_max_left _ _) (by rw [hrHi]; exact min_le_left _ _) henv_y0
  change sumBoxToInterval (Interval.pi (scenario2C1Rhs.propagate
    (scenario2C1Lhs.propagate env _) _)) = _
  rw [hroot, hpLhs]
  let env₁ := Function.update env (Sum.inr 0)
    (Interval.ofEndpoints (rLo / 2) (rHi / 2) (by linarith))
  have henv₁_x0 : env₁ (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := by simp [env₁, henv_x0]
  have henv₁_y1 : env₁ (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := by simp [env₁, henv_y1]
  have hpRhs : scenario2C1Rhs.propagate env₁ (Interval.ofEndpoints rLo rHi hr) =
      Function.update (Function.update env₁ (Sum.inl 0) (Interval.ofEndpoints xLo' xHi' hx'))
        (Sum.inr 1) (Interval.ofEndpoints y2Lo' y2Hi' hy2') := by
    rw [scenario2C1Rhs_def]
    dsimp only [IntervalExpr.propagate_sub, IntervalExpr.evalInterval_var,
      IntervalExpr.evalInterval_sq, IntervalExpr.propagate_var, IntervalExpr.propagate_sq]
    rw [henv₁_x0, henv₁_y1, hsq_eq]
    have hpsl : Interval.ofEndpoints xLo xHi hx ⊓
        projSubLeft (Interval.ofEndpoints rLo rHi hr)
          (Interval.ofEndpoints xLo xHi hx) (Interval.ofEndpoints sqLo sqHi hsq) =
        Interval.ofEndpoints xLo' xHi' hx' := by
      rw [inf_eq_right.2 (projSubLeft_le _ _ _), projSubLeft_def, Interval.add_ofEndpoints,
        Interval.inf_ofEndpoints_of_le _ _ (by linarith)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨hxLo'.symm, hxHi'.symm⟩
    rw [hpsl, Function.update_self]
    have hupd_y1 : Function.update env₁ (Sum.inl 0)
        (Interval.ofEndpoints xLo' xHi' hx') (Sum.inr 1) =
        Interval.ofEndpoints y2Lo y2Hi hy2 := by simp [henv₁_y1]
    have hpsr : projSubRight (Interval.ofEndpoints rLo rHi hr)
        (Interval.ofEndpoints xLo' xHi' hx') (Interval.ofEndpoints sqLo sqHi hsq) =
        Interval.ofEndpoints sLo' sHi' hs' := by
      rw [projSubRight_def, Interval.sub_ofEndpoints,
        Interval.inf_ofEndpoints_of_le _ _ (by linarith)]
      exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨hsLo'.symm, hsHi'.symm⟩
    rw [hupd_y1, hpsr, inf_eq_right.2 (projSq_le _ _), hproj_y2]
  rw [hpRhs]
  exact sumBoxToInterval_pi_eq_jointBox hx' (by linarith) hy2'
    (by simp) (by simp [env₁]) (by simp)

private lemma scenario2Hc4C1_cross_zero {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2Lo : y2Lo ≤ 0) (hy2Hi : 0 ≤ y2Hi)
    {sqHi rLo rHi xLo' xHi' k y1Lo' y1Hi' y2Lo' y2Hi' : ℝ}
    (hsqHi : sqHi = max (y2Lo ^ 2) (y2Hi ^ 2)) (hk : 0 ≤ k)
    (hr : rLo ≤ rHi) (hx' : xLo' ≤ xHi') (hy1' : y1Lo' ≤ y1Hi') (hy2' : y2Lo' ≤ y2Hi')
    (hrLo : rLo = max (2 * y1Lo) (xLo - sqHi)) (hrHi : rHi = min (2 * y1Hi) xHi)
    (hxLo' : xLo' = max xLo rLo) (hxHi' : xHi' = min xHi (rHi + sqHi))
    (hsLo' : 0 = max 0 (xLo' - rHi)) (hsHi' : k ^ 2 = min sqHi (xHi' - rLo))
    (hy1Lo' : y1Lo' = rLo / 2) (hy1Hi' : y1Hi' = rHi / 2)
    (hy2Lo' : y2Lo' = max y2Lo (-k)) (hy2Hi' : y2Hi' = min y2Hi k) :
    scenario2Hc4C1
        (scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 (hy2Lo.trans hy2Hi)) =
      scenario2JointBox xLo' xHi' y1Lo' y1Hi' y2Lo' y2Hi' hx' hy1' hy2' := by
  have hsq0 : (0 : ℝ) ≤ sqHi := hsqHi ▸ le_max_of_le_left (sq_nonneg _)
  have hsq_eq : Interval.realSq (Interval.ofEndpoints y2Lo y2Hi (hy2Lo.trans hy2Hi)) =
      Interval.ofEndpoints 0 sqHi hsq0 := by
    rw [Interval.realSq_ofEndpoints_of_le_zero_of_zero_le _ hy2Lo hy2Hi]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨rfl, hsqHi.symm⟩
  have hp2 : projSq (Interval.ofEndpoints 0 (k ^ 2) (sq_nonneg k))
      (Interval.ofEndpoints y2Lo y2Hi (hy2Lo.trans hy2Hi)) =
      Interval.ofEndpoints y2Lo' y2Hi' hy2' := by
    rw [projSq_zero_sq hk hy2Lo hy2Hi]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨hy2Lo'.symm, hy2Hi'.symm⟩
  have hres := scenario2Hc4C1_jointBox hx hy1 (hy2Lo.trans hy2Hi) hsq0 hr hx' (sq_nonneg k) hy2'
    hsq_eq hrLo (by simpa using hrHi) (by simpa using hxLo') hxHi' hsLo' hsHi' hp2
  convert hres using 2

private lemma scenario2Cutoff_jointBox {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) (hlo : y1Lo ≤ scenario2ThreeMinus) :
    hc4CutoffContractor scenario2Tol scenario2ObjExpr ((27 : ℝ) : EReal)
        (scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      scenario2JointBox xLo xHi y1Lo (min y1Hi scenario2ThreeMinus) y2Lo y2Hi
        hx (le_min hy1 hlo) hy2 := by
  change sumBoxToInterval (hc4ReviseLe scenario2ObjExpr ((27 : ℝ) - scenario2Tol)
    (intervalToSumBox (scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2))) = _
  rw [← coe_jointNE, intervalToSumBox_coe, hc4ReviseLe_def, scenario2ObjExpr_def]
  dsimp only [IntervalExpr.evalInterval_cube, IntervalExpr.evalInterval_var,
    IntervalExpr.propagate_cube, IntervalExpr.propagate_var]
  let s := nonemptyIntervalToSumBox (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2)
  let env := (s : Interval (Fin 1 ⊕ Fin 2 → ℝ)).coord
  have henv_x0 : env (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := rfl
  have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints y1Lo y1Hi hy1 := rfl
  have henv_y1 : env (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := rfl
  have hlo3 : y1Lo ^ 3 ≤ 27 - scenario2Tol := by
    simpa only [scenario2ThreeMinus_cube] using
      (Odd.strictMono_pow (by decide : Odd 3)).monotone hlo
  have hcbrt_min : Real.signedCbrt (min (y1Hi ^ 3) (27 - scenario2Tol)) =
      min y1Hi scenario2ThreeMinus := by
    rcases le_total y1Hi scenario2ThreeMinus with hle | hge
    · have hle3 : y1Hi ^ 3 ≤ 27 - scenario2Tol := by
        simpa only [scenario2ThreeMinus_cube] using
          (Odd.strictMono_pow (by decide : Odd 3)).monotone hle
      rw [min_eq_left hle3, min_eq_left hle, Real.signedCbrt_cube]
    · have hge3 : 27 - scenario2Tol ≤ y1Hi ^ 3 := by
        simpa only [scenario2ThreeMinus_cube] using
          (Odd.strictMono_pow (by decide : Odd 3)).monotone hge
      rw [min_eq_right hge3, min_eq_right hge, ← scenario2ThreeMinus_def]
  have hp : env (Sum.inr 0) ⊓
      projCube (projLe (27 - scenario2Tol) (Interval.realCube (env (Sum.inr 0))))
        (env (Sum.inr 0)) =
      Interval.ofEndpoints y1Lo (min y1Hi scenario2ThreeMinus) (le_min hy1 hlo) := by
    rw [inf_eq_right.2 (projCube_le _ _), henv_y0, Interval.realCube_ofEndpoints,
      projLe_ofEndpoints_of_le _ hlo3, projCube_ofEndpoints]
    have hinf_le : max y1Lo (Real.signedCbrt (y1Lo ^ 3)) ≤
        min y1Hi (Real.signedCbrt (min (y1Hi ^ 3) (27 - scenario2Tol))) := by
      rw [Real.signedCbrt_cube, hcbrt_min, max_self, ← min_assoc, min_self]; exact le_min hy1 hlo
    rw [Interval.inf_ofEndpoints_of_le _ _ hinf_le]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2
      ⟨by rw [Real.signedCbrt_cube, max_self], by rw [hcbrt_min, ← min_assoc, min_self]⟩
  change sumBoxToInterval (Interval.pi (Function.update env (Sum.inr 0) _)) = _
  rw [hp]
  exact sumBoxToInterval_pi_eq_jointBox hx (le_min hy1 hlo) hy2
    (by simp [henv_x0]) (by simp) (by simp [henv_y1])

/-! ### Phase-by-phase contractions, stationarity, and branching-free trace -/

/-- First `HC4Revise` phase: contracting `scenario2Problem.initialBox`
(`[0, 16] × [0, 20] × [-10, 10]`) with respect to `2 * y₁ = x - y₂ ^ 2` yields
`[0, 16] × [0, 8] × [-4, 4]`. -/
theorem scenario2_phaseB_hc4 :
    scenario2Hc4C1 scenario2Problem.initialBox =
      scenario2JointBox 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) := by
  rw [scenario2Problem_initialBox]
  exact scenario2Hc4C1_cross_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (sqHi := 100) (rLo := 0) (rHi := 16) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Catalog-filtering effect of the first `HC4Revise` phase: among the six catalog items,
items `0, 3, 4` are discarded and `{1, 2, 5}` (`(3, 2)`, `(7, -3)`, `(1, -1)`) are retained in
`[0, 8] × [-4, 4]`. -/
theorem scenario2_phaseB_catalog_mem_iff (u : Fin 6) :
    scenario2PropMap u ∈ scenario2BoxY 0 8 (-4) 4 (by norm_num) (by norm_num) ↔
      u ∈ ({1, 2, 5} : Finset (Fin 6)) := by
  rw [scenario2BoxY_mem_iff]; fin_cases u <;> norm_num [scenario2PropMap]

private lemma scenario2_clutch_three_items {y1Lo y1Hi y2Lo y2Hi : ℝ}
    (h1 : y1Lo ≤ y1Hi) (h2 : y2Lo ≤ y2Hi)
    (hmem : ∀ u : Fin 6, scenario2PropMap u ∈ scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2 ↔
      u ∈ ({1, 2, 5} : Finset (Fin 6))) :
    clutch scenario2Problem.catalog
        (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2 : Interval (Fin 2 → ℝ)) =
      (scenario2BoxY 1 7 (-3) 2 (by norm_num) (by norm_num) : Interval (Fin 2 → ℝ)) := by
  let Y₀ := (scenario2BoxY y1Lo y1Hi y2Lo y2Hi h1 h2 : Interval (Fin 2 → ℝ))
  refine le_antisymm (clutch_le_of_inter_subset fun y ⟨hyB, hyC⟩ ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := scenario2Problem_mem_catalog_iff.1 hyC
    have hu := (hmem u).1 hyB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;>
      exact scenario2BoxY_mem_iff.2 (by norm_num [scenario2PropMap])
  · have hm1 : scenario2PropMap 1 ∈ clutch scenario2Problem.catalog Y₀ :=
      coe_inter_subset_clutch _ _
        ⟨(hmem 1).2 (by simp), scenario2Problem_mem_catalog_iff.2 ⟨1, rfl⟩⟩
    have hm2 : scenario2PropMap 2 ∈ clutch scenario2Problem.catalog Y₀ :=
      coe_inter_subset_clutch _ _
        ⟨(hmem 2).2 (by simp), scenario2Problem_mem_catalog_iff.2 ⟨2, rfl⟩⟩
    have hm5 : scenario2PropMap 5 ∈ clutch scenario2Problem.catalog Y₀ :=
      coe_inter_subset_clutch _ _
        ⟨(hmem 5).2 (by simp), scenario2Problem_mem_catalog_iff.2 ⟨5, rfl⟩⟩
    cases hcl : clutch scenario2Problem.catalog Y₀ with
    | bot => rw [hcl] at hm1; cases hm1
    | coe t =>
      rw [hcl] at hm1 hm2 hm5; rw [Interval.coe_le_coe]
      exact ⟨fun j ↦ by fin_cases j; exacts [hm5.1 0, hm2.1 1],
        fun j ↦ by fin_cases j; exacts [hm2.2 0, hm1.2 1]⟩

/-- First `CLUTCH` phase: contracting `[0, 16] × [0, 8] × [-4, 4]` with respect to
`scenario2Problem.catalog` yields `[0, 16] × [1, 7] × [-3, 2]`. -/
theorem scenario2_phaseC_clutch :
    clutchProd scenario2Problem.catalog
        (scenario2JointBox 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num)) =
      scenario2JointBox 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) := by
  rw [scenario2JointBox_def, scenario2JointBox_def, clutchProd_prod,
    scenario2_clutch_three_items _ _ scenario2_phaseB_catalog_mem_iff]

/-- Second `HC4Revise` step: contracting `[0, 16] × [1, 7] × [-3, 2]` with respect to
`2 * y₁ = x - y₂ ^ 2` tightens the continuous domain to `[2, 16] × [1, 7] × [-3, 2]`. -/
theorem scenario2_row3_hc4 :
    scenario2Hc4C1 (scenario2JointBox 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
      scenario2JointBox 2 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :=
  scenario2Hc4C1_cross_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (sqHi := 9) (rLo := 2) (rHi := 14) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Simultaneous constraint-only fixed-point stationarity: `[2, 16] × [1, 7] × [-3, 2]` is a
fixed point of both `scenario2Hc4C1` and `clutchProd scenario2Problem.catalog`, while still
retaining all three catalog items `1` (`(3, 2)`), `2` (`(7, -3)`), and `5` (`(1, -1)`). -/
theorem scenario2_row3_constraint_fixedPoint :
    let B := scenario2JointBox 2 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)
    scenario2Hc4C1 B = B ∧
      clutchProd scenario2Problem.catalog B = B ∧
      (∀ u : Fin 6, scenario2PropMap u ∈
        scenario2BoxY 1 7 (-3) 2 (by norm_num) (by norm_num) ↔
          u ∈ ({1, 2, 5} : Finset (Fin 6))) := by
  intro B
  have hcat : ∀ u : Fin 6, scenario2PropMap u ∈
      scenario2BoxY 1 7 (-3) 2 (by norm_num) (by norm_num) ↔
        u ∈ ({1, 2, 5} : Finset (Fin 6)) := fun u ↦ by
    rw [scenario2BoxY_mem_iff]; fin_cases u <;> norm_num [scenario2PropMap]
  refine ⟨?_, ?_, hcat⟩
  · exact scenario2Hc4C1_cross_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (sqHi := 9) (rLo := 2) (rHi := 14) (k := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [B]
    rw [scenario2JointBox_def, clutchProd_prod, scenario2_clutch_three_items _ _ hcat]

/-- Incumbent upper-bounding step: evaluating `candidateUpperBound` at the feasible second catalog
item `(fun _ ↦ 10, scenario2PropMap 1)` from initial bound `⊤` updates the incumbent to
`((27 : ℝ) : EReal)`. -/
theorem scenario2_upperBound_item2 (s : NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    candidateUpperBound scenario2Problem (fun _ ↦ (fun _ ↦ 10, scenario2PropMap 1)) ⊤ s =
      ((27 : ℝ) : EReal) := by
  have hmem : ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1) ∈ scenario2Problem.feasibleSet := by
    rw [scenario2_feasibleSet_eq_pair]; simp
  rw [candidateUpperBound_of_mem ⊤ hmem, min_top_left]; norm_num

/-- Dynamic objective-cutoff contraction: applying `hc4CutoffContractor` at incumbent `27` and
tolerance `scenario2Tol` contracts `[2, 16] × [1, 7] × [-3, 2]` to
`[2, 16] × [1, scenario2ThreeMinus] × [-3, 2]`. -/
theorem scenario2_phaseD_cutoff :
    hc4CutoffContractor scenario2Tol scenario2ObjExpr ((27 : ℝ) : EReal)
        (scenario2JointBox 2 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
      scenario2JointBox 2 16 1 scenario2ThreeMinus (-3) 2
        (by norm_num) scenario2ThreeMinus_bounds.1.le (by norm_num) := by
  rw [scenario2Cutoff_jointBox (by norm_num) (by norm_num) (by norm_num)
    scenario2ThreeMinus_bounds.1.le]
  have hmin : min 7 scenario2ThreeMinus = scenario2ThreeMinus :=
    min_eq_right (scenario2ThreeMinus_bounds.2.le.trans (by norm_num))
  simp_rw [hmin]

/-- Catalog elimination after the dynamic cutoff phase: both suboptimal catalog items `1` (`(3, 2)`)
and `2` (`(7, -3)`) are eliminated, leaving item `5` (`(1, -1)`) as the unique catalog item in
`[1, scenario2ThreeMinus] × [-3, 2]`. -/
theorem scenario2_phaseD_catalog_mem_iff (u : Fin 6) :
    scenario2PropMap u ∈ scenario2BoxY 1 scenario2ThreeMinus (-3) 2
        scenario2ThreeMinus_bounds.1.le (by norm_num) ↔ u = 5 := by
  rw [scenario2BoxY_mem_iff]
  have hb := scenario2ThreeMinus_bounds
  fin_cases u <;> simp only [scenario2PropMap, ↓reduceIte, Fin.zero_eta, Fin.isValue,
    Fin.mk_one, one_ne_zero]
  · exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ absurd h (by linarith), fun h ↦ by cases h⟩
  · exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ absurd h (by linarith), fun h ↦ by cases h⟩
  · exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ absurd h (by linarith), fun h ↦ by cases h⟩
  · exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ absurd h (by linarith), fun h ↦ by cases h⟩
  · exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ absurd h (by linarith), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨le_rfl, hb.1.le⟩, by norm_num⟩⟩

private lemma scenario2BoxY_pure_item6 :
    (scenario2BoxY 1 1 (-1) (-1) le_rfl le_rfl : Interval (Fin 2 → ℝ)) =
      Interval.pure (scenario2PropMap 5) := by
  change (_ : Interval (Fin 2 → ℝ)) =
    ((NonemptyInterval.pure (scenario2PropMap 5) : NonemptyInterval (Fin 2 → ℝ)) :
      Interval (Fin 2 → ℝ))
  rw [Interval.coe_inj]; ext j <;> fin_cases j <;> rfl

/-- Second `CLUTCH` phase: contracting `[2, 16] × [1, scenario2ThreeMinus] × [-3, 2]` with respect
to `scenario2Problem.catalog` collapses the property box to the unique surviving item `(1, -1)`,
yielding `[2, 16] × [1, 1] × [-1, -1]`. -/
theorem scenario2_phaseE_clutch :
    clutchProd scenario2Problem.catalog
        (scenario2JointBox 2 16 1 scenario2ThreeMinus (-3) 2
          (by norm_num) scenario2ThreeMinus_bounds.1.le (by norm_num)) =
      scenario2JointBox 2 16 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl := by
  rw [scenario2JointBox_def, scenario2JointBox_def, clutchProd_prod, scenario2BoxY_pure_item6]
  congr 1; rw [clutch_eq_pure_iff]; ext y
  simp only [mem_inter_iff, SetLike.mem_coe, scenario2Problem_mem_catalog_iff, mem_singleton_iff]
  exact ⟨fun ⟨hyB, u, hyu⟩ ↦ hyu ▸ by rw [(scenario2_phaseD_catalog_mem_iff u).1 (hyu ▸ hyB)],
    fun hy ↦ hy ▸ ⟨(scenario2_phaseD_catalog_mem_iff 5).2 rfl, ⟨5, rfl⟩⟩⟩

private lemma scenario2JointBox_three_pure :
    scenario2JointBox 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl =
      Interval.pure ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5) := by
  rw [← coe_jointNE]
  change (_ : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
    ((NonemptyInterval.pure ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5) :
      NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)))
  rw [Interval.coe_inj]
  ext; · rfl
  · rename_i j; fin_cases j <;> rfl
  · rfl
  · rename_i j; fin_cases j <;> rfl

private lemma scenario2Hc4C1_at_item6 {xLo xHi : ℝ} (hlo : xLo ≤ 3) (hhi : 3 ≤ xHi) :
    scenario2Hc4C1 (scenario2JointBox xLo xHi 1 1 (-1) (-1) (hlo.trans hhi) le_rfl le_rfl) =
      scenario2JointBox 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl := by
  have hsq1 : Interval.realSq (Interval.ofEndpoints (-1) (-1) le_rfl) =
      Interval.ofEndpoints 1 1 le_rfl := by
    rw [Interval.ofEndpoints_eq_pure, Interval.realSq_pure, ← Interval.ofEndpoints_eq_pure]
    exact Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨by norm_num, by norm_num⟩
  have hp2 : projSq (Interval.ofEndpoints 1 1 le_rfl)
      (Interval.ofEndpoints (-1) (-1) le_rfl) = Interval.ofEndpoints (-1) (-1) le_rfl := by
    refine le_antisymm (projSq_le _ _) ?_
    have hmem : (-1 : ℝ) ∈ projSq (Interval.ofEndpoints 1 1 le_rfl)
        (Interval.ofEndpoints (-1) (-1) le_rfl) := mem_projSq (by simp) (by norm_num)
    cases hJ : projSq (Interval.ofEndpoints 1 1 le_rfl)
        (Interval.ofEndpoints (-1) (-1) le_rfl) with
    | bot => rw [hJ] at hmem; cases hmem
    | coe _ => rw [hJ] at hmem; exact Interval.coe_le_coe.2 ⟨hmem.1, hmem.2⟩
  have hrLo : (2 : ℝ) = max (2 * 1) (xLo - 1) := by
    rw [max_eq_left (show xLo - 1 ≤ 2 * 1 by linarith)]; norm_num
  have hrHi : (2 : ℝ) = min (2 * 1) (xHi - 1) := by
    rw [min_eq_left (show (2 : ℝ) * 1 ≤ xHi - 1 by linarith)]; norm_num
  have hxLo' : (3 : ℝ) = max xLo (2 + 1) := by
    rw [max_eq_right (show xLo ≤ 2 + 1 by linarith)]; norm_num
  have hxHi' : (3 : ℝ) = min xHi (2 + 1) := by
    rw [min_eq_right (show (2 : ℝ) + 1 ≤ xHi by linarith)]; norm_num
  have hres := scenario2Hc4C1_jointBox (hlo.trans hhi) le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl
    hsq1 hrLo hrHi hxLo' hxHi' (by norm_num) (by norm_num) hp2
  convert hres using 2 <;> norm_num

/-- Final `HC4Revise` phase: contracting `[2, 16] × [1, 1] × [-1, -1]` with respect to
`2 * y₁ = x - y₂ ^ 2` collapses the continuous coordinate to `x = 3`, producing the optimal
singleton `[3, 3] × [1, 1] × [-1, -1] = Interval.pure (fun _ ↦ 3, scenario2PropMap 5)`. -/
theorem scenario2_phaseF_hc4 :
    scenario2Hc4C1 (scenario2JointBox 2 16 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl) =
        scenario2JointBox 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl ∧
      scenario2JointBox 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl =
        Interval.pure ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5) :=
  ⟨scenario2Hc4C1_at_item6 (by norm_num) (by norm_num), scenario2JointBox_three_pure⟩

/-- Complete branching-free propagation trace: composing the six alternating `HC4Revise`, `CLUTCH`,
and dynamic objective-cutoff phases at incumbent `27` contracts `scenario2Problem.initialBox`
directly to the global optimum singleton `Interval.pure (fun _ ↦ 3, scenario2PropMap 5)` without
any spatial bisection. -/
theorem scenario2_branchingFree_trace :
    scenario2Hc4C1
        (clutchProd scenario2Problem.catalog
          (hc4CutoffContractor scenario2Tol scenario2ObjExpr ((27 : ℝ) : EReal)
            (scenario2Hc4C1
              (clutchProd scenario2Problem.catalog
                (scenario2Hc4C1 scenario2Problem.initialBox))))) =
      Interval.pure ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5) := by
  rw [scenario2_phaseB_hc4, scenario2_phaseC_clutch, scenario2_row3_hc4, scenario2_phaseD_cutoff,
    scenario2_phaseE_clutch, scenario2_phaseF_hc4.1, scenario2_phaseF_hc4.2]

/-! ### Concrete strategy bundle and finite-step `frameworkRun` convergence -/

/-- Combined incumbent upper-bounding strategy testing the feasible second catalog candidate
`(fun _ ↦ 10, scenario2PropMap 1)` followed by `midpointUpperBound`. -/
noncomputable def scenario2UpperBound (ub : EReal)
    (s : NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) : EReal :=
  midpointUpperBound scenario2Problem
    (candidateUpperBound scenario2Problem
      (fun _ ↦ ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1)) ub s) s

theorem scenario2UpperBound_def (ub : EReal)
    (s : NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    scenario2UpperBound ub s =
      midpointUpperBound scenario2Problem
        (candidateUpperBound scenario2Problem
          (fun _ ↦ ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1)) ub s) s := by rfl

/-- `scenario2UpperBound` satisfies `IsUpperBoundRule scenario2Problem`. -/
theorem scenario2UpperBound_isUpperBoundRule :
    IsUpperBoundRule scenario2Problem scenario2UpperBound := by
  have h₁ := isUpperBoundRule_candidateUpperBound scenario2Problem
    (fun _ ↦ ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1))
  have h₂ := isUpperBoundRule_midpointUpperBound scenario2Problem
  refine ⟨fun ub s ↦ (h₂.1 _ s).trans (h₁.1 ub s), fun ub s hlt ↦ ?_⟩
  rw [scenario2UpperBound_def] at hlt ⊢
  rcases lt_or_eq_of_le (h₂.1 _ s) with hlt₂ | heq₂
  · exact h₂.2 _ s hlt₂
  · rw [heq₂] at hlt ⊢; exact h₁.2 ub s hlt

/-- Concrete `FrameworkStrategies (Fin 1) (Fin 2)` instantiation for `scenario2Problem`. -/
noncomputable def scenario2Strategies : FrameworkStrategies (Fin 1) (Fin 2) where
  extract := dfsExtract
  lowerBound := intervalExprLowerBound scenario2ObjExpr
  filter := hc4ProblemFilter scenario2Problem scenario2Tol scenario2ObjExpr [(0, scenario2C1Expr)]
  upperBound := scenario2UpperBound
  branch := bisectPropertyCoord 0
  insertChildren := dfsInsertChildren

theorem scenario2Strategies_def :
    scenario2Strategies =
      { extract := dfsExtract
        lowerBound := intervalExprLowerBound scenario2ObjExpr
        filter := hc4ProblemFilter scenario2Problem scenario2Tol scenario2ObjExpr
          [(0, scenario2C1Expr)]
        upperBound := scenario2UpperBound
        branch := bisectPropertyCoord 0
        insertChildren := dfsInsertChildren } := by rfl
@[simp] theorem scenario2Strategies_extract :
    scenario2Strategies.extract = dfsExtract := by rfl
@[simp] theorem scenario2Strategies_lowerBound :
    scenario2Strategies.lowerBound = intervalExprLowerBound scenario2ObjExpr := by rfl
@[simp] theorem scenario2Strategies_filter :
    scenario2Strategies.filter =
      hc4ProblemFilter scenario2Problem scenario2Tol scenario2ObjExpr [(0, scenario2C1Expr)] := by
  rfl
@[simp] theorem scenario2Strategies_upperBound :
    scenario2Strategies.upperBound = scenario2UpperBound := by rfl
@[simp] theorem scenario2Strategies_branch :
    scenario2Strategies.branch = bisectPropertyCoord 0 := by rfl
@[simp] theorem scenario2Strategies_insertChildren :
    scenario2Strategies.insertChildren = dfsInsertChildren := by rfl

/-- All six strategy specifications hold simultaneously for `scenario2Strategies`. -/
theorem scenario2Strategies_specs :
    IsQueueExtractor scenario2Strategies.extract ∧
      IsChildInserter scenario2Strategies.insertChildren ∧
      IsLowerBoundRule scenario2Problem scenario2Strategies.lowerBound ∧
      IsDynamicFilterRule scenario2Problem scenario2Tol scenario2Strategies.filter ∧
      IsUpperBoundRule scenario2Problem scenario2Strategies.upperBound ∧
      IsBranchRule scenario2Strategies.branch := by
  refine ⟨isQueueExtractor_dfsExtract, isChildInserter_dfsInsertChildren,
    isLowerBoundRule_intervalExprLowerBound scenario2Problem scenario2ObjExpr_eval,
    isDynamicFilterRule_hc4ProblemFilter scenario2Problem scenario2Tol scenario2ObjExpr_eval ?_,
    scenario2UpperBound_isUpperBoundRule, isBranchRule_bisectPropertyCoord 0⟩
  rintro p hp x y; simp only [List.mem_singleton] at hp; rcases hp with rfl
  exact scenario2C1Expr_eval x y

private lemma scenario2LowerBound_jointBox {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    intervalExprLowerBound scenario2ObjExpr
        (scenario2JointBox xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      ((y1Lo ^ 3 : ℝ) : EReal) := by
  rw [← coe_jointNE, intervalExprLowerBound_coe, intervalToSumBox_coe, scenario2ObjExpr_def]
  dsimp only [IntervalExpr.evalInterval_cube, IntervalExpr.evalInterval_var]
  have hc0 : ((nonemptyIntervalToSumBox
      (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) :
        Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord (Sum.inr 0) =
      Interval.ofEndpoints y1Lo y1Hi hy1 := by
    rw [Interval.coord_coe, ← Interval.ofEndpoints_def]; rfl
  rw [hc0, Interval.realCube_ofEndpoints]; rfl

private lemma bisectPropertyCoord_zero_jointNE {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    bisectPropertyCoord 0 (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      (scenario2JointBox xLo xHi y1Lo ((y1Lo + y1Hi) / 2) y2Lo y2Hi hx (by linarith) hy2,
        scenario2JointBox xLo xHi ((y1Lo + y1Hi) / 2) y1Hi y2Lo y2Hi hx (by linarith) hy2) := by
  rw [bisectPropertyCoord_def, scenario2JointBox_def, scenario2JointBox_def]
  dsimp only [jointNE]
  have hsX : (⟨⟨(scenario2BoxX xLo xHi hx).fst, (scenario2BoxX xLo xHi hx).snd⟩,
      (scenario2BoxX xLo xHi hx).fst_le_snd⟩ : NonemptyInterval (Fin 1 → ℝ)) =
      scenario2BoxX xLo xHi hx := rfl
  have hsY : (⟨⟨(scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).fst,
      (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).snd⟩,
      (scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).fst_le_snd⟩ : NonemptyInterval (Fin 2 → ℝ)) =
      scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2 := rfl
  rw [hsX, hsY]
  have h1 : ((scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).bisectCoord 0).1 =
      scenario2BoxY y1Lo ((y1Lo + y1Hi) / 2) y2Lo y2Hi (by linarith) hy2 := by
    ext j
    · fin_cases j <;> simp [NonemptyInterval.fst_bisectCoord_fst]
    · fin_cases j <;>
        simp [NonemptyInterval.snd_bisectCoord_fst, NonemptyInterval.boxMidpoint_apply]
  have h2 : ((scenario2BoxY y1Lo y1Hi y2Lo y2Hi hy1 hy2).bisectCoord 0).2 =
      scenario2BoxY ((y1Lo + y1Hi) / 2) y1Hi y2Lo y2Hi (by linarith) hy2 := by
    ext j
    · fin_cases j <;>
        simp [NonemptyInterval.fst_bisectCoord_snd, NonemptyInterval.boxMidpoint_apply]
    · fin_cases j <;> simp [NonemptyInterval.snd_bisectCoord_snd]
  rw [h1, h2]

private lemma scenario2UpperBound_of_constr_ne {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) (ub : EReal)
    (hne : 2 * ((y1Lo + y1Hi) / 2) - ((xLo + xHi) / 2 - ((y2Lo + y2Hi) / 2) ^ 2) ≠ 0) :
    scenario2UpperBound ub (jointNE xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      min ub ((27 : ℝ) : EReal) := by
  classical
  have hmem : ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1) ∈ scenario2Problem.feasibleSet := by
    rw [scenario2_feasibleSet_eq_pair]; simp
  rw [scenario2UpperBound_def, candidateUpperBound_of_mem ub hmem]
  have h27 : (scenario2Problem.obj (fun _ ↦ 10) (scenario2PropMap 1) : EReal) =
      ((27 : ℝ) : EReal) := by norm_num
  rw [h27, midpointUpperBound_def]; dsimp only
  refine ite_eq_right_iff.2 fun hfeas ↦ absurd ?_ hne
  have hc := ((scenario2Problem.isFeasible_iff.1 hfeas).2.2.1 0)
  simp only [scenario2Problem_cLo, scenario2Problem_cHi, scenario2Problem_constr,
    NonemptyInterval.boxMidpoint_apply, jointNE, scenario2BoxX_fst, scenario2BoxX_snd,
    scenario2BoxY_fst_zero, scenario2BoxY_snd_zero, scenario2BoxY_fst_one,
    scenario2BoxY_snd_one] at hc
  linarith

private lemma clutch_left_child :
    clutchProd scenario2Problem.catalog
        (scenario2JointBox 0 16 1 4 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
      scenario2JointBox 0 16 1 3 (-1) 2 (by norm_num) (by norm_num) (by norm_num) := by
  rw [scenario2JointBox_def, scenario2JointBox_def, clutchProd_prod]; congr 1
  let Y₀ := (scenario2BoxY 1 4 (-3) 2 (by norm_num) (by norm_num) : Interval (Fin 2 → ℝ))
  refine le_antisymm (clutch_le_of_inter_subset fun y ⟨hyB, hyC⟩ ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := scenario2Problem_mem_catalog_iff.1 hyC
    change scenario2PropMap u ∈ scenario2BoxY 1 4 (-3) 2 (by norm_num) (by norm_num) at hyB
    change scenario2PropMap u ∈ scenario2BoxY 1 3 (-1) 2 (by norm_num) (by norm_num)
    rw [scenario2BoxY_mem_iff] at hyB ⊢
    fin_cases u <;> norm_num [scenario2PropMap] at hyB <;> norm_num [scenario2PropMap]
  · have hm1 : scenario2PropMap 1 ∈ clutch scenario2Problem.catalog Y₀ :=
      coe_inter_subset_clutch _ _ ⟨scenario2BoxY_mem_iff.2 (by norm_num),
        scenario2Problem_mem_catalog_iff.2 ⟨1, rfl⟩⟩
    have hm5 : scenario2PropMap 5 ∈ clutch scenario2Problem.catalog Y₀ :=
      coe_inter_subset_clutch _ _ ⟨scenario2BoxY_mem_iff.2 (by norm_num),
        scenario2Problem_mem_catalog_iff.2 ⟨5, rfl⟩⟩
    cases hcl : clutch scenario2Problem.catalog Y₀ with
    | bot => rw [hcl] at hm1; cases hm1
    | coe t =>
      rw [hcl] at hm1 hm5; rw [Interval.coe_le_coe]
      exact ⟨fun j ↦ by fin_cases j; exacts [hm5.1 0, hm5.1 1],
        fun j ↦ by fin_cases j; exacts [hm1.2 0, hm1.2 1]⟩

private lemma clutch_right_child :
    clutchProd scenario2Problem.catalog
        (scenario2JointBox 0 16 4 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
      scenario2JointBox 0 16 7 7 (-3) (-3) (by norm_num) le_rfl le_rfl := by
  rw [scenario2JointBox_def, scenario2JointBox_def, clutchProd_prod]; congr 1
  have hpure : (scenario2BoxY 7 7 (-3) (-3) le_rfl le_rfl : Interval (Fin 2 → ℝ)) =
      Interval.pure (scenario2PropMap 2) := by
    change (_ : Interval (Fin 2 → ℝ)) =
      ((NonemptyInterval.pure (scenario2PropMap 2) : NonemptyInterval (Fin 2 → ℝ)) :
        Interval (Fin 2 → ℝ))
    rw [Interval.coe_inj]; ext j <;> fin_cases j <;> rfl
  rw [hpure, clutch_eq_pure_iff]; ext y
  simp only [mem_inter_iff, SetLike.mem_coe, scenario2Problem_mem_catalog_iff, mem_singleton_iff]
  refine ⟨?_, fun hy ↦ hy ▸ ⟨scenario2BoxY_mem_iff.2 (by norm_num), ⟨2, rfl⟩⟩⟩
  rintro ⟨hyB, u, rfl⟩
  change scenario2PropMap u ∈ scenario2BoxY 4 7 (-3) 2 (by norm_num) (by norm_num) at hyB
  rw [scenario2BoxY_mem_iff] at hyB
  fin_cases u <;> norm_num [scenario2PropMap] at hyB ; rfl

private lemma clutch_at_item6 (xLo xHi : ℝ) (hx : xLo ≤ xHi) :
    clutchProd scenario2Problem.catalog
        (scenario2JointBox xLo xHi 1 1 (-1) (-1) hx le_rfl le_rfl) =
      scenario2JointBox xLo xHi 1 1 (-1) (-1) hx le_rfl le_rfl := by
  rw [scenario2JointBox_def, clutchProd_prod, scenario2BoxY_pure_item6]; congr 1
  rw [clutch_eq_pure_iff]; ext y
  simp only [mem_inter_iff, SetLike.mem_coe, Interval.mem_pure, scenario2Problem_mem_catalog_iff,
    mem_singleton_iff]
  exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, ⟨5, hy.symm⟩⟩⟩

/-- Exact seven-step convergence of `frameworkRun` on `scenario2Problem` from
`scenario2Problem.initialState` under `scenario2Strategies`, terminating with an empty queue and
optimal incumbent `((1 : ℝ) : EReal)`. -/
theorem scenario2_frameworkRun_eq :
    frameworkRun scenario2Problem scenario2Tol scenario2Strategies 7
        scenario2Problem.initialState =
      ⟨((1 : ℝ) : EReal), []⟩ := by
  let c₁ := scenario2JointBox 0 16 1 3 (-1) 2 (by norm_num) (by norm_num) (by norm_num)
  let c₂ := scenario2JointBox 0 16 7 7 (-3) (-3) (by norm_num) le_rfl le_rfl
  let b₂ := scenario2JointBox 2 10 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl
  let b₃ := scenario2JointBox 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl
  have hstep1 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      scenario2Problem.initialState =
      ⟨((27 : ℝ) : EReal), [(c₁, ((0 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ := by
    have hext : scenario2Strategies.extract scenario2Problem.initialState.queue =
        some ((scenario2Problem.initialBox, ⊥), []) := by
      rw [scenario2Strategies_extract, scenario2Problem.initialState_queue, dfsExtract_cons]
    have hbox : clutchProd scenario2Problem.catalog
        (scenario2Strategies.filter ⊤ scenario2Problem.initialBox) =
        (jointNE 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _) := by
      rw [scenario2Strategies_filter, hc4ProblemFilter_def, hc4CutoffContractor_top,
        ← scenario2Hc4C1_def, scenario2_phaseB_hc4, scenario2_phaseC_clutch, coe_jointNE]
    rw [frameworkStep_of_clutch_eq_coe scenario2Problem scenario2Tol scenario2Strategies hext
      (by simp) (by simp) hbox, scenario2Problem.initialState_ub]
    have hub : scenario2Strategies.upperBound ⊤
        (jointNE 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
        ((27 : ℝ) : EReal) := by
      rw [scenario2Strategies_upperBound,
        scenario2UpperBound_of_constr_ne _ _ _ ⊤ (by norm_num), min_top_left]
    have hlb : scenario2Strategies.lowerBound scenario2Problem.initialBox =
        ((0 : ℝ) : EReal) := by
      rw [scenario2Strategies_lowerBound, scenario2Problem_initialBox,
        scenario2LowerBound_jointBox]; norm_num
    have hbr := bisectPropertyCoord_zero_jointNE (xLo := 0) (xHi := 16) (y1Lo := 1) (y1Hi := 7)
      (y2Lo := -3) (y2Hi := 2) (by norm_num) (by norm_num) (by norm_num)
    have hbr1 : (scenario2Strategies.branch
        (jointNE 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num))).1 =
        scenario2JointBox 0 16 1 4 (-3) 2 (by norm_num) (by norm_num) (by norm_num) := by
      rw [scenario2Strategies_branch, hbr]; dsimp only; congr 1; norm_num
    have hbr2 : (scenario2Strategies.branch
        (jointNE 0 16 1 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num))).2 =
        scenario2JointBox 0 16 4 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) := by
      rw [scenario2Strategies_branch, hbr]; dsimp only; congr 1; norm_num
    rw [hub, hlb, hbr1, hbr2, clutch_left_child, clutch_right_child,
      scenario2Strategies_insertChildren, dfsInsertChildren_def]
  have hstep2 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((27 : ℝ) : EReal), [(c₁, ((0 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((27 : ℝ) : EReal),
        [(b₂, ((1 : ℝ) : EReal)), (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ := by
    have hext : scenario2Strategies.extract [(c₁, ((0 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))] =
        some ((c₁, ((0 : ℝ) : EReal)), [(c₂, ((0 : ℝ) : EReal))]) := by
      rw [scenario2Strategies_extract, dfsExtract_cons]
    have hlb : scenario2Strategies.lowerBound c₁ = ((1 : ℝ) : EReal) := by
      rw [scenario2Strategies_lowerBound]; dsimp only [c₁]
      rw [scenario2LowerBound_jointBox]; norm_num
    have hnp0 : ¬ IsPrunedByBound ((27 : ℝ) : EReal) ((0 : ℝ) : EReal) scenario2Tol := by
      rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff, scenario2Tol_def]; norm_num
    have hnp1 : ¬ IsPrunedByBound ((27 : ℝ) : EReal)
        (scenario2Strategies.lowerBound c₁) scenario2Tol := by
      rw [hlb, isPrunedByBound_coe, EReal.coe_lt_coe_iff, scenario2Tol_def]; norm_num
    have hhc4_c1 : scenario2Hc4C1 c₁ =
        scenario2JointBox 2 10 1 3 (-1) 2 (by norm_num) (by norm_num) (by norm_num) :=
      scenario2Hc4C1_cross_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (sqHi := 4) (rLo := 2) (rHi := 6) (k := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcut_c1 : hc4CutoffContractor scenario2Tol scenario2ObjExpr ((27 : ℝ) : EReal)
        (scenario2JointBox 2 10 1 3 (-1) 2 (by norm_num) (by norm_num) (by norm_num)) =
        scenario2JointBox 2 10 1 scenario2ThreeMinus (-1) 2
          (by norm_num) scenario2ThreeMinus_bounds.1.le (by norm_num) := by
      rw [scenario2Cutoff_jointBox (by norm_num) (by norm_num) (by norm_num)
        scenario2ThreeMinus_bounds.1.le]
      have hmin : min 3 scenario2ThreeMinus = scenario2ThreeMinus :=
        min_eq_right scenario2ThreeMinus_bounds.2.le
      simp_rw [hmin]
    have hcl_c1 : clutchProd scenario2Problem.catalog
        (scenario2JointBox 2 10 1 scenario2ThreeMinus (-1) 2
          (by norm_num) scenario2ThreeMinus_bounds.1.le (by norm_num)) = b₂ := by
      dsimp only [b₂]
      rw [scenario2JointBox_def, scenario2JointBox_def, clutchProd_prod, scenario2BoxY_pure_item6]
      congr 1; rw [clutch_eq_pure_iff]; ext y
      simp only [mem_inter_iff, SetLike.mem_coe, scenario2Problem_mem_catalog_iff,
        mem_singleton_iff]
      refine ⟨?_, fun hy ↦ hy ▸ ⟨scenario2BoxY_mem_iff.2
        ⟨⟨le_rfl, scenario2ThreeMinus_bounds.1.le⟩, by norm_num⟩, ⟨5, rfl⟩⟩⟩
      rintro ⟨hyB, u, rfl⟩
      change scenario2PropMap u ∈ scenario2BoxY 1 scenario2ThreeMinus (-1) 2
        scenario2ThreeMinus_bounds.1.le (by norm_num) at hyB
      have hyB' : scenario2PropMap u ∈ scenario2BoxY 1 scenario2ThreeMinus (-3) 2
          scenario2ThreeMinus_bounds.1.le (by norm_num) := by
        rw [scenario2BoxY_mem_iff] at hyB ⊢
        exact ⟨hyB.1, ⟨by linarith [hyB.2.1], hyB.2.2⟩⟩
      rw [(scenario2_phaseD_catalog_mem_iff u).1 hyB']
    have hbox : clutchProd scenario2Problem.catalog
        (scenario2Strategies.filter ((27 : ℝ) : EReal) c₁) =
        (jointNE 2 10 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl : Interval _) := by
      rw [scenario2Strategies_filter, hc4ProblemFilter_def, ← scenario2Hc4C1_def,
        hhc4_c1, hcut_c1, hcl_c1, coe_jointNE]
    rw [frameworkStep_of_clutch_eq_coe scenario2Problem scenario2Tol scenario2Strategies hext
      hnp0 hnp1 hbox]
    have hub : scenario2Strategies.upperBound ((27 : ℝ) : EReal)
        (jointNE 2 10 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl) = ((27 : ℝ) : EReal) := by
      rw [scenario2Strategies_upperBound,
        scenario2UpperBound_of_constr_ne _ _ _ _ (by norm_num), min_self]
    have hbr := bisectPropertyCoord_zero_jointNE (xLo := 2) (xHi := 10) (y1Lo := 1) (y1Hi := 1)
      (y2Lo := -1) (y2Hi := -1) (by norm_num) le_rfl le_rfl
    have hbr1 : (scenario2Strategies.branch
        (jointNE 2 10 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl)).1 = b₂ := by
      rw [scenario2Strategies_branch, hbr]; dsimp only [b₂]; congr 1; norm_num
    have hbr2 : (scenario2Strategies.branch
        (jointNE 2 10 1 1 (-1) (-1) (by norm_num) le_rfl le_rfl)).2 = b₂ := by
      rw [scenario2Strategies_branch, hbr]; dsimp only [b₂]; congr 1; norm_num
    rw [hub, hlb, hbr1, hbr2, clutch_at_item6, scenario2Strategies_insertChildren,
      dfsInsertChildren_def]
  have hstep3 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((27 : ℝ) : EReal),
        [(b₂, ((1 : ℝ) : EReal)), (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((1 : ℝ) : EReal),
        [(b₃, ((1 : ℝ) : EReal)), (b₃, ((1 : ℝ) : EReal)),
          (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ := by
    have hext : scenario2Strategies.extract
        [(b₂, ((1 : ℝ) : EReal)), (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))] =
        some ((b₂, ((1 : ℝ) : EReal)),
          [(b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]) := by
      rw [scenario2Strategies_extract, dfsExtract_cons]
    have hlb : scenario2Strategies.lowerBound b₂ = ((1 : ℝ) : EReal) := by
      rw [scenario2Strategies_lowerBound]; dsimp only [b₂]
      rw [scenario2LowerBound_jointBox]; norm_num
    have hnp1 : ¬ IsPrunedByBound ((27 : ℝ) : EReal) ((1 : ℝ) : EReal) scenario2Tol := by
      rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff, scenario2Tol_def]; norm_num
    have hnp_curr : ¬ IsPrunedByBound ((27 : ℝ) : EReal)
        (scenario2Strategies.lowerBound b₂) scenario2Tol := hlb ▸ hnp1
    have hcut_b3 :
        hc4CutoffContractor scenario2Tol scenario2ObjExpr ((27 : ℝ) : EReal) b₃ = b₃ := by
      dsimp only [b₃]
      rw [scenario2Cutoff_jointBox le_rfl le_rfl le_rfl scenario2ThreeMinus_bounds.1.le]
      have hmin : min 1 scenario2ThreeMinus = 1 := min_eq_left scenario2ThreeMinus_bounds.1.le
      simp_rw [hmin]
    have hbox : clutchProd scenario2Problem.catalog
        (scenario2Strategies.filter ((27 : ℝ) : EReal) b₂) =
        (jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl : Interval _) := by
      rw [scenario2Strategies_filter, hc4ProblemFilter_def, ← scenario2Hc4C1_def]
      dsimp only [b₂]
      rw [scenario2Hc4C1_at_item6 (by norm_num) (by norm_num), hcut_b3, clutch_at_item6,
        coe_jointNE]
    rw [frameworkStep_of_clutch_eq_coe scenario2Problem scenario2Tol scenario2Strategies hext
      hnp1 hnp_curr hbox]
    have hpure_ne : jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl =
        NonemptyInterval.pure ((fun _ ↦ 3 : Fin 1 → ℝ), scenario2PropMap 5) :=
      Interval.coe_inj.1 ((coe_jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl).trans
        scenario2JointBox_three_pure)
    have hub : scenario2Strategies.upperBound ((27 : ℝ) : EReal)
        (jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl) = ((1 : ℝ) : EReal) := by
      have hmem2 : ((fun _ ↦ 10 : Fin 1 → ℝ), scenario2PropMap 1) ∈
          scenario2Problem.feasibleSet := by
        rw [scenario2_feasibleSet_eq_pair]; simp
      rw [scenario2Strategies_upperBound, scenario2UpperBound_def,
        candidateUpperBound_of_mem _ hmem2, hpure_ne,
        midpointUpperBound_pure_of_isFeasible scenario2Problem _ scenario2_isGlobalMin.1]
      have h27 : (scenario2Problem.obj (fun _ ↦ 10) (scenario2PropMap 1) : EReal) =
          ((27 : ℝ) : EReal) := by norm_num
      have h1 : (scenario2Problem.obj (fun _ ↦ 3) (scenario2PropMap 5) : EReal) =
          ((1 : ℝ) : EReal) := by norm_num
      rw [h27, min_self, h1]
      exact min_eq_right (EReal.coe_le_coe_iff.2 (by norm_num))
    have hbr := bisectPropertyCoord_zero_jointNE (xLo := 3) (xHi := 3) (y1Lo := 1) (y1Hi := 1)
      (y2Lo := -1) (y2Hi := -1) le_rfl le_rfl le_rfl
    have hbr1 : (scenario2Strategies.branch
        (jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl)).1 = b₃ := by
      rw [scenario2Strategies_branch, hbr]; dsimp only [b₃]; congr 1; norm_num
    have hbr2 : (scenario2Strategies.branch
        (jointNE 3 3 1 1 (-1) (-1) le_rfl le_rfl le_rfl)).2 = b₃ := by
      rw [scenario2Strategies_branch, hbr]; dsimp only [b₃]; congr 1; norm_num
    rw [hub, hlb, hbr1, hbr2, clutch_at_item6, scenario2Strategies_insertChildren,
      dfsInsertChildren_def]
  have hp_one : IsPrunedByBound ((1 : ℝ) : EReal) ((1 : ℝ) : EReal) scenario2Tol := by
    rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff]; linarith [scenario2Tol_pos]
  have hstep4 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((1 : ℝ) : EReal), [(b₃, ((1 : ℝ) : EReal)), (b₃, ((1 : ℝ) : EReal)),
        (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((1 : ℝ) : EReal),
        [(b₃, ((1 : ℝ) : EReal)), (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ :=
    frameworkStep_of_pruned_prev scenario2Problem scenario2Tol scenario2Strategies
      (by rw [scenario2Strategies_extract, dfsExtract_cons]) hp_one
  have hstep5 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((1 : ℝ) : EReal),
        [(b₃, ((1 : ℝ) : EReal)), (b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((1 : ℝ) : EReal), [(b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ :=
    frameworkStep_of_pruned_prev scenario2Problem scenario2Tol scenario2Strategies
      (by rw [scenario2Strategies_extract, dfsExtract_cons]) hp_one
  have hstep6 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((1 : ℝ) : EReal), [(b₂, ((1 : ℝ) : EReal)), (c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((1 : ℝ) : EReal), [(c₂, ((0 : ℝ) : EReal))]⟩ :=
    frameworkStep_of_pruned_prev scenario2Problem scenario2Tol scenario2Strategies
      (by rw [scenario2Strategies_extract, dfsExtract_cons]) hp_one
  have hstep7 : frameworkStep scenario2Problem scenario2Tol scenario2Strategies
      ⟨((1 : ℝ) : EReal), [(c₂, ((0 : ℝ) : EReal))]⟩ =
      ⟨((1 : ℝ) : EReal), []⟩ := by
    have hnp0 : ¬ IsPrunedByBound ((1 : ℝ) : EReal) ((0 : ℝ) : EReal) scenario2Tol := by
      rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff, scenario2Tol_def]; norm_num
    have hlb_c2 : scenario2Strategies.lowerBound c₂ = ((343 : ℝ) : EReal) := by
      rw [scenario2Strategies_lowerBound]; dsimp only [c₂]
      rw [scenario2LowerBound_jointBox]; norm_num
    have hp_c2 : IsPrunedByBound ((1 : ℝ) : EReal)
        (scenario2Strategies.lowerBound c₂) scenario2Tol := by
      rw [hlb_c2, isPrunedByBound_coe, EReal.coe_lt_coe_iff, scenario2Tol_def]; norm_num
    exact frameworkStep_of_pruned_curr scenario2Problem scenario2Tol scenario2Strategies
      (by rw [scenario2Strategies_extract, dfsExtract_cons]) hnp0 hp_c2
  rw [frameworkRun_succ_of_queue_ne_nil _ _ _ 6 (by simp), hstep1,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 5 (by simp), hstep2,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 4 (by simp), hstep3,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 3 (by simp), hstep4,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 2 (by simp), hstep5,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 1 (by simp), hstep6,
    frameworkRun_succ_of_queue_ne_nil _ _ _ 0 (by simp), hstep7, frameworkRun_zero]

/-- Finite-step termination and exact global-minimum certification for `frameworkRun` on
`scenario2Problem` under `scenario2Strategies`. -/
theorem scenario2_frameworkRun_terminates :
    ∃ n : ℕ,
      (frameworkRun scenario2Problem scenario2Tol scenario2Strategies n
        scenario2Problem.initialState).queue = [] ∧
      (frameworkRun scenario2Problem scenario2Tol scenario2Strategies n
        scenario2Problem.initialState).ub = ((1 : ℝ) : EReal) :=
  ⟨7, by rw [scenario2_frameworkRun_eq], by rw [scenario2_frameworkRun_eq]⟩

end Papers.arxiv_2104_03652
