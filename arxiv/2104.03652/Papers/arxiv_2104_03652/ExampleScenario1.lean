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
# Worked `HC4Revise` Evaluation-Propagation Example and Single-Item Catalog Scenario

Formalization of the `FBBT`/`HC4Revise` syntax-tree trace on `2x = z - y^2` and the single-item
catalog propagation and spatial branch-and-bound scenario (`arXiv:2104.03652v5`, Sections 3.5,
4.1, and 4.2.1).

## Main declarations

- `fig1Lhs`, `fig1Rhs`, `fig1InitBox`, `fig1ResultBox`, `fig1_evalInterval_lhs`,
  `fig1_evalInterval_sq_y`, `fig1_evalInterval_rhs`, `fig1_root_inf`, `fig1_step3_projMulRight`,
  `fig1_step4_projSubLeft`, `fig1_step5_projSubRight`, `fig1_step6_projSq`, `fig1_hc4ReviseEq`,
  `fig1_feasible_subset_result`.
- `scenario1Tol`, `scenario1PropMap`, `scenario1DiscreteProblem`, `scenario1Problem`,
  `scenario1Box`, `scenario1ObjExpr`, `scenario1C1Lhs`, `scenario1C1Rhs`, `scenario1C1Expr`,
  `scenario1Hc4C1`, `scenario1Hc4C1_eq_hc4ReviseEq`, `scenario1_isDiscreteFeasible_iff`,
  `scenario1_feasibleSet_eq_singleton`, `scenario1_isGlobalMin`, `scenario1_globalMinVal`,
  `scenario1_isGlobalMin_with_any_obj`.
- `scenario1_phase_b_hc4`, `scenario1_phase_b_catalog_partition`, `scenario1_phase_c_clutch`,
  `scenario1_row3_hc4`, `scenario1_row3_fixedPoint`, `scenario1_phase_d_branch`,
  `scenario1_upper_clutch`, `scenario1_upper_hc4_eq_bot`, `scenario1_phase_e_clutch`,
  `scenario1_phase_f_hc4`, `scenario1Strategies`, `scenario1_frameworkRun_converges`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{fig:hc4}` (Section 3.5): `fig1Lhs`, `fig1Rhs`, `fig1InitBox`, `fig1ResultBox`,
  `fig1_evalInterval_lhs`, `fig1_evalInterval_sq_y`, `fig1_evalInterval_rhs`, `fig1_root_inf`,
  `fig1_step3_projMulRight`, `fig1_step4_projSubLeft`, `fig1_step5_projSubRight`,
  `fig1_step6_projSq`, `fig1_hc4ReviseEq`, `fig1_feasible_subset_result`.
- `\label{sec:results}`,
  `\label{tab:scenario1-catalog}`: `scenario1Tol`, `scenario1PropMap`,
  `scenario1DiscreteProblem`, `scenario1Problem`, `scenario1ObjExpr`, `scenario1C1Lhs`,
  `scenario1C1Rhs`, `scenario1C1Expr`, `scenario1Hc4C1`, `scenario1Hc4C1_eq_hc4ReviseEq`,
  `scenario1_isDiscreteFeasible_iff`, `scenario1_isFeasible_iff`,
  `scenario1_feasibleSet_eq_singleton`, `scenario1_isGlobalMin`, `scenario1_globalMinVal`,
  `scenario1_isGlobalMin_with_any_obj`.
- `\label{tab:scenario1-phases}`, `\label{fig:scenario1}`: `scenario1Box`, `scenario1_phase_b_hc4`,
  `scenario1_phase_b_catalog_partition`, `scenario1_phase_c_clutch`, `scenario1_row3_hc4`,
  `scenario1_row3_fixedPoint`, `scenario1_phase_d_branch`, `scenario1_upper_clutch`,
  `scenario1_upper_hc4_eq_bot`, `scenario1_phase_e_clutch`, `scenario1_phase_f_hc4`,
  `scenario1Strategies`, `scenario1_frameworkRun_converges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

private lemma sqrt_eq_of_sq {r s : ℝ} (hs : 0 ≤ s) (h : r = s ^ 2) : Real.sqrt r = s := by
  rw [h, Real.sqrt_sq hs]

/-! ### Part 1: Evaluation-propagation (`FBBT`/`HC4Revise`) trace on `2x = z - y^2` -/

/-- Left-hand syntax tree `2 * x` (coordinate `0` of `Fin 3`) for `2x = z - y^2`. -/
def fig1Lhs : IntervalExpr (Fin 3) := .mul (.const 2) (.var 0)
/-- Unfolded syntax-tree definition of `fig1Lhs`. -/
theorem fig1Lhs_def : fig1Lhs = .mul (.const 2) (.var 0) := by rfl
/-- Pointwise evaluation of `fig1Lhs`. -/
@[simp] theorem fig1Lhs_eval (w : Fin 3 → ℝ) : fig1Lhs.eval w = 2 * w 0 := by rfl

/-- Right-hand syntax tree `z - y^2` (coordinates `2` and `1` of `Fin 3`) for `2x = z - y^2`. -/
def fig1Rhs : IntervalExpr (Fin 3) := .sub (.var 2) (.sq (.var 1))
/-- Unfolded syntax-tree definition of `fig1Rhs`. -/
theorem fig1Rhs_def : fig1Rhs = .sub (.var 2) (.sq (.var 1)) := by rfl
/-- Pointwise evaluation of `fig1Rhs`. -/
@[simp] theorem fig1Rhs_eval (w : Fin 3 → ℝ) : fig1Rhs.eval w = w 2 - (w 1) ^ 2 := by rfl

/-- Initial box `[0, 20] × [-10, 10] × [0, 16]` in `Fin 3 → ℝ` for `2x = z - y^2`. -/
def fig1InitBox : NonemptyInterval (Fin 3 → ℝ) :=
  ⟨⟨fun i ↦ if i = 0 then 0 else if i = 1 then -10 else 0,
    fun i ↦ if i = 0 then 20 else if i = 1 then 10 else 16⟩, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Unfolded endpoint definition of `fig1InitBox`. -/
theorem fig1InitBox_def :
    fig1InitBox = ⟨⟨fun i ↦ if i = 0 then 0 else if i = 1 then -10 else 0,
      fun i ↦ if i = 0 then 20 else if i = 1 then 10 else 16⟩,
      fun i ↦ by fin_cases i <;> norm_num⟩ := by rfl

/-- Coordinatewise membership characterization of `fig1InitBox`. -/
@[simp] theorem fig1InitBox_mem_iff {w : Fin 3 → ℝ} :
    w ∈ fig1InitBox ↔ (0 ≤ w 0 ∧ w 0 ≤ 20) ∧ (-10 ≤ w 1 ∧ w 1 ≤ 10) ∧ (0 ≤ w 2 ∧ w 2 ≤ 16) := by
  rw [NonemptyInterval.mem_def, Pi.le_def, Pi.le_def, fig1InitBox_def]
  exact ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨by simpa using hl 0, by simpa using hu 0⟩,
      ⟨by simpa using hl 1, by simpa using hu 1⟩, ⟨by simpa using hl 2, by simpa using hu 2⟩⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i <;> simp [h0.1, h1.1, h2.1],
      fun i ↦ by fin_cases i <;> simp [h0.2, h1.2, h2.2]⟩⟩

private lemma fig1InitBox_coord_zero :
    (fig1InitBox : Interval (Fin 3 → ℝ)).coord 0 = Interval.ofEndpoints 0 20 (by norm_num) := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, fig1InitBox_def]; simp
private lemma fig1InitBox_coord_one :
    (fig1InitBox : Interval (Fin 3 → ℝ)).coord 1 =
      Interval.ofEndpoints (-10) 10 (by norm_num) := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, fig1InitBox_def]; simp
private lemma fig1InitBox_coord_two :
    (fig1InitBox : Interval (Fin 3 → ℝ)).coord 2 = Interval.ofEndpoints 0 16 (by norm_num) := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, fig1InitBox_def]; simp

/-- Contracted box `[0, 8] × [-4, 4] × [0, 16]` in `Fin 3 → ℝ` produced by `HC4Revise` on
`2x = z - y^2`. -/
def fig1ResultBox : NonemptyInterval (Fin 3 → ℝ) :=
  ⟨⟨fun i ↦ if i = 0 then 0 else if i = 1 then -4 else 0,
    fun i ↦ if i = 0 then 8 else if i = 1 then 4 else 16⟩, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Unfolded endpoint definition of `fig1ResultBox`. -/
theorem fig1ResultBox_def :
    fig1ResultBox = ⟨⟨fun i ↦ if i = 0 then 0 else if i = 1 then -4 else 0,
      fun i ↦ if i = 0 then 8 else if i = 1 then 4 else 16⟩,
      fun i ↦ by fin_cases i <;> norm_num⟩ := by rfl

/-- Coordinatewise membership characterization of `fig1ResultBox`. -/
@[simp] theorem fig1ResultBox_mem_iff {w : Fin 3 → ℝ} :
    w ∈ fig1ResultBox ↔ (0 ≤ w 0 ∧ w 0 ≤ 8) ∧ (-4 ≤ w 1 ∧ w 1 ≤ 4) ∧ (0 ≤ w 2 ∧ w 2 ≤ 16) := by
  rw [NonemptyInterval.mem_def, Pi.le_def, Pi.le_def, fig1ResultBox_def]
  exact ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨by simpa using hl 0, by simpa using hu 0⟩,
      ⟨by simpa using hl 1, by simpa using hu 1⟩, ⟨by simpa using hl 2, by simpa using hu 2⟩⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i <;> simp [h0.1, h1.1, h2.1],
      fun i ↦ by fin_cases i <;> simp [h0.2, h1.2, h2.2]⟩⟩

/-- Bottom-up interval evaluation of `2x` on `fig1InitBox` yields `[0, 40]`. -/
theorem fig1_evalInterval_lhs :
    fig1Lhs.evalInterval (fig1InitBox : Interval (Fin 3 → ℝ)).coord =
      Interval.ofEndpoints 0 40 (by norm_num) := by
  rw [fig1Lhs_def, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
    IntervalExpr.evalInterval_var, fig1InitBox_coord_zero,
    Interval.realMul_pure_pos_left (by norm_num) (by norm_num)]; norm_num

/-- Bottom-up interval evaluation of `y^2` on `fig1InitBox` yields `[0, 100]`. -/
theorem fig1_evalInterval_sq_y :
    (IntervalExpr.sq (.var (1 : Fin 3))).evalInterval (fig1InitBox : Interval (Fin 3 → ℝ)).coord =
      Interval.ofEndpoints 0 100 (by norm_num) := by
  rw [IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var, fig1InitBox_coord_one,
    Interval.realSq_ofEndpoints_of_le_zero_of_zero_le (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Bottom-up interval evaluation of `z - y^2` on `fig1InitBox` yields `[-100, 16]`. -/
theorem fig1_evalInterval_rhs :
    fig1Rhs.evalInterval (fig1InitBox : Interval (Fin 3 → ℝ)).coord =
      Interval.ofEndpoints (-100) 16 (by norm_num) := by
  rw [fig1Rhs_def, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_var,
    fig1_evalInterval_sq_y, fig1InitBox_coord_two, Interval.sub_ofEndpoints]; norm_num

/-- Root equality intersection `[0, 40] ⊓ [-100, 16] = [0, 16]` on `fig1InitBox`. -/
theorem fig1_root_inf :
    fig1Lhs.evalInterval (fig1InitBox : Interval (Fin 3 → ℝ)).coord ⊓
        fig1Rhs.evalInterval (fig1InitBox : Interval (Fin 3 → ℝ)).coord =
      Interval.ofEndpoints 0 16 (by norm_num) := by
  rw [fig1_evalInterval_lhs, fig1_evalInterval_rhs,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Backward multiplication projection onto `x`: `projMulRight [0, 16] [2, 2] [0, 20] = [0, 8]`. -/
theorem fig1_step3_projMulRight :
    projMulRight (Interval.ofEndpoints 0 16 (by norm_num)) (Interval.pure 2)
        (Interval.ofEndpoints 0 20 (by norm_num)) = Interval.ofEndpoints 0 8 (by norm_num) := by
  rw [projMulRight_pure_pos (by norm_num) (by norm_num),
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Backward left-subtraction projection onto `z`:
`projSubLeft [0, 16] [0, 16] [0, 100] = [0, 16]`. -/
theorem fig1_step4_projSubLeft :
    projSubLeft (Interval.ofEndpoints 0 16 (by norm_num)) (Interval.ofEndpoints 0 16 (by norm_num))
        (Interval.ofEndpoints 0 100 (by norm_num)) = Interval.ofEndpoints 0 16 (by norm_num) := by
  rw [projSubLeft_def, Interval.add_ofEndpoints,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Backward right-subtraction projection onto `y^2`:
`projSubRight [0, 16] [0, 16] [0, 100] = [0, 16]`. -/
theorem fig1_step5_projSubRight :
    projSubRight (Interval.ofEndpoints 0 16 (by norm_num))
        (Interval.ofEndpoints 0 16 (by norm_num))
        (Interval.ofEndpoints 0 100 (by norm_num)) = Interval.ofEndpoints 0 16 (by norm_num) := by
  rw [projSubRight_def, Interval.sub_ofEndpoints,
    Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Backward squaring projection onto `y`: `projSq [0, 16] [-10, 10] = [-4, 4]`. -/
theorem fig1_step6_projSq :
    projSq (Interval.ofEndpoints 0 16 (by norm_num)) (Interval.ofEndpoints (-10) 10 (by norm_num)) =
      Interval.ofEndpoints (-4) 4 (by norm_num) := by
  have h16 : Real.sqrt 16 = 4 := sqrt_eq_of_sq (by norm_num) (by norm_num)
  have h0 : Real.sqrt (max (0 : ℝ) 0) = 0 := by simp
  rw [projSq_ofEndpoints_of_nonneg (by norm_num) (by norm_num),
    Interval.inf_ofEndpoints_of_le (by norm_num) _ (by rw [h16, h0]; norm_num),
    Interval.inf_ofEndpoints_of_le (by norm_num) _ (by rw [h16, h0]; norm_num),
    Interval.sup_ofEndpoints, Interval.ofEndpoints_eq_ofEndpoints_iff]
  rw [h16, h0]; norm_num

/-- Full `HC4Revise` contraction of `[0, 20] × [-10, 10] × [0, 16]` with respect to `2x = z - y^2`
produces `[0, 8] × [-4, 4] × [0, 16]`. -/
theorem fig1_hc4ReviseEq :
    hc4ReviseEq fig1Lhs fig1Rhs (fig1InitBox : Interval (Fin 3 → ℝ)) =
      (fig1ResultBox : Interval (Fin 3 → ℝ)) := by
  rw [hc4ReviseEq_def, fig1_root_inf]
  let env := (fig1InitBox : Interval (Fin 3 → ℝ)).coord
  let root := Interval.ofEndpoints 0 16 (by norm_num)
  have henv0 : env 0 = Interval.ofEndpoints 0 20 (by norm_num) := fig1InitBox_coord_zero
  have h2mem : (2 : ℝ) ∈
      projMulLeft root (Interval.pure 2) (Interval.ofEndpoints 0 20 (by norm_num)) :=
    mem_projMulLeft (by simp) (u₂ := 0) (by norm_num) (by norm_num [root])
  let env₁ := Function.update env 0 (Interval.ofEndpoints 0 8 (by norm_num))
  have hlhs : fig1Lhs.propagate env root = env₁ := by
    rw [fig1Lhs_def, IntervalExpr.propagate_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, henv0, IntervalExpr.propagate_const_of_mem env h2mem]
    dsimp only
    rw [IntervalExpr.evalInterval_const, IntervalExpr.propagate_var, fig1_step3_projMulRight,
      henv0, Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]
    dsimp only [env₁]; congr 1
    rw [Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  have henv₁_1 : env₁ 1 = Interval.ofEndpoints (-10) 10 (by norm_num) := by
    simp [env₁, env, fig1InitBox_coord_one]
  have henv₁_2 : env₁ 2 = Interval.ofEndpoints 0 16 (by norm_num) := by
    simp [env₁, env, fig1InitBox_coord_two]
  have hsq₁ : (IntervalExpr.sq (.var (1 : Fin 3))).evalInterval env₁ =
      Interval.ofEndpoints 0 100 (by norm_num) := by
    rw [IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var, henv₁_1,
      Interval.realSq_ofEndpoints_of_le_zero_of_zero_le (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hupd₂ : Function.update env₁ 2 (env₁ 2 ⊓ root) = env₁ := by
    ext i; by_cases hi : i = 2
    · subst hi; simp [henv₁_2, root]
    · simp [hi]
  have hrhs : fig1Rhs.propagate env₁ root = (fig1ResultBox : Interval (Fin 3 → ℝ)).coord := by
    rw [fig1Rhs_def, IntervalExpr.propagate_sub, IntervalExpr.evalInterval_var, hsq₁, henv₁_2,
      fig1_step4_projSubLeft, IntervalExpr.propagate_var, hupd₂]
    dsimp only
    rw [IntervalExpr.evalInterval_var, henv₁_2, fig1_step5_projSubRight, IntervalExpr.propagate_sq,
      IntervalExpr.evalInterval_var, henv₁_1, fig1_step6_projSq, IntervalExpr.propagate_var,
      henv₁_1, Interval.inf_ofEndpoints_of_le (by norm_num) (by norm_num) (by norm_num)]
    ext i; rw [Interval.coord_coe, ← Interval.ofEndpoints_def, fig1ResultBox_def]
    fin_cases i <;> simp [env₁, env, fig1InitBox_coord_two] ; norm_num
  change Interval.pi (fig1Rhs.propagate (fig1Lhs.propagate env root) root) = _
  rw [hlhs, hrhs, Interval.pi_coord]

/-- Soundness corollary: every point of `fig1InitBox` satisfying `2x = z - y^2` lies in
`fig1ResultBox`. -/
theorem fig1_feasible_subset_result :
    ((fig1InitBox : Set (Fin 3 → ℝ)) ∩ {w | 2 * w 0 = w 2 - (w 1) ^ 2}) ⊆
      (fig1ResultBox : Set (Fin 3 → ℝ)) := by
  have h := (isContractor_hc4ReviseEq fig1Lhs fig1Rhs).inter_subset
    (fig1InitBox : Interval (Fin 3 → ℝ))
  rw [fig1_hc4ReviseEq] at h
  simpa only [Interval.coe_coe, fig1Lhs_eval, fig1Rhs_eval] using h

/-! ### Part 2: Five-item catalog problem and singleton global optimality (`Scenario 1`) -/

/-- Optimality tolerance `10⁻⁶` for the worked mixed categorical example. -/
noncomputable def scenario1Tol : ℝ := (1 : ℝ) / 1000000
/-- Unfolded rational definition of `scenario1Tol`. -/
theorem scenario1Tol_def : scenario1Tol = (1 : ℝ) / 1000000 := by rfl

/-- Five-item categorical property map `Fin 5 → (Fin 2 → ℝ)` sending indices `0..4` to
`(4, -8)`, `(3, 2)`, `(7, -3)`, `(14, 8)`, and `(19, -8)`. -/
def scenario1PropMap (u : Fin 5) (j : Fin 2) : ℝ :=
  match u with
  | 0 => if j = 0 then 4 else -8
  | 1 => if j = 0 then 3 else 2
  | 2 => if j = 0 then 7 else -3
  | 3 => if j = 0 then 14 else 8
  | 4 => if j = 0 then 19 else -8

/-- Unfolded pattern-match definition of `scenario1PropMap`. -/
theorem scenario1PropMap_def (u : Fin 5) (j : Fin 2) :
    scenario1PropMap u j = match u with
      | 0 => if j = 0 then 4 else -8 | 1 => if j = 0 then 3 else 2
      | 2 => if j = 0 then 7 else -3 | 3 => if j = 0 then 14 else 8
      | 4 => if j = 0 then 19 else -8 := by rfl

@[simp] theorem scenario1PropMap_zero_zero : scenario1PropMap 0 0 = 4 := by rfl
@[simp] theorem scenario1PropMap_zero_one : scenario1PropMap 0 1 = -8 := by rfl
@[simp] theorem scenario1PropMap_one_zero : scenario1PropMap 1 0 = 3 := by rfl
@[simp] theorem scenario1PropMap_one_one : scenario1PropMap 1 1 = 2 := by rfl
@[simp] theorem scenario1PropMap_two_zero : scenario1PropMap 2 0 = 7 := by rfl
@[simp] theorem scenario1PropMap_two_one : scenario1PropMap 2 1 = -3 := by rfl
@[simp] theorem scenario1PropMap_three_zero : scenario1PropMap 3 0 = 14 := by rfl
@[simp] theorem scenario1PropMap_three_one : scenario1PropMap 3 1 = 8 := by rfl
@[simp] theorem scenario1PropMap_four_zero : scenario1PropMap 4 0 = 19 := by rfl
@[simp] theorem scenario1PropMap_four_one : scenario1PropMap 4 1 = -8 := by rfl

/-- Discrete five-item catalog problem minimizing `y₁ ^ 3` subject to `2 y₁ - (x - y₂ ^ 2) = 0`
over `x ∈ [0, 16]`, `y ∈ [0, 20] × [-10, 10]`, and `u ∈ Fin 5`. -/
def scenario1DiscreteProblem : DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 5) where
  boxX := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
  boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩
  obj := fun _ y ↦ (y 0) ^ 3
  constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
  cLo := fun _ ↦ 0
  cHi := fun _ ↦ 0
  items := Finset.univ
  propMap := scenario1PropMap

/-- Unfolded record definition of `scenario1DiscreteProblem`. -/
theorem scenario1DiscreteProblem_def :
    scenario1DiscreteProblem =
      { boxX := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
        boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
          fun j ↦ by fin_cases j <;> norm_num⟩
        obj := fun _ y ↦ (y 0) ^ 3, constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
        cLo := fun _ ↦ 0, cHi := fun _ ↦ 0, items := Finset.univ, propMap := scenario1PropMap } :=
  by rfl

@[simp] theorem scenario1DiscreteProblem_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario1DiscreteProblem.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario1DiscreteProblem_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario1DiscreteProblem.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario1DiscreteProblem_cLo (k : Fin 1) :
    scenario1DiscreteProblem.cLo k = 0 := by rfl
@[simp] theorem scenario1DiscreteProblem_cHi (k : Fin 1) :
    scenario1DiscreteProblem.cHi k = 0 := by rfl
@[simp] theorem scenario1DiscreteProblem_items :
    scenario1DiscreteProblem.items = Finset.univ := by rfl
@[simp] theorem scenario1DiscreteProblem_propMap :
    scenario1DiscreteProblem.propMap = scenario1PropMap := by rfl

/-- Property-space `MixedCategoricalProblem` induced by `scenario1DiscreteProblem`. -/
noncomputable def scenario1Problem : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1) :=
  scenario1DiscreteProblem.toMixedProblem
/-- Unfolded definition of `scenario1Problem`. -/
theorem scenario1Problem_def : scenario1Problem = scenario1DiscreteProblem.toMixedProblem := by rfl

@[simp] theorem scenario1Problem_boxX :
    scenario1Problem.boxX = scenario1DiscreteProblem.boxX := by rfl
@[simp] theorem scenario1Problem_boxY :
    scenario1Problem.boxY = scenario1DiscreteProblem.boxY := by rfl
@[simp] theorem scenario1Problem_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario1Problem.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario1Problem_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario1Problem.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario1Problem_cLo (k : Fin 1) : scenario1Problem.cLo k = 0 := by rfl
@[simp] theorem scenario1Problem_cHi (k : Fin 1) : scenario1Problem.cHi k = 0 := by rfl

/-- Membership in `scenario1Problem.catalog` holds iff `y = scenario1PropMap u` for some `u`. -/
@[simp] theorem scenario1Problem_mem_catalog_iff {y : Fin 2 → ℝ} :
    y ∈ scenario1Problem.catalog ↔ ∃ u : Fin 5, scenario1PropMap u = y := by
  classical
  rw [scenario1Problem_def, scenario1DiscreteProblem.toMixedProblem_catalog,
    scenario1DiscreteProblem_items, scenario1DiscreteProblem_propMap, Finset.mem_image]; simp

/-- Nonempty joint box `[xLo, xHi] × ([y1Lo, y1Hi] × [y2Lo, y2Hi])` in
`(Fin 1 → ℝ) × (Fin 2 → ℝ)`. -/
def scenario1Box (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨⟨(fun _ ↦ xLo, fun j ↦ if j = 0 then y1Lo else y2Lo),
    (fun _ ↦ xHi, fun j ↦ if j = 0 then y1Hi else y2Hi)⟩,
   ⟨fun _ ↦ hx, fun j ↦ by fin_cases j <;> simp [hy1, hy2]⟩⟩

/-- Unfolded endpoint definition of `scenario1Box`. -/
theorem scenario1Box_def (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 =
      ⟨⟨(fun _ ↦ xLo, fun j ↦ if j = 0 then y1Lo else y2Lo),
        (fun _ ↦ xHi, fun j ↦ if j = 0 then y1Hi else y2Hi)⟩,
       ⟨fun _ ↦ hx, fun j ↦ by fin_cases j <;> simp [hy1, hy2]⟩⟩ := by rfl

/-- Coordinatewise membership characterization of `scenario1Box`. -/
@[simp] theorem scenario1Box_mem_iff {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    z ∈ scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 ↔
      (xLo ≤ z.1 0 ∧ z.1 0 ≤ xHi) ∧ (y1Lo ≤ z.2 0 ∧ z.2 0 ≤ y1Hi) ∧
      (y2Lo ≤ z.2 1 ∧ z.2 1 ≤ y2Hi) := by
  simp only [NonemptyInterval.mem_def, Prod.le_def, Pi.le_def, Fin.forall_fin_one,
    Fin.forall_fin_two, scenario1Box_def]; norm_num; tauto

private lemma coe_eq_scenario1Box {s : NonemptyInterval ((Fin 1 → ℝ) × (Fin 2 → ℝ))}
    {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ} {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi}
    (hx1 : s.fst.1 0 = xLo) (hx2 : s.snd.1 0 = xHi)
    (hy11 : s.fst.2 0 = y1Lo) (hy12 : s.snd.2 0 = y1Hi)
    (hy21 : s.fst.2 1 = y2Lo) (hy22 : s.snd.2 1 = y2Hi) :
    (s : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  rw [Interval.coe_inj, ← NonemptyInterval.toProd_injective.eq_iff, scenario1Box_def]
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
    (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
  · rw [Subsingleton.elim i 0]; exact hx1
  · fin_cases j <;> simp [hy11, hy21]
  · rw [Subsingleton.elim i 0]; exact hx2
  · fin_cases j <;> simp [hy12, hy22]

/-- `scenario1Problem.initialBox` equals `[0, 16] × [0, 20] × [-10, 10]`. -/
theorem scenario1Problem_initialBox_eq :
    scenario1Problem.initialBox =
      (scenario1Box 0 16 0 20 (-10) 10 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  rw [MixedCategoricalProblem.initialBox_def, scenario1Problem_boxX, scenario1Problem_boxY,
    Interval.coe_prod_coe]; rfl

/-- Degenerate `[10, 10] × [3, 3] × [2, 2]` box equals `Interval.pure` at `(10, (3, 2))`. -/
theorem scenario1Box_ten_three_two_eq_pure :
    (scenario1Box 10 10 3 3 2 2 le_rfl le_rfl le_rfl : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      Interval.pure (fun _ ↦ 10, scenario1PropMap 1) :=
  (coe_eq_scenario1Box (s := NonemptyInterval.pure (fun _ ↦ 10, scenario1PropMap 1))
    rfl rfl rfl rfl rfl rfl).symm

/-- Unique discrete feasibility: `(x, u)` is discretely feasible for `scenario1DiscreteProblem` if
and only if `x = fun _ ↦ 10` and `u = 1` (property vector `(3, 2)`). -/
theorem scenario1_isDiscreteFeasible_iff {x : Fin 1 → ℝ} {u : Fin 5} :
    scenario1DiscreteProblem.IsDiscreteFeasible x u ↔ x = (fun _ ↦ 10) ∧ u = 1 := by
  rw [DiscreteCatalogProblem.isDiscreteFeasible_iff]
  refine ⟨fun ⟨hx, _, hc, _⟩ ↦ ?_, ?_⟩
  · have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 16 := ⟨hx.1 0, hx.2 0⟩
    have hc0 := hc 0
    simp only [scenario1DiscreteProblem_cLo, scenario1DiscreteProblem_cHi,
      scenario1DiscreteProblem_constr, scenario1DiscreteProblem_propMap] at hc0
    fin_cases u <;> simp only [scenario1PropMap_def] at hc0 <;> norm_num at hc0
    · linarith
    · exact ⟨funext fun i ↦ by rw [Subsingleton.elim i 0]; linarith, rfl⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨fun _ ↦ by norm_num [scenario1DiscreteProblem_def],
        fun _ ↦ by norm_num [scenario1DiscreteProblem_def]⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num [scenario1DiscreteProblem_def],
        fun j ↦ by fin_cases j <;> norm_num [scenario1DiscreteProblem_def]⟩,
      fun _ ↦ by norm_num, Finset.mem_univ 1⟩

/-- Property-space feasibility characterization for `scenario1Problem`: `(x, y)` is feasible if and
only if `x = fun _ ↦ 10` and `y = scenario1PropMap 1`. -/
theorem scenario1_isFeasible_iff {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    scenario1Problem.IsFeasible x y ↔ x = (fun _ ↦ 10) ∧ y = scenario1PropMap 1 := by
  rw [scenario1Problem_def, ← scenario1DiscreteProblem.exists_isDiscreteFeasible_iff_isFeasible]
  refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨1, scenario1_isDiscreteFeasible_iff.2 ⟨hx, rfl⟩,
      by simpa using hy.symm⟩⟩
  rcases scenario1_isDiscreteFeasible_iff.1 hu with ⟨rfl, rfl⟩; exact ⟨rfl, hy.symm⟩

/-- The feasible set of `scenario1Problem` is the singleton `{(fun _ ↦ 10, scenario1PropMap 1)}`. -/
theorem scenario1_feasibleSet_eq_singleton :
    scenario1Problem.feasibleSet = {(fun _ ↦ 10, scenario1PropMap 1)} := by
  ext ⟨x, y⟩
  rw [MixedCategoricalProblem.mem_feasibleSet_iff, scenario1_isFeasible_iff, mem_singleton_iff,
    Prod.mk.injEq]

/-- `(fun _ ↦ 10, 1)` is the unique discrete global minimizer of `scenario1DiscreteProblem`. -/
theorem scenario1_isDiscreteGlobalMin :
    scenario1DiscreteProblem.IsDiscreteGlobalMin (fun _ ↦ 10) 1 := by
  rw [DiscreteCatalogProblem.isDiscreteGlobalMin_iff]
  refine ⟨scenario1_isDiscreteFeasible_iff.2 ⟨rfl, rfl⟩, fun x' u' h' ↦ ?_⟩
  rcases scenario1_isDiscreteFeasible_iff.1 h' with ⟨rfl, rfl⟩; exact le_rfl

/-- `(fun _ ↦ 10, scenario1PropMap 1)` is the global minimizer of `scenario1Problem`. -/
theorem scenario1_isGlobalMin : scenario1Problem.IsGlobalMin (fun _ ↦ 10) (scenario1PropMap 1) :=
  (scenario1DiscreteProblem.isDiscreteGlobalMin_iff_isGlobalMin.1 scenario1_isDiscreteGlobalMin).2

/-- The global minimum value of `scenario1Problem` is `27`. -/
theorem scenario1_globalMinVal : scenario1Problem.globalMinVal = ((27 : ℝ) : EReal) := by
  rw [scenario1Problem.globalMinVal_eq_coe_of_isGlobalMin scenario1_isGlobalMin]; norm_num

/-- Objective-independence of the optimal solution in `Scenario 1`:
`(fun _ ↦ 10, scenario1PropMap 1)` is globally optimal for every objective `obj'`. -/
theorem scenario1_isGlobalMin_with_any_obj (obj' : (Fin 1 → ℝ) → (Fin 2 → ℝ) → ℝ) :
    ({ scenario1Problem with obj := obj' }).IsGlobalMin (fun _ ↦ 10) (scenario1PropMap 1) := by
  have hfeas_eq : ∀ x y, ({ scenario1Problem with obj := obj' }).IsFeasible x y ↔
      scenario1Problem.IsFeasible x y := fun _ _ ↦ Iff.rfl
  rw [MixedCategoricalProblem.isGlobalMin_iff, hfeas_eq]
  refine ⟨scenario1_isFeasible_iff.2 ⟨rfl, rfl⟩, fun x' y' h' ↦ ?_⟩
  rcases scenario1_isFeasible_iff.1 ((hfeas_eq x' y').1 h') with ⟨rfl, rfl⟩; exact le_rfl

/-! ### Part 3: Syntax trees and `HC4Revise` equality/inequality equivalence -/

/-- Objective syntax tree `y₁ ^ 3` on `Fin 1 ⊕ Fin 2`. -/
def scenario1ObjExpr : IntervalExpr (Fin 1 ⊕ Fin 2) := .cube (.var (Sum.inr 0))
/-- Unfolded syntax-tree definition of `scenario1ObjExpr`. -/
theorem scenario1ObjExpr_def : scenario1ObjExpr = .cube (.var (Sum.inr 0)) := by rfl
/-- Pointwise evaluation of `scenario1ObjExpr` agrees with `scenario1Problem.obj`. -/
@[simp] theorem scenario1ObjExpr_eval (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario1ObjExpr.eval (Sum.elim x y) = (y 0) ^ 3 := by rfl

/-- Left-hand syntax tree `2 * y₁` of constraint `c₁` on `Fin 1 ⊕ Fin 2`. -/
def scenario1C1Lhs : IntervalExpr (Fin 1 ⊕ Fin 2) := .mul (.const 2) (.var (Sum.inr 0))
/-- Unfolded syntax-tree definition of `scenario1C1Lhs`. -/
theorem scenario1C1Lhs_def : scenario1C1Lhs = .mul (.const 2) (.var (Sum.inr 0)) := by rfl
/-- Pointwise evaluation of `scenario1C1Lhs`. -/
@[simp] theorem scenario1C1Lhs_eval (w : Fin 1 ⊕ Fin 2 → ℝ) :
    scenario1C1Lhs.eval w = 2 * w (Sum.inr 0) := by rfl

/-- Right-hand syntax tree `x - y₂ ^ 2` of constraint `c₁` on `Fin 1 ⊕ Fin 2`. -/
def scenario1C1Rhs : IntervalExpr (Fin 1 ⊕ Fin 2) :=
  .sub (.var (Sum.inl 0)) (.sq (.var (Sum.inr 1)))
/-- Unfolded syntax-tree definition of `scenario1C1Rhs`. -/
theorem scenario1C1Rhs_def :
    scenario1C1Rhs = .sub (.var (Sum.inl 0)) (.sq (.var (Sum.inr 1))) := by rfl
/-- Pointwise evaluation of `scenario1C1Rhs`. -/
@[simp] theorem scenario1C1Rhs_eval (w : Fin 1 ⊕ Fin 2 → ℝ) :
    scenario1C1Rhs.eval w = w (Sum.inl 0) - (w (Sum.inr 1)) ^ 2 := by rfl

/-- Residual syntax tree `2 * y₁ - (x - y₂ ^ 2)` of constraint `c₁` on `Fin 1 ⊕ Fin 2`. -/
def scenario1C1Expr : IntervalExpr (Fin 1 ⊕ Fin 2) := .sub scenario1C1Lhs scenario1C1Rhs
/-- Unfolded syntax-tree definition of `scenario1C1Expr`. -/
theorem scenario1C1Expr_def : scenario1C1Expr = .sub scenario1C1Lhs scenario1C1Rhs := by rfl
/-- Pointwise evaluation of `scenario1C1Expr` agrees with `scenario1Problem.constr`. -/
@[simp] theorem scenario1C1Expr_eval (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario1C1Expr.eval (Sum.elim x y) = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl

/-- `HC4Revise` contractor for constraint `c₁` on joint boxes in `(Fin 1 → ℝ) × (Fin 2 → ℝ)`. -/
noncomputable def scenario1Hc4C1
    (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  hc4ConstraintsContractor scenario1Problem [(0, scenario1C1Expr)] B
/-- Unfolded definition of `scenario1Hc4C1`. -/
theorem scenario1Hc4C1_def (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    scenario1Hc4C1 B = hc4ConstraintsContractor scenario1Problem [(0, scenario1C1Expr)] B := by rfl

/-- `scenario1Hc4C1` is a Chabert--Jaulin contractor for `scenario1Problem.constraintSet`. -/
theorem scenario1Hc4C1_isContractor :
    IsContractor scenario1Problem.constraintSet scenario1Hc4C1 := by
  rw [funext scenario1Hc4C1_def]
  refine isContractor_hc4ConstraintsContractor scenario1Problem fun p hp x y ↦ ?_
  simp only [List.mem_singleton] at hp; subst hp; simp

/-- Exact agreement between the residual two-sided contractor `scenario1Hc4C1` (`0 ≤ e₁ - e₂ ≤ 0`)
and the lifted equality contractor `hc4ReviseEq scenario1C1Lhs scenario1C1Rhs` on every box `B`. -/
theorem scenario1Hc4C1_eq_hc4ReviseEq (B : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :
    scenario1Hc4C1 B =
      sumBoxToInterval (hc4ReviseEq scenario1C1Lhs scenario1C1Rhs (intervalToSumBox B)) := by
  rw [scenario1Hc4C1_def, hc4ConstraintsContractor_def, List.foldl_cons, List.foldl_nil]
  dsimp only; rw [scenario1Problem_cLo, scenario1Problem_cHi]; congr 1
  cases B with
  | bot => simp
  | coe s =>
    rw [intervalToSumBox_coe, hc4ReviseIcc_def, hc4ReviseEq_def]
    let sSum := nonemptyIntervalToSumBox s
    let env := (sSum : Interval (Fin 1 ⊕ Fin 2 → ℝ)).coord
    let a₁ := sSum.fst (Sum.inr 0); let b₁ := sSum.snd (Sum.inr 0)
    have hab₁ : a₁ ≤ b₁ := sSum.fst_le_snd (Sum.inr 0)
    have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints a₁ b₁ hab₁ := by
      dsimp only [env]; rw [Interval.coord_coe, ← Interval.ofEndpoints_def]
    have hI₁ : scenario1C1Lhs.evalInterval env =
        Interval.ofEndpoints (2 * a₁) (2 * b₁) (by linarith) := by
      rw [scenario1C1Lhs_def, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
        IntervalExpr.evalInterval_var, henv_y0, Interval.realMul_pure_pos_left (by norm_num) hab₁]
    have hex₂ : ∃ (a₂ b₂ : ℝ), ∃ hab₂ : a₂ ≤ b₂,
        scenario1C1Rhs.evalInterval env = Interval.ofEndpoints a₂ b₂ hab₂ := by
      have hmem := scenario1C1Rhs.mem_evalInterval (env := env) fun v ↦
        Interval.mem_coord_of_mem
          (show sSum.fst ∈ (sSum : Interval _) from ⟨le_rfl, sSum.fst_le_snd⟩) v
      cases h : scenario1C1Rhs.evalInterval env with
      | bot => rw [h] at hmem; cases hmem
      | coe t₂ => exact ⟨t₂.fst, t₂.snd, t₂.fst_le_snd, rfl⟩
    obtain ⟨a₂, b₂, hab₂, hI₂⟩ := hex₂
    have heval_sub : scenario1C1Expr.evalInterval env =
        Interval.ofEndpoints (2 * a₁ - b₂) (2 * b₁ - a₂) (by linarith) := by
      rw [scenario1C1Expr_def, IntervalExpr.evalInterval_sub, hI₁, hI₂,
        Interval.sub_ofEndpoints]
    change Interval.pi (scenario1C1Expr.propagate env
        (projIcc 0 0 (scenario1C1Expr.evalInterval env))) =
      Interval.pi (scenario1C1Rhs.propagate (scenario1C1Lhs.propagate env
        (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))
        (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))
    rcases le_or_gt (max (2 * a₁) a₂) (min (2 * b₁) b₂) with hle | hgt
    · let r₁ := max (2 * a₁) a₂; let r₂ := min (2 * b₁) b₂
      have hroot : scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env =
          Interval.ofEndpoints r₁ r₂ hle := by
        rw [hI₁, hI₂, Interval.inf_ofEndpoints_of_le (by linarith) hab₂ hle]
      have ha1b2 : 2 * a₁ ≤ b₂ := (le_max_left _ _).trans (hle.trans (min_le_right _ _))
      have ha2b1 : a₂ ≤ 2 * b₁ := (le_max_right _ _).trans (hle.trans (min_le_left _ _))
      have htarget : projIcc 0 0 (scenario1C1Expr.evalInterval env) =
          Interval.ofEndpoints 0 0 le_rfl := by
        have hsub0 : max (2 * a₁ - b₂) 0 ≤ min (2 * b₁ - a₂) 0 := by
          rw [max_eq_right (sub_nonpos.2 ha1b2), min_eq_right (sub_nonneg.2 ha2b1)]
        rw [heval_sub, projIcc_of_le le_rfl,
          Interval.inf_ofEndpoints_of_le (by linarith) le_rfl hsub0]
        simp [max_eq_right (sub_nonpos.2 ha1b2), min_eq_right (sub_nonneg.2 ha2b1)]
      have hsubL : projSubLeft (Interval.ofEndpoints 0 0 le_rfl)
          (scenario1C1Lhs.evalInterval env) (scenario1C1Rhs.evalInterval env) =
          Interval.ofEndpoints r₁ r₂ hle := by
        rw [projSubLeft_def, hI₁, hI₂, Interval.add_ofEndpoints,
          Interval.inf_ofEndpoints_of_le (by linarith) (by linarith) (by simpa using hle)]
        simp [r₁, r₂]
      rw [htarget, hroot, scenario1C1Expr_def, IntervalExpr.propagate_sub, hsubL]; dsimp only
      let env₁ := scenario1C1Lhs.propagate env (Interval.ofEndpoints r₁ r₂ hle)
      have hr1_a : a₁ ≤ r₁ / 2 := by have := le_max_left (2 * a₁) a₂; linarith
      have hr2_b : r₂ / 2 ≤ b₁ := by have := min_le_left (2 * b₁) b₂; linarith
      have h2mem : (2 : ℝ) ∈ projMulLeft (Interval.ofEndpoints r₁ r₂ hle)
          (Interval.pure 2) (Interval.ofEndpoints a₁ b₁ hab₁) :=
        mem_projMulLeft (by simp) (u₂ := r₁ / 2)
          ⟨hr1_a, (div_le_div_of_nonneg_right hle (by norm_num)).trans hr2_b⟩
          ⟨by linarith, by linarith⟩
      have hmeet_y0 : max a₁ (r₁ / 2) ≤ min b₁ (r₂ / 2) := by
        rw [max_eq_right hr1_a, min_eq_right hr2_b]; linarith
      have henv₁_y0 : env₁ (Sum.inr 0) = Interval.ofEndpoints (r₁ / 2) (r₂ / 2) (by linarith) := by
        dsimp only [env₁]
        rw [scenario1C1Lhs_def, IntervalExpr.propagate_mul, IntervalExpr.evalInterval_const,
          IntervalExpr.evalInterval_var, henv_y0, IntervalExpr.propagate_const_of_mem env h2mem]
        dsimp only
        rw [IntervalExpr.evalInterval_const, IntervalExpr.propagate_var, Function.update_self,
          projMulRight_pure_pos (by norm_num) hle, henv_y0, ← inf_assoc, inf_idem,
          Interval.inf_ofEndpoints_of_le hab₁ (by linarith) hmeet_y0]
        simp [max_eq_right hr1_a, min_eq_right hr2_b]
      have heval_env₁ : scenario1C1Lhs.evalInterval env₁ = Interval.ofEndpoints r₁ r₂ hle := by
        rw [scenario1C1Lhs_def, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
          IntervalExpr.evalInterval_var, henv₁_y0,
          Interval.realMul_pure_pos_left (by norm_num) (by linarith)]
        simp only [Interval.ofEndpoints_eq_ofEndpoints_iff]; constructor <;> linarith
      have ha2r1 : a₂ ≤ r₁ := le_max_right _ _; have hr2b2 : r₂ ≤ b₂ := min_le_right _ _
      have hsubR : projSubRight (Interval.ofEndpoints 0 0 le_rfl)
          (scenario1C1Lhs.evalInterval env₁) (scenario1C1Rhs.evalInterval env) =
          Interval.ofEndpoints r₁ r₂ hle := by
        rw [projSubRight_def, heval_env₁, hI₂, Interval.sub_ofEndpoints]
        have hsub0 : Interval.ofEndpoints (r₁ - 0) (r₂ - 0) (sub_le_sub hle le_rfl) =
            Interval.ofEndpoints r₁ r₂ hle :=
          Interval.ofEndpoints_eq_ofEndpoints_iff.2 ⟨sub_zero _, sub_zero _⟩
        rw [hsub0, inf_eq_right.2 (Interval.ofEndpoints_le_ofEndpoints_iff.2 ⟨ha2r1, hr2b2⟩)]
      change Interval.pi (scenario1C1Rhs.propagate env₁ _) = _; rw [hsubR]
    · have hroot : scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env = ⊥ := by
        rw [hI₁, hI₂, Interval.inf_ofEndpoints_eq_bot_of_lt (by linarith) hab₂ hgt]
      have htarget : projIcc 0 0 (scenario1C1Expr.evalInterval env) = ⊥ := by
        have hsub_lt : min (2 * b₁ - a₂) 0 < max (2 * a₁ - b₂) 0 := by
          rcases lt_or_ge (2 * b₁) a₂ with h1 | h1
          · exact (min_le_left _ _).trans_lt ((sub_neg.2 h1).trans_le (le_max_right _ _))
          · have h2 : b₂ < 2 * a₁ := by
              by_contra hle2; push Not at hle2
              exact not_le_of_gt hgt (max_le (le_min (by linarith) hle2) (le_min h1 hab₂))
            exact (min_le_right _ _).trans_lt ((sub_pos.2 h2).trans_le (le_max_left _ _))
        rw [heval_sub, projIcc_of_le le_rfl,
          Interval.inf_ofEndpoints_eq_bot_of_lt (by linarith) le_rfl hsub_lt]
      rw [htarget, hroot, scenario1C1Expr_def, IntervalExpr.propagate_sub, projSubLeft_bot_left]
      dsimp only; rw [projSubRight_bot_left]

/-! ### Part 4: Phase-by-phase contractions and branching trace (`Table 5`) -/

private lemma sumBox_coord_inl_zero {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} :
    ((nonemptyIntervalToSumBox (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) :
        Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, nonemptyIntervalToSumBox_def,
    scenario1Box_def]; rfl

private lemma sumBox_coord_inr_zero {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} :
    ((nonemptyIntervalToSumBox (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) :
        Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord (Sum.inr 0) = Interval.ofEndpoints y1Lo y1Hi hy1 := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, nonemptyIntervalToSumBox_def,
    scenario1Box_def]; rfl

private lemma sumBox_coord_inr_one {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} :
    ((nonemptyIntervalToSumBox (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) :
        Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, nonemptyIntervalToSumBox_def,
    scenario1Box_def]; simp

private lemma scenario1_hc4_box (xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ)
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi)
    (sLo sHi r₁ r₂ xLo' xHi' y1Lo' y1Hi' sLo' sHi' y2Lo' y2Hi' : ℝ)
    (hs : sLo ≤ sHi) (hr : r₁ ≤ r₂) (hx' : xLo' ≤ xHi') (hy1' : y1Lo' ≤ y1Hi')
    (hs' : sLo' ≤ sHi') (hy2' : y2Lo' ≤ y2Hi')
    (hsq : Interval.realSq (Interval.ofEndpoints y2Lo y2Hi hy2) = Interval.ofEndpoints sLo sHi hs)
    (hr₁ : max (2 * y1Lo) (xLo - sHi) = r₁) (hr₂ : min (2 * y1Hi) (xHi - sLo) = r₂)
    (hy1Lo' : r₁ / 2 = y1Lo') (hy1Hi' : r₂ / 2 = y1Hi')
    (hxLo' : max xLo (r₁ + sLo) = xLo') (hxHi' : min xHi (r₂ + sHi) = xHi')
    (hsLo' : max sLo (xLo' - r₂) = sLo') (hsHi' : min sHi (xHi' - r₁) = sHi')
    (hprojSq : projSq (Interval.ofEndpoints sLo' sHi' hs') (Interval.ofEndpoints y2Lo y2Hi hy2) =
      Interval.ofEndpoints y2Lo' y2Hi' hy2') :
    scenario1Hc4C1 (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box xLo' xHi' y1Lo' y1Hi' y2Lo' y2Hi' hx' hy1' hy2' :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  rw [scenario1Hc4C1_eq_hc4ReviseEq, intervalToSumBox_coe, hc4ReviseEq_def]
  let env := ((nonemptyIntervalToSumBox (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) :
    Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord
  have henv_x : env (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := sumBox_coord_inl_zero
  have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints y1Lo y1Hi hy1 := sumBox_coord_inr_zero
  have henv_y1 : env (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := sumBox_coord_inr_one
  have hlhs : scenario1C1Lhs.evalInterval env =
      Interval.ofEndpoints (2 * y1Lo) (2 * y1Hi) (by linarith) := by
    rw [scenario1C1Lhs_def, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, henv_y0, Interval.realMul_pure_pos_left (by norm_num) hy1]
  have hrhs : scenario1C1Rhs.evalInterval env =
      Interval.ofEndpoints (xLo - sHi) (xHi - sLo) (by linarith) := by
    rw [scenario1C1Rhs_def, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_var,
      IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var, henv_x, henv_y1, hsq,
      Interval.sub_ofEndpoints]
  have hroot : scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env =
      Interval.ofEndpoints r₁ r₂ hr := by
    rw [hlhs, hrhs, Interval.inf_ofEndpoints_of_le (by linarith) (by linarith)
      (by rw [hr₁, hr₂]; exact hr)]; simp [hr₁, hr₂]
  have hr1_lo : y1Lo ≤ r₁ / 2 := by have := hr₁ ▸ le_max_left (2 * y1Lo) (xLo - sHi); linarith
  have hr2_hi : r₂ / 2 ≤ y1Hi := by have := hr₂ ▸ min_le_left (2 * y1Hi) (xHi - sLo); linarith
  have h2mem : (2 : ℝ) ∈ projMulLeft (Interval.ofEndpoints r₁ r₂ hr) (Interval.pure 2)
      (Interval.ofEndpoints y1Lo y1Hi hy1) :=
    mem_projMulLeft (by simp) (u₂ := r₁ / 2)
      ⟨hr1_lo, (div_le_div_of_nonneg_right hr (by norm_num)).trans hr2_hi⟩
      ⟨by linarith, by linarith⟩
  have hmeet_y0 : max y1Lo (r₁ / 2) ≤ min y1Hi (r₂ / 2) := by
    rw [max_eq_right hr1_lo, min_eq_right hr2_hi]; linarith
  let env₁ := Function.update env (Sum.inr 0) (Interval.ofEndpoints y1Lo' y1Hi' hy1')
  have hlhs_prop : scenario1C1Lhs.propagate env (Interval.ofEndpoints r₁ r₂ hr) = env₁ := by
    rw [scenario1C1Lhs_def, IntervalExpr.propagate_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, henv_y0, IntervalExpr.propagate_const_of_mem env h2mem]
    dsimp only
    rw [IntervalExpr.evalInterval_const, IntervalExpr.propagate_var,
      projMulRight_pure_pos (by norm_num) hr, henv_y0, ← inf_assoc, inf_idem,
      Interval.inf_ofEndpoints_of_le hy1 (by linarith) hmeet_y0]
    dsimp only [env₁]; congr 1
    rw [Interval.ofEndpoints_eq_ofEndpoints_iff, ← hy1Lo', ← hy1Hi']
    exact ⟨max_eq_right hr1_lo, min_eq_right hr2_hi⟩
  have henv₁_x : env₁ (Sum.inl 0) = Interval.ofEndpoints xLo xHi hx := by simp [env₁, henv_x]
  have henv₁_y1 : env₁ (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := by simp [env₁, henv_y1]
  let env₂ := Function.update env₁ (Sum.inl 0) (Interval.ofEndpoints xLo' xHi' hx')
  have hsubL : projSubLeft (Interval.ofEndpoints r₁ r₂ hr) (Interval.ofEndpoints xLo xHi hx)
      (Interval.ofEndpoints sLo sHi hs) = Interval.ofEndpoints xLo' xHi' hx' := by
    rw [projSubLeft_def, Interval.add_ofEndpoints,
      Interval.inf_ofEndpoints_of_le hx (add_le_add hr hs) (by rw [hxLo', hxHi']; exact hx')]
    simp [hxLo', hxHi']
  have hupd_x : (IntervalExpr.var (Sum.inl 0)).propagate env₁
      (Interval.ofEndpoints xLo' xHi' hx') = env₂ := by
    rw [IntervalExpr.propagate_var, henv₁_x,
      Interval.inf_ofEndpoints_of_le hx hx' (by
        rw [max_eq_right (hxLo' ▸ le_max_left _ _), min_eq_right (hxHi' ▸ min_le_left _ _)]
        exact hx')]
    simp [env₂, max_eq_right (hxLo' ▸ le_max_left _ _), min_eq_right (hxHi' ▸ min_le_left _ _)]
  have henv₂_x : env₂ (Sum.inl 0) = Interval.ofEndpoints xLo' xHi' hx' := by simp [env₂]
  have henv₂_y1 : env₂ (Sum.inr 1) = Interval.ofEndpoints y2Lo y2Hi hy2 := by simp [env₂, henv₁_y1]
  have hsubR : projSubRight (Interval.ofEndpoints r₁ r₂ hr) (Interval.ofEndpoints xLo' xHi' hx')
      (Interval.ofEndpoints sLo sHi hs) = Interval.ofEndpoints sLo' sHi' hs' := by
    rw [projSubRight_def, Interval.sub_ofEndpoints,
      Interval.inf_ofEndpoints_of_le hs (sub_le_sub hx' hr) (by rw [hsLo', hsHi']; exact hs')]
    simp [hsLo', hsHi']
  have hy2_sub : y2Lo ≤ y2Lo' ∧ y2Hi' ≤ y2Hi :=
    Interval.ofEndpoints_le_ofEndpoints_iff.1 (hprojSq ▸ projSq_le _ _)
  have hmeet_y2 : max y2Lo y2Lo' ≤ min y2Hi y2Hi' := by
    rw [max_eq_right hy2_sub.1, min_eq_right hy2_sub.2]; exact hy2'
  change sumBoxToInterval (Interval.pi (scenario1C1Rhs.propagate
      (scenario1C1Lhs.propagate env
        (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))
      (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))) = _
  rw [hroot, hlhs_prop, scenario1C1Rhs_def, IntervalExpr.propagate_sub,
    IntervalExpr.evalInterval_var, IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var,
    henv₁_x, henv₁_y1, hsq, hsubL, hupd_x]; dsimp only
  rw [IntervalExpr.evalInterval_var, henv₂_x, hsubR, IntervalExpr.propagate_sq,
    IntervalExpr.evalInterval_var, henv₂_y1, hprojSq, IntervalExpr.propagate_var, henv₂_y1,
    Interval.inf_ofEndpoints_of_le hy2 hy2' hmeet_y2]
  have hfinal : Function.update env₂ (Sum.inr 1)
      (Interval.ofEndpoints (max y2Lo y2Lo') (min y2Hi y2Hi') hmeet_y2) =
      ((nonemptyIntervalToSumBox (scenario1Box xLo' xHi' y1Lo' y1Hi' y2Lo' y2Hi' hx' hy1' hy2') :
        Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord := by
    ext v; rcases v with i | j
    · fin_cases i; exact (by simp [henv₂_x] : _ = _).trans sumBox_coord_inl_zero.symm
    · fin_cases j
      · exact (by simp [env₂, env₁] : _ = _).trans sumBox_coord_inr_zero.symm
      · simp [max_eq_right hy2_sub.1, min_eq_right hy2_sub.2, sumBox_coord_inr_one]
  rw [hfinal, Interval.pi_coord, ← intervalToSumBox_coe, sumBoxToInterval_intervalToSumBox]

private lemma scenario1_hc4_seven_neg_three_eq_bot {xLo : ℝ} (hx : xLo ≤ 16) :
    scenario1Hc4C1 (scenario1Box xLo 16 7 7 (-3) (-3) hx le_rfl le_rfl :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) = ⊥ := by
  rw [scenario1Hc4C1_eq_hc4ReviseEq, intervalToSumBox_coe, hc4ReviseEq_def]
  let env := ((nonemptyIntervalToSumBox (scenario1Box xLo 16 7 7 (-3) (-3) hx le_rfl le_rfl) :
    Interval (Fin 1 ⊕ Fin 2 → ℝ))).coord
  have henv_x : env (Sum.inl 0) = Interval.ofEndpoints xLo 16 hx := sumBox_coord_inl_zero
  have henv_y0 : env (Sum.inr 0) = Interval.ofEndpoints 7 7 le_rfl := sumBox_coord_inr_zero
  have henv_y1 : env (Sum.inr 1) = Interval.ofEndpoints (-3) (-3) le_rfl := sumBox_coord_inr_one
  have hlhs : scenario1C1Lhs.evalInterval env = Interval.ofEndpoints 14 14 (by norm_num) := by
    rw [scenario1C1Lhs_def, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
      IntervalExpr.evalInterval_var, henv_y0,
      Interval.realMul_pure_pos_left (by norm_num) le_rfl]; norm_num
  have hrhs : scenario1C1Rhs.evalInterval env =
      Interval.ofEndpoints (xLo - 9) 7 (by linarith) := by
    rw [scenario1C1Rhs_def, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_var,
      IntervalExpr.evalInterval_sq, IntervalExpr.evalInterval_var, henv_x, henv_y1,
      Interval.realSq_ofEndpoints_of_nonpos le_rfl (by norm_num), Interval.sub_ofEndpoints]
    simp [Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  have hroot : scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env = ⊥ := by
    rw [hlhs, hrhs, Interval.inf_ofEndpoints_eq_bot_of_lt (by norm_num) (by linarith) (by norm_num)]
  have hlhs_bot : scenario1C1Lhs.propagate env ⊥ = fun _ ↦ ⊥ := by
    rw [scenario1C1Lhs_def, IntervalExpr.propagate_mul, projMulLeft_bot_left,
      IntervalExpr.propagate_const_of_notMem env (fun h ↦ by cases h)]; dsimp only
    rw [projMulRight_bot_left, IntervalExpr.propagate_var]
    ext v; by_cases hv : v = Sum.inr 0 <;> simp [hv]
  change sumBoxToInterval (Interval.pi (scenario1C1Rhs.propagate
    (scenario1C1Lhs.propagate env
      (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))
    (scenario1C1Lhs.evalInterval env ⊓ scenario1C1Rhs.evalInterval env))) = ⊥
  rw [hroot, hlhs_bot, sumBoxToInterval_eq_bot_iff, Interval.pi_eq_bot_iff]
  exact ⟨Sum.inl 0, le_bot_iff.1 (scenario1C1Rhs.propagate_le (fun _ ↦ ⊥) ⊥ (Sum.inl 0))⟩

private lemma clutchProd_scenario1Box_of_unique {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} {u₀ : Fin 5}
    (huniq : ∀ u : Fin 5,
      ((y1Lo ≤ scenario1PropMap u 0 ∧ scenario1PropMap u 0 ≤ y1Hi) ∧
        (y2Lo ≤ scenario1PropMap u 1 ∧ scenario1PropMap u 1 ≤ y2Hi)) ↔ u = u₀) :
    clutchProd scenario1Problem.catalog
        (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box xLo xHi (scenario1PropMap u₀ 0) (scenario1PropMap u₀ 0)
        (scenario1PropMap u₀ 1) (scenario1PropMap u₀ 1) hx le_rfl le_rfl :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  let sX : NonemptyInterval (Fin 1 → ℝ) := ⟨⟨fun _ ↦ xLo, fun _ ↦ xHi⟩, fun _ ↦ hx⟩
  let sY : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then y1Lo else y2Lo, fun j ↦ if j = 0 then y1Hi else y2Hi⟩,
      fun j ↦ by fin_cases j <;> simp [hy1, hy2]⟩
  have hprod : (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
    (sX : Interval (Fin 1 → ℝ)).prod (sY : Interval (Fin 2 → ℝ)) := by
    rw [Interval.coe_prod_coe]; rfl
  have hcl : clutch scenario1Problem.catalog sY = Interval.pure (scenario1PropMap u₀) := by
    rw [clutch_eq_pure_iff]; ext y
    simp only [mem_inter_iff, SetLike.mem_coe, scenario1Problem_mem_catalog_iff, mem_singleton_iff]
    have hsY : ∀ u : Fin 5, scenario1PropMap u ∈ sY ↔ u = u₀ := fun u ↦ by
      simp only [sY, NonemptyInterval.mem_def, Pi.le_def, Fin.forall_fin_two]; norm_num
      exact (by tauto :
        ((y1Lo ≤ scenario1PropMap u 0 ∧ y2Lo ≤ scenario1PropMap u 1) ∧
          scenario1PropMap u 0 ≤ y1Hi ∧ scenario1PropMap u 1 ≤ y2Hi) ↔
        ((y1Lo ≤ scenario1PropMap u 0 ∧ scenario1PropMap u 0 ≤ y1Hi) ∧
          (y2Lo ≤ scenario1PropMap u 1 ∧ scenario1PropMap u 1 ≤ y2Hi))).trans (huniq u)
    exact ⟨fun ⟨hyY, u, hyu⟩ ↦ hyu ▸ (hsY u).1 (hyu ▸ hyY) ▸ rfl,
      fun hy ↦ hy ▸ ⟨(hsY u₀).2 rfl, u₀, rfl⟩⟩
  rw [hprod, clutchProd_prod, hcl]
  change (sX : Interval (Fin 1 → ℝ)).prod
      (NonemptyInterval.pure (scenario1PropMap u₀) : Interval (Fin 2 → ℝ)) = _
  rw [Interval.coe_prod_coe]; exact coe_eq_scenario1Box rfl rfl rfl rfl rfl rfl

/-- First `HC4Revise` contraction on `scenario1Problem.initialBox` reduces
`[0, 16] × [0, 20] × [-10, 10]` to `[0, 16] × [0, 8] × [-4, 4]`. -/
theorem scenario1_phase_b_hc4 :
    scenario1Hc4C1 scenario1Problem.initialBox =
      (scenario1Box 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  rw [scenario1Problem_initialBox_eq]
  exact scenario1_hc4_box 0 16 0 20 (-10) 10 (by norm_num) (by norm_num) (by norm_num)
    0 100 0 16 0 16 0 8 0 16 (-4) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by
      rw [Interval.realSq_ofEndpoints_of_le_zero_of_zero_le (by norm_num) (by norm_num)
        (by norm_num)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fig1_step6_projSq

/-- Catalog partition after the initial `HC4Revise` contraction: items `1` and `2` remain consistent
with `[0, 16] × [0, 8] × [-4, 4]`, whereas items `0`, `3`, and `4` are discarded. -/
theorem scenario1_phase_b_catalog_partition (u : Fin 5) :
    ((∃ x, (x, scenario1PropMap u) ∈ scenario1Hc4C1 scenario1Problem.initialBox) ↔
      u = 1 ∨ u = 2) ∧
    ((∀ x, (x, scenario1PropMap u) ∉ scenario1Hc4C1 scenario1Problem.initialBox) ↔
      u = 0 ∨ u = 3 ∨ u = 4) := by
  rw [scenario1_phase_b_hc4]
  have hmem : ∀ x, (x, scenario1PropMap u) ∈
      (scenario1Box 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) ↔
      (0 ≤ x 0 ∧ x 0 ≤ 16) ∧ (0 ≤ scenario1PropMap u 0 ∧ scenario1PropMap u 0 ≤ 8) ∧
      (-4 ≤ scenario1PropMap u 1 ∧ scenario1PropMap u 1 ≤ 4) := fun _ ↦ scenario1Box_mem_iff
  simp only [hmem]
  have hx0 : ∀ y1 y2 : ℝ, (0 ≤ y1 ∧ y1 ≤ 8) → (-4 ≤ y2 ∧ y2 ≤ 4) →
      ∃ x : Fin 1 → ℝ, (0 ≤ x 0 ∧ x 0 ≤ 16) ∧ (0 ≤ y1 ∧ y1 ≤ 8) ∧ (-4 ≤ y2 ∧ y2 ≤ 4) :=
    fun _ _ h1 h2 ↦ ⟨fun _ ↦ 0, ⟨le_rfl, by norm_num⟩, h1, h2⟩
  fin_cases u <;> simp only [scenario1PropMap_def]
  · exact ⟨⟨fun ⟨_, _, h⟩ ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩,
      ⟨fun _ ↦ Or.inl rfl, fun _ _ ⟨_, _, h⟩ ↦ by norm_num at h⟩⟩
  · exact ⟨⟨fun _ ↦ Or.inl rfl, fun _ ↦ hx0 _ _ (by norm_num) (by norm_num)⟩,
      ⟨fun h ↦ False.elim (let ⟨x, hx⟩ := hx0 _ _ (by norm_num) (by norm_num); h x hx),
       fun h ↦ absurd h (by decide)⟩⟩
  · exact ⟨⟨fun _ ↦ Or.inr rfl, fun _ ↦ hx0 _ _ (by norm_num) (by norm_num)⟩,
      ⟨fun h ↦ False.elim (let ⟨x, hx⟩ := hx0 _ _ (by norm_num) (by norm_num); h x hx),
       fun h ↦ absurd h (by decide)⟩⟩
  · exact ⟨⟨fun ⟨_, _, h⟩ ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩,
      ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ _ ⟨_, _, h⟩ ↦ by norm_num at h⟩⟩
  · exact ⟨⟨fun ⟨_, _, h⟩ ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩,
      ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ _ ⟨_, _, h⟩ ↦ by norm_num at h⟩⟩

/-- `CLUTCH` contraction on `[0, 16] × [0, 8] × [-4, 4]` produces the convex-hull box
`[0, 16] × [3, 7] × [-3, 2]` spanned by items `1` (`(3, 2)`) and `2` (`(7, -3)`). -/
theorem scenario1_phase_c_clutch :
    clutchProd scenario1Problem.catalog
        (scenario1Box 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 0 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  let sX : NonemptyInterval (Fin 1 → ℝ) := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
  let sY₁ : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 0 else -4, fun j ↦ if j = 0 then 8 else 4⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  let sY₂ : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 3 else -3, fun j ↦ if j = 0 then 7 else 2⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  have hp1 : (scenario1Box 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
    (sX : Interval (Fin 1 → ℝ)).prod (sY₁ : Interval (Fin 2 → ℝ)) := by
    rw [Interval.coe_prod_coe]; rfl
  have hp2 : (scenario1Box 0 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
    (sX : Interval (Fin 1 → ℝ)).prod (sY₂ : Interval (Fin 2 → ℝ)) := by
    rw [Interval.coe_prod_coe]; rfl
  rw [hp1, hp2, clutchProd_prod]; congr 1
  refine le_antisymm (clutch_le_of_inter_subset ?_) ?_
  · rintro y ⟨hyY, hyC⟩
    obtain ⟨u, rfl⟩ := scenario1Problem_mem_catalog_iff.1 hyC
    have hy0 : 0 ≤ scenario1PropMap u 0 ∧ scenario1PropMap u 0 ≤ 8 := ⟨hyY.1 0, hyY.2 0⟩
    have hy1 : -4 ≤ scenario1PropMap u 1 ∧ scenario1PropMap u 1 ≤ 4 := ⟨hyY.1 1, hyY.2 1⟩
    fin_cases u <;> simp only [scenario1PropMap_def] at hy0 hy1
    · norm_num at hy1
    · exact ⟨fun j ↦ by fin_cases j <;> norm_num [sY₂], fun j ↦ by fin_cases j <;> norm_num [sY₂]⟩
    · exact ⟨fun j ↦ by fin_cases j <;> norm_num [sY₂], fun j ↦ by fin_cases j <;> norm_num [sY₂]⟩
    · norm_num at hy0
    · norm_num at hy0
  · have h1 : scenario1PropMap 1 ∈ clutch scenario1Problem.catalog sY₁ :=
      coe_inter_subset_clutch _ _
        ⟨⟨fun j ↦ by fin_cases j <;> norm_num [sY₁], fun j ↦ by fin_cases j <;> norm_num [sY₁]⟩,
          scenario1Problem_mem_catalog_iff.2 ⟨1, rfl⟩⟩
    have h2 : scenario1PropMap 2 ∈ clutch scenario1Problem.catalog sY₁ :=
      coe_inter_subset_clutch _ _
        ⟨⟨fun j ↦ by fin_cases j <;> norm_num [sY₁], fun j ↦ by fin_cases j <;> norm_num [sY₁]⟩,
          scenario1Problem_mem_catalog_iff.2 ⟨2, rfl⟩⟩
    cases hcl : clutch scenario1Problem.catalog sY₁ with
    | bot => rw [hcl] at h1; cases h1
    | coe t =>
      rw [hcl] at h1 h2; rw [Interval.coe_le_coe]
      exact ⟨fun j ↦ by fin_cases j; exacts [(h1.1 0).trans (by norm_num [sY₂]),
          (h2.1 1).trans (by norm_num [sY₂])],
        fun j ↦ by fin_cases j; exacts [(by norm_num [sY₂] : sY₂.snd 0 ≤ _).trans (h2.2 0),
          (by norm_num [sY₂] : sY₂.snd 1 ≤ _).trans (h1.2 1)]⟩

private lemma scenario1_hc4_on_three_seven_box {xLo : ℝ} (hx6 : xLo ≤ 6) :
    scenario1Hc4C1
        (scenario1Box xLo 16 3 7 (-3) 2 (hx6.trans (by norm_num)) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  refine scenario1_hc4_box xLo 16 3 7 (-3) 2 (hx6.trans (by norm_num)) (by norm_num) (by norm_num)
    0 9 6 14 6 16 3 7 0 9 (-3) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by rw [max_eq_left (by linarith)]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [max_eq_right (by linarith)]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  · rw [Interval.realSq_ofEndpoints_of_le_zero_of_zero_le (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · have h9 : Real.sqrt 9 = 3 := sqrt_eq_of_sq (by norm_num) (by norm_num)
    have h0 : Real.sqrt (max (0 : ℝ) 0) = 0 := by simp
    rw [projSq_ofEndpoints_of_nonneg (by norm_num) (by norm_num),
      Interval.inf_ofEndpoints_of_le (by norm_num) _ (by rw [h9, h0]; norm_num),
      Interval.inf_ofEndpoints_of_le (by norm_num) _ (by rw [h9, h0]; norm_num),
      Interval.sup_ofEndpoints, Interval.ofEndpoints_eq_ofEndpoints_iff]
    rw [h9, h0]; norm_num

private lemma scenario1_hc4_three_two_eq_ten {xLo xHi : ℝ} (hlo : xLo ≤ 10) (hhi : 10 ≤ xHi) :
    scenario1Hc4C1 (scenario1Box xLo xHi 3 3 2 2 (hlo.trans hhi) le_rfl le_rfl :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 10 10 3 3 2 2 le_rfl le_rfl le_rfl :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  refine scenario1_hc4_box xLo xHi 3 3 2 2 (hlo.trans hhi) le_rfl le_rfl 4 4 6 6 10 10 3 3 4 4 2 2
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_ (by rw [max_eq_left (by linarith)]; norm_num)
    (by rw [min_eq_left (by linarith)]; norm_num) (by norm_num) (by norm_num)
    (by rw [show (6 : ℝ) + 4 = 10 by norm_num, max_eq_right hlo])
    (by rw [show (6 : ℝ) + 4 = 10 by norm_num, min_eq_right hhi]) (by norm_num) (by norm_num) ?_
  · rw [Interval.realSq_ofEndpoints_of_nonneg le_rfl (by norm_num)]; norm_num
  · have h4 : Real.sqrt 4 = 2 := sqrt_eq_of_sq (by norm_num) (by norm_num)
    have hm4 : Real.sqrt (max (0 : ℝ) 4) = 2 := by rw [max_eq_right (by norm_num)]; exact h4
    rw [projSq_ofEndpoints_of_nonneg le_rfl (by norm_num),
      Interval.inf_ofEndpoints_eq_bot_of_lt le_rfl _ (by rw [h4, hm4]; norm_num),
      Interval.inf_ofEndpoints_of_le le_rfl _ (by rw [h4, hm4]; norm_num),
      bot_sup_eq, Interval.ofEndpoints_eq_ofEndpoints_iff]
    rw [h4, hm4]; norm_num

/-- Propagating `[3, 7] × [-3, 2]` back through `scenario1Hc4C1` tightens `x` from `[0, 16]` to
`[6, 16]`. -/
theorem scenario1_row3_hc4 :
    scenario1Hc4C1
        (scenario1Box 0 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :=
  scenario1_hc4_on_three_seven_box (by norm_num)

/-- `[6, 16] × [3, 7] × [-3, 2]` is a simultaneous fixed point of both `scenario1Hc4C1` and
`clutchProd scenario1Problem.catalog`. -/
theorem scenario1_row3_fixedPoint :
    scenario1Hc4C1
        (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) ∧
    clutchProd scenario1Problem.catalog
        (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) := by
  refine ⟨scenario1_hc4_on_three_seven_box le_rfl, ?_⟩
  let sX₀ : NonemptyInterval (Fin 1 → ℝ) := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
  let sX₆ : NonemptyInterval (Fin 1 → ℝ) := ⟨⟨fun _ ↦ 6, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
  let sY₁ : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 0 else -4, fun j ↦ if j = 0 then 8 else 4⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  let sY₂ : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨⟨fun j ↦ if j = 0 then 3 else -3, fun j ↦ if j = 0 then 7 else 2⟩,
      fun j ↦ by fin_cases j <;> norm_num⟩
  have hcl : clutch scenario1Problem.catalog sY₁ = sY₂ := by
    have hp := scenario1_phase_c_clutch
    have hp1 : (scenario1Box 0 16 0 8 (-4) 4 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (sX₀ : Interval (Fin 1 → ℝ)).prod (sY₁ : Interval (Fin 2 → ℝ)) := by
      rw [Interval.coe_prod_coe]; rfl
    have hp2 : (scenario1Box 0 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (sX₀ : Interval (Fin 1 → ℝ)).prod (sY₂ : Interval (Fin 2 → ℝ)) := by
      rw [Interval.coe_prod_coe]; rfl
    rw [hp1, hp2, clutchProd_prod] at hp
    cases h : clutch scenario1Problem.catalog sY₁ with
    | bot => rw [h, Interval.prod_bot] at hp; exact absurd hp.symm WithBot.coe_ne_bot
    | coe t =>
      rw [h, Interval.coe_prod_coe, Interval.coe_prod_coe, Interval.coe_inj,
        ← NonemptyInterval.toProd_injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq,
        Prod.mk.injEq] at hp
      rw [Interval.coe_inj, ← NonemptyInterval.toProd_injective.eq_iff]
      exact Prod.ext hp.1.2 hp.2.2
  have hp6 : (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
      Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
    (sX₆ : Interval (Fin 1 → ℝ)).prod (sY₂ : Interval (Fin 2 → ℝ)) := by
    rw [Interval.coe_prod_coe]; rfl
  rw [hp6, clutchProd_prod, ← hcl, clutch_idem]

private lemma bisectPropertyCoord_zero_scenario1Box {xLo xHi y1Lo y1Hi y2Lo y2Hi y1Mid : ℝ}
    {hx : xLo ≤ xHi} {hy1 : y1Lo ≤ y1Hi} {hy2 : y2Lo ≤ y2Hi} (hmid : (y1Lo + y1Hi) / 2 = y1Mid) :
    bisectPropertyCoord (0 : Fin 2) (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2) =
      ((scenario1Box xLo xHi y1Lo y1Mid y2Lo y2Hi hx (by linarith) hy2 :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))),
        (scenario1Box xLo xHi y1Mid y1Hi y2Lo y2Hi hx (by linarith) hy2 :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)))) := by
  rw [bisectPropertyCoord_def]; dsimp only; rw [Interval.coe_prod_coe, Interval.coe_prod_coe]
  exact Prod.ext
    (coe_eq_scenario1Box (by simp [scenario1Box_def]) (by simp [scenario1Box_def])
      (by simp [NonemptyInterval.fst_bisectCoord_fst, scenario1Box_def])
      (by simp [NonemptyInterval.snd_bisectCoord_fst, NonemptyInterval.boxMidpoint_apply,
        scenario1Box_def, hmid])
      (by simp [NonemptyInterval.fst_bisectCoord_fst, scenario1Box_def])
      (by simp [NonemptyInterval.snd_bisectCoord_fst, scenario1Box_def]))
    (coe_eq_scenario1Box (by simp [scenario1Box_def]) (by simp [scenario1Box_def])
      (by simp [NonemptyInterval.fst_bisectCoord_snd, NonemptyInterval.boxMidpoint_apply,
        scenario1Box_def, hmid])
      (by simp [NonemptyInterval.snd_bisectCoord_snd, scenario1Box_def])
      (by simp [NonemptyInterval.fst_bisectCoord_snd, scenario1Box_def])
      (by simp [NonemptyInterval.snd_bisectCoord_snd, scenario1Box_def]))

/-- Spatial bisection of `[6, 16] × [3, 7] × [-3, 2]` on `y₁` (`0 : Fin 2`) produces
`[6, 16] × [3, 5] × [-3, 2]` and `[6, 16] × [5, 7] × [-3, 2]`. -/
theorem scenario1_phase_d_branch :
    bisectPropertyCoord (0 : Fin 2)
        (scenario1Box 6 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)) =
      ((scenario1Box 6 16 3 5 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))),
        (scenario1Box 6 16 5 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)))) :=
  bisectPropertyCoord_zero_scenario1Box (by norm_num)

/-- On `[6, 16] × [5, 7] × [-3, 2]`, `CLUTCH` isolates item `2` (`(7, -3)`), producing
`[6, 16] × [7, 7] × [-3, -3]`. -/
theorem scenario1_upper_clutch :
    clutchProd scenario1Problem.catalog
        (scenario1Box 6 16 5 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 7 7 (-3) (-3) (by norm_num) le_rfl le_rfl :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :=
  clutchProd_scenario1Box_of_unique (u₀ := 2) fun u ↦ by fin_cases u <;> simp <;> norm_num

/-- Applying `scenario1Hc4C1` to `[6, 16] × [7, 7] × [-3, -3]` refutes the upper branch (`⊥`). -/
theorem scenario1_upper_hc4_eq_bot :
    scenario1Hc4C1
        (scenario1Box 6 16 7 7 (-3) (-3) (by norm_num) le_rfl le_rfl :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) = ⊥ :=
  scenario1_hc4_seven_neg_three_eq_bot (by norm_num)

/-- On `[6, 16] × [3, 5] × [-3, 2]`, `CLUTCH` isolates item `1` (`(3, 2)`), producing
`[6, 16] × [3, 3] × [2, 2]`. -/
theorem scenario1_phase_e_clutch :
    clutchProd scenario1Problem.catalog
        (scenario1Box 6 16 3 5 (-3) 2 (by norm_num) (by norm_num) (by norm_num) :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 6 16 3 3 2 2 (by norm_num) le_rfl le_rfl :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) :=
  clutchProd_scenario1Box_of_unique (u₀ := 1) fun u ↦ by fin_cases u <;> simp <;> norm_num

/-- Applying `scenario1Hc4C1` to `[6, 16] × [3, 3] × [2, 2]` contracts `x` to `10`, yielding
`[10, 10] × [3, 3] × [2, 2] = Interval.pure (fun _ ↦ 10, scenario1PropMap 1)`. -/
theorem scenario1_phase_f_hc4 :
    scenario1Hc4C1
        (scenario1Box 6 16 3 3 2 2 (by norm_num) le_rfl le_rfl :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      (scenario1Box 10 10 3 3 2 2 le_rfl le_rfl le_rfl :
        Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) ∧
    scenario1Hc4C1
        (scenario1Box 6 16 3 3 2 2 (by norm_num) le_rfl le_rfl :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) =
      Interval.pure (fun _ ↦ 10, scenario1PropMap 1) := by
  have h := scenario1_hc4_three_two_eq_ten (xLo := 6) (xHi := 16) (by norm_num) (by norm_num)
  exact ⟨h, h.trans scenario1Box_ten_three_two_eq_pure⟩

/-! ### Part 5: End-to-end `frameworkRun` convergence for `Scenario 1` -/

/-- Concrete `FrameworkStrategies` bundle for `Scenario 1`: depth-first queue exploration,
`intervalExprLowerBound scenario1ObjExpr`, `hc4ProblemFilter` on `c₁` and `scenario1ObjExpr`,
`midpointUpperBound`, `bisectPropertyCoord 0` (`y₁` branching), and `dfsInsertChildren`. -/
noncomputable def scenario1Strategies : FrameworkStrategies (Fin 1) (Fin 2) where
  extract := dfsExtract
  lowerBound := intervalExprLowerBound scenario1ObjExpr
  filter := hc4ProblemFilter scenario1Problem scenario1Tol scenario1ObjExpr [(0, scenario1C1Expr)]
  upperBound := midpointUpperBound scenario1Problem
  branch := bisectPropertyCoord 0
  insertChildren := dfsInsertChildren

/-- Unfolded record definition of `scenario1Strategies`. -/
theorem scenario1Strategies_def :
    scenario1Strategies =
      { extract := dfsExtract, lowerBound := intervalExprLowerBound scenario1ObjExpr
        filter :=
          hc4ProblemFilter scenario1Problem scenario1Tol scenario1ObjExpr [(0, scenario1C1Expr)]
        upperBound := midpointUpperBound scenario1Problem, branch := bisectPropertyCoord 0
        insertChildren := dfsInsertChildren } := by rfl

@[simp] theorem scenario1Strategies_extract : scenario1Strategies.extract = dfsExtract := by rfl
@[simp] theorem scenario1Strategies_lowerBound :
    scenario1Strategies.lowerBound = intervalExprLowerBound scenario1ObjExpr := by rfl
@[simp] theorem scenario1Strategies_filter :
    scenario1Strategies.filter =
      hc4ProblemFilter scenario1Problem scenario1Tol scenario1ObjExpr [(0, scenario1C1Expr)] := by
  rfl
@[simp] theorem scenario1Strategies_upperBound :
    scenario1Strategies.upperBound = midpointUpperBound scenario1Problem := by rfl
@[simp] theorem scenario1Strategies_branch :
    scenario1Strategies.branch = bisectPropertyCoord 0 := by rfl
@[simp] theorem scenario1Strategies_insertChildren :
    scenario1Strategies.insertChildren = dfsInsertChildren := by rfl

private lemma intervalExprLowerBound_scenario1Box {xLo xHi y1Lo y1Hi y2Lo y2Hi : ℝ}
    (hx : xLo ≤ xHi) (hy1 : y1Lo ≤ y1Hi) (hy2 : y2Lo ≤ y2Hi) :
    intervalExprLowerBound scenario1ObjExpr
        (scenario1Box xLo xHi y1Lo y1Hi y2Lo y2Hi hx hy1 hy2 :
          Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ))) = ((y1Lo ^ 3 : ℝ) : EReal) := by
  rw [intervalExprLowerBound_coe, intervalToSumBox_coe, scenario1ObjExpr_def,
    IntervalExpr.evalInterval_cube, IntervalExpr.evalInterval_var, sumBox_coord_inr_zero,
    Interval.realCube_ofEndpoints]; rfl

/-- End-to-end verification of `frameworkRun` on `scenario1Problem` under `scenario1Strategies`:
all six strategy-soundness rules hold, and within 5 iterations from `scenario1Problem.initialState`
the active queue empties (`queue = []`) with exact optimal incumbent `ub = 27` (remaining
stationary at `⟨27, []⟩` for all `n ≥ 5`). -/
theorem scenario1_frameworkRun_converges :
    IsQueueExtractor scenario1Strategies.extract ∧
    IsChildInserter scenario1Strategies.insertChildren ∧
    IsLowerBoundRule scenario1Problem scenario1Strategies.lowerBound ∧
    IsDynamicFilterRule scenario1Problem scenario1Tol scenario1Strategies.filter ∧
    IsUpperBoundRule scenario1Problem scenario1Strategies.upperBound ∧
    IsBranchRule scenario1Strategies.branch ∧
    (frameworkRun scenario1Problem scenario1Tol scenario1Strategies 5
      scenario1Problem.initialState).queue = [] ∧
    (frameworkRun scenario1Problem scenario1Tol scenario1Strategies 5
      scenario1Problem.initialState).ub = ((27 : ℝ) : EReal) ∧
    ∀ n ≥ 5, frameworkRun scenario1Problem scenario1Tol scenario1Strategies n
      scenario1Problem.initialState = ⟨((27 : ℝ) : EReal), []⟩ := by
  have hFiltRule : IsDynamicFilterRule scenario1Problem scenario1Tol scenario1Strategies.filter :=
    by
      rw [scenario1Strategies_filter]
      refine isDynamicFilterRule_hc4ProblemFilter scenario1Problem scenario1Tol
        scenario1ObjExpr_eval fun p hp x y ↦ ?_
      simp only [List.mem_singleton] at hp; subst hp; simp
  refine ⟨by rw [scenario1Strategies_extract]; exact isQueueExtractor_dfsExtract,
    by rw [scenario1Strategies_insertChildren]; exact isChildInserter_dfsInsertChildren,
    by rw [scenario1Strategies_lowerBound]
       exact isLowerBoundRule_intervalExprLowerBound scenario1Problem scenario1ObjExpr_eval,
    hFiltRule,
    by rw [scenario1Strategies_upperBound]; exact isUpperBoundRule_midpointUpperBound _,
    by rw [scenario1Strategies_branch]; exact isBranchRule_bisectPropertyCoord 0, ?_⟩
  let P := scenario1Problem; let ε := scenario1Tol; let ops := scenario1Strategies
  let sRoot := scenario1Box 0 16 3 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num)
  let bLeft : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    scenario1Box 0 16 3 3 2 2 (by norm_num) le_rfl le_rfl
  let bRight : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    scenario1Box 0 16 7 7 (-3) (-3) (by norm_num) le_rfl le_rfl
  let sOpt := scenario1Box 10 10 3 3 2 2 le_rfl le_rfl le_rfl
  let bOpt : Interval ((Fin 1 → ℝ) × (Fin 2 → ℝ)) := sOpt
  have hstep1 : frameworkStep P ε ops P.initialState =
      ⟨⊤, [(bLeft, ((0 : ℝ) : EReal)), (bRight, ((0 : ℝ) : EReal))]⟩ := by
    have hext : ops.extract P.initialState.queue = some ((P.initialBox, ⊥), []) := by simp [ops, P]
    have hfilt : clutchProd P.catalog (ops.filter P.initialState.ub P.initialBox) =
        (sRoot : Interval _) := by
      rw [P.initialState_ub, scenario1Strategies_filter, hc4ProblemFilter_def,
        hc4CutoffContractor_top, ← scenario1Hc4C1_def, scenario1_phase_b_hc4,
        scenario1_phase_c_clutch]
    rw [frameworkStep_of_clutch_eq_coe P ε ops hext (by simp [P]) (by simp [P]) hfilt,
      P.initialState_ub]
    have hlb0 : ops.lowerBound P.initialBox = ((0 : ℝ) : EReal) := by
      rw [scenario1Strategies_lowerBound, scenario1Problem_initialBox_eq,
        intervalExprLowerBound_scenario1Box]; norm_num
    have hub1 : ops.upperBound ⊤ sRoot = ⊤ := by
      classical
      rw [scenario1Strategies_upperBound, midpointUpperBound_def]; dsimp only
      split_ifs with hfeas
      · have hx0 := congrFun (scenario1_isFeasible_iff.1 hfeas).1 0
        norm_num [NonemptyInterval.boxMidpoint_apply, sRoot, scenario1Box_def] at hx0
      · rfl
    have hbr1 : ops.branch sRoot =
        ((scenario1Box 0 16 3 5 (-3) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _),
          (scenario1Box 0 16 5 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _)) :=
      by rw [scenario1Strategies_branch]; exact bisectPropertyCoord_zero_scenario1Box (by norm_num)
    have hclL : clutchProd P.catalog
        (scenario1Box 0 16 3 5 (-3) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _) =
        bLeft :=
      clutchProd_scenario1Box_of_unique (u₀ := 1) fun u ↦ by fin_cases u <;> simp <;> norm_num
    have hclR : clutchProd P.catalog
        (scenario1Box 0 16 5 7 (-3) 2 (by norm_num) (by norm_num) (by norm_num) : Interval _) =
        bRight :=
      clutchProd_scenario1Box_of_unique (u₀ := 2) fun u ↦ by fin_cases u <;> simp <;> norm_num
    rw [hub1, hlb0, hbr1, hclL, hclR, scenario1Strategies_insertChildren, dfsInsertChildren_def]
  let st₁ : FrameworkState (Fin 1) (Fin 2) :=
    ⟨⊤, [(bLeft, ((0 : ℝ) : EReal)), (bRight, ((0 : ℝ) : EReal))]⟩
  have hstep2 : frameworkStep P ε ops st₁ =
      ⟨((27 : ℝ) : EReal), [(bOpt, ((27 : ℝ) : EReal)), (bOpt, ((27 : ℝ) : EReal)),
        (bRight, ((0 : ℝ) : EReal))]⟩ := by
    have hext : ops.extract st₁.queue =
        some ((bLeft, ((0 : ℝ) : EReal)), [(bRight, ((0 : ℝ) : EReal))]) := by
      rw [scenario1Strategies_extract]; rfl
    have hsOpt_eq : sOpt = NonemptyInterval.pure (fun _ ↦ 10, scenario1PropMap 1) :=
      Interval.coe_inj.1 scenario1Box_ten_three_two_eq_pure
    have hcl_opt : clutchProd P.catalog bOpt = (sOpt : Interval _) :=
      clutchProd_scenario1Box_of_unique (u₀ := 1) fun u ↦ by fin_cases u <;> simp <;> norm_num
    have hfilt : clutchProd P.catalog (ops.filter st₁.ub bLeft) = (sOpt : Interval _) := by
      change clutchProd P.catalog (ops.filter ⊤ bLeft) = _
      rw [scenario1Strategies_filter, hc4ProblemFilter_def, hc4CutoffContractor_top,
        ← scenario1Hc4C1_def, scenario1_hc4_three_two_eq_ten (by norm_num) (by norm_num), hcl_opt]
    rw [frameworkStep_of_clutch_eq_coe P ε ops hext (by simp [st₁]) (by simp [st₁]) hfilt]
    have hlb : ops.lowerBound bLeft = ((27 : ℝ) : EReal) := by
      rw [scenario1Strategies_lowerBound, intervalExprLowerBound_scenario1Box]; norm_num
    have hub : ops.upperBound st₁.ub sOpt = ((27 : ℝ) : EReal) := by
      change ops.upperBound ⊤ sOpt = _
      rw [scenario1Strategies_upperBound, hsOpt_eq,
        midpointUpperBound_pure_of_isFeasible P ⊤ (scenario1_isFeasible_iff.2 ⟨rfl, rfl⟩),
        min_top_left]; norm_num [P]
    have hbr : ops.branch sOpt = (bOpt, bOpt) := by
      rw [scenario1Strategies_branch]; exact bisectPropertyCoord_zero_scenario1Box (by norm_num)
    rw [hub, hlb, hbr, hcl_opt, scenario1Strategies_insertChildren, dfsInsertChildren_def]
  let st₂ : FrameworkState (Fin 1) (Fin 2) :=
    ⟨((27 : ℝ) : EReal), [(bOpt, ((27 : ℝ) : EReal)), (bOpt, ((27 : ℝ) : EReal)),
      (bRight, ((0 : ℝ) : EReal))]⟩
  have hprune27 : IsPrunedByBound ((27 : ℝ) : EReal) ((27 : ℝ) : EReal) ε := by
    rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff]; norm_num [ε, scenario1Tol_def]
  have hext3 : ops.extract st₂.queue =
      some ((bOpt, ((27 : ℝ) : EReal)),
        [(bOpt, ((27 : ℝ) : EReal)), (bRight, ((0 : ℝ) : EReal))]) :=
    by rw [scenario1Strategies_extract]; rfl
  have hstep3 : frameworkStep P ε ops st₂ =
      ⟨((27 : ℝ) : EReal), [(bOpt, ((27 : ℝ) : EReal)), (bRight, ((0 : ℝ) : EReal))]⟩ :=
    frameworkStep_of_pruned_prev P ε ops hext3 hprune27
  let st₃ : FrameworkState (Fin 1) (Fin 2) :=
    ⟨((27 : ℝ) : EReal), [(bOpt, ((27 : ℝ) : EReal)), (bRight, ((0 : ℝ) : EReal))]⟩
  have hext4 : ops.extract st₃.queue =
      some ((bOpt, ((27 : ℝ) : EReal)), [(bRight, ((0 : ℝ) : EReal))]) := by
    rw [scenario1Strategies_extract]; rfl
  have hstep4 : frameworkStep P ε ops st₃ =
      ⟨((27 : ℝ) : EReal), [(bRight, ((0 : ℝ) : EReal))]⟩ :=
    frameworkStep_of_pruned_prev P ε ops hext4 hprune27
  let st₄ : FrameworkState (Fin 1) (Fin 2) := ⟨((27 : ℝ) : EReal), [(bRight, ((0 : ℝ) : EReal))]⟩
  have hstep5 : frameworkStep P ε ops st₄ = ⟨((27 : ℝ) : EReal), []⟩ := by
    have hext5 : ops.extract st₄.queue = some ((bRight, ((0 : ℝ) : EReal)), []) := by
      rw [scenario1Strategies_extract]; rfl
    have hnot_prev : ¬ IsPrunedByBound ((27 : ℝ) : EReal) ((0 : ℝ) : EReal) ε := by
      rw [isPrunedByBound_coe, EReal.coe_lt_coe_iff]; norm_num [ε, scenario1Tol_def]
    have hcurr : IsPrunedByBound ((27 : ℝ) : EReal) (ops.lowerBound bRight) ε := by
      rw [scenario1Strategies_lowerBound, intervalExprLowerBound_scenario1Box,
        isPrunedByBound_coe, EReal.coe_lt_coe_iff]; norm_num [ε, scenario1Tol_def]
    exact frameworkStep_of_pruned_curr P ε ops hext5 hnot_prev hcurr
  have hrun5 : frameworkRun P ε ops 5 P.initialState = ⟨((27 : ℝ) : EReal), []⟩ := by
    rw [frameworkRun_succ_of_queue_ne_nil P ε ops 4 (by simp [P]), hstep1,
      frameworkRun_succ_of_queue_ne_nil P ε ops 3 (by simp), hstep2,
      frameworkRun_succ_of_queue_ne_nil P ε ops 2 (by simp), hstep3,
      frameworkRun_succ_of_queue_ne_nil P ε ops 1 (by simp), hstep4,
      frameworkRun_succ_of_queue_ne_nil P ε ops 0 (by simp), hstep5, frameworkRun_zero]
  refine ⟨by rw [hrun5], by rw [hrun5], fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [frameworkRun_add, hrun5, frameworkRun_nil]

end Papers.arxiv_2104_03652
