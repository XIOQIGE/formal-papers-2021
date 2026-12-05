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

public import PaperLib.Optimization.IntervalContractor.Propagation
public import Papers.arxiv_2104_03652.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

/-!
# Appendix A: Overestimation in Models with Binary Decision Variables

Formalization of Appendix A (Table 9, Eqs. 8--12) of `arXiv:2104.03652v5`:

1. **Three-item catalog and continuous relaxation (`Vanaret.tex:820-850`, Eq. 8)**:
   `overestPropMap`, `overestCatalog`, `overestObj`, `overest_catalog_image` (`{0.5, -0.75, 1.36}`),
   `overestContBox` (`[-1, 0.6] × [-0.2, 0.2]`), `overest_clutch_eq`,
   `overestContExpr_evalInterval` (`[-1, 2]`), and sharpness `overestContBox_image_eq`.
2. **Binary relaxation and dependency effect (`Vanaret.tex:852-885`, Eqs. 9--12)**:
   `overestBinExpr_evalInterval` (`[-1.5, 2.21]`, Eq. 11), `overest_bin_strict_overest`
   (`[-1, 2] ⊂ [-1.5, 2.21]`), refutation `appendixA_factorized_paper_claim_false` of
   `Vanaret.tex:876, 880, 884` (Eq. 12), and sharp repair `appendixA_factorized_sharp_repair`
   (`[-2.5, 2.21]`).

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- Appendix A (Table 9, Eqs. 8--12):
  `overestPropMap`, `overestCatalog`, `overestObj`, `overest_catalog_image`, `overestContBox`,
  `overestInitBox`, `overest_boxHull_eq`, `overest_clutch_eq`, `overestContExpr`,
  `overestContExpr_evalInterval`, `overestContBox_image_eq`, `overestBinExpr`,
  `overestBinExpr_eval_eq_overestObj`, `overestBinExpr_evalInterval`, `overest_bin_strict_overest`,
  `overestSubstVal`, `overestPaperWrongVal`, `overestPaperWrongExpr`, `overestSharpVal`,
  `overestSharpExpr`, `appendixA_factorized_paper_claim_false`, `appendixA_factorized_sharp_repair`.

## Formalization Notes

In Appendix A.2 (`Vanaret.tex:875-884`), substituting `b₃ = 1 - b₁ - b₂` into
`(-b₁ + 0.5 b₂ + 0.6 b₃)^2` yields `(-1.6 b₁ - 0.1 b₂ + 0.6)^2`, whereas `Vanaret.tex:876` prints
`(-0.7 b₁ - 0.1 b₂ + 0.6)^2`, leading to `[-2.5, 1.36]` (`Vanaret.tex:880`) and the claim that
the upper bound is optimal (`Vanaret.tex:884`). `appendixA_factorized_paper_claim_false` refutes
this simplification/enclosure and `appendixA_factorized_sharp_repair` gives `[-2.5, 2.21]`.
-/

public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-- Three-item catalog map from Table 9: `(-1, 0.1)`, `(0.5, 0.2)`, `(0.6, -0.2)`. -/
def overestPropMap : Fin 3 → Fin 2 → ℝ
  | 0 => fun j ↦ if j = 0 then -1 else 0.1
  | 1 => fun j ↦ if j = 0 then 0.5 else 0.2
  | 2 => fun j ↦ if j = 0 then 0.6 else -0.2

/-- Unfolded pattern-match definition of `overestPropMap`. -/
theorem overestPropMap_def (u : Fin 3) (j : Fin 2) :
    overestPropMap u j = match u with
      | 0 => if j = 0 then -1 else 0.1
      | 1 => if j = 0 then 0.5 else 0.2
      | 2 => if j = 0 then 0.6 else -0.2 := by
  fin_cases u <;> rfl

/-- Finite catalog `C` of property vectors from Table 9. -/
noncomputable def overestCatalog : Finset (Fin 2 → ℝ) := by
  classical exact Finset.univ.image overestPropMap

/-- Unfolded image definition of `overestCatalog`. -/
theorem overestCatalog_def [DecidableEq (Fin 2 → ℝ)] :
    overestCatalog = Finset.univ.image overestPropMap := by
  ext y; unfold overestCatalog; simp

@[simp] theorem mem_overestCatalog_iff {y : Fin 2 → ℝ} :
    y ∈ overestCatalog ↔
      y = overestPropMap 0 ∨ y = overestPropMap 1 ∨ y = overestPropMap 2 := by
  classical
  rw [overestCatalog_def, Finset.mem_image]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ?_, ?_⟩
  · fin_cases u
    · exact Or.inl hu.symm
    · exact Or.inr (Or.inl hu.symm)
    · exact Or.inr (Or.inr hu.symm)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, Finset.mem_univ _, rfl⟩

/-- Objective function `f(y) = y₀^2 - 5 y₁` of Appendix A. -/
def overestObj (y : Fin 2 → ℝ) : ℝ := (y 0) ^ 2 - 5 * y 1
/-- Unfolded lambda definition of `overestObj`. -/
theorem overestObj_def : overestObj = fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 - 5 * y 1 := by rfl
@[simp] theorem overestObj_apply (y : Fin 2 → ℝ) : overestObj y = (y 0) ^ 2 - 5 * y 1 := by rfl

/-- Exact image `{0.5, -0.75, 1.36}` of `overestCatalog` under `overestObj`. -/
theorem overest_catalog_image :
    overestObj '' (overestCatalog : Set (Fin 2 → ℝ)) = {0.5, -0.75, 1.36} := by
  ext r
  simp only [mem_image, Finset.mem_coe, mem_overestCatalog_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> · simp [overestPropMap_def]; norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨overestPropMap 0, Or.inl rfl, by simp [overestPropMap_def]; norm_num⟩
    · exact ⟨overestPropMap 1, Or.inr (Or.inl rfl), by simp [overestPropMap_def]; norm_num⟩
    · exact ⟨overestPropMap 2, Or.inr (Or.inr rfl), by simp [overestPropMap_def]; norm_num⟩

/-- Continuous relaxation box `[-1, 0.6] × [-0.2, 0.2]` enclosing `overestCatalog`. -/
def overestContBox : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun j ↦ if j = 0 then -1 else -0.2, fun j ↦ if j = 0 then 0.6 else 0.2⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩

/-- Unfolded endpoint definition of `overestContBox`. -/
theorem overestContBox_def :
    overestContBox =
      ⟨⟨fun j ↦ if j = 0 then -1 else -0.2, fun j ↦ if j = 0 then 0.6 else 0.2⟩,
        fun j ↦ by fin_cases j <;> norm_num⟩ := by rfl

@[simp] theorem overestContBox_mem_iff {y : Fin 2 → ℝ} :
    y ∈ overestContBox ↔ (-1 ≤ y 0 ∧ y 0 ≤ 0.6) ∧ (-0.2 ≤ y 1 ∧ y 1 ≤ 0.2) := by
  rw [overestContBox_def, NonemptyInterval.mem_def, Pi.le_def, Pi.le_def]
  exact ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨by simpa using hl 0, by simpa using hu 0⟩,
      ⟨by simpa using hl 1, by simpa using hu 1⟩⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun j ↦ by fin_cases j <;> simp [h0.1, h1.1],
      fun j ↦ by fin_cases j <;> simp [h0.2, h1.2]⟩⟩

private lemma overestContBox_coord_zero :
    (overestContBox : Interval (Fin 2 → ℝ)).coord 0 =
      Interval.ofEndpoints (-1) 0.6 (by norm_num) := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, overestContBox_def]; simp

private lemma overestContBox_coord_one :
    (overestContBox : Interval (Fin 2 → ℝ)).coord 1 =
      Interval.ofEndpoints (-0.2) 0.2 (by norm_num) := by
  rw [Interval.coord_coe, ← Interval.ofEndpoints_def, overestContBox_def]; simp

/-- Wide initial box `[-10, 10]^2` containing `overestCatalog`. -/
def overestInitBox : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun _ ↦ -10, fun _ ↦ 10⟩, fun _ ↦ by norm_num⟩
/-- Unfolded endpoint definition of `overestInitBox`. -/
theorem overestInitBox_def :
    overestInitBox = ⟨⟨fun _ ↦ -10, fun _ ↦ 10⟩, fun _ ↦ by norm_num⟩ := by rfl

/-- The box hull of `overestCatalog` equals `overestContBox`. -/
theorem overest_boxHull_eq :
    Interval.boxHull overestCatalog = (overestContBox : Interval (Fin 2 → ℝ)) := by
  refine le_antisymm ?_ ?_
  · rw [Interval.boxHull_le_iff_subset_coe]
    intro y hy; rw [Finset.mem_coe, mem_overestCatalog_iff] at hy
    change y ∈ overestContBox; rw [overestContBox_mem_iff]
    rcases hy with rfl | rfl | rfl <;> · simp [overestPropMap_def]; norm_num
  · have hne : Interval.boxHull overestCatalog ≠ ⊥ :=
      Interval.boxHull_ne_bot_iff.2 ⟨overestPropMap 0, by simp⟩
    cases hbox : Interval.boxHull overestCatalog with
    | bot => exact absurd hbox hne
    | coe s =>
      rw [Interval.coe_le_coe]
      have h0 : overestPropMap 0 ∈ (s : Interval (Fin 2 → ℝ)) :=
        hbox ▸ Interval.mem_boxHull_of_mem (by simp)
      have h1 : overestPropMap 1 ∈ (s : Interval (Fin 2 → ℝ)) :=
        hbox ▸ Interval.mem_boxHull_of_mem (by simp)
      have h2 : overestPropMap 2 ∈ (s : Interval (Fin 2 → ℝ)) :=
        hbox ▸ Interval.mem_boxHull_of_mem (by simp)
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases j
        · exact by simpa [overestContBox_def, overestPropMap_def] using h0.1 0
        · exact by simpa [overestContBox_def, overestPropMap_def] using h2.1 1
      · fin_cases j
        · exact by simpa [overestContBox_def, overestPropMap_def] using h2.2 0
        · exact by simpa [overestContBox_def, overestPropMap_def] using h1.2 1

/-- `CLUTCH` applied to `[-10, 10]^2` contracts directly to `overestContBox`. -/
theorem overest_clutch_eq :
    clutch overestCatalog (overestInitBox : Interval (Fin 2 → ℝ)) =
      (overestContBox : Interval (Fin 2 → ℝ)) := by
  classical
  have hfilt : overestCatalog.filter (· ∈ (overestInitBox : Interval (Fin 2 → ℝ))) =
      overestCatalog := by
    refine Finset.filter_true_of_mem fun y hy ↦ ?_
    rw [mem_overestCatalog_iff] at hy; change y ∈ overestInitBox
    rw [overestInitBox_def, NonemptyInterval.mem_def, Pi.le_def, Pi.le_def]
    rcases hy with rfl | rfl | rfl <;>
      exact ⟨fun j ↦ by fin_cases j <;> simp [overestPropMap_def] <;> norm_num,
        fun j ↦ by fin_cases j <;> simp [overestPropMap_def] <;> norm_num⟩
  rw [clutch_eq_boxHull_filter, hfilt, overest_boxHull_eq]

/-- Syntax tree `y₀^2 - 5 y₁` for the continuous relaxation of `overestObj`. -/
def overestContExpr : IntervalExpr (Fin 2) := .sub (.sq (.var 0)) (.mul (.const 5) (.var 1))
/-- Unfolded syntax-tree definition of `overestContExpr`. -/
theorem overestContExpr_def :
    overestContExpr = .sub (.sq (.var 0)) (.mul (.const 5) (.var 1)) := by rfl
@[simp] theorem overestContExpr_eval (y : Fin 2 → ℝ) :
    overestContExpr.eval y = overestObj y := by rfl

/-- Exact continuous-relaxation interval enclosure `[-1, 2]` (Eq. 8). -/
theorem overestContExpr_evalInterval :
    overestContExpr.evalInterval (overestContBox : Interval (Fin 2 → ℝ)).coord =
      Interval.ofEndpoints (-1) 2 (by norm_num) := by
  rw [overestContExpr_def, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_sq,
    IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const, IntervalExpr.evalInterval_var,
    IntervalExpr.evalInterval_var, overestContBox_coord_zero, overestContBox_coord_one,
    Interval.realSq_ofEndpoints_of_le_zero_of_zero_le (by norm_num) (by norm_num) (by norm_num),
    Interval.realMul_pure_pos_left (by norm_num) _, Interval.sub_ofEndpoints,
    Interval.ofEndpoints_eq_ofEndpoints_iff]
  norm_num

/-- Sharpness of the continuous relaxation: `overestObj '' overestContBox = [-1, 2]`. -/
theorem overestContBox_image_eq :
    overestObj '' (overestContBox : Set (Fin 2 → ℝ)) = Set.Icc (-1) 2 := by
  ext r
  simp only [mem_image, SetLike.mem_coe, overestContBox_mem_iff, overestObj_apply, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hyB : y ∈ (overestContBox : Interval (Fin 2 → ℝ)) := overestContBox_mem_iff.2 hy
    have hmem := overestContExpr.mem_evalInterval (fun j ↦ Interval.mem_coord_of_mem hyB j)
    rw [overestContExpr_eval, overestContExpr_evalInterval, Interval.mem_ofEndpoints_iff] at hmem
    exact hmem
  · intro ⟨hrlo, hrhi⟩
    by_cases hr1 : r ≤ 1
    · refine ⟨fun j ↦ if j = 0 then 0 else -r / 5, ?_, ?_⟩
      · dsimp only; rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      · simp; ring
    · have hr1' : 1 < r := lt_of_not_ge hr1
      have hsq : Real.sqrt (r - 1) ≤ 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      have hnn := Real.sqrt_nonneg (r - 1)
      refine ⟨fun j ↦ if j = 0 then -Real.sqrt (r - 1) else -0.2, ?_, ?_⟩
      · dsimp only; rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      · simp [Real.sq_sqrt (by linarith : 0 ≤ r - 1)]; ring

private lemma realMul_pure_neg_left {c a b : ℝ} (hc : c ≤ 0) (hab : a ≤ b) :
    Interval.realMul (Interval.pure c) (Interval.ofEndpoints a b hab) =
      Interval.ofEndpoints (c * b) (c * a) (mul_le_mul_of_nonpos_left hab hc) := by
  have hca : c * b ≤ c * a := mul_le_mul_of_nonpos_left hab hc
  change Interval.realMul (Interval.ofEndpoints c c le_rfl) (Interval.ofEndpoints a b hab) = _
  rw [Interval.realMul_ofEndpoints, Interval.ofEndpoints_eq_ofEndpoints_iff]
  exact ⟨by simp [min_eq_right hca], by simp [max_eq_left hca]⟩

/-- Syntax tree for the unsimplified binary decision variable expression (Eqs. 9--10). -/
def overestBinExpr : IntervalExpr (Fin 3) :=
  .sub (.sq (.add (.add (.neg (.var 0)) (.mul (.const 0.5) (.var 1))) (.mul (.const 0.6) (.var 2))))
    (.mul (.const 5) (.sub (.add (.mul (.const 0.1) (.var 0)) (.mul (.const 0.2) (.var 1)))
      (.mul (.const 0.2) (.var 2))))

/-- Unfolded syntax-tree definition of `overestBinExpr`. -/
theorem overestBinExpr_def : overestBinExpr = .sub
    (.sq (.add (.add (.neg (.var 0)) (.mul (.const 0.5) (.var 1))) (.mul (.const 0.6) (.var 2))))
    (.mul (.const 5) (.sub (.add (.mul (.const 0.1) (.var 0)) (.mul (.const 0.2) (.var 1)))
      (.mul (.const 0.2) (.var 2)))) := by rfl

@[simp] theorem overestBinExpr_eval (b : Fin 3 → ℝ) : overestBinExpr.eval b =
    (-b 0 + 0.5 * b 1 + 0.6 * b 2) ^ 2 - 5 * (0.1 * b 0 + 0.2 * b 1 - 0.2 * b 2) := by rfl

/-- `overestBinExpr` agrees with `overestObj` evaluated on the weighted catalog combination. -/
theorem overestBinExpr_eval_eq_overestObj (b : Fin 3 → ℝ) :
    overestBinExpr.eval b = overestObj (∑ u : Fin 3, b u • overestPropMap u) := by
  simp only [overestBinExpr_eval, overestObj_apply, Fin.sum_univ_three,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, overestPropMap_def,
    eq_false (by decide : (1 : Fin 2) ≠ 0), ite_true, ite_false]
  ring

/-- Binary-relaxation interval enclosure `[-1.5, 2.21]` on `[0, 1]^3` (Eq. 11). -/
theorem overestBinExpr_evalInterval :
    overestBinExpr.evalInterval (fun _ ↦ Interval.ofEndpoints 0 1 zero_le_one) =
      Interval.ofEndpoints (-1.5) 2.21 (by norm_num) := by
  rw [overestBinExpr_def]
  simp only [IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_sq,
    IntervalExpr.evalInterval_add, IntervalExpr.evalInterval_neg, IntervalExpr.evalInterval_mul,
    IntervalExpr.evalInterval_const, IntervalExpr.evalInterval_var]
  rw [Interval.neg_ofEndpoints, Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.add_ofEndpoints, Interval.add_ofEndpoints,
    Interval.realSq_ofEndpoints_of_le_zero_of_zero_le _ (by norm_num) (by norm_num),
    Interval.add_ofEndpoints, Interval.sub_ofEndpoints,
    Interval.realMul_pure_pos_left (by norm_num) _,
    Interval.sub_ofEndpoints, Interval.ofEndpoints_eq_ofEndpoints_iff]
  norm_num

private lemma icc_ssubset_of_lt_left {a₁ a₂ b₁ b₂ : ℝ}
    (hlt : a₂ < a₁) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ b₂) : Set.Icc a₁ b₁ ⊂ Set.Icc a₂ b₂ := by
  refine ssubset_iff_subset_ne.2 ⟨Set.Icc_subset_Icc hlt.le h₂, fun heq ↦ ?_⟩
  have h : a₂ ∈ Set.Icc a₁ b₁ := heq ▸ ⟨le_rfl, hlt.le.trans (h₁.trans h₂)⟩
  linarith [h.1]

/-- Strict overestimation of `[-1.5, 2.21]` (binary relaxation) over `[-1, 2]`. -/
theorem overest_bin_strict_overest : Set.Icc (-1 : ℝ) 2 ⊂ Set.Icc (-1.5) 2.21 :=
  icc_ssubset_of_lt_left (by norm_num) (by norm_num) (by norm_num)

/-- True substituted polynomial obtained by setting `b₂ = 1 - b₀ - b₁` in `overestBinExpr`. -/
def overestSubstVal (b₀ b₁ : ℝ) : ℝ :=
  (-b₀ + 0.5 * b₁ + 0.6 * (1 - b₀ - b₁)) ^ 2 - 5 * (0.1 * b₀ + 0.2 * b₁ - 0.2 * (1 - b₀ - b₁))
/-- Unfolded lambda definition of `overestSubstVal`. -/
theorem overestSubstVal_def : overestSubstVal = fun b₀ b₁ : ℝ ↦
    (-b₀ + 0.5 * b₁ + 0.6 * (1 - b₀ - b₁)) ^ 2 -
      5 * (0.1 * b₀ + 0.2 * b₁ - 0.2 * (1 - b₀ - b₁)) := by rfl
@[simp] theorem overestSubstVal_apply (b₀ b₁ : ℝ) : overestSubstVal b₀ b₁ =
    (-b₀ + 0.5 * b₁ + 0.6 * (1 - b₀ - b₁)) ^ 2 -
      5 * (0.1 * b₀ + 0.2 * b₁ - 0.2 * (1 - b₀ - b₁)) := by rfl

/-- Mis-simplified polynomial from `Vanaret.tex:876` (Eq. 12). -/
def overestPaperWrongVal (b₀ b₁ : ℝ) : ℝ :=
  (-0.7 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2)
/-- Unfolded lambda definition of `overestPaperWrongVal`. -/
theorem overestPaperWrongVal_def : overestPaperWrongVal = fun b₀ b₁ : ℝ ↦
    (-0.7 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2) := by rfl
@[simp] theorem overestPaperWrongVal_apply (b₀ b₁ : ℝ) : overestPaperWrongVal b₀ b₁ =
    (-0.7 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2) := by rfl

private def overestFactExpr (c : ℝ) : IntervalExpr (Fin 2) :=
  .sub (.sq (.add (.sub (.mul (.const c) (.var 0)) (.mul (.const 0.1) (.var 1))) (.const 0.6)))
    (.mul (.const 5) (.sub (.add (.mul (.const 0.3) (.var 0)) (.mul (.const 0.4) (.var 1)))
      (.const 0.2)))

/-- Syntax tree for the mis-simplified polynomial in `Vanaret.tex:876-880` (Eq. 12). -/
def overestPaperWrongExpr : IntervalExpr (Fin 2) := overestFactExpr (-0.7)
/-- Unfolded syntax-tree definition of `overestPaperWrongExpr`. -/
theorem overestPaperWrongExpr_def : overestPaperWrongExpr = .sub
    (.sq (.add (.sub (.mul (.const (-0.7)) (.var 0)) (.mul (.const 0.1) (.var 1))) (.const 0.6)))
    (.mul (.const 5) (.sub (.add (.mul (.const 0.3) (.var 0)) (.mul (.const 0.4) (.var 1)))
      (.const 0.2))) := by rfl
@[simp] theorem overestPaperWrongExpr_eval (b : Fin 2 → ℝ) :
    overestPaperWrongExpr.eval b = overestPaperWrongVal (b 0) (b 1) := by rfl

/-- Sharp collected polynomial equal to `overestSubstVal` (`(-1.6 b₀ - 0.1 b₁ + 0.6)^2 - ...`). -/
def overestSharpVal (b₀ b₁ : ℝ) : ℝ :=
  (-1.6 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2)
/-- Unfolded lambda definition of `overestSharpVal`. -/
theorem overestSharpVal_def : overestSharpVal = fun b₀ b₁ : ℝ ↦
    (-1.6 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2) := by rfl
@[simp] theorem overestSharpVal_apply (b₀ b₁ : ℝ) : overestSharpVal b₀ b₁ =
    (-1.6 * b₀ - 0.1 * b₁ + 0.6) ^ 2 - 5 * (0.3 * b₀ + 0.4 * b₁ - 0.2) := by rfl

/-- Syntax tree for the sharp collected polynomial `overestSharpVal`. -/
def overestSharpExpr : IntervalExpr (Fin 2) := overestFactExpr (-1.6)
/-- Unfolded syntax-tree definition of `overestSharpExpr`. -/
theorem overestSharpExpr_def : overestSharpExpr = .sub
    (.sq (.add (.sub (.mul (.const (-1.6)) (.var 0)) (.mul (.const 0.1) (.var 1))) (.const 0.6)))
    (.mul (.const 5) (.sub (.add (.mul (.const 0.3) (.var 0)) (.mul (.const 0.4) (.var 1)))
      (.const 0.2))) := by rfl
@[simp] theorem overestSharpExpr_eval (b : Fin 2 → ℝ) :
    overestSharpExpr.eval b = overestSharpVal (b 0) (b 1) := by rfl

private lemma evalInterval_factorized_aux {c : ℝ} (hc : c ≤ -0.6) :
    (overestFactExpr c).evalInterval (fun _ ↦ Interval.ofEndpoints 0 1 zero_le_one) =
      Interval.ofEndpoints (-2.5) (max ((c - 0.1 + 0.6) ^ 2) ((0.6 : ℝ) ^ 2) + 1)
        (by have := le_max_right ((c - 0.1 + 0.6) ^ 2) ((0.6 : ℝ) ^ 2); linarith) := by
  simp only [overestFactExpr, IntervalExpr.evalInterval_sub, IntervalExpr.evalInterval_sq,
    IntervalExpr.evalInterval_add, IntervalExpr.evalInterval_mul, IntervalExpr.evalInterval_const,
    IntervalExpr.evalInterval_var]
  rw [realMul_pure_neg_left (by linarith) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    Interval.realMul_pure_pos_left (by norm_num) zero_le_one,
    ← Interval.ofEndpoints_eq_pure 0.6, ← Interval.ofEndpoints_eq_pure 0.2,
    Interval.sub_ofEndpoints, Interval.add_ofEndpoints,
    Interval.realSq_ofEndpoints_of_le_zero_of_zero_le _ (by linarith) (by norm_num),
    Interval.add_ofEndpoints, Interval.sub_ofEndpoints,
    Interval.realMul_pure_pos_left (by norm_num) _,
    Interval.sub_ofEndpoints, Interval.ofEndpoints_eq_ofEndpoints_iff]
  refine ⟨by norm_num, ?_⟩
  have h1 : c * 1 - 0.1 * 1 + 0.6 = c - 0.1 + 0.6 := by ring
  have h2 : c * 0 - 0.1 * 0 + 0.6 = 0.6 := by norm_num
  rw [h1, h2]; norm_num

/-- Refutation of Appendix A.2 (`Vanaret.tex:876, 880, 884`, Eq. 12):
`overestSubstVal 1 0 ≠ -0.49`, wrong expr yields `[-2.5, 1.36]`, and the true enclosure is not
`[-2.5, 1.36]`. -/
theorem appendixA_factorized_paper_claim_false :
    (∃ b₀ b₁ : ℝ, (b₀ = 0 ∨ b₀ = 1) ∧ (b₁ = 0 ∨ b₁ = 1) ∧ b₀ + b₁ ≤ 1 ∧
      overestSubstVal b₀ b₁ ≠ overestPaperWrongVal b₀ b₁) ∧
    overestPaperWrongExpr.evalInterval (fun _ ↦ Interval.ofEndpoints 0 1 zero_le_one) =
      Interval.ofEndpoints (-2.5) 1.36 (by norm_num) ∧
    overestSharpExpr.evalInterval (fun _ ↦ Interval.ofEndpoints 0 1 zero_le_one) ≠
      Interval.ofEndpoints (-2.5) 1.36 (by norm_num) := by
  refine ⟨⟨1, 0, Or.inr rfl, Or.inl rfl, by norm_num, by simp; norm_num⟩, ?_, ?_⟩
  · change (overestFactExpr (-0.7)).evalInterval _ = _
    rw [evalInterval_factorized_aux (by norm_num),
      Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num
  · change (overestFactExpr (-1.6)).evalInterval _ ≠ _
    rw [evalInterval_factorized_aux (by norm_num), ne_eq, Interval.ofEndpoints_eq_ofEndpoints_iff]
    norm_num

/-- Sharp repair for Appendix A.2: `overestSubstVal = overestSharpVal`, whose enclosure on
`[0, 1]^2` is `[-2.5, 2.21]`, strictly wider than `[-1, 2]` and `[-1.5, 2.21]`. -/
theorem appendixA_factorized_sharp_repair :
    (∀ b₀ b₁ : ℝ, overestSubstVal b₀ b₁ = overestSharpVal b₀ b₁) ∧
    overestSharpExpr.evalInterval (fun _ ↦ Interval.ofEndpoints 0 1 zero_le_one) =
      Interval.ofEndpoints (-2.5) 2.21 (by norm_num) ∧
    Set.Icc (-1 : ℝ) 2 ⊂ Set.Icc (-2.5) 2.21 ∧
    Set.Icc (-1.5 : ℝ) 2.21 ⊂ Set.Icc (-2.5) 2.21 := by
  refine ⟨fun b₀ b₁ ↦ by simp only [overestSubstVal_apply, overestSharpVal_apply]; ring, ?_,
    icc_ssubset_of_lt_left (by norm_num) (by norm_num) (by norm_num),
    icc_ssubset_of_lt_left (by norm_num) (by norm_num) (by norm_num)⟩
  change (overestFactExpr (-1.6)).evalInterval _ = _
  rw [evalInterval_factorized_aux (by norm_num), Interval.ofEndpoints_eq_ofEndpoints_iff]; norm_num

end Papers.arxiv_2104_03652
