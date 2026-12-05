module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biker-Hiker Schemes, Uniform Matrices, and Continuous-Time Kinematics

This module develops the foundational definitions and kinematic lower bounds for the
`(n, k)` Biker-Hiker problem:

1. **Schemes and uniform binary matrices**: 0-indexed `n × n` travel schemes (`Scheme n`),
   incidence matrices (`incidenceMatrix`), round-trip equivalence with binary matrices
   (`schemeEquivBinaryMatrix`), row/column/square `k`-uniformity (`IsRowKUniform`,
   `IsColKUniform`, `IsKUniform`), partial row sums (`partialRowSum`), and bicycle ride counts
   (`rowRides`, `totalRides`).
2. **Continuous-time kinematics and makespan lower bound**: physical executions
   (`SchemeExecution vw vc k S`) with walking speed `vw` and cycling speed `vc` (`0 < vw < vc`),
   `k` bicycles (`Fin k`), and handover timing constraints; the theoretical minimum makespan
   `optimalTime n k vw vc`, the fundamental makespan lower bound `optimalTime_le_makespan`, and
   exact equality characterization `makespan_eq_optimalTime_iff` yielding `k`-uniformity and zero
   stalling.
3. **Unstalled arrival times and trajectories**: closed-form unstalled arrival times
   `unstalledArrival` and continuous piecewise-linear traveller positions `travellerPos`.

## Main declarations

- `Scheme`, `IsBinaryMatrix`, `incidenceMatrix`, `schemeOfMatrix`, `schemeEquivBinaryMatrix`
- `IsRowKUniform`, `IsColKUniform`, `IsKUniform`, `partialRowSum`, `rowRides`, `totalRides`
- `SchemeExecution`, `optimalTime`, `makespan`, `optimalTime_le_makespan`,
  `makespan_eq_optimalTime_iff`, `dep_eq_arr_of_makespan_eq_optimalTime`,
  `isKUniform_of_makespan_eq_optimalTime`
- `IsOptimalKScheme`, `IsOptimalScheme`, `IsOptimalKMatrix`, `IsOptimalMatrix`
- `unstalledArrival`, `unstalledArrival_succ_le_iff`, `travellerPos`

## Source correspondence

- `main.tex`:
  - Section 1 optimality lower bound -> `SchemeExecution`, `optimalTime`, `makespan`,
    `optimalTime_le_makespan`, `makespan_eq_optimalTime_iff`,
    `isKUniform_of_makespan_eq_optimalTime`, `dep_eq_arr_of_makespan_eq_optimalTime`
  - Definition 2.1 -> `Scheme`, `IsBinaryMatrix`, `incidenceMatrix`, `schemeOfMatrix`,
    `schemeEquivBinaryMatrix`
  - Definition 2.2 -> `IsRowKUniform`, `IsColKUniform`, `IsKUniform`
  - Definition 2.4 -> `IsOptimalKScheme`, `IsOptimalScheme`, `IsOptimalKMatrix`,
    `IsOptimalMatrix`
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Schemes, binary matrices, and k-uniformity -/

/-- An `n`-scheme assigns each traveller `i : Fin n` and stage `j : Fin n` to either walking
(`false`) or cycling (`true`). -/
abbrev Scheme (n : ℕ) : Type := Fin n → Fin n → Bool

/-- A matrix over `ℤ` is binary if every entry is `0` or `1`. -/
def IsBinaryMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

theorem isBinaryMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    IsBinaryMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := Iff.rfl

theorem IsBinaryMatrix.eq_zero_or_eq_one {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) : M i j = 0 ∨ M i j = 1 := hM i j

theorem IsBinaryMatrix.nonneg {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) : 0 ≤ M i j := by
  rcases hM i j with h | h <;> omega

theorem IsBinaryMatrix.le_one {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) : M i j ≤ 1 := by
  rcases hM i j with h | h <;> omega

theorem IsBinaryMatrix.eq_one_iff_ne_zero {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) : M i j = 1 ↔ M i j ≠ 0 := by
  rcases hM i j with h | h <;> simp [h]

theorem IsBinaryMatrix.eq_zero_iff_ne_one {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) : M i j = 0 ↔ M i j ≠ 1 := by
  rcases hM i j with h | h <;> simp [h]

theorem IsBinaryMatrix.transpose {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) : IsBinaryMatrix Mᵀ := fun i j ↦ hM j i

/-- The `0`/`1` incidence matrix of a scheme `S : Scheme n`. -/
def incidenceMatrix {n : ℕ} (S : Scheme n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if S i j then 1 else 0

theorem incidenceMatrix_def {n : ℕ} (S : Scheme n) :
    incidenceMatrix S = Matrix.of fun i j ↦ if S i j then 1 else 0 := rfl

@[simp]
theorem incidenceMatrix_apply {n : ℕ} (S : Scheme n) (i j : Fin n) :
    incidenceMatrix S i j = if S i j then 1 else 0 := rfl

@[simp]
theorem isBinaryMatrix_incidenceMatrix {n : ℕ} (S : Scheme n) :
    IsBinaryMatrix (incidenceMatrix S) := fun i j ↦ by cases h : S i j <;> simp [h]

theorem incidenceMatrix_eq_one_iff {n : ℕ} (S : Scheme n) (i j : Fin n) :
    incidenceMatrix S i j = 1 ↔ S i j = true := by cases h : S i j <;> simp [h]

theorem incidenceMatrix_eq_zero_iff {n : ℕ} (S : Scheme n) (i j : Fin n) :
    incidenceMatrix S i j = 0 ↔ S i j = false := by cases h : S i j <;> simp [h]

/-- The scheme encoded by an `n × n` matrix, cycling on stage `j` whenever `M i j = 1`. -/
def schemeOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Scheme n :=
  fun i j ↦ decide (M i j = 1)

theorem schemeOfMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    schemeOfMatrix M = fun i j ↦ decide (M i j = 1) := rfl

@[simp]
theorem schemeOfMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    schemeOfMatrix M i j = decide (M i j = 1) := rfl

@[simp]
theorem schemeOfMatrix_incidenceMatrix {n : ℕ} (S : Scheme n) :
    schemeOfMatrix (incidenceMatrix S) = S := by
  ext i j; cases h : S i j <;> simp [h]

theorem incidenceMatrix_schemeOfMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsBinaryMatrix M) : incidenceMatrix (schemeOfMatrix M) = M := by
  ext i j; rcases hM i j with h | h <;> simp [h]

theorem incidenceMatrix_injective {n : ℕ} : Function.Injective (@incidenceMatrix n) :=
  fun _ _ h ↦ by simpa using congrArg schemeOfMatrix h

/-- Equivalence between `n`-schemes and `n × n` binary matrices over `ℤ`. -/
def schemeEquivBinaryMatrix (n : ℕ) :
    Scheme n ≃ { M : Matrix (Fin n) (Fin n) ℤ // IsBinaryMatrix M } where
  toFun S := ⟨incidenceMatrix S, isBinaryMatrix_incidenceMatrix S⟩
  invFun M := schemeOfMatrix M.1
  left_inv S := schemeOfMatrix_incidenceMatrix S
  right_inv M := Subtype.ext (incidenceMatrix_schemeOfMatrix M.2)

@[simp]
theorem schemeEquivBinaryMatrix_apply_coe {n : ℕ} (S : Scheme n) :
    (schemeEquivBinaryMatrix n S : Matrix (Fin n) (Fin n) ℤ) = incidenceMatrix S := rfl

@[simp]
theorem schemeEquivBinaryMatrix_symm_apply {n : ℕ}
    (M : { M : Matrix (Fin n) (Fin n) ℤ // IsBinaryMatrix M }) :
    (schemeEquivBinaryMatrix n).symm M = schemeOfMatrix M.1 := rfl

/-- A binary matrix is row `k`-uniform if each row sums to `k`. -/
def IsRowKUniform {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  IsBinaryMatrix M ∧ ∀ i, ∑ j, M i j = (k : ℤ)

theorem isRowKUniform_def {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) :
    IsRowKUniform k M ↔ IsBinaryMatrix M ∧ ∀ i, ∑ j, M i j = (k : ℤ) := Iff.rfl

/-- A binary matrix is column `k`-uniform if each column sums to `k`. -/
def IsColKUniform {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  IsBinaryMatrix M ∧ ∀ j, ∑ i, M i j = (k : ℤ)

theorem isColKUniform_def {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) :
    IsColKUniform k M ↔ IsBinaryMatrix M ∧ ∀ j, ∑ i, M i j = (k : ℤ) := Iff.rfl

/-- A square binary matrix is `k`-uniform if every row and every column sums to `k`. -/
def IsKUniform {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsBinaryMatrix M ∧ (∀ i, ∑ j, M i j = (k : ℤ)) ∧ (∀ j, ∑ i, M i j = (k : ℤ))

theorem isKUniform_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsKUniform k M ↔
      IsBinaryMatrix M ∧ (∀ i, ∑ j, M i j = (k : ℤ)) ∧ (∀ j, ∑ i, M i j = (k : ℤ)) := Iff.rfl

theorem isKUniform_iff_row_col {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsKUniform k M ↔ IsRowKUniform k M ∧ IsColKUniform k M :=
  ⟨fun ⟨hM, hr, hc⟩ ↦ ⟨⟨hM, hr⟩, ⟨hM, hc⟩⟩, fun ⟨⟨hM, hr⟩, ⟨_, hc⟩⟩ ↦ ⟨hM, hr, hc⟩⟩

theorem IsRowKUniform.isBinaryMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsRowKUniform k M) : IsBinaryMatrix M := h.1

theorem IsRowKUniform.rowSum {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsRowKUniform k M) (i : Fin n) : ∑ j, M i j = (k : ℤ) := h.2 i

theorem IsRowKUniform.k_le {n m k : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsRowKUniform k M) : k ≤ m := by
  have hle : ∑ j : Fin m, M 0 j ≤ ∑ _j : Fin m, (1 : ℤ) :=
    Finset.sum_le_sum fun j _ ↦ h.1.le_one 0 j
  rw [h.2 0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  omega

theorem IsRowKUniform.transpose {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsRowKUniform k M) : IsColKUniform k Mᵀ := ⟨h.1.transpose, fun j ↦ h.2 j⟩

theorem IsColKUniform.isBinaryMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsColKUniform k M) : IsBinaryMatrix M := h.1

theorem IsColKUniform.colSum {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsColKUniform k M) (j : Fin m) : ∑ i, M i j = (k : ℤ) := h.2 j

theorem IsColKUniform.k_le {n m k : ℕ} [NeZero m] {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsColKUniform k M) : k ≤ n := by
  have hle : ∑ i : Fin n, M i 0 ≤ ∑ _i : Fin n, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ ↦ h.1.le_one i 0
  rw [h.2 0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  omega

theorem IsColKUniform.transpose {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsColKUniform k M) : IsRowKUniform k Mᵀ := ⟨h.1.transpose, fun i ↦ h.2 i⟩

theorem IsKUniform.isBinaryMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) : IsBinaryMatrix M := h.1

theorem IsKUniform.isRowKUniform {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) : IsRowKUniform k M := ⟨h.1, h.2.1⟩

theorem IsKUniform.isColKUniform {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) : IsColKUniform k M := ⟨h.1, h.2.2⟩

theorem IsKUniform.rowSum {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) (i : Fin n) : ∑ j, M i j = (k : ℤ) := h.2.1 i

theorem IsKUniform.colSum {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) (j : Fin n) : ∑ i, M i j = (k : ℤ) := h.2.2 j

theorem IsKUniform.k_le {n k : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) : k ≤ n := h.isRowKUniform.k_le

theorem IsKUniform.transpose {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsKUniform k M) : IsKUniform k Mᵀ := ⟨h.1.transpose, h.2.2, h.2.1⟩

theorem sum_col_eq_card_filter {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (j : Fin m) :
    ∑ i : Fin n, M i j = ((Finset.univ.filter fun i : Fin n ↦ M i j = 1).card : ℤ) := by
  have hterm : ∀ i : Fin n, M i j = if M i j = 1 then (1 : ℤ) else 0 := by
    intro i; rcases hM i j with h | h <;> simp [h]
  calc ∑ i : Fin n, M i j
      = ∑ i : Fin n, (if M i j = 1 then (1 : ℤ) else 0) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((Finset.univ.filter fun i : Fin n ↦ M i j = 1).card : ℤ) := by
      rw [Finset.sum_boole]

theorem sum_row_eq_card_filter {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) :
    ∑ j : Fin m, M i j = ((Finset.univ.filter fun j : Fin m ↦ M i j = 1).card : ℤ) :=
  sum_col_eq_card_filter hM.transpose i

theorem IsColKUniform.card_filter_eq {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsColKUniform k M) (j : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ M i j = 1).card = k := by
  have hsum := sum_col_eq_card_filter h.1 j
  rw [h.2 j] at hsum; omega

theorem IsRowKUniform.card_filter_eq {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsRowKUniform k M) (i : Fin n) :
    (Finset.univ.filter fun j : Fin m ↦ M i j = 1).card = k :=
  h.transpose.card_filter_eq i

/-! ### Partial row sums and bicycle ride counts -/

/-- Partial row sum of row `i` of `M` through column `j`, i.e., `∑ l ≤ j, M i l`. -/
def partialRowSum {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) : ℤ :=
  ∑ l ∈ Finset.Iic j, M i l

theorem partialRowSum_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    partialRowSum M i j = ∑ l ∈ Finset.Iic j, M i l := rfl

theorem partialRowSum_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) {j : Fin m}
    (hj : j.val = 0) : partialRowSum M i j = M i j := by
  have hset : Finset.Iic j = {j} := by
    ext l; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [partialRowSum, hset, Finset.sum_singleton]

@[simp]
theorem partialRowSum_zero_eq {n m : ℕ} [NeZero m] (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) :
    partialRowSum M i 0 = M i 0 := partialRowSum_zero M i rfl

theorem partialRowSum_step {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) {j : Fin m}
    (hj : j.val + 1 < m) :
    partialRowSum M i ⟨j.val + 1, hj⟩ = partialRowSum M i j + M i ⟨j.val + 1, hj⟩ := by
  have hset : Finset.Iic (⟨j.val + 1, hj⟩ : Fin m) = insert ⟨j.val + 1, hj⟩ (Finset.Iic j) := by
    ext l; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  have hnot : (⟨j.val + 1, hj⟩ : Fin m) ∉ Finset.Iic j := by simp [Finset.mem_Iic, Fin.le_def]
  rw [partialRowSum, hset, Finset.sum_insert hnot, add_comm, partialRowSum]

theorem partialRowSum_last {n m : ℕ} [NeZero m] (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) :
    partialRowSum M i ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ = ∑ l, M i l := by
  have hset : Finset.Iic (⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ : Fin m) =
      Finset.univ := by
    ext l; simp only [Finset.mem_Iic, Finset.mem_univ, Fin.le_def, iff_true]; omega
  rw [partialRowSum, hset]

theorem partialRowSum_fin_last {n m : ℕ} (M : Matrix (Fin n) (Fin (m + 1)) ℤ) (i : Fin n) :
    partialRowSum M i (Fin.last m) = ∑ l, M i l := by
  have hset : Finset.Iic (Fin.last m) = Finset.univ := by
    ext l; simp [Fin.le_last]
  rw [partialRowSum, hset]

theorem partialRowSum_mono {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsBinaryMatrix M)
    (i : Fin n) {j₁ j₂ : Fin m} (h : j₁ ≤ j₂) :
    partialRowSum M i j₁ ≤ partialRowSum M i j₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr h) fun l _ _ ↦ hM.nonneg i l

theorem partialRowSum_nonneg {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsBinaryMatrix M)
    (i : Fin n) (j : Fin m) : 0 ≤ partialRowSum M i j :=
  Finset.sum_nonneg fun l _ ↦ hM.nonneg i l

theorem partialRowSum_le_succ {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsBinaryMatrix M)
    (i : Fin n) (j : Fin m) : partialRowSum M i j ≤ (j.val : ℤ) + 1 := by
  have hle : partialRowSum M i j ≤ ∑ _l ∈ Finset.Iic j, (1 : ℤ) :=
    Finset.sum_le_sum fun l _ ↦ hM.le_one i l
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hle
  exact hle

theorem partialRowSum_le_k {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsRowKUniform k M)
    (i : Fin n) (j : Fin m) : partialRowSum M i j ≤ (k : ℤ) := by
  have hle : partialRowSum M i j ≤ ∑ l : Fin m, M i l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ hM.1.nonneg i l
  rwa [hM.2 i] at hle

theorem partialRowSum_ge_rowSum_sub {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) (i : Fin n) (j : Fin m) :
    (∑ l, M i l) - ((m : ℤ) - ((j.val : ℤ) + 1)) ≤ partialRowSum M i j := by
  have hsplit : ∑ l : Fin m, M i l =
      partialRowSum M i j + ∑ l ∈ (Finset.Iic j)ᶜ, M i l := by
    rw [partialRowSum, Finset.sum_add_sum_compl]
  have hcomp : ∑ l ∈ (Finset.Iic j)ᶜ, M i l ≤ ∑ _l ∈ (Finset.Iic j)ᶜ, (1 : ℤ) :=
    Finset.sum_le_sum fun l _ ↦ hM.le_one i l
  rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, Fin.card_Iic,
    nsmul_eq_mul, mul_one, Nat.cast_sub j.isLt] at hcomp
  push_cast at hcomp
  linarith

/-- Number of maximal contiguous `1`-runs (bicycle rides) in row `i` of `M`. -/
def rowRides {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ :=
  (if h : 0 < n then (if M i ⟨0, h⟩ = 1 then 1 else 0) else 0) +
    ((Finset.univ : Finset (Fin n)).filter fun j ↦
      if hj : j.val + 1 < n then M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 else False).card

theorem rowRides_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    rowRides M i =
      (if h : 0 < n then (if M i ⟨0, h⟩ = 1 then 1 else 0) else 0) +
        ((Finset.univ : Finset (Fin n)).filter fun j ↦
          if hj : j.val + 1 < n then M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 else False).card :=
  rfl

theorem rowRides_eq_filter_exists {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n)
    [DecidablePred fun j : Fin n ↦
      ∃ hj : j.val + 1 < n, M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1] :
    rowRides M i =
      (if h : 0 < n then (if M i ⟨0, h⟩ = 1 then 1 else 0) else 0) +
        ((Finset.univ : Finset (Fin n)).filter fun j ↦
          ∃ hj : j.val + 1 < n, M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1).card := by
  rw [rowRides_def]
  congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hj
  · exact ⟨fun h ↦ ⟨hj, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ hj h⟩

theorem rowRides_eq_card_starts {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    rowRides M i =
      ((Finset.univ : Finset (Fin n)).filter fun j ↦
        M i j = 1 ∧ if _h0 : 0 < j.val then
          M i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = 0
        else True).card := by
  rw [rowRides_def]
  set S₀ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j ↦
    M i j = 1 ∧ if _h0 : 0 < j.val then
      M i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = 0 else True
  set S₁ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j ↦
    if hj : j.val + 1 < n then M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 else False
  have hsplit : S₀ = (S₀.filter fun j ↦ j.val = 0) ∪ (S₀.filter fun j ↦ 0 < j.val) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ (Nat.eq_zero_or_pos j.val).elim (fun hz ↦ Or.inl ⟨h, hz⟩)
        (fun hp ↦ Or.inr ⟨h, hp⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (S₀.filter fun j ↦ j.val = 0) (S₀.filter fun j ↦ 0 < j.val) := by
    rw [Finset.disjoint_left]; intro j h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hn : 0 < n
    · by_cases h0 : M i ⟨0, hn⟩ = 1
      · simp only [hn, ↓reduceDIte, h0, ↓reduceIte]
        have hsing : (S₀.filter fun j ↦ j.val = 0) = {⟨0, hn⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            S₀, Fin.ext_iff]
          refine ⟨fun h ↦ h.2, fun hj0 ↦ ⟨⟨?_, ?_⟩, hj0⟩⟩
          · rw [show j = ⟨0, hn⟩ from Fin.ext hj0]; exact h0
          · simp [hj0]
        rw [hsing, Finset.card_singleton]
      · simp only [hn, ↓reduceDIte, h0, ↓reduceIte]
        have hemp : (S₀.filter fun j ↦ j.val = 0) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, S₀]
          intro ⟨hm, _⟩ hj0; rw [show j = ⟨0, hn⟩ from Fin.ext hj0] at hm; exact h0 hm
        rw [hemp, Finset.card_empty]
    · simp only [hn, ↓reduceDIte]
      have hemp : (S₀.filter fun j ↦ j.val = 0) = ∅ := by
        ext j; exact (hn (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)).elim
      rw [hemp, Finset.card_empty]
  · refine Finset.card_bij (fun j hj ↦ ⟨j.val + 1, by
      simp only [Finset.mem_filter, S₁] at hj
      by_cases hlt : j.val + 1 < n
      · exact hlt
      · exfalso
        have hj' := hj.2
        simp only [hlt, ↓reduceDIte] at hj'⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₀] at hj ⊢
      by_cases hlt : j.val + 1 < n
      · simp only [hlt, ↓reduceDIte] at hj
        refine ⟨⟨hj.2, ?_⟩, Nat.succ_pos j.val⟩
        simp only [Nat.succ_pos, ↓reduceDIte]
        have hsub : (⟨(j.val + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.lt_of_le_of_lt (Nat.le_refl _) hlt)⟩ : Fin n) = j := by
          ext; simp only [Nat.add_sub_cancel]
        rw [hsub]; exact hj.1
      · simp only [hlt, ↓reduceDIte] at hj
    · intro j₁ _ j₂ _ h; ext; simpa [Fin.ext_iff] using h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀] at hj
      have hpos : 0 < j.val := hj.2
      simp only [hpos, ↓reduceDIte] at hj
      refine ⟨⟨j.val - 1, by omega⟩, ?_, by ext; simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
      have hlt' : (j.val - 1) + 1 < n := by omega
      simp only [hlt', ↓reduceDIte]
      have hj' : (⟨(j.val - 1) + 1, hlt'⟩ : Fin n) = j := by ext; simp; omega
      rw [hj']
      exact ⟨hj.1.2, hj.1.1⟩

theorem rowRides_le_rowSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M)
    (i : Fin n) : (rowRides M i : ℤ) ≤ ∑ j, M i j := by
  rw [rowRides_eq_card_starts, sum_row_eq_card_filter hM]
  exact Int.ofNat_le.mpr (Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1)

theorem rowRides_le_n {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : rowRides M i ≤ n := by
  rw [rowRides_eq_card_starts]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Total number of bicycle rides across all `n` travellers. -/
def totalRides {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  ∑ i : Fin n, rowRides M i

theorem totalRides_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    totalRides M = ∑ i : Fin n, rowRides M i := rfl

/-! ### Continuous-time kinematic executions and makespan lower bound -/

/-- A physical continuous-time execution of a scheme `S : Scheme n` with walking speed `vw`,
cycling speed `vc`, and `k` bicycles (`Fin k`).

`arr i p` is the arrival time of traveller `i` at staging post `p : Fin (n + 1)`, `dep i j` is
the departure time of traveller `i` on stage `j : Fin n`, and `bike i j h` is the bicycle
ridden by `i` on stage `j` when `S i j = true`. -/
structure SchemeExecution {n : ℕ} (vw vc : ℝ) (k : ℕ) (S : Scheme n) where
  /-- Arrival time of traveller `i` at staging post `p : Fin (n + 1)`. -/
  arr : Fin n → Fin (n + 1) → ℝ
  /-- Departure time of traveller `i` on stage `j : Fin n`. -/
  dep : Fin n → Fin n → ℝ
  /-- Bicycle ridden by traveller `i` on stage `j` when `S i j = true`. -/
  bike : ∀ (i j : Fin n), S i j = true → Fin k
  /-- Every traveller starts at staging post `0` at time `0`. -/
  arr_zero : ∀ i, arr i 0 = 0
  /-- No traveller departs stage `j` before arriving at staging post `j.castSucc`. -/
  arr_le_dep : ∀ i (j : Fin n), arr i j.castSucc ≤ dep i j
  /-- Arrival time at `j.succ` equals departure time on stage `j` plus stage travel time. -/
  arr_succ : ∀ i (j : Fin n),
    arr i j.succ = dep i j + if S i j then 1 / vc else 1 / vw
  /-- On each stage `j`, distinct cyclists ride distinct bicycles. -/
  bike_inj : ∀ (j i₁ i₂ : Fin n) (h₁ : S i₁ j = true) (h₂ : S i₂ j = true),
    bike i₁ j h₁ = bike i₂ j h₂ → i₁ = i₂
  /-- Every cyclist on stage `j + 1` receives their bicycle from a cyclist on stage `j` who
  arrives no later than the new rider departs. -/
  bike_handover : ∀ (j : Fin n) (hj : j.val + 1 < n) (i' : Fin n)
    (h' : S i' ⟨j.val + 1, hj⟩ = true),
    ∃ (i : Fin n) (h : S i j = true),
      bike i j h = bike i' ⟨j.val + 1, hj⟩ h' ∧
      arr i j.succ ≤ dep i' ⟨j.val + 1, hj⟩

/-- Theoretical minimum completion time for the `(n, k)` problem with speeds `vw` and `vc`. -/
noncomputable def optimalTime (n k : ℕ) (vw vc : ℝ) : ℝ :=
  (k : ℝ) / vc + ((n : ℝ) - (k : ℝ)) / vw

theorem optimalTime_def (n k : ℕ) (vw vc : ℝ) :
    optimalTime n k vw vc = (k : ℝ) / vc + ((n : ℝ) - (k : ℝ)) / vw := rfl

/-- Group completion time (makespan) of a physical execution for `n ≥ 1`. -/
noncomputable def makespan {n : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last n))

theorem makespan_def {n : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) :
    makespan exec =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last n)) := rfl

theorem arr_last_le_makespan {n : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) (i : Fin n) :
    exec.arr i (Fin.last n) ≤ makespan exec :=
  Finset.le_sup' (fun x ↦ exec.arr x (Fin.last n)) (Finset.mem_univ i)

theorem SchemeExecution.arr_last_eq_sum_gaps {n : ℕ} {vw vc : ℝ} {k : ℕ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) (i : Fin n) :
    exec.arr i (Fin.last n) =
      (∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
        ∑ j : Fin n, (if S i j then (1 : ℝ) / vc else 1 / vw) := by
  suffices h : ∀ (p : ℕ) (hp : p ≤ n),
      exec.arr i ⟨p, Nat.lt_succ_of_le hp⟩ =
        ∑ j : Fin n with j.val < p,
          ((exec.dep i j - exec.arr i j.castSucc) +
            if S i j then (1 : ℝ) / vc else 1 / vw) by
    have hlast := h n le_rfl
    have hfilter : (Finset.univ.filter fun j : Fin n ↦ j.val < n) = Finset.univ := by
      ext j; simp
    rw [hfilter, Finset.sum_add_distrib] at hlast
    rw [show Fin.last n = ⟨n, Nat.lt_succ_of_le le_rfl⟩ from rfl]
    exact hlast
  intro p hp
  induction p with
  | zero => simp [exec.arr_zero i]
  | succ p ih =>
    have hp0 : p ≤ n := Nat.le_of_succ_le hp
    let jp : Fin n := ⟨p, hp⟩
    have hstep : (Finset.univ.filter fun j : Fin n ↦ j.val < p + 1) =
        insert jp (Finset.univ.filter fun j : Fin n ↦ j.val < p) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jp]; omega
    have hnot : jp ∉ Finset.univ.filter fun j : Fin n ↦ j.val < p := by simp [jp]
    have harr : exec.arr i ⟨p + 1, Nat.lt_succ_of_le hp⟩ = exec.arr i jp.succ := rfl
    have hcast : exec.arr i jp.castSucc = exec.arr i ⟨p, Nat.lt_succ_of_le hp0⟩ := rfl
    rw [harr, exec.arr_succ i jp, hstep, Finset.sum_insert hnot, ← ih hp0, ← hcast]
    ring

theorem SchemeExecution.sum_incidenceMatrix_col_le {n : ℕ} {vw vc : ℝ} {k : ℕ}
    {S : Scheme n} (exec : SchemeExecution vw vc k S) (j : Fin n) :
    ∑ i : Fin n, incidenceMatrix S i j ≤ (k : ℤ) := by
  have hinj : Function.Injective (fun x : { i : Fin n // S i j = true } ↦
      exec.bike x.1 j x.2) :=
    fun x₁ x₂ hx ↦ Subtype.ext (exec.bike_inj j x₁.1 x₂.1 x₁.2 x₂.2 hx)
  have hcard : Fintype.card { i : Fin n // S i j = true } ≤ k := by
    simpa using Fintype.card_le_of_injective _ hinj
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ incidenceMatrix S i j = 1).card ≤ k := by
    convert hcard using 1; rw [Fintype.card_subtype]; congr 1; ext i; simp
  rw [sum_col_eq_card_filter (isBinaryMatrix_incidenceMatrix S) j]
  exact Int.ofNat_le.mpr hfilt

private theorem sum_stage_time_eq {n : ℕ} (S : Scheme n) (vw vc : ℝ) (i : Fin n) :
    ∑ j : Fin n, (if S i j then (1 : ℝ) / vc else 1 / vw) =
      ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ) / vc +
        ((n : ℝ) - ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) / vw := by
  have hterm : ∀ j : Fin n, (if S i j then (1 : ℝ) / vc else 1 / vw) =
      ((incidenceMatrix S i j : ℤ) : ℝ) / vc +
        (1 - ((incidenceMatrix S i j : ℤ) : ℝ)) / vw := by
    intro j; cases h : S i j <;> simp [h]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_cast

private theorem makespan_diff_identity {n k : ℕ} [NeZero n] {vw vc : ℝ}
    {S : Scheme n} (exec : SchemeExecution vw vc k S) :
    (n : ℝ) * (makespan exec - optimalTime n k vw vc) =
      (∑ i : Fin n, (makespan exec - exec.arr i (Fin.last n))) +
        (∑ i : Fin n, ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
        (((n * k : ℕ) : ℝ) - ((∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) *
          (1 / vw - 1 / vc) := by
  let T : ℝ := ((∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j : ℤ) : ℝ)
  have hsum_arr : ∑ i : Fin n, exec.arr i (Fin.last n) =
      (∑ i : Fin n, ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
        T / vc + (((n * n : ℕ) : ℝ) - T) / vw := by
    have hrow : ∀ i : Fin n, exec.arr i (Fin.last n) =
        (∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
          ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ) / vc +
          ((n : ℝ) - ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) / vw := by
      intro i; rw [exec.arr_last_eq_sum_gaps i, sum_stage_time_eq S vw vc i, add_assoc]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT : (∑ i : Fin n, ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) = T := by
      have hz : (∑ i : Fin n, ∑ j : Fin n, incidenceMatrix S i j : ℤ) =
          ∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j := Finset.sum_comm
      calc ∑ i : Fin n, ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)
          = ((∑ i : Fin n, ∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ) := by norm_cast
        _ = T := by rw [hz]
    rw [hT]; push_cast; ring
  have hmk : ∑ i : Fin n, (makespan exec - exec.arr i (Fin.last n)) =
      (n : ℝ) * makespan exec - ∑ i : Fin n, exec.arr i (Fin.last n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmk, hsum_arr, optimalTime]
  change (n : ℝ) * (makespan exec - ((k : ℝ) / vc + ((n : ℝ) - (k : ℝ)) / vw)) =
    (n : ℝ) * makespan exec -
      ((∑ i : Fin n, ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
        T / vc + (((n * n : ℕ) : ℝ) - T) / vw) +
      (∑ i : Fin n, ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) +
      (((n * k : ℕ) : ℝ) - T) * (1 / vw - 1 / vc)
  push_cast; ring

private theorem makespan_diff_terms_nonneg {n k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : Scheme n} (exec : SchemeExecution vw vc k S) :
    (0 ≤ ∑ i : Fin n, (makespan exec - exec.arr i (Fin.last n))) ∧
      (0 ≤ ∑ i : Fin n, ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc)) ∧
      (0 ≤ (((n * k : ℕ) : ℝ) -
        ((∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) *
          (1 / vw - 1 / vc)) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (arr_last_le_makespan exec i),
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sub_nonneg.mpr (exec.arr_le_dep i j), ?_⟩
  have hcol : ∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j ≤ (n * k : ℤ) := by
    calc ∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j
        ≤ ∑ _j : Fin n, (k : ℤ) := Finset.sum_le_sum fun j _ ↦ exec.sum_incidenceMatrix_col_le j
      _ = (n * k : ℤ) := by simp
  have h3a : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) -
      ((∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j : ℤ) : ℝ) := by
    have hle : ((∑ j : Fin n, ∑ i : Fin n, incidenceMatrix S i j : ℤ) : ℝ) ≤
        ((n * k : ℕ) : ℝ) := by exact_mod_cast hcol
    linarith
  have h3b : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  exact mul_nonneg h3a h3b.le

/-- **Fundamental Makespan Lower Bound**: no execution of any `n`-scheme with `k` bicycles can
deliver all travellers in time strictly less than `optimalTime n k vw vc`. -/
theorem optimalTime_le_makespan {n k : ℕ} [NeZero n] {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : vw < vc) {S : Scheme n} (exec : SchemeExecution vw vc k S) :
    optimalTime n k vw vc ≤ makespan exec := by
  have hdiff := makespan_diff_identity exec
  obtain ⟨h1, h2, h3⟩ := makespan_diff_terms_nonneg hvw hvc exec
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  nlinarith

/-- A physical execution achieves `optimalTime n k vw vc` iff every traveller arrives at
`Fin.last n` at `optimalTime n k vw vc`. -/
theorem makespan_eq_optimalTime_iff {n k : ℕ} [NeZero n] {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : vw < vc) {S : Scheme n} (exec : SchemeExecution vw vc k S) :
    makespan exec = optimalTime n k vw vc ↔
      ∀ i, exec.arr i (Fin.last n) = optimalTime n k vw vc := by
  constructor
  · intro heq i
    have hdiff := makespan_diff_identity exec
    obtain ⟨h1, h2, h3⟩ := makespan_diff_terms_nonneg hvw hvc exec
    have h0 : (n : ℝ) * (makespan exec - optimalTime n k vw vc) = 0 := by
      rw [heq, sub_self, mul_zero]
    have hsum1 : ∑ x : Fin n, (makespan exec - exec.arr x (Fin.last n)) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sub_nonneg.mpr (arr_last_le_makespan exec x)).mp hsum1 i (Finset.mem_univ i)
    linarith
  · intro hall
    rw [makespan_def]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ le_of_eq (hall i)
    · have i0 : Fin n := ⟨0, NeZero.pos n⟩
      calc optimalTime n k vw vc = exec.arr i0 (Fin.last n) := (hall i0).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last n)) :=
          Finset.le_sup' (fun x ↦ exec.arr x (Fin.last n)) (Finset.mem_univ i0)

/-- Every optimal-time execution has zero stalling at every staging post. -/
theorem dep_eq_arr_of_makespan_eq_optimalTime {n k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : Scheme n} (exec : SchemeExecution vw vc k S)
    (heq : makespan exec = optimalTime n k vw vc) (i j : Fin n) :
    exec.dep i j = exec.arr i j.castSucc := by
  have hdiff := makespan_diff_identity exec
  obtain ⟨h1, h2, h3⟩ := makespan_diff_terms_nonneg hvw hvc exec
  have h0 : (n : ℝ) * (makespan exec - optimalTime n k vw vc) = 0 := by rw [heq, sub_self, mul_zero]
  have hsum2 : ∑ x : Fin n, ∑ l : Fin n, (exec.dep x l - exec.arr x l.castSucc) = 0 := by
    linarith
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr (exec.arr_le_dep x l)).mp
    hsum2 i (Finset.mem_univ i)
  have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    sub_nonneg.mpr (exec.arr_le_dep i l)).mp hrow j (Finset.mem_univ j)
  linarith

/-- Every scheme admitting an optimal-time execution has a `k`-uniform incidence matrix. -/
theorem isKUniform_of_makespan_eq_optimalTime {n k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : Scheme n} (exec : SchemeExecution vw vc k S)
    (heq : makespan exec = optimalTime n k vw vc) :
    IsKUniform k (incidenceMatrix S) := by
  have hall := (makespan_eq_optimalTime_iff hvw hvc exec).mp heq
  have hgap := dep_eq_arr_of_makespan_eq_optimalTime hvw hvc exec heq
  have hdpos : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  refine ⟨isBinaryMatrix_incidenceMatrix S, ?_, ?_⟩
  · intro i
    have hi := hall i
    rw [exec.arr_last_eq_sum_gaps i, sum_stage_time_eq S vw vc i, optimalTime] at hi
    have hzero : ∑ j : Fin n, (exec.dep i j - exec.arr i j.castSucc) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hgap i j, sub_self]
    rw [hzero, zero_add] at hi
    have hmul : (((k : ℤ) : ℝ) - ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) *
        (1 / vw - 1 / vc) = 0 := by
      have hid : ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ) / vc +
          ((n : ℝ) - ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) / vw -
          ((k : ℝ) / vc + ((n : ℝ) - (k : ℝ)) / vw) =
          (((k : ℤ) : ℝ) - ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ)) *
            (1 / vw - 1 / vc) := by
        push_cast; ring
      linarith
    have hdiff : ((∑ j : Fin n, incidenceMatrix S i j : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact absurd h hdpos.ne'
    exact_mod_cast hdiff
  · intro j
    have hsum_rows : ∑ l : Fin n, ∑ i : Fin n, incidenceMatrix S i l = (n * k : ℤ) := by
      have hdiff := makespan_diff_identity exec
      have h1 : ∑ i : Fin n, (makespan exec - exec.arr i (Fin.last n)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, heq, sub_self]
      have h2 : ∑ i : Fin n, ∑ l : Fin n, (exec.dep i l - exec.arr i l.castSucc) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [hgap i l, sub_self]
      rw [h1, h2, zero_add, zero_add, heq, sub_self, mul_zero] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with h | h
      · have heqR : ((∑ l : Fin n, ∑ i : Fin n, incidenceMatrix S i l : ℤ) : ℝ) =
            ((n * k : ℕ) : ℝ) := by linarith
        exact_mod_cast heqR
      · exact absurd h hdpos.ne'
    have hsum_le : ∑ l : Fin n, ((k : ℤ) - ∑ i : Fin n, incidenceMatrix S i l) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_rows]; ring
    have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      sub_nonneg.mpr (exec.sum_incidenceMatrix_col_le l)).mp hsum_le j (Finset.mem_univ j)
    omega

/-- A scheme `S : Scheme n` is `k`-optimal if `k ≤ n` and for every valid pair of speeds
`0 < vw < vc`, there exists an execution delivering every traveller at `optimalTime n k vw vc`. -/
def IsOptimalKScheme {n : ℕ} (k : ℕ) (S : Scheme n) : Prop :=
  k ≤ n ∧ ∀ vw vc : ℝ, 0 < vw → vw < vc →
    ∃ exec : SchemeExecution vw vc k S, ∀ i, exec.arr i (Fin.last n) = optimalTime n k vw vc

theorem isOptimalKScheme_def {n : ℕ} (k : ℕ) (S : Scheme n) :
    IsOptimalKScheme k S ↔ k ≤ n ∧ ∀ vw vc : ℝ, 0 < vw → vw < vc →
      ∃ exec : SchemeExecution vw vc k S, ∀ i, exec.arr i (Fin.last n) = optimalTime n k vw vc :=
  Iff.rfl

/-- A scheme `S` is optimal if it is `k`-optimal for some `k ≤ n`. -/
def IsOptimalScheme {n : ℕ} (S : Scheme n) : Prop :=
  ∃ k ≤ n, IsOptimalKScheme k S

theorem isOptimalScheme_def {n : ℕ} (S : Scheme n) :
    IsOptimalScheme S ↔ ∃ k ≤ n, IsOptimalKScheme k S := Iff.rfl

/-- A binary matrix `M` is `k`-optimal if `schemeOfMatrix M` is `k`-optimal. -/
def IsOptimalKMatrix {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsBinaryMatrix M ∧ IsOptimalKScheme k (schemeOfMatrix M)

theorem isOptimalKMatrix_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalKMatrix k M ↔ IsBinaryMatrix M ∧ IsOptimalKScheme k (schemeOfMatrix M) := Iff.rfl

/-- A binary matrix `M` is optimal if `schemeOfMatrix M` is optimal. -/
def IsOptimalMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsBinaryMatrix M ∧ IsOptimalScheme (schemeOfMatrix M)

theorem isOptimalMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalMatrix M ↔ IsBinaryMatrix M ∧ IsOptimalScheme (schemeOfMatrix M) := Iff.rfl

theorem IsOptimalKScheme.k_le {n k : ℕ} {S : Scheme n} (h : IsOptimalKScheme k S) : k ≤ n := h.1

theorem IsOptimalKScheme.isOptimalScheme {n k : ℕ} {S : Scheme n} (h : IsOptimalKScheme k S) :
    IsOptimalScheme S := ⟨k, h.1, h⟩

theorem IsOptimalKMatrix.isBinaryMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsOptimalKMatrix k M) : IsBinaryMatrix M := h.1

theorem IsOptimalKMatrix.k_le {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsOptimalKMatrix k M) : k ≤ n := h.2.1

theorem IsOptimalKMatrix.isOptimalMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsOptimalKMatrix k M) : IsOptimalMatrix M := ⟨h.1, h.2.isOptimalScheme⟩

@[simp]
theorem isOptimalKMatrix_incidenceMatrix_iff {n k : ℕ} (S : Scheme n) :
    IsOptimalKMatrix k (incidenceMatrix S) ↔ IsOptimalKScheme k S := by
  simp [IsOptimalKMatrix]

@[simp]
theorem isOptimalMatrix_incidenceMatrix_iff {n : ℕ} (S : Scheme n) :
    IsOptimalMatrix (incidenceMatrix S) ↔ IsOptimalScheme S := by
  simp [IsOptimalMatrix]

theorem IsOptimalKScheme.isKUniform {n k : ℕ} {S : Scheme n} (h : IsOptimalKScheme k S) :
    IsKUniform k (incidenceMatrix S) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨isBinaryMatrix_incidenceMatrix S, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨exec, hall⟩ := h.2 1 2 zero_lt_one one_lt_two
    have heq : makespan exec = optimalTime n k 1 2 :=
      (makespan_eq_optimalTime_iff zero_lt_one one_lt_two exec).mpr hall
    exact isKUniform_of_makespan_eq_optimalTime zero_lt_one one_lt_two exec heq

theorem IsOptimalKMatrix.isKUniform {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsOptimalKMatrix k M) : IsKUniform k M := by
  have hu := h.2.isKUniform
  rwa [incidenceMatrix_schemeOfMatrix h.1] at hu

/-! ### Unstalled arrival times and continuous-time traveller positions -/

/-- Arrival time of traveller `i` at staging post `p : Fin (n + 1)` under unstalled execution of
matrix `M` with walking speed `vw` and cycling speed `vc`. -/
noncomputable def unstalledArrival {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (p : Fin (n + 1)) : ℝ :=
  if h : p.val = 0 then 0
  else
    let j : Fin n := ⟨p.val - 1, by have := p.isLt; omega⟩
    (partialRowSum M i j : ℝ) / vc + ((p.val : ℝ) - (partialRowSum M i j : ℝ)) / vw

theorem unstalledArrival_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (p : Fin (n + 1)) :
    unstalledArrival vw vc M i p =
      if h : p.val = 0 then 0
      else
        let j : Fin n := ⟨p.val - 1, by have := p.isLt; omega⟩
        (partialRowSum M i j : ℝ) / vc + ((p.val : ℝ) - (partialRowSum M i j : ℝ)) / vw :=
  rfl

@[simp]
theorem unstalledArrival_zero {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) : unstalledArrival vw vc M i 0 = 0 := by simp [unstalledArrival]

@[simp]
theorem unstalledArrival_succ {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    unstalledArrival vw vc M i j.succ =
      (partialRowSum M i j : ℝ) / vc +
        (((j.val : ℝ) + 1) - (partialRowSum M i j : ℝ)) / vw := by
  have hne : j.succ.val ≠ 0 := by simp
  have hj : (⟨j.succ.val - 1, by have := j.succ.isLt; omega⟩ : Fin n) = j := by ext; simp
  simp only [unstalledArrival, hne, ↓reduceDIte]
  rw [hj]
  simp

theorem unstalledArrival_castSucc_add {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    unstalledArrival vw vc M i j.succ =
      unstalledArrival vw vc M i j.castSucc +
        ((M i j : ℝ) / vc + (1 - (M i j : ℝ)) / vw) := by
  rw [unstalledArrival_succ]
  by_cases hj0 : j.val = 0
  · have hcast : j.castSucc = 0 := by ext; simpa using hj0
    rw [hcast, unstalledArrival_zero, partialRowSum_zero M i hj0, hj0]; simp
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let j₀ : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hj₀_lt : j₀.val + 1 < n := by dsimp [j₀]; have := j.isLt; omega
    have hj_eq : j = ⟨j₀.val + 1, hj₀_lt⟩ := by ext; dsimp [j₀]; omega
    have hcast : j.castSucc = j₀.succ := by ext; simp [j₀]; omega
    rw [hcast, unstalledArrival_succ]
    have hstep' : partialRowSum M i j = partialRowSum M i j₀ + M i j := by
      simpa [← hj_eq] using partialRowSum_step M i (j := j₀) hj₀_lt
    have hval : (j.val : ℝ) = (j₀.val : ℝ) + 1 := by
      have : j.val = j₀.val + 1 := by dsimp [j₀]; omega
      exact_mod_cast this
    rw [hstep', hval]; push_cast; ring

theorem unstalledArrival_succ_eq_add {n : ℕ} (vw vc : ℝ) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsBinaryMatrix M) (i j : Fin n) :
    unstalledArrival vw vc M i j.succ =
      unstalledArrival vw vc M i j.castSucc +
        if M i j = 1 then 1 / vc else 1 / vw := by
  rw [unstalledArrival_castSucc_add]; rcases hM i j with h | h <;> simp [h]

theorem unstalledArrival_last {n k : ℕ} (vw vc : ℝ) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (i : Fin n) :
    unstalledArrival vw vc M i (Fin.last n) = optimalTime n k vw vc := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩
    let jlast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hlast : (Fin.last n : Fin (n + 1)) = jlast.succ := by ext; simp [jlast]; omega
    rw [hlast, unstalledArrival_succ, partialRowSum_last, hM.2 i]
    have hval : ((jlast.val : ℝ) + 1) = (n : ℝ) := by
      have : jlast.val + 1 = n := by dsimp [jlast]; omega
      exact_mod_cast this
    rw [hval, optimalTime]; norm_cast

theorem unstalledArrival_strictMono {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) :
    StrictMono (unstalledArrival vw vc M i) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  rw [unstalledArrival_succ_eq_add vw vc hM i j]
  split_ifs <;> linarith [one_div_pos.mpr hvc, one_div_pos.mpr hvw]

theorem unstalledArrival_mono {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) :
    Monotone (unstalledArrival vw vc M i) := by
  refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
  rw [unstalledArrival_succ_eq_add vw vc hM i j]
  split_ifs <;> linarith [one_div_nonneg.mpr hvc, one_div_nonneg.mpr hvw]

theorem unstalledArrival_nonneg {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) (p : Fin (n + 1)) :
    0 ≤ unstalledArrival vw vc M i p := by
  simpa [unstalledArrival_zero] using unstalledArrival_mono hvw hvc hM i (Fin.zero_le p)

theorem unstalledArrival_succ_le_iff {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    (M : Matrix (Fin n) (Fin n) ℤ) (i i' j : Fin n) :
    unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i' j.succ ↔
      partialRowSum M i' j ≤ partialRowSum M i j := by
  have hd : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  have h1 : unstalledArrival vw vc M i j.succ =
      ((j.val : ℝ) + 1) / vw - (partialRowSum M i j : ℝ) * (1 / vw - 1 / vc) := by
    rw [unstalledArrival_succ]; ring
  have h2 : unstalledArrival vw vc M i' j.succ =
      ((j.val : ℝ) + 1) / vw - (partialRowSum M i' j : ℝ) * (1 / vw - 1 / vc) := by
    rw [unstalledArrival_succ]; ring
  rw [h1, h2]
  constructor <;> intro h
  · have : (partialRowSum M i' j : ℝ) ≤ (partialRowSum M i j : ℝ) := by nlinarith
    exact_mod_cast this
  · have : (partialRowSum M i' j : ℝ) ≤ (partialRowSum M i j : ℝ) := by exact_mod_cast h
    nlinarith

theorem unstalledArrival_succ_lt_iff {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    (M : Matrix (Fin n) (Fin n) ℤ) (i i' j : Fin n) :
    unstalledArrival vw vc M i j.succ < unstalledArrival vw vc M i' j.succ ↔
      partialRowSum M i' j < partialRowSum M i j := by
  rw [lt_iff_not_ge, lt_iff_not_ge, unstalledArrival_succ_le_iff hvw hvc]

theorem unstalledArrival_succ_eq_iff {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    (M : Matrix (Fin n) (Fin n) ℤ) (i i' j : Fin n) :
    unstalledArrival vw vc M i j.succ = unstalledArrival vw vc M i' j.succ ↔
      partialRowSum M i j = partialRowSum M i' j := by
  simp only [le_antisymm_iff, unstalledArrival_succ_le_iff hvw hvc, and_comm]

/-- Continuous-time position of traveller `i` at time `t : ℝ` during unstalled execution of
matrix `M`, clamped to `[0, n]`. -/
noncomputable def travellerPos {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j : Fin n,
    max 0 (min 1 ((if M i j = 1 then vc else vw) * (t - unstalledArrival vw vc M i j.castSucc)))

theorem travellerPos_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) :
    travellerPos vw vc M i t =
      ∑ j : Fin n, max 0
        (min 1 ((if M i j = 1 then vc else vw) * (t - unstalledArrival vw vc M i j.castSucc))) :=
  rfl

theorem travellerPos_nonneg {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) : 0 ≤ travellerPos vw vc M i t :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

theorem travellerPos_le_n {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) : travellerPos vw vc M i t ≤ n := by
  have hle : travellerPos vw vc M i t ≤ ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ max_le zero_le_one (min_le_left _ _)
  simpa using hle

theorem travellerPos_mono {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Monotone (travellerPos vw vc M i) := by
  intro t₁ t₂ ht
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hv : 0 ≤ if M i j = 1 then vc else vw := by split_ifs <;> assumption
  gcongr

private theorem stage_progress_eq_zero {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) {t : ℝ}
    (ht : t ≤ unstalledArrival vw vc M i j.castSucc) :
    max (0 : ℝ) (min 1 ((if M i j = 1 then vc else vw) *
      (t - unstalledArrival vw vc M i j.castSucc))) = 0 := by
  have hv : 0 ≤ if M i j = 1 then vc else vw := by split_ifs <;> assumption
  exact max_eq_left (le_trans (min_le_right _ _)
    (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr ht)))

private theorem stage_progress_eq_one {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i j : Fin n) {t : ℝ}
    (ht : unstalledArrival vw vc M i j.succ ≤ t) :
    max (0 : ℝ) (min 1 ((if M i j = 1 then vc else vw) *
      (t - unstalledArrival vw vc M i j.castSucc))) = 1 := by
  have hv : 0 < if M i j = 1 then vc else vw := by split_ifs <;> assumption
  have hsucc : unstalledArrival vw vc M i j.succ - unstalledArrival vw vc M i j.castSucc =
      if M i j = 1 then 1 / vc else 1 / vw := by
    rw [unstalledArrival_succ_eq_add vw vc hM i j]; ring
  have hid : (if M i j = 1 then vc else vw) *
      (if M i j = 1 then 1 / vc else 1 / vw) = 1 := by split_ifs <;> field_simp
  have hmul := mul_le_mul_of_nonneg_left
    (show (if M i j = 1 then 1 / vc else 1 / vw) ≤ t - unstalledArrival vw vc M i j.castSucc
      by linarith) hv.le
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem card_filter_val_lt (n q : ℕ) (hq : q ≤ n) :
    (Finset.univ.filter fun l : Fin n ↦ l.val < q).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hset : (Finset.univ.filter fun l : Fin n ↦ l.val < q + 1) =
        insert ⟨q, hq⟩ (Finset.univ.filter fun l : Fin n ↦ l.val < q) := by
      ext l; simp [Fin.ext_iff]; omega
    rw [hset, Finset.card_insert_of_notMem (by simp), ih (Nat.le_of_succ_le hq)]

theorem travellerPos_of_nonpos {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) {t : ℝ}
    (ht : t ≤ 0) : travellerPos vw vc M i t = 0 :=
  Finset.sum_eq_zero fun j _ ↦ stage_progress_eq_zero hvw hvc M i j
    (le_trans ht (unstalledArrival_nonneg hvw hvc hM i j.castSucc))

theorem travellerPos_of_last_le {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) {t : ℝ}
    (ht : unstalledArrival vw vc M i (Fin.last n) ≤ t) : travellerPos vw vc M i t = n := by
  have hsum : travellerPos vw vc M i t = ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ stage_progress_eq_one hvw hvc hM i j
      (le_trans (unstalledArrival_mono hvw.le hvc.le hM i (Fin.le_last j.succ)) ht)
  simpa using hsum

theorem travellerPos_unstalledArrival {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) (p : Fin (n + 1)) :
    travellerPos vw vc M i (unstalledArrival vw vc M i p) = p.val := by
  have hmono := unstalledArrival_mono hvw.le hvc.le hM i
  have hterm : ∀ j : Fin n, max (0 : ℝ) (min 1 ((if M i j = 1 then vc else vw) *
      (unstalledArrival vw vc M i p - unstalledArrival vw vc M i j.castSucc))) =
      if j.val < p.val then 1 else 0 := by
    intro j; by_cases hlt : j.val < p.val
    · simp only [hlt, ↓reduceIte]
      exact stage_progress_eq_one hvw hvc hM i j (hmono (show j.succ ≤ p by exact hlt))
    · simp only [hlt, ↓reduceIte]
      exact stage_progress_eq_zero hvw.le hvc.le M i j
        (hmono (show p ≤ j.castSucc by simp [Fin.le_def]; omega))
  simp_rw [travellerPos, hterm, Finset.sum_boole]
  have hcard := card_filter_val_lt n p.val (Fin.is_le p)
  exact_mod_cast hcard

theorem travellerPos_eq_of_mem_Icc {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i j : Fin n) {t : ℝ}
    (ht₁ : unstalledArrival vw vc M i j.castSucc ≤ t)
    (ht₂ : t ≤ unstalledArrival vw vc M i j.succ) :
    travellerPos vw vc M i t =
      (j.val : ℝ) + (if M i j = 1 then vc else vw) *
        (t - unstalledArrival vw vc M i j.castSucc) := by
  have hmono := unstalledArrival_mono hvw.le hvc.le hM i
  rw [travellerPos, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj_term : max (0 : ℝ) (min 1 ((if M i j = 1 then vc else vw) *
      (t - unstalledArrival vw vc M i j.castSucc))) =
      (if M i j = 1 then vc else vw) * (t - unstalledArrival vw vc M i j.castSucc) := by
    have hv : 0 < if M i j = 1 then vc else vw := by split_ifs <;> assumption
    have h0 : 0 ≤ (if M i j = 1 then vc else vw) *
        (t - unstalledArrival vw vc M i j.castSucc) := mul_nonneg hv.le (sub_nonneg.mpr ht₁)
    have hsucc : unstalledArrival vw vc M i j.succ - unstalledArrival vw vc M i j.castSucc =
        if M i j = 1 then 1 / vc else 1 / vw := by
      rw [unstalledArrival_succ_eq_add vw vc hM i j]; ring
    have hid : (if M i j = 1 then vc else vw) *
        (if M i j = 1 then 1 / vc else 1 / vw) = 1 := by split_ifs <;> field_simp
    have hmul := mul_le_mul_of_nonneg_left
      (show t - unstalledArrival vw vc M i j.castSucc ≤ if M i j = 1 then 1 / vc else 1 / vw
        by linarith) hv.le
    rw [min_eq_right (by linarith), max_eq_right h0]
  have hrest : ∑ l ∈ Finset.univ.erase j, max (0 : ℝ) (min 1 ((if M i l = 1 then vc else vw) *
      (t - unstalledArrival vw vc M i l.castSucc))) = (j.val : ℝ) := by
    have hcongr : ∀ l ∈ Finset.univ.erase j,
        max (0 : ℝ) (min 1 ((if M i l = 1 then vc else vw) *
          (t - unstalledArrival vw vc M i l.castSucc))) =
          if l.val < j.val then (1 : ℝ) else 0 := by
      intro l hl
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hl)) with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        exact stage_progress_eq_one hvw hvc hM i l
          (le_trans (hmono (show l.succ ≤ j.castSucc by exact hlt)) ht₁)
      · simp only [not_lt_of_gt hgt, ↓reduceIte]
        exact stage_progress_eq_zero hvw.le hvc.le M i l
          (le_trans ht₂ (hmono (show j.succ ≤ l.castSucc by exact hgt)))
    rw [Finset.sum_congr rfl hcongr]
    have hfilt : (Finset.univ.erase j).filter (fun l : Fin n ↦ l.val < j.val) =
        Finset.univ.filter (fun l : Fin n ↦ l.val < j.val) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; exact Nat.lt_irrefl l.val h, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilt,
      card_filter_val_lt n j.val j.isLt.le, nsmul_eq_mul, mul_one]
  rw [hj_term, hrest, add_comm]

theorem travellerPos_strictMonoOn {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i : Fin n) :
    StrictMonoOn (travellerPos vw vc M i)
      (Set.Icc 0 (unstalledArrival vw vc M i (Fin.last n))) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hne :
      (Finset.univ.filter fun j : Fin n ↦ t₁ < unstalledArrival vw vc M i j.succ).Nonempty := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp at ht₁ ht₂; linarith
    · refine ⟨⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ : Fin n).succ =
          Fin.last n := by ext; simp; omega
      rw [hlast]; exact lt_of_lt_of_le hlt ht₂.2
  let j := (Finset.univ.filter fun j : Fin n ↦ t₁ < unstalledArrival vw vc M i j.succ).min' hne
  have hj2 : t₁ < unstalledArrival vw vc M i j.succ :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hj1 : unstalledArrival vw vc M i j.castSucc ≤ t₁ := by
    by_cases hj0 : j.val = 0
    · have hcast : j.castSucc = 0 := by ext; simpa using hj0
      rw [hcast, unstalledArrival_zero]; exact ht₁.1
    · let j₀ : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hj₀_not : j₀ ∉ Finset.univ.filter fun l : Fin n ↦
          t₁ < unstalledArrival vw vc M i l.succ := fun hm ↦
        not_le_of_gt (show j₀ < j by simp [Fin.lt_def, j₀]; omega) (Finset.min'_le _ _ hm)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀_not
      rwa [show j.castSucc = j₀.succ by ext; simp [j₀]; omega]
  let tmid := min t₂ (unstalledArrival vw vc M i j.succ)
  have h1 := travellerPos_eq_of_mem_Icc hvw hvc hM i j hj1 hj2.le
  have hm := travellerPos_eq_of_mem_Icc hvw hvc hM i j
    (le_trans hj1 (lt_min hlt hj2).le) (min_le_right _ _)
  have hv : 0 < if M i j = 1 then vc else vw := by split_ifs <;> assumption
  have hltm : travellerPos vw vc M i t₁ < travellerPos vw vc M i tmid := by
    rw [h1, hm]
    have := mul_lt_mul_of_pos_left (show t₁ - unstalledArrival vw vc M i j.castSucc <
      tmid - unstalledArrival vw vc M i j.castSucc by linarith [lt_min hlt hj2]) hv
    linarith
  exact lt_of_lt_of_le hltm (travellerPos_mono hvw.le hvc.le M i (min_le_left _ _))

theorem travellerPos_mem_Ioo_iff {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i j : Fin n) (t : ℝ) :
    travellerPos vw vc M i t ∈ Set.Ioo (j.val : ℝ) (j.val + 1 : ℝ) ↔
      t ∈ Set.Ioo (unstalledArrival vw vc M i j.castSucc) (unstalledArrival vw vc M i j.succ) := by
  have hmono := unstalledArrival_mono hvw.le hvc.le hM i
  have hpos := travellerPos_mono hvw.le hvc.le M i
  have hstrict := travellerPos_strictMonoOn hvw hvc hM i
  have hcast : unstalledArrival vw vc M i j.castSucc ∈
      Set.Icc 0 (unstalledArrival vw vc M i (Fin.last n)) :=
    ⟨unstalledArrival_nonneg hvw.le hvc.le hM i j.castSucc, hmono (Fin.le_last _)⟩
  have hsucc : unstalledArrival vw vc M i j.succ ∈
      Set.Icc 0 (unstalledArrival vw vc M i (Fin.last n)) :=
    ⟨unstalledArrival_nonneg hvw.le hvc.le hM i j.succ, hmono (Fin.le_last _)⟩
  constructor
  · rintro ⟨hgt, hlt⟩
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
    · have hle' := hpos (not_lt.mp hle)
      rw [travellerPos_unstalledArrival hvw hvc hM i j.castSucc, Fin.val_castSucc] at hle'
      linarith
    · have hle' := hpos (not_lt.mp hle)
      rw [travellerPos_unstalledArrival hvw hvc hM i j.succ, Fin.val_succ,
        Nat.cast_add, Nat.cast_one] at hle'
      linarith
  · rintro ⟨hgt, hlt⟩
    have ht_icc : t ∈ Set.Icc 0 (unstalledArrival vw vc M i (Fin.last n)) :=
      ⟨le_trans hcast.1 hgt.le, le_trans hlt.le hsucc.2⟩
    have hgt' := hstrict hcast ht_icc hgt
    have hlt' := hstrict ht_icc hsucc hlt
    rw [travellerPos_unstalledArrival hvw hvc hM i j.castSucc, Fin.val_castSucc] at hgt'
    rw [travellerPos_unstalledArrival hvw hvc hM i j.succ, Fin.val_succ,
      Nat.cast_add, Nat.cast_one] at hlt'
    exact ⟨hgt', hlt'⟩


end Papers.arxiv_2104_08905
