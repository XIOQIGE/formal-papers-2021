module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2104_08905.CyclicScheme

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular Travel Schemes and Block-Tiled Optimal Solutions

This module formalizes Section 6 (`Theorem 6.4`) of *The Biker-Hiker Problem*
(`arXiv:2104.08905`), generalizing the `(n, k)` Biker-Hiker problem from `n` unit stages to `m`
equal stages represented by `n × m` binary matrices:

1. **Rectangular schemes and `(l, k)`-uniformity**: `RectScheme n m`, incidence matrices
   `rectIncidenceMatrix`, decoding `rectSchemeOfMatrix`, round-trip equivalence
   `rectSchemeEquivBinaryMatrix`, and `(l, k)`-uniformity `IsLKUniform` combining row
   `l`-uniformity and column `k`-uniformity.
2. **Physical executions and makespan lower bound**: `RectSchemeExecution vw vc k S`,
   theoretical minimum completion time `rectOptimalTime`, group completion time `rectMakespan`,
   lower bound `rectOptimalTime_le_rectMakespan`, equality characterization
   `rectMakespan_eq_rectOptimalTime_iff`, zero-stalling and `(l, k)`-uniformity consequences,
   and optimal rectangular scheme/matrix predicates `IsOptimalRectKScheme` and
   `IsOptimalRectKMatrix`.
3. **Block-tiling construction**: `tileRectMatrix` assembling a `d × r` grid of `n' × n'`
   matrices into a `(d * n') × (r * n')` matrix, preserving binary entries and uniformity
   (`tileRectMatrix_isRowKUniform`, `tileRectMatrix_isColKUniform`), and preserving optimality
   (`tileRectMatrix_isOptimalRectKMatrix`) by splicing `r` sequential `(n', k')`-optimal
   executions across `d` disjoint traveller blocks with disjoint `k'`-bicycle pools.
4. **Stage-count characterization**: for `0 < n` and `k ≤ n`, with `d = gcd n k`, `n' = n / d`,
   and `k' = k / d`, an optimal `n × m` scheme exists for `(n, k)` if and only if `m = r * n'`
   for some `r ≥ 1`, in which case each traveller cycles `r * k'` stages
   (`isOptimalRectKScheme_stage_count`, `exists_optimalRectKScheme_iff`).

## Main declarations

- `RectScheme`, `rectIncidenceMatrix`, `rectSchemeOfMatrix`, `rectSchemeEquivBinaryMatrix`,
  `IsLKUniform`
- `RectSchemeExecution`, `rectOptimalTime`, `rectMakespan`, `rectOptimalTime_le_rectMakespan`,
  `rectMakespan_eq_rectOptimalTime_iff`, `eq_of_rectMakespan_eq_rectOptimalTime`
- `IsOptimalRectKScheme`, `IsOptimalRectKMatrix`
- `tileRectMatrix`, `tileRectMatrix_isRowKUniform`, `tileRectMatrix_isColKUniform`,
  `tileRectMatrix_isOptimalRectKMatrix`
- `isOptimalRectKScheme_stage_count`, `exists_optimalRectKScheme_iff`,
  `exists_optimalRectKMatrix_iff`

## Source correspondence

- `main.tex`:
  - Section 6 rectangular `(n, m)` schemes & `(l, k)`-uniformity -> `RectScheme`,
    `rectIncidenceMatrix`, `rectSchemeOfMatrix`, `IsLKUniform`, `RectSchemeExecution`,
    `rectOptimalTime`, `rectMakespan`, `IsOptimalRectKScheme`, `IsOptimalRectKMatrix`
  - Theorem 6.4 -> `tileRectMatrix`, `tileRectMatrix_isRowKUniform`,
    `tileRectMatrix_isColKUniform`, `tileRectMatrix_isOptimalRectKMatrix`,
    `isOptimalRectKScheme_stage_count`, `exists_optimalRectKScheme_iff`
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Rectangular schemes, incidence matrices, and (l, k)-uniformity -/

/-- A rectangular `(n, m)`-scheme assigns each traveller `i : Fin n` and stage `j : Fin m` to
either walking (`false`) or cycling (`true`). -/
abbrev RectScheme (n m : ℕ) : Type := Fin n → Fin m → Bool

/-- The `0`/`1` incidence matrix of a rectangular scheme `S : RectScheme n m`. -/
def rectIncidenceMatrix {n m : ℕ} (S : RectScheme n m) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if S i j then 1 else 0

/-- Definitional unfolding of `rectIncidenceMatrix`. -/
theorem rectIncidenceMatrix_def {n m : ℕ} (S : RectScheme n m) :
    rectIncidenceMatrix S = Matrix.of fun i j ↦ if S i j then 1 else 0 := rfl

/-- Entrywise evaluation of `rectIncidenceMatrix`. -/
@[simp]
theorem rectIncidenceMatrix_apply {n m : ℕ} (S : RectScheme n m) (i : Fin n) (j : Fin m) :
    rectIncidenceMatrix S i j = if S i j then 1 else 0 := rfl

/-- The incidence matrix of any rectangular scheme is binary. -/
@[simp]
theorem isBinaryMatrix_rectIncidenceMatrix {n m : ℕ} (S : RectScheme n m) :
    IsBinaryMatrix (rectIncidenceMatrix S) := fun i j ↦ by
  cases h : S i j <;> simp [h]

/-- Entry `(i, j)` of `rectIncidenceMatrix S` equals `1` iff `S i j = true`. -/
theorem rectIncidenceMatrix_eq_one_iff {n m : ℕ} (S : RectScheme n m) (i : Fin n) (j : Fin m) :
    rectIncidenceMatrix S i j = 1 ↔ S i j = true := by
  cases h : S i j <;> simp [h]

/-- Entry `(i, j)` of `rectIncidenceMatrix S` equals `0` iff `S i j = false`. -/
theorem rectIncidenceMatrix_eq_zero_iff {n m : ℕ} (S : RectScheme n m) (i : Fin n) (j : Fin m) :
    rectIncidenceMatrix S i j = 0 ↔ S i j = false := by
  cases h : S i j <;> simp [h]

/-- The rectangular scheme encoded by an `n × m` matrix, cycling on stage `j` whenever
`M i j = 1`. -/
def rectSchemeOfMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) : RectScheme n m :=
  fun i j ↦ decide (M i j = 1)

/-- Definitional unfolding of `rectSchemeOfMatrix`. -/
theorem rectSchemeOfMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    rectSchemeOfMatrix M = fun i j ↦ decide (M i j = 1) := rfl

/-- Entrywise evaluation of `rectSchemeOfMatrix`. -/
@[simp]
theorem rectSchemeOfMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) : rectSchemeOfMatrix M i j = decide (M i j = 1) := rfl

/-- Round-trip identity decoding `rectIncidenceMatrix S`. -/
@[simp]
theorem rectSchemeOfMatrix_rectIncidenceMatrix {n m : ℕ} (S : RectScheme n m) :
    rectSchemeOfMatrix (rectIncidenceMatrix S) = S := by
  ext i j; cases h : S i j <;> simp [h]

/-- Round-trip identity encoding `rectSchemeOfMatrix M` for a binary matrix `M`. -/
theorem rectIncidenceMatrix_rectSchemeOfMatrix {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) : rectIncidenceMatrix (rectSchemeOfMatrix M) = M := by
  ext i j; rcases hM i j with h | h <;> simp [h]

/-- Injectivity of `rectIncidenceMatrix`. -/
theorem rectIncidenceMatrix_injective {n m : ℕ} :
    Function.Injective (@rectIncidenceMatrix n m) :=
  fun _ _ h ↦ by simpa using congrArg rectSchemeOfMatrix h

/-- Equivalence between rectangular `(n, m)`-schemes and `n × m` binary matrices over `ℤ`. -/
def rectSchemeEquivBinaryMatrix (n m : ℕ) :
    RectScheme n m ≃ { M : Matrix (Fin n) (Fin m) ℤ // IsBinaryMatrix M } where
  toFun S := ⟨rectIncidenceMatrix S, isBinaryMatrix_rectIncidenceMatrix S⟩
  invFun M := rectSchemeOfMatrix M.1
  left_inv S := rectSchemeOfMatrix_rectIncidenceMatrix S
  right_inv M := Subtype.ext (rectIncidenceMatrix_rectSchemeOfMatrix M.2)

/-- Coercion of `rectSchemeEquivBinaryMatrix n m S` to a matrix is `rectIncidenceMatrix S`. -/
@[simp]
theorem rectSchemeEquivBinaryMatrix_apply_coe {n m : ℕ} (S : RectScheme n m) :
    (rectSchemeEquivBinaryMatrix n m S : Matrix (Fin n) (Fin m) ℤ) =
      rectIncidenceMatrix S := rfl

/-- Inverse application of `rectSchemeEquivBinaryMatrix` yields `rectSchemeOfMatrix`. -/
@[simp]
theorem rectSchemeEquivBinaryMatrix_symm_apply {n m : ℕ}
    (M : { M : Matrix (Fin n) (Fin m) ℤ // IsBinaryMatrix M }) :
    (rectSchemeEquivBinaryMatrix n m).symm M = rectSchemeOfMatrix M.1 := rfl

/-- An `n × m` binary matrix is `(l, k)`-uniform if every row sums to `l` and every column sums
to `k`. -/
def IsLKUniform {n m : ℕ} (l k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  IsBinaryMatrix M ∧ (∀ i, ∑ j, M i j = (l : ℤ)) ∧ (∀ j, ∑ i, M i j = (k : ℤ))

/-- Definitional unfolding of `IsLKUniform`. -/
theorem isLKUniform_def {n m : ℕ} (l k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) :
    IsLKUniform l k M ↔
      IsBinaryMatrix M ∧ (∀ i, ∑ j, M i j = (l : ℤ)) ∧ (∀ j, ∑ i, M i j = (k : ℤ)) :=
  Iff.rfl

/-- `(l, k)`-uniformity is equivalent to simultaneous row `l`-uniformity and column
`k`-uniformity. -/
theorem isLKUniform_iff_row_col {n m : ℕ} (l k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) :
    IsLKUniform l k M ↔ IsRowKUniform l M ∧ IsColKUniform k M :=
  ⟨fun ⟨hM, hr, hc⟩ ↦ ⟨⟨hM, hr⟩, ⟨hM, hc⟩⟩, fun ⟨⟨hM, hr⟩, ⟨_, hc⟩⟩ ↦ ⟨hM, hr, hc⟩⟩

/-! ### Physical rectangular executions and makespan lower bound -/

/-- A physical continuous-time execution of a rectangular `(n, m)`-scheme `S : RectScheme n m`
with walking speed `vw`, cycling speed `vc`, `k` bicycles (`Fin k`), and `m` equal unit-length
stages. -/
structure RectSchemeExecution {n m : ℕ} (vw vc : ℝ) (k : ℕ) (S : RectScheme n m) where
  /-- Arrival time of traveller `i` at staging post `p : Fin (m + 1)`. -/
  arr : Fin n → Fin (m + 1) → ℝ
  /-- Departure time of traveller `i` on stage `j : Fin m`. -/
  dep : Fin n → Fin m → ℝ
  /-- Bicycle ridden by traveller `i` on stage `j` when `S i j = true`. -/
  bike : ∀ (i : Fin n) (j : Fin m), S i j = true → Fin k
  /-- Every traveller starts at staging post `0` at time `0`. -/
  arr_zero : ∀ i, arr i 0 = 0
  /-- No traveller departs stage `j` before arriving at staging post `j.castSucc`. -/
  arr_le_dep : ∀ i (j : Fin m), arr i j.castSucc ≤ dep i j
  /-- Arrival time at `j.succ` equals departure time on stage `j` plus stage travel time. -/
  arr_succ : ∀ i (j : Fin m),
    arr i j.succ = dep i j + if S i j then 1 / vc else 1 / vw
  /-- On each stage `j`, distinct cyclists ride distinct bicycles. -/
  bike_inj : ∀ (j : Fin m) (i₁ i₂ : Fin n) (h₁ : S i₁ j = true) (h₂ : S i₂ j = true),
    bike i₁ j h₁ = bike i₂ j h₂ → i₁ = i₂
  /-- Every cyclist on stage `j + 1` receives their bicycle from a cyclist on stage `j` who
  arrives no later than the new rider departs. -/
  bike_handover : ∀ (j : Fin m) (hj : j.val + 1 < m) (i' : Fin n)
    (h' : S i' ⟨j.val + 1, hj⟩ = true),
    ∃ (i : Fin n) (h : S i j = true),
      bike i j h = bike i' ⟨j.val + 1, hj⟩ h' ∧
      arr i j.succ ≤ dep i' ⟨j.val + 1, hj⟩

/-- Theoretical minimum completion time for `n` travellers with `k` bicycles across `m` equal
unit-length stages with speeds `vw` and `vc`. -/
noncomputable def rectOptimalTime (n m k : ℕ) (vw vc : ℝ) : ℝ :=
  ((k : ℝ) * (m : ℝ) / (n : ℝ)) / vc + ((m : ℝ) - (k : ℝ) * (m : ℝ) / (n : ℝ)) / vw

/-- Definitional unfolding of `rectOptimalTime`. -/
theorem rectOptimalTime_def (n m k : ℕ) (vw vc : ℝ) :
    rectOptimalTime n m k vw vc =
      ((k : ℝ) * (m : ℝ) / (n : ℝ)) / vc + ((m : ℝ) - (k : ℝ) * (m : ℝ) / (n : ℝ)) / vw := rfl

/-- When `m = n` and `0 < n`, `rectOptimalTime n n k vw vc` agrees with `optimalTime n k vw vc`. -/
theorem rectOptimalTime_self {n k : ℕ} (hn : 0 < n) (vw vc : ℝ) :
    rectOptimalTime n n k vw vc = optimalTime n k vw vc := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rectOptimalTime_def, optimalTime_def]
  field_simp

/-- Group completion time (makespan) of a physical rectangular execution for `n ≥ 1`. -/
noncomputable def rectMakespan {n m : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last m))

/-- Definitional unfolding of `rectMakespan`. -/
theorem rectMakespan_def {n m : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) :
    rectMakespan exec =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last m)) := rfl

/-- Every traveller's final arrival time is bounded above by `rectMakespan exec`. -/
theorem arr_last_le_rectMakespan {n m : ℕ} [NeZero n] {vw vc : ℝ} {k : ℕ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) (i : Fin n) :
    exec.arr i (Fin.last m) ≤ rectMakespan exec :=
  Finset.le_sup' (fun x ↦ exec.arr x (Fin.last m)) (Finset.mem_univ i)

/-- Decomposition of traveller `i`'s arrival time at `Fin.last m` into total stalling plus total
active stage travel time. -/
theorem RectSchemeExecution.arr_last_eq_sum_gaps {n m : ℕ} {vw vc : ℝ} {k : ℕ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) (i : Fin n) :
    exec.arr i (Fin.last m) =
      (∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
        ∑ j : Fin m, (if S i j then (1 : ℝ) / vc else 1 / vw) := by
  suffices h : ∀ (p : ℕ) (hp : p ≤ m),
      exec.arr i ⟨p, Nat.lt_succ_of_le hp⟩ =
        ∑ j : Fin m with j.val < p,
          ((exec.dep i j - exec.arr i j.castSucc) +
            if S i j then (1 : ℝ) / vc else 1 / vw) by
    have hlast := h m le_rfl
    have hfilter : (Finset.univ.filter fun j : Fin m ↦ j.val < m) = Finset.univ := by
      ext j; simp
    rw [hfilter, Finset.sum_add_distrib] at hlast
    rw [show Fin.last m = ⟨m, Nat.lt_succ_of_le le_rfl⟩ from rfl]
    exact hlast
  intro p hp
  induction p with
  | zero => simp [exec.arr_zero i]
  | succ p ih =>
    have hp0 : p ≤ m := Nat.le_of_succ_le hp
    let jp : Fin m := ⟨p, hp⟩
    have hstep : (Finset.univ.filter fun j : Fin m ↦ j.val < p + 1) =
        insert jp (Finset.univ.filter fun j : Fin m ↦ j.val < p) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jp]; omega
    have hnot : jp ∉ Finset.univ.filter fun j : Fin m ↦ j.val < p := by simp [jp]
    have harr : exec.arr i ⟨p + 1, Nat.lt_succ_of_le hp⟩ = exec.arr i jp.succ := rfl
    have hcast : exec.arr i jp.castSucc = exec.arr i ⟨p, Nat.lt_succ_of_le hp0⟩ := rfl
    rw [harr, exec.arr_succ i jp, hstep, Finset.sum_insert hnot, ← ih hp0, ← hcast]
    ring

/-- At most `k` travellers can cycle on any single stage `j : Fin m`. -/
theorem RectSchemeExecution.sum_rectIncidenceMatrix_col_le {n m : ℕ} {vw vc : ℝ} {k : ℕ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) (j : Fin m) :
    ∑ i : Fin n, rectIncidenceMatrix S i j ≤ (k : ℤ) := by
  have hinj : Function.Injective (fun x : { i : Fin n // S i j = true } ↦
      exec.bike x.1 j x.2) :=
    fun x₁ x₂ hx ↦ Subtype.ext (exec.bike_inj j x₁.1 x₂.1 x₁.2 x₂.2 hx)
  have hcard : Fintype.card { i : Fin n // S i j = true } ≤ k := by
    simpa using Fintype.card_le_of_injective _ hinj
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ rectIncidenceMatrix S i j = 1).card ≤ k := by
    convert hcard using 1; rw [Fintype.card_subtype]; congr 1; ext i; simp
  rw [sum_col_eq_card_filter (isBinaryMatrix_rectIncidenceMatrix S) j]
  exact Int.ofNat_le.mpr hfilt

private theorem rect_sum_stage_time_eq {n m : ℕ} (S : RectScheme n m) (vw vc : ℝ) (i : Fin n) :
    ∑ j : Fin m, (if S i j then (1 : ℝ) / vc else 1 / vw) =
      ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) / vc +
        ((m : ℝ) - ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) / vw := by
  have hterm : ∀ j : Fin m, (if S i j then (1 : ℝ) / vc else 1 / vw) =
      ((rectIncidenceMatrix S i j : ℤ) : ℝ) / vc +
        (1 - ((rectIncidenceMatrix S i j : ℤ) : ℝ)) / vw := by
    intro j; cases h : S i j <;> simp [h]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_cast

private theorem rectMakespan_diff_identity {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) :
    (n : ℝ) * (rectMakespan exec - rectOptimalTime n m k vw vc) =
      (∑ i : Fin n, (rectMakespan exec - exec.arr i (Fin.last m))) +
        (∑ i : Fin n, ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
        (((m * k : ℕ) : ℝ) -
          ((∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j : ℤ) : ℝ)) *
          (1 / vw - 1 / vc) := by
  let T : ℝ := ((∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j : ℤ) : ℝ)
  have hsum_arr : ∑ i : Fin n, exec.arr i (Fin.last m) =
      (∑ i : Fin n, ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
        T / vc + (((n * m : ℕ) : ℝ) - T) / vw := by
    have hrow : ∀ i : Fin n, exec.arr i (Fin.last m) =
        (∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
          ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) / vc +
          ((m : ℝ) - ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) / vw := by
      intro i
      rw [exec.arr_last_eq_sum_gaps i, rect_sum_stage_time_eq S vw vc i, add_assoc]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT : (∑ i : Fin n, ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) = T := by
      have hz : (∑ i : Fin n, ∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) =
          ∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j := Finset.sum_comm
      calc ∑ i : Fin n, ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)
          = ((∑ i : Fin n, ∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) := by norm_cast
        _ = T := by rw [hz]
    rw [hT]; push_cast; ring
  have hmk : ∑ i : Fin n, (rectMakespan exec - exec.arr i (Fin.last m)) =
      (n : ℝ) * rectMakespan exec - ∑ i : Fin n, exec.arr i (Fin.last m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hmk, hsum_arr, rectOptimalTime]
  change (n : ℝ) * (rectMakespan exec -
    (((k : ℝ) * (m : ℝ) / (n : ℝ)) / vc + ((m : ℝ) - (k : ℝ) * (m : ℝ) / (n : ℝ)) / vw)) =
    (n : ℝ) * rectMakespan exec -
      ((∑ i : Fin n, ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
        T / vc + (((n * m : ℕ) : ℝ) - T) / vw) +
      (∑ i : Fin n, ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) +
      (((m * k : ℕ) : ℝ) - T) * (1 / vw - 1 / vc)
  push_cast
  field_simp
  ring

private theorem rectMakespan_diff_terms_nonneg {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S) :
    (0 ≤ ∑ i : Fin n, (rectMakespan exec - exec.arr i (Fin.last m))) ∧
      (0 ≤ ∑ i : Fin n, ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc)) ∧
      (0 ≤ (((m * k : ℕ) : ℝ) -
        ((∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j : ℤ) : ℝ)) *
          (1 / vw - 1 / vc)) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (arr_last_le_rectMakespan exec i),
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sub_nonneg.mpr (exec.arr_le_dep i j), ?_⟩
  have hcol : ∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j ≤ (m * k : ℤ) := by
    calc ∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j
        ≤ ∑ _j : Fin m, (k : ℤ) :=
          Finset.sum_le_sum fun j _ ↦ exec.sum_rectIncidenceMatrix_col_le j
      _ = (m * k : ℤ) := by simp
  have h3a : (0 : ℝ) ≤ ((m * k : ℕ) : ℝ) -
      ((∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j : ℤ) : ℝ) := by
    have hle : ((∑ j : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i j : ℤ) : ℝ) ≤
        ((m * k : ℕ) : ℝ) := by exact_mod_cast hcol
    linarith
  have h3b : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  exact mul_nonneg h3a h3b.le

/-- **Rectangular Makespan Lower Bound**: no execution of any rectangular `(n, m)`-scheme with
`k` bicycles can deliver all `n ≥ 1` travellers in time strictly less than
`rectOptimalTime n m k vw vc`. -/
theorem rectOptimalTime_le_rectMakespan {n m k : ℕ} [NeZero n] {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : vw < vc) {S : RectScheme n m} (exec : RectSchemeExecution vw vc k S) :
    rectOptimalTime n m k vw vc ≤ rectMakespan exec := by
  have hdiff := rectMakespan_diff_identity exec
  obtain ⟨h1, h2, h3⟩ := rectMakespan_diff_terms_nonneg hvw hvc exec
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  nlinarith

/-- A rectangular execution achieves `rectOptimalTime n m k vw vc` iff every traveller arrives at
`Fin.last m` at `rectOptimalTime n m k vw vc`. -/
theorem rectMakespan_eq_rectOptimalTime_iff {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S) :
    rectMakespan exec = rectOptimalTime n m k vw vc ↔
      ∀ i, exec.arr i (Fin.last m) = rectOptimalTime n m k vw vc := by
  constructor
  · intro heq i
    have hdiff := rectMakespan_diff_identity exec
    obtain ⟨h1, h2, h3⟩ := rectMakespan_diff_terms_nonneg hvw hvc exec
    have h0 : (n : ℝ) * (rectMakespan exec - rectOptimalTime n m k vw vc) = 0 := by
      rw [heq, sub_self, mul_zero]
    have hsum1 : ∑ x : Fin n, (rectMakespan exec - exec.arr x (Fin.last m)) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sub_nonneg.mpr (arr_last_le_rectMakespan exec x)).mp hsum1 i (Finset.mem_univ i)
    linarith
  · intro hall
    rw [rectMakespan_def]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ le_of_eq (hall i)
    · have i0 : Fin n := ⟨0, NeZero.pos n⟩
      calc rectOptimalTime n m k vw vc = exec.arr i0 (Fin.last m) := (hall i0).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ exec.arr i (Fin.last m)) :=
          Finset.le_sup' (fun x ↦ exec.arr x (Fin.last m)) (Finset.mem_univ i0)

/-- Every optimal-time rectangular execution has zero stalling at every staging post. -/
theorem dep_eq_arr_of_rectMakespan_eq_rectOptimalTime {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S)
    (heq : rectMakespan exec = rectOptimalTime n m k vw vc) (i : Fin n) (j : Fin m) :
    exec.dep i j = exec.arr i j.castSucc := by
  have hdiff := rectMakespan_diff_identity exec
  obtain ⟨h1, h2, h3⟩ := rectMakespan_diff_terms_nonneg hvw hvc exec
  have h0 : (n : ℝ) * (rectMakespan exec - rectOptimalTime n m k vw vc) = 0 := by
    rw [heq, sub_self, mul_zero]
  have hsum2 : ∑ x : Fin n, ∑ l : Fin m, (exec.dep x l - exec.arr x l.castSucc) = 0 := by
    linarith
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr (exec.arr_le_dep x l)).mp
    hsum2 i (Finset.mem_univ i)
  have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    sub_nonneg.mpr (exec.arr_le_dep i l)).mp hrow j (Finset.mem_univ j)
  linarith

/-- Every rectangular scheme admitting an optimal-time execution has column `k`-uniform incidence
matrix. -/
theorem isColKUniform_of_rectMakespan_eq_rectOptimalTime {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S)
    (heq : rectMakespan exec = rectOptimalTime n m k vw vc) :
    IsColKUniform k (rectIncidenceMatrix S) := by
  have hall := (rectMakespan_eq_rectOptimalTime_iff hvw hvc exec).mp heq
  have hgap := dep_eq_arr_of_rectMakespan_eq_rectOptimalTime hvw hvc exec heq
  have hdpos : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  refine ⟨isBinaryMatrix_rectIncidenceMatrix S, fun j ↦ ?_⟩
  have hsum_rows : ∑ l : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i l = (m * k : ℤ) := by
    have hdiff := rectMakespan_diff_identity exec
    have h1 : ∑ i : Fin n, (rectMakespan exec - exec.arr i (Fin.last m)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i, heq, sub_self]
    have h2 : ∑ i : Fin n, ∑ l : Fin m, (exec.dep i l - exec.arr i l.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [hgap i l, sub_self]
    rw [h1, h2, zero_add, zero_add, heq, sub_self, mul_zero] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · have heqR : ((∑ l : Fin m, ∑ i : Fin n, rectIncidenceMatrix S i l : ℤ) : ℝ) =
          ((m * k : ℕ) : ℝ) := by linarith
      exact_mod_cast heqR
    · exact absurd h hdpos.ne'
  have hsum_le : ∑ l : Fin m, ((k : ℤ) - ∑ i : Fin n, rectIncidenceMatrix S i l) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_rows]; ring
  have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    sub_nonneg.mpr (exec.sum_rectIncidenceMatrix_col_le l)).mp hsum_le j (Finset.mem_univ j)
  omega

/-- Every rectangular scheme admitting an optimal-time execution has row `l`-uniform incidence
matrix for some `l ≤ m` satisfying `l * n = k * m`. -/
theorem exists_isRowKUniform_of_rectMakespan_eq_rectOptimalTime {n m k : ℕ} [NeZero n]
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S)
    (heq : rectMakespan exec = rectOptimalTime n m k vw vc) :
    ∃ l ≤ m, l * n = k * m ∧ IsRowKUniform l (rectIncidenceMatrix S) := by
  have hall := (rectMakespan_eq_rectOptimalTime_iff hvw hvc exec).mp heq
  have hgap := dep_eq_arr_of_rectMakespan_eq_rectOptimalTime hvw hvc exec heq
  have hdpos : 0 < 1 / vw - 1 / vc := by
    rw [sub_pos, one_div_lt_one_div (lt_trans hvw hvc) hvw]; exact hvc
  have hrow_eq : ∀ i : Fin n,
      (((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) * (n : ℝ)) =
        ((k * m : ℕ) : ℝ) := by
    intro i
    have hi := hall i
    rw [exec.arr_last_eq_sum_gaps i, rect_sum_stage_time_eq S vw vc i, rectOptimalTime] at hi
    have hzero : ∑ j : Fin m, (exec.dep i j - exec.arr i j.castSucc) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hgap i j, sub_self]
    rw [hzero, zero_add] at hi
    have hmul : (((k : ℝ) * (m : ℝ) / (n : ℝ)) -
        ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) *
        (1 / vw - 1 / vc) = 0 := by
      have hid : ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) / vc +
          ((m : ℝ) - ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) / vw -
          (((k : ℝ) * (m : ℝ) / (n : ℝ)) / vc +
            ((m : ℝ) - (k : ℝ) * (m : ℝ) / (n : ℝ)) / vw) =
          (((k : ℝ) * (m : ℝ) / (n : ℝ)) -
            ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ)) *
            (1 / vw - 1 / vc) := by ring
      linarith
    have hdiff : ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) =
        (k : ℝ) * (m : ℝ) / (n : ℝ) := by
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact absurd h hdpos.ne'
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [hdiff]; push_cast; field_simp
  have hrow_const : ∀ i : Fin n,
      ∑ j : Fin m, rectIncidenceMatrix S i j = ∑ j : Fin m, rectIncidenceMatrix S 0 j := by
    intro i
    have h1 := hrow_eq i
    have h0 := hrow_eq 0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hR : ((∑ j : Fin m, rectIncidenceMatrix S i j : ℤ) : ℝ) =
        ((∑ j : Fin m, rectIncidenceMatrix S 0 j : ℤ) : ℝ) := by
      exact mul_right_cancel₀ hn (h1.trans h0.symm)
    exact_mod_cast hR
  have h0_nonneg : 0 ≤ ∑ j : Fin m, rectIncidenceMatrix S 0 j :=
    Finset.sum_nonneg fun j _ ↦ (isBinaryMatrix_rectIncidenceMatrix S).nonneg 0 j
  have h0_le : ∑ j : Fin m, rectIncidenceMatrix S 0 j ≤ (m : ℤ) := by
    calc ∑ j : Fin m, rectIncidenceMatrix S 0 j
        ≤ ∑ _j : Fin m, (1 : ℤ) :=
          Finset.sum_le_sum fun j _ ↦ (isBinaryMatrix_rectIncidenceMatrix S).le_one 0 j
      _ = (m : ℤ) := by simp
  let l : ℕ := (∑ j : Fin m, rectIncidenceMatrix S 0 j).toNat
  have hl_coe : (l : ℤ) = ∑ j : Fin m, rectIncidenceMatrix S 0 j := Int.toNat_of_nonneg h0_nonneg
  refine ⟨l, by omega, ?_, ⟨isBinaryMatrix_rectIncidenceMatrix S, fun i ↦ ?_⟩⟩
  · have h0 := hrow_eq 0
    rw [← hl_coe] at h0
    exact_mod_cast h0
  · rw [hrow_const i, ← hl_coe]

/-- Equality characterization at `rectOptimalTime`: if `rectMakespan exec = rectOptimalTime`, then
`rectIncidenceMatrix S` is `(l, k)`-uniform for some `l ≤ m` with `l * n = k * m`, and the
execution has zero stalling. -/
theorem eq_of_rectMakespan_eq_rectOptimalTime {n m k : ℕ} [NeZero n] {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) {S : RectScheme n m}
    (exec : RectSchemeExecution vw vc k S)
    (heq : rectMakespan exec = rectOptimalTime n m k vw vc) :
    IsColKUniform k (rectIncidenceMatrix S) ∧
      (∃ l ≤ m, l * n = k * m ∧ IsRowKUniform l (rectIncidenceMatrix S)) ∧
      (∀ i j, exec.dep i j = exec.arr i j.castSucc) :=
  ⟨isColKUniform_of_rectMakespan_eq_rectOptimalTime hvw hvc exec heq,
    exists_isRowKUniform_of_rectMakespan_eq_rectOptimalTime hvw hvc exec heq,
    dep_eq_arr_of_rectMakespan_eq_rectOptimalTime hvw hvc exec heq⟩

/-- A rectangular scheme `S : RectScheme n m` is `k`-optimal if `k ≤ n`, `0 < m`, and for every
pair of speeds `0 < vw < vc` there exists an execution delivering every traveller at
`rectOptimalTime n m k vw vc`. -/
def IsOptimalRectKScheme {n m : ℕ} (k : ℕ) (S : RectScheme n m) : Prop :=
  k ≤ n ∧ 0 < m ∧ ∀ vw vc : ℝ, 0 < vw → vw < vc →
    ∃ exec : RectSchemeExecution vw vc k S,
      ∀ i, exec.arr i (Fin.last m) = rectOptimalTime n m k vw vc

/-- Definitional unfolding of `IsOptimalRectKScheme`. -/
theorem isOptimalRectKScheme_def {n m : ℕ} (k : ℕ) (S : RectScheme n m) :
    IsOptimalRectKScheme k S ↔
      k ≤ n ∧ 0 < m ∧ ∀ vw vc : ℝ, 0 < vw → vw < vc →
        ∃ exec : RectSchemeExecution vw vc k S,
          ∀ i, exec.arr i (Fin.last m) = rectOptimalTime n m k vw vc :=
  Iff.rfl

/-- A rectangular binary matrix `M` is `k`-optimal if `rectSchemeOfMatrix M` is `k`-optimal. -/
def IsOptimalRectKMatrix {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  IsBinaryMatrix M ∧ IsOptimalRectKScheme k (rectSchemeOfMatrix M)

/-- Definitional unfolding of `IsOptimalRectKMatrix`. -/
theorem isOptimalRectKMatrix_def {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℤ) :
    IsOptimalRectKMatrix k M ↔
      IsBinaryMatrix M ∧ IsOptimalRectKScheme k (rectSchemeOfMatrix M) :=
  Iff.rfl

/-- Number of bicycles `k ≤ n` for a `k`-optimal rectangular scheme. -/
theorem IsOptimalRectKScheme.k_le {n m k : ℕ} {S : RectScheme n m}
    (h : IsOptimalRectKScheme k S) : k ≤ n := h.1

/-- Stage count positivity `0 < m` for a `k`-optimal rectangular scheme. -/
theorem IsOptimalRectKScheme.m_pos {n m k : ℕ} {S : RectScheme n m}
    (h : IsOptimalRectKScheme k S) : 0 < m := h.2.1

/-- Binary matrix property for a `k`-optimal rectangular matrix. -/
theorem IsOptimalRectKMatrix.isBinaryMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsOptimalRectKMatrix k M) : IsBinaryMatrix M := h.1

/-- Number of bicycles `k ≤ n` for a `k`-optimal rectangular matrix. -/
theorem IsOptimalRectKMatrix.k_le {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsOptimalRectKMatrix k M) : k ≤ n := h.2.1

/-- Stage count positivity `0 < m` for a `k`-optimal rectangular matrix. -/
theorem IsOptimalRectKMatrix.m_pos {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (h : IsOptimalRectKMatrix k M) : 0 < m := h.2.2.1

/-- Optimality of `rectIncidenceMatrix S` coincides with optimality of `S`. -/
@[simp]
theorem isOptimalRectKMatrix_rectIncidenceMatrix_iff {n m k : ℕ} (S : RectScheme n m) :
    IsOptimalRectKMatrix k (rectIncidenceMatrix S) ↔ IsOptimalRectKScheme k S := by
  simp [IsOptimalRectKMatrix]

/-- Every `k`-optimal rectangular scheme with `n ≥ 1` has column `k`-uniform incidence matrix. -/
theorem IsOptimalRectKScheme.isColKUniform {n m k : ℕ} [NeZero n] {S : RectScheme n m}
    (h : IsOptimalRectKScheme k S) : IsColKUniform k (rectIncidenceMatrix S) := by
  obtain ⟨exec, hall⟩ := h.2.2 1 2 zero_lt_one one_lt_two
  have heq : rectMakespan exec = rectOptimalTime n m k 1 2 :=
    (rectMakespan_eq_rectOptimalTime_iff zero_lt_one one_lt_two exec).mpr hall
  exact isColKUniform_of_rectMakespan_eq_rectOptimalTime zero_lt_one one_lt_two exec heq

/-- Every `k`-optimal rectangular scheme with `n ≥ 1` has row `l`-uniform incidence matrix for
some `l ≤ m` with `l * n = k * m`. -/
theorem IsOptimalRectKScheme.exists_isRowKUniform {n m k : ℕ} [NeZero n] {S : RectScheme n m}
    (h : IsOptimalRectKScheme k S) :
    ∃ l ≤ m, l * n = k * m ∧ IsRowKUniform l (rectIncidenceMatrix S) := by
  obtain ⟨exec, hall⟩ := h.2.2 1 2 zero_lt_one one_lt_two
  have heq : rectMakespan exec = rectOptimalTime n m k 1 2 :=
    (rectMakespan_eq_rectOptimalTime_iff zero_lt_one one_lt_two exec).mpr hall
  exact exists_isRowKUniform_of_rectMakespan_eq_rectOptimalTime zero_lt_one one_lt_two exec heq

/-! ### Block-tiling construction (`tileRectMatrix`) and optimality preservation -/

/-- Block-tiled `(d * n') × (r * n')` matrix constructed from a `d × r` family `A` of `n' × n'`
matrices by placing `A p q` in block `(p, q)`. -/
def tileRectMatrix {d r n' : ℕ} (A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ) :
    Matrix (Fin (d * n')) (Fin (r * n')) ℤ :=
  Matrix.of fun i j ↦
    let pi := finProdFinEquiv.symm i
    let qj := finProdFinEquiv.symm j
    A pi.1 qj.1 pi.2 qj.2

/-- Definitional unfolding of `tileRectMatrix`. -/
theorem tileRectMatrix_def {d r n' : ℕ} (A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ) :
    tileRectMatrix A = Matrix.of fun i j ↦
      let pi := finProdFinEquiv.symm i
      let qj := finProdFinEquiv.symm j
      A pi.1 qj.1 pi.2 qj.2 := rfl

/-- Entrywise evaluation of `tileRectMatrix`. -/
@[simp]
theorem tileRectMatrix_apply {d r n' : ℕ} (A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ)
    (i : Fin (d * n')) (j : Fin (r * n')) :
    tileRectMatrix A i j = A i.divNat j.divNat i.modNat j.modNat := rfl

@[simp]
private theorem divNat_finProdFinEquiv {m n : ℕ} (x : Fin m × Fin n) :
    (finProdFinEquiv x).divNat = x.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply x)

@[simp]
private theorem modNat_finProdFinEquiv {m n : ℕ} (x : Fin m × Fin n) :
    (finProdFinEquiv x).modNat = x.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply x)

/-- Block-coordinate evaluation of `tileRectMatrix` via `finProdFinEquiv`. -/
theorem tileRectMatrix_finProdFinEquiv {d r n' : ℕ}
    (A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ)
    (p : Fin d) (i' : Fin n') (q : Fin r) (j' : Fin n') :
    tileRectMatrix A (finProdFinEquiv (p, i')) (finProdFinEquiv (q, j')) = A p q i' j' := by
  simp [tileRectMatrix_apply]

/-- Block-tiling preserves the binary matrix property. -/
theorem tileRectMatrix_isBinaryMatrix {d r n' : ℕ}
    {A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ}
    (hA : ∀ p q, IsBinaryMatrix (A p q)) : IsBinaryMatrix (tileRectMatrix A) :=
  fun i j ↦ hA i.divNat j.divNat i.modNat j.modNat

/-- Block-tiling `d × r` copies of `k'`-uniform `n' × n'` matrices yields a row
`(r * k')`-uniform matrix. -/
theorem tileRectMatrix_isRowKUniform {d r n' k' : ℕ}
    {A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ}
    (hA : ∀ p q, IsKUniform k' (A p q)) :
    IsRowKUniform (r * k') (tileRectMatrix A) := by
  refine ⟨tileRectMatrix_isBinaryMatrix fun p q ↦ (hA p q).1, fun i ↦ ?_⟩
  have hrow : ∑ j : Fin (r * n'), tileRectMatrix A i j =
      ∑ q : Fin r, ∑ j' : Fin n', A i.divNat q i.modNat j' := by
    calc ∑ j : Fin (r * n'), tileRectMatrix A i j
        = ∑ qj : Fin r × Fin n', tileRectMatrix A i (finProdFinEquiv qj) :=
          (Equiv.sum_comp finProdFinEquiv fun j ↦ tileRectMatrix A i j).symm
      _ = ∑ qj : Fin r × Fin n', A i.divNat qj.1 i.modNat qj.2 :=
          Finset.sum_congr rfl fun qj _ ↦ by simp
      _ = ∑ q : Fin r, ∑ j' : Fin n', A i.divNat q i.modNat j' := Fintype.sum_prod_type _
  rw [hrow]
  have hconst : ∑ q : Fin r, ∑ j' : Fin n', A i.divNat q i.modNat j' =
      ∑ _q : Fin r, (k' : ℤ) :=
    Finset.sum_congr rfl fun q _ ↦ (hA i.divNat q).rowSum i.modNat
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Block-tiling `d × r` copies of `k'`-uniform `n' × n'` matrices yields a column
`(d * k')`-uniform matrix. -/
theorem tileRectMatrix_isColKUniform {d r n' k' : ℕ}
    {A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ}
    (hA : ∀ p q, IsKUniform k' (A p q)) :
    IsColKUniform (d * k') (tileRectMatrix A) := by
  refine ⟨tileRectMatrix_isBinaryMatrix fun p q ↦ (hA p q).1, fun j ↦ ?_⟩
  have hcol : ∑ i : Fin (d * n'), tileRectMatrix A i j =
      ∑ p : Fin d, ∑ i' : Fin n', A p j.divNat i' j.modNat := by
    calc ∑ i : Fin (d * n'), tileRectMatrix A i j
        = ∑ pi : Fin d × Fin n', tileRectMatrix A (finProdFinEquiv pi) j :=
          (Equiv.sum_comp finProdFinEquiv fun i ↦ tileRectMatrix A i j).symm
      _ = ∑ pi : Fin d × Fin n', A pi.1 j.divNat pi.2 j.modNat :=
          Finset.sum_congr rfl fun pi _ ↦ by simp
      _ = ∑ p : Fin d, ∑ i' : Fin n', A p j.divNat i' j.modNat := Fintype.sum_prod_type _
  rw [hcol]
  have hconst : ∑ p : Fin d, ∑ i' : Fin n', A p j.divNat i' j.modNat =
      ∑ _p : Fin d, (k' : ℤ) :=
    Finset.sum_congr rfl fun p _ ↦ (hA p j.divNat).colSum j.modNat
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Block-tiling `d × r` copies of `k'`-uniform `n' × n'` matrices yields an
`(r * k', d * k')`-uniform matrix. -/
theorem tileRectMatrix_isLKUniform {d r n' k' : ℕ}
    {A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ}
    (hA : ∀ p q, IsKUniform k' (A p q)) :
    IsLKUniform (r * k') (d * k') (tileRectMatrix A) :=
  (isLKUniform_iff_row_col _ _ _).mpr
    ⟨tileRectMatrix_isRowKUniform hA, tileRectMatrix_isColKUniform hA⟩

private theorem fin_prod_div_mod_lt {r n' : ℕ} (hn' : 0 < n') (j : Fin (r * n'))
    (hj' : j.modNat.val + 1 < n') :
    j.val + 1 < r * n' ∧
      (j.val + 1) / n' = j.divNat.val ∧
      (j.val + 1) % n' = j.modNat.val + 1 := by
  have hj_eq : j.val = j.modNat.val + n' * j.divNat.val := by
    simpa [finProdFinEquiv] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply j).symm
  have hj_lt : j.val + 1 < r * n' := by
    calc j.val + 1 = (j.modNat.val + 1) + n' * j.divNat.val := by omega
      _ < n' + n' * j.divNat.val := by omega
      _ = n' * (j.divNat.val + 1) := by ring
      _ ≤ n' * r := Nat.mul_le_mul_left n' j.divNat.isLt
      _ = r * n' := mul_comm _ _
  have hdiv : (j.val + 1) / n' = j.divNat.val := by
    rw [show j.val + 1 = (j.modNat.val + 1) + n' * j.divNat.val by omega,
      Nat.add_mul_div_left _ _ hn', Nat.div_eq_of_lt hj', Nat.zero_add]
  have hmod : (j.val + 1) % n' = j.modNat.val + 1 := by
    rw [show j.val + 1 = (j.modNat.val + 1) + n' * j.divNat.val by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  exact ⟨hj_lt, hdiv, hmod⟩

private theorem fin_prod_div_mod_eq {r n' : ℕ} (hn' : 0 < n') (j : Fin (r * n'))
    (hj' : j.modNat.val + 1 = n') :
    j.val + 1 = (j.divNat.val + 1) * n' ∧
      (j.divNat.val + 1 < r →
        (j.val + 1) / n' = j.divNat.val + 1 ∧ (j.val + 1) % n' = 0) := by
  have hj_eq : j.val = j.modNat.val + n' * j.divNat.val := by
    simpa [finProdFinEquiv] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply j).symm
  have hval : j.val + 1 = (j.divNat.val + 1) * n' := by
    calc j.val + 1 = (j.modNat.val + 1) + n' * j.divNat.val := by omega
      _ = n' + n' * j.divNat.val := by rw [hj']
      _ = (j.divNat.val + 1) * n' := by ring
  refine ⟨hval, fun _ ↦ ⟨?_, ?_⟩⟩
  · rw [hval, Nat.mul_div_left _ hn']
  · rw [hval, Nat.mul_mod_left]

private theorem tileRectMatrix_time_eq {d r n' k' : ℕ} (hd : 0 < d) (hn' : 0 < n')
    (vw vc : ℝ) :
    (r : ℝ) * optimalTime n' k' vw vc =
      rectOptimalTime (d * n') (r * n') (d * k') vw vc := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn'0 : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
  rw [optimalTime_def, rectOptimalTime_def]
  push_cast
  field_simp

/-- Block-tiling a `d × r` family of `k'`-optimal `n' × n'` matrices produces a `(d * k')`-optimal
rectangular `(d * n', r * n')`-matrix. -/
theorem tileRectMatrix_isOptimalRectKMatrix {d r n' k' : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hn' : 0 < n') (hk' : k' ≤ n') {A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ}
    (hA : ∀ p q, IsOptimalKMatrix k' (A p q)) :
    IsOptimalRectKMatrix (d * k') (tileRectMatrix A) := by
  have hbin : IsBinaryMatrix (tileRectMatrix A) :=
    tileRectMatrix_isBinaryMatrix fun p q ↦ (hA p q).isBinaryMatrix
  refine ⟨hbin, Nat.mul_le_mul_left d hk', Nat.mul_pos hr hn', fun vw vc hvw hvc ↦ ?_⟩
  let S := rectSchemeOfMatrix (tileRectMatrix A)
  have hS_div : ∀ (i : Fin (d * n')) (j : Fin (r * n')),
      S i j = schemeOfMatrix (A i.divNat j.divNat) i.modNat j.modNat := fun _ _ ↦ rfl
  classical
  let execPQ : ∀ (p : Fin d) (q : Fin r),
      SchemeExecution vw vc k' (schemeOfMatrix (A p q)) :=
    fun p q ↦ Classical.choose ((hA p q).2.2 vw vc hvw hvc)
  have hexecPQ_arr : ∀ (p : Fin d) (q : Fin r) (i' : Fin n'),
      (execPQ p q).arr i' (Fin.last n') = optimalTime n' k' vw vc :=
    fun p q ↦ Classical.choose_spec ((hA p q).2.2 vw vc hvw hvc)
  let opt : ℝ := optimalTime n' k' vw vc
  let arrFn : Fin (d * n') → Fin (r * n' + 1) → ℝ := fun i s ↦
    if hs : s.val < r * n' then
      let q : Fin r := ⟨s.val / n',
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (mul_comm r n'))⟩
      let j' : Fin n' := ⟨s.val % n', Nat.mod_lt _ hn'⟩
      (q.val : ℝ) * opt + (execPQ i.divNat q).arr i.modNat ⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩
    else (r : ℝ) * opt
  let depFn : Fin (d * n') → Fin (r * n') → ℝ := fun i j ↦
    (j.divNat.val : ℝ) * opt + (execPQ i.divNat j.divNat).dep i.modNat j.modNat
  let bikeFn : ∀ (i : Fin (d * n')) (j : Fin (r * n')), S i j = true → Fin (d * k') :=
    fun i j hij ↦
      let b : Fin k' :=
        (execPQ i.divNat j.divNat).bike i.modNat j.modNat ((hS_div i j).symm ▸ hij)
      finProdFinEquiv (i.divNat, b)
  have harr_eq : ∀ (i : Fin (d * n')) (s : Fin (r * n' + 1)) (hs : s.val < r * n')
      (p : Fin d) (q : Fin r) (i' : Fin n') (j' : Fin (n' + 1))
      (hp : i.divNat = p) (hq : s.val / n' = q.val)
      (hi' : i.modNat = i') (hj' : s.val % n' = j'.val),
      arrFn i s = (q.val : ℝ) * opt + (execPQ p q).arr i' j' := by
    intro i s hs p q i' j' hp hq hi' hj'
    dsimp only [arrFn]
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    have hq' : (⟨s.val / n', Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hs (mul_comm r n'))⟩ :
        Fin r) = q := Fin.ext hq
    have hj'' : (⟨(⟨s.val % n', Nat.mod_lt _ hn'⟩ : Fin n').val,
        Nat.lt_succ_of_lt (Nat.mod_lt _ hn')⟩ : Fin (n' + 1)) = j' := Fin.ext hj'
    rw [hp, hq', hq, hi', hj'']
  have hdep_eq : ∀ (i : Fin (d * n')) (j : Fin (r * n'))
      (p : Fin d) (q : Fin r) (i' j' : Fin n')
      (hp : i.divNat = p) (hq : j.divNat = q) (hi' : i.modNat = i') (hj' : j.modNat = j'),
      depFn i j = (q.val : ℝ) * opt + (execPQ p q).dep i' j' := by
    intro i j p q i' j' hp hq hi' hj'
    subst hp hq hi' hj'
    rfl
  have hbike_eq : ∀ (i : Fin (d * n')) (j : Fin (r * n')) (h : S i j = true)
      (p : Fin d) (q : Fin r) (i' j' : Fin n')
      (hp : i.divNat = p) (hq : j.divNat = q) (hi' : i.modNat = i') (hj' : j.modNat = j')
      (h' : schemeOfMatrix (A p q) i' j' = true),
      bikeFn i j h = finProdFinEquiv (p, (execPQ p q).bike i' j' h') := by
    intro i j h p q i' j' hp hq hi' hj' h'
    subst hp hq hi' hj'
    rfl
  have harr_zero : ∀ i, arrFn i 0 = 0 := by
    intro i
    have hlt : (0 : Fin (r * n' + 1)).val < r * n' := Nat.mul_pos hr hn'
    rw [harr_eq i 0 hlt i.divNat ⟨0, hr⟩ i.modNat 0 rfl (Nat.zero_div n') rfl (Nat.zero_mod n'),
      (execPQ i.divNat ⟨0, hr⟩).arr_zero i.modNat]
    simp
  have harr_le_dep : ∀ i (j : Fin (r * n')), arrFn i j.castSucc ≤ depFn i j := by
    intro i j
    have hj_lt : j.castSucc.val < r * n' := j.isLt
    rw [harr_eq i j.castSucc hj_lt i.divNat j.divNat i.modNat j.modNat.castSucc
        rfl rfl rfl rfl,
      hdep_eq i j i.divNat j.divNat i.modNat j.modNat rfl rfl rfl rfl]
    exact add_le_add_right ((execPQ i.divNat j.divNat).arr_le_dep i.modNat j.modNat) _
  have harr_succ : ∀ i (j : Fin (r * n')),
      arrFn i j.succ = depFn i j + if S i j then 1 / vc else 1 / vw := by
    intro i j
    have hstep := (execPQ i.divNat j.divNat).arr_succ i.modNat j.modNat
    have hS_eq : S i j = schemeOfMatrix (A i.divNat j.divNat) i.modNat j.modNat := hS_div i j
    by_cases hj' : j.modNat.val + 1 < n'
    · obtain ⟨hlt, hdiv, hmod⟩ := fin_prod_div_mod_lt hn' j hj'
      have hsucc_lt : j.succ.val < r * n' := by simpa using hlt
      rw [harr_eq i j.succ hsucc_lt i.divNat j.divNat i.modNat j.modNat.succ
          rfl hdiv rfl hmod,
        hdep_eq i j i.divNat j.divNat i.modNat j.modNat rfl rfl rfl rfl,
        hstep, hS_eq]
      ring
    · have hj'_eq : j.modNat.val + 1 = n' := by
        have := j.modNat.isLt
        omega
      obtain ⟨hval, hdivmod⟩ := fin_prod_div_mod_eq hn' j hj'_eq
      have hjlast : j.modNat.succ = Fin.last n' := by
        ext; simpa using hj'_eq
      have harr_last : (execPQ i.divNat j.divNat).arr i.modNat j.modNat.succ = opt := by
        rw [hjlast]; exact hexecPQ_arr i.divNat j.divNat i.modNat
      by_cases hq_last : j.divNat.val + 1 = r
      · have hnot : ¬ j.succ.val < r * n' := by
          simp only [Fin.val_succ, not_lt]
          rw [hval, hq_last]
        have hlast_val : arrFn i j.succ = (r : ℝ) * opt := by
          dsimp only [arrFn]
          exact dite_eq_right_of_eq_false (eq_false hnot)
        rw [hlast_val, hdep_eq i j i.divNat j.divNat i.modNat j.modNat rfl rfl rfl rfl,
          hS_eq, add_assoc, ← hstep, harr_last]
        have hr_eq : (r : ℝ) = (j.divNat.val : ℝ) + 1 := by exact_mod_cast hq_last.symm
        rw [hr_eq]; ring
      · have hq_lt : j.divNat.val + 1 < r := by
          have := j.divNat.isLt
          omega
        obtain ⟨hdiv, hmod⟩ := hdivmod hq_lt
        have hsucc_lt : j.succ.val < r * n' := by
          simp only [Fin.val_succ]
          rw [hval]
          exact Nat.mul_lt_mul_of_pos_right hq_lt hn'
        let q₁ : Fin r := ⟨j.divNat.val + 1, hq_lt⟩
        rw [harr_eq i j.succ hsucc_lt i.divNat q₁ i.modNat 0 rfl hdiv rfl hmod,
          hdep_eq i j i.divNat j.divNat i.modNat j.modNat rfl rfl rfl rfl,
          (execPQ i.divNat q₁).arr_zero i.modNat, add_zero,
          hS_eq, add_assoc, ← hstep, harr_last]
        push_cast [q₁]; ring
  have hbike_inj : ∀ (j : Fin (r * n')) (i₁ i₂ : Fin (d * n'))
      (h₁ : S i₁ j = true) (h₂ : S i₂ j = true),
      bikeFn i₁ j h₁ = bikeFn i₂ j h₂ → i₁ = i₂ := by
    intro j i₁ i₂ h₁ h₂ hb
    have h₁' : schemeOfMatrix (A i₁.divNat j.divNat) i₁.modNat j.modNat = true :=
      (hS_div i₁ j).symm ▸ h₁
    have h₂' : schemeOfMatrix (A i₂.divNat j.divNat) i₂.modNat j.modNat = true :=
      (hS_div i₂ j).symm ▸ h₂
    rw [hbike_eq i₁ j h₁ i₁.divNat j.divNat i₁.modNat j.modNat rfl rfl rfl rfl h₁',
      hbike_eq i₂ j h₂ i₂.divNat j.divNat i₂.modNat j.modNat rfl rfl rfl rfl h₂'] at hb
    have hprod := finProdFinEquiv.injective hb
    have hp : i₁.divNat = i₂.divNat := (Prod.ext_iff.mp hprod).1
    have hmod : i₁.modNat = i₂.modNat := by
      have hb_eq : (execPQ i₁.divNat j.divNat).bike i₁.modNat j.modNat h₁' =
          (execPQ i₂.divNat j.divNat).bike i₂.modNat j.modNat h₂' :=
        (Prod.ext_iff.mp hprod).2
      suffices hs : ∀ (p₁ p₂ : Fin d), p₁ = p₂ → ∀ (m₁ m₂ : Fin n')
          (hm₁ : schemeOfMatrix (A p₁ j.divNat) m₁ j.modNat = true)
          (hm₂ : schemeOfMatrix (A p₂ j.divNat) m₂ j.modNat = true),
          (execPQ p₁ j.divNat).bike m₁ j.modNat hm₁ =
            (execPQ p₂ j.divNat).bike m₂ j.modNat hm₂ → m₁ = m₂ from
        hs i₁.divNat i₂.divNat hp i₁.modNat i₂.modNat h₁' h₂' hb_eq
      intro p₁ p₂ hp' m₁ m₂ hm₁ hm₂ hbm
      subst hp'
      exact (execPQ p₁ j.divNat).bike_inj j.modNat m₁ m₂ hm₁ hm₂ hbm
    exact finProdFinEquiv.symm.injective (Prod.ext hp hmod)
  have hbike_handover : ∀ (j : Fin (r * n')) (hj : j.val + 1 < r * n') (i₂ : Fin (d * n'))
      (h₂ : S i₂ ⟨j.val + 1, hj⟩ = true),
      ∃ (i₁ : Fin (d * n')) (h₁ : S i₁ j = true),
        bikeFn i₁ j h₁ = bikeFn i₂ ⟨j.val + 1, hj⟩ h₂ ∧
        arrFn i₁ j.succ ≤ depFn i₂ ⟨j.val + 1, hj⟩ := by
    intro j hj i₂ h₂
    let p := i₂.divNat
    let i'₂ := i₂.modNat
    by_cases hj' : j.modNat.val + 1 < n'
    · obtain ⟨hlt, hdiv, hmod⟩ := fin_prod_div_mod_lt hn' j hj'
      have hj1_div : (⟨j.val + 1, hj⟩ : Fin (r * n')).divNat = j.divNat := by
        ext; exact hdiv
      have hj1_mod : (⟨j.val + 1, hj⟩ : Fin (r * n')).modNat = ⟨j.modNat.val + 1, hj'⟩ := by
        ext; exact hmod
      have h₂' : schemeOfMatrix (A p j.divNat) i'₂ ⟨j.modNat.val + 1, hj'⟩ = true := by
        simpa [p, i'₂, hj1_div, hj1_mod, hS_div] using h₂
      obtain ⟨i'₁, h₁', hbike', htime'⟩ :=
        (execPQ p j.divNat).bike_handover j.modNat hj' i'₂ h₂'
      let i₁ : Fin (d * n') := finProdFinEquiv (p, i'₁)
      have hi₁_div : i₁.divNat = p := divNat_finProdFinEquiv (p, i'₁)
      have hi₁_mod : i₁.modNat = i'₁ := modNat_finProdFinEquiv (p, i'₁)
      have h₁ : S i₁ j = true := by simpa [hi₁_div, hi₁_mod, hS_div] using h₁'
      refine ⟨i₁, h₁, ?_, ?_⟩
      · rw [hbike_eq i₁ j h₁ p j.divNat i'₁ j.modNat hi₁_div rfl hi₁_mod rfl h₁',
          hbike_eq i₂ ⟨j.val + 1, hj⟩ h₂ p j.divNat i'₂ ⟨j.modNat.val + 1, hj'⟩
            rfl hj1_div rfl hj1_mod h₂',
          hbike']
      · have hsucc_lt : j.succ.val < r * n' := by simpa using hlt
        rw [harr_eq i₁ j.succ hsucc_lt p j.divNat i'₁ j.modNat.succ
            hi₁_div hdiv hi₁_mod hmod,
          hdep_eq i₂ ⟨j.val + 1, hj⟩ p j.divNat i'₂ ⟨j.modNat.val + 1, hj'⟩
            rfl hj1_div rfl hj1_mod]
        exact add_le_add_right htime' _
    · have hj'_eq : j.modNat.val + 1 = n' := by
        have := j.modNat.isLt
        omega
      obtain ⟨hval, hdivmod⟩ := fin_prod_div_mod_eq hn' j hj'_eq
      have hq_lt : j.divNat.val + 1 < r := by
        by_contra hge
        have hge' : r ≤ j.divNat.val + 1 := Nat.le_of_not_lt hge
        have hle : r * n' ≤ j.val + 1 := by
          rw [hval]
          exact Nat.mul_le_mul_right n' hge'
        exact absurd hj (not_lt.mpr hle)
      obtain ⟨hdiv, hmod⟩ := hdivmod hq_lt
      let q₁ : Fin r := ⟨j.divNat.val + 1, hq_lt⟩
      have hj1_div : (⟨j.val + 1, hj⟩ : Fin (r * n')).divNat = q₁ := by
        ext; exact hdiv
      have hj1_mod : (⟨j.val + 1, hj⟩ : Fin (r * n')).modNat = ⟨0, hn'⟩ := by
        ext; exact hmod
      have h₂' : schemeOfMatrix (A p q₁) i'₂ ⟨0, hn'⟩ = true := by
        simpa [p, i'₂, hj1_div, hj1_mod, hS_div] using h₂
      let b : Fin k' := (execPQ p q₁).bike i'₂ ⟨0, hn'⟩ h₂'
      let C := { x : Fin n' // schemeOfMatrix (A p j.divNat) x j.modNat = true }
      let f : C → Fin k' := fun x ↦ (execPQ p j.divNat).bike x.1 j.modNat x.2
      have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦
        Subtype.ext ((execPQ p j.divNat).bike_inj j.modNat x₁.1 x₂.1 x₁.2 x₂.2 hx)
      have hcolK : IsColKUniform k' (A p j.divNat) := (hA p j.divNat).isKUniform.isColKUniform
      have hcard : Fintype.card C = Fintype.card (Fin k') := by
        rw [Fintype.card_subtype, Fintype.card_fin]
        convert hcolK.card_filter_eq j.modNat using 2
        ext x; simp [schemeOfMatrix_apply]
      have hf_surj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
      obtain ⟨⟨i'₁, h₁'⟩, hb_eq⟩ := hf_surj b
      let i₁ : Fin (d * n') := finProdFinEquiv (p, i'₁)
      have hi₁_div : i₁.divNat = p := divNat_finProdFinEquiv (p, i'₁)
      have hi₁_mod : i₁.modNat = i'₁ := modNat_finProdFinEquiv (p, i'₁)
      have h₁ : S i₁ j = true := by simpa [hi₁_div, hi₁_mod, hS_div] using h₁'
      refine ⟨i₁, h₁, ?_, ?_⟩
      · rw [hbike_eq i₁ j h₁ p j.divNat i'₁ j.modNat hi₁_div rfl hi₁_mod rfl h₁',
          hbike_eq i₂ ⟨j.val + 1, hj⟩ h₂ p q₁ i'₂ ⟨0, hn'⟩
            rfl hj1_div rfl hj1_mod h₂']
        exact congrArg (fun x ↦ finProdFinEquiv (p, x)) hb_eq
      · have hsucc_lt : j.succ.val < r * n' := by simpa using hj
        rw [harr_eq i₁ j.succ hsucc_lt p q₁ i'₁ 0 hi₁_div hdiv hi₁_mod hmod,
          hdep_eq i₂ ⟨j.val + 1, hj⟩ p q₁ i'₂ ⟨0, hn'⟩ rfl hj1_div rfl hj1_mod,
          (execPQ p q₁).arr_zero i'₁, add_zero]
        have hdep_nn : 0 ≤ (execPQ p q₁).dep i'₂ ⟨0, hn'⟩ := by
          have hle := (execPQ p q₁).arr_le_dep i'₂ ⟨0, hn'⟩
          have hz := (execPQ p q₁).arr_zero i'₂
          change (execPQ p q₁).arr i'₂ 0 ≤ _ at hle
          linarith
        linarith
  let exec : RectSchemeExecution vw vc (d * k') S :=
    { arr := arrFn
      dep := depFn
      bike := bikeFn
      arr_zero := harr_zero
      arr_le_dep := harr_le_dep
      arr_succ := harr_succ
      bike_inj := hbike_inj
      bike_handover := hbike_handover }
  refine ⟨exec, fun i ↦ ?_⟩
  have hlast_not : ¬ (Fin.last (r * n')).val < r * n' := by simp
  have harr_last : arrFn i (Fin.last (r * n')) = (r : ℝ) * opt := by
    dsimp only [arrFn]
    exact dite_eq_right_of_eq_false (eq_false hlast_not)
  change arrFn i (Fin.last (r * n')) = rectOptimalTime (d * n') (r * n') (d * k') vw vc
  rw [harr_last]
  exact tileRectMatrix_time_eq hd hn' vw vc

/-! ### Stage-count characterization of optimal rectangular schemes -/

/-- For the `(n, k)` problem with `0 < n`, `d = gcd n k`, `n' = n / d`, and `k' = k / d`, any
`k`-optimal rectangular `(n, m)`-scheme has stage count `m = r * n'` for some `r ≥ 1`, and is
`(r * k', k)`-uniform. -/
theorem isOptimalRectKScheme_stage_count {n m k : ℕ} (hn : 0 < n)
    {S : RectScheme n m} (hS : IsOptimalRectKScheme k S) :
    ∃ r ≥ 1, m = r * (n / Nat.gcd n k) ∧
      IsRowKUniform (r * (k / Nat.gcd n k)) (rectIncidenceMatrix S) ∧
      IsColKUniform k (rectIncidenceMatrix S) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l, _, hl_eq, hrow⟩ := hS.exists_isRowKUniform
  have hcol : IsColKUniform k (rectIncidenceMatrix S) := hS.isColKUniform
  let d := Nat.gcd n k
  let n' := n / d
  let k' := k / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hn_eq : n = n' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hk_eq : k = k' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) hd_pos
  have hcop : Nat.Coprime n' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdiv_eq : l * n' = k' * m := by
    have hmul : (l * n') * d = (k' * m) * d := by
      calc (l * n') * d = l * (n' * d) := by ring
        _ = l * n := by rw [← hn_eq]
        _ = k * m := hl_eq
        _ = (k' * d) * m := by rw [← hk_eq]
        _ = (k' * m) * d := by ring
    exact Nat.mul_right_cancel hd_pos hmul
  have hdvd : n' ∣ k' * m := ⟨l, by linarith⟩
  have hndvd_m : n' ∣ m := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨r, hm_eq⟩ := hndvd_m
  have hm_eq' : m = r * n' := by rw [hm_eq, mul_comm]
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    have hm0 : m = 0 := by rw [hm_eq', hr_zero, zero_mul]
    exact absurd hS.m_pos (by omega)
  have hl_val : l = r * k' := by
    have hmul : l * n' = (r * k') * n' := by
      calc l * n' = k' * m := hdiv_eq
        _ = k' * (r * n') := by rw [hm_eq']
        _ = (r * k') * n' := by ring
    exact Nat.mul_right_cancel hn'_pos hmul
  exact ⟨r, hr_pos, hm_eq', hl_val ▸ hrow, hcol⟩

/-- Existence of a `k`-optimal rectangular `n × m` binary matrix whenever `0 < n`, `k ≤ n`, and
`m = r * (n / gcd n k)` for some `r ≥ 1`, obtained by block-tiling cyclic `(n', k')`-optimal
matrices. -/
theorem exists_optimalRectKMatrix_of_stage_count {n m k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {r : ℕ} (hr : 1 ≤ r) (hm : m = r * (n / Nat.gcd n k)) :
    ∃ M : Matrix (Fin n) (Fin m) ℤ, IsOptimalRectKMatrix k M := by
  let d := Nat.gcd n k
  let n' := n / d
  let k' := k / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) hd_pos
  have hk'_le : k' ≤ n' := Nat.div_le_div_right hk
  let A : Fin d → Fin r → Matrix (Fin n') (Fin n') ℤ := fun _ _ ↦ cyclicMatrix n' k'
  have hA : ∀ p q, IsOptimalKMatrix k' (A p q) := fun _ _ ↦ isOptimalKMatrix_cyclicMatrix hk'_le
  have htile : ∃ M : Matrix (Fin (d * n')) (Fin (r * n')) ℤ,
      IsOptimalRectKMatrix (d * k') M :=
    ⟨tileRectMatrix A, tileRectMatrix_isOptimalRectKMatrix hd_pos hr hn'_pos hk'_le hA⟩
  have hm_eq : r * n' = m := hm.symm
  rwa [hn_eq, hm_eq, hk_eq] at htile

/-- Existence of a `k`-optimal rectangular `(n, m)`-scheme whenever `0 < n`, `k ≤ n`, and
`m = r * (n / gcd n k)` for some `r ≥ 1`. -/
theorem exists_optimalRectKScheme_of_stage_count {n m k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {r : ℕ} (hr : 1 ≤ r) (hm : m = r * (n / Nat.gcd n k)) :
    ∃ S : RectScheme n m, IsOptimalRectKScheme k S := by
  obtain ⟨M, hM⟩ := exists_optimalRectKMatrix_of_stage_count hn hk hr hm
  exact ⟨rectSchemeOfMatrix M, hM.2⟩

/-- **Stage-Count Characterization of Optimal Rectangular Schemes**: for the `(n, k)` problem
with `0 < n` and `k ≤ n`, a `k`-optimal rectangular `(n, m)`-scheme exists if and only if
`m = r * (n / gcd n k)` for some `r ≥ 1`. -/
theorem exists_optimalRectKScheme_iff {n m k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (∃ S : RectScheme n m, IsOptimalRectKScheme k S) ↔
      ∃ r ≥ 1, m = r * (n / Nat.gcd n k) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨r, hr, hm, _, _⟩ := isOptimalRectKScheme_stage_count hn hS
    exact ⟨r, hr, hm⟩
  · rintro ⟨r, hr, hm⟩
    exact exists_optimalRectKScheme_of_stage_count hn hk hr hm

/-- **Stage-Count Characterization of Optimal Rectangular Matrices**: for `0 < n` and `k ≤ n`, a
`k`-optimal `n × m` binary matrix exists if and only if `m = r * (n / gcd n k)` for some
`r ≥ 1`. -/
theorem exists_optimalRectKMatrix_iff {n m k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (∃ M : Matrix (Fin n) (Fin m) ℤ, IsOptimalRectKMatrix k M) ↔
      ∃ r ≥ 1, m = r * (n / Nat.gcd n k) := by
  constructor
  · rintro ⟨M, hM⟩
    exact (exists_optimalRectKScheme_iff hn hk).mp ⟨rectSchemeOfMatrix M, hM.2⟩
  · rintro ⟨r, hr, hm⟩
    exact exists_optimalRectKMatrix_of_stage_count hn hk hr hm

end Papers.arxiv_2104_08905
