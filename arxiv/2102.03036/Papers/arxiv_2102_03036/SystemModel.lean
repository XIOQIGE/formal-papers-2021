module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin
   Huang, "Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation",
   arXiv:2102.03036 (v1), https://arxiv.org/abs/2102.03036. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-!
# Multi-Cell MEC System Model and Problem Formulations

System model, `(P1)`, continuous relaxation `(P1')`, and fixed-load reduction `(P3)` from
Sections 2, 3.1, and 3.4 of `arXiv:2102.03036v1` under standard Lean axioms.

## Main declarations
- Models: `uplinkRate`, `compRate`, `offloadRate`, `jmhUserCost`.
- `(P1)`: `p1Obj`, `IsP1Feasible`, `p1FeasibleSet`, `p1FeasibleSet_finite`,
  `p1FeasibleSet_nonempty_iff`, `exists_isMaxOn_p1Obj`.
- `(P1')`: `modCostCoeff`, `p1RelaxedObj`, `IsP1RelaxedFeasible`, `relaxedFeasSet`,
  `convex_relaxedFeasSet`, `isCompact_relaxedFeasSet`, `exists_isMaxOn_p1RelaxedObj`,
  `p1Obj_add_eq_p1RelaxedObj`, `p1Obj_le_p1RelaxedObj`, `exists_eq_sum_col_isMaxOn_p1RelaxedObj`.
- `(P3)`: `intLoadFeasSet`, `p3Coeff`, `IsP3Feasible`, `IsP3RelaxedFeasible`,
  `p1Obj_eq_p3Obj_of_isP3Feasible`.

## Source correspondence & errata
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 2.1 (`\label{eqn:1}`–
`\label{eqn:Vkn}`), Sec 2.2 (`\label{eqn:ob1}`–`\label{eqn:st2}`), Sec 3.1 (`\label{sec:stage1}`),
Sec 3.4 (`\label{pro1}`). Note: `eq_sum_col_of_isMaxOn_p1RelaxedObj` sharpens
`multicell_MEC.tex:204` with `∃ k, 0 < xStar k n * ω k` (necessary when column `n` has zero
utility weight), while `exists_eq_sum_col_isMaxOn_p1RelaxedObj` proves unconditional existence of
a tight `(P1')` global maximizer (`∑ k, x*_{k,n} = y*_n`).
-/

public section

namespace Papers.arxiv_2102_03036

open Finset

/-! ### 1. Communication, Computation, and Migration Cost Models -/

/-- Uplink transmission rate `r_{k,n}` of user `k` to BS `n`. -/
noncomputable def uplinkRate {K N : ℕ} (B : ℝ) (p : Fin K → ℝ)
    (g : Fin K → Fin N → ℝ) (σsq : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  B * Real.logb 2 (1 + p k * g k n / (σsq n + ∑ j ∈ Finset.univ.erase k, p j * g j n))
theorem uplinkRate_def {K N : ℕ} : uplinkRate (K := K) (N := N) = fun B p g σsq k n ↦ B *
    Real.logb 2 (1 + p k * g k n / (σsq n + ∑ j ∈ Finset.univ.erase k, p j * g j n)) := by rfl
@[simp, grind =] theorem uplinkRate_apply {K N : ℕ} (B : ℝ) (p : Fin K → ℝ)
    (g : Fin K → Fin N → ℝ) (σsq : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    uplinkRate B p g σsq k n = B * Real.logb 2
      (1 + p k * g k n / (σsq n + ∑ j ∈ Finset.univ.erase k, p j * g j n)) := by rfl

/-- Strict positivity of `uplinkRate` under positive bandwidth, power, channel gain, and noise. -/
theorem uplinkRate_pos {K N : ℕ} {B : ℝ} {p : Fin K → ℝ} {g : Fin K → Fin N → ℝ}
    {σsq : Fin N → ℝ} {k : Fin K} {n : Fin N} (hB : 0 < B) (hpk : 0 < p k)
    (hgkn : 0 < g k n) (hσ : 0 < σsq n) (hp : ∀ j, 0 ≤ p j) (hg : ∀ j, 0 ≤ g j n) :
    0 < uplinkRate B p g σsq k n := by
  rw [uplinkRate_apply]
  exact mul_pos hB (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (div_pos (mul_pos hpk hgkn)
    (add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hg j))))))

/-- Parallel computation rate `F_{k,n}` of user `k`'s VM at BS `n`. -/
noncomputable def compRate {K N : ℕ} (f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  f k n * (1 + d n) ^ (1 - ∑ k' : Fin K, x k' n)
theorem compRate_def {K N : ℕ} : compRate (K := K) (N := N) =
    fun f d x k n ↦ f k n * (1 + d n) ^ (1 - ∑ k', x k' n) := by rfl
@[simp, grind =] theorem compRate_apply {K N : ℕ} (f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) :
    compRate f d x k n = f k n * (1 + d n) ^ (1 - ∑ k' : Fin K, x k' n) := by rfl

/-- Strict positivity of `compRate` under `0 < f k n` and `0 < d n`. -/
theorem compRate_pos {K N : ℕ} {f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {x : Fin K → Fin N → ℝ} {k : Fin K} {n : Fin N} (hf : 0 < f k n) (hd : 0 < d n) :
    0 < compRate f d x k n := mul_pos hf (Real.rpow_pos_of_pos (by linarith) _)

/-- Antitonicity of `compRate` in the total associated load `∑ k', x k' n`. -/
theorem compRate_antitone_load {K N : ℕ} {f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {x x' : Fin K → Fin N → ℝ} {k : Fin K} {n : Fin N} (hf : 0 ≤ f k n) (hd : 0 ≤ d n)
    (hsum : ∑ k' : Fin K, x k' n ≤ ∑ k' : Fin K, x' k' n) :
    compRate f d x' k n ≤ compRate f d x k n :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (sub_le_sub_left hsum 1)) hf

/-- Offloading rate `R_{k,n}` of user `k` at BS `n` for load vector `y`. -/
noncomputable def offloadRate {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  1 / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n)
theorem offloadRate_def {K N : ℕ} : offloadRate (K := K) (N := N) =
    fun r f d y k n ↦ 1 / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) := by rfl
@[simp, grind =] theorem offloadRate_apply {K N : ℕ} (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    offloadRate r f d y k n = ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n)⁻¹ := by
  simp [offloadRate]

/-- Harmonic-mean identity equating `offloadRate` at `∑ k', x k' n'` to `1/(1/r + 1/compRate)`. -/
theorem offloadRate_eq_harmonic {K N : ℕ} (r f : Fin K → Fin N → ℝ) {d : Fin N → ℝ}
    (x : Fin K → Fin N → ℝ) (k : Fin K) {n : Fin N} (hd : 0 ≤ d n) :
    offloadRate r f d (fun n' ↦ ∑ k', x k' n') k n = 1 / (1 / r k n + 1 / compRate f d x k n) := by
  have hp : (1 + d n) ^ ((∑ k', x k' n) - 1) = ((1 + d n) ^ (1 - ∑ k', x k' n))⁻¹ := by
    rw [← Real.rpow_neg (by linarith), neg_sub]
  simp only [offloadRate_apply, compRate_apply, one_div]
  rw [hp, mul_inv, mul_comm (f k n)⁻¹, div_eq_mul_inv]

/-- Strict positivity of `offloadRate` under `0 < r k n`, `0 < f k n`, `0 < d n`. -/
theorem offloadRate_pos {K N : ℕ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {y : Fin N → ℝ} {k : Fin K} {n : Fin N} (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n) :
    0 < offloadRate r f d y k n := by
  rw [offloadRate_apply, inv_pos]
  exact add_pos (inv_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf)

/-- Strict antitonicity of `offloadRate` in the server load `y n`. -/
theorem offloadRate_strictAnti_y {K N : ℕ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {k : Fin K} {n : Fin N} (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n)
    {y₁ y₂ : Fin N → ℝ} (hy : y₁ n < y₂ n) :
    offloadRate r f d y₂ k n < offloadRate r f d y₁ k n := by
  simp only [offloadRate_apply]
  exact inv_strictAnti₀ (add_pos (inv_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos
    (by linarith) _) hf)) (add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < 1 + d n) (sub_lt_sub_right hy 1)) hf))

/-- Antitonicity of `offloadRate` in the server load `y n`. -/
theorem offloadRate_antitone_y {K N : ℕ} {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    {k : Fin K} {n : Fin N} (hr : 0 < r k n) (hf : 0 < f k n) (hd : 0 < d n)
    {y₁ y₂ : Fin N → ℝ} (hy : y₁ n ≤ y₂ n) :
    offloadRate r f d y₂ k n ≤ offloadRate r f d y₁ k n := by
  rcases hy.eq_or_lt with h | h
  · simp only [offloadRate_apply, h, le_rfl]
  · exact (offloadRate_strictAnti_y hr hf hd h).le

/-- JMH migration cost `C_k` for user `k` from initial placement `x0` to `x`. -/
def jmhUserCost {K N : ℕ} (x0 x : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, ∑ j : Fin N, x0 k j * x k n * c k j n
theorem jmhUserCost_def {K N : ℕ} : jmhUserCost (K := K) (N := N) =
    fun x0 x c k ↦ ∑ n : Fin N, ∑ j : Fin N, x0 k j * x k n * c k j n := by rfl
@[simp, grind =] theorem jmhUserCost_apply {K N : ℕ} (x0 x : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (k : Fin K) :
    jmhUserCost x0 x c k = ∑ n : Fin N, ∑ j : Fin N, x0 k j * x k n * c k j n := by rfl

/-- Nonnegativity of `jmhUserCost` under nonnegative placements and migration costs. -/
theorem jmhUserCost_nonneg {K N : ℕ} {x0 x : Fin K → Fin N → ℝ}
    {c : Fin K → Fin N → Fin N → ℝ} {k : Fin K}
    (hx0 : ∀ j, 0 ≤ x0 k j) (hx : ∀ n, 0 ≤ x k n) (hc : ∀ j n, 0 ≤ c k j n) :
    0 ≤ jmhUserCost x0 x c k :=
  Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hx0 j) (hx n)) (hc j n)

/-- Vanishing of `jmhUserCost` when `x = x0`, `x0` is binary with row sum `≤ 1`,
and `c k j j = 0`. -/
theorem jmhUserCost_eq_zero_of_no_migration {K N : ℕ} {x0 x : Fin K → Fin N → ℝ}
    {c : Fin K → Fin N → Fin N → ℝ} {k : Fin K} (hx : x = x0)
    (hbin : ∀ j, x0 k j = 0 ∨ x0 k j = 1) (hsum : ∑ j, x0 k j ≤ 1) (hc : ∀ j, c k j j = 0) :
    jmhUserCost x0 x c k = 0 := by
  rw [hx, jmhUserCost_apply]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjn : j = n
  · subst hjn; simp [hc j]
  · rcases hbin j with h | h; · simp [h]
    rcases hbin n with h' | h'; · simp [h']
    have hnn : ∀ m, 0 ≤ x0 k m := fun m ↦ by rcases hbin m with hm | hm <;> linarith
    have hle := Finset.single_le_sum (fun m _ ↦ hnn m) (Finset.mem_erase.mpr ⟨hjn, mem_univ j⟩)
    have hadd := Finset.sum_erase_add Finset.univ (fun m ↦ x0 k m) (Finset.mem_univ n); linarith

/-! ### 2. Combinatorial JMH Problem `(P1)` -/

/-- Objective function of Problem `(P1)`. -/
noncomputable def p1Obj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ω k * ∑ n : Fin N, x k n * offloadRate r f d (fun n' ↦ ∑ k', x k' n') k n -
    lam * ∑ k : Fin K, jmhUserCost x0 x c k
theorem p1Obj_def {K N : ℕ} : p1Obj (K := K) (N := N) = fun ω r f d lam x0 c x ↦
    ∑ k, ω k * ∑ n, x k n * offloadRate r f d (fun n' ↦ ∑ k', x k' n') k n -
      lam * ∑ k, jmhUserCost x0 x c k := by rfl
@[simp, grind =] theorem p1Obj_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) : p1Obj ω r f d lam x0 c x = ∑ k : Fin K, ω k * ∑ n : Fin N,
        x k n * ((r k n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f k n)⁻¹ -
      lam * ∑ k : Fin K, ∑ n : Fin N, ∑ j : Fin N, x0 k j * x k n * c k j n := by simp [p1Obj]

/-- Feasibility predicate for Problem `(P1)`. -/
def IsP1Feasible {K N : ℕ} (M : Fin N → ℕ) (x : Fin K → Fin N → ℝ) : Prop :=
  (∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n ≤ (M n : ℝ)) ∧ ∀ k n, x k n = 0 ∨ x k n = 1
theorem isP1Feasible_def {K N : ℕ} (M : Fin N → ℕ) (x : Fin K → Fin N → ℝ) : IsP1Feasible M x =
    ((∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n ≤ (M n : ℝ)) ∧
      ∀ k n, x k n = 0 ∨ x k n = 1) := by rfl
@[simp, grind =] theorem isP1Feasible_iff {K N : ℕ} {M : Fin N → ℕ} {x : Fin K → Fin N → ℝ} :
    IsP1Feasible M x ↔ (∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n ≤ (M n : ℝ)) ∧
      ∀ k n, x k n = 0 ∨ x k n = 1 := Iff.rfl

/-- Feasible binary assignment set of Problem `(P1)`. -/
def p1FeasibleSet {K N : ℕ} (M : Fin N → ℕ) : Set (Fin K → Fin N → ℝ) := {x | IsP1Feasible M x}
theorem p1FeasibleSet_def {K N : ℕ} (M : Fin N → ℕ) :
    p1FeasibleSet (K := K) M = {x | IsP1Feasible M x} := by rfl
@[simp, grind =] theorem mem_p1FeasibleSet_iff {K N : ℕ} {M : Fin N → ℕ}
    {x : Fin K → Fin N → ℝ} : x ∈ p1FeasibleSet M ↔ IsP1Feasible M x := Iff.rfl

/-- Finiteness of `p1FeasibleSet`. -/
theorem p1FeasibleSet_finite (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    (p1FeasibleSet (K := K) M).Finite :=
  (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦
    (Set.finite_singleton (1 : ℝ)).insert 0).subset fun _ hx k n ↦ (isP1Feasible_iff.mp hx).2.2 k n

private theorem exists_isP1Feasible_of_le (K : ℕ) {N : ℕ} (M : Fin N → ℕ)
    (hKM : K ≤ ∑ n, M n) : ∃ x : Fin K → Fin N → ℝ, IsP1Feasible M x := by
  classical
  induction K generalizing M with
  | zero => exact ⟨Fin.elim0, fun k ↦ k.elim0, fun _ ↦ by simp, fun k ↦ k.elim0⟩
  | succ K ih =>
    obtain ⟨n₀, hMn₀⟩ : ∃ n₀ : Fin N, 0 < M n₀ := by
      by_contra h; push Not at h
      have h0 : ∑ n : Fin N, M n = 0 := Finset.sum_eq_zero fun n _ ↦ Nat.eq_zero_of_le_zero (h n)
      omega
    let M' : Fin N → ℕ := Function.update M n₀ (M n₀ - 1)
    have hsum' : (∑ n : Fin N, M' n) + 1 = ∑ n : Fin N, M n := by
      rw [← Finset.add_sum_erase Finset.univ M' (Finset.mem_univ n₀),
        ← Finset.add_sum_erase Finset.univ M (Finset.mem_univ n₀)]
      have hc : ∑ n ∈ Finset.univ.erase n₀, M' n = ∑ n ∈ Finset.univ.erase n₀, M n :=
        Finset.sum_congr rfl fun n hn ↦ Function.update_of_ne (Finset.ne_of_mem_erase hn) _ M
      simp only [M', Function.update_self] at hc ⊢; rw [hc]; omega
    obtain ⟨x', hrow', hcol', hbin'⟩ := ih M' (by omega)
    let rowLast : Fin N → ℝ := fun n ↦ if n = n₀ then 1 else 0
    refine ⟨Fin.snoc x' rowLast, fun k ↦ Fin.lastCases (by simp [rowLast])
      (fun k' ↦ by simp [hrow' k']) k, fun n ↦ ?_, fun k n ↦ Fin.lastCases (by
        rw [Fin.snoc_last]; dsimp [rowLast]; split_ifs <;> simp)
      (fun k' ↦ by rw [Fin.snoc_castSucc]; exact hbin' k' n) k⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp_rw [Fin.snoc_castSucc]
    by_cases hn : n = n₀
    · subst hn; have h0 := hcol' n; simp only [M', Function.update_self] at h0
      have hc : ((M n - 1 : ℕ) : ℝ) + 1 = M n := by rw [Nat.cast_sub hMn₀, Nat.cast_one]; ring
      simp only [rowLast, ↓reduceIte]; linarith
    · have h1 := hcol' n; simp only [M', Function.update_of_ne hn] at h1
      simp only [rowLast, hn, ↓reduceIte]; linarith

/-- Exact nonemptiness criterion for `p1FeasibleSet`. -/
theorem p1FeasibleSet_nonempty_iff (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    (p1FeasibleSet (K := K) M).Nonempty ↔ K ≤ ∑ n, M n := by
  refine ⟨?_, fun hKM ↦ exists_isP1Feasible_of_le K M hKM⟩
  rintro ⟨x, hrow, hcol, _⟩
  exact_mod_cast (calc (K : ℝ) = ∑ k : Fin K, ∑ n : Fin N, x k n := by simp [hrow]
    _ = ∑ n : Fin N, ∑ k : Fin K, x k n := Finset.sum_comm
    _ ≤ ∑ n : Fin N, (M n : ℝ) := Finset.sum_le_sum fun n _ ↦ hcol n
    _ = ((∑ n : Fin N, M n : ℕ) : ℝ) := by simp)

/-- Existence of an optimal binary solution to `(P1)` whenever `K ≤ ∑ n, M n`. -/
theorem exists_isMaxOn_p1Obj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    {M : Fin N → ℕ} (hKM : K ≤ ∑ n, M n) :
    ∃ x ∈ p1FeasibleSet (K := K) M, IsMaxOn (p1Obj ω r f d lam x0 c) (p1FeasibleSet M) x := by
  have hfin := p1FeasibleSet_finite K M
  obtain ⟨x, hxS, hxMax⟩ := Finset.exists_max_image hfin.toFinset (p1Obj ω r f d lam x0 c)
    (hfin.toFinset_nonempty.mpr ((p1FeasibleSet_nonempty_iff K M).mpr hKM))
  exact ⟨x, hfin.mem_toFinset.mp hxS, fun y hy ↦ hxMax y (hfin.mem_toFinset.mpr hy)⟩

/-! ### 3. Continuous Relaxation `(P1')` and Tightness -/

/-- Modified migration-cost coefficient `z_{k,n} = Z - lam * ∑ j, x0 k j * c k j n`. -/
def modCostCoeff {K N : ℕ} (lam : ℝ) (x0 : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (Z : ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  Z - lam * ∑ j : Fin N, x0 k j * c k j n
theorem modCostCoeff_def {K N : ℕ} : modCostCoeff (K := K) (N := N) =
    fun lam x0 c Z k n ↦ Z - lam * ∑ j, x0 k j * c k j n := by rfl
@[simp, grind =] theorem modCostCoeff_apply {K N : ℕ} (lam : ℝ) (x0 : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (Z : ℝ) (k : Fin K) (n : Fin N) :
    modCostCoeff lam x0 c Z k n = Z - lam * ∑ j : Fin N, x0 k j * c k j n := by rfl

/-- Nonnegativity of `modCostCoeff` when `Z` dominates the migration cost term. -/
theorem modCostCoeff_nonneg {K N : ℕ} {lam : ℝ} {x0 : Fin K → Fin N → ℝ}
    {c : Fin K → Fin N → Fin N → ℝ} {Z : ℝ} {k : Fin K} {n : Fin N}
    (hZ : lam * ∑ j : Fin N, x0 k j * c k j n ≤ Z) : 0 ≤ modCostCoeff lam x0 c Z k n :=
  sub_nonneg.mpr hZ

/-- Objective of the continuous relaxation `(P1')`. -/
noncomputable def p1RelaxedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, x k n * ω k / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) +
    ∑ k : Fin K, ∑ n : Fin N, x k n * z k n
theorem p1RelaxedObj_def {K N : ℕ} : p1RelaxedObj (K := K) (N := N) = fun ω r f d z x y ↦
    ∑ k, ∑ n, x k n * ω k / (1 / r k n + (1 + d n) ^ (y n - 1) / f k n) +
      ∑ k, ∑ n, x k n * z k n := by rfl
@[simp, grind =] theorem p1RelaxedObj_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : p1RelaxedObj ω r f d z x y =
    ∑ k : Fin K, ∑ n : Fin N, x k n * ω k / ((r k n)⁻¹ + (1 + d n) ^ (y n - 1) / f k n) +
      ∑ k : Fin K, ∑ n : Fin N, x k n * z k n := by simp [p1RelaxedObj]

private theorem p1RelaxedObj_eq_offloadRate {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) : p1RelaxedObj ω r f d z x y =
    ∑ k : Fin K, ∑ n : Fin N, x k n * ω k * offloadRate r f d y k n +
      ∑ k : Fin K, ∑ n : Fin N, x k n * z k n := by
  simp [p1RelaxedObj_apply, offloadRate_apply, div_eq_mul_inv]

/-- Feasibility predicate for the continuous relaxation `(P1')`. -/
def IsP1RelaxedFeasible {K N : ℕ} (M : Fin N → ℕ)
    (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) : Prop :=
  (∀ k, ∑ n, p.1 k n = 1) ∧ (∀ n, ∑ k, p.1 k n ≤ p.2 n) ∧
    (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧ (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ))
theorem isP1RelaxedFeasible_def {K N : ℕ} (M : Fin N → ℕ)
    (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) : IsP1RelaxedFeasible M p =
      ((∀ k, ∑ n, p.1 k n = 1) ∧ (∀ n, ∑ k, p.1 k n ≤ p.2 n) ∧
        (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧ (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ))) := by rfl
@[simp, grind =] theorem isP1RelaxedFeasible_iff {K N : ℕ} {M : Fin N → ℕ}
    {p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)} : IsP1RelaxedFeasible M p ↔
      (∀ k, ∑ n, p.1 k n = 1) ∧ (∀ n, ∑ k, p.1 k n ≤ p.2 n) ∧
        (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧ (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ)) := Iff.rfl

/-- Feasible set `ℱ` of the continuous relaxation `(P1')`. -/
def relaxedFeasSet {K N : ℕ} (M : Fin N → ℕ) : Set ((Fin K → Fin N → ℝ) × (Fin N → ℝ)) :=
  {p | IsP1RelaxedFeasible M p}
theorem relaxedFeasSet_def {K N : ℕ} (M : Fin N → ℕ) :
    relaxedFeasSet (K := K) M = {p | IsP1RelaxedFeasible M p} := by rfl
@[simp, grind =] theorem mem_relaxedFeasSet_iff {K N : ℕ} {M : Fin N → ℕ}
    {p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)} : p ∈ relaxedFeasSet M ↔ IsP1RelaxedFeasible M p :=
  Iff.rfl

/-- Embedding of `(P1)`-feasible binary assignments into `relaxedFeasSet`. -/
theorem mem_relaxedFeasSet_of_isP1Feasible {K N : ℕ} {M : Fin N → ℕ} {x : Fin K → Fin N → ℝ}
    (hx : x ∈ p1FeasibleSet M) : (x, fun n ↦ ∑ k, x k n) ∈ relaxedFeasSet M := by
  rcases (isP1Feasible_iff.mp hx) with ⟨hrow, hcol, hbin⟩
  have h01 : ∀ k n, 0 ≤ x k n ∧ x k n ≤ 1 := fun k n ↦ by
    rcases hbin k n with h | h <;> [simp [h]; simp [h]]
  refine ⟨hrow, fun _ ↦ le_rfl, h01, fun n ↦ ?_⟩
  dsimp only; exact ⟨Finset.sum_nonneg fun k _ ↦ (h01 k n).1, hcol n⟩

/-- Convexity of `relaxedFeasSet`. -/
theorem convex_relaxedFeasSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    Convex ℝ (relaxedFeasSet (K := K) M) := by
  rintro p₁ ⟨hrow₁, hload₁, hbox₁, hy₁⟩ p₂ ⟨hrow₂, hload₂, hbox₂, hy₂⟩ a b ha hb hab
  refine ⟨fun k ↦ ?_, fun n ↦ ?_, fun k n ↦ ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hrow₁ k, hrow₂ k, mul_one]; exact hab
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hload₁ n) ha)
      (mul_le_mul_of_nonneg_left (hload₂ n) hb)
  · exact add_nonneg (mul_nonneg ha (hbox₁ k n).1) (mul_nonneg hb (hbox₂ k n).1)
  · change a * p₁.1 k n + b * p₂.1 k n ≤ 1; nlinarith [(hbox₁ k n).2, (hbox₂ k n).2]
  · exact add_nonneg (mul_nonneg ha (hy₁ n).1) (mul_nonneg hb (hy₂ n).1)
  · change a * p₁.2 n + b * p₂.2 n ≤ (M n : ℝ); nlinarith [(hy₁ n).2, (hy₂ n).2]

/-- Closedness of `relaxedFeasSet`. -/
theorem isClosed_relaxedFeasSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    IsClosed (relaxedFeasSet (K := K) M) := by
  rw [show relaxedFeasSet (K := K) M =
      (⋂ k : Fin K, {p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) | ∑ n, p.1 k n = 1}) ∩
      (⋂ n : Fin N, {p | ∑ k, p.1 k n ≤ p.2 n}) ∩
      (⋂ k : Fin K, ⋂ n : Fin N, {p | 0 ≤ p.1 k n}) ∩
      (⋂ k : Fin K, ⋂ n : Fin N, {p | p.1 k n ≤ 1}) ∩
      (⋂ n : Fin N, {p | 0 ≤ p.2 n}) ∩ (⋂ n : Fin N, {p | p.2 n ≤ (M n : ℝ)}) by
    ext p; simp only [mem_relaxedFeasSet_iff, isP1RelaxedFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, forall_and]; tauto]
  exact (((((isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
      )).inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)

/-- Compactness of `relaxedFeasSet`. -/
theorem isCompact_relaxedFeasSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    IsCompact (relaxedFeasSet (K := K) M) :=
  ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset
    (isClosed_relaxedFeasSet K M) fun _ hp ↦ ⟨fun k _ n _ ↦ hp.2.2.1 k n, fun n _ ↦ hp.2.2.2 n⟩

/-- Nonemptiness of `relaxedFeasSet` when `K ≤ ∑ n, M n`. -/
theorem nonempty_relaxedFeasSet_of_le (K : ℕ) {N : ℕ} {M : Fin N → ℕ} (hKM : K ≤ ∑ n, M n) :
    (relaxedFeasSet (K := K) M).Nonempty :=
  let ⟨x, hx⟩ := (p1FeasibleSet_nonempty_iff K M).mpr hKM
  ⟨(x, fun n ↦ ∑ k, x k n), mem_relaxedFeasSet_of_isP1Feasible hx⟩

/-- Continuity of `p1RelaxedObj` under positive rates and degradation factors. -/
theorem continuous_p1RelaxedObj {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z : Fin K → Fin N → ℝ)
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p1RelaxedObj ω r f d z p.1 p.2) := by
  simp only [p1RelaxedObj_apply]
  have hterm : ∀ (k : Fin K) (n : Fin N),
      Continuous fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦
        p.1 k n * ω k / ((r k n)⁻¹ + (1 + d n) ^ (p.2 n - 1) / f k n) := fun k n ↦
    Continuous.div (by fun_prop) (Continuous.add continuous_const (Continuous.div
      (Continuous.rpow continuous_const (by fun_prop)
        fun _ ↦ Or.inl (ne_of_gt (by linarith [hd n]))) continuous_const fun _ ↦ (hf k n).ne'))
      fun p ↦ ne_of_gt (add_pos (inv_pos.mpr (hr k n))
        (div_pos (Real.rpow_pos_of_pos (by linarith [hd n]) _) (hf k n)))
  fun_prop

/-- Global attainment of `(P1')` under positive parameters and `K ≤ ∑ n, M n`. -/
theorem exists_isMaxOn_p1RelaxedObj {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z : Fin K → Fin N → ℝ) {M : Fin N → ℕ}
    (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hKM : K ≤ ∑ n, M n) :
    ∃ p ∈ relaxedFeasSet (K := K) M,
      IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) p :=
  (isCompact_relaxedFeasSet K M).exists_isMaxOn (nonempty_relaxedFeasSet_of_le K hKM)
    (continuous_p1RelaxedObj ω z hr hf hd).continuousOn

/-- Shift identity linking `(P1)` and `(P1')` along `y n = ∑ k, x k n` when row sums equal `1`. -/
theorem p1Obj_add_eq_p1RelaxedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (Z : ℝ) {x : Fin K → Fin N → ℝ} (hx : ∀ k, ∑ n, x k n = 1) :
    p1Obj ω r f d lam x0 c x + (K : ℝ) * Z =
      p1RelaxedObj ω r f d (modCostCoeff lam x0 c Z) x (fun n ↦ ∑ k, x k n) := by
  rw [p1Obj_apply, p1RelaxedObj_apply]
  have h1 : ∑ k : Fin K, ω k * ∑ n : Fin N,
        x k n * ((r k n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f k n)⁻¹ =
      ∑ k : Fin K, ∑ n : Fin N,
        x k n * ω k / ((r k n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f k n) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [div_eq_mul_inv]; ring
  have h2 : ∑ k : Fin K, ∑ n : Fin N, x k n * modCostCoeff lam x0 c Z k n =
      (K : ℝ) * Z - lam * ∑ k : Fin K, ∑ n : Fin N, ∑ j : Fin N, x0 k j * x k n * c k j n := by
    simp only [modCostCoeff_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Tightening `y` to `∑ k, x k n` does not decrease `p1RelaxedObj`. -/
theorem p1RelaxedObj_le_p1Obj_add {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (Z : ℝ) {M : Fin N → ℕ} {x : Fin K → Fin N → ℝ} {y : Fin N → ℝ}
    (hxy : (x, y) ∈ relaxedFeasSet M) (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n)
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) :
    p1RelaxedObj ω r f d (modCostCoeff lam x0 c Z) x y ≤
      p1Obj ω r f d lam x0 c x + (K : ℝ) * Z := by
  rcases (isP1RelaxedFeasible_iff.mp hxy) with ⟨hrow, hload, h01, _⟩
  rw [p1Obj_add_eq_p1RelaxedObj ω r f d lam x0 c Z hrow,
    p1RelaxedObj_eq_offloadRate, p1RelaxedObj_eq_offloadRate]
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (offloadRate_antitone_y (hr k n) (hf k n) (hd n) (hload n))
      (mul_nonneg (h01 k n).1 (hω k))) le_rfl

/-- Upper bound of `(P1)` by the optimal value of `(P1')`. -/
theorem p1Obj_le_p1RelaxedObj {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (Z : ℝ) {M : Fin N → ℕ} {x : Fin K → Fin N → ℝ}
    {pStar : (Fin K → Fin N → ℝ) × (Fin N → ℝ)} (hx : x ∈ p1FeasibleSet M)
    (hpStar : IsMaxOn (fun p ↦ p1RelaxedObj ω r f d (modCostCoeff lam x0 c Z) p.1 p.2)
      (relaxedFeasSet M) pStar) :
    p1Obj ω r f d lam x0 c x + (K : ℝ) * Z ≤
      p1RelaxedObj ω r f d (modCostCoeff lam x0 c Z) pStar.1 pStar.2 := by
  rw [p1Obj_add_eq_p1RelaxedObj ω r f d lam x0 c Z (isP1Feasible_iff.mp hx).1]
  exact hpStar (mem_relaxedFeasSet_of_isP1Feasible hx)

/-- Necessary equality `∑ k, xStar k n = yStar n` whenever `∃ k, 0 < xStar k n * ω k`. -/
theorem eq_sum_col_of_isMaxOn_p1RelaxedObj {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} {z : Fin K → Fin N → ℝ} {M : Fin N → ℕ}
    (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    {xStar : Fin K → Fin N → ℝ} {yStar : Fin N → ℝ} (hmem : (xStar, yStar) ∈ relaxedFeasSet M)
    (hmax : IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar))
    {n : Fin N} (hpos : ∃ k, 0 < xStar k n * ω k) : ∑ k, xStar k n = yStar n := by
  classical
  rcases (isP1RelaxedFeasible_iff.mp hmem) with ⟨hrow, hload, h01, hy⟩
  refine le_antisymm (hload n) ?_; by_contra hlt
  have hstrict : ∑ k, xStar k n < yStar n := lt_of_not_ge hlt
  let y' : Fin N → ℝ := Function.update yStar n (∑ k, xStar k n)
  have hmem' : (xStar, y') ∈ relaxedFeasSet M := ⟨hrow,
    fun n' ↦ by by_cases hn : n' = n <;> simp [y', hn, hload n'], h01, fun n' ↦ by
      by_cases hn : n' = n
      · subst hn; simp only [y', Function.update_self]
        exact ⟨Finset.sum_nonneg fun k _ ↦ (h01 k n').1, hstrict.le.trans (hy n').2⟩
      · simp [y', hn, hy n']⟩
  have hle_n : ∀ n', y' n' ≤ yStar n' := fun n' ↦ by
    by_cases hn : n' = n <;> simp [y', hn, hstrict.le]
  have hltObj : p1RelaxedObj ω r f d z xStar yStar < p1RelaxedObj ω r f d z xStar y' := by
    simp only [p1RelaxedObj_eq_offloadRate]
    refine add_lt_add_of_lt_of_le ?_ le_rfl
    rw [Finset.sum_comm (f := fun k n' ↦ xStar k n' * ω k * offloadRate r f d yStar k n'),
      Finset.sum_comm (f := fun k n' ↦ xStar k n' * ω k * offloadRate r f d y' k n')]
    obtain ⟨k₀, hk₀⟩ := hpos
    exact Finset.sum_lt_sum (fun n' _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (offloadRate_antitone_y (hr k n') (hf k n') (hd n') (hle_n n'))
      (mul_nonneg (h01 k n').1 (hω k))) ⟨n, Finset.mem_univ n, Finset.sum_lt_sum (fun k _ ↦
        mul_le_mul_of_nonneg_left (offloadRate_antitone_y (hr k n) (hf k n) (hd n) (hle_n n))
          (mul_nonneg (h01 k n).1 (hω k))) ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
        (offloadRate_strictAnti_y (hr k₀ n) (hf k₀ n) (hd n) (by simp [y', hstrict])) hk₀⟩⟩
  exact hltObj.not_ge (hmax hmem')

/-- Existence of an optimal solution `(xStar, yStar)` to `(P1')` with `∑ k, xStar k n = yStar n`. -/
theorem exists_eq_sum_col_isMaxOn_p1RelaxedObj {K N : ℕ} {ω : Fin K → ℝ}
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} (z : Fin K → Fin N → ℝ) {M : Fin N → ℕ}
    (hω : ∀ k, 0 ≤ ω k) (hr : ∀ k n, 0 < r k n) (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n)
    (hKM : K ≤ ∑ n, M n) :
    ∃ xStar yStar, (xStar, yStar) ∈ relaxedFeasSet (K := K) M ∧
      IsMaxOn (fun p ↦ p1RelaxedObj ω r f d z p.1 p.2) (relaxedFeasSet M) (xStar, yStar) ∧
      ∀ n, ∑ k, xStar k n = yStar n := by
  obtain ⟨⟨xStar, y0⟩, ⟨hrow, hload, h01, hy0⟩, hmax⟩ :=
    exists_isMaxOn_p1RelaxedObj ω z hr hf hd hKM
  have hmemStar : (xStar, fun n ↦ ∑ k, xStar k n) ∈ relaxedFeasSet M := by
    refine ⟨hrow, fun _ ↦ le_rfl, h01, fun n ↦ ?_⟩; dsimp only
    exact ⟨Finset.sum_nonneg fun k _ ↦ (h01 k n).1, (hload n).trans (hy0 n).2⟩
  refine ⟨xStar, fun n ↦ ∑ k, xStar k n, hmemStar, fun p hp ↦ (hmax hp).trans ?_, fun _ ↦ rfl⟩
  simp only [p1RelaxedObj_eq_offloadRate]
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (offloadRate_antitone_y (hr k n) (hf k n) (hd n) (hload n))
      (mul_nonneg (h01 k n).1 (hω k))) le_rfl

/-! ### 4. Fixed-Load Problem `(P3)` Setup -/

/-- Feasible integer server-load set `𝒴`. -/
def intLoadFeasSet {N : ℕ} (M : Fin N → ℕ) (K : ℕ) : Set (Fin N → ℤ) :=
  {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ)}
theorem intLoadFeasSet_def {N : ℕ} (M : Fin N → ℕ) (K : ℕ) :
    intLoadFeasSet M K = {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ)} := by rfl
@[simp, grind =] theorem mem_intLoadFeasSet_iff {N : ℕ} {M : Fin N → ℕ} {K : ℕ} {y : Fin N → ℤ} :
    y ∈ intLoadFeasSet M K ↔ (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ) := Iff.rfl

/-- Finiteness of `intLoadFeasSet`. -/
theorem intLoadFeasSet_finite {N : ℕ} (M : Fin N → ℕ) (K : ℕ) : (intLoadFeasSet M K).Finite :=
  (Set.Finite.pi' fun n ↦ Set.finite_Icc 0 (M n : ℤ)).subset fun _ hy n ↦
    (mem_intLoadFeasSet_iff.mp hy).1 n

/-- Pre-computed linear weight `u_{k,n}(y_n)` for Problem `(P3)`. -/
noncomputable def p3Coeff {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (y : Fin N → ℤ) (k : Fin K) (n : Fin N) : ℝ :=
  ω k / (1 / r k n + (1 + d n) ^ ((y n : ℝ) - 1) / f k n) - lam * ∑ j : Fin N, x0 k j * c k j n
theorem p3Coeff_def {K N : ℕ} : p3Coeff (K := K) (N := N) = fun ω r f d lam x0 c y k n ↦
    ω k / (1 / r k n + (1 + d n) ^ ((y n : ℝ) - 1) / f k n) -
      lam * ∑ j : Fin N, x0 k j * c k j n := by rfl
@[simp, grind =] theorem p3Coeff_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (y : Fin N → ℤ) (k : Fin K) (n : Fin N) : p3Coeff ω r f d lam x0 c y k n =
    ω k / ((r k n)⁻¹ + (1 + d n) ^ ((y n : ℝ) - 1) / f k n) -
      lam * ∑ j : Fin N, x0 k j * c k j n := by simp [p3Coeff]

/-- Feasibility predicate for Problem `(P3)`. -/
def IsP3Feasible {K N : ℕ} (y : Fin N → ℤ) (x : Fin K → Fin N → ℝ) : Prop :=
  (∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n = (y n : ℝ)) ∧ ∀ k n, x k n = 0 ∨ x k n = 1
theorem isP3Feasible_def {K N : ℕ} (y : Fin N → ℤ) (x : Fin K → Fin N → ℝ) : IsP3Feasible y x =
    ((∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n = (y n : ℝ)) ∧
      ∀ k n, x k n = 0 ∨ x k n = 1) := by rfl
@[simp, grind =] theorem isP3Feasible_iff {K N : ℕ} {y : Fin N → ℤ} {x : Fin K → Fin N → ℝ} :
    IsP3Feasible y x ↔ (∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n = (y n : ℝ)) ∧
      ∀ k n, x k n = 0 ∨ x k n = 1 := Iff.rfl

/-- Continuous-relaxation feasibility predicate for `(P3)`. -/
def IsP3RelaxedFeasible {K N : ℕ} (y : Fin N → ℤ) (x : Fin K → Fin N → ℝ) : Prop :=
  (∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n = (y n : ℝ)) ∧ ∀ k n, 0 ≤ x k n ∧ x k n ≤ 1
theorem isP3RelaxedFeasible_def {K N : ℕ} (y : Fin N → ℤ) (x : Fin K → Fin N → ℝ) :
    IsP3RelaxedFeasible y x = ((∀ k, ∑ n, x k n = 1) ∧ (∀ n, ∑ k, x k n = (y n : ℝ)) ∧
      ∀ k n, 0 ≤ x k n ∧ x k n ≤ 1) := by rfl
@[simp, grind =] theorem isP3RelaxedFeasible_iff {K N : ℕ} {y : Fin N → ℤ}
    {x : Fin K → Fin N → ℝ} : IsP3RelaxedFeasible y x ↔ (∀ k, ∑ n, x k n = 1) ∧
      (∀ n, ∑ k, x k n = (y n : ℝ)) ∧ ∀ k n, 0 ≤ x k n ∧ x k n ≤ 1 := Iff.rfl

/-- Any `(P3)`-feasible assignment for `y ∈ intLoadFeasSet M K` is `(P1)`-feasible. -/
theorem isP1Feasible_of_isP3Feasible {K N : ℕ} {M : Fin N → ℕ} {y : Fin N → ℤ}
    {x : Fin K → Fin N → ℝ} (hy : y ∈ intLoadFeasSet M K) (hx : IsP3Feasible y x) :
    IsP1Feasible M x :=
  ⟨hx.1, fun n ↦ by rw [hx.2.1 n]; exact_mod_cast (hy.1 n).2, hx.2.2⟩

/-- Every `(P1)`-feasible assignment induces `y ∈ intLoadFeasSet M K` making `x` `(P3)`-feasible. -/
theorem exists_intLoad_isP3Feasible_of_isP1Feasible {K N : ℕ} {M : Fin N → ℕ}
    {x : Fin K → Fin N → ℝ} (hx : IsP1Feasible M x) :
    ∃ y ∈ intLoadFeasSet M K, IsP3Feasible y x := by
  classical
  rcases (isP1Feasible_iff.mp hx) with ⟨hrow, hcol, hbin⟩
  let y : Fin N → ℤ := fun n ↦ ∑ k : Fin K, if x k n = 1 then (1 : ℤ) else 0
  have hycast : ∀ n, (y n : ℝ) = ∑ k, x k n := fun n ↦ by
    simp only [y, Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rcases hbin k n with h | h <;> simp [h]
  refine ⟨y, ⟨fun n ↦ ⟨Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num,
    by exact_mod_cast (by rw [hycast n]; exact hcol n : (y n : ℝ) ≤ (M n : ℝ))⟩,
    by exact_mod_cast (calc ((∑ n, y n : ℤ) : ℝ) = ∑ n, ∑ k, x k n := by simp [hycast]
        _ = ∑ k, ∑ n, x k n := Finset.sum_comm
        _ = (K : ℝ) := by simp [hrow])⟩, ⟨hrow, fun n ↦ (hycast n).symm, hbin⟩⟩

/-- Exact nonemptiness criterion for `intLoadFeasSet`. -/
theorem intLoadFeasSet_nonempty_iff {N : ℕ} (M : Fin N → ℕ) (K : ℕ) :
    (intLoadFeasSet M K).Nonempty ↔ K ≤ ∑ n, M n := by
  refine ⟨?_, fun hKM ↦ ?_⟩
  · rintro ⟨y, hyb, hsum⟩
    exact_mod_cast (calc (K : ℤ) = ∑ n : Fin N, y n := hsum.symm
      _ ≤ ∑ n : Fin N, (M n : ℤ) := Finset.sum_le_sum fun n _ ↦ (hyb n).2
      _ = ((∑ n : Fin N, M n : ℕ) : ℤ) := by simp)
  · obtain ⟨x, hx⟩ := (p1FeasibleSet_nonempty_iff K M).mpr hKM
    obtain ⟨y, hy, _⟩ := exists_intLoad_isP3Feasible_of_isP1Feasible hx; exact ⟨y, hy⟩

/-- Objective equivalence between `(P1)` and `(P3)` for any `(P3)`-feasible assignment `x`. -/
theorem p1Obj_eq_p3Obj_of_isP3Feasible {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    {y : Fin N → ℤ} {x : Fin K → Fin N → ℝ} (hx : IsP3Feasible y x) : p1Obj ω r f d lam x0 c x =
    ∑ k : Fin K, ∑ n : Fin N, x k n * p3Coeff ω r f d lam x0 c y k n := by
  rw [p1Obj_apply]; simp only [p3Coeff_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [(isP3Feasible_iff.mp hx).2.1 n, div_eq_mul_inv]; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 5. Concrete `K = 2, N = 2` Non-Vacuity Witnesses -/

/-- Concrete `K = 2, N = 2` witness verifying `uplinkRate > 0`, `compRate > 0`, `offloadRate > 0`,
`IsP1Feasible`, `IsP1RelaxedFeasible`, and `IsP3Feasible`. -/
theorem sampleTwoCell_nonvacuity :
    let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
    let g : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 2 else 1
    let σsq : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 4 else 2
    let d : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 / 2 : ℝ) else 1
    let M : Fin 2 → ℕ := fun _ ↦ 1
    let x : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k ≠ n then 1 else 0
    let xFrac : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let r := uplinkRate 10 p g σsq
    (∀ k n, 0 < r k n) ∧ (∀ k n, 0 < compRate f d x k n) ∧
      (∀ k n, 0 < offloadRate r f d (fun n' ↦ ∑ k', x k' n') k n) ∧
      IsP1Feasible M x ∧ IsP1RelaxedFeasible M (x, fun n ↦ ∑ k, x k n) ∧
      IsP3Feasible (fun _ ↦ (1 : ℤ)) x ∧
      IsP1RelaxedFeasible M (xFrac, fun _ ↦ (1 : ℝ)) ∧ ¬ IsP1Feasible M xFrac := by
  intro p g σsq f d M x xFrac r
  have hr : ∀ k n, 0 < r k n := fun k n ↦ uplinkRate_pos (by norm_num)
    (by fin_cases k <;> norm_num [p]) (by fin_cases k <;> fin_cases n <;> norm_num [g])
    (by norm_num [σsq]) (fun j ↦ by fin_cases j <;> norm_num [p])
    (fun j ↦ by fin_cases j <;> fin_cases n <;> norm_num [g])
  have hf : ∀ k n, 0 < f k n := fun k n ↦ by fin_cases k <;> fin_cases n <;> norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  have hxP1 : IsP1Feasible M x := ⟨fun k ↦ by fin_cases k <;> norm_num [x, Fin.sum_univ_two],
    fun n ↦ by fin_cases n <;> norm_num [x, M, Fin.sum_univ_two],
    fun k n ↦ by fin_cases k <;> fin_cases n <;> simp [x]⟩
  refine ⟨hr, fun k n ↦ compRate_pos (hf k n) (hd n),
    fun k n ↦ offloadRate_pos (hr k n) (hf k n) (hd n),
    hxP1, mem_relaxedFeasSet_of_isP1Feasible hxP1,
    ⟨hxP1.1, fun n ↦ by fin_cases n <;> norm_num [x, Fin.sum_univ_two], hxP1.2.2⟩,
    ⟨fun _ ↦ by norm_num [xFrac, Fin.sum_univ_two],
      fun _ ↦ by norm_num [xFrac, Fin.sum_univ_two], fun _ _ ↦ by norm_num [xFrac],
      fun _ ↦ by norm_num [M]⟩,
    fun h ↦ by have h00 := (isP1Feasible_iff.mp h).2.2 0 0; norm_num [xFrac] at h00⟩

end Papers.arxiv_2102_03036
