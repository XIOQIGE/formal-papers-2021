module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Feasibility for Linear Programs (`SA¹` and `BLP`)

Proves via Fourier-Motzkin elimination that any finite system of linear inequalities with
rational coefficients that is feasible over `ℝ` admits a rational solution over `ℚ`. As
consequences, feasible `SA¹(A, B)` and `BLP(A, B)` systems admit rational solutions with a
common positive integer denominator `m`.
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Fourier-Motzkin Elimination for Rational Linear Inequalities -/

private theorem exists_min_of_nonempty_list {α : Type*} (l : List α) (hl : l ≠ [])
    (f : α → ℚ) : ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a, List.mem_cons_self, fun y hy ↦ by simp only [List.mem_singleton] at hy; rw [hy]⟩
    | cons b t' =>
      obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil b t')
      by_cases h : f a ≤ f m
      · refine ⟨a, List.mem_cons_self, fun y hy ↦ ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact le_rfl
        · exact h.trans (hmin y hy')
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy ↦ ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact le_of_not_ge h
        · exact hmin y hy'

private theorem exists_max_of_nonempty_list {α : Type*} (l : List α) (hl : l ≠ [])
    (f : α → ℚ) : ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  obtain ⟨x, hx, hmin⟩ := exists_min_of_nonempty_list l hl (fun a ↦ -f a)
  exact ⟨x, hx, fun y hy ↦ by linarith [hmin y hy]⟩

/-- Any finite list of linear inequalities with rational coefficients that is feasible over `ℝ`
is also feasible over `ℚ`. -/
theorem exists_rat_of_exists_real_ineqList :
    ∀ (n : ℕ) (ineqs : List ((Fin n → ℚ) × ℚ)),
      (∃ x : Fin n → ℝ, ∀ p ∈ ineqs, ∑ j : Fin n, (p.1 j : ℝ) * x j ≤ (p.2 : ℝ)) →
      ∃ q : Fin n → ℚ, ∀ p ∈ ineqs, ∑ j : Fin n, p.1 j * q j ≤ p.2
  | 0, ineqs, ⟨_, hx⟩ => by
    refine ⟨Fin.elim0, fun p hp ↦ ?_⟩
    have h0 := hx p hp
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0 ⊢
    exact_mod_cast h0
  | n + 1, ineqs, ⟨x, hx⟩ => by
    let tail : (Fin (n + 1) → ℚ) → (Fin n → ℚ) := fun f j ↦ f j.succ
    let pos := ineqs.filter (fun p ↦ decide (0 < p.1 0))
    let neg := ineqs.filter (fun p ↦ decide (p.1 0 < 0))
    let zero := ineqs.filter (fun p ↦ decide (p.1 0 = 0))
    let zeroReduced : List ((Fin n → ℚ) × ℚ) := zero.map (fun p ↦ (tail p.1, p.2))
    let pairReduced : List ((Fin n → ℚ) × ℚ) :=
      pos.flatMap fun p ↦ neg.map fun q ↦
        (fun j ↦ (-q.1 0) * tail p.1 j + p.1 0 * tail q.1 j,
          (-q.1 0) * p.2 + p.1 0 * q.2)
    let ineqs' := zeroReduced ++ pairReduced
    have hreal' : ∃ x' : Fin n → ℝ, ∀ r ∈ ineqs',
        ∑ j : Fin n, (r.1 j : ℝ) * x' j ≤ (r.2 : ℝ) := by
      refine ⟨fun j ↦ x j.succ, fun r hr ↦ ?_⟩
      rcases List.mem_append.1 hr with hz | hpq
      · rcases List.mem_map.1 hz with ⟨p, hp, rfl⟩
        have hp_mem : p ∈ ineqs := (List.mem_filter.1 hp).1
        have hp0 : p.1 0 = 0 := of_decide_eq_true (List.mem_filter.1 hp).2
        have hpx := hx p hp_mem
        rw [Fin.sum_univ_succ] at hpx
        simp only [hp0, Rat.cast_zero, zero_mul, zero_add] at hpx
        exact hpx
      · rcases List.mem_flatMap.1 hpq with ⟨p, hp, hq'⟩
        rcases List.mem_map.1 hq' with ⟨q, hq, rfl⟩
        have hp_mem : p ∈ ineqs := (List.mem_filter.1 hp).1
        have hp0 : (0 : ℚ) < p.1 0 := of_decide_eq_true (List.mem_filter.1 hp).2
        have hq_mem : q ∈ ineqs := (List.mem_filter.1 hq).1
        have hq0 : q.1 0 < (0 : ℚ) := of_decide_eq_true (List.mem_filter.1 hq).2
        have hp0R : (0 : ℝ) < (p.1 0 : ℝ) := by exact_mod_cast hp0
        have hq0R : (0 : ℝ) < -(q.1 0 : ℝ) := by
          have : (q.1 0 : ℝ) < 0 := by exact_mod_cast hq0
          linarith
        have hpx := hx p hp_mem
        have hqx := hx q hq_mem
        rw [Fin.sum_univ_succ] at hpx hqx
        have hcomb : (-(q.1 0 : ℝ)) * ((p.1 0 : ℝ) * x 0 +
              ∑ j : Fin n, (p.1 j.succ : ℝ) * x j.succ) +
            (p.1 0 : ℝ) * ((q.1 0 : ℝ) * x 0 +
              ∑ j : Fin n, (q.1 j.succ : ℝ) * x j.succ) ≤
            (-(q.1 0 : ℝ)) * (p.2 : ℝ) + (p.1 0 : ℝ) * (q.2 : ℝ) := by
          nlinarith
        have hlhs : ∑ j : Fin n,
            (((-q.1 0) * tail p.1 j + p.1 0 * tail q.1 j : ℚ) : ℝ) * x j.succ =
            (-(q.1 0 : ℝ)) * (∑ j : Fin n, (p.1 j.succ : ℝ) * x j.succ) +
              (p.1 0 : ℝ) * (∑ j : Fin n, (q.1 j.succ : ℝ) * x j.succ) := by
          simp only [tail, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hrhs : (((-q.1 0) * p.2 + p.1 0 * q.2 : ℚ) : ℝ) =
            (-(q.1 0 : ℝ)) * (p.2 : ℝ) + (p.1 0 : ℝ) * (q.2 : ℝ) := by
          push_cast; ring
        rw [hlhs, hrhs]
        linarith
    obtain ⟨q', hq'⟩ := exists_rat_of_exists_real_ineqList n ineqs' hreal'
    let bound : ((Fin (n + 1) → ℚ) × ℚ) → ℚ :=
      fun p ↦ (p.2 - ∑ j : Fin n, tail p.1 j * q' j) / p.1 0
    have hLU : ∀ p ∈ pos, ∀ q ∈ neg, bound q ≤ bound p := by
      intro p hp q hq
      have hp0 : (0 : ℚ) < p.1 0 := of_decide_eq_true (List.mem_filter.1 hp).2
      have hq0 : q.1 0 < (0 : ℚ) := of_decide_eq_true (List.mem_filter.1 hq).2
      have hmem : (fun j ↦ (-q.1 0) * tail p.1 j + p.1 0 * tail q.1 j,
          (-q.1 0) * p.2 + p.1 0 * q.2) ∈ ineqs' :=
        List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨q, hq, rfl⟩⟩))
      have hpair := hq' _ hmem
      have hsum : ∑ j : Fin n, ((-q.1 0) * tail p.1 j + p.1 0 * tail q.1 j) * q' j =
          (-q.1 0) * (∑ j : Fin n, tail p.1 j * q' j) +
            p.1 0 * (∑ j : Fin n, tail q.1 j * q' j) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hsum] at hpair
      dsimp only [bound]
      have hnq0 : 0 < -q.1 0 := by linarith
      have hdiff : 0 ≤ (p.2 - ∑ j, tail p.1 j * q' j) * (-q.1 0) +
          (q.2 - ∑ j, tail q.1 j * q' j) * p.1 0 := by linarith
      have hprod_pos : 0 < p.1 0 * (-q.1 0) := mul_pos hp0 hnq0
      have hqne : q.1 0 ≠ 0 := ne_of_lt hq0
      have hpne : p.1 0 ≠ 0 := ne_of_gt hp0
      have hsub : 0 ≤ (p.2 - ∑ j, tail p.1 j * q' j) / p.1 0 -
          (q.2 - ∑ j, tail q.1 j * q' j) / q.1 0 := by
        have hident : (p.2 - ∑ j, tail p.1 j * q' j) / p.1 0 -
            (q.2 - ∑ j, tail q.1 j * q' j) / q.1 0 =
            ((p.2 - ∑ j, tail p.1 j * q' j) * (-q.1 0) +
              (q.2 - ∑ j, tail q.1 j * q' j) * p.1 0) / (p.1 0 * (-q.1 0)) := by
          field_simp [hpne, hqne]
          ring
        rw [hident]
        exact div_nonneg hdiff (le_of_lt hprod_pos)
      linarith
    have hq0_exists : ∃ q0 : ℚ,
        (∀ p ∈ pos, q0 ≤ bound p) ∧ (∀ q ∈ neg, bound q ≤ q0) := by
      by_cases hpos : pos = []
      · by_cases hneg : neg = []
        · exact ⟨0, by simp [hpos], by simp [hneg]⟩
        · obtain ⟨qstar, hqstar, hmax⟩ := exists_max_of_nonempty_list neg hneg bound
          exact ⟨bound qstar, by simp [hpos], hmax⟩
      · obtain ⟨pstar, hpstar, hmin⟩ := exists_min_of_nonempty_list pos hpos bound
        exact ⟨bound pstar, hmin, fun q hq ↦ hLU pstar hpstar q hq⟩
    obtain ⟨q0, hq0_pos, hq0_neg⟩ := hq0_exists
    refine ⟨Fin.cons q0 q', fun p hp ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (p.1 0) 0 with hlt | heq | hgt
    · have hpneg : p ∈ neg := List.mem_filter.2 ⟨hp, decide_eq_true hlt⟩
      have hb := hq0_neg p hpneg
      dsimp only [bound] at hb
      have hnq0 : 0 < -p.1 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hb (le_of_lt hnq0)
      have hpne : p.1 0 ≠ 0 := ne_of_lt hlt
      have hident : (-p.1 0) * ((p.2 - ∑ j : Fin n, tail p.1 j * q' j) / p.1 0) =
          -(p.2 - ∑ j : Fin n, tail p.1 j * q' j) := by
        field_simp [hpne]
      rw [hident] at hmul
      dsimp only [tail] at hmul
      linarith
    · have hpzero : p ∈ zero := List.mem_filter.2 ⟨hp, decide_eq_true heq⟩
      have hmem : (tail p.1, p.2) ∈ ineqs' :=
        List.mem_append.2 (.inl (List.mem_map.2 ⟨p, hpzero, rfl⟩))
      have hz := hq' _ hmem
      simp only [heq, zero_mul, zero_add]
      exact hz
    · have hppos : p ∈ pos := List.mem_filter.2 ⟨hp, decide_eq_true hgt⟩
      have hb := hq0_pos p hppos
      dsimp only [bound] at hb
      have hmul := (le_div_iff₀ hgt).1 hb
      dsimp only [tail] at hmul
      linarith

/-- Finite-type version of rational LP feasibility: a finite system of linear inequalities with
rational coefficients over a `Fintype` variable set is feasible over `ℚ` whenever it is feasible
over `ℝ`. -/
theorem exists_rat_of_exists_real_ineq {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : κ → ι → ℚ) (b : κ → ℚ)
    (hreal : ∃ x : ι → ℝ, ∀ k : κ, ∑ i : ι, (A k i : ℝ) * x i ≤ (b k : ℝ)) :
    ∃ q : ι → ℚ, ∀ k : κ, ∑ i : ι, A k i * q i ≤ b k := by
  have _ : Fintype κ := Fintype.ofFinite κ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ineqs : List ((Fin (Fintype.card ι) → ℚ) × ℚ) :=
    (Finset.univ : Finset κ).toList.map fun k ↦ (fun j ↦ A k (e.symm j), b k)
  obtain ⟨x, hx⟩ := hreal
  have hreal' : ∃ y : Fin (Fintype.card ι) → ℝ, ∀ p ∈ ineqs,
      ∑ j : Fin (Fintype.card ι), (p.1 j : ℝ) * y j ≤ (p.2 : ℝ) := by
    refine ⟨fun j ↦ x (e.symm j), fun p hp ↦ ?_⟩
    rcases List.mem_map.1 hp with ⟨k, _, rfl⟩
    dsimp only
    have hsum : ∑ j : Fin (Fintype.card ι), (A k (e.symm j) : ℝ) * x (e.symm j) =
        ∑ i : ι, (A k i : ℝ) * x i :=
      Equiv.sum_comp e.symm (fun i ↦ (A k i : ℝ) * x i)
    rw [hsum]
    exact hx k
  obtain ⟨q', hq'⟩ := exists_rat_of_exists_real_ineqList (Fintype.card ι) ineqs hreal'
  refine ⟨fun i ↦ q' (e i), fun k ↦ ?_⟩
  have hmem : (fun j ↦ A k (e.symm j), b k) ∈ ineqs :=
    List.mem_map.2 ⟨k, Finset.mem_toList.2 (Finset.mem_univ k), rfl⟩
  have hk := hq' _ hmem
  dsimp only at hk
  have hsum : ∑ j : Fin (Fintype.card ι), A k (e.symm j) * q' j =
      ∑ i : ι, A k i * q' (e i) := by
    rw [← Equiv.sum_comp e.symm (fun i ↦ A k i * q' (e i))]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [← hsum]
  exact hk

/-- Given nonnegative rational numbers indexed by a finite type, there is a common positive
natural denominator clearing all fractions to natural numbers. -/
theorem exists_nat_common_den {ι : Type*} [Finite ι] (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ (m : ℕ) (n : ι → ℕ), 0 < m ∧ ∀ i, q i = (n i : ℚ) / (m : ℚ) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let m : ℕ := ∏ i : ι, (q i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm_pos)
  have hdiv : ∀ i : ι, (q i).den ∣ m := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨m, fun i ↦ (q i).num.toNat * (m / (q i).den), hm_pos, fun i ↦ ?_⟩
  have hnum_nonneg : 0 ≤ (q i).num := Rat.num_nonneg.2 (hq i)
  have hnum_cast : ((q i).num.toNat : ℚ) = ((q i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hmul_den : ((m / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (m : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hdiv i)
  have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (q i).den_pos)
  rw [eq_div_iff hm_ne, Nat.cast_mul, hnum_cast]
  have hq_eq : q i * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
  have hstep : q i * (m : ℚ) * ((q i).den : ℚ) =
      ((q i).num : ℚ) * ((m / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) := by
    calc q i * (m : ℚ) * ((q i).den : ℚ)
        = (q i * ((q i).den : ℚ)) * (m : ℚ) := by ring
      _ = ((q i).num : ℚ) * (m : ℚ) := by rw [hq_eq]
      _ = ((q i).num : ℚ) * (((m / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) := by rw [hmul_den]
      _ = ((q i).num : ℚ) * ((m / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) := by ring
  exact mul_right_cancel₀ hden_ne hstep

/-! ### 2. Integer-Scaled Rational Solutions for `SA¹` and `BLP` -/

/-- An integer-scaled rational solution of `SA¹(A, B)` with common denominator `m > 0`. -/
structure SA1IntSolution {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Common positive denominator. -/
  den : ℕ
  /-- Positivity of the denominator. -/
  den_pos : 0 < den
  /-- Integer weights `m · p_a(b)` for variables `a ∈ α`, `b ∈ β`. -/
  nVar : α → β → ℕ
  /-- Integer weights `m · p_{R(a)}(f)` for constraints `c` and local maps `f`. -/
  nCon : ∀ (c : Constraint A), (↥(constraintVars c) → β) → ℕ
  /-- Normalization of variable counts. -/
  sum_nVar : ∀ a : α, ∑ b : β, nVar a b = den
  /-- Marginal consistency of constraint counts with variable counts. -/
  marginal : ∀ (c : Constraint A) (a : α) (ha : a ∈ constraintVars c) (b : β),
    nVar a b =
      ∑ f ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun f ↦ f ⟨a, ha⟩ = b), nCon c f
  /-- Zero weight on invalid local constraint assignments. -/
  zero_invalid : ∀ (c : Constraint A) (f : ↥(constraintVars c) → β),
    (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∉ B.rel c.rel → nCon c f = 0

/-- Every feasible `SA¹(A, B)` instance on finite structures admits an integer-scaled rational
solution with a common positive denominator. -/
theorem exists_sa1IntSolution_of_isSAFeasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : IsSAFeasible 1 A B) : Nonempty (SA1IntSolution A B) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨sol⟩ := isSAFeasible_iff.1 h
  let Var := (α × β) ⊕ (Σ c : Constraint A, ↥(constraintVars c) → β)
  let EqIdx := α ⊕ (Σ c : Constraint A, {a : α // a ∈ constraintVars c} × β) ⊕
    (Σ c : Constraint A, {f : ↥(constraintVars c) → β //
      (fun i ↦ f ⟨c.tuple i, tuple_mem_constraintVars c i⟩) ∉ B.rel c.rel})
  let IneqIdx := Var ⊕ (EqIdx × Bool)
  let eqCoeff : EqIdx → Var → ℚ
    | .inl a, .inl (a', _) => if a' = a then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (.inl ⟨_, ⟨a, _⟩, b⟩), .inl (a', b') => if a' = a ∧ b' = b then 1 else 0
    | .inr (.inl ⟨c, a, b⟩), .inr ⟨c', f⟩ =>
        if hcc : c' = c then if f ⟨a.1, hcc ▸ a.2⟩ = b then -1 else 0 else 0
    | .inr (.inr ⟨_, _⟩), .inl _ => 0
    | .inr (.inr ⟨c, f⟩), .inr ⟨c', f'⟩ =>
        if hcc : c' = c then if (hcc ▸ f') = f.1 then 1 else 0 else 0
  let eqRhs : EqIdx → ℚ
    | .inl _ => 1
    | .inr (.inl _) => 0
    | .inr (.inr _) => 0
  let A_mat : IneqIdx → Var → ℚ
    | .inl v, v' => if v' = v then -1 else 0
    | .inr (e, false), v' => eqCoeff e v'
    | .inr (e, true), v' => -eqCoeff e v'
  let b_vec : IneqIdx → ℚ
    | .inl _ => 0
    | .inr (e, false) => eqRhs e
    | .inr (e, true) => -eqRhs e
  let xReal : Var → ℝ
    | .inl (a, b) => sol.pVar {a} (by simp) (by simp) (fun _ ↦ b)
    | .inr ⟨c, f⟩ => sol.pCon c f
  have hreal_eq : ∀ e : EqIdx, ∑ v : Var, (eqCoeff e v : ℝ) * xReal v = (eqRhs e : ℝ) := by
    intro e
    cases e with
    | inl a =>
      simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Rat.cast_one]
      have hpair : ∑ p : α × β, ((if p.1 = a then (1 : ℚ) else 0 : ℚ) : ℝ) * xReal (.inl p) =
          ∑ b : β, sol.pVar {a} (by simp) (by simp) (fun _ ↦ b) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b _ ↦ by simp [xReal]
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
        · intro hne; exact (hne (Finset.mem_univ a)).elim
      rw [hpair]
      have hsing := sol.sa1 {a} (by simp) (by simp)
      have heq : (∑ f : ↥({a} : Finset α) → β, sol.pVar {a} (by simp) (by simp) f) =
          ∑ b : β, sol.pVar {a} (by simp) (by simp) (fun _ ↦ b) := by
        let efun : β ≃ (↥({a} : Finset α) → β) :=
          { toFun := fun b _ ↦ b
            invFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
              have hxa : x = a := Finset.mem_singleton.1 hx
              subst hxa; rfl }
        rw [← Equiv.sum_comp efun]
        rfl
      rw [← heq, hsing]
    | inr e' =>
      cases e' with
      | inl s =>
        rcases s with ⟨c, ⟨a, ha⟩, b⟩
        simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero]
        have hleft : ∑ p : α × β,
            ((if p.1 = a ∧ p.2 = b then (1 : ℚ) else 0 : ℚ) : ℝ) * xReal (.inl p) =
            sol.pVar {a} (by simp) (by simp) (fun _ ↦ b) := by
          rw [Finset.sum_eq_single (a, b)]
          · simp [xReal]
          · intro p _ hp
            have : ¬(p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
            simp [this]
          · intro hne; exact (hne (Finset.mem_univ (a, b))).elim
        have hright : ∑ p : (Σ c' : Constraint A, ↥(constraintVars c') → β),
            ((if hcc : p.1 = c then if p.2 ⟨a, hcc ▸ ha⟩ = b then (-1 : ℚ) else 0 else 0 : ℚ) : ℝ) *
              xReal (.inr p) =
            -(∑ f ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
              (fun f ↦ f ⟨a, ha⟩ = b), sol.pCon c f) := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single c]
          · rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            by_cases hfb : f ⟨a, ha⟩ = b <;> simp [hfb, xReal]
          · intro c' _ hc'
            exact Finset.sum_eq_zero fun f _ ↦ by simp [hc']
          · intro hne; exact (hne (Finset.mem_univ c)).elim
        rw [hleft, hright]
        have hsa3 := sol.sa3 c {a} (by simp) (by simp)
          (Finset.singleton_subset_iff.2 ha) (fun _ ↦ b)
        have hfilt : (Finset.univ : Finset (↥(constraintVars c) → β)).filter
            (fun g ↦ ∀ u : ↥({a} : Finset α),
              g ⟨u.1, (Finset.singleton_subset_iff.2 ha) u.2⟩ = b) =
            (Finset.univ : Finset (↥(constraintVars c) → β)).filter (fun f ↦ f ⟨a, ha⟩ = b) := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hg; exact hg ⟨a, Finset.mem_singleton_self a⟩
          · intro hg ⟨u, hu⟩
            have hua : u = a := Finset.mem_singleton.1 hu
            subst hua; exact hg
        rw [hfilt] at hsa3
        linarith
      | inr s =>
        rcases s with ⟨c, ⟨f, hbad⟩⟩
        simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
        rw [Fintype.sum_sigma, Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single f]
          · simp [xReal, sol.sa4 c f hbad]
          · intro f' _ hf'
            simp [hf']
          · intro hne; exact (hne (Finset.mem_univ f)).elim
        · intro c' _ hc'
          exact Finset.sum_eq_zero fun f' _ ↦ by simp [hc']
        · intro hne; exact (hne (Finset.mem_univ c)).elim
  have hreal_ineq : ∃ x : Var → ℝ, ∀ k : IneqIdx,
      ∑ v : Var, (A_mat k v : ℝ) * x v ≤ (b_vec k : ℝ) := by
    refine ⟨xReal, fun k ↦ ?_⟩
    cases k with
    | inl v =>
      simp only [A_mat, b_vec, Rat.cast_zero]
      rw [Finset.sum_eq_single v]
      · simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, neg_nonpos]
        cases v with
        | inl p => exact sol.pVar_nonneg {p.1} (by simp) (by simp) (fun _ ↦ p.2)
        | inr p => exact sol.pCon_nonneg p.1 p.2
      · intro v' _ hv'; simp [hv']
      · intro hne; exact (hne (Finset.mem_univ v)).elim
    | inr eb =>
      rcases eb with ⟨e, flag⟩
      cases flag with
      | false =>
        exact le_of_eq (hreal_eq e)
      | true =>
        simp only [A_mat, b_vec, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
        linarith [hreal_eq e]
  obtain ⟨q, hq⟩ := exists_rat_of_exists_real_ineq A_mat b_vec hreal_ineq
  have hq_nonneg : ∀ v : Var, 0 ≤ q v := by
    intro v
    have hv := hq (.inl v)
    simp only [A_mat, b_vec] at hv
    rw [Finset.sum_eq_single v] at hv
    · simp only [ite_true, neg_mul, one_mul] at hv
      linarith
    · intro v' _ hv'; simp [hv']
    · intro hne; exact (hne (Finset.mem_univ v)).elim
  have hq_eq : ∀ e : EqIdx, ∑ v : Var, eqCoeff e v * q v = eqRhs e := by
    intro e
    have hle := hq (.inr (e, false))
    have hge := hq (.inr (e, true))
    simp only [A_mat, b_vec, neg_mul, Finset.sum_neg_distrib] at hle hge
    linarith
  obtain ⟨m, n, hm_pos, hqn⟩ := exists_nat_common_den q hq_nonneg
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm_pos)
  refine ⟨⟨m, hm_pos, fun a b ↦ n (.inl (a, b)), fun c f ↦ n (.inr ⟨c, f⟩), ?_, ?_, ?_⟩⟩
  · intro a
    have he := hq_eq (.inl a)
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, zero_mul, Finset.sum_const_zero,
      add_zero] at he
    have hpair : ∑ p : α × β, (if p.1 = a then (1 : ℚ) else 0) * q (.inl p) =
        ∑ b : β, q (.inl (a, b)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b _ ↦ by simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
      · intro hne; exact (hne (Finset.mem_univ a)).elim
    rw [hpair] at he
    have hqsum : ∑ b : β, ((n (.inl (a, b)) : ℚ) / (m : ℚ)) = 1 := by
      simpa only [← hqn] using he
    rw [← Finset.sum_div, div_eq_one_iff_eq hm_ne] at hqsum
    exact_mod_cast hqsum
  · intro c a ha b
    have he := hq_eq (.inr (.inl ⟨c, ⟨a, ha⟩, b⟩))
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs] at he
    have hleft : ∑ p : α × β, (if p.1 = a ∧ p.2 = b then (1 : ℚ) else 0) * q (.inl p) =
        q (.inl (a, b)) := by
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp
        have : ¬(p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp [this]
      · intro hne; exact (hne (Finset.mem_univ (a, b))).elim
    have hright : ∑ p : (Σ c' : Constraint A, ↥(constraintVars c') → β),
        (if hcc : p.1 = c then if p.2 ⟨a, hcc ▸ ha⟩ = b then (-1 : ℚ) else 0 else 0) *
          q (.inr p) =
        -(∑ f ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
          (fun f ↦ f ⟨a, ha⟩ = b), q (.inr ⟨c, f⟩)) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single c]
      · rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfb : f ⟨a, ha⟩ = b <;> simp [hfb]
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun f _ ↦ by simp [hc']
      · intro hne; exact (hne (Finset.mem_univ c)).elim
    rw [hleft, hright] at he
    have heq : q (.inl (a, b)) =
        ∑ f ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
          (fun f ↦ f ⟨a, ha⟩ = b), q (.inr ⟨c, f⟩) := by linarith
    simp only [hqn, ← Finset.sum_div] at heq
    have hnum : (n (.inl (a, b)) : ℚ) =
        ∑ f ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
          (fun f ↦ f ⟨a, ha⟩ = b), (n (.inr ⟨c, f⟩) : ℚ) := by
      exact (div_left_inj₀ hm_ne).1 heq
    exact_mod_cast hnum
  · intro c f hbad
    have he := hq_eq (.inr (.inr ⟨c, ⟨f, hbad⟩⟩))
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, zero_mul, Finset.sum_const_zero,
      zero_add] at he
    rw [Fintype.sum_sigma, Finset.sum_eq_single c] at he
    · rw [Finset.sum_eq_single f] at he
      · simp only [dite_true, ite_true, one_mul, hqn] at he
        have hzero : (n (.inr ⟨c, f⟩) : ℚ) = 0 := (div_eq_zero_iff.1 he).resolve_right hm_ne
        exact_mod_cast hzero
      · intro f' _ hf'; simp [hf']
      · intro hne; exact (hne (Finset.mem_univ f)).elim
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun f' _ ↦ by simp [hc']
    · intro hne; exact (hne (Finset.mem_univ c)).elim

/-- An integer-scaled rational solution of `BLP(A, B)` with common denominator `m > 0`. -/
structure BLPIntSolution {σ : RelSignature.{u}} {α : Type v} {β : Type w}
    [Fintype β] [DecidableEq β] (A : RelStructure σ α) (B : RelStructure σ β) where
  /-- Common positive denominator. -/
  den : ℕ
  /-- Positivity of the denominator. -/
  den_pos : 0 < den
  /-- Integer weights `m · p_a(b)`. -/
  nVar : α → β → ℕ
  /-- Integer weights `m · p_{R(a)}(t)` over `t ∈ R(B)`. -/
  nCon : ∀ (c : Constraint A), {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel} → ℕ
  /-- Normalization of variable counts. -/
  sum_nVar : ∀ a : α, ∑ b : β, nVar a b = den
  /-- Normalization of constraint counts. -/
  sum_nCon : ∀ c : Constraint A,
    ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel}, nCon c t = den
  /-- Coordinatewise marginal consistency. -/
  marginal : ∀ (c : Constraint A) (i : Fin (σ.arity c.rel)) (b : β),
    nVar (c.tuple i) b =
      ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
        if t.1 i = b then nCon c t else 0

/-- Every feasible `BLP(A, B)` instance on finite structures admits an integer-scaled rational
solution with a common positive denominator. -/
theorem exists_blpIntSolution_of_isBLPFeasible {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : IsBLPFeasible A B) : Nonempty (BLPIntSolution A B) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨sol⟩ := isBLPFeasible_iff.1 h
  let Var := (α × β) ⊕ (Σ c : Constraint A, {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel})
  let EqIdx := α ⊕ Constraint A ⊕ (Σ c : Constraint A, Fin (σ.arity c.rel) × β)
  let IneqIdx := Var ⊕ (EqIdx × Bool)
  let eqCoeff : EqIdx → Var → ℚ
    | .inl a, .inl (a', _) => if a' = a then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl c), .inr ⟨c', _⟩ => if c' = c then 1 else 0
    | .inr (.inr ⟨c, i, b⟩), .inl (a', b') => if a' = c.tuple i ∧ b' = b then 1 else 0
    | .inr (.inr ⟨c, i, b⟩), .inr ⟨c', t⟩ =>
        if hcc : c' = c then if t.1 (hcc ▸ i) = b then -1 else 0 else 0
  let eqRhs : EqIdx → ℚ
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr _) => 0
  let A_mat : IneqIdx → Var → ℚ
    | .inl v, v' => if v' = v then -1 else 0
    | .inr (e, false), v' => eqCoeff e v'
    | .inr (e, true), v' => -eqCoeff e v'
  let b_vec : IneqIdx → ℚ
    | .inl _ => 0
    | .inr (e, false) => eqRhs e
    | .inr (e, true) => -eqRhs e
  let xReal : Var → ℝ
    | .inl (a, b) => sol.pVar a b
    | .inr ⟨c, t⟩ => sol.pCon c t
  have hreal_eq : ∀ e : EqIdx, ∑ v : Var, (eqCoeff e v : ℝ) * xReal v = (eqRhs e : ℝ) := by
    intro e
    cases e with
    | inl a =>
      simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Rat.cast_one]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simpa [xReal] using sol.pVar_sum a
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
      · intro hne; exact (hne (Finset.mem_univ a)).elim
    | inr e' =>
      cases e' with
      | inl c =>
        simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, Rat.cast_one]
        rw [Fintype.sum_sigma, Finset.sum_eq_single c]
        · simpa [xReal] using sol.pCon_sum c
        · intro c' _ hc'
          exact Finset.sum_eq_zero fun t _ ↦ by simp [hc']
        · intro hne; exact (hne (Finset.mem_univ c)).elim
      | inr s =>
        rcases s with ⟨c, i, b⟩
        simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, Rat.cast_zero]
        have hleft : ∑ p : α × β,
            ((if p.1 = c.tuple i ∧ p.2 = b then (1 : ℚ) else 0 : ℚ) : ℝ) * xReal (.inl p) =
            sol.pVar (c.tuple i) b := by
          rw [Finset.sum_eq_single (c.tuple i, b)]
          · simp [xReal]
          · intro p _ hp
            have : ¬(p.1 = c.tuple i ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
            simp [this]
          · intro hne; exact (hne (Finset.mem_univ (c.tuple i, b))).elim
        have hright : ∑ p : (Σ c' : Constraint A,
              {t : Fin (σ.arity c'.rel) → β // t ∈ B.rel c'.rel}),
            ((if hcc : p.1 = c then if p.2.1 (hcc ▸ i) = b then (-1 : ℚ) else 0 else 0 : ℚ) : ℝ) *
              xReal (.inr p) =
            -(∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
              if t.1 i = b then sol.pCon c t else 0) := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single c]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases ht : t.1 i = b <;> simp [ht, xReal]
          · intro c' _ hc'
            exact Finset.sum_eq_zero fun t _ ↦ by simp [hc']
          · intro hne; exact (hne (Finset.mem_univ c)).elim
        rw [hleft, hright, sol.marginal c i b]
        ring
  have hreal_ineq : ∃ x : Var → ℝ, ∀ k : IneqIdx,
      ∑ v : Var, (A_mat k v : ℝ) * x v ≤ (b_vec k : ℝ) := by
    refine ⟨xReal, fun k ↦ ?_⟩
    cases k with
    | inl v =>
      simp only [A_mat, b_vec, Rat.cast_zero]
      rw [Finset.sum_eq_single v]
      · simp only [ite_true, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, neg_nonpos]
        cases v with
        | inl p => exact sol.pVar_nonneg p.1 p.2
        | inr p => exact sol.pCon_nonneg p.1 p.2
      · intro v' _ hv'; simp [hv']
      · intro hne; exact (hne (Finset.mem_univ v)).elim
    | inr eb =>
      rcases eb with ⟨e, flag⟩
      cases flag with
      | false => exact le_of_eq (hreal_eq e)
      | true =>
        simp only [A_mat, b_vec, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
        linarith [hreal_eq e]
  obtain ⟨q, hq⟩ := exists_rat_of_exists_real_ineq A_mat b_vec hreal_ineq
  have hq_nonneg : ∀ v : Var, 0 ≤ q v := by
    intro v
    have hv := hq (.inl v)
    simp only [A_mat, b_vec] at hv
    rw [Finset.sum_eq_single v] at hv
    · simp only [ite_true, neg_mul, one_mul] at hv
      linarith
    · intro v' _ hv'; simp [hv']
    · intro hne; exact (hne (Finset.mem_univ v)).elim
  have hq_eq : ∀ e : EqIdx, ∑ v : Var, eqCoeff e v * q v = eqRhs e := by
    intro e
    have hle := hq (.inr (e, false))
    have hge := hq (.inr (e, true))
    simp only [A_mat, b_vec, neg_mul, Finset.sum_neg_distrib] at hle hge
    linarith
  obtain ⟨m, n, hm_pos, hqn⟩ := exists_nat_common_den q hq_nonneg
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm_pos)
  refine ⟨⟨m, hm_pos, fun a b ↦ n (.inl (a, b)), fun c t ↦ n (.inr ⟨c, t⟩), ?_, ?_, ?_⟩⟩
  · intro a
    have he := hq_eq (.inl a)
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, zero_mul, Finset.sum_const_zero,
      add_zero] at he
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a] at he
    · have hqsum : ∑ b : β, ((n (.inl (a, b)) : ℚ) / (m : ℚ)) = 1 := by
        simpa only [ite_true, one_mul, ← hqn] using he
      rw [← Finset.sum_div, div_eq_one_iff_eq hm_ne] at hqsum
      exact_mod_cast hqsum
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
    · intro hne; exact (hne (Finset.mem_univ a)).elim
  · intro c
    have he := hq_eq (.inr (.inl c))
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs, zero_mul, Finset.sum_const_zero,
      zero_add] at he
    rw [Fintype.sum_sigma, Finset.sum_eq_single c] at he
    · have hqsum : ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
          ((n (.inr ⟨c, t⟩) : ℚ) / (m : ℚ)) = 1 := by
        simpa only [ite_true, one_mul, ← hqn] using he
      rw [← Finset.sum_div, div_eq_one_iff_eq hm_ne] at hqsum
      exact_mod_cast hqsum
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun t _ ↦ by simp [hc']
    · intro hne; exact (hne (Finset.mem_univ c)).elim
  · intro c i b
    have he := hq_eq (.inr (.inr ⟨c, i, b⟩))
    simp only [Var, Fintype.sum_sum_type, eqCoeff, eqRhs] at he
    have hleft : ∑ p : α × β,
        (if p.1 = c.tuple i ∧ p.2 = b then (1 : ℚ) else 0) * q (.inl p) =
        q (.inl (c.tuple i, b)) := by
      rw [Finset.sum_eq_single (c.tuple i, b)]
      · simp
      · intro p _ hp
        have : ¬(p.1 = c.tuple i ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp [this]
      · intro hne; exact (hne (Finset.mem_univ (c.tuple i, b))).elim
    have hright : ∑ p : (Σ c' : Constraint A,
          {t : Fin (σ.arity c'.rel) → β // t ∈ B.rel c'.rel}),
        (if hcc : p.1 = c then if p.2.1 (hcc ▸ i) = b then (-1 : ℚ) else 0 else 0) *
          q (.inr p) =
        -(∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
          if t.1 i = b then q (.inr ⟨c, t⟩) else 0) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single c]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t.1 i = b <;> simp [ht]
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun t _ ↦ by simp [hc']
      · intro hne; exact (hne (Finset.mem_univ c)).elim
    rw [hleft, hright] at he
    have heq : q (.inl (c.tuple i, b)) =
        ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
          if t.1 i = b then q (.inr ⟨c, t⟩) else 0 := by linarith
    have hdiv : ((n (.inl (c.tuple i, b)) : ℚ) / (m : ℚ)) =
        (∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
          ((if t.1 i = b then n (.inr ⟨c, t⟩) else 0 : ℕ) : ℚ)) / (m : ℚ) := by
      rw [Finset.sum_div, ← hqn, heq]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t.1 i = b <;> simp [ht, hqn]
    have hnum : (n (.inl (c.tuple i, b)) : ℚ) =
        ∑ t : {t : Fin (σ.arity c.rel) → β // t ∈ B.rel c.rel},
          ((if t.1 i = b then n (.inr ⟨c, t⟩) else 0 : ℕ) : ℚ) :=
      (div_left_inj₀ hm_ne).1 hdiv
    exact_mod_cast hnum

end Papers.lipics_mfcs_2021_27
