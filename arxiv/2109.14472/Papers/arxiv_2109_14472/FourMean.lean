module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "A four-mean
   theorem and its application to pseudospectra", arXiv:2109.14472,
   https://arxiv.org/abs/2109.14472. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2109_14472.ThreeMean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Mean Theorem

This module formalizes Section 3 ("Four-mean theorem") and the four-mean theorem and corollary
from Section 1 of Thomas Ransford and Nathan Walsh, *"A four-mean theorem and its application to
pseudospectra"* (`arXiv:2109.14472`, `paper_v6.tex`).

## Main declarations

- `Papers.arxiv_2109_14472.fourMeanConstraints`: the constraints of the normalized four-mean
  optimization problem, together with `fourMeanConstraints_def` and `fourMeanConstraints_iff`.
- `Papers.arxiv_2109_14472.fourMeanAuxPoly_ne_zero`: non-vanishing away from `1` on `(0, ∞)` of
  `t ^ (2 * N - 2) - (N - 1) * t ^ N + (N - 1) * t ^ (N - 2) - 1` for `N ≥ 4`.
- `Papers.arxiv_2109_14472.fourMeanAuxTwo_ne_zero`: non-vanishing on `0 < u < v < 1` of
  `(N - 1) * u ^ N - (N - r) * u ^ (N - 1) - r * v * u ^ (N - 1) + v ^ r` for `1 ≤ r ≤ N - 1`.
- `Papers.arxiv_2109_14472.fourMeanProblem_soln`: solution of the normalized optimization
  problem showing that the maximum of `x 0` is `N - 2`, attained uniquely when `x j = 0` for
  `j ≠ 0` and all but two `y j` equal `1` with the remaining two equal to `0`.
- `Papers.arxiv_2109_14472.fourMeanTheorem`: the four-mean inequality
  `max_j x_j ≤ (N - 2) max_j y_j` for `N ≥ 4` and nonnegative `x, y : Fin N → ℝ` with matching
  first, `N`-th, and `(N - 1)`-th elementary symmetric sums, with equality characterization.
- `Papers.arxiv_2109_14472.fourMeanCorollary`: strict inequalities for both maxima and minima
  for strictly positive `N`-tuples (`N ≥ 4`) whose arithmetic, geometric, and harmonic means agree.

## Source correspondence

- `fourMeanTheorem` corresponds to `T:4mean` in Section 1 (`paper_v6.tex`).
- `fourMeanCorollary` corresponds to `C:4mean` in Section 1 (`paper_v6.tex`).
- `fourMeanConstraints` corresponds to `Pb:4mean` and equation `(E:constraints4mean)` in Section 3.
- `fourMeanProblem_soln` corresponds to `T:soln4mean` in Section 3.
- `fourMeanAuxPoly_ne_zero` and `fourMeanAuxTwo_ne_zero` correspond to `L:soln4mean`(i) and (ii).

## Formalization Notes

None for Section 3 or the four-mean statements in Section 1.
-/

public section

namespace Papers.arxiv_2109_14472

open Finset
open scoped Polynomial

/-- The constraint predicate for the normalized four-mean optimization problem:
`x_j ≥ 0` for all `j`, `y_0 = 1`, `0 ≤ y_j ≤ 1` for `j ≠ 0`, `∑ x_j = ∑ y_j`, `∏ x_j = ∏ y_j`,
and `∑ k, ∏_{j ≠ k} x_j = ∑ k, ∏_{j ≠ k} y_j`. -/
def fourMeanConstraints {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, j ≠ ⟨0, hN⟩ → 0 ≤ y j ∧ y j ≤ 1) ∧
    (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j) ∧
    (∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, x j =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, y j)

/-- Definitional unfolding of `fourMeanConstraints`. -/
theorem fourMeanConstraints_def {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    fourMeanConstraints hN x y ↔
      (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, j ≠ ⟨0, hN⟩ → 0 ≤ y j ∧ y j ≤ 1) ∧
        (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j) ∧
        (∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, x j =
          ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, y j) :=
  Iff.rfl

/-- Characterization of `fourMeanConstraints` with `0 ≤ y j ≤ 1` for all indices `j`. -/
@[simp]
theorem fourMeanConstraints_iff {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    fourMeanConstraints hN x y ↔
      (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
        (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j) ∧
        (∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, x j =
          ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, y j) := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun j => ?_, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, fun j _ => h.2.2.1 j, h.2.2.2⟩⟩
  by_cases hj : j = ⟨0, hN⟩
  · subst hj; rw [h.2.1]; norm_num
  · exact h.2.2.1 j hj

/-! ### Auxiliary polynomial inequalities -/

private lemma count_le_countP {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {a : α} (ha : p a) (s : Multiset α) : s.count a ≤ s.countP p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    by_cases hba : a = b
    · subst hba
      rw [Multiset.count_cons_self, Multiset.countP_cons_of_pos _ ha]
      omega
    · rw [Multiset.count_cons_of_ne hba, Multiset.countP_cons]
      split_ifs <;> omega

private lemma no_pos_root_ne_one_of_signVariations_le {P : ℝ[X]} (hP : P ≠ 0) {m : ℕ}
    (hsign : P.signVariations ≤ m) (hmult : m ≤ P.rootMultiplicity 1)
    {t : ℝ} (ht_pos : 0 < t) (ht_ne : t ≠ 1) : P.eval t ≠ 0 := by
  classical
  intro ht_eval
  have ht_mem : t ∈ P.roots := (Polynomial.mem_roots hP).2 ht_eval
  have h1 : P.roots.count 1 ≤ (P.roots.erase t).countP (0 < ·) := by
    rw [← Multiset.count_erase_of_ne (a := (1 : ℝ)) ht_ne.symm]
    exact count_le_countP (by norm_num : (0 : ℝ) < 1) (P.roots.erase t)
  have h2 : (P.roots.erase t).countP (0 < ·) + 1 = P.roots.countP (0 < ·) := by
    conv_rhs => rw [← Multiset.cons_erase ht_mem, Multiset.countP_cons_of_pos _ ht_pos]
  have h3 : P.rootMultiplicity 1 + 1 ≤ P.signVariations := by
    calc P.rootMultiplicity 1 + 1
        = P.roots.count 1 + 1 := by rw [Polynomial.count_roots]
      _ ≤ (P.roots.erase t).countP (0 < ·) + 1 := Nat.add_le_add_right h1 1
      _ = P.roots.countP (0 < ·) := h2
      _ ≤ P.signVariations := P.roots_countP_pos_le_signVariations
  omega

private lemma signVariations_add_monomial_le {q : ℝ[X]} {d : ℕ} {c : ℝ}
    (hc : c ≠ 0) (hq : q.natDegree < d) :
    (q + Polynomial.monomial d c).signVariations ≤ q.signVariations + 1 := by
  have hdeg : q.natDegree < (Polynomial.monomial d c).natDegree := by
    rwa [Polynomial.natDegree_monomial_eq d hc]
  have he : (q + Polynomial.monomial d c).eraseLead = q := by
    rw [Polynomial.eraseLead_add_of_natDegree_lt_right hdeg, Polynomial.eraseLead_monomial,
      add_zero]
  simpa [he] using Polynomial.signVariations_le_eraseLead_succ (q + Polynomial.monomial d c)

/-- For `N ≥ 4`, the auxiliary polynomial
`t ^ (2 * N - 2) - (N - 1) * t ^ N + (N - 1) * t ^ (N - 2) - 1` has no zeros on `(0, ∞)`
other than `t = 1`. -/
theorem fourMeanAuxPoly_ne_zero {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (ht_pos : 0 < t) (ht_ne : t ≠ 1) :
    t ^ (2 * N - 2) - ((N : ℝ) - 1) * t ^ N + ((N : ℝ) - 1) * t ^ (N - 2) - 1 ≠ 0 := by
  let m₀ : ℝ[X] := Polynomial.monomial 0 (-1)
  let m₁ : ℝ[X] := Polynomial.monomial (N - 2) ((N : ℝ) - 1)
  let m₂ : ℝ[X] := Polynomial.monomial N (-((N : ℝ) - 1))
  let m₃ : ℝ[X] := Polynomial.monomial (2 * N - 2) 1
  let P : ℝ[X] := ((m₀ + m₁) + m₂) + m₃
  have hPeval : ∀ s : ℝ, P.eval s =
      s ^ (2 * N - 2) - ((N : ℝ) - 1) * s ^ N + ((N : ℝ) - 1) * s ^ (N - 2) - 1 := by
    intro s
    simp only [P, m₀, m₁, m₂, m₃, Polynomial.eval_add, Polynomial.eval_monomial, pow_zero,
      mul_one, one_mul]
    ring
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 0 = 0 := by simp [h0]
    have h2N : 2 * N - 2 ≠ 0 := by omega
    have hN0 : N ≠ 0 := by omega
    have hN2 : N - 2 ≠ 0 := by omega
    simp [P, m₀, m₁, m₂, m₃, Polynomial.coeff_monomial, h2N, hN0, hN2] at hcoeff
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hm₀_deg : m₀.natDegree < N - 2 := by
    have h : m₀.natDegree ≤ 0 := Polynomial.natDegree_monomial_le (-1 : ℝ)
    omega
  have hm₁_deg : (m₀ + m₁).natDegree < N := by
    have h1 : (m₀ + m₁).natDegree ≤ max m₀.natDegree m₁.natDegree :=
      Polynomial.natDegree_add_le m₀ m₁
    have h2 : m₀.natDegree ≤ 0 := Polynomial.natDegree_monomial_le (-1 : ℝ)
    have h3 : m₁.natDegree ≤ N - 2 := Polynomial.natDegree_monomial_le ((N : ℝ) - 1)
    omega
  have hm₂_deg : ((m₀ + m₁) + m₂).natDegree < 2 * N - 2 := by
    have h1 : ((m₀ + m₁) + m₂).natDegree ≤ max (m₀ + m₁).natDegree m₂.natDegree :=
      Polynomial.natDegree_add_le (m₀ + m₁) m₂
    have h2 : m₂.natDegree ≤ N := Polynomial.natDegree_monomial_le (-((N : ℝ) - 1))
    omega
  have hsign : P.signVariations ≤ 3 := by
    have hs0 : m₀.signVariations = 0 := Polynomial.signVariations_monomial 0 (-1 : ℝ)
    have hs1 : (m₀ + m₁).signVariations ≤ m₀.signVariations + 1 :=
      signVariations_add_monomial_le hN1_ne hm₀_deg
    have hs2 : ((m₀ + m₁) + m₂).signVariations ≤ (m₀ + m₁).signVariations + 1 :=
      signVariations_add_monomial_le (neg_ne_zero.2 hN1_ne) hm₁_deg
    have hs3 : (((m₀ + m₁) + m₂) + m₃).signVariations ≤ ((m₀ + m₁) + m₂).signVariations + 1 :=
      signVariations_add_monomial_le one_ne_zero hm₂_deg
    change (((m₀ + m₁) + m₂) + m₃).signVariations ≤ 3
    omega
  have hPeq : P = Polynomial.X ^ (2 * N - 2) - Polynomial.C ((N : ℝ) - 1) * Polynomial.X ^ N +
      Polynomial.C ((N : ℝ) - 1) * Polynomial.X ^ (N - 2) - 1 := by
    simp only [P, m₀, m₁, m₂, m₃, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.C_neg, Polynomial.C_1, one_mul]
    ring
  have hd1 : Polynomial.derivative P =
      Polynomial.C ((2 * N - 2 : ℕ) : ℝ) * Polynomial.X ^ (2 * N - 3) -
      Polynomial.C ((N : ℝ) - 1) * (Polynomial.C (N : ℝ) * Polynomial.X ^ (N - 1)) +
      Polynomial.C ((N : ℝ) - 1) *
        (Polynomial.C ((N - 2 : ℕ) : ℝ) * Polynomial.X ^ (N - 3)) := by
    rw [hPeq]
    have hsub1 : 2 * N - 2 - 1 = 2 * N - 3 := by omega
    have hsub2 : N - 2 - 1 = N - 3 := by omega
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, hsub1, hsub2]
  have hroot0 : P.IsRoot 1 := by
    rw [Polynomial.IsRoot, hPeval]
    simp only [one_pow, mul_one]
    ring
  have hroot1 : (Polynomial.derivative P).IsRoot 1 := by
    rw [Polynomial.IsRoot, hd1]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N), Nat.cast_sub (by omega : 2 ≤ N)]
    push_cast; ring
  have hroot2 : (Polynomial.derivative^[2] P).IsRoot 1 := by
    change (Polynomial.derivative (Polynomial.derivative P)).IsRoot 1
    rw [Polynomial.IsRoot, hd1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N), Nat.cast_sub (by omega : 3 ≤ 2 * N),
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_sub (by omega : 3 ≤ N)]
    push_cast; ring
  have hmult : 3 ≤ P.rootMultiplicity 1 := by
    have hlt : 2 < P.rootMultiplicity 1 := by
      refine Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hPne fun m hm => ?_
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · exact hroot0
      · exact hroot1
      · exact hroot2
    omega
  rw [← hPeval t]
  exact no_pos_root_ne_one_of_signVariations_le hPne hsign hmult ht_pos ht_ne

private lemma fourMeanAuxTwo_diag_nonneg {N r : ℕ} (hN : 4 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N - 1)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    0 ≤ ((N : ℝ) - 1 - r) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) + u ^ r := by
  by_cases hreq : r = N - 1
  · subst hreq; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring_nf; exact le_rfl
  · have hr_lt : r < N - 1 := lt_of_le_of_ne hrN hreq
    let m₀ : ℝ[X] := Polynomial.monomial r 1
    let m₁ : ℝ[X] := Polynomial.monomial (N - 1) (-((N : ℝ) - r))
    let m₂ : ℝ[X] := Polynomial.monomial N ((N : ℝ) - 1 - r)
    let Q : ℝ[X] := (m₀ + m₁) + m₂
    have hQeval : ∀ s : ℝ, Q.eval s =
        ((N : ℝ) - 1 - r) * s ^ N - ((N : ℝ) - r) * s ^ (N - 1) + s ^ r := by
      intro s
      simp only [Q, m₀, m₁, m₂, Polynomial.eval_add, Polynomial.eval_monomial, one_mul]
      ring
    have hQne : Q ≠ 0 := by
      intro h0
      have hcoeff : Q.coeff r = 0 := by simp [h0]
      have h1 : N - 1 ≠ r := by omega
      have h2 : N ≠ r := by omega
      simp [Q, m₀, m₁, m₂, Polynomial.coeff_monomial, h1, h2] at hcoeff
    have hrN_R : (r : ℝ) + 1 < N := by exact_mod_cast (by omega : r + 1 < N)
    have hc1 : -((N : ℝ) - r) ≠ 0 := by linarith
    have hc2 : (N : ℝ) - 1 - r ≠ 0 := by linarith
    have hm₀_deg : m₀.natDegree < N - 1 := by
      have h : m₀.natDegree ≤ r := Polynomial.natDegree_monomial_le (1 : ℝ)
      omega
    have hm₁_deg : (m₀ + m₁).natDegree < N := by
      have h1 : (m₀ + m₁).natDegree ≤ max m₀.natDegree m₁.natDegree :=
        Polynomial.natDegree_add_le m₀ m₁
      have h2 : m₀.natDegree ≤ r := Polynomial.natDegree_monomial_le (1 : ℝ)
      have h3 : m₁.natDegree ≤ N - 1 := Polynomial.natDegree_monomial_le (-((N : ℝ) - r))
      omega
    have hsign : Q.signVariations ≤ 2 := by
      have hs0 : m₀.signVariations = 0 := Polynomial.signVariations_monomial r (1 : ℝ)
      have hs1 : (m₀ + m₁).signVariations ≤ m₀.signVariations + 1 :=
        signVariations_add_monomial_le hc1 hm₀_deg
      have hs2 : ((m₀ + m₁) + m₂).signVariations ≤ (m₀ + m₁).signVariations + 1 :=
        signVariations_add_monomial_le hc2 hm₁_deg
      change ((m₀ + m₁) + m₂).signVariations ≤ 2
      omega
    have hQeq : Q = Polynomial.C ((N : ℝ) - 1 - r) * Polynomial.X ^ N -
        Polynomial.C ((N : ℝ) - r) * Polynomial.X ^ (N - 1) + Polynomial.X ^ r := by
      simp only [Q, m₀, m₁, m₂, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul,
        Polynomial.C_neg, Polynomial.C_sub]
      ring
    have hd1 : Polynomial.derivative Q =
        Polynomial.C ((N : ℝ) - 1 - r) * (Polynomial.C (N : ℝ) * Polynomial.X ^ (N - 1)) -
        Polynomial.C ((N : ℝ) - r) *
          (Polynomial.C ((N - 1 : ℕ) : ℝ) * Polynomial.X ^ (N - 2)) +
        Polynomial.C (r : ℝ) * Polynomial.X ^ (r - 1) := by
      rw [hQeq]
      have hsub1 : N - 1 - 1 = N - 2 := by omega
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, hsub1]
    have hroot0 : Q.IsRoot 1 := by
      rw [Polynomial.IsRoot, hQeval]
      simp only [one_pow, mul_one]
      ring
    have hroot1 : (Polynomial.derivative Q).IsRoot 1 := by
      rw [Polynomial.IsRoot, hd1]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    have hmult : 2 ≤ Q.rootMultiplicity 1 := by
      have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hQne).2 ⟨hroot0, hroot1⟩
      omega
    have hQ_ne_zero : ∀ {s : ℝ}, 0 < s → s < 1 → Q.eval s ≠ 0 := fun hs0 hs1 =>
      no_pos_root_ne_one_of_signVariations_le hQne hsign hmult hs0 hs1.ne
    let u₀ : ℝ := min u (1 / (2 * (N : ℝ)))
    have hN_pos : (0 : ℝ) < N := by
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hu₀_pos : 0 < u₀ := lt_min hu (by positivity)
    have hu₀_le : u₀ ≤ u := min_le_left _ _
    have hu₀_bound : u₀ ≤ 1 / (2 * (N : ℝ)) := min_le_right _ _
    have hu₀_lt1 : u₀ < 1 := by
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      have h18 : 1 / (2 * (N : ℝ)) ≤ 1 / 8 := by gcongr; linarith
      linarith
    have hQ_u₀_pos : 0 < Q.eval u₀ := by
      rw [hQeval, show u₀ ^ N = u₀ ^ r * u₀ ^ (N - r) from by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ N)],
        show u₀ ^ (N - 1) = u₀ ^ r * u₀ ^ (N - 1 - r) from by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ N - 1)]]
      have h1 : 0 ≤ ((N : ℝ) - 1 - r) * u₀ ^ (N - r) :=
        mul_nonneg (by linarith) (pow_nonneg hu₀_pos.le _)
      have h2 : u₀ ^ (N - 1 - r) ≤ u₀ :=
        (pow_le_pow_of_le_one hu₀_pos.le hu₀_lt1.le (by omega : 1 ≤ N - 1 - r)).trans_eq
          (pow_one u₀)
      have h3 : ((N : ℝ) - r) * u₀ ^ (N - 1 - r) ≤ 1 / 2 := by
        have hNr_le : (N : ℝ) - r ≤ N := by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
        calc ((N : ℝ) - r) * u₀ ^ (N - 1 - r)
            ≤ (N : ℝ) * u₀ := mul_le_mul hNr_le h2 (pow_nonneg hu₀_pos.le _) hN_pos.le
          _ ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hu₀_bound hN_pos.le
          _ = 1 / 2 := by field_simp [hN_pos.ne']
      have hur : 0 < u₀ ^ r := pow_pos hu₀_pos r
      nlinarith
    rw [← hQeval u]
    by_contra! hQ_neg
    let qfun : ℝ → ℝ := fun s => ((N : ℝ) - 1 - r) * s ^ N - ((N : ℝ) - r) * s ^ (N - 1) + s ^ r
    have hcont : Continuous qfun := by dsimp [qfun]; fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (qfun u) (qfun u₀) := by
      simp only [qfun, ← hQeval]; exact ⟨hQ_neg.le, hQ_u₀_pos.le⟩
    obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hu₀_le hcont.continuousOn hmem
    exact hQ_ne_zero (lt_of_lt_of_le hu₀_pos hcIcc.1) (lt_of_le_of_lt hcIcc.2 hu1)
      (by dsimp [qfun] at hc0; rwa [hQeval])

private lemma fourMeanAuxTwo_pos {N r : ℕ} (hN : 4 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N - 1)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    0 < ((N : ℝ) - 1) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) -
      (r : ℝ) * v * u ^ (N - 1) + v ^ r := by
  let h : ℝ → ℝ := fun t =>
    ((N : ℝ) - 1) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) - (r : ℝ) * u ^ (N - 1) * t + t ^ r
  have hdiag : 0 ≤ h u := by
    have heq : h u = ((N : ℝ) - 1 - r) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) + u ^ r := by
      dsimp [h]
      have hpow : u ^ (N - 1) * u = u ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      linarith [show (r : ℝ) * u ^ (N - 1) * u = (r : ℝ) * u ^ N by rw [mul_assoc, hpow]]
    rw [heq]
    exact fourMeanAuxTwo_diag_nonneg hN hr1 hrN hu (lt_trans huv hv)
  have hderiv : ∀ t ∈ Set.Ioo u v,
      HasDerivAt h (-(r : ℝ) * u ^ (N - 1) + (r : ℝ) * t ^ (r - 1)) t := by
    intro t _
    have hc := hasDerivAt_const t (((N : ℝ) - 1) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1))
    have hl : HasDerivAt (fun x : ℝ => (r : ℝ) * u ^ (N - 1) * x) ((r : ℝ) * u ^ (N - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul ((r : ℝ) * u ^ (N - 1))
    have hp : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * t ^ (r - 1)) t := hasDerivAt_pow r t
    simpa [h] using (hc.fun_sub hl).fun_add hp
  have hmono : StrictMonoOn h (Set.Icc u v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u v) (by dsimp [h]; fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hu_lt_tpow : u ^ (N - 1) < t ^ (r - 1) := by
      have hle : u ^ (N - 1) ≤ u ^ (r - 1) :=
        pow_le_pow_of_le_one hu.le (lt_trans huv hv).le (by omega : r - 1 ≤ N - 1)
      by_cases hr_eq1 : r = 1
      · subst hr_eq1; simp only [tsub_self, pow_zero]
        exact pow_lt_one₀ hu.le (lt_trans huv hv) (by omega : N - 1 ≠ 0)
      · exact lt_of_le_of_lt hle (pow_lt_pow_left₀ ht.1 hu.le (by omega : r - 1 ≠ 0))
    nlinarith
  have huv_lt : h u < h v := hmono ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
  have hhv : h v = ((N : ℝ) - 1) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) -
      (r : ℝ) * v * u ^ (N - 1) + v ^ r := by dsimp [h]; ring
  linarith

/-- For `N ≥ 4` and `1 ≤ r ≤ N - 1`, the auxiliary function
`(N - 1) * u ^ N - (N - r) * u ^ (N - 1) - r * v * u ^ (N - 1) + v ^ r` never vanishes for
`0 < u < v < 1`. -/
theorem fourMeanAuxTwo_ne_zero {N r : ℕ} (hN : 4 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N - 1)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ((N : ℝ) - 1) * u ^ N - ((N : ℝ) - r) * u ^ (N - 1) -
      (r : ℝ) * v * u ^ (N - 1) + v ^ r ≠ 0 :=
  (fourMeanAuxTwo_pos hN hr1 hrN hu huv hv).ne'

/-! ### Normalized optimization problem -/

private lemma sum_eq_sub_two {N : ℕ} {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂)
    {y : Fin N → ℝ} (hy1 : y k₁ = 0) (hy2 : y k₂ = 0)
    (hy_other : ∀ j, j ≠ k₁ → j ≠ k₂ → y j = 1) :
    ∑ j : Fin N, y j = (N : ℝ) - 2 := by
  rw [← add_sum_erase Finset.univ y (mem_univ k₁), hy1, zero_add]
  have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := mem_erase.2 ⟨hk.symm, mem_univ k₂⟩
  rw [← add_sum_erase (Finset.univ.erase k₁) y hk2_mem, hy2, zero_add]
  have hrest : ∑ j ∈ (Finset.univ.erase k₁).erase k₂, y j =
      ∑ _j ∈ (Finset.univ.erase k₁).erase k₂, (1 : ℝ) :=
    sum_congr rfl fun j hj =>
      hy_other j (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
  rw [hrest, sum_const, card_erase_of_mem hk2_mem, card_erase_of_mem (mem_univ k₁),
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1N : 1 < N := by
    simpa using Finset.one_lt_card.2 ⟨k₁, mem_univ _, k₂, mem_univ _, hk⟩
  have hcard : N - 1 - 1 = N - 2 := by omega
  rw [hcard, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]

private def canonicalExtremizer4X (N : ℕ) (hN : 0 < N) : Fin N → ℝ :=
  fun j => if j = ⟨0, hN⟩ then (N : ℝ) - 2 else 0

private def canonicalExtremizer4Y (N : ℕ) (k₁ k₂ : Fin N) : Fin N → ℝ :=
  fun j => if j = k₁ ∨ j = k₂ then 0 else 1

private lemma canonicalExtremizer4_mem {N : ℕ} (hN : 4 ≤ N) {k₁ k₂ : Fin N}
    (hk : k₁ ≠ k₂) (hk₁ : k₁ ≠ ⟨0, by omega⟩) (hk₂ : k₂ ≠ ⟨0, by omega⟩) :
    fourMeanConstraints (by omega) (canonicalExtremizer4X N (by omega))
      (canonicalExtremizer4Y N k₁ k₂) := by
  have hN_pos : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  rw [fourMeanConstraints_iff]
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · dsimp [canonicalExtremizer4X]; split_ifs <;> linarith
  · simp [canonicalExtremizer4Y, hk₁.symm, hk₂.symm]
  · dsimp [canonicalExtremizer4Y]; split_ifs <;> norm_num
  · have hxsum : ∑ j : Fin N, canonicalExtremizer4X N hN_pos j = (N : ℝ) - 2 := by
      simp [canonicalExtremizer4X]
    have hysum : ∑ j : Fin N, canonicalExtremizer4Y N k₁ k₂ j = (N : ℝ) - 2 :=
      sum_eq_sub_two hk (by simp [canonicalExtremizer4Y]) (by simp [canonicalExtremizer4Y])
        fun j hj1 hj2 => by simp [canonicalExtremizer4Y, hj1, hj2]
    rw [hxsum, hysum]
  · have hxprod : ∏ j : Fin N, canonicalExtremizer4X N hN_pos j = 0 := by
      refine prod_eq_zero (mem_univ (⟨1, by omega⟩ : Fin N)) ?_
      have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN_pos⟩ := by simp [Fin.ext_iff]
      simp [canonicalExtremizer4X, h10]
    have hyprod : ∏ j : Fin N, canonicalExtremizer4Y N k₁ k₂ j = 0 :=
      prod_eq_zero (mem_univ k₁) (by simp [canonicalExtremizer4Y])
    rw [hxprod, hyprod]
  · have hxharm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        canonicalExtremizer4X N hN_pos j = 0 := by
      refine sum_eq_zero fun k _ => ?_
      by_cases hk1 : k = ⟨1, by omega⟩
      · refine prod_eq_zero (mem_erase.2 ⟨?_, mem_univ (⟨2, by omega⟩ : Fin N)⟩) ?_
        · rw [hk1]; simp [Fin.ext_iff]
        · have h20 : (⟨2, by omega⟩ : Fin N) ≠ ⟨0, hN_pos⟩ := by simp [Fin.ext_iff]
          simp [canonicalExtremizer4X, h20]
      · refine prod_eq_zero (mem_erase.2 ⟨Ne.symm hk1, mem_univ (⟨1, by omega⟩ : Fin N)⟩) ?_
        have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN_pos⟩ := by simp [Fin.ext_iff]
        simp [canonicalExtremizer4X, h10]
    have hyharm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        canonicalExtremizer4Y N k₁ k₂ j = 0 := by
      refine sum_eq_zero fun k _ => ?_
      by_cases hkk1 : k = k₁
      · refine prod_eq_zero (mem_erase.2 ⟨?_, mem_univ k₂⟩) ?_
        · rw [hkk1]; exact hk.symm
        · simp [canonicalExtremizer4Y]
      · refine prod_eq_zero (mem_erase.2 ⟨Ne.symm hkk1, mem_univ k₁⟩) ?_
        simp [canonicalExtremizer4Y]
    rw [hxharm, hyharm]

private lemma isCompact_fourMeanSet {N : ℕ} (hN : 0 < N) :
    IsCompact {p : (Fin N → ℝ) × (Fin N → ℝ) | fourMeanConstraints hN p.1 p.2} := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | fourMeanConstraints hN p.1 p.2}
  let K : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) N) ×ˢ
      (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hSK : S ⊆ K := by
    intro p hp
    rcases (fourMeanConstraints_iff hN p.1 p.2).1 hp with ⟨hx0, _, hy01, hsum, _, _⟩
    refine ⟨fun j _ => ⟨hx0 j, ?_⟩, fun j _ => hy01 j⟩
    have hxj_le : p.1 j ≤ ∑ i, p.1 i := single_le_sum (fun i _ => hx0 i) (mem_univ j)
    have hy_le : ∑ i, p.2 i ≤ (N : ℝ) := by
      calc ∑ i, p.2 i ≤ ∑ _i : Fin N, (1 : ℝ) := sum_le_sum fun i _ => (hy01 i).2
        _ = (N : ℝ) := by simp
    linarith
  have hS_closed : IsClosed S := by
    have hEq : S =
        (⋂ j : Fin N, (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 j) ⁻¹' Set.Ici 0) ∩
        ((fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 ⟨0, hN⟩) ⁻¹' {1}) ∩
        (⋂ j : Fin N, (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 j) ⁻¹' Set.Icc 0 1) ∩
        {p : (Fin N → ℝ) × (Fin N → ℝ) | ∑ j, p.1 j = ∑ j, p.2 j} ∩
        {p : (Fin N → ℝ) × (Fin N → ℝ) | ∏ j, p.1 j = ∏ j, p.2 j} ∩
        {p : (Fin N → ℝ) × (Fin N → ℝ) |
          ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, p.1 j =
            ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, p.2 j} := by
      ext p
      simp [S, fourMeanConstraints_iff, Set.mem_iInter, Set.mem_Icc, Set.mem_Ici, and_assoc]
    rw [hEq]
    exact ((((((isClosed_iInter fun j => isClosed_Ici.preimage (by fun_prop)).inter
      (isClosed_singleton.preimage (by fun_prop))).inter
      (isClosed_iInter fun j => isClosed_Icc.preimage (by fun_prop))).inter
      (isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_eq (by fun_prop) (by fun_prop)))
  exact hK.of_isClosed_subset hS_closed hSK

private lemma sum_prod_erase_eq_prod_mul_sum_inv {N : ℕ} (a : Fin N → ℝ) (ha : ∀ j, a j ≠ 0) :
    ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, a j = (∏ j, a j) * ∑ k : Fin N, (a k)⁻¹ := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_prod_erase Finset.univ a (mem_univ k), mul_assoc,
    mul_comm (∏ j ∈ Finset.univ.erase k, a j) (a k)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (ha k), one_mul]

private lemma erase_eq_map_succAbove {n : ℕ} (k₀ : Fin (n + 1)) :
    (Finset.univ : Finset (Fin (n + 1))).erase k₀ = Finset.univ.map k₀.succAboveEmb := by
  ext j; simp [Fin.exists_succAbove_eq_iff]

private lemma sum_erase0_const {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) (c : ℝ)
    (hc : ∀ j : Fin N, j ≠ ⟨0, hN⟩ → g j = c) :
    ∑ j : Fin N, g j = g ⟨0, hN⟩ + ((N : ℝ) - 1) * c := by
  rw [← add_sum_erase Finset.univ g (mem_univ ⟨0, hN⟩)]
  have hser : ∑ j ∈ Finset.univ.erase ⟨0, hN⟩, g j = ((N : ℝ) - 1) * c := by
    rw [sum_congr rfl fun j hj => hc j (ne_of_mem_erase hj), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  linarith

private lemma sum_filter_compl_const {N : ℕ} (S : Finset (Fin N)) (g : Fin N → ℝ) (a b : ℝ)
    (ha : ∀ j ∈ S, g j = a) (hb : ∀ j ∈ Sᶜ, g j = b) :
    ∑ j : Fin N, g j = ((N : ℝ) - S.card) * b + (S.card : ℝ) * a := by
  have hle : S.card ≤ N := (card_le_univ S).trans_eq (Fintype.card_fin N)
  rw [← Finset.sum_add_sum_compl S g, sum_congr rfl ha, sum_congr rfl hb,
    sum_const, sum_const, Finset.card_compl, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hle, add_comm]

private lemma fourMean_reduce_succAbove {n : ℕ} (hn : 3 ≤ n) {x y : Fin (n + 1) → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hy01 : ∀ j, 0 ≤ y j ∧ y j ≤ 1)
    (hsum : ∑ j, x j = ∑ j, y j) (hprod : ∏ j, x j = ∏ j, y j)
    (hharm : ∑ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, x j =
      ∑ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, y j)
    (hx_ge : (n : ℝ) - 1 ≤ x 0)
    {j₀ k₀ : Fin (n + 1)} (hj₀_ne0 : j₀ ≠ 0)
    (hmatch : (x j₀ = y k₀ ∧ x j₀ ≠ 0) ∨ (x j₀ = 0 ∧ y k₀ = 0)) :
    x 0 = (n : ℝ) - 1 ∧
    (∀ j : Fin (n + 1), j ≠ 0 → j ≠ j₀ → x j = 0) ∧
    (x j₀ = 0 ∧ y k₀ = 0 →
      ∃ k₂ : Fin (n + 1), k₀ ≠ k₂ ∧ y k₀ = 0 ∧ y k₂ = 0 ∧
        ∀ j : Fin (n + 1), j ≠ k₀ → j ≠ k₂ → y j = 1) := by
  let x' : Fin n → ℝ := fun i => x (j₀.succAbove i)
  let y' : Fin n → ℝ := fun i => y (k₀.succAbove i)
  have hx'0 : ∀ i, 0 ≤ x' i := fun i => hx0 _
  have hy'0 : ∀ i, 0 ≤ y' i := fun i => (hy01 _).1
  have hxy_eq : x j₀ = y k₀ := by rcases hmatch with ⟨h, _⟩ | ⟨h1, h2⟩ <;> [exact h; rw [h1, h2]]
  have hsum' : ∑ i : Fin n, x' i = ∑ i : Fin n, y' i := by
    have hx := Fin.sum_univ_succAbove x j₀
    have hy := Fin.sum_univ_succAbove y k₀
    dsimp [x', y']; linarith
  have hprod' : ∏ i : Fin n, x' i = ∏ i : Fin n, y' i := by
    rcases hmatch with ⟨heq, hne⟩ | ⟨hxj₀, hyk₀⟩
    · have hx := Fin.prod_univ_succAbove x j₀
      have hy := Fin.prod_univ_succAbove y k₀
      apply mul_left_cancel₀ hne
      dsimp [x', y']; rw [← hx, hprod, hy, ← heq]
    · have hxs : ∑ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, x j = ∏ i : Fin n, x' i := by
        rw [sum_eq_single j₀]
        · rw [erase_eq_map_succAbove j₀, prod_map]; rfl
        · intro k _ hk; exact prod_eq_zero (mem_erase.2 ⟨hk.symm, mem_univ j₀⟩) hxj₀
        · intro hmem; exact (hmem (mem_univ j₀)).elim
      have hys : ∑ k : Fin (n + 1), ∏ j ∈ Finset.univ.erase k, y j = ∏ i : Fin n, y' i := by
        rw [sum_eq_single k₀]
        · rw [erase_eq_map_succAbove k₀, prod_map]; rfl
        · intro k _ hk; exact prod_eq_zero (mem_erase.2 ⟨hk.symm, mem_univ k₀⟩) hyk₀
        · intro hmem; exact (hmem (mem_univ k₀)).elim
      linarith
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hj₀_ne0.symm
  have h3m := threeMeanTheorem hn x' y' hx'0 hy'0 hsum' hprod'
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let mx' : ℝ := Finset.univ.sup' hne x'
  let my' : ℝ := Finset.univ.sup' hne y'
  have hmy'_le1 : my' ≤ 1 := Finset.sup'_le _ _ fun i _ => (hy01 _).2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx0_le_mx' : x 0 ≤ mx' := by
    rw [show x 0 = x' i₀ from by dsimp [x']; rw [hi₀]]
    exact Finset.le_sup' x' (Finset.mem_univ i₀)
  have hmx'_le : mx' ≤ ((n : ℝ) - 1) * my' := h3m.1
  have hmy'_ge1 : 1 ≤ my' := by nlinarith
  have hmy'_eq1 : my' = 1 := le_antisymm hmy'_le1 hmy'_ge1
  have hmx'_eq : mx' = ((n : ℝ) - 1) * my' := by nlinarith
  obtain ⟨c, hc, σ, τ, hσ, hτ⟩ := h3m.2.1 hmx'_eq
  have hc_eq1 : c = 1 := by
    have h0ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hyτ0 : y' (τ ⟨0, by omega⟩) = c := by simpa [h0ne] using hτ ⟨0, by omega⟩
    have hc_le1 : c ≤ 1 := by
      rw [← hyτ0, ← hmy'_eq1]; exact Finset.le_sup' y' (Finset.mem_univ _)
    have h1_le_c : 1 ≤ c := by
      rw [← hmy'_eq1]
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi := hτ (τ.symm i)
      simp only [Equiv.apply_symm_apply] at hi
      rw [hi]; split_ifs <;> [exact hc; exact le_rfl]
    linarith
  have hi₀_eq : σ.symm i₀ = ⟨0, by omega⟩ := by
    by_contra hne0
    have hi₀_0 : x' i₀ = 0 := by simpa [hne0] using hσ (σ.symm i₀)
    have hx0_0 : x 0 = 0 := by dsimp [x'] at hi₀_0; rwa [hi₀] at hi₀_0
    linarith
  have hx0_eq : x 0 = (n : ℝ) - 1 := by
    have h := hσ ⟨0, by omega⟩
    simp only [↓reduceIte] at h
    rw [← hi₀_eq, Equiv.apply_symm_apply] at h
    dsimp [x'] at h
    rw [hi₀, hc_eq1, one_mul] at h
    exact h
  have hx_zero : ∀ j : Fin (n + 1), j ≠ 0 → j ≠ j₀ → x j = 0 := by
    intro j hj hjj₀
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjj₀
    have hine0 : σ.symm i ≠ ⟨0, by omega⟩ := fun heq => hj <| by
      have hi_eq : i = i₀ := by
        rw [← Equiv.apply_symm_apply σ i, heq, ← hi₀_eq, Equiv.apply_symm_apply]
      rw [← hi, hi_eq, hi₀]
    have h := hσ (σ.symm i)
    simp only [Equiv.apply_symm_apply, hine0, ↓reduceIte] at h
    dsimp [x'] at h; rwa [hi] at h
  refine ⟨hx0_eq, hx_zero, fun ⟨_, hyk₀⟩ => ?_⟩
  let k₂ : Fin (n + 1) := k₀.succAbove (τ ⟨n - 1, by omega⟩)
  have hk_ne : k₀ ≠ k₂ := (Fin.succAbove_ne k₀ _).symm
  have hyk₂ : y k₂ = 0 := by simpa [y', k₂] using hτ ⟨n - 1, by omega⟩
  refine ⟨k₂, hk_ne, hyk₀, hyk₂, fun j hj1 hj2 => ?_⟩
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj1
  have hine : τ.symm i ≠ ⟨n - 1, by omega⟩ := fun heq => hj2 <| by
    have hτi : τ ⟨n - 1, by omega⟩ = i := by rw [← heq, Equiv.apply_symm_apply]
    dsimp [k₂]; rw [hτi, hi]
  have h := hτ (τ.symm i)
  simp only [Equiv.apply_symm_apply, hine, ↓reduceIte] at h
  dsimp [y'] at h; rw [hi, hc_eq1] at h; exact h

private lemma isMaxOn_exists_zero {N : ℕ} (hN : 4 ≤ N)
    {p : (Fin N → ℝ) × (Fin N → ℝ)}
    (hp : fourMeanConstraints (by omega) p.1 p.2)
    (hmax : IsMaxOn (fun q => q.1 ⟨0, by omega⟩)
      {q | fourMeanConstraints (by omega) q.1 q.2} p) :
    ∃ j : Fin N, p.1 j = 0 ∨ p.2 j = 0 := by
  classical
  by_contra! hne
  have hN0 : 0 < N := by omega
  rcases (fourMeanConstraints_iff hN0 p.1 p.2).1 hp with ⟨hx0, hy0, hy01, hsum, hprod, hharm⟩
  have hxp : ∀ j, 0 < p.1 j := fun j => lt_of_le_of_ne (hx0 j) (hne j).1.symm
  have hyp : ∀ j, 0 < p.2 j := fun j => lt_of_le_of_ne (hy01 j).1 (hne j).2.symm
  have h_lower : (N : ℝ) - 2 ≤ p.1 ⟨0, hN0⟩ := by
    have hk : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hk1 : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]; omega
    have hk2 : (⟨N - 1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]; omega
    have hmem : (canonicalExtremizer4X N hN0,
        canonicalExtremizer4Y N ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩) ∈
        {q : (Fin N → ℝ) × (Fin N → ℝ) | fourMeanConstraints hN0 q.1 q.2} :=
      canonicalExtremizer4_mem hN hk hk1 hk2
    simpa [canonicalExtremizer4X] using hmax hmem
  let E := (Fin N → ℝ) × (Fin N → ℝ)
  let Lx (j : Fin N) : StrongDual ℝ E :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))
  let Ly (j : Fin N) : StrongDual ℝ E :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))
  have hLx (i : Fin N) (a b : Fin N → ℝ) : Lx i (a, b) = a i := rfl
  have hLy (i : Fin N) (a b : Fin N → ℝ) : Ly i (a, b) = b i := rfl
  let J : Finset (Fin N) := Finset.univ.filter (fun j => p.2 j = 1)
  have h0J : ⟨0, hN0⟩ ∈ J := by simp [J, hy0]
  let ι := Fin 3 ⊕ {j : Fin N // j ∈ J}
  let f : ι → E → ℝ := fun i q =>
    match i with
    | Sum.inl 0 => ∑ j, q.1 j - ∑ j, q.2 j
    | Sum.inl 1 => ∑ j, Real.log (q.1 j) - ∑ j, Real.log (q.2 j)
    | Sum.inl 2 => ∑ j, (q.1 j)⁻¹ - ∑ j, (q.2 j)⁻¹
    | Sum.inr j => q.2 j.1
  let f' : ι → StrongDual ℝ E := fun i =>
    match i with
    | Sum.inl 0 => ∑ j, Lx j - ∑ j, Ly j
    | Sum.inl 1 => ∑ j, (p.1 j)⁻¹ • Lx j - ∑ j, (p.2 j)⁻¹ • Ly j
    | Sum.inl 2 => ∑ j, (-(p.1 j ^ 2)⁻¹) • Lx j - ∑ j, (-(p.2 j ^ 2)⁻¹) • Ly j
    | Sum.inr j => Ly j.1
  have hf' : ∀ i : ι, HasStrictFDerivAt (f i) (f' i) p := by
    intro i
    rcases i with k | j
    · fin_cases k
      · exact (HasStrictFDerivAt.fun_sum fun j _ => (Lx j).hasStrictFDerivAt).fun_sub
          (HasStrictFDerivAt.fun_sum fun j _ => (Ly j).hasStrictFDerivAt)
      · exact (HasStrictFDerivAt.fun_sum fun j _ =>
            (Real.hasStrictDerivAt_log_of_pos (hxp j)).comp_hasStrictFDerivAt p
              (Lx j).hasStrictFDerivAt).fun_sub
          (HasStrictFDerivAt.fun_sum fun j _ =>
            (Real.hasStrictDerivAt_log_of_pos (hyp j)).comp_hasStrictFDerivAt p
              (Ly j).hasStrictFDerivAt)
      · exact (HasStrictFDerivAt.fun_sum fun j _ =>
            (hasStrictDerivAt_inv (hxp j).ne').comp_hasStrictFDerivAt p
              (Lx j).hasStrictFDerivAt).fun_sub
          (HasStrictFDerivAt.fun_sum fun j _ =>
            (hasStrictDerivAt_inv (hyp j).ne').comp_hasStrictFDerivAt p
              (Ly j).hasStrictFDerivAt)
    · exact (Ly j.1).hasStrictFDerivAt
  let φ : E → ℝ := fun q => q.1 ⟨0, hN0⟩
  let φ' : StrongDual ℝ E := Lx ⟨0, hN0⟩
  have hφ' : HasStrictFDerivAt φ φ' p := (Lx ⟨0, hN0⟩).hasStrictFDerivAt
  let U : Set E := {q | (∀ j, 0 < q.1 j) ∧ (∀ j, j ∉ J → 0 < q.2 j ∧ q.2 j < 1)}
  have hU_open : IsOpen U := by
    have hUeq : U =
        (⋂ j : Fin N, (fun q : (Fin N → ℝ) × (Fin N → ℝ) => q.1 j) ⁻¹' Set.Ioi 0) ∩
        (⋂ j : {j : Fin N // j ∉ J},
          (fun q : (Fin N → ℝ) × (Fin N → ℝ) => q.2 j.1) ⁻¹' Set.Ioo 0 1) := by
      ext q; simp [U, Set.mem_iInter, Set.mem_Ioo, Set.mem_Ioi]
    rw [hUeq]
    exact (isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (by fun_prop)).inter
      (isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop))
  have hpU : p ∈ U := ⟨hxp, fun j hj =>
    ⟨hyp j, lt_of_le_of_ne (hy01 j).2 fun h1 => hj (Finset.mem_filter.2 ⟨mem_univ j, h1⟩)⟩⟩
  have hp_inv_sum : ∑ j, (p.1 j)⁻¹ = ∑ j, (p.2 j)⁻¹ := by
    have hx_harm := sum_prod_erase_eq_prod_mul_sum_inv p.1 (fun j => (hxp j).ne')
    have hy_harm := sum_prod_erase_eq_prod_mul_sum_inv p.2 (fun j => (hyp j).ne')
    have hprod_pos : 0 < ∏ j, p.1 j := prod_pos fun j _ => hxp j
    apply mul_left_cancel₀ hprod_pos.ne'
    calc (∏ j, p.1 j) * ∑ j, (p.1 j)⁻¹
        = ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, p.1 j := hx_harm.symm
      _ = ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, p.2 j := hharm
      _ = (∏ j, p.1 j) * ∑ j, (p.2 j)⁻¹ := by rw [hy_harm, hprod]
  have hU_sub : U ∩ {q : E | ∀ i, f i q = f i p} ⊆
      {q : E | fourMeanConstraints hN0 q.1 q.2} := by
    intro q ⟨hqU, hfq⟩
    rw [Set.mem_ofPred_eq, fourMeanConstraints_iff]
    have hqxp : ∀ j, 0 < q.1 j := hqU.1
    have hqy0 : q.2 ⟨0, hN0⟩ = 1 := by
      simpa [f, hy0] using hfq (Sum.inr ⟨⟨0, hN0⟩, h0J⟩)
    have hqy01 : ∀ j, 0 ≤ q.2 j ∧ q.2 j ≤ 1 := fun j => by
      by_cases hj : j ∈ J
      · have hpj : p.2 j = 1 := (Finset.mem_filter.1 hj).2
        have hqj : q.2 j = 1 := by simpa [f, hpj] using hfq (Sum.inr ⟨j, hj⟩)
        rw [hqj]; norm_num
      · exact ⟨(hqU.2 j hj).1.le, (hqU.2 j hj).2.le⟩
    have hqyp : ∀ j, 0 < q.2 j := fun j => by
      by_cases hj : j ∈ J
      · have hpj : p.2 j = 1 := (Finset.mem_filter.1 hj).2
        have hqj : q.2 j = 1 := by simpa [f, hpj] using hfq (Sum.inr ⟨j, hj⟩)
        linarith
      · exact (hqU.2 j hj).1
    have hqsum : ∑ j, q.1 j = ∑ j, q.2 j := by
      have h := hfq (Sum.inl 0)
      have hp0 : f (Sum.inl 0) p = 0 := sub_eq_zero.2 hsum
      dsimp [f] at h hp0; linarith
    have hqprod : ∏ j, q.1 j = ∏ j, q.2 j := by
      have h := hfq (Sum.inl 1)
      have hplog : ∑ j, Real.log (p.1 j) = ∑ j, Real.log (p.2 j) := by
        rw [← Real.log_prod (fun j _ => (hxp j).ne'),
          ← Real.log_prod (fun j _ => (hyp j).ne'), hprod]
      have hqlog : ∑ j, Real.log (q.1 j) = ∑ j, Real.log (q.2 j) := by
        dsimp [f] at h; linarith
      calc ∏ j, q.1 j = ∏ j, Real.exp (Real.log (q.1 j)) :=
            prod_congr rfl fun j _ => (Real.exp_log (hqxp j)).symm
        _ = Real.exp (∑ j, Real.log (q.1 j)) := (Real.exp_sum _ _).symm
        _ = Real.exp (∑ j, Real.log (q.2 j)) := by rw [hqlog]
        _ = ∏ j, Real.exp (Real.log (q.2 j)) := Real.exp_sum _ _
        _ = ∏ j, q.2 j := prod_congr rfl fun j _ => Real.exp_log (hqyp j)
    have hqharm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, q.1 j =
        ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, q.2 j := by
      have h := hfq (Sum.inl 2)
      have hp2 : f (Sum.inl 2) p = 0 := sub_eq_zero.2 hp_inv_sum
      have hq_inv : ∑ j, (q.1 j)⁻¹ = ∑ j, (q.2 j)⁻¹ := by dsimp [f] at h hp2; linarith
      rw [sum_prod_erase_eq_prod_mul_sum_inv q.1 (fun j => (hqxp j).ne'),
        sum_prod_erase_eq_prod_mul_sum_inv q.2 (fun j => (hqyp j).ne'), hqprod, hq_inv]
    exact ⟨fun j => (hqxp j).le, hqy0, hqy01, hqsum, hqprod, hqharm⟩
  have hextr : IsLocalExtrOn φ {q : E | ∀ i, f i q = f i p} p :=
    Or.inr (Filter.eventually_iff_exists_mem.2 ⟨{q : E | ∀ i, f i q = f i p} ∩ U,
      inter_mem_nhdsWithin _ (hU_open.mem_nhds hpU),
      fun _ hq => hmax (hU_sub ⟨hq.2, hq.1⟩)⟩)
  obtain ⟨Λ, Λ₀, hΛ_nz, hΛ_eq⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hf' hφ'
  let α : ℝ := Λ (Sum.inl 0)
  let β : ℝ := Λ (Sum.inl 1)
  let γ : ℝ := Λ (Sum.inl 2)
  have h_eval_x : ∀ j : Fin N,
      α + β * (p.1 j)⁻¹ - γ * (p.1 j ^ 2)⁻¹ + (if j = ⟨0, hN0⟩ then Λ₀ else 0) = 0 := by
    intro j
    have h := congrArg (fun L : StrongDual ℝ E => L (Pi.single j 1, 0)) hΛ_eq
    rw [add_apply, sum_apply, Fintype.sum_sum_type, Fin.sum_univ_three, zero_apply] at h
    dsimp [f', φ'] at h
    have h0 : (Λ (Sum.inl 0) • (∑ i, Lx i - ∑ i, Ly i)) (Pi.single j 1, 0) = α := by
      simp [α, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply]
    have h1 : (Λ (Sum.inl 1) • (∑ i, (p.1 i)⁻¹ • Lx i - ∑ i, (p.2 i)⁻¹ • Ly i))
        (Pi.single j 1, 0) = β * (p.1 j)⁻¹ := by
      simp [β, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have h2 : (Λ (Sum.inl 2) •
          (∑ i, (-(p.1 i ^ 2)⁻¹) • Lx i - ∑ i, (-(p.2 i ^ 2)⁻¹) • Ly i))
        (Pi.single j 1, 0) = -(γ * (p.1 j ^ 2)⁻¹) := by
      simp [γ, smul_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have hinr : ∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (Pi.single j 1, 0) = 0 :=
      sum_eq_zero fun k _ => by rw [smul_apply, smul_eq_mul, hLy, Pi.zero_apply, mul_zero]
    have hφe : (Λ₀ • Lx ⟨0, hN0⟩) (Pi.single j 1, 0) = if j = ⟨0, hN0⟩ then Λ₀ else 0 := by
      rw [smul_apply, smul_eq_mul, hLx, Pi.single_apply]
      by_cases hj : j = ⟨0, hN0⟩ <;> simp [hj, Ne.symm]
    rw [h0, h1, h2, hinr, hφe, add_zero] at h
    linarith
  have h_eval_y_gen : ∀ j : Fin N,
      -α - β * (p.2 j)⁻¹ + γ * (p.2 j ^ 2)⁻¹ +
        (∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (0, Pi.single j 1)) = 0 := by
    intro j
    have h := congrArg (fun L : StrongDual ℝ E => L (0, Pi.single j 1)) hΛ_eq
    rw [add_apply, sum_apply, Fintype.sum_sum_type, Fin.sum_univ_three, zero_apply] at h
    dsimp [f', φ'] at h
    have h0 : (Λ (Sum.inl 0) • (∑ i, Lx i - ∑ i, Ly i)) (0, Pi.single j 1) = -α := by
      simp [α, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply]
    have h1 : (Λ (Sum.inl 1) • (∑ i, (p.1 i)⁻¹ • Lx i - ∑ i, (p.2 i)⁻¹ • Ly i))
        (0, Pi.single j 1) = -(β * (p.2 j)⁻¹) := by
      simp [β, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have h2 : (Λ (Sum.inl 2) •
          (∑ i, (-(p.1 i ^ 2)⁻¹) • Lx i - ∑ i, (-(p.2 i ^ 2)⁻¹) • Ly i))
        (0, Pi.single j 1) = γ * (p.2 j ^ 2)⁻¹ := by
      simp [γ, smul_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have hφe : (Λ₀ • Lx ⟨0, hN0⟩) (0, Pi.single j 1) = 0 := by
      rw [smul_apply, smul_eq_mul, hLx, Pi.zero_apply, mul_zero]
    rw [h0, h1, h2, hφe, add_zero] at h
    linarith
  have h_eval_y : ∀ j : Fin N, j ∉ J → α + β * (p.2 j)⁻¹ - γ * (p.2 j ^ 2)⁻¹ = 0 := by
    intro j hj
    have h := h_eval_y_gen j
    have hinr : ∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (0, Pi.single j 1) = 0 :=
      sum_eq_zero fun k _ => by
        have hkj : k.1 ≠ j := fun heq => hj (heq ▸ k.2)
        rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_of_ne hkj, mul_zero]
    rw [hinr, add_zero] at h
    linarith
  have h_eval_yJ : ∀ j : {j : Fin N // j ∈ J},
      Λ (Sum.inr j) = α + β * (p.2 j.1)⁻¹ - γ * (p.2 j.1 ^ 2)⁻¹ := by
    intro j
    have h := h_eval_y_gen j.1
    have hinr : ∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (0, Pi.single j.1 1) = Λ (Sum.inr j) := by
      rw [sum_eq_single j]
      · rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_same, mul_one]
      · intro k _ hkj
        rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_of_ne (fun heq => hkj (Subtype.ext heq)),
          mul_zero]
      · intro hmem; exact (hmem (mem_attach _ j)).elim
    rw [hinr] at h
    linarith
  have hαβγ_nz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra! hzero
    rcases hzero with ⟨hα0, hβ0, hγ0⟩
    have hΛ₀0 : Λ₀ = 0 := by
      have h := h_eval_x ⟨0, hN0⟩
      rw [hα0, hβ0, hγ0] at h
      simp only [↓reduceIte, zero_mul, add_zero, sub_zero, zero_add] at h
      exact h
    apply hΛ_nz
    change (Λ, Λ₀) = (0, 0)
    congr 1; funext i
    rcases i with k | j
    · fin_cases k <;> [exact hα0; exact hβ0; exact hγ0]
    · simp [h_eval_yJ j, hα0, hβ0, hγ0]
  have hroots : ∃ u v : ℝ, ∀ t : ℝ, α * t ^ 2 + β * t - γ = 0 → t = u ∨ t = v := by
    by_cases hα0 : α = 0
    · by_cases hβ0 : β = 0
      · have hγ0 : γ ≠ 0 := by tauto
        exact ⟨0, 0, fun t ht => by simp [hα0, hβ0, hγ0] at ht⟩
      · refine ⟨γ / β, γ / β, fun t ht => Or.inl ?_⟩
        rw [hα0, zero_mul, zero_add, sub_eq_zero] at ht
        exact eq_div_of_mul_eq hβ0 (by linarith)
    · by_cases hex : ∃ r : ℝ, α * r ^ 2 + β * r - γ = 0
      · obtain ⟨r, hr⟩ := hex
        refine ⟨r, -r - β / α, fun t ht => ?_⟩
        have hfac : (t - r) * (α * (t + r) + β) = 0 := by
          calc (t - r) * (α * (t + r) + β)
              = (α * t ^ 2 + β * t - γ) - (α * r ^ 2 + β * r - γ) := by ring
            _ = 0 := by rw [ht, hr, sub_self]
        rcases mul_eq_zero.1 hfac with htr | hsum_r
        · exact Or.inl (sub_eq_zero.1 htr)
        · right; field_simp [hα0]; linarith
      · push Not at hex
        exact ⟨0, 0, fun t ht => (hex t ht).elim⟩
  obtain ⟨u, v, huv_roots⟩ := hroots
  have hquad_x : ∀ j : Fin N, j ≠ ⟨0, hN0⟩ → p.1 j = u ∨ p.1 j = v := by
    intro j hj
    refine huv_roots (p.1 j) ?_
    have h := h_eval_x j
    simp only [hj, ↓reduceIte, add_zero] at h
    have hmul := congrArg (· * p.1 j ^ 2) h
    field_simp [(hxp j).ne'] at hmul
    linarith
  have hquad_y : ∀ j : Fin N, j ∉ J → p.2 j = u ∨ p.2 j = v := by
    intro j hj
    refine huv_roots (p.2 j) ?_
    have hmul := congrArg (· * p.2 j ^ 2) (h_eval_y j hj)
    field_simp [(hyp j).ne'] at hmul
    linarith
  have hdisj : ∀ j k : Fin N, p.1 j ≠ p.2 k := by
    intro j k heq
    have hj_ne0 : j ≠ ⟨0, hN0⟩ := by
      intro hj0; subst hj0
      have hy_le1 : p.2 k ≤ 1 := (hy01 k).2
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    subst hn_eq
    have hj0_ne : j ≠ 0 := hj_ne0
    have h_lower' : (n : ℝ) - 1 ≤ p.1 0 := by
      have hcast : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
      have hp00 : p.1 0 = p.1 ⟨0, hN0⟩ := rfl
      linarith
    have hred := fourMean_reduce_succAbove (by omega : 3 ≤ n) hx0 hy01 hsum hprod hharm h_lower'
      hj0_ne (Or.inl ⟨heq, (hxp j).ne'⟩)
    let j₁ : Fin (n + 1) := if j = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hj₁_ne0 : j₁ ≠ 0 := by dsimp [j₁]; split_ifs <;> simp [Fin.ext_iff]
    have hj₁_nej : j₁ ≠ j := by
      dsimp [j₁]
      split_ifs with h
      · rw [h]; simp [Fin.ext_iff]
      · exact Ne.symm h
    exact (hxp j₁).ne' (hred.2.1 j₁ hj₁_ne0 hj₁_nej)
  by_cases hall1 : ∀ j : Fin N, p.2 j = 1
  · have hsumN : ∑ j : Fin N, p.1 j = (N : ℝ) := by rw [hsum]; simp [hall1]
    have hprod1 : ∏ j : Fin N, p.1 j = 1 := by rw [hprod]; simp [hall1]
    have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN0
    let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
    have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < w j := fun _ _ => inv_pos.2 hN_posR
    have hw_sum : ∑ j : Fin N, w j = 1 := by simp [w, hN_posR.ne']
    have hamgm_eq : ∏ j : Fin N, p.1 j ^ w j = ∑ j : Fin N, w j * p.1 j := by
      have hL : ∏ j : Fin N, p.1 j ^ w j = 1 := by
        calc ∏ j : Fin N, p.1 j ^ (N : ℝ)⁻¹ = (∏ j : Fin N, p.1 j) ^ (N : ℝ)⁻¹ := by
              rw [Real.finsetProd_rpow Finset.univ p.1 (fun j _ => hx0 j) (N : ℝ)⁻¹]
          _ = 1 := by rw [hprod1, Real.one_rpow]
      have hR : ∑ j : Fin N, w j * p.1 j = 1 := by simp [w, ← mul_sum, hsumN, hN_posR.ne']
      rw [hL, hR]
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w p.1
      hw_pos hw_sum (fun j _ => hx0 j)).1 hamgm_eq
    have hNx : (N : ℝ) * p.1 ⟨0, hN0⟩ = (N : ℝ) := by
      calc (N : ℝ) * p.1 ⟨0, hN0⟩ = ∑ j : Fin N, p.1 j := by
            simp [fun j => hconst j (mem_univ j) ⟨0, hN0⟩ (mem_univ _)]
        _ = (N : ℝ) := hsumN
    have hx0_1 : p.1 ⟨0, hN0⟩ = 1 := mul_left_cancel₀ hN_posR.ne' (by linarith)
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · push Not at hall1
    obtain ⟨k₀, hk₀_ne1⟩ := hall1
    have hk₀_notJ : k₀ ∉ J := fun hmem => hk₀_ne1 (Finset.mem_filter.1 hmem).2
    let v' : ℝ := p.2 k₀
    let u' : ℝ := if v' = u then v else u
    have hv'_uv : v' = u ∨ v' = v := hquad_y k₀ hk₀_notJ
    have huv_sym : ∀ t : ℝ, t = u ∨ t = v ↔ t = u' ∨ t = v' := by
      intro t
      by_cases huv_eq : u = v
      · subst huv_eq; rcases hv'_uv with h | h <;> simp [u', h]
      · rcases hv'_uv with h | h <;> simp [u', h, Ne.symm huv_eq, or_comm]
    have hx_u' : ∀ j : Fin N, j ≠ ⟨0, hN0⟩ → p.1 j = u' := fun j hj =>
      ((huv_sym (p.1 j)).1 (hquad_x j hj)).resolve_right (hdisj j k₀)
    have h1ne0 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
    have hx1_u' : p.1 ⟨1, by omega⟩ = u' := hx_u' ⟨1, by omega⟩ h1ne0
    have hy_v'1 : ∀ j : Fin N, p.2 j = v' ∨ p.2 j = 1 := fun j => by
      by_cases hjJ : j ∈ J
      · exact Or.inr (Finset.mem_filter.1 hjJ).2
      · exact Or.inl (((huv_sym (p.2 j)).1 (hquad_y j hjJ)).resolve_left
          fun hju => hdisj ⟨1, by omega⟩ j (hx1_u'.trans hju.symm))
    have hu'_pos : 0 < u' := by rw [← hx1_u']; exact hxp _
    have hv'_pos : 0 < v' := hyp k₀
    have hv'_lt1 : v' < 1 := lt_of_le_of_ne (hy01 k₀).2 hk₀_ne1
    have huv'_ne : u' ≠ v' := by rw [← hx1_u']; exact hdisj _ _
    have hu'_ne1 : u' ≠ 1 := by rw [← hx1_u', ← hy0]; exact hdisj _ _
    let Sv : Finset (Fin N) := Finset.univ.filter (fun j => p.2 j = v')
    let r : ℕ := Sv.card
    have hr1 : 1 ≤ r := Finset.card_pos.2 ⟨k₀, Finset.mem_filter.2 ⟨mem_univ k₀, rfl⟩⟩
    have h0_notSv : ⟨0, hN0⟩ ∉ Sv := fun hmem =>
      hv'_lt1.ne (hy0.symm.trans (Finset.mem_filter.1 hmem).2).symm
    have hrN : r ≤ N - 1 := by
      have hsub : Sv ⊆ Finset.univ.erase ⟨0, hN0⟩ := fun j hj =>
        mem_erase.2 ⟨fun h0 => h0_notSv (h0 ▸ hj), mem_univ j⟩
      simpa [card_erase_of_mem (mem_univ _)] using Finset.card_le_card hsub
    have hSv_mem : ∀ j ∈ Sv, p.2 j = v' := fun j hj => (Finset.mem_filter.1 hj).2
    have hSv_compl : ∀ j ∈ Svᶜ, p.2 j = 1 := fun j hj =>
      (hy_v'1 j).resolve_left fun h => (Finset.mem_compl.1 hj) (Finset.mem_filter.2 ⟨mem_univ j, h⟩)
    have hE1 : p.1 ⟨0, hN0⟩ + ((N : ℝ) - 1) * u' = ((N : ℝ) - r) + (r : ℝ) * v' := by
      have hx := sum_erase0_const hN0 p.1 u' hx_u'
      have hy := sum_filter_compl_const Sv p.2 v' 1 hSv_mem hSv_compl
      linarith
    have hE2 : p.1 ⟨0, hN0⟩ * u' ^ (N - 1) = v' ^ r := by
      have hxprod : ∏ j : Fin N, p.1 j = p.1 ⟨0, hN0⟩ * u' ^ (N - 1) := by
        rw [← mul_prod_erase Finset.univ p.1 (mem_univ ⟨0, hN0⟩),
          prod_congr rfl fun j hj => hx_u' j (ne_of_mem_erase hj), prod_const,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have hyprod : ∏ j : Fin N, p.2 j = v' ^ r := by
        rw [← Finset.prod_mul_prod_compl Sv p.2, prod_congr rfl hSv_mem,
          prod_congr rfl hSv_compl, prod_const, prod_const_one, mul_one]
      linarith
    have hE3 : (p.1 ⟨0, hN0⟩)⁻¹ + ((N : ℝ) - 1) * u'⁻¹ = ((N : ℝ) - r) + (r : ℝ) * v'⁻¹ := by
      have hx := sum_erase0_const hN0 (fun j => (p.1 j)⁻¹) u'⁻¹ fun j hj => by rw [hx_u' j hj]
      have hy := sum_filter_compl_const Sv (fun j => (p.2 j)⁻¹) v'⁻¹ 1
        (fun j hj => by rw [hSv_mem j hj]) (fun j hj => by rw [hSv_compl j hj, inv_one])
      linarith
    rcases lt_or_gt_of_ne huv'_ne with huv_lt | hvu_lt
    · have hpowN : u' * u' ^ (N - 1) = u' ^ N := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
      have h_eq : ((N : ℝ) - 1) * u' ^ N - ((N : ℝ) - r) * u' ^ (N - 1) -
          (r : ℝ) * v' * u' ^ (N - 1) + v' ^ r = 0 := by
        have hmul := congrArg (· * u' ^ (N - 1)) hE1
        have h1 : (p.1 ⟨0, hN0⟩ + ((N : ℝ) - 1) * u') * u' ^ (N - 1) =
            v' ^ r + ((N : ℝ) - 1) * u' ^ N := by
          rw [add_mul, hE2, mul_assoc, hpowN]
        have h2 : (((N : ℝ) - r) + (r : ℝ) * v') * u' ^ (N - 1) =
            ((N : ℝ) - r) * u' ^ (N - 1) + (r : ℝ) * v' * u' ^ (N - 1) := by ring
        linarith
      exact fourMeanAuxTwo_ne_zero hN hr1 hrN hu'_pos huv_lt hv'_lt1 h_eq
    · have hr_le2 : ((N : ℝ) - 1 - r) * v' ≤ 2 - (r : ℝ) := by
        have hN1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        nlinarith
      have hNr1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 - r := by
        have hrN_R : (r : ℝ) ≤ (N : ℝ) - 1 := by
          have := (Nat.cast_le (α := ℝ)).2 hrN
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
        linarith
      have hr2_le : r ≤ 2 := by
        have h0 : (0 : ℝ) ≤ ((N : ℝ) - 1 - r) * v' := mul_nonneg hNr1_nonneg hv'_pos.le
        exact_mod_cast (by linarith : (r : ℝ) ≤ 2)
      have hr_ne2 : r ≠ 2 := fun hr2 => by
        have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
        rw [hr2, Nat.cast_ofNat] at hr_le2; nlinarith
      have hr_eq1 : r = 1 := by omega
      rw [hr_eq1] at hE1 hE2 hE3
      simp only [Nat.cast_one, pow_one, one_mul] at hE1 hE2 hE3
      have hx0_ne : p.1 ⟨0, hN0⟩ ≠ 0 := (hxp _).ne'
      have hu'_ne0 : u' ≠ 0 := hu'_pos.ne'
      have hv'_ne0 : v' ≠ 0 := hv'_pos.ne'
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h_recip : p.1 ⟨0, hN0⟩ / u' + u' / p.1 ⟨0, hN0⟩ = v' + v'⁻¹ := by
        have hmul13 := congrArg₂ (· * ·) hE1 hE3
        have h1 : (p.1 ⟨0, hN0⟩ + ((N : ℝ) - 1) * u') *
              ((p.1 ⟨0, hN0⟩)⁻¹ + ((N : ℝ) - 1) * u'⁻¹) =
            1 + ((N : ℝ) - 1) ^ 2 + ((N : ℝ) - 1) * (p.1 ⟨0, hN0⟩ / u' + u' / p.1 ⟨0, hN0⟩) := by
          field_simp [hx0_ne, hu'_ne0]; ring
        have h2 : (((N : ℝ) - 1) + v') * (((N : ℝ) - 1) + v'⁻¹) =
            1 + ((N : ℝ) - 1) ^ 2 + ((N : ℝ) - 1) * (v' + v'⁻¹) := by
          field_simp [hv'_ne0]; ring
        exact mul_left_cancel₀ hN1_pos.ne' (by linarith)
      let w : ℝ := p.1 ⟨0, hN0⟩ / u'
      have hw_pos : 0 < w := div_pos (hxp _) hu'_pos
      have h_quad : (w - v') * (w * v' - 1) = 0 := by
        have hw_recip : w + w⁻¹ = v' + v'⁻¹ := by simpa [w, inv_div] using h_recip
        have hmul := congrArg (· * (w * v')) hw_recip
        field_simp [hw_pos.ne', hv'_ne0] at hmul
        linear_combination hmul
      rcases mul_eq_zero.1 h_quad with hwv | hwv_inv
      · have hx0_uv : p.1 ⟨0, hN0⟩ = u' * v' :=
          ((div_eq_iff hu'_ne0).1 (sub_eq_zero.1 hwv)).trans (mul_comm _ _)
        have huN1 : u' ^ N = 1 := by
          have hpow : v' * u' ^ N = v' := by
            calc v' * u' ^ N = v' * (u' * u' ^ (N - 1)) := by
                  rw [mul_comm u', ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
              _ = (u' * v') * u' ^ (N - 1) := by ring
              _ = v' := by rw [← hx0_uv, hE2]
          exact mul_left_cancel₀ hv'_ne0 (by linarith)
        exact hu'_ne1 ((pow_left_inj₀ hu'_pos.le zero_le_one (by omega : N ≠ 0)).1
          (huN1.trans (one_pow N).symm))
      · have hx0_v : p.1 ⟨0, hN0⟩ * v' = u' := by
          have h1 : w * v' = 1 := sub_eq_zero.1 hwv_inv
          dsimp [w] at h1; field_simp [hu'_ne0] at h1; exact h1
        have huN_v2 : u' ^ N = v' ^ 2 := by
          calc u' ^ N = u' * u' ^ (N - 1) := by
                rw [mul_comm u', ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
            _ = v' * (p.1 ⟨0, hN0⟩ * u' ^ (N - 1)) := by rw [← hx0_v]; ring
            _ = v' ^ 2 := by rw [hE2]; ring
        let t : ℝ := Real.sqrt u'
        have ht_pos : 0 < t := Real.sqrt_pos.2 hu'_pos
        have ht_sq : t ^ 2 = u' := Real.sq_sqrt hu'_pos.le
        have hv'_eq : v' = t ^ N := by
          have hsq : v' ^ 2 = (t ^ N) ^ 2 := by
            calc v' ^ 2 = u' ^ N := huN_v2.symm
              _ = (t ^ 2) ^ N := by rw [ht_sq]
              _ = (t ^ N) ^ 2 := by rw [← pow_mul, mul_comm 2 N, pow_mul]
          exact (pow_left_inj₀ hv'_pos.le (pow_nonneg ht_pos.le N) (by omega : 2 ≠ 0)).1 hsq
        have ht_ne1 : t ≠ 1 := fun ht1 => hv'_lt1.ne (by rw [hv'_eq, ht1, one_pow])
        have hx0_t : p.1 ⟨0, hN0⟩ * t ^ (N - 2) = 1 := by
          have hpow : t ^ N = t ^ (N - 2) * t ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ N)]
          have h1 : p.1 ⟨0, hN0⟩ * t ^ N = t ^ 2 := by rw [← hv'_eq, hx0_v, ht_sq]
          rw [hpow, ← mul_assoc] at h1
          exact mul_right_cancel₀ (pow_pos ht_pos 2).ne' (by linarith [h1])
        have h_poly :
            t ^ (2 * N - 2) - ((N : ℝ) - 1) * t ^ N + ((N : ℝ) - 1) * t ^ (N - 2) - 1 = 0 := by
          have hmul := congrArg (· * t ^ (N - 2)) hE1
          have hpow1 : u' * t ^ (N - 2) = t ^ N := by
            rw [← ht_sq, ← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ N)]
          have hpow2 : v' * t ^ (N - 2) = t ^ (2 * N - 2) := by
            rw [hv'_eq, ← pow_add]; congr 1; omega
          have h1 : (p.1 ⟨0, hN0⟩ + ((N : ℝ) - 1) * u') * t ^ (N - 2) =
              1 + ((N : ℝ) - 1) * t ^ N := by
            rw [add_mul, hx0_t, mul_assoc, hpow1]
          have h2 : (((N : ℝ) - 1) + v') * t ^ (N - 2) =
              ((N : ℝ) - 1) * t ^ (N - 2) + t ^ (2 * N - 2) := by
            rw [add_mul, hpow2]
          linarith
        exact fourMeanAuxPoly_ne_zero hN ht_pos ht_ne1 h_poly

private lemma fourMean_zero_char {N : ℕ} (hN : 4 ≤ N) {x y : Fin N → ℝ}
    (hxy : fourMeanConstraints (by omega) x y) (hx_ge : (N : ℝ) - 2 ≤ x ⟨0, by omega⟩)
    (hz : ∃ j : Fin N, x j = 0 ∨ y j = 0) :
    x ⟨0, by omega⟩ = (N : ℝ) - 2 ∧
    (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → x j = 0) ∧
    ∃ k₁ k₂ : Fin N, k₁ ≠ k₂ ∧ y k₁ = 0 ∧ y k₂ = 0 ∧
      ∀ j : Fin N, j ≠ k₁ → j ≠ k₂ → y j = 1 := by
  have hN0 : 0 < N := by omega
  rcases (fourMeanConstraints_iff hN0 x y).1 hxy with ⟨hx0, _, hy01, hsum, hprod, hharm⟩
  obtain ⟨j, hj⟩ := hz
  have hprod_x0 : ∏ i, x i = 0 := by
    rcases hj with hxj | hyj
    · exact prod_eq_zero (mem_univ j) hxj
    · rw [hprod]; exact prod_eq_zero (mem_univ j) hyj
  have hprod_y0 : ∏ i, y i = 0 := by rw [← hprod, hprod_x0]
  obtain ⟨j₀, _, hxj₀⟩ := prod_eq_zero_iff.1 hprod_x0
  obtain ⟨k₀, _, hyk₀⟩ := prod_eq_zero_iff.1 hprod_y0
  have hj₀_ne0 : j₀ ≠ ⟨0, hN0⟩ := fun heq => by
    rw [heq] at hxj₀
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  subst hn_eq
  have hcast : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
  have hx00 : x 0 = x ⟨0, hN0⟩ := rfl
  have h_ge' : (n : ℝ) - 1 ≤ x 0 := by linarith
  have hred := fourMean_reduce_succAbove (by omega : 3 ≤ n) hx0 hy01 hsum hprod hharm h_ge'
    hj₀_ne0 (Or.inr ⟨hxj₀, hyk₀⟩)
  refine ⟨by linarith [hred.1], fun j hj => ?_, k₀, hred.2.2 ⟨hxj₀, hyk₀⟩⟩
  by_cases hjj₀ : j = j₀
  · exact hjj₀ ▸ hxj₀
  · exact hred.2.1 j hj hjj₀

/-- **Solution to the normalized four-mean problem**: for `N ≥ 4`, the maximum value of `x 0`
subject to `fourMeanConstraints` is `N - 2`, attained uniquely when `x j = 0` for all `j ≠ 0`
and all but two `y j` equal `1`, the remaining two being equal to `0`. -/
theorem fourMeanProblem_soln {N : ℕ} (hN : 4 ≤ N) :
    (∀ x y : Fin N → ℝ, fourMeanConstraints (by omega) x y →
      x ⟨0, by omega⟩ ≤ (N : ℝ) - 2) ∧
    (∀ x y : Fin N → ℝ, fourMeanConstraints (by omega) x y →
      (x ⟨0, by omega⟩ = (N : ℝ) - 2 ↔
        (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → x j = 0) ∧
          ∃ k₁ k₂ : Fin N, k₁ ≠ k₂ ∧ y k₁ = 0 ∧ y k₂ = 0 ∧
            ∀ j : Fin N, j ≠ k₁ → j ≠ k₂ → y j = 1)) ∧
    (∃ x y : Fin N → ℝ, fourMeanConstraints (by omega) x y ∧
      x ⟨0, by omega⟩ = (N : ℝ) - 2) := by
  have hN0 : 0 < N := by omega
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | fourMeanConstraints hN0 p.1 p.2}
  have hk : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hk1 : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]; omega
  have hk2 : (⟨N - 1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]; omega
  have h_ex : (canonicalExtremizer4X N hN0,
      canonicalExtremizer4Y N ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩) ∈ S :=
    canonicalExtremizer4_mem hN hk hk1 hk2
  obtain ⟨p, hpS, hpMax⟩ := (isCompact_fourMeanSet hN0).exists_isMaxOn
    ⟨_, h_ex⟩ (continuous_apply ⟨0, hN0⟩ |>.comp continuous_fst).continuousOn
  have hp_ge : (N : ℝ) - 2 ≤ p.1 ⟨0, hN0⟩ := by simpa [canonicalExtremizer4X] using hpMax h_ex
  have hp_le : p.1 ⟨0, hN0⟩ ≤ (N : ℝ) - 2 :=
    (fourMean_zero_char hN hpS hp_ge (isMaxOn_exists_zero hN hpS hpMax)).1.le
  have hbound : ∀ x y : Fin N → ℝ, fourMeanConstraints hN0 x y → x ⟨0, hN0⟩ ≤ (N : ℝ) - 2 :=
    fun x y hxy => le_trans (hpMax (show (x, y) ∈ S from hxy)) hp_le
  refine ⟨hbound, fun x y hxy => ⟨fun hx_eq => ?_, ?_⟩, ?_⟩
  · have hxy_max : IsMaxOn (fun q => q.1 ⟨0, hN0⟩) S (x, y) := fun q hq => by
      have := hbound q.1 q.2 hq; dsimp at this ⊢; linarith
    exact (fourMean_zero_char hN hxy hx_eq.ge (isMaxOn_exists_zero hN hxy hxy_max)).2
  · rintro ⟨hx_zero, k₁, k₂, hk_ne, hyk₁, hyk₂, hy_one⟩
    rcases (fourMeanConstraints_iff hN0 x y).1 hxy with ⟨_, _, _, hsum, _, _⟩
    have hxsum : ∑ j, x j = x ⟨0, hN0⟩ := by
      rw [← add_sum_erase Finset.univ x (mem_univ ⟨0, hN0⟩),
        sum_eq_zero fun j hj => hx_zero j (ne_of_mem_erase hj), add_zero]
    have hysum : ∑ j, y j = (N : ℝ) - 2 := sum_eq_sub_two hk_ne hyk₁ hyk₂ hy_one
    linarith
  · exact ⟨canonicalExtremizer4X N hN0,
      canonicalExtremizer4Y N ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩, h_ex,
      by simp [canonicalExtremizer4X]⟩

/-! ### Main four-mean theorem and corollary -/

private lemma sup'_comp_perm {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (f ∘ σ) =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => Finset.le_sup' f (Finset.mem_univ (σ j)))
    (Finset.sup'_le _ _ fun j _ => ?_)
  have hj : (f ∘ σ) (σ.symm j) = f j := by simp
  rw [← hj]
  exact Finset.le_sup' (f ∘ σ) (Finset.mem_univ (σ.symm j))

private lemma sum_prod_erase_comp_perm {N : ℕ} (f : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, f (σ j) =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, f j := by
  have h1 : ∀ k : Fin N,
      ∏ j ∈ Finset.univ.erase k, f (σ j) = ∏ j ∈ Finset.univ.erase (σ k), f j := fun k =>
    Finset.prod_equiv σ (fun j => by simp [Finset.mem_erase, σ.injective.ne_iff]) (fun _ _ => rfl)
  simp_rw [h1]
  exact Equiv.sum_comp σ (fun k : Fin N => ∏ j ∈ Finset.univ.erase k, f j)

/-- **Four-mean theorem**: for `N ≥ 4` and nonnegative `N`-tuples `x, y : Fin N → ℝ` with
`∑ x_j = ∑ y_j`, `∏ x_j = ∏ y_j`, and `∑ k, ∏_{j ≠ k} x_j = ∑ k, ∏_{j ≠ k} y_j`, we have
`max_j x_j ≤ (N - 2) * max_j y_j`. Equality holds if and only if there exists `c ≥ 0` such that,
after permuting `x` and `y` into decreasing order, `x = c (N - 2, 0, ..., 0)` and
`y = c (1, ..., 1, 0, 0)`. -/
theorem fourMeanTheorem {N : ℕ} (hN : 4 ≤ N) (x y : Fin N → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hsum : ∑ j, x j = ∑ j, y j) (hprod : ∏ j, x j = ∏ j, y j)
    (hharm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, x j =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, y j) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x ≤
      ((N : ℝ) - 2) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ∧
    (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x =
        ((N : ℝ) - 2) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∃ σ τ : Equiv.Perm (Fin N),
        (∀ j, x (σ j) = if j = ⟨0, by omega⟩ then c * ((N : ℝ) - 2) else 0) ∧
        (∀ j, y (τ j) = if j = ⟨N - 2, by omega⟩ ∨ j = ⟨N - 1, by omega⟩ then 0 else c)) := by
  have hN0 : 0 < N := by omega
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN0⟩, Finset.mem_univ _⟩
  let mx : ℝ := Finset.univ.sup' hne x
  let my : ℝ := Finset.univ.sup' hne y
  change mx ≤ ((N : ℝ) - 2) * my ∧
    (mx = ((N : ℝ) - 2) * my ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∃ σ τ : Equiv.Perm (Fin N),
        (∀ j, x (σ j) = if j = ⟨0, hN0⟩ then c * ((N : ℝ) - 2) else 0) ∧
        (∀ j, y (τ j) = if j = ⟨N - 2, by omega⟩ ∨ j = ⟨N - 1, by omega⟩ then 0 else c))
  have hmy_nonneg : 0 ≤ my := le_trans (hy ⟨0, hN0⟩) (Finset.le_sup' y (Finset.mem_univ ⟨0, hN0⟩))
  rcases eq_or_lt_of_le hmy_nonneg with hmy0 | hmy_pos
  · have hy_zero : ∀ j, y j = 0 := fun j =>
      le_antisymm (le_trans (Finset.le_sup' y (Finset.mem_univ j)) hmy0.symm.le) (hy j)
    have hsumx0 : ∑ j, x j = 0 := by rw [hsum]; simp [hy_zero]
    have hx_zero : ∀ j, x j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hsumx0 j (mem_univ j)
    have hmx0 : mx = 0 := le_antisymm (Finset.sup'_le _ _ fun j _ => (hx_zero j).le)
      (le_trans (hx ⟨0, hN0⟩) (Finset.le_sup' x (Finset.mem_univ ⟨0, hN0⟩)))
    refine ⟨by rw [hmx0, ← hmy0, mul_zero], ⟨fun _ => ?_, fun _ => by rw [hmx0, ← hmy0, mul_zero]⟩⟩
    exact ⟨0, le_rfl, Equiv.refl _, Equiv.refl _,
      fun j => by simp [hx_zero], fun j => by simp [hy_zero]⟩
  · obtain ⟨ix, _, hix⟩ := Finset.exists_mem_eq_sup' hne x
    obtain ⟨iy, _, hiy⟩ := Finset.exists_mem_eq_sup' hne y
    let σ₀ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hN0⟩ ix
    let τ₀ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hN0⟩ iy
    let x' : Fin N → ℝ := fun j => x (σ₀ j) / my
    let y' : Fin N → ℝ := fun j => y (τ₀ j) / my
    have hcon : fourMeanConstraints hN0 x' y' := by
      rw [fourMeanConstraints_iff]
      refine ⟨fun j => div_nonneg (hx _) hmy_pos.le, ?_,
        fun j => ⟨div_nonneg (hy _) hmy_pos.le, ?_⟩, ?_, ?_, ?_⟩
      · dsimp [y', τ₀]; rw [Equiv.swap_apply_left, ← hiy, div_self hmy_pos.ne']
      · exact (div_le_one hmy_pos).2 (Finset.le_sup' y (Finset.mem_univ _))
      · simp only [x', y', ← sum_div]; rw [Equiv.sum_comp σ₀ x, Equiv.sum_comp τ₀ y, hsum]
      · simp only [x', y', prod_div_distrib, Equiv.prod_comp σ₀ x, Equiv.prod_comp τ₀ y, hprod]
      · have hcard : ∀ k : Fin N, (Finset.univ.erase k).card = N - 1 := fun k => by
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        simp only [x', y', prod_div_distrib, prod_const, hcard, ← sum_div]
        rw [sum_prod_erase_comp_perm x σ₀, sum_prod_erase_comp_perm y τ₀, hharm]
    have hsoln := fourMeanProblem_soln hN
    have hx'0_le : x' ⟨0, hN0⟩ ≤ (N : ℝ) - 2 := hsoln.1 x' y' hcon
    have hx'0_eq : x' ⟨0, hN0⟩ = mx / my := by dsimp [x', σ₀]; rw [Equiv.swap_apply_left, ← hix]
    have hineq : mx ≤ ((N : ℝ) - 2) * my := by rwa [hx'0_eq, div_le_iff₀ hmy_pos] at hx'0_le
    refine ⟨hineq, ⟨fun heq => ?_, fun ⟨c, hc, σ, τ, hσ, hτ⟩ => ?_⟩⟩
    · have hx'0_eq_N : x' ⟨0, hN0⟩ = (N : ℝ) - 2 := by
        rw [hx'0_eq, heq, mul_div_cancel_right₀ _ hmy_pos.ne']
      obtain ⟨hx'_zero, k₁, k₂, hk_ne, hy'k₁, hy'k₂, hy'_one⟩ :=
        (hsoln.2.1 x' y' hcon).1 hx'0_eq_N
      let a₁ : Fin N := ⟨N - 2, by omega⟩
      let a₂ : Fin N := ⟨N - 1, by omega⟩
      have ha_ne : a₁ ≠ a₂ := by simp [a₁, a₂, Fin.ext_iff]; omega
      let s₁ : Equiv.Perm (Fin N) := Equiv.swap a₁ k₁
      let s₂ : Equiv.Perm (Fin N) := Equiv.swap (s₁ a₂) k₂
      let π : Equiv.Perm (Fin N) := s₂ * s₁
      have hπ1 : π a₁ = k₁ := by
        have h1 : s₁ a₂ ≠ k₁ := fun h =>
          ha_ne (s₁.injective (h.trans (Equiv.swap_apply_left a₁ k₁).symm)).symm
        change s₂ (s₁ a₁) = k₁
        rw [Equiv.swap_apply_left a₁ k₁]
        exact Equiv.swap_apply_of_ne_of_ne h1.symm hk_ne
      have hπ2 : π a₂ = k₂ := by
        change s₂ (s₁ a₂) = k₂; exact Equiv.swap_apply_left (s₁ a₂) k₂
      refine ⟨my, hmy_pos.le, σ₀, τ₀ * π, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = ⟨0, hN0⟩
        · subst hj
          have h1 := hx'0_eq_N; dsimp [x'] at h1
          rw [div_eq_iff hmy_pos.ne'] at h1; simp only [↓reduceIte]; linarith
        · have h1 := hx'_zero j hj; dsimp [x'] at h1
          simp only [hj, ↓reduceIte]
          exact (div_eq_zero_iff.1 h1).resolve_right hmy_pos.ne'
      · simp only [Equiv.Perm.mul_apply]
        by_cases hj : j = a₁ ∨ j = a₂
        · have hj' : j = ⟨N - 2, by omega⟩ ∨ j = ⟨N - 1, by omega⟩ := hj
          simp only [hj', ↓reduceIte]
          rcases hj with rfl | rfl
          · rw [hπ1]; exact (div_eq_zero_iff.1 hy'k₁).resolve_right hmy_pos.ne'
          · rw [hπ2]; exact (div_eq_zero_iff.1 hy'k₂).resolve_right hmy_pos.ne'
        · have hj' : ¬(j = ⟨N - 2, by omega⟩ ∨ j = ⟨N - 1, by omega⟩) := hj
          simp only [hj', ↓reduceIte]; push Not at hj
          have hne_k₁ : π j ≠ k₁ := fun h => hj.1 (π.injective (h.trans hπ1.symm))
          have hne_k₂ : π j ≠ k₂ := fun h => hj.2 (π.injective (h.trans hπ2.symm))
          have h1 := hy'_one (π j) hne_k₁ hne_k₂; dsimp [y'] at h1
          rw [div_eq_iff hmy_pos.ne'] at h1; linarith
    · have hN2_nonneg : (0 : ℝ) ≤ (N : ℝ) - 2 := by
        have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hmx_eq : mx = c * ((N : ℝ) - 2) := by
        change Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ x = _
        rw [← sup'_comp_perm hN0 x σ]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
        · rw [Function.comp_apply, hσ j]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hc hN2_nonneg
        · simpa [Function.comp_apply, hσ ⟨0, hN0⟩] using
            Finset.le_sup' (x ∘ σ) (Finset.mem_univ ⟨0, hN0⟩)
      have hmy_eq : my = c := by
        change Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ y = _
        rw [← sup'_comp_perm hN0 y τ]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
        · rw [Function.comp_apply, hτ j]; split_ifs <;> [exact hc; exact le_rfl]
        · have h0_ne1 : (⟨0, hN0⟩ : Fin N) ≠ ⟨N - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
          have h0_ne2 : (⟨0, hN0⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          simpa [Function.comp_apply, hτ ⟨0, hN0⟩, h0_ne1, h0_ne2] using
            Finset.le_sup' (y ∘ τ) (Finset.mem_univ ⟨0, hN0⟩)
      rw [hmx_eq, hmy_eq, mul_comm]

private lemma sup'_inv_eq_inv_inf' {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ j, 0 < f j) :
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j => (f j)⁻¹) =
      (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f)⁻¹ := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hm_pos : 0 < Finset.univ.inf' hne f := (Finset.lt_inf'_iff hne).2 fun j _ => hf j
  refine le_antisymm (Finset.sup'_le _ _ fun j _ =>
      inv_anti₀ hm_pos (Finset.inf'_le f (Finset.mem_univ j))) ?_
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne f
  calc (Finset.univ.inf' hne f)⁻¹ = (f j₀)⁻¹ := by rw [hj₀]
    _ ≤ Finset.univ.sup' hne (fun j => (f j)⁻¹) :=
      Finset.le_sup' (fun j => (f j)⁻¹) (Finset.mem_univ j₀)

/-- **Four-mean corollary**: for `N ≥ 4` and strictly positive `N`-tuples `x, y : Fin N → ℝ` whose
arithmetic, geometric, and harmonic means agree, both strict inequalities
`max_j x_j < (N - 2) * max_j y_j` and `min_j x_j < (N - 2) * min_j y_j` hold. -/
theorem fourMeanCorollary {N : ℕ} (hN : 4 ≤ N) (x y : Fin N → ℝ)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (ham : (∑ j, x j) / N = (∑ j, y j) / N)
    (hgm : (∏ j, x j) ^ ((N : ℝ)⁻¹) = (∏ j, y j) ^ ((N : ℝ)⁻¹))
    (hhm : (N : ℝ) / (∑ j, (x j)⁻¹) = (N : ℝ) / (∑ j, (y j)⁻¹)) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x <
      ((N : ℝ) - 2) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ∧
    Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x <
      ((N : ℝ) - 2) * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y := by
  have hN0 : 0 < N := by omega
  have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hsum : ∑ j, x j = ∑ j, y j := mul_left_cancel₀ (inv_ne_zero hN_posR.ne')
    (by simpa [div_eq_mul_inv, mul_comm] using ham)
  have hprod : ∏ j, x j = ∏ j, y j := by
    have hpx : 0 < ∏ j, x j := prod_pos fun j _ => hx j
    have hpy : 0 < ∏ j, y j := prod_pos fun j _ => hy j
    have hpow := congrArg (· ^ (N : ℝ)) hgm
    rwa [Real.rpow_inv_rpow hpx.le hN_posR.ne', Real.rpow_inv_rpow hpy.le hN_posR.ne'] at hpow
  have hinv_sum : ∑ j, (x j)⁻¹ = ∑ j, (y j)⁻¹ := by
    have hsx : 0 < ∑ j, (x j)⁻¹ := sum_pos (fun j _ => inv_pos.2 (hx j)) ⟨⟨0, hN0⟩, mem_univ _⟩
    have hsy : 0 < ∑ j, (y j)⁻¹ := sum_pos (fun j _ => inv_pos.2 (hy j)) ⟨⟨0, hN0⟩, mem_univ _⟩
    field_simp [hN_posR.ne', hsx.ne', hsy.ne'] at hhm
    simpa [one_div] using hhm.symm
  have hharm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, x j =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, y j := by
    rw [sum_prod_erase_eq_prod_mul_sum_inv x (fun j => (hx j).ne'),
      sum_prod_erase_eq_prod_mul_sum_inv y (fun j => (hy j).ne'), hprod, hinv_sum]
  have hmax_thm := fourMeanTheorem hN x y (fun j => (hx j).le) (fun j => (hy j).le)
    hsum hprod hharm
  have hmax_lt : Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ x <
      ((N : ℝ) - 2) * Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ y := by
    refine lt_of_le_of_ne hmax_thm.1 fun heq => ?_
    obtain ⟨_, _, σ, _, hσ, _⟩ := hmax_thm.2.1 heq
    have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
    have hx0 := hσ ⟨1, by omega⟩
    simp only [h10, ↓reduceIte] at hx0
    exact (hx _).ne' hx0
  let u : Fin N → ℝ := fun j => (y j)⁻¹
  let v : Fin N → ℝ := fun j => (x j)⁻¹
  have hu_pos : ∀ j, 0 < u j := fun j => inv_pos.2 (hy j)
  have hv_pos : ∀ j, 0 < v j := fun j => inv_pos.2 (hx j)
  have huv_sum : ∑ j, u j = ∑ j, v j := hinv_sum.symm
  have huv_prod : ∏ j, u j = ∏ j, v j := by simp only [u, v, Finset.prod_inv_distrib, hprod]
  have huv_harm : ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, u j =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, v j := by
    rw [sum_prod_erase_eq_prod_mul_sum_inv u (fun j => (hu_pos j).ne'),
      sum_prod_erase_eq_prod_mul_sum_inv v (fun j => (hv_pos j).ne'), huv_prod]
    simp only [u, v, inv_inv, hsum]
  have hmin_thm := fourMeanTheorem hN u v (fun j => (hu_pos j).le) (fun j => (hv_pos j).le)
    huv_sum huv_prod huv_harm
  have hsup_lt : Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ u <
      ((N : ℝ) - 2) * Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ v := by
    refine lt_of_le_of_ne hmin_thm.1 fun heq => ?_
    obtain ⟨_, _, σ, _, hσ, _⟩ := hmin_thm.2.1 heq
    have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
    have hu0 := hσ ⟨1, by omega⟩
    simp only [h10, ↓reduceIte] at hu0
    exact (hu_pos _).ne' hu0
  rw [sup'_inv_eq_inv_inf' hN0 y hy, sup'_inv_eq_inv_inf' hN0 x hx] at hsup_lt
  have hmx_pos : 0 < Finset.univ.inf' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ x :=
    (Finset.lt_inf'_iff ⟨⟨0, hN0⟩, Finset.mem_univ _⟩).2 fun j _ => hx j
  have hmy_pos : 0 < Finset.univ.inf' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ y :=
    (Finset.lt_inf'_iff ⟨⟨0, hN0⟩, Finset.mem_univ _⟩).2 fun j _ => hy j
  have hmin_lt : Finset.univ.inf' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ x <
      ((N : ℝ) - 2) * Finset.univ.inf' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ y := by
    have hmul := mul_lt_mul_of_pos_right hsup_lt (mul_pos hmx_pos hmy_pos)
    field_simp [hmx_pos.ne', hmy_pos.ne'] at hmul
    simpa [mul_comm] using hmul
  exact ⟨hmax_lt, hmin_lt⟩

end Papers.arxiv_2109_14472
