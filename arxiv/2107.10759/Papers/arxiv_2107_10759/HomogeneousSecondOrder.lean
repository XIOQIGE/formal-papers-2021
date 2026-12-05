module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Alexei I. Zhurov,
   "Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs",
   arXiv:2107.10759 (v1), https://arxiv.org/abs/2107.10759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous Second-Order Nonlinear ODE Systems

Formalization of the general reduction and explicit solution families of Section 3 of
Andrei D. Polyanin and Alexei I. Zhurov, *Exact solutions to homogeneous and quasi-homogeneous
systems of nonlinear ODEs* (`arXiv:2107.10759v1`), indexing $N = n + 1$ unknowns via
`Fin (n + 1)`.

## Main declarations

* `Papers.arxiv_2107_10759.homogSecondOrderRHS`,
  `Papers.arxiv_2107_10759.homogSecondOrderIntRHS`: right-hand sides of the homogeneous
  second-order system $x''_i = x_i^m (x'_i)^k F_i(x_1/x_0, \dots; x'_1/x'_0, \dots)$ for
  arbitrary real and integer exponents.
* `Papers.arxiv_2107_10759.IsHomogSecondOrderAt`,
  `Papers.arxiv_2107_10759.IsHomogSecondOrderOn`,
  `Papers.arxiv_2107_10759.IsHomogSecondOrderIntAt`,
  `Papers.arxiv_2107_10759.IsHomogSecondOrderIntOn`: solution predicates for the system.
* `Papers.arxiv_2107_10759.IsEmdenFowlerAt`, `Papers.arxiv_2107_10759.IsEmdenFowlerOn`,
  `Papers.arxiv_2107_10759.IsEmdenFowlerIntAt`,
  `Papers.arxiv_2107_10759.IsEmdenFowlerIntOn`: scalar ODE $y'' = \lambda y^m (y')^k$.
* `Papers.arxiv_2107_10759.homogSecondOrder_proportional_reduction_on_iff`,
  `Papers.arxiv_2107_10759.homogSecondOrderInt_proportional_reduction_on_iff`: proportional
  ansatz $x_i = a_i y$ reducing the system to the scalar ODE $y'' = \lambda y^m (y')^k$ under the
  algebraic constraints $a_i^{m+k-1} F_i(a_1/a_0, \dots; a_1/a_0, \dots) = \lambda$.
* `Papers.arxiv_2107_10759.emdenFowler_power_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrder_power_sol_on`,
  `Papers.arxiv_2107_10759.emdenFowlerInt_power_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrderInt_power_sol_on`: power-law solution when
  $m + k - 1 \ne 0$.
* `Papers.arxiv_2107_10759.emdenFowler_exp_sol`,
  `Papers.arxiv_2107_10759.homogSecondOrder_exp_sol`,
  `Papers.arxiv_2107_10759.emdenFowlerInt_exp_sol`,
  `Papers.arxiv_2107_10759.homogSecondOrderInt_exp_sol`: exponential solution when
  $m + k - 1 = 0$.

## Source correspondence

* `homogeneous-systems-arxiv.tex`, Eq. (6) (L224–L232):
  `homogSecondOrderRHS`, `homogSecondOrderIntRHS`, `IsHomogSecondOrderAt`,
  `IsHomogSecondOrderIntAt`.
* `homogeneous-systems-arxiv.tex`, Eqs. (7)–(8) and constraints (L234–L251):
  `IsEmdenFowlerAt`, `homogSecondOrder_proportional_reduction_on_iff`,
  `homogSecondOrderInt_proportional_reduction_on_iff`.
* `homogeneous-systems-arxiv.tex`, power-law solution for $m + k - 1 \ne 0$ (L255–L262):
  `emdenFowler_power_sol_on`, `homogSecondOrder_power_sol_on`, `emdenFowlerInt_power_sol_on`,
  `homogSecondOrderInt_power_sol_on`.
* `homogeneous-systems-arxiv.tex`, exponential solution for $m + k - 1 = 0$ (L264–L269):
  `emdenFowler_exp_sol`, `homogSecondOrder_exp_sol`, `emdenFowlerInt_exp_sol`,
  `homogSecondOrderInt_exp_sol`.
-/

public section

namespace Papers.arxiv_2107_10759

open Real Set

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_one_add_mul_rpow {C p t : ℝ} (ht : 0 < 1 + C * t) :
    HasDerivAt (fun s : ℝ ↦ (1 + C * s) ^ p) (C * p * (1 + C * t) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + C * s) C t := by
    simpa using (hasDerivAt_id' t).const_mul C |>.const_add 1
  exact hlin.rpow_const (Or.inl ht.ne')

private lemma hasDerivAt_const_mul_exp (C t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (C * s)) (C * Real.exp (C * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ C * s) C t := by
    simpa using (hasDerivAt_id' t).const_mul C
  simpa [mul_comm] using hlin.exp

private lemma hasDerivAt_deriv_const_mul_iff {a d t : ℝ} (ha : a ≠ 0) {y : ℝ → ℝ}
    (hy : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s) :
    HasDerivAt (deriv fun s ↦ a * y s) (a * d) t ↔ HasDerivAt (deriv y) d t := by
  have heq : deriv (fun s ↦ a * y s) =ᶠ[nhds t] fun s ↦ a * deriv y s :=
    hy.mono fun s hs ↦ deriv_const_mul a hs
  constructor
  · intro h
    have h1 := h.congr_of_eventuallyEq heq.symm
    have h2 := h1.const_mul a⁻¹
    simpa [ha] using h2
  · intro h
    exact (h.const_mul a).congr_of_eventuallyEq heq

/-! ### System (6) and Scalar ODE (8): Definitions -/

/-- Right-hand side of a homogeneous second-order ODE system with real exponents `m, k : ℝ`. -/
@[expose] noncomputable def homogSecondOrderRHS {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v v' : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v i ^ m * v' i ^ k *
    F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0)

/-- Function-level defining formula for `homogSecondOrderRHS`. -/
theorem homogSecondOrderRHS_def {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (v v' : Fin (n + 1) → ℝ) :
    homogSecondOrderRHS m k F v v' =
      fun i ↦ v i ^ m * v' i ^ k *
        F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0) :=
  rfl

/-- Pointwise evaluation formula for `homogSecondOrderRHS`. -/
@[simp, grind =]
theorem homogSecondOrderRHS_apply {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v v' : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogSecondOrderRHS m k F v v' i =
      v i ^ m * v' i ^ k *
        F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0) :=
  rfl

/-- Right-hand side of a homogeneous second-order ODE system with integer exponents `m, k : ℤ`. -/
@[expose] noncomputable def homogSecondOrderIntRHS {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v v' : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v i ^ m * v' i ^ k *
    F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0)

/-- Function-level defining formula for `homogSecondOrderIntRHS`. -/
theorem homogSecondOrderIntRHS_def {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (v v' : Fin (n + 1) → ℝ) :
    homogSecondOrderIntRHS m k F v v' =
      fun i ↦ v i ^ m * v' i ^ k *
        F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0) :=
  rfl

/-- Pointwise evaluation formula for `homogSecondOrderIntRHS`. -/
@[simp, grind =]
theorem homogSecondOrderIntRHS_apply {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v v' : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogSecondOrderIntRHS m k F v v' i =
      v i ^ m * v' i ^ k *
        F i (fun j : Fin n ↦ v j.succ / v 0) (fun j : Fin n ↦ v' j.succ / v' 0) :=
  rfl

/-- Pointwise solution predicate at time `t` for a homogeneous second-order ODE system with real
exponents `m, k : ℝ`. -/
def IsHomogSecondOrderAt {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    DifferentiableAt ℝ (x i) t ∧
      HasDerivAt (deriv (x i))
        (homogSecondOrderRHS m k F (fun l ↦ x l t) (fun l ↦ deriv (x l) t) i) t

/-- Unfolding equivalence for `IsHomogSecondOrderAt`. -/
@[simp]
theorem isHomogSecondOrderAt_iff {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogSecondOrderAt m k F x t ↔
      ∀ i : Fin (n + 1),
        DifferentiableAt ℝ (x i) t ∧
          HasDerivAt (deriv (x i))
            (homogSecondOrderRHS m k F (fun l ↦ x l t) (fun l ↦ deriv (x l) t) i) t :=
  Iff.rfl

/-- Setwise solution predicate on `s : Set ℝ` for a homogeneous second-order ODE system with real
exponents `m, k : ℝ`. -/
def IsHomogSecondOrderOn {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsHomogSecondOrderAt m k F x t

/-- Unfolding equivalence for `IsHomogSecondOrderOn`. -/
@[simp]
theorem isHomogSecondOrderOn_iff {n : ℕ} (m k : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) :
    IsHomogSecondOrderOn m k F x s ↔ ∀ t ∈ s, IsHomogSecondOrderAt m k F x t :=
  Iff.rfl

/-- Pointwise solution predicate at time `t` for a homogeneous second-order ODE system with integer
exponents `m, k : ℤ`. -/
def IsHomogSecondOrderIntAt {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    DifferentiableAt ℝ (x i) t ∧
      HasDerivAt (deriv (x i))
        (homogSecondOrderIntRHS m k F (fun l ↦ x l t) (fun l ↦ deriv (x l) t) i) t

/-- Unfolding equivalence for `IsHomogSecondOrderIntAt`. -/
@[simp]
theorem isHomogSecondOrderIntAt_iff {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogSecondOrderIntAt m k F x t ↔
      ∀ i : Fin (n + 1),
        DifferentiableAt ℝ (x i) t ∧
          HasDerivAt (deriv (x i))
            (homogSecondOrderIntRHS m k F (fun l ↦ x l t) (fun l ↦ deriv (x l) t) i) t :=
  Iff.rfl

/-- Setwise solution predicate on `s : Set ℝ` for a homogeneous second-order ODE system with
integer exponents `m, k : ℤ`. -/
def IsHomogSecondOrderIntOn {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsHomogSecondOrderIntAt m k F x t

/-- Unfolding equivalence for `IsHomogSecondOrderIntOn`. -/
@[simp]
theorem isHomogSecondOrderIntOn_iff {n : ℕ} (m k : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) :
    IsHomogSecondOrderIntOn m k F x s ↔ ∀ t ∈ s, IsHomogSecondOrderIntAt m k F x t :=
  Iff.rfl

/-- Pointwise solution predicate at `t` for the scalar ODE `y'' = lam * y ^ m * (y') ^ k` with real
exponents `m, k : ℝ`. -/
def IsEmdenFowlerAt (lam m k : ℝ) (y : ℝ → ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ y t ∧ HasDerivAt (deriv y) (lam * y t ^ m * deriv y t ^ k) t

/-- Unfolding equivalence for `IsEmdenFowlerAt`. -/
@[simp]
theorem isEmdenFowlerAt_iff (lam m k : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    IsEmdenFowlerAt lam m k y t ↔
      DifferentiableAt ℝ y t ∧ HasDerivAt (deriv y) (lam * y t ^ m * deriv y t ^ k) t :=
  Iff.rfl

/-- Setwise solution predicate on `s : Set ℝ` for the scalar ODE `y'' = lam * y ^ m * (y') ^ k`. -/
def IsEmdenFowlerOn (lam m k : ℝ) (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsEmdenFowlerAt lam m k y t

/-- Unfolding equivalence for `IsEmdenFowlerOn`. -/
@[simp]
theorem isEmdenFowlerOn_iff (lam m k : ℝ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsEmdenFowlerOn lam m k y s ↔ ∀ t ∈ s, IsEmdenFowlerAt lam m k y t :=
  Iff.rfl

/-- Pointwise solution predicate at `t` for the scalar ODE `y'' = lam * y ^ m * (y') ^ k` with
integer exponents `m, k : ℤ`. -/
def IsEmdenFowlerIntAt (lam : ℝ) (m k : ℤ) (y : ℝ → ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ y t ∧ HasDerivAt (deriv y) (lam * y t ^ m * deriv y t ^ k) t

/-- Unfolding equivalence for `IsEmdenFowlerIntAt`. -/
@[simp]
theorem isEmdenFowlerIntAt_iff (lam : ℝ) (m k : ℤ) (y : ℝ → ℝ) (t : ℝ) :
    IsEmdenFowlerIntAt lam m k y t ↔
      DifferentiableAt ℝ y t ∧ HasDerivAt (deriv y) (lam * y t ^ m * deriv y t ^ k) t :=
  Iff.rfl

/-- Setwise solution predicate on `s : Set ℝ` for the integer-exponent scalar ODE
`y'' = lam * y ^ m * (y') ^ k`. -/
def IsEmdenFowlerIntOn (lam : ℝ) (m k : ℤ) (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsEmdenFowlerIntAt lam m k y t

/-- Unfolding equivalence for `IsEmdenFowlerIntOn`. -/
@[simp]
theorem isEmdenFowlerIntOn_iff (lam : ℝ) (m k : ℤ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsEmdenFowlerIntOn lam m k y s ↔ ∀ t ∈ s, IsEmdenFowlerIntAt lam m k y t :=
  Iff.rfl

/-! ### Proportional Ansatz Reduction (7) to ODE (8) -/

/-- Proportional ansatz reduction on an open set `U` (real exponents): for positive constants
`a_i > 0` satisfying `a_i ^ (m + k - 1) * F_i(a_1/a_0, ...; a_1/a_0, ...) = lam`, if `y` is
differentiable on `U` with `0 < y t` and `0 < deriv y t` on `U`, then `x_i(t) = a_i * y(t)` solves
the second-order homogeneous system on `U` iff `y` solves `y'' = lam * y ^ m * (y') ^ k` on `U`. -/
theorem homogSecondOrder_proportional_reduction_on_iff {n : ℕ} {m k lam : ℝ}
    {F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin (n + 1) → ℝ} (ha : ∀ i : Fin (n + 1), 0 < a i)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = lam)
    {y : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hy_diff : ∀ t ∈ U, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ∈ U, 0 < y t) (hy'_pos : ∀ t ∈ U, 0 < deriv y t) :
    IsHomogSecondOrderOn m k F (fun i s ↦ a i * y s) U ↔ IsEmdenFowlerOn lam m k y U := by
  have ha0 : a 0 ≠ 0 := (ha 0).ne'
  have hrhs : ∀ t ∈ U, ∀ i : Fin (n + 1),
      homogSecondOrderRHS m k F (fun l ↦ a l * y t)
        (fun l ↦ deriv (fun s ↦ a l * y s) t) i =
        a i * (lam * y t ^ m * deriv y t ^ k) := by
    intro t ht i
    have hdy : ∀ l : Fin (n + 1), deriv (fun s ↦ a l * y s) t = a l * deriv y t :=
      fun l ↦ deriv_const_mul (a l) (hy_diff t ht)
    simp only [homogSecondOrderRHS_apply, hdy]
    have harg1 : (fun j : Fin n ↦ (a j.succ * y t) / (a 0 * y t)) =
        fun j : Fin n ↦ a j.succ / a 0 := by
      ext j; exact mul_div_mul_right _ _ (hy_pos t ht).ne'
    have harg2 : (fun j : Fin n ↦ (a j.succ * deriv y t) / (a 0 * deriv y t)) =
        fun j : Fin n ↦ a j.succ / a 0 := by
      ext j; exact mul_div_mul_right _ _ (hy'_pos t ht).ne'
    rw [harg1, harg2, mul_rpow (ha i).le (hy_pos t ht).le,
      mul_rpow (ha i).le (hy'_pos t ht).le]
    have hai : a i ^ m * a i ^ k = a i * a i ^ (m + k - 1) := by
      calc
        a i ^ m * a i ^ k = a i ^ (m + k) := (rpow_add (ha i) m k).symm
        _ = a i ^ (1 + (m + k - 1)) := by ring_nf
        _ = a i ^ (1 : ℝ) * a i ^ (m + k - 1) := rpow_add (ha i) 1 (m + k - 1)
        _ = a i * a i ^ (m + k - 1) := by rw [rpow_one]
    calc
      a i ^ m * y t ^ m * (a i ^ k * deriv y t ^ k) *
          F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0)
        = (a i ^ m * a i ^ k) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) *
            (y t ^ m * deriv y t ^ k) := by ring
      _ = a i * (a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0)) *
            (y t ^ m * deriv y t ^ k) := by rw [hai]; ring
      _ = a i * (lam * y t ^ m * deriv y t ^ k) := by rw [halg i]; ring
  constructor
  · intro hx t ht
    refine ⟨hy_diff t ht, ?_⟩
    obtain ⟨_, h0⟩ := hx t ht 0
    rw [hrhs t ht 0] at h0
    have hy_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hy_diff s hs
    exact (hasDerivAt_deriv_const_mul_iff ha0 hy_ev).mp h0
  · intro hy t ht i
    refine ⟨(hy_diff t ht).const_mul (a i), ?_⟩
    rw [hrhs t ht i]
    have hy_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hy_diff s hs
    exact (hasDerivAt_deriv_const_mul_iff (ha i).ne' hy_ev).mpr (hy t ht).2

/-- Integer-exponent proportional ansatz reduction on an open set `U`: for nonzero constants
`a_i ≠ 0` satisfying `a_i ^ (m + k - 1) * F_i(a_1/a_0, ...; a_1/a_0, ...) = lam`, if `y` is
differentiable on `U` with `y t ≠ 0` and `deriv y t ≠ 0` on `U`, then `x_i(t) = a_i * y(t)` solves
the integer-exponent homogeneous system on `U` iff `y` solves `y'' = lam * y ^ m * (y') ^ k`. -/
theorem homogSecondOrderInt_proportional_reduction_on_iff {n : ℕ} {m k : ℤ} {lam : ℝ}
    {F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin (n + 1) → ℝ} (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = lam)
    {y : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hy_diff : ∀ t ∈ U, DifferentiableAt ℝ y t)
    (hy_ne : ∀ t ∈ U, y t ≠ 0) (hy'_ne : ∀ t ∈ U, deriv y t ≠ 0) :
    IsHomogSecondOrderIntOn m k F (fun i s ↦ a i * y s) U ↔ IsEmdenFowlerIntOn lam m k y U := by
  have hrhs : ∀ t ∈ U, ∀ i : Fin (n + 1),
      homogSecondOrderIntRHS m k F (fun l ↦ a l * y t)
        (fun l ↦ deriv (fun s ↦ a l * y s) t) i =
        a i * (lam * y t ^ m * deriv y t ^ k) := by
    intro t ht i
    have hdy : ∀ l : Fin (n + 1), deriv (fun s ↦ a l * y s) t = a l * deriv y t :=
      fun l ↦ deriv_const_mul (a l) (hy_diff t ht)
    simp only [homogSecondOrderIntRHS_apply, hdy]
    have harg1 : (fun j : Fin n ↦ (a j.succ * y t) / (a 0 * y t)) =
        fun j : Fin n ↦ a j.succ / a 0 := by
      ext j; exact mul_div_mul_right _ _ (hy_ne t ht)
    have harg2 : (fun j : Fin n ↦ (a j.succ * deriv y t) / (a 0 * deriv y t)) =
        fun j : Fin n ↦ a j.succ / a 0 := by
      ext j; exact mul_div_mul_right _ _ (hy'_ne t ht)
    rw [harg1, harg2, mul_zpow, mul_zpow]
    have hai : a i ^ m * a i ^ k = a i * a i ^ (m + k - 1) := by
      calc
        a i ^ m * a i ^ k = a i ^ (m + k) := (zpow_add₀ (ha i) m k).symm
        _ = a i ^ (1 + (m + k - 1)) := by ring_nf
        _ = a i ^ (1 : ℤ) * a i ^ (m + k - 1) := zpow_add₀ (ha i) 1 (m + k - 1)
        _ = a i * a i ^ (m + k - 1) := by rw [zpow_one]
    calc
      a i ^ m * y t ^ m * (a i ^ k * deriv y t ^ k) *
          F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0)
        = (a i ^ m * a i ^ k) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) *
            (y t ^ m * deriv y t ^ k) := by ring
      _ = a i * (a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0)) *
            (y t ^ m * deriv y t ^ k) := by rw [hai]; ring
      _ = a i * (lam * y t ^ m * deriv y t ^ k) := by rw [halg i]; ring
  constructor
  · intro hx t ht
    refine ⟨hy_diff t ht, ?_⟩
    obtain ⟨_, h0⟩ := hx t ht 0
    rw [hrhs t ht 0] at h0
    have hy_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hy_diff s hs
    exact (hasDerivAt_deriv_const_mul_iff (ha 0) hy_ev).mp h0
  · intro hy t ht i
    refine ⟨(hy_diff t ht).const_mul (a i), ?_⟩
    rw [hrhs t ht i]
    have hy_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ y s :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hy_diff s hs
    exact (hasDerivAt_deriv_const_mul_iff (ha i) hy_ev).mpr (hy t ht).2

/-! ### Power-Law Particular Solution of ODE (8) and System (6) (`m + k - 1 ≠ 0`) -/

/-- Power-law particular solution of `y'' = lam * y ^ m * (y') ^ k` (real exponents,
`m + k - 1 ≠ 0`): for `0 < C`, `0 < (k - 2) / (m + k - 1)`, `lam ≠ 0`, and
`0 < ((k - 2) / (m + k - 1) - 1) / lam`, setting `σ = (k - 2) / (m + k - 1)` and
`A = (C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1))) ^ (1 / (m + k - 1))`, the function
`y(t) = A * (1 + C * t) ^ σ` satisfies the ODE and `0 < y t`, `0 < deriv y t` on
`{ t : ℝ | 0 < 1 + C * t }`. -/
theorem emdenFowler_power_sol_on {m k lam C : ℝ} (hm : m + k - 1 ≠ 0) (hC : 0 < C)
    (hσ : 0 < (k - 2) / (m + k - 1)) (hlam : lam ≠ 0)
    (hsign : 0 < ((k - 2) / (m + k - 1) - 1) / lam) :
    let σ : ℝ := (k - 2) / (m + k - 1)
    let A : ℝ := (C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1))) ^ (1 / (m + k - 1))
    let y : ℝ → ℝ := fun s ↦ A * (1 + C * s) ^ σ
    IsEmdenFowlerOn lam m k y { t : ℝ | 0 < 1 + C * t } ∧
      ∀ t ∈ { t : ℝ | 0 < 1 + C * t }, 0 < y t ∧ 0 < deriv y t := by
  intro σ A y
  have hbracket : 0 < C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1)) := by
    have hEq : C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1)) =
        (C ^ (2 - k) / σ ^ (k - 1)) * ((σ - 1) / lam) := by ring
    rw [hEq]
    exact mul_pos (div_pos (rpow_pos_of_pos hC _) (rpow_pos_of_pos hσ _)) hsign
  have hA : 0 < A := rpow_pos_of_pos hbracket _
  have hAmk : A ^ (m + k - 1) = C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1)) := by
    dsimp only [A]
    rw [← rpow_mul hbracket.le, one_div, inv_mul_cancel₀ hm, rpow_one]
  have hU : IsOpen { t : ℝ | 0 < 1 + C * t } :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hy_deriv : ∀ t ∈ { t : ℝ | 0 < 1 + C * t },
      HasDerivAt y (A * (C * σ * (1 + C * t) ^ (σ - 1))) t := fun t ht ↦
    (hasDerivAt_one_add_mul_rpow ht).const_mul A
  refine ⟨fun t ht ↦ ⟨(hy_deriv t ht).differentiableAt, ?_⟩, fun t ht ↦ ?_⟩
  · have hev : deriv y =ᶠ[nhds t] fun s ↦ A * (C * σ * (1 + C * s) ^ (σ - 1)) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ (hy_deriv s hs).deriv
    have hderiv2 : HasDerivAt (fun s ↦ A * (C * σ * (1 + C * s) ^ (σ - 1)))
        (A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1)))) t :=
      ((hasDerivAt_one_add_mul_rpow ht).const_mul (C * σ)).const_mul A
    have hderiv2' : HasDerivAt (deriv y)
        (A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1)))) t :=
      hderiv2.congr_of_eventuallyEq hev
    refine hderiv2'.congr_deriv (Eq.symm ?_)
    have hdy_val : deriv y t = A * (C * σ * (1 + C * t) ^ (σ - 1)) := (hy_deriv t ht).deriv
    rw [hdy_val]
    rw [mul_rpow hA.le (rpow_pos_of_pos ht _).le, ← rpow_mul ht.le]
    have hACσ : 0 < A * (C * σ) := mul_pos hA (mul_pos hC hσ)
    have hprod_eq : A * (C * σ * (1 + C * t) ^ (σ - 1)) = (A * (C * σ)) * (1 + C * t) ^ (σ - 1) :=
      by ring
    rw [hprod_eq, mul_rpow hACσ.le (rpow_pos_of_pos ht _).le, ← rpow_mul ht.le,
      mul_rpow hA.le (mul_pos hC hσ).le, mul_rpow hC.le hσ.le]
    have hexp_t : σ * m + (σ - 1) * k = σ - 1 - 1 := by
      have h1 : (m + k - 1) * σ = k - 2 := by
        dsimp only [σ]; exact mul_div_cancel₀ _ hm
      linarith
    have hAmk' : A ^ m * A ^ k = A * A ^ (m + k - 1) := by
      calc
        A ^ m * A ^ k = A ^ (m + k) := (rpow_add hA m k).symm
        _ = A ^ (1 + (m + k - 1)) := by ring_nf
        _ = A ^ (1 : ℝ) * A ^ (m + k - 1) := rpow_add hA 1 (m + k - 1)
        _ = A * A ^ (m + k - 1) := by rw [rpow_one]
    have hC_pow : C ^ k * C ^ (2 - k) = C ^ (2 : ℝ) := by
      rw [← rpow_add hC]; ring_nf
    have hσ_pow : σ ^ k / σ ^ (k - 1) = σ := by
      rw [← rpow_sub hσ, show k - (k - 1) = 1 by ring, rpow_one]
    calc
      lam * (A ^ m * (1 + C * t) ^ (σ * m)) *
          (A ^ k * (C ^ k * σ ^ k) * (1 + C * t) ^ ((σ - 1) * k))
        = lam * (A ^ m * A ^ k) * (C ^ k * σ ^ k) *
            ((1 + C * t) ^ (σ * m) * (1 + C * t) ^ ((σ - 1) * k)) := by ring
      _ = lam * (A * (C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1)))) * (C ^ k * σ ^ k) *
            (1 + C * t) ^ (σ * m + (σ - 1) * k) := by rw [hAmk', hAmk, rpow_add ht]
      _ = A * (C ^ k * C ^ (2 - k)) * (σ ^ k / σ ^ (k - 1)) * (σ - 1) * (lam / lam) *
            (1 + C * t) ^ (σ - 1 - 1) := by rw [hexp_t]; ring
      _ = A * (C ^ (2 : ℝ) * σ * (σ - 1)) * 1 * (1 + C * t) ^ (σ - 1 - 1) := by
          rw [hC_pow, hσ_pow, div_self hlam]; ring
      _ = A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1))) := by
          rw [rpow_two]; ring
  · refine ⟨mul_pos hA (rpow_pos_of_pos ht _), ?_⟩
    rw [(hy_deriv t ht).deriv]
    exact mul_pos hA (mul_pos (mul_pos hC hσ) (rpow_pos_of_pos ht _))

/-- Composed power-law solution of the homogeneous second-order system (real exponents,
`m + k - 1 ≠ 0`). -/
theorem homogSecondOrder_power_sol_on {n : ℕ} {m k lam C : ℝ} (hm : m + k - 1 ≠ 0) (hC : 0 < C)
    (hσ : 0 < (k - 2) / (m + k - 1)) (hlam : lam ≠ 0)
    (hsign : 0 < ((k - 2) / (m + k - 1) - 1) / lam)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), 0 < a i)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = lam) :
    let σ : ℝ := (k - 2) / (m + k - 1)
    let A : ℝ := (C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1))) ^ (1 / (m + k - 1))
    IsHomogSecondOrderOn m k F (fun i s ↦ a i * (A * (1 + C * s) ^ σ))
      { t : ℝ | 0 < 1 + C * t } := by
  intro σ A
  have hU : IsOpen { t : ℝ | 0 < 1 + C * t } :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨hode, hpos⟩ := emdenFowler_power_sol_on hm hC hσ hlam hsign
  exact (homogSecondOrder_proportional_reduction_on_iff ha halg hU
    (fun t ht ↦ (hode t ht).1) (fun t ht ↦ (hpos t ht).1) (fun t ht ↦ (hpos t ht).2)).mpr hode

/-- Integer-exponent power-law solution of `y'' = lam * y ^ m * (y') ^ k` (`m, k : ℤ`,
`(m : ℝ) + k - 1 ≠ 0`), allowing negative `C` and negative `σ` whenever
`0 < C ^ (2 - k) * (σ - 1) / (lam * σ ^ (k - 1))`. -/
theorem emdenFowlerInt_power_sol_on {m k : ℤ} {lam C : ℝ}
    (hm : (m : ℝ) + (k : ℝ) - 1 ≠ 0) (hC : C ≠ 0)
    (hσ0 : ((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1) ≠ 0) (hlam : lam ≠ 0)
    (hbracket : 0 < C ^ ((2 : ℤ) - k) *
      ((((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)) - 1) /
      (lam * (((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)) ^ (k - 1))) :
    let σ : ℝ := ((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)
    let A : ℝ := (C ^ ((2 : ℤ) - k) * (σ - 1) / (lam * σ ^ (k - 1))) ^
      (1 / ((m : ℝ) + (k : ℝ) - 1))
    let y : ℝ → ℝ := fun s ↦ A * (1 + C * s) ^ σ
    IsEmdenFowlerIntOn lam m k y { t : ℝ | 0 < 1 + C * t } ∧
      ∀ t ∈ { t : ℝ | 0 < 1 + C * t }, y t ≠ 0 ∧ deriv y t ≠ 0 := by
  intro σ A y
  have hA : 0 < A := rpow_pos_of_pos hbracket _
  have hAmk : A ^ ((m : ℝ) + (k : ℝ) - 1) =
      C ^ ((2 : ℤ) - k) * (σ - 1) / (lam * σ ^ (k - 1)) := by
    dsimp only [A]
    rw [← rpow_mul hbracket.le, one_div, inv_mul_cancel₀ hm, rpow_one]
  have hU : IsOpen { t : ℝ | 0 < 1 + C * t } :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hy_deriv : ∀ t ∈ { t : ℝ | 0 < 1 + C * t },
      HasDerivAt y (A * (C * σ * (1 + C * t) ^ (σ - 1))) t := fun t ht ↦
    (hasDerivAt_one_add_mul_rpow ht).const_mul A
  refine ⟨fun t ht ↦ ⟨(hy_deriv t ht).differentiableAt, ?_⟩, fun t ht ↦ ?_⟩
  · have hev : deriv y =ᶠ[nhds t] fun s ↦ A * (C * σ * (1 + C * s) ^ (σ - 1)) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ (hy_deriv s hs).deriv
    have hderiv2 : HasDerivAt (fun s ↦ A * (C * σ * (1 + C * s) ^ (σ - 1)))
        (A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1)))) t :=
      ((hasDerivAt_one_add_mul_rpow ht).const_mul (C * σ)).const_mul A
    have hderiv2' : HasDerivAt (deriv y)
        (A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1)))) t :=
      hderiv2.congr_of_eventuallyEq hev
    refine hderiv2'.congr_deriv (Eq.symm ?_)
    rw [(hy_deriv t ht).deriv]
    rw [mul_zpow, show A * (C * σ * (1 + C * t) ^ (σ - 1)) =
        ((A * C) * σ) * (1 + C * t) ^ (σ - 1) by ring,
      mul_zpow, mul_zpow, mul_zpow A C k,
      ← rpow_intCast ((1 + C * t) ^ σ) m, ← rpow_mul ht.le,
      ← rpow_intCast ((1 + C * t) ^ (σ - 1)) k, ← rpow_mul ht.le]
    have hexp_t : σ * (m : ℝ) + (σ - 1) * (k : ℝ) = σ - 1 - 1 := by
      have h1 : ((m : ℝ) + (k : ℝ) - 1) * σ = (k : ℝ) - 2 := by
        dsimp only [σ]; exact mul_div_cancel₀ _ hm
      linarith
    have hAmk' : A ^ m * A ^ k = A * A ^ ((m : ℝ) + (k : ℝ) - 1) := by
      rw [← zpow_add₀ hA.ne', ← rpow_intCast A (m + k),
        show ((m + k : ℤ) : ℝ) = 1 + ((m : ℝ) + (k : ℝ) - 1) by push_cast; ring,
        rpow_add hA, rpow_one]
    have hC_pow : C ^ k * C ^ ((2 : ℤ) - k) = C ^ (2 : ℤ) := by
      rw [← zpow_add₀ hC]; ring_nf
    have hσ_pow : σ ^ k / σ ^ (k - 1) = σ := by
      rw [← zpow_sub₀ hσ0, show k - (k - 1) = 1 by ring, zpow_one]
    calc
      lam * (A ^ m * (1 + C * t) ^ (σ * (m : ℝ))) *
          (A ^ k * C ^ k * σ ^ k * (1 + C * t) ^ ((σ - 1) * (k : ℝ)))
        = lam * (A ^ m * A ^ k) * (C ^ k * σ ^ k) *
            ((1 + C * t) ^ (σ * (m : ℝ)) * (1 + C * t) ^ ((σ - 1) * (k : ℝ))) := by ring
      _ = lam * (A * (C ^ ((2 : ℤ) - k) * (σ - 1) / (lam * σ ^ (k - 1)))) * (C ^ k * σ ^ k) *
            (1 + C * t) ^ (σ * (m : ℝ) + (σ - 1) * (k : ℝ)) := by
          rw [hAmk', hAmk, rpow_add ht]
      _ = A * (C ^ k * C ^ ((2 : ℤ) - k)) * (σ ^ k / σ ^ (k - 1)) * (σ - 1) * (lam / lam) *
            (1 + C * t) ^ (σ - 1 - 1) := by rw [hexp_t]; ring
      _ = A * (C ^ (2 : ℤ) * σ * (σ - 1)) * 1 * (1 + C * t) ^ (σ - 1 - 1) := by
          rw [hC_pow, hσ_pow, div_self hlam]; ring
      _ = A * (C * σ * (C * (σ - 1) * (1 + C * t) ^ (σ - 1 - 1))) := by
          rw [zpow_two]; ring
  · refine ⟨(mul_pos hA (rpow_pos_of_pos ht _)).ne', ?_⟩
    rw [(hy_deriv t ht).deriv]
    exact mul_ne_zero hA.ne' (mul_ne_zero (mul_ne_zero hC hσ0) (rpow_pos_of_pos ht _).ne')

/-- Composed integer-exponent power-law solution of the homogeneous second-order system. -/
theorem homogSecondOrderInt_power_sol_on {n : ℕ} {m k : ℤ} {lam C : ℝ}
    (hm : (m : ℝ) + (k : ℝ) - 1 ≠ 0) (hC : C ≠ 0)
    (hσ0 : ((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1) ≠ 0) (hlam : lam ≠ 0)
    (hbracket : 0 < C ^ ((2 : ℤ) - k) *
      ((((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)) - 1) /
      (lam * (((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)) ^ (k - 1)))
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = lam) :
    let σ : ℝ := ((k : ℝ) - 2) / ((m : ℝ) + (k : ℝ) - 1)
    let A : ℝ := (C ^ ((2 : ℤ) - k) * (σ - 1) / (lam * σ ^ (k - 1))) ^
      (1 / ((m : ℝ) + (k : ℝ) - 1))
    IsHomogSecondOrderIntOn m k F (fun i s ↦ a i * (A * (1 + C * s) ^ σ))
      { t : ℝ | 0 < 1 + C * t } := by
  intro σ A
  have hU : IsOpen { t : ℝ | 0 < 1 + C * t } :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  obtain ⟨hode, hne⟩ := emdenFowlerInt_power_sol_on hm hC hσ0 hlam hbracket
  exact (homogSecondOrderInt_proportional_reduction_on_iff ha halg hU
    (fun t ht ↦ (hode t ht).1) (fun t ht ↦ (hne t ht).1) (fun t ht ↦ (hne t ht).2)).mpr hode

/-! ### Exponential Partial Solution of ODE (8) and System (6) (`m + k - 1 = 0`) -/

/-- Exponential partial solution of `y'' = lam * y ^ m * (y') ^ k` (real exponents,
`m + k - 1 = 0`): for `B > 0` and `C > 0`, `y(t) = B * Real.exp (C * t)` solves the ODE with
`lam = C ^ (2 - k)` on all of `ℝ` (with `0 < y t` and `0 < deriv y t` everywhere). -/
theorem emdenFowler_exp_sol {m k B C : ℝ} (hm : m + k - 1 = 0) (hB : 0 < B) (hC : 0 < C) :
    IsEmdenFowlerOn (C ^ (2 - k)) m k (fun s ↦ B * Real.exp (C * s)) univ ∧
      ∀ t : ℝ, 0 < B * Real.exp (C * t) ∧ 0 < deriv (fun s ↦ B * Real.exp (C * s)) t := by
  have hy_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ B * Real.exp (C * s))
      (B * (C * Real.exp (C * t))) t := fun t ↦
    (hasDerivAt_const_mul_exp C t).const_mul B
  have hdy_fun : deriv (fun s ↦ B * Real.exp (C * s)) =
      fun s ↦ B * (C * Real.exp (C * s)) := funext fun t ↦ (hy_deriv t).deriv
  refine ⟨fun t _ ↦ ⟨(hy_deriv t).differentiableAt, ?_⟩, fun t ↦ ?_⟩
  · rw [hdy_fun]
    have hderiv2 : HasDerivAt (fun s ↦ B * (C * Real.exp (C * s)))
        (B * (C * (C * Real.exp (C * t)))) t :=
      ((hasDerivAt_const_mul_exp C t).const_mul C).const_mul B
    refine hderiv2.congr_deriv (Eq.symm ?_)
    dsimp only
    have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos _
    rw [mul_rpow hB.le hexp_pos.le,
      show B * (C * Real.exp (C * t)) = (B * C) * Real.exp (C * t) by ring,
      mul_rpow (mul_pos hB hC).le hexp_pos.le, mul_rpow hB.le hC.le]
    have hB_pow : B ^ m * B ^ k = B := by
      rw [← rpow_add hB, show m + k = 1 by linarith, rpow_one]
    have hC_pow : C ^ (2 - k) * C ^ k = C ^ (2 : ℝ) := by
      rw [← rpow_add hC]; ring_nf
    have hE_pow : Real.exp (C * t) ^ m * Real.exp (C * t) ^ k = Real.exp (C * t) := by
      rw [← rpow_add hexp_pos, show m + k = 1 by linarith, rpow_one]
    calc
      C ^ (2 - k) * (B ^ m * Real.exp (C * t) ^ m) *
          (B ^ k * C ^ k * Real.exp (C * t) ^ k)
        = (C ^ (2 - k) * C ^ k) * (B ^ m * B ^ k) *
            (Real.exp (C * t) ^ m * Real.exp (C * t) ^ k) := by ring
      _ = C ^ (2 : ℝ) * B * Real.exp (C * t) := by rw [hC_pow, hB_pow, hE_pow]
      _ = B * (C * (C * Real.exp (C * t))) := by rw [rpow_two]; ring
  · rw [hdy_fun]
    exact ⟨mul_pos hB (Real.exp_pos _), mul_pos hB (mul_pos hC (Real.exp_pos _))⟩

/-- Composed exponential solution of the homogeneous second-order system (real exponents,
`m + k - 1 = 0`). -/
theorem homogSecondOrder_exp_sol {n : ℕ} {m k B C : ℝ} (hm : m + k - 1 = 0)
    (hB : 0 < B) (hC : 0 < C)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), 0 < a i)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C ^ (2 - k)) :
    IsHomogSecondOrderOn m k F (fun i s ↦ a i * (B * Real.exp (C * s))) univ := by
  obtain ⟨hode, hpos⟩ := emdenFowler_exp_sol hm hB hC
  exact (homogSecondOrder_proportional_reduction_on_iff ha halg isOpen_univ
    (fun t ht ↦ (hode t ht).1) (fun t _ ↦ (hpos t).1) (fun t _ ↦ (hpos t).2)).mpr hode

/-- Integer-exponent exponential partial solution of `y'' = lam * y ^ m * (y') ^ k` (`m, k : ℤ`,
`m + k - 1 = 0`), valid for arbitrary nonzero `B ≠ 0` and `C ≠ 0`. -/
theorem emdenFowlerInt_exp_sol {m k : ℤ} {B C : ℝ} (hm : m + k - 1 = 0)
    (hB : B ≠ 0) (hC : C ≠ 0) :
    IsEmdenFowlerIntOn (C ^ ((2 : ℤ) - k)) m k (fun s ↦ B * Real.exp (C * s)) univ ∧
      ∀ t : ℝ, B * Real.exp (C * t) ≠ 0 ∧
        deriv (fun s ↦ B * Real.exp (C * s)) t ≠ 0 := by
  have hy_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ B * Real.exp (C * s))
      (B * (C * Real.exp (C * t))) t := fun t ↦
    (hasDerivAt_const_mul_exp C t).const_mul B
  have hdy_fun : deriv (fun s ↦ B * Real.exp (C * s)) =
      fun s ↦ B * (C * Real.exp (C * s)) := funext fun t ↦ (hy_deriv t).deriv
  refine ⟨fun t _ ↦ ⟨(hy_deriv t).differentiableAt, ?_⟩, fun t ↦ ?_⟩
  · rw [hdy_fun]
    have hderiv2 : HasDerivAt (fun s ↦ B * (C * Real.exp (C * s)))
        (B * (C * (C * Real.exp (C * t)))) t :=
      ((hasDerivAt_const_mul_exp C t).const_mul C).const_mul B
    refine hderiv2.congr_deriv (Eq.symm ?_)
    dsimp only
    have hexp_ne : Real.exp (C * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [mul_zpow, show B * (C * Real.exp (C * t)) = (B * C) * Real.exp (C * t) by ring,
      mul_zpow, mul_zpow]
    have hB_pow : B ^ m * B ^ k = B := by
      rw [← zpow_add₀ hB, show m + k = 1 by omega, zpow_one]
    have hC_pow : C ^ ((2 : ℤ) - k) * C ^ k = C ^ (2 : ℤ) := by
      rw [← zpow_add₀ hC]; ring_nf
    have hE_pow : Real.exp (C * t) ^ m * Real.exp (C * t) ^ k = Real.exp (C * t) := by
      rw [← zpow_add₀ hexp_ne, show m + k = 1 by omega, zpow_one]
    calc
      C ^ ((2 : ℤ) - k) * (B ^ m * Real.exp (C * t) ^ m) *
          (B ^ k * C ^ k * Real.exp (C * t) ^ k)
        = (C ^ ((2 : ℤ) - k) * C ^ k) * (B ^ m * B ^ k) *
            (Real.exp (C * t) ^ m * Real.exp (C * t) ^ k) := by ring
      _ = C ^ (2 : ℤ) * B * Real.exp (C * t) := by rw [hC_pow, hB_pow, hE_pow]
      _ = B * (C * (C * Real.exp (C * t))) := by rw [zpow_two]; ring
  · rw [hdy_fun]
    exact ⟨mul_ne_zero hB (Real.exp_pos _).ne',
      mul_ne_zero hB (mul_ne_zero hC (Real.exp_pos _).ne')⟩

/-- Composed integer-exponent exponential solution of the homogeneous second-order system. -/
theorem homogSecondOrderInt_exp_sol {n : ℕ} {m k : ℤ} {B C : ℝ} (hm : m + k - 1 = 0)
    (hB : B ≠ 0) (hC : C ≠ 0)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (m + k - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C ^ ((2 : ℤ) - k)) :
    IsHomogSecondOrderIntOn m k F (fun i s ↦ a i * (B * Real.exp (C * s))) univ := by
  obtain ⟨hode, hne⟩ := emdenFowlerInt_exp_sol hm hB hC
  exact (homogSecondOrderInt_proportional_reduction_on_iff ha halg isOpen_univ
    (fun t ht ↦ (hode t ht).1) (fun t _ ↦ (hne t).1) (fun t _ ↦ (hne t).2)).mpr hode

end Papers.arxiv_2107_10759
