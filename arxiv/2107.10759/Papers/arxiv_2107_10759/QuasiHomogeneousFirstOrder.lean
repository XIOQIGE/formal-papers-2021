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

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Homogeneous First-Order Nonlinear ODE Systems

Formalization of Section 2 (through Example 1) of Andrei D. Polyanin and Alexei I. Zhurov,
*Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs*
(`arXiv:2107.10759v1`), indexing $N = n + 1$ unknowns $x_0, \dots, x_n$ via `Fin (n + 1)`.

## Main declarations

* `Papers.arxiv_2107_10759.quasiHomogFirstOrderRHS`: right-hand side of the quasi-homogeneous
  system $x'_i = x_i^{m_i + 1} F_i(x_1^{m_1/m_0}/x_0, \dots, x_n^{m_n/m_0}/x_0)$.
* `Papers.arxiv_2107_10759.IsQuasiHomogFirstOrderAt`,
  `Papers.arxiv_2107_10759.IsQuasiHomogFirstOrderOn`: pointwise and setwise solution predicates,
  with `Mathlib.Analysis.ODE.Basic` (`IsIntegralCurveOn`) bridges.
* `Papers.arxiv_2107_10759.quasiHomogFirstOrder_scaling_iff`: scaling invariance under
  $t = \Lambda^{-m_0} \bar{t}$, $x_i = \Lambda^{m_0/m_i} \bar{x}_i$ ($\Lambda > 0$).
* `Papers.arxiv_2107_10759.quasiHomogFirstOrder_power_sol_iff`: exact solution
  $x_i(t) = a_i (1 + C t)^{-1/m_i}$ iff the algebraic constraints
  $a_i^{m_i} m_i F_i(\dots) + C = 0$ hold.
* `Papers.arxiv_2107_10759.homogFirstOrderRHS`,
  `Papers.arxiv_2107_10759.homogFirstOrderIntRHS`,
  `Papers.arxiv_2107_10759.IsHomogFirstOrderAt`,
  `Papers.arxiv_2107_10759.IsHomogFirstOrderIntAt`: homogeneous specialization ($m_i = m$).
* `Papers.arxiv_2107_10759.homogFirstOrder_power_sol_iff`,
  `Papers.arxiv_2107_10759.homogFirstOrderInt_power_sol_iff`,
  `Papers.arxiv_2107_10759.homogFirstOrder_zero_exp_sol_iff`: Example 1 power-law and $m = 0$
  exponential solutions.

## Source correspondence

* `homogeneous-systems-arxiv.tex`, Eq. (1) (L118–L125):
  `quasiHomogFirstOrderRHS`, `IsQuasiHomogFirstOrderAt`, `IsQuasiHomogFirstOrderOn`.
* `homogeneous-systems-arxiv.tex`, scaling transformation (L127–L132):
  `quasiHomogFirstOrder_scaling_iff`.
* `homogeneous-systems-arxiv.tex`, Eqs. (2)–(3) (L134–L150):
  `quasiHomogFirstOrder_power_sol_iff`, `isIntegralCurveOn_quasiHomogFirstOrder_power_sol`.
* `homogeneous-systems-arxiv.tex`, Example 1, Eq. (4) and $m = 0$ case (L152–L181):
  `quasiHomogFirstOrderRHS_const`, `homogFirstOrder_power_sol_iff`,
  `homogFirstOrderInt_power_sol_iff`, `homogFirstOrder_zero_exp_sol_iff`.
-/

public section

namespace Papers.arxiv_2107_10759

open Real Set

/-! ### Private Calculus and Power Helpers -/

private lemma hasDerivAt_one_add_mul_rpow {C p t : ℝ} (ht : 0 < 1 + C * t) :
    HasDerivAt (fun s : ℝ ↦ (1 + C * s) ^ p) (C * p * (1 + C * t) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + C * s) C t := by
    simpa using (hasDerivAt_id' t).const_mul C |>.const_add 1
  exact hlin.rpow_const (Or.inl ht.ne')

private lemma hasDerivAt_neg_mul_exp (C t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -C * s) (-C) t := by
    simpa using (hasDerivAt_id' t).const_mul (-C)
  simpa [mul_comm] using hlin.exp

/-! ### System (1): Quasi-Homogeneous First-Order ODEs -/

/-- Right-hand side vector field of a quasi-homogeneous first-order ODE system with exponents
`m : Fin (n + 1) → ℝ` and coefficient maps `F : Fin (n + 1) → (Fin n → ℝ) → ℝ`. -/
@[expose] noncomputable def quasiHomogFirstOrderRHS {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v i ^ (m i + 1) * F i (fun j : Fin n ↦ v j.succ ^ (m j.succ / m 0) / v 0)

/-- Function-level defining formula for `quasiHomogFirstOrderRHS`. -/
theorem quasiHomogFirstOrderRHS_def {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    quasiHomogFirstOrderRHS m F v =
      fun i ↦ v i ^ (m i + 1) * F i (fun j : Fin n ↦ v j.succ ^ (m j.succ / m 0) / v 0) :=
  rfl

/-- Pointwise evaluation formula for `quasiHomogFirstOrderRHS`. -/
@[simp, grind =]
theorem quasiHomogFirstOrderRHS_apply {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    quasiHomogFirstOrderRHS m F v i =
      v i ^ (m i + 1) * F i (fun j : Fin n ↦ v j.succ ^ (m j.succ / m 0) / v 0) :=
  rfl

/-- Pointwise solution predicate at time `t` for a quasi-homogeneous first-order ODE system with
exponents `m` and coefficient maps `F`. -/
def IsQuasiHomogFirstOrderAt {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) (quasiHomogFirstOrderRHS m F (fun k ↦ x k t) i) t

/-- Unfolding equivalence for `IsQuasiHomogFirstOrderAt`. -/
@[simp]
theorem isQuasiHomogFirstOrderAt_iff {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsQuasiHomogFirstOrderAt m F x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) (quasiHomogFirstOrderRHS m F (fun k ↦ x k t) i) t :=
  Iff.rfl

/-- Setwise solution predicate on `s : Set ℝ` for a quasi-homogeneous first-order ODE system. -/
def IsQuasiHomogFirstOrderOn {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsQuasiHomogFirstOrderAt m F x t

/-- Unfolding equivalence for `IsQuasiHomogFirstOrderOn`. -/
@[simp]
theorem isQuasiHomogFirstOrderOn_iff {n : ℕ} (m : Fin (n + 1) → ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (s : Set ℝ) :
    IsQuasiHomogFirstOrderOn m F x s ↔ ∀ t ∈ s, IsQuasiHomogFirstOrderAt m F x t :=
  Iff.rfl

/-- A setwise solution `x` gives an `IsIntegralCurveOn` of the vector field
`quasiHomogFirstOrderRHS m F` on `ℝ → Fin (n + 1) → ℝ`. -/
theorem IsQuasiHomogFirstOrderOn.isIntegralCurveOn {n : ℕ} {m : Fin (n + 1) → ℝ}
    {F : Fin (n + 1) → (Fin n → ℝ) → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {s : Set ℝ}
    (hx : IsQuasiHomogFirstOrderOn m F x s) :
    IsIntegralCurveOn (fun t i ↦ x i t) (fun _ v ↦ quasiHomogFirstOrderRHS m F v) s :=
  fun t ht ↦ (hasDerivAt_pi.mpr (hx t ht)).hasDerivWithinAt

/-- On an open set `s`, `IsIntegralCurveOn` for `quasiHomogFirstOrderRHS m F` is equivalent to
`IsQuasiHomogFirstOrderOn m F (fun i t ↦ γ t i) s`. -/
theorem isIntegralCurveOn_quasiHomogFirstOrder_iff_of_isOpen {n : ℕ} {m : Fin (n + 1) → ℝ}
    {F : Fin (n + 1) → (Fin n → ℝ) → ℝ} {γ : ℝ → Fin (n + 1) → ℝ} {s : Set ℝ}
    (hs : IsOpen s) :
    IsIntegralCurveOn γ (fun _ v ↦ quasiHomogFirstOrderRHS m F v) s ↔
      IsQuasiHomogFirstOrderOn m F (fun i t ↦ γ t i) s := by
  constructor
  · intro h t ht
    exact hasDerivAt_pi.mp ((h t ht).hasDerivAt (hs.mem_nhds ht))
  · intro h t ht
    exact (hasDerivAt_pi.mpr (h t ht)).hasDerivWithinAt

/-! ### Scaling Invariance of System (1) -/

/-- Scaling invariance of quasi-homogeneous first-order systems: for `Λ > 0`, nonzero exponents
`m`, and positive state values `x_i(Λ ^ (-m 0) * t̄) > 0`, the original curve `x` solves the system
at `t = Λ ^ (-m 0) * t̄` if and only if the rescaled curve
`x̄_i(τ) = Λ ^ (-(m 0 / m i)) * x_i(Λ ^ (-m 0) * τ)` solves the same system at `t̄`. -/
theorem quasiHomogFirstOrder_scaling_iff {n : ℕ} {m : Fin (n + 1) → ℝ}
    (hm : ∀ i : Fin (n + 1), m i ≠ 0) (F : Fin (n + 1) → (Fin n → ℝ) → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) {x : Fin (n + 1) → ℝ → ℝ} {tbar : ℝ}
    (hx_pos : ∀ i : Fin (n + 1), 0 < x i (Λ ^ (-m 0) * tbar)) :
    let xbar : Fin (n + 1) → ℝ → ℝ :=
      fun i τ ↦ Λ ^ (-(m 0 / m i)) * x i (Λ ^ (-m 0) * τ)
    IsQuasiHomogFirstOrderAt m F x (Λ ^ (-m 0) * tbar) ↔
      IsQuasiHomogFirstOrderAt m F xbar tbar := by
  intro xbar
  have hpow_ne : ∀ r : ℝ, Λ ^ r ≠ 0 := fun r ↦ (rpow_pos_of_pos hΛ r).ne'
  have harg : (fun j : Fin n ↦ x j.succ (Λ ^ (-m 0) * tbar) ^ (m j.succ / m 0) /
      x 0 (Λ ^ (-m 0) * tbar)) =
      (fun j : Fin n ↦ xbar j.succ tbar ^ (m j.succ / m 0) / xbar 0 tbar) := by
    ext j
    have hxj_pos : 0 < x j.succ (Λ ^ (-m 0) * tbar) := hx_pos j.succ
    have hx0_pos : 0 < x 0 (Λ ^ (-m 0) * tbar) := hx_pos 0
    have hm0 : m 0 ≠ 0 := hm 0
    have hmj : m j.succ ≠ 0 := hm j.succ
    dsimp only [xbar]
    rw [mul_rpow (rpow_pos_of_pos hΛ _).le hxj_pos.le, ← rpow_mul hΛ.le]
    have hexp1 : -(m 0 / m j.succ) * (m j.succ / m 0) = -1 := by field_simp
    have hexp0 : -(m 0 / m 0) = -1 := by field_simp
    rw [hexp1, hexp0, mul_div_mul_left _ _ (hpow_ne (-1))]
  have hrhs_scale : ∀ i : Fin (n + 1),
      quasiHomogFirstOrderRHS m F (fun k ↦ x k (Λ ^ (-m 0) * tbar)) i =
        Λ ^ (m 0 + m 0 / m i) * quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i := by
    intro i
    simp only [quasiHomogFirstOrderRHS_apply, ← harg]
    have hxbar_pos : 0 < xbar i tbar :=
      mul_pos (rpow_pos_of_pos hΛ _) (hx_pos i)
    have hxi_eq : x i (Λ ^ (-m 0) * tbar) = Λ ^ (m 0 / m i) * xbar i tbar := by
      dsimp only [xbar]
      rw [← mul_assoc, ← rpow_add hΛ, add_neg_cancel, rpow_zero, one_mul]
    rw [hxi_eq, mul_rpow (rpow_pos_of_pos hΛ _).le hxbar_pos.le, ← rpow_mul hΛ.le]
    have hexp : (m 0 / m i) * (m i + 1) = m 0 + m 0 / m i := by
      have hmi : m i ≠ 0 := hm i
      field_simp
    rw [hexp, mul_assoc]
  constructor
  · intro hx i
    have hchain : HasDerivAt (fun τ ↦ x i (Λ ^ (-m 0) * τ))
        (quasiHomogFirstOrderRHS m F (fun k ↦ x k (Λ ^ (-m 0) * tbar)) i * Λ ^ (-m 0)) tbar := by
      have hlin : HasDerivAt (fun τ ↦ Λ ^ (-m 0) * τ) (Λ ^ (-m 0)) tbar := by
        simpa using (hasDerivAt_id' tbar).const_mul (Λ ^ (-m 0))
      exact (hx i).comp tbar hlin
    have hscaled : HasDerivAt (xbar i)
        (Λ ^ (-(m 0 / m i)) *
          (quasiHomogFirstOrderRHS m F (fun k ↦ x k (Λ ^ (-m 0) * tbar)) i * Λ ^ (-m 0))) tbar :=
      hchain.const_mul (Λ ^ (-(m 0 / m i)))
    refine hscaled.congr_deriv ?_
    rw [hrhs_scale i]
    calc
      Λ ^ (-(m 0 / m i)) *
          (Λ ^ (m 0 + m 0 / m i) * quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i *
            Λ ^ (-m 0))
        = (Λ ^ (-(m 0 / m i)) * Λ ^ (m 0 + m 0 / m i)) * Λ ^ (-m 0) *
            quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i := by ring
      _ = (Λ ^ (-(m 0 / m i) + (m 0 + m 0 / m i)) * Λ ^ (-m 0)) *
            quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i := by rw [← rpow_add hΛ]
      _ = (Λ ^ m 0 * Λ ^ (-m 0)) *
            quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i := by
          have : -(m 0 / m i) + (m 0 + m 0 / m i) = m 0 := by ring
          rw [this]
      _ = quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i := by
          rw [← rpow_add hΛ, add_neg_cancel, rpow_zero, one_mul]
  · intro hxbar i
    have hinv : ∀ u : ℝ, x i u = Λ ^ (m 0 / m i) * xbar i (Λ ^ (m 0) * u) := by
      intro u
      dsimp only [xbar]
      rw [← mul_assoc, ← rpow_add hΛ, add_neg_cancel, rpow_zero, one_mul,
        ← mul_assoc, ← rpow_add hΛ, neg_add_cancel, rpow_zero, one_mul]
    have hx_eq : x i = fun u ↦ Λ ^ (m 0 / m i) * xbar i (Λ ^ m 0 * u) := funext hinv
    have hlin : HasDerivAt (fun u ↦ Λ ^ m 0 * u) (Λ ^ m 0) (Λ ^ (-m 0) * tbar) := by
      simpa using (hasDerivAt_id' (Λ ^ (-m 0) * tbar)).const_mul (Λ ^ m 0)
    have hcomp_arg : Λ ^ m 0 * (Λ ^ (-m 0) * tbar) = tbar := by
      rw [← mul_assoc, ← rpow_add hΛ, add_neg_cancel, rpow_zero, one_mul]
    have hxbar_at : HasDerivAt (xbar i)
        (quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i) (Λ ^ m 0 * (Λ ^ (-m 0) * tbar)) := by
      rw [hcomp_arg]
      exact hxbar i
    have hderiv := (hxbar_at.comp (Λ ^ (-m 0) * tbar) hlin).const_mul (Λ ^ (m 0 / m i))
    have hderiv' : HasDerivAt (x i)
        (Λ ^ (m 0 / m i) * (quasiHomogFirstOrderRHS m F (fun k ↦ xbar k tbar) i * Λ ^ m 0))
        (Λ ^ (-m 0) * tbar) := by
      rw [hx_eq]
      exact hderiv
    refine hderiv'.congr_deriv ?_
    rw [hrhs_scale i, rpow_add hΛ]
    ring

/-! ### Exact Power-Law Solution (2)–(3) of System (1) -/

/-- Exact power-law solution of a quasi-homogeneous first-order ODE system: for nonzero exponents
`m`, positive constants `a_i > 0`, and `t` satisfying `0 < 1 + C * t`, the ansatz
`x_i(t) = a_i * (1 + C * t) ^ (-1 / m_i)` satisfies the system at `t` if and only if the
algebraic constraints `a_i ^ m_i * m_i * F_i(a_1^(m_1/m_0)/a_0, ...) + C = 0` hold for all `i`. -/
theorem quasiHomogFirstOrder_power_sol_iff {n : ℕ} {m : Fin (n + 1) → ℝ}
    (hm : ∀ i : Fin (n + 1), m i ≠ 0) (F : Fin (n + 1) → (Fin n → ℝ) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ i : Fin (n + 1), 0 < a i) (C : ℝ) {t : ℝ}
    (ht : 0 < 1 + C * t) :
    IsQuasiHomogFirstOrderAt m F (fun i s ↦ a i * (1 + C * s) ^ (-1 / m i)) t ↔
      ∀ i : Fin (n + 1),
        a i ^ m i * m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) + C = 0 := by
  have hbase : 0 < 1 + C * t := ht
  have harg : (fun j : Fin n ↦
      (a j.succ * (1 + C * t) ^ (-1 / m j.succ)) ^ (m j.succ / m 0) /
        (a 0 * (1 + C * t) ^ (-1 / m 0))) =
      (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) := by
    ext j
    have hmj : m j.succ ≠ 0 := hm j.succ
    have hm0 : m 0 ≠ 0 := hm 0
    rw [mul_rpow (ha j.succ).le (rpow_pos_of_pos hbase _).le, ← rpow_mul hbase.le]
    have hexp : (-1 / m j.succ) * (m j.succ / m 0) = -1 / m 0 := by field_simp
    rw [hexp, mul_div_mul_right _ _ (rpow_pos_of_pos hbase (-1 / m 0)).ne']
  have hderiv : ∀ i : Fin (n + 1),
      HasDerivAt (fun s : ℝ ↦ a i * (1 + C * s) ^ (-1 / m i))
        (a i * (C * (-1 / m i) * (1 + C * t) ^ (-1 / m i - 1))) t :=
    fun i ↦ (hasDerivAt_one_add_mul_rpow hbase).const_mul (a i)
  have hrhs : ∀ i : Fin (n + 1),
      quasiHomogFirstOrderRHS m F (fun k ↦ a k * (1 + C * t) ^ (-1 / m k)) i =
        a i * a i ^ m i * (1 + C * t) ^ (-1 / m i - 1) *
          F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) := by
    intro i
    simp only [quasiHomogFirstOrderRHS_apply, harg]
    rw [mul_rpow (ha i).le (rpow_pos_of_pos hbase _).le, ← rpow_mul hbase.le]
    have ha_pow : a i ^ (m i + 1) = a i * a i ^ m i := by
      rw [rpow_add (ha i), rpow_one, mul_comm]
    have hmi : m i ≠ 0 := hm i
    have ht_exp : (-1 / m i) * (m i + 1) = -1 / m i - 1 := by field_simp; ring
    rw [ha_pow, ht_exp]
  constructor
  · intro hsol i
    have h1 := (hsol i).unique (hderiv i)
    rw [hrhs i] at h1
    have hpow_ne : (1 + C * t) ^ (-1 / m i - 1) ≠ 0 := (rpow_pos_of_pos hbase _).ne'
    have hai_ne : a i ≠ 0 := (ha i).ne'
    have hmi : m i ≠ 0 := hm i
    have h2 : a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) =
        C * (-1 / m i) := by
      apply mul_left_cancel₀ hai_ne
      apply mul_right_cancel₀ hpow_ne
      linarith [show a i * (a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0)) *
          (1 + C * t) ^ (-1 / m i - 1) =
          a i * (C * (-1 / m i)) * (1 + C * t) ^ (-1 / m i - 1) by linear_combination h1]
    calc
      a i ^ m i * m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) + C
        = m i * (a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0)) + C := by
          ring
      _ = m i * (C * (-1 / m i)) + C := by rw [h2]
      _ = 0 := by field_simp; ring
  · intro halg i
    refine (hderiv i).congr_deriv ?_
    rw [hrhs i]
    have hmi : m i ≠ 0 := hm i
    have hFi : a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) =
        C * (-1 / m i) := by
      have hi := halg i
      have h1 : a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) * m i = -C := by
        linarith
      calc
        a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0)
          = (a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) * m i) / m i := by
            field_simp
        _ = (-C) / m i := by rw [h1]
        _ = C * (-1 / m i) := by ring
    calc
      a i * (C * (-1 / m i) * (1 + C * t) ^ (-1 / m i - 1))
        = a i * (a i ^ m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0)) *
            (1 + C * t) ^ (-1 / m i - 1) := by rw [hFi]; ring
      _ = a i * a i ^ m i * (1 + C * t) ^ (-1 / m i - 1) *
            F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) := by ring

/-- On `{ t : ℝ | 0 < 1 + C * t }`, the power-law ansatz `x_i(t) = a_i * (1 + C * t) ^ (-1 / m_i)`
forms an `IsIntegralCurveOn` of `quasiHomogFirstOrderRHS m F` when `m_i ≠ 0`, `a_i > 0`, and the
algebraic constraints hold. -/
theorem isIntegralCurveOn_quasiHomogFirstOrder_power_sol {n : ℕ} {m : Fin (n + 1) → ℝ}
    (hm : ∀ i : Fin (n + 1), m i ≠ 0) (F : Fin (n + 1) → (Fin n → ℝ) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ i : Fin (n + 1), 0 < a i) (C : ℝ)
    (halg : ∀ i : Fin (n + 1),
      a i ^ m i * m i * F i (fun j : Fin n ↦ a j.succ ^ (m j.succ / m 0) / a 0) + C = 0) :
    IsIntegralCurveOn (fun t i ↦ a i * (1 + C * t) ^ (-1 / m i))
      (fun _ v ↦ quasiHomogFirstOrderRHS m F v) { t : ℝ | 0 < 1 + C * t } :=
  IsQuasiHomogFirstOrderOn.isIntegralCurveOn fun _ ht ↦
    (quasiHomogFirstOrder_power_sol_iff hm F ha C ht).mpr halg

/-! ### Example 1: Homogeneous First-Order Systems -/

/-- Right-hand side of a homogeneous first-order ODE system
`x'_i = x_i ^ (m + 1) * F_i(x_2/x_1, ...)` with uniform real exponent `m : ℝ`. -/
@[expose] noncomputable def homogFirstOrderRHS {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0)

/-- Function-level defining formula for `homogFirstOrderRHS`. -/
theorem homogFirstOrderRHS_def {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    homogFirstOrderRHS m F v =
      fun i ↦ v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise evaluation formula for `homogFirstOrderRHS`. -/
@[simp, grind =]
theorem homogFirstOrderRHS_apply {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogFirstOrderRHS m F v i =
      v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Right-hand side of a homogeneous first-order ODE system with uniform integer exponent `m : ℤ`,
allowing states of arbitrary nonzero sign. -/
@[expose] noncomputable def homogFirstOrderIntRHS {n : ℕ} (m : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0)

/-- Function-level defining formula for `homogFirstOrderIntRHS`. -/
theorem homogFirstOrderIntRHS_def {n : ℕ} (m : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    homogFirstOrderIntRHS m F v =
      fun i ↦ v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise evaluation formula for `homogFirstOrderIntRHS`. -/
@[simp, grind =]
theorem homogFirstOrderIntRHS_apply {n : ℕ} (m : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogFirstOrderIntRHS m F v i =
      v i ^ (m + 1) * F i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise solution predicate at time `t` for a homogeneous first-order ODE system with uniform
real exponent `m`. -/
def IsHomogFirstOrderAt {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderRHS m F (fun k ↦ x k t) i) t

/-- Unfolding equivalence for `IsHomogFirstOrderAt`. -/
@[simp]
theorem isHomogFirstOrderAt_iff {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogFirstOrderAt m F x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderRHS m F (fun k ↦ x k t) i) t :=
  Iff.rfl

/-- Pointwise solution predicate at time `t` for a homogeneous first-order ODE system with uniform
integer exponent `m : ℤ`. -/
def IsHomogFirstOrderIntAt {n : ℕ} (m : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderIntRHS m F (fun k ↦ x k t) i) t

/-- Unfolding equivalence for `IsHomogFirstOrderIntAt`. -/
@[simp]
theorem isHomogFirstOrderIntAt_iff {n : ℕ} (m : ℤ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogFirstOrderIntAt m F x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderIntRHS m F (fun k ↦ x k t) i) t :=
  Iff.rfl

/-- When `m ≠ 0`, specializing all exponents in `quasiHomogFirstOrderRHS` to a common `m` yields
`homogFirstOrderRHS m`. -/
theorem quasiHomogFirstOrderRHS_const {n : ℕ} {m : ℝ} (hm : m ≠ 0)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    quasiHomogFirstOrderRHS (fun _ ↦ m) F v = homogFirstOrderRHS m F v := by
  ext i
  simp [quasiHomogFirstOrderRHS_apply, homogFirstOrderRHS_apply, div_self hm]

/-- When `m ≠ 0`, `IsQuasiHomogFirstOrderAt (fun _ ↦ m)` reduces identically to
`IsHomogFirstOrderAt m`. -/
theorem isQuasiHomogFirstOrderAt_const_iff {n : ℕ} {m : ℝ} (hm : m ≠ 0)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsQuasiHomogFirstOrderAt (fun _ ↦ m) F x t ↔ IsHomogFirstOrderAt m F x t := by
  simp only [isQuasiHomogFirstOrderAt_iff, isHomogFirstOrderAt_iff,
    quasiHomogFirstOrderRHS_const hm]

/-- Exact power-law solution of a homogeneous first-order ODE system (`m ≠ 0`, `a_i > 0`):
`x_i(t) = a_i * (1 + C * t) ^ (-1 / m)` solves the system at `t` (`1 + C * t > 0`) iff
`a_i ^ m * m * F_i(a_1/a_0, ...) + C = 0` for all `i`. -/
theorem homogFirstOrder_power_sol_iff {n : ℕ} {m : ℝ} (hm : m ≠ 0)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), 0 < a i) (C : ℝ) {t : ℝ} (ht : 0 < 1 + C * t) :
    IsHomogFirstOrderAt m F (fun i s ↦ a i * (1 + C * s) ^ (-1 / m)) t ↔
      ∀ i : Fin (n + 1), a i ^ m * m * F i (fun j : Fin n ↦ a j.succ / a 0) + C = 0 := by
  rw [← isQuasiHomogFirstOrderAt_const_iff hm]
  simpa [div_self hm] using
    quasiHomogFirstOrder_power_sol_iff (m := fun _ ↦ m) (fun _ ↦ hm) F ha C ht

/-- Integer-exponent power-law solution of a homogeneous first-order ODE system (`m : ℤ`, `m ≠ 0`),
valid for arbitrary nonzero `a_i : ℝ` (including negative `a_i`):
`x_i(t) = a_i * (1 + C * t) ^ (-1 / (m : ℝ))` solves the integer-power system at `t`
(`1 + C * t > 0`) iff `a_i ^ m * m * F_i(a_1/a_0, ...) + C = 0` for all `i`. -/
theorem homogFirstOrderInt_power_sol_iff {n : ℕ} {m : ℤ} (hm : m ≠ 0)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0) (C : ℝ) {t : ℝ} (ht : 0 < 1 + C * t) :
    IsHomogFirstOrderIntAt m F (fun i s ↦ a i * (1 + C * s) ^ (-1 / (m : ℝ))) t ↔
      ∀ i : Fin (n + 1),
        a i ^ m * (m : ℝ) * F i (fun j : Fin n ↦ a j.succ / a 0) + C = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hbase : 0 < 1 + C * t := ht
  have harg : (fun j : Fin n ↦
      (a j.succ * (1 + C * t) ^ (-1 / (m : ℝ))) / (a 0 * (1 + C * t) ^ (-1 / (m : ℝ)))) =
      (fun j : Fin n ↦ a j.succ / a 0) := by
    ext j
    exact mul_div_mul_right _ _ (rpow_pos_of_pos hbase (-1 / (m : ℝ))).ne'
  have hderiv : ∀ i : Fin (n + 1),
      HasDerivAt (fun s : ℝ ↦ a i * (1 + C * s) ^ (-1 / (m : ℝ)))
        (a i * (C * (-1 / (m : ℝ)) * (1 + C * t) ^ (-1 / (m : ℝ) - 1))) t :=
    fun i ↦ (hasDerivAt_one_add_mul_rpow hbase).const_mul (a i)
  have hrhs : ∀ i : Fin (n + 1),
      homogFirstOrderIntRHS m F (fun k ↦ a k * (1 + C * t) ^ (-1 / (m : ℝ))) i =
        a i * a i ^ m * (1 + C * t) ^ (-1 / (m : ℝ) - 1) *
          F i (fun j : Fin n ↦ a j.succ / a 0) := by
    intro i
    simp only [homogFirstOrderIntRHS_apply, harg]
    rw [mul_zpow, zpow_add₀ (ha i), zpow_one,
      ← rpow_intCast ((1 + C * t) ^ (-1 / (m : ℝ))) (m + 1), ← rpow_mul hbase.le]
    have hexp : (-1 / (m : ℝ)) * ((m + 1 : ℤ) : ℝ) = -1 / (m : ℝ) - 1 := by
      push_cast; field_simp; ring
    rw [hexp]
    ring
  constructor
  · intro hsol i
    have h1 := (hsol i).unique (hderiv i)
    rw [hrhs i] at h1
    have hpow_ne : (1 + C * t) ^ (-1 / (m : ℝ) - 1) ≠ 0 := (rpow_pos_of_pos hbase _).ne'
    have h2 : a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0) = C * (-1 / (m : ℝ)) := by
      apply mul_left_cancel₀ (ha i)
      apply mul_right_cancel₀ hpow_ne
      linarith [show a i * (a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0)) *
          (1 + C * t) ^ (-1 / (m : ℝ) - 1) =
          a i * (C * (-1 / (m : ℝ))) * (1 + C * t) ^ (-1 / (m : ℝ) - 1) by linear_combination h1]
    calc
      a i ^ m * (m : ℝ) * F i (fun j : Fin n ↦ a j.succ / a 0) + C
        = (m : ℝ) * (a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0)) + C := by ring
      _ = (m : ℝ) * (C * (-1 / (m : ℝ))) + C := by rw [h2]
      _ = 0 := by field_simp; ring
  · intro halg i
    refine (hderiv i).congr_deriv ?_
    rw [hrhs i]
    have hFi : a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0) = C * (-1 / (m : ℝ)) := by
      have hi := halg i
      have h1 : a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0) * (m : ℝ) = -C := by linarith
      calc
        a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0)
          = (a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0) * (m : ℝ)) / (m : ℝ) := by field_simp
        _ = (-C) / (m : ℝ) := by rw [h1]
        _ = C * (-1 / (m : ℝ)) := by ring
    calc
      a i * (C * (-1 / (m : ℝ)) * (1 + C * t) ^ (-1 / (m : ℝ) - 1))
        = a i * (a i ^ m * F i (fun j : Fin n ↦ a j.succ / a 0)) *
            (1 + C * t) ^ (-1 / (m : ℝ) - 1) := by rw [hFi]; ring
      _ = a i * a i ^ m * (1 + C * t) ^ (-1 / (m : ℝ) - 1) *
            F i (fun j : Fin n ↦ a j.succ / a 0) := by ring

/-- Degenerate `m = 0` exponential solution of a homogeneous first-order ODE system: for any
constants `a_i ≠ 0` and `C : ℝ`, `x_i(t) = a_i * Real.exp (-C * t)` solves the `m = 0` system on
`ℝ` if and only if `F_i(a_1/a_0, ...) + C = 0` for all `i`. -/
theorem homogFirstOrder_zero_exp_sol_iff {n : ℕ}
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0) (C t : ℝ) :
    IsHomogFirstOrderIntAt 0 F (fun i s ↦ a i * Real.exp (-C * s)) t ↔
      ∀ i : Fin (n + 1), F i (fun j : Fin n ↦ a j.succ / a 0) + C = 0 := by
  have harg : (fun j : Fin n ↦
      (a j.succ * Real.exp (-C * t)) / (a 0 * Real.exp (-C * t))) =
      (fun j : Fin n ↦ a j.succ / a 0) := by
    ext j
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  have hderiv : ∀ i : Fin (n + 1),
      HasDerivAt (fun s : ℝ ↦ a i * Real.exp (-C * s))
        (a i * (-C * Real.exp (-C * t))) t :=
    fun i ↦ (hasDerivAt_neg_mul_exp C t).const_mul (a i)
  have hrhs : ∀ i : Fin (n + 1),
      homogFirstOrderIntRHS 0 F (fun k ↦ a k * Real.exp (-C * t)) i =
        a i * Real.exp (-C * t) * F i (fun j : Fin n ↦ a j.succ / a 0) := by
    intro i
    rw [homogFirstOrderIntRHS_apply, harg, zero_add, zpow_one]
  constructor
  · intro hsol i
    have h1 := (hsol i).unique (hderiv i)
    rw [hrhs i] at h1
    have hexp_ne : Real.exp (-C * t) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : F i (fun j : Fin n ↦ a j.succ / a 0) = -C := by
      apply mul_left_cancel₀ (ha i)
      apply mul_left_cancel₀ hexp_ne
      linarith [show a i * (Real.exp (-C * t) * F i (fun j : Fin n ↦ a j.succ / a 0)) =
          a i * (Real.exp (-C * t) * (-C)) by linear_combination h1]
    linarith
  · intro halg i
    refine (hderiv i).congr_deriv ?_
    rw [hrhs i]
    have hFi : F i (fun j : Fin n ↦ a j.succ / a 0) = -C := by linarith [halg i]
    rw [hFi]
    ring

/-- Real-exponent version of the degenerate `m = 0` exponential solution (`homogFirstOrderRHS 0`),
equivalently valid whenever `a_i ≠ 0`. -/
theorem homogFirstOrder_zero_rpow_exp_sol_iff {n : ℕ}
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0) (C t : ℝ) :
    IsHomogFirstOrderAt 0 F (fun i s ↦ a i * Real.exp (-C * s)) t ↔
      ∀ i : Fin (n + 1), F i (fun j : Fin n ↦ a j.succ / a 0) + C = 0 := by
  rw [← homogFirstOrder_zero_exp_sol_iff F ha C t]
  simp [isHomogFirstOrderAt_iff, isHomogFirstOrderIntAt_iff]

end Papers.arxiv_2107_10759
