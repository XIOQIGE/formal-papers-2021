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

public import Papers.arxiv_2107_10759.HomogeneousSecondOrder
public import Papers.arxiv_2107_10759.QuasiHomogeneousFirstOrder

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples 3 & 4 and Non-Vacuity Benchmarks

Formalization of Examples 3 and 4 of Section 3 of Andrei D. Polyanin and Alexei I. Zhurov,
*Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs*
(`arXiv:2107.10759v1`), together with concrete non-degenerate ($N = 2$) joint-satisfiability
witnesses verifying that every hypothesis bundle in the formalization is inhabited.

## Main declarations

* `Papers.arxiv_2107_10759.emdenFowler_linear_pos_sol`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m1_k0_pos_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m1_k0_pos_rpow_sol_on`: Example 3
  hyperbolic/exponential solution for $m = 1, k = 0, \lambda = \beta^2 > 0$.
* `Papers.arxiv_2107_10759.emdenFowler_linear_neg_sol`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m1_k0_neg_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m1_k0_neg_rpow_sol_on`: Example 3 trigonometric
  solution for $m = 1, k = 0, \lambda = -\beta^2 < 0$, with nonemptiness of the nonvanishing
  domain.
* `Papers.arxiv_2107_10759.emdenFowler_inv_cube_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m_neg3_k0_sol_on`,
  `Papers.arxiv_2107_10759.homogSecondOrder_m_neg3_k0_rpow_sol_on`: Example 4 solution
  $x_i(t) = a_i (C_1 t^2 + C_2 t + C_3)^{1/2}$ for $m = -3, k = 0$.
* `Papers.arxiv_2107_10759.witness_quasiHomogFirstOrder_nondeg`,
  `Papers.arxiv_2107_10759.witness_homogSecondOrder_power_nondeg`,
  `Papers.arxiv_2107_10759.witness_homogSecondOrder_oscillatory_nondeg`,
  `Papers.arxiv_2107_10759.witness_homogSecondOrder_ermakov_nondeg`: concrete $N = 2$
  intended-domain witnesses.

## Source correspondence

* `homogeneous-systems-arxiv.tex`, Example 3, Eq. (9) (L274–L297):
  `emdenFowler_linear_pos_sol`, `homogSecondOrder_m1_k0_pos_sol_on`,
  `emdenFowler_linear_neg_sol`, `homogSecondOrder_m1_k0_neg_sol_on`.
* `homogeneous-systems-arxiv.tex`, Example 4 (L299–L318):
  `emdenFowler_inv_cube_sol_on`, `homogSecondOrder_m_neg3_k0_sol_on`,
  `homogSecondOrder_m_neg3_k0_rpow_sol_on`.
-/

public section

namespace Papers.arxiv_2107_10759

open Real Set

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_exp_scaled (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
    simpa using (hasDerivAt_id' t).const_mul r
  simpa [mul_comm] using hlin.exp

private lemma hasDerivAt_cos_scaled (β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (β * s)) (-β * Real.sin (β * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ β * s) β t := by
    simpa using (hasDerivAt_id' t).const_mul β
  simpa [mul_comm, neg_mul] using hlin.cos

private lemma hasDerivAt_sin_scaled (β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (β * s)) (β * Real.cos (β * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ β * s) β t := by
    simpa using (hasDerivAt_id' t).const_mul β
  simpa [mul_comm] using hlin.sin

private lemma isHomogSecondOrderOn_of_intOn {n : ℕ} (m k : ℤ)
    {F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {x : Fin (n + 1) → ℝ → ℝ}
    {s : Set ℝ} (hint : IsHomogSecondOrderIntOn m k F x s) :
    IsHomogSecondOrderOn (m : ℝ) (k : ℝ) F x s := by
  simp only [isHomogSecondOrderIntOn_iff, isHomogSecondOrderIntAt_iff] at hint
  rw [isHomogSecondOrderOn_iff]
  intro t ht
  rw [isHomogSecondOrderAt_iff]
  intro i
  obtain ⟨hdiff, hderiv⟩ := hint t ht i
  refine ⟨hdiff, ?_⟩
  simpa [homogSecondOrderRHS_apply, homogSecondOrderIntRHS_apply, rpow_intCast] using hderiv

/-! ### Example 3: Second-Order Linear Reduction (`m = 1, k = 0`) -/

/-- For `m = 1, k = 0` and `lam = β ^ 2`, `y(t) = C₁ * exp (-β * t) + C₂ * exp (β * t)` solves
`y'' = β ^ 2 * y` globally on `ℝ`. -/
theorem emdenFowler_linear_pos_sol (β C₁ C₂ : ℝ) :
    IsEmdenFowlerIntOn (β ^ 2) 1 0
      (fun s ↦ C₁ * Real.exp (-β * s) + C₂ * Real.exp (β * s)) univ := by
  let y : ℝ → ℝ := fun s ↦ C₁ * Real.exp (-β * s) + C₂ * Real.exp (β * s)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y
      (C₁ * (-β * Real.exp (-β * t)) + C₂ * (β * Real.exp (β * t))) t := fun t ↦
    ((hasDerivAt_exp_scaled (-β) t).const_mul C₁).add
      ((hasDerivAt_exp_scaled β t).const_mul C₂)
  have hdy_fun : deriv y =
      fun s ↦ C₁ * (-β * Real.exp (-β * s)) + C₂ * (β * Real.exp (β * s)) :=
    funext fun t ↦ (hy_deriv t).deriv
  rw [isEmdenFowlerIntOn_iff]
  intro t _
  rw [isEmdenFowlerIntAt_iff]
  refine ⟨(hy_deriv t).differentiableAt, ?_⟩
  rw [hdy_fun]
  have hderiv2 : HasDerivAt
      (fun s ↦ C₁ * (-β * Real.exp (-β * s)) + C₂ * (β * Real.exp (β * s)))
      (C₁ * (-β * (-β * Real.exp (-β * t))) + C₂ * (β * (β * Real.exp (β * t)))) t :=
    (((hasDerivAt_exp_scaled (-β) t).const_mul (-β)).const_mul C₁).add
      (((hasDerivAt_exp_scaled β t).const_mul β).const_mul C₂)
  refine hderiv2.congr_deriv ?_
  dsimp only [y]
  rw [zpow_one, zpow_zero, mul_one]
  ring

/-- Composed hyperbolic/exponential solution of the `m = 1, k = 0` homogeneous second-order system:
when `a_i ≠ 0` and `F_i(a_1/a_0, ...; a_1/a_0, ...) = β ^ 2`, the curve
`x_i(t) = a_i * (C₁ * exp (-β * t) + C₂ * exp (β * t))` solves the system on the open set
`{ t | y t ≠ 0 ∧ deriv y t ≠ 0 }`. -/
theorem homogSecondOrder_m1_k0_pos_sol_on {n : ℕ} (β C₁ C₂ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = β ^ 2) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.exp (-β * s) + C₂ * Real.exp (β * s)
    IsHomogSecondOrderIntOn 1 0 F (fun i s ↦ a i * y s)
      { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } := by
  intro y
  have hode := emdenFowler_linear_pos_sol β C₁ C₂
  simp only [isEmdenFowlerIntOn_iff, isEmdenFowlerIntAt_iff] at hode
  have hy_cont : Continuous y :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hdy_eq : deriv y =
      fun s ↦ C₁ * (-β * Real.exp (-β * s)) + C₂ * (β * Real.exp (β * s)) :=
    funext fun t ↦
      (((hasDerivAt_exp_scaled (-β) t).const_mul C₁).add
        ((hasDerivAt_exp_scaled β t).const_mul C₂)).deriv
  have hdy_cont : Continuous (deriv y) := by
    rw [hdy_eq]
    exact (continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hU : IsOpen { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } :=
    (isOpen_ne.preimage hy_cont).inter (isOpen_ne.preimage hdy_cont)
  have halg' : ∀ i : Fin (n + 1),
      a i ^ ((1 : ℤ) + 0 - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = β ^ 2 := by
    intro i; simpa using halg i
  refine (homogSecondOrderInt_proportional_reduction_on_iff ha halg' hU
    (fun t _ ↦ (hode t (mem_univ t)).1) (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.2)).mpr ?_
  rw [isEmdenFowlerIntOn_iff]
  intro t _
  rw [isEmdenFowlerIntAt_iff]
  exact hode t (mem_univ t)

/-- When `C₁ = 0`, `C₂ ≠ 0`, and `β ≠ 0`, the single-exponential solution in Example 3 satisfies
`y t ≠ 0 ∧ deriv y t ≠ 0` on all of `ℝ`, giving a global solution on `univ`. -/
theorem homogSecondOrder_m1_k0_pos_global_of_C1_zero {n : ℕ} {β C₂ : ℝ} (hβ : β ≠ 0)
    (hC₂ : C₂ ≠ 0) (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = β ^ 2) :
    IsHomogSecondOrderIntOn 1 0 F (fun i s ↦ a i * (C₂ * Real.exp (β * s))) univ := by
  have h := homogSecondOrder_m1_k0_pos_sol_on β 0 C₂ F ha halg
  have hy_val : ∀ s : ℝ, (0 : ℝ) * Real.exp (-β * s) + C₂ * Real.exp (β * s) =
      C₂ * Real.exp (β * s) := fun s ↦ by ring
  dsimp only at h
  simp only [hy_val] at h
  rw [isHomogSecondOrderIntOn_iff] at h ⊢
  intro t _
  have hderiv : deriv (fun s ↦ C₂ * Real.exp (β * s)) t = C₂ * (β * Real.exp (β * t)) :=
    ((hasDerivAt_exp_scaled β t).const_mul C₂).deriv
  refine h t ⟨mul_ne_zero hC₂ (Real.exp_pos _).ne', ?_⟩
  rw [hderiv]
  exact mul_ne_zero hC₂ (mul_ne_zero hβ (Real.exp_pos _).ne')

/-- Real-exponent version (`IsHomogSecondOrderOn 1 0`) of the hyperbolic/exponential Example 3
solution. -/
theorem homogSecondOrder_m1_k0_pos_rpow_sol_on {n : ℕ} (β C₁ C₂ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = β ^ 2) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.exp (-β * s) + C₂ * Real.exp (β * s)
    IsHomogSecondOrderOn 1 0 F (fun i s ↦ a i * y s)
      { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } := by
  intro y
  dsimp only [y]
  simpa using isHomogSecondOrderOn_of_intOn 1 0
    (homogSecondOrder_m1_k0_pos_sol_on β C₁ C₂ F ha halg)

/-- For `m = 1, k = 0` and `lam = -(β ^ 2)`, `y(t) = C₁ * cos (β * t) + C₂ * sin (β * t)` solves
`y'' = -(β ^ 2) * y` globally on `ℝ`. -/
theorem emdenFowler_linear_neg_sol (β C₁ C₂ : ℝ) :
    IsEmdenFowlerIntOn (-(β ^ 2)) 1 0
      (fun s ↦ C₁ * Real.cos (β * s) + C₂ * Real.sin (β * s)) univ := by
  let y : ℝ → ℝ := fun s ↦ C₁ * Real.cos (β * s) + C₂ * Real.sin (β * s)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y
      (C₁ * (-β * Real.sin (β * t)) + C₂ * (β * Real.cos (β * t))) t := fun t ↦
    ((hasDerivAt_cos_scaled β t).const_mul C₁).add
      ((hasDerivAt_sin_scaled β t).const_mul C₂)
  have hdy_fun : deriv y =
      fun s ↦ C₁ * (-β * Real.sin (β * s)) + C₂ * (β * Real.cos (β * s)) :=
    funext fun t ↦ (hy_deriv t).deriv
  rw [isEmdenFowlerIntOn_iff]
  intro t _
  rw [isEmdenFowlerIntAt_iff]
  refine ⟨(hy_deriv t).differentiableAt, ?_⟩
  rw [hdy_fun]
  have hderiv2 : HasDerivAt
      (fun s ↦ C₁ * (-β * Real.sin (β * s)) + C₂ * (β * Real.cos (β * s)))
      (C₁ * (-β * (β * Real.cos (β * t))) + C₂ * (β * (-β * Real.sin (β * t)))) t :=
    (((hasDerivAt_sin_scaled β t).const_mul (-β)).const_mul C₁).add
      (((hasDerivAt_cos_scaled β t).const_mul β).const_mul C₂)
  refine hderiv2.congr_deriv ?_
  dsimp only [y]
  rw [zpow_one, zpow_zero, mul_one]
  ring

/-- Composed oscillatory solution of the `m = 1, k = 0` homogeneous second-order system: when
`a_i ≠ 0` and `F_i(a_1/a_0, ...; a_1/a_0, ...) = -(β ^ 2)`, the curve
`x_i(t) = a_i * (C₁ * cos (β * t) + C₂ * sin (β * t))` solves the system on the open set
`{ t | y t ≠ 0 ∧ deriv y t ≠ 0 }`, which is nonempty whenever `(C₁ ≠ 0 ∨ C₂ ≠ 0) ∧ β ≠ 0`. -/
theorem homogSecondOrder_m1_k0_neg_sol_on {n : ℕ} (β C₁ C₂ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = -(β ^ 2)) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.cos (β * s) + C₂ * Real.sin (β * s)
    IsHomogSecondOrderIntOn 1 0 F (fun i s ↦ a i * y s)
      { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } := by
  intro y
  have hode := emdenFowler_linear_neg_sol β C₁ C₂
  simp only [isEmdenFowlerIntOn_iff, isEmdenFowlerIntAt_iff] at hode
  have hy_cont : Continuous y :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hdy_eq : deriv y =
      fun s ↦ C₁ * (-β * Real.sin (β * s)) + C₂ * (β * Real.cos (β * s)) :=
    funext fun t ↦
      (((hasDerivAt_cos_scaled β t).const_mul C₁).add
        ((hasDerivAt_sin_scaled β t).const_mul C₂)).deriv
  have hdy_cont : Continuous (deriv y) := by
    rw [hdy_eq]
    exact (continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hU : IsOpen { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } :=
    (isOpen_ne.preimage hy_cont).inter (isOpen_ne.preimage hdy_cont)
  have halg' : ∀ i : Fin (n + 1),
      a i ^ ((1 : ℤ) + 0 - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        -(β ^ 2) := by
    intro i; simpa using halg i
  refine (homogSecondOrderInt_proportional_reduction_on_iff ha halg' hU
    (fun t _ ↦ (hode t (mem_univ t)).1) (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.2)).mpr ?_
  rw [isEmdenFowlerIntOn_iff]
  intro t _
  rw [isEmdenFowlerIntAt_iff]
  exact hode t (mem_univ t)

/-- Real-exponent version (`IsHomogSecondOrderOn 1 0`) of the oscillatory Example 3 solution. -/
theorem homogSecondOrder_m1_k0_neg_rpow_sol_on {n : ℕ} (β C₁ C₂ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = -(β ^ 2)) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.cos (β * s) + C₂ * Real.sin (β * s)
    IsHomogSecondOrderOn 1 0 F (fun i s ↦ a i * y s)
      { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } := by
  intro y
  dsimp only [y]
  simpa using isHomogSecondOrderOn_of_intOn 1 0
    (homogSecondOrder_m1_k0_neg_sol_on β C₁ C₂ F ha halg)

/-- Nonemptiness of the nonvanishing domain `{ t | y t ≠ 0 ∧ deriv y t ≠ 0 }` for the oscillatory
Example 3 solution whenever `(C₁ ≠ 0 ∨ C₂ ≠ 0) ∧ β ≠ 0`. -/
theorem oscillatory_nonvanishing_nonempty {β C₁ C₂ : ℝ} (hβ : β ≠ 0)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.cos (β * s) + C₂ * Real.sin (β * s)
    { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 }.Nonempty := by
  intro y
  have hdy_at : ∀ t : ℝ,
      deriv y t = C₁ * (-β * Real.sin (β * t)) + C₂ * (β * Real.cos (β * t)) := fun t ↦
    (((hasDerivAt_cos_scaled β t).const_mul C₁).add
      ((hasDerivAt_sin_scaled β t).const_mul C₂)).deriv
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]; positivity
  by_cases h1 : C₁ = 0
  · have h2 : C₂ ≠ 0 := hC.elim (fun h ↦ absurd h1 h) id
    refine ⟨Real.pi / (4 * β), ?_⟩
    have harg : β * (Real.pi / (4 * β)) = Real.pi / 4 := by field_simp
    rw [Set.mem_ofPred_eq, hdy_at]
    dsimp only [y]
    simp only [h1, zero_mul, zero_add]
    rw [harg]
    exact ⟨mul_ne_zero h2 hsin_ne, mul_ne_zero h2 (mul_ne_zero hβ hcos_ne)⟩
  · by_cases h2 : C₂ = 0
    · refine ⟨Real.pi / (4 * β), ?_⟩
      have harg : β * (Real.pi / (4 * β)) = Real.pi / 4 := by field_simp
      rw [Set.mem_ofPred_eq, hdy_at]
      dsimp only [y]
      simp only [h2, zero_mul, add_zero]
      rw [harg]
      exact ⟨mul_ne_zero h1 hcos_ne,
        mul_ne_zero h1 (mul_ne_zero (neg_ne_zero.mpr hβ) hsin_ne)⟩
    · refine ⟨0, ?_⟩
      rw [Set.mem_ofPred_eq, hdy_at]
      dsimp only [y]
      simp [h1, h2, hβ]

/-! ### Example 4: Ermakov–Pinney Type Reduction (`m = -3, k = 0`) -/

/-- For `m = -3, k = 0` and `lam = C₁ * C₃ - (1 / 4) * C₂ ^ 2`, the function
`y(t) = (C₁ * t ^ 2 + C₂ * t + C₃) ^ (1 / 2 : ℝ)` solves `y'' = lam * y ^ (-3 : ℤ)` on
`{ t | 0 < C₁ * t ^ 2 + C₂ * t + C₃ }`, with `0 < y t` and
`deriv y t = (2 * C₁ * t + C₂) / (2 * y t)`. -/
theorem emdenFowler_inv_cube_sol_on (C₁ C₂ C₃ : ℝ) :
    let Q : ℝ → ℝ := fun s ↦ C₁ * s ^ 2 + C₂ * s + C₃
    let y : ℝ → ℝ := fun s ↦ Q s ^ (1 / 2 : ℝ)
    IsEmdenFowlerIntOn (C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2) (-3) 0 y { t : ℝ | 0 < Q t } ∧
      ∀ t ∈ { t : ℝ | 0 < Q t },
        0 < y t ∧ deriv y t = (2 * C₁ * t + C₂) / (2 * y t) := by
  intro Q y
  have hU : IsOpen { t : ℝ | 0 < Q t } :=
    isOpen_lt continuous_const
      (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
        continuous_const)
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (2 * C₁ * t + C₂) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h1 := ((hsq.const_mul C₁).add ((hasDerivAt_id' t).const_mul C₂)).add_const C₃
    refine h1.congr_deriv ?_
    ring
  have hy_deriv : ∀ t ∈ { t : ℝ | 0 < Q t },
      HasDerivAt y ((2 * C₁ * t + C₂) / (2 * y t)) t := fun t ht ↦ by
    have hr := (hQ_deriv t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
    refine hr.congr_deriv ?_
    have hpow : Q t ^ ((1 / 2 : ℝ) - 1) = (y t)⁻¹ := by
      dsimp only [y]
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, rpow_neg ht.le]
    rw [hpow]
    ring
  rw [isEmdenFowlerIntOn_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [isEmdenFowlerIntAt_iff]
    refine ⟨(hy_deriv t ht).differentiableAt, ?_⟩
    have hy_pos : 0 < y t := rpow_pos_of_pos ht (1 / 2 : ℝ)
    have h2y_ne : 2 * y t ≠ 0 := (mul_pos two_pos hy_pos).ne'
    have hev : deriv y =ᶠ[nhds t] fun s ↦ (2 * C₁ * s + C₂) / (2 * y s) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ (hy_deriv s hs).deriv
    have hnum_deriv : HasDerivAt (fun s : ℝ ↦ 2 * C₁ * s + C₂) (2 * C₁) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * C₁)).add_const C₂
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ 2 * y s)
        (2 * ((2 * C₁ * t + C₂) / (2 * y t))) t :=
      (hy_deriv t ht).const_mul 2
    have hquot : HasDerivAt (fun s : ℝ ↦ (2 * C₁ * s + C₂) / (2 * y s))
        ((2 * C₁ * (2 * y t) - (2 * C₁ * t + C₂) * (2 * ((2 * C₁ * t + C₂) / (2 * y t)))) /
          (2 * y t) ^ 2) t :=
      hnum_deriv.div hden_deriv h2y_ne
    have hquot' : HasDerivAt (deriv y) _ t := hquot.congr_of_eventuallyEq hev
    refine hquot'.congr_deriv ?_
    rw [zpow_zero, mul_one]
    have hy_sq : y t ^ 2 = Q t := by
      dsimp only [y]
      rw [← rpow_natCast (Q t ^ (1 / 2 : ℝ)) 2, ← rpow_mul ht.le]
      norm_num
    have hy_cube : y t ^ (-3 : ℤ) = (y t ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [hy_cube]
    have hy_ne : y t ≠ 0 := hy_pos.ne'
    have halg_id : 4 * C₁ * Q t - (2 * C₁ * t + C₂) ^ 2 =
        4 * (C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2) := by
      dsimp only [Q]; ring
    calc
      (2 * C₁ * (2 * y t) - (2 * C₁ * t + C₂) * (2 * ((2 * C₁ * t + C₂) / (2 * y t)))) /
          (2 * y t) ^ 2
        = (4 * C₁ * y t ^ 2 - (2 * C₁ * t + C₂) ^ 2) / (4 * y t ^ 3) := by
            field_simp; ring
      _ = (4 * C₁ * Q t - (2 * C₁ * t + C₂) ^ 2) / (4 * y t ^ 3) := by rw [hy_sq]
      _ = (4 * (C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2)) / (4 * y t ^ 3) := by rw [halg_id]
      _ = (C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2) * (y t ^ 3)⁻¹ := by ring
  · exact ⟨rpow_pos_of_pos ht (1 / 2 : ℝ), (hy_deriv t ht).deriv⟩

/-- Composed integer-exponent Example 4 solution for the `m = -3, k = 0` homogeneous second-order
system: when `a_i ≠ 0` and
`a_i ^ (-4 : ℤ) * F_i(a_1/a_0, ...; a_1/a_0, ...) = C₁ * C₃ - (1 / 4) * C₂ ^ 2`, the curve
`x_i(t) = a_i * (C₁ * t ^ 2 + C₂ * t + C₃) ^ (1 / 2 : ℝ)` solves the system on
`{ t | 0 < C₁ * t ^ 2 + C₂ * t + C₃ ∧ 2 * C₁ * t + C₂ ≠ 0 }`. -/
theorem homogSecondOrder_m_neg3_k0_sol_on {n : ℕ} (C₁ C₂ C₃ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (-4 : ℤ) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2) :
    let Q : ℝ → ℝ := fun s ↦ C₁ * s ^ 2 + C₂ * s + C₃
    IsHomogSecondOrderIntOn (-3) 0 F (fun i s ↦ a i * Q s ^ (1 / 2 : ℝ))
      { t : ℝ | 0 < Q t ∧ 2 * C₁ * t + C₂ ≠ 0 } := by
  intro Q
  obtain ⟨hode, hinfo⟩ := emdenFowler_inv_cube_sol_on C₁ C₂ C₃
  simp only [isEmdenFowlerIntOn_iff, isEmdenFowlerIntAt_iff] at hode
  have hQ_cont : Continuous Q :=
    ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const
  have hL_cont : Continuous (fun s : ℝ ↦ 2 * C₁ * s + C₂) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hU : IsOpen { t : ℝ | 0 < Q t ∧ 2 * C₁ * t + C₂ ≠ 0 } :=
    (isOpen_lt continuous_const hQ_cont).inter (isOpen_ne.preimage hL_cont)
  have halg' : ∀ i : Fin (n + 1),
      a i ^ ((-3 : ℤ) + 0 - 1) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2 := by
    intro i; simpa using halg i
  refine (homogSecondOrderInt_proportional_reduction_on_iff ha halg' hU
    (fun t ht ↦ (hode t ht.1).1)
    (fun t ht ↦ (hinfo t ht.1).1.ne')
    (fun t ht ↦ by
      rw [(hinfo t ht.1).2]
      exact div_ne_zero ht.2 (mul_pos two_pos (hinfo t ht.1).1).ne')).mpr ?_
  rw [isEmdenFowlerIntOn_iff]
  intro t ht
  rw [isEmdenFowlerIntAt_iff]
  exact hode t ht.1

/-- Real-exponent version of Example 4 (`IsHomogSecondOrderOn (-3) 0`) on
`{ t | 0 < C₁ * t ^ 2 + C₂ * t + C₃ ∧ 2 * C₁ * t + C₂ ≠ 0 }` when `∀ i, 0 < a i`. -/
theorem homogSecondOrder_m_neg3_k0_rpow_sol_on {n : ℕ} (C₁ C₂ C₃ : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), 0 < a i)
    (halg : ∀ i : Fin (n + 1),
      a i ^ (-4 : ℝ) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2) :
    let Q : ℝ → ℝ := fun s ↦ C₁ * s ^ 2 + C₂ * s + C₃
    IsHomogSecondOrderOn (-3) 0 F (fun i s ↦ a i * Q s ^ (1 / 2 : ℝ))
      { t : ℝ | 0 < Q t ∧ 2 * C₁ * t + C₂ ≠ 0 } := by
  intro Q
  have halg_int : ∀ i : Fin (n + 1),
      a i ^ (-4 : ℤ) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        C₁ * C₃ - (1 / 4 : ℝ) * C₂ ^ 2 := by
    intro i
    simpa [rpow_intCast] using halg i
  dsimp only [Q]
  simpa using isHomogSecondOrderOn_of_intOn (-3) 0
    (homogSecondOrder_m_neg3_k0_sol_on C₁ C₂ C₃ F (fun i ↦ (ha i).ne') halg_int)

/-! ### Non-Degenerate `N = 2` Joint-Satisfiability Benchmarks -/

/-- Non-degenerate `N = 2` benchmark witnessing joint satisfiability of
`quasiHomogFirstOrder_power_sol_iff` for distinct exponents `m = ![2, 3]` and nonlinear coupling. -/
theorem witness_quasiHomogFirstOrder_nondeg :
    let m : Fin 2 → ℝ := ![2, 3]
    let F : Fin 2 → (Fin 1 → ℝ) → ℝ :=
      ![fun u ↦ -(1 + u 0 ^ 2) / 4, fun u ↦ -(1 + u 0) / 6]
    let a : Fin 2 → ℝ := ![1, 1]
    IsQuasiHomogFirstOrderOn m F (fun i s ↦ a i * (1 + 1 * s) ^ (-1 / m i))
        { t : ℝ | 0 < 1 + 1 * t } ∧
      (∀ t ∈ { t : ℝ | 0 < 1 + 1 * t }, ∀ i : Fin 2, 0 < a i * (1 + 1 * t) ^ (-1 / m i)) := by
  intro m F a
  have hm : ∀ i : Fin 2, m i ≠ 0 := by intro i; fin_cases i <;> norm_num [m]
  have ha : ∀ i : Fin 2, 0 < a i := by intro i; fin_cases i <;> norm_num [a]
  have halg : ∀ i : Fin 2,
      a i ^ m i * m i * F i (fun j : Fin 1 ↦ a j.succ ^ (m j.succ / m 0) / a 0) + 1 = 0 := by
    intro i
    fin_cases i <;> norm_num [m, F, a]
  refine ⟨?_, ?_⟩
  · rw [isQuasiHomogFirstOrderOn_iff]
    intro t ht
    exact (quasiHomogFirstOrder_power_sol_iff hm F ha 1 ht).mpr halg
  · intro t ht i
    exact mul_pos (ha i) (rpow_pos_of_pos ht _)

/-- Non-degenerate `N = 2` benchmark witnessing joint satisfiability of
`homogSecondOrder_power_sol_on` with `m = 2`, `k = 3`, `C = 1`, `lam = -1`, and nonlinear `F`. -/
theorem witness_homogSecondOrder_power_nondeg :
    let F : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      ![fun u v ↦ -(u 0 + v 0) / 4, fun u v ↦ -(1 + u 0 * v 0) / 80]
    let a : Fin 2 → ℝ := ![1, 2]
    let σ : ℝ := (3 - 2 : ℝ) / (2 + 3 - 1)
    let A : ℝ := ((1 : ℝ) ^ (2 - 3 : ℝ) * (σ - 1) / ((-1) * σ ^ (3 - 1 : ℝ))) ^
      (1 / (2 + 3 - 1 : ℝ))
    IsHomogSecondOrderOn 2 3 F (fun i s ↦ a i * (A * (1 + 1 * s) ^ σ))
      { t : ℝ | 0 < 1 + 1 * t } := by
  intro F a σ A
  have hm : (2 : ℝ) + 3 - 1 ≠ 0 := by norm_num
  have hC : (0 : ℝ) < 1 := by norm_num
  have hσ : 0 < (3 - 2 : ℝ) / (2 + 3 - 1) := by norm_num
  have hlam : (-1 : ℝ) ≠ 0 := by norm_num
  have hsign : 0 < ((3 - 2 : ℝ) / (2 + 3 - 1) - 1) / (-1) := by norm_num
  have ha : ∀ i : Fin 2, 0 < a i := by intro i; fin_cases i <;> norm_num [a]
  have halg : ∀ i : Fin 2,
      a i ^ (2 + 3 - 1 : ℝ) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = -1 := by
    intro i
    fin_cases i <;> norm_num [F, a]
  exact homogSecondOrder_power_sol_on hm hC hσ hlam hsign F ha halg

/-- Non-degenerate `N = 2` benchmark witnessing Example 3 oscillatory solution (`m = 1, k = 0`,
`lam = -1`) with nonempty open domain. -/
theorem witness_homogSecondOrder_oscillatory_nondeg :
    let F : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      ![fun u v ↦ -(u 0 * v 0) / 4, fun u v ↦ -(1 + (u 0 - v 0) ^ 2)]
    let a : Fin 2 → ℝ := ![1, 2]
    let y : ℝ → ℝ := fun s ↦ 1 * Real.cos (1 * s) + 1 * Real.sin (1 * s)
    IsHomogSecondOrderIntOn 1 0 F (fun i s ↦ a i * y s)
        { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 } ∧
      { t : ℝ | y t ≠ 0 ∧ deriv y t ≠ 0 }.Nonempty := by
  intro F a y
  have ha : ∀ i : Fin 2, a i ≠ 0 := by intro i; fin_cases i <;> norm_num [a]
  have halg : ∀ i : Fin 2,
      F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) = -(1 ^ 2) := by
    intro i
    fin_cases i <;> norm_num [F, a]
  exact ⟨homogSecondOrder_m1_k0_neg_sol_on 1 1 1 F ha halg,
    oscillatory_nonvanishing_nonempty one_ne_zero (Or.inl one_ne_zero)⟩

/-- Non-degenerate `N = 2` benchmark witnessing Example 4 (`m = -3, k = 0`, `lam = 1`) with
global quadratic `Q(t) = t ^ 2 + 1 > 0` and nonempty solution domain `{ t | t ≠ 0 }`. -/
theorem witness_homogSecondOrder_ermakov_nondeg :
    let F : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      ![fun u v ↦ (u 0 * v 0) / 4, fun u v ↦ 4 * (u 0 + v 0)]
    let a : Fin 2 → ℝ := ![1, 2]
    IsHomogSecondOrderIntOn (-3) 0 F (fun i s ↦ a i * (1 * s ^ 2 + 0 * s + 1) ^ (1 / 2 : ℝ))
      { t : ℝ | 0 < 1 * t ^ 2 + 0 * t + 1 ∧ 2 * 1 * t + 0 ≠ 0 } := by
  intro F a
  have ha : ∀ i : Fin 2, a i ≠ 0 := by intro i; fin_cases i <;> norm_num [a]
  have halg : ∀ i : Fin 2,
      a i ^ (-4 : ℤ) * F i (fun j ↦ a j.succ / a 0) (fun j ↦ a j.succ / a 0) =
        1 * 1 - (1 / 4 : ℝ) * 0 ^ 2 := by
    intro i
    fin_cases i <;> norm_num [F, a]
  exact homogSecondOrder_m_neg3_k0_sol_on 1 0 1 F ha halg

end Papers.arxiv_2107_10759
