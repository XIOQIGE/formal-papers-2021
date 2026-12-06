module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq, and Necmiye Özay,
"Optimal Control for Linear Networked Control Systems with Information Transmission Constraints",
arXiv:2109.10666 (2021-09-22), https://arxiv.org/abs/2109.10666.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10666.AlapOptimization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Benchmark Models, Exact ZOH Discretizations, Non-Vacuity Witnesses, and Formalization Note
Counterexamples

This module provides:

1. **Continuous-time benchmark plant models and exact ZOH discretizations from Section IV**:
   - The 4-state double-integrator drone continuous-time system (Section IV-A)
     `droneContA`, `droneContB`, its exact zero-order-hold discretization `droneDiscreteA`,
     `droneDiscreteB` verified via the continuous-time ODE `hasDerivAt_droneZOH_solution`, and the
     polyhedral system `droneSystem` (parameterized by a constant box safety set $[\ell_z, u_z]$,
     noting that the numerical Gurobi experiment in Figure 2 uses a 3-stage time-varying safety
     set $\mathcal{Z}_t$).
   - The 2-state planar linear inverted pendulum continuous-time system (Section IV-B)
     `lipmContA`, `lipmContB`, its exact zero-order-hold discretization `lipmDiscreteA`,
     `lipmDiscreteB` verified via the continuous-time ODE `hasDerivAt_lipmZOH_solution`, and the
     polyhedral system `lipmSystem` (using the consistent plant convention $y_t = x_t + v_t$,
     $z_t = x_t$ correcting the $y_t$/$z_t$ swap in `main.tex:404`; see
     `README.md#formalization-notes` Item 4).
2. **Joint intended-domain non-vacuity witness for Theorem 1**:
   An explicit horizon-$T = 2$, $2$-state unstable plant ($n_x = 2$, $n_u = 1$, $n_y = 1$,
   $n_z = 2$) with nonempty box uncertainty sets $\mathcal{X}_0, \mathcal{W}, \mathcal{V}$,
   sparse budgets $N_m = 1, N_c = 1 < T$ ($\sigma^m = \sigma^c = (1, 0)$), and nonzero stabilizing
   feedback gain $F_{(0, 0)} = F_{(1, 0)} = [-1]$, certifying both `IsSafetySolution` and
   `IsMilpSolution` with $Q \ne 0$.
3. **Compiling counterexamples for documented formalization notes
   (`README.md#formalization-notes`)**:
   - `counterexample_hpoly_empty_inner`: Lemma 2 fails when $\mathcal{A} = \emptyset$.
   - `counterexample_safety_empty_uncertainty`: Lemma 3 and Theorem 1 fail when
     $\mathcal{X}_0 = \emptyset$.
   - `counterexample_horizon_monotonicity_empty_disturbance`: downward horizon monotonicity in
     Section II-A (`sections/related_problems.tex:74`) fails at $T = 0 < T' = 1$ when
     $\mathcal{W} = \emptyset$.
   - `counterexample_boundary_index_typo`: Lemma 1 fails under the literal printed boundary
     condition $F_{(t, t-1)} = 0$ even when all printed hypotheses (`MeasCompatibilityF`,
     $f_t = f_{t-1}$, $F_{(t, \tau)} = F_{(t-1, \tau)}$ for all $\tau \le t$, and
     $F_{(t, t-1)} = 0$) hold simultaneously.

## Source correspondence

- Section IV (`main.tex`): Section IV-A (double-integrator drone) and Section IV-B (planar linear
  inverted pendulum).
- `README.md#formalization-notes`: counterexamples for items 1 and 2.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_10666

open Matrix

/-! ### 1. Box polyhedra and continuous-to-discrete benchmark models -/

section BenchmarkModels

/-- Standard box polyhedron H-matrix $\begin{bmatrix} I_d \\ -I_d \end{bmatrix}$ representing
$\{x \in \mathbb{R}^d \mid \ell \le x \le u\}$. -/
def boxHMatrix (d : ℕ) : Matrix (Fin (2 * d)) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i.val < d then
      if i.val = j.val then 1 else 0
    else
      if i.val - d = j.val then -1 else 0

/-- Definitional unfolding of `boxHMatrix`. -/
lemma boxHMatrix_def (d : ℕ) :
    boxHMatrix d =
      Matrix.of fun i j ↦
        if i.val < d then
          if i.val = j.val then 1 else 0
        else
          if i.val - d = j.val then -1 else 0 :=
  by rfl

/-- Entrywise evaluation of `boxHMatrix`. -/
@[simp, grind =]
lemma boxHMatrix_apply (d : ℕ) (i : Fin (2 * d)) (j : Fin d) :
    boxHMatrix d i j =
      if i.val < d then
        if i.val = j.val then 1 else 0
      else
        if i.val - d = j.val then -1 else 0 :=
  by rfl

/-- Standard box polyhedron right-hand side vector $\begin{bmatrix} u \\ -\ell \end{bmatrix}$. -/
def boxHRhs (d : ℕ) (lo hi : Fin d → ℝ) : Fin (2 * d) → ℝ :=
  fun i ↦
    if h : i.val < d then hi ⟨i.val, h⟩
    else -(lo ⟨i.val - d, by omega⟩)

/-- Definitional unfolding of `boxHRhs`. -/
lemma boxHRhs_def (d : ℕ) (lo hi : Fin d → ℝ) :
    boxHRhs d lo hi =
      fun i ↦
        if h : i.val < d then hi ⟨i.val, h⟩
        else -(lo ⟨i.val - d, by omega⟩) :=
  by rfl

/-- Entrywise evaluation of `boxHRhs`. -/
@[simp, grind =]
lemma boxHRhs_apply (d : ℕ) (lo hi : Fin d → ℝ) (i : Fin (2 * d)) :
    boxHRhs d lo hi i =
      if h : i.val < d then hi ⟨i.val, h⟩
      else -(lo ⟨i.val - d, by omega⟩) :=
  by rfl

/-- Membership in `matrixPolyhedron (boxHMatrix d) (boxHRhs d lo hi)` is equivalent to
coordinatewise box bounds `lo j ≤ x j ∧ x j ≤ hi j`. -/
theorem mem_box_matrixPolyhedron_iff {d : ℕ} (lo hi x : Fin d → ℝ) :
    x ∈ matrixPolyhedron (boxHMatrix d) (boxHRhs d lo hi) ↔
      ∀ j : Fin d, lo j ≤ x j ∧ x j ≤ hi j := by
  constructor
  · intro hx j
    have hhi := hx ⟨j.val, by omega⟩
    have hlo := hx ⟨j.val + d, by omega⟩
    have hmul_hi : (boxHMatrix d *ᵥ x) ⟨j.val, by omega⟩ = x j := by
      simp only [mulVec, dotProduct, boxHMatrix, of_apply, j.isLt, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : j.val ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    have hmul_lo : (boxHMatrix d *ᵥ x) ⟨j.val + d, by omega⟩ = -x j := by
      simp only [mulVec, dotProduct, boxHMatrix, of_apply,
        show ¬ j.val + d < d by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : j.val ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    rw [hmul_hi] at hhi
    rw [hmul_lo] at hlo
    have hrhs_hi : boxHRhs d lo hi ⟨j.val, by omega⟩ = hi j := by
      simp [boxHRhs, j.isLt]
    have hrhs_lo : boxHRhs d lo hi ⟨j.val + d, by omega⟩ = -lo j := by
      simp [boxHRhs, show ¬ j.val + d < d by omega]
    rw [hrhs_hi] at hhi
    rw [hrhs_lo] at hlo
    exact ⟨by linarith, hhi⟩
  · intro hbox i
    by_cases hi_lt : i.val < d
    · let j : Fin d := ⟨i.val, hi_lt⟩
      have hmul : (boxHMatrix d *ᵥ x) i = x j := by
        simp only [mulVec, dotProduct, boxHMatrix, of_apply, hi_lt, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [j]
        · intro k _ hkj
          have hne : i.val ≠ k.val := fun h ↦ hkj (Fin.ext (by simpa [j] using h.symm))
          simp [hne]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      have hrhs : boxHRhs d lo hi i = hi j := by simp [boxHRhs, hi_lt, j]
      rw [hmul, hrhs]
      exact (hbox j).2
    · let j : Fin d := ⟨i.val - d, by omega⟩
      have hmul : (boxHMatrix d *ᵥ x) i = -x j := by
        simp only [mulVec, dotProduct, boxHMatrix, of_apply, hi_lt, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [j]
        · intro k _ hkj
          have hne : i.val - d ≠ k.val := fun h ↦ hkj (Fin.ext (by simpa [j] using h.symm))
          simp [hne]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      have hrhs : boxHRhs d lo hi i = -lo j := by simp [boxHRhs, hi_lt, j]
      rw [hmul, hrhs]
      linarith [(hbox j).1]

/-- Continuous-time state matrix $\begin{bmatrix} 0_{2\times 2} & I_2 \\ 0_{2\times 2} &
0_{2\times 2} \end{bmatrix}$ of the 4-state double-integrator drone dynamics. -/
def droneContA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1 else 0

/-- Definitional unfolding of `droneContA`. -/
lemma droneContA_def :
    droneContA =
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1 else 0 :=
  by rfl

/-- Entrywise evaluation of `droneContA`. -/
@[simp, grind =]
lemma droneContA_apply (i j : Fin 4) :
    droneContA i j =
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1 else 0 :=
  by rfl

/-- Continuous-time input matrix $\begin{bmatrix} 0_{2\times 2} \\ I_2 \end{bmatrix}$ of the
4-state double-integrator drone dynamics. -/
def droneContB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0

/-- Definitional unfolding of `droneContB`. -/
lemma droneContB_def :
    droneContB = Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `droneContB`. -/
@[simp, grind =]
lemma droneContB_apply (i : Fin 4) (j : Fin 2) :
    droneContB i j = if i.val = j.val + 2 then 1 else 0 := by rfl

/-- Exact zero-order-hold state transition matrix
$A(\Delta t) = \begin{bmatrix} I_2 & \Delta t I_2 \\ 0 & I_2 \end{bmatrix}$ of the 4-state
double-integrator drone at step size $\Delta t$. -/
def droneDiscreteA (dt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then dt
    else 0

/-- Definitional unfolding of `droneDiscreteA`. -/
lemma droneDiscreteA_def (dt : ℝ) :
    droneDiscreteA dt =
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then dt
        else 0 :=
  by rfl

/-- Entrywise evaluation of `droneDiscreteA`. -/
@[simp, grind =]
lemma droneDiscreteA_apply (dt : ℝ) (i j : Fin 4) :
    droneDiscreteA dt i j =
      if i = j then 1
      else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then dt
      else 0 :=
  by rfl

/-- Exact zero-order-hold input matrix
$B(\Delta t) = \begin{bmatrix} \frac{1}{2} \Delta t^2 I_2 \\ \Delta t I_2 \end{bmatrix}$ of the
4-state double-integrator drone at step size $\Delta t$. -/
noncomputable def droneDiscreteB (dt : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then dt ^ 2 / 2
    else if i.val = j.val + 2 then dt
    else 0

/-- Definitional unfolding of `droneDiscreteB`. -/
lemma droneDiscreteB_def (dt : ℝ) :
    droneDiscreteB dt =
      Matrix.of fun i j ↦
        if i.val = j.val then dt ^ 2 / 2
        else if i.val = j.val + 2 then dt
        else 0 :=
  by rfl

/-- Entrywise evaluation of `droneDiscreteB`. -/
@[simp, grind =]
lemma droneDiscreteB_apply (dt : ℝ) (i : Fin 4) (j : Fin 2) :
    droneDiscreteB dt i j =
      if i.val = j.val then dt ^ 2 / 2
      else if i.val = j.val + 2 then dt
      else 0 :=
  by rfl

/-- **Exact zero-order-hold ODE verification for the double-integrator drone**: for any initial
state $x_0 \in \mathbb{R}^4$ and constant input $u \in \mathbb{R}^2$, the trajectory
$x(t) = A(t) x_0 + B(t) u$ satisfies $x(0) = x_0$ and $\dot{x}(t) = A_c x(t) + B_c u$ for every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_droneZOH_solution (x₀ : Fin 4 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) :
    (droneDiscreteA 0 *ᵥ x₀ + droneDiscreteB 0 *ᵥ u = x₀) ∧
    ∀ i : Fin 4,
      HasDerivAt (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) i)
        ((droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) i) t := by
  constructor
  · ext i
    fin_cases i <;>
      simp [droneDiscreteA, droneDiscreteB, mulVec, dotProduct]
  · intro i
    fin_cases i
    · have hfun : (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 0) =
          fun s ↦ x₀ 0 + s * x₀ 2 + s ^ 2 / 2 * u 0 := by
        funext s
        simp [droneDiscreteA, droneDiscreteB, mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two]
      have hrhs : (droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 0 = x₀ 2 + t * u 0 := by
        simp [droneContA, droneContB, droneDiscreteA, droneDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 0)
        ((droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 0) t
      rw [hfun, hrhs]
      have hd : HasDerivAt (fun s : ℝ ↦ x₀ 0 + s * x₀ 2 + s ^ 2 / 2 * u 0)
          (0 + 1 * x₀ 2 + (2 * t ^ (2 - 1) / 2) * u 0) t := by
        exact ((hasDerivAt_const t (x₀ 0)).add ((hasDerivAt_id t).mul_const (x₀ 2))).add
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (u 0))
      convert hd using 1
      ring
    · have hfun : (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 1) =
          fun s ↦ x₀ 1 + s * x₀ 3 + s ^ 2 / 2 * u 1 := by
        funext s
        simp [droneDiscreteA, droneDiscreteB, mulVec, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two]
      have hrhs : (droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 1 = x₀ 3 + t * u 1 := by
        simp [droneContA, droneContB, droneDiscreteA, droneDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 1)
        ((droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 1) t
      rw [hfun, hrhs]
      have hd : HasDerivAt (fun s : ℝ ↦ x₀ 1 + s * x₀ 3 + s ^ 2 / 2 * u 1)
          (0 + 1 * x₀ 3 + (2 * t ^ (2 - 1) / 2) * u 1) t := by
        exact ((hasDerivAt_const t (x₀ 1)).add ((hasDerivAt_id t).mul_const (x₀ 3))).add
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (u 1))
      convert hd using 1
      ring
    · have hfun : (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 2) =
          fun s ↦ x₀ 2 + s * u 0 := by
        funext s
        simp [droneDiscreteA, droneDiscreteB, mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 2 = u 0 := by
        simp [droneContA, droneContB, droneDiscreteA, droneDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 2)
        ((droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 2) t
      rw [hfun, hrhs]
      have hd : HasDerivAt (fun s : ℝ ↦ x₀ 2 + s * u 0) (0 + 1 * u 0) t :=
        (hasDerivAt_const t (x₀ 2)).add ((hasDerivAt_id t).mul_const (u 0))
      convert hd using 1
      ring
    · have hfun : (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 3) =
          fun s ↦ x₀ 3 + s * u 1 := by
        funext s
        simp [droneDiscreteA, droneDiscreteB, mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 3 = u 1 := by
        simp [droneContA, droneContB, droneDiscreteA, droneDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (droneDiscreteA s *ᵥ x₀ + droneDiscreteB s *ᵥ u) 3)
        ((droneContA *ᵥ (droneDiscreteA t *ᵥ x₀ + droneDiscreteB t *ᵥ u) +
          droneContB *ᵥ u) 3) t
      rw [hfun, hrhs]
      have hd : HasDerivAt (fun s : ℝ ↦ x₀ 3 + s * u 1) (0 + 1 * u 1) t :=
        (hasDerivAt_const t (x₀ 3)).add ((hasDerivAt_id t).mul_const (u 1))
      convert hd using 1
      ring

/-- Position output/measurement matrix $C = D = \begin{bmatrix} I_2 & 0_{2 \times 2} \end{bmatrix}$
of the 4-state double-integrator drone. -/
def droneOutputC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional unfolding of `droneOutputC`. -/
lemma droneOutputC_def :
    droneOutputC = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := by rfl

/-- Entrywise evaluation of `droneOutputC`. -/
@[simp, grind =]
lemma droneOutputC_apply (i : Fin 2) (j : Fin 4) :
    droneOutputC i j = if i.val = j.val then 1 else 0 := by rfl

/-- Double-integrator drone `PolyhedralSystem` at discretization step $\Delta t = 0.1$ with
$\mathcal{W} = [-0.05, 0.05]^4$, $\mathcal{V} = [-0.05, 0.05]^2$,
$\mathcal{X}_0 = [-1, 1]^2 \times \{0\}^2$, $\mathcal{U} = [-20, 20]^2$, parameterized by a
constant box safety set $\mathcal{Z} = [\ell_z, u_z]$ (whereas the numerical experiment in the
paper uses a 3-stage time-varying safety set $\mathcal{Z}_t$). -/
noncomputable def droneSystem (zLo zHi : Fin 2 → ℝ) : PolyhedralSystem 4 2 2 2 8 8 4 4 4 where
  A := droneDiscreteA (1 / 10)
  B := droneDiscreteB (1 / 10)
  C := droneOutputC
  D := droneOutputC
  d := 0
  initMat := boxHMatrix 4
  initRhs := boxHRhs 4 (fun i ↦ if i.val < 2 then -1 else 0) (fun i ↦ if i.val < 2 then 1 else 0)
  procNoiseMat := boxHMatrix 4
  procNoiseRhs := boxHRhs 4 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
  measNoiseMat := boxHMatrix 2
  measNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
  inputMat := boxHMatrix 2
  inputRhs := boxHRhs 2 (fun _ ↦ -20) (fun _ ↦ 20)
  safetyMat := boxHMatrix 2
  safetyRhs := boxHRhs 2 zLo zHi

/-- Definitional unfolding of `droneSystem`. -/
lemma droneSystem_def (zLo zHi : Fin 2 → ℝ) :
    droneSystem zLo zHi =
      { A := droneDiscreteA (1 / 10)
        B := droneDiscreteB (1 / 10)
        C := droneOutputC
        D := droneOutputC
        d := 0
        initMat := boxHMatrix 4
        initRhs := boxHRhs 4 (fun i ↦ if i.val < 2 then -1 else 0)
          (fun i ↦ if i.val < 2 then 1 else 0)
        procNoiseMat := boxHMatrix 4
        procNoiseRhs := boxHRhs 4 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
        measNoiseMat := boxHMatrix 2
        measNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
        inputMat := boxHMatrix 2
        inputRhs := boxHRhs 2 (fun _ ↦ -20) (fun _ ↦ 20)
        safetyMat := boxHMatrix 2
        safetyRhs := boxHRhs 2 zLo zHi } :=
  by rfl

/-- The uncertainty polyhedra $\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ of `droneSystem` are all
nonempty (witnessed by $0$). -/
theorem droneSystem_uncertaintyNonempty (zLo zHi : Fin 2 → ℝ) :
    (droneSystem zLo zHi).UncertaintyNonempty := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [PolyhedralSystem.setX₀_def, droneSystem, mem_box_matrixPolyhedron_iff]
    intro j
    fin_cases j <;> norm_num
  · rw [PolyhedralSystem.setW_def, droneSystem, mem_box_matrixPolyhedron_iff]
    intro j
    norm_num
  · rw [PolyhedralSystem.setV_def, droneSystem, mem_box_matrixPolyhedron_iff]
    intro j
    norm_num

/-- Continuous-time state matrix $\begin{bmatrix} 0 & 1 \\ \omega^2 & 0 \end{bmatrix}$ of the
2-state planar linear inverted pendulum dynamics $\ddot{x}^{cm} = \omega^2 (x^{cm} + r^{foot} u)$.
-/
def lipmContA (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then ω ^ 2
    else 0

/-- Definitional unfolding of `lipmContA`. -/
lemma lipmContA_def (ω : ℝ) :
    lipmContA ω =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then ω ^ 2
        else 0 :=
  by rfl

/-- Entrywise evaluation of `lipmContA`. -/
@[simp, grind =]
lemma lipmContA_apply (ω : ℝ) (i j : Fin 2) :
    lipmContA ω i j =
      if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then ω ^ 2
      else 0 :=
  by rfl

/-- Continuous-time input matrix $\begin{bmatrix} 0 \\ \omega^2 r^{foot} \end{bmatrix}$ of the
2-state planar linear inverted pendulum dynamics. -/
def lipmContB (ω rFoot : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then ω ^ 2 * rFoot else 0

/-- Definitional unfolding of `lipmContB`. -/
lemma lipmContB_def (ω rFoot : ℝ) :
    lipmContB ω rFoot = Matrix.of fun i _ ↦ if i = 1 then ω ^ 2 * rFoot else 0 := by rfl

/-- Entrywise evaluation of `lipmContB`. -/
@[simp, grind =]
lemma lipmContB_apply (ω rFoot : ℝ) (i : Fin 2) (j : Fin 1) :
    lipmContB ω rFoot i j = if i = 1 then ω ^ 2 * rFoot else 0 := by rfl

/-- Exact zero-order-hold state transition matrix
$A(\Delta t) = \begin{bmatrix} \cosh(\omega \Delta t) & \frac{\sinh(\omega \Delta t)}{\omega} \\
\omega \sinh(\omega \Delta t) & \cosh(\omega \Delta t) \end{bmatrix}$ of the planar linear
inverted pendulum dynamics with $\omega > 0$. -/
noncomputable def lipmDiscreteA (ω dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.cosh (ω * dt)
    else if i = 0 ∧ j = 1 then Real.sinh (ω * dt) / ω
    else if i = 1 ∧ j = 0 then ω * Real.sinh (ω * dt)
    else Real.cosh (ω * dt)

/-- Definitional unfolding of `lipmDiscreteA`. -/
lemma lipmDiscreteA_def (ω dt : ℝ) :
    lipmDiscreteA ω dt =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Real.cosh (ω * dt)
        else if i = 0 ∧ j = 1 then Real.sinh (ω * dt) / ω
        else if i = 1 ∧ j = 0 then ω * Real.sinh (ω * dt)
        else Real.cosh (ω * dt) :=
  by rfl

/-- Entrywise evaluation of `lipmDiscreteA`. -/
@[simp, grind =]
lemma lipmDiscreteA_apply (ω dt : ℝ) (i j : Fin 2) :
    lipmDiscreteA ω dt i j =
      if i = 0 ∧ j = 0 then Real.cosh (ω * dt)
      else if i = 0 ∧ j = 1 then Real.sinh (ω * dt) / ω
      else if i = 1 ∧ j = 0 then ω * Real.sinh (ω * dt)
      else Real.cosh (ω * dt) :=
  by rfl

/-- Exact zero-order-hold input matrix
$B(\Delta t) = r^{foot} \begin{bmatrix} \cosh(\omega \Delta t) - 1 \\
\omega \sinh(\omega \Delta t) \end{bmatrix}$ for the planar linear inverted pendulum dynamics. -/
noncomputable def lipmDiscreteB (ω rFoot dt : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i = 0 then rFoot * (Real.cosh (ω * dt) - 1)
    else rFoot * ω * Real.sinh (ω * dt)

/-- Definitional unfolding of `lipmDiscreteB`. -/
lemma lipmDiscreteB_def (ω rFoot dt : ℝ) :
    lipmDiscreteB ω rFoot dt =
      Matrix.of fun i _ ↦
        if i = 0 then rFoot * (Real.cosh (ω * dt) - 1)
        else rFoot * ω * Real.sinh (ω * dt) :=
  by rfl

/-- Entrywise evaluation of `lipmDiscreteB`. -/
@[simp, grind =]
lemma lipmDiscreteB_apply (ω rFoot dt : ℝ) (i : Fin 2) (j : Fin 1) :
    lipmDiscreteB ω rFoot dt i j =
      if i = 0 then rFoot * (Real.cosh (ω * dt) - 1)
      else rFoot * ω * Real.sinh (ω * dt) :=
  by rfl

/-- **Exact zero-order-hold ODE verification for the planar linear inverted pendulum**: for any
$\omega \ne 0$, $r^{foot} \in \mathbb{R}$, initial state $x_0 \in \mathbb{R}^2$, and constant
input $u \in \mathbb{R}^1$, the trajectory $x(t) = A(\omega, t) x_0 + B(\omega, r^{foot}, t) u$
satisfies $x(0) = x_0$ and $\dot{x}(t) = A_c(\omega) x(t) + B_c(\omega, r^{foot}) u$ for every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_lipmZOH_solution {ω : ℝ} (hω : ω ≠ 0) (rFoot : ℝ) (x₀ : Fin 2 → ℝ)
    (u : Fin 1 → ℝ) (t : ℝ) :
    (lipmDiscreteA ω 0 *ᵥ x₀ + lipmDiscreteB ω rFoot 0 *ᵥ u = x₀) ∧
    ∀ i : Fin 2,
      HasDerivAt (fun s ↦ (lipmDiscreteA ω s *ᵥ x₀ + lipmDiscreteB ω rFoot s *ᵥ u) i)
        ((lipmContA ω *ᵥ (lipmDiscreteA ω t *ᵥ x₀ + lipmDiscreteB ω rFoot t *ᵥ u) +
          lipmContB ω rFoot *ᵥ u) i) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (ω * s)) (Real.sinh (ω * t) * ω) t :=
    (Real.hasDerivAt_cosh (ω * t)).comp t hmul
  have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (ω * s)) (Real.cosh (ω * t) * ω) t :=
    (Real.hasDerivAt_sinh (ω * t)).comp t hmul
  constructor
  · ext i
    fin_cases i <;>
      simp [lipmDiscreteA, lipmDiscreteB, mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · have hfun : (fun s ↦ (lipmDiscreteA ω s *ᵥ x₀ + lipmDiscreteB ω rFoot s *ᵥ u) 0) =
          fun s ↦ Real.cosh (ω * s) * x₀ 0 + (Real.sinh (ω * s) / ω) * x₀ 1 +
            (rFoot * (Real.cosh (ω * s) - 1)) * u 0 := by
        funext s
        simp [lipmDiscreteA, lipmDiscreteB, mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (lipmContA ω *ᵥ (lipmDiscreteA ω t *ᵥ x₀ + lipmDiscreteB ω rFoot t *ᵥ u) +
          lipmContB ω rFoot *ᵥ u) 0 =
          ω * Real.sinh (ω * t) * x₀ 0 + Real.cosh (ω * t) * x₀ 1 +
            rFoot * ω * Real.sinh (ω * t) * u 0 := by
        simp [lipmContA, lipmContB, lipmDiscreteA, lipmDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (lipmDiscreteA ω s *ᵥ x₀ + lipmDiscreteB ω rFoot s *ᵥ u) 0)
        ((lipmContA ω *ᵥ (lipmDiscreteA ω t *ᵥ x₀ + lipmDiscreteB ω rFoot t *ᵥ u) +
          lipmContB ω rFoot *ᵥ u) 0) t
      rw [hfun, hrhs]
      have hd := ((hcosh.mul_const (x₀ 0)).add ((hsinh.div_const ω).mul_const (x₀ 1))).add
        ((((hcosh.sub_const 1).const_mul rFoot)).mul_const (u 0))
      convert hd using 1
      field_simp [hω]
    · have hfun : (fun s ↦ (lipmDiscreteA ω s *ᵥ x₀ + lipmDiscreteB ω rFoot s *ᵥ u) 1) =
          fun s ↦ (ω * Real.sinh (ω * s)) * x₀ 0 + Real.cosh (ω * s) * x₀ 1 +
            (rFoot * ω * Real.sinh (ω * s)) * u 0 := by
        funext s
        simp [lipmDiscreteA, lipmDiscreteB, mulVec, dotProduct, Fin.sum_univ_two]
      have hrhs : (lipmContA ω *ᵥ (lipmDiscreteA ω t *ᵥ x₀ + lipmDiscreteB ω rFoot t *ᵥ u) +
          lipmContB ω rFoot *ᵥ u) 1 =
          ω ^ 2 * (Real.cosh (ω * t) * x₀ 0 + Real.sinh (ω * t) / ω * x₀ 1 +
            rFoot * (Real.cosh (ω * t) - 1) * u 0) + ω ^ 2 * rFoot * u 0 := by
        simp [lipmContA, lipmContB, lipmDiscreteA, lipmDiscreteB, mulVec, dotProduct,
          Fin.sum_univ_two]
      change HasDerivAt (fun s ↦ (lipmDiscreteA ω s *ᵥ x₀ + lipmDiscreteB ω rFoot s *ᵥ u) 1)
        ((lipmContA ω *ᵥ (lipmDiscreteA ω t *ᵥ x₀ + lipmDiscreteB ω rFoot t *ᵥ u) +
          lipmContB ω rFoot *ᵥ u) 1) t
      rw [hfun, hrhs]
      have hd := (((hsinh.const_mul ω).mul_const (x₀ 0)).add (hcosh.mul_const (x₀ 1))).add
        (((hsinh.const_mul (rFoot * ω)).mul_const (u 0)))
      have heq_fn :
          (fun s ↦ ω * Real.sinh (ω * s) * x₀ 0 + Real.cosh (ω * s) * x₀ 1 +
            rFoot * ω * Real.sinh (ω * s) * u 0) =
          fun s ↦ ω * Real.sinh (ω * s) * x₀ 0 + Real.cosh (ω * s) * x₀ 1 +
            (rFoot * ω) * Real.sinh (ω * s) * u 0 := rfl
      rw [heq_fn]
      convert hd using 1
      field_simp [hω]
      ring

/-- Planar linear inverted pendulum `PolyhedralSystem` with $\bar{z}^{cm} = 1$, $r^{foot} = 0.5$,
$g = 9.81$, $\Delta t = 0.1$, $\mathcal{W} = [-0.05, 0.05]^2$, $\mathcal{V} = [-0.01, 0.01]^2$,
$\mathcal{X}_0 = [-0.1, 0.1]^2$, $\mathcal{U} = [-1, 1]$,
$\mathcal{Z} = [-0.75, 0.75] \times [-5, 5]$, using `C = I₂` and `D = I₂` ($y_t = x_t + v_t$ when
$\sigma^m_t = 1$ and $z_t = x_t$, resolving the typographical swap "$y_t = x_t$ and
$z_t = x_t + v_t$" in the source text; see `README.md#formalization-notes`). -/
noncomputable def lipmSystem : PolyhedralSystem 2 1 2 2 4 4 4 2 4 where
  A := lipmDiscreteA (Real.sqrt (981 / 100)) (1 / 10)
  B := lipmDiscreteB (Real.sqrt (981 / 100)) (1 / 2) (1 / 10)
  C := 1
  D := 1
  d := 0
  initMat := boxHMatrix 2
  initRhs := boxHRhs 2 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
  procNoiseMat := boxHMatrix 2
  procNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
  measNoiseMat := boxHMatrix 2
  measNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 100)) (fun _ ↦ 1 / 100)
  inputMat := boxHMatrix 1
  inputRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
  safetyMat := boxHMatrix 2
  safetyRhs := boxHRhs 2 (fun i ↦ if i = 0 then -(3 / 4) else -5)
    (fun i ↦ if i = 0 then 3 / 4 else 5)

/-- Definitional unfolding of `lipmSystem`. -/
lemma lipmSystem_def :
    lipmSystem =
      { A := lipmDiscreteA (Real.sqrt (981 / 100)) (1 / 10)
        B := lipmDiscreteB (Real.sqrt (981 / 100)) (1 / 2) (1 / 10)
        C := 1
        D := 1
        d := 0
        initMat := boxHMatrix 2
        initRhs := boxHRhs 2 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
        procNoiseMat := boxHMatrix 2
        procNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 20)) (fun _ ↦ 1 / 20)
        measNoiseMat := boxHMatrix 2
        measNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 100)) (fun _ ↦ 1 / 100)
        inputMat := boxHMatrix 1
        inputRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
        safetyMat := boxHMatrix 2
        safetyRhs := boxHRhs 2 (fun i ↦ if i = 0 then -(3 / 4) else -5)
          (fun i ↦ if i = 0 then 3 / 4 else 5) } :=
  by rfl

/-- The uncertainty polyhedra $\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ of `lipmSystem` are all
nonempty (witnessed by $0$). -/
theorem lipmSystem_uncertaintyNonempty : lipmSystem.UncertaintyNonempty := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [PolyhedralSystem.setX₀_def, lipmSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num
  · rw [PolyhedralSystem.setW_def, lipmSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num
  · rw [PolyhedralSystem.setV_def, lipmSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num

end BenchmarkModels

/-! ### 2. Joint intended-domain non-vacuity witness for MILP equivalence -/

section NonVacuityWitness

/-- Concrete 2-state unstable system ($n_x = 2, n_u = 1, n_y = 1, n_z = 2$) with
$A = \begin{bmatrix} 2 & 0 \\ 1 & 1 \end{bmatrix}$, $B = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$,
$C = \begin{bmatrix} 1 & 0 \end{bmatrix}$, $D = I_2$, $d = 0$, and nonempty box sets
$\mathcal{X}_0 = [-1, 1]^2$, $\mathcal{W} = [-1/10, 1/10]^2$, $\mathcal{V} = [-1/10, 1/10]$,
$\mathcal{U} = [-2, 2]$, $\mathcal{Z} = [-6, 6]^2$. -/
noncomputable def unstableWitnessSystem : PolyhedralSystem 2 1 1 2 4 4 2 2 4 where
  A := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 then 1 else 0
  B := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  D := 1
  d := 0
  initMat := boxHMatrix 2
  initRhs := boxHRhs 2 (fun _ ↦ -1) (fun _ ↦ 1)
  procNoiseMat := boxHMatrix 2
  procNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
  measNoiseMat := boxHMatrix 1
  measNoiseRhs := boxHRhs 1 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
  inputMat := boxHMatrix 1
  inputRhs := boxHRhs 1 (fun _ ↦ -2) (fun _ ↦ 2)
  safetyMat := boxHMatrix 2
  safetyRhs := boxHRhs 2 (fun _ ↦ -6) (fun _ ↦ 6)

/-- Definitional unfolding of `unstableWitnessSystem`. -/
lemma unstableWitnessSystem_def :
    unstableWitnessSystem =
      { A := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 then 1 else 0
        B := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
        C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
        D := 1
        d := 0
        initMat := boxHMatrix 2
        initRhs := boxHRhs 2 (fun _ ↦ -1) (fun _ ↦ 1)
        procNoiseMat := boxHMatrix 2
        procNoiseRhs := boxHRhs 2 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
        measNoiseMat := boxHMatrix 1
        measNoiseRhs := boxHRhs 1 (fun _ ↦ -(1 / 10)) (fun _ ↦ 1 / 10)
        inputMat := boxHMatrix 1
        inputRhs := boxHRhs 1 (fun _ ↦ -2) (fun _ ↦ 2)
        safetyMat := boxHMatrix 2
        safetyRhs := boxHRhs 2 (fun _ ↦ -6) (fun _ ↦ 6) } :=
  by rfl

/-- `unstableWitnessSystem` has nonempty uncertainty polyhedra. -/
theorem unstableWitnessSystem_uncertaintyNonempty :
    unstableWitnessSystem.UncertaintyNonempty := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [PolyhedralSystem.setX₀_def, unstableWitnessSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num
  · rw [PolyhedralSystem.setW_def, unstableWitnessSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num
  · rw [PolyhedralSystem.setV_def, unstableWitnessSystem, mem_box_matrixPolyhedron_iff]
    intro j; norm_num

/-- **Joint intended-domain non-vacuity witness for MILP equivalence**:
on `unstableWitnessSystem` over horizon $T = 2$ with sparse budgets $N_m = 1, N_c = 1 < T$
and sparse schedules $\sigma^m = \sigma^c = (1, 0)$, the stabilizing nonzero feedback gain
$F_{(0, 0)} = F_{(1, 0)} = [-1]$ (with zero-order hold at $t = 1$) certifies both
`IsSafetySolution` and `IsMilpSolution` with $Q \ne 0$. -/
theorem exists_nontrivial_safety_and_milp_witness :
    let σ : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else 0
    let F : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ τ ↦ if τ = 0 then Matrix.of fun _ _ ↦ -1 else 0
    unstableWitnessSystem.UncertaintyNonempty ∧
    IsSafetySolution unstableWitnessSystem 2 1 1 σ σ 0 F ∧
    ∃ (Q : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) (r : Fin 2 × Fin 1 → ℝ)
      (Λ : Matrix (Fin 3 × Fin 4) (UncertaintyRowIdx 2 4 2 4) ℝ)
      (Γ : Matrix (Fin 2 × Fin 2) (UncertaintyRowIdx 2 4 2 4) ℝ),
      Q ≠ 0 ∧ IsMilpSolution unstableWitnessSystem 2 1 1 σ σ Q r Λ Γ := by
  intro σ F
  have hne := unstableWitnessSystem_uncertaintyNonempty
  have hσ : IsBinarySchedule σ := by
    intro t; fin_cases t <;> simp [σ]
  have hbud : SatisfiesBudget 1 1 σ σ := by
    rw [satisfiesBudget_iff]
    simp [σ]
  have hmeasF : MeasCompatibilityF σ F := by
    intro τ hτ0 t _
    fin_cases τ
    · simp [σ] at hτ0
    · simp [F]
  have hctrlF : CtrlCompatibilityF σ 0 F := by
    intro t ht0
    fin_cases t
    · simp [σ] at ht0
    · simp only [Nat.one_pos, ↓reduceIte]
      refine ⟨rfl, fun τ hτ ↦ ?_, by simp [F]⟩
      fin_cases τ
      · rfl
      · exact absurd hτ (lt_irrefl _)
  have hsol : IsSafetySolution unstableWitnessSystem 2 1 1 σ σ 0 F := by
    refine ⟨hσ, hσ, hbud, fun x₀ w v hx₀ hw hv ↦ ?_⟩
    rw [PolyhedralSystem.setX₀_def, unstableWitnessSystem, mem_box_matrixPolyhedron_iff] at hx₀
    have hw' : ∀ t j, -(1 / 10 : ℝ) ≤ w t j ∧ w t j ≤ 1 / 10 := fun t ↦
      (mem_box_matrixPolyhedron_iff _ _ _).mp (hw t)
    have hv' : ∀ t j, -(1 / 10 : ℝ) ≤ v t j ∧ v t j ≤ 1 / 10 := fun t ↦
      (mem_box_matrixPolyhedron_iff _ _ _).mp (hv t)
    have hproh := prohibited_trajectories_eq unstableWitnessSystem hσ hσ hmeasF hctrlF x₀ w v
    have hu0 : prohibitedInput unstableWitnessSystem 0 F x₀ w v 0 = fun _ ↦ -(x₀ 0 + v 0 0) := by
      ext i; fin_cases i
      rw [prohibitedInput_apply]
      simp [F, unstableWitnessSystem, mulVec, dotProduct, prohibitedState_zero]
    have hx1 : prohibitedState unstableWitnessSystem 0 F x₀ w v 1 =
        fun i ↦ if i = 0 then x₀ 0 - v 0 0 + w 0 0 else x₀ 0 + x₀ 1 + w 0 1 := by
      have h1 := prohibitedState_succ unstableWitnessSystem 0 F x₀ w v 0
      change prohibitedState unstableWitnessSystem 0 F x₀ w v 1 =
        unstableWitnessSystem.A *ᵥ prohibitedState unstableWitnessSystem 0 F x₀ w v 0 +
          unstableWitnessSystem.B *ᵥ prohibitedInput unstableWitnessSystem 0 F x₀ w v 0 + w 0 at h1
      rw [prohibitedState_zero, hu0] at h1
      ext i
      have hi := congrFun h1 i
      fin_cases i <;>
        simp [unstableWitnessSystem, mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith
    have hu1 : prohibitedInput unstableWitnessSystem 0 F x₀ w v 1 = fun _ ↦ -(x₀ 0 + v 0 0) := by
      ext i; fin_cases i
      rw [prohibitedInput_apply]
      simp [Fin.sum_univ_two, F, unstableWitnessSystem, mulVec, dotProduct, prohibitedState_zero]
    have hx2 : prohibitedState unstableWitnessSystem 0 F x₀ w v 2 =
        fun i ↦ if i = 0 then x₀ 0 - 3 * v 0 0 + 2 * w 0 0 + w 1 0
          else 2 * x₀ 0 + x₀ 1 - v 0 0 + w 0 0 + w 0 1 + w 1 1 := by
      have h2 := prohibitedState_succ unstableWitnessSystem 0 F x₀ w v 1
      change prohibitedState unstableWitnessSystem 0 F x₀ w v 2 =
        unstableWitnessSystem.A *ᵥ prohibitedState unstableWitnessSystem 0 F x₀ w v 1 +
          unstableWitnessSystem.B *ᵥ prohibitedInput unstableWitnessSystem 0 F x₀ w v 1 + w 1 at h2
      rw [hx1, hu1] at h2
      ext i
      have hi := congrFun h2 i
      fin_cases i <;>
        simp [unstableWitnessSystem, mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith
    have h0 := hx₀ 0
    have h1 := hx₀ 1
    have hw00 := hw' 0 0
    have hw01 := hw' 0 1
    have hw10 := hw' 1 0
    have hw11 := hw' 1 1
    have hv00 := hv' 0 0
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hproh.2.2]
      have hz_eq : prohibitedOutput unstableWitnessSystem 0 F x₀ w v t =
          prohibitedState unstableWitnessSystem 0 F x₀ w v t := by
        rw [prohibitedOutput_apply]
        simp [unstableWitnessSystem]
      rw [hz_eq]
      refine (mem_box_matrixPolyhedron_iff (d := 2) (fun _ ↦ -6) (fun _ ↦ 6) _).mpr fun j ↦ ?_
      fin_cases t
      · change -6 ≤ prohibitedState unstableWitnessSystem 0 F x₀ w v 0 j ∧
          prohibitedState unstableWitnessSystem 0 F x₀ w v 0 j ≤ 6
        rw [prohibitedState_zero]
        have hj := hx₀ j
        constructor <;> linarith
      · change -6 ≤ prohibitedState unstableWitnessSystem 0 F x₀ w v 1 j ∧
          prohibitedState unstableWitnessSystem 0 F x₀ w v 1 j ≤ 6
        rw [hx1]
        fin_cases j <;> simp <;> constructor <;> linarith
      · change -6 ≤ prohibitedState unstableWitnessSystem 0 F x₀ w v 2 j ∧
          prohibitedState unstableWitnessSystem 0 F x₀ w v 2 j ≤ 6
        rw [hx2]
        fin_cases j <;> simp <;> constructor <;> linarith
    · rw [hproh.2.1]
      refine (mem_box_matrixPolyhedron_iff (d := 1) (fun _ ↦ -2) (fun _ ↦ 2) _).mpr fun j ↦ ?_
      fin_cases j
      fin_cases t
      · change -2 ≤ prohibitedInput unstableWitnessSystem 0 F x₀ w v 0 0 ∧
          prohibitedInput unstableWitnessSystem 0 F x₀ w v 0 0 ≤ 2
        rw [hu0]; constructor <;> linarith
      · change -2 ≤ prohibitedInput unstableWitnessSystem 0 F x₀ w v 1 0 ∧
          prohibitedInput unstableWitnessSystem 0 F x₀ w v 1 0 ≤ 2
        rw [hu1]; constructor <;> linarith
  let Q := qParamGain 2 unstableWitnessSystem.A unstableWitnessSystem.B unstableWitnessSystem.C
    (assembleGainMatrix F)
  let r := qParamOffset 2 unstableWitnessSystem.A unstableWitnessSystem.B unstableWitnessSystem.C
    (assembleGainMatrix F) (stackVec (0 : Fin 2 → Fin 1 → ℝ))
  have hQtri : Q.IsBlockLowerTriangular :=
    isBlockLowerTriangular_qParamGain 2 unstableWitnessSystem.A unstableWitnessSystem.B
      unstableWitnessSystem.C (isBlockLowerTriangular_assembleGainMatrix F)
  have hproh_safe :
      ∀ (x₀ : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → Fin 1 → ℝ),
        x₀ ∈ unstableWitnessSystem.setX₀ → (∀ t, w t ∈ unstableWitnessSystem.setW) →
          (∀ t, v t ∈ unstableWitnessSystem.setV) →
          (∀ t : Fin 3, prohibitedOutput unstableWitnessSystem 0 F x₀ w v t ∈
              unstableWitnessSystem.setZ) ∧
          (∀ t : Fin 2, prohibitedInput unstableWitnessSystem 0 F x₀ w v t ∈
              unstableWitnessSystem.setU) := by
    intro x₀ w v hx₀ hw hv
    have hproh := prohibited_trajectories_eq unstableWitnessSystem hσ hσ hmeasF hctrlF x₀ w v
    have horig := hsol.2.2.2 x₀ w v hx₀ hw hv
    exact ⟨fun t ↦ hproh.2.2 ▸ horig.1 t, fun t ↦ hproh.2.1 ▸ horig.2 t⟩
  obtain ⟨Λ, hΛ⟩ := (safety_constraint_iff_exists_lambda unstableWitnessSystem hne 0 F).mp
    fun x₀ w v hx₀ hw hv ↦ (hproh_safe x₀ w v hx₀ hw hv).1
  obtain ⟨Γ, hΓ⟩ := (bounded_inputs_iff_exists_gamma unstableWitnessSystem hne 0 F).mp
    fun x₀ w v hx₀ hw hv ↦ (hproh_safe x₀ w v hx₀ hw hv).2
  have hmeasQ : MeasCompatibilityQ σ Q :=
    (measCompatibilityF_iff_measCompatibilityQ unstableWitnessSystem σ F).mp hmeasF
  have hctrlQ : CtrlCompatibilityQ σ Q r :=
    (ctrlCompatibilityF_iff_ctrlCompatibilityQ unstableWitnessSystem σ 0 F).mp hctrlF
  have hmilp : IsMilpSolution unstableWitnessSystem 2 1 1 σ σ Q r Λ Γ :=
    ⟨hσ, hσ, hbud, hQtri, hΛ, hΓ, hmeasQ, hctrlQ⟩
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hFtri := isBlockLowerTriangular_assembleGainMatrix F
    have hFinv := qParamInvGain_qParamGain 2 unstableWitnessSystem.A unstableWitnessSystem.B
      unstableWitnessSystem.C hFtri
    change qParamInvGain 2 unstableWitnessSystem.A unstableWitnessSystem.B
      unstableWitnessSystem.C Q = assembleGainMatrix F at hFinv
    rw [hQ0, qParamInvGain_def, Matrix.mul_zero] at hFinv
    have h00 := congrFun (congrFun hFinv (0, 0)) (0, 0)
    rw [assembleGainMatrix_apply] at h00
    simp [F] at h00
  exact ⟨hne, hsol, Q, r, Λ, Γ, hQne, hmilp⟩

end NonVacuityWitness

/-! ### 3. Compiling counterexamples for `README.md#formalization-notes` -/

section FormalizationNoteCounterexamples

/-- **Counterexample to unconditional H-polyhedron containment**: without assuming
$\mathcal{A} \ne \emptyset$, $\mathcal{A} = \{x \in \mathbb{R}^2 \mid x_0 \le 0,\; -x_0 \le -1\}
= \emptyset \subseteq \mathcal{B} = \{x \in \mathbb{R}^2 \mid x_1 \le 0\}$, yet no nonnegative
$\Lambda \in \mathbb{R}_+^{1 \times 2}$ satisfies $\Lambda H_{\mathcal{A}} = H_{\mathcal{B}}$ and
$\Lambda h_{\mathcal{A}} \le h_{\mathcal{B}}$. -/
theorem counterexample_hpoly_empty_inner :
    ∃ (H_A : Matrix (Fin 2) (Fin 2) ℝ) (h_A : Fin 2 → ℝ)
      (H_B : Matrix (Fin 1) (Fin 2) ℝ) (h_B : Fin 1 → ℝ),
      matrixPolyhedron H_A h_A = ∅ ∧
      matrixPolyhedron H_A h_A ⊆ matrixPolyhedron H_B h_B ∧
      ¬ ∃ Λ : Matrix (Fin 1) (Fin 2) ℝ,
          (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_A = H_B ∧ Λ *ᵥ h_A ≤ h_B := by
  let H_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let h_A : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  let H_B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let h_B : Fin 1 → ℝ := fun _ ↦ 0
  have hempty : matrixPolyhedron H_A h_A = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_matrixPolyhedron_iff]
    intro hx
    have h0 := hx 0
    have h1 := hx 1
    simp [H_A, h_A, mulVec, dotProduct] at h0 h1
    linarith
  refine ⟨H_A, h_A, H_B, h_B, hempty, by simp [hempty], ?_⟩
  rintro ⟨Λ, _, hΛH, _⟩
  have h01 := congrFun (congrFun hΛH 0) 1
  simp [H_A, H_B, Matrix.mul_apply] at h01

/-- **Counterexample to unconditional MILP equivalence when an uncertainty set is empty**:
when $\mathcal{X}_0 = \emptyset$ while $\mathcal{W}, \mathcal{V}, \mathcal{U}, \mathcal{Z}$ are
nonempty polyhedra, `SafetyProblemFeasible` holds vacuously at horizon $T = 1$, yet `MilpFeasible`
fails because no nonnegative $\Lambda$ satisfies the dual equality constraint. -/
theorem counterexample_safety_empty_uncertainty :
    ∃ (sys : PolyhedralSystem 2 1 1 1 2 2 2 2 1),
      sys.setX₀ = ∅ ∧
      sys.setW.Nonempty ∧ sys.setV.Nonempty ∧ sys.setU.Nonempty ∧ sys.setZ.Nonempty ∧
      SafetyProblemFeasible sys 1 1 1 ∧
      ¬ MilpFeasible sys 1 1 1 := by
  let sys : PolyhedralSystem 2 1 1 1 2 2 2 2 1 := {
    A := 1
    B := 0
    C := 0
    D := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    d := 0
    initMat := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    initRhs := fun i ↦ if i = 0 then 0 else -1
    procNoiseMat := boxHMatrix 1 |>.submatrix id (fun _ ↦ 0)
    procNoiseRhs := fun _ ↦ 1
    measNoiseMat := boxHMatrix 1
    measNoiseRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
    inputMat := boxHMatrix 1
    inputRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
    safetyMat := Matrix.of fun _ _ ↦ 1
    safetyRhs := fun _ ↦ 0
  }
  have hXempty : sys.setX₀ = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, PolyhedralSystem.setX₀_def,
      mem_matrixPolyhedron_iff]
    intro hx
    have h0 := hx 0
    have h1 := hx 1
    simp [sys, mulVec, dotProduct] at h0 h1
    linarith
  have hWne : sys.setW.Nonempty := ⟨0, fun i ↦ by fin_cases i <;> simp [sys]⟩
  have hVne : sys.setV.Nonempty := ⟨0, by
    rw [PolyhedralSystem.setV_def, mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hUne : sys.setU.Nonempty := ⟨0, by
    rw [PolyhedralSystem.setU_def, mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hZne : sys.setZ.Nonempty := ⟨0, fun i ↦ by fin_cases i; simp [sys]⟩
  have hfeas : SafetyProblemFeasible sys 1 1 1 := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, ?_,
      fun x₀ _ _ hx₀ _ _ ↦ ?_⟩
    · rw [satisfiesBudget_iff]
      norm_num
    · rw [hXempty] at hx₀
      exact False.elim hx₀
  have hnotMilp : ¬ MilpFeasible sys 1 1 1 := by
    rintro ⟨_, _, Q, _, Λ, _, _, _, _, _, hΛ, _, _, _⟩
    have hΛeq := (satisfiesSafetyDual_iff.mp hΛ).2.1
    have hEq := congrFun (congrFun hΛeq (0, 0)) (Sum.inr (Sum.inr 1))
    have hLHS : (Λ * uncertaintyMatrix sys 1) (0, 0) (Sum.inr (Sum.inr 1)) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [uncertaintyMatrix_def]
      rcases r with p | q
      · simp
      · rcases q with p | i
        · simp
        · fin_cases i <;> simp [sys]
    have hRHS :
        (blockDiagRepeat (κ := Fin 2) sys.safetyMat * PzAll sys Q) (0, 0) (Sum.inr (Sum.inr 1)) =
          1 := by
      have hS0 : inputToeplitzMatrix 1 sys.A sys.B = 0 := by
        ext ⟨t, i⟩ ⟨τ, j⟩
        rw [inputToeplitzMatrix_apply]
        simp [sys]
      have hPzx : Pzx0 sys Q = perfLiftMatrix 1 sys.D * statePropMatrix 1 sys.A := by
        rw [Pzx0_def, hS0]
        simp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, blockDiagRepeat_apply, PzAll_apply_x0, hPzx]
      simp [perfLiftMatrix_apply, statePropMatrix_apply, sys, Matrix.mul_apply,
        Fintype.sum_prod_type]
    linarith
  exact ⟨sys, hXempty, hWne, hVne, hUne, hZne, hfeas, hnotMilp⟩

/-- **Counterexample to unconditional downward horizon monotonicity when a disturbance set is
empty**: when $\mathcal{W} = \emptyset$ while $\mathcal{X}_0, \mathcal{V}, \mathcal{U},
\mathcal{Z}$ are nonempty and $0 \in \mathcal{X}_0$ has $D \cdot 0 + d \notin \mathcal{Z}$,
`SafetyProblemFeasible sys 1 1 1` holds vacuously (no $w : \mathrm{Fin}\,1 \to \mathcal{W}$
exists), whereas `SafetyProblemFeasible sys 0 1 1` fails (since `Fin 0 → ∅` is inhabited by
`Fin.elim0`). -/
theorem counterexample_horizon_monotonicity_empty_disturbance :
    ∃ (sys : PolyhedralSystem 1 1 1 1 2 2 2 2 2),
      sys.setW = ∅ ∧
      sys.setX₀.Nonempty ∧ sys.setV.Nonempty ∧ sys.setU.Nonempty ∧ sys.setZ.Nonempty ∧
      SafetyProblemFeasible sys 1 1 1 ∧
      ¬ SafetyProblemFeasible sys 0 1 1 := by
  let sys : PolyhedralSystem 1 1 1 1 2 2 2 2 2 := {
    A := 1, B := 1, C := 1, D := 1, d := 0
    initMat := boxHMatrix 1, initRhs := boxHRhs 1 (fun _ ↦ 0) (fun _ ↦ 0)
    procNoiseMat := boxHMatrix 1, procNoiseRhs := boxHRhs 1 (fun _ ↦ 1) (fun _ ↦ 0)
    measNoiseMat := boxHMatrix 1, measNoiseRhs := boxHRhs 1 (fun _ ↦ 0) (fun _ ↦ 0)
    inputMat := boxHMatrix 1, inputRhs := boxHRhs 1 (fun _ ↦ 0) (fun _ ↦ 0)
    safetyMat := boxHMatrix 1, safetyRhs := boxHRhs 1 (fun _ ↦ 1) (fun _ ↦ 2)
  }
  have hWempty : sys.setW = ∅ := by
    ext w
    rw [Set.mem_empty_iff_false, iff_false, PolyhedralSystem.setW_def]
    dsimp only [sys]
    rw [mem_box_matrixPolyhedron_iff]
    intro hw
    have h0 := hw 0
    linarith
  have hXne : sys.setX₀.Nonempty := ⟨0, by
    rw [PolyhedralSystem.setX₀_def]
    dsimp only [sys]
    rw [mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hVne : sys.setV.Nonempty := ⟨0, by
    rw [PolyhedralSystem.setV_def]
    dsimp only [sys]
    rw [mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hUne : sys.setU.Nonempty := ⟨0, by
    rw [PolyhedralSystem.setU_def]
    dsimp only [sys]
    rw [mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hZne : sys.setZ.Nonempty := ⟨fun _ ↦ 1, by
    rw [PolyhedralSystem.setZ_def]
    dsimp only [sys]
    rw [mem_box_matrixPolyhedron_iff]
    intro j; norm_num⟩
  have hfeas1 : SafetyProblemFeasible sys 1 1 1 := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, ?_,
      fun _ w _ _ hw _ ↦ ?_⟩
    · rw [satisfiesBudget_iff]; norm_num
    · have hw0 := hw 0
      rw [hWempty] at hw0
      exact False.elim hw0
  have hnot0 : ¬ SafetyProblemFeasible sys 0 1 1 := by
    rintro ⟨σ_m, σ_c, f, F, _, _, _, hsafe⟩
    have hx0 : (0 : Fin 1 → ℝ) ∈ sys.setX₀ := by
      rw [PolyhedralSystem.setX₀_def]
      dsimp only [sys]
      rw [mem_box_matrixPolyhedron_iff]
      intro j; norm_num
    have hz0 := (hsafe 0 Fin.elim0 Fin.elim0 hx0 (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t)).1 0
    rw [scheduledOutput_apply, scheduledState_zero, PolyhedralSystem.setZ_def] at hz0
    dsimp only [sys] at hz0
    rw [mem_box_matrixPolyhedron_iff] at hz0
    have h0 := hz0 0
    simp at h0
    norm_num at h0
  exact ⟨sys, hWempty, hXne, hVne, hUne, hZne, hfeas1, hnot0⟩

/-- **Counterexample to the literal printed boundary condition $F_{(t, t-1)} = 0$**:
on a 1-dimensional horizon-$2$ system with $\sigma^m = (1, 1)$, $\sigma^c = (1, 0)$,
$A = B = C = D = [1]$, $d = 0$, $x_0 = [1]$, $w = 0$, $v = 0$, $f_0 = f_1 = [1]$,
$F_{(0, 0)} = F_{(1, 0)} = [0]$, and $F_{(0, 1)} = F_{(1, 1)} = [1]$, **every** literal printed
hypothesis holds simultaneously — `MeasCompatibilityF`, $f_1 = f_0$,
$F_{(1, \tau)} = F_{(0, \tau)}$ for all $\tau \in \{0, 1\}$, and $F_{(1, 0)} = 0$ — yet the
zero-order-hold scheduled input gives $u_1 = u_0 = [1]$ while the full-observation prohibited
dynamics give $u_1 = [3] \ne [1]$. -/
theorem counterexample_boundary_index_typo :
    ∃ (sys : PolyhedralSystem 1 1 1 1 2 2 2 2 2)
      (σ_m σ_c : Fin 2 → ℝ) (f_bad : Fin 2 → Fin 1 → ℝ)
      (F_bad : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 1 → ℝ),
      IsBinarySchedule σ_m ∧ IsBinarySchedule σ_c ∧
      MeasCompatibilityF σ_m F_bad ∧
      (∀ t : Fin 2, σ_c t = 0 → 0 < t.val →
        let tPrev : Fin 2 := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
        f_bad t = f_bad tPrev ∧
        (∀ τ : Fin 2, τ ≤ t → F_bad t τ = F_bad tPrev τ) ∧
        F_bad t tPrev = 0) ∧
      scheduledInput sys σ_m σ_c f_bad F_bad x₀ 0 0 1 ≠
        prohibitedInput sys f_bad F_bad x₀ 0 0 1 := by
  let sys : PolyhedralSystem 1 1 1 1 2 2 2 2 2 := {
    A := 1, B := 1, C := 1, D := 1, d := 0
    initMat := boxHMatrix 1, initRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
    procNoiseMat := boxHMatrix 1, procNoiseRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
    measNoiseMat := boxHMatrix 1, measNoiseRhs := boxHRhs 1 (fun _ ↦ -1) (fun _ ↦ 1)
    inputMat := boxHMatrix 1, inputRhs := boxHRhs 1 (fun _ ↦ -10) (fun _ ↦ 10)
    safetyMat := boxHMatrix 1, safetyRhs := boxHRhs 1 (fun _ ↦ -10) (fun _ ↦ 10)
  }
  let σ_m : Fin 2 → ℝ := fun _ ↦ 1
  let σ_c : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else 0
  let f_bad : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let F_bad : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ τ ↦ if τ = 1 then 1 else 0
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨sys, σ_m, σ_c, f_bad, F_bad, x₀, fun _ ↦ Or.inr rfl,
    fun t ↦ by fin_cases t <;> simp [σ_c],
    fun τ hτ0 _ _ ↦ by simp [σ_m] at hτ0,
    fun t ht0 hpos ↦ ?_, ?_⟩
  · fin_cases t
    · exact absurd hpos (Nat.not_lt_zero _)
    · refine ⟨rfl, fun _ _ ↦ rfl, ?_⟩
      simp [F_bad]
  · intro heq
    have h0 := congrFun heq 0
    have hsched : scheduledInput sys σ_m σ_c f_bad F_bad x₀ 0 0 1 0 = 1 := by
      rw [scheduledInput_def]
      change (scheduledStep sys σ_m σ_c f_bad F_bad x₀ 0 0 2).2 (Fin.last 1) 0 = 1
      rw [scheduledStep_succ, scheduledStep_succ]
      simp only [Fin.snoc_last, Nat.one_lt_ofNat, ↓reduceDIte, Nat.one_pos]
      have hσ1 : σ_c ⟨1, by omega⟩ ≠ 1 := by simp [σ_c]
      have hσ0 : σ_c ⟨0, by omega⟩ = 1 := by simp [σ_c]
      have h0' : (⟨1 - 1, by omega⟩ : Fin 1) = Fin.last 0 := rfl
      simp only [hσ1, ↓reduceIte, h0', Fin.snoc_last, Nat.zero_lt_two, ↓reduceDIte, hσ0]
      simp [σ_m, f_bad, F_bad, sys, x₀]
    have hproh : prohibitedInput sys f_bad F_bad x₀ 0 0 1 0 = 3 := by
      have hu0 : prohibitedInput sys f_bad F_bad x₀ 0 0 0 = fun _ ↦ 1 := by
        ext i
        rw [prohibitedInput_apply]
        simp [f_bad, F_bad, sys, prohibitedState_zero, x₀]
      have hx1 : prohibitedState sys f_bad F_bad x₀ 0 0 1 = fun _ ↦ 2 := by
        have h1 := prohibitedState_succ sys f_bad F_bad x₀ 0 0 0
        change prohibitedState sys f_bad F_bad x₀ 0 0 1 =
          sys.A *ᵥ prohibitedState sys f_bad F_bad x₀ 0 0 0 +
            sys.B *ᵥ prohibitedInput sys f_bad F_bad x₀ 0 0 0 + 0 at h1
        rw [prohibitedState_zero, hu0] at h1
        ext i
        have hi := congrFun h1 i
        simp [sys, x₀] at hi ⊢
        linarith
      rw [prohibitedInput_apply]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h1c : Fin.castSucc (1 : Fin 2) = 1 := rfl
      simp only [f_bad, Fin.sum_univ_two, Fin.isValue, Fin.zero_le, ↓reduceIte, le_refl, F_bad,
        h01, sys, zero_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply, zero_add, add_zero, h1c]
      change 1 + (prohibitedState sys f_bad F_bad x₀ 0 0 1) 0 = 3
      rw [hx1]
      norm_num
    linarith

end FormalizationNoteCounterexamples

end Papers.arxiv_2109_10666
