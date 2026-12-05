module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# 2-D LTI Iterative Learning Control Lifting and Block-Toeplitz Rank Bounds (`arXiv:2101.04345v1`)

This module formalizes Section VIII-A of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`), covering:

1. **Two-dimensional LTI ILC systems and uniform relative degree**:
   `TwoDimSystem`, `twoDimState`, `twoDimOutput`,
   `HasUniformRelativeDegree`, `markovParam`,
   `TracksOverHorizon`, `IsTrackable2D`, and
   `IsRealizable2D`.
2. **Super-vector lifting and block lower-triangular Toeplitz reformulation**:
   `liftVec`, `unliftVec`, `liftVecLinearEquiv`,
   `liftOutputRef`, `liftInputSeq`,
   `liftedToeplitz`, and the exact trajectory identity
   `liftVec_twoDimOutput_eq_liftedToeplitz_mulVec`.
3. **Block-Toeplitz rank bounds**:
   `mul_rank_markovParam_zero_le_rank_liftedToeplitz`,
   `rank_liftedToeplitz_le_mul_min`, and
   `rank_liftedToeplitz_eq_iff`.

## Main declarations

- `TwoDimSystem`, `twoDimState`, `twoDimOutput`,
  `HasUniformRelativeDegree`, `markovParam`,
  `twoDimOutput_add_relDeg_eq_sum`.
- `TracksOverHorizon`, `IsTrackable2D`,
  `IsRealizable2D`.
- `liftVec`, `unliftVec`, `liftVecLinearEquiv`,
  `liftOutputRef`, `liftInputSeq`,
  `liftedToeplitz`,
  `liftVec_twoDimOutput_eq_liftedToeplitz_mulVec`.
- `mul_rank_markovParam_zero_le_rank_liftedToeplitz`,
  `rank_liftedToeplitz_le_mul_min`,
  `rank_liftedToeplitz_eq_iff` (``).

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`):
  - Section VIII (``, lines 1287–1337, `\eqref{eq42}`–`\eqref{eq45}`, ``):
    `TwoDimSystem`, `twoDimState`, `twoDimOutput`, `HasUniformRelativeDegree`, `markovParam`,
    `TracksOverHorizon`, `IsTrackable2D`, `IsRealizable2D`.
  - Section VIII-A (``, lines 1339–1410, `\eqref{eq46}`–`\eqref{eq47}`,
    ``): `liftVec`, `unliftVec`, `liftedToeplitz`,
    `liftVec_twoDimOutput_eq_liftedToeplitz_mulVec`, and block-Toeplitz rank bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

/-! ### Two-dimensional LTI ILC systems and uniform relative degree -/

section TwoDimDefs

/-- Discrete-time linear time-invariant system `(A, B, C)` with `n_s` states, `n_i` inputs, and
`n_o` outputs operating over a finite time horizon along the iteration axis. -/
@[ext]
structure TwoDimSystem (n_s n_i n_o : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n_s × n_s}`. -/
  A : Matrix (Fin n_s) (Fin n_s) ℝ
  /-- Input matrix `B ∈ ℝ^{n_s × n_i}`. -/
  B : Matrix (Fin n_s) (Fin n_i) ℝ
  /-- Output matrix `C ∈ ℝ^{n_o × n_s}`. -/
  C : Matrix (Fin n_o) (Fin n_s) ℝ

variable {n_s n_i n_o : ℕ}

/-- State trajectory `x(t + 1) = A x(t) + B u(t)` from initial state `x₀`. -/
def twoDimState (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) : Fin n_s → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u t

/-- Definitional unfolding of `twoDimState`. -/
theorem twoDimState_def (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) :
    twoDimState sys x₀ u t = Matrix.controlTrajectory sys.A sys.B x₀ u t := by rfl

/-- Initial state `twoDimState sys x₀ u 0 = x₀`. -/
@[simp, grind =]
theorem twoDimState_zero (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) :
    twoDimState sys x₀ u 0 = x₀ := by rfl

/-- One-step state update `twoDimState sys x₀ u (t + 1) = sys.A *ᵥ twoDimState sys x₀ u t +
sys.B *ᵥ u t`. -/
@[simp, grind =]
theorem twoDimState_succ (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) :
    twoDimState sys x₀ u (t + 1) = sys.A *ᵥ twoDimState sys x₀ u t + sys.B *ᵥ u t := by rfl

/-- Output trajectory `y(t) = C x(t)` for `TwoDimSystem`. -/
def twoDimOutput (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) : Fin n_o → ℝ :=
  sys.C *ᵥ twoDimState sys x₀ u t

/-- Definitional unfolding of `twoDimOutput`. -/
theorem twoDimOutput_def (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) :
    twoDimOutput sys x₀ u t = sys.C *ᵥ twoDimState sys x₀ u t := by rfl

/-- Evaluation formula for `twoDimOutput`. -/
@[simp, grind =]
theorem twoDimOutput_apply (sys : TwoDimSystem n_s n_i n_o) (x₀ : Fin n_s → ℝ)
    (u : ℕ → Fin n_i → ℝ) (t : ℕ) :
    twoDimOutput sys x₀ u t = sys.C *ᵥ twoDimState sys x₀ u t := by rfl

/-- Uniform channel relative degree `r ≥ 1`: every output channel `i` satisfies `C_i A^j B = 0`
for `0 ≤ j < r - 1` and `C_i A^{r-1} B ≠ 0`. -/
def HasUniformRelativeDegree (sys : TwoDimSystem n_s n_i n_o) (r : ℕ) : Prop :=
  1 ≤ r ∧
    (∀ (i : Fin n_o) (j : ℕ), j < r - 1 → (sys.C * sys.A ^ j * sys.B) i = 0) ∧
    (∀ i : Fin n_o, (sys.C * sys.A ^ (r - 1) * sys.B) i ≠ 0)

/-- Definitional unfolding of `HasUniformRelativeDegree`. -/
theorem hasUniformRelativeDegree_def (sys : TwoDimSystem n_s n_i n_o) (r : ℕ) :
    HasUniformRelativeDegree sys r =
      (1 ≤ r ∧
        (∀ (i : Fin n_o) (j : ℕ), j < r - 1 → (sys.C * sys.A ^ j * sys.B) i = 0) ∧
        (∀ i : Fin n_o, (sys.C * sys.A ^ (r - 1) * sys.B) i ≠ 0)) := by rfl

/-- Characterization of `HasUniformRelativeDegree`. -/
@[simp, grind =]
theorem hasUniformRelativeDegree_iff {sys : TwoDimSystem n_s n_i n_o} {r : ℕ} :
    HasUniformRelativeDegree sys r ↔
      1 ≤ r ∧
        (∀ (i : Fin n_o) (j : ℕ), j < r - 1 → (sys.C * sys.A ^ j * sys.B) i = 0) ∧
        (∀ i : Fin n_o, (sys.C * sys.A ^ (r - 1) * sys.B) i ≠ 0) := by rfl

/-- Markov parameter matrix `G_i = C A^{i + r - 1} B` for `i : ℕ`. -/
def markovParam (sys : TwoDimSystem n_s n_i n_o) (r i : ℕ) : Matrix (Fin n_o) (Fin n_i) ℝ :=
  sys.C * sys.A ^ (i + r - 1) * sys.B

/-- Definitional unfolding of `markovParam`. -/
theorem markovParam_def (sys : TwoDimSystem n_s n_i n_o) (r i : ℕ) :
    markovParam sys r i = sys.C * sys.A ^ (i + r - 1) * sys.B := by rfl

/-- Evaluation formula for `markovParam`. -/
@[simp, grind =]
theorem markovParam_apply (sys : TwoDimSystem n_s n_i n_o) (r i : ℕ) :
    markovParam sys r i = sys.C * sys.A ^ (i + r - 1) * sys.B := by rfl

/-- Leading Markov parameter `G_0 = C A^{r - 1} B`. -/
theorem markovParam_zero (sys : TwoDimSystem n_s n_i n_o) (r : ℕ) :
    markovParam sys r 0 = sys.C * sys.A ^ (r - 1) * sys.B := by
  simp

/-- Under uniform relative degree `r`, `y(t + r)` from zero initial state equals the causal
convolution sum `∑ k ∈ Finset.range (t + 1), markovParam sys r (t - k) *ᵥ u k`. -/
theorem twoDimOutput_add_relDeg_eq_sum {sys : TwoDimSystem n_s n_i n_o} {r : ℕ}
    (hr : HasUniformRelativeDegree sys r) (u : ℕ → Fin n_i → ℝ) (t : ℕ) :
    twoDimOutput sys 0 u (t + r) =
      ∑ k ∈ Finset.range (t + 1), markovParam sys r (t - k) *ᵥ u k := by
  have hr1 : 1 ≤ r := hr.1
  have hvan : ∀ j : ℕ, j < r - 1 → sys.C * sys.A ^ j * sys.B = 0 := fun j hj ↦ by
    ext i b
    exact congr_fun (hr.2.1 i j hj) b
  rw [twoDimOutput_apply, twoDimState_def, Matrix.controlTrajectory_eq_pow_add_sum, mulVec_zero,
    zero_add]
  have hmap : sys.C *ᵥ ∑ k ∈ Finset.range (t + r), (sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k =
      ∑ k ∈ Finset.range (t + r), (sys.C * sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k := by
    rw [← mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]
  rw [hmap]
  have hsplit : (∑ k ∈ Finset.range (t + r), (sys.C * sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k) =
      (∑ k ∈ Finset.range (t + 1), (sys.C * sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k) +
      (∑ k ∈ Finset.Ico (t + 1) (t + r),
        (sys.C * sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k) :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hzero : (∑ k ∈ Finset.Ico (t + 1) (t + r),
      (sys.C * sys.A ^ (t + r - 1 - k) * sys.B) *ᵥ u k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    rw [hvan (t + r - 1 - k) (by omega), zero_mulVec]
  rw [hsplit, hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < t + 1 := Finset.mem_range.mp hk
  simp only [markovParam_apply]
  rw [show t + r - 1 - k = t - k + r - 1 by omega]

/-- Iteration-axis tracking objective: `lim_{k → ∞} y_k(t) = y_d(t)` for every
`t = r, r + 1, ..., r + N - 1`. -/
def TracksOverHorizon (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (uSeq : ℕ → ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) : Prop :=
  ∀ t : Fin N, Tendsto (fun k : ℕ ↦ twoDimOutput sys 0 (uSeq k) (t.1 + r)) atTop
    (𝓝 (y_d (t.1 + r)))

/-- Definitional unfolding of `TracksOverHorizon`. -/
theorem tracksOverHorizon_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (uSeq : ℕ → ℕ → Fin n_i → ℝ) (y_d : ℕ → Fin n_o → ℝ) :
    TracksOverHorizon sys r N uSeq y_d =
      ∀ t : Fin N, Tendsto (fun k : ℕ ↦ twoDimOutput sys 0 (uSeq k) (t.1 + r)) atTop
        (𝓝 (y_d (t.1 + r))) := by rfl

/-- Characterization of `TracksOverHorizon`. -/
@[simp, grind =]
theorem tracksOverHorizon_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    {uSeq : ℕ → ℕ → Fin n_i → ℝ} {y_d : ℕ → Fin n_o → ℝ} :
    TracksOverHorizon sys r N uSeq y_d ↔
      ∀ t : Fin N, Tendsto (fun k : ℕ ↦ twoDimOutput sys 0 (uSeq k) (t.1 + r)) atTop
        (𝓝 (y_d (t.1 + r))) := by rfl

/-- A reference `y_d : ℕ → Fin n_o → ℝ` is *trackable* for `(sys, r, N)` if there exists an input
trajectory `u_d` producing `y_d(t)` for all `t ∈ {r, ..., r + N - 1}` from zero initial state. -/
def IsTrackable2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y_d : ℕ → Fin n_o → ℝ) : Prop :=
  ∃ u_d : ℕ → Fin n_i → ℝ, ∀ t : Fin N, twoDimOutput sys 0 u_d (t.1 + r) = y_d (t.1 + r)

/-- Definitional unfolding of `IsTrackable2D`. -/
theorem isTrackable2D_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y_d : ℕ → Fin n_o → ℝ) :
    IsTrackable2D sys r N y_d =
      ∃ u_d : ℕ → Fin n_i → ℝ,
        ∀ t : Fin N, twoDimOutput sys 0 u_d (t.1 + r) = y_d (t.1 + r) := by rfl

/-- Characterization of `IsTrackable2D`. -/
@[simp, grind =]
theorem isTrackable2D_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    {y_d : ℕ → Fin n_o → ℝ} :
    IsTrackable2D sys r N y_d ↔
      ∃ u_d : ℕ → Fin n_i → ℝ,
        ∀ t : Fin N, twoDimOutput sys 0 u_d (t.1 + r) = y_d (t.1 + r) := by rfl

/-- A reference `y_d : ℕ → Fin n_o → ℝ` is *realizable* for `(sys, r, N)` if there exists a unique
horizon input `u_d : Fin N → Fin n_i → ℝ` producing `y_d(t)` for all `t ∈ {r, ..., r + N - 1}`
from zero initial state. -/
def IsRealizable2D (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y_d : ℕ → Fin n_o → ℝ) : Prop :=
  ∃! u_d : Fin N → Fin n_i → ℝ,
    ∀ t : Fin N,
      twoDimOutput sys 0 (fun j ↦ if hj : j < N then u_d ⟨j, hj⟩ else 0) (t.1 + r) =
        y_d (t.1 + r)

/-- Definitional unfolding of `IsRealizable2D`. -/
theorem isRealizable2D_def (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (y_d : ℕ → Fin n_o → ℝ) :
    IsRealizable2D sys r N y_d =
      ∃! u_d : Fin N → Fin n_i → ℝ,
        ∀ t : Fin N,
          twoDimOutput sys 0 (fun j ↦ if hj : j < N then u_d ⟨j, hj⟩ else 0) (t.1 + r) =
            y_d (t.1 + r) := by rfl

/-- Characterization of `IsRealizable2D`. -/
@[simp, grind =]
theorem isRealizable2D_iff {sys : TwoDimSystem n_s n_i n_o} {r N : ℕ}
    {y_d : ℕ → Fin n_o → ℝ} :
    IsRealizable2D sys r N y_d ↔
      ∃! u_d : Fin N → Fin n_i → ℝ,
        ∀ t : Fin N,
          twoDimOutput sys 0 (fun j ↦ if hj : j < N then u_d ⟨j, hj⟩ else 0) (t.1 + r) =
            y_d (t.1 + r) := by rfl

end TwoDimDefs

/-! ### Super-vector lifting and block lower-triangular Toeplitz matrix -/

section SuperVectorLifting

/-- Lift a finite horizon trajectory `v : Fin N → Fin d → ℝ` into a super-vector
`Fin (N * d) → ℝ`. -/
def liftVec {N d : ℕ} (v : Fin N → Fin d → ℝ) : Fin (N * d) → ℝ :=
  fun idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `liftVec`. -/
theorem liftVec_def {N d : ℕ} (v : Fin N → Fin d → ℝ) :
    liftVec v = fun idx ↦ v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Pointwise evaluation of `liftVec`. -/
@[simp, grind =]
theorem liftVec_apply {N d : ℕ} (v : Fin N → Fin d → ℝ) (idx : Fin (N * d)) :
    liftVec v idx = v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Unlift a super-vector `V : Fin (N * d) → ℝ` into a horizon trajectory `Fin N → Fin d → ℝ`. -/
def unliftVec {N d : ℕ} (V : Fin (N * d) → ℝ) : Fin N → Fin d → ℝ :=
  fun t c ↦ V (finProdFinEquiv (t, c))

/-- Definitional unfolding of `unliftVec`. -/
theorem unliftVec_def {N d : ℕ} (V : Fin (N * d) → ℝ) :
    unliftVec V = fun t c ↦ V (finProdFinEquiv (t, c)) := by rfl

/-- Pointwise evaluation of `unliftVec`. -/
@[simp, grind =]
theorem unliftVec_apply {N d : ℕ} (V : Fin (N * d) → ℝ) (t : Fin N) (c : Fin d) :
    unliftVec V t c = V (finProdFinEquiv (t, c)) := by rfl

/-- Unlifting the zero super-vector yields zero. -/
@[simp]
theorem unliftVec_zero (N d : ℕ) : unliftVec (0 : Fin (N * d) → ℝ) = 0 := by rfl

/-- Lifting the zero horizon trajectory yields zero. -/
@[simp]
theorem liftVec_zero (N d : ℕ) : liftVec (0 : Fin N → Fin d → ℝ) = 0 := by rfl

/-- Left inverse `unliftVec (liftVec v) = v`. -/
@[simp]
theorem unliftVec_liftVec {N d : ℕ} (v : Fin N → Fin d → ℝ) :
    unliftVec (liftVec v) = v := by
  ext t c
  simp

/-- Right inverse `liftVec (unliftVec V) = V`. -/
@[simp]
theorem liftVec_unliftVec {N d : ℕ} (V : Fin (N * d) → ℝ) :
    liftVec (unliftVec V) = V := by
  ext idx
  simp only [liftVec_apply, unliftVec_apply, finProdFinEquiv.apply_symm_apply]

/-- Injectivity of `liftVec`. -/
theorem liftVec_inj {N d : ℕ} : Function.Injective (liftVec (N := N) (d := d)) := by
  intro v w hvw
  have := congrArg unliftVec hvw
  simpa using this

/-- Linear equivalence `(Fin N → Fin d → ℝ) ≃ₗ[ℝ] (Fin (N * d) → ℝ)` given by super-vector
lifting. -/
def liftVecLinearEquiv (N d : ℕ) : (Fin N → Fin d → ℝ) ≃ₗ[ℝ] (Fin (N * d) → ℝ) where
  toFun := liftVec
  invFun := unliftVec
  left_inv := unliftVec_liftVec
  right_inv := liftVec_unliftVec
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Forward evaluation of `liftVecLinearEquiv`. -/
@[simp]
theorem liftVecLinearEquiv_apply (N d : ℕ) (v : Fin N → Fin d → ℝ) :
    liftVecLinearEquiv N d v = liftVec v := by rfl

/-- Inverse evaluation of `liftVecLinearEquiv`. -/
@[simp]
theorem liftVecLinearEquiv_symm_apply (N d : ℕ) (V : Fin (N * d) → ℝ) :
    (liftVecLinearEquiv N d).symm V = unliftVec V := by rfl

/-- Lifted reference super-vector stacking `y_d(r), ..., y_d(N + r - 1)`. -/
def liftOutputRef {n_o : ℕ} (r N : ℕ) (y_d : ℕ → Fin n_o → ℝ) : Fin (N * n_o) → ℝ :=
  liftVec (fun t : Fin N ↦ y_d (t.1 + r))

/-- Definitional unfolding of `liftOutputRef`. -/
theorem liftOutputRef_def {n_o : ℕ} (r N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    liftOutputRef r N y_d = liftVec (fun t : Fin N ↦ y_d (t.1 + r)) := by rfl

/-- Lifted input super-vector stacking `u(0), ..., u(N - 1)`. -/
def liftInputSeq {n_i : ℕ} (N : ℕ) (u : ℕ → Fin n_i → ℝ) : Fin (N * n_i) → ℝ :=
  liftVec (fun t : Fin N ↦ u t.1)

/-- Definitional unfolding of `liftInputSeq`. -/
theorem liftInputSeq_def {n_i : ℕ} (N : ℕ) (u : ℕ → Fin n_i → ℝ) :
    liftInputSeq N u = liftVec (fun t : Fin N ↦ u t.1) := by rfl

/-- Block lower-triangular Toeplitz matrix with `(t, s)` block equal to `markovParam sys r (t - s)`
for `s ≤ t` and `0` for `t < s`. -/
def liftedToeplitz {n_s n_i n_o : ℕ} (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    Matrix (Fin (N * n_o)) (Fin (N * n_i)) ℝ :=
  Matrix.of fun row col ↦
    let t := (finProdFinEquiv.symm row).1
    let a := (finProdFinEquiv.symm row).2
    let s := (finProdFinEquiv.symm col).1
    let b := (finProdFinEquiv.symm col).2
    if s.1 ≤ t.1 then markovParam sys r (t.1 - s.1) a b else 0

/-- Definitional unfolding of `liftedToeplitz`. -/
theorem liftedToeplitz_def {n_s n_i n_o : ℕ} (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    liftedToeplitz sys r N = Matrix.of fun row col ↦
      let t := (finProdFinEquiv.symm row).1
      let a := (finProdFinEquiv.symm row).2
      let s := (finProdFinEquiv.symm col).1
      let b := (finProdFinEquiv.symm col).2
      if s.1 ≤ t.1 then markovParam sys r (t.1 - s.1) a b else 0 := by rfl

/-- Entrywise evaluation of `liftedToeplitz`. -/
@[simp, grind =]
theorem liftedToeplitz_apply {n_s n_i n_o : ℕ} (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ)
    (row : Fin (N * n_o)) (col : Fin (N * n_i)) :
    liftedToeplitz sys r N row col =
      if (finProdFinEquiv.symm col).1.1 ≤ (finProdFinEquiv.symm row).1.1 then
        markovParam sys r ((finProdFinEquiv.symm row).1.1 - (finProdFinEquiv.symm col).1.1)
          (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2
      else 0 := by rfl

/-- Block-by-block action of `liftedToeplitz sys r N` on a lifted vector `liftVec v`. -/
theorem unliftVec_liftedToeplitz_mulVec {n_s n_i n_o : ℕ} (sys : TwoDimSystem n_s n_i n_o)
    (r N : ℕ) (v : Fin N → Fin n_i → ℝ) (t : Fin N) :
    unliftVec (liftedToeplitz sys r N *ᵥ liftVec v) t =
      ∑ s ∈ Finset.univ.filter (· ≤ t), markovParam sys r (t.1 - s.1) *ᵥ v s := by
  ext a
  rw [unliftVec_apply, mulVec, dotProduct, Finset.sum_apply, ← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [liftedToeplitz_apply, liftVec_apply, Equiv.symm_apply_apply, Fin.le_def]
  split_ifs with hst
  · simp [mulVec, dotProduct]
  · simp

/-- Exact lifted input-output equivalence for a 2-D system with uniform relative degree `r`. -/
theorem liftVec_twoDimOutput_eq_liftedToeplitz_mulVec {n_s n_i n_o : ℕ}
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ} (hr : HasUniformRelativeDegree sys r)
    (N : ℕ) (u : ℕ → Fin n_i → ℝ) :
    liftVec (fun t : Fin N ↦ twoDimOutput sys 0 u (t.1 + r)) =
      liftedToeplitz sys r N *ᵥ liftInputSeq N u := by
  suffices h : unliftVec (liftVec (fun t : Fin N ↦ twoDimOutput sys 0 u (t.1 + r))) =
      unliftVec (liftedToeplitz sys r N *ᵥ liftInputSeq N u) by
    simpa only [liftVec_unliftVec] using congrArg liftVec h
  rw [unliftVec_liftVec, liftInputSeq_def]
  ext t a
  rw [unliftVec_liftedToeplitz_mulVec, twoDimOutput_add_relDeg_eq_sum hr u t.1]
  rw [Finset.sum_apply, Finset.sum_apply]
  let f : ℕ → ℝ := fun k ↦ (markovParam sys r (t.1 - k) *ᵥ u k) a
  have hsub : (∑ s ∈ Finset.univ.filter (· ≤ t), f s.1) =
      ∑ k ∈ Finset.range (t.1 + 1), f k := by
    refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2)
    · intro s₁ _ s₂ _ h12
      exact Fin.ext h12
    · intro k hk
      have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) t.isLt
      exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)⟩, rfl⟩
    · intro s _
      rfl
  exact hsub.symm

/-- 2-D trackability of `y_d` is equivalent to solvability of `liftedToeplitz sys r N *ᵥ U_d =
liftOutputRef r N y_d`. -/
theorem isTrackable2D_iff_exists_mulVec_liftedToeplitz {n_s n_i n_o : ℕ}
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ} (hr : HasUniformRelativeDegree sys r)
    (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    IsTrackable2D sys r N y_d ↔
      ∃ U_d : Fin (N * n_i) → ℝ, liftedToeplitz sys r N *ᵥ U_d = liftOutputRef r N y_d := by
  refine ⟨fun ⟨u_d, hu⟩ ↦ ⟨liftInputSeq N u_d, ?_⟩, fun ⟨U_d, hU⟩ ↦ ?_⟩
  · rw [← liftVec_twoDimOutput_eq_liftedToeplitz_mulVec hr N u_d, liftOutputRef_def]
    exact congrArg liftVec (funext hu)
  · let u_d : ℕ → Fin n_i → ℝ := fun k ↦ if hk : k < N then unliftVec U_d ⟨k, hk⟩ else 0
    refine ⟨u_d, fun t ↦ ?_⟩
    have hunlift : unliftVec (liftInputSeq N u_d) = unliftVec U_d := by
      ext s b
      simp [liftInputSeq_def, u_d]
    have hlift : liftInputSeq N u_d = U_d := by
      simpa only [liftVec_unliftVec] using congrArg liftVec hunlift
    have h1 : liftVec (fun s : Fin N ↦ twoDimOutput sys 0 u_d (s.1 + r)) =
        liftVec (fun s : Fin N ↦ y_d (s.1 + r)) := by
      rw [liftVec_twoDimOutput_eq_liftedToeplitz_mulVec hr N u_d, hlift, hU, liftOutputRef_def]
    exact congr_fun (liftVec_inj h1) t

/-- 2-D realizability of `y_d` is equivalent to unique solvability of
`liftedToeplitz sys r N *ᵥ U_d = liftOutputRef r N y_d`. -/
theorem isRealizable2D_iff_existsUnique_mulVec_liftedToeplitz {n_s n_i n_o : ℕ}
    {sys : TwoDimSystem n_s n_i n_o} {r : ℕ} (hr : HasUniformRelativeDegree sys r)
    (N : ℕ) (y_d : ℕ → Fin n_o → ℝ) :
    IsRealizable2D sys r N y_d ↔
      ∃! U_d : Fin (N * n_i) → ℝ, liftedToeplitz sys r N *ᵥ U_d = liftOutputRef r N y_d := by
  have heq : ∀ u_d : Fin N → Fin n_i → ℝ,
      (∀ t : Fin N,
        twoDimOutput sys 0 (fun j ↦ if hj : j < N then u_d ⟨j, hj⟩ else 0) (t.1 + r) =
          y_d (t.1 + r)) ↔
      liftedToeplitz sys r N *ᵥ liftVec u_d = liftOutputRef r N y_d := by
    intro u_d
    let uFull : ℕ → Fin n_i → ℝ := fun j ↦ if hj : j < N then u_d ⟨j, hj⟩ else 0
    have hlift : liftInputSeq N uFull = liftVec u_d := by
      rw [liftInputSeq_def]
      congr 1
      ext t b
      simp [uFull]
    have hmain : liftVec (fun t : Fin N ↦ twoDimOutput sys 0 uFull (t.1 + r)) =
        liftedToeplitz sys r N *ᵥ liftVec u_d := by
      rw [← hlift]
      exact liftVec_twoDimOutput_eq_liftedToeplitz_mulVec hr N uFull
    refine ⟨fun ht ↦ ?_, fun hmul t ↦ ?_⟩
    · rw [← hmain, liftOutputRef_def]
      exact congrArg liftVec (funext ht)
    · have h2 : liftVec (fun t : Fin N ↦ twoDimOutput sys 0 uFull (t.1 + r)) =
          liftVec (fun t : Fin N ↦ y_d (t.1 + r)) := by
        rw [hmain, hmul, liftOutputRef_def]
      exact congr_fun (liftVec_inj h2) t
  refine ⟨fun ⟨u_d, hu, huniq⟩ ↦ ⟨liftVec u_d, (heq u_d).1 hu, fun U hU ↦ ?_⟩,
    fun ⟨U_d, hU, huniq⟩ ↦ ⟨unliftVec U_d, (heq (unliftVec U_d)).2 (by simpa using hU),
      fun u hu ↦ ?_⟩⟩
  · have h1 := huniq (unliftVec U) ((heq (unliftVec U)).2 (by simpa using hU))
    simpa using congrArg liftVec h1
  · have h1 := huniq (liftVec u) ((heq u).1 hu)
    simpa using congrArg unliftVec h1

end SuperVectorLifting

/-! ### Block-Toeplitz rank inequalities -/

section LiftedToeplitzRank

/-- Row block time index `(finProdFinEquiv.symm row).1` for `Fin (N * n_o)`. -/
def rowTimeGroup (N n_o : ℕ) (row : Fin (N * n_o)) : Fin N :=
  (finProdFinEquiv.symm row).1

/-- Unapplied definitional unfolding of `rowTimeGroup`. -/
theorem rowTimeGroup_def (N n_o : ℕ) :
    rowTimeGroup N n_o = fun row ↦ (finProdFinEquiv.symm row).1 := by rfl

/-- Evaluation formula for `rowTimeGroup`. -/
@[simp, grind =]
theorem rowTimeGroup_apply (N n_o : ℕ) (row : Fin (N * n_o)) :
    rowTimeGroup N n_o row = (finProdFinEquiv.symm row).1 := by rfl

/-- Column block time index `(finProdFinEquiv.symm col).1` for `Fin (N * n_i)`. -/
def colTimeGroup (N n_i : ℕ) (col : Fin (N * n_i)) : Fin N :=
  (finProdFinEquiv.symm col).1

/-- Unapplied definitional unfolding of `colTimeGroup`. -/
theorem colTimeGroup_def (N n_i : ℕ) :
    colTimeGroup N n_i = fun col ↦ (finProdFinEquiv.symm col).1 := by rfl

/-- Evaluation formula for `colTimeGroup`. -/
@[simp, grind =]
theorem colTimeGroup_apply (N n_i : ℕ) (col : Fin (N * n_i)) :
    colTimeGroup N n_i col = (finProdFinEquiv.symm col).1 := by rfl

/-- `liftedToeplitz sys r N` is lower block-triangular with respect to the time-step groupings. -/
theorem isLowerBlockTriangularBy_liftedToeplitz {n_s n_i n_o : ℕ}
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    (liftedToeplitz sys r N).IsLowerBlockTriangularBy
      (rowTimeGroup N n_o) (colTimeGroup N n_i) := by
  intro row col hlt
  rw [liftedToeplitz_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)

/-- Every diagonal fiber block of `liftedToeplitz sys r N` has rank equal to
`(markovParam sys r 0).rank`. -/
theorem diagFiberBlock_liftedToeplitz_rank {n_s n_i n_o : ℕ}
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) (t : Fin N) :
    ((liftedToeplitz sys r N).diagFiberBlock (rowTimeGroup N n_o) (colTimeGroup N n_i) t).rank =
      (markovParam sys r 0).rank := by
  let er : {row : Fin (N * n_o) // rowTimeGroup N n_o row = t} ≃ Fin n_o :=
    { toFun := fun row ↦ (finProdFinEquiv.symm row.1).2
      invFun := fun a ↦ ⟨finProdFinEquiv (t, a), by simp⟩
      left_inv := fun ⟨row, hrow⟩ ↦ Subtype.ext <| finProdFinEquiv.symm.injective <|
        Prod.ext (by simpa using hrow.symm) (by simp)
      right_inv := fun a ↦ by simp }
  let ec : {col : Fin (N * n_i) // colTimeGroup N n_i col = t} ≃ Fin n_i :=
    { toFun := fun col ↦ (finProdFinEquiv.symm col.1).2
      invFun := fun b ↦ ⟨finProdFinEquiv (t, b), by simp⟩
      left_inv := fun ⟨col, hcol⟩ ↦ Subtype.ext <| finProdFinEquiv.symm.injective <|
        Prod.ext (by simpa using hcol.symm) (by simp)
      right_inv := fun b ↦ by simp }
  have hsub : ((liftedToeplitz sys r N).diagFiberBlock
      (rowTimeGroup N n_o) (colTimeGroup N n_i) t).reindex er ec = markovParam sys r 0 := by
    ext a b
    simp [er, ec]
  rw [← hsub, rank_reindex]

/-- Lower rank bound `N * (markovParam sys r 0).rank ≤ (liftedToeplitz sys r N).rank`. -/
theorem mul_rank_markovParam_zero_le_rank_liftedToeplitz {n_s n_i n_o : ℕ}
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    N * (markovParam sys r 0).rank ≤ (liftedToeplitz sys r N).rank := by
  have hsum := (isLowerBlockTriangularBy_liftedToeplitz sys r N).sum_rank_diagFiberBlock_le
  simp_rw [diagFiberBlock_liftedToeplitz_rank, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

/-- Upper rank bound `(liftedToeplitz sys r N).rank ≤ N * min n_o n_i`. -/
theorem rank_liftedToeplitz_le_mul_min {n_s n_i n_o : ℕ}
    (sys : TwoDimSystem n_s n_i n_o) (r N : ℕ) :
    (liftedToeplitz sys r N).rank ≤ N * min n_o n_i := by
  rcases le_total n_o n_i with hle | hle
  · rw [min_eq_left hle]
    simpa using rank_le_card_height (liftedToeplitz sys r N)
  · rw [min_eq_right hle]
    simpa using rank_le_card_width (liftedToeplitz sys r N)

/-- For `N ≥ 1`, `(liftedToeplitz sys r N).rank = N * min n_o n_i` if and only if
`(markovParam sys r 0).rank = min n_o n_i`. -/
theorem rank_liftedToeplitz_eq_iff {n_s n_i n_o : ℕ}
    (sys : TwoDimSystem n_s n_i n_o) {r N : ℕ} (hN : 0 < N) :
    (liftedToeplitz sys r N).rank = N * min n_o n_i ↔
      (markovParam sys r 0).rank = min n_o n_i := by
  refine ⟨fun hrank ↦ ?_, fun h0 ↦ ?_⟩
  · rcases le_total n_o n_i with hle | hle
    · rw [min_eq_left hle] at hrank ⊢
      have hfull : (liftedToeplitz sys r N).rank = Fintype.card (Fin (N * n_o)) := by
        simpa using hrank
      have hsurj := mulVec_surjective_iff_rank_eq_card.2 hfull
      have hsurj0 : (markovParam sys r 0).rank = n_o ↔
          Function.Surjective (markovParam sys r 0).mulVec := by
        simpa using (mulVec_surjective_iff_rank_eq_card (M := markovParam sys r 0)).symm
      rw [hsurj0]
      intro y
      let t₀ : Fin N := ⟨0, hN⟩
      obtain ⟨V, hV⟩ := hsurj (liftVec fun t : Fin N ↦ if t = t₀ then y else 0)
      refine ⟨unliftVec V t₀, ?_⟩
      have hy₀ : (if t₀ = t₀ then y else 0) = y := by simp
      have ht₀ : unliftVec (liftedToeplitz sys r N *ᵥ liftVec (unliftVec V)) t₀ = y := by
        rw [liftVec_unliftVec, hV, unliftVec_liftVec, hy₀]
      rw [unliftVec_liftedToeplitz_mulVec] at ht₀
      have hfilt : Finset.univ.filter (· ≤ t₀) = {t₀} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff, t₀]
        omega
      rw [hfilt, Finset.sum_singleton] at ht₀
      simpa [t₀, Nat.sub_self] using ht₀
    · rw [min_eq_right hle] at hrank ⊢
      have hfull : (liftedToeplitz sys r N).rank = Fintype.card (Fin (N * n_i)) := by
        simpa using hrank
      have hinj := (rank_eq_card_iff_mulVec_injective (liftedToeplitz sys r N)).1 hfull
      have hinj0 : (markovParam sys r 0).rank = n_i ↔
          Function.Injective (markovParam sys r 0).mulVec := by
        simpa using rank_eq_card_iff_mulVec_injective (markovParam sys r 0)
      rw [hinj0]
      intro x₁ x₂ h12
      suffices hx0 : x₁ - x₂ = 0 from sub_eq_zero.mp hx0
      set x : Fin n_i → ℝ := x₁ - x₂
      have hx : markovParam sys r 0 *ᵥ x = 0 := by
        rw [mulVec_sub, h12, sub_self]
      let tLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      let v : Fin N → Fin n_i → ℝ := fun t ↦ if t = tLast then x else 0
      have hmul : liftedToeplitz sys r N *ᵥ liftVec v = 0 := by
        suffices h : unliftVec (liftedToeplitz sys r N *ᵥ liftVec v) = 0 by
          simpa using congrArg liftVec h
        ext t b
        rw [unliftVec_liftedToeplitz_mulVec, Pi.zero_apply, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hst : s ≤ t := (Finset.mem_filter.mp hs).2
        by_cases hsLast : s = tLast
        · subst hsLast
          have htLast : t = tLast := Fin.ext (le_antisymm (Nat.le_pred_of_lt t.isLt) hst)
          subst htLast
          simpa [v] using congr_fun hx b
        · simp [v, hsLast]
      have hv0 : v = 0 := by
        simpa using congrArg unliftVec (hinj (hmul.trans (mulVec_zero _).symm))
      simpa [v] using congr_fun hv0 tLast
  · refine le_antisymm (rank_liftedToeplitz_le_mul_min sys r N) ?_
    rw [← h0]
    exact mul_rank_markovParam_zero_le_rank_liftedToeplitz sys r N

end LiftedToeplitzRank

end Papers.arxiv_2101_04345
