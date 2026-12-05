module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Xiang, "Necessary and Sufficient
   Conditions for Stability of Discrete-Time Switched Linear Systems with Ranged Dwell Time",
   arXiv:2105.14113 (v1), https://arxiv.org/abs/2105.14113. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete-Time Switched Linear Systems with Ranged Dwell Time

Core definitions and matrix/trajectory preliminaries for discrete-time switched linear systems
with ranged dwell time, following Weiming Xiang (`arXiv:2105.14113v1`).

## Main declarations

- `stepVec`, `switchedTrajectory`: discrete-time state evolution $x(k+1) = A_{\sigma(k)} x(k)$ on
  $\mathbb{R}^{n_x}$ equipped with the Euclidean norm.
- `IsRangedDwellSignal`, `rangedDwellSet`: switching signals
  $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$ whose successive switching instants satisfy
  $k_{n+1} - k_n \in [\tau_{\min}, \tau_{\max}]$.
- `IsGUASUnder`, `IsUniformlyGUAS`: global uniform asymptotic stability (GUAS) formulated with
  canonical `ODE.IsClassKL` comparison functions from `PaperLib.Analysis.ODE.ControlBarrier`.
- `exists_quad_upper_bound`, `exists_quad_lower_bound_of_posDef`,
  `exists_contraction_factor_of_posDef`: Rayleigh quotient bounds and uniform Lyapunov
  contraction factors for positive definite matrices.

## Source correspondence

- System (1) and ranged dwell-time class $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$:
  `main.tex` lines 127–135 (`eq:system`).
- Class $\mathcal{K}$ and $\mathcal{KL}$ functions: `main.tex` lines 124–125.
- Definition 1 (GUAS): `main.tex` lines 137–142.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14113

open Matrix Filter Topology

section VectorAndMatrix

variable {nx : ℕ}

/-- Single-step linear state update $x \mapsto M x$ on Euclidean space $\mathbb{R}^{n_x}$. -/
def stepVec (M : Matrix (Fin nx) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

theorem stepVec_def (M : Matrix (Fin nx) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    stepVec M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
  unfold stepVec
  rfl

@[simp]
theorem stepVec_ofLp (M : Matrix (Fin nx) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    (stepVec M x).ofLp = M *ᵥ x.ofLp := by
  unfold stepVec
  rfl

@[simp]
theorem stepVec_one (x : EuclideanSpace ℝ (Fin nx)) :
    stepVec (1 : Matrix (Fin nx) (Fin nx) ℝ) x = x := by
  ext i
  simp [stepVec]

@[simp]
theorem stepVec_zero (M : Matrix (Fin nx) (Fin nx) ℝ) :
    stepVec M 0 = 0 := by
  ext i
  simp [stepVec]

theorem stepVec_smul (M : Matrix (Fin nx) (Fin nx) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    stepVec M (c • x) = c • stepVec M x := by
  ext i
  simp [stepVec, Matrix.mulVec_smul]

theorem stepVec_mul (M₁ M₂ : Matrix (Fin nx) (Fin nx) ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    stepVec (M₁ * M₂) x = stepVec M₁ (stepVec M₂ x) := by
  ext i
  simp [stepVec, Matrix.mulVec_mulVec]

theorem stepVec_pow (M : Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin nx)) :
    stepVec (M ^ k) x = (stepVec M)^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', stepVec_mul, Function.iterate_succ_apply', ih]

/-- Squared Euclidean norm expressed as the standard dot product $x^\top x$. -/
theorem norm_sq_eq_dotProduct (x : EuclideanSpace ℝ (Fin nx)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Quadratic form identity $(M x)^\top P (M x) = x^\top (M^\top P M) x$. -/
theorem dotProduct_stepVec_mulVec (M P : Matrix (Fin nx) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) :
    (stepVec M x).ofLp ⬝ᵥ (P *ᵥ (stepVec M x).ofLp) =
      x.ofLp ⬝ᵥ ((Mᵀ * P * M) *ᵥ x.ofLp) := by
  simp only [stepVec_ofLp, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

/-- Quadratic form of a difference of matrices:
$x^\top (Q - R) x = x^\top Q x - x^\top R x$. -/
private lemma dotProduct_sub_mulVec (Q R : Matrix (Fin nx) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) :
    x.ofLp ⬝ᵥ ((Q - R) *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) := by
  simp [Matrix.sub_mulVec, dotProduct_sub]

/-- Every real matrix $M$ satisfies an upper quadratic bound $x^\top M x \le C \|x\|^2$
with $C > 0$. -/
theorem exists_quad_upper_bound (M : Matrix (Fin nx) (Fin nx) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin nx), x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ C * ‖x‖ ^ 2 := by
  let L : EuclideanSpace ℝ (Fin nx) →ₗ[ℝ] EuclideanSpace ℝ (Fin nx) :=
    { toFun := stepVec M
      map_add' := fun x y ↦ by ext i; simp [stepVec, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [stepVec, Matrix.mulVec_smul] }
  let T : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nx) :=
    LinearMap.toContinuousLinearMap L
  refine ⟨‖T‖ + 1, by positivity, fun x ↦ ?_⟩
  have hinner : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = @inner ℝ _ _ (T x) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [T, L, stepVec]
  calc
    x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = @inner ℝ _ _ (T x) x := hinner
    _ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm (T x) x
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by
      gcongr
      exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring
    _ ≤ (‖T‖ + 1) * ‖x‖ ^ 2 := by
      gcongr
      linarith

/-- Every real symmetric positive definite matrix $P \succ 0$ satisfies a lower quadratic bound
$c \|x\|^2 \le x^\top P x$ with $c > 0$. -/
theorem exists_quad_lower_bound_of_posDef {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin nx), c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  by_cases hnx : nx = 0
  · subst hnx
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp
  · have : Nonempty (Fin nx) := ⟨⟨0, Nat.pos_of_ne_zero hnx⟩⟩
    let q : EuclideanSpace ℝ (Fin nx) → ℝ := fun x ↦ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)
    have hq_cont : Continuous q := by
      dsimp [q, dotProduct, mulVec]
      fun_prop
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin nx)) 1) :=
      isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin nx)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
    have hx₀_ne : x₀.ofLp ≠ 0 := by
      intro h0
      have hx0 : x₀ = 0 := by
        ext i
        exact congrFun h0 i
      rw [hx0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    have hc0 : 0 < q x₀ := by
      simpa [q] using hP.dotProduct_mulVec_pos hx₀_ne
    refine ⟨q x₀, hc0, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [q]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace ℝ (Fin nx) := ‖x‖⁻¹ • x
      have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin nx)) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : q x₀ ≤ q y := hx₀_min hy_mem
      have hqy : q y = (‖x‖ ^ 2)⁻¹ * q x := by
        dsimp [q, y]
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq]
        ring
      rw [hqy, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hmin
      simpa [q] using hmin

/-- Strict matrix inequality $M^\top P M - Q \prec 0$ with $P \succ 0$ yields a uniform
contraction factor $\rho \in (0, 1)$ such that $(M x)^\top P (M x) \le \rho \, x^\top Q x$. -/
theorem exists_contraction_factor_of_posDef {P Q M : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosDef) (hdec : (Q - Mᵀ * P * M).PosDef) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin nx),
        (stepVec M x).ofLp ⬝ᵥ (P *ᵥ (stepVec M x).ofLp) ≤ ρ * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
  obtain ⟨c, hc0, hc⟩ := exists_quad_lower_bound_of_posDef hdec
  obtain ⟨C, hC0, hC⟩ := exists_quad_upper_bound Q
  let ρ : ℝ := max (1 / 2) (1 - c / (C + 1))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt_one : ρ < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < c / (C + 1) := div_pos hc0 (by linarith)
    linarith
  refine ⟨ρ, hρ_pos, hρ_lt_one, fun x ↦ ?_⟩
  have hQ_eq : Q = (Q - Mᵀ * P * M) + Mᵀ * P * M := by abel
  have hQ_nonneg : 0 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    have hQ_pd : Q.PosDef := by
      rw [hQ_eq]
      exact hdec.add_posSemidef (hP.posSemidef.conjTranspose_mul_mul_same M)
    exact hQ_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hdiff := hc x
  rw [dotProduct_sub_mulVec, ← dotProduct_stepVec_mulVec] at hdiff
  have hquad_le : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ (C + 1) * ‖x‖ ^ 2 := by
    have := hC x
    have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    linarith
  have hc_bound : (c / (C + 1)) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) ≤ c * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc
      c * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) ≤ c * ((C + 1) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_le hc0.le
      _ = c * ‖x‖ ^ 2 * (C + 1) := by ring
  calc
    (stepVec M x).ofLp ⬝ᵥ (P *ᵥ (stepVec M x).ofLp)
        ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - c * ‖x‖ ^ 2 := by linarith
    _ ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - (c / (C + 1)) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by linarith
    _ = (1 - c / (C + 1)) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by ring
    _ ≤ ρ * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_nonneg

end VectorAndMatrix

section SwitchedSystem

variable {nx N : ℕ}

/-- Trajectory of the discrete-time switched linear system $x(k+1) = A_{\sigma(k)} x(k)$
from initial state $x_0$ under switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$. -/
def switchedTrajectory (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ) : EuclideanSpace ℝ (Fin nx) :=
  Nat.rec x₀ (fun j acc ↦ stepVec (A (σ j)) acc) k

@[simp]
theorem switchedTrajectory_zero (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N)
    (x₀ : EuclideanSpace ℝ (Fin nx)) :
    switchedTrajectory A σ x₀ 0 = x₀ := by
  unfold switchedTrajectory
  rfl

@[simp]
theorem switchedTrajectory_succ (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    switchedTrajectory A σ x₀ (k + 1) =
      stepVec (A (σ k)) (switchedTrajectory A σ x₀ k) := by
  unfold switchedTrajectory
  rfl

/-- Time-shift property of switched linear trajectories. -/
theorem switchedTrajectory_add (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (a b : ℕ) :
    switchedTrajectory A σ x₀ (a + b) =
      switchedTrajectory A (fun t ↦ σ (a + t)) (switchedTrajectory A σ x₀ a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, switchedTrajectory_succ, switchedTrajectory_succ, ih]

/-- On an interval $[a, a + \tau)$ where $\sigma$ stays constantly in mode $i$,
the state evolves by $x(a + \tau) = A_i^\tau x(a)$. -/
theorem switchedTrajectory_const_interval (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (σ : ℕ → Fin N) (x₀ : EuclideanSpace ℝ (Fin nx)) (a τ : ℕ) (i : Fin N)
    (hconst : ∀ t : ℕ, t < τ → σ (a + t) = i) :
    switchedTrajectory A σ x₀ (a + τ) =
      stepVec ((A i) ^ τ) (switchedTrajectory A σ x₀ a) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    have hprev : switchedTrajectory A σ x₀ (a + τ) =
        stepVec ((A i) ^ τ) (switchedTrajectory A σ x₀ a) :=
      ih (fun t ht ↦ hconst t (Nat.lt_succ_of_lt ht))
    rw [← Nat.add_assoc, switchedTrajectory_succ, hconst τ (Nat.lt_succ_self τ), hprev,
      pow_succ', stepVec_mul]

/-- A switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,N$ belongs to the ranged
dwell-time policy set $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ if there exist switching instants
$0 = k_0 < k_1 < k_2 < \cdots$ and modes $m_n \in \mathrm{Fin}\,N$ with $m_n \neq m_{n+1}$
such that $\tau_{\min} \le k_{n+1} - k_n \le \tau_{\max}$ and $\sigma(t) = m_n$ on
$[k_n, k_{n+1})$. -/
def IsRangedDwellSignal (N τ_min τ_max : ℕ) (σ : ℕ → Fin N) : Prop :=
  1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
    ∃ (k : ℕ → ℕ) (m : ℕ → Fin N),
      k 0 = 0 ∧
      (∀ n : ℕ, τ_min ≤ k (n + 1) - k n ∧ k (n + 1) - k n ≤ τ_max) ∧
      (∀ n : ℕ, m n ≠ m (n + 1)) ∧
      (∀ n t : ℕ, k n ≤ t → t < k (n + 1) → σ t = m n)

@[simp]
theorem isRangedDwellSignal_iff {N τ_min τ_max : ℕ} {σ : ℕ → Fin N} :
    IsRangedDwellSignal N τ_min τ_max σ ↔
      1 ≤ τ_min ∧ τ_min ≤ τ_max ∧
        ∃ (k : ℕ → ℕ) (m : ℕ → Fin N),
          k 0 = 0 ∧
          (∀ n : ℕ, τ_min ≤ k (n + 1) - k n ∧ k (n + 1) - k n ≤ τ_max) ∧
          (∀ n : ℕ, m n ≠ m (n + 1)) ∧
          (∀ n t : ℕ, k n ≤ t → t < k (n + 1) → σ t = m n) := by
  unfold IsRangedDwellSignal
  rfl

/-- The set $\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ of all switching signals with ranged
dwell time $[\tau_{\min}, \tau_{\max}]$. -/
def rangedDwellSet (N τ_min τ_max : ℕ) : Set (ℕ → Fin N) :=
  {σ | IsRangedDwellSignal N τ_min τ_max σ}

@[simp]
theorem mem_rangedDwellSet_iff {N τ_min τ_max : ℕ} {σ : ℕ → Fin N} :
    σ ∈ rangedDwellSet N τ_min τ_max ↔ IsRangedDwellSignal N τ_min τ_max σ :=
  Iff.rfl

/-- For any switching-time sequence with $k_0 = 0$ and step sizes $\ge \tau_{\min}$,
we have $n \tau_{\min} \le k_n$. -/
theorem mul_le_switchTime {k : ℕ → ℕ} {τ_min : ℕ} (hk0 : k 0 = 0)
    (hstep : ∀ n : ℕ, τ_min ≤ k (n + 1) - k n) (n : ℕ) :
    n * τ_min ≤ k n := by
  induction n with
  | zero => simp [hk0]
  | succ n ih =>
    by_cases hτ0 : τ_min = 0
    · simp [hτ0]
    · have h1 := hstep n
      have hmul : (n + 1) * τ_min = n * τ_min + τ_min := by ring
      omega

/-- Every time $t \in \mathbb{N}$ lies in some switching interval $[k_n, k_{n+1})$. -/
theorem exists_switch_interval {k : ℕ → ℕ} {τ_min : ℕ} (hτ : 1 ≤ τ_min) (hk0 : k 0 = 0)
    (hstep : ∀ n : ℕ, τ_min ≤ k (n + 1) - k n) (t : ℕ) :
    ∃ n : ℕ, k n ≤ t ∧ t < k (n + 1) := by
  classical
  have hgrowth : ∀ m : ℕ, m ≤ k m := fun m ↦ by
    calc
      m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * τ_min := Nat.mul_le_mul_left m hτ
      _ ≤ k m := mul_le_switchTime hk0 hstep m
  have hex : ∃ m : ℕ, t < k m := ⟨t + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (hgrowth (t + 1))⟩
  have hm : t < k (Nat.find hex) := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero =>
    rw [hm_eq, hk0] at hm
    exact absurd hm (Nat.not_lt_zero t)
  | succ n =>
    rw [hm_eq] at hm
    refine ⟨n, ?_, hm⟩
    by_contra hlt
    push Not at hlt
    have hlt_find : n < Nat.find hex := by
      rw [hm_eq]
      exact Nat.lt_succ_self n
    exact Nat.find_min hex hlt_find hlt

/-- When $N \ge 2$ and $1 \le \tau_{\min} \le \tau_{\max}$, the ranged dwell-time policy set
$\mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ is nonempty. -/
theorem rangedDwellSet_nonempty {τ_min τ_max : ℕ} (hN : 2 ≤ N) (hτ1 : 1 ≤ τ_min)
    (hτ2 : τ_min ≤ τ_max) :
    (rangedDwellSet N τ_min τ_max).Nonempty := by
  let m : ℕ → Fin N := fun n ↦ ⟨n % 2, Nat.lt_of_lt_of_le (Nat.mod_lt n (by norm_num)) hN⟩
  let k : ℕ → ℕ := fun n ↦ n * τ_min
  let σ : ℕ → Fin N := fun t ↦ m (t / τ_min)
  refine ⟨σ, hτ1, hτ2, k, m, by simp [k], fun n ↦ ?_, fun n ↦ ?_, fun n t hlo hhi ↦ ?_⟩
  · have hsub : k (n + 1) - k n = τ_min := by
      dsimp [k]
      rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp [m] at hval
    omega
  · have hdiv : t / τ_min = n := by
      dsimp [k] at hlo hhi
      exact Nat.div_eq_of_lt_le hlo (Nat.succ_mul n τ_min ▸ hhi)
    simp [σ, hdiv]

/-- Exponential-linear decay $(r, s) \mapsto C \rho^s r$ with $C > 0$ and $0 < \rho < 1$ is a
class $\mathcal{KL}$ function (`ODE.IsClassKL`). -/
theorem isClassKL_exp_linear {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ODE.IsClassKL (fun r s ↦ C * ρ ^ s * r) := by
  refine ⟨fun s _ ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ⟨fun s₁ _ s₂ _ hsle ↦ ?_, ?_⟩⟩
  · exact (continuous_const.mul continuous_id).continuousOn
  · simp
  · intro r₁ _ r₂ _ hrlt
    have hpow : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ0 s
    exact mul_lt_mul_of_pos_left hrlt (mul_pos hC hpow)
  · have hpow : ρ ^ s₂ ≤ ρ ^ s₁ := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hsle
    have hmul : C * ρ ^ s₂ ≤ C * ρ ^ s₁ := mul_le_mul_of_nonneg_left hpow hC.le
    exact mul_le_mul_of_nonneg_right hmul hr
  · have ht : Tendsto (fun s : ℝ ↦ ρ ^ s) atTop (nhds 0) :=
      tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ1
    simpa [mul_assoc] using (ht.const_mul C).mul_const r

/-- Definition 1: Equilibrium $x = 0$ of system (1) is globally uniformly asymptotically stable
(GUAS) under switching signal $\sigma$ if there exists a class $\mathcal{KL}$ function $\beta$
such that $\|x(k)\| \le \beta(\|x(0)\|, k)$ for all $x(0)$ and $k \in \mathbb{N}$. -/
def IsGUASUnder (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (σ : ℕ → Fin N) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
      ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ)

@[simp]
theorem isGUASUnder_iff {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {σ : ℕ → Fin N} :
    IsGUASUnder A σ ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
          ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ) := by
  unfold IsGUASUnder
  rfl

/-- System (1) is globally uniformly asymptotically stable (GUAS) with any switching signal
$\sigma \in \mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$ if a single class $\mathcal{KL}$ bound
holds uniformly over all $\sigma \in \mathcal{D}_{[\tau_{\min}, \tau_{\max}]}$. -/
def IsUniformlyGUAS (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (τ_min τ_max : ℕ) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ σ ∈ rangedDwellSet N τ_min τ_max,
      ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
        ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ)

@[simp]
theorem isUniformlyGUAS_iff {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {τ_min τ_max : ℕ} :
    IsUniformlyGUAS A τ_min τ_max ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ σ ∈ rangedDwellSet N τ_min τ_max,
          ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ),
            ‖switchedTrajectory A σ x₀ k‖ ≤ β ‖x₀‖ (k : ℝ) := by
  unfold IsUniformlyGUAS
  rfl

theorem IsUniformlyGUAS.isGUASUnder {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {τ_min τ_max : ℕ} (h : IsUniformlyGUAS A τ_min τ_max)
    {σ : ℕ → Fin N} (hσ : σ ∈ rangedDwellSet N τ_min τ_max) :
    IsGUASUnder A σ := by
  obtain ⟨β, hβ, hbound⟩ := h
  exact ⟨β, hβ, hbound σ hσ⟩

end SwitchedSystem

end Papers.arxiv_2105_14113

end
