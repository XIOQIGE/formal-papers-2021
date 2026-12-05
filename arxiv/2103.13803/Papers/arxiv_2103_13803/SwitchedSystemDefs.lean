module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Continuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Piecewise

/-!
# Switched Dynamical Systems and General $2 \times 2$ Pure-Imaginary Linear Flows

Formalization of Section 3 (``, lines 813–874) definitions and $2 \times 2$
pure-imaginary linear ODE flow and quadratic conservation theory from Anna Derevianko and Petr
Vašík, *"Solver-free optimal control for Linear Dynamical Switched System by means of Geometric
Algebra"* (`arXiv:2103.13803`), verified under standard Lean axioms:

* `SwitchedSystem`, `SwitchingSchedule`, `switchCount` (concatenation and stuttering APIs),
  `IsSwitchedTrajectory` (equivalence with `IsIntegralCurveOn`, gluing, transitivity), and
  **Definition 2** (`IsControllable`, `IsControllableOn`).
* `linearSwitchedSystem` and non-controllability on $\mathbb{R}^m$ for $m \ge 1$.
* Parallel and series spring pendulum stiffness bounds (`sws_plain.tex`, lines 839–844).
* `IsPureImaginaryElliptic` (characterized by complex eigenvalues $\pm i\omega$, $\omega > 0$),
  invariant `ellipticQuad`, conservation along `HasDerivWithinAt` curves, `ellipticFlow`, and
  orbit reachability (`exists_ellipticFlow_eq`, `isSwitchedPathFromTo_of_ellipticQuad_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

open Matrix

/-! ## Switched Dynamical Systems, Switching Schedules, and Controllability -/

/-- A switched dynamical system $\dot{\mathbf{x}}(t) = f_{\sigma(t)}(\mathbf{x}(t))$ on
$\mathbb{R}^m$ with $n$ subsystem vector fields (`sws_plain.tex`, lines 815–818). -/
@[ext]
structure SwitchedSystem (m n : ℕ) where
  /-- Subsystem vector fields $f_i : \mathbb{R}^m \to \mathbb{R}^m$. -/
  f : Fin n → (Fin m → ℝ) → (Fin m → ℝ)

/-- A finite switching schedule of length $k$ for $n$ modes, with $0 = \tau_0 \le \dots \le
\tau_k$ and active modes $\sigma_i \in \mathrm{Fin}\,n$ (`sws_plain.tex`, lines 819–821). -/
@[ext]
structure SwitchingSchedule (n k : ℕ) where
  /-- Switching time instants $\tau_0, \dots, \tau_k$. -/
  τ : Fin (k + 1) → ℝ
  /-- Active discrete mode $\sigma_i \in \mathrm{Fin}\,n$ on $[\tau_i, \tau_{i+1}]$. -/
  σ : Fin k → Fin n
  /-- Initial time $\tau_0 = 0$. -/
  τ_zero : τ 0 = 0
  /-- Nondecreasing switching instants $\tau_0 \le \dots \le \tau_k$. -/
  monotone_τ : Monotone τ

theorem SwitchingSchedule.τ_nonneg {n k : ℕ} (sched : SwitchingSchedule n k)
    (i : Fin (k + 1)) : 0 ≤ sched.τ i := by
  simpa [sched.τ_zero] using sched.monotone_τ (Fin.zero_le i)

/-- Number of discrete mode transitions $\sigma_i \ne \sigma_{i+1}$ in `sched`. -/
def switchCount {n k : ℕ} (sched : SwitchingSchedule n k) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin (k - 1) =>
    sched.σ ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≠ sched.σ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)

theorem switchCount_def {n k : ℕ} (sched : SwitchingSchedule n k) :
    switchCount sched = Finset.card (Finset.univ.filter fun i : Fin (k - 1) =>
      sched.σ ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≠ sched.σ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
  rfl
private theorem switchCount_eq_sum {n k : ℕ} (sched : SwitchingSchedule n k) :
    switchCount sched = ∑ i : Fin (k - 1),
      if sched.σ ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≠
          sched.σ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ then 1 else 0 := by
  rw [switchCount_def, Finset.card_filter]
@[simp] theorem switchCount_zero {n : ℕ} (sched : SwitchingSchedule n 0) :
    switchCount sched = 0 := by simp [switchCount]
@[simp] theorem switchCount_one {n : ℕ} (sched : SwitchingSchedule n 1) :
    switchCount sched = 0 := by simp [switchCount]
theorem switchCount_le {n k : ℕ} (sched : SwitchingSchedule n k) : switchCount sched ≤ k - 1 := by
  rw [switchCount_def]; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) _
theorem switchCount_eq_zero_iff {n k : ℕ} (sched : SwitchingSchedule n k) :
    switchCount sched = 0 ↔ ∀ i : Fin (k - 1),
      sched.σ ⟨i.1, Nat.lt_of_lt_pred i.2⟩ = sched.σ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  rw [switchCount_def]; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
theorem switchCount_eq_zero_of_const {n k : ℕ} (sched : SwitchingSchedule n k)
    (m : Fin n) (hσ : ∀ i : Fin k, sched.σ i = m) : switchCount sched = 0 :=
  (switchCount_eq_zero_iff sched).mpr fun i => by simp [hσ]

/-- Concatenation of `sched₁` and `sched₂` by shifting `sched₂` times by $\tau^{(1)}_{k_1}$. -/
def SwitchingSchedule.append {n k₁ k₂ : ℕ} (sched₁ : SwitchingSchedule n k₁)
    (sched₂ : SwitchingSchedule n k₂) : SwitchingSchedule n (k₁ + k₂) where
  τ i := if h : i.1 ≤ k₁ then sched₁.τ ⟨i.1, Nat.lt_succ_of_le h⟩
    else sched₁.τ (Fin.last k₁) + sched₂.τ ⟨i.1 - k₁, by omega⟩
  σ i := if h : i.1 < k₁ then sched₁.σ ⟨i.1, h⟩ else sched₂.σ ⟨i.1 - k₁, by omega⟩
  τ_zero := by simp [sched₁.τ_zero]
  monotone_τ := by
    intro i j hij; have hij' : i.1 ≤ j.1 := hij
    by_cases hi : i.1 ≤ k₁ <;> by_cases hj : j.1 ≤ k₁
    · simp only [hi, hj, ↓reduceDIte]; exact sched₁.monotone_τ hij'
    · simp only [hi, hj, ↓reduceDIte]
      have h1 := sched₁.monotone_τ (show (⟨i.1, Nat.lt_succ_of_le hi⟩ : Fin (k₁ + 1)) ≤
        Fin.last k₁ from by simpa [Fin.le_def] using hi)
      linarith [sched₂.τ_nonneg ⟨j.1 - k₁, by omega⟩]
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      linarith [sched₂.monotone_τ (show (⟨i.1 - k₁, by omega⟩ : Fin (k₂ + 1)) ≤
        ⟨j.1 - k₁, by omega⟩ from by simp only [Fin.le_def]; omega)]

@[simp] theorem SwitchingSchedule.append_τ_zero {n k₁ k₂ : ℕ}
    (s₁ : SwitchingSchedule n k₁) (s₂ : SwitchingSchedule n k₂) : (s₁.append s₂).τ 0 = 0 :=
  (s₁.append s₂).τ_zero
theorem SwitchingSchedule.append_τ_le {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : Fin (k₁ + k₂ + 1)} (hi : i.1 ≤ k₁) :
    (s₁.append s₂).τ i = s₁.τ ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  simp [SwitchingSchedule.append, hi]
theorem SwitchingSchedule.append_τ_ge {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : Fin (k₁ + k₂ + 1)} (hi : k₁ ≤ i.1) :
    (s₁.append s₂).τ i = s₁.τ (Fin.last k₁) + s₂.τ ⟨i.1 - k₁, by omega⟩ := by
  by_cases hlt : i.1 ≤ k₁
  · have heq : i.1 = k₁ := le_antisymm hlt hi
    rw [s₁.append_τ_le s₂ hlt, show (⟨i.1, Nat.lt_succ_of_le hlt⟩ : Fin (k₁ + 1)) = Fin.last k₁
        from Fin.ext heq,
      show (⟨i.1 - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 from Fin.ext (by simp [heq]),
      s₂.τ_zero, add_zero]
  · simp [SwitchingSchedule.append, hlt]
@[simp] theorem SwitchingSchedule.append_τ_last {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) :
    (s₁.append s₂).τ (Fin.last (k₁ + k₂)) = s₁.τ (Fin.last k₁) + s₂.τ (Fin.last k₂) := by
  rw [s₁.append_τ_ge s₂ (by simp)]; congr 2; ext; simp
theorem SwitchingSchedule.append_σ_left {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : Fin (k₁ + k₂)} (hi : i.1 < k₁) :
    (s₁.append s₂).σ i = s₁.σ ⟨i.1, hi⟩ := by simp [SwitchingSchedule.append, hi]
theorem SwitchingSchedule.append_σ_right {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : Fin (k₁ + k₂)} (hi : k₁ ≤ i.1) :
    (s₁.append s₂).σ i = s₂.σ ⟨i.1 - k₁, by omega⟩ := by
  simp [SwitchingSchedule.append, Nat.not_lt.mpr hi]

private theorem append_ite_lt {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : ℕ} (h1 : i < k₁ + k₂) (h2 : i + 1 < k₁ + k₂)
    (hi : i + 1 < k₁) :
    (if (s₁.append s₂).σ ⟨i, h1⟩ ≠ (s₁.append s₂).σ ⟨i + 1, h2⟩ then 1 else 0) =
      if s₁.σ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ s₁.σ ⟨i + 1, hi⟩ then 1 else 0 := by
  rw [s₁.append_σ_left s₂ (i := ⟨i, h1⟩) (Nat.lt_of_succ_lt hi), s₁.append_σ_left s₂ hi]
private theorem append_ite_ge {n k₁ k₂ : ℕ} (s₁ : SwitchingSchedule n k₁)
    (s₂ : SwitchingSchedule n k₂) {i : ℕ} (h1 : i < k₁ + k₂) (h2 : i + 1 < k₁ + k₂)
    (hi : k₁ ≤ i) :
    (if (s₁.append s₂).σ ⟨i, h1⟩ ≠ (s₁.append s₂).σ ⟨i + 1, h2⟩ then 1 else 0) =
      if s₂.σ ⟨i - k₁, by omega⟩ ≠ s₂.σ ⟨i + 1 - k₁, by omega⟩ then 1 else 0 := by
  rw [s₁.append_σ_right s₂ (i := ⟨i, h1⟩) hi,
    s₁.append_σ_right s₂ (i := ⟨i + 1, h2⟩) (by dsimp; omega)]
private theorem ite_ne_congr {n : ℕ} {a b c d : Fin n} (ha : a = c) (hb : b = d) :
    (if a ≠ b then (1 : ℕ) else 0) = if c ≠ d then 1 else 0 := by subst ha hb; rfl
private theorem ite_σ_congr {n k : ℕ} (σ : Fin k → Fin n) {i₁ i₂ j₁ j₂ : Fin k}
    (h1 : i₁ = i₂) (h2 : j₁ = j₂) :
    (if σ i₁ ≠ σ j₁ then (1 : ℕ) else 0) = if σ i₂ ≠ σ j₂ then 1 else 0 := by
  subst h1 h2; rfl

/-- Exact switch count of `sched₁.append sched₂` when $k_1, k_2 > 0$. -/
theorem switchCount_append_eq {n k₁ k₂ : ℕ}
    (sched₁ : SwitchingSchedule n k₁) (sched₂ : SwitchingSchedule n k₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    switchCount (sched₁.append sched₂) = switchCount sched₁ + switchCount sched₂ +
      if sched₁.σ ⟨k₁ - 1, Nat.sub_lt hk₁ Nat.one_pos⟩ ≠ sched₂.σ ⟨0, hk₂⟩ then 1 else 0 := by
  rw [switchCount_eq_sum, switchCount_eq_sum, switchCount_eq_sum]
  let f : Fin (k₁ + k₂ - 1) → ℕ := fun i =>
    if (sched₁.append sched₂).σ ⟨i.1, by omega⟩ ≠
        (sched₁.append sched₂).σ ⟨i.1 + 1, by omega⟩ then 1 else 0
  let e : Fin ((k₁ - 1) + (1 + (k₂ - 1))) ≃ Fin (k₁ + k₂ - 1) := finCongr (by omega)
  change ∑ i, f i = _
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  have h1 : (∑ i : Fin (k₁ - 1), f (e (Fin.castAdd _ i))) = ∑ i : Fin (k₁ - 1),
      if sched₁.σ ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ≠
          sched₁.σ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only [f]; rw [append_ite_lt sched₁ sched₂ _ _ (by dsimp [e]; omega)]; simp [e]
  have hidx0 : (e (Fin.natAdd (k₁ - 1) (Fin.castAdd (k₂ - 1) 0))).1 = k₁ - 1 := by simp [e]
  have hmid : f (e (Fin.natAdd (k₁ - 1) (Fin.castAdd (k₂ - 1) 0))) =
      if sched₁.σ ⟨k₁ - 1, Nat.sub_lt hk₁ Nat.one_pos⟩ ≠ sched₂.σ ⟨0, hk₂⟩ then 1 else 0 := by
    dsimp only [f]; rw [sched₁.append_σ_left sched₂ (by rw [hidx0]; omega),
      sched₁.append_σ_right sched₂ (by dsimp; rw [hidx0]; omega)]
    exact ite_ne_congr (congrArg sched₁.σ (Fin.ext hidx0))
      (congrArg sched₂.σ (Fin.ext (by dsimp; rw [hidx0]; omega)))
  have h2 : (∑ j : Fin (k₂ - 1), f (e (Fin.natAdd (k₁ - 1) (Fin.natAdd 1 j)))) =
      ∑ j : Fin (k₂ - 1), if sched₂.σ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ≠
          sched₂.σ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ then 1 else 0 :=
    Finset.sum_congr rfl fun j _ => by
      dsimp only [f]; rw [append_ite_ge sched₁ sched₂ _ _ (by dsimp [e]; omega)]
      exact ite_σ_congr sched₂.σ (Fin.ext (by simp [e]; omega)) (Fin.ext (by simp [e]; omega))
  rw [h1, hmid, h2]; omega

theorem switchCount_append_zero_left {n k₂ : ℕ}
    (s₁ : SwitchingSchedule n 0) (s₂ : SwitchingSchedule n k₂) :
    switchCount (s₁.append s₂) = switchCount s₂ := by
  rw [switchCount_eq_sum, switchCount_eq_sum]
  let e : Fin (k₂ - 1) ≃ Fin (0 + k₂ - 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by rw [append_ite_ge s₁ s₂ _ _ (Nat.zero_le _)]; simp [e]
theorem switchCount_append_zero_right {n k₁ : ℕ}
    (s₁ : SwitchingSchedule n k₁) (s₂ : SwitchingSchedule n 0) :
    switchCount (s₁.append s₂) = switchCount s₁ := by
  rw [switchCount_eq_sum, switchCount_eq_sum]
  let e : Fin (k₁ - 1) ≃ Fin (k₁ + 0 - 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by
    rw [append_ite_lt s₁ s₂ _ _ (by dsimp [e]; omega)]; simp [e]
theorem switchCount_append_le {n k₁ k₂ : ℕ}
    (sched₁ : SwitchingSchedule n k₁) (sched₂ : SwitchingSchedule n k₂) :
    switchCount (sched₁.append sched₂) ≤ switchCount sched₁ + switchCount sched₂ + 1 := by
  cases k₁ with
  | zero => rw [switchCount_append_zero_left]; omega
  | succ k₁ => cases k₂ with
    | zero => rw [switchCount_append_zero_right]; omega
    | succ k₂ =>
      rw [switchCount_append_eq sched₁ sched₂ (Nat.succ_pos _) (Nat.succ_pos _)]
      split_ifs <;> omega

/-- Split interval `i₀` at $t_0 \in [\tau_{i_0}, \tau_{i_0+1}]$ while repeating $\sigma_{i_0}$
(stuttering). -/
def SwitchingSchedule.stutter {n k : ℕ} (sched : SwitchingSchedule n k) (i₀ : Fin k)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    SwitchingSchedule n (k + 1) where
  τ j := if h1 : j.1 ≤ i₀.1 then sched.τ ⟨j.1, by omega⟩
    else if h2 : j.1 = i₀.1 + 1 then t₀ else sched.τ ⟨j.1 - 1, by omega⟩
  σ j := if h : j.1 ≤ i₀.1 then sched.σ ⟨j.1, by omega⟩ else sched.σ ⟨j.1 - 1, by omega⟩
  τ_zero := by simp [sched.τ_zero]
  monotone_τ := by
    intro a b hab; have hab' : a.1 ≤ b.1 := hab; rcases ht₀ with ⟨ht_lo, ht_hi⟩; dsimp only
    split_ifs <;> first
      | exact le_rfl
      | exact sched.monotone_τ (Fin.le_def.mpr (by dsimp; omega))
      | exact le_trans (sched.monotone_τ (Fin.le_def.mpr (by dsimp; omega))) ht_lo
      | exact le_trans ht_hi (sched.monotone_τ (Fin.le_def.mpr (by dsimp; omega)))

@[simp] theorem SwitchingSchedule.stutter_τ_last {n k : ℕ} (sched : SwitchingSchedule n k)
    (i₀ : Fin k) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    (sched.stutter i₀ t₀ ht₀).τ (Fin.last (k + 1)) = sched.τ (Fin.last k) := by
  have h1 : ¬ (Fin.last (k + 1)).1 ≤ i₀.1 := by simp
  have h2 : (Fin.last (k + 1)).1 ≠ i₀.1 + 1 := by simp; omega
  simp only [SwitchingSchedule.stutter, h1, h2, ↓reduceDIte]
  exact congrArg sched.τ (Fin.ext (by simp))

@[simp] theorem SwitchingSchedule.stutter_σ_zero {n k : ℕ} (sched : SwitchingSchedule n k)
    (i₀ : Fin k) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    (sched.stutter i₀ t₀ ht₀).σ 0 = sched.σ ⟨0, Nat.zero_lt_of_lt i₀.2⟩ := by
  simp [SwitchingSchedule.stutter]

@[simp] theorem SwitchingSchedule.stutter_σ_last {n k : ℕ} (sched : SwitchingSchedule n k)
    (i₀ : Fin k) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    (sched.stutter i₀ t₀ ht₀).σ ⟨k, Nat.lt_succ_self k⟩ =
      sched.σ ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt i₀.2) Nat.one_pos⟩ := by
  have hk : ¬ k ≤ i₀.1 := Nat.not_le.mpr i₀.2
  simp [SwitchingSchedule.stutter, hk]

/-- Stuttering an interval preserves `switchCount`. -/
theorem switchCount_stutter {n k : ℕ} (sched : SwitchingSchedule n k) (i₀ : Fin k)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (sched.τ i₀.castSucc) (sched.τ i₀.succ)) :
    switchCount (sched.stutter i₀ t₀ ht₀) = switchCount sched := by
  have hk : 0 < k := Nat.zero_lt_of_lt i₀.2
  rw [switchCount_eq_sum, switchCount_eq_sum]
  let f : Fin ((k + 1) - 1) → ℕ := fun i =>
    if (sched.stutter i₀ t₀ ht₀).σ ⟨i.1, by omega⟩ ≠
        (sched.stutter i₀ t₀ ht₀).σ ⟨i.1 + 1, by omega⟩ then 1 else 0
  let e : Fin ((k - 1) + 1) ≃ Fin ((k + 1) - 1) := finCongr (by omega)
  let j₀ : Fin ((k - 1) + 1) := ⟨i₀.1, by omega⟩
  change ∑ i, f i = _
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succAbove _ j₀]
  have hj0 : f (e j₀) = 0 := by
    refine ite_eq_right_iff.mpr fun hne => False.elim (hne ?_)
    have h1 : (e j₀).1 ≤ i₀.1 := by dsimp [e, j₀]; omega
    have h2 : ¬ (e j₀).1 + 1 ≤ i₀.1 := by dsimp [e, j₀]; omega
    simp only [SwitchingSchedule.stutter, h1, h2, ↓reduceDIte]
    exact congrArg sched.σ (Fin.ext rfl)
  rw [hj0, zero_add]; refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]; by_cases hj : j.1 < j₀.1
  · have hev : (e (j₀.succAbove j)).1 = j.1 :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt j₀ j (by simpa [Fin.lt_def] using hj))
    have h1 : (e (j₀.succAbove j)).1 ≤ i₀.1 := by rw [hev]; dsimp [j₀] at hj; omega
    have h2 : (e (j₀.succAbove j)).1 + 1 ≤ i₀.1 := by rw [hev]; dsimp [j₀] at hj; omega
    simp only [SwitchingSchedule.stutter, h1, h2, ↓reduceDIte]
    exact ite_σ_congr sched.σ (Fin.ext hev) (Fin.ext (by dsimp; rw [hev]))
  · have hev : (e (j₀.succAbove j)).1 = j.1 + 1 := congrArg Fin.val
      (Fin.succAbove_of_le_castSucc j₀ j (by simp only [Fin.le_def, Fin.val_castSucc]; omega))
    have h1 : ¬ (e (j₀.succAbove j)).1 ≤ i₀.1 := by rw [hev]; dsimp [j₀] at hj; omega
    have h2 : ¬ (e (j₀.succAbove j)).1 + 1 ≤ i₀.1 := by rw [hev]; dsimp [j₀] at hj; omega
    simp only [SwitchingSchedule.stutter, h1, h2, ↓reduceDIte]
    exact ite_σ_congr sched.σ (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- A continuous trajectory $x : \mathbb{R} \to \mathbb{R}^m$ is generated by `sys` under
`sched` from $A$ to $B$ (`sws_plain.tex`, lines 816–826). -/
def IsSwitchedTrajectory {m n k : ℕ} (sys : SwitchedSystem m n) (sched : SwitchingSchedule n k)
    (x : ℝ → (Fin m → ℝ)) (A B : Fin m → ℝ) : Prop :=
  Continuous x ∧ x (sched.τ 0) = A ∧ x (sched.τ (Fin.last k)) = B ∧
  ∀ i : Fin k, ∀ t ∈ Set.Icc (sched.τ i.castSucc) (sched.τ i.succ),
    ∀ j : Fin m, HasDerivWithinAt (fun s => x s j) (sys.f (sched.σ i) (x t) j)
      (Set.Icc (sched.τ i.castSucc) (sched.τ i.succ)) t

theorem isSwitchedTrajectory_iff {m n k : ℕ} (sys : SwitchedSystem m n)
    (sched : SwitchingSchedule n k) (x : ℝ → (Fin m → ℝ)) (A B : Fin m → ℝ) :
    IsSwitchedTrajectory sys sched x A B ↔
      Continuous x ∧ x (sched.τ 0) = A ∧ x (sched.τ (Fin.last k)) = B ∧
      ∀ i : Fin k, ∀ t ∈ Set.Icc (sched.τ i.castSucc) (sched.τ i.succ),
        ∀ j : Fin m, HasDerivWithinAt (fun s => x s j) (sys.f (sched.σ i) (x t) j)
          (Set.Icc (sched.τ i.castSucc) (sched.τ i.succ)) t := Iff.rfl

/-- Equivalence between `IsSwitchedTrajectory` and Mathlib's `IsIntegralCurveOn` on each
switching interval $[\tau_i, \tau_{i+1}]$. -/
theorem isSwitchedTrajectory_iff_isIntegralCurveOn {m n k : ℕ} (sys : SwitchedSystem m n)
    (sched : SwitchingSchedule n k) (x : ℝ → (Fin m → ℝ)) (A B : Fin m → ℝ) :
    IsSwitchedTrajectory sys sched x A B ↔
      Continuous x ∧ x (sched.τ 0) = A ∧ x (sched.τ (Fin.last k)) = B ∧
      ∀ i : Fin k, IsIntegralCurveOn x (fun _ y => sys.f (sched.σ i) y)
        (Set.Icc (sched.τ i.castSucc) (sched.τ i.succ)) := by
  simp only [IsSwitchedTrajectory, IsIntegralCurveOn, hasDerivWithinAt_pi]

/-- Existence of a switching signal generating a continuous switched path from $A$ to $B$
(`sws_plain.tex`, lines 823–826). -/
def IsSwitchedPathFromTo {m n : ℕ} (sys : SwitchedSystem m n) (A B : Fin m → ℝ) : Prop :=
  ∃ (k : ℕ) (sched : SwitchingSchedule n k) (x : ℝ → (Fin m → ℝ)),
    IsSwitchedTrajectory sys sched x A B
theorem isSwitchedPathFromTo_iff {m n : ℕ} (sys : SwitchedSystem m n) (A B : Fin m → ℝ) :
    IsSwitchedPathFromTo sys A B ↔
      ∃ (k : ℕ) (sched : SwitchingSchedule n k) (x : ℝ → (Fin m → ℝ)),
        IsSwitchedTrajectory sys sched x A B := Iff.rfl

/-- Any state $A \in \mathbb{R}^m$ reaches itself via the zero-switch schedule. -/
theorem IsSwitchedPathFromTo.refl {m n : ℕ} (sys : SwitchedSystem m n) (A : Fin m → ℝ) :
    IsSwitchedPathFromTo sys A A :=
  ⟨0, ⟨fun _ => 0, Fin.elim0, rfl, monotone_const⟩, fun _ => A,
    ⟨continuous_const, rfl, rfl, fun i => Fin.elim0 i⟩⟩

private theorem glued_apply_le {m : ℕ} {T : ℝ} {x₁ x₂ : ℝ → (Fin m → ℝ)} {t : ℝ}
    (ht : t ≤ T) : Set.piecewise (Set.Iic T) x₁ (fun s => x₂ (s - T)) t = x₁ t := by
  simp [Set.piecewise, ht]
private theorem glued_apply_ge {m : ℕ} {T : ℝ} {x₁ x₂ : ℝ → (Fin m → ℝ)}
    (hmatch : x₁ T = x₂ 0) {t : ℝ} (ht : T ≤ t) :
    Set.piecewise (Set.Iic T) x₁ (fun s => x₂ (s - T)) t = x₂ (t - T) := by
  by_cases hle : t ≤ T
  · obtain rfl : t = T := le_antisymm hle ht; simp [Set.piecewise, hmatch]
  · simp [Set.piecewise, hle]

/-- Concatenation of two continuous switched trajectories `x₁` and `x₂` under
`sched₁.append sched₂`. -/
theorem IsSwitchedTrajectory.append {m n k₁ k₂ : ℕ} {sys : SwitchedSystem m n}
    {sched₁ : SwitchingSchedule n k₁} {sched₂ : SwitchingSchedule n k₂}
    {x₁ x₂ : ℝ → (Fin m → ℝ)} {A B C : Fin m → ℝ}
    (hx₁ : IsSwitchedTrajectory sys sched₁ x₁ A B)
    (hx₂ : IsSwitchedTrajectory sys sched₂ x₂ B C) :
    IsSwitchedTrajectory sys (sched₁.append sched₂)
      (Set.piecewise (Set.Iic (sched₁.τ (Fin.last k₁))) x₁
        (fun t => x₂ (t - sched₁.τ (Fin.last k₁)))) A C := by
  rcases hx₁ with ⟨hc₁, h0₁, hlast₁, hd₁⟩; rcases hx₂ with ⟨hc₂, h0₂, hlast₂, hd₂⟩
  set T := sched₁.τ (Fin.last k₁)
  have hmatch : x₁ T = x₂ 0 := by rw [hlast₁, ← sched₂.τ_zero, h0₂]
  refine ⟨Continuous.piecewise (fun t ht => ?_) hc₁
      (hc₂.comp (continuous_id.sub continuous_const)), ?_, ?_, fun i t ht j => ?_⟩
  · obtain rfl : t = T := by simpa using frontier_Iic_subset T ht
    simpa [sub_self] using hmatch
  · rw [(sched₁.append sched₂).τ_zero, glued_apply_le (sched₁.τ_nonneg _), ← sched₁.τ_zero, h0₁]
  · rw [sched₁.append_τ_last sched₂,
      glued_apply_ge hmatch (le_add_of_nonneg_right (sched₂.τ_nonneg _))]
    simpa [add_sub_cancel_left] using hlast₂
  by_cases hi : i.1 < k₁
  · let i₁ : Fin k₁ := ⟨i.1, hi⟩
    have hIcc : Set.Icc ((sched₁.append sched₂).τ i.castSucc) ((sched₁.append sched₂).τ i.succ) =
        Set.Icc (sched₁.τ i₁.castSucc) (sched₁.τ i₁.succ) := by
      rw [sched₁.append_τ_le sched₂ (by simp; omega),
        sched₁.append_τ_le sched₂ (by simp; omega)]; rfl
    rw [hIcc] at ht ⊢
    have hT_ub : ∀ s ∈ Set.Icc (sched₁.τ i₁.castSucc) (sched₁.τ i₁.succ), s ≤ T := fun s hs =>
      le_trans hs.2 (sched₁.monotone_τ (by simp [Fin.le_def, i₁]; omega))
    rw [sched₁.append_σ_left sched₂ hi, glued_apply_le (hT_ub t ht)]
    exact (hd₁ i₁ t ht j).congr (fun s hs => congrArg (· j) (glued_apply_le (hT_ub s hs)))
      (congrArg (· j) (glued_apply_le (hT_ub t ht)))
  · have hik : k₁ ≤ i.1 := Nat.le_of_not_lt hi; let i₂ : Fin k₂ := ⟨i.1 - k₁, by omega⟩
    have hlo : (sched₁.append sched₂).τ i.castSucc = T + sched₂.τ i₂.castSucc := by
      simpa [i₂] using sched₁.append_τ_ge sched₂ (i := i.castSucc) (by simpa using hik)
    have hhi : (sched₁.append sched₂).τ i.succ = T + sched₂.τ i₂.succ := by
      rw [sched₁.append_τ_ge sched₂ (by simp; omega)]; congr 2; ext; simp [i₂]; omega
    rw [hlo, hhi] at ht ⊢
    have hT_lb : ∀ s ∈ Set.Icc (T + sched₂.τ i₂.castSucc) (T + sched₂.τ i₂.succ), T ≤ s :=
      fun s hs => le_trans (le_add_of_nonneg_right (sched₂.τ_nonneg _)) hs.1
    rw [sched₁.append_σ_right sched₂ hik, glued_apply_ge hmatch (hT_lb t ht)]
    have hmaps : Set.MapsTo (· - T) (Set.Icc (T + sched₂.τ i₂.castSucc) (T + sched₂.τ i₂.succ))
        (Set.Icc (sched₂.τ i₂.castSucc) (sched₂.τ i₂.succ)) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := (hd₂ i₂ (t - T) (hmaps ht) j).comp t
      ((hasDerivAt_id t).sub_const T).hasDerivWithinAt hmaps
    rw [mul_one] at hcomp
    exact hcomp.congr (fun s hs => congrArg (· j) (glued_apply_ge hmatch (hT_lb s hs)))
      (congrArg (· j) (glued_apply_ge hmatch (hT_lb t ht)))

/-- Concatenation (transitivity) of continuous switched paths. -/
theorem IsSwitchedPathFromTo.trans {m n : ℕ} {sys : SwitchedSystem m n}
    {A B C : Fin m → ℝ} (hAB : IsSwitchedPathFromTo sys A B)
    (hBC : IsSwitchedPathFromTo sys B C) : IsSwitchedPathFromTo sys A C := by
  rcases hAB with ⟨k₁, sched₁, x₁, hx₁⟩; rcases hBC with ⟨k₂, sched₂, x₂, hx₂⟩
  exact ⟨k₁ + k₂, sched₁.append sched₂, _, hx₁.append hx₂⟩

/-- **Definition 2** (`sws_plain.tex`, lines 823–827): A switched system is controllable if any
two states $A, B \in \mathbb{R}^m$ are connected by a continuous switched path. -/
def IsControllable {m n : ℕ} (sys : SwitchedSystem m n) : Prop :=
  ∀ A B : Fin m → ℝ, IsSwitchedPathFromTo sys A B
theorem isControllable_iff {m n : ℕ} (sys : SwitchedSystem m n) :
    IsControllable sys ↔ ∀ A B : Fin m → ℝ, IsSwitchedPathFromTo sys A B := Iff.rfl

/-- Controllability on an invariant set $S \subseteq \mathbb{R}^m$ (`sws_plain.tex`,
lines 823–834). -/
def IsControllableOn {m n : ℕ} (sys : SwitchedSystem m n) (S : Set (Fin m → ℝ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, IsSwitchedPathFromTo sys A B
theorem isControllableOn_iff {m n : ℕ} (sys : SwitchedSystem m n) (S : Set (Fin m → ℝ)) :
    IsControllableOn sys S ↔ ∀ A ∈ S, ∀ B ∈ S, IsSwitchedPathFromTo sys A B := Iff.rfl
@[simp] theorem isControllableOn_univ_iff {m n : ℕ} (sys : SwitchedSystem m n) :
    IsControllableOn sys Set.univ ↔ IsControllable sys := by
  simp [isControllableOn_iff, isControllable_iff]

/-- Linear switched system $\dot{\mathbf{x}}(t) = A_{\sigma(t)}\mathbf{x}(t)$
(`sws_plain.tex`, line 833). -/
def linearSwitchedSystem {m n : ℕ} (A : Fin n → Matrix (Fin m) (Fin m) ℝ) :
    SwitchedSystem m n where f := fun i x => (A i).mulVec x
@[simp] theorem linearSwitchedSystem_f {m n : ℕ} (A : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin n) (x : Fin m → ℝ) : (linearSwitchedSystem A).f i x = (A i).mulVec x := by rfl
/-- The origin $0$ is an equilibrium for every subsystem of a linear switched system. -/
theorem linearSwitchedSystem_f_zero {m n : ℕ} (A : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin n) : (linearSwitchedSystem A).f i 0 = 0 := by simp [linearSwitchedSystem]

private theorem eq_zero_of_hasDerivWithinAt_linear {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {x : ℝ → (Fin m → ℝ)} {a b : ℝ} (hab : a ≤ b) (hxa : x a = 0)
    (hx : ∀ t ∈ Set.Icc a b, ∀ j : Fin m,
      HasDerivWithinAt (fun s => x s j) ((M.mulVec (x t)) j) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, x t = 0 := by
  let E : ℝ → ℝ := fun t => ∑ j : Fin m, (x t j) ^ 2
  let K : ℝ := 2 * ∑ j : Fin m, ∑ l : Fin m, |M j l|
  let g : ℝ → ℝ := fun t => Real.exp (-K * (t - a)) * E t
  let I := interior (Set.Icc a b)
  have hE_cont : ContinuousOn E (Set.Icc a b) := continuousOn_finsetSum Finset.univ fun j _ =>
    ContinuousOn.pow (fun t ht => (hx t ht j).continuousWithinAt) 2
  have hg_cont : ContinuousOn g (Set.Icc a b) := (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hE_cont
  have hg_deriv : ∀ t ∈ I, HasDerivWithinAt g
      (Real.exp (-K * (t - a)) * ((∑ j : Fin m, 2 * x t j * (M.mulVec (x t)) j) - K * E t))
      I t := fun t ht => by
    have hE_d : HasDerivWithinAt E (∑ j : Fin m, 2 * x t j * (M.mulVec (x t)) j) I t :=
      HasDerivWithinAt.fun_sum fun j _ => by
        simpa [I, mul_assoc] using ((hx t (interior_subset ht) j).mono interior_subset).fun_pow 2
    have hlin : HasDerivWithinAt (fun s : ℝ => -K * (s - a)) (-K) I t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (-K)).hasDerivWithinAt
    convert hlin.exp.mul hE_d using 1; ring
  have hg_nonpos : ∀ t ∈ I, Real.exp (-K * (t - a)) *
      ((∑ j : Fin m, 2 * x t j * (M.mulVec (x t)) j) - K * E t) ≤ 0 := fun t _ => by
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hpair : ∀ j l : Fin m, 2 * (x t j * (M j l * x t l)) ≤ |M j l| * (2 * E t) := fun j l =>
      have h1 : 2 * (M j l * x t j * x t l) ≤ |M j l| * ((x t j) ^ 2 + (x t l) ^ 2) := by
        rcases le_or_gt 0 (M j l) with hM | hM
        · rw [abs_of_nonneg hM]; nlinarith [sq_nonneg (x t j - x t l)]
        · rw [abs_of_neg hM]; nlinarith [sq_nonneg (x t j + x t l)]
      have h2 : (x t j) ^ 2 + (x t l) ^ 2 ≤ 2 * E t := by
        linarith [Finset.single_le_sum (fun r _ => sq_nonneg (x t r)) (Finset.mem_univ j),
          Finset.single_le_sum (fun r _ => sq_nonneg (x t r)) (Finset.mem_univ l)]
      by nlinarith [abs_nonneg (M j l)]
    have hsum : ∑ j : Fin m, 2 * x t j * (M.mulVec (x t)) j ≤ K * E t := calc
      ∑ j : Fin m, 2 * x t j * (M.mulVec (x t)) j
        = ∑ j : Fin m, ∑ l : Fin m, 2 * (x t j * (M j l * x t l)) := Finset.sum_congr rfl
            fun j _ => by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ j : Fin m, ∑ l : Fin m, |M j l| * (2 * E t) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hpair j l
      _ = K * E t := by simp only [K, ← Finset.sum_mul]; ring
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv hg_nonpos
  intro t ht
  have hEt_eq : E t = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (le_trans (hanti ⟨le_rfl, hab⟩ ht ht.1) (by simp [g, E, hxa])) (Real.exp_pos _))
    (Finset.sum_nonneg fun j _ => sq_nonneg (x t j))
  ext j; exact sq_eq_zero_iff.mp <| le_antisymm (le_trans (Finset.single_le_sum
    (fun l _ => sq_nonneg (x t l)) (Finset.mem_univ j)) hEt_eq.le) (sq_nonneg _)

/-- Any trajectory of a linear switched system starting at $0$ remains at $0$. -/
theorem isSwitchedTrajectory_linear_zero_eq_zero {m n k : ℕ}
    (A : Fin n → Matrix (Fin m) (Fin m) ℝ) (sched : SwitchingSchedule n k)
    {x : ℝ → (Fin m → ℝ)} {B : Fin m → ℝ}
    (hx : IsSwitchedTrajectory (linearSwitchedSystem A) sched x 0 B) : B = 0 := by
  rcases hx with ⟨_, h0, hlast, hd⟩
  have hinv : ∀ i : ℕ, (hi : i ≤ k) → x (sched.τ ⟨i, Nat.lt_succ_of_le hi⟩) = 0 := by
    intro i; induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi; let idx : Fin k := ⟨i, by omega⟩
      have hab := sched.monotone_τ (show idx.castSucc ≤ idx.succ by simp [Fin.le_def])
      have hconst := eq_zero_of_hasDerivWithinAt_linear (A (sched.σ idx)) hab
        (by simpa [idx] using ih (by omega)) (fun t ht j => by simpa using hd idx t ht j)
      simpa [idx] using hconst (sched.τ idx.succ) ⟨hab, le_rfl⟩
  rw [← hlast]; exact hinv k le_rfl

/-- **Non-controllability of linear switched systems on $\mathbb{R}^m$ ($m \ge 1$)**:
because $0$ is invariant along every linear subsystem, no switching signal steers $0$ to a
nonzero target (`sws_plain.tex`, line 833). -/
theorem not_isControllable_linearSwitchedSystem {m n : ℕ} (hm : 0 < m)
    (A : Fin n → Matrix (Fin m) (Fin m) ℝ) : ¬ IsControllable (linearSwitchedSystem A) := by
  intro hctrl; rcases hctrl 0 (fun _ => 1) with ⟨k, sched, x, hx⟩
  have h10 : (1 : ℝ) = 0 := congrFun (isSwitchedTrajectory_linear_zero_eq_zero A sched hx) ⟨0, hm⟩
  norm_num at h10

/-! ## Spring Pendulum Parallel and Series Stiffnesses -/

/-- Parallel spring stiffness $k_1 + k_2$ (`sws_plain.tex`, line 843). -/
def parallelStiffness (k₁ k₂ : ℝ) : ℝ := k₁ + k₂
theorem parallelStiffness_def : parallelStiffness = fun k₁ k₂ => k₁ + k₂ := by rfl
@[simp] theorem parallelStiffness_apply (k₁ k₂ : ℝ) : parallelStiffness k₁ k₂ = k₁ + k₂ := by rfl

/-- Series spring stiffness $\frac{k_1 k_2}{k_1 + k_2}$ (`sws_plain.tex`, line 843). -/
def seriesStiffness (k₁ k₂ : ℝ) : ℝ := (k₁ * k₂) / (k₁ + k₂)
theorem seriesStiffness_def : seriesStiffness = fun k₁ k₂ => (k₁ * k₂) / (k₁ + k₂) := by rfl
@[simp] theorem seriesStiffness_apply (k₁ k₂ : ℝ) :
    seriesStiffness k₁ k₂ = (k₁ * k₂) / (k₁ + k₂) := by rfl

/-- For $k_1, k_2 > 0$, $0 < \mathrm{seriesStiffness}(k_1, k_2) < k_1 <
\mathrm{parallelStiffness}(k_1, k_2)$ (`sws_plain.tex`, lines 841–844). -/
theorem series_and_parallel_stiffness_bounds {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < seriesStiffness k₁ k₂ ∧ seriesStiffness k₁ k₂ < k₁ ∧
    k₁ < parallelStiffness k₁ k₂ ∧ 0 < parallelStiffness k₁ k₂ := by
  have hsum : 0 < k₁ + k₂ := by linarith
  refine ⟨div_pos (mul_pos hk₁ hk₂) hsum, ?_, by simp; linarith, by simp; linarith⟩
  rw [seriesStiffness_apply, div_lt_iff₀ hsum]; nlinarith

/-! ## General Pure-Imaginary $2 \times 2$ Linear ODEs and Elliptic Orbits -/

/-- A $2 \times 2$ real matrix $A$ is pure-imaginary elliptic if $\mathrm{Tr}(A) = 0$ and
$\det(A) > 0$ (`sws_plain.tex`, lines 836, 869–874). -/
def IsPureImaginaryElliptic (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Matrix.trace A = 0 ∧ 0 < Matrix.det A

theorem isPureImaginaryElliptic_def :
    IsPureImaginaryElliptic = fun A => Matrix.trace A = 0 ∧ 0 < Matrix.det A := by rfl
theorem isPureImaginaryElliptic_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPureImaginaryElliptic A ↔ Matrix.trace A = 0 ∧ 0 < Matrix.det A := Iff.rfl
theorem IsPureImaginaryElliptic.trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) : Matrix.trace A = 0 := hA.1
theorem IsPureImaginaryElliptic.det_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) : 0 < Matrix.det A := hA.2

theorem IsPureImaginaryElliptic.entry_one_one_eq_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) : A 1 1 = -A 0 0 := by
  have htr := hA.1; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
theorem IsPureImaginaryElliptic.offDiag_mul_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) : A 0 1 * A 1 0 < 0 := by
  have hdet := hA.2; rw [Matrix.det_fin_two, hA.entry_one_one_eq_neg] at hdet
  nlinarith [sq_nonneg (A 0 0)]
theorem IsPureImaginaryElliptic.entry_zero_one_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) : A 0 1 ≠ 0 := fun h0 => by
  have hmul := hA.offDiag_mul_neg; simp [h0] at hmul

/-- Characterization of `IsPureImaginaryElliptic A` via complex roots: $\mathrm{Tr}(A) = 0$ and
$\det(A) > 0$ iff `A.charpoly.map (algebraMap ℝ ℂ)` has roots $\pm i\omega$ ($\omega > 0$). -/
theorem isPureImaginaryElliptic_iff_complex_roots (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPureImaginaryElliptic A ↔ ∃ ω : ℝ, 0 < ω ∧ ∀ μ : ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ↔ μ = Complex.I * ω ∨ μ = -(Complex.I * ω) := by
  have hchar : A.charpoly.map (algebraMap ℝ ℂ) = Polynomial.X ^ 2 -
      Polynomial.C (A.trace : ℂ) * Polynomial.X + Polynomial.C (A.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  constructor
  · intro hA; refine ⟨Real.sqrt A.det, Real.sqrt_pos.mpr hA.2, fun μ => ?_⟩
    have htr : (A.trace : ℂ) = 0 := by simp [hA.1]
    have hdet : (A.det : ℂ) = (Real.sqrt A.det : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hA.2.le).symm
    have hfac : μ ^ 2 + (Real.sqrt A.det : ℂ) ^ 2 =
        (μ - Complex.I * Real.sqrt A.det) * (μ + Complex.I * Real.sqrt A.det) := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [Polynomial.IsRoot, hchar, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, htr,
      zero_mul, sub_zero, hdet, hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · rintro ⟨ω, hω, hroots⟩
    have hr1 := (hroots (Complex.I * ω)).mpr (Or.inl rfl)
    have hr2 := (hroots (-(Complex.I * ω))).mpr (Or.inr rfl)
    simp only [Polynomial.IsRoot, hchar, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr1 hr2
    have htrC : (A.trace : ℂ) = 0 := (mul_eq_zero.mp (by linear_combination hr2 - hr1 :
      2 * (A.trace : ℂ) * (Complex.I * ω) = 0)).elim
      (fun h => (mul_eq_zero.mp h).resolve_left (by norm_num))
      (fun h => False.elim (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne') h))
    have hsum : -(ω : ℂ) ^ 2 + (A.det : ℂ) = 0 := by
      have hi2 : (Complex.I * ω) ^ 2 = -(ω : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      linear_combination (hr1 + hr2) / 2 - hi2
    have hdet : A.det = ω ^ 2 := Complex.ofReal_injective (by push_cast; linear_combination hsum)
    exact ⟨Complex.ofReal_injective htrC, hdet ▸ sq_pos_of_pos hω⟩

/-- Positive-definite invariant quadratic form for a $2 \times 2$ pure-imaginary linear system. -/
def ellipticQuad (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : ℝ :=
  if 0 < A 0 1 then -(A 1 0) * p 0 ^ 2 + 2 * A 0 0 * p 0 * p 1 + A 0 1 * p 1 ^ 2
  else A 1 0 * p 0 ^ 2 - 2 * A 0 0 * p 0 * p 1 - A 0 1 * p 1 ^ 2
theorem ellipticQuad_def : ellipticQuad = fun A p =>
    if 0 < A 0 1 then -(A 1 0) * p 0 ^ 2 + 2 * A 0 0 * p 0 * p 1 + A 0 1 * p 1 ^ 2
    else A 1 0 * p 0 ^ 2 - 2 * A 0 0 * p 0 * p 1 - A 0 1 * p 1 ^ 2 := by rfl
@[simp] theorem ellipticQuad_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) :
    ellipticQuad A p =
      if 0 < A 0 1 then -(A 1 0) * p 0 ^ 2 + 2 * A 0 0 * p 0 * p 1 + A 0 1 * p 1 ^ 2
      else A 1 0 * p 0 ^ 2 - 2 * A 0 0 * p 0 * p 1 - A 0 1 * p 1 ^ 2 := by rfl
theorem ellipticQuad_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (p : Fin 2 → ℝ) :
    ellipticQuad A (c • p) = c ^ 2 * ellipticQuad A p := by
  simp only [ellipticQuad_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private theorem abs_entry_mul_ellipticQuad {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) (p : Fin 2 → ℝ) :
    |A 0 1| * ellipticQuad A p = (A 0 1 * p 1 + A 0 0 * p 0) ^ 2 + Matrix.det A * p 0 ^ 2 := by
  have hdet : Matrix.det A = -(A 0 0) ^ 2 - A 0 1 * A 1 0 := by
    rw [Matrix.det_fin_two, hA.entry_one_one_eq_neg]; ring
  simp only [ellipticQuad_apply]; by_cases hpos : 0 < A 0 1
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hpos)), abs_of_pos hpos, hdet]; ring
  · have hneg : A 0 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hA.entry_zero_one_ne_zero
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hpos h)), abs_of_neg hneg, hdet]; ring

theorem ellipticQuad_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPureImaginaryElliptic A)
    (p : Fin 2 → ℝ) : 0 ≤ ellipticQuad A p := by
  have h1 : 0 ≤ |A 0 1| * ellipticQuad A p := by
    rw [abs_entry_mul_ellipticQuad hA p]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hA.2.le (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right h1 (abs_pos.mpr hA.entry_zero_one_ne_zero)

/-- Under `IsPureImaginaryElliptic A`, `0 < ellipticQuad A p ↔ p ≠ 0`. -/
theorem ellipticQuad_pos_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPureImaginaryElliptic A)
    (p : Fin 2 → ℝ) : 0 < ellipticQuad A p ↔ p ≠ 0 := by
  rw [← mul_pos_iff_of_pos_left (abs_pos.mpr hA.entry_zero_one_ne_zero),
    abs_entry_mul_ellipticQuad hA p]
  refine ⟨fun h hp => by simp [hp] at h, fun hp => by
    by_contra hle; push Not at hle
    have hsq1 : A 0 1 * p 1 + A 0 0 * p 0 = 0 := by
      nlinarith [sq_nonneg (A 0 1 * p 1 + A 0 0 * p 0), mul_nonneg hA.2.le (sq_nonneg (p 0))]
    have hsq2 : Matrix.det A * p 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (A 0 1 * p 1 + A 0 0 * p 0), mul_nonneg hA.2.le (sq_nonneg (p 0))]
    have hp0 : p 0 = 0 :=
      (mul_eq_zero.mp hsq2).elim (fun h => by linarith [hA.2]) sq_eq_zero_iff.mp
    rw [hp0, mul_zero, add_zero] at hsq1
    have hp1 : p 1 = 0 := (mul_eq_zero.mp hsq1).resolve_left hA.entry_zero_one_ne_zero
    exact hp (by ext i; fin_cases i <;> assumption)⟩

/-- Conservation of `ellipticQuad A` along any `HasDerivWithinAt` trajectory of $\dot{x} = A x$
on `[a, b]` when `IsPureImaginaryElliptic A`. -/
theorem ellipticQuad_const_of_hasDerivWithinAt {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) {x : ℝ → (Fin 2 → ℝ)} {a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, ∀ j : Fin 2,
      HasDerivWithinAt (fun s => x s j) ((A.mulVec (x t)) j) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, ellipticQuad A (x t) = ellipticQuad A (x a) := by
  let Q : ℝ → ℝ := fun s => ellipticQuad A (x s); let S := Set.Icc a b
  have hx0 : ContinuousOn (fun s => x s 0) S := fun t ht => (hx t ht 0).continuousWithinAt
  have hx1 : ContinuousOn (fun s => x s 1) S := fun t ht => (hx t ht 1).continuousWithinAt
  have hQ_cont : ContinuousOn Q S := by
    simp only [Q, ellipticQuad_apply]; split_ifs
    · exact ((continuousOn_const.mul (hx0.pow 2)).add
        ((continuousOn_const.mul hx0).mul hx1)).add (continuousOn_const.mul (hx1.pow 2))
    · exact ((continuousOn_const.mul (hx0.pow 2)).sub
        ((continuousOn_const.mul hx0).mul hx1)).sub (continuousOn_const.mul (hx1.pow 2))
  have hQ_deriv : ∀ t ∈ interior S, HasDerivWithinAt Q 0 (interior S) t := fun t ht => by
    have hm0 : (A.mulVec (x t)) 0 = A 0 0 * x t 0 + A 0 1 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (A.mulVec (x t)) 1 = A 1 0 * x t 0 - A 0 0 * x t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA.entry_one_one_eq_neg]; ring
    have hd0 := hm0 ▸ (hx t (interior_subset ht) 0).mono interior_subset
    have hd1 := hm1 ▸ (hx t (interior_subset ht) 1).mono interior_subset
    simp only [Q, ellipticQuad_apply]; split_ifs
    · convert (((hd0.fun_pow 2).const_mul (-(A 1 0))).fun_add ((hd0.fun_mul hd1).const_mul
        (2 * A 0 0))).fun_add ((hd1.fun_pow 2).const_mul (A 0 1)) using 1 <;>
        [funext s; skip] <;> ring
    · convert (((hd0.fun_pow 2).const_mul (A 1 0)).fun_sub ((hd0.fun_mul hd1).const_mul
        (2 * A 0 0))).fun_sub ((hd1.fun_pow 2).const_mul (A 0 1)) using 1 <;>
        [funext s; skip] <;> ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hQ_cont hQ_deriv
    fun _ _ => le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hQ_cont hQ_deriv
    fun _ _ => le_rfl
  intro t ht; have ha : a ∈ S := ⟨le_rfl, le_trans ht.1 ht.2⟩
  exact le_antisymm (hanti ha ht ht.1) (hmono ha ht ht.1)

/-- Closed-form flow $\exp(t A) p = \cos(\omega t)\, p + \frac{\sin(\omega t)}{\omega} A p$
($\omega = \sqrt{\det A}$). -/
def ellipticFlow (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Real.cos (Real.sqrt (Matrix.det A) * t) • p +
    (Real.sin (Real.sqrt (Matrix.det A) * t) / Real.sqrt (Matrix.det A)) • A.mulVec p
theorem ellipticFlow_def : ellipticFlow = fun A t p =>
    Real.cos (Real.sqrt (Matrix.det A) * t) • p +
      (Real.sin (Real.sqrt (Matrix.det A) * t) / Real.sqrt (Matrix.det A)) • A.mulVec p := by rfl
@[simp] theorem ellipticFlow_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (p : Fin 2 → ℝ)
    (j : Fin 2) : ellipticFlow A t p j = Real.cos (Real.sqrt (Matrix.det A) * t) * p j +
      (Real.sin (Real.sqrt (Matrix.det A) * t) / Real.sqrt (Matrix.det A)) * (A.mulVec p) j := by
  rfl
@[simp] theorem ellipticFlow_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) :
    ellipticFlow A 0 p = p := by ext j; simp

private theorem mulVec_mulVec_eq_neg_det_smul {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hTr : Matrix.trace A = 0) (p : Fin 2 → ℝ) : A.mulVec (A.mulVec p) = -(Matrix.det A) • p := by
  have h11 : A 1 1 = -A 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hTr; linarith
  ext j; fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, h11] <;> ring

/-- `ellipticFlow A · p` satisfies $\dot{x}(t) = A x(t)$ for all $t \in \mathbb{R}$ when
`IsPureImaginaryElliptic A`. -/
theorem ellipticFlow_hasDerivAt {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) (p : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ellipticFlow A s p) (A.mulVec (ellipticFlow A t p)) t := by
  let ω := Real.sqrt (Matrix.det A); have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hA.2).ne'
  have hω_sq : ω ^ 2 = Matrix.det A := Real.sq_sqrt hA.2.le
  have hmul : A.mulVec (ellipticFlow A t p) =
      -(ω * Real.sin (ω * t)) • p + Real.cos (ω * t) • A.mulVec p := by
    simp only [ellipticFlow, Matrix.mulVec_add, Matrix.mulVec_smul,
      mulVec_mulVec_eq_neg_det_smul hA.1 p, smul_smul]; ext j
    change Real.cos (ω * t) * (A.mulVec p) j + (Real.sin (ω * t) / ω) * -(Matrix.det A) * p j =
      -(ω * Real.sin (ω * t)) * p j + Real.cos (ω * t) * (A.mulVec p) j
    rw [← hω_sq]; field_simp [hω_ne]; ring
  rw [hmul, hasDerivAt_pi]; intro j
  have hlin : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  convert (((Real.hasDerivAt_cos (ω * t)).comp t hlin).mul_const (p j)).fun_add
    ((((Real.hasDerivAt_sin (ω * t)).comp t hlin).div_const ω).mul_const ((A.mulVec p) j)) using 1
  · ext s; rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hω_ne]

private theorem ellipticQuad_linear_comb {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hTr : Matrix.trace A = 0) (c d : ℝ) (p : Fin 2 → ℝ) :
    ellipticQuad A (c • p + d • A.mulVec p) =
      (c ^ 2 + Matrix.det A * d ^ 2) * ellipticQuad A p := by
  have h11 : A 1 1 = -A 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hTr; linarith
  have hm0 : (A.mulVec p) 0 = A 0 0 * p 0 + A 0 1 * p 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : (A.mulVec p) 1 = A 1 0 * p 0 - A 0 0 * p 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11]; ring
  simp only [ellipticQuad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm0, hm1,
    Matrix.det_fin_two, h11]; split_ifs <;> ring

/-- Conservation of `ellipticQuad A` along `ellipticFlow A t p`. -/
theorem ellipticQuad_ellipticFlow {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) (t : ℝ) (p : Fin 2 → ℝ) :
    ellipticQuad A (ellipticFlow A t p) = ellipticQuad A p := by
  change ellipticQuad A (Real.cos (Real.sqrt (Matrix.det A) * t) • p +
    (Real.sin (Real.sqrt (Matrix.det A) * t) / Real.sqrt (Matrix.det A)) • A.mulVec p) =
    ellipticQuad A p
  rw [ellipticQuad_linear_comb hA.1, div_pow, Real.sq_sqrt hA.2.le, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hA.2.ne', Real.cos_sq_add_sin_sq, one_mul]

private theorem exists_pos_cos_sin_eq {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) :
    ∃ θ > 0, Real.cos θ = c ∧ Real.sin θ = d := by
  have hcos := Real.cos_arccos (by nlinarith [sq_nonneg d]) (by nlinarith [sq_nonneg d])
  have hsin : Real.sin (Real.arccos c) = |d| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hd : 0 ≤ d
  · exact ⟨Real.arccos c + 2 * Real.pi, by linarith [Real.arccos_nonneg c, Real.pi_pos],
      by rw [Real.cos_add_two_pi, hcos], by rw [Real.sin_add_two_pi, hsin, abs_of_nonneg hd]⟩
  · exact ⟨2 * Real.pi - Real.arccos c, by linarith [Real.arccos_le_pi c, Real.pi_pos],
      by rw [Real.cos_two_pi_sub, hcos],
      by rw [Real.sin_two_pi_sub, hsin, abs_of_neg (not_le.mp hd)]; ring⟩

/-- **Transitive orbit reachability**: for a pure-imaginary $2 \times 2$ matrix $A$, any $p \ne 0$
reaches any $q$ on the same level ellipse `ellipticQuad A p = ellipticQuad A q` in positive time
$T > 0$ via `ellipticFlow A T p = q`. -/
theorem exists_ellipticFlow_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPureImaginaryElliptic A) {p q : Fin 2 → ℝ}
    (hp : p ≠ 0) (hq : ellipticQuad A p = ellipticQuad A q) :
    ∃ T > 0, ellipticFlow A T p = q := by
  let ω := Real.sqrt (Matrix.det A); have hω_pos : 0 < ω := Real.sqrt_pos.mpr hA.2
  have hω_sq : ω ^ 2 = Matrix.det A := Real.sq_sqrt hA.2.le
  let det0 : ℝ := p 0 * (A.mulVec p) 1 - p 1 * (A.mulVec p) 0
  have hdet0_eq : det0 = if 0 < A 0 1 then -(ellipticQuad A p) else ellipticQuad A p := by
    have hm0 : (A.mulVec p) 0 = A 0 0 * p 0 + A 0 1 * p 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (A.mulVec p) 1 = A 1 0 * p 0 - A 0 0 * p 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA.entry_one_one_eq_neg]; ring
    simp only [det0, ellipticQuad_apply, hm0, hm1]; split_ifs <;> ring
  have hQ_pos := (ellipticQuad_pos_iff hA p).mpr hp
  have hdet0_ne : det0 ≠ 0 := by rw [hdet0_eq]; split_ifs <;> linarith
  let c : ℝ := (q 0 * (A.mulVec p) 1 - q 1 * (A.mulVec p) 0) / det0
  let d' : ℝ := (p 0 * q 1 - p 1 * q 0) / det0; let d : ℝ := ω * d'
  have hq_comb : q = c • p + d' • A.mulVec p := by
    ext j; fin_cases j <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, c, d']; field_simp [hdet0_ne]; dsimp [det0]; ring
  have hquad_eq : ellipticQuad A q = (c ^ 2 + d ^ 2) * ellipticQuad A p := by
    conv_lhs => rw [hq_comb]
    rw [ellipticQuad_linear_comb hA.1, ← hω_sq]; simp only [d]; ring
  obtain ⟨θ, hθ_pos, hcos, hsin⟩ :=
    exists_pos_cos_sin_eq (mul_right_cancel₀ hQ_pos.ne' (by linarith : (c ^ 2 + d ^ 2) * _ = _))
  refine ⟨θ / ω, div_pos hθ_pos hω_pos, ?_⟩
  change Real.cos (ω * (θ / ω)) • p + (Real.sin (ω * (θ / ω)) / ω) • A.mulVec p = q
  rw [mul_div_cancel₀ θ hω_pos.ne', hcos, hsin,
    show d / ω = d' from mul_div_cancel_left₀ d' hω_pos.ne', ← hq_comb]

/-- Any two points on the same level ellipse of a pure-imaginary $2 \times 2$ subsystem $A_i$ are
connected by a single-interval ($k = 1$, zero-switch) trajectory of `linearSwitchedSystem A`. -/
theorem isSwitchedPathFromTo_of_ellipticQuad_eq {n : ℕ}
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin n)
    (hA : IsPureImaginaryElliptic (A i)) {p q : Fin 2 → ℝ}
    (hp : p ≠ 0) (hq : ellipticQuad (A i) p = ellipticQuad (A i) q) :
    IsSwitchedPathFromTo (linearSwitchedSystem A) p q := by
  obtain ⟨T, hT_pos, hflow⟩ := exists_ellipticFlow_eq hA hp hq
  let sched : SwitchingSchedule n 1 :=
    { τ := fun j => if j = 0 then 0 else T, σ := fun _ => i, τ_zero := by simp
      monotone_τ := fun a b hab => by fin_cases a <;> fin_cases b <;>
        first | exact le_rfl | exact hT_pos.le | exact absurd hab (by decide) }
  refine ⟨1, sched, fun t => ellipticFlow (A i) t p,
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _).smul
        continuous_const),
    by simp [sched], by simp [sched, hflow], fun _ t _ j =>
      (hasDerivAt_pi.mp (ellipticFlow_hasDerivAt hA p t) j).hasDerivWithinAt⟩

end Papers.arxiv_2103_13803

end
