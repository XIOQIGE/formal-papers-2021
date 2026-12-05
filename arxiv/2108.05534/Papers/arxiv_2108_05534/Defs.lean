module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminaries for the Third-Order Difference Equation System

This module formalizes the foundational definitions and preliminaries from Section 1 of
Mai Nam Phong, *Global behavior of positive solutions of a third order difference equations
system* (`arXiv:2108.05534`):

- The general third-order coupled system $x_{n+1} = f(y_n, y_{n-2})$,
  $y_{n+1} = g(x_n, x_{n-2})$ (`IsGeneralSystemSolution`) and its equilibrium points
  (`IsEquilibriumPoint`, Definition 1.1).
- Positive solutions $\{(x_n, y_n)\}_{n=-2}^\infty$ of the nonlinear rational-power system
  $$x_{n+1} = \alpha + \frac{y_n^p}{y_{n-2}^p}, \qquad
    y_{n+1} = \alpha + \frac{x_n^q}{x_{n-2}^q}, \qquad n = 0, 1, 2, \dots$$
  with $\alpha, p, q > 0$ (`IsPositiveSolution`), constructive canonical trajectories
  (`solX`, `solY`) from initial values $(x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0)$,
  existence and uniqueness of positive solutions (`isPositiveSolution_sol`,
  `eq_sol_of_isPositiveSolution`), and uniqueness of the positive equilibrium
  $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$ (`unique_positive_equilibrium`).
- Positive and negative semi-cycles of finite and infinite length (Definition 1.2:
  `IsSeqPosSemiCycle`, `IsSeqNegSemiCycle`, `IsPosSemiCycle`, `IsNegSemiCycle`) and oscillation
  about an equilibrium point (Definition 1.3: `SeqOscillatesAbout`, `OscillatesAbout`).
- Six-dimensional state-space formulation (`stateStepMap`, `equilibriumVec`, `positiveStateSet`)
  and the Jacobian matrix at the equilibrium (`jacobianAtEquilibrium`, Definition 1.4).

## Main declarations

- `Papers.arxiv_2108_05534.IsGeneralSystemSolution`
- `Papers.arxiv_2108_05534.IsEquilibriumPoint`
- `Papers.arxiv_2108_05534.IsPositiveSolution`
- `Papers.arxiv_2108_05534.solX`, `Papers.arxiv_2108_05534.solY`
- `Papers.arxiv_2108_05534.isPositiveSolution_sol`,
  `Papers.arxiv_2108_05534.eq_sol_of_isPositiveSolution`
- `Papers.arxiv_2108_05534.unique_positive_equilibrium`
- `Papers.arxiv_2108_05534.IsSeqPosSemiCycle`, `Papers.arxiv_2108_05534.IsSeqNegSemiCycle`,
  `Papers.arxiv_2108_05534.IsPosSemiCycle`, `Papers.arxiv_2108_05534.IsNegSemiCycle`
- `Papers.arxiv_2108_05534.SeqOscillatesAbout`, `Papers.arxiv_2108_05534.OscillatesAbout`
- `Papers.arxiv_2108_05534.stateStepMap`, `Papers.arxiv_2108_05534.equilibriumVec`,
  `Papers.arxiv_2108_05534.positiveStateSet`, `Papers.arxiv_2108_05534.jacobianAtEquilibrium`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 1:
- Eq. (1.1): `IsPositiveSolution`.
- Eq. (1.2)–(1.3): `IsGeneralSystemSolution`.
- Definition 1.1 (Eq. (1.4)): `IsEquilibriumPoint`, `unique_positive_equilibrium`.
- Definition 1.2: `IsSeqPosSemiCycle`, `IsSeqNegSemiCycle`, `IsPosSemiCycle`, `IsNegSemiCycle`.
- Definition 1.3: `SeqOscillatesAbout`, `OscillatesAbout`.
- Definition 1.4: `stateStepMap`, `jacobianAtEquilibrium`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_05534

/-! ### 1. General coupled third-order systems and equilibrium points -/

/-- A sequence of pairs `{(x_n, y_n)}_{n=-2}^∞` is a solution of the general third-order system
$x_{n+1} = f(y_n, y_{n-2})$, $y_{n+1} = g(x_n, x_{n-2})$ on an interval `I : Set ℝ` if all terms
for `n ≥ -2` belong to `I` and the recurrence holds for all `n ≥ 0`. -/
def IsGeneralSystemSolution (I : Set ℝ) (f g : ℝ → ℝ → ℝ) (x y : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, -2 ≤ n → x n ∈ I ∧ y n ∈ I) ∧
    (∀ n : ℤ, 0 ≤ n → x (n + 1) = f (y n) (y (n - 2)) ∧ y (n + 1) = g (x n) (x (n - 2)))

/-- Definition 1.1 (Eq. (1.4)): `(xbar, ybar)` is an equilibrium point of the system
$x_{n+1} = f(y_n, y_{n-2})$, $y_{n+1} = g(x_n, x_{n-2})$ if `xbar = f ybar ybar` and
`ybar = g xbar xbar`. -/
def IsEquilibriumPoint (f g : ℝ → ℝ → ℝ) (xbar ybar : ℝ) : Prop :=
  xbar = f ybar ybar ∧ ybar = g xbar xbar

theorem isEquilibriumPoint_def (f g : ℝ → ℝ → ℝ) (xbar ybar : ℝ) :
    IsEquilibriumPoint f g xbar ybar = (xbar = f ybar ybar ∧ ybar = g xbar xbar) := rfl

@[simp, grind =]
theorem isEquilibriumPoint_iff {f g : ℝ → ℝ → ℝ} {xbar ybar : ℝ} :
    IsEquilibriumPoint f g xbar ybar ↔ xbar = f ybar ybar ∧ ybar = g xbar xbar := Iff.rfl

/-- Step function $f(u, v) = \alpha + u^p / v^p$ of the first equation of Eq. (1.1). -/
noncomputable def stepF (α p u v : ℝ) : ℝ :=
  α + u ^ p / v ^ p

/-- Step function $g(u, v) = \alpha + u^q / v^q$ of the second equation of Eq. (1.1). -/
noncomputable def stepG (α q u v : ℝ) : ℝ :=
  α + u ^ q / v ^ q

/-- Eq. (1.1): `{(x_n, y_n)}_{n=-2}^∞` is a positive solution of the system
$x_{n+1} = \alpha + y_n^p / y_{n-2}^p$, $y_{n+1} = \alpha + x_n^q / x_{n-2}^q$ if
`x n > 0` and `y n > 0` for all `n ≥ -2`, and the recurrence holds for all `n ≥ 0`. -/
def IsPositiveSolution (α p q : ℝ) (x y : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, -2 ≤ n → 0 < x n ∧ 0 < y n) ∧
    (∀ n : ℤ, 0 ≤ n →
      x (n + 1) = α + y n ^ p / y (n - 2) ^ p ∧
        y (n + 1) = α + x n ^ q / x (n - 2) ^ q)

theorem isPositiveSolution_def (α p q : ℝ) (x y : ℤ → ℝ) :
    IsPositiveSolution α p q x y =
      ((∀ n : ℤ, -2 ≤ n → 0 < x n ∧ 0 < y n) ∧
        (∀ n : ℤ, 0 ≤ n →
          x (n + 1) = α + y n ^ p / y (n - 2) ^ p ∧
            y (n + 1) = α + x n ^ q / x (n - 2) ^ q)) := rfl

@[simp, grind =]
theorem isPositiveSolution_iff {α p q : ℝ} {x y : ℤ → ℝ} :
    IsPositiveSolution α p q x y ↔
      (∀ n : ℤ, -2 ≤ n → 0 < x n ∧ 0 < y n) ∧
        (∀ n : ℤ, 0 ≤ n →
          x (n + 1) = α + y n ^ p / y (n - 2) ^ p ∧
            y (n + 1) = α + x n ^ q / x (n - 2) ^ q) := Iff.rfl

/-- Equivalence between `IsPositiveSolution` and `IsGeneralSystemSolution` on `Set.Ioi 0`. -/
theorem isPositiveSolution_iff_isGeneralSystemSolution (α p q : ℝ) (x y : ℤ → ℝ) :
    IsPositiveSolution α p q x y ↔
      IsGeneralSystemSolution (Set.Ioi 0) (stepF α p) (stepG α q) x y := Iff.rfl

/-- Every positive solution of Eq. (1.1) with `α > 0` satisfies `x n > α` and `y n > α`
for all `n ≥ 1`. -/
theorem IsPositiveSolution.gt_alpha {α p q : ℝ} {x y : ℤ → ℝ}
    (hsol : IsPositiveSolution α p q x y) {n : ℤ} (hn : 1 ≤ n) :
    α < x n ∧ α < y n := by
  have hm1 : 0 ≤ n - 1 := by omega
  have hm3 : -2 ≤ n - 1 - 2 := by omega
  obtain ⟨hx_pos, hy_pos⟩ := hsol.1 (n - 1) (by omega)
  obtain ⟨hx_pos3, hy_pos3⟩ := hsol.1 (n - 1 - 2) hm3
  obtain ⟨hrec_x, hrec_y⟩ := hsol.2 (n - 1) hm1
  have hn_eq : n - 1 + 1 = n := by omega
  rw [hn_eq] at hrec_x hrec_y
  have hy_ratio : 0 < y (n - 1) ^ p / y (n - 1 - 2) ^ p :=
    div_pos (Real.rpow_pos_of_pos hy_pos p) (Real.rpow_pos_of_pos hy_pos3 p)
  have hx_ratio : 0 < x (n - 1) ^ q / x (n - 1 - 2) ^ q :=
    div_pos (Real.rpow_pos_of_pos hx_pos q) (Real.rpow_pos_of_pos hx_pos3 q)
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of the positive equilibrium point: for `α, p, q > 0`, a pair `(xbar, ybar)` of
positive real numbers is an equilibrium point of Eq. (1.1) if and only if
`xbar = α + 1` and `ybar = α + 1`. -/
theorem unique_positive_equilibrium {α p q xbar ybar : ℝ}
    (hx : 0 < xbar) (hy : 0 < ybar) :
    IsEquilibriumPoint (stepF α p) (stepG α q) xbar ybar ↔
      xbar = α + 1 ∧ ybar = α + 1 := by
  simp only [isEquilibriumPoint_iff, stepF, stepG]
  have hyp : ybar ^ p ≠ 0 := (Real.rpow_pos_of_pos hy p).ne'
  have hxq : xbar ^ q ≠ 0 := (Real.rpow_pos_of_pos hx q).ne'
  rw [div_self hyp, div_self hxq]

/-- The constant equilibrium sequence `x n = α + 1`, `y n = α + 1` is a positive solution of
Eq. (1.1) whenever `α > 0`. -/
theorem isPositiveSolution_equilibrium {α p q : ℝ} (hα : 0 < α) :
    IsPositiveSolution α p q (fun _ ↦ α + 1) (fun _ ↦ α + 1) := by
  refine ⟨fun _ _ ↦ ⟨by linarith, by linarith⟩, fun _ _ ↦ ?_⟩
  have hpos : 0 < α + 1 := by linarith
  have hp : (α + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hpos p).ne'
  have hq : (α + 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos hpos q).ne'
  exact ⟨by rw [div_self hp], by rw [div_self hq]⟩

/-! ### 2. Constructive trajectory generator from initial values -/

/-- Shifted non-negative-indexed trajectory pair `(u k, v k) = (x (k - 2), y (k - 2))` generated
recursively from initial data `(x_m2, x_m1, x_0, y_m2, y_m1, y_0)`. -/
noncomputable def shiftedSolPair (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x_m2, y_m2)
  | 1 => (x_m1, y_m1)
  | 2 => (x_0, y_0)
  | k + 3 =>
    let prev2 := shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (k + 2)
    let prev0 := shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 k
    (α + prev2.2 ^ p / prev0.2 ^ p, α + prev2.1 ^ q / prev0.1 ^ q)

/-- Canonical first-component sequence `x : ℤ → ℝ` generated from initial values
`(x_m2, x_m1, x_0, y_m2, y_m1, y_0)` for `n ≥ -2` (defaulting to `0` for `n < -2`). -/
noncomputable def solX (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) (n : ℤ) : ℝ :=
  if -2 ≤ n then (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (n + 2).toNat).1 else 0

/-- Canonical second-component sequence `y : ℤ → ℝ` generated from initial values
`(x_m2, x_m1, x_0, y_m2, y_m1, y_0)` for `n ≥ -2` (defaulting to `0` for `n < -2`). -/
noncomputable def solY (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) (n : ℤ) : ℝ :=
  if -2 ≤ n then (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (n + 2).toNat).2 else 0

@[simp]
theorem solX_neg_two (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solX α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (-2) = x_m2 := by
  simp [solX, shiftedSolPair]

@[simp]
theorem solX_neg_one (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solX α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (-1) = x_m1 := by
  simp [solX, shiftedSolPair]

@[simp]
theorem solX_zero (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solX α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 0 = x_0 := by
  simp [solX, shiftedSolPair]

@[simp]
theorem solY_neg_two (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solY α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (-2) = y_m2 := by
  simp [solY, shiftedSolPair]

@[simp]
theorem solY_neg_one (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solY α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (-1) = y_m1 := by
  simp [solY, shiftedSolPair]

@[simp]
theorem solY_zero (α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ) :
    solY α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 0 = y_0 := by
  simp [solY, shiftedSolPair]

private lemma shiftedSolPair_pos {α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ}
    (hα : 0 < α) (hx_m2 : 0 < x_m2) (hx_m1 : 0 < x_m1) (hx_0 : 0 < x_0)
    (hy_m2 : 0 < y_m2) (hy_m1 : 0 < y_m1) (hy_0 : 0 < y_0) (k : ℕ) :
    0 < (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 k).1 ∧
      0 < (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 k).2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨hx_m2, hy_m2⟩
    | 1 => exact ⟨hx_m1, hy_m1⟩
    | 2 => exact ⟨hx_0, hy_0⟩
    | m + 3 =>
      have h2 := ih (m + 2) (by omega)
      have h0 := ih m (by omega)
      simp only [shiftedSolPair]
      have hrx : 0 < (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (m + 2)).2 ^ p /
          (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 m).2 ^ p :=
        div_pos (Real.rpow_pos_of_pos h2.2 p) (Real.rpow_pos_of_pos h0.2 p)
      have hry : 0 < (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 (m + 2)).1 ^ q /
          (shiftedSolPair α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 m).1 ^ q :=
        div_pos (Real.rpow_pos_of_pos h2.1 q) (Real.rpow_pos_of_pos h0.1 q)
      exact ⟨by linarith, by linarith⟩

/-- Existence of positive solutions: for every `α > 0` and any six positive initial values
`x_m2, x_m1, x_0, y_m2, y_m1, y_0 > 0`, `(solX, solY)` is a positive solution of
Eq. (1.1). -/
theorem isPositiveSolution_sol {α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0 : ℝ}
    (hα : 0 < α) (hx_m2 : 0 < x_m2) (hx_m1 : 0 < x_m1) (hx_0 : 0 < x_0)
    (hy_m2 : 0 < y_m2) (hy_m1 : 0 < y_m1) (hy_0 : 0 < y_0) :
    IsPositiveSolution α p q
      (solX α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0) (solY α p q x_m2 x_m1 x_0 y_m2 y_m1 y_0) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [solX, solY, hn, ↓reduceIte]
    exact shiftedSolPair_pos hα hx_m2 hx_m1 hx_0 hy_m2 hy_m1 hy_0 (n + 2).toNat
  · have hn1 : -2 ≤ n + 1 := by omega
    have hnn : -2 ≤ n := by omega
    have hn2 : -2 ≤ n - 2 := by omega
    simp only [solX, solY, hn1, hnn, hn2, ↓reduceIte]
    set k : ℕ := (n - 2 + 2).toNat
    have hk2 : (n + 2).toNat = k + 2 := by omega
    have hk3 : (n + 1 + 2).toNat = k + 3 := by omega
    rw [hk3, hk2]
    simp [shiftedSolPair]

/-- Uniqueness of solutions on `n ≥ -2`: any positive solution `(x, y)` of Eq. (1.1) agrees
with `(solX, solY)` generated from its initial values at `-2, -1, 0` for all `n ≥ -2`. -/
theorem eq_sol_of_isPositiveSolution {α p q : ℝ} {x y : ℤ → ℝ}
    (hsol : IsPositiveSolution α p q x y) {n : ℤ} (hn : -2 ≤ n) :
    x n = solX α p q (x (-2)) (x (-1)) (x 0) (y (-2)) (y (-1)) (y 0) n ∧
      y n = solY α p q (x (-2)) (x (-1)) (x 0) (y (-2)) (y (-1)) (y 0) n := by
  suffices h : ∀ k : ℕ,
      x ((k : ℤ) - 2) =
        (shiftedSolPair α p q (x (-2)) (x (-1)) (x 0) (y (-2)) (y (-1)) (y 0) k).1 ∧
      y ((k : ℤ) - 2) =
        (shiftedSolPair α p q (x (-2)) (x (-1)) (x 0) (y (-2)) (y (-1)) (y 0) k).2 by
    have hk := h (n + 2).toNat
    have heq : ((n + 2).toNat : ℤ) - 2 = n := by omega
    rw [heq] at hk
    simp only [solX, solY, hn, ↓reduceIte]
    exact hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [shiftedSolPair]
    | 1 => simp [shiftedSolPair]
    | 2 => simp [shiftedSolPair]
    | m + 3 =>
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have hrec := hsol.2 (m : ℤ) hm0
      have ih2 := ih (m + 2) (by omega)
      have ih0 := ih m (by omega)
      have idx3 : ((m + 3 : ℕ) : ℤ) - 2 = (m : ℤ) + 1 := by push_cast; ring
      have idx2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
      have idx0 : ((m : ℕ) : ℤ) - 2 = (m : ℤ) - 2 := rfl
      rw [idx2] at ih2
      rw [idx0] at ih0
      rw [idx3, hrec.1, hrec.2, ih2.1, ih2.2, ih0.1, ih0.2]
      simp [shiftedSolPair]

/-! ### 3. Semi-cycles and oscillation about an equilibrium (Definitions 1.2 and 1.3) -/

/-- Definition 1.2 (scalar positive semi-cycle): a contiguous index range starting at `s ≥ -2`
is a positive semi-cycle of `x : ℤ → ℝ` about `xbar` if `x i ≥ xbar` on the string,
`x (s - 1) < xbar` whenever `s > -2`, and `x (m + 1) < xbar` whenever `endIdx = some m`. -/
def IsSeqPosSemiCycle (x : ℤ → ℝ) (xbar : ℝ) (s : ℤ) (endIdx : Option ℤ) : Prop :=
  -2 ≤ s ∧
    (∀ m : ℤ, endIdx = some m → s ≤ m) ∧
    (∀ i : ℤ, s ≤ i → (∀ m : ℤ, endIdx = some m → i ≤ m) → xbar ≤ x i) ∧
    (-2 < s → x (s - 1) < xbar) ∧
    (∀ m : ℤ, endIdx = some m → x (m + 1) < xbar)

/-- Definition 1.2 (scalar negative semi-cycle): a contiguous index range starting at `s ≥ -2`
is a negative semi-cycle of `x : ℤ → ℝ` about `xbar` if `x i < xbar` on the string,
`x (s - 1) ≥ xbar` whenever `s > -2`, and `x (m + 1) ≥ xbar` whenever `endIdx = some m`. -/
def IsSeqNegSemiCycle (x : ℤ → ℝ) (xbar : ℝ) (s : ℤ) (endIdx : Option ℤ) : Prop :=
  -2 ≤ s ∧
    (∀ m : ℤ, endIdx = some m → s ≤ m) ∧
    (∀ i : ℤ, s ≤ i → (∀ m : ℤ, endIdx = some m → i ≤ m) → x i < xbar) ∧
    (-2 < s → xbar ≤ x (s - 1)) ∧
    (∀ m : ℤ, endIdx = some m → xbar ≤ x (m + 1))

/-- Definition 1.2 (joint positive semi-cycle): a string of consecutive pairs
`{(x_s, y_s), ..., (x_m, y_m)}` is a positive semi-cycle if both `{x_s, ..., x_m}` and
`{y_s, ..., y_m}` are positive semi-cycles. -/
def IsPosSemiCycle (x y : ℤ → ℝ) (xbar ybar : ℝ) (s : ℤ) (endIdx : Option ℤ) : Prop :=
  IsSeqPosSemiCycle x xbar s endIdx ∧ IsSeqPosSemiCycle y ybar s endIdx

/-- Definition 1.2 (joint negative semi-cycle): a string of consecutive pairs
`{(x_s, y_s), ..., (x_m, y_m)}` is a negative semi-cycle if both `{x_s, ..., x_m}` and
`{y_s, ..., y_m}` are negative semi-cycles. -/
def IsNegSemiCycle (x y : ℤ → ℝ) (xbar ybar : ℝ) (s : ℤ) (endIdx : Option ℤ) : Prop :=
  IsSeqNegSemiCycle x xbar s endIdx ∧ IsSeqNegSemiCycle y ybar s endIdx

/-- Definition 1.3 (scalar oscillation): a sequence `x : ℤ → ℝ` oscillates about `xbar` if for
every `n₀ : ℕ` there exist `l m : ℕ` with `n₀ ≤ l` and `n₀ ≤ m` such that
`(x l - xbar) * (x m - xbar) ≤ 0`. -/
def SeqOscillatesAbout (x : ℤ → ℝ) (xbar : ℝ) : Prop :=
  ∀ n₀ : ℕ, ∃ l m : ℕ, n₀ ≤ l ∧ n₀ ≤ m ∧ (x l - xbar) * (x m - xbar) ≤ 0

/-- Definition 1.3 (system oscillation): a solution `{(x_n, y_n)}` oscillates about `(xbar, ybar)`
if `x` oscillates about `xbar` or `y` oscillates about `ybar`. -/
def OscillatesAbout (x y : ℤ → ℝ) (xbar ybar : ℝ) : Prop :=
  SeqOscillatesAbout x xbar ∨ SeqOscillatesAbout y ybar

/-! ### 4. Six-dimensional state-space formulation and Jacobian matrix (Definition 1.4) -/

/-- Six-dimensional state transition map $F : (\mathrm{Fin}\,6 \to \mathbb{R}) \to
(\mathrm{Fin}\,6 \to \mathbb{R})$ corresponding to
$U_n = (x_n, x_{n-1}, x_{n-2}, y_n, y_{n-1}, y_{n-2})^T$. -/
noncomputable def stateStepMap (α p q : ℝ) (u : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => α + u 3 ^ p / u 5 ^ p
  | ⟨1, _⟩ => u 0
  | ⟨2, _⟩ => u 1
  | ⟨3, _⟩ => α + u 0 ^ q / u 2 ^ q
  | ⟨4, _⟩ => u 3
  | ⟨5, _⟩ => u 4

/-- Equilibrium state vector $\bar{U} = (\alpha + 1, \dots, \alpha + 1)^T$ in `Fin 6 → ℝ`. -/
def equilibriumVec (α : ℝ) : Fin 6 → ℝ :=
  fun _ ↦ α + 1

@[simp]
theorem equilibriumVec_apply (α : ℝ) (i : Fin 6) : equilibriumVec α i = α + 1 := rfl

/-- Positive state domain `(0, ∞)^6 ⊆ Fin 6 → ℝ` of six consecutive positive values. -/
def positiveStateSet : Set (Fin 6 → ℝ) :=
  {u : Fin 6 → ℝ | ∀ i : Fin 6, 0 < u i}

/-- The equilibrium state `equilibriumVec α` is a fixed point of `stateStepMap α p q` whenever
`α > 0`. -/
theorem stateStepMap_equilibriumVec {α p q : ℝ} (hα : 0 < α) :
    stateStepMap α p q (equilibriumVec α) = equilibriumVec α := by
  have hpos : 0 < α + 1 := by linarith
  have hp : (α + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hpos p).ne'
  have hq : (α + 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos hpos q).ne'
  ext i
  fin_cases i <;> simp [stateStepMap, equilibriumVec, div_self hp, div_self hq]

/-- Pack a solution pair `(x, y)` at step `n : ℤ` into the 6-dimensional state vector
`U_n = (x_n, x_{n-1}, x_{n-2}, y_n, y_{n-1}, y_{n-2})^T`. -/
def stateVecAt (x y : ℤ → ℝ) (n : ℤ) : Fin 6 → ℝ
  | ⟨0, _⟩ => x n
  | ⟨1, _⟩ => x (n - 1)
  | ⟨2, _⟩ => x (n - 2)
  | ⟨3, _⟩ => y n
  | ⟨4, _⟩ => y (n - 1)
  | ⟨5, _⟩ => y (n - 2)

@[simp]
theorem stateVecAt_zero (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 0 = x n := rfl

@[simp]
theorem stateVecAt_one (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 1 = x (n - 1) := rfl

@[simp]
theorem stateVecAt_two (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 2 = x (n - 2) := rfl

@[simp]
theorem stateVecAt_three (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 3 = y n := rfl

@[simp]
theorem stateVecAt_four (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 4 = y (n - 1) := rfl

@[simp]
theorem stateVecAt_five (x y : ℤ → ℝ) (n : ℤ) : stateVecAt x y n 5 = y (n - 2) := rfl

/-- For any positive solution `(x, y)` of Eq. (1.1) and `n ≥ 0`, `stateVecAt x y (n + 1)`
equals `stateStepMap α p q (stateVecAt x y n)`. -/
theorem stateVecAt_succ_eq_stateStepMap {α p q : ℝ} {x y : ℤ → ℝ}
    (hsol : IsPositiveSolution α p q x y) {n : ℤ} (hn : 0 ≤ n) :
    stateVecAt x y (n + 1) = stateStepMap α p q (stateVecAt x y n) := by
  obtain ⟨hx, hy⟩ := hsol.2 n hn
  have hm1 : n + 1 - 2 = n - 1 := by omega
  ext i
  fin_cases i <;> simp [stateVecAt, stateStepMap, hx, hy, hm1]

/-- Iterating `stateStepMap α p q` `k : ℕ` times on `stateVecAt x y 0` produces
`stateVecAt x y k`. -/
theorem iterate_stateStepMap_eq_stateVecAt {α p q : ℝ} {x y : ℤ → ℝ}
    (hsol : IsPositiveSolution α p q x y) (k : ℕ) :
    (stateStepMap α p q)^[k] (stateVecAt x y 0) = stateVecAt x y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ,
      stateVecAt_succ_eq_stateStepMap hsol (Int.natCast_nonneg k)]

/-- Definition 1.4: Jacobian matrix $A = J_F(\bar{x}, \bar{y})$ of the 6-dimensional system
about the equilibrium $(\bar{x}, \bar{y}) = (\alpha + 1, \alpha + 1)$. -/
noncomputable def jacobianAtEquilibrium (α p q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    match i.1, j.1 with
    | 0, 3 => p / (α + 1)
    | 0, 5 => -(p / (α + 1))
    | 1, 0 => 1
    | 2, 1 => 1
    | 3, 0 => q / (α + 1)
    | 3, 2 => -(q / (α + 1))
    | 4, 3 => 1
    | 5, 4 => 1
    | _, _ => 0

theorem jacobianAtEquilibrium_def (α p q : ℝ) :
    jacobianAtEquilibrium α p q =
      Matrix.of fun i j : Fin 6 ↦
        match i.1, j.1 with
        | 0, 3 => p / (α + 1)
        | 0, 5 => -(p / (α + 1))
        | 1, 0 => 1
        | 2, 1 => 1
        | 3, 0 => q / (α + 1)
        | 3, 2 => -(q / (α + 1))
        | 4, 3 => 1
        | 5, 4 => 1
        | _, _ => 0 := rfl

@[simp]
theorem jacobianAtEquilibrium_zero_three (α p q : ℝ) :
    jacobianAtEquilibrium α p q 0 3 = p / (α + 1) := rfl

@[simp]
theorem jacobianAtEquilibrium_zero_five (α p q : ℝ) :
    jacobianAtEquilibrium α p q 0 5 = -(p / (α + 1)) := rfl

@[simp]
theorem jacobianAtEquilibrium_three_zero (α p q : ℝ) :
    jacobianAtEquilibrium α p q 3 0 = q / (α + 1) := rfl

@[simp]
theorem jacobianAtEquilibrium_three_two (α p q : ℝ) :
    jacobianAtEquilibrium α p q 3 2 = -(q / (α + 1)) := rfl

end Papers.arxiv_2108_05534
