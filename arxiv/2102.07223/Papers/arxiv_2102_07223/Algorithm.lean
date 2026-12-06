module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kheirfam, "A new search direction for
   full-Newton step infeasible interior-point method in linear optimization", arXiv:2102.07223v1,
   https://arxiv.org/abs/2102.07223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2102_07223.Preliminaries
public import Papers.arxiv_2102_07223.SearchDirections

/-!
# Full-Newton Step Infeasible Interior-Point Algorithm and Counterexample

This module formalizes the state space, initialization, single-step full-Newton update, iterate
sequence, closed-form barrier and perturbation decay formulas, residual-reduction relations, and
unadjusted complexity formula for the infeasible interior-point method of B. Kheirfam
(`arXiv:2102.07223v1`), together with a concrete `m = 1, n = 4` counterexample to the unadjusted
iteration bound in the paper's main complexity statement, all proved under standard Lean axioms.

## Main declarations

- State space and recurrence:
  `Papers.arxiv_2102_07223.AlgState`,
  `Papers.arxiv_2102_07223.initAlgState`,
  `Papers.arxiv_2102_07223.algNextState`,
  `Papers.arxiv_2102_07223.algNextState_eq_of_isScaledNewtonStep`,
  `Papers.arxiv_2102_07223.algState`,
  `Papers.arxiv_2102_07223.algState_mu`,
  `Papers.arxiv_2102_07223.algState_nu`,
  `Papers.arxiv_2102_07223.algState_mu_eq_nu_mul_sq`,
  `Papers.arxiv_2102_07223.algNextState_primalResidual_eq`,
  `Papers.arxiv_2102_07223.algNextState_dualResidual_eq`.
- Unadjusted complexity bound formula and counterexamples:
  `Papers.arxiv_2102_07223.paperIterBound`,
  `Papers.arxiv_2102_07223.counterexample_paperIterBound_fin4`,
  `Papers.arxiv_2102_07223.exists_counterexample_paperIterBound`,
  `Papers.arxiv_2102_07223.counterexample_paperIterBound_fin4_gt_one`,
  `Papers.arxiv_2102_07223.exists_counterexample_paperIterBound_gt_one`.

## Source correspondence

Corresponds to Section 3 (Algorithm 1, `main.tex`, lines 291–321) and Section 4.4
(`main.tex`, lines 495–512) of `arXiv:2102.07223v1`:
- Algorithm state and initialization (`main.tex`, lines 302–310): `AlgState`, `initAlgState`,
  `initAlgState_primalResidual_eq`, `initAlgState_dualResidual_eq`.
- Main loop step (`main.tex`, lines 311–318): `algNextState`,
  `algNextState_eq_of_isScaledNewtonStep`, `algState`, `algState_mu`, `algState_nu`,
  `algState_mu_eq_nu_mul_sq`, `algNextState_primalResidual_eq`, `algNextState_dualResidual_eq`.
- Unadjusted complexity formula (Theorem 5, `main.tex:505–512`): `paperIterBound`,
  `counterexample_paperIterBound_fin4`, `exists_counterexample_paperIterBound`,
  `counterexample_paperIterBound_fin4_gt_one`, `exists_counterexample_paperIterBound_gt_one`.

## Formalization Notes

In the main complexity statement (Theorem 5, `main.tex:505–512`, `arXiv:2102.07223v1`), the
unadjusted numerator `max {n ξ², ‖r_b⁰‖, ‖r_c⁰‖}` omits the off-central-path proximity factor
`(√n + 4 τ)² = (√n + 1 / 3)²` (and at iteration `0` with `r_b⁰ = 0` and `r_c⁰ = 0`, Algorithm 1
takes a zero Newton step before updating `μ` and `ν`). Consequently, on concrete full-row-rank
`m = 1, n = 4` instances satisfying all standing and local hypotheses of the paper, the formula
`22 n log (max {n ξ², ‖r_b⁰‖, ‖r_c⁰‖} / ε)` can lie strictly in `(0, 1)` (where iterates `0` and
`1` fail to be `ε`-solutions) or strictly in `(1, 2)` (where every iterate `k ≤ 2`, including
iterate `2` after a nonzero Newton step, fails to be an `ε`-solution). These discrepancies are
exhibited and formalized in `counterexample_paperIterBound_fin4`,
`exists_counterexample_paperIterBound`, `counterexample_paperIterBound_fin4_gt_one`, and
`exists_counterexample_paperIterBound_gt_one`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2102_07223

/-! ### 1. Algorithm State, Initialization, and Recurrence -/

section AlgorithmRecurrence

variable {m n : Type*}

/-- Primal–dual iterate, barrier parameter, and perturbation state `(x, y, s, μ, ν)` of the
full-Newton step infeasible interior-point method. -/
@[ext] structure AlgState (m n : Type*) where
  /-- Primal iterate vector `x : n → ℝ`. -/
  x : n → ℝ
  /-- Dual multiplier vector `y : m → ℝ`. -/
  y : m → ℝ
  /-- Dual slack vector `s : n → ℝ`. -/
  s : n → ℝ
  /-- Barrier parameter `μ : ℝ`. -/
  μ : ℝ
  /-- Perturbation parameter `ν : ℝ`. -/
  ν : ℝ

/-- Initial algorithm state `(ξ e, 0, ξ e, ξ², 1)`. -/
@[expose] def initAlgState (m n : Type*) (ξ : ℝ) : AlgState m n :=
  ⟨initX ξ, initY, initS ξ, ξ ^ 2, 1⟩

/-- Definitional unfolding of `initAlgState`. -/
theorem initAlgState_def (m n : Type*) (ξ : ℝ) :
    initAlgState m n ξ = ⟨initX ξ, initY, initS ξ, ξ ^ 2, 1⟩ := rfl

/-- Primal vector component of `initAlgState`. -/
@[simp, grind =] theorem initAlgState_x (m n : Type*) (ξ : ℝ) :
    (initAlgState m n ξ).x = initX ξ := rfl

/-- Dual multiplier component of `initAlgState`. -/
@[simp, grind =] theorem initAlgState_y (m n : Type*) (ξ : ℝ) :
    (initAlgState m n ξ).y = initY := rfl

/-- Dual slack component of `initAlgState`. -/
@[simp, grind =] theorem initAlgState_s (m n : Type*) (ξ : ℝ) :
    (initAlgState m n ξ).s = initS ξ := rfl

/-- Barrier parameter component of `initAlgState`. -/
@[simp, grind =] theorem initAlgState_mu (m n : Type*) (ξ : ℝ) :
    (initAlgState m n ξ).μ = ξ ^ 2 := rfl

/-- Perturbation parameter component of `initAlgState`. -/
@[simp, grind =] theorem initAlgState_nu (m n : Type*) (ξ : ℝ) :
    (initAlgState m n ξ).ν = 1 := rfl

/-- Initial primal residual identity `b - A *ᵥ x⁰ = ν⁰ • r_b⁰`. -/
theorem initAlgState_primalResidual_eq [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ : ℝ) :
    b - A *ᵥ (initAlgState m n ξ).x = (initAlgState m n ξ).ν • rB0 A b ξ := by
  rw [initAlgState_x, initAlgState_nu, one_smul, rB0_def]

/-- Initial dual residual identity `c - Aᵀ *ᵥ y⁰ - s⁰ = ν⁰ • r_c⁰`. -/
theorem initAlgState_dualResidual_eq [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ξ : ℝ) :
    c - Aᵀ *ᵥ (initAlgState m n ξ).y - (initAlgState m n ξ).s =
      (initAlgState m n ξ).ν • rC0 c ξ := by
  rw [initAlgState_y, initAlgState_s, initAlgState_nu, one_smul, initY_def, Matrix.mulVec_zero,
    sub_zero, rC0_def]

/-- Single main iteration of the full-Newton step infeasible interior-point method: advances the
primal–dual triple via `fullNewtonIterate` and scales `μ` and `ν` by `1 - θ`. -/
@[expose]
noncomputable def algNextState [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ θ : ℝ) (st : AlgState m n) : AlgState m n :=
  let nxt := fullNewtonIterate A st.x st.y st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ
  ⟨nxt.1, nxt.2.1, nxt.2.2, (1 - θ) * st.μ, (1 - θ) * st.ν⟩

/-- Definitional unfolding of `algNextState`. -/
theorem algNextState_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ θ : ℝ) (st : AlgState m n) :
    algNextState A b c ξ θ st =
      let nxt := fullNewtonIterate A st.x st.y st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ
      ⟨nxt.1, nxt.2.1, nxt.2.2, (1 - θ) * st.μ, (1 - θ) * st.ν⟩ := rfl

/-- Primal vector component of `algNextState`. -/
@[simp, grind =] theorem algNextState_x [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (st : AlgState m n) :
    (algNextState A b c ξ θ st).x =
      (fullNewtonIterate A st.x st.y st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ).1 := rfl

/-- Dual multiplier component of `algNextState`. -/
@[simp, grind =] theorem algNextState_y [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (st : AlgState m n) :
    (algNextState A b c ξ θ st).y =
      (fullNewtonIterate A st.x st.y st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ).2.1 := rfl

/-- Dual slack component of `algNextState`. -/
@[simp, grind =] theorem algNextState_s [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (st : AlgState m n) :
    (algNextState A b c ξ θ st).s =
      (fullNewtonIterate A st.x st.y st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ).2.2 := rfl

/-- Barrier parameter component of `algNextState`. -/
@[simp, grind =] theorem algNextState_mu [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (st : AlgState m n) :
    (algNextState A b c ξ θ st).μ = (1 - θ) * st.μ := rfl

/-- Perturbation parameter component of `algNextState`. -/
@[simp, grind =] theorem algNextState_nu [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (st : AlgState m n) :
    (algNextState A b c ξ θ st).ν = (1 - θ) * st.ν := rfl

/-- Primal residual reduction for a single step of `algNextState` under full row rank and strict
positivity of `st.x`, `st.s`, and `st.μ`. -/
theorem algNextState_primalResidual_eq [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    (c : n → ℝ) {ξ θ : ℝ} {st : AlgState m n} (hA : A.HasFullRowRank)
    (hx : ∀ j, 0 < st.x j) (hs : ∀ j, 0 < st.s j) (hμ : 0 < st.μ)
    (hb : b - A *ᵥ st.x = st.ν • rB0 A b ξ) :
    b - A *ᵥ (algNextState A b c ξ θ st).x = (algNextState A b c ξ θ st).ν • rB0 A b ξ := by
  rw [algNextState_x, fullNewtonIterate_fst, algNextState_nu]
  exact nextIterate_primalResidual_eq
    (newtonStep_spec hA hx hs hμ (rB0 A b ξ) (rC0 c ξ) θ st.ν) hb

/-- Dual residual reduction for a single step of `algNextState` under full row rank and strict
positivity of `st.x`, `st.s`, and `st.μ`. -/
theorem algNextState_dualResidual_eq [Fintype m] [Fintype n] {A : Matrix m n ℝ} (b : m → ℝ)
    {c : n → ℝ} {ξ θ : ℝ} {st : AlgState m n} (hA : A.HasFullRowRank)
    (hx : ∀ j, 0 < st.x j) (hs : ∀ j, 0 < st.s j) (hμ : 0 < st.μ)
    (hc : c - Aᵀ *ᵥ st.y - st.s = st.ν • rC0 c ξ) :
    c - Aᵀ *ᵥ (algNextState A b c ξ θ st).y - (algNextState A b c ξ θ st).s =
      (algNextState A b c ξ θ st).ν • rC0 c ξ := by
  rw [algNextState_y, algNextState_s, fullNewtonIterate_snd_fst, fullNewtonIterate_snd_snd,
    algNextState_nu]
  exact nextIterate_dualResidual_eq
    (newtonStep_spec hA hx hs hμ (rB0 A b ξ) (rC0 c ξ) θ st.ν) hc

/-- Iterate sequence generated by the full-Newton step infeasible interior-point method starting
from `initAlgState m n ξ`. -/
@[expose]
noncomputable def algState [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ θ : ℝ) : ℕ → AlgState m n
  | 0 => initAlgState m n ξ
  | k + 1 => algNextState A b c ξ θ (algState A b c ξ θ k)

/-- Initial iterate at step `0`. -/
@[simp, grind =] theorem algState_zero [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) :
    algState A b c ξ θ 0 = initAlgState m n ξ := rfl

/-- Successor iterate at step `k + 1`. -/
@[simp, grind =] theorem algState_succ [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (k : ℕ) :
    algState A b c ξ θ (k + 1) = algNextState A b c ξ θ (algState A b c ξ θ k) := rfl

/-- Closed-form barrier parameter formula `(algState A b c ξ θ k).μ = (1 - θ) ^ k * ξ ^ 2`. -/
@[simp] theorem algState_mu [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ θ : ℝ) (k : ℕ) :
    (algState A b c ξ θ k).μ = (1 - θ) ^ k * ξ ^ 2 := by
  induction k with
  | zero => rw [algState_zero, initAlgState_mu, pow_zero, one_mul]
  | succ k ih => rw [algState_succ, algNextState_mu, ih, pow_succ']; ring

/-- Closed-form perturbation parameter formula `(algState A b c ξ θ k).ν = (1 - θ) ^ k`. -/
@[simp] theorem algState_nu [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ θ : ℝ) (k : ℕ) :
    (algState A b c ξ θ k).ν = (1 - θ) ^ k := by
  induction k with
  | zero => rw [algState_zero, initAlgState_nu, pow_zero]
  | succ k ih => rw [algState_succ, algNextState_nu, ih, pow_succ']

/-- Proportionality relation `(algState A b c ξ θ k).μ = (algState A b c ξ θ k).ν * ξ ^ 2`. -/
theorem algState_mu_eq_nu_mul_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ : ℝ) (k : ℕ) :
    (algState A b c ξ θ k).μ = (algState A b c ξ θ k).ν * ξ ^ 2 := by
  rw [algState_mu, algState_nu]

/-- Strict positivity of `(algState A b c ξ θ k).ν` when `θ < 1`. -/
theorem algState_nu_pos [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ξ : ℝ) {θ : ℝ} (hθ : θ < 1) (k : ℕ) :
    0 < (algState A b c ξ θ k).ν := by
  rw [algState_nu]
  exact pow_pos (sub_pos.mpr hθ) k

/-- Strict positivity of `(algState A b c ξ θ k).μ` when `0 < ξ` and `θ < 1`. -/
theorem algState_mu_pos [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {ξ θ : ℝ} (hξ : 0 < ξ) (hθ : θ < 1) (k : ℕ) :
    0 < (algState A b c ξ θ k).μ := by
  rw [algState_mu]
  exact mul_pos (pow_pos (sub_pos.mpr hθ) k) (sq_pos_of_pos hξ)

/-- Under full row rank of `A` and strict positivity of `st.x`, `st.s`, and `st.μ`, any
solution `(dxScaled, dy, dsScaled)` of the scaled Newton system `(16)`–`(18)` (`IsScaledNewtonStep`)
determines the single-step update `algNextState` via the back-transformation `(15)`
`Δx = x d_x / v`, `Δs = s d_s / v` (Algorithm 1). -/
theorem algNextState_eq_of_isScaledNewtonStep [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (b : m → ℝ) (c : n → ℝ) {ξ θ : ℝ} {st : AlgState m n}
    (hA : A.HasFullRowRank) (hx : ∀ j, 0 < st.x j) (hs : ∀ j, 0 < st.s j)
    (hμ : 0 < st.μ) {dxScaled : n → ℝ} {dy : m → ℝ} {dsScaled : n → ℝ}
    (hstep : IsScaledNewtonStep A st.x st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ
      dxScaled dy dsScaled) :
    let v := scaledV st.x st.s st.μ
    algNextState A b c ξ θ st =
      ⟨st.x + (fun j ↦ st.x j * dxScaled j / v j), st.y + dy,
        st.s + (fun j ↦ st.s j * dsScaled j / v j), (1 - θ) * st.μ, (1 - θ) * st.ν⟩ := by
  have hunred : IsNewtonStep A st.x st.s (rB0 A b ξ) (rC0 c ξ) θ st.ν st.μ
      (fun j ↦ st.x j * dxScaled j / scaledV st.x st.s st.μ j) dy
      (fun j ↦ st.s j * dsScaled j / scaledV st.x st.s st.μ j) :=
    (isNewtonStep_iff_backTransformed_isScaledNewtonStep hx hs hμ).mpr
      ⟨dxScaled, dsScaled, hstep, rfl, rfl⟩
  rw [algNextState_def, fullNewtonIterate_def,
    newtonStep_eq_of_isNewtonStep hA hx hs hμ hunred]

end AlgorithmRecurrence

/-! ### 2. Unadjusted Complexity Bound and Standing-Assumption-Compliant Counterexample -/

section ComplexityCounterexample

/-- Unadjusted iteration complexity formula `22 n log (max {n ξ², ‖r_b⁰‖, ‖r_c⁰‖} / ε)` using the
unscaled initial duality-and-residual maximum. -/
@[expose]
noncomputable def paperIterBound {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) : ℝ :=
  22 * (Fintype.card n : ℝ) *
    Real.log (max ((Fintype.card n : ℝ) * ξ ^ 2)
      (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
        (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε)

/-- Definitional unfolding of `paperIterBound`. -/
theorem paperIterBound_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) :
    paperIterBound A b c ξ ε =
      22 * (Fintype.card n : ℝ) *
        Real.log (max ((Fintype.card n : ℝ) * ξ ^ 2)
          (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
            (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε) := rfl

/-- Concrete `m = 1, n = 4` full-row-rank linear program satisfying every standing and local
hypothesis of the infeasible interior-point method, yet for which the unadjusted bound
`paperIterBound` lies in `(0, 1)` (giving floor `0` and ceiling `1`) while neither iterate `0`
nor iterate `1` is an `ε`-solution. -/
theorem counterexample_paperIterBound_fin4 :
    let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
    let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let ξ : ℝ := (1 : ℝ)
    let ε : ℝ := (99 / 25 : ℝ)
    let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
    let xStar : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let yStar : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let sStar : Fin 4 → ℝ := fun _ ↦ (0 : ℝ)
    4 ≤ Fintype.card (Fin 4) ∧
      A.HasFullRowRank ∧
      0 < ξ ∧ 0 < ε ∧
      (∃ x, LinearProgramming.IsPrimalFeasible A b x) ∧
      (∃ y s, IsDualSlackFeasible A c y s) ∧
      LinearProgramming.IsPrimalOptimal A b c xStar ∧
      IsDualSlackOptimal A b c yStar sStar ∧
      ‖(xStar, sStar)‖ ≤ ξ ∧
      0 < paperIterBound A b c ξ ε ∧
      paperIterBound A b c ξ ε < 1 ∧
      Nat.floor (paperIterBound A b c ξ ε) = 0 ∧
      Nat.ceil (paperIterBound A b c ξ ε) = 1 ∧
      ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
        ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
          ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
              (algState A b c ξ θ k).s := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
  let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
  let ξ : ℝ := (1 : ℝ)
  let ε : ℝ := (99 / 25 : ℝ)
  let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
  let xStar : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
  let yStar : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let sStar : Fin 4 → ℝ := fun _ ↦ (0 : ℝ)
  have hCard : 4 ≤ Fintype.card (Fin 4) := by simp
  have hRank : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro v
    refine ⟨fun i ↦ if i = 0 then v 0 else 0, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [A, Matrix.mulVec, dotProduct]
  have hξ : 0 < ξ := by norm_num [ξ]
  have hε : 0 < ε := by norm_num [ε]
  have hxMul : A *ᵥ xStar = b := by
    ext i
    simp [A, b, xStar, Matrix.mulVec, dotProduct]
  have hxFeas : LinearProgramming.IsPrimalFeasible A b xStar :=
    LinearProgramming.isPrimalFeasible_iff.mpr ⟨hxMul, fun _ ↦ zero_le_one⟩
  have hyMul : Aᵀ *ᵥ yStar = c := by
    ext j
    simp [A, c, yStar, Matrix.mulVec, dotProduct]
  have hyFeas : LinearProgramming.IsDualFeasible A c yStar :=
    LinearProgramming.isDualFeasible_iff.mpr fun j ↦ by rw [hyMul]
  have hDualSlackEq : sStar = LinearProgramming.dualSlack A c yStar := by
    ext j
    rw [LinearProgramming.dualSlack_apply, hyMul]
    simp [sStar, c]
  have hCS : ∀ j, LinearProgramming.dualSlack A c yStar j * xStar j = 0 := fun j ↦ by
    rw [← hDualSlackEq]
    simp [sStar]
  have hxOpt : LinearProgramming.IsPrimalOptimal A b c xStar :=
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hCS
  have hyOpt : LinearProgramming.IsDualOptimal A b c yStar :=
    LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hCS
  have hsOpt : IsDualSlackOptimal A b c yStar sStar :=
    isDualSlackOptimal_iff_isDualOptimal.mpr ⟨hDualSlackEq, hyOpt⟩
  have hP : ∃ x, LinearProgramming.IsPrimalFeasible A b x := ⟨xStar, hxFeas⟩
  have hD : ∃ y s, IsDualSlackFeasible A c y s := ⟨yStar, sStar, hsOpt.isDualSlackFeasible⟩
  have hNorm : ‖(xStar, sStar)‖ ≤ ξ :=
    (norm_pair_le_iff_box hξ.le hxFeas hsOpt.isDualSlackFeasible).mpr
      ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hInitX : initX ξ = xStar := by
    ext j
    rw [initX_apply]
  have hrB0 : rB0 A b ξ = 0 := by
    ext i
    rw [rB0_apply, hInitX, hxMul, Pi.zero_apply, sub_self]
  have hrC0 : rC0 c ξ = 0 := by
    ext j
    rw [rC0_apply, Pi.zero_apply]
    simp [c, ξ]
  have hBoundEq : paperIterBound A b c ξ ε = 88 * Real.log (100 / 99) := by
    rw [paperIterBound_def, hrB0, hrC0, Optimization.InteriorPoint.vecNorm_zero]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ξ, ε]
    norm_num
  have hBoundPos : 0 < paperIterBound A b c ξ ε := by
    rw [hBoundEq]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hBoundLtOne : paperIterBound A b c ξ ε < 1 := by
    rw [hBoundEq]
    have hlogLt : Real.log (100 / 99 : ℝ) < 100 / 99 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    linarith
  have hFloor : Nat.floor (paperIterBound A b c ξ ε) = 0 :=
    Nat.floor_eq_zero.mpr hBoundLtOne
  have hCeil : Nat.ceil (paperIterBound A b c ξ ε) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using hBoundPos, by simpa using hBoundLtOne.le⟩
  have hScaledV : scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (ξ ^ 2) = 1 := by
    ext j
    rw [scaledV_apply, initX_apply, initS_apply, Pi.one_apply]
    simp [ξ]
  have hNewtonZero : IsNewtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ 1 (ξ ^ 2) 0 0 0 := by
    rw [isNewtonStep_iff]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · rw [hrB0, smul_zero, Matrix.mulVec_zero]
    · rw [hrC0, smul_zero, Matrix.mulVec_zero, add_zero]
    · rw [hScaledV, pvVec_one]
      simp
  have hxPos0 : ∀ j : Fin 4, 0 < initX ξ j := fun j ↦ by rw [initX_apply]; exact hξ
  have hsPos0 : ∀ j : Fin 4, 0 < initS ξ j := fun j ↦ by rw [initS_apply]; exact hξ
  have hμPos0 : 0 < ξ ^ 2 := sq_pos_of_pos hξ
  have hStepEq : newtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ 1 (ξ ^ 2) = (0, 0, 0) :=
    newtonStep_eq_of_isNewtonStep hRank hxPos0 hsPos0 hμPos0 hNewtonZero
  have hDotInit : (initX ξ : Fin 4 → ℝ) ⬝ᵥ initS ξ = 4 := by
    simp [dotProduct, initX_apply, initS_apply, ξ]
  have hkFail : ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
      ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
        ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
            (algState A b c ξ θ k).s := by
    intro k hk
    rw [hCeil] at hk
    have hkLe : k ≤ 1 := by exact_mod_cast hk
    have hxEq : (algState A b c ξ θ k).x = initX ξ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkLe with rfl | rfl
      · rw [algState_zero, initAlgState_x]
      · rw [algState_succ, algNextState_x, fullNewtonIterate_fst, algState_zero, initAlgState_x,
          initAlgState_s, initAlgState_nu, initAlgState_mu, hStepEq, add_zero]
    have hsEq : (algState A b c ξ θ k).s = initS ξ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkLe with rfl | rfl
      · rw [algState_zero, initAlgState_s]
      · rw [algState_succ, algNextState_s, fullNewtonIterate_snd_snd, algState_zero,
          initAlgState_x, initAlgState_s, initAlgState_nu, initAlgState_mu, hStepEq, add_zero]
    have hDotGt : ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s := by
      rw [hxEq, hsEq, hDotInit]
      norm_num [ε]
    refine ⟨hDotGt, fun hEps ↦ ?_⟩
    have hGap := (residualGapMax_le_iff.mp (isEpsSolution_iff.mp hEps).2.2).1
    linarith
  exact ⟨hCard, hRank, hξ, hε, hP, hD, hxOpt, hsOpt, hNorm, hBoundPos, hBoundLtOne,
    hFloor, hCeil, hkFail⟩

/-- Existential refutation of the unadjusted iteration bound: there exist dimensions `m, n` with
`4 ≤ n`, a full-row-rank linear program `(A, b, c)`, primal–dual optimal solutions `(xStar, yStar,
sStar)` with `‖(xStar, sStar)‖ ≤ ξ`, `0 < ξ`, `0 < ε`, and `θ = 1 / (22 n)` satisfying every
standing and local assumption of the method, while `paperIterBound A b c ξ ε` lies strictly in
`(0, 1)` (floor `0`, ceiling `1`) and no iterate `k ≤ Nat.ceil (paperIterBound A b c ξ ε)` is an
`ε`-solution. -/
theorem exists_counterexample_paperIterBound :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (ξ ε θ : ℝ) (xStar : Fin n → ℝ) (yStar : Fin m → ℝ) (sStar : Fin n → ℝ),
      4 ≤ Fintype.card (Fin n) ∧
        A.HasFullRowRank ∧
        0 < ξ ∧ 0 < ε ∧
        θ = 1 / (22 * (Fintype.card (Fin n) : ℝ)) ∧
        (∃ x, LinearProgramming.IsPrimalFeasible A b x) ∧
        (∃ y s, IsDualSlackFeasible A c y s) ∧
        LinearProgramming.IsPrimalOptimal A b c xStar ∧
        IsDualSlackOptimal A b c yStar sStar ∧
        ‖(xStar, sStar)‖ ≤ ξ ∧
        0 < paperIterBound A b c ξ ε ∧
        paperIterBound A b c ξ ε < 1 ∧
        Nat.floor (paperIterBound A b c ξ ε) = 0 ∧
        Nat.ceil (paperIterBound A b c ξ ε) = 1 ∧
        ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
          ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
            ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
                (algState A b c ξ θ k).s := by
  have hc := counterexample_paperIterBound_fin4
  dsimp only at hc
  refine ⟨1, 4, Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ (4 : ℝ), fun _ ↦ (1 : ℝ),
    (1 : ℝ), (99 / 25 : ℝ), (1 / (22 * (Fintype.card (Fin 4) : ℝ))),
    fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ),
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, rfl, hc.2.2.2.2⟩

/-- Stronger `m = 1, n = 4` full-row-rank counterexample satisfying every standing and local
hypothesis of the infeasible interior-point method, for which `paperIterBound` lies strictly in
`(1, 2)` (giving floor `1 ≥ 1` and ceiling `2`), yet every iterate `k ≤ 2` — including iterate `2`
after a nonzero full-Newton step — fails to be an `ε`-solution. -/
theorem counterexample_paperIterBound_fin4_gt_one :
    let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
    let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let ξ : ℝ := (1 : ℝ)
    let ε : ℝ := (7909 / 2000 : ℝ)
    let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
    let xStar : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let yStar : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let sStar : Fin 4 → ℝ := fun _ ↦ (0 : ℝ)
    4 ≤ Fintype.card (Fin 4) ∧
      A.HasFullRowRank ∧
      0 < ξ ∧ 0 < ε ∧
      (∃ x, LinearProgramming.IsPrimalFeasible A b x) ∧
      (∃ y s, IsDualSlackFeasible A c y s) ∧
      LinearProgramming.IsPrimalOptimal A b c xStar ∧
      IsDualSlackOptimal A b c yStar sStar ∧
      ‖(xStar, sStar)‖ ≤ ξ ∧
      1 < paperIterBound A b c ξ ε ∧
      paperIterBound A b c ξ ε < 2 ∧
      Nat.floor (paperIterBound A b c ξ ε) = 1 ∧
      Nat.ceil (paperIterBound A b c ξ ε) = 2 ∧
      ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
        ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
          ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
              (algState A b c ξ θ k).s := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
  let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
  let ξ : ℝ := (1 : ℝ)
  let ε : ℝ := (7909 / 2000 : ℝ)
  let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
  let xStar : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
  let yStar : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let sStar : Fin 4 → ℝ := fun _ ↦ (0 : ℝ)
  have hBase := counterexample_paperIterBound_fin4
  dsimp only at hBase
  obtain ⟨hCard, hRank, hξ, _, hP, hD, hxOpt, hsOpt, hNorm, _⟩ := hBase
  have hε : 0 < ε := by norm_num [ε]
  have hxMul : A *ᵥ xStar = b := by
    ext i
    simp [A, b, xStar, Matrix.mulVec, dotProduct]
  have hInitX : initX ξ = xStar := by
    ext j
    rw [initX_apply]
  have hrB0 : rB0 A b ξ = 0 := by
    ext i
    rw [rB0_apply, hInitX, hxMul, Pi.zero_apply, sub_self]
  have hrC0 : rC0 c ξ = 0 := by
    ext j
    rw [rC0_apply, Pi.zero_apply]
    simp [c, ξ]
  have hBoundEq : paperIterBound A b c ξ ε = 88 * Real.log (8000 / 7909) := by
    rw [paperIterBound_def, hrB0, hrC0, Optimization.InteriorPoint.vecNorm_zero]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ξ, ε]
    norm_num
  have hBoundGtOne : 1 < paperIterBound A b c ξ ε := by
    rw [hBoundEq]
    have hexp : (87 / 88 : ℝ) ≤ Real.exp (-1 / 88 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 88 : ℝ)]
    have hlog1 : Real.log (87 / 88 : ℝ) ≤ -1 / 88 := by
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp
    have hlogInv : Real.log (87 / 88 : ℝ) = -Real.log (88 / 87 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    have hlog2 : (1 / 88 : ℝ) ≤ Real.log (88 / 87 : ℝ) := by linarith
    have hlog3 : Real.log (88 / 87 : ℝ) < Real.log (8000 / 7909 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hBoundLtTwo : paperIterBound A b c ξ ε < 2 := by
    rw [hBoundEq]
    have hlogLt : Real.log (8000 / 7909 : ℝ) < 8000 / 7909 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    linarith
  have hFloor : Nat.floor (paperIterBound A b c ξ ε) = 1 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by simpa using hBoundGtOne.le,
      by norm_num; exact hBoundLtTwo⟩
  have hCeil : Nat.ceil (paperIterBound A b c ξ ε) = 2 :=
    (Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)).mpr
      ⟨by simpa using hBoundGtOne, by simpa using hBoundLtTwo.le⟩
  have hxPos0 : ∀ j : Fin 4, 0 < initX ξ j := fun j ↦ by rw [initX_apply]; exact hξ
  have hsPos0 : ∀ j : Fin 4, 0 < initS ξ j := fun j ↦ by rw [initS_apply]; exact hξ
  have hμPos0 : 0 < ξ ^ 2 := sq_pos_of_pos hξ
  have hScaledV0 : scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (ξ ^ 2) = 1 := by
    ext j
    rw [scaledV_apply, initX_apply, initS_apply, Pi.one_apply]
    simp [ξ]
  have hNewtonZero : IsNewtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ 1 (ξ ^ 2) 0 0 0 := by
    rw [isNewtonStep_iff]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · rw [hrB0, smul_zero, Matrix.mulVec_zero]
    · rw [hrC0, smul_zero, Matrix.mulVec_zero, add_zero]
    · rw [hScaledV0, pvVec_one]
      simp
  have hStep0Eq : newtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ 1 (ξ ^ 2) = (0, 0, 0) :=
    newtonStep_eq_of_isNewtonStep hRank hxPos0 hsPos0 hμPos0 hNewtonZero
  have hx1 : (algState A b c ξ θ 1).x = initX ξ := by
    rw [algState_succ, algNextState_x, fullNewtonIterate_fst, algState_zero, initAlgState_x,
      initAlgState_s, initAlgState_nu, initAlgState_mu, hStep0Eq, add_zero]
  have hs1 : (algState A b c ξ θ 1).s = initS ξ := by
    rw [algState_succ, algNextState_s, fullNewtonIterate_snd_snd, algState_zero, initAlgState_x,
      initAlgState_s, initAlgState_nu, initAlgState_mu, hStep0Eq, add_zero]
  have hμ1 : (algState A b c ξ θ 1).μ = 87 / 88 := by
    rw [algState_mu]
    simp only [Fintype.card_fin, Nat.cast_ofNat, ξ, θ]
    norm_num
  have hν1 : (algState A b c ξ θ 1).ν = 87 / 88 := by
    rw [algState_nu]
    simp only [Fintype.card_fin, Nat.cast_ofNat, θ]
    norm_num
  have hNewton1 : IsNewtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ (87 / 88) (87 / 88) 0 (fun _ ↦ 1 / 89) (fun _ ↦ -1 / 89) := by
    rw [isNewtonStep_iff]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · rw [hrB0, smul_zero, Matrix.mulVec_zero]
    · rw [hrC0, smul_zero]
      ext j
      simp [A, Matrix.mulVec, dotProduct]
      norm_num
    · have hvjSq : scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88) j ^ 2 = 88 / 87 := by
        rw [scaledV_apply, Real.sq_sqrt (by norm_num [initX_apply, initS_apply, ξ])]
        norm_num [initX_apply, initS_apply, ξ]
      have hRhs : scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88) j *
          pvVec (scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88)) j =
          (scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88) j ^ 2 -
            (scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88) j ^ 2) ^ 2) /
            (2 * scaledV (initX ξ : Fin 4 → ℝ) (initS ξ) (87 / 88) j ^ 2 - 1) := by
        rw [pvVec_apply]
        ring
      rw [hRhs, hvjSq]
      norm_num [initX_apply, initS_apply, ξ]
  have hStep1Eq : newtonStep A (initX ξ) (initS ξ) (rB0 A b ξ) (rC0 c ξ)
      θ (87 / 88) (87 / 88) = (0, fun _ ↦ 1 / 89, fun _ ↦ -1 / 89) :=
    newtonStep_eq_of_isNewtonStep hRank hxPos0 hsPos0 (by norm_num) hNewton1
  have hx2 : (algState A b c ξ θ 2).x = initX ξ := by
    rw [algState_succ, algNextState_x, fullNewtonIterate_fst, hx1, hs1, hν1, hμ1, hStep1Eq,
      add_zero]
  have hs2 : (algState A b c ξ θ 2).s = fun _ ↦ 88 / 89 := by
    rw [algState_succ, algNextState_s, fullNewtonIterate_snd_snd, hx1, hs1, hν1, hμ1, hStep1Eq]
    ext j
    simp only [Pi.add_apply, initS_apply, ξ]
    norm_num
  have hDotInit : (initX ξ : Fin 4 → ℝ) ⬝ᵥ initS ξ = 4 := by
    simp [dotProduct, initX_apply, initS_apply, ξ]
  have hDot2 : (algState A b c ξ θ 2).x ⬝ᵥ (algState A b c ξ θ 2).s = 352 / 89 := by
    rw [hx2, hs2]
    simp [dotProduct, initX_apply, ξ]
    norm_num
  have hkFail : ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
      ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
        ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
            (algState A b c ξ θ k).s := by
    intro k hk
    rw [hCeil] at hk
    have hkLe : k ≤ 2 := by exact_mod_cast hk
    have hDotGt : ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s := by
      rcases k with _ | _ | _ | k
      · rw [algState_zero, initAlgState_x, initAlgState_s, hDotInit]
        norm_num [ε]
      · rw [hx1, hs1, hDotInit]
        norm_num [ε]
      · rw [hDot2]
        norm_num [ε]
      · omega
    refine ⟨hDotGt, fun hEps ↦ ?_⟩
    have hGap := (residualGapMax_le_iff.mp (isEpsSolution_iff.mp hEps).2.2).1
    linarith
  exact ⟨hCard, hRank, hξ, hε, hP, hD, hxOpt, hsOpt, hNorm, hBoundGtOne, hBoundLtTwo,
    hFloor, hCeil, hkFail⟩

/-- Existential multi-step refutation of the unadjusted iteration bound: there exist dimensions
`m, n` with `4 ≤ n`, a full-row-rank linear program `(A, b, c)`, primal–dual optimal solutions
`(xStar, yStar, sStar)` with `‖(xStar, sStar)‖ ≤ ξ`, `0 < ξ`, `0 < ε`, and `θ = 1 / (22 n)`
satisfying every standing and local assumption of the method, while `paperIterBound A b c ξ ε`
lies strictly in `(1, 2)` (floor `1`, ceiling `2`) and no iterate
`k ≤ Nat.ceil (paperIterBound A b c ξ ε)` is an `ε`-solution. -/
theorem exists_counterexample_paperIterBound_gt_one :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (ξ ε θ : ℝ) (xStar : Fin n → ℝ) (yStar : Fin m → ℝ) (sStar : Fin n → ℝ),
      4 ≤ Fintype.card (Fin n) ∧
        A.HasFullRowRank ∧
        0 < ξ ∧ 0 < ε ∧
        θ = 1 / (22 * (Fintype.card (Fin n) : ℝ)) ∧
        (∃ x, LinearProgramming.IsPrimalFeasible A b x) ∧
        (∃ y s, IsDualSlackFeasible A c y s) ∧
        LinearProgramming.IsPrimalOptimal A b c xStar ∧
        IsDualSlackOptimal A b c yStar sStar ∧
        ‖(xStar, sStar)‖ ≤ ξ ∧
        1 < paperIterBound A b c ξ ε ∧
        paperIterBound A b c ξ ε < 2 ∧
        Nat.floor (paperIterBound A b c ξ ε) = 1 ∧
        Nat.ceil (paperIterBound A b c ξ ε) = 2 ∧
        ∀ k : ℕ, (k : ℝ) ≤ Nat.ceil (paperIterBound A b c ξ ε) →
          ε < (algState A b c ξ θ k).x ⬝ᵥ (algState A b c ξ θ k).s ∧
            ¬ IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
                (algState A b c ξ θ k).s := by
  have hc := counterexample_paperIterBound_fin4_gt_one
  dsimp only at hc
  refine ⟨1, 4, Matrix.of fun _ _ ↦ (1 : ℝ), fun _ ↦ (4 : ℝ), fun _ ↦ (1 : ℝ),
    (1 : ℝ), (7909 / 2000 : ℝ), (1 / (22 * (Fintype.card (Fin 4) : ℝ))),
    fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ),
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, rfl, hc.2.2.2.2⟩

end ComplexityCounterexample

end Papers.arxiv_2102_07223
