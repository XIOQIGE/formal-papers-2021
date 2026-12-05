/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extra Gradient AMSGrad (AMSGrad-EG): Definitions and Appendix A Lemmas

Algorithm 1 (`\ref{alg-amsgradeg}`) and Appendix A lemmas (`\ref{lemma-amsgrad-1}` through
`\ref{lemma-amsgrad-5}`) from Dou and Li (`arXiv:2109.14213v1`), *On the One-sided Convergence of
Adam-type Algorithms in Non-convex Non-concave Min-max Optimization*:

1. **Algorithm 1 (`amsgradMom`, `amsgradVel`, `amsgradH`, `amsgradEGIter`, `amsgradEGShadow`)**:
   explicit recursive momentum, coordinatewise non-decreasing second-moment velocity, diagonal
   preconditioners `H_t = δ I + Diag(√v_t)` and `Ĥ_t = δ I + Diag(√v̂_t)`, shadow iterates `ẑ_t`,
   main iterates `z_t`, and deterministic exact-gradient specializations `amsgradEGDetState` /
   `amsgradEGDetIter` / `amsgradEGDetShadow`.
2. **Appendix A lemmas (`lemma_amsgrad_1` through `lemma_amsgrad_5`)**:
   - `lemma_amsgrad_1`: uniform bounds `‖m_t‖ ≤ G`, `‖m̂_t‖ ≤ G`, `0 ≤ v_{t,i} ≤ v̂_{t,i} ≤ G²`,
     and monotonicity `δ I ⪯ H_t ⪯ Ĥ_t ⪯ H_{t+1} ⪯ (δ + G) I`.
   - `lemma_amsgrad_2_eq` and `lemma_amsgrad_2`: three-point diagonal quadratic identity and
     repaired upper bound including the shadow displacement `‖ẑ_t - z_{t-1}‖ ≤ η G / δ`.
   - `lemma_amsgrad_3`: bound on `‖ẑ_t - z_t‖_{Ĥ_t}²`.
   - `lemma_amsgrad_4`: repaired telescoping sum bound `≤ 4 d D² (δ + G)` (for `‖z_t - z*‖ ≤ 2 D`).
   - `lemma_amsgrad_5`: inverse-preconditioner difference bound `≤ d G² (δ + G) / δ²`.

## Source correspondence

- `main.tex:110-128` (``), `main.tex:312-320` (``):
  `amsgradMom`, `amsgradVel`, `amsgradH`, `amsgradEGIter`, `amsgradEGShadow`.
- `main.tex:322-337` (``): `lemma_amsgrad_1`.
- `main.tex:339-370` (``): `lemma_amsgrad_2_eq`, `lemma_amsgrad_2`.
- `main.tex:372-409` (``): `lemma_amsgrad_3`.
- `main.tex:447-461` (``): `lemma_amsgrad_4`.
- `main.tex:468-486` (``): `lemma_amsgrad_5`.

## Formalization Notes

- In `main.tex:340` (``), the momentum error is written `8 η β_{1t} G D`
  assuming `‖ẑ_t - z*‖ ≤ 2 D`; since `Assumption 1(4)` bounds `‖z_k‖ ≤ D` rather than `ẑ_t`,
  `‖ẑ_t - z*‖ ≤ 2 D + η G / δ`, giving `4 η β_{1t} G (2 D + η G / δ)` in `lemma_amsgrad_2`.
- In `main.tex:448` (``), `‖z_t - z*‖²` is bounded by `D²` rather than
  `(2 D)² = 4 D²`, giving `4 d D² (δ + G)` in `lemma_amsgrad_4`.
-/

open scoped InnerProductSpace BigOperators

public section

namespace Papers.arxiv_2109_14213

/-! ### Algorithm 1: Momentum, Velocity, Preconditioner, and Iterate Definitions -/

section AlgorithmDefs

/-- Single exponential moving-average momentum step `b • mPrev + (1 - b) • g`. -/
def amsgradMomStep {E : Type*} [AddCommGroup E] [Module ℝ E] (b : ℝ) (mPrev g : E) : E :=
  b • mPrev + (1 - b) • g

theorem amsgradMomStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (b : ℝ) (mPrev g : E) :
    amsgradMomStep b mPrev g = b • mPrev + (1 - b) • g := by unfold amsgradMomStep; rfl

@[simp, grind =] theorem amsgradMomStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : ℝ) (mPrev g : E) :
    amsgradMomStep b mPrev g = b • mPrev + (1 - b) • g := by unfold amsgradMomStep; rfl

/-- Recursive pair `(m_t, m̂_t)` of first-moment vectors in Algorithm 1 (`m_0 = m̂_0 = 0`). -/
def amsgradMomPair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) : ℕ → E × E
  | 0 => (0, 0)
  | t + 1 =>
    let m := amsgradMomStep (β₁ (t + 1)) (amsgradMomPair β₁ g gHat t).2 (g t)
    (m, amsgradMomStep (β₁ (t + 1)) m (gHat (t + 1)))

/-- First momentum vector `m_t` in Algorithm 1. -/
def amsgradMom {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) (t : ℕ) : E := (amsgradMomPair β₁ g gHat t).1

/-- Shadow momentum vector `m̂_t` in Algorithm 1. -/
def amsgradMomHat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) (t : ℕ) : E := (amsgradMomPair β₁ g gHat t).2

@[simp, grind =] theorem amsgradMom_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) : amsgradMom β₁ g gHat 0 = 0 := by
  unfold amsgradMom amsgradMomPair; rfl

@[simp, grind =] theorem amsgradMomHat_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) : amsgradMomHat β₁ g gHat 0 = 0 := by
  unfold amsgradMomHat amsgradMomPair; rfl

@[simp, grind =] theorem amsgradMom_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) (t : ℕ) :
    amsgradMom β₁ g gHat (t + 1) =
      amsgradMomStep (β₁ (t + 1)) (amsgradMomHat β₁ g gHat t) (g t) := by
  rw [amsgradMom, amsgradMomPair]; rfl

@[simp, grind =] theorem amsgradMomHat_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β₁ : ℕ → ℝ) (g gHat : ℕ → E) (t : ℕ) :
    amsgradMomHat β₁ g gHat (t + 1) =
      amsgradMomStep (β₁ (t + 1)) (amsgradMom β₁ g gHat (t + 1)) (gHat (t + 1)) := by
  rw [amsgradMomHat, amsgradMomPair]; rfl

/-- Single coordinatewise non-decreasing second-moment velocity step
`max (b * vPrev + (1 - b) * gCoord ^ 2) vPrev`. -/
def amsgradVelStep (b vPrev gCoord : ℝ) : ℝ := max (b * vPrev + (1 - b) * gCoord ^ 2) vPrev

theorem amsgradVelStep_def (b vPrev gCoord : ℝ) :
    amsgradVelStep b vPrev gCoord = max (b * vPrev + (1 - b) * gCoord ^ 2) vPrev := by
  unfold amsgradVelStep; rfl

@[simp, grind =] theorem amsgradVelStep_apply (b vPrev gCoord : ℝ) :
    amsgradVelStep b vPrev gCoord = max (b * vPrev + (1 - b) * gCoord ^ 2) vPrev := by
  unfold amsgradVelStep; rfl

/-- Recursive pair `(v_t, v̂_t)` of coordinatewise second-moment velocities (`v_0 = v̂_0 = 0`). -/
def amsgradVelPair {d : ℕ} (β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (0, 0)
  | t + 1 =>
    let prev := (amsgradVelPair β₂ g gHat t).2
    let v := fun i ↦ amsgradVelStep β₂ (prev i) (g t i)
    (v, fun i ↦ amsgradVelStep β₂ (v i) (gHat (t + 1) i))

/-- Coordinatewise velocity vector `v_t` in Algorithm 1. -/
def amsgradVel {d : ℕ} (β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : Fin d → ℝ :=
  (amsgradVelPair β₂ g gHat t).1

/-- Coordinatewise shadow velocity vector `v̂_t` in Algorithm 1. -/
def amsgradVelHat {d : ℕ} (β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : Fin d → ℝ :=
  (amsgradVelPair β₂ g gHat t).2

@[simp, grind =] theorem amsgradVel_zero {d : ℕ} (β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) : amsgradVel β₂ g gHat 0 = 0 := by
  unfold amsgradVel amsgradVelPair; rfl

@[simp, grind =] theorem amsgradVelHat_zero {d : ℕ} (β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) : amsgradVelHat β₂ g gHat 0 = 0 := by
  unfold amsgradVelHat amsgradVelPair; rfl

@[simp, grind =] theorem amsgradVel_succ {d : ℕ} (β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    amsgradVel β₂ g gHat (t + 1) i =
      amsgradVelStep β₂ (amsgradVelHat β₂ g gHat t i) (g t i) := by
  rw [amsgradVel, amsgradVelPair]; rfl

@[simp, grind =] theorem amsgradVelHat_succ {d : ℕ} (β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    amsgradVelHat β₂ g gHat (t + 1) i =
      amsgradVelStep β₂ (amsgradVel β₂ g gHat (t + 1) i) (gHat (t + 1) i) := by
  rw [amsgradVelHat, amsgradVelPair]; rfl

/-- Diagonal preconditioner `δ + √(v i)` corresponding to `δ I + Diag(√v)`. -/
noncomputable def amsgradPrecond {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ δ + Real.sqrt (v i)

theorem amsgradPrecond_def {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) :
    amsgradPrecond δ v = fun i ↦ δ + Real.sqrt (v i) := by unfold amsgradPrecond; rfl

@[simp, grind =] theorem amsgradPrecond_apply {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) (i : Fin d) :
    amsgradPrecond δ v i = δ + Real.sqrt (v i) := by unfold amsgradPrecond; rfl

/-- First diagonal preconditioner `H_t = δ I + Diag(√v_t)` in Algorithm 1. -/
noncomputable def amsgradH {d : ℕ} (δ β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin d → ℝ := amsgradPrecond δ (amsgradVel β₂ g gHat t)

/-- Second diagonal preconditioner `Ĥ_t = δ I + Diag(√v̂_t)` in Algorithm 1. -/
noncomputable def amsgradHhat {d : ℕ} (δ β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin d → ℝ := amsgradPrecond δ (amsgradVelHat β₂ g gHat t)

@[simp, grind =] theorem amsgradH_apply {d : ℕ} (δ β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    amsgradH δ β₂ g gHat t i = δ + Real.sqrt (amsgradVel β₂ g gHat t i) := by
  unfold amsgradH amsgradPrecond; rfl

@[simp, grind =] theorem amsgradHhat_apply {d : ℕ} (δ β₂ : ℝ)
    (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    amsgradHhat δ β₂ g gHat t i = δ + Real.sqrt (amsgradVelHat β₂ g gHat t i) := by
  unfold amsgradHhat amsgradPrecond; rfl

theorem amsgradH_def {d : ℕ} (δ β₂ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradH δ β₂ g gHat t = amsgradPrecond δ (amsgradVel β₂ g gHat t) := by
  unfold amsgradH; rfl

/-- Main iterates `z_t` of Algorithm 1 (`AMSGrad-EG`). -/
noncomputable def amsgradEGIter {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | t + 1 =>
    amsgradEGIter η δ β₁ β₂ z₀ g gHat t +
      η • diagMul (diagInv (amsgradHhat δ β₂ g gHat (t + 1))) (amsgradMomHat β₁ g gHat (t + 1))

/-- Shadow iterates `ẑ_t` of Algorithm 1 (`AMSGrad-EG`). -/
noncomputable def amsgradEGShadow {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | t + 1 =>
    amsgradEGIter η δ β₁ β₂ z₀ g gHat t +
      η • diagMul (diagInv (amsgradH δ β₂ g gHat (t + 1))) (amsgradMom β₁ g gHat (t + 1))

@[simp, grind =] theorem amsgradEGIter_zero {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    amsgradEGIter η δ β₁ β₂ z₀ g gHat 0 = z₀ := by unfold amsgradEGIter; rfl

@[simp, grind =] theorem amsgradEGIter_succ {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradEGIter η δ β₁ β₂ z₀ g gHat (t + 1) =
      amsgradEGIter η δ β₁ β₂ z₀ g gHat t +
        η • diagMul (diagInv (amsgradHhat δ β₂ g gHat (t + 1)))
          (amsgradMomHat β₁ g gHat (t + 1)) := by rw [amsgradEGIter]

@[simp, grind =] theorem amsgradEGShadow_zero {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) :
    amsgradEGShadow η δ β₁ β₂ z₀ g gHat 0 = z₀ := by unfold amsgradEGShadow; rfl

@[simp, grind =] theorem amsgradEGShadow_succ {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradEGShadow η δ β₁ β₂ z₀ g gHat (t + 1) =
      amsgradEGIter η δ β₁ β₂ z₀ g gHat t +
        η • diagMul (diagInv (amsgradH δ β₂ g gHat (t + 1))) (amsgradMom β₁ g gHat (t + 1)) := by
  rw [amsgradEGShadow]

/-- Deterministic state `(z_t, m̂_t, v̂_t)` of Algorithm 1 on exact operator `V`. -/
noncomputable def amsgradEGDetState {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)
  | 0 => (z₀, 0, 0)
  | t + 1 =>
    let st := amsgradEGDetState η δ β₁ β₂ V z₀ t
    let m := amsgradMomStep (β₁ (t + 1)) st.2.1 (V st.1)
    let v := fun i ↦ amsgradVelStep β₂ (st.2.2 i) (V st.1 i)
    let gHat := V (st.1 + η • diagMul (diagInv (amsgradPrecond δ v)) m)
    let mHat := amsgradMomStep (β₁ (t + 1)) m gHat
    let vHat := fun i ↦ amsgradVelStep β₂ (v i) (gHat i)
    (st.1 + η • diagMul (diagInv (amsgradPrecond δ vHat)) mHat, mHat, vHat)

/-- Deterministic iterates `z_t` of Algorithm 1 on exact operator `V`. -/
noncomputable def amsgradEGDetIter {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (amsgradEGDetState η δ β₁ β₂ V z₀ t).1

/-- Deterministic shadow iterates `ẑ_t` of Algorithm 1 on exact operator `V`. -/
noncomputable def amsgradEGDetShadow {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | t + 1 =>
    let st := amsgradEGDetState η δ β₁ β₂ V z₀ t
    let m := amsgradMomStep (β₁ (t + 1)) st.2.1 (V st.1)
    let v := fun i ↦ amsgradVelStep β₂ (st.2.2 i) (V st.1 i)
    st.1 + η • diagMul (diagInv (amsgradPrecond δ v)) m

@[simp, grind =] theorem amsgradEGDetState_zero {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    amsgradEGDetState η δ β₁ β₂ V z₀ 0 = (z₀, 0, 0) := by
  unfold amsgradEGDetState; rfl

theorem amsgradEGDetState_succ {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradEGDetState η δ β₁ β₂ V z₀ (t + 1) =
      let st := amsgradEGDetState η δ β₁ β₂ V z₀ t
      let m := amsgradMomStep (β₁ (t + 1)) st.2.1 (V st.1)
      let v := fun i ↦ amsgradVelStep β₂ (st.2.2 i) (V st.1 i)
      let gHat := V (st.1 + η • diagMul (diagInv (amsgradPrecond δ v)) m)
      let mHat := amsgradMomStep (β₁ (t + 1)) m gHat
      let vHat := fun i ↦ amsgradVelStep β₂ (v i) (gHat i)
      (st.1 + η • diagMul (diagInv (amsgradPrecond δ vHat)) mHat, mHat, vHat) := by
  rw [amsgradEGDetState]

@[simp, grind =] theorem amsgradEGDetIter_apply {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradEGDetIter η δ β₁ β₂ V z₀ t = (amsgradEGDetState η δ β₁ β₂ V z₀ t).1 := by
  unfold amsgradEGDetIter; rfl

@[simp, grind =] theorem amsgradEGDetShadow_zero {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    amsgradEGDetShadow η δ β₁ β₂ V z₀ 0 = z₀ := by
  unfold amsgradEGDetShadow; rfl

theorem amsgradEGDetShadow_succ {d : ℕ} (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    amsgradEGDetShadow η δ β₁ β₂ V z₀ (t + 1) =
      let st := amsgradEGDetState η δ β₁ β₂ V z₀ t
      let m := amsgradMomStep (β₁ (t + 1)) st.2.1 (V st.1)
      let v := fun i ↦ amsgradVelStep β₂ (st.2.2 i) (V st.1 i)
      st.1 + η • diagMul (diagInv (amsgradPrecond δ v)) m := by
  rw [amsgradEGDetShadow]

end AlgorithmDefs

/-! ### Appendix A Intermediate Lemmas (`lemma-amsgrad-1` through `lemma-amsgrad-5`) -/

section AppendixALemmas

/-- Interval prefix inclusion for `Finset.Icc 1`. -/
theorem icc_sub {a b : ℕ} (h : a ≤ b) : ∀ s ∈ Finset.Icc 1 a, s ∈ Finset.Icc 1 b :=
  fun _ hs ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans h⟩

/-- Nonnegativity of coordinatewise inverse weights `diagInv w` when `∀ i, 0 < w i`. -/
theorem diagInv_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ i, 0 ≤ diagInv w i := fun i ↦ by rw [diagInv_apply]; exact inv_nonneg.mpr (hw i).le

/-- Scalar homogeneity of `diagNormSq`: `‖c • u‖_w² = c² * ‖u‖_w²`. -/
theorem diagNormSq_smul {d : ℕ} (w : Fin d → ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (c • u) = c ^ 2 * diagNormSq w u := by
  simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `diagNormSq` on differences: `‖u - v‖_w² = ‖v - u‖_w²`. -/
theorem diagNormSq_sub_comm {d : ℕ} (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u - v) = diagNormSq w (v - u) := by
  simp only [diagNormSq_apply, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convex combination norm bound for `amsgradMomStep`. -/
theorem norm_amsgradMomStep_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b G : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {mPrev g : E} (hm : ‖mPrev‖ ≤ G) (hg : ‖g‖ ≤ G) :
    ‖amsgradMomStep b mPrev g‖ ≤ G := by
  rw [amsgradMomStep_apply]
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  calc
    ‖b • mPrev + (1 - b) • g‖ ≤ ‖b • mPrev‖ + ‖(1 - b) • g‖ := norm_add_le _ _
    _ = b * ‖mPrev‖ + (1 - b) * ‖g‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg h1b]
    _ ≤ b * G + (1 - b) * G := by nlinarith
    _ = G := by ring

/-- Nonnegativity and upper bound preservation for `amsgradVelStep`. -/
theorem amsgradVelStep_bounds {b vPrev gCoord G : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hv0 : 0 ≤ vPrev) (hvG : vPrev ≤ G ^ 2) (hg : gCoord ^ 2 ≤ G ^ 2) :
    0 ≤ amsgradVelStep b vPrev gCoord ∧ amsgradVelStep b vPrev gCoord ≤ G ^ 2 := by
  rw [amsgradVelStep_apply]
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  exact ⟨le_max_of_le_right hv0, max_le (by nlinarith) hvG⟩

/-- Uniform momentum norm bounds `‖m_t‖ ≤ G` and `‖m̂_t‖ ≤ G` (`lemma-amsgrad-1`, part 1). -/
theorem amsgradMom_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β₁ : ℕ → ℝ} {g gHat : ℕ → E} {G : ℝ} (hG : 0 ≤ G) {t : ℕ}
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) :
    ‖amsgradMom β₁ g gHat t‖ ≤ G ∧ ‖amsgradMomHat β₁ g gHat t‖ ≤ G := by
  induction t with
  | zero => simp [hG]
  | succ k ih =>
    have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub := icc_sub (Nat.le_succ k)
    obtain ⟨_, hmHat_p⟩ := ih (fun s hs ↦ hβ₁ s (hsub s hs))
      (fun s hs ↦ hg s (hsub s hs)) (fun s hs ↦ hgHat s (hsub s hs))
    obtain ⟨hb0, hb1⟩ := hβ₁ (k + 1) hk
    have hm : ‖amsgradMom β₁ g gHat (k + 1)‖ ≤ G :=
      norm_amsgradMomStep_le hb0 hb1 hmHat_p (by simpa using hg (k + 1) hk)
    exact ⟨hm, norm_amsgradMomStep_le hb0 hb1 hm (hgHat (k + 1) hk)⟩

/-- Uniform coordinatewise velocity bounds `0 ≤ v_{t,i} ≤ v̂_{t,i} ≤ G²` (`lemma-amsgrad-1`). -/
theorem amsgradVel_bounds {d : ℕ} {β₂ G : ℝ} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) {t : ℕ}
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) (i : Fin d) :
    0 ≤ amsgradVel β₂ g gHat t i ∧ amsgradVel β₂ g gHat t i ≤ G ^ 2 ∧
      0 ≤ amsgradVelHat β₂ g gHat t i ∧ amsgradVelHat β₂ g gHat t i ≤ G ^ 2 := by
  induction t with
  | zero => simp [sq_nonneg G]
  | succ k ih =>
    have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub := icc_sub (Nat.le_succ k)
    obtain ⟨_, _, hvHat0, hvHatG⟩ :=
      ih (fun s hs ↦ hg s (hsub s hs)) (fun s hs ↦ hgHat s (hsub s hs))
    have hcoord_sq : ∀ {u : EuclideanSpace ℝ (Fin d)}, ‖u‖ ≤ G → (u i) ^ 2 ≤ G ^ 2 := by
      intro u hu
      have h1 : |u i| ≤ G := (PiLp.norm_apply_le u i).trans hu
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i)]) h1
    have hv := amsgradVelStep_bounds hβ₂0 hβ₂1 hvHat0 hvHatG
      (hcoord_sq (by simpa using hg (k + 1) hk))
    have hvHat := amsgradVelStep_bounds hβ₂0 hβ₂1 hv.1 hv.2 (hcoord_sq (hgHat (k + 1) hk))
    exact ⟨hv.1, hv.2, hvHat.1, hvHat.2⟩

/-- Monotonicity and bounds on diagonal preconditioners
`δ ≤ H_t i ≤ Ĥ_t i ≤ H_{t+1} i ≤ δ + G` (`lemma-amsgrad-1` + `main.tex:404`). -/
theorem amsgradH_bounds {d : ℕ} {δ β₂ G : ℝ} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) {t : ℕ}
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) (i : Fin d) :
    δ ≤ amsgradH δ β₂ g gHat t i ∧
      amsgradH δ β₂ g gHat t i ≤ amsgradHhat δ β₂ g gHat t i ∧
      amsgradHhat δ β₂ g gHat t i ≤ amsgradH δ β₂ g gHat (t + 1) i ∧
      amsgradHhat δ β₂ g gHat t i ≤ δ + G := by
  obtain ⟨_, _, _, hvHatG⟩ := amsgradVel_bounds hG hβ₂0 hβ₂1 hg hgHat i
  refine ⟨by rw [amsgradH_apply]; linarith [Real.sqrt_nonneg (amsgradVel β₂ g gHat t i)],
    ?_, ?_, ?_⟩
  · rw [amsgradH_apply, amsgradHhat_apply]
    have hle : amsgradVel β₂ g gHat t i ≤ amsgradVelHat β₂ g gHat t i := by
      cases t with
      | zero => simp
      | succ k => rw [amsgradVelHat_succ, amsgradVelStep_apply]; exact le_max_right _ _
    linarith [Real.sqrt_le_sqrt hle]
  · rw [amsgradHhat_apply, amsgradH_apply, amsgradVel_succ, amsgradVelStep_apply]
    linarith [Real.sqrt_le_sqrt (le_max_right
      (β₂ * amsgradVelHat β₂ g gHat t i + (1 - β₂) * (g t i) ^ 2)
      (amsgradVelHat β₂ g gHat t i))]
  · rw [amsgradHhat_apply]
    have hsq : Real.sqrt (amsgradVelHat β₂ g gHat t i) ≤ G := by
      rw [← Real.sqrt_sq hG]; exact Real.sqrt_le_sqrt hvHatG
    linarith

/-- Complete statement of Lemma A.1 (`main.tex:322-337`, ``). -/
theorem lemma_amsgrad_1 {d : ℕ} {δ β₂ G : ℝ} {β₁ : ℕ → ℝ}
    {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) {t : ℕ}
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) :
    ‖amsgradMom β₁ g gHat t‖ ≤ G ∧
      ‖amsgradMomHat β₁ g gHat t‖ ≤ G ∧
      (∀ i, 0 ≤ amsgradVel β₂ g gHat t i ∧ amsgradVel β₂ g gHat t i ≤ G ^ 2) ∧
      (∀ i, 0 ≤ amsgradVelHat β₂ g gHat t i ∧ amsgradVelHat β₂ g gHat t i ≤ G ^ 2) ∧
      (∀ i, δ ≤ amsgradH δ β₂ g gHat t i ∧
        amsgradH δ β₂ g gHat t i ≤ amsgradHhat δ β₂ g gHat t i ∧
        amsgradHhat δ β₂ g gHat t i ≤ amsgradH δ β₂ g gHat (t + 1) i ∧
        amsgradHhat δ β₂ g gHat t i ≤ δ + G) := by
  obtain ⟨hm, hmHat⟩ := amsgradMom_norm_le hG hβ₁ hg hgHat
  exact ⟨hm, hmHat, fun i ↦ ⟨(amsgradVel_bounds hG hβ₂0 hβ₂1 hg hgHat i).1,
    (amsgradVel_bounds hG hβ₂0 hβ₂1 hg hgHat i).2.1⟩,
    fun i ↦ ⟨(amsgradVel_bounds hG hβ₂0 hβ₂1 hg hgHat i).2.2.1,
    (amsgradVel_bounds hG hβ₂0 hβ₂1 hg hgHat i).2.2.2⟩,
    fun i ↦ amsgradH_bounds hG hβ₂0 hβ₂1 hg hgHat i⟩

/-- Diagonal step norm bound: `‖η • W⁻¹ m‖ ≤ η * ‖m‖ / δ` when `0 < δ ≤ W i` and `0 ≤ η`. -/
theorem norm_smul_diagMul_diagInv_le {d : ℕ} {w : Fin d → ℝ} {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hw : ∀ i, δ ≤ w i) (m : EuclideanSpace ℝ (Fin d)) :
    ‖η • diagMul (diagInv w) m‖ ≤ η * ‖m‖ / δ := by
  have hsq : ‖η • diagMul (diagInv w) m‖ ^ 2 ≤ (η * ‖m‖ / δ) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη, mul_pow, div_pow, mul_pow, norm_sq_eq_sum_sq,
      norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [diagMul_apply, diagInv_apply, mul_pow]
    have hwi : 0 < w i := lt_of_lt_of_le hδ (hw i)
    have hinv : (w i)⁻¹ ^ 2 ≤ δ⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_nonneg.mpr hwi.le, inv_nonneg.mpr hδ.le]) (inv_anti₀ hδ (hw i))
    have h1 : η ^ 2 * ((w i)⁻¹ ^ 2 * (m i) ^ 2) ≤ η ^ 2 * (δ⁻¹ ^ 2 * (m i) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) (sq_nonneg η)
    have h2 : η ^ 2 * (δ⁻¹ ^ 2 * (m i) ^ 2) = η ^ 2 * (m i) ^ 2 / δ ^ 2 := by field_simp [hδ.ne']
    linarith
  have hrhs : 0 ≤ η * ‖m‖ / δ := by positivity
  nlinarith [norm_nonneg (η • diagMul (diagInv w) m)]

/-- Exact three-point quadratic equality for step `t ≥ 1` of Algorithm 1 (`main.tex:345-356`). -/
theorem lemma_amsgrad_2_eq {d : ℕ} {η δ β₂ : ℝ} {β₁ : ℕ → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin d)} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) (zStar : EuclideanSpace ℝ (Fin d)) :
    let z := amsgradEGIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGShadow η δ β₁ β₂ z₀ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    let mHat := amsgradMomHat β₁ g gHat
    diagNormSq (Hhat t) (z t - zStar) =
      diagNormSq (Hhat t) (z (t - 1) - zStar) - diagNormSq (Hhat t) (z (t - 1) - zHat t) +
        diagNormSq (Hhat t) (zHat t - z t) + 2 * η * ⟪mHat t, zHat t - zStar⟫_ℝ := by
  intro z zHat Hhat mHat
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hw : ∀ i, Hhat (k + 1) i ≠ 0 := fun i ↦ by
    dsimp only [Hhat]; rw [amsgradHhat_apply]
    linarith [Real.sqrt_nonneg (amsgradVelHat β₂ g gHat (k + 1) i)]
  exact three_point_diag_update_eq hw (z k) (zHat (k + 1)) (z (k + 1)) zStar (mHat (k + 1)) η
    (amsgradEGIter_succ η δ β₁ β₂ z₀ g gHat k)

/-- Repaired Lemma A.2 (`main.tex:339-370`, ``): includes the shadow
displacement `‖ẑ_t - z_{t-1}‖ ≤ η G / δ` in the momentum error bound. -/
theorem lemma_amsgrad_2 {d : ℕ} {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z₀ zStar : EuclideanSpace ℝ (Fin d)} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G)
    (hz : ‖amsgradEGIter η δ β₁ β₂ z₀ g gHat (t - 1)‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) (hmvi : IsStandardMVI V zStar) :
    let z := amsgradEGIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGShadow η δ β₁ β₂ z₀ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    diagNormSq (Hhat t) (z t - zStar) ≤
      diagNormSq (Hhat t) (z (t - 1) - zStar) - diagNormSq (Hhat t) (z (t - 1) - zHat t) +
        diagNormSq (Hhat t) (zHat t - z t) +
        2 * η * ⟪gHat t - V (zHat t), zHat t - zStar⟫_ℝ +
        4 * η * β₁ t * G * (2 * D + η * G / δ) := by
  intro z zHat Hhat
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have heq := lemma_amsgrad_2_eq (η := η) (δ := δ) (β₂ := β₂) (β₁ := β₁) (z₀ := z₀)
    (g := g) (gHat := gHat) hδ ht zStar
  dsimp only at heq
  have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨hb0, _⟩ := hβ₁ (k + 1) hk
  obtain ⟨hm_le, _⟩ := amsgradMom_norm_le hG hβ₁ hg hgHat
  have hH_ge : ∀ i, δ ≤ amsgradH δ β₂ g gHat (k + 1) i :=
    fun i ↦ (amsgradH_bounds hG hβ₂0 hβ₂1 hg hgHat i).1
  have hzHat_step : ‖zHat (k + 1) - z k‖ ≤ η * G / δ := by
    rw [show zHat (k + 1) - z k =
      η • diagMul (diagInv (amsgradH δ β₂ g gHat (k + 1))) (amsgradMom β₁ g gHat (k + 1)) from by
      dsimp only [zHat, z]; rw [amsgradEGShadow_succ, add_sub_cancel_left]]
    exact (norm_smul_diagMul_diagInv_le hδ hη hH_ge _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hη) hδ.le)
  have hzHat_dist : ‖zHat (k + 1) - zStar‖ ≤ 2 * D + η * G / δ := by
    have hzk : ‖z k‖ ≤ D := by simpa [z] using hz
    have hsub := (norm_sub_le (z k) zStar).trans (add_le_add hzk hzStar)
    calc ‖zHat (k + 1) - zStar‖
        = ‖(zHat (k + 1) - z k) + (z k - zStar)‖ := by congr 1; abel
      _ ≤ ‖zHat (k + 1) - z k‖ + ‖z k - zStar‖ := norm_add_le _ _
      _ ≤ η * G / δ + (D + D) := add_le_add hzHat_step hsub
      _ = 2 * D + η * G / δ := by ring
  have hmHat_split : amsgradMomHat β₁ g gHat (k + 1) =
      (V (zHat (k + 1)) + (gHat (k + 1) - V (zHat (k + 1)))) +
        β₁ (k + 1) • (amsgradMom β₁ g gHat (k + 1) - gHat (k + 1)) := by
    rw [amsgradMomHat_succ, amsgradMomStep_apply]; module
  have hcs : ⟪amsgradMom β₁ g gHat (k + 1) - gHat (k + 1), zHat (k + 1) - zStar⟫_ℝ ≤
      2 * G * (2 * D + η * G / δ) := (real_inner_le_norm _ _).trans (mul_le_mul
    ((norm_sub_le _ _).trans (by linarith [hgHat (k + 1) hk])) hzHat_dist (norm_nonneg _)
    (by positivity))
  have hinner : 2 * η * ⟪amsgradMomHat β₁ g gHat (k + 1), zHat (k + 1) - zStar⟫_ℝ ≤
      2 * η * ⟪gHat (k + 1) - V (zHat (k + 1)), zHat (k + 1) - zStar⟫_ℝ +
        4 * η * β₁ (k + 1) * G * (2 * D + η * G / δ) := by
    rw [hmHat_split, inner_add_left, inner_add_left, real_inner_smul_left]
    have hmvi_le := isStandardMVI_iff.mp hmvi (zHat (k + 1))
    have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * η * β₁ (k + 1) by positivity)
    nlinarith
  linarith

/-- Lemma A.3 (`main.tex:372-409`, ``): upper bound on
`‖ẑ_t - z_t‖_{Ĥ_t}²`. -/
theorem lemma_amsgrad_3 {d : ℕ} {η δ β₂ G L : ℝ} {β₁ : ℕ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z₀ : EuclideanSpace ℝ (Fin d)} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {t : ℕ} (ht : 1 ≤ t)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) :
    let z := amsgradEGIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGShadow η δ β₁ β₂ z₀ g gHat
    let H := amsgradH δ β₂ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    let m := amsgradMom β₁ g gHat
    diagNormSq (Hhat t) (zHat t - z t) ≤
      2 * η ^ 2 * diagNormSq (Hhat t)
        (diagMul (fun i ↦ (H t i)⁻¹ - (Hhat t i)⁻¹) (m t)) +
        16 * η ^ 2 * G ^ 2 * (β₁ t) ^ 2 / δ +
        (12 * η ^ 2 * L ^ 2 / δ ^ 2) * diagNormSq (Hhat t) (zHat t - z (t - 1)) +
        12 * η ^ 2 * (diagNormSq (diagInv (Hhat t)) (gHat t - V (zHat t)) +
          diagNormSq (diagInv (H t)) (g (t - 1) - V (z (t - 1)))) := by
  intro z zHat H Hhat m; obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub := icc_sub (Nat.le_succ k)
  obtain ⟨hb0, hb1⟩ := hβ₁ (k + 1) hk
  obtain ⟨hm_le, _⟩ := amsgradMom_norm_le hG hβ₁ hg hgHat
  obtain ⟨_, hmHat_p⟩ := amsgradMom_norm_le hG (fun s hs ↦ hβ₁ s (hsub s hs))
    (fun s hs ↦ hg s (hsub s hs)) (fun s hs ↦ hgHat s (hsub s hs))
  have hH_ge : ∀ i, δ ≤ H (k + 1) i := fun i ↦ (amsgradH_bounds hG hβ₂0 hβ₂1 hg hgHat i).1
  have hH_le : ∀ i, H (k + 1) i ≤ Hhat (k + 1) i :=
    fun i ↦ (amsgradH_bounds hG hβ₂0 hβ₂1 hg hgHat i).2.1
  have hHhat_ge : ∀ i, δ ≤ Hhat (k + 1) i := fun i ↦ (hH_ge i).trans (hH_le i)
  have hHhat_pos : ∀ i, 0 < Hhat (k + 1) i := fun i ↦ lt_of_lt_of_le hδ (hHhat_ge i)
  have hH_pos : ∀ i, 0 < H (k + 1) i := fun i ↦ lt_of_lt_of_le hδ (hH_ge i)
  let u₁ := diagMul (diagInv (Hhat (k + 1))) (amsgradMomHat β₁ g gHat (k + 1) - m (k + 1))
  let u₂ := diagMul (fun i ↦ (Hhat (k + 1) i)⁻¹ - (H (k + 1) i)⁻¹) (m (k + 1))
  have hzdiff : zHat (k + 1) - z (k + 1) = (-η) • (u₁ + u₂) := by
    ext i; simp only [zHat, z, u₁, u₂, amsgradEGShadow_succ, amsgradEGIter_succ, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply]; ring
  have hstep1 : diagNormSq (Hhat (k + 1)) (zHat (k + 1) - z (k + 1)) ≤
      2 * η ^ 2 * diagNormSq (Hhat (k + 1)) u₁ + 2 * η ^ 2 * diagNormSq (Hhat (k + 1)) u₂ := by
    rw [hzdiff, diagNormSq_smul, neg_sq]
    have h2 := diagNormSq_add_le_two (fun i ↦ (hHhat_pos i).le) u₁ u₂
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η; nlinarith
  have hu₂_eq : diagNormSq (Hhat (k + 1)) u₂ = diagNormSq (Hhat (k + 1))
      (diagMul (fun i ↦ (H (k + 1) i)⁻¹ - (Hhat (k + 1) i)⁻¹) (m (k + 1))) := by
    simp only [u₂, diagNormSq_apply, diagMul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu₁_eq : diagNormSq (Hhat (k + 1)) u₁ =
      diagNormSq (diagInv (Hhat (k + 1))) (amsgradMomHat β₁ g gHat (k + 1) - m (k + 1)) :=
    diagNormSq_diagMul_inv (fun i ↦ (hHhat_pos i).ne') _
  have hm_diff : amsgradMomHat β₁ g gHat (k + 1) - m (k + 1) =
      β₁ (k + 1) • (m (k + 1) - amsgradMomHat β₁ g gHat k) +
        (1 - β₁ (k + 1)) • (gHat (k + 1) - g k) := by
    have hm1 : m (k + 1) = β₁ (k + 1) • amsgradMomHat β₁ g gHat k + (1 - β₁ (k + 1)) • g k := by
      dsimp only [m]; rw [amsgradMom_succ, amsgradMomStep_apply]
    have hm2 : amsgradMomHat β₁ g gHat (k + 1) =
        β₁ (k + 1) • m (k + 1) + (1 - β₁ (k + 1)) • gHat (k + 1) := by
      rw [amsgradMomHat_succ, amsgradMomStep_apply]
    rw [hm2]; nth_rw 2 [hm1]; module
  have hm_term : diagNormSq (diagInv (Hhat (k + 1)))
      (β₁ (k + 1) • (m (k + 1) - amsgradMomHat β₁ g gHat k)) ≤
      4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ := by
    rw [diagNormSq_smul]
    have hinv := diagNormSq_inv_le_div hδ hHhat_ge (m (k + 1) - amsgradMomHat β₁ g gHat k)
    have hnorm : ‖m (k + 1) - amsgradMomHat β₁ g gHat k‖ ≤ 2 * G :=
      (norm_sub_le _ _).trans (by dsimp only [m]; linarith)
    have hnsq : ‖m (k + 1) - amsgradMomHat β₁ g gHat k‖ ^ 2 ≤ 4 * G ^ 2 := by
      nlinarith [norm_nonneg (m (k + 1) - amsgradMomHat β₁ g gHat k)]
    have hmul := mul_le_mul_of_nonneg_left
      (hinv.trans (div_le_div_of_nonneg_right hnsq hδ.le)) (sq_nonneg (β₁ (k + 1)))
    linarith [show (β₁ (k + 1)) ^ 2 * (4 * G ^ 2 / δ) = 4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ by ring]
  let εHat := gHat (k + 1) - V (zHat (k + 1)); let εPrev := g k - V (z k)
  have hg_split : gHat (k + 1) - g k = (V (zHat (k + 1)) - V (z k)) + εHat + (-εPrev) := by
    dsimp only [εHat, εPrev]; abel
  have hg_term : diagNormSq (diagInv (Hhat (k + 1))) ((1 - β₁ (k + 1)) • (gHat (k + 1) - g k)) ≤
      3 * ((L ^ 2 / δ ^ 2) * diagNormSq (Hhat (k + 1)) (zHat (k + 1) - z k) +
        diagNormSq (diagInv (Hhat (k + 1))) εHat + diagNormSq (diagInv (H (k + 1))) εPrev) := by
    rw [diagNormSq_smul]
    have h1b_sq : (1 - β₁ (k + 1)) ^ 2 ≤ 1 := by nlinarith
    have hnn := diagNormSq_nonneg (diagInv_nonneg hHhat_pos) (gHat (k + 1) - g k)
    have h3 := diagNormSq_add3_le_three (diagInv_nonneg hHhat_pos)
      (V (zHat (k + 1)) - V (z k)) εHat (-εPrev)
    rw [← hg_split] at h3
    have hneg_eq : diagNormSq (diagInv (Hhat (k + 1))) (-εPrev) =
        diagNormSq (diagInv (Hhat (k + 1))) εPrev := by simp [diagNormSq_apply]
    have hmono := diagNormSq_inv_mono hH_pos hH_le εPrev
    have hlip_term : diagNormSq (diagInv (Hhat (k + 1))) (V (zHat (k + 1)) - V (z k)) ≤
        (L ^ 2 / δ ^ 2) * diagNormSq (Hhat (k + 1)) (zHat (k + 1) - z k) := by
      have h1 := diagNormSq_inv_le_div hδ hHhat_ge (V (zHat (k + 1)) - V (z k))
      have h2 := hLip (zHat (k + 1)) (z k)
      have h2sq : ‖V (zHat (k + 1)) - V (z k)‖ ^ 2 ≤ L ^ 2 * ‖zHat (k + 1) - z k‖ ^ 2 := by
        have hLnn : 0 ≤ L * ‖zHat (k + 1) - z k‖ := mul_nonneg hL (norm_nonneg _)
        nlinarith [norm_nonneg (V (zHat (k + 1)) - V (z k))]
      calc diagNormSq (diagInv (Hhat (k + 1))) (V (zHat (k + 1)) - V (z k))
          ≤ (L ^ 2 * ‖zHat (k + 1) - z k‖ ^ 2) / δ :=
            h1.trans (div_le_div_of_nonneg_right h2sq hδ.le)
        _ = (L ^ 2 / δ ^ 2) * (δ * ‖zHat (k + 1) - z k‖ ^ 2) := by field_simp [hδ.ne']
        _ ≤ (L ^ 2 / δ ^ 2) * diagNormSq (Hhat (k + 1)) (zHat (k + 1) - z k) :=
            mul_le_mul_of_nonneg_left (mul_norm_sq_le_diagNormSq hHhat_ge _) (by positivity)
    nlinarith
  have hu₁_bound : diagNormSq (Hhat (k + 1)) u₁ ≤
      2 * (4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ) +
        6 * ((L ^ 2 / δ ^ 2) * diagNormSq (Hhat (k + 1)) (zHat (k + 1) - z k) +
          diagNormSq (diagInv (Hhat (k + 1))) εHat + diagNormSq (diagInv (H (k + 1))) εPrev) := by
    rw [hu₁_eq, hm_diff]
    have h2 := diagNormSq_add_le_two (diagInv_nonneg hHhat_pos)
      (β₁ (k + 1) • (m (k + 1) - amsgradMomHat β₁ g gHat k))
      ((1 - β₁ (k + 1)) • (gHat (k + 1) - g k))
    linarith
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  dsimp only [εHat, εPrev] at hu₁_bound
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hu₁_bound (by positivity : 0 ≤ 2 * η ^ 2))
    (le_refl (2 * η ^ 2 * diagNormSq (Hhat (k + 1)) u₂))
  have hfin := hstep1.trans hcomb
  rw [hu₂_eq] at hfin
  rw [show k + 1 - 1 = k by omega]
  exact hfin.trans_eq (by ring)

/-- Repaired Lemma A.4 under explicit distance bound `‖z_t - z*‖ ≤ 2 D`. -/
theorem lemma_amsgrad_4_of_dist {d N : ℕ} {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ}
    {z₀ zStar : EuclideanSpace ℝ (Fin d)} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G)
    (hz : ∀ t ≤ N, ‖amsgradEGIter η δ β₁ β₂ z₀ g gHat t - zStar‖ ≤ 2 * D) :
    let z := amsgradEGIter η δ β₁ β₂ z₀ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    ∑ t ∈ Finset.Icc 1 N,
      (diagNormSq (Hhat t) (z (t - 1) - zStar) - diagNormSq (Hhat t) (z t - zStar)) ≤
        4 * (d : ℝ) * D ^ 2 * (δ + G) := by
  intro z Hhat
  have hshift :
      ∑ t ∈ Finset.Icc 1 N,
        (diagNormSq (Hhat t) (z (t - 1) - zStar) - diagNormSq (Hhat t) (z t - zStar)) =
      ∑ k ∈ Finset.range N, (diagNormSq (Hhat (k + 1)) (z k - zStar) -
        diagNormSq (Hhat (k + 1)) (z (k + 1) - zStar)) :=
    Finset.sum_bij (fun t _ ↦ t - 1)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
      (fun _ ht₁ _ ht₂ h ↦ by
        have := (Finset.mem_Icc.mp ht₁).1; have := (Finset.mem_Icc.mp ht₂).1; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun t ht ↦ by have h1 := (Finset.mem_Icc.mp ht).1; simp [show t - 1 + 1 = t by omega])
  rw [hshift]
  have hH_nn : ∀ k i, 0 ≤ Hhat k i := fun k i ↦ by
    dsimp only [Hhat]; rw [amsgradHhat_apply]
    linarith [Real.sqrt_nonneg (amsgradVelHat β₂ g gHat k i)]
  have hH_mono : ∀ k i, Hhat k i ≤ Hhat (k + 1) i := fun k i ↦ by
    dsimp only [Hhat]; rw [amsgradHhat_apply, amsgradHhat_apply]
    have h1 : amsgradVelHat β₂ g gHat k i ≤ amsgradVel β₂ g gHat (k + 1) i := by
      rw [amsgradVel_succ, amsgradVelStep_apply]; exact le_max_right _ _
    have h2 : amsgradVel β₂ g gHat (k + 1) i ≤ amsgradVelHat β₂ g gHat (k + 1) i := by
      rw [amsgradVelHat_succ, amsgradVelStep_apply]; exact le_max_right _ _
    linarith [Real.sqrt_le_sqrt (h1.trans h2)]
  have htel := sum_telescoping_diagNormSq_le hN hH_nn hH_mono hz
  have hHN : ∑ i : Fin d, Hhat N i ≤ (d : ℝ) * (δ + G) :=
    (Finset.sum_le_sum fun i _ ↦ (amsgradH_bounds hG hβ₂0 hβ₂1 hg hgHat i).2.2.2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (htel.trans (mul_le_mul_of_nonneg_left hHN (sq_nonneg _))).trans_eq (by ring)

/-- Repaired Lemma A.4 (`main.tex:447-461`, ``): telescoping weighted
distance bound `≤ 4 d D² (δ + G)` using `‖z_t - z*‖ ≤ 2 D`. -/
theorem lemma_amsgrad_4 {d N : ℕ} {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ}
    {z₀ zStar : EuclideanSpace ℝ (Fin d)} {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G)
    (hz : ∀ t ≤ N, ‖amsgradEGIter η δ β₁ β₂ z₀ g gHat t‖ ≤ D) (hzStar : ‖zStar‖ ≤ D) :
    let z := amsgradEGIter η δ β₁ β₂ z₀ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    ∑ t ∈ Finset.Icc 1 N,
      (diagNormSq (Hhat t) (z (t - 1) - zStar) - diagNormSq (Hhat t) (z t - zStar)) ≤
        4 * (d : ℝ) * D ^ 2 * (δ + G) :=
  lemma_amsgrad_4_of_dist hN hδ hG hβ₂0 hβ₂1 hg hgHat fun t ht ↦
    (norm_sub_le _ zStar).trans (by linarith [hz t ht])

/-- Lemma A.5 (`main.tex:468-486`, ``): telescoping sum of
preconditioner-difference quadratic terms `≤ d G² (δ + G) / δ²`. -/
theorem lemma_amsgrad_5 {d N : ℕ} {δ β₂ G : ℝ} {β₁ : ℕ → ℝ}
    {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hδ : 0 < δ) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 N, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G) :
    let H := amsgradH δ β₂ g gHat
    let Hhat := amsgradHhat δ β₂ g gHat
    let m := amsgradMom β₁ g gHat
    ∑ t ∈ Finset.Icc 1 N,
      diagNormSq (Hhat t) (diagMul (fun i ↦ (H t i)⁻¹ - (Hhat t i)⁻¹) (m t)) ≤
        (d : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 := by
  intro H Hhat m
  have hstep : ∀ t ∈ Finset.Icc 1 N,
      diagNormSq (Hhat t) (diagMul (fun i ↦ (H t i)⁻¹ - (Hhat t i)⁻¹) (m t)) ≤
        G ^ 2 * (∑ i : Fin d, (Hhat t i - H t i)) / δ ^ 2 := fun t ht ↦ by
    have hsub := icc_sub (Finset.mem_Icc.mp ht).2
    have hH_ge : ∀ i, δ ≤ H t i := fun i ↦
      (amsgradH_bounds hG hβ₂0 hβ₂1 (fun s hs ↦ hg s (hsub s hs))
        (fun s hs ↦ hgHat s (hsub s hs)) i).1
    have hH_le : ∀ i, H t i ≤ Hhat t i := fun i ↦
      (amsgradH_bounds hG hβ₂0 hβ₂1 (fun s hs ↦ hg s (hsub s hs))
        (fun s hs ↦ hgHat s (hsub s hs)) i).2.1
    have hm_le : ‖m t‖ ≤ G := (amsgradMom_norm_le hG (fun s hs ↦ hβ₁ s (hsub s hs))
      (fun s hs ↦ hg s (hsub s hs)) (fun s hs ↦ hgHat s (hsub s hs))).1
    have hm2 : ‖m t‖ ^ 2 ≤ G ^ 2 := by nlinarith [norm_nonneg (m t)]
    exact (diagNormSq_inv_sub_le hδ hH_ge hH_le (m t)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm2 (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hH_le i)))
      (sq_nonneg δ))
  have htel_coord : ∀ i : Fin d, ∑ t ∈ Finset.Icc 1 N, (Hhat t i - H t i) ≤ δ + G := by
    intro i
    have hbound : ∀ k ≤ N, ∑ t ∈ Finset.Icc 1 k, (Hhat t i - H t i) ≤ Hhat k i - δ := by
      intro k hkN; induction k with
      | zero => simp [Hhat]
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hsub := icc_sub (by omega : r ≤ N)
        have hH_prev : Hhat r i ≤ H (r + 1) i :=
          (amsgradH_bounds hG hβ₂0 hβ₂1 (fun s hs ↦ hg s (hsub s hs))
            (fun s hs ↦ hgHat s (hsub s hs)) i).2.2.1
        linarith [ih (by omega)]
    have hN_le := (amsgradH_bounds (δ := δ) hG hβ₂0 hβ₂1 hg hgHat i).2.2.2
    linarith [hbound N le_rfl]
  calc ∑ t ∈ Finset.Icc 1 N,
        diagNormSq (Hhat t) (diagMul (fun i ↦ (H t i)⁻¹ - (Hhat t i)⁻¹) (m t))
      ≤ ∑ t ∈ Finset.Icc 1 N, G ^ 2 * (∑ i : Fin d, (Hhat t i - H t i)) / δ ^ 2 :=
        Finset.sum_le_sum hstep
    _ = G ^ 2 * (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 N, (Hhat t i - H t i)) / δ ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ G ^ 2 * ((d : ℝ) * (δ + G)) / δ ^ 2 := by
        have hsd : ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 N, (Hhat t i - H t i) ≤ (d : ℝ) * (δ + G) :=
          (Finset.sum_le_sum fun i _ ↦ htel_coord i).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsd (sq_nonneg G)) (sq_nonneg δ)
    _ = (d : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 := by ring

end AppendixALemmas

end Papers.arxiv_2109_14213
