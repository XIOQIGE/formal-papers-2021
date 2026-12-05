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

public import Papers.arxiv_2109_14213.AMSGradEGBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extra Gradient AMSGrad with Dual Rate Decay (AMSGrad-EG-DRD): Definitions and Appendix B

Algorithm 2 (`\ref{alg-amsgrad-DRD}`, `\ref{eqn-amsgrad-drd}`) and Appendix B lemmas
(`\ref{lemma-amsgrad-drd-1}` through `\ref{lemma-amsgrad-drd-4}` plus the dual rate-decay sum
estimate) from Dou and Li (`arXiv:2109.14213v1`), *On the One-sided Convergence of Adam-type
Algorithms in Non-convex Non-concave Min-max Optimization*, on the two-block product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))` (`d = n₁ + n₂`).

Note on Algorithm 2 (`main.tex:207-209` vs. `main.tex:519`): `main.tex:207` retains an unremoved
Algorithm 1 real-update line immediately overridden by lines 208–209 and Eq. `eqn-amsgrad-drd`
(`main.tex:519`), which apply constant step size `η` to `x_t` and `O(1/√t)` decayed step size
`η / √t` to `y_t`.

## Main declarations

- `amsgradDrdHX`, `amsgradDrdHhatX`, `amsgradDrdHY`, `amsgradDrdHhatY`: primal and dual diagonal
  preconditioners `H_t^x, Ĥ_t^x, H_t^y, Ĥ_t^y`.
- `amsgradEGDrdIter`, `amsgradEGDrdShadow`: main and shadow iterates of Algorithm 2.
- `amsgradEGDrdDetState`, `amsgradEGDrdDetIter`, `amsgradEGDrdDetShadow`: deterministic
  exact-gradient specializations of Algorithm 2.
- `lemma_amsgrad_drd_1`, `lemma_amsgrad_drd_2`, `lemma_amsgrad_drd_3`, `lemma_amsgrad_drd_4`,
  `amsgrad_drd_dual_sum`: Appendix B intermediate bounds under one-sided MVI.

## Source correspondence

- `main.tex:193-212` (``), `main.tex:513-522` (``):
  `amsgradDrdHX`, `amsgradDrdHhatX`, `amsgradDrdHY`, `amsgradDrdHhatY`, `amsgradEGDrdIter`,
  `amsgradEGDrdShadow`.
- `main.tex:524-527` (``): `lemma_amsgrad_drd_1`.
- `main.tex:529-539` (``): `lemma_amsgrad_drd_2`.
- `main.tex:573-576` (``): `lemma_amsgrad_drd_3`.
- `main.tex:577-579` (``): `lemma_amsgrad_drd_4`.
- `main.tex:580-584`: `amsgrad_drd_dual_step_norm_sq`, `amsgrad_drd_dual_sum`.
-/

open scoped InnerProductSpace BigOperators

public section

namespace Papers.arxiv_2109_14213

/-! ### Momentum Block Projections and Algorithm 2 Definitions -/

section AlgorithmDRDDefs

variable {n₁ n₂ : ℕ}

private lemma withLp_fst_toLp {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).fst = a := rfl

private lemma withLp_snd_toLp {E₁ E₂ : Type*} (a : E₁) (b : E₂) :
    (WithLp.toLp 2 (a, b)).snd = b := rfl

private lemma withLp_fst_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (u v : WithLp 2 (E₁ × E₂)) : (u + v).fst = u.fst + v.fst := rfl

private lemma withLp_fst_smul {E₁ E₂ : Type*} [SMul ℝ E₁] [SMul ℝ E₂]
    (c : ℝ) (u : WithLp 2 (E₁ × E₂)) : (c • u).fst = c • u.fst := rfl

private lemma withLp_snd_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (u v : WithLp 2 (E₁ × E₂)) : (u + v).snd = u.snd + v.snd := rfl

private lemma withLp_snd_smul {E₁ E₂ : Type*} [SMul ℝ E₁] [SMul ℝ E₂]
    (c : ℝ) (u : WithLp 2 (E₁ × E₂)) : (c • u).snd = c • u.snd := rfl

private theorem amsgradMom_prod_projections (β₁ : ℕ → ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    ((amsgradMom β₁ g gHat t).fst =
        amsgradMom β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t ∧
      (amsgradMomHat β₁ g gHat t).fst =
        amsgradMomHat β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t) ∧
    ((amsgradMom β₁ g gHat t).snd =
        amsgradMom β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t ∧
      (amsgradMomHat β₁ g gHat t).snd =
        amsgradMomHat β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t) := by
  induction t with
  | zero => simp
  | succ r ih =>
    have hf1 : (amsgradMom β₁ g gHat (r + 1)).fst =
        amsgradMom β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) (r + 1) := by
      rw [amsgradMom_succ, amsgradMom_succ, amsgradMomStep_apply, amsgradMomStep_apply,
        withLp_fst_add, withLp_fst_smul, withLp_fst_smul, ih.1.2]
    have hf2 : (amsgradMomHat β₁ g gHat (r + 1)).fst =
        amsgradMomHat β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) (r + 1) := by
      rw [amsgradMomHat_succ, amsgradMomHat_succ, amsgradMomStep_apply, amsgradMomStep_apply,
        withLp_fst_add, withLp_fst_smul, withLp_fst_smul, hf1]
    have hs1 : (amsgradMom β₁ g gHat (r + 1)).snd =
        amsgradMom β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) (r + 1) := by
      rw [amsgradMom_succ, amsgradMom_succ, amsgradMomStep_apply, amsgradMomStep_apply,
        withLp_snd_add, withLp_snd_smul, withLp_snd_smul, ih.2.2]
    have hs2 : (amsgradMomHat β₁ g gHat (r + 1)).snd =
        amsgradMomHat β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) (r + 1) := by
      rw [amsgradMomHat_succ, amsgradMomHat_succ, amsgradMomStep_apply, amsgradMomStep_apply,
        withLp_snd_add, withLp_snd_smul, withLp_snd_smul, hs1]
    exact ⟨⟨hf1, hf2⟩, ⟨hs1, hs2⟩⟩

/-- Primal block projection of `amsgradMom` on `WithLp 2 (E₁ × E₂)`. -/
@[simp, grind =] theorem amsgradMom_fst (β₁ : ℕ → ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradMom β₁ g gHat t).fst = amsgradMom β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t :=
  (amsgradMom_prod_projections β₁ g gHat t).1.1

/-- Primal projection of `amsgradMomHat`. -/
@[simp, grind =] theorem amsgradMomHat_fst (β₁ : ℕ → ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradMomHat β₁ g gHat t).fst =
      amsgradMomHat β₁ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t :=
  (amsgradMom_prod_projections β₁ g gHat t).1.2

/-- Dual projection of `amsgradMom`. -/
@[simp, grind =] theorem amsgradMom_snd (β₁ : ℕ → ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradMom β₁ g gHat t).snd = amsgradMom β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t :=
  (amsgradMom_prod_projections β₁ g gHat t).2.1

/-- Dual projection of `amsgradMomHat`. -/
@[simp, grind =] theorem amsgradMomHat_snd (β₁ : ℕ → ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradMomHat β₁ g gHat t).snd =
      amsgradMomHat β₁ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t :=
  (amsgradMom_prod_projections β₁ g gHat t).2.2

/-- Primal shadow-step diagonal preconditioner `H_t^x` in Algorithm 2 (`alg-amsgrad-DRD`). -/
noncomputable def amsgradDrdHX (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (t : ℕ) : Fin n₁ → ℝ :=
  amsgradH δ β₂ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t

/-- Primal real-step diagonal preconditioner `Ĥ_t^x` in Algorithm 2 (`alg-amsgrad-DRD`). -/
noncomputable def amsgradDrdHhatX (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (t : ℕ) : Fin n₁ → ℝ :=
  amsgradHhat δ β₂ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t

/-- Dual shadow-step diagonal preconditioner `H_t^y` in Algorithm 2 (`alg-amsgrad-DRD`). -/
noncomputable def amsgradDrdHY (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (t : ℕ) : Fin n₂ → ℝ :=
  amsgradH δ β₂ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t

/-- Dual real-step diagonal preconditioner `Ĥ_t^y` in Algorithm 2 (`alg-amsgrad-DRD`). -/
noncomputable def amsgradDrdHhatY (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (t : ℕ) : Fin n₂ → ℝ :=
  amsgradHhat δ β₂ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t

@[simp, grind =] theorem amsgradDrdHX_apply (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradDrdHX δ β₂ g gHat t = amsgradH δ β₂ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t :=
  by unfold amsgradDrdHX; rfl

@[simp, grind =] theorem amsgradDrdHhatX_apply (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradDrdHhatX δ β₂ g gHat t =
      amsgradHhat δ β₂ (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t := by
  unfold amsgradDrdHhatX; rfl

@[simp, grind =] theorem amsgradDrdHY_apply (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradDrdHY δ β₂ g gHat t = amsgradH δ β₂ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t :=
  by unfold amsgradDrdHY; rfl

@[simp, grind =] theorem amsgradDrdHhatY_apply (δ β₂ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradDrdHhatY δ β₂ g gHat t =
      amsgradHhat δ β₂ (fun k ↦ (g k).snd) (fun k ↦ (gHat k).snd) t := by
  unfold amsgradDrdHhatY; rfl

/-- Main iterates `z_t = (x_t, y_t)` of Algorithm 2 (`AMSGrad-EG-DRD`). -/
noncomputable def amsgradEGDrdIter (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))
  | 0 => z₀
  | t + 1 =>
    let prev := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t
    let mHat := amsgradMomHat β₁ g gHat (t + 1)
    WithLp.toLp 2
      (prev.fst + η • diagMul (diagInv (amsgradDrdHhatX δ β₂ g gHat (t + 1))) mHat.fst,
        prev.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradDrdHhatY δ β₂ g gHat (t + 1))) mHat.snd)

/-- Shadow iterates `ẑ_t = (x̂_t, ŷ_t)` of Algorithm 2 (`AMSGrad-EG-DRD`). -/
noncomputable def amsgradEGDrdShadow (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))
  | 0 => z₀
  | t + 1 =>
    let prev := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t
    let m := amsgradMom β₁ g gHat (t + 1)
    WithLp.toLp 2
      (prev.fst + η • diagMul (diagInv (amsgradDrdHX δ β₂ g gHat (t + 1))) m.fst,
        prev.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradDrdHY δ β₂ g gHat (t + 1))) m.snd)

@[simp, grind =] theorem amsgradEGDrdIter_zero (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat 0 = z₀ := by
  unfold amsgradEGDrdIter; rfl

@[simp, grind =] theorem amsgradEGDrdIter_succ (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat (t + 1) =
      WithLp.toLp 2
        ((amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t).fst +
            η • diagMul (diagInv (amsgradDrdHhatX δ β₂ g gHat (t + 1)))
              (amsgradMomHat β₁ g gHat (t + 1)).fst,
          (amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t).snd +
            (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (amsgradDrdHhatY δ β₂ g gHat (t + 1)))
                (amsgradMomHat β₁ g gHat (t + 1)).snd) := by
  rw [amsgradEGDrdIter]

@[simp, grind =] theorem amsgradEGDrdShadow_zero (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat 0 = z₀ := by
  unfold amsgradEGDrdShadow; rfl

@[simp, grind =] theorem amsgradEGDrdShadow_succ (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat (t + 1) =
      WithLp.toLp 2
        ((amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t).fst +
            η • diagMul (diagInv (amsgradDrdHX δ β₂ g gHat (t + 1)))
              (amsgradMom β₁ g gHat (t + 1)).fst,
          (amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t).snd +
            (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (amsgradDrdHY δ β₂ g gHat (t + 1)))
                (amsgradMom β₁ g gHat (t + 1)).snd) := by
  rw [amsgradEGDrdShadow]

/-- Componentwise reduction of the primal iterate `(amsgradEGDrdIter ... t).fst` to `amsgradEGIter`
on `EuclideanSpace ℝ (Fin n₁)`. -/
theorem amsgradEGDrdIter_fst_eq (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t).fst =
      amsgradEGIter η δ β₁ β₂ z₀.fst (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t := by
  induction t with
  | zero => simp
  | succ r ih =>
    rw [amsgradEGDrdIter_succ, amsgradEGIter_succ]
    simp only [withLp_fst_toLp, amsgradDrdHhatX_apply, amsgradMomHat_fst, ih]

/-- Componentwise reduction of the primal shadow `(amsgradEGDrdShadow ... t).fst` to
`amsgradEGShadow` on `EuclideanSpace ℝ (Fin n₁)`. -/
theorem amsgradEGDrdShadow_fst_eq (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    (amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat t).fst =
      amsgradEGShadow η δ β₁ β₂ z₀.fst (fun k ↦ (g k).fst) (fun k ↦ (gHat k).fst) t := by
  cases t with
  | zero => simp
  | succ r =>
    rw [amsgradEGDrdShadow_succ, amsgradEGShadow_succ]
    simp only [withLp_fst_toLp, amsgradDrdHX_apply, amsgradMom_fst, amsgradEGDrdIter_fst_eq]

/-- Deterministic state `(z_t, m̂_t, (v̂_t^x, v̂_t^y))` of Algorithm 2 (`AMSGrad-EG-DRD`). -/
noncomputable def amsgradEGDrdDetState (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ×
      ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))
  | 0 => (z₀, 0, (0, 0))
  | t + 1 =>
    let st := amsgradEGDrdDetState η δ β₁ β₂ V z₀ t
    let g := V st.1
    let m := amsgradMomStep (β₁ (t + 1)) st.2.1 g
    let vx := fun i ↦ amsgradVelStep β₂ (st.2.2.1 i) (g.fst i)
    let vy := fun l ↦ amsgradVelStep β₂ (st.2.2.2 l) (g.snd l)
    let zHat := WithLp.toLp 2
      (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vx)) m.fst,
        st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradPrecond δ vy)) m.snd)
    let gHat := V zHat
    let mHat := amsgradMomStep (β₁ (t + 1)) m gHat
    let vxHat := fun i ↦ amsgradVelStep β₂ (vx i) (gHat.fst i)
    let vyHat := fun l ↦ amsgradVelStep β₂ (vy l) (gHat.snd l)
    let zNext := WithLp.toLp 2
      (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vxHat)) mHat.fst,
        st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradPrecond δ vyHat)) mHat.snd)
    (zNext, mHat, (vxHat, vyHat))

/-- Deterministic iterates `z_t` of Algorithm 2 (`AMSGrad-EG-DRD`). -/
noncomputable def amsgradEGDrdDetIter (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
  (amsgradEGDrdDetState η δ β₁ β₂ V z₀ t).1

/-- Deterministic shadow iterates `ẑ_t` of Algorithm 2 (`AMSGrad-EG-DRD`). -/
noncomputable def amsgradEGDrdDetShadow (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))
  | 0 => z₀
  | t + 1 =>
    let st := amsgradEGDrdDetState η δ β₁ β₂ V z₀ t
    let g := V st.1
    let m := amsgradMomStep (β₁ (t + 1)) st.2.1 g
    let vx := fun i ↦ amsgradVelStep β₂ (st.2.2.1 i) (g.fst i)
    let vy := fun l ↦ amsgradVelStep β₂ (st.2.2.2 l) (g.snd l)
    WithLp.toLp 2
      (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vx)) m.fst,
        st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradPrecond δ vy)) m.snd)

@[simp, grind =] theorem amsgradEGDrdDetState_zero (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    amsgradEGDrdDetState η δ β₁ β₂ V z₀ 0 = (z₀, 0, (0, 0)) := by
  unfold amsgradEGDrdDetState; rfl

theorem amsgradEGDrdDetState_succ (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradEGDrdDetState η δ β₁ β₂ V z₀ (t + 1) =
      let st := amsgradEGDrdDetState η δ β₁ β₂ V z₀ t
      let g := V st.1
      let m := amsgradMomStep (β₁ (t + 1)) st.2.1 g
      let vx := fun i ↦ amsgradVelStep β₂ (st.2.2.1 i) (g.fst i)
      let vy := fun l ↦ amsgradVelStep β₂ (st.2.2.2 l) (g.snd l)
      let zHat := WithLp.toLp 2
        (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vx)) m.fst,
          st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (amsgradPrecond δ vy)) m.snd)
      let gHat := V zHat
      let mHat := amsgradMomStep (β₁ (t + 1)) m gHat
      let vxHat := fun i ↦ amsgradVelStep β₂ (vx i) (gHat.fst i)
      let vyHat := fun l ↦ amsgradVelStep β₂ (vy l) (gHat.snd l)
      let zNext := WithLp.toLp 2
        (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vxHat)) mHat.fst,
          st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (amsgradPrecond δ vyHat)) mHat.snd)
      (zNext, mHat, (vxHat, vyHat)) := by
  rw [amsgradEGDrdDetState]

@[simp, grind =] theorem amsgradEGDrdDetIter_apply (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradEGDrdDetIter η δ β₁ β₂ V z₀ t = (amsgradEGDrdDetState η δ β₁ β₂ V z₀ t).1 := by
  unfold amsgradEGDrdDetIter; rfl

@[simp, grind =] theorem amsgradEGDrdDetShadow_zero (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ 0 = z₀ := by
  unfold amsgradEGDrdDetShadow; rfl

theorem amsgradEGDrdDetShadow_succ (η δ : ℝ) (β₁ : ℕ → ℝ) (β₂ : ℝ)
    (V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) (t : ℕ) :
    amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (t + 1) =
      let st := amsgradEGDrdDetState η δ β₁ β₂ V z₀ t
      let g := V st.1
      let m := amsgradMomStep (β₁ (t + 1)) st.2.1 g
      let vx := fun i ↦ amsgradVelStep β₂ (st.2.2.1 i) (g.fst i)
      let vy := fun l ↦ amsgradVelStep β₂ (st.2.2.2 l) (g.snd l)
      WithLp.toLp 2
        (st.1.fst + η • diagMul (diagInv (amsgradPrecond δ vx)) m.fst,
          st.1.snd + (η / Real.sqrt ((t + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (amsgradPrecond δ vy)) m.snd) := by
  rw [amsgradEGDrdDetShadow]

end AlgorithmDRDDefs

/-! ### Appendix B Intermediate Lemmas (`lemma-amsgrad-drd-1`..`4` and Dual Rate-Decay Sum) -/

section AppendixBLemmas

variable {n₁ n₂ : ℕ}

private lemma norm_fst_le_prod
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [prod_norm_sq_eq]; linarith [sq_nonneg ‖z.snd‖]
  nlinarith [norm_nonneg z, norm_nonneg z.fst]

private lemma norm_snd_le_prod
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [prod_norm_sq_eq]; linarith [sq_nonneg ‖z.fst‖]
  nlinarith [norm_nonneg z, norm_nonneg z.snd]

/-- Repaired Lemma B.1 (`main.tex:524-527`, ``) under one-sided MVI:
includes the primal shadow displacement `η G / δ` in the momentum error term. -/
theorem lemma_amsgrad_drd_1 {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ}
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {z₀ zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G)
    (hz : ‖amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat (t - 1)‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) (hmvi : IsOneSidedMVI V zStar) :
    let z := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat
    let HhatX := amsgradDrdHhatX δ β₂ g gHat
    diagNormSq (HhatX t) ((z t).fst - zStar.fst) ≤
      diagNormSq (HhatX t) ((z (t - 1)).fst - zStar.fst) -
        diagNormSq (HhatX t) ((z (t - 1)).fst - (zHat t).fst) +
        diagNormSq (HhatX t) ((zHat t).fst - (z t).fst) +
        2 * η * ⟪(gHat t).fst - (V (zHat t)).fst, (zHat t).fst - zStar.fst⟫_ℝ +
        4 * η * β₁ t * G * (2 * D + η * G / δ) := by
  intro z zHat HhatX
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  let gX : ℕ → EuclideanSpace ℝ (Fin n₁) := fun j ↦ (g j).fst
  let gHatX : ℕ → EuclideanSpace ℝ (Fin n₁) := fun j ↦ (gHat j).fst
  let x := amsgradEGIter η δ β₁ β₂ z₀.fst gX gHatX
  let xHat := amsgradEGShadow η δ β₁ β₂ z₀.fst gX gHatX
  have hx_eq : ∀ s, (z s).fst = x s := fun s ↦ amsgradEGDrdIter_fst_eq η δ β₁ β₂ z₀ g gHat s
  have hxHat_eq : ∀ s, (zHat s).fst = xHat s :=
    fun s ↦ amsgradEGDrdShadow_fst_eq η δ β₁ β₂ z₀ g gHat s
  have heq := lemma_amsgrad_2_eq (η := η) (δ := δ) (β₂ := β₂) (β₁ := β₁) (z₀ := z₀.fst)
    (g := gX) (gHat := gHatX) hδ ht zStar.fst
  dsimp only at heq
  have hgX : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gX (s - 1)‖ ≤ G :=
    fun s hs ↦ (norm_fst_le_prod (g (s - 1))).trans (hg s hs)
  have hgHatX : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gHatX s‖ ≤ G :=
    fun s hs ↦ (norm_fst_le_prod (gHat s)).trans (hgHat s hs)
  have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨hb0, _⟩ := hβ₁ (k + 1) hk
  obtain ⟨hm_le, _⟩ := amsgradMom_norm_le hG hβ₁ hgX hgHatX
  have hH_ge : ∀ i, δ ≤ amsgradH δ β₂ gX gHatX (k + 1) i :=
    fun i ↦ (amsgradH_bounds hG hβ₂0 hβ₂1 hgX hgHatX i).1
  have hxHat_step : ‖xHat (k + 1) - x k‖ ≤ η * G / δ := by
    rw [show xHat (k + 1) - x k =
      η • diagMul (diagInv (amsgradH δ β₂ gX gHatX (k + 1))) (amsgradMom β₁ gX gHatX (k + 1))
      from by dsimp only [xHat, x]; rw [amsgradEGShadow_succ, add_sub_cancel_left]]
    exact (norm_smul_diagMul_diagInv_le hδ hη hH_ge _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hη) hδ.le)
  have hxHat_dist : ‖xHat (k + 1) - zStar.fst‖ ≤ 2 * D + η * G / δ := by
    have hxk : ‖x k‖ ≤ D := by rw [← hx_eq k]; exact (norm_fst_le_prod _).trans hz
    have hxs : ‖zStar.fst‖ ≤ D := (norm_fst_le_prod zStar).trans hzStar
    have hsub := (norm_sub_le (x k) zStar.fst).trans (add_le_add hxk hxs)
    calc ‖xHat (k + 1) - zStar.fst‖
        = ‖(xHat (k + 1) - x k) + (x k - zStar.fst)‖ := by congr 1; abel
      _ ≤ ‖xHat (k + 1) - x k‖ + ‖x k - zStar.fst‖ := norm_add_le _ _
      _ ≤ η * G / δ + (D + D) := add_le_add hxHat_step hsub
      _ = 2 * D + η * G / δ := by ring
  have hmHat_split : amsgradMomHat β₁ gX gHatX (k + 1) =
      ((V (zHat (k + 1))).fst + (gHatX (k + 1) - (V (zHat (k + 1))).fst)) +
        β₁ (k + 1) • (amsgradMom β₁ gX gHatX (k + 1) - gHatX (k + 1)) := by
    rw [amsgradMomHat_succ, amsgradMomStep_apply]; module
  have hcs : ⟪amsgradMom β₁ gX gHatX (k + 1) - gHatX (k + 1), xHat (k + 1) - zStar.fst⟫_ℝ ≤
      2 * G * (2 * D + η * G / δ) := (real_inner_le_norm _ _).trans (mul_le_mul
    ((norm_sub_le _ _).trans (by linarith [hgHatX (k + 1) hk])) hxHat_dist (norm_nonneg _)
    (by positivity))
  have hinner : 2 * η * ⟪amsgradMomHat β₁ gX gHatX (k + 1), xHat (k + 1) - zStar.fst⟫_ℝ ≤
      2 * η * ⟪gHatX (k + 1) - (V (zHat (k + 1))).fst, xHat (k + 1) - zStar.fst⟫_ℝ +
        4 * η * β₁ (k + 1) * G * (2 * D + η * G / δ) := by
    rw [hmHat_split, inner_add_left, inner_add_left, real_inner_smul_left]
    have hmvi_le : ⟪(V (zHat (k + 1))).fst, xHat (k + 1) - zStar.fst⟫_ℝ ≤ 0 := by
      rw [← hxHat_eq (k + 1)]
      exact isOneSidedMVI_iff.mp hmvi (zHat (k + 1))
    have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * η * β₁ (k + 1) by positivity)
    nlinarith
  rw [hx_eq (k + 1), hx_eq (k + 1 - 1), hxHat_eq (k + 1)]
  dsimp only [HhatX]; rw [amsgradDrdHhatX_apply]
  linarith

/-- Lemma B.2 (`main.tex:529-539`, ``): upper bound on the primal
shadow-to-real step error `‖x̂_t - x_t‖_{Ĥ_t^x}²` in terms of the full block difference
`‖ẑ_t - z_{t-1}‖_{Ĥ_t}²`. -/
theorem lemma_amsgrad_drd_2 {η δ β₂ G L : ℝ} {β₁ : ℕ → ℝ}
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {t : ℕ} (ht : 1 ≤ t)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) :
    let z := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat
    let Hx := amsgradDrdHX δ β₂ g gHat
    let HhatX := amsgradDrdHhatX δ β₂ g gHat
    let HhatY := amsgradDrdHhatY δ β₂ g gHat
    let mX := fun s ↦ (amsgradMom β₁ g gHat s).fst
    diagNormSq (HhatX t) ((zHat t).fst - (z t).fst) ≤
      2 * η ^ 2 * diagNormSq (HhatX t)
        (diagMul (fun i ↦ (Hx t i)⁻¹ - (HhatX t i)⁻¹) (mX t)) +
        16 * η ^ 2 * G ^ 2 * (β₁ t) ^ 2 / δ +
        (12 * η ^ 2 * L ^ 2 / δ ^ 2) *
          blockDiagNormSq (HhatX t) (HhatY t) (zHat t - z (t - 1)) +
        12 * η ^ 2 * (diagNormSq (diagInv (HhatX t)) ((gHat t).fst - (V (zHat t)).fst) +
          diagNormSq (diagInv (Hx t)) ((g (t - 1)).fst - (V (z (t - 1))).fst)) := by
  intro z zHat Hx HhatX HhatY mX
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  let gX : ℕ → EuclideanSpace ℝ (Fin n₁) := fun j ↦ (g j).fst
  let gHatX : ℕ → EuclideanSpace ℝ (Fin n₁) := fun j ↦ (gHat j).fst
  let gY : ℕ → EuclideanSpace ℝ (Fin n₂) := fun j ↦ (g j).snd
  let gHatY : ℕ → EuclideanSpace ℝ (Fin n₂) := fun j ↦ (gHat j).snd
  have hgX : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gX (s - 1)‖ ≤ G :=
    fun s hs ↦ (norm_fst_le_prod (g (s - 1))).trans (hg s hs)
  have hgHatX : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gHatX s‖ ≤ G :=
    fun s hs ↦ (norm_fst_le_prod (gHat s)).trans (hgHat s hs)
  have hgY : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gY (s - 1)‖ ≤ G :=
    fun s hs ↦ (norm_snd_le_prod (g (s - 1))).trans (hg s hs)
  have hgHatY : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gHatY s‖ ≤ G :=
    fun s hs ↦ (norm_snd_le_prod (gHat s)).trans (hgHat s hs)
  have hk : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub := icc_sub (Nat.le_succ k)
  obtain ⟨hm_le, _⟩ := amsgradMom_norm_le hG hβ₁ hgX hgHatX
  obtain ⟨_, hmHat_p⟩ := amsgradMom_norm_le hG (fun s hs ↦ hβ₁ s (hsub s hs))
    (fun s hs ↦ hgX s (hsub s hs)) (fun s hs ↦ hgHatX s (hsub s hs))
  have hH_ge : ∀ i, δ ≤ Hx (k + 1) i :=
    fun i ↦ (amsgradH_bounds (δ := δ) (g := gX) (gHat := gHatX) hG hβ₂0 hβ₂1 hgX hgHatX i).1
  have hH_le : ∀ i, Hx (k + 1) i ≤ HhatX (k + 1) i :=
    fun i ↦ (amsgradH_bounds (δ := δ) (g := gX) (gHat := gHatX) hG hβ₂0 hβ₂1 hgX hgHatX i).2.1
  have hHhat_ge : ∀ i, δ ≤ HhatX (k + 1) i := fun i ↦ (hH_ge i).trans (hH_le i)
  have hHhatY_ge : ∀ l, δ ≤ HhatY (k + 1) l := fun l ↦
    (amsgradH_bounds (δ := δ) (g := gY) (gHat := gHatY) hG hβ₂0 hβ₂1 hgY hgHatY l).1.trans
      (amsgradH_bounds (δ := δ) (g := gY) (gHat := gHatY) hG hβ₂0 hβ₂1 hgY hgHatY l).2.1
  have hH_pos : ∀ i, 0 < Hx (k + 1) i := fun i ↦ lt_of_lt_of_le hδ (hH_ge i)
  have hHhat_pos : ∀ i, 0 < HhatX (k + 1) i := fun i ↦ lt_of_lt_of_le hδ (hHhat_ge i)
  let u₁ := diagMul (diagInv (HhatX (k + 1)))
    ((amsgradMomHat β₁ g gHat (k + 1)).fst - mX (k + 1))
  let u₂ := diagMul (fun i ↦ (HhatX (k + 1) i)⁻¹ - (Hx (k + 1) i)⁻¹) (mX (k + 1))
  have hxdiff : (zHat (k + 1)).fst - (z (k + 1)).fst = (-η) • (u₁ + u₂) := by
    ext i
    simp only [zHat, z, u₁, u₂, mX, Hx, HhatX, amsgradEGDrdShadow_succ, amsgradEGDrdIter_succ,
      withLp_fst_toLp, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMul_apply, diagInv_apply]
    ring
  have hstep1 : diagNormSq (HhatX (k + 1)) ((zHat (k + 1)).fst - (z (k + 1)).fst) ≤
      2 * η ^ 2 * diagNormSq (HhatX (k + 1)) u₁ +
        2 * η ^ 2 * diagNormSq (HhatX (k + 1)) u₂ := by
    rw [hxdiff, diagNormSq_smul, neg_sq]
    have h2 := diagNormSq_add_le_two (fun i ↦ (hHhat_pos i).le) u₁ u₂
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η; nlinarith
  have hu₂_eq : diagNormSq (HhatX (k + 1)) u₂ = diagNormSq (HhatX (k + 1))
      (diagMul (fun i ↦ (Hx (k + 1) i)⁻¹ - (HhatX (k + 1) i)⁻¹) (mX (k + 1))) := by
    simp only [u₂, diagNormSq_apply, diagMul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu₁_eq : diagNormSq (HhatX (k + 1)) u₁ = diagNormSq (diagInv (HhatX (k + 1)))
      ((amsgradMomHat β₁ g gHat (k + 1)).fst - mX (k + 1)) :=
    diagNormSq_diagMul_inv (fun i ↦ (hHhat_pos i).ne') _
  have hm_diff : (amsgradMomHat β₁ g gHat (k + 1)).fst - mX (k + 1) =
      β₁ (k + 1) • (amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k) +
        (1 - β₁ (k + 1)) • (gHatX (k + 1) - gX k) := by
    have hm1 : mX (k + 1) =
        β₁ (k + 1) • amsgradMomHat β₁ gX gHatX k + (1 - β₁ (k + 1)) • gX k := by
      dsimp only [mX]; rw [amsgradMom_fst, amsgradMom_succ, amsgradMomStep_apply]
    have hm2 : (amsgradMomHat β₁ g gHat (k + 1)).fst =
        β₁ (k + 1) • mX (k + 1) + (1 - β₁ (k + 1)) • gHatX (k + 1) := by
      dsimp only [mX]; rw [amsgradMomHat_fst, amsgradMom_fst, amsgradMomHat_succ,
        amsgradMomStep_apply]
    rw [hm2]; nth_rw 2 [hm1]
    dsimp only [mX]; rw [amsgradMom_fst]; module
  have hm_term : diagNormSq (diagInv (HhatX (k + 1)))
      (β₁ (k + 1) • (amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k)) ≤
      4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ := by
    rw [diagNormSq_smul]
    have hinv := diagNormSq_inv_le_div hδ hHhat_ge
      (amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k)
    have hnorm : ‖amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k‖ ≤ 2 * G :=
      (norm_sub_le _ _).trans (by linarith)
    have h_nn := norm_nonneg (amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k)
    have hnsq : ‖amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k‖ ^ 2 ≤
        4 * G ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (hinv.trans (div_le_div_of_nonneg_right hnsq hδ.le)) (sq_nonneg (β₁ (k + 1)))
    linarith [show (β₁ (k + 1)) ^ 2 * (4 * G ^ 2 / δ) =
      4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ by ring]
  let εHat := gHatX (k + 1) - (V (zHat (k + 1))).fst
  let εPrev := gX k - (V (z k)).fst
  have hg_split : gHatX (k + 1) - gX k =
      ((V (zHat (k + 1))).fst - (V (z k)).fst) + εHat + (-εPrev) := by
    dsimp only [εHat, εPrev]; abel
  have hg_term : diagNormSq (diagInv (HhatX (k + 1))) ((1 - β₁ (k + 1)) • (gHatX (k + 1) - gX k)) ≤
      3 * ((L ^ 2 / δ ^ 2) * blockDiagNormSq (HhatX (k + 1)) (HhatY (k + 1)) (zHat (k + 1) - z k) +
        diagNormSq (diagInv (HhatX (k + 1))) εHat + diagNormSq (diagInv (Hx (k + 1))) εPrev) := by
    rw [diagNormSq_smul]
    obtain ⟨hb0, hb1⟩ := hβ₁ (k + 1) hk
    have h1b_sq : (1 - β₁ (k + 1)) ^ 2 ≤ 1 := by nlinarith
    have hnn := diagNormSq_nonneg (diagInv_nonneg hHhat_pos) (gHatX (k + 1) - gX k)
    have h3 := diagNormSq_add3_le_three (diagInv_nonneg hHhat_pos)
      ((V (zHat (k + 1))).fst - (V (z k)).fst) εHat (-εPrev)
    rw [← hg_split] at h3
    have hneg_eq : diagNormSq (diagInv (HhatX (k + 1))) (-εPrev) =
        diagNormSq (diagInv (HhatX (k + 1))) εPrev := by simp [diagNormSq_apply]
    have hmono := diagNormSq_inv_mono hH_pos hH_le εPrev
    have hlip_term : diagNormSq (diagInv (HhatX (k + 1)))
        ((V (zHat (k + 1))).fst - (V (z k)).fst) ≤
        (L ^ 2 / δ ^ 2) *
          blockDiagNormSq (HhatX (k + 1)) (HhatY (k + 1)) (zHat (k + 1) - z k) := by
      have h1 := diagNormSq_inv_le_div hδ hHhat_ge ((V (zHat (k + 1))).fst - (V (z k)).fst)
      have h2 : ‖(V (zHat (k + 1))).fst - (V (z k)).fst‖ ≤ L * ‖zHat (k + 1) - z k‖ :=
        (norm_fst_le_prod (V (zHat (k + 1)) - V (z k))).trans (hLip (zHat (k + 1)) (z k))
      have h2sq : ‖(V (zHat (k + 1))).fst - (V (z k)).fst‖ ^ 2 ≤
          L ^ 2 * ‖zHat (k + 1) - z k‖ ^ 2 := by
        have hLnn : 0 ≤ L * ‖zHat (k + 1) - z k‖ := mul_nonneg hL (norm_nonneg _)
        nlinarith [norm_nonneg ((V (zHat (k + 1))).fst - (V (z k)).fst)]
      have hblk : δ * ‖zHat (k + 1) - z k‖ ^ 2 ≤
          blockDiagNormSq (HhatX (k + 1)) (HhatY (k + 1)) (zHat (k + 1) - z k) := by
        rw [prod_norm_sq_eq, mul_add, blockDiagNormSq_apply]
        exact add_le_add (mul_norm_sq_le_diagNormSq hHhat_ge _)
          (mul_norm_sq_le_diagNormSq hHhatY_ge _)
      calc diagNormSq (diagInv (HhatX (k + 1))) ((V (zHat (k + 1))).fst - (V (z k)).fst)
          ≤ (L ^ 2 * ‖zHat (k + 1) - z k‖ ^ 2) / δ :=
            h1.trans (div_le_div_of_nonneg_right h2sq hδ.le)
        _ = (L ^ 2 / δ ^ 2) * (δ * ‖zHat (k + 1) - z k‖ ^ 2) := by field_simp [hδ.ne']
        _ ≤ (L ^ 2 / δ ^ 2) *
              blockDiagNormSq (HhatX (k + 1)) (HhatY (k + 1)) (zHat (k + 1) - z k) :=
            mul_le_mul_of_nonneg_left hblk (by positivity)
    nlinarith
  have hu₁_bound : diagNormSq (HhatX (k + 1)) u₁ ≤
      2 * (4 * G ^ 2 * (β₁ (k + 1)) ^ 2 / δ) +
        6 * ((L ^ 2 / δ ^ 2) *
            blockDiagNormSq (HhatX (k + 1)) (HhatY (k + 1)) (zHat (k + 1) - z k) +
          diagNormSq (diagInv (HhatX (k + 1))) εHat + diagNormSq (diagInv (Hx (k + 1))) εPrev) := by
    rw [hu₁_eq, hm_diff]
    have h2 := diagNormSq_add_le_two (diagInv_nonneg hHhat_pos)
      (β₁ (k + 1) • (amsgradMom β₁ gX gHatX (k + 1) - amsgradMomHat β₁ gX gHatX k))
      ((1 - β₁ (k + 1)) • (gHatX (k + 1) - gX k))
    linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hu₁_bound (by positivity : 0 ≤ 2 * η ^ 2))
    (le_refl (2 * η ^ 2 * diagNormSq (HhatX (k + 1)) u₂))
  have hfin := hstep1.trans hcomb
  rw [hu₂_eq] at hfin
  rw [Nat.add_sub_cancel]
  exact hfin.trans_eq (by ring)

/-- Repaired Lemma B.3 (`main.tex:573-576`, ``): primal telescoping sum
bound `≤ 4 n₁ D² (δ + G) ≤ 4 d D² (δ + G)`. -/
theorem lemma_amsgrad_drd_3 {N : ℕ} {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ}
    {z₀ zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G)
    (hz : ∀ t ≤ N, ‖amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat t‖ ≤ D) (hzStar : ‖zStar‖ ≤ D) :
    let z := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat
    let HhatX := amsgradDrdHhatX δ β₂ g gHat
    ∑ t ∈ Finset.Icc 1 N,
      (diagNormSq (HhatX t) ((z (t - 1)).fst - zStar.fst) -
        diagNormSq (HhatX t) ((z t).fst - zStar.fst)) ≤
      4 * (n₁ : ℝ) * D ^ 2 * (δ + G) := by
  intro z HhatX
  have h4 := lemma_amsgrad_4 (η := η) (δ := δ) (β₂ := β₂) (β₁ := β₁)
    (z₀ := z₀.fst) (zStar := zStar.fst)
    (g := fun k ↦ (g k).fst) (gHat := fun k ↦ (gHat k).fst) hN hδ hG hβ₂0 hβ₂1
    (fun s hs ↦ (norm_fst_le_prod _).trans (hg s hs))
    (fun s hs ↦ (norm_fst_le_prod _).trans (hgHat s hs))
    (fun t ht ↦ by rw [← amsgradEGDrdIter_fst_eq]; exact (norm_fst_le_prod _).trans (hz t ht))
    ((norm_fst_le_prod _).trans hzStar)
  dsimp only at h4
  refine (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)).trans h4
  simp only [z, HhatX, amsgradDrdHhatX_apply, amsgradEGDrdIter_fst_eq]

/-- Lemma B.4 (`main.tex:577-579`, ``): primal preconditioner
difference sum bound `≤ n₁ G² (δ + G) / δ²`. -/
theorem lemma_amsgrad_drd_4 {N : ℕ} {δ β₂ G : ℝ} {β₁ : ℕ → ℝ}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hδ : 0 < δ) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 N, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G) :
    let Hx := amsgradDrdHX δ β₂ g gHat
    let HhatX := amsgradDrdHhatX δ β₂ g gHat
    let mX := fun t ↦ (amsgradMom β₁ g gHat t).fst
    ∑ t ∈ Finset.Icc 1 N,
      diagNormSq (HhatX t) (diagMul (fun i ↦ (Hx t i)⁻¹ - (HhatX t i)⁻¹) (mX t)) ≤
        (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 := by
  intro Hx HhatX mX
  have h5 := lemma_amsgrad_5 (δ := δ) (β₂ := β₂) (β₁ := β₁)
    (g := fun k ↦ (g k).fst) (gHat := fun k ↦ (gHat k).fst) hδ hG hβ₂0 hβ₂1 hβ₁
    (fun s hs ↦ (norm_fst_le_prod _).trans (hg s hs))
    (fun s hs ↦ (norm_fst_le_prod _).trans (hgHat s hs))
  dsimp only at h5
  refine (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)).trans h5
  simp only [Hx, HhatX, mX, amsgradDrdHX_apply, amsgradDrdHhatX_apply, amsgradMom_fst]

/-- Stepwise dual shadow displacement bound `‖ŷ_t - y_{t-1}‖² ≤ (η² / t) (G² / δ²)`. -/
theorem amsgrad_drd_dual_step_norm_sq {η δ β₂ G : ℝ} {β₁ : ℕ → ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 t, ‖gHat s‖ ≤ G) :
    let z := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat
    ‖(zHat t).snd - (z (t - 1)).snd‖ ^ 2 ≤ (η ^ 2 / (t : ℝ)) * (G ^ 2 / δ ^ 2) := by
  intro z zHat
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  let gY : ℕ → EuclideanSpace ℝ (Fin n₂) := fun j ↦ (g j).snd
  let gHatY : ℕ → EuclideanSpace ℝ (Fin n₂) := fun j ↦ (gHat j).snd
  have hgY : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gY (s - 1)‖ ≤ G :=
    fun s hs ↦ (norm_snd_le_prod (g (s - 1))).trans (hg s hs)
  have hgHatY : ∀ s ∈ Finset.Icc 1 (k + 1), ‖gHatY s‖ ≤ G :=
    fun s hs ↦ (norm_snd_le_prod (gHat s)).trans (hgHat s hs)
  have hm_le := (amsgradMom_norm_le hG hβ₁ hgY hgHatY).1
  have hH_ge : ∀ l, δ ≤ amsgradDrdHY δ β₂ g gHat (k + 1) l := fun l ↦
    (amsgradH_bounds (δ := δ) (g := gY) (gHat := gHatY) hG hβ₂0 hβ₂1 hgY hgHatY l).1
  have hstep : (zHat (k + 1)).snd - (z k).snd =
      (η / Real.sqrt ((k + 1 : ℕ) : ℝ)) •
        diagMul (diagInv (amsgradDrdHY δ β₂ g gHat (k + 1))) (amsgradMom β₁ gY gHatY (k + 1)) := by
    dsimp only [zHat, z]
    rw [amsgradEGDrdShadow_succ, withLp_snd_toLp, add_sub_cancel_left, amsgradMom_snd]
  have hnorm := norm_smul_diagMul_diagInv_le hδ
    (show 0 ≤ η / Real.sqrt ((k + 1 : ℕ) : ℝ) by positivity) hH_ge
    (amsgradMom β₁ gY gHatY (k + 1))
  rw [← hstep] at hnorm
  have hle : ‖(zHat (k + 1)).snd - (z k).snd‖ ≤ η / Real.sqrt ((k + 1 : ℕ) : ℝ) * G / δ :=
    hnorm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by positivity)) hδ.le)
  have hsq : ‖(zHat (k + 1)).snd - (z k).snd‖ ^ 2 ≤
      (η / Real.sqrt ((k + 1 : ℕ) : ℝ) * G / δ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((zHat (k + 1)).snd - (z k).snd)]) hle
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine hsq.trans_eq ?_
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hk_pos.le]
  ring

/-- Dual rate-decay sum bound (`main.tex:581-584`):
`∑_{t=1}^N ‖ŷ_t - y_{t-1}‖² ≤ (η² G² / δ²) (1 + log N)`. -/
theorem amsgrad_drd_dual_sum {N : ℕ} {η δ β₂ G : ℝ} {β₁ : ℕ → ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hη : 0 ≤ η) (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 N, 0 ≤ β₁ s ∧ β₁ s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 N, ‖g (s - 1)‖ ≤ G)
    (hgHat : ∀ s ∈ Finset.Icc 1 N, ‖gHat s‖ ≤ G) :
    let z := amsgradEGDrdIter η δ β₁ β₂ z₀ g gHat
    let zHat := amsgradEGDrdShadow η δ β₁ β₂ z₀ g gHat
    ∑ t ∈ Finset.Icc 1 N, ‖(zHat t).snd - (z (t - 1)).snd‖ ^ 2 ≤
      (η ^ 2 * G ^ 2 / δ ^ 2) * (1 + Real.log (N : ℝ)) := by
  intro z zHat
  have hstep : ∀ t ∈ Finset.Icc 1 N,
      ‖(zHat t).snd - (z (t - 1)).snd‖ ^ 2 ≤ (η ^ 2 * G ^ 2 / δ ^ 2) * ((1 : ℝ) / (t : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hsub := icc_sub (Finset.mem_Icc.mp ht).2
    have h1 := amsgrad_drd_dual_step_norm_sq (z₀ := z₀) (g := g) (gHat := gHat)
      hδ hη hG hβ₂0 hβ₂1 ht1 (fun s hs ↦ hβ₁ s (hsub s hs))
      (fun s hs ↦ hg s (hsub s hs)) (fun s hs ↦ hgHat s (hsub s hs))
    exact h1.trans_eq (by ring)
  calc ∑ t ∈ Finset.Icc 1 N, ‖(zHat t).snd - (z (t - 1)).snd‖ ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 N, (η ^ 2 * G ^ 2 / δ ^ 2) * ((1 : ℝ) / (t : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = (η ^ 2 * G ^ 2 / δ ^ 2) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (η ^ 2 * G ^ 2 / δ ^ 2) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_inv_le_one_add_log hN) (by positivity)

end AppendixBLemmas

end Papers.arxiv_2109_14213
