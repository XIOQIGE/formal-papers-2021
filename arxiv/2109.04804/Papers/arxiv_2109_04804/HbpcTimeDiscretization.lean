module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Zeifang, Jochen Schuetz,
   "Two-derivative deferred correction time discretization for the discontinuous Galerkin
   method", arXiv:2109.04804 (v1), https://arxiv.org/abs/2109.04804, DOI:
   https://doi.org/10.1016/j.jcp.2022.111353. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04804.ButcherTableaus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Continuous Two-Derivative Flux Identity and Semi-Discrete HBPC Time Discretization

Formalization of Section 1 (`introduction.tex`, Eqs. (1)–(4)) and Section 2 (`HBPC_Method.tex`) of
Zeifang and Schuetz (`arXiv:2109.04804v1`):

* **Continuous hyperbolic conservation laws and Lax–Wendroff second-derivative operator**:
  `spatialDiv`, `pdeFirstDerivOp`, `pdeSecondDerivOp`, and `second_time_deriv_eq_pdeSecondDerivOp`
  proving `w_{tt} = -∇_x · (DF(w)[R^(1)(w)]) = R^(2)(w, R^(1)(w))` on smooth `C^2` solutions of
  `w_t + ∇_x · F(w) = 0` via genuine unbounded spatial Fréchet derivatives.
* **Multi-step Hermite–Birkhoff predictor–corrector recurrence (`HBPC(q, k_max)`)**:
  `hbpcTimeLevel` and `hbpcStage`, implementing initial condition `w^{-1,[k],s} := w_0`, 4th-order
  two-point implicit predictor, `kMax` deferred correction sweeps, and first-same-as-last update
  `w^{n+1} := w^{n,[kMax],s}` on `HermiteBirkhoff.TwoDerivTableau`.
* **Generalized stage residual**: exact equivalence between predictor/corrector stage equations and
  `newtonStageResidual α₁ α₂ dt R₁ R₂ b w = 0` (using the repaired corrector right-hand side
  `correctorRhs` retaining `+I_l`).
* **Global order of accuracy `min(4 + kMax, q)`**: global `TauCeti.flowOfLipschitz` convergence
  theorems for general tableaus and instantiated to `butcher4` (order `4`), `butcher6` (order
  `min (4 + kMax) 6`), and `butcher8` (order `min (4 + kMax) 8`), plus a concrete nonlinear ODE
  non-vacuity witness.

## Main declarations

* `Papers.arxiv_2109_04804.spatialDiv`, `Papers.arxiv_2109_04804.pdeFirstDerivOp`,
  `Papers.arxiv_2109_04804.pdeSecondDerivOp`,
  `Papers.arxiv_2109_04804.second_time_deriv_eq_pdeSecondDerivOp`.
* `Papers.arxiv_2109_04804.newtonStageG`, `Papers.arxiv_2109_04804.newtonStageResidual`,
  `Papers.arxiv_2109_04804.predictorRhs`, `Papers.arxiv_2109_04804.correctorRhs`,
  `Papers.arxiv_2109_04804.isHbpcPredictor_iff_newtonStageResidual`,
  `Papers.arxiv_2109_04804.isHbpcCorrectorStep_iff_newtonStageResidual`.
* `Papers.arxiv_2109_04804.hbpcTimeLevel`, `Papers.arxiv_2109_04804.hbpcStage`,
  `Papers.arxiv_2109_04804.hbpcTimeLevel_eq_iterate`,
  `Papers.arxiv_2109_04804.hbpc_algorithm_spec`.
* `Papers.arxiv_2109_04804.hbpcTimeLevel_global_error_le`,
  `Papers.arxiv_2109_04804.hbpc4_global_error_le`,
  `Papers.arxiv_2109_04804.hbpc6_global_error_le`,
  `Papers.arxiv_2109_04804.hbpc8_global_error_le`,
  `Papers.arxiv_2109_04804.witness_hbpc8_nonlinear_sin_ode`.

## Source correspondence

* `introduction.tex` (`arXiv:2109.04804v1`):
  - `\label{eq:hyperbolic}`,
    `\label{eq:second_derivative}` (`introduction.tex:2–26`): `spatialDiv`, `pdeFirstDerivOp`,
    `pdeSecondDerivOp`, `second_time_deriv_eq_pdeSecondDerivOp`.
* `HBPC_Method.tex` (`arXiv:2109.04804v1`):
  - `\label{alg:mdpde}`, `\label{eq:corrector}` (`HBPC_Method.tex:20–47`):
    `hbpcTimeLevel`, `hbpcStage`, `hbpc_algorithm_spec`.
  - Remark (`HBPC_Method.tex:49–51`): `hbpcTimeLevel_global_error_le`, `hbpc4_global_error_le`,
    `hbpc6_global_error_le`, `hbpc8_global_error_le`, `witness_hbpc8_nonlinear_sin_ode`.
  - `\label{eq:Newton_Residual}`,
    `\label{eq:nonlinear_corrector}` (`HBPC_Method.tex:56–73`): `newtonStageG`,
    `newtonStageResidual`, `predictorRhs`, `correctorRhs`,
    `isHbpcPredictor_iff_newtonStageResidual`, `isHbpcCorrectorStep_iff_newtonStageResidual`.

## Formalization Notes

* `HBPC_Method.tex:71`: omits the quadrature integral `+\II_l`
  from the corrector right-hand side `b` (whereas `\label{eq:corrector}` at `HBPC_Method.tex:41`
  includes `+\II_l`). `correctorRhs` includes `+\II_l`; the literal omission counterexample is
  formalized in `Papers.arxiv_2109_04804.erratum_literal_corrector_eq_fails` (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators

/-! ### Continuous Hyperbolic Conservation Laws and Second Time Derivative (`introduction.tex`) -/

section ContinuousConservationLaw

/-- Spatial divergence `∇_x · G` of a vector-valued flux field `G : (Fin d → ℝ) → Fin d → Fin m → ℝ`
evaluated at `x`, defined via directional Fréchet derivatives along the standard basis vectors. -/
noncomputable def spatialDiv {d m : ℕ} (G : (Fin d → ℝ) → Fin d → (Fin m → ℝ))
    (x : Fin d → ℝ) : Fin m → ℝ :=
  fun c ↦ ∑ dir : Fin d, fderiv ℝ (fun y ↦ G y dir c) x (Pi.single dir 1)

/-- Continuous first-derivative spatial operator `R^(1)(u)(x) = -∇_x · F(u(x))` for a conservation
law `w_t + ∇_x · F(w) = 0`. -/
noncomputable def pdeFirstDerivOp {d m : ℕ} (F : (Fin m → ℝ) → Fin d → (Fin m → ℝ))
    (u : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) : Fin m → ℝ :=
  -spatialDiv (fun y ↦ F (u y)) x

/-- Continuous second-derivative spatial operator `R^(2)(u, σ)(x) = -∇_x · (DF(u(x))[σ(x)])`. -/
noncomputable def pdeSecondDerivOp {d m : ℕ} (F : (Fin m → ℝ) → Fin d → (Fin m → ℝ))
    (u σ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) : Fin m → ℝ :=
  -spatialDiv (fun y ↦ fderiv ℝ F (u y) (σ y)) x

/-- Continuous Lax–Wendroff / Cauchy–Kowalevski identity: for a physical flux `F` that is `C^2`
at `w t x` and a space-time solution `w : ℝ → (Fin d → ℝ) → (Fin m → ℝ)` that is `C^2` at
`(t, x)` and satisfies `w_t = R^(1)(w) = -∇_x · F(w)`, the second temporal derivative at `(t, x)`
satisfies `w_{tt} = R^(2)(w, R^(1)(w))`. -/
theorem second_time_deriv_eq_pdeSecondDerivOp {d m : ℕ}
    (F : (Fin m → ℝ) → Fin d → (Fin m → ℝ))
    (w : ℝ → (Fin d → ℝ) → (Fin m → ℝ))
    (t : ℝ) (x : Fin d → ℝ)
    (hF : ContDiffAt ℝ 2 F (w t x))
    (hw_cd : ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hw_pde : ∀ t x, deriv (fun τ ↦ w τ x) t = pdeFirstDerivOp F (w t) x) :
    deriv (fun τ ↦ deriv (fun s ↦ w s x) τ) t =
      pdeSecondDerivOp F (w t) (pdeFirstDerivOp F (w t)) x := by
  classical
  have hrew : (fun τ ↦ deriv (fun s ↦ w s x) τ) = fun τ ↦ pdeFirstDerivOp F (w τ) x :=
    funext fun τ ↦ hw_pde τ x
  rw [hrew]
  have hF_ev : ∀ᶠ z in nhds (w t x), ContDiffAt ℝ 2 F z :=
    hF.eventually (by simp)
  have hw_ev : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 (Function.uncurry w) p :=
    hw_cd.eventually (by simp)
  have hF_ev_p : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 F (Function.uncurry w p) :=
    hw_cd.continuousAt.tendsto.eventually hF_ev
  have hdir_deriv : ∀ (dir : Fin d) (c : Fin m),
      HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ F (w τ y) dir c) x (Pi.single dir 1))
        (fderiv ℝ (fun y ↦ fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y) dir c) x
          (Pi.single dir 1)) t := by
    intro dir c
    let proj : (Fin d → Fin m → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin m → ℝ) dir)
    let g : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ proj (F (Function.uncurry w p))
    have hg_cd : ContDiffAt ℝ 2 g (t, x) :=
      (proj.contDiff.contDiffAt (x := F (w t x))).comp (t, x) (hF.comp (t, x) hw_cd)
    have hg_ev : ∀ᶠ p in nhds (t, x), ContDiffAt ℝ 2 g p :=
      hg_cd.eventually (by simp)
    have hg_d1 : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
      (hg_cd.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hx_slice : (fun τ ↦ fderiv ℝ (fun y ↦ F (w τ y) dir c) x (Pi.single dir 1)) =ᶠ[nhds t]
        fun τ ↦ fderiv ℝ g (τ, x) (0, Pi.single dir 1) := by
      have ht_tend : Filter.Tendsto (fun τ : ℝ ↦ (τ, x)) (nhds t) (nhds (t, x)) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto
      filter_upwards [ht_tend.eventually hg_ev] with τ hg_τ
      have hinr : HasFDerivAt (fun y : Fin d → ℝ ↦ (τ, y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
        ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext v <;> simp)
      have hcomp := (hg_τ.differentiableAt (by norm_num)).hasFDerivAt.comp x hinr
      have hf_eq : g ∘ (fun y : Fin d → ℝ ↦ (τ, y)) = fun y ↦ F (w τ y) dir c := rfl
      rw [← hf_eq, hcomp.fderiv]
      rfl
    have ht_path : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hdt_lhs : HasDerivAt (fun τ ↦ fderiv ℝ g (τ, x) (0, Pi.single dir 1))
        (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, Pi.single dir 1)) t := by
      have h1 : HasFDerivAt
          (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ g p ((0 : ℝ), (Pi.single dir 1 : Fin d → ℝ)))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single dir 1 : Fin d → ℝ))).comp
            (fderiv ℝ (fderiv ℝ g) (t, x))) (t, x) :=
        (ContinuousLinearMap.apply ℝ ℝ
          ((0 : ℝ), (Pi.single dir 1 : Fin d → ℝ))).hasFDerivAt.comp (t, x) hg_d1.hasFDerivAt
      exact h1.comp_hasDerivAt t ht_path
    have hsymm : fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, Pi.single dir 1) =
        fderiv ℝ (fderiv ℝ g) (t, x) (0, Pi.single dir 1) (1, 0) :=
      (hg_cd.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, Pi.single dir 1)
    have ht_slice : (fun y ↦ fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y) dir c) =ᶠ[nhds x]
        fun y ↦ fderiv ℝ g (t, y) (1, 0) := by
      have hy_tend : Filter.Tendsto (fun y : Fin d → ℝ ↦ (t, y)) (nhds x) (nhds (t, x)) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      filter_upwards [hy_tend.eventually hw_ev, hy_tend.eventually hF_ev_p,
        hy_tend.eventually hg_ev] with y hw_y hF_y hg_y
      have hwy : HasDerivAt (fun τ ↦ w τ y) (pdeFirstDerivOp F (w t) y) t := by
        have hd : DifferentiableAt ℝ (fun τ ↦ w τ y) t := by
          have hp : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
          exact ((hw_y.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
            t hp).differentiableAt
        rw [← hw_pde t y]
        exact hd.hasDerivAt
      have hFy : HasDerivAt (fun τ ↦ F (w τ y))
          (fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y)) t :=
        (hF_y.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hwy
      have hFyc : HasDerivAt (fun τ ↦ F (w τ y) dir c)
          (fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y) dir c) t :=
        proj.hasFDerivAt.comp_hasDerivAt t hFy
      have hgy : HasDerivAt (fun τ ↦ g (τ, y)) (fderiv ℝ g (t, y) (1, 0)) t := by
        have hp : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
        exact (hg_y.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hp
      exact (hgy.unique hFyc).symm
    have hy_deriv : fderiv ℝ (fun y ↦ fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y) dir c) x
          (Pi.single dir 1) =
        fderiv ℝ (fderiv ℝ g) (t, x) (0, Pi.single dir 1) (1, 0) := by
      rw [ht_slice.fderiv_eq]
      have hinr : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext v <;> simp)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).hasFDerivAt.comp
        (t, x) hg_d1.hasFDerivAt).comp x hinr
      have hf_eq : ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘ fderiv ℝ g) ∘
          (fun y : Fin d → ℝ ↦ (t, y)) = fun y ↦ fderiv ℝ g (t, y) (1, 0) := rfl
      rw [← hf_eq, hcomp.fderiv]
      rfl
    rw [hy_deriv, ← hsymm]
    exact hdt_lhs.congr_of_eventuallyEq hx_slice
  have hvec : HasDerivAt (fun τ ↦ pdeFirstDerivOp F (w τ) x)
      (pdeSecondDerivOp F (w t) (pdeFirstDerivOp F (w t)) x) t := by
    have hc : ∀ c : Fin m, HasFDerivAt (fun τ ↦ pdeFirstDerivOp F (w τ) x c)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (pdeSecondDerivOp F (w t) (pdeFirstDerivOp F (w t)) x c)) t := fun c ↦ by
      have hd : HasDerivAt
          (fun τ ↦ -∑ dir : Fin d, fderiv ℝ (fun y ↦ F (w τ y) dir c) x (Pi.single dir 1))
          (-∑ dir : Fin d,
            fderiv ℝ (fun y ↦ fderiv ℝ F (w t y) (pdeFirstDerivOp F (w t) y) dir c) x
              (Pi.single dir 1)) t :=
        (HasDerivAt.fun_sum fun dir _ ↦ hdir_deriv dir c).neg
      exact hd.hasFDerivAt
    have hfd := (hasFDerivAt_pi.mpr hc).hasDerivAt
    refine hfd.congr_deriv ?_
    ext c
    simp
  exact hvec.deriv

end ContinuousConservationLaw

/-! ### Stage-solve nonlinear residual (`HBPC_Method.tex`) -/

section StageResidual

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Generalized stage map `g(W) = W - α₁ Δt R^(1)(W) + (α₂ Δt² / 2) R^(2)(W)`. -/
noncomputable def newtonStageG (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (w : E) : E :=
  w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w

lemma newtonStageG_def (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (w : E) :
    newtonStageG α₁ α₂ dt R₁ R₂ w = w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w := rfl

@[simp]
lemma newtonStageG_apply (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (w : E) :
    newtonStageG α₁ α₂ dt R₁ R₂ w = w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w := rfl

/-- Generalized Newton stage residual `G(W) = g(W) - b`. -/
noncomputable def newtonStageResidual (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) : E :=
  newtonStageG α₁ α₂ dt R₁ R₂ w - b

lemma newtonStageResidual_def (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) :
    newtonStageResidual α₁ α₂ dt R₁ R₂ b w = newtonStageG α₁ α₂ dt R₁ R₂ w - b := rfl

@[simp]
lemma newtonStageResidual_apply (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) :
    newtonStageResidual α₁ α₂ dt R₁ R₂ b w =
      (w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w) - b := rfl

lemma newtonStageResidual_eq_stageResidual (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) :
    newtonStageResidual α₁ α₂ dt R₁ R₂ b w = HermiteBirkhoff.stageResidual α₁ α₂ dt R₁ R₂ b w :=
  rfl

/-- Right-hand side `b` of the predictor stage solve. -/
noncomputable def predictorRhs (Δc dt : ℝ) (R₁ R₂ : E → E) (wPrev : E) : E :=
  wPrev + ((Δc / 2) * dt) • R₁ wPrev + ((Δc ^ 2 / 6) * dt ^ 2 / 2) • R₂ wPrev

lemma predictorRhs_def (Δc dt : ℝ) (R₁ R₂ : E → E) (wPrev : E) :
    predictorRhs Δc dt R₁ R₂ wPrev =
      wPrev + ((Δc / 2) * dt) • R₁ wPrev + ((Δc ^ 2 / 6) * dt ^ 2 / 2) • R₂ wPrev := rfl

/-- Repaired right-hand side `b` of the corrector stage solve including the stage quadrature
integral `+I_l`. -/
noncomputable def correctorRhs (T : HermiteBirkhoff.TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E)
    (w₀ : E) (wCurr : Fin s → E) (l : Fin s) : E :=
  w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
    HermiteBirkhoff.quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l

lemma correctorRhs_def (T : HermiteBirkhoff.TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (wCurr : Fin s → E) (l : Fin s) :
    correctorRhs T dt R₁ R₂ w₀ wCurr l =
      w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
        HermiteBirkhoff.quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l := rfl

/-- The HBPC predictor stage equations hold iff `newtonStageResidual (Δc/2) (Δc^2/6) ... = 0` at
every positive stage `0 < l.val`. -/
theorem isHbpcPredictor_iff_newtonStageResidual [NeZero s]
    {T : HermiteBirkhoff.TwoDerivTableau s} {dt : ℝ} {R₁ R₂ : E → E} {w₀ : E} {w : Fin s → E} :
    HermiteBirkhoff.IsHbpcPredictor T dt R₁ R₂ w₀ w ↔
      w 0 = w₀ ∧ ∀ l : Fin s, 0 < l.val →
        let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
        let Δc := T.nodes l - T.nodes lPrev
        newtonStageResidual (Δc / 2) (Δc ^ 2 / 6) dt R₁ R₂
          (predictorRhs Δc dt R₁ R₂ (w lPrev)) (w l) = 0 := by
  simp only [newtonStageResidual_eq_stageResidual, predictorRhs_def]
  exact HermiteBirkhoff.isHbpcPredictor_iff_forall_stageResidual

/-- One HBPC corrector sweep holds iff `newtonStageResidual 1 1 ... = 0` with `correctorRhs` at
every positive stage `0 < l.val`. -/
theorem isHbpcCorrectorStep_iff_newtonStageResidual [NeZero s]
    {T : HermiteBirkhoff.TwoDerivTableau s} {dt : ℝ} {R₁ R₂ : E → E} {w₀ : E}
    {wCurr wNext : Fin s → E} :
    HermiteBirkhoff.IsHbpcCorrectorStep T dt R₁ R₂ w₀ wCurr wNext ↔
      wNext 0 = w₀ ∧ ∀ l : Fin s, 0 < l.val →
        newtonStageResidual 1 1 dt R₁ R₂ (correctorRhs T dt R₁ R₂ w₀ wCurr l) (wNext l) = 0 := by
  simp only [newtonStageResidual_eq_stageResidual, correctorRhs_def]
  exact HermiteBirkhoff.isHbpcCorrectorStep_iff_forall_stageResidual

end StageResidual

/-! ### Multi-Step `HBPC(q, kMax)` Recurrence -/

section Algorithm1

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-level solution sequence `w^n` produced from initial datum `w₀` by iterating
`HermiteBirkhoff.resolvedStep T R₁ R₂ kMax dt`. -/
noncomputable def hbpcTimeLevel [NeZero s] (T : HermiteBirkhoff.TwoDerivTableau s)
    (R₁ R₂ : E → E) (kMax : ℕ) (dt : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | n + 1 =>
      HermiteBirkhoff.resolvedStep T R₁ R₂ kMax dt (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n)

@[simp]
lemma hbpcTimeLevel_zero [NeZero s] (T : HermiteBirkhoff.TwoDerivTableau s)
    (R₁ R₂ : E → E) (kMax : ℕ) (dt : ℝ) (w₀ : E) :
    hbpcTimeLevel T R₁ R₂ kMax dt w₀ 0 = w₀ := rfl

lemma hbpcTimeLevel_succ [NeZero s] (T : HermiteBirkhoff.TwoDerivTableau s)
    (R₁ R₂ : E → E) (kMax : ℕ) (dt : ℝ) (w₀ : E) (n : ℕ) :
    hbpcTimeLevel T R₁ R₂ kMax dt w₀ (n + 1) =
      HermiteBirkhoff.resolvedStep T R₁ R₂ kMax dt (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n) := rfl

/-- Exact identification of `hbpcTimeLevel` at step `n` with the `n`-fold iterate of
`HermiteBirkhoff.resolvedStep`. -/
theorem hbpcTimeLevel_eq_iterate [NeZero s] (T : HermiteBirkhoff.TwoDerivTableau s)
    (R₁ R₂ : E → E) (kMax : ℕ) (dt : ℝ) (w₀ : E) (n : ℕ) :
    hbpcTimeLevel T R₁ R₂ kMax dt w₀ n =
      (HermiteBirkhoff.resolvedStep T R₁ R₂ kMax dt)^[n] w₀ := by
  induction n with
  | zero => rfl
  | succ m ih => rw [hbpcTimeLevel_succ, ih, Function.iterate_succ_apply']

/-- Stage vector `w^{n,[k],l}` produced at time step `n` and correction iteration `k` of the
two-derivative HBPC time discretization. -/
noncomputable def hbpcStage [NeZero s] (T : HermiteBirkhoff.TwoDerivTableau s)
    (R₁ R₂ : E → E) (kMax : ℕ) (dt : ℝ) (w₀ : E) (n k : ℕ) : Fin s → E :=
  HermiteBirkhoff.resolvedCorrectorIter T dt R₁ R₂ k (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n)

/-- Under Banach Lipschitz contraction conditions on the predictor substeps and corrector sweeps,
`hbpcStage` and `hbpcTimeLevel` satisfy:
1. Predictor initialization (`w^{n,[0],0} = w^n`) and implicit 4th-order Hermite–Taylor predictor
   step at every stage `l > 0`;
2. Corrector initialization (`w^{n,[k+1],0} = w^n`) and deferred correction sweep for all `k` and
   `l > 0`;
3. First-same-as-last update `w^{n+1} = w^{n,[kMax],s-1}` at the terminal stage `s - 1`. -/
theorem hbpc_algorithm_spec [CompleteSpace E] [NeZero s]
    {T : HermiteBirkhoff.TwoDerivTableau s} {dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκPred : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ < 1)
    (hκCorr : |dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1)
    (kMax : ℕ) (w₀ : E) (n : ℕ) :
    (hbpcStage T R₁ R₂ kMax dt w₀ n 0 0 = hbpcTimeLevel T R₁ R₂ kMax dt w₀ n ∧
      ∀ l : Fin s, 0 < l.val →
        let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
        let wP := hbpcStage T R₁ R₂ kMax dt w₀ n 0
        wP l = HermiteBirkhoff.hermiteTwoPointMap ((T.nodes l - T.nodes lPrev) * dt)
          (wP lPrev) (R₁ (wP lPrev)) (R₂ (wP lPrev)) (R₁ (wP l)) (R₂ (wP l))) ∧
    (∀ k : ℕ, hbpcStage T R₁ R₂ kMax dt w₀ n (k + 1) 0 = hbpcTimeLevel T R₁ R₂ kMax dt w₀ n ∧
      ∀ l : Fin s, 0 < l.val →
        let wPrev := hbpcStage T R₁ R₂ kMax dt w₀ n k
        let wNext := hbpcStage T R₁ R₂ kMax dt w₀ n (k + 1)
        wNext l = hbpcTimeLevel T R₁ R₂ kMax dt w₀ n +
          dt • (R₁ (wNext l) - R₁ (wPrev l)) -
          (dt ^ 2 / 2) • (R₂ (wNext l) - R₂ (wPrev l)) +
          HermiteBirkhoff.quadEval T dt (fun j ↦ R₁ (wPrev j)) (fun j ↦ R₂ (wPrev j)) l) ∧
    (hbpcTimeLevel T R₁ R₂ kMax dt w₀ (n + 1) =
      hbpcStage T R₁ R₂ kMax dt w₀ n kMax ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩) := by
  refine ⟨?_, fun k ↦ ?_, rfl⟩
  · have hpred := HermiteBirkhoff.isHbpcPredictor_resolvedPredictor hL₁ hL₂ hLip₁ hLip₂ hκPred
      (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n)
    simpa [hbpcStage, HermiteBirkhoff.isHbpcPredictor_def] using hpred
  · have hcorr := HermiteBirkhoff.isHbpcCorrectorStep_resolvedCorrectorStep (T := T) hL₁ hL₂
      hLip₁ hLip₂ hκCorr (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n)
      (HermiteBirkhoff.resolvedCorrectorIter T dt R₁ R₂ k (hbpcTimeLevel T R₁ R₂ kMax dt w₀ n))
    simpa [hbpcStage, HermiteBirkhoff.isHbpcCorrectorStep_def] using hcorr

end Algorithm1

/-! ### Global Convergence of Order `min(4 + kMax, q)` -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- General global convergence of `hbpcTimeLevel` at order `min(4 + kMax, q)` along
`TauCeti.flowOfLipschitz R₁ hLip₁`. -/
theorem hbpcTimeLevel_global_error_le {s q kMax : ℕ} [NeZero s]
    {T : HermiteBirkhoff.TwoDerivTableau s} (hT0 : T.IsZeroInitialNode)
    (hT_exp : T.IsExplicitFirstStage) (hTf : T.IsTerminalUnitNode)
    (hq : 1 ≤ q) (hord : T.HasQuadratureOrder q)
    {R₁ R₂ : E → E} {K₁ : NNReal} (hLip₁ : LipschitzWith K₁ R₁)
    (hR₁_cd : ContDiff ℝ (max 5 q) R₁) {L₂ dt₀ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : (T.maxNodeNorm * (K₁ : ℝ) +
      (2 * T.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : T.rowSumNorm1 * dt₀ * (K₁ : ℝ) + T.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1)
    (T_hor : ℝ) (x₀ : E) :
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖hbpcTimeLevel T R₁ R₂ kMax dt y₀ n -
          TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ (min (4 + kMax) q) := by
  simpa only [← hbpcTimeLevel_eq_iterate] using
    HermiteBirkhoff.exists_hbpc_global_error_flowOfLipschitz_le (k := kMax) hT0 hT_exp hTf hq hord
      hLip₁ hR₁_cd hL₂ hLip₂ hR₂_eq hdt₀ hdt₀_one hpred_half hcorr_half hlim_lt T_hor x₀

/-- Global order-4 convergence of `HBPC(4, kMax)` using `butcher4` (`min (4 + kMax) 4 = 4`). -/
theorem hbpc4_global_error_le (kMax : ℕ) {R₁ R₂ : E → E} {K₁ : NNReal}
    (hLip₁ : LipschitzWith K₁ R₁) (hR₁_cd : ContDiff ℝ 5 R₁) {L₂ dt₀ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : ((K₁ : ℝ) + 1 / 3 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : dt₀ * (K₁ : ℝ) + (1 / 6 : ℝ) * dt₀ ^ 2 * L₂ < 1)
    (T_hor : ℝ) (x₀ : E) :
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖hbpcTimeLevel butcher4 R₁ R₂ kMax dt y₀ n -
          TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ 4 := by
  have hst := butcher4_structural
  have hord := butcher4_hasQuadratureOrder_four
  have hmax := butcher4_maxNodeNorm
  have hr := butcher_rowSumNorm_bounds.1
  have hp : (butcher4.maxNodeNorm * (K₁ : ℝ) +
      (2 * butcher4.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2 := by
    rw [hmax]
    simpa [one_mul] using by linarith
  have hl : butcher4.rowSumNorm1 * dt₀ * (K₁ : ℝ) + butcher4.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1 := by
    rw [hr.1, hr.2]
    simpa [one_mul] using hlim_lt
  have hmin : min (4 + kMax) 4 = 4 := Nat.min_eq_right (by omega)
  simpa only [hmin] using hbpcTimeLevel_global_error_le (kMax := kMax) hst.1 hst.2.1 hst.2.2
    (by omega) hord hLip₁ (hR₁_cd.of_le (max_le le_rfl (by norm_num))) hL₂ hLip₂ hR₂_eq hdt₀
    hdt₀_one hp hcorr_half hl T_hor x₀

/-- Global convergence of `HBPC(6, kMax)` using `butcher6` with order `min (4 + kMax) 6`. -/
theorem hbpc6_global_error_le (kMax : ℕ) {R₁ R₂ : E → E} {K₁ : NNReal}
    (hLip₁ : LipschitzWith K₁ R₁) (hR₁_cd : ContDiff ℝ 6 R₁) {L₂ dt₀ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : ((K₁ : ℝ) + 1 / 3 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : dt₀ * (K₁ : ℝ) + (1 / 16 : ℝ) * dt₀ ^ 2 * L₂ < 1)
    (T_hor : ℝ) (x₀ : E) :
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖hbpcTimeLevel butcher6 R₁ R₂ kMax dt y₀ n -
          TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ (min (4 + kMax) 6) := by
  have hst := butcher6_structural
  have hord := butcher6_hasQuadratureOrder_six
  have hmax := butcher6_maxNodeNorm
  have hr := butcher_rowSumNorm_bounds.2.1
  have hp : (butcher6.maxNodeNorm * (K₁ : ℝ) +
      (2 * butcher6.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2 := by
    rw [hmax]
    simpa [one_mul] using by linarith
  have hl : butcher6.rowSumNorm1 * dt₀ * (K₁ : ℝ) + butcher6.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1 := by
    rw [hr.1]
    have hle : butcher6.rowSumNorm2 * dt₀ ^ 2 * L₂ ≤ (1 / 16 : ℝ) * dt₀ ^ 2 * L₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (sq_nonneg dt₀)) hL₂
    linarith
  exact hbpcTimeLevel_global_error_le hst.1 hst.2.1 hst.2.2 (by omega) hord hLip₁
    (hR₁_cd.of_le (max_le (by norm_num) le_rfl)) hL₂ hLip₂ hR₂_eq hdt₀ hdt₀_one hp hcorr_half
    hl T_hor x₀

/-- Global convergence of `HBPC(8, kMax)` using `butcher8` with order `min (4 + kMax) 8`. -/
theorem hbpc8_global_error_le (kMax : ℕ) {R₁ R₂ : E → E} {K₁ : NNReal}
    (hLip₁ : LipschitzWith K₁ R₁) (hR₁_cd : ContDiff ℝ 8 R₁) {L₂ dt₀ : ℝ} (hL₂ : 0 ≤ L₂)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hR₂_eq : ∀ x : E, fderiv ℝ R₁ x (R₁ x) = R₂ x)
    (hdt₀ : 0 < dt₀) (hdt₀_one : dt₀ ≤ 1)
    (hpred_half : ((K₁ : ℝ) + 1 / 3 * dt₀ * L₂) * dt₀ ≤ 1 / 2)
    (hcorr_half : dt₀ * (K₁ : ℝ) + dt₀ ^ 2 / 2 * L₂ ≤ 1 / 2)
    (hlim_lt : dt₀ * (K₁ : ℝ) + (1 / 20 : ℝ) * dt₀ ^ 2 * L₂ < 1)
    (T_hor : ℝ) (x₀ : E) :
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : E) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 dt₀ → (n : ℝ) * dt ≤ T_hor →
      ‖hbpcTimeLevel butcher8 R₁ R₂ kMax dt y₀ n -
          TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ (min (4 + kMax) 8) := by
  have hst := butcher8_structural
  have hord := butcher8_hasQuadratureOrder_eight
  have hmax := butcher8_maxNodeNorm
  have hr := butcher_rowSumNorm_bounds.2.2
  have hp : (butcher8.maxNodeNorm * (K₁ : ℝ) +
      (2 * butcher8.maxNodeNorm) ^ 2 / 12 * dt₀ * L₂) * dt₀ ≤ 1 / 2 := by
    rw [hmax]
    simpa [one_mul] using by linarith
  have hl : butcher8.rowSumNorm1 * dt₀ * (K₁ : ℝ) + butcher8.rowSumNorm2 * dt₀ ^ 2 * L₂ < 1 := by
    rw [hr.1]
    have hle : butcher8.rowSumNorm2 * dt₀ ^ 2 * L₂ ≤ (1 / 20 : ℝ) * dt₀ ^ 2 * L₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (sq_nonneg dt₀)) hL₂
    linarith
  exact hbpcTimeLevel_global_error_le hst.1 hst.2.1 hst.2.2 (by omega) hord hLip₁
    (hR₁_cd.of_le (max_le (by norm_num) le_rfl)) hL₂ hLip₂ hR₂_eq hdt₀ hdt₀_one hp hcorr_half
    hl T_hor x₀

end Convergence

/-! ### Non-vacuity witness: joint hypothesis satisfaction on nonlinear ODE `y' = sin y / 2` -/

section Witness

/-- Non-vacuity witness: the smooth nonlinear scalar ODE `y' = (1 / 2) * sin y`,
`y'' = (1 / 4) * cos y * sin y` jointly satisfies all hypotheses of `hbpc8_global_error_le`
with `K₁ = 1 / 2`, `L₂ = 1 / 2`, `dt₀ = 1 / 2`, yielding global order `min (4 + kMax) 8`
convergence on `[0, T_hor]`. -/
theorem witness_hbpc8_nonlinear_sin_ode (kMax : ℕ) (T_hor x₀ : ℝ) :
    let R₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.sin x
    let R₂ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * Real.cos x * Real.sin x
    let K₁ : NNReal := ⟨1 / 2, by norm_num⟩
    have hLip₁ : LipschitzWith K₁ R₁ := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      calc |(1 / 2 : ℝ) * Real.sin u - (1 / 2 : ℝ) * Real.sin v|
          = (1 / 2 : ℝ) * |Real.sin u - Real.sin v| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * |u - v| :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (by norm_num)
    ∃ Λ C : ℝ, 0 ≤ Λ ∧ 0 ≤ C ∧ ∀ (y₀ : ℝ) {dt : ℝ} {n : ℕ},
      dt ∈ Set.Ioc 0 (1 / 2 : ℝ) → (n : ℝ) * dt ≤ T_hor →
      ‖hbpcTimeLevel butcher8 R₁ R₂ kMax dt y₀ n -
          TauCeti.flowOfLipschitz R₁ hLip₁ (n * dt) x₀‖ ≤
        Real.exp (Λ * (n * dt)) * ‖y₀ - x₀‖ + C * dt ^ (min (4 + kMax) 8) := by
  intro R₁ R₂ K₁ hLip₁
  have hR₁_cd : ContDiff ℝ 8 R₁ := (contDiff_const.mul Real.contDiff_sin).of_le le_top
  have hLip₂ : ∀ u v : ℝ, ‖R₂ u - R₂ v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v
    have hcos : ∀ x : ℝ, R₂ x = (1 / 8 : ℝ) * Real.sin (2 * x) := fun x ↦ by
      simp only [R₂, Real.sin_two_mul]
      ring
    rw [hcos u, hcos v, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |(1 / 8 : ℝ) * Real.sin (2 * u) - (1 / 8 : ℝ) * Real.sin (2 * v)|
        = (1 / 8 : ℝ) * |Real.sin (2 * u) - Real.sin (2 * v)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 8 : ℝ) * |2 * u - 2 * v| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
      _ = (1 / 4 : ℝ) * |u - v| := by
          rw [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul, abs_two]
          ring
      _ ≤ (1 / 2 : ℝ) * |u - v| := by nlinarith [abs_nonneg (u - v)]
  have hR₂_eq : ∀ x : ℝ, fderiv ℝ R₁ x (R₁ x) = R₂ x := by
    intro x
    have hd : HasDerivAt R₁ ((1 / 2 : ℝ) * Real.cos x) x := by
      simpa [R₁] using (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)
    have hfd : fderiv ℝ R₁ x (1 : ℝ) = (1 / 2 : ℝ) * Real.cos x := by
      simpa [fderiv_eq_smul_deriv, smul_eq_mul] using hd.deriv
    calc fderiv ℝ R₁ x (R₁ x)
        = fderiv ℝ R₁ x (R₁ x • (1 : ℝ)) := by simp
      _ = R₁ x • fderiv ℝ R₁ x 1 := (fderiv ℝ R₁ x).map_smul (R₁ x) 1
      _ = R₂ x := by rw [hfd, smul_eq_mul]; simp only [R₁, R₂]; ring
  have hK₁_val : (K₁ : ℝ) = 1 / 2 := rfl
  exact hbpc8_global_error_le kMax hLip₁ hR₁_cd (by norm_num) hLip₂ hR₂_eq (by norm_num)
    (by norm_num) (by rw [hK₁_val]; norm_num) (by rw [hK₁_val]; norm_num)
    (by rw [hK₁_val]; norm_num) T_hor x₀

end Witness

end Papers.arxiv_2109_04804
