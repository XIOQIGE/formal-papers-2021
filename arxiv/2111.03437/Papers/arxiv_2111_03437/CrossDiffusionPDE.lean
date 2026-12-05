module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair J. Clements, Nabil T. Fadai,
   "Agent-based modelling of sports riots", arXiv:2111.03437 (v1),
   https://arxiv.org/abs/2111.03437, DOI: https://doi.org/10.1016/j.physa.2022.127279. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2111_03437.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatially-Dependent Reaction-Cross-Diffusion PDE System

Formalizes the two-dimensional continuum reaction-cross-diffusion partial differential equation
(PDE) system for rioter and bystander population densities `r(x, y, t)` and `b(x, y, t)` from
Section 2.4 (`\label{sec:SD}`, equations (34)–(37)) of Clements and Fadai (`arXiv:2111.03437v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `macroDiffusivity`, `macroDiffusivity_pos`: macroscopic diffusivity `D = m Δ² / 4` (eq. (36)).
- `pdeReactionTerm`: net recruitment-minus-defection source term `ρ(r, b)` expressed via degree-4
  Bernstein basis polynomials `B_{n,4}` (eq. (36)).
- `partialT`, `partialX`, `partialY`, `laplacian2D`: coordinate partial derivatives and two-
  dimensional spatial Laplacian `∇²u = ∂²u/∂x² + ∂²u/∂y²`.
- `rioterFluxX`, `rioterFluxY`, `bystanderFluxX`, `bystanderFluxY`: nonlinear exclusion-process
  cross-diffusion fluxes `(1 - b)∇r + r∇b` and `(1 - r)∇b + b∇r` (eqs. (34)–(35)).
- `IsCrossDiffusionSolution`: classical solution predicate for the coupled PDE system (34)–(35).
- `fluxX_sum_eq_partialX`, `fluxY_sum_eq_partialY`, `totalDensity_linearDiffusion`: exact algebraic
  cancellation of cross-diffusion fluxes and reduction of the total density `T = r + b` to the
  standard 2D linear diffusion equation `∂_t T = D ∇² T` (eq. (37)).
- `integral_laplacian2D_eq_zero_of_neumann`, `integral_partialT_eq_zero_of_crossDiffusion_neumann`:
  vanishing of the spatial integral of `∇² T` and `∂_t T` on `[0, Lx] × [0, Ly]` under zero-flux
  Neumann boundary conditions via the fundamental theorem of calculus.
- `singleSpecies_rioter_linearDiffusion`, `singleSpecies_bystander_linearDiffusion`: reduction to
  standard single-species linear diffusion when either sub-population vanishes identically.
- `isCrossDiffusionSolution_yIndependent`, `isCrossDiffusionSolution_spatiallyUniform`: 1D
  (`y`-independent) cross-diffusion PDE and spatially uniform ODE reductions.

## Source correspondence

- `Riots_art.tex` Section 2.4 (`\label{sec:SD}`, eqs. (34)–(37), lines 445–462).
-/

public section

namespace Papers.arxiv_2111_03437

/-- Macroscopic diffusivity `D = m Δ² / 4` derived from discrete motility `m` and lattice spacing
`Δ` (eq. (36)). -/
noncomputable def macroDiffusivity (m delta : ℝ) : ℝ :=
  m * delta ^ 2 / 4

theorem macroDiffusivity_pos {m delta : ℝ} (hm : 0 < m) (hdelta : delta ≠ 0) :
    0 < macroDiffusivity m delta := by
  unfold macroDiffusivity
  have hsq : 0 < delta ^ 2 := sq_pos_of_ne_zero hdelta
  positivity

theorem macroDiffusivity_nonneg {m delta : ℝ} (hm : 0 ≤ m) :
    0 ≤ macroDiffusivity m delta := by
  unfold macroDiffusivity
  positivity

/-- Net continuum recruitment-minus-defection reaction source term
`ρ(r, b) = b ∑_{n=0}^4 λ_{rn} B_{n,4}(r) - r ∑_{n=0}^4 λ_{dn} B_{n,4}(b)` (eq. (36)). -/
noncomputable def pdeReactionTerm (lamR lamD : Fin 5 → ℝ) (rVal bVal : ℝ) : ℝ :=
  bVal * ∑ n : Fin 5, lamR n * (bernsteinPolynomial ℝ 4 n).eval rVal -
    rVal * ∑ n : Fin 5, lamD n * (bernsteinPolynomial ℝ 4 n).eval bVal

@[simp]
theorem pdeReactionTerm_zero_zero (lamR lamD : Fin 5 → ℝ) :
    pdeReactionTerm lamR lamD 0 0 = 0 := by
  simp [pdeReactionTerm]

theorem pdeReactionTerm_at_zero_bystander (lamR lamD : Fin 5 → ℝ) (rVal : ℝ) :
    pdeReactionTerm lamR lamD rVal 0 = -rVal * lamD 0 := by
  unfold pdeReactionTerm
  have hsum :
      (∑ n : Fin 5, lamD n * (bernsteinPolynomial ℝ 4 n).eval 0) = lamD 0 := by
    simp [bernsteinPolynomial.eval_at_0]
  rw [hsum]
  ring

theorem pdeReactionTerm_at_zero_rioter (lamR lamD : Fin 5 → ℝ) (bVal : ℝ) :
    pdeReactionTerm lamR lamD 0 bVal = bVal * lamR 0 := by
  unfold pdeReactionTerm
  have hsum :
      (∑ n : Fin 5, lamR n * (bernsteinPolynomial ℝ 4 n).eval 0) = lamR 0 := by
    simp [bernsteinPolynomial.eval_at_0]
  rw [hsum]
  ring

/-- Temporal partial derivative `∂u / ∂t` of a space-time field `u(x, y, t)`. -/
noncomputable def partialT (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ u x y s) t

/-- Spatial partial derivative `∂u / ∂x` of a space-time field `u(x, y, t)`. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun ξ ↦ u ξ y t) x

/-- Spatial partial derivative `∂u / ∂y` of a space-time field `u(x, y, t)`. -/
noncomputable def partialY (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun η ↦ u x η t) y

/-- Two-dimensional spatial Laplacian `∇²u = ∂²u / ∂x² + ∂²u / ∂y²`. -/
noncomputable def laplacian2D (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX (partialX u) x y t + partialY (partialY u) x y t

@[simp]
theorem partialT_zero (x y t : ℝ) : partialT (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [partialT]

@[simp]
theorem partialX_zero (x y t : ℝ) : partialX (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [partialX]

@[simp]
theorem partialY_zero (x y t : ℝ) : partialY (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [partialY]

@[simp]
theorem laplacian2D_zero (x y t : ℝ) : laplacian2D (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [laplacian2D, partialX, partialY]

theorem partialT_add {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x y s) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v x y s) t) :
    partialT (fun x' y' t' ↦ u x' y' t' + v x' y' t') x y t =
      partialT u x y t + partialT v x y t := by
  unfold partialT
  exact deriv_add hu hv

theorem partialX_add {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun ξ ↦ u ξ y t) x)
    (hv : DifferentiableAt ℝ (fun ξ ↦ v ξ y t) x) :
    partialX (fun x' y' t' ↦ u x' y' t' + v x' y' t') x y t =
      partialX u x y t + partialX v x y t := by
  unfold partialX
  exact deriv_add hu hv

theorem partialY_add {u v : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun η ↦ u x η t) y)
    (hv : DifferentiableAt ℝ (fun η ↦ v x η t) y) :
    partialY (fun x' y' t' ↦ u x' y' t' + v x' y' t') x y t =
      partialY u x y t + partialY v x y t := by
  unfold partialY
  exact deriv_add hu hv

theorem partialX_of_x_independent {u : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x₁ x₂ y t, u x₁ y t = u x₂ y t) (x y t : ℝ) :
    partialX u x y t = 0 := by
  unfold partialX
  have hfun : (fun ξ ↦ u ξ y t) = fun _ ↦ u x y t := funext fun ξ ↦ h ξ x y t
  rw [hfun, deriv_const]

theorem partialY_of_y_independent {u : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x y₁ y₂ t, u x y₁ t = u x y₂ t) (x y t : ℝ) :
    partialY u x y t = 0 := by
  unfold partialY
  have hfun : (fun η ↦ u x η t) = fun _ ↦ u x y t := funext fun η ↦ h x η y t
  rw [hfun, deriv_const]

/-- `x`-component of the rioter nonlinear cross-diffusion flux `(1 - b) ∂_x r + r ∂_x b` (eq. (34)).
-/
noncomputable def rioterFluxX (r b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 - b x y t) * partialX r x y t + r x y t * partialX b x y t

/-- `y`-component of the rioter nonlinear cross-diffusion flux `(1 - b) ∂_y r + r ∂_y b` (eq. (34)).
-/
noncomputable def rioterFluxY (r b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 - b x y t) * partialY r x y t + r x y t * partialY b x y t

/-- `x`-component of the bystander nonlinear cross-diffusion flux `(1 - r) ∂_x b + b ∂_x r`
(eq. (35)). -/
noncomputable def bystanderFluxX (r b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 - r x y t) * partialX b x y t + b x y t * partialX r x y t

/-- `y`-component of the bystander nonlinear cross-diffusion flux `(1 - r) ∂_y b + b ∂_y r`
(eq. (35)). -/
noncomputable def bystanderFluxY (r b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 - r x y t) * partialY b x y t + b x y t * partialY r x y t

/-- Classical solution predicate for the coupled 2D reaction-cross-diffusion PDE system
(eqs. (34)–(35)):
`∂_t r = D (∂_x J_{r,x} + ∂_y J_{r,y}) + ρ(r, b)` and
`∂_t b = D (∂_x J_{b,x} + ∂_y J_{b,y}) - ρ(r, b)`. -/
def IsCrossDiffusionSolution (D : ℝ) (lamR lamD : Fin 5 → ℝ)
    (r b : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    partialT r x y t =
      D * (partialX (rioterFluxX r b) x y t + partialY (rioterFluxY r b) x y t) +
        pdeReactionTerm lamR lamD (r x y t) (b x y t) ∧
    partialT b x y t =
      D * (partialX (bystanderFluxX r b) x y t + partialY (bystanderFluxY r b) x y t) -
        pdeReactionTerm lamR lamD (r x y t) (b x y t)

private lemma differentiableAt_rioterFluxX {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun ξ ↦ r ξ y t) x)
    (hb : DifferentiableAt ℝ (fun ξ ↦ b ξ y t) x)
    (hrx : DifferentiableAt ℝ (fun ξ ↦ partialX r ξ y t) x)
    (hbx : DifferentiableAt ℝ (fun ξ ↦ partialX b ξ y t) x) :
    DifferentiableAt ℝ (fun ξ ↦ rioterFluxX r b ξ y t) x := by
  unfold rioterFluxX
  exact ((differentiableAt_const 1 |>.sub hb).mul hrx).add (hr.mul hbx)

private lemma differentiableAt_bystanderFluxX {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun ξ ↦ r ξ y t) x)
    (hb : DifferentiableAt ℝ (fun ξ ↦ b ξ y t) x)
    (hrx : DifferentiableAt ℝ (fun ξ ↦ partialX r ξ y t) x)
    (hbx : DifferentiableAt ℝ (fun ξ ↦ partialX b ξ y t) x) :
    DifferentiableAt ℝ (fun ξ ↦ bystanderFluxX r b ξ y t) x := by
  unfold bystanderFluxX
  exact ((differentiableAt_const 1 |>.sub hr).mul hbx).add (hb.mul hrx)

private lemma differentiableAt_rioterFluxY {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun η ↦ r x η t) y)
    (hb : DifferentiableAt ℝ (fun η ↦ b x η t) y)
    (hry : DifferentiableAt ℝ (fun η ↦ partialY r x η t) y)
    (hby : DifferentiableAt ℝ (fun η ↦ partialY b x η t) y) :
    DifferentiableAt ℝ (fun η ↦ rioterFluxY r b x η t) y := by
  unfold rioterFluxY
  exact ((differentiableAt_const 1 |>.sub hb).mul hry).add (hr.mul hby)

private lemma differentiableAt_bystanderFluxY {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun η ↦ r x η t) y)
    (hb : DifferentiableAt ℝ (fun η ↦ b x η t) y)
    (hry : DifferentiableAt ℝ (fun η ↦ partialY r x η t) y)
    (hby : DifferentiableAt ℝ (fun η ↦ partialY b x η t) y) :
    DifferentiableAt ℝ (fun η ↦ bystanderFluxY r b x η t) y := by
  unfold bystanderFluxY
  exact ((differentiableAt_const 1 |>.sub hr).mul hby).add (hb.mul hry)

/-- Exact cancellation of nonlinear cross-diffusion terms in the `x`-flux sum:
`((1 - b) ∂_x r + r ∂_x b) + ((1 - r) ∂_x b + b ∂_x r) = ∂_x(r + b)`. -/
theorem fluxX_sum_eq_partialX {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun ξ ↦ r ξ y t) x)
    (hb : DifferentiableAt ℝ (fun ξ ↦ b ξ y t) x) :
    rioterFluxX r b x y t + bystanderFluxX r b x y t =
      partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t') x y t := by
  rw [partialX_add hr hb]
  unfold rioterFluxX bystanderFluxX
  ring

/-- Exact cancellation of nonlinear cross-diffusion terms in the `y`-flux sum:
`((1 - b) ∂_y r + r ∂_y b) + ((1 - r) ∂_y b + b ∂_y r) = ∂_y(r + b)`. -/
theorem fluxY_sum_eq_partialY {r b : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : DifferentiableAt ℝ (fun η ↦ r x η t) y)
    (hb : DifferentiableAt ℝ (fun η ↦ b x η t) y) :
    rioterFluxY r b x y t + bystanderFluxY r b x y t =
      partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t') x y t := by
  rw [partialY_add hr hb]
  unfold rioterFluxY bystanderFluxY
  ring

/-- Equation (37): for any classical solution `(r, b)` of the coupled reaction-cross-diffusion
PDE system (34)–(35), the total population density `T = r + b` satisfies the standard 2D linear
diffusion equation `∂_t T = D ∇² T`. -/
theorem totalDensity_linearDiffusion {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsCrossDiffusionSolution D lamR lamD r b)
    (hrt : ∀ x y t, DifferentiableAt ℝ (fun s ↦ r x y s) t)
    (hbt : ∀ x y t, DifferentiableAt ℝ (fun s ↦ b x y s) t)
    (hrx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ r ξ y t) x)
    (hbx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ b ξ y t) x)
    (hry : ∀ x y t, DifferentiableAt ℝ (fun η ↦ r x η t) y)
    (hby : ∀ x y t, DifferentiableAt ℝ (fun η ↦ b x η t) y)
    (hrxx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ partialX r ξ y t) x)
    (hbxx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ partialX b ξ y t) x)
    (hryy : ∀ x y t, DifferentiableAt ℝ (fun η ↦ partialY r x η t) y)
    (hbyy : ∀ x y t, DifferentiableAt ℝ (fun η ↦ partialY b x η t) y) :
    ∀ x y t : ℝ,
      partialT (fun x' y' t' ↦ r x' y' t' + b x' y' t') x y t =
        D * laplacian2D (fun x' y' t' ↦ r x' y' t' + b x' y' t') x y t := by
  intro x y t
  have hfluxX_fn :
      (fun x' y' t' ↦ rioterFluxX r b x' y' t' + bystanderFluxX r b x' y' t') =
        partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t') := by
    funext x' y' t'
    exact fluxX_sum_eq_partialX (hrx x' y' t') (hbx x' y' t')
  have hfluxY_fn :
      (fun x' y' t' ↦ rioterFluxY r b x' y' t' + bystanderFluxY r b x' y' t') =
        partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t') := by
    funext x' y' t'
    exact fluxY_sum_eq_partialY (hry x' y' t') (hby x' y' t')
  have hdivX :
      partialX (rioterFluxX r b) x y t + partialX (bystanderFluxX r b) x y t =
        partialX (partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t')) x y t := by
    rw [← partialX_add
      (differentiableAt_rioterFluxX (hrx x y t) (hbx x y t) (hrxx x y t) (hbxx x y t))
      (differentiableAt_bystanderFluxX (hrx x y t) (hbx x y t) (hrxx x y t) (hbxx x y t)),
      hfluxX_fn]
  have hdivY :
      partialY (rioterFluxY r b) x y t + partialY (bystanderFluxY r b) x y t =
        partialY (partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t')) x y t := by
    rw [← partialY_add
      (differentiableAt_rioterFluxY (hry x y t) (hby x y t) (hryy x y t) (hbyy x y t))
      (differentiableAt_bystanderFluxY (hry x y t) (hby x y t) (hryy x y t) (hbyy x y t)),
      hfluxY_fn]
  obtain ⟨hr_eq, hb_eq⟩ := hsol x y t
  rw [partialT_add (hrt x y t) (hbt x y t), hr_eq, hb_eq]
  unfold laplacian2D
  rw [← hdivX, ← hdivY]
  ring

/-- Spatial integral conservation on `[0, Lx] × [0, Ly]` (line 456): if `T` is `C²` in space and
satisfies zero-flux Neumann boundary conditions (`∂_x T = 0` at `x = 0, Lx` and `∂_y T = 0` at
`y = 0, Ly`), then the spatial integral of its 2D Laplacian vanishes identically. -/
theorem integral_laplacian2D_eq_zero_of_neumann {T : ℝ → ℝ → ℝ → ℝ} {Lx Ly t : ℝ}
    (hx1 : ∀ x y, DifferentiableAt ℝ (fun ξ ↦ partialX T ξ y t) x)
    (hy1 : ∀ x y, DifferentiableAt ℝ (fun η ↦ partialY T x η t) y)
    (hcontXX : Continuous (fun p : ℝ × ℝ ↦ partialX (partialX T) p.1 p.2 t))
    (hcontYY : Continuous (fun p : ℝ × ℝ ↦ partialY (partialY T) p.1 p.2 t))
    (hN_x0 : ∀ y, partialX T 0 y t = 0)
    (hN_xL : ∀ y, partialX T Lx y t = 0)
    (hN_y0 : ∀ x, partialY T x 0 t = 0)
    (hN_yL : ∀ x, partialY T x Ly t = 0) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, laplacian2D T x y t) = 0 := by
  have hint_y_eq : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..Ly, laplacian2D T x y t) =
        ∫ y in (0 : ℝ)..Ly, partialX (partialX T) x y t := by
    intro x
    have hcont1 : Continuous (fun y ↦ partialX (partialX T) x y t) :=
      hcontXX.comp (continuous_const.prodMk continuous_id)
    have hcont2 : Continuous (fun y ↦ partialY (partialY T) x y t) :=
      hcontYY.comp (continuous_const.prodMk continuous_id)
    unfold laplacian2D
    rw [intervalIntegral.integral_add
      (hcont1.intervalIntegrable 0 Ly) (hcont2.intervalIntegrable 0 Ly)]
    have hy_zero : (∫ y in (0 : ℝ)..Ly, partialY (partialY T) x y t) = 0 := by
      have hderiv :
          (∫ y in (0 : ℝ)..Ly, deriv (fun η ↦ partialY T x η t) y) =
            partialY T x Ly t - partialY T x 0 t :=
        intervalIntegral.integral_deriv_eq_sub
          (fun η _ ↦ hy1 x η) (hcont2.intervalIntegrable 0 Ly)
      change (∫ y in (0 : ℝ)..Ly, deriv (fun η ↦ partialY T x η t) y) = 0
      rw [hderiv, hN_yL x, hN_y0 x, sub_self]
    rw [hy_zero, add_zero]
  simp_rw [hint_y_eq]
  have hint_prod :
      MeasureTheory.IntegrableOn
        (Function.uncurry fun x y ↦ partialX (partialX T) x y t)
        (Set.uIoc 0 Lx ×ˢ Set.uIoc 0 Ly) :=
    (hcontXX.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod]
  have hint_x_zero : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..Lx, partialX (partialX T) x y t) = 0 := by
    intro y
    have hcont1 : Continuous (fun x ↦ partialX (partialX T) x y t) :=
      hcontXX.comp (continuous_id.prodMk continuous_const)
    have hderiv :
        (∫ x in (0 : ℝ)..Lx, deriv (fun ξ ↦ partialX T ξ y t) x) =
          partialX T Lx y t - partialX T 0 y t :=
      intervalIntegral.integral_deriv_eq_sub
        (fun ξ _ ↦ hx1 ξ y) (hcont1.intervalIntegrable 0 Lx)
    change (∫ x in (0 : ℝ)..Lx, deriv (fun ξ ↦ partialX T ξ y t) x) = 0
    rw [hderiv, hN_xL y, hN_x0 y, sub_self]
  simp_rw [hint_x_zero]
  exact intervalIntegral.integral_zero

/-- Total mass conservation rate (line 456): for a classical solution `(r, b)` whose total
density `T = r + b` is `C²` in space and satisfies zero-flux Neumann boundary conditions on
`[0, Lx] × [0, Ly]`, the spatial integral of `∂_t T` vanishes:
`∫_0^{Lx} ∫_0^{Ly} ∂_t(r + b) dy dx = 0`. -/
theorem integral_partialT_eq_zero_of_crossDiffusion_neumann {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ → ℝ → ℝ} {Lx Ly t : ℝ}
    (hsol : IsCrossDiffusionSolution D lamR lamD r b)
    (hrt : ∀ x y t, DifferentiableAt ℝ (fun s ↦ r x y s) t)
    (hbt : ∀ x y t, DifferentiableAt ℝ (fun s ↦ b x y s) t)
    (hrx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ r ξ y t) x)
    (hbx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ b ξ y t) x)
    (hry : ∀ x y t, DifferentiableAt ℝ (fun η ↦ r x η t) y)
    (hby : ∀ x y t, DifferentiableAt ℝ (fun η ↦ b x η t) y)
    (hrxx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ partialX r ξ y t) x)
    (hbxx : ∀ x y t, DifferentiableAt ℝ (fun ξ ↦ partialX b ξ y t) x)
    (hryy : ∀ x y t, DifferentiableAt ℝ (fun η ↦ partialY r x η t) y)
    (hbyy : ∀ x y t, DifferentiableAt ℝ (fun η ↦ partialY b x η t) y)
    (hcontXX : Continuous (fun p : ℝ × ℝ ↦
      partialX (partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t')) p.1 p.2 t))
    (hcontYY : Continuous (fun p : ℝ × ℝ ↦
      partialY (partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t')) p.1 p.2 t))
    (hN_x0 : ∀ y, partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t') 0 y t = 0)
    (hN_xL : ∀ y, partialX (fun x' y' t' ↦ r x' y' t' + b x' y' t') Lx y t = 0)
    (hN_y0 : ∀ x, partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t') x 0 t = 0)
    (hN_yL : ∀ x, partialY (fun x' y' t' ↦ r x' y' t' + b x' y' t') x Ly t = 0) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
      partialT (fun x' y' t' ↦ r x' y' t' + b x' y' t') x y t) = 0 := by
  let T : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦ r x' y' t' + b x' y' t'
  have hlin : ∀ x y, partialT T x y t = D * laplacian2D T x y t :=
    fun x y ↦ totalDensity_linearDiffusion hsol hrt hbt hrx hbx hry hby hrxx hbxx hryy hbyy x y t
  have hx1 : ∀ x y, DifferentiableAt ℝ (fun ξ ↦ partialX T ξ y t) x := by
    intro x y
    have hfn : (fun ξ ↦ partialX T ξ y t) =
        fun ξ ↦ partialX r ξ y t + partialX b ξ y t :=
      funext fun ξ ↦ partialX_add (hrx ξ y t) (hbx ξ y t)
    rw [hfn]
    exact (hrxx x y t).add (hbxx x y t)
  have hy1 : ∀ x y, DifferentiableAt ℝ (fun η ↦ partialY T x η t) y := by
    intro x y
    have hfn : (fun η ↦ partialY T x η t) =
        fun η ↦ partialY r x η t + partialY b x η t :=
      funext fun η ↦ partialY_add (hry x η t) (hby x η t)
    rw [hfn]
    exact (hryy x y t).add (hbyy x y t)
  change (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, partialT T x y t) = 0
  simp_rw [hlin, ← smul_eq_mul, intervalIntegral.integral_smul, smul_eq_mul]
  rw [integral_laplacian2D_eq_zero_of_neumann hx1 hy1 hcontXX hcontYY hN_x0 hN_xL hN_y0 hN_yL,
    mul_zero]

@[simp]
theorem rioterFluxX_zero_bystander (r : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rioterFluxX r (fun _ _ _ ↦ 0) x y t = partialX r x y t := by
  simp [rioterFluxX]

@[simp]
theorem rioterFluxY_zero_bystander (r : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rioterFluxY r (fun _ _ _ ↦ 0) x y t = partialY r x y t := by
  simp [rioterFluxY]

@[simp]
theorem bystanderFluxX_zero_bystander (r : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bystanderFluxX r (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [bystanderFluxX]

@[simp]
theorem bystanderFluxY_zero_bystander (r : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bystanderFluxY r (fun _ _ _ ↦ 0) x y t = 0 := by
  simp [bystanderFluxY]

@[simp]
theorem bystanderFluxX_zero_rioter (b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bystanderFluxX (fun _ _ _ ↦ 0) b x y t = partialX b x y t := by
  simp [bystanderFluxX]

@[simp]
theorem bystanderFluxY_zero_rioter (b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    bystanderFluxY (fun _ _ _ ↦ 0) b x y t = partialY b x y t := by
  simp [bystanderFluxY]

@[simp]
theorem rioterFluxX_zero_rioter (b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rioterFluxX (fun _ _ _ ↦ 0) b x y t = 0 := by
  simp [rioterFluxX]

@[simp]
theorem rioterFluxY_zero_rioter (b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rioterFluxY (fun _ _ _ ↦ 0) b x y t = 0 := by
  simp [rioterFluxY]

/-- Single-species linear diffusion reduction for rioters (line 461): when `b ≡ 0`, the rioter
cross-diffusion flux collapses to the linear Fickian gradient `∇r`, so equation (34) reduces to
standard linear diffusion with spontaneous defection:
`∂_t r = D ∇² r + ρ(r, 0) = D ∇² r - λ_{d0} r`. -/
theorem singleSpecies_rioter_linearDiffusion {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {r : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsCrossDiffusionSolution D lamR lamD r (fun _ _ _ ↦ 0)) (x y t : ℝ) :
    partialT r x y t = D * laplacian2D r x y t + pdeReactionTerm lamR lamD (r x y t) 0 ∧
      partialT r x y t = D * laplacian2D r x y t - r x y t * lamD 0 := by
  have hfx : rioterFluxX r (fun _ _ _ ↦ 0) = partialX r :=
    funext fun x' ↦ funext fun y' ↦ funext fun t' ↦ rioterFluxX_zero_bystander r x' y' t'
  have hfy : rioterFluxY r (fun _ _ _ ↦ 0) = partialY r :=
    funext fun x' ↦ funext fun y' ↦ funext fun t' ↦ rioterFluxY_zero_bystander r x' y' t'
  have hr_eq := (hsol x y t).1
  rw [hfx, hfy] at hr_eq
  unfold laplacian2D
  refine ⟨hr_eq, ?_⟩
  rw [hr_eq, pdeReactionTerm_at_zero_bystander]
  ring

/-- Single-species linear diffusion reduction for bystanders (line 461): when `r ≡ 0`, the
bystander cross-diffusion flux collapses to the linear Fickian gradient `∇b`, so equation (35)
reduces to standard linear diffusion with spontaneous recruitment:
`∂_t b = D ∇² b - ρ(0, b) = D ∇² b - λ_{r0} b`. -/
theorem singleSpecies_bystander_linearDiffusion {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {b : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsCrossDiffusionSolution D lamR lamD (fun _ _ _ ↦ 0) b) (x y t : ℝ) :
    partialT b x y t = D * laplacian2D b x y t - pdeReactionTerm lamR lamD 0 (b x y t) ∧
      partialT b x y t = D * laplacian2D b x y t - b x y t * lamR 0 := by
  have hfx : bystanderFluxX (fun _ _ _ ↦ 0) b = partialX b :=
    funext fun x' ↦ funext fun y' ↦ funext fun t' ↦ bystanderFluxX_zero_rioter b x' y' t'
  have hfy : bystanderFluxY (fun _ _ _ ↦ 0) b = partialY b :=
    funext fun x' ↦ funext fun y' ↦ funext fun t' ↦ bystanderFluxY_zero_rioter b x' y' t'
  have hb_eq := (hsol x y t).2
  rw [hfx, hfy] at hb_eq
  unfold laplacian2D
  refine ⟨hb_eq, ?_⟩
  rw [hb_eq, pdeReactionTerm_at_zero_rioter]

/-- One-dimensional (`y`-independent) reduction (line 455): if `r(x, y, t)` and `b(x, y, t)` are
independent of `y`, then the `y`-fluxes `J_{r,y}` and `J_{b,y}` vanish identically and the 2D
system (34)–(35) reduces to the 1D cross-diffusion PDE system along `x`. -/
theorem isCrossDiffusionSolution_yIndependent {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ → ℝ → ℝ}
    (hr_y : ∀ x y₁ y₂ t, r x y₁ t = r x y₂ t)
    (hb_y : ∀ x y₁ y₂ t, b x y₁ t = b x y₂ t)
    (hsol : IsCrossDiffusionSolution D lamR lamD r b) :
    (rioterFluxY r b = fun _ _ _ ↦ 0) ∧
    (bystanderFluxY r b = fun _ _ _ ↦ 0) ∧
    ∀ x y t : ℝ,
      partialT r x y t =
        D * partialX (rioterFluxX r b) x y t +
          pdeReactionTerm lamR lamD (r x y t) (b x y t) ∧
      partialT b x y t =
        D * partialX (bystanderFluxX r b) x y t -
          pdeReactionTerm lamR lamD (r x y t) (b x y t) := by
  have hJrY : rioterFluxY r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [rioterFluxY, partialY_of_y_independent hr_y, partialY_of_y_independent hb_y]
  have hJbY : bystanderFluxY r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [bystanderFluxY, partialY_of_y_independent hr_y, partialY_of_y_independent hb_y]
  refine ⟨hJrY, hJbY, fun x y t ↦ ?_⟩
  obtain ⟨hr_eq, hb_eq⟩ := hsol x y t
  rw [hJrY] at hr_eq
  rw [hJbY] at hb_eq
  simp only [partialY_zero, add_zero] at hr_eq hb_eq
  exact ⟨hr_eq, hb_eq⟩

/-- Spatially uniform reduction (line 455): if `r` and `b` are independent of both `x` and `y`,
all spatial cross-diffusion fluxes vanish and (34)–(35) reduces to the spatially uniform continuum
ODE system `∂_t r = ρ(r, b)`, `∂_t b = -ρ(r, b)`. -/
theorem isCrossDiffusionSolution_spatiallyUniform {D : ℝ} {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ → ℝ → ℝ}
    (hr_xy : ∀ x₁ x₂ y₁ y₂ t, r x₁ y₁ t = r x₂ y₂ t)
    (hb_xy : ∀ x₁ x₂ y₁ y₂ t, b x₁ y₁ t = b x₂ y₂ t)
    (hsol : IsCrossDiffusionSolution D lamR lamD r b) :
    (rioterFluxX r b = fun _ _ _ ↦ 0) ∧
    (rioterFluxY r b = fun _ _ _ ↦ 0) ∧
    (bystanderFluxX r b = fun _ _ _ ↦ 0) ∧
    (bystanderFluxY r b = fun _ _ _ ↦ 0) ∧
    ∀ x y t : ℝ,
      partialT r x y t = pdeReactionTerm lamR lamD (r x y t) (b x y t) ∧
      partialT b x y t = -pdeReactionTerm lamR lamD (r x y t) (b x y t) := by
  have hr_x : ∀ x₁ x₂ y t, r x₁ y t = r x₂ y t := fun x₁ x₂ y t ↦ hr_xy x₁ x₂ y y t
  have hb_x : ∀ x₁ x₂ y t, b x₁ y t = b x₂ y t := fun x₁ x₂ y t ↦ hb_xy x₁ x₂ y y t
  have hr_y : ∀ x y₁ y₂ t, r x y₁ t = r x y₂ t := fun x y₁ y₂ t ↦ hr_xy x x y₁ y₂ t
  have hb_y : ∀ x y₁ y₂ t, b x y₁ t = b x y₂ t := fun x y₁ y₂ t ↦ hb_xy x x y₁ y₂ t
  have hJrX : rioterFluxX r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [rioterFluxX, partialX_of_x_independent hr_x, partialX_of_x_independent hb_x]
  have hJrY : rioterFluxY r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [rioterFluxY, partialY_of_y_independent hr_y, partialY_of_y_independent hb_y]
  have hJbX : bystanderFluxX r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [bystanderFluxX, partialX_of_x_independent hr_x, partialX_of_x_independent hb_x]
  have hJbY : bystanderFluxY r b = fun _ _ _ ↦ 0 := by
    funext x y t
    simp [bystanderFluxY, partialY_of_y_independent hr_y, partialY_of_y_independent hb_y]
  refine ⟨hJrX, hJrY, hJbX, hJbY, fun x y t ↦ ?_⟩
  obtain ⟨hr_eq, hb_eq⟩ := hsol x y t
  rw [hJrX, hJrY] at hr_eq
  rw [hJbX, hJbY] at hb_eq
  simp only [partialX_zero, partialY_zero, add_zero, mul_zero, zero_add, zero_sub] at hr_eq hb_eq
  exact ⟨hr_eq, hb_eq⟩

/-- Any spatially and temporally constant reaction equilibrium `(r₀, b₀)` with `ρ(r₀, b₀) = 0`
yields a classical solution of the coupled reaction-cross-diffusion PDE system (34)–(35). -/
theorem isCrossDiffusionSolution_of_const_equilibrium {D r₀ b₀ : ℝ} {lamR lamD : Fin 5 → ℝ}
    (heq : pdeReactionTerm lamR lamD r₀ b₀ = 0) :
    IsCrossDiffusionSolution D lamR lamD (fun _ _ _ ↦ r₀) (fun _ _ _ ↦ b₀) := by
  intro x y t
  have hJrX : rioterFluxX (fun _ _ _ ↦ r₀) (fun _ _ _ ↦ b₀) = fun _ _ _ ↦ 0 := by
    funext x' y' t'
    simp [rioterFluxX, partialX]
  have hJrY : rioterFluxY (fun _ _ _ ↦ r₀) (fun _ _ _ ↦ b₀) = fun _ _ _ ↦ 0 := by
    funext x' y' t'
    simp [rioterFluxY, partialY]
  have hJbX : bystanderFluxX (fun _ _ _ ↦ r₀) (fun _ _ _ ↦ b₀) = fun _ _ _ ↦ 0 := by
    funext x' y' t'
    simp [bystanderFluxX, partialX]
  have hJbY : bystanderFluxY (fun _ _ _ ↦ r₀) (fun _ _ _ ↦ b₀) = fun _ _ _ ↦ 0 := by
    funext x' y' t'
    simp [bystanderFluxY, partialY]
  rw [hJrX, hJrY, hJbX, hJbY]
  simp [partialT, heq]

end Papers.arxiv_2111_03437
