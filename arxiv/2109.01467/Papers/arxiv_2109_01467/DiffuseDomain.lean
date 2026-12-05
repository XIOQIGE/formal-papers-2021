module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprosanna Shit, Ivan Ezhov, Leon Mächler,
   Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H.
   Menze, "Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations",
   arXiv:2109.01467 (v1), https://arxiv.org/abs/2109.01467. Original paper copyright (c) 2021
   Shit and Ezhov et al. (the authors), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2109_01467.Convergence
public import Papers.arxiv_2109_01467.Generalization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Diffuse-Domain Phase-Field Reformulation for Neumann Boundary Conditions

Continuous sharp-interface reduction and discretized $\theta$-semi-implicit linear formulation of
the phase-field diffuse-domain approximation for Neumann boundary-value problems, together with
direct transfer of the semi-implicit and neural solver validity, fixed-point, convexity/openness,
and parameter generalization guarantees.

## Main declarations

* **Continuous diffuse-domain sharp-interface reduction**:
  `Papers.arxiv_2109_01467.diffuseDomainLHS`, `Papers.arxiv_2109_01467.diffuseDomainRHS`,
  `Papers.arxiv_2109_01467.diffuseDomain_eq_iff_interior`,
  `Papers.arxiv_2109_01467.diffuseDomain_eq_iff_boundary_neumann`,
  `Papers.arxiv_2109_01467.diffuseDomain_eq_iff_boundary_neg_normal`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_fin2_witness`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_iff_hasDerivAt_interior`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_iff_interior_of_eventuallyEq_one`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_iff_interior_of_isOpen`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_iff_boundary_neumann`,
  `Papers.arxiv_2109_01467.diffuseDomainPDEAt_iff_boundary_neg_normal`.
* **Discretized diffuse-domain linear formulation and neural-solver transfer**:
  `Papers.arxiv_2109_01467.diffuseDomainOps`, `Papers.arxiv_2109_01467.diffuseDomainOrders`,
  `Papers.arxiv_2109_01467.diffuseDomainCenters`, `Papers.arxiv_2109_01467.diffuseDomainCoeffs`,
  `Papers.arxiv_2109_01467.diffuseDomainFluxSource`,
  `Papers.arxiv_2109_01467.mul_spatialOp_diffuseDomain`,
  `Papers.arxiv_2109_01467.diffuseDomainTildeC`,
  `Papers.arxiv_2109_01467.diffuseDomainIterConst`,
  `Papers.arxiv_2109_01467.diffuseDomainSemiImplicitIter`,
  `Papers.arxiv_2109_01467.diffuseDomainSemiImplicitIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.diffuseDomainSemiImplicitIter_fixedPt_iff`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralMapIter`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralIterConst`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralIter`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_diffuseDomain_valid`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralMapIter_fixedPt`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralIter_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_diffuseDomainNeuralIter_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.diffuseDomainNeuralIterEuclidean`,
  `Papers.arxiv_2109_01467.norm_fderiv_diffuseDomainNeuralIterEuclidean`,
  `Papers.arxiv_2109_01467.convex_and_isOpen_diffuseDomain_norm_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_diffuseDomainNeuralIter_of_norm_budget`,
  `Papers.arxiv_2109_01467.isValidIterator_diffuseDomainNeuralIter_of_lambda_lt_inv_adjusted`,
  `Papers.arxiv_2109_01467.isValidIterator_diffuseDomainNeuralIter_generalize_state_flux`,
  `Papers.arxiv_2109_01467.isValidIterator_diffuseDomainNeuralIter_generalize_params`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_diffuseDomainNeuralIter_valid`,
  `Papers.arxiv_2109_01467.diffuseDomain_fin4_neumann_witness`.

## Source correspondence

Formalizes Section 2.3 (`02_methodology.tex:119-143`, `\label{sec:phase_field}`,
`\label{eq:neumann_eq}`, `\label{eq:ddm_eq}`, Eqs. 13–14) of `arXiv:2109.01467v1`.

## Formalization notes

Formalization note regarding `02_methodology.tex:137-143` (`\label{eq:ddm_eq}`):
* Converting $\phi \partial_t \mathscr{u} = \phi \mathcal{F}(\mathscr{u}) + \nabla \phi \cdot
  \nabla \mathscr{u} + \mathscr{b} |\nabla \phi|$ on $\Omega_1$ with $\mathscr{u} = 0$ on
  $\Gamma_1$ to the normalized semi-implicit iteration form divides gradient coefficients and the
  Neumann flux source $\mathscr{b} |\nabla \phi|$ by $\phi(x)$ on active nodes ($G_{x,x} = 1$),
  requiring $\phi(x) \ne 0$ whenever $G_{x,x} = 1$ (`diffuseDomainSemiImplicitIter_fixedPt_iff`)
  while permitting $\phi(x) = 0$ on $\Gamma_1$ ($G_{x,x} = 0$, witnessed in
  `diffuseDomain_fin4_neumann_witness`). The inhomogeneous flux source enters only the shift
  vector (`diffuseDomainTildeC`), leaving the linear iteration matrices identical to
  `semiImplicitIterMatrix` and `neuralIterMatrix` for the combined `Fin (N + dim)` system.
-/

@[expose] public section

open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_01467

/-! ### 1. Continuous diffuse-domain sharp-interface reduction -/

section SharpInterfaceReduction

/-- Left-hand side `φ * u_dt` of the diffuse-domain evolution equation at phase-field value `φ`
and temporal derivative `u_dt`. -/
def diffuseDomainLHS (φ u_dt : ℝ) : ℝ := φ * u_dt
theorem diffuseDomainLHS_def (φ u_dt : ℝ) : diffuseDomainLHS φ u_dt = φ * u_dt := rfl
@[simp, grind =] theorem diffuseDomainLHS_one (u_dt : ℝ) :
    diffuseDomainLHS 1 u_dt = u_dt := one_mul u_dt
@[simp, grind =] theorem diffuseDomainLHS_zero (u_dt : ℝ) :
    diffuseDomainLHS 0 u_dt = 0 := zero_mul u_dt

/-- Right-hand side `φ * F_u + inner ℝ gradPhi gradU + b * ‖gradPhi‖` of the diffuse-domain
evolution equation in spatial dimension `dim`. -/
noncomputable def diffuseDomainRHS {dim : ℕ} (φ : ℝ) (gradPhi : EuclideanSpace ℝ (Fin dim))
    (F_u : ℝ) (gradU : EuclideanSpace ℝ (Fin dim)) (b : ℝ) : ℝ :=
  φ * F_u + inner ℝ gradPhi gradU + b * ‖gradPhi‖
theorem diffuseDomainRHS_def {dim : ℕ} (φ : ℝ) (gradPhi : EuclideanSpace ℝ (Fin dim))
    (F_u : ℝ) (gradU : EuclideanSpace ℝ (Fin dim)) (b : ℝ) :
    diffuseDomainRHS φ gradPhi F_u gradU b = φ * F_u + inner ℝ gradPhi gradU + b * ‖gradPhi‖ := rfl
@[simp, grind =] theorem diffuseDomainRHS_one_zero {dim : ℕ} (F_u : ℝ)
    (gradU : EuclideanSpace ℝ (Fin dim)) (b : ℝ) :
    diffuseDomainRHS 1 (0 : EuclideanSpace ℝ (Fin dim)) F_u gradU b = F_u := by
  simp [diffuseDomainRHS_def]

/-- Interior sharp-interface recovery: when `φ = 1` and `gradPhi = 0`, the pointwise diffuse-domain
equation `diffuseDomainLHS φ u_dt = diffuseDomainRHS φ gradPhi F_u gradU b` is equivalent to the
interior evolution law `u_dt = F_u`. -/
theorem diffuseDomain_eq_iff_interior {dim : ℕ} {φ u_dt F_u b : ℝ}
    {gradPhi gradU : EuclideanSpace ℝ (Fin dim)} (hφ : φ = 1) (hgrad : gradPhi = 0) :
    diffuseDomainLHS φ u_dt = diffuseDomainRHS φ gradPhi F_u gradU b ↔ u_dt = F_u := by
  subst hφ hgrad; simp

/-- Boundary sharp-interface Neumann recovery: when `φ = 0`, `η` is a unit outward normal
(`‖η‖ = 1`), `0 < c`, and `gradPhi = (-c) • η`, the pointwise diffuse-domain equation is equivalent
to the Neumann boundary condition `inner ℝ gradU η = b`. -/
theorem diffuseDomain_eq_iff_boundary_neumann {dim : ℕ} {φ u_dt F_u b c : ℝ}
    {gradPhi gradU η : EuclideanSpace ℝ (Fin dim)} (hφ : φ = 0) (hη : ‖η‖ = 1) (hc : 0 < c)
    (hgrad : gradPhi = (-c) • η) :
    diffuseDomainLHS φ u_dt = diffuseDomainRHS φ gradPhi F_u gradU b ↔ inner ℝ gradU η = b := by
  subst hφ hgrad
  rw [diffuseDomainLHS_zero, diffuseDomainRHS_def, zero_mul, zero_add, real_inner_smul_left,
    real_inner_comm gradU η, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, hη, mul_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hmul : c * (b - inner ℝ gradU η) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc.ne')).symm

/-- Unit-gradient boundary Neumann recovery: when `φ = 0`, `‖η‖ = 1`, and `gradPhi = -η`, the
pointwise diffuse-domain equation is equivalent to `inner ℝ gradU η = b`. -/
theorem diffuseDomain_eq_iff_boundary_neg_normal {dim : ℕ} {φ u_dt F_u b : ℝ}
    {gradPhi gradU η : EuclideanSpace ℝ (Fin dim)} (hφ : φ = 0) (hη : ‖η‖ = 1)
    (hgrad : gradPhi = -η) :
    diffuseDomainLHS φ u_dt = diffuseDomainRHS φ gradPhi F_u gradU b ↔ inner ℝ gradU η = b :=
  diffuseDomain_eq_iff_boundary_neumann hφ hη zero_lt_one (by rw [hgrad, neg_one_smul])

/-- Pointwise continuous diffuse-domain PDE at spatial point `x` and time `t` for spatial operator
`F`, phase field `φ`, boundary flux `b`, and state field `u` on `EuclideanSpace ℝ (Fin dim)`. -/
def diffuseDomainPDEAt {dim : ℕ}
    (F : (EuclideanSpace ℝ (Fin dim) → ℝ) → EuclideanSpace ℝ (Fin dim) → ℝ)
    (φ : EuclideanSpace ℝ (Fin dim) → ℝ) (b u : EuclideanSpace ℝ (Fin dim) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) (t : ℝ) : Prop :=
  diffuseDomainLHS (φ x) (deriv (fun τ ↦ u x τ) t) =
    diffuseDomainRHS (φ x) (gradient φ x) (F (fun y ↦ u y t) x) (gradient (fun y ↦ u y t) x) (b x t)
theorem diffuseDomainPDEAt_def {dim : ℕ}
    (F : (EuclideanSpace ℝ (Fin dim) → ℝ) → EuclideanSpace ℝ (Fin dim) → ℝ)
    (φ : EuclideanSpace ℝ (Fin dim) → ℝ) (b u : EuclideanSpace ℝ (Fin dim) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) (t : ℝ) :
    diffuseDomainPDEAt F φ b u x t ↔ diffuseDomainLHS (φ x) (deriv (fun τ ↦ u x τ) t) =
      diffuseDomainRHS (φ x) (gradient φ x) (F (fun y ↦ u y t) x)
        (gradient (fun y ↦ u y t) x) (b x t) := Iff.rfl
@[simp, grind =] theorem diffuseDomainPDEAt_iff {dim : ℕ}
    (F : (EuclideanSpace ℝ (Fin dim) → ℝ) → EuclideanSpace ℝ (Fin dim) → ℝ)
    (φ : EuclideanSpace ℝ (Fin dim) → ℝ) (b u : EuclideanSpace ℝ (Fin dim) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin dim)) (t : ℝ) :
    diffuseDomainPDEAt F φ b u x t ↔ φ x * deriv (fun τ ↦ u x τ) t =
      φ x * F (fun y ↦ u y t) x + inner ℝ (gradient φ x) (gradient (fun y ↦ u y t) x) +
        b x t * ‖gradient φ x‖ := Iff.rfl

section SharpInterfaceCalculus

variable {dim : ℕ} {F : (EuclideanSpace ℝ (Fin dim) → ℝ) → EuclideanSpace ℝ (Fin dim) → ℝ}
  {φ : EuclideanSpace ℝ (Fin dim) → ℝ} {b u : EuclideanSpace ℝ (Fin dim) → ℝ → ℝ}

/-- Interior sharp-interface recovery under `HasDerivAt`: when `φ =ᶠ[nhds x] 1` and `τ ↦ u x τ` has
derivative `u_dt` at `t`, `diffuseDomainPDEAt` reduces to `u_dt = F (fun y ↦ u y t) x`. -/
theorem diffuseDomainPDEAt_iff_hasDerivAt_interior {x : EuclideanSpace ℝ (Fin dim)} {t u_dt : ℝ}
    (hφ : φ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) (ht : HasDerivAt (fun τ ↦ u x τ) u_dt t) :
    diffuseDomainPDEAt F φ b u x t ↔ u_dt = F (fun y ↦ u y t) x := by
  rw [diffuseDomainPDEAt_def, ht.deriv]; exact diffuseDomain_eq_iff_interior hφ.eq_of_nhds
    (hφ.gradient_eq.trans (gradient_fun_const x (1 : ℝ)))

/-- Interior sharp-interface recovery from local constancy: when `φ =ᶠ[nhds x] 1` and `τ ↦ u x τ`
is differentiable at `t`, `diffuseDomainPDEAt` reduces to `deriv (u x ·) t = F (u · t) x`. -/
theorem diffuseDomainPDEAt_iff_interior_of_eventuallyEq_one {x : EuclideanSpace ℝ (Fin dim)} {t : ℝ}
    (hφ : φ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) (ht : DifferentiableAt ℝ (fun τ ↦ u x τ) t) :
    diffuseDomainPDEAt F φ b u x t ↔ deriv (fun τ ↦ u x τ) t = F (fun y ↦ u y t) x :=
  diffuseDomainPDEAt_iff_hasDerivAt_interior hφ ht.hasDerivAt

/-- Interior sharp-interface recovery on an open domain `Ω`: when `IsOpen Ω`, `x ∈ Ω`, `φ = 1` on
`Ω`, and `τ ↦ u x τ` is differentiable at `t`, `diffuseDomainPDEAt` reduces to the interior PDE. -/
theorem diffuseDomainPDEAt_iff_interior_of_isOpen {Ω : Set (EuclideanSpace ℝ (Fin dim))}
    {x : EuclideanSpace ℝ (Fin dim)} {t : ℝ} (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hφ : ∀ y ∈ Ω, φ y = 1)
    (ht : DifferentiableAt ℝ (fun τ ↦ u x τ) t) :
    diffuseDomainPDEAt F φ b u x t ↔ deriv (fun τ ↦ u x τ) t = F (fun y ↦ u y t) x :=
  diffuseDomainPDEAt_iff_interior_of_eventuallyEq_one
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hφ⟩) ht

/-- Boundary sharp-interface outward-normal Neumann recovery: when `φ x = 0`, `‖η‖ = 1`, `0 < c`,
`HasGradientAt φ ((-c) • η) x`, and `y ↦ u y t` is differentiable at `x`, `diffuseDomainPDEAt` is
equivalent to `inner ℝ (gradient (fun y ↦ u y t) x) η = b x t` and matches `fderiv`. -/
theorem diffuseDomainPDEAt_iff_boundary_neumann {x η : EuclideanSpace ℝ (Fin dim)} {t c : ℝ}
    (hφ0 : φ x = 0) (hη : ‖η‖ = 1) (hc : 0 < c) (hgradφ : HasGradientAt φ ((-c) • η) x)
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    (diffuseDomainPDEAt F φ b u x t ↔ inner ℝ (gradient (fun y ↦ u y t) x) η = b x t) ∧
      inner ℝ (gradient (fun y ↦ u y t) x) η = fderiv ℝ (fun y ↦ u y t) x η :=
  ⟨(diffuseDomainPDEAt_def F φ b u x t).trans (diffuseDomain_eq_iff_boundary_neumann hφ0 hη hc
    hgradφ.gradient), (hu.hasGradientAt.fderiv_apply (y := η)).symm⟩

/-- Unit-gradient boundary sharp-interface Neumann recovery (`c = 1`): when `φ x = 0`, `‖η‖ = 1`,
`HasGradientAt φ (-η) x`, and `y ↦ u y t` is differentiable at `x`, `diffuseDomainPDEAt` reduces to
`inner ℝ (gradient (fun y ↦ u y t) x) η = b x t` and agrees with `fderiv ℝ (fun y ↦ u y t) x η`. -/
theorem diffuseDomainPDEAt_iff_boundary_neg_normal {x η : EuclideanSpace ℝ (Fin dim)} {t : ℝ}
    (hφ0 : φ x = 0) (hη : ‖η‖ = 1) (hgradφ : HasGradientAt φ (-η) x)
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    (diffuseDomainPDEAt F φ b u x t ↔ inner ℝ (gradient (fun y ↦ u y t) x) η = b x t) ∧
      inner ℝ (gradient (fun y ↦ u y t) x) η = fderiv ℝ (fun y ↦ u y t) x η :=
  diffuseDomainPDEAt_iff_boundary_neumann hφ0 hη zero_lt_one (by rwa [neg_one_smul]) hu

end SharpInterfaceCalculus

/-- Concrete 2D calculus witness on `EuclideanSpace ℝ (Fin 2)` with `Ω = Metric.ball 0 1`, interior
phase field `φ_int = 1`, boundary point `x_Γ = EuclideanSpace.single 0 1` with outward unit normal
`η = EuclideanSpace.single 0 1`, linear transition `φ_bnd y = 1 - y 0`, and smooth field
`u y t = y 0 * t`, witnessing interior reduction and outward-normal Neumann recovery at `x_Γ`. -/
theorem diffuseDomainPDEAt_fin2_witness
    (F : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let φ_int : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let x_Γ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let η : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let φ_bnd : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - y 0
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y τ ↦ y 0 * τ
    let b : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ τ ↦ τ
    IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      x_Γ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧
        (diffuseDomainPDEAt F φ_int b u x t ↔ x 0 = F (fun y ↦ u y t) x)) ∧
      φ_bnd x_Γ = 0 ∧ ‖η‖ = 1 ∧ HasGradientAt φ_bnd (-η) x_Γ ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x_Γ ∧
      inner ℝ (gradient (fun y ↦ u y t) x_Γ) η = b x_Γ t ∧
      fderiv ℝ (fun y ↦ u y t) x_Γ η = b x_Γ t ∧ diffuseDomainPDEAt F φ_bnd b u x_Γ t := by
  intro Ω φ_int x_Γ η φ_bnd u b
  have hη : ‖η‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) η
  have hL₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) L₀ x_Γ := by
    convert (L₀.hasFDerivAt : HasFDerivAt _ L₀ x_Γ) using 1
    ext y; simp [L₀, η, EuclideanSpace.inner_single_left]
  have hgradφ : HasGradientAt φ_bnd (-η) x_Γ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    convert (hasFDerivAt_const (1 : ℝ) x_Γ).sub hL₀ using 1; simp [L₀]
  have hgradu : HasGradientAt (fun y ↦ u y t) (t • η) x_Γ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    convert ((t • L₀).hasFDerivAt : HasFDerivAt _ (t • L₀) x_Γ) using 1
    ext y; simp [L₀, η, u, EuclideanSpace.inner_single_left, mul_comm]
  have hφ0 : φ_bnd x_Γ = 0 := by simp [φ_bnd, x_Γ]
  have hinner : inner ℝ (gradient (fun y ↦ u y t) x_Γ) η = b x_Γ t := by
    rw [hgradu.gradient, real_inner_smul_left, real_inner_self_eq_norm_sq, hη]; simp [b]
  have hbnd := diffuseDomainPDEAt_iff_boundary_neg_normal (F := F) (b := b) hφ0 hη hgradφ
    hgradu.differentiableAt
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, by simp [x_Γ, η, hη],
    fun x hx ↦ ?_, hφ0, hη, hgradφ, hgradu.differentiableAt, hinner, hbnd.2.symm.trans hinner,
    hbnd.1.mpr hinner⟩
  have hdt : HasDerivAt (fun τ ↦ u x τ) (x 0) t := by
    simpa [u] using (hasDerivAt_id t).const_mul (x 0)
  exact ⟨hdt.differentiableAt, hdt.deriv ▸ diffuseDomainPDEAt_iff_interior_of_isOpen
    Metric.isOpen_ball hx (fun _ _ ↦ rfl) hdt.differentiableAt⟩

end SharpInterfaceReduction

/-! ### 2. Discretized diffuse-domain linear formulation and neural-solver transfer -/

section DiffuseDomainOperators

variable {ι : Type*} {N dim : ℕ}

/-- Combined `Fin (N + dim)` discrete differential operator family adjoining the `dim` first-order
coordinate difference matrices `gradD` to the `N` base PDE stencils `D`. -/
def diffuseDomainOps (D : Fin N → Matrix ι ι ℝ) (gradD : Fin dim → Matrix ι ι ℝ) :
    Fin (N + dim) → Matrix ι ι ℝ := Fin.addCases D gradD
theorem diffuseDomainOps_def (D : Fin N → Matrix ι ι ℝ) (gradD : Fin dim → Matrix ι ι ℝ) :
    diffuseDomainOps D gradD = Fin.addCases D gradD := rfl
@[simp, grind =] theorem diffuseDomainOps_castAdd (D : Fin N → Matrix ι ι ℝ)
    (gradD : Fin dim → Matrix ι ι ℝ) (i : Fin N) :
    diffuseDomainOps D gradD (Fin.castAdd dim i) = D i := by simp [diffuseDomainOps_def]
@[simp, grind =] theorem diffuseDomainOps_natAdd (D : Fin N → Matrix ι ι ℝ)
    (gradD : Fin dim → Matrix ι ι ℝ) (k : Fin dim) :
    diffuseDomainOps D gradD (Fin.natAdd N k) = gradD k := by simp [diffuseDomainOps_def]

/-- Combined `Fin (N + dim)` derivative-order family assigning `p i` to base PDE operators and
order `1` to each coordinate gradient difference operator. -/
def diffuseDomainOrders (p : Fin N → ℕ) : Fin (N + dim) → ℕ := Fin.addCases p (fun _ ↦ 1)
theorem diffuseDomainOrders_def (p : Fin N → ℕ) :
    diffuseDomainOrders (dim := dim) p = Fin.addCases p (fun _ ↦ 1) := rfl
@[simp, grind =] theorem diffuseDomainOrders_castAdd (p : Fin N → ℕ) (i : Fin N) :
    diffuseDomainOrders (dim := dim) p (Fin.castAdd dim i) = p i := by
  simp [diffuseDomainOrders_def]
@[simp, grind =] theorem diffuseDomainOrders_natAdd (p : Fin N → ℕ) (k : Fin dim) :
    diffuseDomainOrders (dim := dim) p (Fin.natAdd N k) = 1 := by simp [diffuseDomainOrders_def]

/-- Combined `Fin (N + dim)` central-weight family adjoining `gradCenter` to the base central
weights `d`. -/
def diffuseDomainCenters (d : Fin N → ℝ) (gradCenter : Fin dim → ℝ) : Fin (N + dim) → ℝ :=
  Fin.addCases d gradCenter
theorem diffuseDomainCenters_def (d : Fin N → ℝ) (gradCenter : Fin dim → ℝ) :
    diffuseDomainCenters d gradCenter = Fin.addCases d gradCenter := rfl
@[simp, grind =] theorem diffuseDomainCenters_castAdd (d : Fin N → ℝ) (gradCenter : Fin dim → ℝ)
    (i : Fin N) : diffuseDomainCenters d gradCenter (Fin.castAdd dim i) = d i := by
  simp [diffuseDomainCenters_def]
@[simp, grind =] theorem diffuseDomainCenters_natAdd (d : Fin N → ℝ) (gradCenter : Fin dim → ℝ)
    (k : Fin dim) : diffuseDomainCenters d gradCenter (Fin.natAdd N k) = gradCenter k := by
  simp [diffuseDomainCenters_def]

/-- Combined `Fin (N + dim)` spatial coefficient fields adjoining the phase-divided gradient
coefficients `fun k x ↦ gradPhi k x / φ x` to the base coefficient fields `a`. -/
noncomputable def diffuseDomainCoeffs (a : Fin N → ι → ℝ) (φ : ι → ℝ)
    (gradPhi : Fin dim → ι → ℝ) : Fin (N + dim) → ι → ℝ :=
  Fin.addCases a (fun k x ↦ gradPhi k x / φ x)
theorem diffuseDomainCoeffs_def (a : Fin N → ι → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) :
    diffuseDomainCoeffs a φ gradPhi = Fin.addCases a (fun k x ↦ gradPhi k x / φ x) := rfl
@[simp, grind =] theorem diffuseDomainCoeffs_castAdd (a : Fin N → ι → ℝ) (φ : ι → ℝ)
    (gradPhi : Fin dim → ι → ℝ) (i : Fin N) :
    diffuseDomainCoeffs a φ gradPhi (Fin.castAdd dim i) = a i := by simp [diffuseDomainCoeffs_def]
@[simp, grind =] theorem diffuseDomainCoeffs_natAdd (a : Fin N → ι → ℝ) (φ : ι → ℝ)
    (gradPhi : Fin dim → ι → ℝ) (k : Fin dim) :
    diffuseDomainCoeffs a φ gradPhi (Fin.natAdd N k) = fun x ↦ gradPhi k x / φ x := by
  simp [diffuseDomainCoeffs_def]

/-- Phase-divided inhomogeneous Neumann boundary-flux source vector
`bFlux x * Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2) / φ x` at grid node `x : ι`. -/
noncomputable def diffuseDomainFluxSource (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ)
    (bFlux : ι → ℝ) (x : ι) : ℝ := bFlux x * Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2) / φ x
theorem diffuseDomainFluxSource_def (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) :
    diffuseDomainFluxSource φ gradPhi bFlux =
      fun x ↦ bFlux x * Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2) / φ x := rfl
@[simp, grind =] theorem diffuseDomainFluxSource_apply (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ)
    (bFlux : ι → ℝ) (x : ι) : diffuseDomainFluxSource φ gradPhi bFlux x =
      bFlux x * Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2) / φ x := rfl
@[simp, grind =] theorem diffuseDomainFluxSource_zero (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) :
    diffuseDomainFluxSource φ gradPhi 0 = 0 := by ext x; simp

end DiffuseDomainOperators

section DiscretizedDiffuseDomain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N dim : ℕ}

private lemma sum_mulVec_apply {ι' : Type*} [Fintype ι'] {m : ℕ} (M : Fin m → Matrix ι' ι' ℝ)
    (v : ι' → ℝ) (x : ι') : ((∑ j : Fin m, M j) *ᵥ v) x = ∑ j : Fin m, (M j *ᵥ v) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

/-- At any grid node `x` with `φ x ≠ 0`, multiplying the combined diffuse-domain spatial operator
by `φ x` recovers `φ x * spatialOp D a p dx v x` plus the discrete inner product
`∑ k : Fin dim, gradPhi k x * ((1 / dx) • (gradD k *ᵥ v)) x`. -/
theorem mul_spatialOp_diffuseDomain (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ)
    (dx : ℝ) (v : ι → ℝ) {x : ι} (hφx : φ x ≠ 0) :
    φ x * spatialOp (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainOrders p) dx v x = φ x * spatialOp D a p dx v x +
      ∑ k : Fin dim, gradPhi k x * ((1 / dx) • (gradD k *ᵥ v)) x := by
  rw [spatialOp_apply, spatialOp_apply, spatialOpMatrix_def, spatialOpMatrix_def,
    sum_mulVec_apply, sum_mulVec_apply, Fin.sum_univ_add]
  simp only [diffuseDomainOrders_castAdd, diffuseDomainCoeffs_castAdd, diffuseDomainOps_castAdd,
    diffuseDomainOrders_natAdd, diffuseDomainCoeffs_natAdd, diffuseDomainOps_natAdd, pow_one]
  rw [mul_add]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  rw [show φ x * (1 / dx * (gradPhi k x / φ x * (gradD k *ᵥ v) x)) =
    (φ x * (gradPhi k x / φ x)) * (1 / dx * (gradD k *ᵥ v) x) by ring, mul_div_cancel₀ _ hφx]

/-- Preconditioned source vector of the diffuse-domain $\theta$-semi-implicit scheme, adding the
inhomogeneous Neumann flux term `dt • M⁻¹ *ᵥ diffuseDomainFluxSource φ gradPhi bFlux` to
`semiImplicitTildeC`. -/
noncomputable def diffuseDomainTildeC (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (dx dt θ : ℝ) (u_t : ι → ℝ) : ι → ℝ :=
  semiImplicitTildeC (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ u_t +
    dt • ((semiImplicitDiagMatrix (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ)⁻¹ *ᵥ
      diffuseDomainFluxSource φ gradPhi bFlux)
theorem diffuseDomainTildeC_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ) (φ : ι → ℝ)
    (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t =
      semiImplicitTildeC (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ u_t +
        dt • ((semiImplicitDiagMatrix (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ)⁻¹ *ᵥ
          diffuseDomainFluxSource φ gradPhi bFlux) := rfl

/-- Boundary-projected shift vector `G *ᵥ diffuseDomainTildeC ...` of the diffuse-domain
$\theta$-semi-implicit solver with homogeneous Dirichlet data `0` on the complement of `G`. -/
noncomputable def diffuseDomainIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) : ι → ℝ :=
  G *ᵥ diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t
theorem diffuseDomainIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) : diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t =
      G *ᵥ diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t := rfl

/-- Boundary-projected $\theta$-semi-implicit iterator for the discretized diffuse-domain PDE with
inhomogeneous Neumann boundary flux `bFlux` and homogeneous outer Dirichlet boundary `0` on the
complement of `G`. -/
noncomputable def diffuseDomainSemiImplicitIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t u : ι → ℝ) : ι → ℝ :=
  G *ᵥ ((∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j *
      offDiagStencil (diffuseDomainOps D gradD j) (diffuseDomainCenters d gradCenter j)) *ᵥ u +
    diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t)
theorem diffuseDomainSemiImplicitIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t u : ι → ℝ) :
    diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u =
      G *ᵥ ((∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j *
          offDiagStencil (diffuseDomainOps D gradD j) (diffuseDomainCenters d gradCenter j)) *ᵥ u +
        diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t) := rfl

/-- The diffuse-domain semi-implicit iterator is an `affineIter` whose linear iteration matrix is
identical to `semiImplicitIterMatrix` for the combined `Fin (N + dim)` operator family. -/
theorem diffuseDomainSemiImplicitIter_eq_affineIter (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t u : ι → ℝ) :
    diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u =
      affineIter (semiImplicitIterMatrix (diffuseDomainOps D gradD)
        (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter)
        (diffuseDomainOrders p) G dx dt θ)
        (diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) u := by
  rw [diffuseDomainSemiImplicitIter_def, affineIter_apply, semiImplicitIterMatrix_def,
    diffuseDomainIterConst_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]
@[simp, grind =] theorem diffuseDomainSemiImplicitIter_zero_flux (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t u : ι → ℝ) :
    diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi 0 G dx dt θ u_t u =
      semiImplicitIter (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ u_t 0 u := by
  rw [diffuseDomainSemiImplicitIter_eq_affineIter, semiImplicitIter_def]
  simp [diffuseDomainIterConst_def, diffuseDomainTildeC_def, semiImplicitIterConst_def]

private lemma diagMatrix_sub_offDiag_sum_aux {m : ℕ} (D' : Fin m → Matrix ι ι ℝ)
    (a' : Fin m → ι → ℝ) (d' : Fin m → ℝ) (p' : Fin m → ℕ) (dx dt θ : ℝ) :
    semiImplicitDiagMatrix a' d' p' dx dt θ - (θ * dt) • ∑ j : Fin m,
        (1 / dx ^ p' j) • (Matrix.diagonal (a' j) * offDiagStencil (D' j) (d' j)) =
      1 - (θ * dt) • spatialOpMatrix D' a' p' dx := by
  rw [semiImplicitDiagMatrix_def, spatialOpMatrix_def, sub_sub, ← smul_add,
    ← Finset.sum_add_distrib]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, offDiagStencil_def, Matrix.mul_sub, mul_smul_comm, Matrix.mul_one,
    add_comm (d' j • Matrix.diagonal (a' j)), sub_add_cancel]

/-- Exact fixed-point characterization of `diffuseDomainSemiImplicitIter`: when `G` is a binary
boundary mask, `φ x ≠ 0` on all active nodes `G x x = 1`, `dt ≠ 0`, and `semiImplicitDiagMatrix`
for the combined operator family is nonsingular, `u` is a fixed point if and only if `u` satisfies
the $\theta$-semi-implicit discrete diffuse-domain PDE on all active nodes `G x x = 1` together
with homogeneous Dirichlet boundary condition `(1 - G) *ᵥ u = 0`. -/
theorem diffuseDomainSemiImplicitIter_fixedPt_iff {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ}
    {gradCenter : Fin dim → ℝ} {φ : ι → ℝ} {gradPhi : Fin dim → ι → ℝ} {bFlux : ι → ℝ}
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (hφ : ∀ x : ι, G x x = 1 → φ x ≠ 0) {dx dt θ : ℝ}
    (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ))
    (u_t u : ι → ℝ) :
    diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u = u ↔
      (∀ x : ι, G x x = 1 →
        φ x * ((u x - u_t x) / dt) =
          θ * (φ x * spatialOp D a p dx u x +
            ∑ k : Fin dim, gradPhi k x * ((1 / dx) • (gradD k *ᵥ u)) x) +
          (1 - θ) * (φ x * spatialOp D a p dx u_t x +
            ∑ k : Fin dim, gradPhi k x * ((1 / dx) • (gradD k *ᵥ u_t)) x) +
          bFlux x * Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2)) ∧
      (1 - G) *ᵥ u = 0 := by
  set D' := diffuseDomainOps D gradD; set a' := diffuseDomainCoeffs a φ gradPhi
  set d' := diffuseDomainCenters d gradCenter; set p' := diffuseDomainOrders p
  set M' := semiImplicitDiagMatrix a' d' p' dx dt θ
  set s := diffuseDomainFluxSource φ gradPhi bFlux
  have hdet : IsUnit M'.det := M'.isUnit_iff_isUnit_det.mp hM
  have hM'G : M' * G = G * M' := by
    obtain ⟨g, _, rfl⟩ := isBinaryMask_iff.mp hG
    rw [show M' = Matrix.diagonal (semiImplicitDiagEntry a' d' p' dx dt θ) from
      semiImplicitDiagMatrix_eq_diagonal a' d' p' dx dt θ,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext x; exact mul_comm _ _
  set q := (∑ j : Fin (N + dim), semiImplicitLambda a' d' p' dx dt θ j * offDiagStencil (D' j)
      (d' j)) *ᵥ u + diffuseDomainTildeC D a d p gradD gradCenter φ gradPhi bFlux dx dt θ u_t
  have hM'q : M' *ᵥ q = ((θ * dt) • ∑ j : Fin (N + dim),
      (1 / dx ^ p' j) • (Matrix.diagonal (a' j) * offDiagStencil (D' j) (d' j))) *ᵥ u +
      semiImplicitRhsSource D' a' p' dx dt θ u_t + dt • s := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Finset.mul_sum, diffuseDomainTildeC_def,
      Matrix.mulVec_add, semiImplicitTildeC_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M' hdet, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' hdet, Matrix.one_mulVec, ← add_assoc]
    congr 2; rw [Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [semiImplicitLambda_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M' hdet, Matrix.one_mul, smul_mul_assoc, smul_smul]; congr 1; ring
  have hproj : ∀ w : ι → ℝ, w = u ↔ G *ᵥ w = G *ᵥ u ∧ (1 - G) *ᵥ w = (1 - G) *ᵥ u := fun w ↦
    ⟨fun hw ↦ ⟨hw ▸ rfl, hw ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ by
      have hsum : ∀ v : ι → ℝ, G *ᵥ v + (1 - G) *ᵥ v = v := fun v ↦ by
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      rw [← hsum w, h1, h2, hsum u]⟩
  have hbnd : (1 - G) *ᵥ (G *ᵥ q) = 0 := by
    rw [Matrix.mulVec_mulVec, hG.one_sub_mul_self, Matrix.zero_mulVec]
  rw [diffuseDomainSemiImplicitIter_def, hproj, hbnd, eq_comm (a := (0 : ι → ℝ)),
    Matrix.mulVec_mulVec, hG.mul_self]; refine and_congr_left fun _ ↦ ?_
  have hGM_iff : G *ᵥ q = G *ᵥ u ↔ G *ᵥ (M' *ᵥ u) = G *ᵥ (M' *ᵥ q) :=
    ⟨fun hGq ↦ by have h := congr_arg (M' *ᵥ ·) hGq.symm; rwa [Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hM'G, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h,
     fun hGM ↦ by
      have hcomm : M' *ᵥ (G *ᵥ q) = M' *ᵥ (G *ᵥ u) := by rwa [Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hM'G, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eq_comm]
      have hinv := congr_arg (M'⁻¹ *ᵥ ·) hcomm; rwa [Matrix.mulVec_mulVec (G *ᵥ q) M'⁻¹ M',
        Matrix.mulVec_mulVec (G *ᵥ u) M'⁻¹ M', Matrix.nonsing_inv_mul M' hdet, Matrix.one_mulVec,
        Matrix.one_mulVec] at hinv⟩
  rw [hGM_iff, hM'q]; obtain ⟨g, hg, rfl⟩ := isBinaryMask_iff.mp hG
  simp_rw [funext_iff, Matrix.mulVec_diagonal]; refine forall_congr' fun x ↦ ?_
  rcases isBinaryMaskVec_iff.mp hg x with hgx0 | hgx1
  · simp [hgx0]
  · have hφx : φ x ≠ 0 := hφ x (by simp [hgx1])
    simp only [Matrix.diagonal_apply_eq, hgx1, one_mul, forall_true_left]
    have hsplit : (M' *ᵥ u) x - (((θ * dt) • ∑ j : Fin (N + dim),
        (1 / dx ^ p' j) • (Matrix.diagonal (a' j) * offDiagStencil (D' j) (d' j))) *ᵥ u) x =
        u x - θ * dt * spatialOp D' a' p' dx u x := by
      have h := congr_fun
        (congr_arg (· *ᵥ u) (diagMatrix_sub_offDiag_sum_aux D' a' d' p' dx dt θ)) x
      simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, ← spatialOp_apply] using h
    have hrhs : semiImplicitRhsSource D' a' p' dx dt θ u_t x = u_t x + (1 - θ) * dt *
        spatialOp D' a' p' dx u_t x := by simp [semiImplicitRhsSource_def, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, ← spatialOp_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrhs]
    have hstep_iff : (M' *ᵥ u) x = (((θ * dt) • ∑ j : Fin (N + dim),
          (1 / dx ^ p' j) • (Matrix.diagonal (a' j) * offDiagStencil (D' j) (d' j))) *ᵥ u) x +
          (u_t x + (1 - θ) * dt * spatialOp D' a' p' dx u_t x) + dt * s x ↔ (u x - u_t x) / dt =
          θ * spatialOp D' a' p' dx u x + (1 - θ) * spatialOp D' a' p' dx u_t x + s x :=
      ⟨fun h ↦ by
        rw [show u x - u_t x = dt * (θ * spatialOp D' a' p' dx u x + (1 - θ) * spatialOp D' a' p'
          dx u_t x + s x) by linarith [hsplit, h], mul_div_cancel_left₀ _ hdt],
       fun h ↦ by have hmul := congr_arg (dt * ·) h; rw [mul_div_cancel₀ _ hdt] at hmul; linarith⟩
    rw [hstep_iff, ← mul_right_inj' hφx, mul_add, mul_add, mul_left_comm (φ x) θ,
      mul_left_comm (φ x) (1 - θ), mul_spatialOp_diffuseDomain D a p gradD φ gradPhi dx u hφx,
      mul_spatialOp_diffuseDomain D a p gradD φ gradPhi dx u_t hφx, show φ x * s x = bFlux x *
        Real.sqrt (∑ k : Fin dim, gradPhi k x ^ 2) from mul_div_cancel₀ _ hφx]
    simp only [Pi.smul_apply, smul_eq_mul]

/-- General trainable neural iterator for the discretized diffuse-domain PDE parameterized by
correction maps `H : Fin (N + dim) → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def diffuseDomainNeuralMapIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) : ι → ℝ :=
  let ψu := diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u
  ψu + G *ᵥ ∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j *ᵥ H j (ψu - u)
theorem diffuseDomainNeuralMapIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) :
    diffuseDomainNeuralMapIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H u =
      diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u +
        G *ᵥ ∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j *ᵥ
          H j (diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
            u_t u - u) := rfl

/-- Constant shift vector of the linear diffuse-domain neural iterator. -/
noncomputable def diffuseDomainNeuralIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) : ι → ℝ :=
  let k := diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
  k + (G * ∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j * H j) *ᵥ k
theorem diffuseDomainNeuralIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) :
    diffuseDomainNeuralIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H =
      diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t +
        (G * ∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j * H j) *ᵥ
          diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t := rfl

/-- Linear semi-implicit neural iterator for the discretized diffuse-domain PDE obtained by
specializing `diffuseDomainNeuralMapIter` to matrix operators `fun j w ↦ H j *ᵥ w`. -/
noncomputable def diffuseDomainNeuralIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  diffuseDomainNeuralMapIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
    (fun j w ↦ H j *ᵥ w) u
theorem diffuseDomainNeuralIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : ι → ℝ) :
    diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H u =
      diffuseDomainNeuralMapIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
        (fun j w ↦ H j *ᵥ w) u := rfl

/-- The linear diffuse-domain neural iterator is an `affineIter` whose linear iteration matrix is
identical to `neuralIterMatrix` for the combined `Fin (N + dim)` operator family. -/
theorem diffuseDomainNeuralIter_eq_affineIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : ι → ℝ) :
    diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H u =
      affineIter (neuralIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ H)
        (diffuseDomainNeuralIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H)
        u := by
  set L := semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ
  set k := diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
  rw [diffuseDomainNeuralIter_def, diffuseDomainNeuralMapIter_def,
    diffuseDomainSemiImplicitIter_eq_affineIter, affineIter_apply, affineIter_apply,
    neuralIterMatrix_def, diffuseDomainNeuralIterConst_def]
  have hw : L *ᵥ u + k - u = (L - 1) *ᵥ u + k := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hsumVec : ∀ (m : ℕ) (M : Fin m → Matrix ι ι ℝ) (v : ι → ℝ),
      (∑ j : Fin m, M j) *ᵥ v = ∑ j : Fin m, M j *ᵥ v := fun m M v ↦ by
    ext x; simp only [sum_mulVec_apply, Finset.sum_apply]
  have hsum : (∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j *ᵥ
        (H j *ᵥ (L *ᵥ u + k - u))) =
      (∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j * H j *
        (L - 1)) *ᵥ u + (∑ j : Fin (N + dim), semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j * H j) *ᵥ k := by
    rw [hw, hsumVec, hsumVec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec]; abel
@[simp, grind =] theorem diffuseDomainNeuralIter_zero_flux (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : ι → ℝ) :
    diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi 0 G dx dt θ u_t H u =
      neuralIter (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ u_t 0 H u := by
  rw [diffuseDomainNeuralIter_def, diffuseDomainNeuralMapIter_def,
    diffuseDomainSemiImplicitIter_zero_flux, neuralIter_def, neuralMapIter_def]
@[simp, grind =] theorem diffuseDomainNeuralIter_zero (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t u : ι → ℝ) :
    diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t 0 u =
      diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t u := by
  rw [diffuseDomainNeuralIter_eq_affineIter, neuralIterMatrix_zero,
    diffuseDomainSemiImplicitIter_eq_affineIter]; simp [diffuseDomainNeuralIterConst_def]

/-- Small-time-step validity transfer for the diffuse-domain semi-implicit solver: for any binary
boundary mask `G`, spatial step `0 < dx`, and implicitness parameter `θ ∈ Set.Ioc 0 1`, there
exists `dt₀ > 0` such that for all `dt ∈ Set.Ioo 0 dt₀`, the combined diagonal preconditioner is
nonsingular, the iteration matrix has Euclidean operator norm `< 1`, and
`diffuseDomainSemiImplicitIter` is a valid fixed-point iterator. -/
theorem exists_dt_pos_forall_lt_diffuseDomain_valid (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (u_t : ι → ℝ) {dx θ : ℝ} (hdx : 0 < dx)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let D' := diffuseDomainOps D gradD; let a' := diffuseDomainCoeffs a φ gradPhi
    let d' := diffuseDomainCenters d gradCenter; let p' := diffuseDomainOrders p
    ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo (0 : ℝ) dt₀,
      IsUnit (semiImplicitDiagMatrix a' d' p' dx dt θ) ∧
        (∀ j : Fin (N + dim), ‖semiImplicitLambda a' d' p' dx dt θ j‖ *
          (∑ l : Fin (N + dim), ‖offDiagStencil (D' l) (d' l)‖) < 1) ∧
        ‖semiImplicitIterMatrix D' a' d' p' G dx dt θ‖ < 1 ∧
        IsValidIterator (diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G
          dx dt θ u_t) ((1 - semiImplicitIterMatrix D' a' d' p' G dx dt θ)⁻¹ *ᵥ
            diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) ∧
        HasValidFixedPoint (diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux
          G dx dt θ u_t) := by
  intro D' a' d' p'; obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_semiImplicitIter_valid D' a' d' p' hG u_t 0 hdx hθ
  refine ⟨dt₀, hdt₀_pos, fun dt hdt ↦ ?_⟩; obtain ⟨hUnit, hLam, hNorm, _⟩ := hdt₀ dt hdt
  have hValid : IsValidIterator (diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi
      bFlux G dx dt θ u_t) ((1 - semiImplicitIterMatrix D' a' d' p' G dx dt θ)⁻¹ *ᵥ
        diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) := by
    rw [funext (diffuseDomainSemiImplicitIter_eq_affineIter D a d p gradD gradCenter φ gradPhi bFlux
      G dx dt θ u_t)]
    exact isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hNorm) _
  exact ⟨hUnit, hLam, hNorm, hValid, ⟨_, hValid⟩⟩

/-- Fixed-point preservation for the general diffuse-domain neural iterator: if every correction map
`H j` maps `0` to `0`, then any fixed point `uStar` of `diffuseDomainSemiImplicitIter` is also a
fixed point of `diffuseDomainNeuralMapIter`. -/
theorem diffuseDomainNeuralMapIter_fixedPt {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ}
    {φ : ι → ℝ} {gradPhi : Fin dim → ι → ℝ} {bFlux : ι → ℝ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t uStar : ι → ℝ} {H : Fin (N + dim) → (ι → ℝ) → (ι → ℝ)}
    (hH : ∀ j : Fin (N + dim), H j 0 = 0) (hfix : diffuseDomainSemiImplicitIter D a d p gradD
      gradCenter φ gradPhi bFlux G dx dt θ u_t uStar = uStar) :
    diffuseDomainNeuralMapIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H uStar =
      uStar := by
  rw [diffuseDomainNeuralMapIter_def, hfix, sub_self,
    Finset.sum_eq_zero fun j _ ↦ by rw [hH j, Matrix.mulVec_zero], Matrix.mulVec_zero, add_zero]

/-- Fixed-point preservation for the linear diffuse-domain neural iterator: for any matrix family
`H : Fin (N + dim) → Matrix ι ι ℝ`, every fixed point of `diffuseDomainSemiImplicitIter` is also a
fixed point of `diffuseDomainNeuralIter`. -/
theorem diffuseDomainNeuralIter_fixedPt {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ}
    {φ : ι → ℝ} {gradPhi : Fin dim → ι → ℝ} {bFlux : ι → ℝ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t uStar : ι → ℝ} (H : Fin (N + dim) → Matrix ι ι ℝ) (hfix : diffuseDomainSemiImplicitIter
      D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t uStar = uStar) :
    diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H uStar =
      uStar := diffuseDomainNeuralMapIter_fixedPt (fun j ↦ Matrix.mulVec_zero (H j)) hfix

/-- Around any fixed point `uStar` of `diffuseDomainSemiImplicitIter`, `diffuseDomainNeuralIter` is
a valid iterator with limit `uStar` if and only if the combined `neuralIterMatrix` has spectral
radius `< 1`. -/
theorem isValidIterator_diffuseDomainNeuralIter_iff_perronRoot_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ}
    {gradCenter : Fin dim → ℝ} {φ : ι → ℝ} {gradPhi : Fin dim → ι → ℝ} {bFlux : ι → ℝ}
    {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {u_t uStar : ι → ℝ} (H : Fin (N + dim) → Matrix ι ι ℝ)
    (hfix : diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
      uStar = uStar) :
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) uStar ↔ (neuralIterMatrix (diffuseDomainOps D gradD)
          (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter)
          (diffuseDomainOrders p) G dx dt θ H).perronRoot < 1 := by
  have hfn := funext (diffuseDomainNeuralIter_eq_affineIter D a d p gradD gradCenter φ gradPhi
    bFlux G dx dt θ u_t H)
  have hfix' : affineIter (neuralIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ
      gradPhi) (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ H)
      (diffuseDomainNeuralIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H)
      uStar = uStar := by rw [← hfn]; exact diffuseDomainNeuralIter_fixedPt H hfix
  rw [hfn, isValidIterator_affineIter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfix', h⟩⟩

/-- Euclidean state-space realization of `diffuseDomainNeuralIter` on `EuclideanSpace ℝ ι`. -/
noncomputable def diffuseDomainNeuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := WithLp.toLp 2
  (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H u.ofLp)
theorem diffuseDomainNeuralIterEuclidean_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ) (gradCenter : Fin dim → ℝ)
    (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    diffuseDomainNeuralIterEuclidean D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H u =
      WithLp.toLp 2 (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H u.ofLp) := rfl

/-- The Fréchet derivative operator norm of `diffuseDomainNeuralIterEuclidean` at every state `u`
equals the Euclidean `L²` operator norm of the combined `neuralIterMatrix`. -/
@[simp] theorem norm_fderiv_diffuseDomainNeuralIterEuclidean (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t : ι → ℝ) (H : Fin (N + dim) → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (diffuseDomainNeuralIterEuclidean D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) u‖ = ‖neuralIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ H‖ := by
  set L' := neuralIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ H
  set k' := diffuseDomainNeuralIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H
  have hfn : diffuseDomainNeuralIterEuclidean D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
      u_t H = fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L' v + WithLp.toLp 2 k' := by
    ext v : 1; rw [diffuseDomainNeuralIterEuclidean_def, diffuseDomainNeuralIter_eq_affineIter,
      affineIter_apply, WithLp.toLp_add, ← Matrix.toEuclideanCLM_toLp L' v.ofLp, WithLp.toLp_ofLp]
  rw [hfn, ((Matrix.toEuclideanCLM (𝕜 := ℝ) L').hasFDerivAt.add_const (WithLp.toLp 2 k')).fderiv,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- Convexity of the Jacobian spectral norm of `diffuseDomainNeuralIterEuclidean` on `Set.univ` and
convexity and openness of the contractive parameter region `{H | ‖DΦ_H(u)‖ < 1}`. -/
theorem convex_and_isOpen_diffuseDomain_norm_lt_one (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (fun H : Fin (N + dim) → Matrix ι ι ℝ ↦ ‖fderiv ℝ
        (diffuseDomainNeuralIterEuclidean D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
          u_t H) u‖) ∧
      Convex ℝ {H : Fin (N + dim) → Matrix ι ι ℝ | ‖fderiv ℝ (diffuseDomainNeuralIterEuclidean
        D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H) u‖ < 1} ∧
      IsOpen {H : Fin (N + dim) → Matrix ι ι ℝ | ‖fderiv ℝ (diffuseDomainNeuralIterEuclidean
        D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H) u‖ < 1} := by
  simp_rw [norm_fderiv_diffuseDomainNeuralIterEuclidean]
  exact convex_and_isOpen_neuralIterMatrix_norm_lt_one (diffuseDomainOps D gradD)
    (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p)
    G dx dt θ

private lemma isValidIterator_diffuseDomainNeuralIter_of_l2_opNorm_lt_one_aux
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ} {φ : ι → ℝ}
    {gradPhi : Fin dim → ι → ℝ} {bFlux : ι → ℝ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {H : Fin (N + dim) → Matrix ι ι ℝ}
    (hL : ‖semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ‖ < 1)
    (hL' : ‖neuralIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ H‖ < 1) (u_t : ι → ℝ) :
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) ((1 - semiImplicitIterMatrix (diffuseDomainOps D gradD)
          (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter)
          (diffuseDomainOrders p) G dx dt θ)⁻¹ *ᵥ
        diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) := by
  set L := semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ
  set k := diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm L).trans_lt hL) k
  have hfix : diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
      ((1 - L)⁻¹ *ᵥ k) = (1 - L)⁻¹ *ᵥ k := by
    rw [diffuseDomainSemiImplicitIter_eq_affineIter]; exact (isValidIterator_iff.mp hPsi).1
  exact (isValidIterator_diffuseDomainNeuralIter_iff_perronRoot_lt_one H hfix).mpr
    ((perronRoot_le_l2_opNorm _).trans_lt hL')

/-- Contraction-budget validity transfer for `diffuseDomainNeuralIter`: if `G` is a binary boundary
mask and the combined contraction budget is strictly below `1`, then `diffuseDomainNeuralIter` is a
valid iterator converging to the unique diffuse-domain semi-implicit fixed point. -/
theorem isValidIterator_diffuseDomainNeuralIter_of_norm_budget {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ}
    {gradCenter : Fin dim → ℝ} {φ : ι → ℝ} {gradPhi : Fin dim → ι → ℝ} (bFlux : ι → ℝ)
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {dx dt θ : ℝ} {H : Fin (N + dim) → Matrix ι ι ℝ}
    (hBudget : ∑ j : Fin (N + dim), ‖semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j‖ *
      (‖offDiagStencil (diffuseDomainOps D gradD j) (diffuseDomainCenters d gradCenter j) - H j‖ +
        ‖H j‖ * ‖semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
          (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ‖) < 1)
    (u_t : ι → ℝ) :
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) ((1 - semiImplicitIterMatrix (diffuseDomainOps D gradD)
          (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter)
          (diffuseDomainOrders p) G dx dt θ)⁻¹ *ᵥ
        diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) := by
  set L := semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
    (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ
  have hL_lt : ‖L‖ < 1 := by
    by_contra hnot; have h1le : 1 ≤ ‖L‖ := not_lt.mp hnot
    have hsum_le : ∑ j : Fin (N + dim), ‖semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j‖ *
        ‖offDiagStencil (diffuseDomainOps D gradD j) (diffuseDomainCenters d gradCenter j)‖ < 1 :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
        linarith [norm_le_norm_sub_add (offDiagStencil (diffuseDomainOps D gradD j)
          (diffuseDomainCenters d gradCenter j)) (H j),
          mul_le_mul_of_nonneg_left h1le (norm_nonneg (H j))]) (norm_nonneg _)) hBudget
    linarith [l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one hG hsum_le]
  exact isValidIterator_diffuseDomainNeuralIter_of_l2_opNorm_lt_one_aux hL_lt
    (l2_opNorm_neuralIterMatrix_lt_one_of_norm_budget hG hBudget) u_t

/-- Reciprocal $H$-adjusted step-size validity transfer for `diffuseDomainNeuralIter`. -/
theorem isValidIterator_diffuseDomainNeuralIter_of_lambda_lt_inv_adjusted
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ} {φ : ι → ℝ}
    {gradPhi : Fin dim → ι → ℝ} (bFlux : ι → ℝ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin (N + dim) → Matrix ι ι ℝ}
    (hPos : 0 < neuralAdjustedStencilSum (diffuseDomainOps D gradD)
      (diffuseDomainCenters d gradCenter) H)
    (hLam : ∀ j : Fin (N + dim), ‖semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j‖ <
      1 / neuralAdjustedStencilSum (diffuseDomainOps D gradD)
        (diffuseDomainCenters d gradCenter) H) (u_t : ι → ℝ) :
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) ((1 - semiImplicitIterMatrix (diffuseDomainOps D gradD)
          (diffuseDomainCoeffs a φ gradPhi) (diffuseDomainCenters d gradCenter)
          (diffuseDomainOrders p) G dx dt θ)⁻¹ *ᵥ
        diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t) := by
  obtain ⟨hL_lt, hL'_lt⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG
    fun j ↦ (lt_div_iff₀ hPos).mp (hLam j)
  exact isValidIterator_diffuseDomainNeuralIter_of_l2_opNorm_lt_one_aux hL_lt hL'_lt u_t

/-- Unconditional generalization of `diffuseDomainNeuralIter` across both initial state `u_t` and
inhomogeneous Neumann boundary flux `bFlux` at fixed PDE, phase-field, and step-size parameters. -/
theorem isValidIterator_diffuseDomainNeuralIter_generalize_state_flux
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ} {φ : ι → ℝ}
    {gradPhi : Fin dim → ι → ℝ} {bFlux bFlux' : ι → ℝ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t u_t' uStar uStar' : ι → ℝ} {H : Fin (N + dim) → Matrix ι ι ℝ}
    (hValid' : IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux' G
      dx dt θ u_t' H) uStar') (hfix : diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ
        gradPhi bFlux G dx dt θ u_t uStar = uStar) :
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
      u_t H) uStar := by
  have hfn' := funext (diffuseDomainNeuralIter_eq_affineIter D a d p gradD gradCenter φ gradPhi
    bFlux' G dx dt θ u_t' H)
  rw [hfn', isValidIterator_affineIter_iff] at hValid'
  exact (isValidIterator_diffuseDomainNeuralIter_iff_perronRoot_lt_one H hfix).mpr hValid'.2

/-- Full parameter generalization of `diffuseDomainNeuralIter` across PDE coefficients `a`,
phase-field data `(φ, gradPhi)`, initial state `u_t`, Neumann flux `bFlux`, and discretization
parameters `(dx, dt, θ)` under the $H$-adjusted step-size bound, converging to the unique solution
of the discrete diffuse-domain PDE on active nodes `G x x = 1` with homogeneous outer Dirichlet
boundary `(1 - G) *ᵥ uStar = 0`. -/
theorem isValidIterator_diffuseDomainNeuralIter_generalize_params {D : Fin N → Matrix ι ι ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {gradD : Fin dim → Matrix ι ι ℝ} {gradCenter : Fin dim → ℝ}
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {H : Fin (N + dim) → Matrix ι ι ℝ}
    (hPos : 0 < neuralAdjustedStencilSum (diffuseDomainOps D gradD)
      (diffuseDomainCenters d gradCenter) H)
    (a : Fin N → ι → ℝ) {φ : ι → ℝ} (hφ : ∀ x : ι, G x x = 1 → φ x ≠ 0)
    (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ))
    (hLam : ∀ j : Fin (N + dim), ‖semiImplicitLambda (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) dx dt θ j‖ <
      1 / neuralAdjustedStencilSum (diffuseDomainOps D gradD)
        (diffuseDomainCenters d gradCenter) H) (u_t : ι → ℝ) :
    let L := semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
      (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) G dx dt θ
    let k := diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
    let uStar := (1 - L)⁻¹ *ᵥ k
    IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ
        u_t H) uStar ∧ (∀ x : ι, G x x = 1 → φ x * ((uStar x - u_t x) / dt) =
          θ * (φ x * spatialOp D a p dx uStar x +
            ∑ m : Fin dim, gradPhi m x * ((1 / dx) • (gradD m *ᵥ uStar)) x) +
          (1 - θ) * (φ x * spatialOp D a p dx u_t x +
            ∑ m : Fin dim, gradPhi m x * ((1 / dx) • (gradD m *ᵥ u_t)) x) +
          bFlux x * Real.sqrt (∑ m : Fin dim, gradPhi m x ^ 2)) ∧ (1 - G) *ᵥ uStar = 0 := by
  intro L k uStar; obtain ⟨hL_lt, _⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG
    fun j ↦ (lt_div_iff₀ hPos).mp (hLam j)
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm L).trans_lt hL_lt) k
  have hfix : diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t
      uStar = uStar := by
    rw [diffuseDomainSemiImplicitIter_eq_affineIter]; exact (isValidIterator_iff.mp hPsi).1
  have hPDE := (diffuseDomainSemiImplicitIter_fixedPt_iff hG hφ hdt hM u_t uStar).mp hfix
  exact ⟨isValidIterator_diffuseDomainNeuralIter_of_lambda_lt_inv_adjusted bFlux hG hPos hLam u_t,
    hPDE.1, hPDE.2⟩

/-- Existence of a positive valid time-step interval `Set.Ioo 0 dt₀` for `diffuseDomainNeuralIter`
under arbitrary learned linear operators `H : Fin (N + dim) → Matrix ι ι ℝ`. -/
theorem exists_dt_pos_forall_lt_diffuseDomainNeuralIter_valid (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (gradD : Fin dim → Matrix ι ι ℝ)
    (gradCenter : Fin dim → ℝ) (φ : ι → ℝ) (gradPhi : Fin dim → ι → ℝ) (bFlux : ι → ℝ)
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (H : Fin (N + dim) → Matrix ι ι ℝ) (u_t : ι → ℝ)
    {dx θ : ℝ} (hdx : 0 < dx) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let D' := diffuseDomainOps D gradD; let a' := diffuseDomainCoeffs a φ gradPhi
    let d' := diffuseDomainCenters d gradCenter; let p' := diffuseDomainOrders p
    ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo (0 : ℝ) dt₀, IsUnit (semiImplicitDiagMatrix a' d' p' dx dt θ) ∧
      ‖neuralIterMatrix D' a' d' p' G dx dt θ H‖ < 1 ∧ IsValidIterator (diffuseDomainNeuralIter D a
        d p gradD gradCenter φ gradPhi bFlux G dx dt θ u_t H) ((1 - semiImplicitIterMatrix D' a' d'
          p' G dx dt θ)⁻¹ *ᵥ diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux G dx
          dt θ u_t) := by
  intro D' a' d' p'; obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_neuralIter_valid D' a' d' p' hG H u_t 0 hdx hθ
  obtain ⟨dt₁, hdt₁_pos, hdt₁⟩ :=
    exists_dt_pos_forall_lt_semiImplicitIter_valid D' a' d' p' hG u_t 0 hdx hθ
  refine ⟨min dt₀ dt₁, lt_min hdt₀_pos hdt₁_pos, fun dt ⟨hdt_pos, hdt_lt⟩ ↦ ?_⟩
  obtain ⟨hUnit, hNormH, _⟩ := hdt₀ dt ⟨hdt_pos, lt_of_lt_of_le hdt_lt (min_le_left _ _)⟩
  obtain ⟨_, _, hNormL, _⟩ := hdt₁ dt ⟨hdt_pos, lt_of_lt_of_le hdt_lt (min_le_right _ _)⟩
  exact ⟨hUnit, hNormH, isValidIterator_diffuseDomainNeuralIter_of_l2_opNorm_lt_one_aux hNormL
    hNormH u_t⟩

/-- Concrete 4-node 1D diffuse-domain Neumann witness (`G = interiorMask4`, `φ = ![0, 1, 1 / 2, 0]`
vanishing on outer Dirichlet nodes `{0, 3}` and nonzero on active interior nodes `{1, 2}`, and
inhomogeneous Neumann flux `bFlux = ![0, 0, 1, 0]`) verifying joint satisfiability of the
diffuse-domain semi-implicit and neural solver hypotheses and exact recovery of the discrete
diffuse-domain PDE on active nodes. -/
theorem diffuseDomain_fin4_neumann_witness (u_t : Fin 4 → ℝ) :
    let D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ diffusionToeplitz4
    let a : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ -2
    let p : Fin 1 → ℕ := fun _ ↦ 2
    let gradD : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ Matrix.of fun i j : Fin 4 ↦
      if (i : ℕ) + 1 = (j : ℕ) then 1 / 2 else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 2) else 0
    let gradCenter : Fin 1 → ℝ := fun _ ↦ 0
    let φ : Fin 4 → ℝ := ![0, 1, 1 / 2, 0]
    let gradPhi : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![0, -1 / 2, -1 / 2, 0]
    let bFlux : Fin 4 → ℝ := ![0, 0, 1, 0]
    φ 0 = 0 ∧ φ 3 = 0 ∧ (∀ x : Fin 4, interiorMask4 x x = 1 → φ x ≠ 0) ∧ ∃ dt > 0,
      let L := semiImplicitIterMatrix (diffuseDomainOps D gradD) (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) interiorMask4 1 dt 1
      let k := diffuseDomainIterConst D a d p gradD gradCenter φ gradPhi bFlux interiorMask4
        1 dt 1 u_t
      let uStar := (1 - L)⁻¹ *ᵥ k
      IsUnit (semiImplicitDiagMatrix (diffuseDomainCoeffs a φ gradPhi)
        (diffuseDomainCenters d gradCenter) (diffuseDomainOrders p) 1 dt 1) ∧
        IsValidIterator (diffuseDomainSemiImplicitIter D a d p gradD gradCenter φ gradPhi bFlux
          interiorMask4 1 dt 1 u_t) uStar ∧
        IsValidIterator (diffuseDomainNeuralIter D a d p gradD gradCenter φ gradPhi bFlux
          interiorMask4 1 dt 1 u_t 0) uStar ∧
        (∀ x : Fin 4, interiorMask4 x x = 1 → φ x * ((uStar x - u_t x) / dt) =
          1 * (φ x * spatialOp D a p 1 uStar x +
            ∑ m : Fin 1, gradPhi m x * ((1 / 1) • (gradD m *ᵥ uStar)) x) +
          (1 - 1) * (φ x * spatialOp D a p 1 u_t x +
            ∑ m : Fin 1, gradPhi m x * ((1 / 1) • (gradD m *ᵥ u_t)) x) +
          bFlux x * Real.sqrt (∑ m : Fin 1, gradPhi m x ^ 2)) ∧
        (1 - interiorMask4) *ᵥ uStar = 0 := by
  intro D a d p gradD gradCenter φ gradPhi bFlux
  have hG : IsBinaryMask interiorMask4 := isBinaryMask_interiorMask4
  have hφ : ∀ x : Fin 4, interiorMask4 x x = 1 → φ x ≠ 0 := fun x hx ↦ by
    fin_cases x <;> simp [φ] at hx ⊢
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ := exists_dt_pos_forall_lt_diffuseDomain_valid D a d p gradD
    gradCenter φ gradPhi bFlux hG u_t zero_lt_one ⟨zero_lt_one, le_rfl⟩
  let dt := dt₀ / 2; have hdt_pos : 0 < dt := half_pos hdt₀_pos
  obtain ⟨hUnit, _, hNorm, hPsi, _⟩ := hdt₀ dt ⟨hdt_pos, half_lt_self hdt₀_pos⟩
  have hPDE := (diffuseDomainSemiImplicitIter_fixedPt_iff hG hφ hdt_pos.ne' hUnit u_t _).mp
    (isValidIterator_iff.mp hPsi).1
  have hNeural := isValidIterator_diffuseDomainNeuralIter_of_l2_opNorm_lt_one_aux (bFlux := bFlux)
    hNorm (by rwa [neuralIterMatrix_zero]) u_t
  refine ⟨rfl, rfl, hφ, dt, hdt_pos, hUnit, hPsi, hNeural, ?_, hPDE.2⟩; simpa using hPDE.1
end DiscretizedDiffuseDomain
end Papers.arxiv_2109_01467
