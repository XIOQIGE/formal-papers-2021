module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09767.DGPolynomialSpace
public import Papers.arxiv_2104_09767.ScalarFluxes

/-!
# Scalar Nonlinear Diffusion DDGIC Scheme and Properties

Formalization of the weak and modal scalar DDGIC schemes, weak-to-modal equivalence, exact
recovery of the original DDGIC numerical flux and interface correction for constant diffusion
matrices, and interior-edge symmetry from Section 2.1 of Mustafa E. Danis and Jue Yan, *A new
direct discontinuous Galerkin method with interface correction for two-dimensional compressible
Navier-Stokes equations* (`arXiv:2104.09767v1`), re-exporting `DGPolynomialSpace` and
`ScalarFluxes`.

## Main declarations

- **Scalar DDGIC scheme & equivalence**: `IsScalarDDGICOnElement`, `IsScalarDDGICModalOnElement`,
  `isScalarDDGICOnElement_iff_modal`.
- **Constant-diffusion recovery & interior-edge symmetry**: `ddgIC_recovers_origDDGIC_const`,
  `origDDGIC_interfaceCorrection_const`, `ddgIC_interior_edge_symmetry`.
- **Non-vacuity witnesses**: `witnessConstDDGIC_symm`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 193–211):
  - ``, ``: `IsScalarDDGICOnElement`,
    `IsScalarDDGICModalOnElement`, `isScalarDDGICOnElement_iff_modal`,
    `ddgIC_interior_edge_symmetry`.
  - ``, ``, line 208:
    `ddgIC_recovers_origDDGIC_const`, `origDDGIC_interfaceCorrection_const`.

## Formalization Notes

None for Section 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### 1. Scalar DDGIC Scheme Formulation and Modal Equivalence -/

section ScalarDDGICScheme

private noncomputable def scalarDDGICRHS (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
    ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
        (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
        (triangleEdgeNormal T e),
      scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
        (triangleEdgeNormal T e)⟫_ℝ * v x)) -
  (∫ x in T.closedInterior,
    ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
      scalarSpatialGrad v x⟫_ℝ) -
  (1 / 2 : ℝ) * ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
    scalarJump (u t x) (uExt t e x) *
      ⟪scalarSpatialGrad v x,
        scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
          (triangleEdgeNormal T e)⟫_ℝ)

/-- Elemental semi-discrete scalar DDGIC variational equation on triangle `T` (`Eqn_DDGIC_scalar`)
against every polynomial test function `v ∈ P_k(K)`. -/
def IsScalarDDGICOnElement (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : Prop :=
  ∀ v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
    triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t) v =
      (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * v x)) -
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v x⟫_ℝ) -
      (1 / 2 : ℝ) * ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad v x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ)

/-- Modal form of the scalar DDGIC scheme (`Eqn_sol_exp_scalar`) for `u_h|_K = ∑_i u_i(t) φ_i`
tested against every orthonormal basis function `φ_j`. -/
def IsScalarDDGICModalOnElement (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c' : Fin (polyBasisDim k) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : Prop :=
  ∀ j : Fin (polyBasisDim k),
    c' j =
      (∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * orthonormalPolyBasis T k j x)) -
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad (orthonormalPolyBasis T k j) x⟫_ℝ) -
      (1 / 2 : ℝ) * ∑ e : Fin 3, triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad (orthonormalPolyBasis T k j) x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ)

private lemma continuous_scalarSpatialGrad_poly {k : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    Continuous (scalarSpatialGrad p) := by
  have hcd := FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp
  have h0 : Continuous (fun x ↦ fderiv ℝ p x (EuclideanSpace.single 0 1)) :=
    hcd.2.clm_apply continuous_const
  have h1 : Continuous (fun x ↦ fderiv ℝ p x (EuclideanSpace.single 1 1)) :=
    hcd.2.clm_apply continuous_const
  have hvec : Continuous (fun x ↦
      ![fderiv ℝ p x (EuclideanSpace.single 0 1),
        fderiv ℝ p x (EuclideanSpace.single 1 1)]) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hvec

private lemma scalarDDGICRHS_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t 0 = 0 := by
  have hgrad0 : ∀ x, scalarSpatialGrad (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x ↦ by
    ext i; fin_cases i <;> simp [scalarSpatialGrad_zero, scalarSpatialGrad_one]
  simp [scalarDDGICRHS, hgrad0, triangleEdgeIntegral_def]

private lemma scalarDDGICRHS_add (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (hvol_cont : Continuous (fun x ↦ WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp)))
    (hflux_cont : ∀ e : Fin 3, Continuous (fun x ↦
      ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
          (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
          (triangleEdgeNormal T e),
        scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
          (triangleEdgeNormal T e)⟫_ℝ))
    (hicorr_cont : ∀ e : Fin 3, Continuous (fun x ↦
      scalarJump (u t x) (uExt t e x) •
        scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
          (triangleEdgeNormal T e)))
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv₁ : v₁ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k)
    (hv₂ : v₂ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t (fun x ↦ v₁ x + v₂ x) =
      scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t v₁ +
        scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t v₂ := by
  have h1c := PaperLib.FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hv₁
  have h2c := PaperLib.FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hv₂
  have h1d := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hv₁).1
  have h2d := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hv₂).1
  have hgrad : ∀ x, scalarSpatialGrad (fun y ↦ v₁ y + v₂ y) x =
      scalarSpatialGrad v₁ x + scalarSpatialGrad v₂ x := fun x ↦
    scalarSpatialGrad_add (h1d x) (h2d x)
  have hflux : ∀ e : Fin 3,
      triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * (v₁ x + v₂ x)) =
      triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * v₁ x) +
      triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * v₂ x) := fun e ↦ by
    have hadd := triangleEdgeIntegral_add T e ((hflux_cont e).mul h1c) ((hflux_cont e).mul h2c)
    exact (congrArg (triangleEdgeIntegral T e) (funext fun x ↦ mul_add _ _ _)).trans hadd
  have hvol :
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad (fun y ↦ v₁ y + v₂ y) x⟫_ℝ) =
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v₁ x⟫_ℝ) +
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v₂ x⟫_ℝ) := by
    have hi₁ : IntegrableOn (fun x ↦
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v₁ x⟫_ℝ) T.closedInterior volume :=
      (hvol_cont.inner (continuous_scalarSpatialGrad_poly hv₁)).continuousOn.integrableOn_compact
        (isCompact_closedInterior T)
    have hi₂ : IntegrableOn (fun x ↦
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v₂ x⟫_ℝ) T.closedInterior volume :=
      (hvol_cont.inner (continuous_scalarSpatialGrad_poly hv₂)).continuousOn.integrableOn_compact
        (isCompact_closedInterior T)
    simp_rw [hgrad, inner_add_right]
    exact integral_add hi₁ hi₂
  have hic : ∀ e : Fin 3,
      triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad (fun y ↦ v₁ y + v₂ y) x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ) =
      triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad v₁ x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ) +
      triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad v₂ x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ) := fun e ↦ by
    have hc1 : Continuous (fun x ↦ scalarJump (u t x) (uExt t e x) *
        ⟪scalarSpatialGrad v₁ x,
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ) :=
      ((continuous_scalarSpatialGrad_poly hv₁).inner (hicorr_cont e)).congr fun x ↦ by
        rw [real_inner_smul_right]
    have hc2 : Continuous (fun x ↦ scalarJump (u t x) (uExt t e x) *
        ⟪scalarSpatialGrad v₂ x,
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ) :=
      ((continuous_scalarSpatialGrad_poly hv₂).inner (hicorr_cont e)).congr fun x ↦ by
        rw [real_inner_smul_right]
    have hadd := triangleEdgeIntegral_add T e hc1 hc2
    refine (congrArg (triangleEdgeIntegral T e) (funext fun x ↦ ?_)).trans hadd
    rw [hgrad, inner_add_left, mul_add]
  simp only [scalarDDGICRHS, hflux, hic, Finset.sum_add_distrib]
  rw [hvol]
  ring

private lemma scalarDDGICRHS_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (c : ℝ) {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t (fun x ↦ c * v x) =
      c * scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t v := by
  have hd := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hv).1
  have hgrad : ∀ x, scalarSpatialGrad (fun y ↦ c * v y) x = c • scalarSpatialGrad v x := fun x ↦
    scalarSpatialGrad_smul c (hd x)
  have hflux : ∀ e : Fin 3,
      triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * (c * v x)) =
      c * triangleEdgeIntegral T e (fun x ↦
        ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
            (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
            (triangleEdgeNormal T e),
          scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
            (triangleEdgeNormal T e)⟫_ℝ * v x) := fun e ↦ by
    refine (congrArg (triangleEdgeIntegral T e) (funext fun x ↦ ?_)).trans
      (triangleEdgeIntegral_smul T e c _)
    ring
  have hvol :
      (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad (fun y ↦ c * v y) x⟫_ℝ) =
      c * (∫ x in T.closedInterior,
        ⟪WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp),
          scalarSpatialGrad v x⟫_ℝ) := by
    simp_rw [hgrad, real_inner_smul_right, integral_const_mul]
  have hic : ∀ e : Fin 3,
      triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad (fun y ↦ c * v y) x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ) =
      c * triangleEdgeIntegral T e (fun x ↦
        scalarJump (u t x) (uExt t e x) *
          ⟪scalarSpatialGrad v x,
            scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
              (triangleEdgeNormal T e)⟫_ℝ) := fun e ↦ by
    refine (congrArg (triangleEdgeIntegral T e) (funext fun x ↦ ?_)).trans
      (triangleEdgeIntegral_smul T e c _)
    rw [hgrad, real_inner_smul_left]; ring
  simp only [scalarDDGICRHS, hflux, hic, ← Finset.mul_sum]
  rw [hvol]
  ring

/-- Equivalence between testing against all `v ∈ P_k(K)` (`IsScalarDDGICOnElement`) and the
orthonormal modal ODE system (`IsScalarDDGICModalOnElement`). -/
theorem isScalarDDGICOnElement_iff_modal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ : ℝ) (hEdge : Fin 3 → ℝ)
    (c : ℝ → Fin (polyBasisDim k) → ℝ) (c' : Fin (polyBasisDim k) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (duExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2uExt : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ)
    (hexp : ∀ s, ∀ x ∈ T.closedInterior,
      u s x = ∑ i : Fin (polyBasisDim k), c s i * orthonormalPolyBasis T k i x)
    (hc : ∀ i : Fin (polyBasisDim k), HasDerivAt (fun s ↦ c s i) (c' i) t)
    (hut_cont : Continuous (fun x ↦ deriv (fun s ↦ u s x) t))
    (hvol_cont : Continuous (fun x ↦ WithLp.toLp 2 (A (u t x) *ᵥ (scalarSpatialGrad (u t) x).ofLp)))
    (hflux_cont : ∀ e : Fin 3, Continuous (fun x ↦
      ⟪ddgGradFlux β₀ β₁ (hEdge e) (u t x) (uExt t e x) (scalarSpatialGrad (u t) x)
          (duExt t e x) (scalarSpatialHess (u t) x) (d2uExt t e x)
          (triangleEdgeNormal T e),
        scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
          (triangleEdgeNormal T e)⟫_ℝ))
    (hicorr_cont : ∀ e : Fin 3, Continuous (fun x ↦
      scalarJump (u t x) (uExt t e x) •
        scalarDirectionVector (A (scalarAvg (u t x) (uExt t e x)))
          (triangleEdgeNormal T e))) :
    IsScalarDDGICOnElement T k A β₀ β₁ hEdge u uExt duExt d2uExt t ↔
      IsScalarDDGICModalOnElement T k A β₀ β₁ hEdge c' u uExt duExt d2uExt t := by
  constructor
  · intro h j
    have hj := h (orthonormalPolyBasis T k j) (orthonormalPolyBasis_mem T k j)
    rwa [integral_timeDeriv_orthonormalPolyBasis T hexp hc j] at hj
  · intro hm v hv
    let coeff : Fin (polyBasisDim k) → ℝ := fun j ↦
      triL2Inner T v (orthonormalPolyBasis T k j)
    have hv_eq : v = fun x ↦ ∑ j : Fin (polyBasisDim k),
        coeff j * orthonormalPolyBasis T k j x :=
      funext (orthonormalPolyBasis_repr T hv)
    have hsum_lhs : ∀ s : Finset (Fin (polyBasisDim k)),
        triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t)
          (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) =
          ∑ j ∈ s, coeff j * triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t)
            (orthonormalPolyBasis T k j) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [triL2Inner_def]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_cont : Continuous (fun x ↦ coeff a * orthonormalPolyBasis T k a x) :=
          continuous_const.mul
            (PaperLib.FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule
              (orthonormalPolyBasis_mem T k a))
        have hs_mem : (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) ∈
            Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
          have hsub_mem : (∑ j ∈ s, coeff j • orthonormalPolyBasis T k j) ∈
              Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
            Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ (coeff j) (orthonormalPolyBasis_mem T k j)
          have hfun_eq : (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) =
              ∑ j ∈ s, coeff j • orthonormalPolyBasis T k j := by
            ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rwa [hfun_eq]
        have hs_cont : Continuous (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) :=
          PaperLib.FiniteElement.TaylorHood.continuous_of_mem_polyFunSubmodule hs_mem
        rw [triL2Inner_comm, triL2Inner_add_left T ha_cont hs_cont hut_cont,
          triL2Inner_smul_left, triL2Inner_comm,
          triL2Inner_comm T (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x), ih]
    have hsum_rhs : ∀ s : Finset (Fin (polyBasisDim k)),
        scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t
          (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) =
          ∑ j ∈ s, coeff j *
            scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t (orthonormalPolyBasis T k j) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact scalarDDGICRHS_zero T A β₀ β₁ hEdge u uExt duExt d2uExt t
      | @insert a s ha ih =>
        have ha_mem : (fun x ↦ coeff a * orthonormalPolyBasis T k a x) ∈
            Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
          Submodule.smul_mem _ (coeff a) (orthonormalPolyBasis_mem T k a)
        have hs_mem : (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) ∈
            Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k := by
          have hsub_mem : (∑ j ∈ s, coeff j • orthonormalPolyBasis T k j) ∈
              Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k :=
            Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ (coeff j) (orthonormalPolyBasis_mem T k j)
          have hfun_eq : (fun x ↦ ∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) =
              ∑ j ∈ s, coeff j • orthonormalPolyBasis T k j := by
            ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rwa [hfun_eq]
        have hrew : (fun x ↦ ∑ j ∈ insert a s, coeff j * orthonormalPolyBasis T k j x) =
            fun x ↦ (coeff a * orthonormalPolyBasis T k a x) +
              (∑ j ∈ s, coeff j * orthonormalPolyBasis T k j x) :=
          funext fun x ↦ Finset.sum_insert ha
        rw [hrew, scalarDDGICRHS_add T A β₀ β₁ hEdge u uExt duExt d2uExt t hvol_cont hflux_cont
            hicorr_cont ha_mem hs_mem,
          scalarDDGICRHS_smul T A β₀ β₁ hEdge u uExt duExt d2uExt t (coeff a)
            (orthonormalPolyBasis_mem T k a), ih, Finset.sum_insert ha]
    calc triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t) v
      _ = triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t)
            (fun x ↦ ∑ j : Fin (polyBasisDim k), coeff j * orthonormalPolyBasis T k j x) := by
          nth_rw 1 [hv_eq]
      _ = ∑ j : Fin (polyBasisDim k), coeff j *
            triL2Inner T (fun x ↦ deriv (fun s ↦ u s x) t) (orthonormalPolyBasis T k j) :=
          hsum_lhs Finset.univ
      _ = ∑ j : Fin (polyBasisDim k), coeff j * c' j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_timeDeriv_orthonormalPolyBasis T hexp hc j]
      _ = ∑ j : Fin (polyBasisDim k), coeff j *
            scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t (orthonormalPolyBasis T k j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hm j, scalarDDGICRHS]
      _ = scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t
            (fun x ↦ ∑ j : Fin (polyBasisDim k), coeff j * orthonormalPolyBasis T k j x) :=
          (hsum_rhs Finset.univ).symm
      _ = scalarDDGICRHS T A β₀ β₁ hEdge u uExt duExt d2uExt t v := by rw [← hv_eq]

/-- For a constant diffusion matrix `A(u) = A₀`, the new DDGIC numerical flux
`ddgGradFlux · ξ(A₀, n)` recovers the original DDG numerical flux `origDDGFlux`
(`Eqn_orig_ddg_flux`) with antiderivative `B(u) = u • A₀`. -/
theorem ddgIC_recovers_origDDGIC_const (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (β₀ β₁ h_e uMinus uPlus : ℝ) (duMinus duPlus : EuclideanSpace ℝ (Fin 2))
    (d2uMinus d2uPlus : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ⟪ddgGradFlux β₀ β₁ h_e uMinus uPlus duMinus duPlus d2uMinus d2uPlus n,
        scalarDirectionVector A₀ n⟫_ℝ =
      ⟪origDDGFlux β₀ β₁ h_e (uMinus • A₀) (uPlus • A₀)
          (fun i j k ↦ A₀ i j * duMinus k) (fun i j k ↦ A₀ i j * duPlus k)
          (fun i j k l ↦ A₀ i j * d2uMinus k l) (fun i j k l ↦ A₀ i j * d2uPlus k l) n,
        n⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, ddgGradFlux_apply, scalarDirectionVector_apply,
    origDDGFlux_def, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, scalarJump_def, scalarAvg_def]
  ring

/-- For a constant diffusion matrix `A(u) = A₀`, the new scalar DDGIC interface correction
`(1 / 2) ⟦u⟧ (∇v · ξ(A₀, n))` recovers the original DDGIC interface correction
`(1 / 2) ∑_{i,j} ⟦b_{ij}(u)⟧ v_{x_j} n_i` with `B(u) = u • A₀` (line 208). -/
theorem origDDGIC_interfaceCorrection_const (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (uMinus uPlus : ℝ) (gradV n : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * scalarJump uMinus uPlus * ⟪gradV, scalarDirectionVector A₀ n⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ((uPlus • A₀) i j - (uMinus • A₀) i j) * gradV j * n i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, scalarJump_def, scalarDirectionVector_apply,
    Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Interior-edge symmetry of the scalar DDGIC interface terms across a shared edge between
neighboring elements `T₁` (edge `e₁`) and `T₂` (edge `e₂`) with reversed outward normal
`n₂ = -n₁`: summing the two interface correction terms cancels the factor `1/2` into
`- ∫_{e₁} [[u]]₁ {{∇v}} · ξ({{u}}, n₁) ds` and summing the two numerical flux terms yields
`- ∫_{e₁} (∇̂u · ξ({{u}}, n₁)) [[v]]₁ ds`. -/
theorem ddgIC_interior_edge_symmetry
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {e₁ e₂ : Fin 3}
    (hs : edgeStart T₁ e₁ = edgeEnd T₂ e₂) (he : edgeEnd T₁ e₁ = edgeStart T₂ e₂)
    (hn : triangleEdgeNormal T₂ e₂ = -triangleEdgeNormal T₁ e₁)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ h_e : ℝ)
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (du₁ du₂ dv₁ dv₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2u₁ d2u₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (hf₁ : Continuous (fun x ↦
      ⟪ddgGradFlux β₀ β₁ h_e (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
          (triangleEdgeNormal T₁ e₁),
        scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ *
        v₁ x))
    (hf₂ : Continuous (fun x ↦
      ⟪ddgGradFlux β₀ β₁ h_e (u₂ x) (u₁ x) (du₂ x) (du₁ x) (d2u₂ x) (d2u₁ x)
          (triangleEdgeNormal T₂ e₂),
        scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ *
        v₂ x))
    (hi₁ : Continuous (fun x ↦
      scalarJump (u₁ x) (u₂ x) *
        ⟪dv₁ x,
          scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ))
    (hi₂ : Continuous (fun x ↦
      scalarJump (u₂ x) (u₁ x) *
        ⟪dv₂ x,
          scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ)) :
    (triangleEdgeIntegral T₁ e₁ (fun x ↦
      ⟪ddgGradFlux β₀ β₁ h_e (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
          (triangleEdgeNormal T₁ e₁),
        scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ *
        v₁ x) +
      triangleEdgeIntegral T₂ e₂ (fun x ↦
        ⟪ddgGradFlux β₀ β₁ h_e (u₂ x) (u₁ x) (du₂ x) (du₁ x) (d2u₂ x) (d2u₁ x)
             (triangleEdgeNormal T₂ e₂),
          scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ *
          v₂ x) =
      -triangleEdgeIntegral T₁ e₁ (fun x ↦
        ⟪ddgGradFlux β₀ β₁ h_e (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
            (triangleEdgeNormal T₁ e₁),
          scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ *
          scalarJump (v₁ x) (v₂ x))) ∧
    (-(1 / 2 : ℝ) * triangleEdgeIntegral T₁ e₁ (fun x ↦
        scalarJump (u₁ x) (u₂ x) *
          ⟪dv₁ x,
            scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ) -
      (1 / 2 : ℝ) * triangleEdgeIntegral T₂ e₂ (fun x ↦
        scalarJump (u₂ x) (u₁ x) *
          ⟪dv₂ x,
            scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ) =
      -triangleEdgeIntegral T₁ e₁ (fun x ↦
        scalarJump (u₁ x) (u₂ x) *
          ⟪((1 / 2 : ℝ) • (dv₁ x + dv₂ x)),
            scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x)))
              (triangleEdgeNormal T₁ e₁)⟫_ℝ)) := by
  have hflux_swap : ∀ x,
      ⟪ddgGradFlux β₀ β₁ h_e (u₂ x) (u₁ x) (du₂ x) (du₁ x) (d2u₂ x) (d2u₁ x)
          (triangleEdgeNormal T₂ e₂),
        scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ *
        v₂ x =
      -(⟪ddgGradFlux β₀ β₁ h_e (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
          (triangleEdgeNormal T₁ e₁),
        scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ *
        v₂ x) := fun x ↦ by
    rw [hn, ddgGradFlux_swap_neg, scalarAvg_comm, scalarDirectionVector_neg_normal,
      inner_neg_right]
    ring
  have hf₂' : Continuous (fun x ↦
      -(⟪ddgGradFlux β₀ β₁ h_e (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
          (triangleEdgeNormal T₁ e₁),
        scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ *
        v₂ x)) := hf₂.congr hflux_swap
  have hic_swap : ∀ x,
      scalarJump (u₂ x) (u₁ x) *
        ⟪dv₂ x,
          scalarDirectionVector (A (scalarAvg (u₂ x) (u₁ x))) (triangleEdgeNormal T₂ e₂)⟫_ℝ =
      scalarJump (u₁ x) (u₂ x) *
        ⟪dv₂ x,
          scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ :=
    fun x ↦ by
      rw [hn, scalarJump_antisymm, scalarAvg_comm, scalarDirectionVector_neg_normal,
        inner_neg_right]
      ring
  have hi₂' : Continuous (fun x ↦
      scalarJump (u₁ x) (u₂ x) *
        ⟪dv₂ x,
          scalarDirectionVector (A (scalarAvg (u₁ x) (u₂ x))) (triangleEdgeNormal T₁ e₁)⟫_ℝ) :=
    hi₂.congr hic_swap
  constructor
  · rw [← triangleEdgeIntegral_swap hs he, funext hflux_swap,
      ← triangleEdgeIntegral_add T₁ e₁ hf₁ hf₂']
    rw [show -triangleEdgeIntegral T₁ e₁ _ = (-1 : ℝ) * triangleEdgeIntegral T₁ e₁ _ by ring,
      ← triangleEdgeIntegral_smul T₁ e₁ (-1)]
    refine congrArg (triangleEdgeIntegral T₁ e₁) (funext fun x ↦ ?_)
    simp only [scalarJump_def]
    ring
  · rw [← triangleEdgeIntegral_swap hs he, funext hic_swap]
    have hlin : ∀ a b : ℝ, -(1 / 2 : ℝ) * a - (1 / 2 : ℝ) * b = -((1 / 2 : ℝ) * (a + b)) :=
      fun a b ↦ by ring
    rw [hlin, ← triangleEdgeIntegral_add T₁ e₁ hi₁ hi₂', ← triangleEdgeIntegral_smul T₁ e₁ (1 / 2)]
    refine congrArg Neg.neg (congrArg (triangleEdgeIntegral T₁ e₁) (funext fun x ↦ ?_))
    rw [real_inner_smul_left, inner_add_left]
    ring

end ScalarDDGICScheme

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness on the shared diagonal of `witnessUnitSquareTriangulation` for
isotropic diffusion `A(u) = I₂`: interface correction symmetry and positive definiteness. -/
theorem witnessConstDDGIC_symm (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (du₁ du₂ dv₁ dv₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (d2u₁ d2u₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (hf₁ : Continuous (fun x ↦
      ⟪ddgGradFlux 4 0 1 (u₁ x) (u₂ x) (du₁ x) (du₂ x) (d2u₁ x) (d2u₂ x)
          (triangleEdgeNormal witnessTriLower 1),
        scalarDirectionVector 1 (triangleEdgeNormal witnessTriLower 1)⟫_ℝ * v₁ x))
    (hf₂ : Continuous (fun x ↦
      ⟪ddgGradFlux 4 0 1 (u₂ x) (u₁ x) (du₂ x) (du₁ x) (d2u₂ x) (d2u₁ x)
          (triangleEdgeNormal witnessTriUpper 2),
        scalarDirectionVector 1 (triangleEdgeNormal witnessTriUpper 2)⟫_ℝ * v₂ x))
    (hi₁ : Continuous (fun x ↦
      scalarJump (u₁ x) (u₂ x) *
        ⟪dv₁ x, scalarDirectionVector 1 (triangleEdgeNormal witnessTriLower 1)⟫_ℝ))
    (hi₂ : Continuous (fun x ↦
      scalarJump (u₂ x) (u₁ x) *
        ⟪dv₂ x, scalarDirectionVector 1 (triangleEdgeNormal witnessTriUpper 2)⟫_ℝ)) :
    (-(1 / 2 : ℝ) * triangleEdgeIntegral witnessTriLower 1 (fun x ↦
        scalarJump (u₁ x) (u₂ x) *
          ⟪dv₁ x, scalarDirectionVector 1 (triangleEdgeNormal witnessTriLower 1)⟫_ℝ) -
      (1 / 2 : ℝ) * triangleEdgeIntegral witnessTriUpper 2 (fun x ↦
        scalarJump (u₂ x) (u₁ x) *
          ⟪dv₂ x, scalarDirectionVector 1 (triangleEdgeNormal witnessTriUpper 2)⟫_ℝ) =
      -triangleEdgeIntegral witnessTriLower 1 (fun x ↦
        scalarJump (u₁ x) (u₂ x) *
          ⟪((1 / 2 : ℝ) • (dv₁ x + dv₂ x)),
            scalarDirectionVector 1 (triangleEdgeNormal witnessTriLower 1)⟫_ℝ)) ∧
    IsPositiveDefinite2x2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨hs, he, hn⟩ := witnessUnitSquare_shared_diagonal
  exact ⟨(ddgIC_interior_edge_symmetry hs he hn (fun _ ↦ 1) 4 0 1 u₁ u₂ v₁ v₂ du₁ du₂ dv₁ dv₂
      d2u₁ d2u₂ hf₁ hf₂ hi₁ hi₂).2, isPositiveDefinite2x2_one⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
