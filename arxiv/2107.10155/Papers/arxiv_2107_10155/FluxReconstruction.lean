module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
   Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer, "Eigensolution analysis of immersed
   boundary method based on volume penalization: applications to high-order schemes",
   arXiv:2107.10155 (v1), https://arxiv.org/abs/2107.10155, DOI:
   https://doi.org/10.1016/j.jcp.2021.110817. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-Dimensional Flux Reconstruction for Linear Advection (`arxiv-2107.10155`)

Formalization of Appendix A (``) of Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer, *Eigensolution analysis of immersed
boundary method based on volume penalization: applications to high-order schemes*
(`ms.tex`, `arXiv:2107.10155v1`), developing the 1D
flux reconstruction (FR) spatial discretization of the linear advection equation on reference
interval `[-1, 1]` and its local `(L, C, R)` matrix form.

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **Reference cell mappings and transformed conservation law**: `cellMap`, `cellMapInv`,
  `cellJacobian`, `cellMap_cellMapInv`, `cellMapInv_cellMap`, `hasDerivAt_cellMapInv`,
  `hasDerivAt_transformedFlux`, `transformedConservationLaw_iff`.
* **Gauss solution nodes and Lagrange nodal/flux interpolation**: `gaussSolutionNodes`,
  `strictMono_gaussSolutionNodes`, `injective_gaussSolutionNodes`, `gaussSolutionNodes_mem_Ioo`,
  `lagrangeBasis`, `nodalInterpolant`, `discontFluxInterpolant`, `endpointBasisVec`,
  `interfaceLeftState`, `interfaceRightState`, `hasDerivAt_discontFluxInterpolant`,
  `discontFluxInterpolant_deriv_at_node`.
* **Lax–Friedrichs numerical interface fluxes**: `laxFriedrichsInterfaceFluxLeft`,
  `laxFriedrichsInterfaceFluxRight`, `laxFriedrichsInterfaceFluxLeft_eq_canonical`,
  `laxFriedrichsInterfaceFluxRight_eq_canonical`, `laxFriedrichsInterfaceFluxLeft_bilinear`,
  `laxFriedrichsInterfaceFluxRight_bilinear`, `laxFriedrichsInterfaceFluxRight_eq_left`,
  `laxFriedrichsInterfaceFlux_central`, `laxFriedrichsInterfaceFlux_upwind_nonneg`,
  `eq_intfluxr_literal_eq_bilinear_iff`, `eq_intfluxr_literal_ne_bilinear`.
* **Canonical Radau correction polynomials and DG equivalence**: `radauRightPoly`,
  `radauLeftPoly`, `radauRightPoly_eval_neg_one`, `radauRightPoly_eval_one`,
  `radauLeftPoly_eval_neg_one`, `radauLeftPoly_eval_one`,
  `radauLeftPoly_eval_eq_radauRightPoly_neg`, `natDegree_radauRightPoly`,
  `natDegree_radauLeftPoly`, `radauRightPoly_eval_lgrNode`, `radauLeftPoly_eval_flgrNode`,
  `integral_radauRightPoly_mul_deriv_eq_zero`, `integral_radauLeftPoly_mul_deriv_eq_zero`,
  `integral_radauRightPoly_deriv_mul_eq`, `integral_radauLeftPoly_deriv_mul_eq`,
  `integral_totalFlux_deriv_mul_eq_dgWeak`.
* **Correction flux, total flux, pointwise divergence, and `(L, C, R)` matrix form**:
  `correctionFlux`, `totalFlux`, `totalFluxPoly`, `fluxDivergenceAtNodes`, `correctionDerivVec`,
  `totalFlux_eval_neg_one`, `totalFlux_eval_one`, `hasDerivAt_totalFlux`,
  `fluxDivergenceAtNodes_eq_pointflux`, `frLocalL`, `frLocalC`, `frLocalR`,
  `semiDiscreteFR_eq_LCR`, `frLocalL_add_frLocalC_add_frLocalR_mulVec_one`,
  `frLocalR_eq_zero_of_upwind`.
* **Explicit low-order witnesses**: `gaussSolutionNodes_zero_zero`, `radauRightPoly_zero`,
  `radauLeftPoly_zero`, `frLocalL_zero_upwind`, `frLocalC_zero_upwind`, `witness_fr_P0_upwind`,
  `gaussSolutionNodes_one_eq`, `gaussSolutionNodes_one_zero`, `gaussSolutionNodes_one_one`,
  `witness_radau_P1`, `witness_fr_P1_nontrivial`.

## Source correspondence

* `ms.tex` (`arXiv:2107.10155v1`, Appendix A ``,
  lines 736–850):
  - Appendix A.1 (Preliminaries, lines 739–753): `cellMap`, `cellMapInv`, `cellJacobian`,
    `cellMap_cellMapInv`, `cellMapInv_cellMap`, `hasDerivAt_cellMapInv`,
    `transformedConservationLaw_iff`.
  - Appendix A.2 (Spatial discretization, lines 755–827): `gaussSolutionNodes`, `lagrangeBasis`,
    `nodalInterpolant`, `discontFluxInterpolant`, ``
    (`discontFluxInterpolant_deriv_at_node`), `endpointBasisVec`, `interfaceLeftState`,
    `interfaceRightState`, `` (`laxFriedrichsInterfaceFluxLeft`,
    `laxFriedrichsInterfaceFluxLeft_bilinear`), ``
    (`laxFriedrichsInterfaceFluxRight`, `laxFriedrichsInterfaceFluxRight_bilinear`),
    `radauRightPoly`, `radauLeftPoly`, `integral_radauRightPoly_mul_deriv_eq_zero`,
    `integral_totalFlux_deriv_mul_eq_dgWeak`, `correctionFlux`, `totalFlux`,
    `` (`hasDerivAt_totalFlux`, `fluxDivergenceAtNodes_eq_pointflux`).
  - Appendix A.3 (Local matrix formulation, lines 828–850): `correctionDerivVec`, `frLocalL`,
    `frLocalC`, `frLocalR`, `semiDiscreteFR_eq_LCR`,
    `frLocalL_add_frLocalC_add_frLocalR_mulVec_one`, `frLocalR_eq_zero_of_upwind`.

## Formalization Notes

* `ms.tex` (`arXiv:2107.10155v1`, Appendix A.2, Eq.
  ``, line 786): The first equality writes
  `(\tilde{f}_n^{D,R} + \tilde{f}_{n+1}^{D,L}) / 2 - (1 / 2) \lambda |c|
  (\tilde{u}_n^R - \tilde{u}_{n+1}^L)`, which has the sign of the jump
  `(u_n^R - u_{n+1}^L)` negated relative to the right-hand bilinear form
  `(1 / 2) (c + \lambda |c|) l^T(1) \tilde{u}_n +
  (1 / 2) (c - \lambda |c|) l^T(-1) \tilde{u}_{n+1}` on the same line
  (`eq_intfluxr_literal_eq_bilinear_iff`, `eq_intfluxr_literal_ne_bilinear`). The right-hand
  bilinear form is the one consistent with interface flux conservation
  (`laxFriedrichsInterfaceFluxRight_eq_left`), upwind direction for `c ≥ 0`, and the local
  matrices `(L, C, R)` in lines 837–845; it corresponds to
  `-(1 / 2) \lambda |c| (\tilde{u}_{n+1}^L - \tilde{u}_n^R)` in the jump term.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Matrix

namespace Papers.arxiv_2107_10155

/-! ### 1. Reference Cell Mappings and Transformed Conservation Law -/

section ReferenceMapping

/-- Affine mapping `Γₙ(x) = 2 * ((x - xL) / (xR - xL)) - 1` from a physical cell `[xL, xR]` to
the reference interval `[-1, 1]`. -/
def cellMap (xL xR x : ℝ) : ℝ := 2 * ((x - xL) / (xR - xL)) - 1

theorem cellMap_def (xL xR : ℝ) :
    cellMap xL xR = fun x ↦ 2 * ((x - xL) / (xR - xL)) - 1 := rfl

@[simp, grind =]
theorem cellMap_apply (xL xR x : ℝ) :
    cellMap xL xR x = 2 * ((x - xL) / (xR - xL)) - 1 := rfl

/-- Left physical endpoint maps to `-1` when `xR ≠ xL`. -/
theorem cellMap_left {xL xR : ℝ} (hx : xR ≠ xL) : cellMap xL xR xL = -1 := by
  have hne : xR - xL ≠ 0 := sub_ne_zero.mpr hx
  simp [cellMap_apply]

/-- Right physical endpoint maps to `1` when `xR ≠ xL`. -/
theorem cellMap_right {xL xR : ℝ} (hx : xR ≠ xL) : cellMap xL xR xR = 1 := by
  have hne : xR - xL ≠ 0 := sub_ne_zero.mpr hx
  rw [cellMap_apply, div_self hne]
  norm_num

/-- Inverse affine mapping `Γₙ⁻¹(r)` from the reference interval `[-1, 1]` to physical cell
`[xL, xR]`, backed by `NumericalAnalysis.DiscontinuousGalerkin.affineFromRef`. -/
def cellMapInv (xL xR r : ℝ) : ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.affineFromRef xL xR r

theorem cellMapInv_def (xL xR : ℝ) :
    cellMapInv xL xR = fun r ↦ NumericalAnalysis.DiscontinuousGalerkin.affineFromRef xL xR r :=
  rfl

@[simp, grind =]
theorem cellMapInv_apply (xL xR r : ℝ) :
    cellMapInv xL xR r = NumericalAnalysis.DiscontinuousGalerkin.affineFromRef xL xR r := rfl

/-- Convex-combination form `((1 - r) / 2) * xL + ((1 + r) / 2) * xR` of `cellMapInv`. -/
theorem cellMapInv_eq_convex (xL xR r : ℝ) :
    cellMapInv xL xR r = ((1 - r) / 2) * xL + ((1 + r) / 2) * xR := by
  rw [cellMapInv_apply, NumericalAnalysis.DiscontinuousGalerkin.affineFromRef_apply]
  ring

/-- Constant Jacobian `Jₙ = (xR - xL) / 2` of the reference-to-physical mapping `cellMapInv`. -/
def cellJacobian (xL xR : ℝ) : ℝ := (xR - xL) / 2

theorem cellJacobian_def : cellJacobian = fun xL xR ↦ (xR - xL) / 2 := rfl

@[simp, grind =]
theorem cellJacobian_apply (xL xR : ℝ) : cellJacobian xL xR = (xR - xL) / 2 := rfl

/-- Positivity of `cellJacobian xL xR` on a nondegenerate cell `xL < xR`. -/
theorem cellJacobian_pos {xL xR : ℝ} (hx : xL < xR) : 0 < cellJacobian xL xR := by
  rw [cellJacobian_apply]
  linarith

/-- Nonvanishing of `cellJacobian xL xR` whenever `xR ≠ xL`. -/
theorem cellJacobian_ne_zero {xL xR : ℝ} (hx : xR ≠ xL) : cellJacobian xL xR ≠ 0 := by
  rw [cellJacobian_apply]
  exact div_ne_zero (sub_ne_zero.mpr hx) two_ne_zero

/-- Left-inverse property `cellMap xL xR (cellMapInv xL xR r) = r` for `xR ≠ xL`. -/
theorem cellMap_cellMapInv {xL xR : ℝ} (hx : xR ≠ xL) (r : ℝ) :
    cellMap xL xR (cellMapInv xL xR r) = r := by
  have hne : xR - xL ≠ 0 := sub_ne_zero.mpr hx
  rw [cellMap_apply, cellMapInv_apply, NumericalAnalysis.DiscontinuousGalerkin.affineFromRef_apply]
  field_simp [hne]
  ring

/-- Right-inverse property `cellMapInv xL xR (cellMap xL xR x) = x` for `xR ≠ xL`. -/
theorem cellMapInv_cellMap {xL xR : ℝ} (hx : xR ≠ xL) (x : ℝ) :
    cellMapInv xL xR (cellMap xL xR x) = x := by
  have hne : xR - xL ≠ 0 := sub_ne_zero.mpr hx
  rw [cellMap_apply, cellMapInv_apply, NumericalAnalysis.DiscontinuousGalerkin.affineFromRef_apply]
  field_simp [hne]
  ring

/-- Strict monotonicity of `cellMapInv xL xR` when `xL < xR`. -/
theorem strictMono_cellMapInv {xL xR : ℝ} (hx : xL < xR) : StrictMono (cellMapInv xL xR) :=
  NumericalAnalysis.DiscontinuousGalerkin.strictMono_affineFromRef hx

/-- Analytic derivative of `cellMapInv xL xR`: its derivative everywhere equals
`cellJacobian xL xR`. -/
theorem hasDerivAt_cellMapInv (xL xR r : ℝ) :
    HasDerivAt (cellMapInv xL xR) (cellJacobian xL xR) r := by
  have hfn : cellMapInv xL xR = fun t ↦ xL + ((1 + t) / 2) * (xR - xL) := by
    ext t
    rw [cellMapInv_apply, NumericalAnalysis.DiscontinuousGalerkin.affineFromRef_apply]
  rw [hfn, cellJacobian_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ xL + ((1 + t) / 2) * (xR - xL))
      ((1 / 2) * (xR - xL)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) r := by
      simpa using (((hasDerivAt_id r).const_add (1 : ℝ)).div_const (2 : ℝ))
    simpa using (h1.mul_const (xR - xL)).const_add xL
  exact hd.congr_deriv (by ring)

/-- Analytic derivative of `cellMap xL xR` for `xR ≠ xL`: `(cellJacobian xL xR)⁻¹`. -/
theorem hasDerivAt_cellMap {xL xR : ℝ} (hx : xR ≠ xL) (x : ℝ) :
    HasDerivAt (cellMap xL xR) (cellJacobian xL xR)⁻¹ x := by
  have hne : xR - xL ≠ 0 := sub_ne_zero.mpr hx
  have hfn : cellMap xL xR = fun y ↦ 2 * ((y - xL) / (xR - xL)) - 1 := cellMap_def xL xR
  rw [hfn, cellJacobian_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * ((y - xL) / (xR - xL)) - 1)
      (2 * (1 / (xR - xL))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - xL) / (xR - xL)) (1 / (xR - xL)) x := by
      simpa using (((hasDerivAt_id x).sub_const xL).div_const (xR - xL))
    simpa using (h1.const_mul (2 : ℝ)).sub_const (1 : ℝ)
  exact hd.congr_deriv (by field_simp [hne])

/-- Chain rule for the scaled transformed flux `r' ↦ f (cellMapInv xL xR r') / cellJacobian xL xR`
when `xR ≠ xL`. -/
theorem hasDerivAt_transformedFlux {xL xR : ℝ} (hx : xR ≠ xL) {f : ℝ → ℝ} {fx r : ℝ}
    (hf : HasDerivAt f fx (cellMapInv xL xR r)) :
    HasDerivAt (fun r' ↦ f (cellMapInv xL xR r') / cellJacobian xL xR) fx r := by
  have hJ : cellJacobian xL xR ≠ 0 := cellJacobian_ne_zero hx
  have hcomp : HasDerivAt (fun r' ↦ f (cellMapInv xL xR r')) (fx * cellJacobian xL xR) r :=
    hf.comp r (hasDerivAt_cellMapInv xL xR r)
  exact (hcomp.div_const (cellJacobian xL xR)).congr_deriv (by field_simp [hJ])

/-- Chain rule equivalence for the transformed conservation law:
`∂_t u(Γₙ⁻¹(r), t) + Jₙ⁻¹ ∂_r f(Γₙ⁻¹(r), t) = 0 ↔ ∂_t u(Γₙ⁻¹(r), t) + ∂_x f(Γₙ⁻¹(r), t) = 0`. -/
theorem transformedConservationLaw_iff {xL xR : ℝ} (hx : xR ≠ xL) (u f : ℝ → ℝ → ℝ) (r t : ℝ)
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' t) (cellMapInv xL xR r)) :
    deriv (fun t' ↦ u (cellMapInv xL xR r) t') t +
        (cellJacobian xL xR)⁻¹ * deriv (fun r' ↦ f (cellMapInv xL xR r') t) r = 0 ↔
      deriv (fun t' ↦ u (cellMapInv xL xR r) t') t +
        deriv (fun x' ↦ f x' t) (cellMapInv xL xR r) = 0 := by
  have hJ : cellJacobian xL xR ≠ 0 := cellJacobian_ne_zero hx
  have hcomp : HasDerivAt (fun r' ↦ f (cellMapInv xL xR r') t)
      (deriv (fun x' ↦ f x' t) (cellMapInv xL xR r) * cellJacobian xL xR) r :=
    hf.hasDerivAt.comp r (hasDerivAt_cellMapInv xL xR r)
  rw [hcomp.deriv]
  have hmul : (cellJacobian xL xR)⁻¹ *
      (deriv (fun x' ↦ f x' t) (cellMapInv xL xR r) * cellJacobian xL xR) =
      deriv (fun x' ↦ f x' t) (cellMapInv xL xR r) := by
    field_simp [hJ]
  rw [hmul]

end ReferenceMapping

/-! ### 2. Gauss Solution Nodes, Lagrange Interpolation, and Discontinuous Flux -/

section NodalDiscontinuousFlux

/-- The `(P + 1)` Gauss–Legendre solution nodes on `(-1, 1)`, given by the zeros of the
degree-`(P + 1)` Legendre polynomial `Polynomial.jacobiPoly ℝ 0 0 (P + 1)`. -/
def gaussSolutionNodes (P : ℕ) : Fin (P + 1) → ℝ :=
  Polynomial.jacobiZero 0 0 (P + 1)

theorem gaussSolutionNodes_def (P : ℕ) :
    gaussSolutionNodes P = Polynomial.jacobiZero 0 0 (P + 1) := rfl

@[simp, grind =]
theorem gaussSolutionNodes_apply (P : ℕ) (i : Fin (P + 1)) :
    gaussSolutionNodes P i = Polynomial.jacobiZero 0 0 (P + 1) i := rfl

/-- The Gauss solution nodes are strictly increasing. -/
theorem strictMono_gaussSolutionNodes (P : ℕ) : StrictMono (gaussSolutionNodes P) :=
  Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) (P + 1)

/-- The Gauss solution nodes are pairwise distinct. -/
theorem injective_gaussSolutionNodes (P : ℕ) : Function.Injective (gaussSolutionNodes P) :=
  (strictMono_gaussSolutionNodes P).injective

/-- Every Gauss solution node lies strictly inside `(-1, 1)`. -/
theorem gaussSolutionNodes_mem_Ioo (P : ℕ) (i : Fin (P + 1)) :
    gaussSolutionNodes P i ∈ Set.Ioo (-1 : ℝ) 1 :=
  Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) (P + 1) i

/-- Every Gauss solution node is a root of the degree-`(P + 1)` Legendre polynomial. -/
theorem eval_legendre_gaussSolutionNodes (P : ℕ) (i : Fin (P + 1)) :
    (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval (gaussSolutionNodes P i) = 0 :=
  Polynomial.eval_jacobiZero (by norm_num) (by norm_num) (P + 1) i

/-- The `i`-th Lagrange cardinal basis polynomial `lᵢ(r)` on nodes `r : Fin (P + 1) → ℝ`. -/
def lagrangeBasis {P : ℕ} (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ r i

theorem lagrangeBasis_def {P : ℕ} (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    lagrangeBasis r i = Lagrange.basis Finset.univ r i := rfl

@[simp, grind =]
theorem lagrangeBasis_apply {P : ℕ} (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    lagrangeBasis r i = Lagrange.basis Finset.univ r i := rfl

/-- Product formula `lᵢ(ξ) = ∏ j ≠ i, (ξ - rⱼ) / (rᵢ - rⱼ)` for `lagrangeBasis`. -/
theorem lagrangeBasis_eval_eq_prod {P : ℕ} (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) (ξ : ℝ) :
    (lagrangeBasis r i).eval ξ =
      ∏ j ∈ Finset.univ.erase i, (ξ - r j) / (r i - r j) := by
  simp only [lagrangeBasis_apply, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [inv_mul_eq_div]

/-- Cardinality at own node: `(lagrangeBasis r i).eval (r i) = 1` for injective nodes `r`. -/
theorem lagrangeBasis_eval_self {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (i : Fin (P + 1)) : (lagrangeBasis r i).eval (r i) = 1 :=
  Lagrange.eval_basis_self hr.injOn (Finset.mem_univ i)

/-- Vanishing at distinct nodes: `(lagrangeBasis r i).eval (r j) = 0` for `i ≠ j`. -/
theorem lagrangeBasis_eval_of_ne {P : ℕ} (r : Fin (P + 1) → ℝ) {i j : Fin (P + 1)}
    (hij : i ≠ j) : (lagrangeBasis r i).eval (r j) = 0 :=
  Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)

/-- Partition of unity `∑ i, (lagrangeBasis r i).eval ξ = 1` for injective nodes `r`. -/
theorem sum_lagrangeBasis_eval {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (ξ : ℝ) : ∑ i : Fin (P + 1), (lagrangeBasis r i).eval ξ = 1 := by
  simp_rw [lagrangeBasis_apply]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hr.injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Degree bound `(lagrangeBasis r i).natDegree ≤ P` for injective nodes `r`. -/
theorem natDegree_lagrangeBasis_le {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (i : Fin (P + 1)) : (lagrangeBasis r i).natDegree ≤ P := by
  have hd := Lagrange.natDegree_basis hr.injOn (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
  exact hd.le

/-- Nodal polynomial solution interpolant `ũₙ(ξ) = ∑ i, lᵢ(ξ) uᵢ` on `[-1, 1]`. -/
def nodalInterpolant {P : ℕ} (r u : Fin (P + 1) → ℝ) (ξ : ℝ) : ℝ :=
  Lagrange.nodalReconstruct r u ξ

theorem nodalInterpolant_def {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    nodalInterpolant r u = Lagrange.nodalReconstruct r u := rfl

@[simp, grind =]
theorem nodalInterpolant_apply {P : ℕ} (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    nodalInterpolant r u ξ = Lagrange.nodalReconstruct r u ξ := rfl

/-- Explicit nodal sum expansion of `nodalInterpolant`. -/
theorem nodalInterpolant_eq_sum {P : ℕ} (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    nodalInterpolant r u ξ = ∑ i : Fin (P + 1), (lagrangeBasis r i).eval ξ * u i := by
  rw [nodalInterpolant_apply, Lagrange.nodalReconstruct_apply]
  simp only [lagrangeBasis_apply, smul_eq_mul]

/-- Cardinal interpolation property: `nodalInterpolant r u (r i) = u i` for injective `r`. -/
theorem nodalInterpolant_node {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (u : Fin (P + 1) → ℝ) (i : Fin (P + 1)) : nodalInterpolant r u (r i) = u i :=
  Lagrange.nodalReconstruct_node hr u i

/-- Constant reproduction of `nodalInterpolant` for injective nodes `r`. -/
theorem nodalInterpolant_const {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (a ξ : ℝ) : nodalInterpolant r (fun _ ↦ a) ξ = a :=
  Lagrange.nodalReconstruct_const hr a ξ

/-- Analytic derivative of `nodalInterpolant r u` at `ξ`. -/
theorem hasDerivAt_nodalInterpolant {P : ℕ} (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    HasDerivAt (nodalInterpolant r u)
      (∑ i : Fin (P + 1), (lagrangeBasis r i).derivative.eval ξ * u i) ξ := by
  rw [nodalInterpolant_def]
  simpa only [lagrangeBasis_apply, smul_eq_mul] using Lagrange.hasDerivAt_nodalReconstruct r u ξ

/-- Discontinuous advection flux interpolant `f̃ₙᴰ(ξ) = c * ũₙ(ξ)` of degree at most `P`. -/
def discontFluxInterpolant {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ) (ξ : ℝ) : ℝ :=
  c * nodalInterpolant r u ξ

theorem discontFluxInterpolant_def {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ) :
    discontFluxInterpolant c r u = fun ξ ↦ c * nodalInterpolant r u ξ := rfl

@[simp, grind =]
theorem discontFluxInterpolant_apply {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    discontFluxInterpolant c r u ξ = c * nodalInterpolant r u ξ := rfl

/-- Explicit nodal sum form `∑ i, lᵢ(ξ) * (c * uᵢ)` of `discontFluxInterpolant`. -/
theorem discontFluxInterpolant_eq_sum {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    discontFluxInterpolant c r u ξ = ∑ i : Fin (P + 1), (lagrangeBasis r i).eval ξ * (c * u i) := by
  rw [discontFluxInterpolant_apply, nodalInterpolant_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Analytic derivative of the discontinuous flux interpolant `discontFluxInterpolant c r u`. -/
theorem hasDerivAt_discontFluxInterpolant {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ) (ξ : ℝ) :
    HasDerivAt (discontFluxInterpolant c r u)
      (c * ∑ i : Fin (P + 1), (lagrangeBasis r i).derivative.eval ξ * u i) ξ := by
  rw [discontFluxInterpolant_def]
  exact (hasDerivAt_nodalInterpolant r u ξ).const_mul c

/-- Nodal derivative of the discontinuous flux:
`∂_r f̃ₙᴰ(rᵢ) = c * (D *ᵥ u)ᵢ`, where `D = diffMatrix1D r`. -/
theorem discontFluxInterpolant_deriv_at_node {P : ℕ} (c : ℝ) (r u : Fin (P + 1) → ℝ)
    (i : Fin (P + 1)) :
    deriv (discontFluxInterpolant c r u) (r i) =
      c * (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ u) i := by
  rw [(hasDerivAt_discontFluxInterpolant c r u (r i)).deriv,
    show (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ u) i =
      ∑ j : Fin (P + 1), NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r i j * u j from rfl]
  simp only [lagrangeBasis_apply, NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D_apply]

/-- Vector `l(s)` of Lagrange basis evaluations `(lagrangeBasis r i).eval s` at point `s`. -/
def endpointBasisVec {P : ℕ} (r : Fin (P + 1) → ℝ) (s : ℝ) (i : Fin (P + 1)) : ℝ :=
  (lagrangeBasis r i).eval s

theorem endpointBasisVec_def {P : ℕ} (r : Fin (P + 1) → ℝ) (s : ℝ) :
    endpointBasisVec r s = fun i ↦ (lagrangeBasis r i).eval s := rfl

@[simp, grind =]
theorem endpointBasisVec_apply {P : ℕ} (r : Fin (P + 1) → ℝ) (s : ℝ) (i : Fin (P + 1)) :
    endpointBasisVec r s i = (lagrangeBasis r i).eval s := rfl

/-- Partition of unity for `endpointBasisVec`: `∑ i, endpointBasisVec r s i = 1` for injective
nodes `r`. -/
theorem sum_endpointBasisVec {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (s : ℝ) : ∑ i : Fin (P + 1), endpointBasisVec r s i = 1 :=
  sum_lagrangeBasis_eval hr s

/-- Dot-product identity `endpointBasisVec r s ⬝ᵥ u = nodalInterpolant r u s`. -/
theorem dotProduct_endpointBasisVec {P : ℕ} (r : Fin (P + 1) → ℝ) (s : ℝ)
    (u : Fin (P + 1) → ℝ) :
    dotProduct (endpointBasisVec r s) u = nodalInterpolant r u s := by
  rw [dotProduct, nodalInterpolant_eq_sum]
  simp only [endpointBasisVec_apply]

/-- Interpolated trace `ũₙᴸ = ũₙ(-1)` at the left cell interface `ξ = -1`. -/
def interfaceLeftState {P : ℕ} (r u : Fin (P + 1) → ℝ) : ℝ :=
  nodalInterpolant r u (-1)

theorem interfaceLeftState_def {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceLeftState r u = nodalInterpolant r u (-1) := rfl

@[simp, grind =]
theorem interfaceLeftState_apply {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceLeftState r u = nodalInterpolant r u (-1) := rfl

/-- Interpolated trace `ũₙᴿ = ũₙ(1)` at the right cell interface `ξ = 1`. -/
def interfaceRightState {P : ℕ} (r u : Fin (P + 1) → ℝ) : ℝ :=
  nodalInterpolant r u 1

theorem interfaceRightState_def {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceRightState r u = nodalInterpolant r u 1 := rfl

@[simp, grind =]
theorem interfaceRightState_apply {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceRightState r u = nodalInterpolant r u 1 := rfl

/-- Dot-product representation `ũₙᴸ = lᵀ(-1) u` of the left interface trace. -/
theorem interfaceLeftState_eq_dotProduct {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceLeftState r u = dotProduct (endpointBasisVec r (-1)) u :=
  (dotProduct_endpointBasisVec r (-1) u).symm

/-- Dot-product representation `ũₙᴿ = lᵀ(1) u` of the right interface trace. -/
theorem interfaceRightState_eq_dotProduct {P : ℕ} (r u : Fin (P + 1) → ℝ) :
    interfaceRightState r u = dotProduct (endpointBasisVec r 1) u :=
  (dotProduct_endpointBasisVec r 1 u).symm

/-- Constant trace preservation at the left interface for injective nodes `r`. -/
theorem interfaceLeftState_const {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (a : ℝ) : interfaceLeftState r (fun _ ↦ a) = a :=
  nodalInterpolant_const hr a (-1)

/-- Constant trace preservation at the right interface for injective nodes `r`. -/
theorem interfaceRightState_const {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (a : ℝ) : interfaceRightState r (fun _ ↦ a) = a :=
  nodalInterpolant_const hr a 1

end NodalDiscontinuousFlux

/-! ### 3. Lax–Friedrichs Numerical Interface Fluxes -/

section InterfaceFluxes

/-- Lax–Friedrichs numerical flux at the left boundary of the current cell:
`(c * uCurL + c * uPrevR) / 2 - (1 / 2) * lam * |c| * (uCurL - uPrevR)`. -/
def laxFriedrichsInterfaceFluxLeft (c lam uPrevR uCurL : ℝ) : ℝ :=
  (c * uCurL + c * uPrevR) / 2 - (1 / 2) * lam * |c| * (uCurL - uPrevR)

theorem laxFriedrichsInterfaceFluxLeft_def :
    laxFriedrichsInterfaceFluxLeft = fun c lam uPrevR uCurL ↦
      (c * uCurL + c * uPrevR) / 2 - (1 / 2) * lam * |c| * (uCurL - uPrevR) := rfl

@[simp, grind =]
theorem laxFriedrichsInterfaceFluxLeft_apply (c lam uPrevR uCurL : ℝ) :
    laxFriedrichsInterfaceFluxLeft c lam uPrevR uCurL =
      (c * uCurL + c * uPrevR) / 2 - (1 / 2) * lam * |c| * (uCurL - uPrevR) := rfl

/-- Lax–Friedrichs numerical flux at the right boundary of the current cell:
`(c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uNextL - uCurR)`. -/
def laxFriedrichsInterfaceFluxRight (c lam uCurR uNextL : ℝ) : ℝ :=
  (c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uNextL - uCurR)

theorem laxFriedrichsInterfaceFluxRight_def :
    laxFriedrichsInterfaceFluxRight = fun c lam uCurR uNextL ↦
      (c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uNextL - uCurR) := rfl

@[simp, grind =]
theorem laxFriedrichsInterfaceFluxRight_apply (c lam uCurR uNextL : ℝ) :
    laxFriedrichsInterfaceFluxRight c lam uCurR uNextL =
      (c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uNextL - uCurR) := rfl

/-- Compatibility of `laxFriedrichsInterfaceFluxLeft` with
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` for linear flux `u ↦ c * u` and dissipation
speed `lam * |c|`. -/
theorem laxFriedrichsInterfaceFluxLeft_eq_canonical (c lam uPrevR uCurL : ℝ) :
    laxFriedrichsInterfaceFluxLeft c lam uPrevR uCurL =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun u : ℝ ↦ c * u) (lam * |c|) uPrevR uCurL := by
  rw [laxFriedrichsInterfaceFluxLeft_apply,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  simp only [smul_eq_mul]
  ring

/-- Compatibility of `laxFriedrichsInterfaceFluxRight` with
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` for linear flux `u ↦ c * u` and dissipation
speed `lam * |c|`. -/
theorem laxFriedrichsInterfaceFluxRight_eq_canonical (c lam uCurR uNextL : ℝ) :
    laxFriedrichsInterfaceFluxRight c lam uCurR uNextL =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun u : ℝ ↦ c * u) (lam * |c|) uCurR uNextL := by
  rw [laxFriedrichsInterfaceFluxRight_apply,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  simp only [smul_eq_mul]
  ring

/-- Bilinear splitting of `laxFriedrichsInterfaceFluxLeft`:
`(1 / 2) * (c + lam * |c|) * uPrevR + (1 / 2) * (c - lam * |c|) * uCurL`. -/
theorem laxFriedrichsInterfaceFluxLeft_bilinear (c lam uPrevR uCurL : ℝ) :
    laxFriedrichsInterfaceFluxLeft c lam uPrevR uCurL =
      (1 / 2) * (c + lam * |c|) * uPrevR + (1 / 2) * (c - lam * |c|) * uCurL := by
  rw [laxFriedrichsInterfaceFluxLeft_apply]
  ring

/-- Bilinear splitting of `laxFriedrichsInterfaceFluxRight`:
`(1 / 2) * (c + lam * |c|) * uCurR + (1 / 2) * (c - lam * |c|) * uNextL`. -/
theorem laxFriedrichsInterfaceFluxRight_bilinear (c lam uCurR uNextL : ℝ) :
    laxFriedrichsInterfaceFluxRight c lam uCurR uNextL =
      (1 / 2) * (c + lam * |c|) * uCurR + (1 / 2) * (c - lam * |c|) * uNextL := by
  rw [laxFriedrichsInterfaceFluxRight_apply]
  ring

/-- Conservation across a shared element interface: the right interface flux of cell `n` equals
the left interface flux of cell `n + 1`. -/
theorem laxFriedrichsInterfaceFluxRight_eq_left (c lam uCurR uNextL : ℝ) :
    laxFriedrichsInterfaceFluxRight c lam uCurR uNextL =
      laxFriedrichsInterfaceFluxLeft c lam uCurR uNextL := by
  rw [laxFriedrichsInterfaceFluxRight_apply, laxFriedrichsInterfaceFluxLeft_apply]
  ring

/-- Consistency of the Lax–Friedrichs interface fluxes on continuous states. -/
theorem laxFriedrichsInterfaceFlux_consistent (c lam u : ℝ) :
    laxFriedrichsInterfaceFluxLeft c lam u u = c * u ∧
      laxFriedrichsInterfaceFluxRight c lam u u = c * u := by
  constructor <;> simp

/-- Central flux specialization (`lam = 0`): average of the left and right fluxes. -/
theorem laxFriedrichsInterfaceFlux_central (c uL uR : ℝ) :
    laxFriedrichsInterfaceFluxLeft c 0 uL uR = c * ((uR + uL) / 2) ∧
      laxFriedrichsInterfaceFluxRight c 0 uL uR = c * ((uL + uR) / 2) := by
  constructor
  · rw [laxFriedrichsInterfaceFluxLeft_apply]; ring
  · rw [laxFriedrichsInterfaceFluxRight_apply]; ring

/-- Upwind specialization (`lam = 1`, `0 ≤ c`): both interface fluxes select the left state. -/
theorem laxFriedrichsInterfaceFlux_upwind_nonneg {c : ℝ} (hc : 0 ≤ c) (uL uR : ℝ) :
    laxFriedrichsInterfaceFluxLeft c 1 uL uR = c * uL ∧
      laxFriedrichsInterfaceFluxRight c 1 uL uR = c * uL := by
  rw [laxFriedrichsInterfaceFluxLeft_bilinear, laxFriedrichsInterfaceFluxRight_bilinear,
    abs_of_nonneg hc]
  constructor <;> ring

/-- Downwind specialization (`lam = 1`, `c ≤ 0`): both interface fluxes select the right state. -/
theorem laxFriedrichsInterfaceFlux_upwind_nonpos {c : ℝ} (hc : c ≤ 0) (uL uR : ℝ) :
    laxFriedrichsInterfaceFluxLeft c 1 uL uR = c * uR ∧
      laxFriedrichsInterfaceFluxRight c 1 uL uR = c * uR := by
  rw [laxFriedrichsInterfaceFluxLeft_bilinear, laxFriedrichsInterfaceFluxRight_bilinear,
    abs_of_nonpos hc]
  constructor <;> ring

/-- Necessary and sufficient condition for the jump-flipped expression
`(c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uCurR - uNextL)` to agree with the
right-interface bilinear form
`(1 / 2) * (c + lam * |c|) * uCurR + (1 / 2) * (c - lam * |c|) * uNextL`:
`lam = 0`, `c = 0`, or `uCurR = uNextL`. -/
theorem eq_intfluxr_literal_eq_bilinear_iff (c lam uCurR uNextL : ℝ) :
    (c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uCurR - uNextL) =
      (1 / 2) * (c + lam * |c|) * uCurR + (1 / 2) * (c - lam * |c|) * uNextL ↔
      lam = 0 ∨ c = 0 ∨ uCurR = uNextL := by
  have hdiff :
      ((1 / 2) * (c + lam * |c|) * uCurR + (1 / 2) * (c - lam * |c|) * uNextL) -
        ((c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uCurR - uNextL)) =
        lam * |c| * (uCurR - uNextL) := by
    ring
  constructor
  · intro heq
    have h0 : lam * |c| * (uCurR - uNextL) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h3
    · rcases mul_eq_zero.mp h1 with hlam | hc
      · exact Or.inl hlam
      · exact Or.inr (Or.inl (abs_eq_zero.mp hc))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · intro h
    have h0 : lam * |c| * (uCurR - uNextL) = 0 := by
      rcases h with rfl | rfl | h
      · simp
      · simp
      · simp [h]
    linarith

/-- Counterexample witnessing that for `c = 1`, `lam = 1`, `uCurR = 1`, `uNextL = 0`, the
jump-flipped expression `(c * uCurR + c * uNextL) / 2 - (1 / 2) * lam * |c| * (uCurR - uNextL)`
evaluates to `0`, whereas the right-interface bilinear form evaluates to `1`. -/
theorem eq_intfluxr_literal_ne_bilinear :
    ((1 : ℝ) * 1 + 1 * 0) / 2 - (1 / 2) * 1 * |(1 : ℝ)| * (1 - 0) ≠
      (1 / 2) * ((1 : ℝ) + 1 * |(1 : ℝ)|) * 1 + (1 / 2) * ((1 : ℝ) - 1 * |(1 : ℝ)|) * 0 := by
  norm_num

end InterfaceFluxes

/-! ### 4. Canonical Radau Correction Polynomials and DG Equivalence -/

section RadauCorrection

/-- Right Radau correction polynomial `gᴿ(ξ) = (1 / 2) * (P_P(ξ) + P_{P + 1}(ξ))` of degree
`P + 1`, satisfying `gᴿ(-1) = 0` and `gᴿ(1) = 1`. -/
def radauRightPoly (P : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    (Polynomial.jacobiPoly ℝ 0 0 P + Polynomial.jacobiPoly ℝ 0 0 (P + 1))

theorem radauRightPoly_def (P : ℕ) :
    radauRightPoly P = Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.jacobiPoly ℝ 0 0 P + Polynomial.jacobiPoly ℝ 0 0 (P + 1)) := rfl

/-- Left Radau correction polynomial `gᴸ(ξ) = ((-1) ^ P / 2) * (P_P(ξ) - P_{P + 1}(ξ))` of
degree `P + 1`, satisfying `gᴸ(-1) = 1` and `gᴸ(1) = 0`. -/
def radauLeftPoly (P : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ P / 2) *
    (Polynomial.jacobiPoly ℝ 0 0 P - Polynomial.jacobiPoly ℝ 0 0 (P + 1))

theorem radauLeftPoly_def (P : ℕ) :
    radauLeftPoly P = Polynomial.C ((-1 : ℝ) ^ P / 2) *
      (Polynomial.jacobiPoly ℝ 0 0 P - Polynomial.jacobiPoly ℝ 0 0 (P + 1)) := rfl

/-- Left-endpoint vanishing `(radauRightPoly P).eval (-1) = 0`. -/
@[simp, grind =]
theorem radauRightPoly_eval_neg_one (P : ℕ) : (radauRightPoly P).eval (-1) = 0 := by
  rw [radauRightPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_neg_one_jacobiPoly, Polynomial.eval_neg_one_jacobiPoly]
  simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
  ring

/-- Right-endpoint normalization `(radauRightPoly P).eval 1 = 1`. -/
@[simp, grind =]
theorem radauRightPoly_eval_one (P : ℕ) : (radauRightPoly P).eval 1 = 1 := by
  rw [radauRightPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly]
  simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  ring

/-- Left-endpoint normalization `(radauLeftPoly P).eval (-1) = 1`. -/
@[simp, grind =]
theorem radauLeftPoly_eval_neg_one (P : ℕ) : (radauLeftPoly P).eval (-1) = 1 := by
  rw [radauLeftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_neg_one_jacobiPoly, Polynomial.eval_neg_one_jacobiPoly]
  simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
  have hsq : (-1 : ℝ) ^ P * (-1 : ℝ) ^ P = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination hsq

/-- Right-endpoint vanishing `(radauLeftPoly P).eval 1 = 0`. -/
@[simp, grind =]
theorem radauLeftPoly_eval_one (P : ℕ) : (radauLeftPoly P).eval 1 = 0 := by
  rw [radauLeftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly]
  simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, sub_self, mul_zero]

/-- Polynomial reflection identity `(radauRightPoly P).comp (-Polynomial.X) = radauLeftPoly P`. -/
theorem radauRightPoly_comp_neg_X (P : ℕ) :
    (radauRightPoly P).comp (-Polynomial.X) = radauLeftPoly P := by
  rw [radauRightPoly_def, radauLeftPoly_def, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.add_comp, Polynomial.jacobiPoly_comp_neg_X, Polynomial.jacobiPoly_comp_neg_X]
  have h1 : Polynomial.C ((-1 : ℝ) ^ (P + 1)) = Polynomial.C (-((-1 : ℝ) ^ P)) := by
    rw [pow_succ]; ring_nf
  have h2 : Polynomial.C ((-1 : ℝ) ^ P / 2) =
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C ((-1 : ℝ) ^ P) := by
    rw [← Polynomial.C_mul]
    congr 1
    ring
  rw [h1, Polynomial.C_neg, h2]
  ring

/-- Pointwise reflection symmetry `gᴸ(ξ) = gᴿ(-ξ)` for all `ξ : ℝ`. -/
theorem radauLeftPoly_eval_eq_radauRightPoly_neg (P : ℕ) (ξ : ℝ) :
    (radauLeftPoly P).eval ξ = (radauRightPoly P).eval (-ξ) := by
  have h := congrArg (Polynomial.eval ξ) (radauRightPoly_comp_neg_X P).symm
  simpa [Polynomial.eval_comp] using h

/-- Exact natural degree `(radauRightPoly P).natDegree = P + 1`. -/
@[simp, grind =]
theorem natDegree_radauRightPoly (P : ℕ) : (radauRightPoly P).natDegree = P + 1 := by
  rw [radauRightPoly_def]
  have hc : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hdegP : (Polynomial.jacobiPoly ℝ 0 0 P).natDegree = P :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) P
  have hdegP1 : (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).natDegree = P + 1 :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) (P + 1)
  have hne : Polynomial.jacobiPoly ℝ 0 0 P + Polynomial.jacobiPoly ℝ 0 0 (P + 1) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 1) h0
    simp only [Polynomial.eval_add, Polynomial.eval_one_jacobiPoly, zero_add,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Polynomial.eval_zero] at hev
    norm_num at hev
  rw [Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdegP1]

/-- Exact natural degree `(radauLeftPoly P).natDegree = P + 1`. -/
@[simp, grind =]
theorem natDegree_radauLeftPoly (P : ℕ) : (radauLeftPoly P).natDegree = P + 1 := by
  rw [radauLeftPoly_def]
  have hc : (-1 : ℝ) ^ P / 2 ≠ 0 := div_ne_zero (pow_ne_zero P (by norm_num)) two_ne_zero
  have hdegP : (Polynomial.jacobiPoly ℝ 0 0 P).natDegree = P :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) P
  have hdegP1 : (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).natDegree = P + 1 :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) (P + 1)
  have hne : Polynomial.jacobiPoly ℝ 0 0 P - Polynomial.jacobiPoly ℝ 0 0 (P + 1) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1)) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_neg_one_jacobiPoly, zero_add,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, pow_succ,
      Polynomial.eval_zero] at hev
    have hpow : (-1 : ℝ) ^ P ≠ 0 := pow_ne_zero P (by norm_num)
    exact hpow (by linarith)
  rw [Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by omega), hdegP1]

/-- Every `(P + 1)`-point standard Legendre–Gauss–Radau node `lgrNode (P + 1) j` is a root of
`radauRightPoly P`. -/
theorem radauRightPoly_eval_lgrNode (P : ℕ) (j : Fin (P + 1)) :
    (radauRightPoly P).eval (Quadrature.lgrNode (P + 1) j) = 0 := by
  rw [radauRightPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    add_comm (Polynomial.jacobiPoly ℝ 0 0 P)]
  have hroot := (Quadrature.eval_jacobiPoly_add_prev_eq_zero_iff P
    (Quadrature.lgrNode (P + 1) j)).mpr ⟨j, rfl⟩
  rw [Polynomial.eval_add] at hroot
  rw [Polynomial.eval_add, hroot, mul_zero]

/-- Every `(P + 1)`-point flipped Legendre–Gauss–Radau node `flgrNode (P + 1) j` is a root of
`radauLeftPoly P`. -/
theorem radauLeftPoly_eval_flgrNode (P : ℕ) (j : Fin (P + 1)) :
    (radauLeftPoly P).eval (Quadrature.flgrNode (P + 1) j) = 0 := by
  rw [radauLeftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  have hroot := (Quadrature.eval_jacobiPoly_sub_prev_eq_zero_iff P
    (Quadrature.flgrNode (P + 1) j)).mpr ⟨j, rfl⟩
  rw [Polynomial.eval_sub] at hroot
  have hsub : (Polynomial.jacobiPoly ℝ 0 0 P).eval (Quadrature.flgrNode (P + 1) j) -
      (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval (Quadrature.flgrNode (P + 1) j) = 0 := by
    linarith
  rw [hsub, mul_zero]

private lemma degree_derivative_lt_of_natDegree_le {P : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    q.derivative.degree < (P : WithBot ℕ) := by
  by_cases hqd : q.derivative = 0
  · rw [hqd, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe P
  · have hq_pos : 0 < q.natDegree := by
      by_contra hle
      have h0 : q.natDegree = 0 := by omega
      exact hqd (Polynomial.derivative_of_natDegree_zero h0)
    have hd_lt : q.derivative.natDegree < P :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le q) (by omega)
    rw [Polynomial.degree_eq_natDegree hqd]
    exact WithBot.coe_lt_coe.mpr hd_lt

private lemma integral_jacobiPoly_zero_zero_mul_deriv_eq_zero (n : ℕ) {q : ℝ[X]}
    (hq : q.derivative.degree < (n : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 0 0 n).eval x * q.derivative.eval x = 0 := by
  have horth := Polynomial.integral_jacobiWeight_mul_poly_eq_zero
    (α := 0) (β := 0) (by norm_num) (by norm_num) n hq
  have hcongr : (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 0 n).eval x * q.derivative.eval x) =
      fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
        q.derivative.eval x * (Polynomial.jacobiPoly ℝ 0 0 n).eval x := by
    ext x
    simp only [Real.rpow_zero, mul_one, one_mul]
    ring
  rw [hcongr, horth]

/-- **DG orthogonality for `radauRightPoly`**: for every polynomial `q : ℝ[X]` of degree at most
`P`, `∫ x in (-1)..1, (radauRightPoly P).eval x * q.derivative.eval x = 0`. -/
theorem integral_radauRightPoly_mul_deriv_eq_zero (P : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    ∫ x in (-1 : ℝ)..1, (radauRightPoly P).eval x * q.derivative.eval x = 0 := by
  have hdegP : q.derivative.degree < (P : WithBot ℕ) := degree_derivative_lt_of_natDegree_le hq
  have hdegP1 : q.derivative.degree < ((P + 1 : ℕ) : WithBot ℕ) :=
    lt_trans hdegP (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self P))
  have hfun : (fun x : ℝ ↦ (radauRightPoly P).eval x * q.derivative.eval x) =
      fun x : ℝ ↦ (1 / 2 : ℝ) *
        ((Polynomial.jacobiPoly ℝ 0 0 P).eval x * q.derivative.eval x +
          (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval x * q.derivative.eval x) := by
    ext x
    simp only [radauRightPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 0 P).eval x * q.derivative.eval x)
      MeasureTheory.volume (-1) 1 :=
    ((Polynomial.jacobiPoly ℝ 0 0 P).continuous.mul q.derivative.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval x * q.derivative.eval x)
      MeasureTheory.volume (-1) 1 :=
    ((Polynomial.jacobiPoly ℝ 0 0 (P + 1)).continuous.mul
      q.derivative.continuous).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    integral_jacobiPoly_zero_zero_mul_deriv_eq_zero P hdegP,
    integral_jacobiPoly_zero_zero_mul_deriv_eq_zero (P + 1) hdegP1]
  norm_num

/-- **DG orthogonality for `radauLeftPoly`**: for every polynomial `q : ℝ[X]` of degree at most
`P`, `∫ x in (-1)..1, (radauLeftPoly P).eval x * q.derivative.eval x = 0`. -/
theorem integral_radauLeftPoly_mul_deriv_eq_zero (P : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    ∫ x in (-1 : ℝ)..1, (radauLeftPoly P).eval x * q.derivative.eval x = 0 := by
  have hdegP : q.derivative.degree < (P : WithBot ℕ) := degree_derivative_lt_of_natDegree_le hq
  have hdegP1 : q.derivative.degree < ((P + 1 : ℕ) : WithBot ℕ) :=
    lt_trans hdegP (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self P))
  have hfun : (fun x : ℝ ↦ (radauLeftPoly P).eval x * q.derivative.eval x) =
      fun x : ℝ ↦ ((-1 : ℝ) ^ P / 2) *
        ((Polynomial.jacobiPoly ℝ 0 0 P).eval x * q.derivative.eval x -
          (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval x * q.derivative.eval x) := by
    ext x
    simp only [radauLeftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
    ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 0 P).eval x * q.derivative.eval x)
      MeasureTheory.volume (-1) 1 :=
    ((Polynomial.jacobiPoly ℝ 0 0 P).continuous.mul q.derivative.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 0 (P + 1)).eval x * q.derivative.eval x)
      MeasureTheory.volume (-1) 1 :=
    ((Polynomial.jacobiPoly ℝ 0 0 (P + 1)).continuous.mul
      q.derivative.continuous).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
    integral_jacobiPoly_zero_zero_mul_deriv_eq_zero P hdegP,
    integral_jacobiPoly_zero_zero_mul_deriv_eq_zero (P + 1) hdegP1]
  norm_num

/-- Weak-form lifting property for `radauRightPoly`: for every polynomial `q : ℝ[X]` of degree at
most `P`, `∫ x in (-1)..1, (radauRightPoly P).derivative.eval x * q.eval x = q.eval 1`. -/
theorem integral_radauRightPoly_deriv_mul_eq (P : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    ∫ x in (-1 : ℝ)..1, (radauRightPoly P).derivative.eval x * q.eval x = q.eval 1 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun x ↦ (radauRightPoly P).eval x)
    (u' := fun x ↦ (radauRightPoly P).derivative.eval x)
    (v := fun x ↦ q.eval x)
    (v' := fun x ↦ q.derivative.eval x)
    (fun x _ ↦ (radauRightPoly P).hasDerivAt x)
    (fun x _ ↦ q.hasDerivAt x)
    ((radauRightPoly P).derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)
  simp only [radauRightPoly_eval_one, one_mul, radauRightPoly_eval_neg_one, zero_mul,
    sub_zero] at hibp
  have horth := integral_radauRightPoly_mul_deriv_eq_zero P hq
  linarith

/-- Weak-form lifting property for `radauLeftPoly`: for every polynomial `q : ℝ[X]` of degree at
most `P`, `∫ x in (-1)..1, (radauLeftPoly P).derivative.eval x * q.eval x = -q.eval (-1)`. -/
theorem integral_radauLeftPoly_deriv_mul_eq (P : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    ∫ x in (-1 : ℝ)..1, (radauLeftPoly P).derivative.eval x * q.eval x = -q.eval (-1) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun x ↦ (radauLeftPoly P).eval x)
    (u' := fun x ↦ (radauLeftPoly P).derivative.eval x)
    (v := fun x ↦ q.eval x)
    (v' := fun x ↦ q.derivative.eval x)
    (fun x _ ↦ (radauLeftPoly P).hasDerivAt x)
    (fun x _ ↦ q.hasDerivAt x)
    ((radauLeftPoly P).derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)
  simp only [radauLeftPoly_eval_one, zero_mul, radauLeftPoly_eval_neg_one, one_mul,
    zero_sub] at hibp
  have horth := integral_radauLeftPoly_mul_deriv_eq_zero P hq
  linarith

end RadauCorrection

/-! ### 5. Correction Flux, Total Flux, Pointwise Divergence, and Local Matrices `(L, C, R)` -/

section TotalFluxAndMatrices

/-- Correction flux polynomial evaluated at `ξ`:
`(f̃ₙᴵ'ᴸ - f̃ₙᴰ'ᴸ) gᴸ(ξ) + (f̃ₙᴵ'ᴿ - f̃ₙᴰ'ᴿ) gᴿ(ξ)`. -/
def correctionFlux {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) : ℝ :=
  (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
      (interfaceLeftState r uCur) -
    c * interfaceLeftState r uCur) * gL.eval ξ +
  (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
      (interfaceLeftState r uNext) -
    c * interfaceRightState r uCur) * gR.eval ξ

theorem correctionFlux_def {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    correctionFlux gL gR c lam r uPrev uCur uNext = fun ξ ↦
      (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
          (interfaceLeftState r uCur) -
        c * interfaceLeftState r uCur) * gL.eval ξ +
      (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
          (interfaceLeftState r uNext) -
        c * interfaceRightState r uCur) * gR.eval ξ := rfl

@[simp, grind =]
theorem correctionFlux_apply {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) :
    correctionFlux gL gR c lam r uPrev uCur uNext ξ =
      (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
          (interfaceLeftState r uCur) -
        c * interfaceLeftState r uCur) * gL.eval ξ +
      (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
          (interfaceLeftState r uNext) -
        c * interfaceRightState r uCur) * gR.eval ξ := rfl

/-- Total transformed flux `f̃ₙ(ξ) = f̃ₙᴰ(ξ) + f̃ₙᶜ(ξ)`. -/
def totalFlux {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) : ℝ :=
  discontFluxInterpolant c r uCur ξ + correctionFlux gL gR c lam r uPrev uCur uNext ξ

theorem totalFlux_def {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    totalFlux gL gR c lam r uPrev uCur uNext = fun ξ ↦
      discontFluxInterpolant c r uCur ξ + correctionFlux gL gR c lam r uPrev uCur uNext ξ := rfl

@[simp, grind =]
theorem totalFlux_apply {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) :
    totalFlux gL gR c lam r uPrev uCur uNext ξ =
      discontFluxInterpolant c r uCur ξ + correctionFlux gL gR c lam r uPrev uCur uNext ξ := rfl

/-- Total transformed flux as a polynomial in `ℝ[X]`. -/
def totalFluxPoly {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) : ℝ[X] :=
  (∑ j : Fin (P + 1), Polynomial.C (c * uCur j) * lagrangeBasis r j) +
    Polynomial.C (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
        (interfaceLeftState r uCur) -
      c * interfaceLeftState r uCur) * gL +
    Polynomial.C (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
        (interfaceLeftState r uNext) -
      c * interfaceRightState r uCur) * gR

/-- Pointwise evaluation of `totalFluxPoly` agrees with `totalFlux`. -/
theorem totalFluxPoly_eval {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) :
    (totalFluxPoly gL gR c lam r uPrev uCur uNext).eval ξ =
      totalFlux gL gR c lam r uPrev uCur uNext ξ := by
  simp only [totalFluxPoly, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, totalFlux_apply, discontFluxInterpolant_eq_sum, correctionFlux_apply]
  rw [add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `gL.natDegree ≤ P + 1` and `gR.natDegree ≤ P + 1` (in particular for Radau correction
functions), `totalFluxPoly` has degree at most `P + 1`. -/
theorem natDegree_totalFluxPoly_le {P : ℕ} {gL gR : ℝ[X]} (hgL : gL.natDegree ≤ P + 1)
    (hgR : gR.natDegree ≤ P + 1) (c lam : ℝ) {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (uPrev uCur uNext : Fin (P + 1) → ℝ) :
    (totalFluxPoly gL gR c lam r uPrev uCur uNext).natDegree ≤ P + 1 := by
  rw [totalFluxPoly]
  have hsum : (∑ j : Fin (P + 1), Polynomial.C (c * uCur j) * lagrangeBasis r j).natDegree ≤
      P + 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_lagrangeBasis_le hr j).trans (Nat.le_succ P))
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans
      (max_le hsum ((Polynomial.natDegree_C_mul_le _ _).trans hgL)))
    ((Polynomial.natDegree_C_mul_le _ _).trans hgR))

/-- Left-boundary flux recovery: whenever `gL(-1) = 1` and `gR(-1) = 0`, `totalFlux` at `-1`
equals `laxFriedrichsInterfaceFluxLeft`. -/
theorem totalFlux_eval_neg_one {P : ℕ} {gL gR : ℝ[X]} (hgL : gL.eval (-1) = 1)
    (hgR : gR.eval (-1) = 0) (c lam : ℝ) (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    totalFlux gL gR c lam r uPrev uCur uNext (-1) =
      laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
        (interfaceLeftState r uCur) := by
  rw [totalFlux_apply, discontFluxInterpolant_apply, ← interfaceLeftState_apply,
    correctionFlux_apply, hgL, hgR]
  ring

/-- Right-boundary flux recovery: whenever `gL(1) = 0` and `gR(1) = 1`, `totalFlux` at `1`
equals `laxFriedrichsInterfaceFluxRight`. -/
theorem totalFlux_eval_one {P : ℕ} {gL gR : ℝ[X]} (hgL : gL.eval 1 = 0)
    (hgR : gR.eval 1 = 1) (c lam : ℝ) (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    totalFlux gL gR c lam r uPrev uCur uNext 1 =
      laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
        (interfaceLeftState r uNext) := by
  rw [totalFlux_apply, discontFluxInterpolant_apply, ← interfaceRightState_apply,
    correctionFlux_apply, hgL, hgR]
  ring

/-- Analytic derivative of `totalFlux gL gR c lam r uPrev uCur uNext` at every `ξ : ℝ`. -/
theorem hasDerivAt_totalFlux {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (ξ : ℝ) :
    HasDerivAt (totalFlux gL gR c lam r uPrev uCur uNext)
      (c * (∑ j : Fin (P + 1), (lagrangeBasis r j).derivative.eval ξ * uCur j) +
        (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
            (interfaceLeftState r uCur) -
          c * interfaceLeftState r uCur) * gL.derivative.eval ξ +
        (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
            (interfaceLeftState r uNext) -
          c * interfaceRightState r uCur) * gR.derivative.eval ξ) ξ := by
  have hdD := hasDerivAt_discontFluxInterpolant c r uCur ξ
  have hdL := (gL.hasDerivAt ξ).const_mul
    (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
        (interfaceLeftState r uCur) -
      c * interfaceLeftState r uCur)
  have hdR := (gR.hasDerivAt ξ).const_mul
    (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
        (interfaceLeftState r uNext) -
      c * interfaceRightState r uCur)
  have hfn : totalFlux gL gR c lam r uPrev uCur uNext = fun t ↦
      discontFluxInterpolant c r uCur t +
        ((laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
            (interfaceLeftState r uCur) -
          c * interfaceLeftState r uCur) * gL.eval t +
        (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
            (interfaceLeftState r uNext) -
          c * interfaceRightState r uCur) * gR.eval t) := by
    ext t
    simp only [totalFlux_apply, correctionFlux_apply]
  rw [hfn, add_assoc]
  exact hdD.add (hdL.add hdR)

/-- **DG equivalence for Radau FR**: integrating `(totalFluxPoly (radauLeftPoly P)
(radauRightPoly P) ...).derivative` against any test polynomial `q` of degree at most `P` yields
the exact weak DG formulation `(f̃ᴵ'ᴿ q(1) - f̃ᴵ'ᴸ q(-1)) - ∫_{-1}^1 f̃ᴰ q'`. -/
theorem integral_totalFlux_deriv_mul_eq_dgWeak (P : ℕ) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ P) :
    ∫ ξ in (-1 : ℝ)..1,
        (totalFluxPoly (radauLeftPoly P) (radauRightPoly P)
          c lam r uPrev uCur uNext).derivative.eval ξ * q.eval ξ =
      (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
          (interfaceLeftState r uNext) * q.eval 1 -
        laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
          (interfaceLeftState r uCur) * q.eval (-1)) -
        ∫ ξ in (-1 : ℝ)..1, discontFluxInterpolant c r uCur ξ * q.derivative.eval ξ := by
  let fD : ℝ[X] := ∑ j : Fin (P + 1), Polynomial.C (c * uCur j) * lagrangeBasis r j
  let αL : ℝ := laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
      (interfaceLeftState r uCur) - c * interfaceLeftState r uCur
  let αR : ℝ := laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
      (interfaceLeftState r uNext) - c * interfaceRightState r uCur
  have hpoly_eq : totalFluxPoly (radauLeftPoly P) (radauRightPoly P) c lam r uPrev uCur uNext =
      fD + Polynomial.C αL * radauLeftPoly P + Polynomial.C αR * radauRightPoly P := rfl
  have hfD_eval : ∀ ξ : ℝ, fD.eval ξ = discontFluxInterpolant c r uCur ξ := fun ξ ↦ by
    simp only [fD, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      discontFluxInterpolant_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : (fun ξ : ℝ ↦
      (totalFluxPoly (radauLeftPoly P) (radauRightPoly P)
        c lam r uPrev uCur uNext).derivative.eval ξ * q.eval ξ) =
      fun ξ : ℝ ↦
        fD.derivative.eval ξ * q.eval ξ +
          αL * ((radauLeftPoly P).derivative.eval ξ * q.eval ξ) +
          αR * ((radauRightPoly P).derivative.eval ξ * q.eval ξ) := by
    ext ξ
    rw [hpoly_eq, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hi0 : IntervalIntegrable (fun ξ : ℝ ↦ fD.derivative.eval ξ * q.eval ξ)
      MeasureTheory.volume (-1) 1 :=
    (fD.derivative.continuous.mul q.continuous).intervalIntegrable _ _
  have hiL : IntervalIntegrable
      (fun ξ : ℝ ↦ αL * ((radauLeftPoly P).derivative.eval ξ * q.eval ξ))
      MeasureTheory.volume (-1) 1 :=
    (((radauLeftPoly P).derivative.continuous.mul q.continuous).const_mul αL).intervalIntegrable _ _
  have hiR : IntervalIntegrable
      (fun ξ : ℝ ↦ αR * ((radauRightPoly P).derivative.eval ξ * q.eval ξ))
      MeasureTheory.volume (-1) 1 :=
    (((radauRightPoly P).derivative.continuous.mul
      q.continuous).const_mul αR).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun ξ ↦ fD.eval ξ) (u' := fun ξ ↦ fD.derivative.eval ξ)
    (v := fun ξ ↦ q.eval ξ) (v' := fun ξ ↦ q.derivative.eval ξ)
    (fun ξ _ ↦ fD.hasDerivAt ξ) (fun ξ _ ↦ q.hasDerivAt ξ)
    (fD.derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)
  rw [hfD_eval 1, hfD_eval (-1)] at hibp
  have hfD1 : discontFluxInterpolant c r uCur 1 = c * interfaceRightState r uCur := by
    rw [discontFluxInterpolant_apply, interfaceRightState_apply]
  have hfDm1 : discontFluxInterpolant c r uCur (-1) = c * interfaceLeftState r uCur := by
    rw [discontFluxInterpolant_apply, interfaceLeftState_apply]
  have hcongr_fD : ∫ ξ in (-1 : ℝ)..1, fD.eval ξ * q.derivative.eval ξ =
      ∫ ξ in (-1 : ℝ)..1, discontFluxInterpolant c r uCur ξ * q.derivative.eval ξ :=
    intervalIntegral.integral_congr fun ξ _ ↦ by rw [hfD_eval ξ]
  rw [hfD1, hfDm1, hcongr_fD] at hibp
  rw [hsplit, intervalIntegral.integral_add (hi0.add hiL) hiR,
    intervalIntegral.integral_add hi0 hiL, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_radauLeftPoly_deriv_mul_eq P hq,
    integral_radauRightPoly_deriv_mul_eq P hq]
  dsimp only [αL, αR]
  linarith

/-- Divergence of the total transformed flux `∂_r f̃ₙ(rᵢ)` at each solution point `rᵢ`. -/
def fluxDivergenceAtNodes {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (i : Fin (P + 1)) : ℝ :=
  deriv (totalFlux gL gR c lam r uPrev uCur uNext) (r i)

theorem fluxDivergenceAtNodes_def {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    fluxDivergenceAtNodes gL gR c lam r uPrev uCur uNext =
      fun i ↦ deriv (totalFlux gL gR c lam r uPrev uCur uNext) (r i) := rfl

@[simp, grind =]
theorem fluxDivergenceAtNodes_apply {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    fluxDivergenceAtNodes gL gR c lam r uPrev uCur uNext i =
      deriv (totalFlux gL gR c lam r uPrev uCur uNext) (r i) := rfl

/-- Pointwise flux divergence formula (``):
`∂_r f̃ₙ(rᵢ) = c (D *ᵥ uCur)ᵢ + (f̃ₙᴵ'ᴸ - f̃ₙᴰ'ᴸ) (gᴸ)'(rᵢ) + (f̃ₙᴵ'ᴿ - f̃ₙᴰ'ᴿ) (gᴿ)'(rᵢ)`. -/
theorem fluxDivergenceAtNodes_eq_pointflux {P : ℕ} (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    fluxDivergenceAtNodes gL gR c lam r uPrev uCur uNext i =
      c * (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ uCur) i +
        (laxFriedrichsInterfaceFluxLeft c lam (interfaceRightState r uPrev)
            (interfaceLeftState r uCur) -
          c * interfaceLeftState r uCur) * gL.derivative.eval (r i) +
        (laxFriedrichsInterfaceFluxRight c lam (interfaceRightState r uCur)
            (interfaceLeftState r uNext) -
          c * interfaceRightState r uCur) * gR.derivative.eval (r i) := by
  rw [fluxDivergenceAtNodes_apply,
    (hasDerivAt_totalFlux gL gR c lam r uPrev uCur uNext (r i)).deriv,
    show (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ uCur) i =
      ∑ j : Fin (P + 1),
        NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r i j * uCur j from rfl]
  simp only [lagrangeBasis_apply, NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D_apply]

/-- Gradient vector `g_r = [g'(r₀), ..., g'(r_P)]ᵀ` of a correction polynomial `g` at nodes `r`. -/
def correctionDerivVec {P : ℕ} (g : ℝ[X]) (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) : ℝ :=
  g.derivative.eval (r i)

theorem correctionDerivVec_def {P : ℕ} (g : ℝ[X]) (r : Fin (P + 1) → ℝ) :
    correctionDerivVec g r = fun i ↦ g.derivative.eval (r i) := rfl

@[simp, grind =]
theorem correctionDerivVec_apply {P : ℕ} (g : ℝ[X]) (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    correctionDerivVec g r i = g.derivative.eval (r i) := rfl

/-- Left neighbor coupling matrix `L = -(1 / h) * g_r^L * ((c + λ |c|) * lᵀ(1))`. -/
def frLocalL {P : ℕ} (h : ℝ) (gL : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  -(1 / h) • ((c + lam * |c|) •
    Matrix.vecMulVec (correctionDerivVec gL r) (endpointBasisVec r 1))

theorem frLocalL_def {P : ℕ} (h : ℝ) (gL : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    frLocalL h gL c lam r = -(1 / h) • ((c + lam * |c|) •
      Matrix.vecMulVec (correctionDerivVec gL r) (endpointBasisVec r 1)) := rfl

@[simp, grind =]
theorem frLocalL_apply {P : ℕ} (h : ℝ) (gL : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ)
    (i j : Fin (P + 1)) :
    frLocalL h gL c lam r i j =
      -(1 / h) * (c + lam * |c|) * gL.derivative.eval (r i) * (lagrangeBasis r j).eval 1 := by
  rw [frLocalL_def, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    correctionDerivVec_apply, endpointBasisVec_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Current-element local matrix
`C = -(2 / h) * [c D - (1 / 2) g_r^L (c + λ |c|) lᵀ(-1) + (1 / 2) g_r^R (λ |c| - c) lᵀ(1)]`. -/
def frLocalC {P : ℕ} (h : ℝ) (gL gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  -(2 / h) •
    (c • NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r -
      ((1 / 2) * (c + lam * |c|)) •
        Matrix.vecMulVec (correctionDerivVec gL r) (endpointBasisVec r (-1)) +
      ((1 / 2) * (lam * |c| - c)) •
        Matrix.vecMulVec (correctionDerivVec gR r) (endpointBasisVec r 1))

theorem frLocalC_def {P : ℕ} (h : ℝ) (gL gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    frLocalC h gL gR c lam r = -(2 / h) •
      (c • NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r -
        ((1 / 2) * (c + lam * |c|)) •
          Matrix.vecMulVec (correctionDerivVec gL r) (endpointBasisVec r (-1)) +
        ((1 / 2) * (lam * |c| - c)) •
          Matrix.vecMulVec (correctionDerivVec gR r) (endpointBasisVec r 1)) := rfl

@[simp, grind =]
theorem frLocalC_apply {P : ℕ} (h : ℝ) (gL gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ)
    (i j : Fin (P + 1)) :
    frLocalC h gL gR c lam r i j =
      -(2 / h) * (c * NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r i j -
        (1 / 2) * (c + lam * |c|) * gL.derivative.eval (r i) * (lagrangeBasis r j).eval (-1) +
        (1 / 2) * (lam * |c| - c) * gR.derivative.eval (r i) * (lagrangeBasis r j).eval 1) := by
  rw [frLocalC_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
    correctionDerivVec_apply, correctionDerivVec_apply, endpointBasisVec_apply,
    endpointBasisVec_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Right neighbor coupling matrix `R = -(1 / h) * g_r^R * ((c - λ |c|) * lᵀ(-1))`. -/
def frLocalR {P : ℕ} (h : ℝ) (gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  -(1 / h) • ((c - lam * |c|) •
    Matrix.vecMulVec (correctionDerivVec gR r) (endpointBasisVec r (-1)))

theorem frLocalR_def {P : ℕ} (h : ℝ) (gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ) :
    frLocalR h gR c lam r = -(1 / h) • ((c - lam * |c|) •
      Matrix.vecMulVec (correctionDerivVec gR r) (endpointBasisVec r (-1))) := rfl

@[simp, grind =]
theorem frLocalR_apply {P : ℕ} (h : ℝ) (gR : ℝ[X]) (c lam : ℝ) (r : Fin (P + 1) → ℝ)
    (i j : Fin (P + 1)) :
    frLocalR h gR c lam r i j =
      -(1 / h) * (c - lam * |c|) * gR.derivative.eval (r i) * (lagrangeBasis r j).eval (-1) := by
  rw [frLocalR_def, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    correctionDerivVec_apply, endpointBasisVec_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Main local-matrix theorem (`(L, C, R)` decomposition)**:
the semi-discrete FR right-hand side
`-(2 / h) • fluxDivergenceAtNodes gL gR c lam r uPrev uCur uNext` equals
`frLocalL h gL c lam r *ᵥ uPrev + frLocalC h gL gR c lam r *ᵥ uCur +
frLocalR h gR c lam r *ᵥ uNext`. -/
theorem semiDiscreteFR_eq_LCR {P : ℕ} (h : ℝ) (gL gR : ℝ[X]) (c lam : ℝ)
    (r uPrev uCur uNext : Fin (P + 1) → ℝ) :
    -(2 / h) • fluxDivergenceAtNodes gL gR c lam r uPrev uCur uNext =
      frLocalL h gL c lam r *ᵥ uPrev +
        frLocalC h gL gR c lam r *ᵥ uCur +
        frLocalR h gR c lam r *ᵥ uNext := by
  have hL : frLocalL h gL c lam r *ᵥ uPrev =
      (-(1 / h) * (c + lam * |c|) * interfaceRightState r uPrev) • correctionDerivVec gL r := by
    rw [frLocalL_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_endpointBasisVec, ← interfaceRightState_apply,
      smul_smul, smul_smul]
  have hR : frLocalR h gR c lam r *ᵥ uNext =
      (-(1 / h) * (c - lam * |c|) * interfaceLeftState r uNext) • correctionDerivVec gR r := by
    rw [frLocalR_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_endpointBasisVec, ← interfaceLeftState_apply,
      smul_smul, smul_smul]
  have hC : frLocalC h gL gR c lam r *ᵥ uCur =
      -(2 / h) • (c • (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ uCur) -
        ((1 / 2) * (c + lam * |c|) * interfaceLeftState r uCur) • correctionDerivVec gL r +
        ((1 / 2) * (lam * |c| - c) * interfaceRightState r uCur) • correctionDerivVec gR r) := by
    rw [frLocalC_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, op_smul_eq_smul, dotProduct_endpointBasisVec,
      dotProduct_endpointBasisVec, ← interfaceLeftState_apply, ← interfaceRightState_apply,
      smul_smul, smul_smul]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    fluxDivergenceAtNodes_eq_pointflux, laxFriedrichsInterfaceFluxLeft_bilinear,
    laxFriedrichsInterfaceFluxRight_bilinear, hL, hR, hC, correctionDerivVec_apply]
  ring

/-- Constant-state annihilation: for injective nodes `r`, `(L + C + R) *ᵥ (fun _ ↦ 1) = 0`. -/
theorem frLocalL_add_frLocalC_add_frLocalR_mulVec_one {P : ℕ} (h : ℝ) (gL gR : ℝ[X])
    (c lam : ℝ) {r : Fin (P + 1) → ℝ} (hr : Function.Injective r) :
    (frLocalL h gL c lam r + frLocalC h gL gR c lam r + frLocalR h gR c lam r) *ᵥ
      (fun _ ↦ 1) = 0 := by
  have hsum :
      (frLocalL h gL c lam r + frLocalC h gL gR c lam r + frLocalR h gR c lam r) *ᵥ
        (fun _ ↦ 1) =
      -(2 / h) • fluxDivergenceAtNodes gL gR c lam r (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, semiDiscreteFR_eq_LCR]
  rw [hsum]
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, fluxDivergenceAtNodes_eq_pointflux,
    interfaceLeftState_const hr, interfaceRightState_const hr]
  have hD : (NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D r *ᵥ fun _ ↦ (1 : ℝ)) i = 0 := by
    rw [Matrix.mulVec]
    simpa [dotProduct, mul_one] using
      NumericalAnalysis.DiscontinuousGalerkin.sum_diffMatrix1D_row hr i
  rw [hD, (laxFriedrichsInterfaceFlux_consistent c lam 1).1,
    (laxFriedrichsInterfaceFlux_consistent c lam 1).2]
  ring

/-- Upwind decoupling (`lam = 1`, `0 ≤ c`): the right-neighbor coupling matrix `frLocalR` vanishes
identically. -/
theorem frLocalR_eq_zero_of_upwind {P : ℕ} (h : ℝ) (gR : ℝ[X]) {c : ℝ} (hc : 0 ≤ c)
    (r : Fin (P + 1) → ℝ) : frLocalR h gR c 1 r = 0 := by
  ext i j
  rw [frLocalR_apply, Matrix.zero_apply, one_mul, abs_of_nonneg hc, sub_self, mul_zero,
    zero_mul, zero_mul]

/-- Downwind decoupling (`lam = 1`, `c ≤ 0`): the left-neighbor coupling matrix `frLocalL`
vanishes identically. -/
theorem frLocalL_eq_zero_of_downwind {P : ℕ} (h : ℝ) (gL : ℝ[X]) {c : ℝ} (hc : c ≤ 0)
    (r : Fin (P + 1) → ℝ) : frLocalL h gL c 1 r = 0 := by
  ext i j
  rw [frLocalL_apply, Matrix.zero_apply, one_mul, abs_of_nonpos hc, add_neg_cancel, mul_zero,
    zero_mul, zero_mul]

end TotalFluxAndMatrices

/-! ### 6. Explicit Low-Order Witnesses (`P = 0` and `P = 1`) -/

section Witnesses

/-- At `P = 0`, the unique Gauss solution node is `0`. -/
theorem gaussSolutionNodes_zero_zero : gaussSolutionNodes 0 0 = 0 := by
  rw [gaussSolutionNodes_apply]
  exact Polynomial.jacobiZero_legendre_one.1

/-- Closed form of the right Radau polynomial at `P = 0`: `(1 / 2) * (1 + X)`. -/
theorem radauRightPoly_zero : radauRightPoly 0 = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
  rw [radauRightPoly_def, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one]
  norm_num

/-- Closed form of the left Radau polynomial at `P = 0`: `(1 / 2) * (1 - X)`. -/
theorem radauLeftPoly_zero : radauLeftPoly 0 = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := by
  rw [radauLeftPoly_def, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one]
  norm_num

/-- At `P = 0` with upwind flux (`lam = 1`, `0 ≤ c`), `frLocalL` has unique entry `c / h`. -/
theorem frLocalL_zero_upwind (h : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    frLocalL h (radauLeftPoly 0) c 1 (gaussSolutionNodes 0) 0 0 = c / h := by
  have hg : (radauLeftPoly 0).derivative = Polynomial.C (-1 / 2 : ℝ) := by
    rw [radauLeftPoly_zero, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, mul_neg, mul_one,
      ← Polynomial.C_neg]
    congr 1
    norm_num
  have hl : (lagrangeBasis (gaussSolutionNodes 0) 0).eval 1 = 1 := by
    rw [lagrangeBasis_eval_eq_prod]
    simp
  rw [frLocalL_apply, hg, hl, Polynomial.eval_C, one_mul, abs_of_nonneg hc]
  ring

/-- At `P = 0` with upwind flux (`lam = 1`, `0 ≤ c`), `frLocalC` has unique entry `-(c / h)`. -/
theorem frLocalC_zero_upwind (h : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    frLocalC h (radauLeftPoly 0) (radauRightPoly 0) c 1 (gaussSolutionNodes 0) 0 0 = -(c / h) := by
  have hgL : (radauLeftPoly 0).derivative = Polynomial.C (-1 / 2 : ℝ) := by
    rw [radauLeftPoly_zero, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, mul_neg, mul_one,
      ← Polynomial.C_neg]
    congr 1
    norm_num
  have hD : NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D (gaussSolutionNodes 0) 0 0 =
      0 := by
    have hrow := NumericalAnalysis.DiscontinuousGalerkin.sum_diffMatrix1D_row
      (injective_gaussSolutionNodes 0) 0
    rw [Fin.sum_univ_one] at hrow
    exact hrow
  have hlm1 : (lagrangeBasis (gaussSolutionNodes 0) 0).eval (-1) = 1 := by
    rw [lagrangeBasis_eval_eq_prod]
    simp
  rw [frLocalC_apply, hD, hgL, hlm1, Polynomial.eval_C, one_mul, abs_of_nonneg hc]
  ring

/-- Combined `P = 0` upwind finite-volume recovery witness (`frLocalL = c/h`, `frLocalC = -c/h`,
`frLocalR = 0`). -/
theorem witness_fr_P0_upwind (h : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    radauLeftPoly 0 = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) ∧
      radauRightPoly 0 = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) ∧
      frLocalL h (radauLeftPoly 0) c 1 (gaussSolutionNodes 0) 0 0 = c / h ∧
      frLocalC h (radauLeftPoly 0) (radauRightPoly 0) c 1 (gaussSolutionNodes 0) 0 0 = -(c / h) ∧
      frLocalR h (radauRightPoly 0) c 1 (gaussSolutionNodes 0) = 0 :=
  ⟨radauLeftPoly_zero, radauRightPoly_zero, frLocalL_zero_upwind h hc,
    frLocalC_zero_upwind h hc, frLocalR_eq_zero_of_upwind h (radauRightPoly 0) hc _⟩

private theorem jacobiPoly_zero_zero_two :
    Polynomial.jacobiPoly ℝ 0 0 2 = Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 2 : ℝ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hc22 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast, Nat.choose_self]
    norm_num
  have hc21 : Ring.choose (2 : ℝ) (2 - 1) = 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num
  have hc42 : Ring.choose ((2 : ℝ) + 0 + 0 + 2) 2 = 6 := by
    rw [show (2 : ℝ) + 0 + 0 + 2 = ((4 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num [show Nat.choose 4 2 = 6 by decide]
  simp only [zero_add, Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Ring.choose_zero_right, Ring.choose_one_right, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, hc22,
    hc21, hc42]
  norm_num
  ring

/-- Explicit `P = 1` Gauss solution nodes: `![-(1 / √3), 1 / √3]`. -/
theorem gaussSolutionNodes_one_eq :
    gaussSolutionNodes 1 = ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3] := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let pts : Fin 2 → ℝ := ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3]
  have hmono_pts : StrictMono pts := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · dsimp [pts]
      linarith [div_pos one_pos hpos]
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hroot_pts : ∀ i : Fin 2, (Polynomial.jacobiPoly ℝ 0 0 2).eval (pts i) = 0 := by
    intro i
    rw [jacobiPoly_zero_zero_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    fin_cases i <;> dsimp [pts]
    · field_simp [hpos.ne']
      nlinarith [hsq]
    · field_simp [hpos.ne']
      nlinarith [hsq]
  have hne : Polynomial.jacobiPoly ℝ 0 0 2 ≠ 0 :=
    Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 2
  have hcard : (Polynomial.jacobiPoly ℝ 0 0 2).roots.toFinset.card = 2 :=
    Polynomial.card_roots_toFinset_jacobiPoly (by norm_num) (by norm_num) 2
  have hmem_pts : ∀ i : Fin 2, pts i ∈ (Polynomial.jacobiPoly ℝ 0 0 2).roots.toFinset :=
    fun i ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroot_pts i))
  have hmem_gauss : ∀ i : Fin 2,
      gaussSolutionNodes 1 i ∈ (Polynomial.jacobiPoly ℝ 0 0 2).roots.toFinset :=
    fun i ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
      (eval_legendre_gaussSolutionNodes 1 i))
  have h1 := Finset.orderEmbOfFin_unique hcard hmem_gauss (strictMono_gaussSolutionNodes 1)
  have h2 := Finset.orderEmbOfFin_unique hcard hmem_pts hmono_pts
  exact h1.trans h2.symm

/-- First `P = 1` Gauss solution node: `gaussSolutionNodes 1 0 = -(1 / √3)`. -/
theorem gaussSolutionNodes_one_zero : gaussSolutionNodes 1 0 = -(1 / Real.sqrt 3) := by
  rw [gaussSolutionNodes_one_eq]; rfl

/-- Second `P = 1` Gauss solution node: `gaussSolutionNodes 1 1 = 1 / √3`. -/
theorem gaussSolutionNodes_one_one : gaussSolutionNodes 1 1 = 1 / Real.sqrt 3 := by
  rw [gaussSolutionNodes_one_eq]; rfl

/-- Non-vacuity witness for the `P = 1` Radau polynomials and nontrivial DG orthogonality against
`q = X` (whose derivative `1` is nonzero). -/
theorem witness_radau_P1 :
    (radauRightPoly 1).natDegree = 2 ∧
      (radauLeftPoly 1).natDegree = 2 ∧
      (radauRightPoly 1).eval (-1) = 0 ∧
      (radauRightPoly 1).eval 1 = 1 ∧
      (radauLeftPoly 1).eval (-1) = 1 ∧
      (radauLeftPoly 1).eval 1 = 0 ∧
      ∫ x in (-1 : ℝ)..1, (radauRightPoly 1).eval x * (Polynomial.X : ℝ[X]).derivative.eval x = 0 :=
  ⟨natDegree_radauRightPoly 1, natDegree_radauLeftPoly 1, radauRightPoly_eval_neg_one 1,
    radauRightPoly_eval_one 1, radauLeftPoly_eval_neg_one 1, radauLeftPoly_eval_one 1,
    integral_radauRightPoly_mul_deriv_eq_zero 1 (by simp)⟩

/-- Non-vacuity witness at `P = 1` (`h = 2`, `c = 1`, `lam = 1`) for the `(L, C, R)` matrix form
and constant-state kernel. -/
theorem witness_fr_P1_nontrivial (uPrev uCur uNext : Fin 2 → ℝ) :
    -(2 / (2 : ℝ)) • fluxDivergenceAtNodes (radauLeftPoly 1) (radauRightPoly 1) 1 1
        (gaussSolutionNodes 1) uPrev uCur uNext =
      frLocalL 2 (radauLeftPoly 1) 1 1 (gaussSolutionNodes 1) *ᵥ uPrev +
        frLocalC 2 (radauLeftPoly 1) (radauRightPoly 1) 1 1 (gaussSolutionNodes 1) *ᵥ uCur +
        frLocalR 2 (radauRightPoly 1) 1 1 (gaussSolutionNodes 1) *ᵥ uNext ∧
      (frLocalL 2 (radauLeftPoly 1) 1 1 (gaussSolutionNodes 1) +
        frLocalC 2 (radauLeftPoly 1) (radauRightPoly 1) 1 1 (gaussSolutionNodes 1) +
        frLocalR 2 (radauRightPoly 1) 1 1 (gaussSolutionNodes 1)) *ᵥ (fun _ ↦ 1) = 0 :=
  ⟨semiDiscreteFR_eq_LCR 2 (radauLeftPoly 1) (radauRightPoly 1) 1 1
      (gaussSolutionNodes 1) uPrev uCur uNext,
    frLocalL_add_frLocalC_add_frLocalR_mulVec_one 2 (radauLeftPoly 1) (radauRightPoly 1) 1 1
      (injective_gaussSolutionNodes 1)⟩

end Witnesses

end Papers.arxiv_2107_10155
