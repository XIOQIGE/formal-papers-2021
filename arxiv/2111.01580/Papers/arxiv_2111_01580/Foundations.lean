module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Static Potential Vector Fields in $\mathbb{R}^4$ and Generalized Cauchy–Riemann Systems

Foundational definitions, coordinate calculus API, Section 1 PDE equivalences, Jacobian/Hessian
principal invariants, and shared Section 2 hyperbolic/axial-hyperbolic PDE predicates for static
potential vector fields in $\mathbb{R}^4$.

## Main declarations

* Coordinate calculus, cylindrical coordinates, divergence, and conjugation:
  `partialDeriv`, `partialDeriv2`, `partialDeriv_def`, `partialDeriv2_def`,
  `partialDeriv_eq_gradient`, `partialDeriv_of_hasFDerivAt`, `partialDeriv2_comm`,
  `laplacian_eq_sum_partialDeriv2`, `contDiffAt_partialDeriv`, `partialDeriv_neg`,
  `partialDeriv_mul`, `divergence`, `divergence_def`, `divergence_smul`,
  `partialDeriv_gradient_eq_partialDeriv2`, `differentiableAt_gradient_of_contDiffAt`,
  `divergence_gradient_eq_laplacian`, `clm_apply_vec4`, `hasFDerivAt_coord`,
  `cylRho`, `cylRho_def`, `cylRho_nonneg`, `cylRho_sq`, `cylToCart`, `cylToCart_def`,
  `cylToCart_zero`, `cylToCart_one`, `cylToCart_two`, `cylToCart_three`, `cylRho_cylToCart`,
  `cylRho_pos_of_three_pos`, `hasFDerivAt_cylRho`, `partialDeriv_cylRho_zero`,
  `partialDeriv_cylRho_pos`, `contDiffAt_cylRho`, `quatConjVec`, `quatConjVec_def`,
  `quatConjVec_zero`, `quatConjVec_one`, `quatConjVec_two`, `quatConjVec_three`,
  `quatConjVec_coord_pos`, `differentiableAt_quatConjVec_comp`, `quatConjVec_eq_star`,
  `quatConjVec_involutive`, `quatConjVec_eq_zero_iff`.
* Section 1 static potential fields, generalized Cauchy–Riemann systems, and critical sets:
  `IsCurlFreeAt`, `IsStaticPotentialFieldAt`, `IsGenCRSystemAt`,
  `isStaticPotentialFieldAt_iff_isGenCRSystemAt`, `IsContinuityEqAt`, `laplaceBeltrami`,
  `laplaceBeltrami_def`, `isStaticPotentialFieldAt_gradient_iff_isContinuityEqAt`,
  `laplaceBeltrami_eq_zero_iff_isContinuityEqAt`, `IsRieszSystemAt`, `IsHodgeSystemAt`,
  `IsAxialSymmAt`, `IsFirstIntegralAt`, `IsCriticalPoint`, `criticalSet`,
  `isFirstIntegralAt_of_isCriticalPoint`, `isRieszSystemAt_iff_static`,
  `isContinuityEqAt_one_iff_laplacian`, `isCriticalPoint_iff_quatConjVec_gradient_eq_zero`,
  `isAxialSymmAt_iff_quatConjVec`.
* Jacobian/Hessian matrix, characteristic polynomial, principal invariants, and degenerate sets:
  `jacobianMatrix`, `jacobianMatrix_def`, `jacobianMatrix_gradient_isSymm`,
  `principalInvariant1`, `principalInvariant2`, `principalInvariant3`, `principalInvariant4`,
  `principalInvariant1_def`, `principalInvariant2_def`, `principalInvariant3_def`,
  `principalInvariant4_def`, `charpoly_eq_principalInvariants`,
  `principalInvariant1_eq_divergence`, `principalInvariant4_eq_det`,
  `secondInvariant_formula_counterexample`, `IsDegeneratePoint`, `degenerateSet`, `IsQuatC1On`.
* Shared Section 2 hyperbolic and axial-hyperbolic PDE predicates and specializations:
  `IsAlphaHyperbolicFieldAt`, `IsAlphaHyperbolicCRAt`, `IsWeinsteinHarmonicAt`,
  `IsAlphaHyperbolicHarmonicPotentialOn`, `IsAlphaAxialFieldAt`, `IsAlphaAxialCRAt`,
  `IsAxialWeinsteinHarmonicAt`, `IsAlphaAxialHyperbolicHarmonicPotentialOn`,
  `isAlphaHyperbolicCRAt_two_iff_isHodgeSystemAt`,
  `isAlphaHyperbolicCRAt_zero_iff_isRieszSystemAt`,
  `isWeinsteinHarmonicAt_zero_iff_laplacian`.

## Source correspondence

Formalizes Section 1 and the shared Section 2 PDE definitions (`\label{conservative-system-4}`,
`\label{Liouville-eq-4}`, `\label{Bryukhov-general-4}`, `\label{Liouville-eq-4-expanded}`,
`\label{orthogonality-Maxwell-electric}`, `\label{Hessian-matrix-4}`,
`\label{characteristic lambda-4}`, `\label{alpha-hyperbolic-isotropic-system-4}`,
`\label{H_4^alpha-system}`, `\label{alpha-hyperbolic-4}`,
`\label{alpha-axial-isotropic-system-4}`, `\label{eq:A_4^alpha-system}`,
`\label{alpha-axial-hyperbolic-4}`) of Dmitry Bryukhov, *Potential Vector Fields in $\mathbb{R}^4$
and New Generalizations of the Cauchy-Riemann System*, `arXiv:2111.01580v2`.

## Formalization notes

* The displayed formula for the second principal invariant of a symmetric $4 \times 4$ matrix
  in Section 1 omits the six squared off-diagonal terms
  $-(J_{01}^2 + J_{02}^2 + J_{03}^2 + J_{12}^2 + J_{13}^2 + J_{23}^2)$ (witnessed by
  `secondInvariant_formula_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Polynomial Quaternion

/-! ### Coordinate partial derivatives, cylindrical coordinates, divergence, and conjugation -/

/-- Coordinate partial derivative $\partial f / \partial x_i$ at `x` in
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def partialDeriv (f : EuclideanSpace ℝ (Fin 4) → ℝ) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Second-order coordinate partial derivative $\partial^2 f / (\partial x_j \partial x_i)$ at `x`
in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def partialDeriv2 (f : EuclideanSpace ℝ (Fin 4) → ℝ) (i j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  partialDeriv (partialDeriv f i) j x

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (f : EuclideanSpace ℝ (Fin 4) → ℝ) (i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Definitional unfolding of `partialDeriv2`. -/
theorem partialDeriv2_def (f : EuclideanSpace ℝ (Fin 4) → ℝ) (i j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv2 f i j x = partialDeriv (partialDeriv f i) j x := rfl

/-- The `i`-th coordinate partial derivative of `f` at `x` equals the `i`-th component of
`gradient f x`. -/
theorem partialDeriv_eq_gradient (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    partialDeriv f i x = gradient f x i := by
  rw [partialDeriv_def, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  have hsingle : EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.basisFun (Fin 4) ℝ i := by
    rw [EuclideanSpace.basisFun_apply]
  rw [hsingle, EuclideanSpace.inner_basisFun_real]

/-- Evaluation of `partialDeriv f i x` from a Fréchet derivative witness `HasFDerivAt f f' x`. -/
theorem partialDeriv_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f f' x) (i : Fin 4) :
    partialDeriv f i x = f' (EuclideanSpace.single i 1) := by
  rw [partialDeriv_def, hf.fderiv]

/-- Fréchet derivative of the `i`-th coordinate projection on `EuclideanSpace ℝ (Fin 4)`. -/
theorem hasFDerivAt_coord (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Expansion of a continuous linear functional on `EuclideanSpace ℝ (Fin 4)` in the standard
coordinate basis. -/
theorem clm_apply_vec4 (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) +
      v 2 * L (EuclideanSpace.single 2 1) + v 3 * L (EuclideanSpace.single 3 1) := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 + v 3 • EuclideanSpace.single 3 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma partialDeriv2_eq_fderiv_fderiv {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    partialDeriv2 f i j x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right h12).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hclm : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [partialDeriv2_def, partialDeriv_def]
  have heq : partialDeriv f i = ev ∘ fderiv ℝ f := rfl
  rw [heq, hclm.fderiv]
  rfl

/-- Symmetry of mixed second partial derivatives for functions that are $C^2$ at `x`. -/
theorem partialDeriv2_comm {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    partialDeriv2 f i j x = partialDeriv2 f j i x := by
  rw [partialDeriv2_eq_fderiv_fderiv hf i j, partialDeriv2_eq_fderiv_fderiv hf j i]
  exact hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- For a function $C^2$ at `x`, `Laplacian.laplacian f x` equals the sum of its four unmixed
second coordinate partial derivatives. -/
theorem laplacian_eq_sum_partialDeriv2 {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x = ∑ i : Fin 4, partialDeriv2 f i i x := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 4) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    partialDeriv2_eq_fderiv_fderiv hf i i]
  rfl

/-- If `h` is $C^2$ at `x`, then each coordinate partial derivative `partialDeriv h i` is $C^1$
at `x`. -/
theorem contDiffAt_partialDeriv {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : ContDiffAt ℝ 2 h x) (i : Fin 4) :
    ContDiffAt ℝ 1 (partialDeriv h i) x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  let ev : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  exact ev.contDiff.contDiffAt.comp x (hh.fderiv_right h12)

/-- Negation rule for `partialDeriv`. -/
theorem partialDeriv_neg {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (i : Fin 4) :
    partialDeriv (fun y ↦ -f y) i x = -partialDeriv f i x := by
  rw [partialDeriv_def, partialDeriv_def, fderiv_fun_neg, neg_apply]

/-- Product rule for `partialDeriv` when `f` and `g` are differentiable at `x`. -/
theorem partialDeriv_mul {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    partialDeriv (fun y ↦ f y * g y) i x =
      partialDeriv f i x * g x + f x * partialDeriv g i x := by
  have hm : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt hm i]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def]
  ring

/-- Euclidean divergence $\mathrm{div}\,V(x) = \sum_{i=0}^3 \partial V_i / \partial x_i$. -/
noncomputable def divergence (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin 4, partialDeriv (fun y ↦ V y i) i x

/-- Definitional unfolding of `divergence`. -/
theorem divergence_def (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    divergence V x = ∑ i : Fin 4, partialDeriv (fun y ↦ V y i) i x := rfl

/-- Product rule for `divergence (fun y ↦ φ y • V y) x` when `φ` and `V` are differentiable at
`x`. -/
theorem divergence_smul {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : DifferentiableAt ℝ φ x)
    (hV : DifferentiableAt ℝ V x) :
    divergence (fun y ↦ φ y • V y) x =
      φ x * divergence V x + ∑ i : Fin 4, partialDeriv φ i x * V x i := by
  rw [divergence_def, divergence_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hVi : DifferentiableAt ℝ (fun y ↦ V y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hV
  change partialDeriv (fun y ↦ φ y * V y i) i x =
    φ x * partialDeriv (fun y ↦ V y i) i x + partialDeriv φ i x * V x i
  rw [partialDeriv_mul hφ hVi i]
  ring

/-- The `m`-th coordinate partial derivative of the `l`-th component of `gradient h` equals the
second coordinate partial derivative `partialDeriv2 h l m`. -/
theorem partialDeriv_gradient_eq_partialDeriv2 {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (l m : Fin 4) :
    partialDeriv (fun y ↦ gradient h y l) m x = partialDeriv2 h l m x := by
  have heq : (fun y ↦ gradient h y l) = partialDeriv h l :=
    funext fun y ↦ (partialDeriv_eq_gradient h y l).symm
  rw [heq, partialDeriv2_def]

/-- If `h` is $C^2$ at `x`, then `gradient h` is differentiable at `x`. -/
theorem differentiableAt_gradient_of_contDiffAt {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : ContDiffAt ℝ 2 h x) :
    DifferentiableAt ℝ (gradient h) x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hdf : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right h12).differentiableAt one_ne_zero
  let dualInv := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    dualInv.toContinuousLinearEquiv.toContinuousLinearMap
  exact D.differentiableAt.comp x hdf

/-- For a function $C^2$ at `x`, the Euclidean divergence of `gradient h` equals
`Laplacian.laplacian h x`. -/
theorem divergence_gradient_eq_laplacian {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : ContDiffAt ℝ 2 h x) :
    divergence (gradient h) x = Laplacian.laplacian h x := by
  rw [divergence_def, laplacian_eq_sum_partialDeriv2 hh]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_gradient_eq_partialDeriv2 i i

/-- Cylindrical radial coordinate $\rho(x) = \sqrt{x_1^2 + x_2^2 + x_3^2}$ on
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def cylRho (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- Definitional unfolding of `cylRho`. -/
theorem cylRho_def (x : EuclideanSpace ℝ (Fin 4)) :
    cylRho x = Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := rfl

/-- The cylindrical radial coordinate `cylRho x` is always nonnegative. -/
@[simp]
theorem cylRho_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ cylRho x :=
  Real.sqrt_nonneg _

/-- The square of `cylRho x` equals $x_1^2 + x_2^2 + x_3^2$. -/
@[simp]
theorem cylRho_sq (x : EuclideanSpace ℝ (Fin 4)) :
    cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Cylindrical-to-Cartesian coordinate map
$(x_0, \rho, \theta, \psi) \mapsto (x_0, \rho \cos\theta, \rho \sin\theta \cos\psi,
\rho \sin\theta \sin\psi)$. -/
noncomputable def cylToCart (x₀ ρ θ ψ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![x₀, ρ * Real.cos θ, ρ * Real.sin θ * Real.cos ψ, ρ * Real.sin θ * Real.sin ψ]

/-- Definitional unfolding of `cylToCart`. -/
theorem cylToCart_def (x₀ ρ θ ψ : ℝ) :
    cylToCart x₀ ρ θ ψ =
      WithLp.toLp 2
        ![x₀, ρ * Real.cos θ, ρ * Real.sin θ * Real.cos ψ, ρ * Real.sin θ * Real.sin ψ] := rfl

/-- Zeroth Cartesian coordinate of `cylToCart x₀ ρ θ ψ`. -/
@[simp]
theorem cylToCart_zero (x₀ ρ θ ψ : ℝ) : cylToCart x₀ ρ θ ψ 0 = x₀ := rfl

/-- First Cartesian coordinate of `cylToCart x₀ ρ θ ψ`. -/
@[simp]
theorem cylToCart_one (x₀ ρ θ ψ : ℝ) : cylToCart x₀ ρ θ ψ 1 = ρ * Real.cos θ := rfl

/-- Second Cartesian coordinate of `cylToCart x₀ ρ θ ψ`. -/
@[simp]
theorem cylToCart_two (x₀ ρ θ ψ : ℝ) :
    cylToCart x₀ ρ θ ψ 2 = ρ * Real.sin θ * Real.cos ψ := rfl

/-- Third Cartesian coordinate of `cylToCart x₀ ρ θ ψ`. -/
@[simp]
theorem cylToCart_three (x₀ ρ θ ψ : ℝ) :
    cylToCart x₀ ρ θ ψ 3 = ρ * Real.sin θ * Real.sin ψ := rfl

/-- Evaluation of `cylRho` on the image of `cylToCart` for nonnegative radius `0 ≤ ρ`. -/
theorem cylRho_cylToCart {x₀ ρ θ ψ : ℝ} (hρ : 0 ≤ ρ) :
    cylRho (cylToCart x₀ ρ θ ψ) = ρ := by
  rw [cylRho_def, cylToCart_one, cylToCart_two, cylToCart_three]
  have hsum :
      (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ * Real.cos ψ) ^ 2 +
        (ρ * Real.sin θ * Real.sin ψ) ^ 2 = ρ ^ 2 := by
    calc
      (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ * Real.cos ψ) ^ 2 +
          (ρ * Real.sin θ * Real.sin ψ) ^ 2
        = ρ ^ 2 * Real.cos θ ^ 2 +
            ρ ^ 2 * Real.sin θ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq]; ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsum, Real.sqrt_sq hρ]

/-- If `0 < x 3`, then `0 < cylRho x`. -/
theorem cylRho_pos_of_three_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) :
    0 < cylRho x := by
  rw [cylRho_def]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_pos_of_pos hx])

private lemma hasFDerivAt_cylRho_sq (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
        (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa [mul_comm, pow_one] using ((hasFDerivAt_coord 1 x).pow 2)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2 ^ 2)
      ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
    simpa [mul_comm, pow_one] using ((hasFDerivAt_coord 2 x).pow 2)
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3 ^ 2)
      ((2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
    simpa [mul_comm, pow_one] using ((hasFDerivAt_coord 3 x).pow 2)
  exact (h1.add h2).add h3

/-- Fréchet derivative of `cylRho` at any point where `0 < cylRho x`. -/
theorem hasFDerivAt_cylRho {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    HasFDerivAt cylRho
      ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
        (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← cylRho_sq]; positivity
  let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hsqrt : HasFDerivAt cylRho
      ((1 / (2 * cylRho x)) •
        ((2 * x 1) • P 1 + (2 * x 2) • P 2 + (2 * x 3) • P 3)) x :=
    (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt x (hasFDerivAt_cylRho_sq x)
  have hclm :
      (1 / (2 * cylRho x)) • ((2 * x 1) • P 1 + (2 * x 2) • P 2 + (2 * x 3) • P 3) =
        (x 1 / cylRho x) • P 1 + (x 2 / cylRho x) • P 2 + (x 3 / cylRho x) • P 3 := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P, EuclideanSpace.coe_proj]
    field_simp [hx.ne']
  exact hclm ▸ hsqrt

/-- Partial derivative of `cylRho` with respect to `x₀` vanishes wherever `0 < cylRho x`. -/
theorem partialDeriv_cylRho_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    partialDeriv cylRho 0 x = 0 := by
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_cylRho hx) 0]
  simp

/-- Partial derivative of `cylRho` with respect to `x_m` ($m \in \{1, 2, 3\}$) equals
$x_m / \rho(x)$ wherever `0 < cylRho x`. -/
theorem partialDeriv_cylRho_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    {m : Fin 4} (hm : m ≠ 0) :
    partialDeriv cylRho m x = x m / cylRho x := by
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_cylRho hx) m]
  fin_cases m
  · exact absurd rfl hm
  · simp
  · simp
  · simp

/-- `cylRho` is smooth ($C^\infty$) at every point with `0 < cylRho x`. -/
theorem contDiffAt_cylRho {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    ContDiffAt ℝ ⊤ cylRho x := by
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← cylRho_sq]; positivity
  have hsq : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)).contDiffAt
  exact ContDiffAt.sqrt hsq hsq_pos.ne'

/-- Quaternion conjugation on `EuclideanSpace ℝ (Fin 4)`, mapping
$(u_0, u_1, u_2, u_3) \mapsto (u_0, -u_1, -u_2, -u_3)$. -/
def quatConjVec (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![u 0, -u 1, -u 2, -u 3]

/-- Definitional unfolding of `quatConjVec`. -/
theorem quatConjVec_def (u : EuclideanSpace ℝ (Fin 4)) :
    quatConjVec u = WithLp.toLp 2 ![u 0, -u 1, -u 2, -u 3] := rfl

/-- Zeroth coordinate of `quatConjVec u`. -/
@[simp]
theorem quatConjVec_zero (u : EuclideanSpace ℝ (Fin 4)) : quatConjVec u 0 = u 0 := rfl

/-- First coordinate of `quatConjVec u`. -/
@[simp]
theorem quatConjVec_one (u : EuclideanSpace ℝ (Fin 4)) : quatConjVec u 1 = -u 1 := rfl

/-- Second coordinate of `quatConjVec u`. -/
@[simp]
theorem quatConjVec_two (u : EuclideanSpace ℝ (Fin 4)) : quatConjVec u 2 = -u 2 := rfl

/-- Third coordinate of `quatConjVec u`. -/
@[simp]
theorem quatConjVec_three (u : EuclideanSpace ℝ (Fin 4)) : quatConjVec u 3 = -u 3 := rfl

/-- For every nonzero coordinate index `m ≠ 0`, `quatConjVec u m = -u m`. -/
theorem quatConjVec_coord_pos (u : EuclideanSpace ℝ (Fin 4)) {m : Fin 4} (hm : m ≠ 0) :
    quatConjVec u m = -u m := by
  fin_cases m
  · exact absurd rfl hm
  · rfl
  · rfl
  · rfl

/-- Quaternion conjugation on `EuclideanSpace ℝ (Fin 4)` is involutive. -/
@[simp]
theorem quatConjVec_involutive (u : EuclideanSpace ℝ (Fin 4)) :
    quatConjVec (quatConjVec u) = u := by
  ext i
  fin_cases i <;> simp

/-- `quatConjVec u = 0` if and only if `u = 0`. -/
@[simp]
theorem quatConjVec_eq_zero_iff (u : EuclideanSpace ℝ (Fin 4)) :
    quatConjVec u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 := congrArg quatConjVec h
    rw [quatConjVec_involutive] at h0
    ext i
    rw [h0]
    fin_cases i <;> simp
  · intro h
    subst h
    ext i
    fin_cases i <;> simp

/-- Composition with `quatConjVec` preserves differentiability at `x`. -/
theorem differentiableAt_quatConjVec_comp
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ quatConjVec (u y)) x := by
  let Lₗ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := quatConjVec
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
      map_smul' := fun c a ↦ by
        ext i; fin_cases i <;> simp }
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := Lₗ.toContinuousLinearMap
  exact L.differentiableAt.comp x hu

/-- `quatConjVec` corresponds to quaternion conjugation `star` under
`Quaternion.linearIsometryEquivTuple`. -/
theorem quatConjVec_eq_star (q : ℍ) :
    quatConjVec (Quaternion.linearIsometryEquivTuple q) =
      Quaternion.linearIsometryEquivTuple (star q) := by
  ext i
  fin_cases i <;> simp [quatConjVec_def]

/-! ### Section 1: Static potential vector fields, generalized CR system, and critical sets -/

/-- Curl-free (irrotational) condition $\partial V_l / \partial x_m = \partial V_m / \partial x_l$
for all $l, m \in \{0, 1, 2, 3\}$ at `x`. -/
def IsCurlFreeAt (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ l m : Fin 4, partialDeriv (fun y ↦ V y l) m x = partialDeriv (fun y ↦ V y m) l x

/-- Static potential vector field system $\mathrm{div}(\phi V) = 0$ and curl-free `V` at `x`. -/
def IsStaticPotentialFieldAt (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  divergence (fun y ↦ φ y • V y) x = 0 ∧ IsCurlFreeAt V x

/-- Generalized Cauchy–Riemann system with variable coefficient $\phi$ at `x`. -/
def IsGenCRSystemAt (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  φ x * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
      partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
    (partialDeriv φ 0 x * u x 0 - partialDeriv φ 1 x * u x 1 -
      partialDeriv φ 2 x * u x 2 - partialDeriv φ 3 x * u x 3) = 0 ∧
  (∀ m : Fin 4, m ≠ 0 →
    partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
  (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
    partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x)

/-- Equivalence between the static potential vector field system for $V = \overline{u}$ and the
generalized Cauchy–Riemann system for $u$ when $\phi$ and $u$ are differentiable at `x`. -/
theorem isStaticPotentialFieldAt_iff_isGenCRSystemAt {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : DifferentiableAt ℝ φ x)
    (hu : DifferentiableAt ℝ u x) :
    IsStaticPotentialFieldAt φ (fun y ↦ quatConjVec (u y)) x ↔ IsGenCRSystemAt φ u x := by
  have hV : DifferentiableAt ℝ (fun y ↦ quatConjVec (u y)) x :=
    differentiableAt_quatConjVec_comp hu
  have hdiv :
      divergence (fun y ↦ φ y • quatConjVec (u y)) x =
        φ x * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
            partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
          (partialDeriv φ 0 x * u x 0 - partialDeriv φ 1 x * u x 1 -
            partialDeriv φ 2 x * u x 2 - partialDeriv φ 3 x * u x 3) := by
    rw [divergence_smul hφ hV, divergence_def, Fin.sum_univ_four, Fin.sum_univ_four]
    have h0 : (fun y ↦ quatConjVec (u y) 0) = fun y ↦ u y 0 := rfl
    have h1 : (fun y ↦ quatConjVec (u y) 1) = fun y ↦ -u y 1 := rfl
    have h2 : (fun y ↦ quatConjVec (u y) 2) = fun y ↦ -u y 2 := rfl
    have h3 : (fun y ↦ quatConjVec (u y) 3) = fun y ↦ -u y 3 := rfl
    rw [h0, h1, h2, h3, partialDeriv_neg, partialDeriv_neg, partialDeriv_neg,
      quatConjVec_zero, quatConjVec_one, quatConjVec_two, quatConjVec_three]
    ring
  have hcurl :
      IsCurlFreeAt (fun y ↦ quatConjVec (u y)) x ↔
        (∀ m : Fin 4, m ≠ 0 →
          partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
        (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
          partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x) := by
    constructor
    · intro h
      refine ⟨fun m hm ↦ ?_, fun l m hl hm ↦ ?_⟩
      · have h0m := h 0 m
        have hq0 : (fun y ↦ quatConjVec (u y) 0) = fun y ↦ u y 0 := rfl
        have hqm : (fun y ↦ quatConjVec (u y) m) = fun y ↦ -u y m :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hm
        rw [hq0, hqm, partialDeriv_neg] at h0m
        exact h0m
      · have hlm := h l m
        have hql : (fun y ↦ quatConjVec (u y) l) = fun y ↦ -u y l :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hl
        have hqm : (fun y ↦ quatConjVec (u y) m) = fun y ↦ -u y m :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hm
        rw [hql, hqm, partialDeriv_neg, partialDeriv_neg] at hlm
        exact neg_inj.mp hlm
    · rintro ⟨h0m, hlm⟩ l m
      by_cases hl : l = 0 <;> by_cases hm : m = 0
      · subst hl; subst hm; rfl
      · subst hl
        have hq0 : (fun y ↦ quatConjVec (u y) 0) = fun y ↦ u y 0 := rfl
        have hqm : (fun y ↦ quatConjVec (u y) m) = fun y ↦ -u y m :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hm
        rw [hq0, hqm, partialDeriv_neg]
        exact h0m m hm
      · subst hm
        have hq0 : (fun y ↦ quatConjVec (u y) 0) = fun y ↦ u y 0 := rfl
        have hql : (fun y ↦ quatConjVec (u y) l) = fun y ↦ -u y l :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hl
        rw [hq0, hql, partialDeriv_neg]
        linarith [h0m l hl]
      · have hql : (fun y ↦ quatConjVec (u y) l) = fun y ↦ -u y l :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hl
        have hqm : (fun y ↦ quatConjVec (u y) m) = fun y ↦ -u y m :=
          funext fun y ↦ quatConjVec_coord_pos (u y) hm
        rw [hql, hqm, partialDeriv_neg, partialDeriv_neg, hlm l m hl hm]
  rw [IsStaticPotentialFieldAt, IsGenCRSystemAt, hdiv, hcurl]

/-- Expanded continuity equation
$\phi(x) \Delta h(x) + \sum_{i=0}^3 \partial_i \phi(x) \partial_i h(x) = 0$. -/
def IsContinuityEqAt (φ h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  φ x * Laplacian.laplacian h x + ∑ i : Fin 4, partialDeriv φ i x * partialDeriv h i x = 0

/-- Conformal Laplace–Beltrami operator
$\Delta_B h(x) = \phi(x)^{-2} \mathrm{div}(\phi\,\mathrm{grad}\,h)(x)$. -/
noncomputable def laplaceBeltrami (φ h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (φ x)⁻¹ ^ 2 * divergence (fun y ↦ φ y • gradient h y) x

/-- Definitional unfolding of `laplaceBeltrami`. -/
theorem laplaceBeltrami_def (φ h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    laplaceBeltrami φ h x = (φ x)⁻¹ ^ 2 * divergence (fun y ↦ φ y • gradient h y) x := rfl

/-- For `φ` differentiable at `x` and `h` of class $C^2$ at `x`, `gradient h` satisfies the
static potential field system with weight `φ` at `x` if and only if `h` satisfies the continuity
equation at `x`. -/
theorem isStaticPotentialFieldAt_gradient_iff_isContinuityEqAt
    {φ h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : DifferentiableAt ℝ φ x) (hh : ContDiffAt ℝ 2 h x) :
    IsStaticPotentialFieldAt φ (gradient h) x ↔ IsContinuityEqAt φ h x := by
  have hdiv :
      divergence (fun y ↦ φ y • gradient h y) x =
        φ x * Laplacian.laplacian h x + ∑ i : Fin 4, partialDeriv φ i x * partialDeriv h i x := by
    rw [divergence_smul hφ (differentiableAt_gradient_of_contDiffAt hh),
      divergence_gradient_eq_laplacian hh]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_eq_gradient h x i]
  have hcurl : IsCurlFreeAt (gradient h) x := fun l m ↦ by
    rw [partialDeriv_gradient_eq_partialDeriv2 l m,
      partialDeriv_gradient_eq_partialDeriv2 m l, partialDeriv2_comm hh l m]
  rw [IsStaticPotentialFieldAt, IsContinuityEqAt, hdiv]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcurl⟩⟩

/-- Where `φ x ≠ 0`, `φ` is differentiable, and `h` is $C^2$ at `x`, the Laplace–Beltrami equation
`laplaceBeltrami φ h x = 0` is equivalent to `IsContinuityEqAt φ h x`. -/
theorem laplaceBeltrami_eq_zero_iff_isContinuityEqAt {φ h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ0 : φ x ≠ 0) (hφ : DifferentiableAt ℝ φ x)
    (hh : ContDiffAt ℝ 2 h x) :
    laplaceBeltrami φ h x = 0 ↔ IsContinuityEqAt φ h x := by
  rw [laplaceBeltrami_def, mul_eq_zero, sq_eq_zero_iff, inv_eq_zero, or_iff_right hφ0]
  have heq := isStaticPotentialFieldAt_gradient_iff_isContinuityEqAt hφ hh
  have hcurl : IsCurlFreeAt (gradient h) x := fun l m ↦ by
    rw [partialDeriv_gradient_eq_partialDeriv2 l m,
      partialDeriv_gradient_eq_partialDeriv2 m l, partialDeriv2_comm hh l m]
  exact ⟨fun h ↦ heq.mp ⟨h, hcurl⟩, fun h ↦ (heq.mpr h).1⟩

/-- The four-dimensional Riesz system $(R_4)$, i.e. the generalized Cauchy–Riemann system with
constant weight $\phi \equiv 1$. -/
def IsRieszSystemAt (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsGenCRSystemAt (fun _ ↦ 1) u x

/-- The four-dimensional Hodge system $(H_4)$ of Leutwiler and Hempfling. -/
def IsHodgeSystemAt (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x 3 * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
      partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
    2 * u x 3 = 0 ∧
  (∀ m : Fin 4, m ≠ 0 →
    partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
  (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
    partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x)

/-- Axial symmetry relations $u_1 x_2 = u_2 x_1$, $u_1 x_3 = u_3 x_1$, and
$u_2 x_3 = u_3 x_2$ at `x`. -/
def IsAxialSymmAt (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  u x 1 * x 2 = u x 2 * x 1 ∧ u x 1 * x 3 = u x 3 * x 1 ∧ u x 2 * x 3 = u x 3 * x 2

/-- First-integral / characteristic orthogonality relation $\langle \mathrm{grad}\,h(x), W(x)
\rangle = 0$. -/
def IsFirstIntegralAt (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ⟪gradient h x, W x⟫_ℝ = 0

/-- A point `x` is a critical point of `h` if `gradient h x = 0`. -/
def IsCriticalPoint (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  gradient h x = 0

/-- The critical set of a scalar potential `h` in a domain `Λ`. -/
def criticalSet (h : EuclideanSpace ℝ (Fin 4) → ℝ) (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x ∈ Λ | IsCriticalPoint h x}

/-- Every critical point of `h` automatically satisfies the characteristic orthogonality relation
for every vector field `W`. -/
theorem isFirstIntegralAt_of_isCriticalPoint {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : IsCriticalPoint h x) :
    IsFirstIntegralAt h W x := by
  rw [IsFirstIntegralAt, hx, inner_zero_left]

/-- For a vector field `u` differentiable at `x`, `u` satisfies the Riesz system $(R_4)$ at `x`
if and only if its quaternion conjugate satisfies the constant-weight static potential field
system at `x`. -/
theorem isRieszSystemAt_iff_static
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hu : DifferentiableAt ℝ u x) :
    IsRieszSystemAt u x ↔
      IsStaticPotentialFieldAt (fun _ ↦ 1) (fun y ↦ quatConjVec (u y)) x := by
  rw [IsRieszSystemAt, isStaticPotentialFieldAt_iff_isGenCRSystemAt (differentiableAt_const 1) hu]

/-- For constant weight $\phi \equiv 1$, the continuity equation at `x` reduces to the Laplace
equation `Laplacian.laplacian h x = 0`. -/
theorem isContinuityEqAt_one_iff_laplacian {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsContinuityEqAt (fun _ ↦ 1) h x ↔ Laplacian.laplacian h x = 0 := by
  simp [IsContinuityEqAt, partialDeriv_def]

/-- A point `x` is a critical point of `h` if and only if the quaternion-conjugated gradient
$F(x) = \overline{\mathrm{grad}\,h(x)}$ vanishes at `x`. -/
theorem isCriticalPoint_iff_quatConjVec_gradient_eq_zero {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsCriticalPoint h x ↔ quatConjVec (gradient h x) = 0 := by
  rw [IsCriticalPoint, quatConjVec_eq_zero_iff]

/-- Axial symmetry is preserved under quaternion conjugation of the vector field. -/
theorem isAxialSymmAt_iff_quatConjVec
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsAxialSymmAt (fun y ↦ quatConjVec (u y)) x ↔ IsAxialSymmAt u x := by
  simp only [IsAxialSymmAt, quatConjVec_one, quatConjVec_two, quatConjVec_three, neg_mul,
    neg_inj]

/-! ### Jacobian/Hessian matrix, characteristic polynomial, and principal invariants -/

/-- Jacobian matrix $J(V)(x)$ with $(l, m)$-entry $\partial V_l / \partial x_m (x)$. -/
noncomputable def jacobianMatrix (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun l m ↦ partialDeriv (fun y ↦ V y l) m x

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    jacobianMatrix V x = Matrix.of fun l m ↦ partialDeriv (fun y ↦ V y l) m x := rfl

/-- The Jacobian matrix of `gradient h` (the Hessian matrix of `h`) is symmetric wherever `h` is
$C^2$ at `x`. -/
theorem jacobianMatrix_gradient_isSymm {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : ContDiffAt ℝ 2 h x) :
    (jacobianMatrix (gradient h) x).IsSymm := by
  ext l m
  simp only [Matrix.transpose_apply, jacobianMatrix_def, Matrix.of_apply]
  rw [partialDeriv_gradient_eq_partialDeriv2 m l,
    partialDeriv_gradient_eq_partialDeriv2 l m, partialDeriv2_comm hh m l]

/-- First principal invariant (trace) of a $4 \times 4$ real matrix. -/
def principalInvariant1 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Definitional unfolding of `principalInvariant1`. -/
theorem principalInvariant1_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    principalInvariant1 A = A 0 0 + A 1 1 + A 2 2 + A 3 3 := rfl

/-- Second principal invariant (sum of $2 \times 2$ principal minors) of a symmetric $4 \times 4$
real matrix. -/
def principalInvariant2 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 0 0 * A 3 3 +
    A 1 1 * A 2 2 + A 1 1 * A 3 3 + A 2 2 * A 3 3 -
    A 0 1 ^ 2 - A 0 2 ^ 2 - A 0 3 ^ 2 - A 1 2 ^ 2 - A 1 3 ^ 2 - A 2 3 ^ 2

/-- Definitional unfolding of `principalInvariant2`. -/
theorem principalInvariant2_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    principalInvariant2 A = A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 0 0 * A 3 3 +
      A 1 1 * A 2 2 + A 1 1 * A 3 3 + A 2 2 * A 3 3 -
      A 0 1 ^ 2 - A 0 2 ^ 2 - A 0 3 ^ 2 - A 1 2 ^ 2 - A 1 3 ^ 2 - A 2 3 ^ 2 := rfl

/-- Third principal invariant (sum of $3 \times 3$ principal minors) of a symmetric $4 \times 4$
real matrix. -/
def principalInvariant3 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 1 * A 3 3 +
    A 0 0 * A 2 2 * A 3 3 + A 1 1 * A 2 2 * A 3 3 +
    2 * A 0 1 * A 0 2 * A 1 2 + 2 * A 0 1 * A 0 3 * A 1 3 +
    2 * A 0 2 * A 0 3 * A 2 3 + 2 * A 1 2 * A 1 3 * A 2 3 -
    A 0 0 * A 1 2 ^ 2 - A 0 0 * A 1 3 ^ 2 - A 0 0 * A 2 3 ^ 2 -
    A 1 1 * A 0 2 ^ 2 - A 1 1 * A 0 3 ^ 2 - A 1 1 * A 2 3 ^ 2 -
    A 2 2 * A 0 1 ^ 2 - A 2 2 * A 0 3 ^ 2 - A 2 2 * A 1 3 ^ 2 -
    A 3 3 * A 0 1 ^ 2 - A 3 3 * A 0 2 ^ 2 - A 3 3 * A 1 2 ^ 2

/-- Definitional unfolding of `principalInvariant3`. -/
theorem principalInvariant3_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    principalInvariant3 A = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 1 * A 3 3 +
      A 0 0 * A 2 2 * A 3 3 + A 1 1 * A 2 2 * A 3 3 +
      2 * A 0 1 * A 0 2 * A 1 2 + 2 * A 0 1 * A 0 3 * A 1 3 +
      2 * A 0 2 * A 0 3 * A 2 3 + 2 * A 1 2 * A 1 3 * A 2 3 -
      A 0 0 * A 1 2 ^ 2 - A 0 0 * A 1 3 ^ 2 - A 0 0 * A 2 3 ^ 2 -
      A 1 1 * A 0 2 ^ 2 - A 1 1 * A 0 3 ^ 2 - A 1 1 * A 2 3 ^ 2 -
      A 2 2 * A 0 1 ^ 2 - A 2 2 * A 0 3 ^ 2 - A 2 2 * A 1 3 ^ 2 -
      A 3 3 * A 0 1 ^ 2 - A 3 3 * A 0 2 ^ 2 - A 3 3 * A 1 2 ^ 2 := rfl

/-- Fourth principal invariant (determinant) of a symmetric $4 \times 4$ real matrix. -/
def principalInvariant4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 * A 1 1 * A 2 2 * A 3 3 + 2 * A 0 0 * A 1 2 * A 1 3 * A 2 3 +
    2 * A 0 1 * A 0 2 * A 1 2 * A 3 3 + 2 * A 0 2 * A 0 3 * A 2 3 * A 1 1 +
    (A 0 1 * A 2 3) ^ 2 + 2 * A 0 1 * A 0 3 * A 1 3 * A 2 2 +
    (A 0 2 * A 1 3) ^ 2 + (A 0 3 * A 1 2) ^ 2 -
    2 * A 0 1 * A 0 3 * A 1 2 * A 2 3 - 2 * A 0 1 * A 0 2 * A 1 3 * A 2 3 -
    2 * A 0 2 * A 0 3 * A 1 2 * A 1 3 - A 0 0 * A 1 1 * A 2 3 ^ 2 -
    A 0 0 * A 2 2 * A 1 3 ^ 2 - A 0 0 * A 3 3 * A 1 2 ^ 2 -
    A 1 1 * A 2 2 * A 0 3 ^ 2 - A 1 1 * A 3 3 * A 0 2 ^ 2 -
    A 2 2 * A 3 3 * A 0 1 ^ 2

/-- Definitional unfolding of `principalInvariant4`. -/
theorem principalInvariant4_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    principalInvariant4 A = A 0 0 * A 1 1 * A 2 2 * A 3 3 +
      2 * A 0 0 * A 1 2 * A 1 3 * A 2 3 +
      2 * A 0 1 * A 0 2 * A 1 2 * A 3 3 + 2 * A 0 2 * A 0 3 * A 2 3 * A 1 1 +
      (A 0 1 * A 2 3) ^ 2 + 2 * A 0 1 * A 0 3 * A 1 3 * A 2 2 +
      (A 0 2 * A 1 3) ^ 2 + (A 0 3 * A 1 2) ^ 2 -
      2 * A 0 1 * A 0 3 * A 1 2 * A 2 3 - 2 * A 0 1 * A 0 2 * A 1 3 * A 2 3 -
      2 * A 0 2 * A 0 3 * A 1 2 * A 1 3 - A 0 0 * A 1 1 * A 2 3 ^ 2 -
      A 0 0 * A 2 2 * A 1 3 ^ 2 - A 0 0 * A 3 3 * A 1 2 ^ 2 -
      A 1 1 * A 2 2 * A 0 3 ^ 2 - A 1 1 * A 3 3 * A 0 2 ^ 2 -
      A 2 2 * A 3 3 * A 0 1 ^ 2 := rfl

/-- Expansion of the characteristic polynomial of any symmetric $4 \times 4$ real matrix in terms
of its four principal invariants. -/
theorem charpoly_eq_principalInvariants {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) :
    A.charpoly =
      Polynomial.X ^ 4 -
        Polynomial.C (principalInvariant1 A) * Polynomial.X ^ 3 +
        Polynomial.C (principalInvariant2 A) * Polynomial.X ^ 2 -
        Polynomial.C (principalInvariant3 A) * Polynomial.X +
        Polynomial.C (principalInvariant4 A) := by
  have h10 : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hA 0) 1
  have h20 : A 2 0 = A 0 2 := by simpa using congrFun (congrFun hA 0) 2
  have h30 : A 3 0 = A 0 3 := by simpa using congrFun (congrFun hA 0) 3
  have h21 : A 2 1 = A 1 2 := by simpa using congrFun (congrFun hA 1) 2
  have h31 : A 3 1 = A 1 3 := by simpa using congrFun (congrFun hA 1) 3
  have h32 : A 3 2 = A 2 3 := by simpa using congrFun (congrFun hA 2) 3
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.scalar (Fin 4) t - A
  change B.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hb : ∀ i j : Fin 4, B i j = (if i = j then t else 0) - A i j := fun i j ↦ rfl
  simp only [hb, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show ((2 : Fin 3).succ : Fin 4) = 3 from rfl,
    show ((0 : Fin 4).succAbove 0 : Fin 4) = 1 from rfl,
    show ((0 : Fin 4).succAbove 1 : Fin 4) = 2 from rfl,
    show ((0 : Fin 4).succAbove 2 : Fin 4) = 3 from rfl,
    show ((1 : Fin 4).succAbove 0 : Fin 4) = 0 from rfl,
    show ((1 : Fin 4).succAbove 1 : Fin 4) = 2 from rfl,
    show ((1 : Fin 4).succAbove 2 : Fin 4) = 3 from rfl,
    show ((2 : Fin 4).succAbove 0 : Fin 4) = 0 from rfl,
    show ((2 : Fin 4).succAbove 1 : Fin 4) = 1 from rfl,
    show ((2 : Fin 4).succAbove 2 : Fin 4) = 3 from rfl,
    show ((3 : Fin 4).succAbove 0 : Fin 4) = 0 from rfl,
    show ((3 : Fin 4).succAbove 1 : Fin 4) = 1 from rfl,
    show ((3 : Fin 4).succAbove 2 : Fin 4) = 2 from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    Fin.reduceEq, ↓reduceIte, pow_zero, pow_one, pow_two, pow_three,
    h10, h20, h30, h21, h31, h32, principalInvariant1_def, principalInvariant2_def,
    principalInvariant3_def, principalInvariant4_def]
  ring

/-- The first principal invariant of the Jacobian matrix `jacobianMatrix V x` equals the
divergence `divergence V x`. -/
theorem principalInvariant1_eq_divergence
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) :
    principalInvariant1 (jacobianMatrix V x) = divergence V x := by
  rw [principalInvariant1_def, divergence_def, Fin.sum_univ_four]
  simp only [jacobianMatrix_def, Matrix.of_apply]

/-- For every symmetric $4 \times 4$ real matrix `A`, `principalInvariant4 A` equals `A.det`. -/
theorem principalInvariant4_eq_det {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) :
    principalInvariant4 A = A.det := by
  have hev := congrArg (Polynomial.eval 0) (charpoly_eq_principalInvariants hA)
  rw [Matrix.eval_charpoly] at hev
  have hzero : Matrix.scalar (Fin 4) (0 : ℝ) - A = -A := by simp
  rw [hzero, Matrix.det_neg, Fintype.card_fin] at hev
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero,
    zero_add] at hev
  linarith

/-- Counterexample showing that for the smooth harmonic potential $h(x) = x_0 x_1$, the second
principal invariant of its symmetric Hessian equals $-1$, whereas the diagonal-only sum
$\sum_{i < j} J_{ii} J_{jj}$ equals $0$. -/
theorem secondInvariant_formula_counterexample (x : EuclideanSpace ℝ (Fin 4)) :
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ y 0 * y 1
    let J := jacobianMatrix (gradient h) x
    ContDiff ℝ ⊤ h ∧ Laplacian.laplacian h x = 0 ∧ J.IsSymm ∧
      principalInvariant2 J = -1 ∧
      J 0 0 * J 1 1 + J 0 0 * J 2 2 + J 0 0 * J 3 3 +
        J 1 1 * J 2 2 + J 1 1 * J 3 3 + J 2 2 * J 3 3 = 0 := by
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ y 0 * y 1
  let J := jacobianMatrix (gradient h) x
  change ContDiff ℝ ⊤ h ∧ Laplacian.laplacian h x = 0 ∧ J.IsSymm ∧
    principalInvariant2 J = -1 ∧
    J 0 0 * J 1 1 + J 0 0 * J 2 2 + J 0 0 * J 3 3 +
      J 1 1 * J 2 2 + J 1 1 * J 3 3 + J 2 2 * J 3 3 = 0
  have hh_smooth : ContDiff ℝ ⊤ h :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hgrad : ∀ y, gradient h y = WithLp.toLp 2 ![y 1, y 0, 0, 0] := by
    intro y
    have hf : HasFDerivAt h
        (y 0 • EuclideanSpace.proj (𝕜 := ℝ) 1 + y 1 • EuclideanSpace.proj (𝕜 := ℝ) 0) y :=
      (hasFDerivAt_coord 0 y).mul (hasFDerivAt_coord 1 y)
    ext i
    rw [← partialDeriv_eq_gradient h y i, partialDeriv_of_hasFDerivAt hf i]
    fin_cases i <;> simp
  have hJ : ∀ l m : Fin 4, J l m =
      if (l = 0 ∧ m = 1) ∨ (l = 1 ∧ m = 0) then 1 else 0 := by
    intro l m
    dsimp only [J]
    rw [jacobianMatrix_def, Matrix.of_apply]
    have hfun : (fun y ↦ gradient h y l) = fun y ↦ (WithLp.toLp 2 ![y 1, y 0, 0, 0] :
        EuclideanSpace ℝ (Fin 4)) l := funext fun y ↦ congrArg (fun v ↦ v l) (hgrad y)
    rw [hfun]
    fin_cases l <;> fin_cases m <;>
      simp [partialDeriv_def, (hasFDerivAt_coord _ x).fderiv]
  have hlap : Laplacian.laplacian h x = 0 := by
    rw [← divergence_gradient_eq_laplacian (hh_smooth.contDiffAt.of_le le_top), divergence_def,
      Fin.sum_univ_four]
    have h0 := hJ 0 0; have h1 := hJ 1 1; have h2 := hJ 2 2; have h3 := hJ 3 3
    dsimp only [J] at h0 h1 h2 h3
    simp only [jacobianMatrix_def, Matrix.of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    linarith
  refine ⟨hh_smooth, hlap, jacobianMatrix_gradient_isSymm (hh_smooth.contDiffAt.of_le le_top),
    ?_, ?_⟩
  · rw [principalInvariant2_def, hJ 0 0, hJ 1 1, hJ 2 2, hJ 3 3, hJ 0 1, hJ 0 2, hJ 0 3, hJ 1 2,
      hJ 1 3, hJ 2 3]
    norm_num
  · rw [hJ 0 0, hJ 1 1, hJ 2 2, hJ 3 3]
    norm_num

/-- A point `x` is a degenerate point of the Jacobian matrix $J(V)(x)$ if $\det J(V)(x) = 0$. -/
def IsDegeneratePoint (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (jacobianMatrix V x).det = 0

/-- The degenerate set of `V` in a domain `Λ`. -/
def degenerateSet (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x ∈ Λ | IsDegeneratePoint V x}

/-- Quaternion-valued $C^1$-function on a set `Ω ⊆ ℍ`. -/
def IsQuatC1On (u : ℍ → ℍ) (Ω : Set ℍ) : Prop :=
  ContDiffOn ℝ 1 u Ω

/-! ### Section 2 shared PDE predicates: hyperbolic and axial-hyperbolic systems -/

/-- First-order $\alpha$-hyperbolic static potential field system at `x`. -/
def IsAlphaHyperbolicFieldAt (α : ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x 3 * divergence V x - α * V x 3 = 0 ∧ IsCurlFreeAt V x

/-- Generalized Cauchy–Riemann system $(H_4^\alpha)$ at `x`. -/
def IsAlphaHyperbolicCRAt (α : ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x 3 * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
      partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
    α * u x 3 = 0 ∧
  (∀ m : Fin 4, m ≠ 0 →
    partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
  (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
    partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x)

/-- Weinstein equation $x_3 \Delta h(x) - \alpha \partial_3 h(x) = 0$ at `x`. -/
def IsWeinsteinHarmonicAt (α : ℝ) (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x 3 * Laplacian.laplacian h x - α * partialDeriv h 3 x = 0

/-- An $\alpha$-hyperbolic harmonic potential on `Λ ⊂ {x | 0 < x 3}` for `0 < α`. -/
def IsAlphaHyperbolicHarmonicPotentialOn (α : ℝ) (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  0 < α ∧ ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, 0 < x 3 ∧ IsWeinsteinHarmonicAt α h x

/-- First-order $\alpha$-axial-hyperbolic static potential field system at `x`. -/
def IsAlphaAxialFieldAt (α : ℝ)
    (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence V x -
    α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) = 0 ∧ IsCurlFreeAt V x

/-- Axially symmetric generalized Cauchy–Riemann system $(A_4^\alpha)$ at `x`. -/
def IsAlphaAxialCRAt (α : ℝ)
    (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
      (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
        partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
    α * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) = 0 ∧
  (∀ m : Fin 4, m ≠ 0 →
    partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
  (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
    partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x)

/-- Axial Weinstein equation
$(x_1^2 + x_2^2 + x_3^2) \Delta h(x) - \alpha (x_1 \partial_1 h + x_2 \partial_2 h +
x_3 \partial_3 h) = 0$ at `x`. -/
def IsAxialWeinsteinHarmonicAt (α : ℝ) (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
    α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x + x 3 * partialDeriv h 3 x) = 0

/-- An $\alpha$-axial-hyperbolic harmonic potential on `Λ ⊂ {x | 0 < cylRho x}` for `0 < α`. -/
def IsAlphaAxialHyperbolicHarmonicPotentialOn (α : ℝ) (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  0 < α ∧ ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, 0 < cylRho x ∧ IsAxialWeinsteinHarmonicAt α h x

/-- For $\alpha = 2$, the $\alpha$-hyperbolic Cauchy–Riemann system $(H_4^2)$ is the Hodge
system $(H_4)$. -/
theorem isAlphaHyperbolicCRAt_two_iff_isHodgeSystemAt
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsAlphaHyperbolicCRAt 2 u x ↔ IsHodgeSystemAt u x :=
  Iff.rfl

/-- On the upper half-space `0 < x 3`, the $\alpha = 0$ hyperbolic Cauchy–Riemann system
$(H_4^0)$ is equivalent to the Riesz system $(R_4)$. -/
theorem isAlphaHyperbolicCRAt_zero_iff_isRieszSystemAt
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) :
    IsAlphaHyperbolicCRAt 0 u x ↔ IsRieszSystemAt u x := by
  simp [IsAlphaHyperbolicCRAt, IsRieszSystemAt, IsGenCRSystemAt, partialDeriv_def, hx.ne']

/-- On the upper half-space `0 < x 3`, the $\alpha = 0$ Weinstein equation is equivalent to the
Laplace equation `Laplacian.laplacian h x = 0`. -/
theorem isWeinsteinHarmonicAt_zero_iff_laplacian {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) :
    IsWeinsteinHarmonicAt 0 h x ↔ Laplacian.laplacian h x = 0 := by
  simp [IsWeinsteinHarmonicAt, hx.ne']

end Papers.arxiv_2111_01580
