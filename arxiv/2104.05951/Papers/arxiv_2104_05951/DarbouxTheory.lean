module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DarbouxPolynomial.Defs
public import PaperLib.Analysis.ODE.DarbouxPolynomial.Discrete
public import PaperLib.Analysis.ODE.DarbouxPolynomial.Continuous
public import PaperLib.Analysis.ODE.DarbouxPolynomial.MeasurePreservation
public import Papers.arxiv_2104_05951.KahanDiscretization

/-!
# Discrete and Continuous Darboux Polynomials, Continuum Limits, and Preserved Measures

Paper-specific instantiation and recall under standard Lean axioms of the general Darboux theory
from `PaperLib.Analysis.ODE.DarbouxPolynomial.{Defs,Discrete,Continuous,MeasurePreservation}`
and the Kahan divergence bridge from `Papers.arxiv_2104_05951.KahanDiscretization` for
Quispel, McLaren, and Evripidou (`arXiv:2104.05951v1`).

## Main declarations

- **Discrete Darboux theory, cofactor ansatzes, and submodules**: `IsDiscreteDarbouxFunOn`,
  `IsDiscreteDarbouxOn`, `IsRationalFunOn`, `ansatzCofactor`, `ansatzExponents`,
  `discreteDarbouxLinearMap`, `discreteDarbouxSubmodule`, `finite_ansatzExponents`,
  `finite_image_ansatzCofactor`, `finite_discreteDarbouxSubmodule`.
- **Discrete measure preservation**: `invDensityMeasure`, `invDensityMeasure_image_eq`,
  `measurePreserving_restrict_invDensityMeasure`, `map_restrict_invDensityMeasure_eq`,
  `measurePreserving_invDensityMeasure_restrict`,
  `measurePreserving_restrict_volume_of_isVolumePreservingMap`.
- **Continuous Darboux theory, continuum limits, and Goriely calculus**: `polyLieDeriv`,
  `IsContinuousDarbouxPoly`, `lieDeriv`, `IsContinuousDarbouxOn`,
  `lieDeriv_eq_of_discreteDarboux_tendsto`, `tendsto_finset_prod_slope_eq_sum`,
  `sum_contCofactors_eq_of_prod_tendsto`, `darbouxZPowProd`, `darbouxZPowCofactor`,
  `darbouxRPowProd`, `darbouxRPowCofactor`, `IsContinuousDarbouxOn.first_integral`,
  `IsContinuousDarbouxOn.eq_mul_exp_const`.
- **Liouville–Jacobi flow preservation and Kahan divergence bridge**: `vectorFieldDiv`,
  `hasDerivAt_jacobianMatrix_flow`, `det_jacobianMatrix_flow_eq_exp_integral`,
  `darboux_flow_eq_det_jacobianMatrix_mul`, `measurePreserving_restrict_flow_invDensityMeasure`,
  `measurePreserving_restrict_flow_volume_of_isDivergenceFree`,
  `sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod`, `isContinuousDarbouxOn_prod_of_kahan`.

## Source correspondence

- `main.tex` (`arXiv:2104.05951v1`), Sections 3–4 (lines 121–181).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05951

open MeasureTheory Set Filter intervalIntegral
open NumericalAnalysis (jacobianMatrix IsVolumePreservingMap IsDivergenceFree)
open scoped BigOperators Matrix Topology ENNReal

noncomputable section

/-! ### 1. Discrete Darboux Polynomials, Cofactor Ansatzes, and Linearity -/

section DiscreteDarboux
variable {ι : Type*}

/-- Discrete Darboux property for `p` along `ϕ` on `U` with cofactor `C`. -/
public abbrev IsDiscreteDarbouxFunOn (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p C : (ι → ℝ) → ℝ) : Prop := ODE.IsDiscreteDarbouxFunOn ϕ U p C
public theorem isDiscreteDarbouxFunOn_def (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p C : (ι → ℝ) → ℝ) : IsDiscreteDarbouxFunOn ϕ U p C = ∀ x ∈ U, p (ϕ x) = C x * p x :=
  ODE.isDiscreteDarbouxFunOn_def ϕ U p C
public theorem isDiscreteDarbouxFunOn_iff {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {p C : (ι → ℝ) → ℝ} :
    IsDiscreteDarbouxFunOn ϕ U p C ↔ ∀ x ∈ U, p (ϕ x) = C x * p x :=
  ODE.isDiscreteDarbouxFunOn_iff
/-- Discrete Darboux property for a polynomial `P` along `ϕ` on `U` with cofactor `C`. -/
public abbrev IsDiscreteDarbouxOn (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (P : MvPolynomial ι ℝ) (C : (ι → ℝ) → ℝ) : Prop := ODE.IsDiscreteDarbouxOn ϕ U P C
public theorem isDiscreteDarbouxOn_def (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (P : MvPolynomial ι ℝ) (C : (ι → ℝ) → ℝ) : IsDiscreteDarbouxOn ϕ U P C =
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P :=
  ODE.isDiscreteDarbouxOn_def ϕ U P C
public theorem isDiscreteDarbouxOn_iff {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} : IsDiscreteDarbouxOn ϕ U P C ↔
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P = C x * MvPolynomial.eval x P :=
  ODE.isDiscreteDarbouxOn_iff
/-- Rationality of `C : (ι → ℝ) → ℝ` on `U` with nonvanishing polynomial denominator. -/
public abbrev IsRationalFunOn (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) : Prop :=
  ODE.IsRationalFunOn U C
public theorem isRationalFunOn_def (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) :
    IsRationalFunOn U C = (∃ N D : MvPolynomial ι ℝ, (∀ x ∈ U, MvPolynomial.eval x D ≠ 0) ∧
      ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D) := ODE.isRationalFunOn_def U C
public theorem isRationalFunOn_iff {U : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} :
    IsRationalFunOn U C ↔ ∃ N D : MvPolynomial ι ℝ, (∀ x ∈ U, MvPolynomial.eval x D ≠ 0) ∧
      ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D := ODE.isRationalFunOn_iff
/-- Rational cofactor ansatz `± ∏ i, K_i(x)^{f_i} / ∏ j, D_j(x)^{g_j}`. -/
public abbrev ansatzCofactor {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ)
    (x : ι → ℝ) : ℝ := ODE.ansatzCofactor K D ε f g x
public theorem ansatzCofactor_def {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    ansatzCofactor K D ε f g = fun x ↦ (if ε then 1 else -1) *
      (∏ i, MvPolynomial.eval x (K i) ^ f i) / (∏ j, MvPolynomial.eval x (D j) ^ g j) :=
  ODE.ansatzCofactor_def K D ε f g
public theorem ansatzCofactor_apply {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) (x : ι → ℝ) :
    ansatzCofactor K D ε f g x = (if ε then 1 else -1) *
      (∏ i, MvPolynomial.eval x (K i) ^ f i) / (∏ j, MvPolynomial.eval x (D j) ^ g j) :=
  ODE.ansatzCofactor_apply K D ε f g x
/-- Sign-and-exponent search set of weighted numerator/denominator degree at most `d`. -/
public abbrev ansatzExponents {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) : Set (Bool × (Fin l → ℕ) × (Fin m → ℕ)) :=
  ODE.ansatzExponents K D d
public theorem ansatzExponents_def {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) : ansatzExponents K D d =
      { q | (∑ i, q.2.1 i * (K i).totalDegree) ≤ d ∧
        (∑ j, q.2.2 j * (D j).totalDegree) ≤ d } := ODE.ansatzExponents_def K D d
public theorem mem_ansatzExponents_iff {l m : ℕ}
    {K : Fin l → MvPolynomial ι ℝ} {D : Fin m → MvPolynomial ι ℝ} {d : ℕ}
    {q : Bool × (Fin l → ℕ) × (Fin m → ℕ)} : q ∈ ansatzExponents K D d ↔
      (∑ i, q.2.1 i * (K i).totalDegree) ≤ d ∧
        (∑ j, q.2.2 j * (D j).totalDegree) ≤ d := ODE.mem_ansatzExponents_iff
/-- Degree-bounded `ℝ`-linear Darboux defect map `P ↦ (x ↦ P(ϕ x) - C(x) P(x))`. -/
public abbrev discreteDarbouxLinearMap (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (C : (ι → ℝ) → ℝ) (d : ℕ) : MvPolynomial.restrictTotalDegree ι ℝ d →ₗ[ℝ] (U → ℝ) :=
  ODE.discreteDarbouxLinearMap ϕ U C d
public theorem discreteDarbouxLinearMap_def (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (C : (ι → ℝ) → ℝ) (d : ℕ) : DFunLike.coe (discreteDarbouxLinearMap ϕ U C d) =
      fun P (x : U) ↦ MvPolynomial.eval (ϕ x.1) P.1 - C x.1 * MvPolynomial.eval x.1 P.1 :=
  ODE.discreteDarbouxLinearMap_def ϕ U C d
public theorem discreteDarbouxLinearMap_apply (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ)
    (P : MvPolynomial.restrictTotalDegree ι ℝ d) (x : U) : discreteDarbouxLinearMap ϕ U C d P x =
      MvPolynomial.eval (ϕ x.1) P.1 - C x.1 * MvPolynomial.eval x.1 P.1 :=
  ODE.discreteDarbouxLinearMap_apply ϕ U C d P x
/-- Submodule of polynomials of total degree at most `d` that are discrete Darboux. -/
public abbrev discreteDarbouxSubmodule (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (C : (ι → ℝ) → ℝ) (d : ℕ) : Submodule ℝ (MvPolynomial.restrictTotalDegree ι ℝ d) :=
  ODE.discreteDarbouxSubmodule ϕ U C d
public theorem discreteDarbouxSubmodule_def (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (C : (ι → ℝ) → ℝ) (d : ℕ) :
    discreteDarbouxSubmodule ϕ U C d = LinearMap.ker (discreteDarbouxLinearMap ϕ U C d) :=
  ODE.discreteDarbouxSubmodule_def ϕ U C d
public theorem mem_discreteDarbouxSubmodule_iff {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} {d : ℕ}
    {P : MvPolynomial.restrictTotalDegree ι ℝ d} : P ∈ discreteDarbouxSubmodule ϕ U C d ↔
      ∀ x ∈ U, MvPolynomial.eval (ϕ x) P.1 = C x * MvPolynomial.eval x P.1 :=
  ODE.mem_discreteDarbouxSubmodule_iff

section DiscreteClosure
variable {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
/-- Equivalence between polynomial and function discrete Darboux predicates. -/
public theorem isDiscreteDarbouxOn_iff_fun {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} :
    IsDiscreteDarbouxOn ϕ U P C ↔ IsDiscreteDarbouxFunOn ϕ U (fun x ↦ MvPolynomial.eval x P) C :=
  ODE.isDiscreteDarbouxOn_iff_fun
/-- Product of discrete Darboux functions with multiplied cofactors. -/
public theorem IsDiscreteDarbouxFunOn.mul {p₁ p₂ C₁ C₂ : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C₁) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C₂) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p₁ x * p₂ x) (fun x ↦ C₁ x * C₂ x) :=
  ODE.IsDiscreteDarbouxFunOn.mul hp₁ hp₂
/-- Finite product of discrete Darboux functions. -/
public theorem IsDiscreteDarbouxFunOn.finset_prod {κ : Type*} (s : Finset κ)
    {p C : κ → (ι → ℝ) → ℝ} (hp : ∀ i ∈ s, IsDiscreteDarbouxFunOn ϕ U (p i) (C i)) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ ∏ i ∈ s, p i x) (fun x ↦ ∏ i ∈ s, C i x) :=
  ODE.IsDiscreteDarbouxFunOn.finset_prod s hp
/-- Integer power of a discrete Darboux function. -/
public theorem IsDiscreteDarbouxFunOn.zpow {p C : (ι → ℝ) → ℝ}
    (hp : IsDiscreteDarbouxFunOn ϕ U p C) (n : ℤ) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p x ^ n) (fun x ↦ C x ^ n) :=
  ODE.IsDiscreteDarbouxFunOn.zpow hp n
/-- Pointwise quotient identity for two discrete Darboux functions. -/
public theorem IsDiscreteDarbouxFunOn.div_eq {p₁ p₂ C₁ C₂ : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C₁) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C₂) :
    ∀ x ∈ U, p₁ (ϕ x) / p₂ (ϕ x) = (C₁ x / C₂ x) * (p₁ x / p₂ x) :=
  ODE.IsDiscreteDarbouxFunOn.div_eq hp₁ hp₂
/-- Product of discrete Darboux polynomials with multiplied cofactors. -/
public theorem IsDiscreteDarbouxOn.mul {P₁ P₂ : MvPolynomial ι ℝ} {C₁ C₂ : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C₁) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C₂) :
    IsDiscreteDarbouxOn ϕ U (P₁ * P₂) (fun x ↦ C₁ x * C₂ x) := ODE.IsDiscreteDarbouxOn.mul hP₁ hP₂
/-- Finite product of discrete Darboux polynomials. -/
public theorem IsDiscreteDarbouxOn.finset_prod {κ : Type*} (s : Finset κ)
    {P : κ → MvPolynomial ι ℝ} {C : κ → (ι → ℝ) → ℝ}
    (hP : ∀ i ∈ s, IsDiscreteDarbouxOn ϕ U (P i) (C i)) :
    IsDiscreteDarbouxOn ϕ U (∏ i ∈ s, P i) (fun x ↦ ∏ i ∈ s, C i x) :=
  ODE.IsDiscreteDarbouxOn.finset_prod s hP
/-- Pointwise quotient evaluation identity for two discrete Darboux polynomials. -/
public theorem IsDiscreteDarbouxOn.div_eval_eq {P₁ P₂ : MvPolynomial ι ℝ} {C₁ C₂ : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C₁) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C₂) :
    ∀ x ∈ U, MvPolynomial.eval (ϕ x) P₁ / MvPolynomial.eval (ϕ x) P₂ =
      (C₁ x / C₂ x) * (MvPolynomial.eval x P₁ / MvPolynomial.eval x P₂) :=
  ODE.IsDiscreteDarbouxOn.div_eval_eq hP₁ hP₂
/-- Cofactor ansatz built from discrete Darboux polynomials is a discrete Darboux function. -/
public theorem IsDiscreteDarbouxOn.ansatzCofactor {l m : ℕ} {K : Fin l → MvPolynomial ι ℝ}
    {D : Fin m → MvPolynomial ι ℝ} {CK : Fin l → (ι → ℝ) → ℝ} {CD : Fin m → (ι → ℝ) → ℝ}
    (hK : ∀ i, IsDiscreteDarbouxOn ϕ U (K i) (CK i))
    (hD : ∀ j, IsDiscreteDarbouxOn ϕ U (D j) (CD j)) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    IsDiscreteDarbouxFunOn ϕ U (ansatzCofactor K D ε f g)
      (fun x ↦ (∏ i, CK i x ^ f i) / (∏ j, CD j x ^ g j)) :=
  ODE.IsDiscreteDarbouxOn.ansatzCofactor hK hD ε f g
end DiscreteClosure

/-- Rationality of `ansatzCofactor` on the denominator nonvanishing locus. -/
public theorem isRationalFunOn_ansatzCofactor {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    IsRationalFunOn { x | ∀ j, MvPolynomial.eval x (D j) ≠ 0 } (ansatzCofactor K D ε f g) :=
  ODE.isRationalFunOn_ansatzCofactor K D ε f g
/-- Nonvanishing of `ansatzCofactor` when all factor evaluations are nonzero. -/
public theorem ansatzCofactor_ne_zero {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) {x : ι → ℝ}
    (hK : ∀ i, MvPolynomial.eval x (K i) ≠ 0) (hD : ∀ j, MvPolynomial.eval x (D j) ≠ 0) :
    ansatzCofactor K D ε f g x ≠ 0 := ODE.ansatzCofactor_ne_zero K D ε f g hK hD
/-- Finiteness of `ansatzExponents K D d` when all factors have positive total degree. -/
public theorem finite_ansatzExponents {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) (hK : ∀ i, (K i).totalDegree ≠ 0)
    (hD : ∀ j, (D j).totalDegree ≠ 0) : (ansatzExponents K D d).Finite :=
  ODE.finite_ansatzExponents K D d hK hD
/-- Finiteness of candidate cofactor functions up to degree `d` under positive factor degrees. -/
public theorem finite_image_ansatzCofactor {l m : ℕ} (K : Fin l → MvPolynomial ι ℝ)
    (D : Fin m → MvPolynomial ι ℝ) (d : ℕ) (hK : ∀ i, (K i).totalDegree ≠ 0)
    (hD : ∀ j, (D j).totalDegree ≠ 0) : ((fun q : Bool × (Fin l → ℕ) × (Fin m → ℕ) ↦
      ansatzCofactor K D q.1 q.2.1 q.2.2) '' ansatzExponents K D d).Finite :=
  ODE.finite_image_ansatzCofactor K D d hK hD
/-- Infinitude of `ansatzExponents K D d` when some factor has zero total degree. -/
public theorem infinite_ansatzExponents_of_totalDegree_eq_zero {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (d : ℕ)
    (hzero : (∃ i, (K i).totalDegree = 0) ∨ (∃ j, (D j).totalDegree = 0)) :
    (ansatzExponents K D d).Infinite :=
  ODE.infinite_ansatzExponents_of_totalDegree_eq_zero K D d hzero
/-- Denominator-cleared linear characterization of `discreteDarbouxSubmodule`. -/
public theorem mem_discreteDarbouxSubmodule_iff_mul_eq {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} {N D : MvPolynomial ι ℝ} {d : ℕ}
    (hD : ∀ x ∈ U, MvPolynomial.eval x D ≠ 0)
    (hC : ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D)
    (P : MvPolynomial.restrictTotalDegree ι ℝ d) :
    P ∈ discreteDarbouxSubmodule ϕ U C d ↔ ∀ x ∈ U,
      MvPolynomial.eval x D * MvPolynomial.eval (ϕ x) P.1 =
        MvPolynomial.eval x N * MvPolynomial.eval x P.1 :=
  ODE.mem_discreteDarbouxSubmodule_iff_mul_eq hD hC P
/-- Finite-dimensionality of `discreteDarbouxSubmodule ϕ U C d` for finite `ι`. -/
public instance finite_discreteDarbouxSubmodule [Finite ι] (ϕ : (ι → ℝ) → (ι → ℝ))
    (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    Module.Finite ℝ (discreteDarbouxSubmodule ϕ U C d) :=
  ODE.instFiniteDiscreteDarbouxSubmodule ϕ U C d
end DiscreteDarboux

/-! ### 2. Continuous Darboux Polynomials, Continuum Limits, and Trajectory Evolution -/

section ContinuousDarboux

/-- Analytic Lie derivative `fderiv ℝ p x (f x)` of `p` along `f` at `x`. -/
public abbrev lieDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : E → ℝ) (x : E) : ℝ := ODE.lieDeriv f p x
public theorem lieDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : E → ℝ) (x : E) : lieDeriv f p x = fderiv ℝ p x (f x) :=
  ODE.lieDeriv_def f p x
public theorem lieDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (p : E → ℝ) (x : E) : lieDeriv f p x = fderiv ℝ p x (f x) :=
  ODE.lieDeriv_apply f p x
/-- Integer-power Darboux product `∏ r, p r x ^ α r`. -/
public abbrev darbouxZPowProd {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ) (α : k → ℤ)
    (x : ι → ℝ) : ℝ := ODE.darbouxZPowProd p α x
public theorem darbouxZPowProd_def {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ) (α : k → ℤ) :
    darbouxZPowProd p α = fun x ↦ ∏ r, p r x ^ α r := ODE.darbouxZPowProd_def p α
public theorem darbouxZPowProd_apply {ι k : Type*} [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ) :
    darbouxZPowProd p α x = ∏ r, p r x ^ α r := ODE.darbouxZPowProd_apply p α x
/-- Combined cofactor `∑ r, (α r : ℝ) * cbar r x` for an integer-power Darboux product. -/
public abbrev darbouxZPowCofactor {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) (x : ι → ℝ) : ℝ := ODE.darbouxZPowCofactor cbar α x
public theorem darbouxZPowCofactor_def {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℤ) : darbouxZPowCofactor cbar α = fun x ↦ ∑ r, (α r : ℝ) * cbar r x :=
  ODE.darbouxZPowCofactor_def cbar α
public theorem darbouxZPowCofactor_apply {ι k : Type*} [Fintype k]
    (cbar : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ) :
    darbouxZPowCofactor cbar α x = ∑ r, (α r : ℝ) * cbar r x :=
  ODE.darbouxZPowCofactor_apply cbar α x
/-- Real-power Darboux product `∏ r, Real.rpow (p r x) (α r)`. -/
public abbrev darbouxRPowProd {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ) (α : k → ℝ)
    (x : ι → ℝ) : ℝ := ODE.darbouxRPowProd p α x
public theorem darbouxRPowProd_def {ι k : Type*} [Fintype k] (p : k → (ι → ℝ) → ℝ) (α : k → ℝ) :
    darbouxRPowProd p α = fun x ↦ ∏ r, Real.rpow (p r x) (α r) := ODE.darbouxRPowProd_def p α
public theorem darbouxRPowProd_apply {ι k : Type*} [Fintype k]
    (p : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ) :
    darbouxRPowProd p α x = ∏ r, Real.rpow (p r x) (α r) := ODE.darbouxRPowProd_apply p α x
/-- Combined cofactor `∑ r, α r * cbar r x` for a real-power Darboux product. -/
public abbrev darbouxRPowCofactor {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) (x : ι → ℝ) : ℝ := ODE.darbouxRPowCofactor cbar α x
public theorem darbouxRPowCofactor_def {ι k : Type*} [Fintype k] (cbar : k → (ι → ℝ) → ℝ)
    (α : k → ℝ) : darbouxRPowCofactor cbar α = fun x ↦ ∑ r, α r * cbar r x :=
  ODE.darbouxRPowCofactor_def cbar α
public theorem darbouxRPowCofactor_apply {ι k : Type*} [Fintype k]
    (cbar : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ) :
    darbouxRPowCofactor cbar α x = ∑ r, α r * cbar r x := ODE.darbouxRPowCofactor_apply cbar α x
/-- Global differentiability of multivariate polynomial evaluation on `ι → ℝ`. -/
public theorem differentiable_mvPolynomial_eval {ι : Type*} [Finite ι] (P : MvPolynomial ι ℝ) :
    Differentiable ℝ (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  let _ := Fintype.ofFinite ι; exact ODE.differentiable_mvPolynomial_eval P

variable {ι : Type*} [Fintype ι]

/-- Algebraic Lie derivative `∑ i, F i * ∂_i P` of a multivariate polynomial `P`. -/
public abbrev polyLieDeriv (F : ι → MvPolynomial ι ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ := ODE.polyLieDeriv F P
public theorem polyLieDeriv_def (F : ι → MvPolynomial ι ℝ) (P : MvPolynomial ι ℝ) :
    polyLieDeriv F P = ∑ i, F i * MvPolynomial.pderiv i P := ODE.polyLieDeriv_def F P
public theorem polyLieDeriv_apply (F : ι → MvPolynomial ι ℝ)
    (P : MvPolynomial ι ℝ) : polyLieDeriv F P = ∑ i, F i * MvPolynomial.pderiv i P :=
  ODE.polyLieDeriv_apply F P
/-- Algebraic continuous Darboux polynomial predicate `polyLieDeriv F P = Cbar * P`. -/
public abbrev IsContinuousDarbouxPoly (F : ι → MvPolynomial ι ℝ)
    (P Cbar : MvPolynomial ι ℝ) : Prop := ODE.IsContinuousDarbouxPoly F P Cbar
public theorem isContinuousDarbouxPoly_def (F : ι → MvPolynomial ι ℝ)
    (P Cbar : MvPolynomial ι ℝ) :
    IsContinuousDarbouxPoly F P Cbar = (polyLieDeriv F P = Cbar * P) :=
  ODE.isContinuousDarbouxPoly_def F P Cbar
public theorem isContinuousDarbouxPoly_iff {F : ι → MvPolynomial ι ℝ}
    {P Cbar : MvPolynomial ι ℝ} : IsContinuousDarbouxPoly F P Cbar ↔ polyLieDeriv F P = Cbar * P :=
  ODE.isContinuousDarbouxPoly_iff
/-- Analytic continuous Darboux predicate on `U`: `p` is differentiable and `L_f p = cbar * p`. -/
public abbrev IsContinuousDarbouxOn (f : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p cbar : (ι → ℝ) → ℝ) : Prop := ODE.IsContinuousDarbouxOn f U p cbar
public theorem isContinuousDarbouxOn_def (f : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (p cbar : (ι → ℝ) → ℝ) : IsContinuousDarbouxOn f U p cbar =
      ∀ x ∈ U, DifferentiableAt ℝ p x ∧ lieDeriv f p x = cbar x * p x :=
  ODE.isContinuousDarbouxOn_def f U p cbar
public theorem isContinuousDarbouxOn_iff {f : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ} : IsContinuousDarbouxOn f U p cbar ↔
      ∀ x ∈ U, DifferentiableAt ℝ p x ∧ lieDeriv f p x = cbar x * p x :=
  ODE.isContinuousDarbouxOn_iff

/-- Additivity of `polyLieDeriv`. -/
public theorem polyLieDeriv_add (F : ι → MvPolynomial ι ℝ) (P Q : MvPolynomial ι ℝ) :
    polyLieDeriv F (P + Q) = polyLieDeriv F P + polyLieDeriv F Q := ODE.polyLieDeriv_add F P Q
/-- Leibniz product rule for `polyLieDeriv`. -/
public theorem polyLieDeriv_mul (F : ι → MvPolynomial ι ℝ) (P Q : MvPolynomial ι ℝ) :
    polyLieDeriv F (P * Q) = polyLieDeriv F P * Q + P * polyLieDeriv F Q :=
  ODE.polyLieDeriv_mul F P Q
/-- Multiplicative closure of algebraic continuous Darboux polynomials. -/
public theorem IsContinuousDarbouxPoly.mul {F : ι → MvPolynomial ι ℝ}
    {P Q C1 C2 : MvPolynomial ι ℝ} (hP : IsContinuousDarbouxPoly F P C1)
    (hQ : IsContinuousDarbouxPoly F Q C2) : IsContinuousDarbouxPoly F (P * Q) (C1 + C2) :=
  ODE.IsContinuousDarbouxPoly.mul hP hQ
/-- Global real-analyticity of multivariate polynomial evaluation on `ι → ℝ`. -/
public theorem analyticOnNhd_mvPolynomial_eval (P : MvPolynomial ι ℝ) :
    AnalyticOnNhd ℝ (fun x : ι → ℝ ↦ MvPolynomial.eval x P) Set.univ :=
  ODE.analyticOnNhd_mvPolynomial_eval P
/-- Compatibility of analytic and algebraic Lie derivatives for polynomials. -/
public theorem lieDeriv_mvPolynomial_eval (F : ι → MvPolynomial ι ℝ) (P : MvPolynomial ι ℝ)
    (x : ι → ℝ) : lieDeriv (fun y i ↦ MvPolynomial.eval y (F i))
      (fun y ↦ MvPolynomial.eval y P) x = MvPolynomial.eval x (polyLieDeriv F P) :=
  ODE.lieDeriv_mvPolynomial_eval F P x
/-- Every algebraic continuous Darboux polynomial defines an analytic Darboux function on `U`. -/
public theorem IsContinuousDarbouxPoly.isContinuousDarbouxOn {F : ι → MvPolynomial ι ℝ}
    {P Cbar : MvPolynomial ι ℝ} (hP : IsContinuousDarbouxPoly F P Cbar) (U : Set (ι → ℝ)) :
    IsContinuousDarbouxOn (fun y i ↦ MvPolynomial.eval y (F i)) U
      (fun y ↦ MvPolynomial.eval y P) (fun y ↦ MvPolynomial.eval y Cbar) :=
  ODE.IsContinuousDarbouxPoly.isContinuousDarbouxOn hP U
/-- Continuum-limit bridge for step-size-dependent Darboux families. -/
public theorem lieDeriv_eq_of_discreteDarboux_tendsto_dep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E → E} {f : E → E} {P : ℝ → E → ℝ} {pbar : E → ℝ}
    {C : ℝ → E → ℝ} {cbar : E → ℝ} {x : E}
    (hP_val : Tendsto (fun h ↦ P h x) (𝓝[≠] 0) (𝓝 (pbar x)))
    (hP_diff : ∀ᶠ q : ℝ × E in 𝓝[≠] 0 ×ˢ 𝓝 x, DifferentiableAt ℝ (P q.1) q.2)
    (hP_fderiv : Tendsto (fun q : ℝ × E ↦ fderiv ℝ (P q.1) q.2)
      (𝓝[≠] 0 ×ˢ 𝓝 x) (𝓝 (fderiv ℝ pbar x)))
    (hϕ : Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ᶠ h in 𝓝[≠] 0, P h (ϕ h x) = C h x * P h x)
    (hC : Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    lieDeriv f pbar x = cbar x * pbar x :=
  ODE.lieDeriv_eq_of_discreteDarboux_tendsto_dep hP_val hP_diff hP_fderiv hϕ hDarb hC
/-- Continuum-limit bridge for a fixed `C^1` Darboux function. -/
public theorem lieDeriv_eq_of_discreteDarboux_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E → E} {f : E → E} {p : E → ℝ} {C : ℝ → E → ℝ}
    {cbar : E → ℝ} {x : E} (hp_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hp_fderiv : ContinuousAt (fderiv ℝ p) x)
    (hϕ : Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ᶠ h in 𝓝[≠] 0, p (ϕ h x) = C h x * p x)
    (hC : Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    lieDeriv f p x = cbar x * p x :=
  ODE.lieDeriv_eq_of_discreteDarboux_tendsto hp_diff hp_fderiv hϕ hDarb hC
/-- Domain-level continuum-limit bridge for a fixed `C^1` Darboux function. -/
public theorem isContinuousDarbouxOn_of_discreteDarboux_tendsto {ϕ : ℝ → (ι → ℝ) → (ι → ℝ)}
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p : (ι → ℝ) → ℝ} {C : ℝ → (ι → ℝ) → ℝ}
    {cbar : (ι → ℝ) → ℝ} (hp_diff : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hp_fderiv : ∀ x ∈ U, ContinuousAt (fderiv ℝ p) x)
    (hϕ : ∀ x ∈ U, Tendsto (fun h ↦ h⁻¹ • (ϕ h x - x)) (𝓝[≠] 0) (𝓝 (f x)))
    (hDarb : ∀ x ∈ U, ∀ᶠ h in 𝓝[≠] 0, IsDiscreteDarbouxFunOn (ϕ h) U p (C h))
    (hC : ∀ x ∈ U, Tendsto (fun h ↦ (C h x - 1) / h) (𝓝[≠] 0) (𝓝 (cbar x))) :
    IsContinuousDarbouxOn f U p cbar :=
  ODE.isContinuousDarbouxOn_of_discreteDarboux_tendsto hp_diff hp_fderiv hϕ hDarb hC
/-- Infinitesimal slope of a finite product of discrete cofactors equals the cofactor sum. -/
public theorem tendsto_finset_prod_slope_eq_sum {κ : Type*} (s : Finset κ) (C : κ → ℝ → ℝ)
    (cbar : κ → ℝ) (hC : ∀ r ∈ s, Tendsto (fun h : ℝ ↦ (C r h - 1) / h) (𝓝[≠] 0) (𝓝 (cbar r))) :
    Tendsto (fun h : ℝ ↦ ((∏ r ∈ s, C r h) - 1) / h) (𝓝[≠] 0) (𝓝 (∑ r ∈ s, cbar r)) :=
  ODE.tendsto_finset_prod_slope_eq_sum s C cbar hC
/-- Cofactor sum equals the infinitesimal slope of a factored discrete quantity. -/
public theorem sum_contCofactors_eq_of_prod_tendsto {κ : Type*} (s : Finset κ) (J : ℝ → ℝ)
    (C : κ → ℝ → ℝ) (cbar : κ → ℝ) (d : ℝ)
    (hJ_eq : ∀ᶠ h in 𝓝[≠] 0, J h = ∏ r ∈ s, C r h)
    (hJ_tendsto : Tendsto (fun h : ℝ ↦ (J h - 1) / h) (𝓝[≠] 0) (𝓝 d))
    (hC : ∀ r ∈ s, Tendsto (fun h : ℝ ↦ (C r h - 1) / h) (𝓝[≠] 0) (𝓝 (cbar r))) :
    ∑ r ∈ s, cbar r = d := ODE.sum_contCofactors_eq_of_prod_tendsto s J C cbar d hJ_eq hJ_tendsto hC
/-- Leibniz product rule for the analytic Lie derivative `lieDeriv`. -/
public theorem lieDeriv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (p q : E → ℝ) (x : E) (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    lieDeriv f (fun y ↦ p y * q y) x = lieDeriv f p x * q x + p x * lieDeriv f q x :=
  ODE.lieDeriv_mul f p q x hp hq
/-- Goriely's multiplicative Lie-derivative identity for integer-power Darboux products. -/
public theorem lieDeriv_darbouxZPowProd {k : Type*} [Fintype k] (f : (ι → ℝ) → (ι → ℝ))
    (p cbar : k → (ι → ℝ) → ℝ) (α : k → ℤ) (x : ι → ℝ) (hp : ∀ r, DifferentiableAt ℝ (p r) x)
    (hne : ∀ r, p r x ≠ 0) (hlie : ∀ r, lieDeriv f (p r) x = cbar r x * p r x) :
    lieDeriv f (darbouxZPowProd p α) x = darbouxZPowCofactor cbar α x * darbouxZPowProd p α x :=
  ODE.lieDeriv_darbouxZPowProd f p cbar α x hp hne hlie
/-- Domain-wide `IsContinuousDarbouxOn` closure for integer-power Darboux products. -/
public theorem isContinuousDarbouxOn_darbouxZPowProd {k : Type*} [Fintype k]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : k → (ι → ℝ) → ℝ}
    (hp : ∀ r, IsContinuousDarbouxOn f U (p r) (cbar r)) (hne : ∀ x ∈ U, ∀ r, p r x ≠ 0)
    (α : k → ℤ) : IsContinuousDarbouxOn f U (darbouxZPowProd p α) (darbouxZPowCofactor cbar α) :=
  ODE.isContinuousDarbouxOn_darbouxZPowProd hp hne α
/-- Goriely's multiplicative Lie-derivative identity for real-power Darboux products. -/
public theorem lieDeriv_darbouxRPowProd {k : Type*} [Fintype k] (f : (ι → ℝ) → (ι → ℝ))
    (p cbar : k → (ι → ℝ) → ℝ) (α : k → ℝ) (x : ι → ℝ) (hp : ∀ r, DifferentiableAt ℝ (p r) x)
    (hne : ∀ r, p r x ≠ 0) (hlie : ∀ r, lieDeriv f (p r) x = cbar r x * p r x) :
    lieDeriv f (darbouxRPowProd p α) x = darbouxRPowCofactor cbar α x * darbouxRPowProd p α x :=
  ODE.lieDeriv_darbouxRPowProd f p cbar α x hp hne hlie
/-- Domain-wide `IsContinuousDarbouxOn` closure for real-power Darboux products. -/
public theorem isContinuousDarbouxOn_darbouxRPowProd {k : Type*} [Fintype k]
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : k → (ι → ℝ) → ℝ}
    (hp : ∀ r, IsContinuousDarbouxOn f U (p r) (cbar r)) (hne : ∀ x ∈ U, ∀ r, p r x ≠ 0)
    (α : k → ℝ) : IsContinuousDarbouxOn f U (darbouxRPowProd p α) (darbouxRPowCofactor cbar α) :=
  ODE.isContinuousDarbouxOn_darbouxRPowProd hp hne α

section Trajectory
variable {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {p cbar : (ι → ℝ) → ℝ}
/-- Chain rule for a continuous Darboux function along an integral curve `IsIntegralCurveOn`. -/
public theorem IsContinuousDarbouxOn.hasDerivWithinAt_comp (hp : IsContinuousDarbouxOn f U p cbar)
    {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγU : ∀ t ∈ J, γ t ∈ U) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ p (γ u)) (cbar (γ t) * p (γ t)) J t :=
  ODE.IsContinuousDarbouxOn.hasDerivWithinAt_comp hp hγ hγU ht
/-- Integrating-factor evolution along an integral curve `IsIntegralCurveOn`. -/
public theorem IsContinuousDarbouxOn.eq_exp_integral_mul (hp : IsContinuousDarbouxOn f U p cbar)
    {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hJc : J.OrdConnected)
    (hcbar : ContinuousOn (fun u ↦ cbar (γ u)) J) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγU : ∀ u ∈ J, γ u ∈ U) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) = Real.exp (∫ u in s..t, cbar (γ u)) * p (γ s) :=
  ODE.IsContinuousDarbouxOn.eq_exp_integral_mul hp hJc hcbar hγ hγU hs ht
/-- Nonvanishing invariance along an integral curve `IsIntegralCurveOn`. -/
public theorem IsContinuousDarbouxOn.ne_zero_iff (hp : IsContinuousDarbouxOn f U p cbar)
    {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hJc : J.OrdConnected)
    (hcbar : ContinuousOn (fun u ↦ cbar (γ u)) J) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγU : ∀ u ∈ J, γ u ∈ U) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) ≠ 0 ↔ p (γ s) ≠ 0 := ODE.IsContinuousDarbouxOn.ne_zero_iff hp hJc hcbar hγ hγU hs ht
/-- First-integral conservation along an integral curve when `cbar = 0` on `U`. -/
public theorem IsContinuousDarbouxOn.first_integral (hp : IsContinuousDarbouxOn f U p cbar)
    {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hJc : J.OrdConnected) (hcbar0 : ∀ x ∈ U, cbar x = 0)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J) (hγU : ∀ u ∈ J, γ u ∈ U)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : p (γ t) = p (γ s) :=
  ODE.IsContinuousDarbouxOn.first_integral hp hJc hcbar0 hγ hγU hs ht
/-- Two-time exponential evolution along an integral curve when `cbar = c` on `U`. -/
public theorem IsContinuousDarbouxOn.eq_mul_exp_const_sub {c : ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hJc : J.OrdConnected)
    (hcbar : ∀ x ∈ U, cbar x = c) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγU : ∀ u ∈ J, γ u ∈ U) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    p (γ t) = p (γ s) * Real.exp (c * (t - s)) :=
  ODE.IsContinuousDarbouxOn.eq_mul_exp_const_sub hp hJc hcbar hγ hγU hs ht
/-- Initial-value exponential evolution at `t = 0` when `cbar = c` on `U`. -/
public theorem IsContinuousDarbouxOn.eq_mul_exp_const {c : ℝ}
    (hp : IsContinuousDarbouxOn f U p cbar) {γ : ℝ → (ι → ℝ)} {J : Set ℝ} (hJc : J.OrdConnected)
    (hcbar : ∀ x ∈ U, cbar x = c) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγU : ∀ u ∈ J, γ u ∈ U) (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) :
    p (γ t) = p (γ 0) * Real.exp (c * t) :=
  ODE.IsContinuousDarbouxOn.eq_mul_exp_const hp hJc hcbar hγ hγU h0 ht
end Trajectory

end ContinuousDarboux

/-! ### 3. Inverse-Density Measure Preservation, Flow Theory, and Kahan Bridge -/

section MeasurePreservation

variable {ι : Type*} [Fintype ι]

/-- Weighted Lebesgue measure `|p(x)|⁻¹ dx` on `ι → ℝ`. -/
public abbrev invDensityMeasure (p : (ι → ℝ) → ℝ) : Measure (ι → ℝ) := ODE.invDensityMeasure p
public theorem invDensityMeasure_def (p : (ι → ℝ) → ℝ) :
    invDensityMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (|p x|)⁻¹) :=
  ODE.invDensityMeasure_def p
public theorem invDensityMeasure_apply (p : (ι → ℝ) → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    invDensityMeasure p s = ∫⁻ x in s, ENNReal.ofReal (|p x|)⁻¹ := ODE.invDensityMeasure_apply p hs
/-- Inverse-density measure for unit density `1` coincides with Lebesgue `volume`. -/
public theorem invDensityMeasure_one :
    invDensityMeasure (fun _ : ι → ℝ ↦ (1 : ℝ)) = volume := ODE.invDensityMeasure_one

variable [DecidableEq ι]

/-- Coordinate divergence `div f(x) = tr(J_f(x))` of a vector field on `ι → ℝ`. -/
public abbrev vectorFieldDiv (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ODE.vectorFieldDiv f x
public theorem vectorFieldDiv_def (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldDiv f x = (jacobianMatrix f x).trace := ODE.vectorFieldDiv_def f x
public theorem vectorFieldDiv_apply (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldDiv f x = (jacobianMatrix f x).trace := ODE.vectorFieldDiv_apply f x
/-- Continuous-linear-map determinant `(fderiv ℝ ϕ x).det` equals `(jacobianMatrix ϕ x).det`. -/
public theorem det_fderiv_eq_det_jacobianMatrix (ϕ : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : (fderiv ℝ ϕ x).det = (jacobianMatrix ϕ x).det :=
  ODE.det_fderiv_eq_det_jacobianMatrix ϕ x

section DiscreteMeasure
variable {ϕ : (ι → ℝ) → (ι → ℝ)} {p : (ι → ℝ) → ℝ}
/-- Setwise inverse-density measure preservation for a discrete Darboux function. -/
public theorem invDensityMeasure_image_eq {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ ϕ x) (hinj : Set.InjOn ϕ s)
    (hdarb : IsDiscreteDarbouxFunOn ϕ s p (fun x ↦ (jacobianMatrix ϕ x).det))
    (hp : ∀ x ∈ s, p x ≠ 0) (hJ : ∀ x ∈ s, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurableSet (ϕ '' s) ∧ invDensityMeasure p (ϕ '' s) = invDensityMeasure p s :=
  ODE.invDensityMeasure_image_eq hs hdiff hinj hdarb hp hJ
/-- Setwise inverse-density measure preservation for a discrete Darboux polynomial. -/
public theorem IsDiscreteDarbouxOn.invDensityMeasure_image_eq {P : MvPolynomial ι ℝ}
    {s : Set (ι → ℝ)} (hP : IsDiscreteDarbouxOn ϕ s P (fun x ↦ (jacobianMatrix ϕ x).det))
    (hs : MeasurableSet s) (hdiff : ∀ x ∈ s, DifferentiableAt ℝ ϕ x) (hinj : Set.InjOn ϕ s)
    (hP₀ : ∀ x ∈ s, MvPolynomial.eval x P ≠ 0) (hJ : ∀ x ∈ s, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurableSet (ϕ '' s) ∧ invDensityMeasure (fun x ↦ MvPolynomial.eval x P) (ϕ '' s) =
      invDensityMeasure (fun x ↦ MvPolynomial.eval x P) s :=
  ODE.IsDiscreteDarbouxOn.invDensityMeasure_image_eq hP hs hdiff hinj hP₀ hJ
/-- Volume preservation for `NumericalAnalysis.IsVolumePreservingMap` on an invariant domain `U`. -/
public theorem measurePreserving_restrict_volume_of_isVolumePreservingMap {U : Set (ι → ℝ)}
    (hϕ : IsVolumePreservingMap ϕ) (hU : MeasurableSet U) (hmaps : Set.MapsTo ϕ U U)
    (hinj : Set.InjOn ϕ U) (hsurj : Set.SurjOn ϕ U U) :
    MeasurePreserving (hmaps.restrict ϕ U U)
        (volume.comap Subtype.val) (volume.comap Subtype.val) ∧
      MeasurePreserving ϕ (volume.restrict U) (volume.restrict U) :=
  ODE.measurePreserving_restrict_volume_of_isVolumePreservingMap hϕ hU hmaps hinj hsurj

section InvariantDomain
variable {U : Set (ι → ℝ)} (hU : MeasurableSet U) (hmaps : Set.MapsTo ϕ U U)
  (hinj : Set.InjOn ϕ U) (hsurj : Set.SurjOn ϕ U U) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ ϕ x)
  (hdarb : IsDiscreteDarbouxFunOn ϕ U p (fun x ↦ (jacobianMatrix ϕ x).det))
  (hp : ∀ x ∈ U, p x ≠ 0) (hJ : ∀ x ∈ U, (jacobianMatrix ϕ x).det ≠ 0)
include hU hmaps hinj hsurj hdiff hdarb hp hJ
/-- Subtype `MeasurePreserving` on an invariant domain for `(invDensityMeasure p).comap val`. -/
public theorem measurePreserving_restrict_invDensityMeasure :
    MeasurePreserving (hmaps.restrict ϕ U U)
      ((invDensityMeasure p).comap Subtype.val) ((invDensityMeasure p).comap Subtype.val) :=
  ODE.measurePreserving_restrict_invDensityMeasure hU hmaps hinj hsurj hdiff hdarb hp hJ
/-- Pushforward invariance of `(invDensityMeasure p).restrict U` along `ϕ`. -/
public theorem map_restrict_invDensityMeasure_eq :
    Measure.map ϕ ((invDensityMeasure p).restrict U) = (invDensityMeasure p).restrict U :=
  ODE.map_restrict_invDensityMeasure_eq hU hmaps hinj hsurj hdiff hdarb hp hJ
/-- Ambient `MeasurePreserving` on `(invDensityMeasure p).restrict U` for measurable `ϕ`. -/
public theorem measurePreserving_invDensityMeasure_restrict (hmeas : Measurable ϕ) :
    MeasurePreserving ϕ ((invDensityMeasure p).restrict U) ((invDensityMeasure p).restrict U) :=
  ODE.measurePreserving_invDensityMeasure_restrict hmeas hU hmaps hinj hsurj hdiff hdarb hp hJ
end InvariantDomain
end DiscreteMeasure

section Flow
variable {U : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)} {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
/-- Variational equation for the flow Jacobian along `IsIntegralCurveOn`. -/
public theorem hasDerivAt_jacobianMatrix_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {J : Set ℝ} (hJ_open : IsOpen J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) : HasDerivAt (fun s ↦ jacobianMatrix (Φ s) x)
      (jacobianMatrix f (Φ t x) * jacobianMatrix (Φ t) x) t :=
  ODE.hasDerivAt_jacobianMatrix_flow hU hf hJ_open hΦ_smooth hΦ_maps hΦ_ode ht hx
/-- Liouville–Jacobi exponential determinant formula along `IsIntegralCurveOn`. -/
public theorem det_jacobianMatrix_flow_eq_exp_integral (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    (jacobianMatrix (Φ t) x).det = Real.exp (∫ s in (0 : ℝ)..t, vectorFieldDiv f (Φ s x)) :=
  ODE.det_jacobianMatrix_flow_eq_exp_integral
    hU hf hJ_open hJ_ord h0 hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht hx
/-- Continuous-to-discrete Darboux bridge along a flow with divergence cofactor. -/
public theorem darboux_flow_eq_det_jacobianMatrix_mul (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {p : (ι → ℝ) → ℝ} (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    p (Φ t x) = (jacobianMatrix (Φ t) x).det * p x :=
  ODE.darboux_flow_eq_det_jacobianMatrix_mul
    hU hf hp hJ_open hJ_ord h0 hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht hx
/-- Setwise inverse-density measure preservation along a continuous flow. -/
public theorem invDensityMeasure_image_flow_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {p : (ι → ℝ) → ℝ} (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hs_sub : s ⊆ { x ∈ U | p x ≠ 0 }) (hinj : Set.InjOn (Φ t) s) :
    MeasurableSet (Φ t '' s) ∧ invDensityMeasure p (Φ t '' s) = invDensityMeasure p s :=
  ODE.invDensityMeasure_image_flow_eq
    hU hf hp hJ_open hJ_ord h0 hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht hs hs_sub hinj
/-- Global flow `MeasurePreserving` along `IsIntegralCurve` for divergence-cofactor densities. -/
public theorem measurePreserving_restrict_flow_invDensityMeasure (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {p : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) (hp₀ : ∀ x ∈ U, p x ≠ 0)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (Set.univ ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t : ℝ, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_inv : ∀ t : ℝ, ∀ x ∈ U, Φ (-t) (Φ t x) = x)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurve (fun s ↦ Φ s x) (fun _ ↦ f)) (t : ℝ) :
    MeasurePreserving (Set.MapsTo.restrict (Φ t) U U (fun x hx ↦ hΦ_maps t x hx))
      ((invDensityMeasure p).comap Subtype.val) ((invDensityMeasure p).comap Subtype.val) ∧
      Measure.map (Φ t) ((invDensityMeasure p).restrict U) = (invDensityMeasure p).restrict U :=
  ODE.measurePreserving_restrict_flow_invDensityMeasure
    hU hf hp hp₀ hΦ_smooth hΦ_zero hΦ_maps hΦ_inv hΦ_ode t
/-- Unit function `1` is continuous Darboux with cofactor `vectorFieldDiv f` when div-free. -/
public theorem isContinuousDarbouxOn_one_of_isDivergenceFree (hf : IsDivergenceFree f)
    (U : Set (ι → ℝ)) : IsContinuousDarbouxOn f U (fun _ ↦ (1 : ℝ)) (vectorFieldDiv f) :=
  ODE.isContinuousDarbouxOn_one_of_isDivergenceFree hf U
/-- Liouville's volume-preservation theorem for global `C^2` flows of `IsDivergenceFree` fields. -/
public theorem measurePreserving_restrict_flow_volume_of_isDivergenceFree (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hdiv : IsDivergenceFree f)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (Set.univ ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t : ℝ, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_inv : ∀ t : ℝ, ∀ x ∈ U, Φ (-t) (Φ t x) = x)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurve (fun s ↦ Φ s x) (fun _ ↦ f)) (t : ℝ) :
    MeasurePreserving (Set.MapsTo.restrict (Φ t) U U (fun x hx ↦ hΦ_maps t x hx))
      (volume.comap Subtype.val) (volume.comap Subtype.val) ∧
      Measure.map (Φ t) (volume.restrict U) = volume.restrict U :=
  ODE.measurePreserving_restrict_flow_volume_of_isDivergenceFree
    hU hf hdiv hΦ_smooth hΦ_zero hΦ_maps hΦ_inv hΦ_ode t
end Flow

/-- Continuous Darboux divergence relation for a Kahan-factored product of Darboux functions. -/
public theorem isContinuousDarbouxOn_prod_of_kahan {κ : Type*} [Fintype κ]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (U : Set (ι → ℝ)) (p cbar : κ → (ι → ℝ) → ℝ)
    (C : κ → ℝ → (ι → ℝ) → ℝ) (hp : ∀ r, IsContinuousDarbouxOn Q.eval U (p r) (cbar r))
    (hne : ∀ x ∈ U, ∀ r, p r x ≠ 0)
    (hJ : ∀ x ∈ U, ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (jacobianMatrix (Q.kahanMap h) x).det = ∏ r : κ, C r h x)
    (hC : ∀ x ∈ U, ∀ r : κ,
      Tendsto (fun h : ℝ ↦ (C r h x - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (cbar r x))) :
    IsContinuousDarbouxOn Q.eval U (darbouxZPowProd p (fun _ ↦ 1)) (vectorFieldDiv Q.eval) :=
  isContinuousDarbouxOn_iff.mpr fun x hx ↦ by
    have h := isContinuousDarbouxOn_iff.mp
      (isContinuousDarbouxOn_darbouxZPowProd hp hne (fun _ ↦ 1)) x hx
    have hsum : darbouxZPowCofactor cbar (fun _ : κ ↦ (1 : ℤ)) x = vectorFieldDiv Q.eval x := by
      simpa [darbouxZPowCofactor_apply] using
        sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod
          Q x Finset.univ C cbar (hJ x hx) (fun r _ ↦ hC x hx r)
    exact ⟨h.1, hsum ▸ h.2⟩

end MeasurePreservation

end

end Papers.arxiv_2104_05951
