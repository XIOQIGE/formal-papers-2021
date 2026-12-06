module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
public import Papers.arxiv_2107_12593.SurrogateScaling
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The PoBO Framework: Exact Cubature, Deterministic Reformulation, and Soundness

This module formalizes the exact nonnegative polynomial cubature rule, deterministic polynomial
reformulation, global optimality attainment, and end-to-end chance-constrained soundness from
Section 4 (*The PoBO Framework*, `implementation.tex`) of He and
Zhang (*PoBO*, `arXiv:2107.12593v2`):

1. **Exact nonnegative cubature (§4.4, `eq:quadrature_xi`)**: `IsPolyExactCubature`, the
   least-squares residual objective `cubatureResidualSq` (`eq:quadrature_xi`) and its zero-residual
   characterization `isPolyExactCubature_iff_cubatureResidualSq_eq_zero`, equivalence with
   `Quadrature.IsExactQuadrature` on `polySubmodule`, and Tchakaloff existence
   `exists_pos_isPolyExactCubature_of_ae_mem_compact` (and for `truncNormalMixture`).
2. **Deterministic PoBO reformulation and global optimality (§4.1 & §4.4, `eq:CC_poly_kinship`,
   `eq:CC_int_poly_kinship`, Algorithm 1)**: `IsPoBORiskFeasible`, `IsPoBOCubatureFeasible`,
   `IsPoBORiskOptimal`, `IsPoBOCubatureOptimal`, exact equivalences
   `isPoBOCubatureFeasible_iff_isPoBORiskFeasible` and
   `isPoBOCubatureOptimal_iff_isPoBORiskOptimal`, global optimum attainment
   `exists_isPoBOCubatureOptimal` on compact design boxes, and end-to-end chance-constrained
   soundness (`isChanceConstrainedFeasible_of_isPoBORiskFeasible`,
   `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible`,
   `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_yieldMetricMin`,
   `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal`).
3. **Non-vacuity and cubature-degree sharpness witnesses**: a positive correlated 2D witness on
   `synUncertaintyMeasure` and a continuous uniform counterexample showing that cubature exactness
   below `ρ * p` breaks chance-constrained soundness.

## Main declarations

- `Papers.arxiv_2107_12593.IsPolyExactCubature`,
  `Papers.arxiv_2107_12593.cubatureResidualSq`,
  `Papers.arxiv_2107_12593.isPolyExactCubature_iff_cubatureResidualSq_eq_zero`,
  `Papers.arxiv_2107_12593.isPolyExactCubature_iff_isExactQuadrature`,
  `Papers.arxiv_2107_12593.exists_pos_isPolyExactCubature_of_ae_mem_compact`,
  `Papers.arxiv_2107_12593.exists_pos_isPolyExactCubature_truncNormalMixture`.
- `Papers.arxiv_2107_12593.IsPoBORiskFeasible`,
  `Papers.arxiv_2107_12593.IsPoBOCubatureFeasible`,
  `Papers.arxiv_2107_12593.IsPoBORiskOptimal`,
  `Papers.arxiv_2107_12593.IsPoBOCubatureOptimal`,
  `Papers.arxiv_2107_12593.isPoBOCubatureFeasible_iff_isPoBORiskFeasible`,
  `Papers.arxiv_2107_12593.isPoBOCubatureOptimal_iff_isPoBORiskOptimal`,
  `Papers.arxiv_2107_12593.exists_isPoBOCubatureOptimal`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_isPoBORiskFeasible`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_isPoBOCubatureFeasible`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal`.

## Source correspondence

- `implementation.tex`:
  - Eq. (13) (§4.4): `IsPolyExactCubature`, `cubatureResidualSq`,
    `isPolyExactCubature_iff_cubatureResidualSq_eq_zero`,
    `exists_pos_isPolyExactCubature_of_ae_mem_compact`.
  - Eq. (10) (§4.1): `IsPoBORiskFeasible`, `IsPoBORiskOptimal`,
    `isChanceConstrainedFeasible_of_isPoBORiskFeasible`.
  - Eq. (14) & Algorithm 1 (§4.4): `IsPoBOCubatureFeasible`,
    `IsPoBOCubatureOptimal`, `isPoBOCubatureFeasible_iff_isPoBORiskFeasible`,
    `isPoBOCubatureOptimal_iff_isPoBORiskOptimal`, `exists_isPoBOCubatureOptimal`,
    `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Polynomial

namespace Papers.arxiv_2107_12593

/-! ### Exact nonnegative cubature and Tchakaloff existence -/

section ExactCubature

/-- A finite cubature rule `(nodes, weights)` is an exact nonnegative polynomial cubature rule up
to total degree `qdeg` for measure `μ` if all weights are nonnegative and the rule integrates
every `g : MvPolynomial (Fin d₂) ℝ` of total degree at most `qdeg` exactly. -/
def IsPolyExactCubature {d₂ M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂))) (qdeg : ℕ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) : Prop :=
  (∀ l : Fin M, 0 ≤ weights l) ∧
    ∀ g : MvPolynomial (Fin d₂) ℝ, g.totalDegree ≤ qdeg →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ ∧
        ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g =
          ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ

/-- Definitional formula for `IsPolyExactCubature`. -/
theorem isPolyExactCubature_def {d₂ M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂))) (qdeg : ℕ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) :
    IsPolyExactCubature μ qdeg nodes weights ↔ (∀ l : Fin M, 0 ≤ weights l) ∧
      ∀ g : MvPolynomial (Fin d₂) ℝ, g.totalDegree ≤ qdeg →
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ ∧
          ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g =
            ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ := Iff.rfl

/-- Characterization of `IsPolyExactCubature`. -/
@[simp, grind =]
theorem isPolyExactCubature_iff {d₂ M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))} {qdeg : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ} :
    IsPolyExactCubature μ qdeg nodes weights ↔ (∀ l : Fin M, 0 ≤ weights l) ∧
      ∀ g : MvPolynomial (Fin d₂) ℝ, g.totalDegree ≤ qdeg →
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ ∧
          ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g =
            ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ := Iff.rfl

/-- Weight nonnegativity from `IsPolyExactCubature`. -/
theorem IsPolyExactCubature.weights_nonneg {d₂ M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {qdeg : ℕ} {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg nodes weights) (l : Fin M) : 0 ≤ weights l := h.1 l

/-- Polynomial integrability from `IsPolyExactCubature`. -/
theorem IsPolyExactCubature.integrable {d₂ M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {qdeg : ℕ} {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg nodes weights) {g : MvPolynomial (Fin d₂) ℝ}
    (hg : g.totalDegree ≤ qdeg) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ := (h.2 g hg).1

/-- Exact integration identity from `IsPolyExactCubature`. -/
theorem IsPolyExactCubature.sum_eq_integral {d₂ M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {qdeg : ℕ} {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg nodes weights) {g : MvPolynomial (Fin d₂) ℝ}
    (hg : g.totalDegree ≤ qdeg) :
    ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g =
      ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ := (h.2 g hg).2

/-- Monotonicity of `IsPolyExactCubature` under lowering the degree bound. -/
theorem IsPolyExactCubature.mono {d₂ M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {qdeg₁ qdeg₂ : ℕ} {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg₂ nodes weights) (hle : qdeg₁ ≤ qdeg₂) :
    IsPolyExactCubature μ qdeg₁ nodes weights := ⟨h.1, fun g hg ↦ h.2 g (hg.trans hle)⟩

/-- Total weight equals `μ.real Set.univ` for any exact polynomial cubature rule. -/
theorem IsPolyExactCubature.sum_weights_eq_measure_univ {d₂ M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} {qdeg : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg nodes weights) : ∑ l : Fin M, weights l = μ.real Set.univ := by
  simpa using h.sum_eq_integral (g := (1 : MvPolynomial (Fin d₂) ℝ)) (by simp)

/-- Total weight equals `1` for any exact polynomial cubature rule on a probability space. -/
theorem IsPolyExactCubature.sum_weights_eq_one {d₂ M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ] {qdeg : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (h : IsPolyExactCubature μ qdeg nodes weights) : ∑ l : Fin M, weights l = 1 := by
  simpa using h.sum_weights_eq_measure_univ

/-- Least-squares cubature moment-matching objective (`eq:quadrature_xi`, `implementation.tex`
line 119): `∑_{β.degree ≤ 2 * q} (𝔼_ξ[Ψ β(ξ)] - ∑ l, weights l * Ψ β(nodes l))^2`. -/
noncomputable def cubatureResidualSq {d₂ M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ) (q : ℕ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) : ℝ :=
  ∑ β ∈ boundedExponents d₂ (2 * q),
    ((∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) (Ψ β) ∂μ) -
      ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) (Ψ β)) ^ 2

/-- Definitional formula for `cubatureResidualSq`. -/
theorem cubatureResidualSq_def {d₂ M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ) (q : ℕ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) :
    cubatureResidualSq μ Ψ q nodes weights =
      ∑ β ∈ boundedExponents d₂ (2 * q),
        ((∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) (Ψ β) ∂μ) -
          ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) (Ψ β)) ^ 2 := rfl

/-- Nonnegativity of `cubatureResidualSq`. -/
theorem cubatureResidualSq_nonneg {d₂ M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ) (q : ℕ)
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) :
    0 ≤ cubatureResidualSq μ Ψ q nodes weights :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every exact polynomial cubature rule of degree `2 * q` achieves `cubatureResidualSq = 0`
(the global minimum of `eq:quadrature_xi`) whenever `(Ψ β).totalDegree ≤ 2 * q` for
`β.degree ≤ 2 * q`. -/
theorem cubatureResidualSq_eq_zero_of_isPolyExactCubature {d₂ M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ} {q : ℕ}
    (hΨ_deg : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ 2 * q → (Ψ β).totalDegree ≤ 2 * q)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ (2 * q) nodes weights) :
    cubatureResidualSq μ Ψ q nodes weights = 0 := by
  rw [cubatureResidualSq_def]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [← hquad.sum_eq_integral (hΨ_deg β (mem_boundedExponents_iff.mp hβ)), sub_self, sq, mul_zero]

/-- **Zero-residual characterization of `eq:quadrature_xi`**: for any basis `Ψ` of degree `≤ 2 * q`
spanning `MvPolynomial.restrictTotalDegree (Fin d₂) ℝ (2 * q)` with `μ`-integrable elements, a rule
`(nodes, weights)` is an exact nonnegative cubature rule of order `2 * q` if and only if
`∀ l, 0 ≤ weights l` and `cubatureResidualSq μ Ψ q nodes weights = 0`. -/
theorem isPolyExactCubature_iff_cubatureResidualSq_eq_zero {d₂ M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ} {q : ℕ}
    (hΨ_deg : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ 2 * q → (Ψ β).totalDegree ≤ 2 * q)
    (hΨ_int : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ 2 * q →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (Ψ β)) μ)
    (hspan : MvPolynomial.restrictTotalDegree (Fin d₂) ℝ (2 * q) ≤
      Submodule.span ℝ (Ψ '' (boundedExponents d₂ (2 * q) : Set (Fin d₂ →₀ ℕ))))
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) :
    IsPolyExactCubature μ (2 * q) nodes weights ↔
      (∀ l : Fin M, 0 ≤ weights l) ∧ cubatureResidualSq μ Ψ q nodes weights = 0 := by
  refine ⟨fun h ↦ ⟨h.1, cubatureResidualSq_eq_zero_of_isPolyExactCubature hΨ_deg h⟩,
    fun ⟨hw, hzero⟩ ↦ ⟨hw, ?_⟩⟩
  rw [cubatureResidualSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
  let S : Submodule ℝ (MvPolynomial (Fin d₂) ℝ) :=
    { carrier := {g | Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ ∧
        ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g =
          ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ}
      zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        refine ⟨?_, ?_⟩
        · have heq : (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (g₁ + g₂)) =
              fun ξ : EuclideanSpace ℝ (Fin d₂) ↦
                MvPolynomial.eval (⇑ξ) g₁ + MvPolynomial.eval (⇑ξ) g₂ := by
            ext ξ; simp
          rw [heq]; exact hg₁.1.add hg₂.1
        · simp only [map_add, mul_add, Finset.sum_add_distrib]
          rw [hg₁.2, hg₂.2, ← integral_add hg₁.1 hg₂.1]
      smul_mem' := fun c {g} hg ↦ by
        have heq : (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (c • g)) =
            fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ c * MvPolynomial.eval (⇑ξ) g := by
          ext ξ; rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        refine ⟨?_, ?_⟩
        · rw [heq]; exact hg.1.const_mul c
        · have hsum : ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) (c • g) =
              c * ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodes l)) g := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hl := congrFun heq (nodes l)
            dsimp only at hl
            rw [hl]; ring
          rw [hsum, hg.2, heq, integral_const_mul] }
  have hle_S : Submodule.span ℝ (Ψ '' (boundedExponents d₂ (2 * q) : Set (Fin d₂ →₀ ℕ))) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨β, hβ_set, rfl⟩
    have hβ : β ∈ boundedExponents d₂ (2 * q) := Finset.mem_coe.mp hβ_set
    have hβ_deg : β.degree ≤ 2 * q := mem_boundedExponents_iff.mp hβ
    have hsq0 := sq_eq_zero_iff.mp (hzero β hβ)
    exact ⟨hΨ_int β hβ_deg, (sub_eq_zero.mp hsq0).symm⟩
  intro g hg
  exact hle_S (hspan ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hg))

/-- Linear embedding of `MvPolynomial (Fin d₂) ℝ` into continuous functions
`C(EuclideanSpace ℝ (Fin d₂), ℝ)`. -/
noncomputable def polyToContinuousMap (d₂ : ℕ) :
    MvPolynomial (Fin d₂) ℝ →ₗ[ℝ] C(EuclideanSpace ℝ (Fin d₂), ℝ) where
  toFun g := ⟨fun ξ ↦ MvPolynomial.eval (⇑ξ) g,
    (continuous_surrogateEval_right (d₁ := 0) (MvPolynomial.rename Sum.inr g) 0).congr
      fun ξ ↦ surrogateEval_rename_inr g 0 ξ⟩
  map_add' g₁ g₂ := by ext ξ; simp
  map_smul' c g := by ext ξ; simp [smul_eq_mul]

/-- Submodule of `C(EuclideanSpace ℝ (Fin d₂), ℝ)` spanned by multivariate polynomials of total
degree at most `qdeg`. -/
noncomputable def polySubmodule (d₂ qdeg : ℕ) : Submodule ℝ C(EuclideanSpace ℝ (Fin d₂), ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin d₂) ℝ qdeg).map (polyToContinuousMap d₂)

/-- Constant function `1` belongs to `polySubmodule d₂ qdeg`. -/
theorem one_mem_polySubmodule (d₂ qdeg : ℕ) :
    (1 : C(EuclideanSpace ℝ (Fin d₂), ℝ)) ∈ polySubmodule d₂ qdeg := by
  refine ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), ?_⟩
  ext ξ; simp [polyToContinuousMap]

/-- Equivalence between `IsPolyExactCubature` and `Quadrature.IsExactQuadrature` on
`polySubmodule d₂ qdeg`. -/
theorem isPolyExactCubature_iff_isExactQuadrature {d₂ M : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} {qdeg : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ} :
    IsPolyExactCubature μ qdeg nodes weights ↔
      (∀ l : Fin M, 0 ≤ weights l) ∧
        (∀ g : MvPolynomial (Fin d₂) ℝ, g.totalDegree ≤ qdeg →
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ) ∧
        Quadrature.IsExactQuadrature μ (polySubmodule d₂ qdeg) nodes weights := by
  rw [isPolyExactCubature_iff, Quadrature.isExactQuadrature_iff]
  constructor
  · rintro ⟨hw, hex⟩
    refine ⟨hw, fun g hg ↦ (hex g hg).1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    simpa [polyToContinuousMap] using
      (hex g ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hg)).2
  · rintro ⟨hw, hint, hquad⟩
    refine ⟨hw, fun g hg ↦ ⟨hint g hg, ?_⟩⟩
    have hmem : polyToContinuousMap d₂ g ∈ polySubmodule d₂ qdeg :=
      ⟨g, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hg, rfl⟩
    simpa [polyToContinuousMap] using hquad (polyToContinuousMap d₂ g) hmem

private noncomputable def compactPolyToCont {d₂ : ℕ} (K : Set (EuclideanSpace ℝ (Fin d₂))) :
    MvPolynomial (Fin d₂) ℝ →ₗ[ℝ] C(↥K, ℝ) where
  toFun g := ⟨fun ξ ↦ MvPolynomial.eval (⇑ξ.1) g,
    ((continuous_surrogateEval_right (d₁ := 0) (MvPolynomial.rename Sum.inr g) 0).congr
      fun ξ ↦ surrogateEval_rename_inr g 0 ξ).comp continuous_subtype_val⟩
  map_add' g₁ g₂ := by ext ξ; simp
  map_smul' c g := by ext ξ; simp [smul_eq_mul]

/-- **Existence of positive exact polynomial cubature (Tchakaloff)**: for any probability measure
`μ` on `EuclideanSpace ℝ (Fin d₂)` almost surely supported on a compact set `K` and any total
degree bound `qdeg`, there exist `1 ≤ M ≤ (qdeg + d₂).choose d₂` nodes in `K` and strictly
positive weights summing to `1` forming an exact polynomial cubature rule of degree `qdeg`. -/
theorem exists_pos_isPolyExactCubature_of_ae_mem_compact {d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d₂))} (hK : IsCompact K) (hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K)
    (qdeg : ℕ) :
    ∃ (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ),
      1 ≤ M ∧ M ≤ (qdeg + d₂).choose d₂ ∧ (∀ l : Fin M, nodes l ∈ K) ∧
        (∀ l : Fin M, 0 < weights l) ∧ ∑ l : Fin M, weights l = 1 ∧
        IsPolyExactCubature μ qdeg nodes weights := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let μK : Measure ↥K := Measure.comap Subtype.val μ
  have hμK_univ : μK Set.univ = 1 := by
    dsimp only [μK]
    rw [(MeasurableEmbedding.subtype_coe hK_meas).comap_apply, Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    have hc : μ Kᶜ = 0 := ae_iff.mp hK_ae
    have hadd := measure_add_measure_compl hK_meas (μ := μ)
    rw [hc, add_zero, measure_univ] at hadd
    exact hadd
  have : IsProbabilityMeasure μK := ⟨hμK_univ⟩
  let Psub : Submodule ℝ (MvPolynomial (Fin d₂) ℝ) :=
    MvPolynomial.restrictTotalDegree (Fin d₂) ℝ qdeg
  have : Finite {s : Fin d₂ →₀ ℕ // s.degree ≤ qdeg} :=
    Finite.of_injective
      (fun s : {s : Fin d₂ →₀ ℕ // s.degree ≤ qdeg} ↦
        (⟨s.1, mem_boundedExponents_iff.mpr s.2⟩ : ↥(boundedExponents d₂ qdeg)))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have : FiniteDimensional ℝ Psub :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin d₂) ℝ qdeg)
  let VK : Submodule ℝ C(↥K, ℝ) := Psub.map (compactPolyToCont K)
  have h1 : (1 : C(↥K, ℝ)) ∈ VK := by
    refine ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp), ?_⟩
    ext ξ; simp [compactPolyToCont]
  obtain ⟨M, nodesK, weights, hM_pos, hM_le, hw_pos, hw_sum1, hexact⟩ :=
    Quadrature.exists_pos_exactQuadrature_of_one_mem (μ := μK) VK h1
  have hdim_le : Module.finrank ℝ VK ≤ (qdeg + d₂).choose d₂ := by
    calc Module.finrank ℝ VK
        ≤ Module.finrank ℝ Psub := Submodule.finrank_map_le _ _
      _ = (qdeg + d₂).choose d₂ := by
          simpa using TauCeti.finrank_restrictTotalDegree (Fin d₂) ℝ qdeg
  refine ⟨M, fun l ↦ (nodesK l).1, weights, hM_pos, hM_le.trans hdim_le,
    fun l ↦ (nodesK l).2, hw_pos, hw_sum1, fun l ↦ (hw_pos l).le, fun g hg ↦ ?_⟩
  refine ⟨integrable_eval_euclideanSpace_of_ae_mem_compact hK hK_ae g, ?_⟩
  have hq' : ∑ l : Fin M, weights l * MvPolynomial.eval (⇑(nodesK l).1) g =
      ∫ ξ : ↥K, (compactPolyToCont K g) ξ ∂μK := by
    simpa [compactPolyToCont] using hexact (compactPolyToCont K g)
      ⟨g, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hg, rfl⟩
  have hint_eq : ∫ ξ : ↥K, (compactPolyToCont K g) ξ ∂μK =
      ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) g ∂μ := by
    change ∫ ξ : ↥K, MvPolynomial.eval (⇑(ξ : EuclideanSpace ℝ (Fin d₂))) g ∂μK = _
    rw [integral_subtype_comap hK_meas (fun ξ ↦ MvPolynomial.eval (⇑ξ) g),
      ← integral_eq_setIntegral hK_ae]
  exact hq'.trans hint_eq

/-- **Existence of positive exact polynomial cubature for truncated Gaussian mixtures**: every
`truncNormalMixture w m S a b` probability measure admits an exact strictly positive polynomial
cubature rule of degree `qdeg` with `1 ≤ M ≤ (qdeg + d₂).choose d₂` nodes inside
`⋃ k, euclideanBox (a k) (b k)` and weights summing to `1`. -/
theorem exists_pos_isPolyExactCubature_truncNormalMixture {κ : Type*} [Fintype κ] {d₂ : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ (Fin d₂))
    (S : κ → Matrix (Fin d₂) (Fin d₂) ℝ) (a b : κ → Fin d₂ → ℝ)
    (hpos : ∀ k, 0 < w.weights k → (S k).PosDef ∧ ∀ i, a k i < b k i) (qdeg : ℕ) :
    ∃ (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ),
      1 ≤ M ∧ M ≤ (qdeg + d₂).choose d₂ ∧
        (∀ l : Fin M, nodes l ∈ ⋃ k : κ, euclideanBox (a k) (b k)) ∧
        (∀ l : Fin M, 0 < weights l) ∧ ∑ l : Fin M, weights l = 1 ∧
        IsPolyExactCubature (truncNormalMixture w m S a b) qdeg nodes weights := by
  have : IsProbabilityMeasure (truncNormalMixture w m S a b) :=
    isProbabilityMeasure_truncNormalMixture w m S a b hpos
  exact exists_pos_isPolyExactCubature_of_ae_mem_compact (isCompact_iUnion_euclideanBox a b)
    (ae_mem_iUnion_euclideanBox_truncNormalMixture w m S a b) qdeg

end ExactCubature

/-! ### Deterministic PoBO reformulation and chance-constrained soundness -/

section PoBOReformulation

/-- Feasibility predicate for the PoBO risk-integral relaxation: `x ∈ Xset` and for each
constraint `i`,
`riskIntegral μ (fun z ↦ κ.eval z) (scaledYieldEval (υmin i) (y_hat i) (u i)) x ≤ ε i`. -/
def IsPoBORiskFeasible {d₁ d₂ n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁)))
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u υmin : Fin n → ℝ) (κ : ℝ[X]) (ε : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) : Prop :=
  x ∈ Xset ∧ ∀ i : Fin n,
    riskIntegral μ (fun z ↦ κ.eval z)
      (fun x' ξ ↦ scaledYieldEval (υmin i) (y_hat i) (u i) x' ξ) x ≤ ε i

/-- Definitional formula for `IsPoBORiskFeasible`. -/
theorem isPoBORiskFeasible_def {d₁ d₂ n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁))) (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u υmin : Fin n → ℝ) (κ : ℝ[X]) (ε : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x ↔ x ∈ Xset ∧ ∀ i : Fin n,
      riskIntegral μ (fun z ↦ κ.eval z)
        (fun x' ξ ↦ scaledYieldEval (υmin i) (y_hat i) (u i) x' ξ) x ≤ ε i := Iff.rfl

/-- Characterization of `IsPoBORiskFeasible`. -/
@[simp, grind =]
theorem isPoBORiskFeasible_iff {d₁ d₂ n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ}
    {u υmin : Fin n → ℝ} {κ : ℝ[X]} {ε : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d₁)} :
    IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x ↔ x ∈ Xset ∧ ∀ i : Fin n,
      riskIntegral μ (fun z ↦ κ.eval z)
        (fun x' ξ ↦ scaledYieldEval (υmin i) (y_hat i) (u i) x' ξ) x ≤ ε i := Iff.rfl

/-- Feasibility predicate for the deterministic cubature-discretized PoBO polynomial optimization
problem: `x ∈ Xset` and
`∑ l, weights l * κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤ ε i`. -/
def IsPoBOCubatureFeasible {d₁ d₂ n M : ℕ} (Xset : Set (EuclideanSpace ℝ (Fin d₁)))
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u υmin : Fin n → ℝ) (κ : ℝ[X])
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ)
    (ε : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d₁)) : Prop :=
  x ∈ Xset ∧ ∀ i : Fin n,
    ∑ l : Fin M, weights l * κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤ ε i

/-- Definitional formula for `IsPoBOCubatureFeasible`. -/
theorem isPoBOCubatureFeasible_def {d₁ d₂ n M : ℕ} (Xset : Set (EuclideanSpace ℝ (Fin d₁)))
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u υmin : Fin n → ℝ) (κ : ℝ[X])
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) (ε : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x ↔ x ∈ Xset ∧ ∀ i : Fin n,
      ∑ l : Fin M, weights l * κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤
        ε i := Iff.rfl

/-- Characterization of `IsPoBOCubatureFeasible`. -/
@[simp, grind =]
theorem isPoBOCubatureFeasible_iff {d₁ d₂ n M : ℕ} {Xset : Set (EuclideanSpace ℝ (Fin d₁))}
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u υmin : Fin n → ℝ} {κ : ℝ[X]}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ} {ε : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} :
    IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x ↔ x ∈ Xset ∧ ∀ i : Fin n,
      ∑ l : Fin M, weights l * κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤
        ε i := Iff.rfl

/-- **Exact cubature evaluation of the PoBO risk integral**: whenever `(nodes, weights)` is exact
up to degree `qdeg ≥ ρ * p`, `κ.natDegree ≤ ρ`, and `y_hat.totalDegree ≤ p`, the cubature sum
equals `riskIntegral` for every design `x`. -/
theorem sum_weights_kinship_scaledYieldEval_eq_riskIntegral {d₁ d₂ M ρ p qdeg : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ qdeg nodes weights) (hdeg : ρ * p ≤ qdeg)
    {κ : ℝ[X]} (hκ : κ.natDegree ≤ ρ) (υmin : ℝ)
    {y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : y_hat.totalDegree ≤ p) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ∑ l : Fin M, weights l * κ.eval (scaledYieldEval υmin y_hat u x (nodes l)) =
      riskIntegral μ (fun z ↦ κ.eval z) (fun x' ξ ↦ scaledYieldEval υmin y_hat u x' ξ) x := by
  have hpoly_deg : (riskIntegrandPoly κ υmin y_hat u x).totalDegree ≤ qdeg :=
    (totalDegree_riskIntegrandPoly_le κ υmin y_hat u x).trans
      ((Nat.mul_le_mul hκ hy).trans hdeg)
  have hex := hquad.sum_eq_integral hpoly_deg
  simp only [eval_riskIntegrandPoly] at hex
  simpa [riskIntegral_def] using hex

/-- **Deterministic reformulation equivalence**: if `(nodes, weights)` is an exact polynomial
cubature rule up to degree `qdeg ≥ ρ * p`, `IsPolyKinship ρ κ`, and each `y_hat i` has total
degree at most `p`, then `IsPoBOCubatureFeasible` and `IsPoBORiskFeasible` coincide identically. -/
theorem isPoBOCubatureFeasible_iff_isPoBORiskFeasible {d₁ d₂ n M ρ p qdeg : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))}
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u υmin : Fin n → ℝ} {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ qdeg nodes weights) (hdeg : ρ * p ≤ qdeg)
    (ε : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x ↔
      IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x := by
  simp only [isPoBOCubatureFeasible_iff, isPoBORiskFeasible_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [sum_weights_kinship_scaledYieldEval_eq_riskIntegral hquad hdeg hκ.natDegree_le
    (υmin i) (hy i) (u i) x]

private lemma mul_le_two_mul_ceil_half (ρ p : ℕ) : ρ * p ≤ 2 * ((ρ * p + 1) / 2) := by omega

private theorem isChanceConstrainedFeasible_of_riskIntegral_le_ae {X Ξ : Type*}
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ] {n : ℕ} {Xset : Set X}
    {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} (hx : x ∈ Xset)
    {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    (hy_meas : ∀ i : Fin n, MeasurableSet {ξ : Ξ | u i < y i x ξ})
    (hy_lb : ∀ i : Fin n, ∀ᵐ ξ ∂μ, -1 ≤ y i x ξ - u i)
    (hy_int : ∀ i : Fin n, Integrable (fun ξ ↦ κ (y i x ξ - u i)) μ)
    (hrisk : ∀ i : Fin n, riskIntegral μ κ (fun x' ξ ↦ y i x' ξ - u i) x ≤ ε i) :
    IsChanceConstrainedFeasible μ Xset y u ε x := by
  refine ⟨hx, fun i ↦ ?_⟩
  have hev : {ξ : Ξ | 0 < y i x ξ - u i} = {ξ : Ξ | u i < y i x ξ} := by ext ξ; exact sub_pos
  have hbound : μ.real {ξ : Ξ | u i < y i x ξ} ≤ ε i := by
    rw [← hev]
    exact (measureReal_gt_zero_le_riskIntegral_ae hκ (hev ▸ hy_meas i) (hy_lb i) (hy_int i)).trans
      (hrisk i)
  have hcompl : {ξ : Ξ | y i x ξ ≤ u i} = ({ξ : Ξ | u i < y i x ξ})ᶜ := by
    ext ξ; exact (not_lt (a := u i) (b := y i x ξ)).symm
  rw [hcompl, measureReal_compl (hy_meas i), probReal_univ]
  linarith

/-- **PoBO risk-integral soundness**: under `IsPolyKinship ρ κ`, negative lower bounds `υmin i < 0`
holding `μ`-almost surely on `Ξbox`, integrability of the kinship composition, and
`IsPoBORiskFeasible`, the original chance-constrained problem on the surrogate models is feasible at
`x`. -/
theorem isChanceConstrainedFeasible_of_isPoBORiskFeasible {d₁ d₂ n ρ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ Ξbox)
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u υmin : Fin n → ℝ}
    (hυmin_neg : ∀ i : Fin n, υmin i < 0) {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {ε : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hυmin_lb : ∀ i : Fin n, ∀ ξ ∈ Ξbox, υmin i ≤ yieldMetric (y_hat i) (u i) x ξ)
    (hint : ∀ i : Fin n,
      Integrable (fun ξ ↦ κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x ξ)) μ)
    (hpobo : IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x) :
    IsChanceConstrainedFeasible μ Xset (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
  have hy_lb : ∀ i : Fin n, ∀ᵐ ξ ∂μ, -1 ≤ scaledYieldEval (υmin i) (y_hat i) (u i) x ξ - 0 := by
    intro i; filter_upwards [hΞ_ae] with ξ hξ
    simpa only [sub_zero] using neg_one_le_scaledYieldEval_of_le (hυmin_neg i) (hυmin_lb i ξ hξ)
  have hscaled := isChanceConstrainedFeasible_of_riskIntegral_le_ae hpobo.1 hκ.isKinshipFunction
    (fun i ↦ measurableSet_lt measurable_const (measurable_scaledYieldEval_right _ _ _ _))
    hy_lb (fun i ↦ by simpa only [sub_zero] using hint i)
    (fun i ↦ by simpa only [sub_zero] using hpobo.2 i)
  rw [isChanceConstrainedFeasible_iff] at hscaled ⊢
  refine ⟨hscaled.1, fun i ↦ ?_⟩
  simpa only [set_scaledYieldEval_le_zero_eq (y_hat i) (u i) x (hυmin_neg i)] using hscaled.2 i

/-- **End-to-end PoBO soundness via exact cubature**: if `(nodes, weights)` is exact up to degree
`2 * q` with `ρ * p ≤ 2 * q`, `IsPolyKinship ρ κ`, each `y_hat i` has degree `≤ p`, `υmin i < 0`
lower-bounds `y_hat i - u i` on `Ξbox`, and `x` is feasible for `IsPoBOCubatureFeasible`, then
`x` satisfies `IsChanceConstrainedFeasible`. -/
theorem isChanceConstrainedFeasible_of_isPoBOCubatureFeasible {d₁ d₂ n M ρ p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ Ξbox)
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u υmin : Fin n → ℝ} (hυmin_neg : ∀ i : Fin n, υmin i < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ (2 * q) nodes weights) (hdeg : ρ * p ≤ 2 * q)
    {ε : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hυmin_lb : ∀ i : Fin n, ∀ ξ ∈ Ξbox, υmin i ≤ yieldMetric (y_hat i) (u i) x ξ)
    (hcub : IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x) :
    IsChanceConstrainedFeasible μ Xset (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
  have hint : ∀ i : Fin n,
      Integrable (fun ξ ↦ κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x ξ)) μ := fun i ↦ by
    have hpoly_deg : (riskIntegrandPoly κ (υmin i) (y_hat i) (u i) x).totalDegree ≤ 2 * q :=
      (totalDegree_riskIntegrandPoly_le_of_isPolyKinship hκ (υmin i) (hy i) (u i) x).trans hdeg
    simpa only [eval_riskIntegrandPoly] using hquad.integrable hpoly_deg
  have hpobo := (isPoBOCubatureFeasible_iff_isPoBORiskFeasible hy hκ hquad hdeg ε x).mp hcub
  exact isChanceConstrainedFeasible_of_isPoBORiskFeasible hΞ_ae hυmin_neg hκ hυmin_lb hint hpobo

/-- Specialization of `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible` using the cubature
order `q = (ρ * p + 1) / 2` and box minimum `υmin i = yieldMetricMin (y_hat i) (u i) Xset Ξbox`. -/
theorem isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_yieldMetricMin {d₁ d₂ n M ρ p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xset) (hΞ_comp : IsCompact Ξbox) (hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ Ξbox)
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u : Fin n → ℝ} (hυmin_neg : ∀ i : Fin n, yieldMetricMin (y_hat i) (u i) Xset Ξbox < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ (2 * ((ρ * p + 1) / 2)) nodes weights)
    {ε : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hcub : IsPoBOCubatureFeasible Xset y_hat u
      (fun i ↦ yieldMetricMin (y_hat i) (u i) Xset Ξbox) κ nodes weights ε x) :
    IsChanceConstrainedFeasible μ Xset (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x :=
  isChanceConstrainedFeasible_of_isPoBOCubatureFeasible hΞ_ae hy hυmin_neg hκ hquad
    (mul_le_two_mul_ceil_half ρ p)
    (fun i _ hξ ↦ yieldMetricMin_le (y_hat i) (u i) hX_comp hΞ_comp hcub.1 hξ) hcub

/-- End-to-end PoBO cubature soundness specialized to any nondegenerate `truncNormalMixture`. -/
theorem isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal {κIdx : Type*}
    [Fintype κIdx] {d₁ d₂ n M ρ p q : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κIdx) (m : κIdx → EuclideanSpace ℝ (Fin d₂))
    (S : κIdx → Matrix (Fin d₂) (Fin d₂) ℝ) (a b : κIdx → Fin d₂ → ℝ)
    (hpos : ∀ k, 0 < w.weights k → (S k).PosDef ∧ ∀ i, a k i < b k i)
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))}
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u υmin : Fin n → ℝ} (hυmin_neg : ∀ i : Fin n, υmin i < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature (truncNormalMixture w m S a b) (2 * q) nodes weights)
    (hdeg : ρ * p ≤ 2 * q) {ε : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hυmin_lb : ∀ i : Fin n, ∀ ξ ∈ ⋃ k : κIdx, euclideanBox (a k) (b k),
      υmin i ≤ yieldMetric (y_hat i) (u i) x ξ)
    (hcub : IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x) :
    IsChanceConstrainedFeasible (truncNormalMixture w m S a b) Xset
      (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
  have : IsProbabilityMeasure (truncNormalMixture w m S a b) :=
    isProbabilityMeasure_truncNormalMixture w m S a b hpos
  exact isChanceConstrainedFeasible_of_isPoBOCubatureFeasible
    (ae_mem_iUnion_euclideanBox_truncNormalMixture w m S a b)
    hy hυmin_neg hκ hquad hdeg hυmin_lb hcub

/-- Global optimality predicate for the PoBO risk-integral optimization problem
(`eq:CC_poly_kinship`, `implementation.tex` lines 31–40). -/
def IsPoBORiskOptimal {d₁ d₂ n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁)))
    (f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u υmin : Fin n → ℝ) (κ : ℝ[X]) (ε : Fin n → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d₁)) : Prop :=
  IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x_star ∧
    ∀ x, IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x →
      chanceConstrainedObj μ (surrogateEval f_hat) x ≤
        chanceConstrainedObj μ (surrogateEval f_hat) x_star

/-- Definitional formula for `IsPoBORiskOptimal`. -/
theorem isPoBORiskOptimal_def {d₁ d₂ n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁))) (f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u υmin : Fin n → ℝ) (κ : ℝ[X])
    (ε : Fin n → ℝ) (x_star : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBORiskOptimal μ Xset f_hat y_hat u υmin κ ε x_star ↔
      IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x_star ∧
        ∀ x, IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x →
          chanceConstrainedObj μ (surrogateEval f_hat) x ≤
            chanceConstrainedObj μ (surrogateEval f_hat) x_star := Iff.rfl

/-- Characterization of `IsPoBORiskOptimal`. -/
@[simp, grind =]
theorem isPoBORiskOptimal_iff {d₁ d₂ n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ}
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u υmin : Fin n → ℝ} {κ : ℝ[X]}
    {ε : Fin n → ℝ} {x_star : EuclideanSpace ℝ (Fin d₁)} :
    IsPoBORiskOptimal μ Xset f_hat y_hat u υmin κ ε x_star ↔
      IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x_star ∧
        ∀ x, IsPoBORiskFeasible μ Xset y_hat u υmin κ ε x →
          chanceConstrainedObj μ (surrogateEval f_hat) x ≤
            chanceConstrainedObj μ (surrogateEval f_hat) x_star := Iff.rfl

/-- Global optimality predicate for the deterministic cubature-discretized PoBO polynomial
optimization problem (`eq:CC_int_poly_kinship` and Algorithm 1, `implementation.tex`
lines 122–154). -/
def IsPoBOCubatureOptimal {d₁ d₂ n M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁)))
    (f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u υmin : Fin n → ℝ) (κ : ℝ[X])
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ)
    (ε : Fin n → ℝ) (x_star : EuclideanSpace ℝ (Fin d₁)) : Prop :=
  IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x_star ∧
    ∀ x, IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x →
      chanceConstrainedObj μ (surrogateEval f_hat) x ≤
        chanceConstrainedObj μ (surrogateEval f_hat) x_star

/-- Definitional formula for `IsPoBOCubatureOptimal`. -/
theorem isPoBOCubatureOptimal_def {d₁ d₂ n M : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Xset : Set (EuclideanSpace ℝ (Fin d₁))) (f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u υmin : Fin n → ℝ) (κ : ℝ[X])
    (nodes : Fin M → EuclideanSpace ℝ (Fin d₂)) (weights : Fin M → ℝ) (ε : Fin n → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBOCubatureOptimal μ Xset f_hat y_hat u υmin κ nodes weights ε x_star ↔
      IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x_star ∧
        ∀ x, IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x →
          chanceConstrainedObj μ (surrogateEval f_hat) x ≤
            chanceConstrainedObj μ (surrogateEval f_hat) x_star := Iff.rfl

/-- Characterization of `IsPoBOCubatureOptimal`. -/
@[simp, grind =]
theorem isPoBOCubatureOptimal_iff {d₁ d₂ n M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ}
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u υmin : Fin n → ℝ} {κ : ℝ[X]}
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ} {ε : Fin n → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d₁)} :
    IsPoBOCubatureOptimal μ Xset f_hat y_hat u υmin κ nodes weights ε x_star ↔
      IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x_star ∧
        ∀ x, IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x →
          chanceConstrainedObj μ (surrogateEval f_hat) x ≤
            chanceConstrainedObj μ (surrogateEval f_hat) x_star := Iff.rfl

/-- **Global optimality equivalence**: under an exact polynomial cubature rule of degree
`qdeg ≥ ρ * p`, `IsPoBOCubatureOptimal` (`eq:CC_int_poly_kinship`) and `IsPoBORiskOptimal`
(`eq:CC_poly_kinship`) have identical global maximizers. -/
theorem isPoBOCubatureOptimal_iff_isPoBORiskOptimal {d₁ d₂ n M ρ p qdeg : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))}
    (f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u υmin : Fin n → ℝ} {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ qdeg nodes weights) (hdeg : ρ * p ≤ qdeg)
    (ε : Fin n → ℝ) (x_star : EuclideanSpace ℝ (Fin d₁)) :
    IsPoBOCubatureOptimal μ Xset f_hat y_hat u υmin κ nodes weights ε x_star ↔
      IsPoBORiskOptimal μ Xset f_hat y_hat u υmin κ ε x_star := by
  simp only [isPoBOCubatureOptimal_iff, isPoBORiskOptimal_iff]
  have hiff := isPoBOCubatureFeasible_iff_isPoBORiskFeasible (Xset := Xset) hy (u := u)
    (υmin := υmin) hκ hquad hdeg ε
  exact ⟨fun ⟨hf, hmax⟩ ↦ ⟨(hiff x_star).mp hf, fun x hx ↦ hmax x ((hiff x).mpr hx)⟩,
    fun ⟨hf, hmax⟩ ↦ ⟨(hiff x_star).mpr hf, fun x hx ↦ hmax x ((hiff x).mp hx)⟩⟩

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {M : ℕ}
    (g : Fin M → α → ℝ) (hg : ∀ l : Fin M, Continuous (g l)) :
    Continuous (fun x ↦ ∑ l : Fin M, g l x) := by
  suffices ∀ s : Finset (Fin M), Continuous (fun x ↦ ∑ l ∈ s, g l x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert l s hl ih =>
    have heq : (fun x ↦ ∑ j ∈ insert l s, g j x) = fun x ↦ g l x + ∑ j ∈ s, g j x := by
      ext x; rw [Finset.sum_insert hl]
    rw [heq]
    exact (hg l).add ih

/-- **Global optimum attainment and soundness for PoBO (Algorithm 1, `alg:flow`, Step 6)**: on a
compact design domain `Xset`, whenever `(nodes, weights)` is exact up to `2 * q` with
`ρ * p ≤ 2 * q`, `f_hat.totalDegree ≤ 2 * q`, and the cubature-discretized problem
`eq:CC_int_poly_kinship` admits at least one feasible design `x₀`, there exists a globally optimal
design `x_star` satisfying `IsPoBOCubatureOptimal`, `IsPoBORiskOptimal`, and
`IsChanceConstrainedFeasible`. -/
theorem exists_isPoBOCubatureOptimal {d₁ d₂ n M ρ p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    {Xset : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xset) (hΞ_comp : IsCompact Ξbox) (hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ Ξbox)
    {f_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hf_deg : f_hat.totalDegree ≤ 2 * q)
    {y_hat : Fin n → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : ∀ i : Fin n, (y_hat i).totalDegree ≤ p)
    {u : Fin n → ℝ} (hυmin_neg : ∀ i : Fin n, yieldMetricMin (y_hat i) (u i) Xset Ξbox < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship ρ κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin d₂)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature μ (2 * q) nodes weights) (hdeg : ρ * p ≤ 2 * q)
    {ε : Fin n → ℝ}
    (hne : ∃ x₀, IsPoBOCubatureFeasible Xset y_hat u
      (fun i ↦ yieldMetricMin (y_hat i) (u i) Xset Ξbox) κ nodes weights ε x₀) :
    ∃ x_star : EuclideanSpace ℝ (Fin d₁),
      IsPoBOCubatureOptimal μ Xset f_hat y_hat u
        (fun i ↦ yieldMetricMin (y_hat i) (u i) Xset Ξbox) κ nodes weights ε x_star ∧
      IsPoBORiskOptimal μ Xset f_hat y_hat u
        (fun i ↦ yieldMetricMin (y_hat i) (u i) Xset Ξbox) κ ε x_star ∧
      IsChanceConstrainedFeasible μ Xset
        (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x_star := by
  let υmin : Fin n → ℝ := fun i ↦ yieldMetricMin (y_hat i) (u i) Xset Ξbox
  let Fset : Set (EuclideanSpace ℝ (Fin d₁)) :=
    {x | IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x}
  have hF_eq : Fset = Xset ∩ ⋂ i : Fin n,
      {x | ∑ l : Fin M, weights l *
        κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤ ε i} := by
    ext x
    simp [Fset, IsPoBOCubatureFeasible, Set.mem_iInter]
  have hclosed : IsClosed (⋂ i : Fin n,
      {x : EuclideanSpace ℝ (Fin d₁) | ∑ l : Fin M, weights l *
        κ.eval (scaledYieldEval (υmin i) (y_hat i) (u i) x (nodes l)) ≤ ε i}) := by
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    refine continuous_sum_fin _ fun l ↦ continuous_const.mul (κ.continuous.comp ?_)
    exact continuous_const.mul ((continuous_surrogateEval_left (y_hat i) (nodes l)).sub
      continuous_const)
  have hF_comp : IsCompact Fset := by
    rw [hF_eq]
    exact hX_comp.inter_right hclosed
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin d₁),
      chanceConstrainedObj μ (surrogateEval f_hat) x =
        ∑ l : Fin M, weights l * surrogateEval f_hat x (nodes l) := fun x ↦ by
    have hdeg_x : (restrictXi x f_hat).totalDegree ≤ 2 * q :=
      (totalDegree_restrictXi_le x f_hat).trans hf_deg
    have hex := (hquad.sum_eq_integral hdeg_x).symm
    simpa only [eval_restrictXi, chanceConstrainedObj_def] using hex
  have hobj_cont : Continuous (chanceConstrainedObj μ (surrogateEval f_hat)) := by
    rw [funext hobj_eq]
    exact continuous_sum_fin _ fun l ↦
      continuous_const.mul (continuous_surrogateEval_left f_hat (nodes l))
  obtain ⟨x_star, hx_mem, hx_max⟩ := hF_comp.exists_isMaxOn hne hobj_cont.continuousOn
  have hcub_opt : IsPoBOCubatureOptimal μ Xset f_hat y_hat u υmin κ nodes weights ε x_star :=
    ⟨hx_mem, fun x hx ↦ hx_max hx⟩
  have hrisk_opt : IsPoBORiskOptimal μ Xset f_hat y_hat u υmin κ ε x_star :=
    (isPoBOCubatureOptimal_iff_isPoBORiskOptimal f_hat hy hκ hquad hdeg ε x_star).mp hcub_opt
  have hcc : IsChanceConstrainedFeasible μ Xset
      (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x_star :=
    isChanceConstrainedFeasible_of_isPoBOCubatureFeasible hΞ_ae hy hυmin_neg hκ hquad hdeg
      (fun i _ hξ ↦ yieldMetricMin_le (y_hat i) (u i) hX_comp hΞ_comp hx_mem.1 hξ) hx_mem
  exact ⟨x_star, hcub_opt, hrisk_opt, hcc⟩

end PoBOReformulation

/-! ### Non-vacuity and cubature-degree sharpness witnesses -/

section Witnesses

private lemma synBox_fst_mem_Icc {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k)) :
    -(2 / 5 : ℝ) ≤ ξ 0 ∧ ξ 0 ≤ 2 / 5 := by
  rw [Set.mem_iUnion] at hξ
  rcases hξ with ⟨k, hk⟩
  have h0 := hk 0
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, synLowers_zero, synLower₁_zero, synUppers_zero,
      synUpper₁_zero, Set.mem_Icc] at h0
    exact ⟨by linarith, h0.2⟩
  · simp only [Fin.mk_one, Fin.isValue, synLowers_one, synLower₂_zero, synUppers_one,
      synUpper₂_zero, Set.mem_Icc] at h0
    exact ⟨h0.1, by linarith⟩

/-- **Positive non-vacuity witness on `synDesignBox` and `synUncertaintyMeasure`**: using the
correlated 2D truncated Gaussian mixture `synUncertaintyMeasure`, the linear surrogate
`X_0 + X_2` on `synDesignBox = [-1, 1]^2` admits a positive exact cubature rule of degree `2`
and a feasible design `x = (-1, 0)` satisfying `IsPoBOCubatureFeasible`, `IsPoBORiskFeasible`, and
`IsChanceConstrainedFeasible`. -/
theorem exists_nonvacuous_pobo_synUncertaintyMeasure :
    ∃ (y_hat : Fin 1 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) (u υmin ε : Fin 1 → ℝ) (κ : ℝ[X])
      (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin 2)) (weights : Fin M → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      IsPolyKinship 1 κ ∧ (∀ i, (y_hat i).totalDegree ≤ 1) ∧ (∀ i, υmin i < 0) ∧
      (∀ i, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k),
        υmin i ≤ yieldMetric (y_hat i) (u i) x ξ) ∧
      IsPolyExactCubature synUncertaintyMeasure 2 nodes weights ∧
      IsPoBOCubatureFeasible synDesignBox y_hat u υmin κ nodes weights ε x ∧
      IsPoBORiskFeasible synUncertaintyMeasure synDesignBox y_hat u υmin κ ε x ∧
      IsChanceConstrainedFeasible synUncertaintyMeasure synDesignBox
        (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
  have : IsProbabilityMeasure synUncertaintyMeasure := isProbabilityMeasure_synUncertaintyMeasure
  let y_hat : Fin 1 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    fun _ ↦ MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)
  let u : Fin 1 → ℝ := fun _ ↦ 0
  let υmin : Fin 1 → ℝ := fun _ ↦ -2
  let ε : Fin 1 → ℝ := fun _ ↦ 1
  let κ : ℝ[X] := Polynomial.X + 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hx_mem : x ∈ synDesignBox := by
    intro i; fin_cases i
    · simp [x]
    · simp [x]
  have hdeg_y : ∀ i : Fin 1, (y_hat i).totalDegree ≤ 1 := fun _ ↦
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have hκ : IsPolyKinship 1 κ := isPolyKinship_X_add_one le_rfl
  obtain ⟨M, nodes, weights, _, _, _, _, _, hquad⟩ :=
    exists_pos_isPolyExactCubature_truncNormalMixture halfTwoSimplex synMeans synCovs
      synLowers synUppers (fun k _ ↦ ⟨posDef_synCov, synLower_lt_synUpper k⟩) 2
  have hlb : ∀ i : Fin 1, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k),
      υmin i ≤ yieldMetric (y_hat i) (u i) x ξ := fun i ξ hξ ↦ by
    have hξ0 := (synBox_fst_mem_Icc hξ).1
    have hx0 : x 0 = -1 := rfl
    simp only [υmin, yieldMetric_def, y_hat, u, surrogateEval_add, surrogateEval_X_inl,
      surrogateEval_X_inr, hx0, sub_zero]
    linarith
  have hle0 : ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (synLowers k) (synUppers k),
      scaledYieldEval (υmin 0) (y_hat 0) (u 0) x ξ ≤ 0 := fun ξ hξ ↦ by
    rw [scaledYieldEval_le_zero_iff (by norm_num : υmin 0 < 0)]
    have hξ0 := (synBox_fst_mem_Icc hξ).2
    have hx0 : x 0 = -1 := rfl
    simp only [y_hat, u, surrogateEval_add, surrogateEval_X_inl, surrogateEval_X_inr, hx0]
    linarith
  have hr_le : riskIntegral synUncertaintyMeasure (fun z ↦ κ.eval z)
      (fun x' ξ ↦ scaledYieldEval (υmin 0) (y_hat 0) (u 0) x' ξ) x ≤ 1 := by
    rw [riskIntegral_def]
    have hae : ∀ᵐ ξ ∂synUncertaintyMeasure,
        κ.eval (scaledYieldEval (υmin 0) (y_hat 0) (u 0) x ξ) ≤ 1 := by
      filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex synMeans
        synCovs synLowers synUppers] with ξ hξ
      exact hκ.isKinshipFunction.le_one_of_le_zero
        (neg_one_le_scaledYieldEval_of_le (by norm_num : υmin 0 < 0) (hlb 0 ξ hξ)) (hle0 ξ hξ)
    have hint_k : Integrable
        (fun ξ ↦ κ.eval (scaledYieldEval (υmin 0) (y_hat 0) (u 0) x ξ)) synUncertaintyMeasure := by
      have hpoly := (totalDegree_riskIntegrandPoly_le_of_isPolyKinship hκ (υmin 0) (hdeg_y 0)
        (u 0) x).trans (by norm_num : 1 * 1 ≤ 2)
      simpa only [eval_riskIntegrandPoly, ← synUncertaintyMeasure_def] using hquad.integrable hpoly
    calc ∫ ξ, κ.eval (scaledYieldEval (υmin 0) (y_hat 0) (u 0) x ξ) ∂synUncertaintyMeasure
        ≤ ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂synUncertaintyMeasure :=
          integral_mono_ae hint_k (integrable_const _) hae
      _ = 1 := by simp
  have hrisk : IsPoBORiskFeasible synUncertaintyMeasure synDesignBox y_hat u υmin κ ε x :=
    ⟨hx_mem, fun _ ↦ hr_le⟩
  have hcub : IsPoBOCubatureFeasible synDesignBox y_hat u υmin κ nodes weights ε x :=
    (isPoBOCubatureFeasible_iff_isPoBORiskFeasible hdeg_y hκ hquad (by norm_num : 1 * 1 ≤ 2)
      ε x).mpr hrisk
  have hcc : IsChanceConstrainedFeasible synUncertaintyMeasure synDesignBox
      (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x :=
    isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal halfTwoSimplex
      synMeans synCovs synLowers synUppers (fun k _ ↦ ⟨posDef_synCov, synLower_lt_synUpper k⟩)
      hdeg_y (fun _ ↦ by norm_num) hκ hquad (q := 1) (by norm_num) hlb hcub
  exact ⟨y_hat, u, υmin, ε, κ, M, nodes, weights, x, hκ, hdeg_y, fun _ ↦ by norm_num, hlb, hquad,
    hcub, hrisk, hcc⟩

/-- **Sharpness witness for cubature exactness order**: on `EuclideanSpace ℝ (Fin 1)` equipped
with the pushforward of the continuous uniform law on `[0, 1]`, the 1-node midpoint rule at `1/2`
is exact up to polynomial degree `1`, yet for `ρ = 1, p = 2` (`ρ * p = 2 > 1`) the degree-`2`
surrogate `(ξ₀ - 1/2)^2` satisfies `IsPoBOCubatureFeasible` at `ε = 1/4` while failing
`IsChanceConstrainedFeasible`. -/
theorem exists_isPoBOCubatureFeasible_not_chanceConstrained_of_low_order :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (Xset : Set (EuclideanSpace ℝ (Fin 1)))
      (Ξbox : Set (EuclideanSpace ℝ (Fin 1)))
      (y_hat : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (u υmin ε : Fin 1 → ℝ)
      (κ : ℝ[X]) (nodes : Fin 1 → EuclideanSpace ℝ (Fin 1)) (weights : Fin 1 → ℝ)
      (x : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ (∀ᵐ ξ ∂μ, ξ ∈ Ξbox) ∧ IsPolyKinship 1 κ ∧
      (∀ i, (y_hat i).totalDegree ≤ 2) ∧ (∀ i, υmin i < 0) ∧
      (∀ i, ∀ ξ ∈ Ξbox, υmin i ≤ yieldMetric (y_hat i) (u i) x ξ) ∧
      IsPolyExactCubature μ 1 nodes weights ∧
      IsPoBOCubatureFeasible Xset y_hat u υmin κ nodes weights ε x ∧
      ¬ IsChanceConstrainedFeasible μ Xset
        (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hemb_meas : Measurable emb := ((PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).measurable
  let μ0 : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ0 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.map emb μ0
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hemb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ uniformBox (d := 1) 0 1 := by
    rw [ae_iff]; change μ (uniformBox (d := 1) 0 1)ᶜ = 0
    rw [Measure.map_apply hemb_meas (measurableSet_uniformBox 0 1).compl]
    have hae : ∀ᵐ t ∂μ0, emb t ∈ uniformBox (d := 1) 0 1 := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht _
      exact ⟨ht.1.le, ht.2⟩
    exact measure_mono_null (fun _ ht ↦ ht) (ae_iff.mp hae)
  let nodes : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ emb (1 / 2)
  let weights : Fin 1 → ℝ := fun _ ↦ 1
  have hquad : IsPolyExactCubature μ 1 nodes weights := by
    refine ⟨fun _ ↦ by norm_num, fun g hg ↦ ?_⟩
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ MvPolynomial.eval (⇑ξ) g) μ :=
      integrable_eval_euclideanSpace_of_ae_mem_compact (isCompact_uniformBox 0 1) hΞ_ae g
    have hsum_eval : ∀ t : ℝ, MvPolynomial.eval (fun _ : Fin 1 ↦ t) g =
        ∑ s ∈ g.support, g.coeff s * t ^ (s 0) := fun t ↦ by
      conv_lhs => rw [g.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]
    have hs_le : ∀ s ∈ g.support, s 0 ≤ 1 := fun s hs ↦ by
      have h1 := MvPolynomial.le_totalDegree hs
      have h2 : s.sum (fun _ e ↦ e) = s 0 := by simp [Finsupp.sum_fintype]
      omega
    have hs_int : ∀ s ∈ g.support, Integrable (fun t : ℝ ↦ g.coeff s * t ^ (s 0)) μ0 := by
      intro s hs
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hs_le s hs) with hs0 | hs1
      · simp [hs0]
      · simp only [hs1, pow_one]
        exact (TauCeti.Probability.integrable_uniformMeasure
          (continuous_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).const_mul _
    refine ⟨hint, ?_⟩
    rw [integral_map hemb_meas.aemeasurable hint.aestronglyMeasurable]
    change _ = ∫ t : ℝ, MvPolynomial.eval (fun _ : Fin 1 ↦ t) g ∂μ0
    rw [show (fun t : ℝ ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t) g) =
        fun t ↦ ∑ s ∈ g.support, g.coeff s * t ^ (s 0) from funext hsum_eval,
      integral_finsetSum g.support hs_int]
    simp only [Fin.sum_univ_one, weights, nodes, one_mul]
    rw [show MvPolynomial.eval (⇑(emb (1 / 2))) g =
        ∑ s ∈ g.support, g.coeff s * (1 / 2 : ℝ) ^ (s 0)
      from by simpa [emb] using hsum_eval (1 / 2)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [integral_const_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hs_le s hs) with hs0 | hs1
    · simp [hs0]
    · simp only [hs1, pow_one]
      rw [show ∫ t : ℝ, t ∂μ0 = 1 / 2 from by
        simpa [μ0] using TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
  let y_hat : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    fun _ ↦ (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (1 / 2)) ^ 2
  let u : Fin 1 → ℝ := fun _ ↦ 1 / 16
  let υmin : Fin 1 → ℝ := fun _ ↦ -(1 / 16)
  let ε : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let κ : ℝ[X] := Polynomial.X + 1
  let x : EuclideanSpace ℝ (Fin 1) := emb 0
  have hy_deg : ∀ i : Fin 1, (y_hat i).totalDegree ≤ 2 := fun _ ↦ by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hsub : (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (1 / 2 : ℝ) :
        MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    omega
  have hlb : ∀ i : Fin 1, ∀ ξ ∈ uniformBox (d := 1) 0 1,
      υmin i ≤ yieldMetric (y_hat i) (u i) x ξ := fun _ ξ _ ↦ by
    simp only [υmin, yieldMetric_def, y_hat, u, surrogateEval_pow, surrogateEval_sub,
      surrogateEval_X_inr, surrogateEval_C]
    nlinarith [sq_nonneg (ξ 0 - 1 / 2)]
  have hcub :
      IsPoBOCubatureFeasible (uniformBox (d := 1) 0 1) y_hat u υmin κ nodes weights ε x := by
    refine ⟨fun i ↦ by fin_cases i; simp [x, emb], fun _ ↦ ?_⟩
    simp only [Fin.sum_univ_one, weights, nodes, one_mul, scaledYieldEval_def, y_hat, u, υmin,
      surrogateEval_pow, surrogateEval_sub, surrogateEval_X_inr, surrogateEval_C, emb, κ,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hncc : ¬ IsChanceConstrainedFeasible μ (uniformBox (d := 1) 0 1)
      (fun i x' ξ ↦ surrogateEval (y_hat i) x' ξ) u ε x := by
    intro hcc
    have h0 := hcc.2 0
    have hpre : emb ⁻¹' {ξ : EuclideanSpace ℝ (Fin 1) | surrogateEval (y_hat 0) x ξ ≤ u 0} =
        Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, y_hat, u, surrogateEval_pow,
        surrogateEval_sub, surrogateEval_X_inr, surrogateEval_C, emb, Set.mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
      have hab := abs_le_of_sq_le_sq' (by linarith : (t - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2)
        (by norm_num)
      exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
    have hreal : μ.real {ξ : EuclideanSpace ℝ (Fin 1) | surrogateEval (y_hat 0) x ξ ≤ u 0} =
        1 / 2 := by
      rw [measureReal_def]; dsimp only [μ, μ0]
      rw [Measure.map_apply hemb_meas
        (measurableSet_le (measurable_surrogateEval_right (y_hat 0) x)
          measurable_const), hpre, TauCeti.Probability.uniformMeasure_apply,
        show Set.Icc (1 / 4 : ℝ) (3 / 4) ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc (1 / 4 : ℝ) (3 / 4) from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨by linarith [h.1], by linarith [h.2]⟩⟩⟩,
        Real.volume_Icc]
      norm_num
    rw [hreal] at h0; norm_num [ε] at h0
  exact ⟨μ, uniformBox (d := 1) 0 1, uniformBox (d := 1) 0 1, y_hat, u, υmin, ε, κ, nodes,
    weights, x, ‹_›, hΞ_ae, isPolyKinship_X_add_one le_rfl, hy_deg, fun _ ↦ by norm_num, hlb,
    hquad, hcub, hncc⟩

end Witnesses

end Papers.arxiv_2107_12593
