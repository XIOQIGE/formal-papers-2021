module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Dilation of
   stochastic matrices by coarse graining", arXiv:2106.03513 (v1),
   https://arxiv.org/abs/2106.03513. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2106_03513.Defs

import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Quantum Operations, Stochastic Matrices as Operations, and Environmental/Standard Dilations

Formalization of quantum operations (Kraus operator-sum maps, Lüders operations, dual operations,
and effects), the correspondence between quantum operations and left-stochastic matrices via
rank-one basis projections, unitary Stinespring-type dilations via partial trace, and
environmental, standard, unistochastic, and direct standard dilations of stochastic matrices.

## Main declarations

- `Papers.arxiv_2106_03513.krausMap`,
  `Papers.arxiv_2106_03513.krausMap_isPositive`,
  `Papers.arxiv_2106_03513.krausMap_comp`,
  `Papers.arxiv_2106_03513.IsQuantumOperation`,
  `Papers.arxiv_2106_03513.IsTracePreservingKraus`,
  `Papers.arxiv_2106_03513.trace_krausMap_eq`,
  `Papers.arxiv_2106_03513.isTracePreservingKraus_iff_trace_eq_one`,
  `Papers.arxiv_2106_03513.IsTracePreservingKraus.isQuantumOperation`: Kraus operator-sum maps,
  positivity preservation, concatenation, trace-non-increasing quantum operations, and
  trace-preserving Kraus families.
- `Papers.arxiv_2106_03513.ludersMap`,
  `Papers.arxiv_2106_03513.isTracePreservingKraus_luders`,
  `Papers.arxiv_2106_03513.dualKrausMap`,
  `Papers.arxiv_2106_03513.trace_mul_krausMap_eq`,
  `Papers.arxiv_2106_03513.krausEffects`,
  `Papers.arxiv_2106_03513.krausEffects_isPositive`,
  `Papers.arxiv_2106_03513.sum_krausEffects_eq_one`: total Lüders operations, Heisenberg-picture
  dual operations, statistical trace duality, and POVM effects.
- `Papers.arxiv_2106_03513.basisProj`,
  `Papers.arxiv_2106_03513.basisProj_mul_apply_mul_basisProj`,
  `Papers.arxiv_2106_03513.sum_re_inner_eq_one_of_isDensityOperator`,
  `Papers.arxiv_2106_03513.krausStochasticMatrix`,
  `Papers.arxiv_2106_03513.luders_comp_krausMap_eq`,
  `Papers.arxiv_2106_03513.isLeftStochastic_krausStochasticMatrix`: rank-one basis projectors,
  sandwiching Kraus operations by Lüders operations, and induced left-stochastic transition
  matrices.
- `Papers.arxiv_2106_03513.paperCandidateKrausOp`,
  `Papers.arxiv_2106_03513.paperCandidateKrausOp_apply_basis`,
  `Papers.arxiv_2106_03513.krausStochasticMatrix_paperCandidateKrausOp`,
  `Papers.arxiv_2106_03513.counterexample_eq_T2B`,
  `Papers.arxiv_2106_03513.cyclicShiftKrausOp`,
  `Papers.arxiv_2106_03513.cyclicShiftKrausOp_apply_basis`,
  `Papers.arxiv_2106_03513.isTracePreservingKraus_cyclicShiftKrausOp`,
  `Papers.arxiv_2106_03513.krausStochasticMatrix_cyclicShiftKrausOp`: analysis and explicit
  `2 × 2` counterexample showing that the candidate operators `\widetilde{A}_i |n⟩ = √(T_{in}) |i⟩`
  fail to be trace-preserving or trace-non-increasing quantum operations despite reproducing `T`,
  together with the repaired trace-preserving cyclic-shift Kraus family `\widetilde{A}_k`.
- `Papers.arxiv_2106_03513.partialTraceSnd`,
  `Papers.arxiv_2106_03513.partialTraceSnd_apply_inner`,
  `Papers.arxiv_2106_03513.partialTraceSnd_tmul_rankOne`,
  `Papers.arxiv_2106_03513.exists_unitary_dilation_of_kraus`: partial trace over the environment
  and unitary dilation of trace-preserving Kraus operations.
- `Papers.arxiv_2106_03513.firstMarginalVec`,
  `Papers.arxiv_2106_03513.productVec`,
  `Papers.arxiv_2106_03513.IsEnvDilation`,
  `Papers.arxiv_2106_03513.isEnvDilation_iff_forall`,
  `Papers.arxiv_2106_03513.IsStandardDilation`,
  `Papers.arxiv_2106_03513.isEnvDilation_of_isStandardDilation`,
  `Papers.arxiv_2106_03513.IsUnistochastic`,
  `Papers.arxiv_2106_03513.isBiStochastic_of_isUnistochastic`,
  `Papers.arxiv_2106_03513.exists_standardDilation_unistochastic`,
  `Papers.arxiv_2106_03513.directStandardDilation`,
  `Papers.arxiv_2106_03513.isStandardDilation_directStandardDilation`: environmental and standard
  dilations of stochastic matrices, existence of unistochastic standard dilations for every
  left-stochastic matrix, and explicit noisy direct standard dilations.

## Source correspondence

In `DSM_6.tex` (`arXiv:2106.03513v1`, Section `\label{sec:DO}`):
- Subsection `\label{sec:DOGD}`, Eqs. `\ref{OI2}`–`\ref{eff1}`: `krausMap`, `IsQuantumOperation`,
  `IsTracePreservingKraus`, `trace_krausMap_eq`, `isTracePreservingKraus_iff_trace_eq_one`,
  `IsTracePreservingKraus.isQuantumOperation`, `ludersMap`, `isTracePreservingKraus_luders`,
  `dualKrausMap`, `trace_mul_krausMap_eq`, `krausEffects`, `krausEffects_isPositive`,
  `sum_krausEffects_eq_one`.
- Subsection `\label{sec:SMO}`, Eqs. `\ref{KrausB}`–`\ref{T2B3}`: `basisProj`,
  `basisProj_mul_apply_mul_basisProj`, `sum_re_inner_eq_one_of_isDensityOperator`,
  `krausStochasticMatrix`, `luders_comp_krausMap_eq`, `isLeftStochastic_krausStochasticMatrix`,
  `paperCandidateKrausOp`, `paperCandidateKrausOp_apply_basis`,
  `krausStochasticMatrix_paperCandidateKrausOp`, `counterexample_eq_T2B`, `cyclicShiftKrausOp`,
  `cyclicShiftKrausOp_apply_basis`, `isTracePreservingKraus_cyclicShiftKrausOp`,
  `krausStochasticMatrix_cyclicShiftKrausOp`.
- Subsection `\label{sec:DO1}`, Definition `\label{D3}`, Definition `\label{D0}`,
  Theorem `\label{TSD}`, Eqs. `\ref{rhoprime}`–`\ref{Rstoch3}`: `partialTraceSnd`,
  `partialTraceSnd_apply_inner`, `partialTraceSnd_tmul_rankOne`,
  `exists_unitary_dilation_of_kraus`, `firstMarginalVec`, `productVec`, `IsEnvDilation`,
  `isEnvDilation_iff_forall`, `IsStandardDilation`, `isEnvDilation_of_isStandardDilation`,
  `IsUnistochastic`, `isBiStochastic_of_isUnistochastic`, `exists_standardDilation_unistochastic`,
  `directStandardDilation`, `isStandardDilation_directStandardDilation`.

## Formalization Notes

- Eq. `\ref{T2B}` (`DSM_6.tex`, lines 600–614) defines `\widetilde{A}_i |n⟩ := √(T_{in}) |i⟩` and
  claims `\widetilde{B} = L \widetilde{A} L` is a quantum operation realizing any left-stochastic
  matrix `T`. While `\sum_i |\langle m | \widetilde{A}_i | n \rangle|^2 = T_{mn}` holds
  algebraically (`krausStochasticMatrix_paperCandidateKrausOp`), `\widetilde{A}` fails both trace
  preservation (`\sum_i \widetilde{A}_i^* \widetilde{A}_i = 1`) and the quantum-operation trace
  bound `\mathrm{Tr}(\widetilde{A}(\rho)) \le 1` in general (`counterexample_eq_T2B`). Replacing
  `\widetilde{A}` with `cyclicShiftKrausOp` (`\widetilde{A}_k |n⟩ := √(T_{n+k,n}) |n+k⟩`) yields
  a trace-preserving Kraus family realizing `T`.
-/

@[expose] public section

open Convexity Finset Matrix
open scoped BigOperators ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2106_03513

/-! ### 1. Quantum operations, Lüders operation, dual operation, and effects -/

section QuantumOperations

variable {I ι J H : Type*}

/-- Operator-sum (Kraus) map `A(ρ) = ∑ i, A i * ρ * (A i)†` on endomorphisms of a
finite-dimensional complex inner product space `H`. -/
noncomputable def krausMap [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ∑ i, A i * ρ * LinearMap.adjoint (A i)

/-- Unfolding identity for `krausMap`. -/
lemma krausMap_def [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    krausMap A ρ = ∑ i, A i * ρ * LinearMap.adjoint (A i) :=
  rfl

/-- Pointwise vector application of `krausMap`. -/
@[simp, grind =]
lemma krausMap_apply [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) (x : H) :
    krausMap A ρ x = ∑ i, A i (ρ (LinearMap.adjoint (A i) x)) := by
  simp only [krausMap_def, LinearMap.sum_apply, mul_apply_eq_comp]

/-- Additivity of `krausMap A` in the operator argument. -/
lemma krausMap_add [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (ρ₁ ρ₂ : H →ₗ[ℂ] H) :
    krausMap A (ρ₁ + ρ₂) = krausMap A ρ₁ + krausMap A ρ₂ := by
  ext x
  simp [Finset.sum_add_distrib]

/-- Complex-scalar homogeneity of `krausMap A`. -/
lemma krausMap_smul [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (c : ℂ) (ρ : H →ₗ[ℂ] H) :
    krausMap A (c • ρ) = c • krausMap A ρ := by
  ext x
  simp [Finset.smul_sum]

/-- Evaluation of `krausMap A` at `0`. -/
@[simp]
lemma krausMap_zero [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) :
    krausMap A 0 = 0 := by
  ext x
  simp

/-- A Kraus map preserves positivity of linear operators. -/
theorem krausMap_isPositive [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) :
    (krausMap A ρ).IsPositive := by
  rw [krausMap_def]
  exact LinearMap.isPositive_sum Finset.univ fun i _ ↦ hρ.conj_adjoint (A i)

/-- Concatenation of two Kraus maps is a Kraus map indexed by `J × I`. -/
theorem krausMap_comp [Fintype I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (B : J → (H →ₗ[ℂ] H)) (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    krausMap B (krausMap A ρ) = krausMap (fun p : J × I ↦ B p.1 * A p.2) ρ := by
  ext x
  simp only [krausMap_apply, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.star_eq_adjoint (B j * A i), star_mul, LinearMap.star_eq_adjoint,
    LinearMap.star_eq_adjoint, mul_apply_eq_comp, mul_apply_eq_comp]

/-- A Kraus family `A` defines a quantum operation if `(Tr (krausMap A ρ)).re ≤ 1` for every
density operator `ρ`. -/
def IsQuantumOperation [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) : Prop :=
  ∀ ρ, QuantumInformation.IsDensityOperator ρ →
    (LinearMap.trace ℂ H (krausMap A ρ)).re ≤ 1

/-- Unfolding characterization of `IsQuantumOperation`. -/
@[simp, grind =]
lemma isQuantumOperation_iff [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) :
    IsQuantumOperation A ↔
      ∀ ρ, QuantumInformation.IsDensityOperator ρ →
        (LinearMap.trace ℂ H (krausMap A ρ)).re ≤ 1 :=
  Iff.rfl

/-- A Kraus family `A` is trace-preserving if `∑ i, (A i)† * A i = 1`. -/
def IsTracePreservingKraus [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) : Prop :=
  ∑ i, LinearMap.adjoint (A i) * A i = 1

/-- Unfolding characterization of `IsTracePreservingKraus`. -/
@[simp, grind =]
lemma isTracePreservingKraus_iff [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) :
    IsTracePreservingKraus A ↔ ∑ i, LinearMap.adjoint (A i) * A i = 1 :=
  Iff.rfl

/-- Trace identity `Tr (krausMap A ρ) = Tr ((∑ i, (A i)† * A i) * ρ)`. -/
theorem trace_krausMap_eq [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (krausMap A ρ) =
      LinearMap.trace ℂ H ((∑ i, LinearMap.adjoint (A i) * A i) * ρ) := by
  rw [krausMap_def, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_mul_comm ℂ (A i * ρ) (LinearMap.adjoint (A i)), ← mul_assoc]

/-- A Kraus family `A` is trace-preserving if and only if `krausMap A` preserves unit trace on all
density operators. -/
theorem isTracePreservingKraus_iff_trace_eq_one [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) :
    IsTracePreservingKraus A ↔
      ∀ ρ, QuantumInformation.IsDensityOperator ρ → LinearMap.trace ℂ H (krausMap A ρ) = 1 := by
  refine ⟨fun hA ρ hρ ↦ ?_, fun htr ↦ ?_⟩
  · rw [trace_krausMap_eq, hA, one_mul, hρ.trace_eq_one]
  · rw [isTracePreservingKraus_iff]
    set S : H →ₗ[ℂ] H := ∑ i, LinearMap.adjoint (A i) * A i
    rw [← ext_inner_map S (1 : H →ₗ[ℂ] H)]
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨u, hu_def⟩ : ∃ u : H, u = (‖v‖ : ℂ)⁻¹ • v := ⟨_, rfl⟩
      have hu_norm : ‖u‖ = 1 := by
        rw [hu_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu_dens : QuantumInformation.IsDensityOperator
          (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) :=
        QuantumInformation.isDensityOperator_rankOne hu_norm
      have h1 : LinearMap.trace ℂ H
          (S * (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)) = 1 := by
        rw [← trace_krausMap_eq]
        exact htr _ hu_dens
      rw [QuantumInformation.trace_mul_rankOne_self] at h1
      have hS_symm : S.IsSymmetric :=
        LinearMap.isSymmetric_sum Finset.univ fun i _ ↦
          LinearMap.isSymmetric_adjoint_mul_self (A i)
      have hS_inner : ⟪S u, u⟫_ℂ = 1 := by
        rw [hS_symm u u, h1]
      have h1_inner : ⟪(1 : H →ₗ[ℂ] H) u, u⟫_ℂ = 1 := by
        rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hu_norm]
        simp
      have hv_eq : v = (‖v‖ : ℂ) • u := by
        rw [hu_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul]
      calc ⟪S v, v⟫_ℂ
          = ⟪S ((‖v‖ : ℂ) • u), (‖v‖ : ℂ) • u⟫_ℂ := by conv_lhs => rw [hv_eq]
        _ = (‖v‖ : ℂ) ^ 2 := by
            rw [map_smul, inner_smul_left, inner_smul_right, hS_inner, mul_one,
              Complex.conj_ofReal, sq]
        _ = ⟪(1 : H →ₗ[ℂ] H) ((‖v‖ : ℂ) • u), (‖v‖ : ℂ) • u⟫_ℂ := by
            rw [map_smul, inner_smul_left, inner_smul_right, h1_inner, mul_one,
              Complex.conj_ofReal, sq]
        _ = ⟪(1 : H →ₗ[ℂ] H) v, v⟫_ℂ := by conv_rhs => rw [hv_eq]

/-- Every trace-preserving Kraus family defines a quantum operation. -/
theorem IsTracePreservingKraus.isQuantumOperation [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {A : I → (H →ₗ[ℂ] H)} (hA : IsTracePreservingKraus A) :
    IsQuantumOperation A := fun ρ hρ ↦ by
  rw [(isTracePreservingKraus_iff_trace_eq_one A).1 hA ρ hρ, Complex.one_re]

/-- Concatenation of two trace-preserving Kraus families is trace-preserving. -/
theorem IsTracePreservingKraus.comp [Fintype I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {B : J → (H →ₗ[ℂ] H)} {A : I → (H →ₗ[ℂ] H)}
    (hB : IsTracePreservingKraus B) (hA : IsTracePreservingKraus A) :
    IsTracePreservingKraus (fun p : J × I ↦ B p.1 * A p.2) := by
  rw [isTracePreservingKraus_iff] at hA hB ⊢
  rw [Fintype.sum_prod_type]
  calc ∑ j : J, ∑ i : I, LinearMap.adjoint (B j * A i) * (B j * A i)
      = ∑ i : I, ∑ j : J, LinearMap.adjoint (A i) * (LinearMap.adjoint (B j) * B j) * A i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← LinearMap.star_eq_adjoint, star_mul, LinearMap.star_eq_adjoint,
          LinearMap.star_eq_adjoint]
        simp only [mul_assoc]
    _ = ∑ i : I, LinearMap.adjoint (A i) * (∑ j : J, LinearMap.adjoint (B j) * B j) * A i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = 1 := by simpa [hB] using hA

/-- Total Lüders operation `L(ρ) = ∑ n, P n * ρ * P n` associated with an operator family `P`. -/
def ludersMap [Fintype ι] [AddCommGroup H] [Module ℂ H]
    (P : ι → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ∑ n, P n * ρ * P n

/-- Unfolding identity for `ludersMap`. -/
lemma ludersMap_def [Fintype ι] [AddCommGroup H] [Module ℂ H]
    (P : ι → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    ludersMap P ρ = ∑ n, P n * ρ * P n :=
  rfl

/-- Pointwise vector application of `ludersMap`. -/
@[simp, grind =]
lemma ludersMap_apply [Fintype ι] [AddCommGroup H] [Module ℂ H]
    (P : ι → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) (x : H) :
    ludersMap P ρ x = ∑ n, P n (ρ (P n x)) := by
  simp only [ludersMap_def, LinearMap.sum_apply, mul_apply_eq_comp]

/-- When each `P n` is self-adjoint, `ludersMap P` coincides with `krausMap P`. -/
lemma ludersMap_eq_krausMap [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : ι → (H →ₗ[ℂ] H)} (hP : ∀ n, IsSelfAdjoint (P n)) (ρ : H →ₗ[ℂ] H) :
    ludersMap P ρ = krausMap P ρ := by
  rw [ludersMap_def, krausMap_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← LinearMap.star_eq_adjoint, (hP n).star_eq]

/-- A complete family of orthogonal projections defines a trace-preserving Kraus operation. -/
theorem isTracePreservingKraus_luders [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : ι → (H →ₗ[ℂ] H)} (hP_proj : ∀ n, IsStarProjection (P n))
    (hP_sum : ∑ n, P n = 1) :
    IsTracePreservingKraus P := by
  rw [isTracePreservingKraus_iff]
  calc ∑ n, LinearMap.adjoint (P n) * P n
      = ∑ n, P n * P n :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [← LinearMap.star_eq_adjoint, (hP_proj n).isSelfAdjoint.star_eq]
    _ = ∑ n, P n :=
        Finset.sum_congr rfl fun n _ ↦ (hP_proj n).isIdempotentElem.eq
    _ = 1 := hP_sum

/-- Every finite projective measurement defines a trace-preserving Kraus operation. -/
theorem isTracePreservingKraus_of_isProjectiveMeasurement [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : ι →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P) :
    IsTracePreservingKraus P :=
  isTracePreservingKraus_luders hP.isStarProjection hP.sum_univ_eq_one

/-- Dual (Heisenberg-picture) Kraus map `A*(X) = ∑ i, (A i)† * X * A i`. -/
noncomputable def dualKrausMap [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ∑ i, LinearMap.adjoint (A i) * X * A i

/-- Unfolding identity for `dualKrausMap`. -/
lemma dualKrausMap_def [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    dualKrausMap A X = ∑ i, LinearMap.adjoint (A i) * X * A i :=
  rfl

/-- Pointwise vector application of `dualKrausMap`. -/
@[simp, grind =]
lemma dualKrausMap_apply [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) (x : H) :
    dualKrausMap A X x = ∑ i, LinearMap.adjoint (A i) (X (A i x)) := by
  simp only [dualKrausMap_def, LinearMap.sum_apply, mul_apply_eq_comp]

/-- The dual Kraus map preserves positivity of linear operators. -/
theorem dualKrausMap_isPositive [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) {X : H →ₗ[ℂ] H} (hX : X.IsPositive) :
    (dualKrausMap A X).IsPositive := by
  rw [dualKrausMap_def]
  exact LinearMap.isPositive_sum Finset.univ fun i _ ↦ hX.adjoint_conj (A i)

/-- Statistical duality between `krausMap` and `dualKrausMap`:
`Tr (X * krausMap A ρ) = Tr (dualKrausMap A X * ρ)`. -/
theorem trace_mul_krausMap_eq [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (X ρ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (X * krausMap A ρ) =
      LinearMap.trace ℂ H (dualKrausMap A X * ρ) := by
  rw [krausMap_def, dualKrausMap_def, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc X (A i * ρ) (LinearMap.adjoint (A i)),
    LinearMap.trace_mul_comm ℂ (X * (A i * ρ)) (LinearMap.adjoint (A i)),
    ← mul_assoc, ← mul_assoc]

/-- Effect operator `F i = (A i)† * A i` associated with the `i`-th Kraus operator `A i`. -/
noncomputable def krausEffects
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (i : I) : H →ₗ[ℂ] H :=
  LinearMap.adjoint (A i) * A i

/-- Unfolding identity for `krausEffects`. -/
lemma krausEffects_def
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (i : I) :
    krausEffects A i = LinearMap.adjoint (A i) * A i :=
  rfl

/-- Pointwise vector application of `krausEffects`. -/
@[simp, grind =]
lemma krausEffects_apply
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (i : I) (x : H) :
    krausEffects A i x = LinearMap.adjoint (A i) (A i x) :=
  rfl

/-- Each effect operator `(A i)† * A i` is positive. -/
theorem krausEffects_isPositive
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : I → (H →ₗ[ℂ] H)) (i : I) :
    (krausEffects A i).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self (A i)

/-- For a trace-preserving Kraus family, the effects form a resolution of the identity:
`∑ i, krausEffects A i = 1`. -/
theorem sum_krausEffects_eq_one [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {A : I → (H →ₗ[ℂ] H)} (hA : IsTracePreservingKraus A) :
    ∑ i, krausEffects A i = 1 :=
  hA

end QuantumOperations

/-! ### 2. Stochastic matrices as operations and counterexample to the candidate inverse -/

section StochasticAsOperations

variable {ι I H : Type*}

/-- Rank-one orthogonal projector `|e n⟩⟨e n|` onto the `n`-th vector of an orthonormal basis
`e`. -/
noncomputable def basisProj [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (n : ι) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ (e n) (e n)).toLinearMap

/-- Unfolding identity for `basisProj`. -/
lemma basisProj_def [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (n : ι) :
    basisProj e n = (InnerProductSpace.rankOne ℂ (e n) (e n)).toLinearMap :=
  rfl

/-- Pointwise vector application of `basisProj e n`: `basisProj e n x = ⟪e n, x⟫_ℂ • e n`. -/
@[simp, grind =]
lemma basisProj_apply [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (n : ι) (x : H) :
    basisProj e n x = ⟪e n, x⟫_ℂ • e n :=
  rfl

/-- Each basis projector `basisProj e n` is a self-adjoint projection. -/
theorem isStarProjection_basisProj [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (e : OrthonormalBasis ι ℂ H) (n : ι) :
    IsStarProjection (basisProj e n) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext x
    simp [mul_apply_eq_comp, basisProj_apply]
  · rw [← LinearMap.isSymmetric_iff_isSelfAdjoint]
    intro x y
    simp only [basisProj_apply, inner_smul_left, inner_smul_right]
    rw [inner_conj_symm, mul_comm]

/-- The basis projectors `basisProj e n` sum to the identity operator. -/
theorem sum_basisProj_eq_one [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) :
    ∑ n, basisProj e n = 1 := by
  have hfd : FiniteDimensional ℂ H := Module.Finite.of_basis e.toBasis
  have h := congrArg ContinuousLinearMap.toLinearMap e.sum_rankOne_eq_id
  change ∑ n, basisProj e n = LinearMap.id
  simpa [basisProj_def] using h

/-- Compression of an operator `ρ` by `basisProj e n`:
`basisProj e n * ρ * basisProj e n = ⟪e n, ρ (e n)⟫_ℂ • basisProj e n`. -/
theorem basisProj_mul_apply_mul_basisProj [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (n : ι) :
    basisProj e n * ρ * basisProj e n = ⟪e n, ρ (e n)⟫_ℂ • basisProj e n := by
  ext x
  simp only [mul_apply_eq_comp, basisProj_apply, LinearMap.smul_apply, map_smul,
    smul_smul, mul_comm]

/-- For any density operator `ρ` and orthonormal basis `e`, the real parts of the diagonal entries
`⟪e n, ρ (e n)⟫_ℂ` sum to `1`. -/
theorem sum_re_inner_eq_one_of_isDensityOperator [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ) :
    ∑ n, (⟪e n, ρ (e n)⟫_ℂ).re = 1 := by
  have htr : LinearMap.trace ℂ H ρ = ∑ n, ⟪e n, ρ (e n)⟫_ℂ :=
    LinearMap.trace_eq_sum_inner ρ e
  have hre := congrArg Complex.re htr
  rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at hre
  exact hre.symm

/-- Real transition matrix `T m n = ∑ i, ‖⟪e m, A i (e n)⟫_ℂ‖ ^ 2` induced by a Kraus family `A`
with respect to an orthonormal basis `e`. -/
noncomputable def krausStochasticMatrix [Fintype ι] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (A : I → (H →ₗ[ℂ] H)) : Matrix ι ι ℝ :=
  Matrix.of fun m n ↦ ∑ i, ‖⟪e m, A i (e n)⟫_ℂ‖ ^ 2

/-- Unfolding identity for `krausStochasticMatrix`. -/
lemma krausStochasticMatrix_def [Fintype ι] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (A : I → (H →ₗ[ℂ] H)) :
    krausStochasticMatrix e A = Matrix.of fun m n ↦ ∑ i, ‖⟪e m, A i (e n)⟫_ℂ‖ ^ 2 :=
  rfl

/-- Entrywise evaluation of `krausStochasticMatrix`. -/
@[simp, grind =]
lemma krausStochasticMatrix_apply [Fintype ι] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (A : I → (H →ₗ[ℂ] H)) (m n : ι) :
    krausStochasticMatrix e A m n = ∑ i, ‖⟪e m, A i (e n)⟫_ℂ‖ ^ 2 :=
  rfl

/-- Sandwiching `krausMap A` between two copies of the basis Lüders operation
`ludersMap (basisProj e)` acts diagonally in the basis `e` via `krausStochasticMatrix e A`. -/
theorem luders_comp_krausMap_eq [Fintype ι] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (e : OrthonormalBasis ι ℂ H) (A : I → (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    ludersMap (basisProj e) (krausMap A (ludersMap (basisProj e) ρ)) =
      ∑ m, ∑ n, ((krausStochasticMatrix e A m n : ℂ) * ⟪e n, ρ (e n)⟫_ℂ) • basisProj e m := by
  have hlud : ludersMap (basisProj e) ρ = ∑ n, ⟪e n, ρ (e n)⟫_ℂ • basisProj e n := by
    rw [ludersMap_def]
    exact Finset.sum_congr rfl fun n _ ↦ basisProj_mul_apply_mul_basisProj e ρ n
  rw [hlud, ludersMap_def]
  have hkraus : krausMap A (∑ n, ⟪e n, ρ (e n)⟫_ℂ • basisProj e n) =
      ∑ n, ⟪e n, ρ (e n)⟫_ℂ • krausMap A (basisProj e n) := by
    ext x
    simp only [krausMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.smul_sum]
    exact Finset.sum_comm
  rw [hkraus]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, basisProj_mul_apply_mul_basisProj, smul_smul]
  have hsc : ⟪e m, krausMap A (basisProj e n) (e m)⟫_ℂ =
      (krausStochasticMatrix e A m n : ℂ) := by
    rw [krausMap_apply, inner_sum, krausStochasticMatrix_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisProj_apply, map_smul, inner_smul_right, LinearMap.adjoint_inner_right]
    conv_lhs => rw [← inner_conj_symm (e m) (A i (e n)), RCLike.mul_conj]
    conv_rhs => rw [← inner_conj_symm (e m) (A i (e n)), Complex.norm_conj]
    rw [Complex.ofReal_pow]
    rfl
  rw [hsc, mul_comm]

/-- For any trace-preserving Kraus family `A` and orthonormal basis `e`, `krausStochasticMatrix e A`
is left-stochastic. -/
theorem isLeftStochastic_krausStochasticMatrix [Fintype ι] [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (e : OrthonormalBasis ι ℂ H) {A : I → (H →ₗ[ℂ] H)} (hA : IsTracePreservingKraus A) :
    IsLeftStochastic (krausStochasticMatrix e A) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun m n ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _, fun n ↦ ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [krausStochasticMatrix_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  calc ∑ i : I, ∑ m : ι, ((‖⟪e m, A i (e n)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
      = ∑ i : I, ((‖A i (e n)‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_sum, e.sum_sq_norm_inner_right (A i (e n))]
    _ = ∑ i : I, ⟪A i (e n), A i (e n)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [inner_self_eq_norm_sq_to_K]
    _ = ∑ i : I, ⟪e n, (LinearMap.adjoint (A i) * A i) (e n)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right]
    _ = ⟪e n, (∑ i : I, LinearMap.adjoint (A i) * A i) (e n)⟫_ℂ := by
        rw [LinearMap.sum_apply, inner_sum]
    _ = ⟪e n, (1 : H →ₗ[ℂ] H) (e n)⟫_ℂ := by rw [hA]
    _ = 1 := by simp

/-- Candidate Kraus family `\widetilde{A}_i |n⟩ = √(T i n) |i⟩` proposed for realizing a
stochastic matrix `T` with respect to an orthonormal basis `e`. -/
noncomputable def paperCandidateKrausOp [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (T : Matrix ι ι ℝ) (i : ι) : H →ₗ[ℂ] H :=
  ∑ n, ((Real.sqrt (T i n) : ℂ)) • (InnerProductSpace.rankOne ℂ (e i) (e n)).toLinearMap

/-- Unfolding identity for `paperCandidateKrausOp`. -/
lemma paperCandidateKrausOp_def [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (T : Matrix ι ι ℝ) (i : ι) :
    paperCandidateKrausOp e T i =
      ∑ n, ((Real.sqrt (T i n) : ℂ)) • (InnerProductSpace.rankOne ℂ (e i) (e n)).toLinearMap :=
  rfl

/-- Pointwise vector application of `paperCandidateKrausOp`. -/
@[simp, grind =]
lemma paperCandidateKrausOp_apply [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (T : Matrix ι ι ℝ) (i : ι) (x : H) :
    paperCandidateKrausOp e T i x =
      ∑ n, ((Real.sqrt (T i n) : ℂ) * ⟪e n, x⟫_ℂ) • e i := by
  rw [paperCandidateKrausOp_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul]

/-- Action of `paperCandidateKrausOp e T i` on a basis vector `e n`:
`paperCandidateKrausOp e T i (e n) = (Real.sqrt (T i n) : ℂ) • e i`. -/
theorem paperCandidateKrausOp_apply_basis [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) (T : Matrix ι ι ℝ) (i n : ι) :
    paperCandidateKrausOp e T i (e n) = (Real.sqrt (T i n) : ℂ) • e i := by
  classical
  rw [paperCandidateKrausOp_apply]
  refine (Finset.sum_eq_single n (fun k _ hk ↦ ?_)
    (fun hn ↦ absurd (Finset.mem_univ n) hn)).trans (by simp)
  rw [e.inner_eq_zero hk, mul_zero, zero_smul]

/-- For any entrywise nonnegative matrix `T`, `krausStochasticMatrix e (paperCandidateKrausOp e T)`
equals `T` algebraically, even though `paperCandidateKrausOp e T` need not be trace-preserving or
a quantum operation. -/
theorem krausStochasticMatrix_paperCandidateKrausOp [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis ι ℂ H) {T : Matrix ι ι ℝ} (hT : ∀ i n, 0 ≤ T i n) :
    krausStochasticMatrix e (paperCandidateKrausOp e T) = T := by
  classical
  ext m n
  rw [krausStochasticMatrix_apply]
  refine (Finset.sum_eq_single m (fun i _ hi ↦ ?_)
    (fun hm ↦ absurd (Finset.mem_univ m) hm)).trans ?_
  · rw [paperCandidateKrausOp_apply_basis, inner_smul_right, e.inner_eq_zero hi.symm, mul_zero,
      norm_zero, sq, mul_zero]
  · rw [paperCandidateKrausOp_apply_basis, inner_smul_right, e.inner_eq_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hT m n)]

/-- Counterexample to the operation claim for `paperCandidateKrausOp`: on `ℂ²` with the standard
basis `e` and the `2 × 2` doubly stochastic matrix `T` with all entries `1 / 2`, `T` is
bi-stochastic and `krausStochasticMatrix e (paperCandidateKrausOp e T) = T`, yet on the pure state
`ρ = |ψ⟩⟨ψ|` for `ψ = (√2)⁻¹ • (e 0 + e 1)`, the trace of `krausMap (paperCandidateKrausOp e T) ρ`
is `2 > 1`, so `paperCandidateKrausOp e T` is neither a quantum operation nor trace-preserving. -/
theorem counterexample_eq_T2B :
    let H := EuclideanSpace ℂ (Fin 2)
    let e : OrthonormalBasis (Fin 2) ℂ H := EuclideanSpace.basisFun (Fin 2) ℂ
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let ψ : H := (Real.sqrt 2)⁻¹ • (e 0 + e 1)
    let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap
    IsBiStochastic T ∧
      krausStochasticMatrix e (paperCandidateKrausOp e T) = T ∧
      ‖ψ‖ = 1 ∧
      QuantumInformation.IsDensityOperator ρ ∧
      (LinearMap.trace ℂ H (krausMap (paperCandidateKrausOp e T) ρ)).re = 2 ∧
      ¬ IsQuantumOperation (paperCandidateKrausOp e T) ∧
      ¬ IsTracePreservingKraus (paperCandidateKrausOp e T) := by
  intro H e T ψ ρ
  have hT_nonneg : ∀ i j : Fin 2, 0 ≤ T i j := fun _ _ ↦ by norm_num [T]
  have hT_bi : IsBiStochastic T := by
    rw [isBiStochastic_iff]
    refine ⟨hT_nonneg, fun j ↦ ?_, fun i ↦ ?_⟩ <;> simp [T]
  have hT_rec : krausStochasticMatrix e (paperCandidateKrausOp e T) = T :=
    krausStochasticMatrix_paperCandidateKrausOp e hT_nonneg
  have hsum_norm_sq : ‖e 0 + e 1‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e 0) (e 1)
      (e.inner_eq_zero (by decide)), e.norm_eq_one, e.norm_eq_one]
    norm_num
  have hsum_norm : ‖e 0 + e 1‖ = Real.sqrt 2 := by
    rw [← hsum_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hsum_norm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hρ_dens : QuantumInformation.IsDensityOperator ρ :=
    QuantumInformation.isDensityOperator_rankOne hψ_norm
  have hAψ : ∀ i : Fin 2, paperCandidateKrausOp e T i ψ = e i := fun i ↦ by
    have h2 : (2 : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      exact hsq.symm
    calc paperCandidateKrausOp e T i ψ
        = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
            (paperCandidateKrausOp e T i (e 0) + paperCandidateKrausOp e T i (e 1)) := by
          dsimp only [ψ]
          conv_lhs => rw [← Complex.coe_smul]
          rw [Complex.ofReal_inv, map_smul, map_add]
      _ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
            (((2 : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ)) • e i) := by
          rw [paperCandidateKrausOp_apply_basis, paperCandidateKrausOp_apply_basis]
          simp only [T, Matrix.of_apply]
          rw [← add_smul, ← two_mul]
      _ = e i := by
          rw [h2, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), Complex.ofReal_one, one_smul]
  have hterm : ∀ i : Fin 2,
      paperCandidateKrausOp e T i * ρ * LinearMap.adjoint (paperCandidateKrausOp e T i) =
        basisProj e i := fun i ↦ by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, ρ, basisProj_apply]
    change paperCandidateKrausOp e T i
      (InnerProductSpace.rankOne ℂ ψ ψ (LinearMap.adjoint (paperCandidateKrausOp e T i) x)) =
      ⟪e i, x⟫_ℂ • e i
    rw [InnerProductSpace.rankOne_apply, LinearMap.adjoint_inner_right, hAψ i, map_smul, hAψ i]
  have htrace : (LinearMap.trace ℂ H (krausMap (paperCandidateKrausOp e T) ρ)).re = 2 := by
    rw [krausMap_def]
    simp_rw [hterm]
    rw [map_sum]
    have htr_i : ∀ i : Fin 2, LinearMap.trace ℂ H (basisProj e i) = 1 := fun i ↦ by
      rw [basisProj_def, QuantumInformation.trace_rankOne_self_eq_norm_sq, e.norm_eq_one]
      simp
    simp_rw [htr_i]
    norm_num [Fin.sum_univ_two]
  have hnot_op : ¬ IsQuantumOperation (paperCandidateKrausOp e T) := by
    intro hop
    have hle := hop ρ hρ_dens
    linarith
  have hnot_tp : ¬ IsTracePreservingKraus (paperCandidateKrausOp e T) :=
    fun htp ↦ hnot_op htp.isQuantumOperation
  exact ⟨hT_bi, hT_rec, hψ_norm, hρ_dens, htrace, hnot_op, hnot_tp⟩

/-- Cyclic-shift Kraus family `\widetilde{A}_k |n⟩ = √(T (n + k) n) |n + k⟩` on `ℂ^N`,
providing a trace-preserving Kraus realization for any left-stochastic `N × N` matrix `T`. -/
noncomputable def cyclicShiftKrausOp {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  let e := EuclideanSpace.basisFun (Fin N) ℂ
  ∑ n : Fin N, ((Real.sqrt (T (n + k) n) : ℂ)) •
    (InnerProductSpace.rankOne ℂ (e (n + k)) (e n)).toLinearMap

/-- Unfolding identity for `cyclicShiftKrausOp`. -/
lemma cyclicShiftKrausOp_def {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    cyclicShiftKrausOp T k =
      ∑ n : Fin N, ((Real.sqrt (T (n + k) n) : ℂ)) •
        (InnerProductSpace.rankOne ℂ
          (EuclideanSpace.basisFun (Fin N) ℂ (n + k))
          (EuclideanSpace.basisFun (Fin N) ℂ n)).toLinearMap :=
  rfl

/-- Pointwise vector application of `cyclicShiftKrausOp`. -/
@[simp, grind =]
lemma cyclicShiftKrausOp_apply {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) (x : EuclideanSpace ℂ (Fin N)) :
    cyclicShiftKrausOp T k x =
      ∑ n : Fin N, ((Real.sqrt (T (n + k) n) : ℂ) *
        ⟪EuclideanSpace.basisFun (Fin N) ℂ n, x⟫_ℂ) •
          EuclideanSpace.basisFun (Fin N) ℂ (n + k) := by
  rw [cyclicShiftKrausOp_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul]

/-- Action of `cyclicShiftKrausOp T k` on a standard basis vector `e n`:
`cyclicShiftKrausOp T k (e n) = (Real.sqrt (T (n + k) n) : ℂ) • e (n + k)`. -/
theorem cyclicShiftKrausOp_apply_basis {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (k n : Fin N) :
    cyclicShiftKrausOp T k (EuclideanSpace.basisFun (Fin N) ℂ n) =
      (Real.sqrt (T (n + k) n) : ℂ) • EuclideanSpace.basisFun (Fin N) ℂ (n + k) := by
  rw [cyclicShiftKrausOp_apply]
  refine (Finset.sum_eq_single n (fun m _ hm ↦ ?_)
    (fun hn ↦ absurd (Finset.mem_univ n) hn)).trans (by simp)
  rw [(EuclideanSpace.basisFun (Fin N) ℂ).inner_eq_zero hm, mul_zero, zero_smul]

/-- For any left-stochastic `N × N` matrix `T`, `cyclicShiftKrausOp T` is trace-preserving. -/
theorem isTracePreservingKraus_cyclicShiftKrausOp {N : ℕ}
    {T : Matrix (Fin N) (Fin N) ℝ} (hT : IsLeftStochastic T) :
    IsTracePreservingKraus (cyclicShiftKrausOp T) := by
  rw [isTracePreservingKraus_iff]
  set e := EuclideanSpace.basisFun (Fin N) ℂ
  refine e.toBasis.ext fun n ↦ InnerProductSpace.ext_inner_left_basis e.toBasis fun m ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, inner_sum, one_apply_eq_self]
  have hterm : ∀ k : Fin N,
      ⟪e m, (LinearMap.adjoint (cyclicShiftKrausOp T k) * cyclicShiftKrausOp T k) (e n)⟫_ℂ =
        if m = n then (T (n + k) n : ℂ) else 0 := fun k ↦ by
    rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right,
      cyclicShiftKrausOp_apply_basis, cyclicShiftKrausOp_apply_basis,
      inner_smul_left, inner_smul_right]
    by_cases hmn : m = n
    · subst hmn
      rw [e.inner_eq_one, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hT.nonneg (m + k) m)]
      simp
    · have hmk : m + k ≠ n + k := fun h ↦ hmn (add_right_cancel h)
      rw [e.inner_eq_zero hmk, mul_zero, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmn).symm
  simp_rw [hterm]
  by_cases hmn : m = n
  · subst hmn
    have hN : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos m)⟩
    simp only [↓reduceIte, e.inner_eq_one, ← Complex.ofReal_sum]
    have hsum : ∑ k : Fin N, T (m + k) m = 1 := by
      rw [← hT.sum_col m]
      exact Equiv.sum_comp (Equiv.addLeft m) (fun x ↦ T x m)
    rw [hsum, Complex.ofReal_one]
  · simp [hmn, e.inner_eq_zero hmn]

/-- For any entrywise nonnegative `N × N` matrix `T`,
`krausStochasticMatrix (EuclideanSpace.basisFun (Fin N) ℂ) (cyclicShiftKrausOp T) = T`. -/
theorem krausStochasticMatrix_cyclicShiftKrausOp {N : ℕ}
    {T : Matrix (Fin N) (Fin N) ℝ} (hT : ∀ m n, 0 ≤ T m n) :
    krausStochasticMatrix (EuclideanSpace.basisFun (Fin N) ℂ) (cyclicShiftKrausOp T) = T := by
  set e := EuclideanSpace.basisFun (Fin N) ℂ
  ext m n
  have hN : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos m)⟩
  rw [krausStochasticMatrix_apply]
  refine (Finset.sum_eq_single (m - n) (fun k _ hk ↦ ?_)
    (fun hmem ↦ absurd (Finset.mem_univ (m - n)) hmem)).trans ?_
  · have hne : m ≠ n + k := fun h ↦ hk (by rw [h, add_sub_cancel_left])
    rw [cyclicShiftKrausOp_apply_basis, inner_smul_right, e.inner_eq_zero hne, mul_zero,
      norm_zero, sq, mul_zero]
  · rw [cyclicShiftKrausOp_apply_basis, add_sub_cancel, inner_smul_right, e.inner_eq_one,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hT m n)]

end StochasticAsOperations

/-! ### 3. Partial trace, unitary dilation, and environmental/standard dilations -/

section PartialTraceAndUnitaryDilation

variable {I H K : Type*}

/-- Partial trace over the second tensor factor `K`, mapping an endomorphism of `H ⊗[ℂ] K` to
an endomorphism of `H`. -/
noncomputable def partialTraceSnd
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] :
    ((H ⊗[ℂ] K) →ₗ[ℂ] (H ⊗[ℂ] K)) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun M :=
    { toFun := fun y ↦ ∑ m, (∑ i, ⟪stdOrthonormalBasis ℂ H m ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i,
        M (y ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i)⟫_ℂ) • stdOrthonormalBasis ℂ H m
      map_add' := fun y₁ y₂ ↦ by
        simp only [TensorProduct.add_tmul, map_add, inner_add_right, Finset.sum_add_distrib,
          add_smul]
      map_smul' := fun c y ↦ by
        simp only [← TensorProduct.smul_tmul', map_smul, inner_smul_right, RingHom.id_apply,
          ← Finset.mul_sum, ← smul_smul, ← Finset.smul_sum] }
  map_add' M₁ M₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_right,
      Finset.sum_add_distrib, add_smul]
  map_smul' c M := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, inner_smul_right,
      RingHom.id_apply, ← Finset.mul_sum, ← smul_smul, ← Finset.smul_sum]

/-- Unfolding identity for `partialTraceSnd`. -/
lemma partialTraceSnd_def
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (M : (H ⊗[ℂ] K) →ₗ[ℂ] (H ⊗[ℂ] K)) (y : H) :
    partialTraceSnd M y =
      ∑ m, (∑ i, ⟪stdOrthonormalBasis ℂ H m ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i,
        M (y ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i)⟫_ℂ) • stdOrthonormalBasis ℂ H m :=
  rfl

/-- Pointwise vector application of `partialTraceSnd`. -/
@[simp, grind =]
lemma partialTraceSnd_apply
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (M : (H ⊗[ℂ] K) →ₗ[ℂ] (H ⊗[ℂ] K)) (y : H) :
    partialTraceSnd M y =
      ∑ m, (∑ i, ⟪stdOrthonormalBasis ℂ H m ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i,
        M (y ⊗ₜ[ℂ] stdOrthonormalBasis ℂ K i)⟫_ℂ) • stdOrthonormalBasis ℂ H m :=
  rfl

/-- Inner-product characterization of `partialTraceSnd` with respect to any orthonormal basis `f`
of `K`: `⟪x, partialTraceSnd M y⟫_ℂ = ∑ i, ⟪x ⊗ₜ[ℂ] f i, M (y ⊗ₜ[ℂ] f i)⟫_ℂ`. -/
theorem partialTraceSnd_apply_inner [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (f : OrthonormalBasis I ℂ K) (M : (H ⊗[ℂ] K) →ₗ[ℂ] (H ⊗[ℂ] K)) (x y : H) :
    ⟪x, partialTraceSnd M y⟫_ℂ = ∑ i, ⟪x ⊗ₜ[ℂ] f i, M (y ⊗ₜ[ℂ] f i)⟫_ℂ := by
  let e₀ := stdOrthonormalBasis ℂ H
  let f₀ := stdOrthonormalBasis ℂ K
  have hstd : ⟪x, partialTraceSnd M y⟫_ℂ = ∑ k, ⟪x ⊗ₜ[ℂ] f₀ k, M (y ⊗ₜ[ℂ] f₀ k)⟫_ℂ := by
    rw [partialTraceSnd_apply, inner_sum]
    simp_rw [inner_smul_right, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx_eq : x ⊗ₜ[ℂ] f₀ k = ∑ m, ⟪e₀ m, x⟫_ℂ • (e₀ m ⊗ₜ[ℂ] f₀ k) := by
      conv_lhs => rw [← e₀.sum_repr' x]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← TensorProduct.smul_tmul']
    conv_rhs => rw [hx_eq, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, inner_conj_symm, mul_comm]
  rw [hstd]
  have hf_expand : ∀ i : I,
      ⟪x ⊗ₜ[ℂ] f i, M (y ⊗ₜ[ℂ] f i)⟫_ℂ =
        ∑ k, ∑ l, star ⟪f₀ k, f i⟫_ℂ * ⟪f₀ l, f i⟫_ℂ *
          ⟪x ⊗ₜ[ℂ] f₀ k, M (y ⊗ₜ[ℂ] f₀ l)⟫_ℂ := fun i ↦ by
    have hfi : ∑ k, ⟪f₀ k, f i⟫_ℂ • f₀ k = f i := f₀.sum_repr' (f i)
    conv_lhs => rw [← hfi, TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [TensorProduct.tmul_smul, map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply]
    ring
  simp_rw [hf_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hcol : ∀ l,
      (∑ i : I, star ⟪f₀ k, f i⟫_ℂ * ⟪f₀ l, f i⟫_ℂ * ⟪x ⊗ₜ[ℂ] f₀ k, M (y ⊗ₜ[ℂ] f₀ l)⟫_ℂ) =
        if l = k then ⟪x ⊗ₜ[ℂ] f₀ k, M (y ⊗ₜ[ℂ] f₀ l)⟫_ℂ else 0 := fun l ↦ by
    rw [← Finset.sum_mul]
    have horth : ∑ i : I, star ⟪f₀ k, f i⟫_ℂ * ⟪f₀ l, f i⟫_ℂ = if l = k then 1 else 0 := by
      have h1 : ∑ i : I, ⟪f₀ l, f i⟫_ℂ * ⟪f i, f₀ k⟫_ℂ = ⟪f₀ l, f₀ k⟫_ℂ :=
        f.sum_inner_mul_inner (f₀ l) (f₀ k)
      have h2 : (∑ i : I, star ⟪f₀ k, f i⟫_ℂ * ⟪f₀ l, f i⟫_ℂ) =
          ∑ i : I, ⟪f₀ l, f i⟫_ℂ * ⟪f i, f₀ k⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_conj_symm (f i) (f₀ k), starRingEnd_apply, mul_comm]
      rw [h2, h1, f₀.inner_eq_ite l k]
    rw [horth]
    split_ifs <;> simp
  simp_rw [hcol]
  simp

/-- Partial trace of a tensor product of operators:
`partialTraceSnd (TensorProduct.map A B) = LinearMap.trace ℂ K B • A`. -/
theorem partialTraceSnd_map
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (A : H →ₗ[ℂ] H) (B : K →ₗ[ℂ] K) :
    partialTraceSnd (TensorProduct.map A B) = LinearMap.trace ℂ K B • A := by
  let e := stdOrthonormalBasis ℂ H
  let f := stdOrthonormalBasis ℂ K
  refine e.toBasis.ext fun n ↦ InnerProductSpace.ext_inner_left_basis e.toBasis fun m ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, partialTraceSnd_apply_inner f, LinearMap.smul_apply,
    inner_smul_right, LinearMap.trace_eq_sum_inner B f, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [TensorProduct.map_tmul, TensorProduct.inner_tmul, mul_comm]

private lemma rankOne_tmul_eq_map
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (u₁ u₂ : H) (v₁ v₂ : K) :
    (InnerProductSpace.rankOne ℂ (u₁ ⊗ₜ[ℂ] v₁) (u₂ ⊗ₜ[ℂ] v₂)).toLinearMap =
      TensorProduct.map
        (InnerProductSpace.rankOne ℂ u₁ u₂).toLinearMap
        (InnerProductSpace.rankOne ℂ v₁ v₂).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    TensorProduct.map_tmul, TensorProduct.inner_tmul, TensorProduct.smul_tmul_smul]

/-- Partial trace of a tensor product with a rank-one operator on `K`:
`partialTraceSnd (TensorProduct.map ρ (rankOne ℂ v₁ v₂)) = ⟪v₂, v₁⟫_ℂ • ρ`. -/
theorem partialTraceSnd_map_rankOne
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (ρ : H →ₗ[ℂ] H) (v₁ v₂ : K) :
    partialTraceSnd
        (TensorProduct.map ρ (InnerProductSpace.rankOne ℂ v₁ v₂).toLinearMap) =
      ⟪v₂, v₁⟫_ℂ • ρ := by
  rw [partialTraceSnd_map, InnerProductSpace.trace_rankOne]

/-- Partial trace of a rank-one operator on pure tensors:
`partialTraceSnd (rankOne ℂ (u₁ ⊗ₜ v₁) (u₂ ⊗ₜ v₂)) = ⟪v₂, v₁⟫_ℂ • rankOne ℂ u₁ u₂`. -/
theorem partialTraceSnd_tmul_rankOne
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (u₁ u₂ : H) (v₁ v₂ : K) :
    partialTraceSnd
        (InnerProductSpace.rankOne ℂ (u₁ ⊗ₜ[ℂ] v₁) (u₂ ⊗ₜ[ℂ] v₂)).toLinearMap =
      ⟪v₂, v₁⟫_ℂ • (InnerProductSpace.rankOne ℂ u₁ u₂).toLinearMap := by
  rw [rankOne_tmul_eq_map, partialTraceSnd_map_rankOne]

private noncomputable def sliceFst
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k₀ : K) : (H ⊗[ℂ] K) →ₗ[ℂ] H :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪k₀, v⟫_ℂ • u
          map_add' := fun v₁ v₂ ↦ by rw [inner_add_right, add_smul]
          map_smul' := fun c v ↦ by rw [inner_smul_right, RingHom.id_apply, smul_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [smul_add]
      map_smul' := fun c u ↦ by ext v; simp [smul_comm c] }

@[simp]
private lemma sliceFst_tmul
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k₀ : K) (u : H) (v : K) :
    sliceFst k₀ (u ⊗ₜ[ℂ] v) = ⟪k₀, v⟫_ℂ • u :=
  rfl

private lemma inner_sliceFst
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (k₀ : K) (u : H) (z : H ⊗[ℂ] K) :
    ⟪u, sliceFst k₀ z⟫_ℂ = ⟪u ⊗ₜ[ℂ] k₀, z⟫_ℂ := by
  induction z with
  | tmul a b =>
      rw [sliceFst_tmul, inner_smul_right, TensorProduct.inner_tmul, mul_comm]
  | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, inner_add_right, inner_add_right, hz₁, hz₂]

private lemma map_rankOne_eq_sliceFst
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ρ : H →ₗ[ℂ] H) (k₀ : K) (z : H ⊗[ℂ] K) :
    TensorProduct.map ρ (InnerProductSpace.rankOne ℂ k₀ k₀).toLinearMap z =
      ρ (sliceFst k₀ z) ⊗ₜ[ℂ] k₀ := by
  induction z with
  | tmul a b =>
      simp only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, sliceFst_tmul, map_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.add_tmul, hz₁, hz₂]

/-- Unitary dilation of a trace-preserving Kraus family `A` on `H`: given an orthonormal basis `f`
of `K` and a reference vector `f i₀`, there exists a unitary equivalence
`U : (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K)` extending `x ⊗ₜ f i₀ ↦ ∑ i, A i x ⊗ₜ f i` such that
`krausMap A ρ = partialTraceSnd (U * (ρ ⊗ |f i₀⟩⟨f i₀|) * U†)` for every `ρ : H →ₗ[ℂ] H`. -/
theorem exists_unitary_dilation_of_kraus [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (f : OrthonormalBasis I ℂ K) (i₀ : I)
    {A : I → (H →ₗ[ℂ] H)} (hA : IsTracePreservingKraus A) :
    ∃ U : (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K),
      (∀ x : H, U (x ⊗ₜ[ℂ] f i₀) = ∑ i, A i x ⊗ₜ[ℂ] f i) ∧
      ∀ ρ : H →ₗ[ℂ] H,
        krausMap A ρ =
          partialTraceSnd
            (U.toLinearMap *
              TensorProduct.map ρ (InnerProductSpace.rankOne ℂ (f i₀) (f i₀)).toLinearMap *
              U.symm.toLinearMap) := by
  classical
  let e := stdOrthonormalBasis ℂ H
  let b := e.tensorProduct f
  let s : Set (Fin (Module.finrank ℂ H) × I) := {p | p.2 = i₀}
  let v : Fin (Module.finrank ℂ H) × I → H ⊗[ℂ] K := fun p ↦ ∑ i, A i (e p.1) ⊗ₜ[ℂ] f i
  have hv_orth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    have hp2 : p.2 = i₀ := hp
    have hq2 : q.2 = i₀ := hq
    simp only [Set.domRestrict_apply, v, sum_inner, inner_sum, TensorProduct.inner_tmul]
    have hterm : ∀ i j : I,
        ⟪A i (e p.1), A j (e q.1)⟫_ℂ * ⟪f i, f j⟫_ℂ =
          if i = j then ⟪e p.1, (LinearMap.adjoint (A i) * A i) (e q.1)⟫_ℂ else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [f.inner_eq_one, mul_one]
        split_ifs
        · exact (LinearMap.adjoint_inner_right (A i) (e p.1) (A i (e q.1))).symm
        · contradiction
      · rw [f.inner_eq_zero hij, mul_zero]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hij).symm
    have hinner : ∀ x : I,
        (∑ y : I, if x = y then ⟪e p.1, (LinearMap.adjoint (A x) * A x) (e q.1)⟫_ℂ else 0) =
          ⟪e p.1, (LinearMap.adjoint (A x) * A x) (e q.1)⟫_ℂ := fun x ↦ by simp
    have hsum : (∑ i : I, ∑ j : I, ⟪A i (e p.1), A j (e q.1)⟫_ℂ * ⟪f i, f j⟫_ℂ) =
        ⟪e p.1, e q.1⟫_ℂ := by
      simp_rw [hterm, hinner]
      rw [← inner_sum, ← LinearMap.sum_apply, hA]
      rfl
    rw [Finset.sum_comm, hsum]
    by_cases hpq : (⟨p, hp⟩ : s) = ⟨q, hq⟩
    · have hp1 : p.1 = q.1 := congrArg (fun z : s ↦ z.1.1) hpq
      simp [hpq, hp1]
    · have hp1 : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext (Prod.ext h (hp2.trans hq2.symm)))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, e.inner_eq_zero hp1]
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis b.toBasis) hv_orth
  let U : (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K) := b.equiv b' (Equiv.refl _)
  have hU_tmul : ∀ x : H, U (x ⊗ₜ[ℂ] f i₀) = ∑ i, A i x ⊗ₜ[ℂ] f i := fun x ↦ by
    have hx : ∑ n, ⟪e n, x⟫_ℂ • e n = x := e.sum_repr' x
    calc U (x ⊗ₜ[ℂ] f i₀)
        = U ((∑ n, ⟪e n, x⟫_ℂ • e n) ⊗ₜ[ℂ] f i₀) := by rw [hx]
      _ = ∑ n, ⟪e n, x⟫_ℂ • U (b (n, i₀)) := by
          rw [TensorProduct.sum_tmul, map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← TensorProduct.smul_tmul', map_smul, OrthonormalBasis.tensorProduct_apply]
      _ = ∑ n, ⟪e n, x⟫_ℂ • ∑ i, A i (e n) ⊗ₜ[ℂ] f i := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          congr 1
          have hmem : (n, i₀) ∈ s := rfl
          simpa [U, v] using hb' (n, i₀) hmem
      _ = ∑ i, (∑ n, ⟪e n, x⟫_ℂ • A i (e n)) ⊗ₜ[ℂ] f i := by
          simp_rw [Finset.smul_sum, TensorProduct.smul_tmul', TensorProduct.sum_tmul]
          exact Finset.sum_comm
      _ = ∑ i, A i x ⊗ₜ[ℂ] f i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hAi : A i x = ∑ n, ⟪e n, x⟫_ℂ • A i (e n) := by
            conv_lhs => arg 2; rw [← hx]
            rw [map_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [map_smul]
          rw [hAi]
  refine ⟨U, hU_tmul, fun ρ ↦ ?_⟩
  refine e.toBasis.ext fun y_idx ↦
    InnerProductSpace.ext_inner_left_basis e.toBasis fun x_idx ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  set x := e x_idx
  set y := e y_idx
  rw [partialTraceSnd_apply_inner f]
  have hslice : ∀ i : I,
      sliceFst (f i₀) (U.symm (y ⊗ₜ[ℂ] f i)) = LinearMap.adjoint (A i) y := fun i ↦ by
    refine InnerProductSpace.ext_inner_left_basis e.toBasis fun u_idx ↦ ?_
    let u := e u_idx
    rw [OrthonormalBasis.coe_toBasis, inner_sliceFst, ← U.inner_map_eq_flip, hU_tmul u,
      LinearMap.adjoint_inner_right, sum_inner]
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · rw [TensorProduct.inner_tmul, f.inner_eq_zero hk, mul_zero]
    · rw [TensorProduct.inner_tmul, f.inner_eq_one, mul_one]
  have hterm : ∀ i : I,
      ⟪x ⊗ₜ[ℂ] f i,
        (U.toLinearMap *
          TensorProduct.map ρ (InnerProductSpace.rankOne ℂ (f i₀) (f i₀)).toLinearMap *
          U.symm.toLinearMap) (y ⊗ₜ[ℂ] f i)⟫_ℂ =
        ⟪x, A i (ρ (LinearMap.adjoint (A i) y))⟫_ℂ := fun i ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    change ⟪x ⊗ₜ[ℂ] f i,
      U (TensorProduct.map ρ (InnerProductSpace.rankOne ℂ (f i₀) (f i₀)).toLinearMap
        (U.symm (y ⊗ₜ[ℂ] f i)))⟫_ℂ = _
    rw [map_rankOne_eq_sliceFst, hslice i, hU_tmul, inner_sum]
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · rw [TensorProduct.inner_tmul, f.inner_eq_zero hk.symm, mul_zero]
    · rw [TensorProduct.inner_tmul, f.inner_eq_one, mul_one]
  simp_rw [hterm]
  rw [krausMap_apply, inner_sum]

end PartialTraceAndUnitaryDilation

section StochasticMatrixDilations

variable {ι κ : Type*}

/-- First marginal of a real vector on `ι × κ`: `firstMarginalVec P m = ∑ i, P (m, i)`. -/
def firstMarginalVec [Fintype κ] (P : ι × κ → ℝ) : ι → ℝ :=
  fun m ↦ ∑ i, P (m, i)

/-- Unfolding identity for `firstMarginalVec`. -/
lemma firstMarginalVec_def [Fintype κ] (P : ι × κ → ℝ) :
    firstMarginalVec P = fun m ↦ ∑ i, P (m, i) :=
  rfl

/-- Pointwise evaluation of `firstMarginalVec`. -/
@[simp, grind =]
lemma firstMarginalVec_apply [Fintype κ] (P : ι × κ → ℝ) (m : ι) :
    firstMarginalVec P m = ∑ i, P (m, i) :=
  rfl

/-- Product distribution vector `(p ⊗ q) (n, j) = p n * q j` on `ι × κ`. -/
def productVec (p : ι → ℝ) (q : κ → ℝ) : ι × κ → ℝ :=
  fun x ↦ p x.1 * q x.2

/-- Unfolding identity for `productVec`. -/
lemma productVec_def (p : ι → ℝ) (q : κ → ℝ) :
    productVec p q = fun x ↦ p x.1 * q x.2 :=
  rfl

/-- Pointwise evaluation of `productVec`. -/
@[simp, grind =]
lemma productVec_apply (p : ι → ℝ) (q : κ → ℝ) (x : ι × κ) :
    productVec p q x = p x.1 * q x.2 :=
  rfl

/-- An environmental dilation of `T : Matrix ι ι ℝ` consists of an environment state
`ρ : StdSimplex ℝ κ` and a bi-stochastic matrix `R : Matrix (ι × κ) (ι × κ) ℝ` satisfying
`T *ᵥ p.weights = firstMarginalVec (R *ᵥ productVec p.weights ρ.weights)` for all
`p : StdSimplex ℝ ι`. -/
def IsEnvDilation [Fintype ι] [Fintype κ]
    (T : Matrix ι ι ℝ) (ρ : StdSimplex ℝ κ) (R : Matrix (ι × κ) (ι × κ) ℝ) : Prop :=
  IsBiStochastic R ∧
    ∀ p : StdSimplex ℝ ι, T *ᵥ p.weights = firstMarginalVec (R *ᵥ productVec p.weights ρ.weights)

/-- Unfolding characterization of `IsEnvDilation`. -/
@[simp, grind =]
lemma isEnvDilation_iff [Fintype ι] [Fintype κ]
    (T : Matrix ι ι ℝ) (ρ : StdSimplex ℝ κ) (R : Matrix (ι × κ) (ι × κ) ℝ) :
    IsEnvDilation T ρ R ↔
      IsBiStochastic R ∧
        ∀ p : StdSimplex ℝ ι,
          T *ᵥ p.weights = firstMarginalVec (R *ᵥ productVec p.weights ρ.weights) :=
  Iff.rfl

/-- Coordinate characterization of `IsEnvDilation`: `R` is bi-stochastic and for every
`p : StdSimplex ℝ ι` and `m : ι`,
`∑ n, T m n * p.weights n = ∑ i, ∑ n, ∑ j, R (m, i) (n, j) * p.weights n * ρ.weights j`. -/
theorem isEnvDilation_iff_forall [Fintype ι] [Fintype κ]
    (T : Matrix ι ι ℝ) (ρ : StdSimplex ℝ κ) (R : Matrix (ι × κ) (ι × κ) ℝ) :
    IsEnvDilation T ρ R ↔
      IsBiStochastic R ∧
        ∀ (p : StdSimplex ℝ ι) (m : ι),
          ∑ n, T m n * p.weights n =
            ∑ i, ∑ n, ∑ j, R (m, i) (n, j) * p.weights n * ρ.weights j := by
  rw [isEnvDilation_iff, and_congr_right_iff]
  intro _
  refine forall_congr' fun p ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun m ↦ ?_
  simp only [Matrix.mulVec, dotProduct, firstMarginalVec_apply, productVec_apply,
    Fintype.sum_prod_type, mul_assoc]

/-- A bi-stochastic matrix `R : Matrix (ι × ι) (ι × ι) ℝ` is a standard dilation of
`T : Matrix ι ι ℝ` if there exists `j₀ : ι` such that `T m n = ∑ i, R (m, i) (n, j₀)` for all
`m, n : ι`. -/
def IsStandardDilation [Fintype ι]
    (T : Matrix ι ι ℝ) (R : Matrix (ι × ι) (ι × ι) ℝ) : Prop :=
  IsBiStochastic R ∧ ∃ j₀ : ι, ∀ m n : ι, T m n = ∑ i : ι, R (m, i) (n, j₀)

/-- Unfolding characterization of `IsStandardDilation`. -/
@[simp, grind =]
lemma isStandardDilation_iff [Fintype ι]
    (T : Matrix ι ι ℝ) (R : Matrix (ι × ι) (ι × ι) ℝ) :
    IsStandardDilation T R ↔
      IsBiStochastic R ∧ ∃ j₀ : ι, ∀ m n : ι, T m n = ∑ i : ι, R (m, i) (n, j₀) :=
  Iff.rfl

/-- Any matrix admitting a standard dilation is left-stochastic. -/
theorem IsStandardDilation.isLeftStochastic [Fintype ι]
    {T : Matrix ι ι ℝ} {R : Matrix (ι × ι) (ι × ι) ℝ} (hR : IsStandardDilation T R) :
    IsLeftStochastic T := by
  obtain ⟨hR_bi, j₀, hj₀⟩ := hR
  rw [isLeftStochastic_iff]
  refine ⟨fun m n ↦ ?_, fun n ↦ ?_⟩
  · rw [hj₀ m n]
    exact Finset.sum_nonneg fun i _ ↦ hR_bi.nonneg (m, i) (n, j₀)
  · simp_rw [hj₀ _ n]
    rw [← Fintype.sum_prod_type (fun p : ι × ι ↦ R p (n, j₀))]
    exact hR_bi.sum_col (n, j₀)

/-- Every standard dilation `R` of `T` yields an environmental dilation
`(ι, StdSimplex.single j₀, R)` for a witnessing index `j₀ : ι`. -/
theorem isEnvDilation_of_isStandardDilation [Fintype ι]
    {T : Matrix ι ι ℝ} {R : Matrix (ι × ι) (ι × ι) ℝ} (hR : IsStandardDilation T R) :
    ∃ ρ : StdSimplex ℝ ι, IsEnvDilation T ρ R := by
  classical
  obtain ⟨hR_bi, j₀, hj₀⟩ := hR
  refine ⟨StdSimplex.single j₀, ?_⟩
  rw [isEnvDilation_iff_forall]
  refine ⟨hR_bi, fun p m ↦ ?_⟩
  have hsum : ∀ i n : ι,
      (∑ j : ι, R (m, i) (n, j) * p.weights n * (StdSimplex.single (R := ℝ) j₀).weights j) =
        R (m, i) (n, j₀) * p.weights n := fun i n ↦ by
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
      (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)).trans (by simp)
    simp [hj]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_mul, ← hj₀ m n]

/-- A real square matrix `S` is unistochastic if `S i j = ‖U i j‖ ^ 2` for some unitary complex
matrix `U ∈ Matrix.unitaryGroup κ ℂ`. -/
def IsUnistochastic [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup κ ℂ, S = Matrix.of fun i j ↦ ‖U i j‖ ^ 2

/-- Unfolding characterization of `IsUnistochastic`. -/
@[simp, grind =]
lemma isUnistochastic_iff [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) :
    IsUnistochastic S ↔ ∃ U ∈ Matrix.unitaryGroup κ ℂ, S = Matrix.of fun i j ↦ ‖U i j‖ ^ 2 :=
  Iff.rfl

/-- Every unistochastic matrix is bi-stochastic. -/
theorem isBiStochastic_of_isUnistochastic [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : IsUnistochastic S) :
    IsBiStochastic S := by
  obtain ⟨U, hU, rfl⟩ := hS
  exact (isBiStochastic_iff_mem_doublyStochastic _).2
    (Matrix.of_norm_sq_mem_doublyStochastic hU)

/-- Every square left-stochastic matrix `T : Matrix ι ι ℝ` on a nonempty finite index type admits a
standard dilation `R : Matrix (ι × ι) (ι × ι) ℝ` that is unistochastic (and hence bi-stochastic).
-/
theorem exists_standardDilation_unistochastic
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) :
    ∃ R : Matrix (ι × ι) (ι × ι) ℝ, IsStandardDilation T R ∧ IsUnistochastic R := by
  let N := Fintype.card ι
  let σ : ι ≃ Fin N := Fintype.equivFin ι
  let T' : Matrix (Fin N) (Fin N) ℝ := T.reindex σ σ
  have hT' : IsLeftStochastic T' := by
    rw [isLeftStochastic_iff]
    refine ⟨fun a b ↦ hT.nonneg (σ.symm a) (σ.symm b), fun b ↦ ?_⟩
    simp only [T', Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [σ.symm.sum_comp fun i ↦ T i (σ.symm b)]
    exact hT.sum_col (σ.symm b)
  let H' := EuclideanSpace ℂ (Fin N)
  let e' := EuclideanSpace.basisFun (Fin N) ℂ
  let j₀ : ι := Classical.arbitrary ι
  let k₀ : Fin N := σ j₀
  obtain ⟨U_op, hU_tmul, _⟩ :=
    exists_unitary_dilation_of_kraus e' k₀ (isTracePreservingKraus_cyclicShiftKrausOp hT')
  let B : OrthonormalBasis (ι × ι) ℂ (H' ⊗[ℂ] H') :=
    (e'.tensorProduct e').reindex (σ.symm.prodCongr σ.symm)
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U ∈ Matrix.unitaryGroup (ι × ι) ℂ,
      U = LinearMap.toMatrix B.toBasis B.toBasis U_op.toLinearMap :=
    ⟨_, LinearIsometryEquiv.toMatrix_mem_unitaryGroup U_op B B, rfl⟩
  let R : Matrix (ι × ι) (ι × ι) ℝ := Matrix.of fun p q ↦ ‖U p q‖ ^ 2
  have hR_uni : IsUnistochastic R := ⟨U, hU_mem, rfl⟩
  have hR_bi : IsBiStochastic R := isBiStochastic_of_isUnistochastic hR_uni
  have hB_apply : ∀ m i : ι, B (m, i) = e' (σ m) ⊗ₜ[ℂ] e' (σ i) := fun m i ↦ by
    simp [B, OrthonormalBasis.reindex_apply, OrthonormalBasis.tensorProduct_apply]
  have hU_entry : ∀ m i n j : ι,
      U (m, i) (n, j) = ⟪e' (σ m) ⊗ₜ[ℂ] e' (σ i), U_op (e' (σ n) ⊗ₜ[ℂ] e' (σ j))⟫_ℂ :=
    fun m i n j ↦ by
      rw [hU_eq, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        B.repr_apply_apply, OrthonormalBasis.coe_toBasis, hB_apply m i, hB_apply n j]
      rfl
  refine ⟨R, ⟨hR_bi, j₀, fun m n ↦ ?_⟩, hR_uni⟩
  have hcol : ∀ i : ι,
      R (m, i) (n, j₀) = ‖⟪e' (σ m), cyclicShiftKrausOp T' (σ i) (e' (σ n))⟫_ℂ‖ ^ 2 := fun i ↦ by
    simp only [R, Matrix.of_apply, hU_entry m i n j₀]
    change ‖⟪e' (σ m) ⊗ₜ[ℂ] e' (σ i), U_op (e' (σ n) ⊗ₜ[ℂ] e' k₀)⟫_ℂ‖ ^ 2 = _
    rw [hU_tmul (e' (σ n)), inner_sum]
    have hsingle : (∑ k : Fin N,
        ⟪e' (σ m) ⊗ₜ[ℂ] e' (σ i), cyclicShiftKrausOp T' k (e' (σ n)) ⊗ₜ[ℂ] e' k⟫_ℂ) =
        ⟪e' (σ m), cyclicShiftKrausOp T' (σ i) (e' (σ n))⟫_ℂ := by
      refine (Finset.sum_eq_single (σ i) (fun k _ hk ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ (σ i)) hi)).trans ?_
      · rw [TensorProduct.inner_tmul, e'.inner_eq_zero hk.symm, mul_zero]
      · rw [TensorProduct.inner_tmul, e'.inner_eq_one, mul_one]
    rw [hsingle]
  simp_rw [hcol]
  rw [σ.sum_comp fun k ↦ ‖⟪e' (σ m), cyclicShiftKrausOp T' k (e' (σ n))⟫_ℂ‖ ^ 2]
  have hrec := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M (σ m) (σ n))
    (krausStochasticMatrix_cyclicShiftKrausOp hT'.nonneg)
  rw [krausStochasticMatrix_apply] at hrec
  simpa [T', e', Matrix.reindex_apply, Matrix.submatrix_apply] using hrec.symm

/-- Direct standard dilation of a matrix `T : Matrix ι ι ℝ` relative to a base index `j₀ : ι`:
`R (m, i) (n, j₀) = T m i * δ_{i, n}` and
`R (m, i) (n, j) = (N * (N - 1))⁻¹ * (1 - T m i)` for `j ≠ j₀`, where `N = Fintype.card ι`. -/
noncomputable def directStandardDilation [Fintype ι] [DecidableEq ι]
    (j₀ : ι) (T : Matrix ι ι ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun p q ↦
    if q.2 = j₀ then (if p.2 = q.1 then T p.1 p.2 else 0)
    else ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ * (1 - T p.1 p.2)

/-- Unfolding identity for `directStandardDilation`. -/
lemma directStandardDilation_def [Fintype ι] [DecidableEq ι]
    (j₀ : ι) (T : Matrix ι ι ℝ) :
    directStandardDilation j₀ T =
      Matrix.of fun p q ↦
        if q.2 = j₀ then (if p.2 = q.1 then T p.1 p.2 else 0)
        else ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ * (1 - T p.1 p.2) :=
  rfl

/-- Entrywise evaluation of `directStandardDilation`. -/
@[simp, grind =]
lemma directStandardDilation_apply [Fintype ι] [DecidableEq ι]
    (j₀ : ι) (T : Matrix ι ι ℝ) (m i n j : ι) :
    directStandardDilation j₀ T (m, i) (n, j) =
      if j = j₀ then (if i = n then T m i else 0)
      else ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ * (1 - T m i) :=
  rfl

/-- For any left-stochastic matrix `T : Matrix ι ι ℝ` and any base index `j₀ : ι`,
`directStandardDilation j₀ T` is a standard dilation of `T` (in particular, bi-stochastic). -/
theorem isStandardDilation_directStandardDilation [Fintype ι] [DecidableEq ι]
    (j₀ : ι) {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) :
    IsStandardDilation T (directStandardDilation j₀ T) := by
  have hcol_j0 : ∀ m n : ι, T m n = ∑ i : ι, directStandardDilation j₀ T (m, i) (n, j₀) := by
    intro m n
    simp only [directStandardDilation_apply, ↓reduceIte]
    exact ((Finset.sum_eq_single n (fun i _ hi ↦ ite_eq_right hi)
      (fun hn ↦ absurd (Finset.mem_univ n) hn)).trans (ite_eq_left rfl)).symm
  have hcard_ge_two_of_ne : ∀ {j : ι}, j ≠ j₀ → 2 ≤ Fintype.card ι := by
    intro j hj
    by_contra hlt
    have hle : Fintype.card ι ≤ 1 := by omega
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle
    exact hj (Subsingleton.elim j j₀)
  have hnonneg : ∀ p q : ι × ι, 0 ≤ directStandardDilation j₀ T p q := by
    rintro ⟨m, i⟩ ⟨n, j⟩
    rw [directStandardDilation_apply]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      split_ifs
      · exact hT.nonneg m i
      · exact le_rfl
    · simp only [hj, ↓reduceIte]
      have h2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr (hcard_ge_two_of_ne hj)
      have hdenom : 0 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by nlinarith
      exact mul_nonneg (inv_nonneg.mpr hdenom) (sub_nonneg.mpr (hT.le_one m i))
  have hsum_col : ∀ q : ι × ι, ∑ p : ι × ι, directStandardDilation j₀ T p q = 1 := by
    rintro ⟨n, j⟩
    rw [Fintype.sum_prod_type]
    by_cases hj : j = j₀
    · subst hj
      simp_rw [← hcol_j0 _ n]
      exact hT.sum_col n
    · have h2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr (hcard_ge_two_of_ne hj)
      let N : ℝ := (Fintype.card ι : ℝ)
      have hN0 : N ≠ 0 := by linarith
      have hN1 : N - 1 ≠ 0 := by linarith
      simp only [directStandardDilation_apply, hj, ↓reduceIte, ← Finset.mul_sum]
      have hTsum : ∑ m : ι, ∑ i : ι, T m i = N := by
        rw [Finset.sum_comm (f := fun m i ↦ T m i)]
        simp [hT.sum_col, N]
      have hsum1 : (∑ m : ι, ∑ i : ι, (1 - T m i)) = N * N - N := by
        calc (∑ m : ι, ∑ i : ι, (1 - T m i))
            = ∑ m : ι, ((∑ _i : ι, (1 : ℝ)) - ∑ i : ι, T m i) :=
              Finset.sum_congr rfl fun m _ ↦
                Finset.sum_sub_distrib (f := fun _ : ι ↦ (1 : ℝ)) (g := fun i : ι ↦ T m i)
          _ = ∑ m : ι, (N - ∑ i : ι, T m i) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          _ = (∑ _m : ι, N) - ∑ m : ι, ∑ i : ι, T m i :=
              Finset.sum_sub_distrib (f := fun _ : ι ↦ N) (g := fun m : ι ↦ ∑ i : ι, T m i)
          _ = N * N - N := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hTsum]
      change (N * (N - 1))⁻¹ * (∑ m : ι, ∑ i : ι, (1 - T m i)) = 1
      rw [hsum1]
      field_simp
  have hsum_row : ∀ p : ι × ι, ∑ q : ι × ι, directStandardDilation j₀ T p q = 1 := by
    rintro ⟨m, i⟩
    rw [Fintype.sum_prod_type_right, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hfirst : ∑ n : ι, directStandardDilation j₀ T (m, i) (n, j₀) = T m i := by
      simp only [directStandardDilation_apply, ↓reduceIte]
      refine (Finset.sum_eq_single i (fun n _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hn)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      simp
    rw [hfirst]
    by_cases hcard1 : Fintype.card ι = 1
    · have herase : Finset.univ.erase j₀ = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, hcard1]
      rw [herase, Finset.sum_empty, add_zero]
      have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      rw [← hT.sum_col i, Fintype.sum_subsingleton _ m]
    · have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j₀⟩
      have h2 : (2 : ℝ) ≤ Fintype.card ι := by
        have h2nat : 2 ≤ Fintype.card ι := by omega
        exact Nat.ofNat_le_cast.mpr h2nat
      let N : ℝ := (Fintype.card ι : ℝ)
      have hN0 : N ≠ 0 := by linarith
      have hN1 : N - 1 ≠ 0 := by linarith
      have hsecond :
          ∑ j ∈ Finset.univ.erase j₀, ∑ n : ι, directStandardDilation j₀ T (m, i) (n, j) =
            1 - T m i := by
        have hterm : ∀ j ∈ Finset.univ.erase j₀,
            ∑ n : ι, directStandardDilation j₀ T (m, i) (n, j) =
              N * ((N * (N - 1))⁻¹ * (1 - T m i)) := by
          intro j hj
          have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          simp [directStandardDilation_apply, hj_ne, N]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, nsmul_eq_mul,
          Nat.cast_sub hcard_pos, Nat.cast_one]
        change (N - 1) * (N * ((N * (N - 1))⁻¹ * (1 - T m i))) = 1 - T m i
        field_simp
      rw [hsecond, add_sub_cancel]
  refine ⟨?_, j₀, hcol_j0⟩
  rw [isBiStochastic_iff]
  exact ⟨hnonneg, hsum_col, hsum_row⟩

end StochasticMatrixDilations

end Papers.arxiv_2106_03513

end
