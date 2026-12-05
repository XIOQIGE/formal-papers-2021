module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudam Surasinghe, Erik M. Bollt,
   "Randomized Projection Learning Method for Dynamic Mode Decomposition", arXiv:2110.01718 (v1),
   https://arxiv.org/abs/2110.01718, DOI: https://doi.org/10.3390/math9212803. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The Koopman Operator and Spectral Mode Decomposition

Formalization of the Koopman operator framework for discrete-time dynamical systems
`x_{n+1} = S(x_n)` (`arXiv:2110.01718v1`, Section 2.1):

1. **Koopman composition operator (`koopmanOperator`)**: the `𝕜`-linear endomorphism
   `ψ ↦ ψ ∘ S` on observable functions `M → E`, together with evaluation, identity,
   contravariant composition, iteration (`(koopmanOperator 𝕜 S ^ n) ψ x = ψ (S^[n] x)`), and
   linearity on linear combinations.
2. **Invariant-subspace restriction (`koopmanRestrict`)**: restriction of the Koopman operator
   to an `S`-invariant observable submodule `ℱ : Submodule 𝕜 (M → E)`.
3. **Koopman eigenpairs (`IsKoopmanEigenpair`)**: nonzero observables `ψ` satisfying
   `koopmanOperator 𝕜 S ψ = lam • ψ`, their eigenvalue-power action along forward orbits
   `S^[n] x`, multiplicative closure for scalar-valued eigenfunctions, and equivalence with
   `Module.End.HasEigenvector`.
4. **Spectral Koopman mode decomposition**: finite (`Fin r`) and infinite (`HasSum` and `tsum`)
   mode expansions `g (S^[n] x₀) = ∑ i, (lam i ^ n * ψ i x₀) • φ i`.
5. **Erratum and non-vacuity witnesses**: an explicit witness for the off-by-one exponent in the
   paper's expansion of `g(x_{n+1})`, and distinct nontrivial Koopman eigenpairs for `x ↦ 2 * x`.

## Main declarations

- `Papers.arxiv_2110_01718.koopmanOperator`
- `Papers.arxiv_2110_01718.koopmanRestrict`
- `Papers.arxiv_2110_01718.IsKoopmanEigenpair`
- `Papers.arxiv_2110_01718.koopman_mode_expansion_fin`
- `Papers.arxiv_2110_01718.hasSum_koopman_mode_expansion`
- `Papers.arxiv_2110_01718.tsum_koopman_mode_expansion`
- `Papers.arxiv_2110_01718.erratum_koopman_expansion_index_shift`
- `Papers.arxiv_2110_01718.exists_nontrivial_koopmanEigenpair`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.01718v1`, Section 2.1,
Figure 1):

- Eq. (1), Definition 1, Figure 1:
  `koopmanOperator`, `koopmanRestrict`, `koopmanOperator_linearComb`, `koopmanOperator_pow_apply`.
- Eq. (4): `IsKoopmanEigenpair`, `IsKoopmanEigenpair.iterate_apply`,
  `isKoopmanEigenpair_iff_hasEigenvector`.
- Eq. (5): `koopman_mode_expansion_fin`, `hasSum_koopman_mode_expansion`,
  `tsum_koopman_mode_expansion`.

## Formalization notes

- For `x_{n+1} = S(x_n)` (Eq. (1)), `x_{n+1} = S^[n + 1] x₀` yields eigenvalue
  factor `lam i ^ (n + 1)` rather than `lam i ^ n` as printed in Eq. (6)
  for `g(x_{n+1})`; witnessed by `erratum_koopman_expansion_index_shift`.
-/

public section

namespace Papers.arxiv_2110_01718

/-! ### 1. Koopman composition operator on observables -/

section KoopmanOperator

variable (𝕜 : Type*) {M E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- The **Koopman operator** associated with a discrete-time state map `S : M → M`, acting on
`E`-valued observables `M → E` by precomposition `ψ ↦ ψ ∘ S` as a `𝕜`-linear endomorphism. -/
def koopmanOperator (S : M → M) : (M → E) →ₗ[𝕜] (M → E) :=
  LinearMap.funLeft 𝕜 E S

/-- Definitional unfolding of `koopmanOperator` as `LinearMap.funLeft`. -/
theorem koopmanOperator_def (S : M → M) :
    koopmanOperator 𝕜 (E := E) S = LinearMap.funLeft 𝕜 E S := by
  rfl

/-- Application of `koopmanOperator 𝕜 S` to an observable `ψ` equals precomposition `ψ ∘ S`. -/
theorem koopmanOperator_eq_comp (S : M → M) (ψ : M → E) :
    koopmanOperator 𝕜 S ψ = ψ ∘ S := by
  rfl

/-- Pointwise evaluation of the Koopman operator: `(koopmanOperator 𝕜 S ψ) x = ψ (S x)`. -/
@[simp, grind =]
theorem koopmanOperator_apply (S : M → M) (ψ : M → E) (x : M) :
    koopmanOperator 𝕜 S ψ x = ψ (S x) := by
  rfl

/-- The Koopman operator of the identity map is the identity linear map on observables. -/
@[simp, grind =]
theorem koopmanOperator_id :
    koopmanOperator 𝕜 (id : M → M) = (LinearMap.id : (M → E) →ₗ[𝕜] (M → E)) := by
  rfl

/-- Contravariant functoriality of the Koopman operator under composition of state maps. -/
theorem koopmanOperator_comp (S₁ S₂ : M → M) :
    koopmanOperator 𝕜 (E := E) (S₁ ∘ S₂) =
      (koopmanOperator 𝕜 S₂).comp (koopmanOperator 𝕜 S₁) := by
  rfl

/-- Explicit `𝕜`-linearity of the Koopman operator on linear combinations `a • ψ₁ + b • ψ₂`. -/
theorem koopmanOperator_linearComb (S : M → M) (a b : 𝕜) (ψ₁ ψ₂ : M → E) :
    koopmanOperator 𝕜 S (a • ψ₁ + b • ψ₂) =
      a • koopmanOperator 𝕜 S ψ₁ + b • koopmanOperator 𝕜 S ψ₂ := by
  simp only [map_add, map_smul]

/-- The `n`-th power of `koopmanOperator 𝕜 S` equals the Koopman operator of `S^[n]`. -/
theorem koopmanOperator_pow_eq (S : M → M) (n : ℕ) :
    (koopmanOperator 𝕜 (E := E) S) ^ n = koopmanOperator 𝕜 (S^[n]) := by
  induction n with
  | zero =>
    rw [pow_zero, Function.iterate_zero, Module.End.one_eq_id, koopmanOperator_id]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ih, ← koopmanOperator_comp, ← Function.iterate_succ]

/-- Iterated action of `koopmanOperator 𝕜 S` along forward trajectories `S^[n] x`. -/
theorem koopmanOperator_pow_apply (S : M → M) (n : ℕ) (ψ : M → E) (x : M) :
    ((koopmanOperator 𝕜 S) ^ n) ψ x = ψ (S^[n] x) := by
  rw [koopmanOperator_pow_eq, koopmanOperator_apply]

end KoopmanOperator

/-! ### 2. Restriction to invariant observable subspaces -/

section KoopmanRestrict

variable (𝕜 : Type*) {M E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Restriction of the Koopman operator `koopmanOperator 𝕜 S` to an `S`-invariant observable
submodule `ℱ : Submodule 𝕜 (M → E)`. -/
def koopmanRestrict (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) : ℱ →ₗ[𝕜] ℱ where
  toFun ψ := ⟨ψ.1 ∘ S, hℱ ψ.1 ψ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Characterization of `koopmanRestrict` as `LinearMap.restrict` of `koopmanOperator`. -/
theorem koopmanRestrict_def (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) :
    koopmanRestrict 𝕜 S ℱ hℱ =
      (koopmanOperator 𝕜 S).restrict
        (fun ψ hψ ↦ (koopmanOperator_eq_comp 𝕜 S ψ).symm ▸ hℱ ψ hψ) := by
  ext ψ x
  rfl

/-- Underlying observable function of `koopmanRestrict 𝕜 S ℱ hℱ ψ`. -/
theorem koopmanRestrict_coe (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) (ψ : ℱ) :
    (koopmanRestrict 𝕜 S ℱ hℱ ψ : M → E) = (ψ : M → E) ∘ S := by
  rfl

/-- Pointwise evaluation of the restricted Koopman operator on `ℱ`. -/
@[simp, grind =]
theorem koopmanRestrict_apply (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) (ψ : ℱ) (x : M) :
    (koopmanRestrict 𝕜 S ℱ hℱ ψ : M → E) x = (ψ : M → E) (S x) := by
  rfl

/-- Compatibility of `koopmanRestrict` with the ambient inclusion `ℱ.subtype`. -/
theorem subtype_comp_koopmanRestrict (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) :
    ℱ.subtype.comp (koopmanRestrict 𝕜 S ℱ hℱ) = (koopmanOperator 𝕜 S).domRestrict ℱ := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    koopmanRestrict_apply, LinearMap.domRestrict_apply, koopmanOperator_apply]

/-- Iterated pointwise evaluation of `koopmanRestrict` along forward trajectories `S^[n] x`. -/
theorem koopmanRestrict_pow_apply (S : M → M) (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ S ∈ ℱ) (n : ℕ) (ψ : ℱ) (x : M) :
    ((koopmanRestrict 𝕜 S ℱ hℱ ^ n) ψ : M → E) x = (ψ : M → E) (S^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, koopmanRestrict_apply, ih,
      ← Function.iterate_succ_apply]

/-- Restricting the Koopman operator of `id` to an observable submodule gives `LinearMap.id`. -/
@[simp, grind =]
theorem koopmanRestrict_id (ℱ : Submodule 𝕜 (M → E))
    (hℱ : ∀ ψ ∈ ℱ, ψ ∘ id ∈ ℱ) :
    koopmanRestrict 𝕜 id ℱ hℱ = LinearMap.id := by
  ext ψ x
  rfl

/-- Contravariant composition law for `koopmanRestrict` on an invariant submodule `ℱ`. -/
theorem koopmanRestrict_comp {S₁ S₂ : M → M} {ℱ : Submodule 𝕜 (M → E)}
    (h₁ : ∀ ψ ∈ ℱ, ψ ∘ S₁ ∈ ℱ) (h₂ : ∀ ψ ∈ ℱ, ψ ∘ S₂ ∈ ℱ)
    (h₁₂ : ∀ ψ ∈ ℱ, ψ ∘ (S₁ ∘ S₂) ∈ ℱ) :
    koopmanRestrict 𝕜 (S₁ ∘ S₂) ℱ h₁₂ =
      (koopmanRestrict 𝕜 S₂ ℱ h₂).comp (koopmanRestrict 𝕜 S₁ ℱ h₁) := by
  ext ψ x
  rfl

end KoopmanRestrict

/-! ### 3. Koopman eigenpairs and spectral action -/

section KoopmanEigenpair

section Semiring

variable (𝕜 : Type*) {M E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A pair `(lam, ψ)` is a **Koopman eigenpair** for `S : M → M` if `ψ : M → E` is a nonzero
observable satisfying `koopmanOperator 𝕜 S ψ = lam • ψ`. -/
def IsKoopmanEigenpair (S : M → M) (lam : 𝕜) (ψ : M → E) : Prop :=
  ψ ≠ 0 ∧ koopmanOperator 𝕜 S ψ = lam • ψ

/-- Definitional equality unfolding `IsKoopmanEigenpair`. -/
theorem isKoopmanEigenpair_def (S : M → M) (lam : 𝕜) (ψ : M → E) :
    IsKoopmanEigenpair 𝕜 S lam ψ = (ψ ≠ 0 ∧ koopmanOperator 𝕜 S ψ = lam • ψ) := by
  rfl

/-- Logical characterization of `IsKoopmanEigenpair`. -/
@[simp, grind =]
theorem isKoopmanEigenpair_iff (S : M → M) (lam : 𝕜) (ψ : M → E) :
    IsKoopmanEigenpair 𝕜 S lam ψ ↔ ψ ≠ 0 ∧ koopmanOperator 𝕜 S ψ = lam • ψ :=
  Iff.rfl

variable {𝕜}

/-- Any Koopman eigenfunction is nonzero. -/
theorem IsKoopmanEigenpair.ne_zero {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) : ψ ≠ 0 :=
  h.1

/-- Eigenvalue equation `koopmanOperator 𝕜 S ψ = lam • ψ` for a Koopman eigenpair. -/
theorem IsKoopmanEigenpair.eq_smul {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) : koopmanOperator 𝕜 S ψ = lam • ψ :=
  h.2

/-- Pointwise eigenpair equation `ψ (S x) = lam • ψ x`. -/
theorem IsKoopmanEigenpair.comp_apply {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) (x : M) : ψ (S x) = lam • ψ x := by
  simpa [koopmanOperator_apply] using congrFun h.2 x

/-- Evaluating an observable satisfying `koopmanOperator 𝕜 S ψ = lam • ψ` along the `n`-th
forward iterate `S^[n] x` scales `ψ x` by `lam ^ n`. -/
theorem koopmanOperator_eq_smul_iterate_apply {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : koopmanOperator 𝕜 S ψ = lam • ψ) (n : ℕ) (x : M) :
    ψ (S^[n] x) = lam ^ n • ψ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ψ (S (S^[n] x)) = lam • ψ (S^[n] x) := by
      simpa [koopmanOperator_apply] using congrFun h (S^[n] x)
    rw [Function.iterate_succ_apply', hstep, ih, smul_smul, pow_succ']

/-- Iterated pointwise eigenpair equation `ψ (S^[n] x) = lam ^ n • ψ x`. -/
theorem IsKoopmanEigenpair.iterate_apply {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) (n : ℕ) (x : M) : ψ (S^[n] x) = lam ^ n • ψ x :=
  koopmanOperator_eq_smul_iterate_apply h.2 n x

/-- If `(lam, ψ)` is a Koopman eigenpair for `S`, then `(lam ^ n, ψ)` is a Koopman eigenpair for
the `n`-th iterate `S^[n]`. -/
theorem IsKoopmanEigenpair.iterate {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) (n : ℕ) :
    IsKoopmanEigenpair 𝕜 (S^[n]) (lam ^ n) ψ := by
  refine ⟨h.ne_zero, ?_⟩
  ext x
  simpa [koopmanOperator_apply] using h.iterate_apply n x

end Semiring

section CommSemiring

variable {𝕜 M : Type*} [CommSemiring 𝕜]

/-- Pointwise products of scalar-valued eigenfunctions of `koopmanOperator 𝕜 S` scale by the
product of their eigenvalues. -/
theorem koopmanOperator_eq_smul_mul {S : M → M} {lam₁ lam₂ : 𝕜} {ψ₁ ψ₂ : M → 𝕜}
    (h₁ : koopmanOperator 𝕜 S ψ₁ = lam₁ • ψ₁)
    (h₂ : koopmanOperator 𝕜 S ψ₂ = lam₂ • ψ₂) :
    koopmanOperator 𝕜 S (ψ₁ * ψ₂) = (lam₁ * lam₂) • (ψ₁ * ψ₂) := by
  ext x
  have hx₁ : ψ₁ (S x) = lam₁ * ψ₁ x := by
    simpa [koopmanOperator_apply] using congrFun h₁ x
  have hx₂ : ψ₂ (S x) = lam₂ * ψ₂ x := by
    simpa [koopmanOperator_apply] using congrFun h₂ x
  simp only [koopmanOperator_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hx₁, hx₂]
  ring

end CommSemiring

section CommRing

variable {𝕜 M E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Equivalence between `IsKoopmanEigenpair 𝕜 S lam ψ` and Mathlib's
`Module.End.HasEigenvector` for `koopmanOperator 𝕜 S`. -/
theorem isKoopmanEigenpair_iff_hasEigenvector {S : M → M} {lam : 𝕜} {ψ : M → E} :
    IsKoopmanEigenpair 𝕜 S lam ψ ↔
      Module.End.HasEigenvector (koopmanOperator 𝕜 S) lam ψ := by
  rw [isKoopmanEigenpair_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    and_comm]

/-- A Koopman eigenpair yields an eigenvalue of `koopmanOperator 𝕜 S` in the sense of
`Module.End.HasEigenvalue`. -/
theorem IsKoopmanEigenpair.hasEigenvalue {S : M → M} {lam : 𝕜} {ψ : M → E}
    (h : IsKoopmanEigenpair 𝕜 S lam ψ) :
    Module.End.HasEigenvalue (koopmanOperator 𝕜 (E := E) S) lam :=
  Module.End.hasEigenvalue_of_hasEigenvector (isKoopmanEigenpair_iff_hasEigenvector.mp h)

end CommRing

end KoopmanEigenpair

/-! ### 4. Spectral Koopman mode decomposition -/

section ModeDecomposition

variable {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]

/-- **Finite Koopman mode decomposition**: if a vector-valued observable `g : M → V` expands
pointwise as `∑ i : Fin r, (ψ i x) • φ i` in eigenfunctions of `koopmanOperator 𝕜 S` with
eigenvalues `lam i`, then at time step `n` its value along `S^[n] x₀` is
`∑ i : Fin r, (lam i ^ n * ψ i x₀) • φ i`. -/
theorem koopman_mode_expansion_fin {r : ℕ} {S : M → M} {g : M → V} {ψ : Fin r → M → 𝕜}
    {φ : Fin r → V} {lam : Fin r → 𝕜}
    (hg : ∀ x, g x = ∑ i : Fin r, (ψ i x) • φ i)
    (hψ : ∀ i, koopmanOperator 𝕜 S (ψ i) = lam i • ψ i)
    (n : ℕ) (x₀ : M) :
    g (S^[n] x₀) = ∑ i : Fin r, (lam i ^ n * ψ i x₀) • φ i := by
  rw [hg (S^[n] x₀)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [koopmanOperator_eq_smul_iterate_apply (hψ i) n x₀, smul_eq_mul]

/-- **Countably infinite Koopman mode decomposition** (`HasSum` form): if `g x` is the
unconditional sum of `ψ i x • φ i` over `i : ℕ` where each `ψ i` satisfies
`koopmanOperator 𝕜 S (ψ i) = lam i • ψ i`, then `g (S^[n] x₀)` is the unconditional sum of
`(lam i ^ n * ψ i x₀) • φ i`. -/
theorem hasSum_koopman_mode_expansion [TopologicalSpace V] {S : M → M} {g : M → V}
    {ψ : ℕ → M → 𝕜} {φ : ℕ → V} {lam : ℕ → 𝕜}
    (hg : ∀ x, HasSum (fun i : ℕ ↦ ψ i x • φ i) (g x))
    (hψ : ∀ i, koopmanOperator 𝕜 S (ψ i) = lam i • ψ i)
    (n : ℕ) (x₀ : M) :
    HasSum (fun i : ℕ ↦ (lam i ^ n * ψ i x₀) • φ i) (g (S^[n] x₀)) := by
  refine (hg (S^[n] x₀)).congr_fun fun i ↦ ?_
  rw [koopmanOperator_eq_smul_iterate_apply (hψ i) n x₀, smul_eq_mul]

/-- **Countably infinite Koopman mode decomposition** (`tsum` form): under Hausdorff separation
and the `HasSum` expansion hypothesis, `g (S^[n] x₀) = ∑' i : ℕ, (lam i ^ n * ψ i x₀) • φ i`.
-/
theorem tsum_koopman_mode_expansion [TopologicalSpace V] [T2Space V] {S : M → M} {g : M → V}
    {ψ : ℕ → M → 𝕜} {φ : ℕ → V} {lam : ℕ → 𝕜}
    (hg : ∀ x, HasSum (fun i : ℕ ↦ ψ i x • φ i) (g x))
    (hψ : ∀ i, koopmanOperator 𝕜 S (ψ i) = lam i • ψ i)
    (n : ℕ) (x₀ : M) :
    g (S^[n] x₀) = ∑' i : ℕ, (lam i ^ n * ψ i x₀) • φ i :=
  (hasSum_koopman_mode_expansion hg hψ n x₀).tsum_eq.symm

end ModeDecomposition

/-! ### 5. Erratum and non-vacuity witnesses -/

section Witnesses

/-- Counterexample to the off-by-one exponent in the paper's discrete-time Koopman mode
expansion for `g(x_{n+1})`: taking `S x = 2 * x`, `ψ = id`, `lam = 2`, `φ = 1`, `g x = ψ x • φ`,
and `x₀ = 1`, `(S, lam, ψ)` is a valid Koopman eigenpair satisfying
`g (S^[0 + 1] x₀) = 2 = (lam ^ (0 + 1) * ψ x₀) • φ`, whereas the unshifted formula
`(lam ^ 0 * ψ x₀) • φ` evaluates to `1 ≠ 2`. -/
theorem erratum_koopman_expansion_index_shift :
    let S : ℝ → ℝ := fun x ↦ 2 * x
    let ψ : ℝ → ℝ := id
    let lam : ℝ := 2
    let φ : ℝ := 1
    let g : ℝ → ℝ := fun x ↦ ψ x • φ
    let x₀ : ℝ := 1
    IsKoopmanEigenpair ℝ S lam ψ ∧
      g (S^[0 + 1] x₀) = (lam ^ (0 + 1) * ψ x₀) • φ ∧
      g (S^[0 + 1] x₀) = 2 ∧
      (lam ^ 0 * ψ x₀) • φ = 1 ∧
      g (S^[0 + 1] x₀) ≠ (lam ^ 0 * ψ x₀) • φ := by
  intro S ψ lam φ g x₀
  have heig : IsKoopmanEigenpair ℝ S lam ψ := by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun h0 1
      simp only [ψ, id_eq, Pi.zero_apply, one_ne_zero] at h1
    · ext x
      simp [koopmanOperator_apply, S, ψ, lam]
  have hcor : g (S^[0 + 1] x₀) = (lam ^ (0 + 1) * ψ x₀) • φ := by
    simp [g, S, ψ, φ, lam, x₀]
  have htrue : g (S^[0 + 1] x₀) = 2 := by
    simp [g, S, ψ, φ, x₀]
  have hshift : (lam ^ 0 * ψ x₀) • φ = 1 := by
    simp [lam, ψ, φ, x₀]
  have hne : g (S^[0 + 1] x₀) ≠ (lam ^ 0 * ψ x₀) • φ := by
    rw [htrue, hshift]
    norm_num
  exact ⟨heig, hcor, htrue, hshift, hne⟩

/-- Non-vacuity witness exhibiting two distinct nontrivial Koopman eigenpairs for the doubling map
`S x = 2 * x` on `ℝ`: `ψ₁ x = x` with eigenvalue `2` and `ψ₂ x = x ^ 2` with eigenvalue `4`. -/
theorem exists_nontrivial_koopmanEigenpair :
    ∃ (S : ℝ → ℝ) (lam₁ lam₂ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ),
      IsKoopmanEigenpair ℝ S lam₁ ψ₁ ∧
      IsKoopmanEigenpair ℝ S lam₂ ψ₂ ∧
      lam₁ ≠ lam₂ ∧
      ψ₁ ≠ ψ₂ := by
  refine ⟨fun x ↦ 2 * x, 2, 4, fun x ↦ x, fun x ↦ x ^ 2, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun h0 1
      simp only [Pi.zero_apply, one_ne_zero] at h1
    · ext x
      simp [koopmanOperator_apply]
  · refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun h0 1
      simp only [Pi.zero_apply, one_pow, one_ne_zero] at h1
    · ext x
      simp only [koopmanOperator_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · norm_num
  · intro h
    have h2 := congrFun h 2
    norm_num at h2

/-- Non-vacuity witness for `koopmanRestrict` and `koopman_mode_expansion_fin` on an invariant
two-dimensional polynomial submodule for `S x = 2 * x`, showing a nontrivial mode expansion
`g (S^[n] x₀) = 2 ^ n * x₀ + 4 ^ n * x₀ ^ 2`. -/
theorem exists_nontrivial_koopmanRestrict_and_expansion :
    let S : ℝ → ℝ := fun x ↦ 2 * x
    let ψ : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ x ^ 2]
    let lam : Fin 2 → ℝ := ![2, 4]
    let ℱ : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range ψ)
    ∃ (hℱ : ∀ f ∈ ℱ, f ∘ S ∈ ℱ),
      koopmanRestrict ℝ S ℱ hℱ ≠ LinearMap.id ∧
      ∀ n : ℕ, ∀ x₀ : ℝ,
        (ψ 0 (S^[n] x₀) + ψ 1 (S^[n] x₀)) = lam 0 ^ n * x₀ + lam 1 ^ n * x₀ ^ 2 := by
  intro S ψ lam ℱ
  have hψ0 : koopmanOperator ℝ S (ψ 0) = lam 0 • ψ 0 := by
    ext x
    simp [koopmanOperator_apply, S, ψ, lam]
  have hψ1 : koopmanOperator ℝ S (ψ 1) = lam 1 • ψ 1 := by
    ext x
    simp only [koopmanOperator_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul, S, ψ, lam]
    ring
  have hℱ : ∀ f ∈ ℱ, f ∘ S ∈ ℱ := by
    intro f hf
    rw [← koopmanOperator_eq_comp ℝ S f]
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · exact (hψ0 ▸ ℱ.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      · exact (hψ1 ▸ ℱ.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    | zero => simp [ℱ.zero_mem]
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ℱ.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact ℱ.smul_mem a hx
  refine ⟨hℱ, fun hid ↦ ?_, fun n x₀ ↦ ?_⟩
  · have hmem : ψ 0 ∈ ℱ := Submodule.subset_span ⟨0, rfl⟩
    have hid0 := congrArg (fun f : ℱ ↦ (f : ℝ → ℝ) 1)
      (LinearMap.congr_fun hid ⟨ψ 0, hmem⟩)
    simp only [koopmanRestrict_apply, LinearMap.id_coe, id_eq, S, ψ, Matrix.cons_val_zero,
      mul_one] at hid0
    linarith
  · have hsum : (fun x ↦ ψ 0 x + ψ 1 x) (S^[n] x₀) =
        ∑ i : Fin 2, (lam i ^ n * ψ i x₀) • (1 : ℝ) :=
      koopman_mode_expansion_fin (𝕜 := ℝ) (V := ℝ) (r := 2) (S := S)
        (g := fun x ↦ ψ 0 x + ψ 1 x) (ψ := ψ) (φ := fun _ ↦ (1 : ℝ)) (lam := lam)
        (fun x ↦ by simp [Fin.sum_univ_two])
        (Fin.forall_fin_two.mpr ⟨hψ0, hψ1⟩) n x₀
    simpa [Fin.sum_univ_two, ψ] using hsum

end Witnesses

end Papers.arxiv_2110_01718
