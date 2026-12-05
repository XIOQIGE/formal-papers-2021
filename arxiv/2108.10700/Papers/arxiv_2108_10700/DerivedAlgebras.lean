module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Scalar actions in Lean's
   mathlib", arXiv:2108.10700 (v1), https://arxiv.org/abs/2108.10700. Original paper copyright (c)
   2021 by the paper's authors ("Copyright (c) by the paper's authors. Use permitted under
   Creative Commons License Attribution 4.0 International (CC BY 4.0)."), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Hom
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Submonoid.Center
public import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis

/-!
# Derived Scalar Actions, Compatibility Typeclasses, and Generalized Algebras

This module formalizes the mathematical content of Eric Wieser, *Scalar actions in Lean's
mathlib* (`arXiv:2108.10700v1`), covering derived coordinatewise and functorial scalar actions,
compatibility typeclasses (`IsScalarTower` and `SMulCommClass`) for types ingraining a preferred
scalar action, and the reformulation of associative algebras that extends to non-unital algebras
and monoid scalar actions under standard Lean axioms.

## Main declarations

### Coordinatewise and chained derived actions
* `Papers.arxiv_2108_10700.directFunctionSMul`,
  `Papers.arxiv_2108_10700.directFunctionSMul_def`,
  `Papers.arxiv_2108_10700.directFunctionSMul_apply`: direct coordinatewise multiplication
  action of `α` on `ι → α`.
* `Papers.arxiv_2108_10700.directFunctionModule`,
  `Papers.arxiv_2108_10700.directFunctionModule_def`: direct `α`-module structure on `ι → α`
  from a semiring `α`.
* `Papers.arxiv_2108_10700.finThreeReal_smul_apply`: specialization to the concrete Euclidean
  coordinate vector space `Fin 3 → ℝ`.
* `Papers.arxiv_2108_10700.directFunctionSMul_eq_piSMul`,
  `Papers.arxiv_2108_10700.directFunctionModule_eq_piModule`: definitional recovery of the
  direct coordinatewise instances from Mathlib's chained `Pi` instances combined with left
  multiplication.
* `Papers.arxiv_2108_10700.matrixFn_smul_apply`,
  `Papers.arxiv_2108_10700.matrixFn_module_linear`,
  `Papers.arxiv_2108_10700.vectorOfMatrixFn_smul_apply`,
  `Papers.arxiv_2108_10700.vectorOfMatrixFn_module_linear`: recursive typeclass chaining to
  function-represented matrices `ι₁ → ι₂ → R` and vectors of matrices `ι₀ → ι₁ → ι₂ → R`.
* `Papers.arxiv_2108_10700.pointwise_set_smul_mem_iff`,
  `Papers.arxiv_2108_10700.pointwise_set_mulAction_orbit`,
  `Papers.arxiv_2108_10700.prod_module_smul_fst_snd`,
  `Papers.arxiv_2108_10700.polynomial_smul_coeff_and_eval`,
  `Papers.arxiv_2108_10700.addMonoidHom_smul_apply_and_map_add`: derived actions on sets,
  products, polynomials, and bundled additive homomorphisms.

### Compatibility typeclasses (`IsScalarTower` and `SMulCommClass`)
* `Papers.arxiv_2108_10700.exists_smul_not_preserve_addMonoidHom`: explicit witness showing a
  bare `SMul` on the codomain need not preserve additivity of `ℤ →+ ℤ`.
* `Papers.arxiv_2108_10700.exists_noncomm_linearMap_smul_not_comm`: explicit `2 × 2` integer
  matrix counterexample showing the `map_smul'` obligation for `SMul α (M →ₗ[R] N)` fails without
  scalar commutativity over a non-commutative ring `R`.
* `Papers.arxiv_2108_10700.linearMap_commSemiring_smul_comm_proof`,
  `Papers.arxiv_2108_10700.linearMap_commSemiring_smul_apply`: commutative-base resolution of
  the linear-map scalar action.
* `Papers.arxiv_2108_10700.smulCommClass_of_algebra_of_isScalarTower`,
  `Papers.arxiv_2108_10700.linearMap_algebra_isScalarTower_smul_apply`,
  `Papers.arxiv_2108_10700.matrixInt_not_mul_comm`,
  `Papers.arxiv_2108_10700.matrixInt_linearMap_int_smul_apply`: derivation of
  `SMulCommClass α R N` from `Algebra α R` and `IsScalarTower α R N`, inducing
  `Module α (M →ₗ[R] N)` and instantiated non-vacuously on `α = ℤ` and
  `R = Matrix (Fin 2) (Fin 2) ℤ`.
* `Papers.arxiv_2108_10700.linearMapSMulOfSMulCommClass`,
  `Papers.arxiv_2108_10700.linearMapSMulOfSMulCommClass_apply`,
  `Papers.arxiv_2108_10700.linearMap_distribMulAction_smul_apply`,
  `Papers.arxiv_2108_10700.submodule_pointwise_smul_mem_iff`: direct `SMulCommClass` actions on
  `M →ₗ[R] N` and `Submodule R N`.
* `Papers.arxiv_2108_10700.polynomial_smul_comm_coeff`,
  `Papers.arxiv_2108_10700.prod_smul_comm_eq`,
  `Papers.arxiv_2108_10700.nsmul_smul_comm_eq`,
  `Papers.arxiv_2108_10700.zsmul_smul_comm_eq`: `SMulCommClass` propagation for polynomials,
  products, and `ℕ`/`ℤ` repeated-addition actions.

### Algebras and not-quite-algebras
* `Papers.arxiv_2108_10700.isScalarTower_self_iff_smul_mul_assoc`,
  `Papers.arxiv_2108_10700.smulCommClass_self_iff_mul_smul_comm`: equivalence of
  `IsScalarTower R A A` and `SMulCommClass R A A` with the bilinear algebra identities
  `(r • x) * y = r • (x * y)` and `x * (r • y) = r • (x * y)`.
* `Papers.arxiv_2108_10700.algebraEquivModuleTowerComm`,
  `Papers.arxiv_2108_10700.algebraEquivModuleTowerComm_def`,
  `Papers.arxiv_2108_10700.algebraEquivModuleTowerComm_apply_coe`,
  `Papers.arxiv_2108_10700.algebraEquivModuleTowerComm_symm_algebraMap`,
  `Papers.arxiv_2108_10700.algebraEquivModuleTowerComm_symm_smul`,
  `Papers.arxiv_2108_10700.matrixInt_algebraEquiv_roundtrip`: canonical bijection between
  `Algebra R A` structures and `Module R A` structures satisfying `IsScalarTower R A A` and
  `SMulCommClass R A A`, instantiated on `Matrix (Fin 2) (Fin 2) ℤ`.
* `Papers.arxiv_2108_10700.nonUnitalAlgebra_smul_mul_smul`,
  `Papers.arxiv_2108_10700.magmaAlgebraLiftEquiv`,
  `Papers.arxiv_2108_10700.magmaAlgebraLiftEquiv_def`,
  `Papers.arxiv_2108_10700.magmaAlgebraLiftEquiv_apply_single`,
  `Papers.arxiv_2108_10700.magmaAlgebraLiftEquiv_symm_apply`: non-unital algebra bilinearity
  and the magma-algebra universal property `(G →ₙ* A) ≃ (MonoidAlgebra R G →ₙₐ[R] A)`.
* `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing`,
  `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing_def`,
  `Papers.arxiv_2108_10700.mem_evenMatrixNonUnitalRing_iff`,
  `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing_no_left_identity`,
  `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing_no_right_identity`,
  `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing_noncomm`,
  `Papers.arxiv_2108_10700.evenMatrixNonUnitalRing_int_nonUnitalAlgebra`: concrete genuinely
  non-unital, non-commutative ring of `2 × 2` even-entry integer matrices inhabiting the
  non-unital `ℤ`-algebra typeclass bundle.
* `Papers.arxiv_2108_10700.monoidAlgebraAction_smul_one_mul`,
  `Papers.arxiv_2108_10700.monoidAlgebraAction_mul_smul_one`,
  `Papers.arxiv_2108_10700.monoidActionToCenter`,
  `Papers.arxiv_2108_10700.monoidActionToCenter_def`,
  `Papers.arxiv_2108_10700.monoidActionToCenter_apply_coe`,
  `Papers.arxiv_2108_10700.unitsAlgebra_monoidActionToCenter_apply`,
  `Papers.arxiv_2108_10700.intUnits_matrix_monoidActionToCenter`: central monoid homomorphism
  `R' →* Submonoid.center A` for monoid "not-quite-algebra" actions and its instantiation on
  `Rˣ` and `ℤˣ` acting on `Matrix (Fin 2) (Fin 2) ℤ`.

## Source correspondence

* `arXiv:2108.10700v1`, Section 3 (Derived actions, `main.tex` lines 310–336):
  `directFunctionSMul`, `directFunctionSMul_def`, `directFunctionSMul_apply`,
  `directFunctionModule`, `directFunctionModule_def`, `finThreeReal_smul_apply`,
  `directFunctionSMul_eq_piSMul`, `directFunctionModule_eq_piModule`, `matrixFn_smul_apply`,
  `matrixFn_module_linear`, `vectorOfMatrixFn_smul_apply`, `vectorOfMatrixFn_module_linear`,
  `pointwise_set_smul_mem_iff`, `pointwise_set_mulAction_orbit`, `prod_module_smul_fst_snd`,
  `polynomial_smul_coeff_and_eval`, `addMonoidHom_smul_apply_and_map_add`.
* `arXiv:2108.10700v1`, Section 3.1 (More complex derived actions, `main.tex`
  lines 337–383): `exists_smul_not_preserve_addMonoidHom`,
  `exists_noncomm_linearMap_smul_not_comm`, `linearMap_commSemiring_smul_comm_proof`,
  `linearMap_commSemiring_smul_apply`, `smulCommClass_of_algebra_of_isScalarTower`,
  `linearMap_algebra_isScalarTower_smul_apply`, `matrixInt_not_mul_comm`,
  `matrixInt_linearMap_int_smul_apply`, `linearMapSMulOfSMulCommClass`,
  `linearMapSMulOfSMulCommClass_apply`, `linearMap_distribMulAction_smul_apply`,
  `submodule_pointwise_smul_mem_iff`, `polynomial_smul_comm_coeff`, `prod_smul_comm_eq`,
  `nsmul_smul_comm_eq`, `zsmul_smul_comm_eq`.
* `arXiv:2108.10700v1`, Section 4 (Algebras and not-quite-algebras, `main.tex`
  lines 384–418): `isScalarTower_self_iff_smul_mul_assoc`,
  `smulCommClass_self_iff_mul_smul_comm`, `algebraEquivModuleTowerComm`,
  `algebraEquivModuleTowerComm_def`, `algebraEquivModuleTowerComm_apply_coe`,
  `algebraEquivModuleTowerComm_symm_algebraMap`, `algebraEquivModuleTowerComm_symm_smul`,
  `matrixInt_algebraEquiv_roundtrip`, `nonUnitalAlgebra_smul_mul_smul`, `magmaAlgebraLiftEquiv`,
  `magmaAlgebraLiftEquiv_def`, `magmaAlgebraLiftEquiv_apply_single`,
  `magmaAlgebraLiftEquiv_symm_apply`, `evenMatrixNonUnitalRing`, `evenMatrixNonUnitalRing_def`,
  `mem_evenMatrixNonUnitalRing_iff`, `evenMatrixNonUnitalRing_no_left_identity`,
  `evenMatrixNonUnitalRing_no_right_identity`, `evenMatrixNonUnitalRing_noncomm`,
  `evenMatrixNonUnitalRing_int_nonUnitalAlgebra`, `monoidAlgebraAction_smul_one_mul`,
  `monoidAlgebraAction_mul_smul_one`, `monoidActionToCenter`, `monoidActionToCenter_def`,
  `monoidActionToCenter_apply_coe`, `unitsAlgebra_monoidActionToCenter_apply`,
  `intUnits_matrix_monoidActionToCenter`.
-/

public section

namespace Papers.arxiv_2108_10700

open scoped Pointwise

/-! ### Coordinatewise and chained derived actions -/

/-- Direct coordinatewise scalar action of a multiplicative type `α` on functions `ι → α`,
multiplying each coordinate on the left by `r`. -/
@[instance_reducible]
def directFunctionSMul (ι α : Type*) [Mul α] : SMul α (ι → α) :=
  ⟨fun r v i ↦ r * v i⟩

/-- Unfolding characterization of `directFunctionSMul`. -/
theorem directFunctionSMul_def (ι α : Type*) [Mul α] :
    directFunctionSMul ι α = ⟨fun r v i ↦ r * v i⟩ := by
  rfl

/-- Pointwise evaluation of `directFunctionSMul` at an index `i : ι`. -/
@[simp, grind =]
theorem directFunctionSMul_apply {ι α : Type*} [Mul α] (r : α) (v : ι → α) (i : ι) :
    (directFunctionSMul ι α).smul r v i = r * v i := by
  rfl

/-- Direct `α`-module structure on coordinate functions `ι → α` when `α` is a semiring, built
explicitly over `directFunctionSMul`. -/
@[instance_reducible]
def directFunctionModule (ι α : Type*) [Semiring α] : Module α (ι → α) where
  toSMul := directFunctionSMul ι α
  one_smul v := funext fun i ↦ one_mul (v i)
  mul_smul r s v := funext fun i ↦ mul_assoc r s (v i)
  smul_zero r := funext fun _ ↦ mul_zero r
  smul_add r u v := funext fun i ↦ mul_add r (u i) (v i)
  add_smul r s v := funext fun i ↦ add_mul r s (v i)
  zero_smul v := funext fun i ↦ zero_mul (v i)

/-- Unfolding characterization of the underlying scalar action of `directFunctionModule`. -/
theorem directFunctionModule_def (ι α : Type*) [Semiring α] :
    (directFunctionModule ι α).toSMul = directFunctionSMul ι α := by
  rfl

/-- Concrete coordinatewise scalar action of `ℝ` on Euclidean 3-space `Fin 3 → ℝ`, multiplying
each component separately and agreeing definitionally with `directFunctionModule (Fin 3) ℝ`. -/
theorem finThreeReal_smul_apply (r : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (r • v) i = r * v i ∧
      (directFunctionModule (Fin 3) ℝ).toSMul.smul r v i = (r • v) i := by
  exact ⟨rfl, rfl⟩

/-- The direct coordinatewise multiplication action `directFunctionSMul ι α` is definitionally
equal to Mathlib's chained instance `Pi.instSMul` specialized via left multiplication on `α`. -/
theorem directFunctionSMul_eq_piSMul (ι α : Type*) [Mul α] :
    directFunctionSMul ι α = (Pi.instSMul : SMul α (ι → α)) := by
  rfl

/-- The direct module structure `directFunctionModule ι α` is definitionally equal to Mathlib's
chained `Pi.module` instance combined with the left-multiplication module `Semiring.toModule`. -/
theorem directFunctionModule_eq_piModule (ι α : Type*) [Semiring α] :
    directFunctionModule ι α = Pi.module _ _ _ := by
  rfl

/-- Recursive typeclass chaining of `Pi.instSMul` yields entrywise left multiplication by `R` on
function-represented matrices `ι₁ → ι₂ → R` without requiring a bespoke matrix scalar instance. -/
theorem matrixFn_smul_apply {ι₁ ι₂ R : Type*} [Mul R] (r : R) (A : ι₁ → ι₂ → R)
    (i : ι₁) (j : ι₂) :
    (r • A) i j = r * A i j := by
  rfl

/-- Recursive typeclass chaining of `Pi.module` equips function-represented matrices
`ι₁ → ι₂ → R` over a semiring `R` with an `R`-module structure whose linear combinations act
entrywise. -/
theorem matrixFn_module_linear {ι₁ ι₂ R : Type*} [Semiring R] (r s : R)
    (A B : ι₁ → ι₂ → R) (i : ι₁) (j : ι₂) :
    (r • A + s • B) i j = r * A i j + s * B i j ∧ ((r * s) • A) i j = r * (s * A i j) := by
  refine ⟨rfl, ?_⟩
  change (r * s) * A i j = r * (s * A i j)
  exact mul_assoc r s (A i j)

/-- Three-fold typeclass chaining of `Pi.instSMul` equips vectors of function-represented matrices
`ι₀ → ι₁ → ι₂ → R` with entrywise scalar multiplication. -/
theorem vectorOfMatrixFn_smul_apply {ι₀ ι₁ ι₂ R : Type*} [Mul R] (r : R)
    (V : ι₀ → ι₁ → ι₂ → R) (k : ι₀) (i : ι₁) (j : ι₂) :
    (r • V) k i j = r * V k i j := by
  rfl

/-- Three-fold typeclass chaining of `Pi.module` equips vectors of matrices `ι₀ → ι₁ → ι₂ → R`
over a semiring `R` with a full `R`-module structure whose linear combinations act entrywise. -/
theorem vectorOfMatrixFn_module_linear {ι₀ ι₁ ι₂ R : Type*} [Semiring R] (r s : R)
    (U V : ι₀ → ι₁ → ι₂ → R) (k : ι₀) (i : ι₁) (j : ι₂) :
    (r • U + s • V) k i j = r * U k i j + s * V k i j := by
  rfl

/-- Pointwise scalar action on `Set α` derived from an elementwise action `SMul M α`: membership
in `m • s` is witnessed by scaling an element of `s`. -/
theorem pointwise_set_smul_mem_iff {M α : Type*} [SMul M α] (m : M) (s : Set α) (x : α) :
    x ∈ m • s ↔ ∃ a ∈ s, m • a = x :=
  Set.mem_smul_set

/-- Under a group action `MulAction G α`, the derived pointwise action on `Set α` forms a
`MulAction G (Set α)` that preserves every orbit `MulAction.orbit G a`. -/
theorem pointwise_set_mulAction_orbit {G α : Type*} [Group G] [MulAction G α] (g h : G)
    (s : Set α) (a : α) :
    (g * h) • s = g • (h • s) ∧ (1 : G) • s = s ∧
      g • MulAction.orbit G a = MulAction.orbit G a := by
  refine ⟨mul_smul g h s, one_smul G s, ?_⟩
  ext x
  simp only [Set.mem_smul_set, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨g * k, mul_smul g k a⟩
  · rintro ⟨k, rfl⟩
    exact ⟨g⁻¹ • (k • a), ⟨g⁻¹ * k, mul_smul g⁻¹ k a⟩, smul_inv_smul g (k • a)⟩

/-- Componentwise `R`-module action on a Cartesian product `α × β` derived from `R`-module
structures on `α` and `β`. -/
theorem prod_module_smul_fst_snd {R α β : Type*} [Semiring R] [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] (r s : R) (p q : α × β) :
    (r • p).1 = r • p.1 ∧ (r • p).2 = r • p.2 ∧
      ((r + s) • (p + q)).1 = r • p.1 + r • q.1 + (s • p.1 + s • q.1) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [add_smul, smul_add, smul_add]
  rfl

/-- Coefficientwise scalar action on `Polynomial R` derived from a `Module M R` action on the
coefficient semiring `R`, preserving individual coefficients, scalar addition, and constant-term
evaluation at `0`. -/
theorem polynomial_smul_coeff_and_eval {M R : Type*} [Semiring M] [Semiring R] [Module M R]
    (m₁ m₂ : M) (p : Polynomial R) (n : ℕ) :
    (m₁ • p).coeff n = m₁ • p.coeff n ∧
      ((m₁ + m₂) • p).coeff n = m₁ • p.coeff n + m₂ • p.coeff n ∧
      (m₁ • p).eval 0 = m₁ • p.eval 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [add_smul, Polynomial.coeff_add]; rfl
  · rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]; rfl

/-- Pointwise codomain action on bundled additive monoid homomorphisms `M →+ N` derived from
`DistribMulAction R N`, preserving evaluation and additivity in both arguments. -/
theorem addMonoidHom_smul_apply_and_map_add {R M N : Type*} [Monoid R] [AddMonoid M]
    [AddCommMonoid N] [DistribMulAction R N] (r : R) (f g : M →+ N) (x y : M) :
    (r • f) x = r • f x ∧
      (r • f) (x + y) = r • f x + r • f y ∧
      (r • (f + g)) x = r • f x + r • g x := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [(r • f).map_add, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
  · rw [smul_add, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]

/-! ### Compatibility typeclasses: `IsScalarTower` and `SMulCommClass` -/

/-- A bare `SMul` instance on `N` does not suffice to induce a pointwise action on bundled
additive homomorphisms `M →+ N`: under the shift action `r • z = (r : ℤ) + z` of `ℕ` on `ℤ`,
post-composing the identity homomorphism `ℤ →+ ℤ` fails to preserve addition. -/
theorem exists_smul_not_preserve_addMonoidHom :
    ∃ (s : SMul ℕ ℤ) (f : ℤ →+ ℤ) (r : ℕ) (x y : ℤ),
      @SMul.smul ℕ ℤ s r (f (x + y)) ≠ @SMul.smul ℕ ℤ s r (f x) + @SMul.smul ℕ ℤ s r (f y) := by
  refine ⟨⟨fun r z ↦ (r : ℤ) + z⟩, AddMonoidHom.id ℤ, 1, 0, 0, ?_⟩
  decide

/-- Over the non-commutative ring `R = Matrix (Fin 2) (Fin 2) ℤ`, naive pointwise left
multiplication `a • f` on an `R`-linear map `f : R →ₗ[R] R` violates the linearity proof
obligation `a • (r • f m) = r • (a • f m)`. -/
theorem exists_noncomm_linearMap_smul_not_comm :
    ∃ (a r : Matrix (Fin 2) (Fin 2) ℤ)
      (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[Matrix (Fin 2) (Fin 2) ℤ] Matrix (Fin 2) (Fin 2) ℤ)
      (m : Matrix (Fin 2) (Fin 2) ℤ),
      a • (r • f m) ≠ r • (a • f m) := by
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  refine ⟨e01, e10, LinearMap.id, 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [e01, e10, Matrix.mul_apply, Matrix.single_apply] at h00

/-- Over a commutative semiring `R`, the `map_smul'` proof obligation for the `R`-action on
`M →ₗ[R] N` closes via `a • (r • f m) = (a * r) • f m = (r * a) • f m = r • (a • f m)`. -/
theorem linearMap_commSemiring_smul_comm_proof {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (a r : R) (f : M →ₗ[R] N) (m : M) :
    a • (r • f m) = r • (a • f m) :=
  calc
    a • (r • f m) = (a * r) • f m := (mul_smul a r (f m)).symm
    _ = (r * a) • f m := by rw [mul_comm a r]
    _ = r • (a • f m) := mul_smul r a (f m)

/-- Over a commutative semiring `R`, `M →ₗ[R] N` carries a canonical `Module R (M →ₗ[R] N)`
structure whose scalar multiplication acts pointwise on the codomain `N`. -/
theorem linearMap_commSemiring_smul_apply {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (a b : R) (f g : M →ₗ[R] N) (m : M) :
    (a • f) m = a • f m ∧ ((a + b) • f + a • g) m = a • f m + b • f m + a • g m := by
  refine ⟨rfl, ?_⟩
  simp [add_smul, add_assoc]

/-- Given an `α`-algebra structure on a (possibly non-commutative) semiring `R` and a compatible
scalar tower `IsScalarTower α R N`, the `α`-action and `R`-action on `N` commute
(`SMulCommClass α R N`), proved directly from `IsScalarTower.smul_assoc`, `Algebra.smul_def`,
and `Algebra.commutes`. -/
theorem smulCommClass_of_algebra_of_isScalarTower {α R N : Type*} [CommSemiring α] [Semiring R]
    [Algebra α R] [SMul α N] [MulAction R N] [IsScalarTower α R N] :
    SMulCommClass α R N := by
  refine ⟨fun a r n ↦ ?_⟩
  have halg : ∀ x : N, algebraMap α R a • x = a • x := fun x ↦ by
    have h1 : algebraMap α R a = a • (1 : R) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, IsScalarTower.smul_assoc, one_smul]
  calc
    a • (r • n) = algebraMap α R a • (r • n) := (halg (r • n)).symm
    _ = (algebraMap α R a * r) • n := (mul_smul (algebraMap α R a) r n).symm
    _ = (r * algebraMap α R a) • n := by rw [Algebra.commutes a r]
    _ = r • (algebraMap α R a • n) := mul_smul r (algebraMap α R a) n
    _ = r • (a • n) := by rw [halg n]

/-- When `R` is an `α`-algebra over a commutative semiring `α` and `IsScalarTower α R N` holds,
`M →ₗ[R] N` inherits a `Module α (M →ₗ[R] N)` structure even when `R` is non-commutative. -/
theorem linearMap_algebra_isScalarTower_smul_apply {α R M N : Type*} [CommSemiring α]
    [Semiring R] [Algebra α R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module α N] [IsScalarTower α R N] (a : α) (r : R) (f : M →ₗ[R] N) (m : M) :
    (a • f) m = a • f m ∧ (a • f) (r • m) = r • (a • f m) :=
  ⟨rfl, (a • f).map_smul r m⟩

/-- The ring `Matrix (Fin 2) (Fin 2) ℤ` is genuinely non-commutative. -/
theorem matrixInt_not_mul_comm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- Non-vacuous instantiation of `Module α (M →ₗ[R] N)` via `Algebra α R` and
`IsScalarTower α R N` for `α = ℤ` and the non-commutative matrix ring
`R = Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem matrixInt_linearMap_int_smul_apply (k : ℤ) (r m : Matrix (Fin 2) (Fin 2) ℤ)
    (f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[Matrix (Fin 2) (Fin 2) ℤ] Matrix (Fin 2) (Fin 2) ℤ) :
    (k • f) m = k • f m ∧ (k • f) (r • m) = r • (k • f m) :=
  linearMap_algebra_isScalarTower_smul_apply k r f m

/-- Explicit construction of `SMul α (M →ₗ[R] N)` from `[DistribMulAction α N]` and
`[SMulCommClass α R N]`, discharging `map_add'` via `smul_add` and `map_smul'` via `smul_comm`. -/
@[instance_reducible]
def linearMapSMulOfSMulCommClass (α R M N : Type*) [Monoid α] [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [DistribMulAction α N] [SMulCommClass α R N] :
    SMul α (M →ₗ[R] N) where
  smul a f :=
    { toFun := fun m ↦ a • f m
      map_add' := fun m₁ m₂ ↦ (congr_arg (a • ·) (f.map_add m₁ m₂)).trans (smul_add a (f m₁) (f m₂))
      map_smul' := fun r m ↦ (congr_arg (a • ·) (f.map_smul r m)).trans (smul_comm a r (f m)) }

/-- Pointwise evaluation of `linearMapSMulOfSMulCommClass`. -/
@[simp, grind =]
theorem linearMapSMulOfSMulCommClass_apply {α R M N : Type*} [Monoid α] [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [DistribMulAction α N] [SMulCommClass α R N]
    (a : α) (f : M →ₗ[R] N) (m : M) :
    ((linearMapSMulOfSMulCommClass α R M N).smul a f) m = a • f m := by
  rfl

/-- Under `DistribMulAction α N` and `SMulCommClass R α N` (the symmetric partner of
`SMulCommClass α R N`), Mathlib synthesizes `DistribMulAction α (M →ₗ[R] N)` whose action
commutes with `R`-scaling and distributes over addition. -/
theorem linearMap_distribMulAction_smul_apply {α R M N : Type*} [Monoid α] [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [DistribMulAction α N] [SMulCommClass R α N]
    (a : α) (r : R) (f : M →ₗ[R] N) (m₁ m₂ : M) :
    (a • f) (m₁ + m₂) = a • f m₁ + a • f m₂ ∧ (a • f) (r • m₁) = r • (a • f m₁) :=
  ⟨by rw [map_add]; rfl, (a • f).map_smul r m₁⟩

/-- Under `DistribMulAction α N` and `SMulCommClass α R N`, `Submodule R N` carries a pointwise
`DistribMulAction α (Submodule R N)` such that `a • S` consists precisely of elements `a • s`
for `s ∈ S`. -/
theorem submodule_pointwise_smul_mem_iff {α R N : Type*} [Monoid α] [Semiring R]
    [AddCommMonoid N] [Module R N] [DistribMulAction α N] [SMulCommClass α R N]
    (a : α) (S : Submodule R N) (x : N) :
    x ∈ a • S ↔ ∃ s ∈ S, a • s = x :=
  Submodule.mem_smul_pointwise_iff_exists x a S

/-- `SMulCommClass` lifts from a coefficient semiring `R` to the polynomial ring `Polynomial R`,
so commuting scalar actions commute both on polynomials and on each individual coefficient. -/
theorem polynomial_smul_comm_coeff {M N R : Type*} [Semiring R] [SMulZeroClass M R]
    [SMulZeroClass N R] [SMulCommClass M N R] (m : M) (n : N) (p : Polynomial R) (k : ℕ) :
    m • (n • p) = n • (m • p) ∧ (m • (n • p)).coeff k = n • (m • p.coeff k) := by
  refine ⟨smul_comm m n p, ?_⟩
  rw [smul_comm m n p]; rfl

/-- `SMulCommClass` lifts componentwise to Cartesian product types `α × β`. -/
theorem prod_smul_comm_eq {M N α β : Type*} [SMul M α] [SMul N α] [SMul M β] [SMul N β]
    [SMulCommClass M N α] [SMulCommClass M N β] (m : M) (n : N) (p : α × β) :
    m • (n • p) = n • (m • p) :=
  smul_comm m n p

/-- Every distributive monoid action `DistribMulAction M α` on an additive commutative monoid `α`
commutes with the natural `ℕ`-action of repeated addition (`SMulCommClass ℕ M α`). -/
theorem nsmul_smul_comm_eq {M α : Type*} [Monoid M] [AddCommMonoid α] [DistribMulAction M α]
    (n : ℕ) (m : M) (a : α) :
    n • (m • a) = m • (n • a) := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, smul_add]

/-- Every distributive monoid action `DistribMulAction M α` on an additive commutative group `α`
commutes with the integer `ℤ`-action of repeated addition and subtraction
(`SMulCommClass ℤ M α`). -/
theorem zsmul_smul_comm_eq {M α : Type*} [Monoid M] [AddCommGroup α] [DistribMulAction M α]
    (z : ℤ) (m : M) (a : α) :
    z • (m • a) = m • (z • a) :=
  smul_comm z m a

/-! ### Algebras and not-quite-algebras -/

/-- Because left multiplication on `A` defines `instSMulOfMul : SMul A A` via `x • y = x * y`,
the scalar-tower axiom `IsScalarTower R A A` is equivalent to the left-associativity identity
`∀ r x y, (r • x) * y = r • (x * y)`. -/
theorem isScalarTower_self_iff_smul_mul_assoc (R A : Type*) [Mul A] [SMul R A] :
    IsScalarTower R A A ↔ ∀ (r : R) (x y : A), (r • x) * y = r • (x * y) :=
  ⟨fun h r x y ↦ h.smul_assoc r x y, fun h ↦ ⟨h⟩⟩

/-- Because left multiplication on `A` defines `instSMulOfMul : SMul A A` via `x • y = x * y`,
the commutativity axiom `SMulCommClass R A A` is equivalent to the right-linearity identity
`∀ r x y, x * (r • y) = r • (x * y)`. -/
theorem smulCommClass_self_iff_mul_smul_comm (R A : Type*) [Mul A] [SMul R A] :
    SMulCommClass R A A ↔ ∀ (r : R) (x y : A), x * (r • y) = r • (x * y) :=
  ⟨fun h r x y ↦ (h.smul_comm r x y).symm, fun h ↦ ⟨fun r x y ↦ (h r x y).symm⟩⟩

/-- Canonical bijection between unital associative `Algebra R A` structures (`algebraMap` into the
center of `A`) and `Module R A` structures equipped with `IsScalarTower R A A` and
`SMulCommClass R A A`, constructed via `Algebra.toModule` and `Algebra.ofModule`. -/
def algebraEquivModuleTowerComm (R A : Type*) [CommSemiring R] [Semiring A] :
    Algebra R A ≃
      { m : Module R A //
          @IsScalarTower R A A m.toSMul instSMulOfMul m.toSMul ∧
          @SMulCommClass R A A m.toSMul instSMulOfMul } where
  toFun alg :=
    ⟨@Algebra.toModule R A _ _ alg,
      ⟨@IsScalarTower.right R A _ _ alg, @Algebra.to_smulCommClass R A _ _ alg⟩⟩
  invFun m :=
    @Algebra.ofModule R A _ _ m.1
      (fun r x y ↦ m.2.1.smul_assoc r x y)
      (fun r x y ↦ (m.2.2.smul_comm r x y).symm)
  left_inv alg := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    change @HSMul.hSMul R A A (@instHSMul R A alg.toSMul) r 1 = @algebraMap R A _ _ alg r
    rw [alg.smul_def', mul_one]
  right_inv m := by
    ext r x
    rfl

/-- Unfolding characterization of `algebraEquivModuleTowerComm`. -/
theorem algebraEquivModuleTowerComm_def (R A : Type*) [CommSemiring R] [Semiring A]
    (alg : Algebra R A) :
    (algebraEquivModuleTowerComm R A alg).val = @Algebra.toModule R A _ _ alg := by
  rfl

/-- Applying `algebraEquivModuleTowerComm` extracts the underlying `Algebra.toModule` instance. -/
@[simp]
theorem algebraEquivModuleTowerComm_apply_coe {R A : Type*} [CommSemiring R] [Semiring A]
    (alg : Algebra R A) :
    (algebraEquivModuleTowerComm R A alg : Module R A) = @Algebra.toModule R A _ _ alg := by
  rfl

/-- Under `(algebraEquivModuleTowerComm R A).symm`, the reconstructed structure map `algebraMap`
sends `r : R` to `r • 1`. -/
@[simp]
theorem algebraEquivModuleTowerComm_symm_algebraMap {R A : Type*} [CommSemiring R] [Semiring A]
    (m : { m : Module R A //
      @IsScalarTower R A A m.toSMul instSMulOfMul m.toSMul ∧
      @SMulCommClass R A A m.toSMul instSMulOfMul })
    (r : R) :
    @algebraMap R A _ _ ((algebraEquivModuleTowerComm R A).symm m) r = m.1.toSMul.smul r 1 := by
  rfl

/-- Under `(algebraEquivModuleTowerComm R A).symm`, the reconstructed algebra scalar action agrees
definitionally with the given `Module R A` scalar action. -/
@[simp]
theorem algebraEquivModuleTowerComm_symm_smul {R A : Type*} [CommSemiring R] [Semiring A]
    (m : { m : Module R A //
      @IsScalarTower R A A m.toSMul instSMulOfMul m.toSMul ∧
      @SMulCommClass R A A m.toSMul instSMulOfMul })
    (r : R) (x : A) :
    ((algebraEquivModuleTowerComm R A).symm m).smul r x = m.1.toSMul.smul r x := by
  rfl

/-- Non-vacuous instantiation of `algebraEquivModuleTowerComm` on `R = ℤ` and the non-commutative
semiring `A = Matrix (Fin 2) (Fin 2) ℤ`, verifying that the canonical `ℤ`-algebra structure is
recovered from its `(Module, IsScalarTower, SMulCommClass)` triple. -/
theorem matrixInt_algebraEquiv_roundtrip (k : ℤ) :
    (algebraEquivModuleTowerComm ℤ (Matrix (Fin 2) (Fin 2) ℤ)).symm
        (algebraEquivModuleTowerComm ℤ (Matrix (Fin 2) (Fin 2) ℤ) inferInstance) =
      (inferInstance : Algebra ℤ (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) k = k • (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨(algebraEquivModuleTowerComm ℤ (Matrix (Fin 2) (Fin 2) ℤ)).symm_apply_apply inferInstance,
    Algebra.algebraMap_eq_smul_one k⟩

/-! #### Generalization 1: Non-unital algebras and magma-algebra adjunction -/

/-- Over a non-unital semiring `A`, the typeclass bundle
`[Module R A] [IsScalarTower R A A] [SMulCommClass R A A]` yields full `R`-bilinearity of
multiplication `(r • x) * (s • y) = (r * s) • (x * y)` without requiring a multiplicative unit. -/
theorem nonUnitalAlgebra_smul_mul_smul {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (r s : R) (x y : A) :
    (r • x) * (s • y) = (r * s) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]

/-- Universal property (adjunction equivalence) of `MonoidAlgebra R G` for a bare multiplicative
magma `G` and a non-unital `R`-algebra `A` expressed via `[NonUnitalSemiring A] [Module R A]
[IsScalarTower R A A] [SMulCommClass R A A]`. -/
noncomputable def magmaAlgebraLiftEquiv (R G A : Type*) [CommSemiring R] [Mul G]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (G →ₙ* A) ≃ (MonoidAlgebra R G →ₙₐ[R] A) :=
  MonoidAlgebra.liftMagma R

/-- Unfolding characterization of `magmaAlgebraLiftEquiv` as `MonoidAlgebra.liftMagma R`. -/
theorem magmaAlgebraLiftEquiv_def (R G A : Type*) [CommSemiring R] [Mul G]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    magmaAlgebraLiftEquiv R G A = MonoidAlgebra.liftMagma R := by
  rfl

/-- Evaluating `magmaAlgebraLiftEquiv R G A f` on a single supported term
`MonoidAlgebra.single g r` scales `f g` by `r`. -/
@[simp]
theorem magmaAlgebraLiftEquiv_apply_single {R G A : Type*} [CommSemiring R] [Mul G]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (f : G →ₙ* A) (g : G) (r : R) :
    magmaAlgebraLiftEquiv R G A f (MonoidAlgebra.single g r) = r • f g := by
  simp [magmaAlgebraLiftEquiv]

/-- Evaluating `(magmaAlgebraLiftEquiv R G A).symm F` at `g : G` restricts `F` to the basis
element `MonoidAlgebra.single g 1`. -/
@[simp]
theorem magmaAlgebraLiftEquiv_symm_apply {R G A : Type*} [CommSemiring R] [Mul G]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (F : MonoidAlgebra R G →ₙₐ[R] A) (g : G) :
    (magmaAlgebraLiftEquiv R G A).symm F g = F (MonoidAlgebra.single g 1) := by
  rfl

/-- The non-unital subring `2 M₂(ℤ)` of `2 × 2` integer matrices whose entries are all even,
providing a canonical non-unital, non-commutative `ℤ`-algebra witness. -/
def evenMatrixNonUnitalRing : NonUnitalSubring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | ∀ i j, Even (M i j)}
  zero_mem' _ _ := Even.zero
  add_mem' {A B} hA hB i j := (hA i j).add (hB i j)
  neg_mem' {A} hA i j := (hA i j).neg
  mul_mem' {A B} hA _ i j := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hA i 0).mul_right (B 0 j)).add ((hA i 1).mul_right (B 1 j))

/-- Unfolding characterization of the carrier set of `evenMatrixNonUnitalRing`. -/
theorem evenMatrixNonUnitalRing_def :
    (evenMatrixNonUnitalRing : Set (Matrix (Fin 2) (Fin 2) ℤ)) = {M | ∀ i j, Even (M i j)} := by
  rfl

/-- Membership in `evenMatrixNonUnitalRing` holds if and only if every matrix entry is even. -/
@[simp, grind =]
theorem mem_evenMatrixNonUnitalRing_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ evenMatrixNonUnitalRing ↔ ∀ i j, Even (M i j) :=
  Iff.rfl

private theorem single_two_mem_evenMatrixNonUnitalRing (i₀ j₀ : Fin 2) :
    Matrix.single i₀ j₀ (2 : ℤ) ∈ evenMatrixNonUnitalRing := by
  intro i j
  rw [Matrix.single_apply]
  split_ifs
  · exact ⟨1, rfl⟩
  · exact Even.zero

/-- `evenMatrixNonUnitalRing` has no left multiplicative identity element, confirming that it is
genuinely non-unital and cannot inhabit `Semiring` or `Algebra ℤ _`. -/
theorem evenMatrixNonUnitalRing_no_left_identity :
    ¬ ∃ e : evenMatrixNonUnitalRing, ∀ x : evenMatrixNonUnitalRing, e * x = x := by
  rintro ⟨e, he⟩
  let x : evenMatrixNonUnitalRing :=
    ⟨Matrix.single 0 0 2, single_two_mem_evenMatrixNonUnitalRing 0 0⟩
  have hmul : ((e * x : evenMatrixNonUnitalRing) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (x : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [he x]
  rcases e.2 0 0 with ⟨k, hk⟩
  simp [x, Matrix.mul_apply, Matrix.single_apply, hk] at hmul
  omega

/-- `evenMatrixNonUnitalRing` has no right multiplicative identity element. -/
theorem evenMatrixNonUnitalRing_no_right_identity :
    ¬ ∃ e : evenMatrixNonUnitalRing, ∀ x : evenMatrixNonUnitalRing, x * e = x := by
  rintro ⟨e, he⟩
  let x : evenMatrixNonUnitalRing :=
    ⟨Matrix.single 0 0 2, single_two_mem_evenMatrixNonUnitalRing 0 0⟩
  have hmul : ((x * e : evenMatrixNonUnitalRing) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (x : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [he x]
  rcases e.2 0 0 with ⟨k, hk⟩
  simp [x, Matrix.mul_apply, Matrix.single_apply, hk] at hmul
  omega

/-- `evenMatrixNonUnitalRing` is genuinely non-commutative. -/
theorem evenMatrixNonUnitalRing_noncomm :
    ∃ x y : evenMatrixNonUnitalRing, x * y ≠ y * x := by
  let x : evenMatrixNonUnitalRing :=
    ⟨Matrix.single 0 1 2, single_two_mem_evenMatrixNonUnitalRing 0 1⟩
  let y : evenMatrixNonUnitalRing :=
    ⟨Matrix.single 1 0 2, single_two_mem_evenMatrixNonUnitalRing 1 0⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have h00 : ((x * y : evenMatrixNonUnitalRing) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      ((y * x : evenMatrixNonUnitalRing) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [h]
  simp [x, y] at h00

/-- `evenMatrixNonUnitalRing` canonically inhabits `[NonUnitalRing _]`, `[Module ℤ _]`,
`[IsScalarTower ℤ _ _]`, and `[SMulCommClass ℤ _ _]`, so both `nonUnitalAlgebra_smul_mul_smul`
and `magmaAlgebraLiftEquiv` apply directly to it. -/
theorem evenMatrixNonUnitalRing_int_nonUnitalAlgebra (r s : ℤ) (x y : evenMatrixNonUnitalRing) :
    (r • x) * (s • y) = (r * s) • (x * y) ∧
      magmaAlgebraLiftEquiv ℤ evenMatrixNonUnitalRing evenMatrixNonUnitalRing
        (MulHom.id evenMatrixNonUnitalRing) (MonoidAlgebra.single x r) = r • x :=
  ⟨nonUnitalAlgebra_smul_mul_smul r s x y,
    magmaAlgebraLiftEquiv_apply_single (MulHom.id evenMatrixNonUnitalRing) x r⟩

/-! #### Generalization 2: Monoid "not-quite-algebra" actions -/

/-- Under the monoid "not-quite-algebra" typeclass bundle
`[Monoid R'] [Semiring A] [DistribMulAction R' A] [IsScalarTower R' A A] [SMulCommClass R' A A]`,
left multiplication by `r • 1` equals the scalar action `r • x`. -/
theorem monoidAlgebraAction_smul_one_mul {R' A : Type*} [Monoid R'] [Semiring A]
    [DistribMulAction R' A] [IsScalarTower R' A A] (r : R') (x : A) :
    (r • (1 : A)) * x = r • x := by
  rw [smul_mul_assoc, one_mul]

/-- Under the monoid "not-quite-algebra" typeclass bundle
`[Monoid R'] [Semiring A] [DistribMulAction R' A] [IsScalarTower R' A A] [SMulCommClass R' A A]`,
right multiplication by `r • 1` also equals `r • x`, showing `r • 1` lies in the center of `A`. -/
theorem monoidAlgebraAction_mul_smul_one {R' A : Type*} [Monoid R'] [Semiring A]
    [DistribMulAction R' A] [SMulCommClass R' A A] (r : R') (x : A) :
    x * (r • (1 : A)) = r • x := by
  rw [mul_smul_comm, mul_one]

/-- Canonical multiplicative monoid homomorphism `R' →* Submonoid.center A` sending `r ↦ r • 1`
whenever a monoid `R'` acts on a semiring `A` via `[DistribMulAction R' A] [IsScalarTower R' A A]
[SMulCommClass R' A A]`, capturing the multiplicative half of an algebra structure map without
requiring addition on `R'`. -/
def monoidActionToCenter (R' A : Type*) [Monoid R'] [Semiring A] [DistribMulAction R' A]
    [IsScalarTower R' A A] [SMulCommClass R' A A] : R' →* Submonoid.center A where
  toFun r :=
    ⟨r • (1 : A), Submonoid.mem_center_iff.mpr fun x ↦ by
      rw [monoidAlgebraAction_mul_smul_one, monoidAlgebraAction_smul_one_mul]⟩
  map_one' := Subtype.ext (one_smul R' (1 : A))
  map_mul' r s := Subtype.ext <| by
    change (r * s) • (1 : A) = (r • (1 : A)) * (s • (1 : A))
    rw [monoidAlgebraAction_smul_one_mul, mul_smul]

/-- Unfolding characterization of `monoidActionToCenter`. -/
theorem monoidActionToCenter_def (R' A : Type*) [Monoid R'] [Semiring A]
    [DistribMulAction R' A] [IsScalarTower R' A A] [SMulCommClass R' A A] (r : R') :
    ((monoidActionToCenter R' A r : Submonoid.center A) : A) = r • (1 : A) := by
  rfl

/-- Coercing `monoidActionToCenter R' A r` from `Submonoid.center A` to `A` yields `r • 1`. -/
@[simp, grind =]
theorem monoidActionToCenter_apply_coe {R' A : Type*} [Monoid R'] [Semiring A]
    [DistribMulAction R' A] [IsScalarTower R' A A] [SMulCommClass R' A A] (r : R') :
    ((monoidActionToCenter R' A r : Submonoid.center A) : A) = r • (1 : A) := by
  rfl

/-- For any `R`-algebra `A` over a commutative semiring `R`, the group of units `Rˣ` satisfies
`[DistribMulAction Rˣ A] [IsScalarTower Rˣ A A] [SMulCommClass Rˣ A A]`, and
`monoidActionToCenter Rˣ A` maps every unit `u : Rˣ` to `algebraMap R A u` in the center of `A`. -/
theorem unitsAlgebra_monoidActionToCenter_apply {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (u : Rˣ) (x : A) :
    ((monoidActionToCenter Rˣ A u : Submonoid.center A) : A) = algebraMap R A (u : R) ∧
      (u • (1 : A)) * x = u • x ∧ x * (u • (1 : A)) = u • x := by
  refine ⟨?_, monoidAlgebraAction_smul_one_mul u x, monoidAlgebraAction_mul_smul_one u x⟩
  rw [monoidActionToCenter_apply_coe, Units.smul_def, Algebra.algebraMap_eq_smul_one]

/-- Non-vacuous concrete instantiation on `R' = ℤˣ` acting on the non-commutative matrix ring
`A = Matrix (Fin 2) (Fin 2) ℤ`: the unit `-1 : ℤˣ` maps to `-1` in `Submonoid.center A` and acts
nontrivially by negation. -/
theorem intUnits_matrix_monoidActionToCenter (X : Matrix (Fin 2) (Fin 2) ℤ) :
    ((monoidActionToCenter ℤˣ (Matrix (Fin 2) (Fin 2) ℤ) (-1 : ℤˣ) :
        Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 ∧
      (-1 : ℤˣ) • X = -X ∧
      ((-1 : ℤˣ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [monoidActionToCenter_apply_coe, Units.smul_def]
    simp
  · rw [Units.smul_def]
    simp
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [Units.smul_def] at h00
    simp at h00

end Papers.arxiv_2108_10700
