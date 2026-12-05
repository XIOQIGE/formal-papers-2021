module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Wodraszka, Tucker Carrington,
   "Efficiently transforming from values of a function on a sparse grid to basis coefficients",
   arXiv:2110.00856, https://arxiv.org/abs/2110.00856. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# 1-D Lagrange-Type Basis Functions, Smolyak Operators, and ZAPPL Bases

This module formalizes Sections 1 and 2 of Wodraszka and Carrington (`arXiv:2110.00856`,
`sga.tex`):

- Univariate evaluation matrices `evalMatrix1D` and Lagrange-type basis functions
  `lagrangeTypeFun`, together with their nodal Kronecker-delta property,
  span preservation, and tensor-product nodal interpolation.
- Univariate interpolation differences `deltaOp`, multi-dimensional tensor products of linear
  operators `tensorOp`, and the Smolyak sparse-grid interpolation operator `smolyakOp`, proving
  nodal exactness on nested grids and
  containment in the pruned product basis span.
- The zero-at-points-in-previous-levels (`IsZAPPL`) property, its equivalence
  with lower triangularity of `evalMatrix1D`, preservation of lower triangularity under matrix
  inversion, and the explicit triangular transformation `zapplCoeffMatrix` / `zapplBasis`
  constructing a ZAPPL basis from any univariate basis whose leading principal evaluation
  submatrices are invertible.

## Main declarations

- `evalMatrix1D`, `lagrangeTypeFun`, `lagrangeTypeFun_eval_node`, `lagrangeTypeFun_mem_span`,
  `span_lagrangeTypeFun_eq`, `tensorLagrangeInterp_eval_node`.
- `deltaOp`, `tensorOp`, `tensorOp_prod`, `smolyakOp`, `smolyakOp_eval_node`,
  `smolyakOp_mem_span`.
- `IsZAPPL`, `isZAPPL_iff_isLowerTriangular`, `evalMatrix1D_inv_isLowerTriangular`,
  `zapplCoeffMatrix`, `zapplBasis`, `zapplBasis_isZAPPL`, `zapplBasis_span_eq`,
  `evalMatrix1D_zapplBasis_eq`.

## Source correspondence

- `sga.tex`, Section 1 and Section 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00856

open scoped BigOperators Matrix

/-! ### 1. Univariate Evaluation Matrices and Lagrange-Type Basis Functions -/

/-- The `n × n` univariate collocation evaluation matrix `(B^{(k)})_{a, j} = φ_j(r_a)` for
basis functions `φ : Fin n → X → R` and interpolation nodes `r : Fin n → X`. -/
def evalMatrix1D {n : ℕ} {X R : Type*} (φ : Fin n → X → R) (r : Fin n → X) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a j ↦ φ j (r a)

section EvalMatrix1D

variable {n : ℕ} {X R : Type*}

/-- Definitional unfolding of `evalMatrix1D`. -/
theorem evalMatrix1D_def (φ : Fin n → X → R) (r : Fin n → X) :
    evalMatrix1D φ r = Matrix.of fun a j ↦ φ j (r a) :=
  rfl

/-- Entry `(a, j)` of `evalMatrix1D φ r` is `φ j (r a)`. -/
@[simp, grind =]
theorem evalMatrix1D_apply (φ : Fin n → X → R) (r : Fin n → X) (a j : Fin n) :
    evalMatrix1D φ r a j = φ j (r a) :=
  rfl

end EvalMatrix1D

/-- The `a`-th univariate Lagrange-type function
`G_a(x) = ∑ j, [(B^{(k)})⁻¹]_{j, a} φ_j(x)` constructed from a univariate basis `φ` and
nodes `r`. -/
noncomputable def lagrangeTypeFun {n : ℕ} {X R : Type*} [CommRing R]
    (φ : Fin n → X → R) (r : Fin n → X) (a : Fin n) (x : X) : R :=
  ∑ j : Fin n, (evalMatrix1D φ r)⁻¹ j a * φ j x

section LagrangeTypeFun

variable {n : ℕ} {X R : Type*} [CommRing R]

/-- Definitional unfolding of `lagrangeTypeFun`. -/
theorem lagrangeTypeFun_def (φ : Fin n → X → R) (r : Fin n → X) (a : Fin n) (x : X) :
    lagrangeTypeFun φ r a x = ∑ j : Fin n, (evalMatrix1D φ r)⁻¹ j a * φ j x :=
  rfl

/-- When `evalMatrix1D φ r` is invertible, `lagrangeTypeFun φ r a` vanishes at all nodes
`r a'` with `a' ≠ a` and equals `1` at `r a`. -/
theorem lagrangeTypeFun_eval_node (φ : Fin n → X → R) (r : Fin n → X)
    [Invertible (evalMatrix1D φ r)] (a a' : Fin n) :
    lagrangeTypeFun φ r a (r a') = if a' = a then 1 else 0 := by
  have hmul : evalMatrix1D φ r * (evalMatrix1D φ r)⁻¹ = 1 :=
    Matrix.mul_inv_of_invertible (evalMatrix1D φ r)
  have hentry := congrFun (congrFun hmul a') a
  simpa [lagrangeTypeFun, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hentry

/-- Every Lagrange-type function lies in the `R`-span of the original basis `φ`. -/
theorem lagrangeTypeFun_mem_span (φ : Fin n → X → R) (r : Fin n → X) (a : Fin n) :
    lagrangeTypeFun φ r a ∈ Submodule.span R (Set.range φ) := by
  have heq : lagrangeTypeFun φ r a = ∑ j : Fin n, (evalMatrix1D φ r)⁻¹ j a • φ j := by
    ext x
    simp [lagrangeTypeFun, Finset.sum_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- When `evalMatrix1D φ r` is invertible, the Lagrange-type functions span the exact same
`R`-submodule of `X → R` as `φ`. -/
theorem span_lagrangeTypeFun_eq (φ : Fin n → X → R) (r : Fin n → X)
    [Invertible (evalMatrix1D φ r)] :
    Submodule.span R (Set.range (lagrangeTypeFun φ r)) = Submodule.span R (Set.range φ) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact lagrangeTypeFun_mem_span φ r a
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmul : (evalMatrix1D φ r)⁻¹ * evalMatrix1D φ r = 1 :=
      Matrix.inv_mul_of_invertible (evalMatrix1D φ r)
    have hrec : ∑ a : Fin n, evalMatrix1D φ r a k • lagrangeTypeFun φ r a = φ k := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lagrangeTypeFun,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          (∑ a : Fin n, evalMatrix1D φ r a k * ((evalMatrix1D φ r)⁻¹ j a * φ j x)) =
            ((evalMatrix1D φ r)⁻¹ * evalMatrix1D φ r) j k * φ j x := by
        intro j
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      simp only [hinner, hmul]
      simp [Matrix.one_apply]
    rw [← hrec]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Tensor-product interpolation using Lagrange-type functions directly reproduces function
values at every tensor-product grid point. -/
theorem tensorLagrangeInterp_eval_node {D : ℕ} {n : Fin D → ℕ} {X : Fin D → Type*}
    (φ : ∀ k : Fin D, Fin (n k) → X k → R) (r : ∀ k : Fin D, Fin (n k) → X k)
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))]
    (f : (∀ k : Fin D, X k) → R) (a' : ∀ k : Fin D, Fin (n k)) :
    (∑ a : ∀ k : Fin D, Fin (n k),
      f (fun k ↦ r k (a k)) * ∏ k : Fin D, lagrangeTypeFun (φ k) (r k) (a k) (r k (a' k))) =
      f (fun k ↦ r k (a' k)) := by
  have hprod : ∀ a : ∀ k : Fin D, Fin (n k),
      (∏ k : Fin D, lagrangeTypeFun (φ k) (r k) (a k) (r k (a' k))) =
        if a' = a then (1 : R) else 0 := by
    intro a
    simp only [lagrangeTypeFun_eval_node, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]
  simp [hprod]

end LagrangeTypeFun

/-! ### 2. Smolyak Sparse-Grid Operator and Nodal Interpolation -/

/-- Univariate incremental difference operator `Δ^ℓ = U^ℓ - U^{ℓ - 1}` for `ℓ ≥ 1` and
`Δ^0 = 0`. -/
def deltaOp {X R : Type*} [Ring R] (U : ℕ → (X → R) →ₗ[R] (X → R)) (l : ℕ) :
    (X → R) →ₗ[R] (X → R) :=
  if l = 0 then 0 else U l - U (l - 1)

section DeltaOp

variable {X R : Type*} [Ring R]

/-- Definitional unfolding of `deltaOp`. -/
theorem deltaOp_def (U : ℕ → (X → R) →ₗ[R] (X → R)) (l : ℕ) :
    deltaOp U l = if l = 0 then 0 else U l - U (l - 1) :=
  rfl

/-- At level `0`, `deltaOp U 0` is zero. -/
@[simp, grind =]
theorem deltaOp_zero (U : ℕ → (X → R) →ₗ[R] (X → R)) : deltaOp U 0 = 0 :=
  rfl

/-- At successor level `m + 1`, `deltaOp U (m + 1) = U (m + 1) - U m`. -/
@[simp, grind =]
theorem deltaOp_succ (U : ℕ → (X → R) →ₗ[R] (X → R)) (m : ℕ) :
    deltaOp U (m + 1) = U (m + 1) - U m :=
  rfl

/-- Telescoping sum of univariate difference operators `∑_{m=0}^a Δ^{m+1} = U^{a+1}` when
`U 0 = 0`. -/
theorem sum_deltaOp_succ_eq (U : ℕ → (X → R) →ₗ[R] (X → R)) (hU0 : U 0 = 0) (a : ℕ) :
    ∑ m ∈ Finset.range (a + 1), deltaOp U (m + 1) = U (a + 1) := by
  induction a with
  | zero => simp [hU0]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, deltaOp_succ]
    abel

end DeltaOp

/-- Multi-dimensional tensor product `⊗_{k=0}^{D-1} T_k` of univariate linear operators acting
on multivariate functions `(∀ k : Fin D, X k) → R`. -/
def tensorOp {R : Type*} [CommRing R] :
    {D : ℕ} → {X : Fin D → Type*} →
    (∀ k : Fin D, (X k → R) →ₗ[R] (X k → R)) →
    ((∀ k : Fin D, X k) → R) →ₗ[R] ((∀ k : Fin D, X k) → R)
  | 0, _, _ => LinearMap.id
  | _ + 1, _, T =>
    { toFun := fun f x ↦
        T 0 (fun y ↦ tensorOp (fun k ↦ T k.succ)
          (fun z ↦ f (Fin.cons y z)) (fun k ↦ x k.succ)) (x 0)
      map_add' := fun f g ↦ by
        ext x
        have h1 : (fun y ↦ tensorOp (fun k ↦ T k.succ)
            (fun z ↦ (f + g) (Fin.cons y z)) (fun k ↦ x k.succ)) =
            (fun y ↦ tensorOp (fun k ↦ T k.succ)
              (fun z ↦ f (Fin.cons y z)) (fun k ↦ x k.succ)) +
            (fun y ↦ tensorOp (fun k ↦ T k.succ)
              (fun z ↦ g (Fin.cons y z)) (fun k ↦ x k.succ)) := by
          ext y
          exact congrFun (map_add (tensorOp (fun k ↦ T k.succ))
            (fun z ↦ f (Fin.cons y z)) (fun z ↦ g (Fin.cons y z))) (fun k ↦ x k.succ)
        change T 0 _ (x 0) = T 0 _ (x 0) + T 0 _ (x 0)
        rw [h1, map_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        ext x
        have h1 : (fun y ↦ tensorOp (fun k ↦ T k.succ)
            (fun z ↦ (c • f) (Fin.cons y z)) (fun k ↦ x k.succ)) =
            c • (fun y ↦ tensorOp (fun k ↦ T k.succ)
              (fun z ↦ f (Fin.cons y z)) (fun k ↦ x k.succ)) := by
          ext y
          exact congrFun (map_smul (tensorOp (fun k ↦ T k.succ))
            c (fun z ↦ f (Fin.cons y z))) (fun k ↦ x k.succ)
        change T 0 _ (x 0) = c • T 0 _ (x 0)
        rw [h1, map_smul, Pi.smul_apply] }

section TensorOp

variable {R : Type*} [CommRing R]

/-- Action of `tensorOp T` on a rank-1 product function `x ↦ ∏ k, g k (x k)`. -/
theorem tensorOp_prod :
    ∀ {D : ℕ} {X : Fin D → Type*} (T : ∀ k : Fin D, (X k → R) →ₗ[R] (X k → R))
      (g : ∀ k : Fin D, X k → R) (x : ∀ k : Fin D, X k),
      tensorOp T (fun y ↦ ∏ k : Fin D, g k (y k)) x = ∏ k : Fin D, T k (g k) (x k)
  | 0, _, _, _, _ => rfl
  | d + 1, _, T, g, x => by
    have hinner :
        (fun y ↦ tensorOp (fun k : Fin d ↦ T k.succ)
          (fun z ↦ ∏ k : Fin (d + 1), g k (Fin.cons y z k)) (fun k : Fin d ↦ x k.succ)) =
          (∏ k : Fin d, T k.succ (g k.succ) (x k.succ)) • g 0 := by
      ext y
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have hsmul : (fun z : ∀ k : Fin d, _ ↦ g 0 y * ∏ k : Fin d, g k.succ (z k)) =
          g 0 y • (fun z : ∀ k : Fin d, _ ↦ ∏ k : Fin d, g k.succ (z k)) := by
        ext z
        simp [smul_eq_mul]
      rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul,
        tensorOp_prod (fun k : Fin d ↦ T k.succ) (fun k : Fin d ↦ g k.succ)
          (fun k : Fin d ↦ x k.succ)]
      ring
    change T 0 _ (x 0) = _
    rw [hinner, map_smul, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ]
    ring

/-- `tensorOp` vanishes when any factor `T j` is zero. -/
theorem tensorOp_update_zero :
    ∀ {D : ℕ} {X : Fin D → Type*} (T : ∀ k : Fin D, (X k → R) →ₗ[R] (X k → R))
      (j : Fin D),
      tensorOp (X := X) (Function.update T j 0) = 0
  | 0, _, _, j => Fin.elim0 j
  | d + 1, X, T, j => by
    refine Fin.cases ?_ ?_ j
    · ext f x
      simp [tensorOp]
    · intro j'
      ext f x
      have hupd : (fun k : Fin d ↦ Function.update T j'.succ 0 k.succ) =
          Function.update (fun k : Fin d ↦ T k.succ) j' 0 := by
        ext k
        by_cases hk : k = j'
        · subst hk; simp
        · have hk' : k.succ ≠ j'.succ := fun h ↦ hk (Fin.succ_inj.mp h)
          simp [Function.update_of_ne hk, Function.update_of_ne hk']
      simp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk,
        Function.update_of_ne (Fin.succ_ne_zero j').symm, hupd,
        tensorOp_update_zero (X := fun k : Fin d ↦ X k.succ),
        LinearMap.zero_apply, Pi.zero_apply]
      exact congrFun (map_zero (T 0)) (x 0)

/-- `tensorOp` is additive in each coordinate factor `T j`. -/
theorem tensorOp_update_add :
    ∀ {D : ℕ} {X : Fin D → Type*} (T : ∀ k : Fin D, (X k → R) →ₗ[R] (X k → R))
      (j : Fin D) (A B : (X j → R) →ₗ[R] (X j → R)),
      tensorOp (X := X) (Function.update T j (A + B)) =
        tensorOp (X := X) (Function.update T j A) + tensorOp (X := X) (Function.update T j B)
  | 0, _, _, j, _, _ => Fin.elim0 j
  | d + 1, X, T, j, A, B => by
    revert A B
    refine Fin.cases ?_ ?_ j
    · intro A B
      ext f x
      have hupd : ∀ S : (X 0 → R) →ₗ[R] (X 0 → R),
          (fun k : Fin d ↦ Function.update T (0 : Fin (d + 1)) S k.succ) =
            (fun k : Fin d ↦ T k.succ) := by
        intro S
        funext k
        exact Function.update_of_ne (Fin.succ_ne_zero k) S T
      simp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, hupd,
        LinearMap.add_apply, Pi.add_apply]
    · intro j' A B
      ext f x
      have hupd : ∀ S : (X j'.succ → R) →ₗ[R] (X j'.succ → R),
          (fun k : Fin d ↦ Function.update T j'.succ S k.succ) =
            Function.update (fun k : Fin d ↦ T k.succ) j' S := by
        intro S
        ext k
        by_cases hk : k = j'
        · subst hk; simp
        · have hk' : k.succ ≠ j'.succ := fun h ↦ hk (Fin.succ_inj.mp h)
          simp [Function.update_of_ne hk, Function.update_of_ne hk']
      simp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk,
        Function.update_of_ne (Fin.succ_ne_zero j').symm, hupd,
        tensorOp_update_add (X := fun k : Fin d ↦ X k.succ),
        LinearMap.add_apply, Pi.add_apply]
      have hfn : (fun y ↦ (tensorOp (Function.update (fun k : Fin d ↦ T k.succ) j' A))
          (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ) +
          (tensorOp (Function.update (fun k : Fin d ↦ T k.succ) j' B))
          (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ)) =
          (fun y ↦ (tensorOp (Function.update (fun k : Fin d ↦ T k.succ) j' A))
            (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ)) +
          (fun y ↦ (tensorOp (Function.update (fun k : Fin d ↦ T k.succ) j' B))
            (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ)) := rfl
      rw [hfn, map_add, Pi.add_apply]

/-- `tensorOp` distributes over a finite sum in coordinate `j`. -/
theorem tensorOp_update_sum {D : ℕ} {X : Fin D → Type*} {ι : Type*}
    (T : ∀ k : Fin D, (X k → R) →ₗ[R] (X k → R)) (j : Fin D) (s : Finset ι)
    (F : ι → (X j → R) →ₗ[R] (X j → R)) :
    tensorOp (Function.update T j (∑ m ∈ s, F m)) =
      ∑ m ∈ s, tensorOp (Function.update T j (F m)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorOp_update_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorOp_update_add, ih]

/-- Multilinear Fubini expansion of `tensorOp (fun k ↦ ∑ m ∈ s k, F k m)` as a sum over
`Fintype.piFinset s`. -/
theorem tensorOp_pi_sum {D : ℕ} {X : Fin D → Type*} {ι : Type*}
    (s : Fin D → Finset ι) (F : ∀ k : Fin D, ι → (X k → R) →ₗ[R] (X k → R)) :
    tensorOp (fun k ↦ ∑ m ∈ s k, F k m) =
      ∑ m ∈ Fintype.piFinset s, tensorOp (fun k ↦ F k (m k)) := by
  classical
  induction D with
  | zero =>
    have huniv : Fintype.piFinset s = Finset.univ := by
      ext m; simp
    rw [huniv, Fintype.sum_unique]
    rfl
  | succ d ih =>
    have hsplit0 : (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) =
        Function.update (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) 0 (∑ m ∈ s 0, F 0 m) := by
      simp
    rw [hsplit0, tensorOp_update_sum]
    have hstep : ∀ m0 ∈ s 0,
        tensorOp (Function.update (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) 0 (F 0 m0)) =
          ∑ m' ∈ Fintype.piFinset (fun k : Fin d ↦ s k.succ),
            tensorOp (fun k : Fin (d + 1) ↦ F k ((Fin.cons m0 m' : Fin (d + 1) → ι) k)) := by
      intro m0 _
      ext f x
      have hupd : (fun k : Fin d ↦
          Function.update (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) 0 (F 0 m0) k.succ) =
          (fun k : Fin d ↦ ∑ m ∈ s k.succ, F k.succ m) := by
        ext k
        simp
      change Function.update (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) 0 (F 0 m0) 0
        (fun y ↦ tensorOp (fun k : Fin d ↦
            Function.update (fun k : Fin (d + 1) ↦ ∑ m ∈ s k, F k m) 0 (F 0 m0) k.succ)
          (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ)) (x 0) = _
      rw [Function.update_self, hupd, ih (fun k : Fin d ↦ s k.succ) (fun k : Fin d ↦ F k.succ)]
      simp only [LinearMap.sum_apply, Finset.sum_apply]
      have hfn : (fun y ↦ ∑ c ∈ Fintype.piFinset (fun k : Fin d ↦ s k.succ),
          (tensorOp fun k : Fin d ↦ F k.succ (c k)) (fun z ↦ f (Fin.cons y z))
            (fun k : Fin d ↦ x k.succ)) =
          ∑ c ∈ Fintype.piFinset (fun k : Fin d ↦ s k.succ),
            fun y ↦ (tensorOp fun k : Fin d ↦ F k.succ (c k)) (fun z ↦ f (Fin.cons y z))
              (fun k : Fin d ↦ x k.succ) := by
        ext y; simp [Finset.sum_apply]
      rw [hfn, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      change F 0 m0 _ (x 0) =
        F 0 ((Fin.cons m0 m' : Fin (d + 1) → ι) 0)
          (fun y ↦ tensorOp (fun k : Fin d ↦ F k.succ ((Fin.cons m0 m' : Fin (d + 1) → ι) k.succ))
            (fun z ↦ f (Fin.cons y z)) (fun k : Fin d ↦ x k.succ)) (x 0)
      simp
    rw [Finset.sum_congr rfl hstep]
    let e : (m0 : ι) × (Fin d → ι) ≃ (Fin (d + 1) → ι) :=
      { toFun := fun p ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ι)
        invFun := fun m ↦ ⟨m 0, fun k ↦ m k.succ⟩
        left_inv := fun ⟨m0, m'⟩ ↦ by simp
        right_inv := fun m ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    have hsigma :
        (∑ m0 ∈ s 0, ∑ m' ∈ Fintype.piFinset (fun k : Fin d ↦ s k.succ),
          tensorOp (fun k : Fin (d + 1) ↦ F k ((Fin.cons m0 m' : Fin (d + 1) → ι) k))) =
        ∑ p ∈ (s 0).sigma (fun _ ↦ Fintype.piFinset (fun k : Fin d ↦ s k.succ)),
          tensorOp (fun k : Fin (d + 1) ↦ F k (e p k)) := by
      rw [Finset.sum_sigma]
      rfl
    have hdom : ((s 0).sigma (fun _ ↦ Fintype.piFinset (fun k : Fin d ↦ s k.succ))).image e =
        Fintype.piFinset s := by
      ext m
      simp only [Finset.mem_image, Finset.mem_sigma, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨m0, m'⟩, ⟨hm0, hm'⟩, rfl⟩ k
        refine Fin.cases ?_ ?_ k
        · simpa using hm0
        · intro k'; simpa using hm' k'
      · intro hm
        refine ⟨⟨m 0, fun k ↦ m k.succ⟩, ⟨hm 0, fun k ↦ hm k.succ⟩, ?_⟩
        ext k; refine Fin.cases ?_ ?_ k <;> simp
    rw [hsigma, ← hdom, Finset.sum_image (fun p _ q _ hpq ↦ e.injective hpq)]

end TensorOp

/-- The Smolyak sparse-grid operator
`I(D, b) = ∑_{‖m‖₁ ≤ b} ⊗_{k=0}^{D-1} Δ^{m_k + 1}` built from univariate interpolation rules
`U^{(k)}`. -/
def smolyakOp {D : ℕ} {X : Fin D → Type*} {R : Type*} [CommRing R]
    (U : ∀ k : Fin D, ℕ → (X k → R) →ₗ[R] (X k → R)) (b : ℕ) :
    ((∀ k : Fin D, X k) → R) →ₗ[R] ((∀ k : Fin D, X k) → R) :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin D → Fin (b + 1) ↦ ∑ k, (m k : ℕ) ≤ b),
    tensorOp fun k ↦ deltaOp (U k) ((m k : ℕ) + 1)

section SmolyakOp

variable {D b : ℕ} {X : Fin D → Type*} {R : Type*} [CommRing R]

/-- Definitional unfolding of `smolyakOp`. -/
theorem smolyakOp_def (U : ∀ k : Fin D, ℕ → (X k → R) →ₗ[R] (X k → R)) (b : ℕ) :
    smolyakOp U b =
      ∑ m ∈ Finset.univ.filter (fun m : Fin D → Fin (b + 1) ↦ ∑ k, (m k : ℕ) ≤ b),
        tensorOp fun k ↦ deltaOp (U k) ((m k : ℕ) + 1) :=
  rfl

private theorem tensorOp_apply_eq_zero_of_zero_factor :
    ∀ {d : ℕ} {Y : Fin d → Type*}
      (T : ∀ k : Fin d, (Y k → R) →ₗ[R] (Y k → R)) (j : Fin d) (y : ∀ k : Fin d, Y k),
      (∀ g : Y j → R, T j g (y j) = 0) →
      ∀ h : (∀ k : Fin d, Y k) → R, tensorOp T h y = 0
  | 0, _, _, j, _, _, _ => Fin.elim0 j
  | d + 1, _, T, j, y, hj, h => by
    revert hj
    refine Fin.cases ?_ ?_ j
    · intro hj
      exact hj _
    · intro j' hj
      have hfn : (fun z ↦ tensorOp (fun k : Fin d ↦ T k.succ)
          (fun w ↦ h (Fin.cons z w)) (fun k : Fin d ↦ y k.succ)) = 0 := by
        ext z
        exact tensorOp_apply_eq_zero_of_zero_factor (fun k : Fin d ↦ T k.succ) j'
          (fun k : Fin d ↦ y k.succ) hj _
      change T 0 _ (y 0) = 0
      rw [hfn, map_zero, Pi.zero_apply]

private theorem tensorOp_apply_eq_self_of_nodal :
    ∀ {d : ℕ} {Y : Fin d → Type*}
      (V : ∀ k : Fin d, (Y k → R) →ₗ[R] (Y k → R)) (y : ∀ k : Fin d, Y k),
      (∀ k g, V k g (y k) = g (y k)) →
      ∀ h : (∀ k : Fin d, Y k) → R, tensorOp V h y = h y
  | 0, _, _, _, _, _ => rfl
  | d + 1, _, V, y, hV, h => by
    change V 0 _ (y 0) = _
    rw [hV 0, tensorOp_apply_eq_self_of_nodal (fun k : Fin d ↦ V k.succ)
      (fun k : Fin d ↦ y k.succ) (fun k ↦ hV k.succ)]
    congr 1
    ext k
    refine Fin.cases ?_ ?_ k <;> simp

/-- **Smolyak sparse-grid nodal interpolation**: when each `U^{(k)}` satisfies `U^{(k)}_0 = 0`
and reproduces values at nested nodes `r^{(k)}_a` for `a < ℓ`, `smolyakOp U b f` interpolates
`f` at every sparse-grid point `r_a` with `∑ k, a_k ≤ b`. -/
theorem smolyakOp_eval_node
    (U : ∀ k : Fin D, ℕ → (X k → R) →ₗ[R] (X k → R))
    (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hU0 : ∀ k, U k 0 = 0)
    (hNested : ∀ (k : Fin D) (l : ℕ) (g : X k → R) (a : Fin (b + 1)),
      (a : ℕ) < l → U k l g (r k a) = g (r k a))
    (f : (∀ k : Fin D, X k) → R) (a : Fin D → Fin (b + 1))
    (ha : ∑ k : Fin D, (a k : ℕ) ≤ b) :
    smolyakOp U b f (fun k ↦ r k (a k)) = f (fun k ↦ r k (a k)) := by
  have hvanish : ∀ (k : Fin D) (m : Fin (b + 1)) (g : X k → R),
      a k < m → deltaOp (U k) ((m : ℕ) + 1) g (r k (a k)) = 0 := by
    intro k m g hlt
    rw [deltaOp_succ, LinearMap.sub_apply, Pi.sub_apply,
      hNested k ((m : ℕ) + 1) g (a k) (Nat.lt_succ_of_lt hlt),
      hNested k (m : ℕ) g (a k) hlt, sub_self]
  let S := Finset.univ.filter (fun m : Fin D → Fin (b + 1) ↦ ∑ k, (m k : ℕ) ≤ b)
  let box := Fintype.piFinset fun k : Fin D ↦ Finset.Iic (a k)
  have hbox_sub : box ⊆ S := by
    intro m hm
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ m, ?_⟩
    rw [Fintype.mem_piFinset] at hm
    exact le_trans (Finset.sum_le_sum fun k _ ↦ Fin.le_def.mp (Finset.mem_Iic.mp (hm k))) ha
  have hsum_eq :
      (∑ m ∈ S, tensorOp (fun k ↦ deltaOp (U k) ((m k : ℕ) + 1)) f (fun k ↦ r k (a k))) =
        ∑ m ∈ box, tensorOp (fun k ↦ deltaOp (U k) ((m k : ℕ) + 1)) f (fun k ↦ r k (a k)) := by
    symm
    refine Finset.sum_subset hbox_sub fun m _ hnot ↦ ?_
    rw [Fintype.mem_piFinset, not_forall] at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hlt : a k₀ < m k₀ := lt_of_not_ge (Finset.mem_Iic.not.mp hk₀)
    exact tensorOp_apply_eq_zero_of_zero_factor
      (fun k ↦ deltaOp (U k) ((m k : ℕ) + 1)) k₀ (fun k ↦ r k (a k))
      (fun g ↦ hvanish k₀ (m k₀) g hlt) f
  have hpi := congrFun (congrArg DFunLike.coe
    (tensorOp_pi_sum (fun k : Fin D ↦ Finset.Iic (a k))
      (fun k (m : Fin (b + 1)) ↦ deltaOp (U k) ((m : ℕ) + 1)))) f
  have hpi_eval := congrFun hpi (fun k ↦ r k (a k))
  have htele : ∀ k : Fin D,
      (∑ m ∈ Finset.Iic (a k), deltaOp (U k) ((m : ℕ) + 1)) = U k ((a k : ℕ) + 1) := by
    intro k
    have himg : (Finset.Iic (a k)).image (fun m : Fin (b + 1) ↦ (m : ℕ)) =
        Finset.range ((a k : ℕ) + 1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_Iic, Fin.le_def, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hma, rfl⟩; exact hma
      · intro hxa
        refine ⟨⟨x, lt_of_le_of_lt hxa (a k).2⟩, hxa, rfl⟩
    rw [← sum_deltaOp_succ_eq (U k) (hU0 k) (a k : ℕ), ← himg,
      Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext hxy)]
  rw [smolyakOp, LinearMap.sum_apply, Finset.sum_apply, hsum_eq, ← Finset.sum_apply,
    ← LinearMap.sum_apply, ← hpi_eval]
  simp only [htele]
  exact tensorOp_apply_eq_self_of_nodal (fun k ↦ U k ((a k : ℕ) + 1)) (fun k ↦ r k (a k))
    (fun k g ↦ hNested k ((a k : ℕ) + 1) g (a k) (Nat.lt_succ_self _)) f

private theorem tensorOp_mem_span_box :
    ∀ {d : ℕ} {Y : Fin d → Type*} (b : ℕ)
      (m : Fin d → Fin (b + 1))
      (T : ∀ k : Fin d, (Y k → R) →ₗ[R] (Y k → R))
      (ψ : ∀ k : Fin d, Fin (b + 1) → Y k → R),
      (∀ (k : Fin d) (g : Y k → R),
        T k g ∈ Submodule.span R
          (Set.range fun j : Fin ((m k : ℕ) + 1) ↦
            ψ k ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (m k).2)⟩)) →
      ∀ h : (∀ k : Fin d, Y k) → R,
        tensorOp T h ∈ Submodule.span R
          (Set.range fun i : ∀ k : Fin d, Fin ((m k : ℕ) + 1) ↦
            fun y ↦ ∏ k : Fin d,
              ψ k ⟨(i k).1, lt_of_lt_of_le (i k).2 (Nat.succ_le_of_lt (m k).2)⟩ (y k))
  | 0, _, _, _, _, _, _, h => by
    have h0 : h = (h (fun k : Fin 0 ↦ Fin.elim0 k)) • (fun _ : ∀ k : Fin 0, _ ↦ (1 : R)) := by
      ext y
      simp [Subsingleton.elim y (fun k : Fin 0 ↦ Fin.elim0 k), smul_eq_mul]
    change h ∈ _
    rw [h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun k ↦ Fin.elim0 k, by ext y; simp⟩)
  | d + 1, Y, b, m, T, ψ, hT, h => by
    have hih : ∀ z : Y 0, ∃ c : (∀ k : Fin d, Fin ((m k.succ : ℕ) + 1)) → R,
        ∑ i', c i' • (fun w ↦ ∏ k : Fin d,
          ψ k.succ ⟨(i' k).1, lt_of_lt_of_le (i' k).2 (Nat.succ_le_of_lt (m k.succ).2)⟩ (w k)) =
        tensorOp (fun k : Fin d ↦ T k.succ) (fun w ↦ h (Fin.cons z w)) := by
      intro z
      exact (Submodule.mem_span_range_iff_exists_fun R).mp
        (tensorOp_mem_span_box b (fun k : Fin d ↦ m k.succ) (fun k : Fin d ↦ T k.succ)
          (fun k : Fin d ↦ ψ k.succ) (fun k ↦ hT k.succ) (fun w ↦ h (Fin.cons z w)))
    choose c hc using hih
    have hdecomp : ∀ y : ∀ k : Fin (d + 1), Y k,
        (fun z ↦ tensorOp (fun k : Fin d ↦ T k.succ)
          (fun w ↦ h (Fin.cons z w)) (fun k : Fin d ↦ y k.succ)) =
        ∑ i' : ∀ k : Fin d, Fin ((m k.succ : ℕ) + 1),
          (∏ k : Fin d,
            ψ k.succ ⟨(i' k).1, lt_of_lt_of_le (i' k).2 (Nat.succ_le_of_lt (m k.succ).2)⟩
              (y k.succ)) • (fun z ↦ c z i') := by
      intro y
      ext z
      have hcz := congrFun (hc z) (fun k : Fin d ↦ y k.succ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcz ⊢
      rw [← hcz]
      refine Finset.sum_congr rfl fun i' _ ↦ mul_comm _ _
    have hT0_mem : ∀ i' : ∀ k : Fin d, Fin ((m k.succ : ℕ) + 1),
        ∃ a0 : Fin ((m 0 : ℕ) + 1) → R,
          ∑ j0 : Fin ((m 0 : ℕ) + 1),
            a0 j0 • (fun z ↦ ψ 0 ⟨j0.1, lt_of_lt_of_le j0.2 (Nat.succ_le_of_lt (m 0).2)⟩ z) =
          T 0 (fun z ↦ c z i') := by
      intro i'
      exact (Submodule.mem_span_range_iff_exists_fun R).mp (hT 0 (fun z ↦ c z i'))
    choose a0 ha0 using hT0_mem
    let e : (j0 : Fin ((m 0 : ℕ) + 1)) × (∀ k : Fin d, Fin ((m k.succ : ℕ) + 1)) ≃
        (∀ k : Fin (d + 1), Fin ((m k : ℕ) + 1)) :=
      { toFun := fun p k ↦ Fin.cases p.1 p.2 k
        invFun := fun i ↦ ⟨i 0, fun k ↦ i k.succ⟩
        left_inv := fun ⟨j0, i'⟩ ↦ by simp
        right_inv := fun i ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    have hfull : tensorOp T h =
        ∑ i : ∀ k : Fin (d + 1), Fin ((m k : ℕ) + 1),
          a0 (fun k ↦ i k.succ) (i 0) •
            (fun y ↦ ∏ k : Fin (d + 1),
              ψ k ⟨(i k).1, lt_of_lt_of_le (i k).2 (Nat.succ_le_of_lt (m k).2)⟩ (y k)) := by
      ext y
      change T 0 (fun z ↦ tensorOp (fun k : Fin d ↦ T k.succ)
        (fun w ↦ h (Fin.cons z w)) (fun k : Fin d ↦ y k.succ)) (y 0) = _
      rw [hdecomp y, map_sum, Finset.sum_apply, Finset.sum_apply,
        ← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hterm : T 0 ((∏ k : Fin d,
          ψ k.succ ⟨(i' k).1, lt_of_lt_of_le (i' k).2 (Nat.succ_le_of_lt (m k.succ).2)⟩
            (y k.succ)) • (fun z ↦ c z i')) (y 0) =
          (∏ k : Fin d,
            ψ k.succ ⟨(i' k).1, lt_of_lt_of_le (i' k).2 (Nat.succ_le_of_lt (m k.succ).2)⟩
              (y k.succ)) * T 0 (fun z ↦ c z i') (y 0) := by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hterm, ← ha0 i', Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j0 _ ↦ ?_
      have he0 : e ⟨j0, i'⟩ 0 = j0 := rfl
      have hesucc : ∀ k : Fin d, e ⟨j0, i'⟩ k.succ = i' k := fun _ ↦ rfl
      simp only [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ, he0, hesucc]
      ring
    rw [hfull]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Sparse-grid basis span containment**: when each univariate rule
`U^{(k)}_ℓ` maps into `span {φ^{(k)}_0, ..., φ^{(k)}_{ℓ-1}}`, the Smolyak interpolant
`smolyakOp U b f` lies in the span of product basis functions `∏ k, φ^{(k)}_{i_k}` with
`∑ k, i_k ≤ b`. -/
theorem smolyakOp_mem_span
    (U : ∀ k : Fin D, ℕ → (X k → R) →ₗ[R] (X k → R))
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R)
    (hSpan : ∀ (k : Fin D) (l : ℕ) (hl : l ≤ b + 1) (g : X k → R),
      U k l g ∈ Submodule.span R
        (Set.range fun j : Fin l ↦ φ k ⟨j.1, lt_of_lt_of_le j.2 hl⟩))
    (f : (∀ k : Fin D, X k) → R) :
    smolyakOp U b f ∈ Submodule.span R
      (Set.range fun idx : {idx : Fin D → Fin (b + 1) // ∑ k, (idx k : ℕ) ≤ b} ↦
        fun x ↦ ∏ k : Fin D, φ k (idx.1 k) (x k)) := by
  rw [smolyakOp, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm
  have hbox := tensorOp_mem_span_box b m (fun k ↦ deltaOp (U k) ((m k : ℕ) + 1)) φ
    (fun k g ↦ by
      rw [deltaOp_succ, LinearMap.sub_apply]
      refine Submodule.sub_mem _ (hSpan k ((m k : ℕ) + 1) (Nat.succ_le_of_lt (m k).2) g) ?_
      refine Submodule.span_mono ?_ (hSpan k (m k : ℕ) (le_of_lt (m k).2) g)
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩) f
  refine Submodule.span_mono (Set.range_subset_iff.mpr fun j ↦ ?_) hbox
  let idx : Fin D → Fin (b + 1) :=
    fun k ↦ ⟨(j k).1, lt_of_lt_of_le (j k).2 (Nat.succ_le_of_lt (m k).2)⟩
  have hle : ∑ k : Fin D, (idx k : ℕ) ≤ b := by
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hm.2
    exact Nat.le_of_lt_succ (j k).isLt
  exact ⟨⟨idx, hle⟩, rfl⟩

end SmolyakOp

/-! ### 3. Univariate ZAPPL Basis Functions -/

/-- A univariate basis `φ : Fin n → X → R` has the **ZAPPL** (zero-at-points-in-previous-levels)
property with respect to nodes `r : Fin n → X` when `φ_i(r_a) = 0` for all `a < i`. -/
def IsZAPPL {n : ℕ} {X R : Type*} [Zero R] (φ : Fin n → X → R) (r : Fin n → X) : Prop :=
  ∀ i a : Fin n, a < i → φ i (r a) = 0

section IsZAPPL

variable {n : ℕ} {X R : Type*}

/-- Definitional unfolding of `IsZAPPL`. -/
theorem isZAPPL_def [Zero R] (φ : Fin n → X → R) (r : Fin n → X) :
    IsZAPPL φ r ↔ ∀ i a : Fin n, a < i → φ i (r a) = 0 :=
  Iff.rfl

/-- `IsZAPPL φ r` holds if and only if the univariate evaluation matrix `evalMatrix1D φ r` is
lower triangular (`a < i → (evalMatrix1D φ r) a i = 0`). -/
theorem isZAPPL_iff_isLowerTriangular [Zero R] (φ : Fin n → X → R) (r : Fin n → X) :
    IsZAPPL φ r ↔ (evalMatrix1D φ r).IsLowerTriangular :=
  ⟨fun h _ _ hai ↦ h _ _ hai, fun h _ _ hai ↦ h hai⟩

/-- When `IsZAPPL φ r` holds and `evalMatrix1D φ r` is invertible, its inverse
`(evalMatrix1D φ r)⁻¹` is also lower triangular. -/
theorem evalMatrix1D_inv_isLowerTriangular [CommRing R] (φ : Fin n → X → R) (r : Fin n → X)
    (hZ : IsZAPPL φ r) [Invertible (evalMatrix1D φ r)] :
    (evalMatrix1D φ r)⁻¹.IsLowerTriangular :=
  Matrix.blockTriangular_inv_of_blockTriangular ((isZAPPL_iff_isLowerTriangular φ r).mp hZ)

end IsZAPPL

/-- The unit lower-triangular ZAPPL transformation matrix `\tilde{A}`
constructed from a univariate basis `φ` and nodes `r` whose leading principal evaluation
submatrices are invertible. -/
noncomputable def zapplCoeffMatrix {n : ℕ} {X R : Type*} [CommRing R]
    (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hj : j.1 < i.1 then
      (let _ := hLead i;
      -(∑ a : Fin i.1,
        ((evalMatrix1D φ r).submatrix
          (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))⁻¹
          ⟨j.1, hj⟩ a * φ i (r ⟨a.1, lt_trans a.2 i.2⟩)))
    else
      if j = i then 1 else 0

/-- The 1-D ZAPPL basis `\tilde{φ}_i(x) = ∑_{j=0}^i \tilde{A}_{i, j} φ_j(x)`
obtained by applying `zapplCoeffMatrix` to `φ`. -/
noncomputable def zapplBasis {n : ℕ} {X R : Type*} [CommRing R]
    (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    (i : Fin n) (x : X) : R :=
  ∑ j : Fin n, zapplCoeffMatrix φ r hLead i j * φ j x

section ZAPPLConstruction

variable {n : ℕ} {X R : Type*} [CommRing R]

/-- Evaluation formula for `zapplBasis`. -/
theorem zapplBasis_apply (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    (i : Fin n) (x : X) :
    zapplBasis φ r hLead i x = ∑ j : Fin n, zapplCoeffMatrix φ r hLead i j * φ j x :=
  rfl

/-- Strictly lower entries of `zapplCoeffMatrix` (`j.1 < i.1`). -/
theorem zapplCoeffMatrix_apply_of_lt (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    {i j : Fin n} (hj : j.1 < i.1) :
    zapplCoeffMatrix φ r hLead i j =
      (let _ := hLead i;
      -(∑ a : Fin i.1,
        ((evalMatrix1D φ r).submatrix
          (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))⁻¹
          ⟨j.1, hj⟩ a * φ i (r ⟨a.1, lt_trans a.2 i.2⟩))) := by
  rw [zapplCoeffMatrix, Matrix.of_apply, dite_eq_left hj]

/-- Diagonal entries of `zapplCoeffMatrix` equal `1` (`\tilde{A}_{i, i} = 1`). -/
@[simp]
theorem zapplCoeffMatrix_self (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    (i : Fin n) :
    zapplCoeffMatrix φ r hLead i i = 1 := by
  simp [zapplCoeffMatrix]

/-- Strictly upper entries of `zapplCoeffMatrix` vanish (`i < j → \tilde{A}_{i, j} = 0`). -/
theorem zapplCoeffMatrix_eq_zero_of_lt (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    {i j : Fin n} (hij : i < j) :
    zapplCoeffMatrix φ r hLead i j = 0 := by
  have hnotlt : ¬ j.1 < i.1 := Nat.not_lt_of_ge (le_of_lt hij)
  have hne : j ≠ i := ne_of_gt hij
  rw [zapplCoeffMatrix, Matrix.of_apply, dite_eq_right]
  · simp [hne]
  · intro hlt
    exact absurd hlt hnotlt

/-- `zapplCoeffMatrix` is lower triangular. -/
theorem zapplCoeffMatrix_isLowerTriangular (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))) :
    (zapplCoeffMatrix φ r hLead).IsLowerTriangular :=
  fun _ _ hai ↦ zapplCoeffMatrix_eq_zero_of_lt φ r hLead hai

/-- **Construction of 1-D ZAPPL functions**: `zapplBasis φ r hLead` satisfies
`IsZAPPL`, i.e. `\tilde{φ}_i(r_a) = 0` for all `a < i`. -/
theorem zapplBasis_isZAPPL (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))) :
    IsZAPPL (zapplBasis φ r hLead) r := by
  intro i a hai
  let B_i := (evalMatrix1D φ r).submatrix
    (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))
  let _ := hLead i
  have hsplit : (∑ j : Fin n, zapplCoeffMatrix φ r hLead i j * φ j (r a)) =
      (∑ j : Fin i.1, zapplCoeffMatrix φ r hLead i ⟨j.1, lt_trans j.2 i.2⟩ *
        φ ⟨j.1, lt_trans j.2 i.2⟩ (r a)) + φ i (r a) := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert i
      (Finset.univ.image fun j : Fin i.1 ↦ (⟨j.1, lt_trans j.2 i.2⟩ : Fin n))))]
    · rw [Finset.sum_insert]
      · rw [zapplCoeffMatrix_self, one_mul, Finset.sum_image, add_comm]
        intro j1 _ j2 _ h12
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h12)
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro x hxi
        exact Nat.ne_of_lt x.2 (congrArg (Fin.val : Fin n → ℕ) hxi)
    · intro j _ hnot
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hnot
      have hjne : j ≠ i := hnot.1
      have hnotlt : ¬ j.1 < i.1 := fun hlt ↦ hnot.2 ⟨j.1, hlt⟩ rfl
      rw [zapplCoeffMatrix, Matrix.of_apply, dite_eq_right]
      · simp [hjne]
      · intro hlt
        exact absurd hlt hnotlt
  rw [zapplBasis, hsplit]
  have hsum_j :
      (∑ j : Fin i.1, zapplCoeffMatrix φ r hLead i ⟨j.1, lt_trans j.2 i.2⟩ *
        φ ⟨j.1, lt_trans j.2 i.2⟩ (r a)) =
      -(∑ b : Fin i.1, (B_i * B_i⁻¹) ⟨a.1, hai⟩ b * φ i (r ⟨b.1, lt_trans b.2 i.2⟩)) := by
    have hentry : ∀ j : Fin i.1,
        zapplCoeffMatrix φ r hLead i ⟨j.1, lt_trans j.2 i.2⟩ =
          -(∑ b : Fin i.1, B_i⁻¹ j b * φ i (r ⟨b.1, lt_trans b.2 i.2⟩)) := by
      intro j
      rw [zapplCoeffMatrix, Matrix.of_apply, dite_eq_left]
    simp only [hentry, neg_mul, Finset.sum_neg_distrib]
    congr 1
    change (∑ j : Fin i.1, (∑ b : Fin i.1, B_i⁻¹ j b * φ i (r ⟨b.1, lt_trans b.2 i.2⟩)) *
      φ ⟨j.1, lt_trans j.2 i.2⟩ (r a)) =
      ∑ b : Fin i.1, (B_i * B_i⁻¹) ⟨a.1, hai⟩ b * φ i (r ⟨b.1, lt_trans b.2 i.2⟩)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [B_i, Matrix.mul_apply, Matrix.submatrix_apply, evalMatrix1D_apply,
      Fin.castLE_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : Fin.castLE (Nat.le_of_lt i.2) j = ⟨j.1, lt_trans j.2 i.2⟩ := rfl
    rw [hcast]
    ring
  have hmul_id : B_i * B_i⁻¹ = 1 := Matrix.mul_inv_of_invertible B_i
  rw [hsum_j, hmul_id]
  have hdiag : (∑ b : Fin i.1, (1 : Matrix (Fin i.1) (Fin i.1) R) ⟨a.1, hai⟩ b *
      φ i (r ⟨b.1, lt_trans b.2 i.2⟩)) = φ i (r a) := by
    have hite : ∀ b : Fin i.1,
        (1 : Matrix (Fin i.1) (Fin i.1) R) ⟨a.1, hai⟩ b * φ i (r ⟨b.1, lt_trans b.2 i.2⟩) =
          if (⟨a.1, hai⟩ : Fin i.1) = b then φ i (r a) else 0 := by
      intro b
      rw [Matrix.one_apply]
      split_ifs with hab
      · subst hab; simp
      · simp
    simp [hite]
  rw [hdiag, neg_add_cancel]

/-- The ZAPPL evaluation matrix `\tilde{B}_{a, i} = \tilde{φ}_i(r_a)` factors as
`evalMatrix1D φ r * (zapplCoeffMatrix φ r hLead)ᵀ`. -/
theorem evalMatrix1D_zapplBasis_eq (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))) :
    evalMatrix1D (zapplBasis φ r hLead) r =
      evalMatrix1D φ r * (zapplCoeffMatrix φ r hLead)ᵀ := by
  ext a i
  simp only [evalMatrix1D_apply, zapplBasis, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For every prefix length `m ≤ n`, the first `m` ZAPPL functions span the exact same
`R`-submodule as the first `m` original basis functions. -/
theorem zapplBasis_span_eq (φ : Fin n → X → R) (r : Fin n → X)
    (hLead : ∀ i : Fin n,
      Invertible ((evalMatrix1D φ r).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2))))
    (m : ℕ) (hm : m ≤ n) :
    Submodule.span R
        (Set.range fun i : Fin m ↦ zapplBasis φ r hLead ⟨i.1, lt_of_lt_of_le i.2 hm⟩) =
      Submodule.span R
        (Set.range fun j : Fin m ↦ φ ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    have heq : (zapplBasis φ r hLead ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : X → R) =
        ∑ j : Fin m, zapplCoeffMatrix φ r hLead ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          ⟨j.1, lt_of_lt_of_le j.2 hm⟩ • φ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ := by
      ext x
      simp only [zapplBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun j : Fin m ↦ (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n)))]
      · rw [Finset.sum_image]
        intro j1 _ j2 _ h12
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h12)
      · intro j _ hnot
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnot
        have hj_ge : m ≤ j.1 := by
          by_contra hlt
          exact hnot ⟨j.1, Nat.lt_of_not_ge hlt⟩ rfl
        have hlt_ij : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin n) < j :=
          (lt_of_lt_of_le i.2 hj_ge : i.1 < j.1)
        rw [zapplCoeffMatrix_eq_zero_of_lt φ r hLead hlt_ij, zero_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨jval, hjval⟩ := j
    induction jval using Nat.strong_induction_on with
    | ind jval ih =>
      have hdecomp : φ ⟨jval, lt_of_lt_of_le hjval hm⟩ =
          zapplBasis φ r hLead ⟨jval, lt_of_lt_of_le hjval hm⟩ -
            ∑ k : Fin jval, zapplCoeffMatrix φ r hLead ⟨jval, lt_of_lt_of_le hjval hm⟩
              ⟨k.1, lt_of_lt_of_le (lt_trans k.2 hjval) hm⟩ •
              φ ⟨k.1, lt_of_lt_of_le (lt_trans k.2 hjval) hm⟩ := by
        ext x
        simp only [zapplBasis, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsplit :
            (∑ l : Fin n,
              zapplCoeffMatrix φ r hLead ⟨jval, lt_of_lt_of_le hjval hm⟩ l * φ l x) =
            (∑ k : Fin jval, zapplCoeffMatrix φ r hLead ⟨jval, lt_of_lt_of_le hjval hm⟩
              ⟨k.1, lt_of_lt_of_le (lt_trans k.2 hjval) hm⟩ *
              φ ⟨k.1, lt_of_lt_of_le (lt_trans k.2 hjval) hm⟩ x) +
            φ ⟨jval, lt_of_lt_of_le hjval hm⟩ x := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert ⟨jval, lt_of_lt_of_le hjval hm⟩
            (Finset.univ.image fun k : Fin jval ↦
              (⟨k.1, lt_of_lt_of_le (lt_trans k.2 hjval) hm⟩ : Fin n))))]
          · rw [Finset.sum_insert, zapplCoeffMatrix_self, one_mul, Finset.sum_image, add_comm]
            · intro k1 _ k2 _ h12
              exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h12)
            · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro k hk
              exact Nat.ne_of_lt k.2 (congrArg (Fin.val : Fin n → ℕ) hk)
          · intro l _ hnot
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
              not_exists] at hnot
            have hl_ne : l ≠ ⟨jval, lt_of_lt_of_le hjval hm⟩ := hnot.1
            have hl_notlt : ¬ l.1 < jval := fun hlt ↦ hnot.2 ⟨l.1, hlt⟩ rfl
            have hl_gt : (⟨jval, lt_of_lt_of_le hjval hm⟩ : Fin n) < l :=
              lt_of_le_of_ne (Nat.le_of_not_lt hl_notlt) hl_ne.symm
            rw [zapplCoeffMatrix_eq_zero_of_lt φ r hLead hl_gt, zero_mul]
        rw [hsplit]
        ring
      change φ ⟨jval, lt_of_lt_of_le hjval hm⟩ ∈ _
      rw [hdecomp]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨⟨jval, hjval⟩, rfl⟩) ?_
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      exact ih k.1 k.2 (lt_trans k.2 hjval)

end ZAPPLConstruction

end Papers.arxiv_2110_00856
