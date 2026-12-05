module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Polynomial in Non-Commutative
   Algebra", arXiv:2112.00613 (v1), https://arxiv.org/abs/2112.00613. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00613.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.CentralSimple.Opposite
public import TauCeti.Algebra.Central.Quaternion
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor Representation Theorems and Linear Equations over Associative Algebras

Formalization of the tensor representation theorems for linear and multilinear maps over central
simple algebras (in particular the real quaternions `ℍ[ℝ]`), homogeneous polynomial
representations, structure-constant matrix coordinates, nonsingular and inverse tensors, and linear
equation solution criteria from Sections 1, 2, 4, and 10 of Aleks Kleyn, *Polynomial in
Non-Commutative Algebra* (`arXiv:2112.00613v1`), under standard Lean axioms.

## Main declarations

- `quatTensorOpEquivEnd`, `tensorEndAct`, `existsUnique_quat_tensor_repr`: identification
  `ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Module.End ℝ ℍ[ℝ]` and left action on endomorphisms.
- `tensorEvalMulti_bijective`, `tensorEvalMultiEquiv`, `quatTensorEvalMultiEquiv`: isomorphism
  `(⨂[K]^(n + 1) A) ≃ₗ[K] MultilinearMap K (fun _ : Fin n ↦ A) A` for any finite-dimensional
  central simple `K`-algebra `A`, specialized to `ℍ[ℝ]`.
- `exists_tensor_of_isHomogeneousPoly`, `quat_exists_tensor_of_isHomogeneousPoly`: every
  homogeneous polynomial of degree `n` on a finite-dimensional central simple algebra is
  represented by a tensor in `⨂[K]^(n + 1) A`.
- `structConst`, `basis_mul_eq_sum`, `tensorOpBasis`, `mulLeftRight_eq_sum_basis`,
  `toMatrix_mulLeftRight_apply`, `mulLeftRight_eq_iff_mulVec`: structure constants and coordinate
  matrix equations for `a ∘ x = b`.
- `IsNonsingularTensor`, `isNonsingularTensor_iff_isUnit`, `isNonsingularTensor_iff_bijective`,
  `exists_inverse_mulLeftRight`, `existsUnique_tensor_inv_of_injective`,
  `tensor_mul_eq_one_coords`: nonsingular tensors, Cayley–Hamilton inverse tensors, and the
  structure-constant inversion equations.
- `inverseTensor`, `existsUnique_sol_of_isNonsingularTensor`, `exists_sol_iff_mem_range`,
  `infinite_sols_of_singular`, `linear_poly_factor_of_isNonsingular`: solution trichotomy for
  linear equations and factorization of nonsingular linear polynomials.

## Source correspondence

- `Stmt.Module.English.tex` (`representation of algebra H2 in LH`),
  `Preface.Monomial.English.tex` (`representation of algebra An in LAnA`, Section 2 homogeneous
  polynomial representation, Section 4 linear equations, `nonsingular tensor`, `inverse tensor`),
  and `Text.Monomial.English.tex` (Section 10 factorization of nonsingular linear polynomials),
  `arXiv:2112.00613v1`.
-/

public section

namespace Papers.arxiv_2112_00613

open scoped TensorProduct Quaternion

/-! ### Part 1: Tensor Representations of Linear and Multilinear Maps -/

section EndomorphismRepresentation

/-- The canonical `ℝ`-algebra isomorphism `ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Module.End ℝ ℍ[ℝ]` sending
`a ⊗ₜ op b` to `x ↦ a * x * b`. -/
noncomputable def quatTensorOpEquivEnd : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Module.End ℝ ℍ[ℝ] := by
  have := IsSimpleRing.isAzumaya ℝ ℍ[ℝ]
  exact TauCeti.Algebra.tensorOpAlgEquivEnd ℝ ℍ[ℝ]

@[simp]
theorem quatTensorOpEquivEnd_tmul_apply (a : ℍ[ℝ]) (b : ℍ[ℝ]ᵐᵒᵖ) (x : ℍ[ℝ]) :
    quatTensorOpEquivEnd (a ⊗ₜ[ℝ] b) x = a * x * b.unop := by
  have := IsSimpleRing.isAzumaya ℝ ℍ[ℝ]
  exact TauCeti.Algebra.tensorOpAlgEquivEnd_tmul_apply ℝ ℍ[ℝ] a b x

theorem quatTensorOpEquivEnd_apply (t : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ) :
    quatTensorOpEquivEnd t = AlgHom.mulLeftRight ℝ ℍ[ℝ] t := by
  refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · apply LinearMap.ext
    intro x
    rw [quatTensorOpEquivEnd_tmul_apply, AlgHom.mulLeftRight_apply]
  · rw [map_add, map_add, hu, hv]

/-- Left action of `A ⊗[R] Aᵐᵒᵖ` on `Module.End R A` by post-composition with
`AlgHom.mulLeftRight R A`, sending `(a ⊗ₜ op b, g)` to `x ↦ a * g x * b`. -/
noncomputable def tensorEndAct (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t : A ⊗[R] Aᵐᵒᵖ) (g : Module.End R A) : Module.End R A :=
  (AlgHom.mulLeftRight R A t).comp g

theorem tensorEndAct_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t : A ⊗[R] Aᵐᵒᵖ) (g : Module.End R A) :
    tensorEndAct R A t g = (AlgHom.mulLeftRight R A t).comp g := by
  rfl

@[simp]
theorem tensorEndAct_tmul_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (a : A) (b : Aᵐᵒᵖ) (g : Module.End R A) (x : A) :
    tensorEndAct R A (a ⊗ₜ[R] b) g x = a * g x * b.unop := by
  simp [tensorEndAct_def, AlgHom.mulLeftRight_apply]

@[simp]
theorem tensorEndAct_mul (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t₁ t₂ : A ⊗[R] Aᵐᵒᵖ) (g : Module.End R A) :
    tensorEndAct R A (t₁ * t₂) g = tensorEndAct R A t₁ (tensorEndAct R A t₂ g) := by
  rw [tensorEndAct_def, tensorEndAct_def, tensorEndAct_def, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_assoc]

@[simp]
theorem tensorEndAct_one (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (g : Module.End R A) :
    tensorEndAct R A 1 g = g := by
  rw [tensorEndAct_def, map_one, Module.End.one_eq_id, LinearMap.id_comp]

@[simp]
theorem tensorEndAct_id (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t : A ⊗[R] Aᵐᵒᵖ) :
    tensorEndAct R A t LinearMap.id = AlgHom.mulLeftRight R A t := by
  rw [tensorEndAct_def, LinearMap.comp_id]

theorem tensorEndAct_add_left (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t₁ t₂ : A ⊗[R] Aᵐᵒᵖ) (g : Module.End R A) :
    tensorEndAct R A (t₁ + t₂) g = tensorEndAct R A t₁ g + tensorEndAct R A t₂ g := by
  rw [tensorEndAct_def, tensorEndAct_def, tensorEndAct_def, map_add, LinearMap.add_comp]

theorem tensorEndAct_add_right (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (t : A ⊗[R] Aᵐᵒᵖ) (g₁ g₂ : Module.End R A) :
    tensorEndAct R A t (g₁ + g₂) = tensorEndAct R A t g₁ + tensorEndAct R A t g₂ := by
  rw [tensorEndAct_def, tensorEndAct_def, tensorEndAct_def, LinearMap.comp_add]

/-- Every `ℝ`-linear endomorphism of `ℍ[ℝ]` admits a unique tensor representation in
`ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ`. -/
theorem existsUnique_quat_tensor_repr (f : Module.End ℝ ℍ[ℝ]) :
    ∃! t : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ, AlgHom.mulLeftRight ℝ ℍ[ℝ] t = f :=
  (IsSimpleRing.mulLeftRight_bijective ℝ ℍ[ℝ]).existsUnique f

end EndomorphismRepresentation

section MultilinearRepresentation

private noncomputable def coordProjOp {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
    (b : Module.Basis ι K A) (i : ι) : (A ⊗[K] Aᵐᵒᵖ) →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp
    (LinearMap.lTensor A ((b.coord i).comp (MulOpposite.opLinearEquiv K).symm.toLinearMap))

private theorem coordProjOp_tmul {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
    (b : Module.Basis ι K A) (i : ι) (a : A) (v : Aᵐᵒᵖ) :
    coordProjOp b i (a ⊗ₜ[K] v) = b.repr v.unop i • a := by
  simp [coordProjOp]

private theorem sum_coordProjOp_mul_basis {K A ι : Type*} [Field K] [Ring A]
    [Algebra K A] [Fintype ι]
    (b : Module.Basis ι K A) (t : A ⊗[K] Aᵐᵒᵖ) (x : A) :
    ∑ i, coordProjOp b i t * x * b i = AlgHom.mulLeftRight K A t x := by
  refine TensorProduct.inductionOn t (fun a v ↦ ?_) (fun t₁ t₂ ht₁ ht₂ ↦ ?_)
  · have hterm : ∀ i, coordProjOp b i (a ⊗ₜ[K] v) * x * b i =
        (a * x) * (b.repr v.unop i • b i) := by
      intro i
      rw [coordProjOp_tmul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    simp_rw [hterm]
    rw [← Finset.mul_sum, b.sum_repr v.unop, AlgHom.mulLeftRight_apply]
  · simp only [map_add, add_mul, Finset.sum_add_distrib, LinearMap.add_apply, ht₁, ht₂]

/-- For any finite-dimensional central simple `K`-algebra `A` and any `n : ℕ`, the canonical
evaluation map `tensorEvalMulti K A n : (⨂[K]^(n + 1) A) →ₗ[K] MultilinearMap K (Fin n → A) A`
is bijective. -/
theorem tensorEvalMulti_bijective (K A : Type*) [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [Algebra.IsCentral K A] [Module.Finite K A] :
    ∀ n : ℕ, Function.Bijective (tensorEvalMulti K A n)
  | 0 => by
      let inv0 : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ A) A → ⨂[K]^1 A :=
        fun f ↦ (tensorOneEquiv K A).symm (f Fin.elim0)
      refine Function.bijective_iff_has_inverse.mpr ⟨inv0, ?_, ?_⟩
      · intro t
        refine PiTensorProduct.induction_on t ?_ ?_
        · intro r c
          have h1 : tensorEvalMulti K A 0 (r • PiTensorProduct.tprod K c) Fin.elim0 = r • c 0 := by
            rw [map_smul, smul_apply, tensorEvalMulti_tprod, interleaveProd_zero]
          have hc : (fun _ : Fin 1 ↦ c 0) = c := by
            ext i
            rw [Fin.eq_zero i]
          dsimp only [inv0]
          rw [h1, map_smul, tensorOneEquiv_symm_apply, hc]
        · intro u v hu hv
          dsimp only [inv0] at hu hv ⊢
          rw [map_add, add_apply, map_add, hu, hv]
      · intro f
        ext x
        have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
        subst hx
        simp [inv0]
  | n + 1 => by
      have := IsSimpleRing.isAzumaya K A
      let ih := tensorEvalMulti_bijective K A n
      let e_n : (⨂[K]^(n + 1) A) ≃ₗ[K] MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) A :=
        LinearEquiv.ofBijective (tensorEvalMulti K A n) ih
      let b := Module.finBasis K A
      let φ := TauCeti.Algebra.tensorOpAlgEquivEnd K A
      have hφ_apply : ∀ t : A ⊗[K] Aᵐᵒᵖ, φ t = AlgHom.mulLeftRight K A t := by
        intro t
        refine TensorProduct.inductionOn t (fun a v ↦ ?_) (fun u v hu hv ↦ ?_)
        · apply LinearMap.ext
          intro z
          simp [φ, AlgHom.mulLeftRight_apply]
        · rw [map_add, map_add, hu, hv]
      let compI (i : Fin (Module.finrank K A))
          (F : MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ A) A) :
          MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) A :=
        ((coordProjOp b i).comp φ.symm.toLinearMap).compMultilinearMap F.curryRight
      let inv : MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ A) A → ⨂[K]^(n + 2) A :=
        fun F ↦ (tensorSplitLast K A n).symm (∑ i, e_n.symm (compI i F) ⊗ₜ[K] b i)
      have hinv_add : ∀ F₁ F₂, inv (F₁ + F₂) = inv F₁ + inv F₂ := by
        intro F₁ F₂
        have hcomp : ∀ i, compI i (F₁ + F₂) = compI i F₁ + compI i F₂ := by
          intro i; ext y
          have hcur : (F₁ + F₂).curryRight y = F₁.curryRight y + F₂.curryRight y := by
            apply LinearMap.ext
            intro z
            simp [MultilinearMap.curryRight_apply]
          change coordProjOp b i (φ.symm ((F₁ + F₂).curryRight y)) =
            coordProjOp b i (φ.symm (F₁.curryRight y)) +
              coordProjOp b i (φ.symm (F₂.curryRight y))
          rw [hcur, map_add, map_add]
        simp only [inv, hcomp, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
      · intro t
        suffices hs : ∀ s : (⨂[K]^(n + 1) A) ⊗[K] A,
            inv (tensorEvalMulti K A (n + 1) ((tensorSplitLast K A n).symm s)) =
              (tensorSplitLast K A n).symm s by
          simpa using hs (tensorSplitLast K A n t)
        intro s
        refine TensorProduct.inductionOn s (fun u v ↦ ?_)
          (fun s₁ s₂ hs₁ hs₂ ↦ by rw [map_add, map_add, hinv_add, hs₁, hs₂])
        have hcomp : ∀ i,
            compI i (tensorEvalMulti K A (n + 1) ((tensorSplitLast K A n).symm (u ⊗ₜ[K] v))) =
              e_n (b.repr v i • u) := by
          intro i; ext y
          have hcur :
              (tensorEvalMulti K A (n + 1)
                  ((tensorSplitLast K A n).symm (u ⊗ₜ[K] v))).curryRight y =
                φ (tensorEvalMulti K A n u y ⊗ₜ[K] MulOpposite.op v) := by
            apply LinearMap.ext
            intro z
            rw [MultilinearMap.curryRight_apply, tensorEvalMulti_splitLast_symm,
              Fin.init_snoc, Fin.snoc_last]
            exact (TauCeti.Algebra.tensorOpAlgEquivEnd_tmul_apply K A _ _ z).symm
          change coordProjOp b i
              (φ.symm ((tensorEvalMulti K A (n + 1)
                ((tensorSplitLast K A n).symm (u ⊗ₜ[K] v))).curryRight y)) =
            tensorEvalMulti K A n (b.repr v i • u) y
          rw [hcur, φ.symm_apply_apply, coordProjOp_tmul, MulOpposite.unop_op,
            map_smul, smul_apply]
        simp only [inv, hcomp, LinearEquiv.symm_apply_apply, TensorProduct.smul_tmul,
          ← TensorProduct.tmul_sum, b.sum_repr v]
      · intro F
        ext x
        simp only [inv, map_sum, sum_apply, tensorEvalMulti_splitLast_symm]
        have hstep : ∀ i,
            tensorEvalMulti K A n (e_n.symm (compI i F)) (Fin.init x) =
              coordProjOp b i (φ.symm (F.curryRight (Fin.init x))) := by
          intro i
          have he : tensorEvalMulti K A n (e_n.symm (compI i F)) = compI i F :=
            e_n.apply_symm_apply (compI i F)
          rw [he]
          rfl
        simp_rw [hstep]
        rw [sum_coordProjOp_mul_basis b (φ.symm (F.curryRight (Fin.init x))) (x (Fin.last n)),
          ← hφ_apply, φ.apply_symm_apply, MultilinearMap.curryRight_apply, Fin.snoc_init_self]

/-- The canonical `K`-linear equivalence
`(⨂[K]^(n + 1) A) ≃ₗ[K] MultilinearMap K (fun _ : Fin n ↦ A) A` for any finite-dimensional
central simple `K`-algebra `A`. -/
noncomputable def tensorEvalMultiEquiv (K A : Type*) [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [Algebra.IsCentral K A] [Module.Finite K A] (n : ℕ) :
    (⨂[K]^(n + 1) A) ≃ₗ[K] MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) A :=
  LinearEquiv.ofBijective (tensorEvalMulti K A n) (tensorEvalMulti_bijective K A n)

@[simp]
theorem tensorEvalMultiEquiv_apply (K A : Type*) [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [Algebra.IsCentral K A] [Module.Finite K A] (n : ℕ) (t : ⨂[K]^(n + 1) A) :
    tensorEvalMultiEquiv K A n t = tensorEvalMulti K A n t := by
  rfl

/-- Specialization of `tensorEvalMultiEquiv` to the real quaternion algebra `ℍ[ℝ]`. -/
noncomputable def quatTensorEvalMultiEquiv (n : ℕ) :
    (⨂[ℝ]^(n + 1) ℍ[ℝ]) ≃ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ ℍ[ℝ]) ℍ[ℝ] :=
  tensorEvalMultiEquiv ℝ ℍ[ℝ] n

@[simp]
theorem quatTensorEvalMultiEquiv_apply (n : ℕ) (t : ⨂[ℝ]^(n + 1) ℍ[ℝ]) :
    quatTensorEvalMultiEquiv n t = tensorEvalMulti ℝ ℍ[ℝ] n t := by
  rfl

/-- Every permuted tensor action `tensorPermAction K A n d σ f` is uniquely represented by a
tensor in `⨂[K]^(n + 1) A`. -/
theorem existsUnique_tensor_of_tensorPermAction (K A : Type*) [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [Algebra.IsCentral K A] [Module.Finite K A] (n : ℕ)
    (d : ⨂[K]^(n + 1) A) (σ : Equiv.Perm (Fin n)) (f : Fin n → Module.End K A) :
    ∃! d' : ⨂[K]^(n + 1) A, tensorEvalMulti K A n d' = tensorPermAction K A n d σ f :=
  (tensorEvalMulti_bijective K A n).existsUnique (tensorPermAction K A n d σ f)

/-- For the identity permutation and identity endomorphisms on `ℍ[ℝ]`, `tensorPermAction` agrees
with `quatTensorEvalMultiEquiv`. -/
theorem quat_tensorPermAction_id (n : ℕ) (d : ⨂[ℝ]^(n + 1) ℍ[ℝ]) :
    tensorPermAction ℝ ℍ[ℝ] n d 1 (fun _ ↦ LinearMap.id) = quatTensorEvalMultiEquiv n d := by
  rw [quatTensorEvalMultiEquiv_apply]
  exact tensorPermAction_id ℝ ℍ[ℝ] n d

/-- Every homogeneous polynomial of degree `n` on a finite-dimensional central simple `K`-algebra
`A` is represented by a tensor `p' ∈ ⨂[K]^(n + 1) A`. -/
theorem exists_tensor_of_isHomogeneousPoly (K A : Type*) [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [Algebra.IsCentral K A] [Module.Finite K A] {n : ℕ} {p : A → A}
    (hp : IsHomogeneousPoly K A n p) :
    ∃ p' : ⨂[K]^(n + 1) A, ∀ x : A, p x = tensorEvalHomog K A n p' x := by
  rcases (isHomogeneousPoly_iff K A n p).mp hp with ⟨f, hf⟩
  obtain ⟨p', hp'⟩ := (tensorEvalMulti_bijective K A n).2 f
  refine ⟨p', fun x ↦ ?_⟩
  rw [hf x, tensorEvalHomog_apply, hp']

/-- Every homogeneous polynomial of degree `n` on `ℍ[ℝ]` is represented by a tensor
`p' ∈ ⨂[ℝ]^(n + 1) ℍ[ℝ]`. -/
theorem quat_exists_tensor_of_isHomogeneousPoly {n : ℕ} {p : ℍ[ℝ] → ℍ[ℝ]}
    (hp : IsHomogeneousPoly ℝ ℍ[ℝ] n p) :
    ∃ p' : ⨂[ℝ]^(n + 1) ℍ[ℝ], ∀ x : ℍ[ℝ], p x = tensorEvalHomog ℝ ℍ[ℝ] n p' x :=
  exists_tensor_of_isHomogeneousPoly ℝ ℍ[ℝ] hp

end MultilinearRepresentation

/-! ### Part 2: Structure Constants, Nonsingular Tensors, and Linear Equations -/

section LinearEquations

variable {F A ι : Type*} [Field F] [Ring A] [Algebra F A]

/-- The structure constant `C^k_{ij}` of an `F`-algebra `A` relative to a basis `e`, defined by
`e i * e j = ∑ k, structConst e k i j • e k`. -/
noncomputable def structConst (e : Module.Basis ι F A) (k i j : ι) : F :=
  e.repr (e i * e j) k

theorem structConst_def (e : Module.Basis ι F A) (k i j : ι) :
    structConst e k i j = e.repr (e i * e j) k := by
  rfl

/-- Basis multiplication expansion in terms of the structure constants `structConst e`. -/
theorem basis_mul_eq_sum [Fintype ι] (e : Module.Basis ι F A) (i j : ι) :
    e i * e j = ∑ k, structConst e k i j • e k :=
  (e.sum_repr (e i * e j)).symm

/-- The induced basis `e_i ⊗ op e_j` of `A ⊗[F] Aᵐᵒᵖ` associated to a basis `e` of `A`. -/
noncomputable def tensorOpBasis (e : Module.Basis ι F A) :
    Module.Basis (ι × ι) F (A ⊗[F] Aᵐᵒᵖ) :=
  e.tensorProduct (e.map (MulOpposite.opLinearEquiv F))

@[simp]
theorem tensorOpBasis_apply (e : Module.Basis ι F A) (i j : ι) :
    tensorOpBasis e (i, j) = e i ⊗ₜ[F] MulOpposite.op (e j) := by
  simp [tensorOpBasis]

/-- Standard form of the linear operator `AlgHom.mulLeftRight F A a` relative to a finite basis
`e`: `a ∘ x = ∑ i, ∑ j, a^{ij} • (e i * x * e j)`. -/
theorem mulLeftRight_eq_sum_basis [Fintype ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) (x : A) :
    AlgHom.mulLeftRight F A a x =
      ∑ i, ∑ j, (tensorOpBasis e).repr a (i, j) • (e i * x * e j) := by
  have ha : a = ∑ p : ι × ι, (tensorOpBasis e).repr a p • tensorOpBasis e p :=
    ((tensorOpBasis e).sum_repr a).symm
  conv_lhs => rw [ha]
  rw [map_sum, LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, tensorOpBasis_apply, AlgHom.mulLeftRight_apply,
    MulOpposite.unop_op]

/-- Explicit matrix entry formula `a^j_i = ∑_{k,r,p} a^{kr} C^p_{ki} C^j_{pr}` for the linear
operator `AlgHom.mulLeftRight F A a` in basis `e`. -/
theorem toMatrix_mulLeftRight_apply [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) (j i : ι) :
    LinearMap.toMatrix e e (AlgHom.mulLeftRight F A a) j i =
      ∑ k, ∑ r, ∑ p, (tensorOpBasis e).repr a (k, r) *
        structConst e p k i * structConst e j p r := by
  rw [LinearMap.toMatrix_apply, ← e.coord_apply j]
  rw [mulLeftRight_eq_sum_basis e a (e i), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, basis_mul_eq_sum e k i, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, e.coord_apply, ← structConst_def, mul_assoc]

/-- Coordinate equivalence between `a ∘ x = b` in `A` and the matrix equation `A *ᵥ x = b`. -/
theorem mulLeftRight_eq_iff_mulVec [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) (x b : A) :
    AlgHom.mulLeftRight F A a x = b ↔
      (LinearMap.toMatrix e e (AlgHom.mulLeftRight F A a)).mulVec (e.repr x) = e.repr b := by
  rw [LinearMap.toMatrix_mulVec_repr, DFunLike.coe_injective.eq_iff, e.repr.injective.eq_iff]

/-- A tensor `a ∈ A ⊗[F] Aᵐᵒᵖ` is nonsingular relative to a finite basis `e` if the matrix of
`AlgHom.mulLeftRight F A a` in basis `e` has nonzero determinant. -/
def IsNonsingularTensor [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) : Prop :=
  (LinearMap.toMatrix e e (AlgHom.mulLeftRight F A a)).det ≠ 0

@[simp]
theorem isNonsingularTensor_iff [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) :
    IsNonsingularTensor e a ↔
      (LinearMap.toMatrix e e (AlgHom.mulLeftRight F A a)).det ≠ 0 := by
  rfl

/-- Nonsingularity of `a` is equivalent to `AlgHom.mulLeftRight F A a` being a unit in
`Module.End F A` (and is therefore independent of the choice of basis `e`). -/
theorem isNonsingularTensor_iff_isUnit [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) :
    IsNonsingularTensor e a ↔ IsUnit (AlgHom.mulLeftRight F A a) := by
  have _ : Module.Finite F A := Module.Finite.of_basis e
  have _ : Module.Free F A := Module.Free.of_basis e
  rw [isNonsingularTensor_iff, LinearMap.det_toMatrix, ← isUnit_iff_ne_zero,
    LinearMap.isUnit_iff_isUnit_det]

/-- Nonsingularity of `a` is equivalent to bijectivity of `AlgHom.mulLeftRight F A a`. -/
theorem isNonsingularTensor_iff_bijective [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    (a : A ⊗[F] Aᵐᵒᵖ) :
    IsNonsingularTensor e a ↔ Function.Bijective (AlgHom.mulLeftRight F A a) := by
  rw [isNonsingularTensor_iff_isUnit, Module.End.isUnit_iff]

/-- Existence of a two-sided operator inverse tensor via Cayley–Hamilton for any nonsingular
tensor in any finite-dimensional associative `F`-algebra `A`. -/
theorem exists_inverse_mulLeftRight [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A}
    {a : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e a) :
    ∃ c : A ⊗[F] Aᵐᵒᵖ,
      (∀ x, AlgHom.mulLeftRight F A c (AlgHom.mulLeftRight F A a x) = x) ∧
      (∀ b, AlgHom.mulLeftRight F A a (AlgHom.mulLeftRight F A c b) = b) := by
  have _ : Module.Finite F A := Module.Finite.of_basis e
  have _ : Module.Free F A := Module.Free.of_basis e
  let f : Module.End F A := AlgHom.mulLeftRight F A a
  have hfdet : f.det ≠ 0 := by
    rw [← LinearMap.det_toMatrix e f]
    exact (isNonsingularTensor_iff e a).mp ha
  let p : Polynomial F := f.charpoly
  have hc0 : p.coeff 0 ≠ 0 := by
    have heval : p.eval 0 = (-1 : F) ^ Module.finrank F A * f.det := by
      rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul F f, LinearMap.det_smul]
    rw [← Polynomial.coeff_zero_eq_eval_zero] at heval
    rw [heval]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hfdet
  let q : Polynomial F := Polynomial.C (-(p.coeff 0)⁻¹) * p.divX
  have hqX : Polynomial.aeval f (q * Polynomial.X) = 1 := by
    have hmul : q * Polynomial.X =
        Polynomial.C (-(p.coeff 0)⁻¹) * (p - Polynomial.C (p.coeff 0)) := by
      have hdiv : p.divX * Polynomial.X = p - Polynomial.C (p.coeff 0) :=
        eq_sub_of_add_eq (Polynomial.divX_mul_X_add p)
      rw [mul_assoc, hdiv]
    have hconst : -(algebraMap F (Module.End F A) (-(p.coeff 0)⁻¹) *
        algebraMap F (Module.End F A) (p.coeff 0)) = 1 := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one, neg_neg]
    rw [hmul, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_C,
      LinearMap.aeval_self_charpoly, zero_sub, mul_neg, hconst]
  refine ⟨Polynomial.aeval a q, ?_, ?_⟩
  · intro x
    have hcomp : AlgHom.mulLeftRight F A (Polynomial.aeval a q) * f = 1 := by
      rw [← Polynomial.aeval_algHom_apply (AlgHom.mulLeftRight F A) a q]
      simpa [map_mul] using hqX
    exact LinearMap.congr_fun hcomp x
  · intro b
    have hcomp : f * AlgHom.mulLeftRight F A (Polynomial.aeval a q) = 1 := by
      rw [← Polynomial.aeval_algHom_apply (AlgHom.mulLeftRight F A) a q]
      have hXq : Polynomial.aeval f (Polynomial.X * q) = 1 := by
        rw [mul_comm]; exact hqX
      simpa [map_mul] using hXq
    exact LinearMap.congr_fun hcomp b

/-- An inverse tensor `a⁻¹ ∈ A ⊗[F] Aᵐᵒᵖ` associated to a nonsingular tensor `a`, whose action
via `AlgHom.mulLeftRight F A` is the two-sided inverse of `AlgHom.mulLeftRight F A a`. -/
noncomputable def inverseTensor [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F A)
    {a : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e a) : A ⊗[F] Aᵐᵒᵖ :=
  Classical.choose (exists_inverse_mulLeftRight ha)

theorem mulLeftRight_inverseTensor_left [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A}
    {a : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e a) (x : A) :
    AlgHom.mulLeftRight F A (inverseTensor e ha) (AlgHom.mulLeftRight F A a x) = x :=
  (Classical.choose_spec (exists_inverse_mulLeftRight ha)).1 x

theorem mulLeftRight_inverseTensor_right [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A}
    {a : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e a) (b : A) :
    AlgHom.mulLeftRight F A a (AlgHom.mulLeftRight F A (inverseTensor e ha) b) = b :=
  (Classical.choose_spec (exists_inverse_mulLeftRight ha)).2 b

/-- When `AlgHom.mulLeftRight F A` is injective (e.g. for any central simple algebra),
`inverseTensor e ha` is an exact two-sided multiplicative inverse of `a` in `A ⊗[F] Aᵐᵒᵖ`. -/
theorem mul_inverseTensor_of_injective [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A}
    {a : A ⊗[F] Aᵐᵒᵖ} (hinj : Function.Injective (AlgHom.mulLeftRight F A))
    (ha : IsNonsingularTensor e a) :
    a * inverseTensor e ha = 1 ∧ inverseTensor e ha * a = 1 := by
  constructor
  · apply hinj
    apply LinearMap.ext
    intro b
    rw [map_mul, map_one, Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, mulLeftRight_inverseTensor_right]
  · apply hinj
    apply LinearMap.ext
    intro x
    rw [map_mul, map_one, Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, mulLeftRight_inverseTensor_left]

/-- When `AlgHom.mulLeftRight F A` is injective, a nonsingular tensor `a` has a unique two-sided
multiplicative inverse in `A ⊗[F] Aᵐᵒᵖ`. -/
theorem existsUnique_tensor_inv_of_injective [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A}
    {a : A ⊗[F] Aᵐᵒᵖ} (hinj : Function.Injective (AlgHom.mulLeftRight F A))
    (ha : IsNonsingularTensor e a) :
    ∃! c : A ⊗[F] Aᵐᵒᵖ, a * c = 1 ∧ c * a = 1 := by
  refine ⟨inverseTensor e ha, mul_inverseTensor_of_injective hinj ha, ?_⟩
  rintro c ⟨_, hca⟩
  have h1 := (mul_inverseTensor_of_injective hinj ha).1
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * (a * inverseTensor e ha) := by rw [h1]
    _ = (c * a) * inverseTensor e ha := (mul_assoc c a _).symm
    _ = 1 * inverseTensor e ha := by rw [hca]
    _ = inverseTensor e ha := one_mul _

/-- Structure-constant coordinate equation `δ^r_{i₀} δ^s_{i₀} = ∑ a^{ij} c^{pq} C^r_{ip} C^s_{qj}`
for a pair of mutually inverse tensors `a * c = 1` in a basis `e` with `e i₀ = 1`. -/
theorem tensor_mul_eq_one_coords [Fintype ι] [DecidableEq ι] {e : Module.Basis ι F A} {i₀ : ι}
    (h1 : e i₀ = 1) {a c : A ⊗[F] Aᵐᵒᵖ} (hac : a * c = 1) (r s : ι) :
    (if r = i₀ then (1 : F) else 0) * (if s = i₀ then (1 : F) else 0) =
      ∑ i, ∑ j, ∑ p, ∑ q,
        (tensorOpBasis e).repr a (i, j) * (tensorOpBasis e).repr c (p, q) *
          structConst e r i p * structConst e s q j := by
  let B := tensorOpBasis e
  have h1B : (1 : A ⊗[F] Aᵐᵒᵖ) = B (i₀, i₀) := by
    rw [tensorOpBasis_apply, h1]
    rfl
  have hlhs : (B.coord (r, s)) (1 : A ⊗[F] Aᵐᵒᵖ) =
      (if r = i₀ then (1 : F) else 0) * (if s = i₀ then (1 : F) else 0) := by
    rw [B.coord_apply, h1B, B.repr_self, Finsupp.single_apply]
    by_cases hr : r = i₀ <;> by_cases hs : s = i₀
    · subst hr; subst hs; simp
    · subst hr
      have hne : (r, r) ≠ (r, s) := fun h ↦ hs (Prod.mk.inj h).2.symm
      simp [hs, hne]
    · subst hs
      have hne : (s, s) ≠ (r, s) := fun h ↦ hr (Prod.mk.inj h).1.symm
      simp [hr, hne]
    · have hne : (i₀, i₀) ≠ (r, s) := fun h ↦ hr (Prod.mk.inj h).1.symm
      simp [hr, hs, hne]
  rw [← hlhs, ← hac]
  have ha : a = ∑ i, ∑ j, B.repr a (i, j) • B (i, j) := by
    have h := (B.sum_repr a).symm
    rwa [Fintype.sum_prod_type] at h
  have hc : c = ∑ p, ∑ q, B.repr c (p, q) • B (p, q) := by
    have h := (B.sum_repr c).symm
    rwa [Fintype.sum_prod_type] at h
  have hbasis_mul : ∀ i j p q,
      (B.coord (r, s)) (B (i, j) * B (p, q)) = structConst e r i p * structConst e s q j := by
    intro i j p q
    have hop : MulOpposite.op (∑ k, structConst e k q j • e k) =
        ∑ k, structConst e k q j • MulOpposite.op (e k) :=
      map_sum (MulOpposite.opLinearEquiv F) (fun k ↦ structConst e k q j • e k) Finset.univ
    have hprod : B (i, j) * B (p, q) =
        ∑ r', ∑ s', (structConst e r' i p * structConst e s' q j) • B (r', s') := by
      rw [tensorOpBasis_apply, tensorOpBasis_apply, Algebra.TensorProduct.tmul_mul_tmul,
        ← MulOpposite.op_mul, basis_mul_eq_sum e i p, basis_mul_eq_sum e q j,
        hop, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        smul_smul, tensorOpBasis_apply]
    have hcoord_self : ∀ r' s', (B.coord (r, s)) (B (r', s')) =
        if (r', s') = (r, s) then (1 : F) else 0 := by
      intro r' s'
      rw [B.coord_apply, B.repr_self, Finsupp.single_apply]
    rw [hprod, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, hcoord_self]
    rw [Finset.sum_eq_single r _ (by simp)]
    · rw [Finset.sum_eq_single s _ (by simp)]
      · simp
      · intro s' _ hs'
        simp [hs']
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun s' _ ↦ by simp [hr']
  conv_lhs => rw [ha, hc]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, hbasis_mul i j p q]
  dsimp only [B]
  rw [← mul_assoc]

/-- For a nonsingular tensor `a`, the linear equation `a ∘ x = b` has a unique solution, given by
`x = a⁻¹ ∘ b`. -/
theorem existsUnique_sol_of_isNonsingularTensor [Fintype ι] [DecidableEq ι]
    {e : Module.Basis ι F A} {a : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e a) (b : A) :
    ∃! x : A, AlgHom.mulLeftRight F A a x = b := by
  refine ⟨AlgHom.mulLeftRight F A (inverseTensor e ha) b,
    mulLeftRight_inverseTensor_right ha b, ?_⟩
  intro x hx
  rw [← hx, mulLeftRight_inverseTensor_left ha x]

/-- Compatibility condition for solvability of the linear equation `a ∘ x = b`. -/
theorem exists_sol_iff_mem_range (a : A ⊗[F] Aᵐᵒᵖ) (b : A) :
    (∃ x : A, AlgHom.mulLeftRight F A a x = b) ↔
      b ∈ LinearMap.range (AlgHom.mulLeftRight F A a) :=
  Iff.rfl

/-- Over an infinite field `F`, if `a` is a singular tensor and `b` lies in the range of
`AlgHom.mulLeftRight F A a`, then the equation `a ∘ x = b` has infinitely many solutions. -/
theorem infinite_sols_of_singular [Fintype ι] [DecidableEq ι] [Infinite F]
    {e : Module.Basis ι F A} {a : A ⊗[F] Aᵐᵒᵖ} (ha : ¬ IsNonsingularTensor e a)
    {b : A} (hb : b ∈ LinearMap.range (AlgHom.mulLeftRight F A a)) :
    {x : A | AlgHom.mulLeftRight F A a x = b}.Infinite := by
  have _ : Module.Finite F A := Module.Finite.of_basis e
  have _ : Module.Free F A := Module.Free.of_basis e
  have hdet : (AlgHom.mulLeftRight F A a).det = 0 := by
    rw [← LinearMap.det_toMatrix e]
    exact not_ne_iff.mp (mt (isNonsingularTensor_iff e a).mpr ha)
  have hker : LinearMap.ker (AlgHom.mulLeftRight F A a) ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨x₀, hx₀⟩ := hb
  refine Set.infinite_of_injective_forall_mem (f := fun c : F ↦ x₀ + c • v) ?_ ?_
  · intro c₁ c₂ h
    exact smul_left_injective F hv_ne (add_left_cancel h)
  · intro c
    change AlgHom.mulLeftRight F A a (x₀ + c • v) = b
    rw [map_add, map_smul, hx₀, LinearMap.mem_ker.mp hv_ker, smul_zero, add_zero]

/-- A degree-`1` polynomial `p₁ ∘ x + p₀` with nonsingular leading tensor `p₁` factors as
`p₁ ∘ (x + p₁⁻¹ ∘ p₀)`. -/
theorem linear_poly_factor_of_isNonsingular [Fintype ι] [DecidableEq ι]
    {e : Module.Basis ι F A} {p₁ : A ⊗[F] Aᵐᵒᵖ} (ha : IsNonsingularTensor e p₁)
    (p₀ x : A) :
    AlgHom.mulLeftRight F A p₁ x + p₀ =
      AlgHom.mulLeftRight F A p₁ (x + AlgHom.mulLeftRight F A (inverseTensor e ha) p₀) := by
  rw [map_add, mulLeftRight_inverseTensor_right ha p₀]

end LinearEquations

end Papers.arxiv_2112_00613
