module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Casas, Xabier García-Martínez,
   Natalia Pacheco-Rego, "On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras",
   arXiv:2107.08210, https://arxiv.org/abs/2107.08210. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08210.Preliminaries
public import Papers.arxiv_2107_08210.LieCentroids
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Lie-Centroids of Tensor Products of Associative and Leibniz Algebras

Formalization of the first half of Section 6 of Casas–García-Martínez–Pacheco-Rego,
*On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras* (`arXiv:2107.08210`):
associative centroids $\Gamma(A)$, the tensor product right Leibniz algebra
$A \otimes_R \mathfrak{g}$, inclusions into $\Gamma^{\mathsf{Lie}}(A \otimes_R \mathfrak{g})$,
Example 6.3, and the unital tensor centroid isomorphism $\Gamma^{\mathsf{Lie}}(A \otimes
\mathfrak{g}) \simeq A$.

## Main declarations

- `Papers.arxiv_2107_08210.assocCentroidSubalgebra`,
  `Papers.arxiv_2107_08210.isCentroidMap_of_map_mul_right`,
  `Papers.arxiv_2107_08210.unitalAssocCentroidEquiv`: associative centroid $\Gamma(A) \simeq A$.
- `Papers.arxiv_2107_08210.instRightLeibnizRingTensorProduct`,
  `Papers.arxiv_2107_08210.tensorEndHom`, `Papers.arxiv_2107_08210.tensorEndSpan`:
  $A \otimes_R \mathfrak{g}$ and $S \widetilde{\otimes} T$.
- `Papers.arxiv_2107_08210.tensorEndSpan_centroid_le_lieCentroid`,
  `Papers.arxiv_2107_08210.tensorEndSpan_top_centralDeriv_le_lieCentroid`,
  `Papers.arxiv_2107_08210.tensorEndSpan_sup_centralDeriv_le_lieCentroid`:
  $\Gamma(A) \widetilde{\otimes} \Gamma^{\mathsf{Lie}}(\mathfrak{g}) \le
  \Gamma^{\mathsf{Lie}}(A \otimes \mathfrak{g})$ and
  $\mathrm{End}(A) \widetilde{\otimes} \mathrm{Der}_z^{\mathsf{Lie}}(\mathfrak{g}) \le
  \Gamma^{\mathsf{Lie}}(A \otimes \mathfrak{g})$.
- `Papers.arxiv_2107_08210.dualAffine_ex62_mem_tensorEndSpan`,
  `Papers.arxiv_2107_08210.dualSq_counterexample_notMem_tensorEndSpan`: Example 6.3
  erratum witness and genuine separating witness on `DualNumber K ⊗[K] SqLeibniz2D K 1`.
- `Papers.arxiv_2107_08210.lieCentroidSubmodule_tensor_eq_tensorEndSpan`,
  `Papers.arxiv_2107_08210.lieCentroidTensorAlgEquiv`,
  `Papers.arxiv_2107_08210.lieCentroidTensorAlgEquiv_affineLeibniz2D`: characterization
  $\Gamma^{\mathsf{Lie}}(A \otimes \mathfrak{g}) \simeq A$ when $\gamma_2^{\mathsf{Lie}} \ne 0$
  and $\Gamma^{\mathsf{Lie}}(\mathfrak{g}) = K \cdot \mathrm{Id}$.

## Source correspondence

- `main.tex` (Section 6, `\label{tensor}`, lines 641–758;
  Corollary 6.1 at lines 658–663 is in `Papers/arxiv_2107_08210/AlmostInner.lean`, and
  lines 759–862 are in `Papers/arxiv_2107_08210/TensorPolynomial.lean`).

## Formalization notes

- `main.tex` (`arXiv:2107.08210`), lines 685–689 (Example 6.3): claims
  $\mathrm{diag}(1,1,1,1) + E_{3,1} + E_{4,2}$ on `DualNumber K ⊗[K] AffineLeibniz2D K` is not in
  $\Gamma(A) \otimes \Gamma^{\mathsf{Lie}}(\mathfrak{g})$, whereas
  `TensorProduct.map (LinearMap.mulLeft K (1 + DualNumber.eps)) LinearMap.id` exhibits it
  (`dualAffine_ex62_mem_tensorEndSpan`). `DualNumber K ⊗[K] SqLeibniz2D K 1` separates them
  (`dualSq_counterexample_notMem_tensorEndSpan`).
-/

@[expose] public section

namespace Papers.arxiv_2107_08210
open scoped Papers.arxiv_2107_08210 TensorProduct
universe u v w

/-! ### 1. Associative centroid, tensor product Leibniz algebra, and tensor endomorphisms -/
section AssocCentroid
variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The centroid $\Gamma(A) \subseteq \mathrm{End}_R(A)$ of a commutative associative algebra `A`
as an `R`-subalgebra. -/
def assocCentroidSubalgebra : Subalgebra R (Module.End R A) where
  carrier := {f | NonAssocRing.IsCentroidMap f}
  zero_mem' := NonAssocRing.isCentroidMap_zero
  add_mem' hf hg := hf.add hg
  one_mem' := NonAssocRing.isCentroidMap_id
  mul_mem' hf hg := hf.comp hg
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact NonAssocRing.isCentroidMap_id.smul r
variable {R A}
@[simp] theorem mem_assocCentroidSubalgebra_iff {f : Module.End R A} :
    f ∈ assocCentroidSubalgebra R A ↔ NonAssocRing.IsCentroidMap f := Iff.rfl

theorem assocCentroidSubalgebra_toSubmodule :
    (assocCentroidSubalgebra R A).toSubmodule = NonAssocRing.centroidSubmodule R A :=
  Submodule.ext fun _ ↦ NonAssocRing.mem_centroidSubmodule_iff.symm

omit [SMulCommClass R A A] [IsScalarTower R A A] in
theorem isCentroidMap_of_map_mul_right {f : A →ₗ[R] A}
    (h : ∀ x y : A, f (x * y) = f x * y) : NonAssocRing.IsCentroidMap f :=
  NonAssocRing.isCentroidMap_iff.mpr fun x y ↦ ⟨h x y, by rw [mul_comm x y, h y x, mul_comm]⟩
end AssocCentroid
section UnitalAssocCentroid
variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
theorem lmul_mem_assocCentroid (a : A) :
    (Algebra.lmul R A a : Module.End R A) ∈ assocCentroidSubalgebra R A :=
  isCentroidMap_of_map_mul_right fun x y ↦ by
    change a * (x * y) = (a * x) * y; rw [mul_assoc]

/-- For a unital commutative associative `R`-algebra `A`, `Γ(A) ≃ₐ[R] A` via `f ↦ f 1`. -/
def unitalAssocCentroidEquiv : assocCentroidSubalgebra R A ≃ₐ[R] A where
  toFun f := f.1 1
  invFun a := ⟨Algebra.lmul R A a, lmul_mem_assocCentroid R A a⟩
  left_inv f := Subtype.ext (LinearMap.ext fun x ↦ by
    change Algebra.lmul R A (f.1 1) x = f.1 x
    have h1 := (NonAssocRing.isCentroidMap_iff.mp f.2 1 x).1
    rw [one_mul] at h1; exact h1.symm)
  right_inv a := by change Algebra.lmul R A a 1 = a; simp
  map_mul' f₁ f₂ := by
    change f₁.1 (f₂.1 1) = f₁.1 1 * f₂.1 1
    have h := (NonAssocRing.isCentroidMap_iff.mp f₁.2 1 (f₂.1 1)).1
    rwa [one_mul] at h
  map_add' f₁ f₂ := by simp
  commutes' r := by
    change (algebraMap R (Module.End R A) r) 1 = algebraMap R A r
    rw [Algebra.algebraMap_eq_smul_one]; simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem unitalAssocCentroidEquiv_apply (f : assocCentroidSubalgebra R A) :
    unitalAssocCentroidEquiv R A f = f.1 1 := rfl

@[simp] theorem unitalAssocCentroidEquiv_symm_apply (a : A) :
    ((unitalAssocCentroidEquiv R A).symm a : Module.End R A) = Algebra.lmul R A a := rfl

theorem assocCentroidSubalgebra_toSubmodule_eq_range_mul :
    (assocCentroidSubalgebra R A).toSubmodule =
      LinearMap.range (Algebra.lmul R A).toLinearMap := by
  refine le_antisymm ?_ ?_
  · intro f hf
    exact ⟨f 1, congrArg Subtype.val ((unitalAssocCentroidEquiv R A).left_inv ⟨f, hf⟩)⟩
  · rintro _ ⟨a, rfl⟩; exact lmul_mem_assocCentroid R A a
end UnitalAssocCentroid
section TensorLeibniz
variable (R : Type u) (A : Type v) (L : Type w) [CommRing R] [NonUnitalCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Bilinear bracket `(a₁ ⊗ g₁, a₂ ⊗ g₂) ↦ (a₁ * a₂) ⊗ [g₁, g₂]` on `A ⊗[R] L`. -/
def tensorBracketBil : (A ⊗[R] L) →ₗ[R] (A ⊗[R] L) →ₗ[R] (A ⊗[R] L) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a₁ g₁ ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun a₂ g₂ ↦ (a₁ * a₂) ⊗ₜ[R] ⁅g₁, g₂⁆)
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by simp [RightLeibnizRing.lie_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [RightLeibnizAlgebra.lie_smul, TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [RightLeibnizRing.add_lie, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp [RightLeibnizAlgebra.smul_lie, TensorProduct.tmul_smul])
variable {R A L}
@[simp] theorem tensorBracketBil_tmul (a₁ a₂ : A) (g₁ g₂ : L) :
    tensorBracketBil R A L (a₁ ⊗ₜ[R] g₁) (a₂ ⊗ₜ[R] g₂) = (a₁ * a₂) ⊗ₜ[R] ⁅g₁, g₂⁆ := rfl

theorem tensorBracketBil_leibniz (x y z : A ⊗[R] L) :
    tensorBracketBil R A L x (tensorBracketBil R A L y z) =
      tensorBracketBil R A L (tensorBracketBil R A L x y) z -
        tensorBracketBil R A L (tensorBracketBil R A L x z) y := by
  refine x.inductionOn (fun a₁ g₁ ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, h₁, h₂]; exact (add_sub_add_comm _ _ _ _).symm
  refine y.inductionOn (fun a₂ g₂ ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, h₁, h₂]; exact (add_sub_add_comm _ _ _ _).symm
  refine z.inductionOn (fun a₃ g₃ ↦ ?_) fun _ _ h₁ h₂ ↦ by
    simp only [map_add, h₁, h₂]; exact (add_sub_add_comm _ _ _ _).symm
  simp only [tensorBracketBil_tmul, RightLeibnizRing.lie_leibniz, mul_assoc,
    mul_right_comm a₁ a₃ a₂, TensorProduct.tmul_sub]

/-- Scoped bracket on `A ⊗[R] L`. -/
scoped instance instBracketTensorProduct : Bracket (A ⊗[R] L) (A ⊗[R] L) :=
  ⟨fun x y ↦ tensorBracketBil R A L x y⟩

/-- Scoped right Leibniz ring structure on `A ⊗[R] L`. -/
scoped instance (priority := 90) instRightLeibnizRingTensorProduct :
    RightLeibnizRing (A ⊗[R] L) where
  toAddCommGroup := TensorProduct.addCommGroup
  toBracket := instBracketTensorProduct
  add_lie x y z := LinearMap.congr_fun ((tensorBracketBil R A L).map_add x y) z
  lie_add x y z := (tensorBracketBil R A L x).map_add y z
  lie_leibniz := tensorBracketBil_leibniz

/-- Scoped right Leibniz `R`-algebra structure on `A ⊗[R] L`. -/
scoped instance (priority := 90) instRightLeibnizAlgebraTensorProduct :
    RightLeibnizAlgebra R (A ⊗[R] L) where
  toModule := TensorProduct.leftModule
  smul_lie r x y := LinearMap.congr_fun ((tensorBracketBil R A L).map_smul r x) y
  lie_smul r x y := (tensorBracketBil R A L x).map_smul r y

@[simp] theorem tmul_lie_tmul (a₁ a₂ : A) (g₁ g₂ : L) :
    ⁅a₁ ⊗ₜ[R] g₁, a₂ ⊗ₜ[R] g₂⁆ = (a₁ * a₂) ⊗ₜ[R] ⁅g₁, g₂⁆ := rfl

@[simp] theorem tmul_lieBracket_tmul (a₁ a₂ : A) (g₁ g₂ : L) :
    lieBracket (a₁ ⊗ₜ[R] g₁) (a₂ ⊗ₜ[R] g₂) = (a₁ * a₂) ⊗ₜ[R] lieBracket g₁ g₂ := by
  simp only [lieBracket_def, tmul_lie_tmul, mul_comm a₂ a₁, TensorProduct.tmul_add]
end TensorLeibniz
section TensorEnd
variable (R : Type u) (A : Type v) (L : Type w) [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup L] [Module R L]

/-- The `R`-bilinear map sending `(f, φ)` to `TensorProduct.map f φ : End_R(A ⊗[R] L)`. -/
def tensorEndHom : Module.End R A →ₗ[R] Module.End R L →ₗ[R] Module.End R (A ⊗[R] L) :=
  TensorProduct.mapBilinear (.id R) A L A L

@[simp] theorem tensorEndHom_apply (f : Module.End R A) (φ : Module.End R L) :
    tensorEndHom R A L f φ = TensorProduct.map f φ := rfl

@[simp] theorem tensorEndHom_apply_tmul (f : Module.End R A) (φ : Module.End R L)
    (a : A) (g : L) : tensorEndHom R A L f φ (a ⊗ₜ[R] g) = f a ⊗ₜ[R] φ g := rfl

/-- The `R`-submodule `S ⊗̃ T` spanned by `{TensorProduct.map f φ | f ∈ S, φ ∈ T}` inside
`Module.End R (A ⊗[R] L)`. -/
def tensorEndSpan (S : Submodule R (Module.End R A)) (T : Submodule R (Module.End R L)) :
    Submodule R (Module.End R (A ⊗[R] L)) :=
  Submodule.span R {h : Module.End R (A ⊗[R] L) | ∃ f ∈ S, ∃ φ ∈ T, TensorProduct.map f φ = h}

theorem tensorEndSpan_def (S : Submodule R (Module.End R A)) (T : Submodule R (Module.End R L)) :
    tensorEndSpan R A L S T =
      Submodule.span R
        {h : Module.End R (A ⊗[R] L) | ∃ f ∈ S, ∃ φ ∈ T, TensorProduct.map f φ = h} :=
  rfl
variable {R A L}
theorem tensorEndMap_mem_tensorEndSpan {S : Submodule R (Module.End R A)}
    {T : Submodule R (Module.End R L)} {f : Module.End R A} {φ : Module.End R L}
    (hf : f ∈ S) (hφ : φ ∈ T) : TensorProduct.map f φ ∈ tensorEndSpan R A L S T :=
  Submodule.subset_span ⟨f, hf, φ, hφ, rfl⟩

theorem tensorEndSpan_mono {S₁ S₂ : Submodule R (Module.End R A)}
    {T₁ T₂ : Submodule R (Module.End R L)} (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) :
    tensorEndSpan R A L S₁ T₁ ≤ tensorEndSpan R A L S₂ T₂ := by
  refine Submodule.span_mono ?_; rintro _ ⟨f, hf, φ, hφ, rfl⟩; exact ⟨f, hS hf, φ, hT hφ, rfl⟩

theorem tensorEndSpan_le_iff {S : Submodule R (Module.End R A)}
    {T : Submodule R (Module.End R L)} {W : Submodule R (Module.End R (A ⊗[R] L))} :
    tensorEndSpan R A L S T ≤ W ↔ ∀ f ∈ S, ∀ φ ∈ T, TensorProduct.map f φ ∈ W := by
  rw [tensorEndSpan, Submodule.span_le]
  exact ⟨fun h f hf φ hφ ↦ h ⟨f, hf, φ, hφ, rfl⟩, fun h _ ⟨f, hf, φ, hφ, he⟩ ↦ he ▸ h f hf φ hφ⟩
end TensorEnd
section TensorCentroidHelpers
variable {R : Type u} {A : Type v} {L : Type w} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [RightLeibnizRing L] [RightLeibnizAlgebra R L]
theorem mem_lieCentroidSubalgebra_tensor_of_tmul {ψ : Module.End R (A ⊗[R] L)}
    (h : ∀ (a₁ a₂ : A) (g₁ g₂ : L),
      ψ (lieBracket (a₁ ⊗ₜ[R] g₁) (a₂ ⊗ₜ[R] g₂)) = lieBracket (ψ (a₁ ⊗ₜ[R] g₁)) (a₂ ⊗ₜ[R] g₂)) :
    ψ ∈ lieCentroidSubalgebra R (A ⊗[R] L) := by
  rw [mem_lieCentroidSubalgebra_iff, isLieCentroid_iff_left]; intro x y
  refine x.inductionOn (fun a₁ g₁ ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
  refine y.inductionOn (fun a₂ g₂ ↦ h a₁ a₂ g₁ g₂) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]

theorem sum_lieBracket {ι M : Type*} [RightLeibnizRing M] (s : Finset ι)
    (f : ι → M) (y : M) : lieBracket (∑ i ∈ s, f i) y = ∑ i ∈ s, lieBracket (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem lieBracket_sum {ι M : Type*} [RightLeibnizRing M] (x : M) (s : Finset ι)
    (f : ι → M) : lieBracket x (∑ i ∈ s, f i) = ∑ i ∈ s, lieBracket x (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]
end TensorCentroidHelpers

/-! ### 2. Lemma 6.2, Example 6.3 (Erratum and Counterexample), and Proposition 6.4 -/
section Lemma62AndProp63
variable {R : Type u} {A : Type v} {L : Type w} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- **Lemma 6.2** (pure tensors): if `f ∈ Γ(A)` and `φ ∈ Γ^Lie(L)`, then
`TensorProduct.map f φ ∈ Γ^Lie(A ⊗ L)`. -/
theorem tensorEndMap_mem_lieCentroid_of_mem {f : Module.End R A} {φ : Module.End R L}
    (hf : f ∈ assocCentroidSubalgebra R A) (hφ : φ ∈ lieCentroidSubalgebra R L) :
    TensorProduct.map f φ ∈ lieCentroidSubalgebra R (A ⊗[R] L) :=
  mem_lieCentroidSubalgebra_tensor_of_tmul fun a₁ a₂ g₁ g₂ ↦ by
    simp only [tmul_lieBracket_tmul, TensorProduct.map_tmul]
    rw [(NonAssocRing.isCentroidMap_iff.mp hf a₁ a₂).1, (hφ g₁ g₂).1]

/-- **Lemma 6.2**: `Γ(A) ⊗̃ Γ^Lie(L) ≤ Γ^Lie(A ⊗ L)`. -/
theorem tensorEndSpan_centroid_le_lieCentroid :
    tensorEndSpan R A L (assocCentroidSubalgebra R A).toSubmodule (lieCentroidSubmodule R L) ≤
      lieCentroidSubmodule R (A ⊗[R] L) :=
  tensorEndSpan_le_iff.mpr fun _ hf _ hφ ↦ tensorEndMap_mem_lieCentroid_of_mem hf hφ

/-- **Proposition 6.4** (pure tensors): for any `f : End_R(A)` and `φ ∈ Der_z^Lie(L)`,
`TensorProduct.map f φ ∈ Γ^Lie(A ⊗ L)`. -/
theorem tensorEndMap_mem_lieCentroid_of_mem_lieCentralDeriv (f : Module.End R A)
    {φ : Module.End R L} (hφ : φ ∈ lieCentralDerivSubmodule R L) :
    TensorProduct.map f φ ∈ lieCentroidSubalgebra R (A ⊗[R] L) :=
  mem_lieCentroidSubalgebra_tensor_of_tmul fun a₁ a₂ g₁ g₂ ↦ by
    have h1 : φ (lieBracket g₁ g₂) = 0 := LinearMap.mem_ker.mp
      (lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv hφ
        (lieBracket_mem_lowerLieCentralSeries_two R L g₁ g₂))
    have h2 : lieBracket (φ g₁) g₂ = 0 := mem_lieCenter_iff_left.mp (hφ.2 ⟨g₁, rfl⟩) g₂
    simp only [tmul_lieBracket_tmul, TensorProduct.map_tmul, h1, h2, TensorProduct.tmul_zero]

/-- **Proposition 6.4**: `End_R(A) ⊗̃ Der_z^Lie(L) ≤ Γ^Lie(A ⊗ L)`. -/
theorem tensorEndSpan_top_centralDeriv_le_lieCentroid :
    tensorEndSpan R A L ⊤ (lieCentralDerivSubmodule R L) ≤ lieCentroidSubmodule R (A ⊗[R] L) :=
  tensorEndSpan_le_iff.mpr fun f _ _ hφ ↦ tensorEndMap_mem_lieCentroid_of_mem_lieCentralDeriv f hφ

/-- **Proposition 6.4** (combined form): for any `Ψ ≤ Γ^Lie(L)`,
`(Γ(A) ⊗̃ Ψ) ⊔ (End_R(A) ⊗̃ Der_z^Lie(L)) ≤ Γ^Lie(A ⊗ L)`. -/
theorem tensorEndSpan_sup_centralDeriv_le_lieCentroid {Ψ : Submodule R (Module.End R L)}
    (hΨ : Ψ ≤ lieCentroidSubmodule R L) :
    tensorEndSpan R A L (assocCentroidSubalgebra R A).toSubmodule Ψ ⊔
        tensorEndSpan R A L ⊤ (lieCentralDerivSubmodule R L) ≤
      lieCentroidSubmodule R (A ⊗[R] L) :=
  sup_le ((tensorEndSpan_mono le_rfl hΨ).trans tensorEndSpan_centroid_le_lieCentroid)
    tensorEndSpan_top_centralDeriv_le_lieCentroid
end Lemma62AndProp63
section Example62

/-- Left multiplication by `1 + ε` on `DualNumber K` belongs to `Γ(DualNumber K)`. -/
theorem dualAffine_mulLeft_mem_assocCentroid (K : Type u) [CommRing K] :
    LinearMap.mulLeft K ((1 : DualNumber K) + DualNumber.eps) ∈
      assocCentroidSubalgebra K (DualNumber K) :=
  lmul_mem_assocCentroid K (DualNumber K) ((1 : DualNumber K) + DualNumber.eps)

/-- **Example 6.3 erratum witness**: on `DualNumber K ⊗[K] AffineLeibniz2D K`, the map
`TensorProduct.map (LinearMap.mulLeft K (1 + DualNumber.eps)) LinearMap.id` lies in
`Γ(DualNumber K) ⊗̃ Γ^Lie(AffineLeibniz2D K)` (contrary to `main.tex:688`). -/
theorem dualAffine_ex62_mem_tensorEndSpan (K : Type u) [CommRing K] :
    TensorProduct.map (LinearMap.mulLeft K ((1 : DualNumber K) + DualNumber.eps)) LinearMap.id ∈
      tensorEndSpan K (DualNumber K) (AffineLeibniz2D K)
        (assocCentroidSubalgebra K (DualNumber K)).toSubmodule
        (lieCentroidSubmodule K (AffineLeibniz2D K)) :=
  tensorEndMap_mem_tensorEndSpan (dualAffine_mulLeft_mem_assocCentroid K)
    (lieCentroidSubalgebra K (AffineLeibniz2D K)).one_mem

theorem dualAffine_ex62_mem_lieCentroid (K : Type u) [CommRing K] :
    TensorProduct.map (LinearMap.mulLeft K ((1 : DualNumber K) + DualNumber.eps)) LinearMap.id ∈
      lieCentroidSubalgebra K (DualNumber K ⊗[K] AffineLeibniz2D K) :=
  tensorEndSpan_centroid_le_lieCentroid (dualAffine_ex62_mem_tensorEndSpan K)

theorem dualAffine_ex62_basis_eval (K : Type u) [CommRing K] (g : AffineLeibniz2D K) :
    TensorProduct.map (LinearMap.mulLeft K ((1 : DualNumber K) + DualNumber.eps)) LinearMap.id
        ((1 : DualNumber K) ⊗ₜ[K] g) =
        (1 : DualNumber K) ⊗ₜ[K] g + DualNumber.eps ⊗ₜ[K] g ∧
      TensorProduct.map (LinearMap.mulLeft K ((1 : DualNumber K) + DualNumber.eps)) LinearMap.id
        (DualNumber.eps ⊗ₜ[K] g) = DualNumber.eps ⊗ₜ[K] g := by
  simp [add_mul, TensorProduct.add_tmul]

/-- The `R`-linear endomorphism `a + b ε ↦ b` (`fst ↦ 0, snd ↦ 1`) on `DualNumber R`. -/
def dualSndInl (R : Type u) [CommRing R] : Module.End R (DualNumber R) where
  toFun x := TrivSqZeroExt.inl x.snd
  map_add' _ _ := by simp
  map_smul' r x := TrivSqZeroExt.ext rfl (by simp)

@[simp] theorem dualSndInl_one (R : Type u) [CommRing R] :
    dualSndInl R (1 : DualNumber R) = 0 := rfl
@[simp] theorem dualSndInl_eps (R : Type u) [CommRing R] :
    dualSndInl R (DualNumber.eps : DualNumber R) = 1 := rfl

/-- `R`-linear extraction `fst` on `DualNumber R`. -/
def dualFstHom (R : Type u) [CommRing R] : DualNumber R →ₗ[R] R where
  toFun := TrivSqZeroExt.fst; map_add' := TrivSqZeroExt.fst_add; map_smul' := TrivSqZeroExt.fst_smul

@[simp] theorem dualFstHom_apply (R : Type u) [CommRing R] (x : DualNumber R) :
    dualFstHom R x = x.fst := rfl

/-- **Example 6.3 genuine separating counterexample**: on `DualNumber K ⊗[K] SqLeibniz2D K 1`,
the endomorphism `TensorProduct.map (dualSndInl K) (SqLeibniz2D.mat 0 1 0 0)` lies in
`Γ^Lie(DualNumber K ⊗[K] SqLeibniz2D K 1)`. -/
theorem dualSq_counterexample_mem_lieCentroid (K : Type u) [CommRing K] :
    TensorProduct.map (dualSndInl K) (SqLeibniz2D.mat 0 1 0 0) ∈
      lieCentroidSubalgebra K (DualNumber K ⊗[K] SqLeibniz2D K 1) :=
  tensorEndSpan_top_centralDeriv_le_lieCentroid <|
    tensorEndMap_mem_tensorEndSpan Submodule.mem_top
      (sqLeibniz2D_mat_mem_lieCentralDerivSubmodule (R := K) 1 1)

/-- The separating endomorphism on `DualNumber K ⊗[K] SqLeibniz2D K 1` does not belong to
`Γ(DualNumber K) ⊗̃ Γ^Lie(SqLeibniz2D K 1)` over any field `K`. -/
theorem dualSq_counterexample_notMem_tensorEndSpan (K : Type u) [Field K] :
    TensorProduct.map (dualSndInl K) (SqLeibniz2D.mat 0 1 0 0) ∉
      tensorEndSpan K (DualNumber K) (SqLeibniz2D K 1)
        (assocCentroidSubalgebra K (DualNumber K)).toSubmodule
        (lieCentroidSubmodule K (SqLeibniz2D K 1)) := by
  intro hmem
  let evalFst : DualNumber K ⊗[K] SqLeibniz2D K 1 →ₗ[K] SqLeibniz2D K 1 :=
    (TensorProduct.lid K (SqLeibniz2D K 1)).toLinearMap.comp
      ((dualFstHom K).rTensor (SqLeibniz2D K 1))
  have hzero : ∀ T ∈ tensorEndSpan K (DualNumber K) (SqLeibniz2D K 1)
      (assocCentroidSubalgebra K (DualNumber K)).toSubmodule
      (lieCentroidSubmodule K (SqLeibniz2D K 1)),
      evalFst (T (DualNumber.eps ⊗ₜ[K] ⟨0, 1⟩)) = 0 := fun T hT ↦ by
    rw [tensorEndSpan] at hT
    induction hT using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨f, hf, φ, -, rfl⟩ := hm
      have h1 := (NonAssocRing.isCentroidMap_iff.mp hf 1 DualNumber.eps).1
      rw [one_mul] at h1; simp [evalFst, h1]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hz := hzero _ hmem
  have hne : evalFst (TensorProduct.map (dualSndInl K) (SqLeibniz2D.mat 0 1 0 0)
      (DualNumber.eps ⊗ₜ[K] ⟨0, 1⟩)) = (⟨1, 0⟩ : SqLeibniz2D K 1) := by ext <;> simp [evalFst]
  exact one_ne_zero (congrArg SqLeibniz2D.fst (hne.symm.trans hz))

/-- Strict inclusion `Γ(DualNumber K) ⊗̃ Γ^Lie(SqLeibniz2D K 1) < Γ^Lie(...)`. -/
theorem tensorEndSpan_centroid_ssubset_lieCentroid (K : Type u) [Field K] :
    tensorEndSpan K (DualNumber K) (SqLeibniz2D K 1)
        (assocCentroidSubalgebra K (DualNumber K)).toSubmodule
        (lieCentroidSubmodule K (SqLeibniz2D K 1)) <
      lieCentroidSubmodule K (DualNumber K ⊗[K] SqLeibniz2D K 1) :=
  lt_of_le_of_ne tensorEndSpan_centroid_le_lieCentroid fun heq ↦ by
    have hmem : TensorProduct.map (dualSndInl K) (SqLeibniz2D.mat 0 1 0 0) ∈
        lieCentroidSubmodule K (DualNumber K ⊗[K] SqLeibniz2D K 1) :=
      dualSq_counterexample_mem_lieCentroid K
    rw [← heq] at hmem; exact dualSq_counterexample_notMem_tensorEndSpan K hmem
end Example62

/-! ### 3. Theorem 6.5 and Example 6.6 -/
section Theorem64
variable {K : Type u} {A : Type v} {L : Type w} [Field K] [RightLeibnizRing L]
  [RightLeibnizAlgebra K L]
theorem lieCentroidSubalgebra_eq_bot_iff :
    lieCentroidSubalgebra K L = ⊥ ↔
      ∀ ψ ∈ lieCentroidSubalgebra K L, ∃ c : K, ψ = c • LinearMap.id := by
  refine ⟨fun h ψ hψ ↦ ?_, fun h ↦ le_antisymm ?_ bot_le⟩
  · rw [h, Algebra.mem_bot] at hψ
    obtain ⟨c, rfl⟩ := hψ; exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · intro ψ hψ
    obtain ⟨c, rfl⟩ := h ψ hψ; exact Algebra.mem_bot.mpr ⟨c, Algebra.algebraMap_eq_smul_one c⟩

theorem exists_linearMap_apply_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ α : V →ₗ[K] K, α v = 1 := by
  let b := Module.Basis.ofVectorSpace K V
  have hne : b.repr v ≠ 0 := fun h ↦ hv (b.repr.injective (by simpa using h))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.repr v j)⁻¹ • b.coord j, by simp [Module.Basis.coord_apply, inv_mul_cancel₀ hj]⟩

theorem tmul_eq_tmul_left_of_ne_zero {M V : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V] {g : V} (hg : g ≠ 0) {a b : M}
    (h : a ⊗ₜ[K] g = b ⊗ₜ[K] g) : a = b := by
  obtain ⟨α, hα⟩ := exists_linearMap_apply_eq_one (K := K) hg
  let proj : M ⊗[K] V →ₗ[K] M := (TensorProduct.rid K M).toLinearMap.comp (α.lTensor M)
  simpa [proj, hα] using congrArg proj h
section CoordMaps
variable [CommRing A] [Algebra K A] {ι : Type*} (b : Module.Basis ι K A)

/-- Coordinate endomorphism `g ↦ coeff_i (φ (a ⊗ g))` on `L`. -/
noncomputable def coordMapAt (φ : Module.End K (A ⊗[K] L)) (i : ι) (a : A) : Module.End K L :=
  (TensorProduct.lid K L).toLinearMap.comp
    (((b.coord i).rTensor L).comp (φ.comp (TensorProduct.mk K A L a)))

/-- **Lemma 6.9** coordinate map `φ_i(g) = coeff_i (φ (1 ⊗ g))`. -/
noncomputable def coordMap (φ : Module.End K (A ⊗[K] L)) (i : ι) : Module.End K L :=
  coordMapAt b φ i 1

@[simp] theorem coordMapAt_apply (φ : Module.End K (A ⊗[K] L)) (i : ι) (a : A) (g : L) :
    coordMapAt b φ i a g = TensorProduct.lid K L (((b.coord i).rTensor L) (φ (a ⊗ₜ[K] g))) := rfl

@[simp] theorem coordMap_apply (φ : Module.End K (A ⊗[K] L)) (i : ι) (g : L) :
    coordMap b φ i g =
      TensorProduct.lid K L (((b.coord i).rTensor L) (φ ((1 : A) ⊗ₜ[K] g))) := rfl

private theorem lid_rTensor_lieBracket_right (z : A ⊗[K] L) (i : ι) (g₂ : L) :
    TensorProduct.lid K L (((b.coord i).rTensor L) (lieBracket z ((1 : A) ⊗ₜ[K] g₂))) =
      lieBracket (TensorProduct.lid K L (((b.coord i).rTensor L) z)) g₂ :=
  z.inductionOn (fun _ _ ↦ by simp [smul_lieBracket]) fun _ _ hz₁ hz₂ ↦ by
    simp only [add_lieBracket, map_add, hz₁, hz₂]

/-- Every coordinate map `coordMapAt b φ i a` of `φ ∈ Γ^Lie(A ⊗ L)` belongs to `Γ^Lie(L)`. -/
theorem coordMapAt_mem_lieCentroid {φ : Module.End K (A ⊗[K] L)}
    (hφ : φ ∈ lieCentroidSubalgebra K (A ⊗[K] L)) (i : ι) (a : A) :
    coordMapAt b φ i a ∈ lieCentroidSubalgebra K L := by
  rw [mem_lieCentroidSubalgebra_iff, isLieCentroid_iff_left]
  intro g₁ g₂
  have hbr : (a ⊗ₜ[K] lieBracket g₁ g₂ : A ⊗[K] L) =
      lieBracket (a ⊗ₜ[K] g₁) ((1 : A) ⊗ₜ[K] g₂) := by simp
  rw [coordMapAt_apply, hbr, (hφ _ _).1, lid_rTensor_lieBracket_right]; rfl

/-- **Lemma 6.9 (`4.8`)**: the coordinate maps `coordMap b φ i` belong to `Γ^Lie(L)`. -/
theorem coordMap_mem_lieCentroid {φ : Module.End K (A ⊗[K] L)}
    (hφ : φ ∈ lieCentroidSubalgebra K (A ⊗[K] L)) (i : ι) :
    coordMap b φ i ∈ lieCentroidSubalgebra K L :=
  coordMapAt_mem_lieCentroid b hφ i 1

theorem coordMap_tmul_one_eq [DecidableEq ι] (φ : Module.End K (A ⊗[K] L)) (g : L) :
    φ ((1 : A) ⊗ₜ[K] g) =
      (TensorProduct.equivFinsuppOfBasisLeft b (φ ((1 : A) ⊗ₜ[K] g))).sum
        fun i _ ↦ b i ⊗ₜ[K] coordMap b φ i g := by
  have heq := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (φ ((1 : A) ⊗ₜ[K] g))
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at heq; nth_rw 1 [← heq]
  exact Finsupp.sum_congr fun i _ ↦ by rw [TensorProduct.equivFinsuppOfBasisLeft_apply]; rfl
end CoordMaps
section MainTheorem64
variable [CommRing A] [Algebra K A]
theorem lieCentroid_eq_map_lmul (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥)
    (hcent : lieCentroidSubalgebra K L = ⊥) {φ : Module.End K (A ⊗[K] L)}
    (hφ : φ ∈ lieCentroidSubalgebra K (A ⊗[K] L)) :
    ∃ c : A, φ = TensorProduct.map (Algebra.lmul K A c) LinearMap.id := by
  classical
  have hbot := lieCentroidSubalgebra_eq_bot_iff.mp hcent
  have hex_br : ∃ g₁ g₂ : L, lieBracket g₁ g₂ ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hne; rw [eq_bot_iff, lowerLieCentralSeries_two_le_iff]
    exact fun x y ↦ (Submodule.mem_bot K).mpr (hnone x y)
  obtain ⟨g₁, g₂, hg₀⟩ := hex_br
  let g₀ : L := lieBracket g₁ g₂
  obtain ⟨α, hα⟩ := exists_linearMap_apply_eq_one (K := K) hg₀
  let b := Module.Basis.ofVectorSpace K A
  let projA : A ⊗[K] L →ₗ[K] A := (TensorProduct.rid K A).toLinearMap.comp (α.lTensor A)
  let ρ : Module.End K A := projA.comp (φ.comp ((TensorProduct.mk K A L).flip g₀))
  have hφ_eq : ∀ a g, φ (a ⊗ₜ[K] g) = ρ a ⊗ₜ[K] g := fun a g ↦ by
    let c₀ := TensorProduct.equivFinsuppOfBasisLeft b (φ (a ⊗ₜ[K] g₀))
    have hlam : ∀ i, ∃ lam : K,
        (∀ x, coordMapAt b φ i a x = lam • x) ∧ (i ∉ c₀.support → lam = 0) := fun i ↦ by
      obtain ⟨lam, hlam⟩ := hbot _ (coordMapAt_mem_lieCentroid b hφ i a)
      refine ⟨lam, fun x ↦ by simp [hlam], fun hi ↦ ?_⟩
      have hce : c₀ i = coordMapAt b φ i a g₀ := TensorProduct.equivFinsuppOfBasisLeft_apply b _ i
      rw [Finsupp.notMem_support_iff.mp hi, hlam] at hce
      exact (smul_eq_zero.mp hce.symm).resolve_right hg₀
    choose lam hlam_eq hlam_supp using hlam
    have hsum : ∀ x : L, φ (a ⊗ₜ[K] x) = (∑ i ∈ c₀.support, lam i • b i) ⊗ₜ[K] x := fun x ↦ by
      let cx := TensorProduct.equivFinsuppOfBasisLeft b (φ (a ⊗ₜ[K] x))
      have hcx : φ (a ⊗ₜ[K] x) = cx.sum fun i v ↦ b i ⊗ₜ[K] v := by
        have hs := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (φ (a ⊗ₜ[K] x))
        rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hs; exact hs.symm
      have hsupp : cx.support ⊆ c₀.support := fun i hi ↦ by
        by_contra hnot
        have hce : cx i = coordMapAt b φ i a x := TensorProduct.equivFinsuppOfBasisLeft_apply b _ i
        rw [hlam_eq i x, hlam_supp i hnot, zero_smul] at hce
        exact Finsupp.mem_support_iff.mp hi hce
      rw [hcx, Finsupp.sum, Finset.sum_subset hsupp (fun i _ hni ↦ by
        simp [Finsupp.notMem_support_iff.mp hni]), TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hce : cx i = coordMapAt b φ i a x := TensorProduct.equivFinsuppOfBasisLeft_apply b _ i
      rw [hce, hlam_eq i x, TensorProduct.smul_tmul]
    have hρa : ρ a = ∑ i ∈ c₀.support, lam i • b i := by
      suffices α g₀ • ∑ i ∈ c₀.support, lam i • b i = ∑ i ∈ c₀.support, lam i • b i by
        change projA (φ (a ⊗ₜ[K] g₀)) = _; rw [hsum g₀]; simpa [projA] using this
      rw [hα, one_smul]
    rw [hsum g, hρa]
  have hρ_mul : ∀ a : A, ρ a = ρ 1 * a := fun a ↦ by
    have h1 := (hφ (a ⊗ₜ[K] g₁) ((1 : A) ⊗ₜ[K] g₂)).2
    simp only [tmul_lieBracket_tmul, mul_one, hφ_eq, mul_comm a (ρ 1)] at h1
    exact tmul_eq_tmul_left_of_ne_zero (K := K) hg₀ h1
  refine ⟨ρ 1, TensorProduct.ext' fun a g ↦ ?_⟩
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  rw [hφ_eq a g, hρ_mul a]

/-- **Theorem 6.5 (`4.4`)**: when `A` is unital, `γ_2^Lie(L) ≠ ⊥`, and `Γ^Lie(L) = ⊥` (`K • Id`),
`Γ^Lie(A ⊗ L) = Γ(A) ⊗̃ Γ^Lie(L)`. -/
theorem lieCentroidSubmodule_tensor_eq_tensorEndSpan (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥)
    (hcent : lieCentroidSubalgebra K L = ⊥) :
    lieCentroidSubmodule K (A ⊗[K] L) =
      tensorEndSpan K A L (assocCentroidSubalgebra K A).toSubmodule (lieCentroidSubmodule K L) := by
  refine le_antisymm ?_ tensorEndSpan_centroid_le_lieCentroid
  intro φ hφ; obtain ⟨c, rfl⟩ := lieCentroid_eq_map_lmul hne hcent hφ
  exact tensorEndMap_mem_tensorEndSpan (lmul_mem_assocCentroid K A c)
    (lieCentroidSubalgebra K L).one_mem

/-- Canonical `K`-algebra homomorphism `A →ₐ[K] Γ^Lie(A ⊗ L)` sending `a ↦ (lmul a) ⊗̃ id`. -/
def tensorCentroidInvAlgHom : A →ₐ[K] lieCentroidSubalgebra K (A ⊗[K] L) where
  toFun a := ⟨TensorProduct.map (Algebra.lmul K A a) LinearMap.id,
    tensorEndMap_mem_lieCentroid_of_mem (lmul_mem_assocCentroid K A a)
      (lieCentroidSubalgebra K L).one_mem⟩
  map_one' := Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp)
  map_mul' _ _ := Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc])
  map_zero' := Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp)
  map_add' _ _ := Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul])
  commutes' _ := Subtype.ext (TensorProduct.ext' fun _ _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])

/-- **Theorem 6.5 (`4.4`)**: algebra equivalence `Γ^Lie(A ⊗ L) ≃ₐ[K] A` when `A` is unital,
`γ_2^Lie(L) ≠ ⊥`, and `Γ^Lie(L) = ⊥`. -/
noncomputable def lieCentroidTensorAlgEquiv (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥)
    (hcent : lieCentroidSubalgebra K L = ⊥) :
    lieCentroidSubalgebra K (A ⊗[K] L) ≃ₐ[K] A := by
  refine (AlgEquiv.ofBijective (tensorCentroidInvAlgHom (K := K) (A := A) (L := L)) ⟨?_, ?_⟩).symm
  · intro a b hab
    have hneL : ∃ g : L, g ≠ 0 := by
      by_contra h0; push Not at h0
      apply hne; rw [eq_bot_iff, lowerLieCentralSeries_two_le_iff]
      exact fun _ _ ↦ (Submodule.mem_bot K).mpr (h0 _)
    obtain ⟨g, hg⟩ := hneL
    exact tmul_eq_tmul_left_of_ne_zero (K := K) hg (by
      simpa [tensorCentroidInvAlgHom] using
        congrArg (fun f : lieCentroidSubalgebra K (A ⊗[K] L) ↦ f.1 ((1 : A) ⊗ₜ[K] g)) hab)
  · intro φ; obtain ⟨c, hc⟩ := lieCentroid_eq_map_lmul hne hcent φ.2; exact ⟨c, Subtype.ext hc.symm⟩

@[simp] theorem lieCentroidTensorAlgEquiv_symm_apply
    (hne : lowerLieCentralSeries K L ⊤ 2 ≠ ⊥) (hcent : lieCentroidSubalgebra K L = ⊥) (a : A) :
    ((lieCentroidTensorAlgEquiv (K := K) (A := A) (L := L) hne hcent).symm a :
        Module.End K (A ⊗[K] L)) = TensorProduct.map (Algebra.lmul K A a) LinearMap.id := rfl
end MainTheorem64
end Theorem64
section Example65

/-- For any nontrivial commutative ring `R`, `γ_2^Lie(AffineLeibniz2D R) ≠ ⊥`. -/
theorem affineLeibniz2D_lowerLieCentralSeries_two_ne_bot (R : Type u) [CommRing R] [Nontrivial R] :
    lowerLieCentralSeries R (AffineLeibniz2D R) ⊤ 2 ≠ ⊥ := by
  intro hbot
  have hmem : lieBracket (⟨1, 0⟩ : AffineLeibniz2D R) ⟨0, 1⟩ ∈
      lowerLieCentralSeries R (AffineLeibniz2D R) ⊤ 2 :=
    lieBracket_mem_lowerLieCentralSeries_two R (AffineLeibniz2D R) _ _
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (α := R) (by simpa using congrArg AffineLeibniz2D.fst hmem)

/-- Over any field `K`, `Γ^Lie(AffineLeibniz2D K) = ⊥` (`K • Id`). -/
theorem affineLeibniz2D_lieCentroidSubalgebra_eq_bot (K : Type u) [Field K] :
    lieCentroidSubalgebra K (AffineLeibniz2D K) = ⊥ := by
  rw [lieCentroidSubalgebra_eq_bot_iff]
  intro ψ hψ; obtain ⟨a, rfl⟩ := (mem_lieCentroidSubalgebra_affineLeibniz2D_iff ψ).mp hψ
  exact ⟨a, LinearMap.ext fun x ↦ by ext <;> simp⟩

/-- **Example 6.6**: `AffineLeibniz2D K` satisfies Theorem 6.5. -/
theorem lieCentroidSubmodule_tensor_affineLeibniz2D (K : Type u) (A : Type v) [Field K]
    [CommRing A] [Algebra K A] :
    lieCentroidSubmodule K (A ⊗[K] AffineLeibniz2D K) =
      tensorEndSpan K A (AffineLeibniz2D K) (assocCentroidSubalgebra K A).toSubmodule
        (lieCentroidSubmodule K (AffineLeibniz2D K)) :=
  lieCentroidSubmodule_tensor_eq_tensorEndSpan
    (affineLeibniz2D_lowerLieCentralSeries_two_ne_bot K)
    (affineLeibniz2D_lieCentroidSubalgebra_eq_bot K)

/-- **Example 6.6**: algebra equivalence `Γ^Lie(A ⊗ AffineLeibniz2D K) ≃ₐ[K] A`. -/
noncomputable def lieCentroidTensorAlgEquiv_affineLeibniz2D (K : Type u) (A : Type v)
    [Field K] [CommRing A] [Algebra K A] :
    lieCentroidSubalgebra K (A ⊗[K] AffineLeibniz2D K) ≃ₐ[K] A :=
  lieCentroidTensorAlgEquiv
    (affineLeibniz2D_lowerLieCentralSeries_two_ne_bot K)
    (affineLeibniz2D_lieCentroidSubalgebra_eq_bot K)
end Example65

end Papers.arxiv_2107_08210
