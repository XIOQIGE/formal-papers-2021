module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard A. Blair, H Shelton Jacinto, Paul M.
   Alsing, "Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction",
   arXiv:2106.15576 (v1), https://arxiv.org/abs/2106.15576. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Algebra.Module.ULift

/-!
# Basis-Independent Tensor Product Operators and Induced Operator Constructions

This module formalizes Section 2.1 of Blair, Jacinto, and Alsing (`arXiv:2106.15576v1`),
giving the basis-independent universal-property definitions of vector-space and complex
Hilbert-space tensor product operators of a fixed type $\mathcal{V}_1 \times \mathcal{V}_2 \to
\mathcal{V}$, proving that the unit-sphere norm-preservation axiom over $\mathbb{C}$ implies full
inner-product multiplicativity and unitary equivalence between any two Hilbert-space tensor product
operators of the same type, and defining the induced operator tensor product, state separability,
and operator locality/localizability predicates used throughout Sections 2–4.

## Main declarations

* `Papers.arxiv_2106_15576.IsVectorTensorProductOp`: universal factorization property making a
  bilinear map $t : V_1 \to_{𝕜} V_2 \to_{𝕜} V$ a vector-space tensor product operator.
* `Papers.arxiv_2106_15576.IsVectorTensorProductOp.lift`: unique linear map on $V$ factoring a
  bilinear map $\beta$ through $t$.
* `Papers.arxiv_2106_15576.IsVectorTensorProductOp.transitionEquiv`: unique linear isomorphism on
  $V$ relating two vector-space tensor product operators of the same type.
* `Papers.arxiv_2106_15576.IsHilbertTensorProductOp`: complex Hilbert-space tensor product
  operator predicate requiring `IsVectorTensorProductOp ℂ t` together with unit-norm preservation
  $\|x\| = 1 \to \|y\| = 1 \to \|t\,x\,y\| = 1$.
* `Papers.arxiv_2106_15576.IsHilbertTensorProductOp.inner_tmul`: multiplicativity of inner
  products $\langle t\,x_1\,y_1, t\,x_2\,y_2 \rangle = \langle x_1, x_2 \rangle \langle y_1, y_2
  \rangle$ deduced from unit-norm preservation via double complex polarization.
* `Papers.arxiv_2106_15576.IsHilbertTensorProductOp.transitionIsometryEquiv`: unique unitary
  linear isometric equivalence $W : H \simeq_{l i} H$ satisfying $t_2 = W \circ t_1$.
* `Papers.arxiv_2106_15576.opTensor`: induced Kronecker/tensor product $L_1 \otimes_t L_2$ of
  linear endomorphisms on $H_1$ and $H_2$ relative to a tensor product operator $t$.
* `Papers.arxiv_2106_15576.IsSeparableState`, `Papers.arxiv_2106_15576.IsEntangledState`,
  `Papers.arxiv_2106_15576.IsLocalOp`, `Papers.arxiv_2106_15576.IsLocalizableOp`: tensor
  product operator-dependent separability of states and locality/localizability of operators.

## Source correspondence

* `MultipleTensorProductOps.tex`, Section 2.1 (``, lines 181–192) and
  `` (line 190): `IsVectorTensorProductOp`, `IsHilbertTensorProductOp`,
  `IsVectorTensorProductOp.transitionEquiv`, `IsHilbertTensorProductOp.transitionIsometryEquiv`.
* `MultipleTensorProductOps.tex`, Section 2.2 (``, lines 212–222), Section 3
  (``, lines 353–400), and Section 4 (``, lines 441–458):
  `opTensor`, `IsSeparableState`, `IsEntangledState`, `IsLocalOp`, `IsLocalizableOp`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 4.1 notes.
-/

public section

namespace Papers.arxiv_2106_15576

open scoped TensorProduct InnerProductSpace

universe u₀ u₁ u₂ u w

section VectorTensorProductOp

variable (𝕜 : Type u₀) [CommSemiring 𝕜]
variable {V₁ : Type u₁} {V₂ : Type u₂} {V : Type u}
variable [AddCommMonoid V₁] [Module 𝕜 V₁]
variable [AddCommMonoid V₂] [Module 𝕜 V₂]
variable [AddCommMonoid V] [Module 𝕜 V]

/-- A bilinear operator `t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V` is a vector-space tensor product operator if
every `𝕜`-bilinear operator `β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V'` factors through `t` via a unique linear map
`L : V →ₗ[𝕜] V'`. -/
def IsVectorTensorProductOp (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V) : Prop :=
  ∀ ⦃V' : Type (max u₁ u₂ u)⦄ [AddCommMonoid V'] [Module 𝕜 V']
    (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V'),
    ∃! L : V →ₗ[𝕜] V', ∀ (x : V₁) (y : V₂), L (t x y) = β x y

variable {𝕜}

lemma isVectorTensorProductOp_def {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} :
    IsVectorTensorProductOp 𝕜 t ↔
      ∀ ⦃V' : Type (max u₁ u₂ u)⦄ [AddCommMonoid V'] [Module 𝕜 V']
        (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V'),
        ∃! L : V →ₗ[𝕜] V', ∀ (x : V₁) (y : V₂), L (t x y) = β x y := by
  rfl

/-- Characterization of `IsVectorTensorProductOp` via bijectivity of `TensorProduct.lift t`. -/
theorem isVectorTensorProductOp_iff_bijective_lift {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} :
    IsVectorTensorProductOp 𝕜 t ↔ Function.Bijective (TensorProduct.lift t) := by
  constructor
  · intro ht
    let eTP : ULift.{u} (V₁ ⊗[𝕜] V₂) ≃ₗ[𝕜] (V₁ ⊗[𝕜] V₂) := ULift.moduleEquiv
    let β₀ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] ULift.{u} (V₁ ⊗[𝕜] V₂) :=
      (TensorProduct.mk 𝕜 V₁ V₂).compr₂ eTP.symm.toLinearMap
    obtain ⟨L₀, hL₀, _⟩ := ht β₀
    let g : V →ₗ[𝕜] (V₁ ⊗[𝕜] V₂) := eTP.toLinearMap.comp L₀
    have hg : ∀ (x : V₁) (y : V₂), g (t x y) = x ⊗ₜ[𝕜] y := by
      intro x y
      simp [g, β₀, hL₀ x y]
    let f : (V₁ ⊗[𝕜] V₂) →ₗ[𝕜] V := TensorProduct.lift t
    have hgf : g.comp f = LinearMap.id := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp [f, hg x y]
    let eV : ULift.{max u₁ u₂} V ≃ₗ[𝕜] V := ULift.moduleEquiv
    let β₁ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] ULift.{max u₁ u₂} V := t.compr₂ eV.symm.toLinearMap
    obtain ⟨L₁, _, hL₁_uniq⟩ := ht β₁
    have hfg_ulift :
        eV.symm.toLinearMap.comp (f.comp g) = eV.symm.toLinearMap := by
      have h_lhs : eV.symm.toLinearMap.comp (f.comp g) = L₁ :=
        hL₁_uniq _ fun x y ↦ by simp [f, β₁, hg x y]
      have h_rhs : eV.symm.toLinearMap = L₁ :=
        hL₁_uniq _ fun x y ↦ by simp [β₁]
      exact h_lhs.trans h_rhs.symm
    have hfg : f.comp g = LinearMap.id := by
      ext v
      have hv := congr_arg eV (LinearMap.congr_fun hfg_ulift v)
      simpa using hv
    exact Function.bijective_iff_has_inverse.mpr
      ⟨g, fun z ↦ LinearMap.congr_fun hgf z, fun v ↦ LinearMap.congr_fun hfg v⟩
  · intro hbij V' _ _ β
    let e : (V₁ ⊗[𝕜] V₂) ≃ₗ[𝕜] V := LinearEquiv.ofBijective (TensorProduct.lift t) hbij
    refine ⟨(TensorProduct.lift β).comp e.symm.toLinearMap, ?_, ?_⟩
    · intro x y
      have hex : e (x ⊗ₜ[𝕜] y) = t x y := by simp [e]
      rw [← hex]
      simp
    · intro L' hL'
      have hcomp : L'.comp e.toLinearMap = TensorProduct.lift β := by
        refine TensorProduct.ext' fun x y ↦ ?_
        simpa [e] using hL' x y
      ext v
      obtain ⟨z, rfl⟩ := e.surjective v
      simpa using LinearMap.congr_fun hcomp z

/-- Canonical linear equivalence `(V₁ ⊗[𝕜] V₂) ≃ₗ[𝕜] V` induced by a vector-space tensor product
operator. -/
noncomputable def IsVectorTensorProductOp.tensorEquiv {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) : (V₁ ⊗[𝕜] V₂) ≃ₗ[𝕜] V :=
  LinearEquiv.ofBijective (TensorProduct.lift t)
    (isVectorTensorProductOp_iff_bijective_lift.mp ht)

@[simp]
lemma IsVectorTensorProductOp.tensorEquiv_tmul {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) (x : V₁) (y : V₂) :
    ht.tensorEquiv (x ⊗ₜ[𝕜] y) = t x y := by
  rfl

@[simp]
lemma IsVectorTensorProductOp.tensorEquiv_symm_tmul {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) (x : V₁) (y : V₂) :
    ht.tensorEquiv.symm (t x y) = x ⊗ₜ[𝕜] y := by
  apply ht.tensorEquiv.injective
  simp

/-- Universe-polymorphic universal factorization property of a vector-space tensor product
operator into an arbitrary `𝕜`-module `V'` in any universe `w`. -/
theorem IsVectorTensorProductOp.existsUnique_lift {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V') :
    ∃! L : V →ₗ[𝕜] V', ∀ (x : V₁) (y : V₂), L (t x y) = β x y := by
  refine ⟨(TensorProduct.lift β).comp ht.tensorEquiv.symm.toLinearMap, ?_, ?_⟩
  · intro x y
    simp
  · intro L' hL'
    have hcomp : L'.comp ht.tensorEquiv.toLinearMap = TensorProduct.lift β := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simpa using hL' x y
    ext v
    obtain ⟨z, rfl⟩ := ht.tensorEquiv.surjective v
    simpa using LinearMap.congr_fun hcomp z

/-- The unique linear map `V →ₗ[𝕜] V'` factoring a bilinear map `β` through `t`. -/
noncomputable def IsVectorTensorProductOp.lift {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V') : V →ₗ[𝕜] V' :=
  (TensorProduct.lift β).comp ht.tensorEquiv.symm.toLinearMap

lemma IsVectorTensorProductOp.lift_def {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V') :
    ht.lift β = (TensorProduct.lift β).comp ht.tensorEquiv.symm.toLinearMap := by
  rfl

@[simp]
lemma IsVectorTensorProductOp.lift_tmul {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    (β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V') (x : V₁) (y : V₂) :
    ht.lift β (t x y) = β x y := by
  simp [IsVectorTensorProductOp.lift_def]

/-- Two linear maps out of the target space `V` of a tensor product operator `t` coincide whenever
they agree on all pure tensors `t x y`. -/
theorem IsVectorTensorProductOp.ext {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    {L₁ L₂ : V →ₗ[𝕜] V'} (h : ∀ (x : V₁) (y : V₂), L₁ (t x y) = L₂ (t x y)) :
    L₁ = L₂ := by
  have hcomp : L₁.comp ht.tensorEquiv.toLinearMap = L₂.comp ht.tensorEquiv.toLinearMap := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simpa using h x y
  ext v
  obtain ⟨z, rfl⟩ := ht.tensorEquiv.surjective v
  exact LinearMap.congr_fun hcomp z

/-- Uniqueness of `IsVectorTensorProductOp.lift`. -/
theorem IsVectorTensorProductOp.eq_lift_of_tmul {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t)
    {V' : Type w} [AddCommMonoid V'] [Module 𝕜 V']
    {β : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V'} {L : V →ₗ[𝕜] V'}
    (hL : ∀ (x : V₁) (y : V₂), L (t x y) = β x y) :
    L = ht.lift β :=
  ht.ext fun x y ↦ by rw [hL x y, ht.lift_tmul]

@[simp]
lemma IsVectorTensorProductOp.lift_self {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) :
    ht.lift t = LinearMap.id :=
  (ht.eq_lift_of_tmul (L := LinearMap.id) fun _ _ ↦ rfl).symm

/-- The pure tensors `t x y` span the entire target module `V`. -/
theorem IsVectorTensorProductOp.span_tmul_eq_top {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) :
    Submodule.span 𝕜 { v : V | ∃ (x : V₁) (y : V₂), t x y = v } = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨z, rfl⟩ := ht.tensorEquiv.surjective v
  refine TensorProduct.inductionOn z
    (motive := fun w ↦ ht.tensorEquiv w ∈ Submodule.span 𝕜 { v : V | ∃ x y, t x y = v })
    (fun x y ↦ Submodule.subset_span ⟨x, y, by simp⟩)
    (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂)

/-- The canonical bilinear map `TensorProduct.mk 𝕜 V₁ V₂` is a vector-space tensor product
operator. -/
theorem isVectorTensorProductOp_mk :
    IsVectorTensorProductOp 𝕜 (TensorProduct.mk 𝕜 V₁ V₂) := by
  rw [isVectorTensorProductOp_iff_bijective_lift]
  have h_id : TensorProduct.lift (TensorProduct.mk 𝕜 V₁ V₂) = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [h_id]
  exact Function.bijective_id

/-- Given two vector-space tensor product operators `t₁, t₂` of the same type, the unique linear
operators `ht₁.lift t₂` and `ht₂.lift t₁` are mutual inverses. -/
@[simp]
theorem IsVectorTensorProductOp.lift_comp_lift {t₁ t₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht₁ : IsVectorTensorProductOp 𝕜 t₁) (ht₂ : IsVectorTensorProductOp 𝕜 t₂) :
    (ht₂.lift t₁).comp (ht₁.lift t₂) = LinearMap.id :=
  ht₁.ext fun x y ↦ by simp

/-- The unique linear isomorphism `V ≃ₗ[𝕜] V` sending `t₁ x y` to `t₂ x y` for two vector-space
tensor product operators of the same type. -/
noncomputable def IsVectorTensorProductOp.transitionEquiv {t₁ t₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht₁ : IsVectorTensorProductOp 𝕜 t₁) (ht₂ : IsVectorTensorProductOp 𝕜 t₂) :
    V ≃ₗ[𝕜] V :=
  LinearEquiv.ofLinearMap (ht₁.lift t₂) (ht₂.lift t₁)
    (ht₂.lift_comp_lift ht₁) (ht₁.lift_comp_lift ht₂)

@[simp]
lemma IsVectorTensorProductOp.transitionEquiv_tmul {t₁ t₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht₁ : IsVectorTensorProductOp 𝕜 t₁) (ht₂ : IsVectorTensorProductOp 𝕜 t₂)
    (x : V₁) (y : V₂) :
    ht₁.transitionEquiv ht₂ (t₁ x y) = t₂ x y :=
  ht₁.lift_tmul t₂ x y

@[simp]
lemma IsVectorTensorProductOp.transitionEquiv_symm {t₁ t₂ : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht₁ : IsVectorTensorProductOp 𝕜 t₁) (ht₂ : IsVectorTensorProductOp 𝕜 t₂) :
    (ht₁.transitionEquiv ht₂).symm = ht₂.transitionEquiv ht₁ := by
  rfl

@[simp]
lemma IsVectorTensorProductOp.transitionEquiv_self {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V}
    (ht : IsVectorTensorProductOp 𝕜 t) :
    ht.transitionEquiv ht = LinearEquiv.refl 𝕜 V := by
  ext v
  simp [IsVectorTensorProductOp.transitionEquiv]

end VectorTensorProductOp

section HilbertTensorProductOp

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex polarization for a sesquilinear form vanishing on the diagonal. -/
private lemma sesquilinear_eq_zero_of_diag_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S : E → E → ℂ}
    (h_add_left : ∀ x₁ x₂ y, S (x₁ + x₂) y = S x₁ y + S x₂ y)
    (h_smul_left : ∀ (c : ℂ) x y, S (c • x) y = star c * S x y)
    (h_add_right : ∀ x y₁ y₂, S x (y₁ + y₂) = S x y₁ + S x y₂)
    (h_smul_right : ∀ (c : ℂ) x y, S x (c • y) = c * S x y)
    (h_diag : ∀ x, S x x = 0) (x y : E) :
    S x y = 0 := by
  have h1 : S x y + S y x = 0 := by
    have hxy := h_diag (x + y)
    rw [h_add_left, h_add_right, h_add_right, h_diag x, h_diag y] at hxy
    linear_combination hxy
  have h2 : S x y - S y x = 0 := by
    have hxy := h_diag (x + Complex.I • y)
    rw [h_add_left, h_add_right, h_add_right, h_smul_left, h_smul_right, h_smul_left,
      h_smul_right, h_diag x, h_diag y, RCLike.star_def, Complex.conj_I] at hxy
    have hI : Complex.I * (S x y - S y x) = 0 := by linear_combination hxy
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  have htwo : (2 : ℂ) * S x y = 0 := by linear_combination h1 + h2
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- A complex bilinear map `t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H` between complex inner product spaces is a
Hilbert-space tensor product operator if it is a vector-space tensor product operator and sends
pairs of unit vectors to unit vectors (Section 2.1, line 187). -/
def IsHilbertTensorProductOp (t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H) : Prop :=
  IsVectorTensorProductOp ℂ t ∧
    ∀ (x : H₁) (y : H₂), ‖x‖ = 1 → ‖y‖ = 1 → ‖t x y‖ = 1

lemma isHilbertTensorProductOp_def {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} :
    IsHilbertTensorProductOp t ↔
      IsVectorTensorProductOp ℂ t ∧
        ∀ (x : H₁) (y : H₂), ‖x‖ = 1 → ‖y‖ = 1 → ‖t x y‖ = 1 := by
  rfl

/-- Underlying vector-space tensor product operator property. -/
theorem IsHilbertTensorProductOp.vectorOp {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) : IsVectorTensorProductOp ℂ t :=
  ht.1

/-- Norm multiplicativity `‖t x y‖ = ‖x‖ * ‖y‖` deduced from bilinearity and unit-sphere norm
preservation. -/
theorem IsHilbertTensorProductOp.norm_tmul {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (x : H₁) (y : H₂) :
    ‖t x y‖ = ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx
    simp
  by_cases hy : y = 0
  · subst hy
    simp
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hcx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx
  have hcy : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hny
  let x₀ : H₁ := (‖x‖ : ℂ)⁻¹ • x
  let y₀ : H₂ := (‖y‖ : ℂ)⁻¹ • y
  have hx₀ : ‖x₀‖ = 1 := by
    simp [x₀, norm_smul, inv_mul_cancel₀ hnx]
  have hy₀ : ‖y₀‖ = 1 := by
    simp [y₀, norm_smul, inv_mul_cancel₀ hny]
  have ht₀ : ‖t x₀ y₀‖ = 1 := ht.2 x₀ y₀ hx₀ hy₀
  have hxy : t x y = ((‖x‖ : ℂ) * (‖y‖ : ℂ)) • t x₀ y₀ := by
    have hxx₀ : (‖x‖ : ℂ) • x₀ = x := smul_inv_smul₀ hcx x
    have hyy₀ : (‖y‖ : ℂ) • y₀ = y := smul_inv_smul₀ hcy y
    calc
      t x y = t ((‖x‖ : ℂ) • x₀) ((‖y‖ : ℂ) • y₀) := by rw [hxx₀, hyy₀]
      _ = (‖y‖ : ℂ) • (t ((‖x‖ : ℂ) • x₀) y₀) := (t ((‖x‖ : ℂ) • x₀)).map_smul _ _
      _ = (‖y‖ : ℂ) • ((‖x‖ : ℂ) • t x₀ y₀) := by rw [t.map_smul, LinearMap.smul_apply]
      _ = ((‖x‖ : ℂ) * (‖y‖ : ℂ)) • t x₀ y₀ := by rw [smul_smul, mul_comm]
  rw [hxy, norm_smul, ht₀, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (norm_nonneg y)]

/-- Over `ℂ`, the unit-sphere norm axiom of Section 2.1 automatically forces full multiplicativity
of the inner product on all pure tensors via double complex polarization. -/
theorem IsHilbertTensorProductOp.inner_tmul {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    ⟪t x₁ y₁, t x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  have h_step1 : ∀ (x : H₁) (u₁ u₂ : H₂),
      ⟪t x u₁, t x u₂⟫_ℂ - ⟪x, x⟫_ℂ * ⟪u₁, u₂⟫_ℂ = 0 := by
    intro x
    refine sesquilinear_eq_zero_of_diag_zero
      (S := fun u₁ u₂ ↦ ⟪t x u₁, t x u₂⟫_ℂ - ⟪x, x⟫_ℂ * ⟪u₁, u₂⟫_ℂ)
      (fun u₁ u₂ v ↦ by simp [map_add, inner_add_left]; ring)
      (fun c u v ↦ by simp [map_smul, inner_smul_left, RCLike.star_def]; ring)
      (fun u v₁ v₂ ↦ by simp [map_add, inner_add_right]; ring)
      (fun c u v ↦ by simp [map_smul, inner_smul_right]; ring)
      ?_
    intro u
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ht.norm_tmul]
    push_cast
    ring
  have h_step2 :
      ⟪t x₁ y₁, t x₂ y₂⟫_ℂ - ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ = 0 := by
    refine sesquilinear_eq_zero_of_diag_zero
      (S := fun u₁ u₂ ↦ ⟪t u₁ y₁, t u₂ y₂⟫_ℂ - ⟪u₁, u₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ)
      (fun u₁ u₂ v ↦ by simp [inner_add_left]; ring)
      (fun c u v ↦ by simp [inner_smul_left, RCLike.star_def]; ring)
      (fun u v₁ v₂ ↦ by simp [inner_add_right]; ring)
      (fun c u v ↦ by simp [inner_smul_right]; ring)
      (fun x ↦ h_step1 x y₁ y₂) x₁ x₂
  exact sub_eq_zero.mp h_step2

/-- Canonical linear isometric equivalence `(H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] H` induced by a Hilbert-space
tensor product operator. -/
noncomputable def IsHilbertTensorProductOp.tensorIsometryEquiv {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) : (H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] H :=
  { ht.vectorOp.tensorEquiv with
    norm_map' := fun z ↦ by
      have h_inner : ∀ u v : H₁ ⊗[ℂ] H₂,
          ⟪ht.vectorOp.tensorEquiv u, ht.vectorOp.tensorEquiv v⟫_ℂ = ⟪u, v⟫_ℂ := by
        intro u v
        refine TensorProduct.inductionOn u
          (fun x₁ y₁ ↦ TensorProduct.inductionOn v
            (fun x₂ y₂ ↦ by simp [ht.inner_tmul])
            (fun v₁ v₂ hv₁ hv₂ ↦ by rw [map_add, inner_add_right, inner_add_right, hv₁, hv₂]))
          (fun u₁ u₂ hu₁ hu₂ ↦ by rw [map_add, inner_add_left, inner_add_left, hu₁, hu₂])
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner z z] }

@[simp]
lemma IsHilbertTensorProductOp.tensorIsometryEquiv_tmul {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (x : H₁) (y : H₂) :
    ht.tensorIsometryEquiv (x ⊗ₜ[ℂ] y) = t x y := by
  rfl

@[simp]
lemma IsHilbertTensorProductOp.tensorIsometryEquiv_symm_tmul {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (x : H₁) (y : H₂) :
    ht.tensorIsometryEquiv.symm (t x y) = x ⊗ₜ[ℂ] y :=
  ht.vectorOp.tensorEquiv_symm_tmul x y

/-- Equivalence between the paper's basis-independent `IsHilbertTensorProductOp` predicate and
linear isometric equivalences `(H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] H`. -/
theorem isHilbertTensorProductOp_iff_exists_linearIsometryEquiv {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} :
    IsHilbertTensorProductOp t ↔
      ∃ e : (H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] H, ∀ (x : H₁) (y : H₂), t x y = e (x ⊗ₜ[ℂ] y) := by
  constructor
  · intro ht
    exact ⟨ht.tensorIsometryEquiv, fun x y ↦ rfl⟩
  · rintro ⟨e, he⟩
    have h_lift : TensorProduct.lift t = e.toLinearEquiv.toLinearMap := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simpa using he x y
    refine ⟨isVectorTensorProductOp_iff_bijective_lift.mpr ?_, ?_⟩
    · rw [h_lift]
      exact e.bijective
    · intro x y hx hy
      rw [he x y, e.norm_map, TensorProduct.norm_tmul, hx, hy, mul_one]

/-- The canonical tensor product `TensorProduct.mk ℂ H₁ H₂` is a Hilbert-space tensor product
operator. -/
theorem isHilbertTensorProductOp_mk :
    IsHilbertTensorProductOp (TensorProduct.mk ℂ H₁ H₂) :=
  isHilbertTensorProductOp_iff_exists_linearIsometryEquiv.mpr
    ⟨LinearIsometryEquiv.refl ℂ (H₁ ⊗[ℂ] H₂), fun _ _ ↦ rfl⟩

/-- Section 2.1 (``): for any two Hilbert-space tensor product operators `t₁, t₂`
of the same type `H₁ × H₂ → H`, the unique linear operator relating `t₁` and `t₂` is norm-preserving
and unitary, packaged as a linear isometric equivalence `H ≃ₗᵢ[ℂ] H`. -/
noncomputable def IsHilbertTensorProductOp.transitionIsometryEquiv
    {t₁ t₂ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht₁ : IsHilbertTensorProductOp t₁) (ht₂ : IsHilbertTensorProductOp t₂) :
    H ≃ₗᵢ[ℂ] H :=
  ht₁.tensorIsometryEquiv.symm.trans ht₂.tensorIsometryEquiv

@[simp]
lemma IsHilbertTensorProductOp.transitionIsometryEquiv_toLinearEquiv
    {t₁ t₂ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht₁ : IsHilbertTensorProductOp t₁) (ht₂ : IsHilbertTensorProductOp t₂) :
    (ht₁.transitionIsometryEquiv ht₂).toLinearEquiv =
      ht₁.vectorOp.transitionEquiv ht₂.vectorOp := by
  ext v
  obtain ⟨z, rfl⟩ := ht₁.tensorIsometryEquiv.surjective v
  refine TensorProduct.inductionOn z
    (fun x y ↦ by
      simp [IsHilbertTensorProductOp.transitionIsometryEquiv,
        IsVectorTensorProductOp.transitionEquiv])
    (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, map_add, map_add, hz₁, hz₂])

@[simp]
lemma IsHilbertTensorProductOp.transitionIsometryEquiv_tmul
    {t₁ t₂ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht₁ : IsHilbertTensorProductOp t₁) (ht₂ : IsHilbertTensorProductOp t₂)
    (x : H₁) (y : H₂) :
    ht₁.transitionIsometryEquiv ht₂ (t₁ x y) = t₂ x y := by
  simp [IsHilbertTensorProductOp.transitionIsometryEquiv]

@[simp]
lemma IsHilbertTensorProductOp.transitionIsometryEquiv_symm
    {t₁ t₂ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht₁ : IsHilbertTensorProductOp t₁) (ht₂ : IsHilbertTensorProductOp t₂) :
    (ht₁.transitionIsometryEquiv ht₂).symm = ht₂.transitionIsometryEquiv ht₁ := by
  rfl

/-- Composing a Hilbert-space tensor product operator `t` with any linear isometric equivalence
`U : H ≃ₗᵢ[ℂ] H'` yields a Hilbert-space tensor product operator into `H'`. -/
theorem IsHilbertTensorProductOp.comp_linearIsometryEquiv
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t) (U : H ≃ₗᵢ[ℂ] H') :
    IsHilbertTensorProductOp (t.compr₂ U.toLinearEquiv.toLinearMap) :=
  isHilbertTensorProductOp_iff_exists_linearIsometryEquiv.mpr
    ⟨ht.tensorIsometryEquiv.trans U, fun x y ↦ by simp [LinearMap.compr₂_apply]⟩

end HilbertTensorProductOp

section OperatorConstructions

variable {𝕜 : Type u₀} [CommSemiring 𝕜]
variable {V₁ : Type u₁} {V₂ : Type u₂} {V : Type u}
variable [AddCommMonoid V₁] [Module 𝕜 V₁]
variable [AddCommMonoid V₂] [Module 𝕜 V₂]
variable [AddCommMonoid V] [Module 𝕜 V]

/-- Induced Kronecker/tensor product `L₁ ⊗_t L₂ : V →ₗ[𝕜] V` of linear endomorphisms `L₁` on `V₁`
and `L₂` on `V₂` with respect to a vector-space tensor product operator `t` (Section 3, line 364).
If `t` is not a vector-space tensor product operator, defaults to `0` (callers always supply a proof
`ht : IsVectorTensorProductOp 𝕜 t` or `IsHilbertTensorProductOp t`). -/
noncomputable def opTensor (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V)
    (L₁ : V₁ →ₗ[𝕜] V₁) (L₂ : V₂ →ₗ[𝕜] V₂) : V →ₗ[𝕜] V := by
  classical
  exact if ht : IsVectorTensorProductOp 𝕜 t then
    ht.lift ((t.comp L₁).compl₂ L₂)
  else
    0

lemma opTensor_eq_lift {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} (ht : IsVectorTensorProductOp 𝕜 t)
    (L₁ : V₁ →ₗ[𝕜] V₁) (L₂ : V₂ →ₗ[𝕜] V₂) :
    opTensor t L₁ L₂ = ht.lift ((t.comp L₁).compl₂ L₂) := by
  classical
  simp [opTensor, ht]

@[simp]
lemma opTensor_tmul {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} (ht : IsVectorTensorProductOp 𝕜 t)
    (L₁ : V₁ →ₗ[𝕜] V₁) (L₂ : V₂ →ₗ[𝕜] V₂) (x : V₁) (y : V₂) :
    opTensor t L₁ L₂ (t x y) = t (L₁ x) (L₂ y) := by
  simp [opTensor_eq_lift ht]

@[simp]
lemma opTensor_id {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} (ht : IsVectorTensorProductOp 𝕜 t) :
    opTensor t LinearMap.id LinearMap.id = LinearMap.id :=
  ht.ext fun x y ↦ by simp [opTensor_tmul ht]

@[simp]
lemma opTensor_comp {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} (ht : IsVectorTensorProductOp 𝕜 t)
    (A₁ B₁ : V₁ →ₗ[𝕜] V₁) (A₂ B₂ : V₂ →ₗ[𝕜] V₂) :
    (opTensor t A₁ A₂).comp (opTensor t B₁ B₂) = opTensor t (A₁.comp B₁) (A₂.comp B₂) :=
  ht.ext fun x y ↦ by simp [opTensor_tmul ht]

/-- A vector `ψ : V` is separable (factorizable) with respect to a bilinear operator `t` if
`ψ = t x y` for some `x : V₁` and `y : V₂` (Section 2.2, lines 214–222). -/
def IsSeparableState (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V) (ψ : V) : Prop :=
  ∃ (x : V₁) (y : V₂), ψ = t x y

@[simp]
lemma isSeparableState_iff {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} {ψ : V} :
    IsSeparableState t ψ ↔ ∃ (x : V₁) (y : V₂), ψ = t x y := by
  rfl

lemma isSeparableState_tmul (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V) (x : V₁) (y : V₂) :
    IsSeparableState t (t x y) :=
  ⟨x, y, rfl⟩

/-- A nonzero state `ψ : V` is entangled (inseparable) with respect to `t` if it is not separable
with respect to `t`. -/
def IsEntangledState (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V) (ψ : V) : Prop :=
  ψ ≠ 0 ∧ ¬ IsSeparableState t ψ

@[simp]
lemma isEntangledState_iff {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} {ψ : V} :
    IsEntangledState t ψ ↔ ψ ≠ 0 ∧ ¬ IsSeparableState t ψ := by
  rfl

/-- A linear operator `A : V →ₗ[𝕜] V` is local (factorizable) with respect to `t` if
`A = opTensor t L₁ L₂` for some linear operators `L₁` on `V₁` and `L₂` on `V₂` (Section 4,
lines 441–442). -/
def IsLocalOp (t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V) (A : V →ₗ[𝕜] V) : Prop :=
  ∃ (L₁ : V₁ →ₗ[𝕜] V₁) (L₂ : V₂ →ₗ[𝕜] V₂), A = opTensor t L₁ L₂

@[simp]
lemma isLocalOp_iff {t : V₁ →ₗ[𝕜] V₂ →ₗ[𝕜] V} {A : V →ₗ[𝕜] V} :
    IsLocalOp t A ↔ ∃ (L₁ : V₁ →ₗ[𝕜] V₁) (L₂ : V₂ →ₗ[𝕜] V₂), A = opTensor t L₁ L₂ := by
  rfl

end OperatorConstructions

section HilbertAdjointOpTensor

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Adjoint compatibility `(L₁ ⊗_t L₂)† = L₁† ⊗_t L₂†` for a Hilbert-space tensor product operator
between finite-dimensional complex Hilbert spaces. -/
@[simp]
theorem opTensor_adjoint {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t)
    (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    LinearMap.adjoint (opTensor t L₁ L₂) =
      opTensor t (LinearMap.adjoint L₁) (LinearMap.adjoint L₂) := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro u v
  obtain ⟨z₁, rfl⟩ := ht.tensorIsometryEquiv.surjective u
  obtain ⟨z₂, rfl⟩ := ht.tensorIsometryEquiv.surjective v
  refine TensorProduct.inductionOn z₁
    (fun x₁ y₁ ↦ TensorProduct.inductionOn z₂
      (fun x₂ y₂ ↦ by
        simp [opTensor_tmul ht.vectorOp, ht.inner_tmul, LinearMap.adjoint_inner_left])
      (fun w₁ w₂ hw₁ hw₂ ↦ by
        rw [map_add, map_add, inner_add_right, inner_add_right, hw₁, hw₂]))
    (fun w₁ w₂ hw₁ hw₂ ↦ by
      rw [map_add, map_add, inner_add_left, inner_add_left, hw₁, hw₂])

end HilbertAdjointOpTensor

section UnitaryAndLocalizability

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Unitary element of `unitary (H →ₗ[ℂ] H)` associated with any linear isometric equivalence
`e : H ≃ₗᵢ[ℂ] H` on a finite-dimensional complex Hilbert space. -/
noncomputable def unitaryOfIsometryEquiv (e : H ≃ₗᵢ[ℂ] H) : unitary (H →ₗ[ℂ] H) :=
  ⟨e.toLinearMap, by
    rw [Unitary.mem_iff, LinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    constructor <;> ext x <;> simp⟩

@[simp]
lemma coe_unitaryOfIsometryEquiv (e : H ≃ₗᵢ[ℂ] H) :
    (unitaryOfIsometryEquiv e : H →ₗ[ℂ] H) = e.toLinearMap := by
  rfl

lemma star_coe_unitaryOfIsometryEquiv (e : H ≃ₗᵢ[ℂ] H) :
    star (unitaryOfIsometryEquiv e : H →ₗ[ℂ] H) = e.symm.toLinearMap := by
  rw [LinearMap.star_eq_adjoint, coe_unitaryOfIsometryEquiv,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]

/-- Conversely, any `U : unitary (H →ₗ[ℂ] H)` induces a `LinearIsometryEquiv` `H ≃ₗᵢ[ℂ] H`. -/
noncomputable def isometryEquivOfUnitary (U : unitary (H →ₗ[ℂ] H)) : H ≃ₗᵢ[ℂ] H :=
  { U.1 with
    invFun := ⇑(LinearMap.adjoint U.1)
    left_inv := fun x ↦ LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self U)) x
    right_inv := fun x ↦ LinearMap.congr_fun (congr_arg Subtype.val (Unitary.mul_star_self U)) x
    norm_map' := fun x ↦ by
      have hU : (LinearMap.adjoint U.1) (U.1 x) = x :=
        LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self U)) x
      have h_inner : ⟪U.1 x, U.1 x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, hU]
      change ‖U.1 x‖ = ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner] }

@[simp]
lemma isometryEquivOfUnitary_apply (U : unitary (H →ₗ[ℂ] H)) (x : H) :
    isometryEquivOfUnitary U x = U.1 x := by
  rfl

@[simp]
lemma isometryEquivOfUnitary_symm_apply (U : unitary (H →ₗ[ℂ] H)) (x : H) :
    (isometryEquivOfUnitary U).symm x = LinearMap.adjoint U.1 x := by
  rfl

@[simp]
lemma toLinearMap_isometryEquivOfUnitary (U : unitary (H →ₗ[ℂ] H)) :
    (isometryEquivOfUnitary U).toLinearMap = U.1 := by
  ext x
  rfl

lemma symm_toLinearMap_isometryEquivOfUnitary (U : unitary (H →ₗ[ℂ] H)) :
    (isometryEquivOfUnitary U).symm.toLinearMap = LinearMap.adjoint U.1 := by
  ext x
  rfl

/-- A linear operator `A : H →ₗ[ℂ] H` is localizable with respect to `t` if it is unitarily similar
to a `t`-local operator, i.e. `U† A U = L₁ ⊗_t L₂` for some unitary `U` on `H` and linear operators
`L₁, L₂` on `H₁, H₂` (Section 4, lines 441–442). -/
def IsLocalizableOp (t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H) (A : H →ₗ[ℂ] H) : Prop :=
  ∃ U : unitary (H →ₗ[ℂ] H), IsLocalOp t (LinearMap.adjoint U.1 ∘ₗ A ∘ₗ U.1)

@[simp]
lemma isLocalizableOp_iff {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} {A : H →ₗ[ℂ] H} :
    IsLocalizableOp t A ↔
      ∃ U : unitary (H →ₗ[ℂ] H), IsLocalOp t (LinearMap.adjoint U.1 ∘ₗ A ∘ₗ U.1) := by
  rfl

/-- Every `t`-local operator is `t`-localizable (via the identity unitary). -/
lemma IsLocalOp.isLocalizableOp {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} {A : H →ₗ[ℂ] H}
    (hA : IsLocalOp t A) : IsLocalizableOp t A := by
  refine ⟨1, ?_⟩
  have hid : (LinearMap.adjoint (1 : unitary (H →ₗ[ℂ] H)).1 ∘ₗ A ∘ₗ (1 : unitary (H →ₗ[ℂ] H)).1) =
      A := by
    ext x
    simp
  rwa [hid]

end UnitaryAndLocalizability

end Papers.arxiv_2106_15576
