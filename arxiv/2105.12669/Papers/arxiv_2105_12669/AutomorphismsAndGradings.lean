module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "The automorphisms group and
   the classification of gradings of finite dimensional associative algebras", arXiv:2105.12669
   (v1), https://arxiv.org/abs/2105.12669, DOI: https://doi.org/10.1007/s00025-021-01509-z.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Bialgebra.GroupGrading
public import PaperLib.Algebra.Coalgebra.FiniteDual
public import Papers.arxiv_2105_12669.UniversalBialgebra

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Automorphism Groups and Classification of Gradings via $a(A)$

For a finite-dimensional associative unital algebra $A$ over a field $k$, this module formalizes
the two main applications of Tambara's universal coacting bialgebra $a(A) = \mathrm{CoendAlg}\, k\,
A\, A$ from Section 2:

1. **Automorphism group isomorphism (`\thlabel{automorf}`, `\eqlabel{convolut}`,
   `\eqlabel{izomono}`)**: the monoid isomorphism between group-like elements $G(a(A)^{\circ})$ in
   Sweedler's finite dual and algebra endomorphisms $\mathrm{End}_{\mathrm{Alg}}(A)$, and its
   restriction to units yielding the group isomorphism
   $U(G(a(A)^{\circ})) \simeq^* \mathrm{Aut}_{\mathrm{Alg}}(A)$, together with the matrix
   invertibility criterion in any finite basis of $A$.
2. **Classification of $G$-gradings (`\prlabel{graduari}`, `\eqlabel{gradass}`, `\delabel{conjug}`,
   `\thlabel{nouaclas}`)**: the bijection between bialgebra homomorphisms $a(A) \to k[G]$ and
   internal $G$-gradings on $A$ (mapping the counit-induced trivial bialgebra map to the trivial
   grading), the conjugation equivalence relation $\theta_1 \approx \theta_2$ by invertible
   group-like elements of $a(A)^{\circ}$ in the convolution algebra
   $\mathrm{Hom}(a(A), k[G])$, and the induced bijection between conjugacy classes of bialgebra
   homomorphisms $a(A) \to k[G]$ and isomorphism classes of $G$-gradings on $A$.

## Main declarations

- `Papers.arxiv_2105_12669.CoendAlg.groupLike_mul_basisGen`,
  `Papers.arxiv_2105_12669.CoendAlg.convAlgHom_mul_basisGen`: convolution multiplication
  formulas `\eqlabel{convolut}` on basis generators.
- `Papers.arxiv_2105_12669.CoendAlg.convAlgHomEquivEndAlg`,
  `Papers.arxiv_2105_12669.CoendAlg.finiteDualGroupLikeEquivEndAlg`: monoid isomorphisms from
  `WithConv (CoendAlg k A A →ₐ[k] k)` and `GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))`
  onto `A →ₐ[k] A`.
- `Papers.arxiv_2105_12669.CoendAlg.finiteDualGroupLikeUnitsEquivAut`,
  `Papers.arxiv_2105_12669.CoendAlg.subtypeGroupLikeUnitsEquivAut`: group isomorphisms
  `\thlabel{automorf}` (`U(G(a(A)^{\circ})) ≃* Aut(A)`) with basis formula `\eqlabel{izomono}`.
- `Papers.arxiv_2105_12669.CoendAlg.isUnit_withConv_algHom_iff_isUnit_matrix`: matrix
  invertibility criterion for units in `WithConv (CoendAlg k A A →ₐ[k] k)` relative to a finite
  basis of `A`.
- `Papers.arxiv_2105_12669.CoendAlg.groupGrading_forall_map_mem_iff_map_eq`,
  `Papers.arxiv_2105_12669.CoendAlg.groupGrading_isomorphic_iff_map_eq`: Section 1
  grading-isomorphism equality criteria (`w(A_σ) ⊆ A'_σ` iff `w(A_σ) = A'_σ`).
- `Papers.arxiv_2105_12669.CoendAlg.groupGradingEquivComoduleAlgebra`,
  `Papers.arxiv_2105_12669.CoendAlg.mem_groupGradingEquivComoduleAlgebra_symm_iff`: Section 1
  Montgomery bijection between `G`-gradings and right `k[G]`-comodule algebra structures on `A`
  (`\eqlabel{montgra}`).
- `Papers.arxiv_2105_12669.CoendAlg.bialgHomEquivGroupGrading`,
  `Papers.arxiv_2105_12669.CoendAlg.mem_bialgHomEquivGroupGrading_iff`,
  `Papers.arxiv_2105_12669.CoendAlg.bialgHomEquivGroupGrading_trivial`: grading bijection
  `\prlabel{graduari}` and homogeneous component characterization `\eqlabel{gradass}`.
- `Papers.arxiv_2105_12669.CoendAlg.AreConjugate`,
  `Papers.arxiv_2105_12669.CoendAlg.conjugateSetoid`,
  `Papers.arxiv_2105_12669.CoendAlg.isomorphic_grading_iff_areConjugate`,
  `Papers.arxiv_2105_12669.CoendAlg.conjugateBialgHomEquivGradingClasses`: conjugation
  equivalence `\delabel{conjug}` and classification theorem `\thlabel{nouaclas}`.
- `Papers.arxiv_2105_12669.CoendAlg.permThreeSelfGrading_witness`: concrete nonabelian
  `S₃`-grading witness on `MonoidAlgebra ℚ (Equiv.Perm (Fin 3))`.

## Source correspondence

- `main.tex`: Section 1 (``, grading-isomorphism
  equality criterion and Montgomery's correspondence ``) and Section 2
  (``, ``, ``, ``,
  ``, ``, ``,
  ``–``).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_12669

open scoped TensorProduct
open Algebra

namespace CoendAlg

universe u v w

/-! ### 1. Automorphism group via invertible group-like elements of `a(A)°` -/

section AutomorphismGroup

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Convolution product formula on basis generators in
`GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))`. -/
theorem groupLike_mul_basisGen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (θ₁ θ₂ : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))) (s j : ι) :
    (θ₁ * θ₂).val (basisGen k bA bA s j) =
      ∑ t : ι, θ₁.val (basisGen k bA bA s t) * θ₂.val (basisGen k bA bA t j) := by
  change (θ₁.val * θ₂.val) (basisGen k bA bA s j) = _
  rw [Algebra.FiniteDual.mul_apply, comul_basisGen, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- Convolution product formula on basis generators in
`WithConv (CoendAlg k A A →ₐ[k] k)`. -/
theorem convAlgHom_mul_basisGen {ι : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (φ₁ φ₂ : WithConv (CoendAlg k A A →ₐ[k] k)) (s j : ι) :
    (φ₁ * φ₂).ofConv (basisGen k bA bA s j) =
      ∑ t : ι, φ₁.ofConv (basisGen k bA bA s t) * φ₂.ofConv (basisGen k bA bA t j) := by
  rw [AlgHom.convMul_apply, comul_basisGen, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Algebra.TensorProduct.lift_tmul]

/-- Monoid isomorphism `WithConv (CoendAlg k A A →ₐ[k] k) ≃* (A →ₐ[k] A)` induced by
`CoendAlg.homFieldEquiv`. -/
noncomputable def convAlgHomEquivEndAlg :
    WithConv (CoendAlg k A A →ₐ[k] k) ≃* (A →ₐ[k] A) where
  toFun φ := homFieldEquiv k A A φ.ofConv
  invFun f := WithConv.toConv ((homFieldEquiv k A A).symm f)
  left_inv φ := WithConv.ext ((homFieldEquiv k A A).symm_apply_apply φ.ofConv)
  right_inv f := (homFieldEquiv k A A).apply_symm_apply f
  map_mul' φ₁ φ₂ := by
    let bA := Module.finBasis k A
    apply AlgHom.toLinearMap_injective
    apply bA.ext
    intro j
    simp only [AlgHom.toLinearMap_apply, AlgHom.mul_apply]
    rw [homFieldEquiv_basis_apply bA bA (φ₁ * φ₂).ofConv j,
      homFieldEquiv_basis_apply bA bA φ₂.ofConv j, map_sum]
    simp_rw [map_smul, homFieldEquiv_basis_apply bA bA φ₁.ofConv, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [convAlgHom_mul_basisGen k A bA φ₁ φ₂ s j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]

/-- Definitional underlying map of `CoendAlg.convAlgHomEquivEndAlg`. -/
theorem convAlgHomEquivEndAlg_def (φ : WithConv (CoendAlg k A A →ₐ[k] k)) :
    convAlgHomEquivEndAlg k A φ = homFieldEquiv k A A φ.ofConv := rfl

@[simp, grind =]
theorem convAlgHomEquivEndAlg_apply (φ : WithConv (CoendAlg k A A →ₐ[k] k)) :
    convAlgHomEquivEndAlg k A φ = homFieldEquiv k A A φ.ofConv := rfl

@[simp, grind =]
theorem convAlgHomEquivEndAlg_symm_apply (f : A →ₐ[k] A) :
    ((convAlgHomEquivEndAlg k A).symm f).ofConv = (homFieldEquiv k A A).symm f := rfl

/-- Monoid isomorphism `_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)) ≃* (A →ₐ[k] A)`
identifying group-like elements of the finite dual with algebra endomorphisms of `A`. -/
noncomputable def finiteDualGroupLikeEquivEndAlg :
    _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)) ≃* (A →ₐ[k] A) :=
  (Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A)).trans
    (convAlgHomEquivEndAlg k A)

/-- Definitional factorization of `CoendAlg.finiteDualGroupLikeEquivEndAlg`. -/
theorem finiteDualGroupLikeEquivEndAlg_def
    (g : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))) :
    finiteDualGroupLikeEquivEndAlg k A g =
      convAlgHomEquivEndAlg k A (Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A) g) :=
  rfl

@[simp, grind =]
theorem finiteDualGroupLikeEquivEndAlg_apply
    (g : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))) :
    finiteDualGroupLikeEquivEndAlg k A g =
      homFieldEquiv k A A (Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A) g).ofConv :=
  rfl

/-- Basis expansion formula for `finiteDualGroupLikeEquivEndAlg` on any finite basis `bA` of `A`. -/
theorem finiteDualGroupLikeEquivEndAlg_basis_apply {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι k A) (g : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))
    (i : ι) :
    finiteDualGroupLikeEquivEndAlg k A g (bA i) =
      ∑ s : ι, g.val (basisGen k bA bA s i) • bA s := by
  rw [finiteDualGroupLikeEquivEndAlg_apply, homFieldEquiv_basis_apply bA bA _ i]
  rfl

@[simp, grind =]
theorem finiteDualGroupLikeEquivEndAlg_symm_gen (f : A →ₐ[k] A) (φ : Module.Dual k A) (a : A) :
    ((finiteDualGroupLikeEquivEndAlg k A).symm f).val (gen k A A φ a) = φ (f a) := by
  have h : (finiteDualGroupLikeEquivEndAlg k A).symm f =
      (Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A)).symm
        ((convAlgHomEquivEndAlg k A).symm f) := rfl
  rw [h, Algebra.FiniteDual.groupLikeEquivAlgHom_symm_apply_apply, convAlgHomEquivEndAlg_symm_apply,
    homFieldEquiv_symm_gen]

/-- Canonical group isomorphism between invertible group-like elements of the finite dual `a(A)°`
and algebra automorphisms `A ≃ₐ[k] A`. -/
noncomputable def finiteDualGroupLikeUnitsEquivAut :
    (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ ≃* (A ≃ₐ[k] A) :=
  (Units.mapEquiv (finiteDualGroupLikeEquivEndAlg k A)).trans (AlgEquiv.algHomUnitsEquiv k A)

/-- Definitional characterization of `CoendAlg.finiteDualGroupLikeUnitsEquivAut`. -/
theorem finiteDualGroupLikeUnitsEquivAut_def
    (u : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ) :
    (finiteDualGroupLikeUnitsEquivAut k A u : A →ₐ[k] A) =
      finiteDualGroupLikeEquivEndAlg k A u.val := rfl

@[simp, grind =]
theorem finiteDualGroupLikeUnitsEquivAut_apply
    (u : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ) (a : A) :
    finiteDualGroupLikeUnitsEquivAut k A u a =
      finiteDualGroupLikeEquivEndAlg k A u.val a := rfl

/-- Explicit basis expansion `γ(θ)(e_i) = ∑_s θ(x_{si}) • e_s` for
`finiteDualGroupLikeUnitsEquivAut`. -/
theorem finiteDualGroupLikeUnitsEquivAut_basis_apply {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι k A) (u : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ)
    (i : ι) :
    finiteDualGroupLikeUnitsEquivAut k A u (bA i) =
      ∑ s : ι, u.val.val (basisGen k bA bA s i) • bA s :=
  finiteDualGroupLikeEquivEndAlg_basis_apply k A bA u.val i

@[simp, grind =]
theorem finiteDualGroupLikeUnitsEquivAut_symm_gen (w : A ≃ₐ[k] A) (φ : Module.Dual k A) (a : A) :
    ((finiteDualGroupLikeUnitsEquivAut k A).symm w).val.val (gen k A A φ a) = φ (w a) :=
  finiteDualGroupLikeEquivEndAlg_symm_gen k A (w : A →ₐ[k] A) φ a

/-- Group isomorphism between the subgroup of group-like units of
`Algebra.FiniteDual k (CoendAlg k A A)` and algebra automorphisms `A ≃ₐ[k] A`. -/
noncomputable def subtypeGroupLikeUnitsEquivAut :
    { u : (Algebra.FiniteDual k (CoendAlg k A A))ˣ //
      _root_.IsGroupLikeElem k (u : Algebra.FiniteDual k (CoendAlg k A A)) } ≃* (A ≃ₐ[k] A) :=
  (Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits k (CoendAlg k A A)).symm.trans
    (finiteDualGroupLikeUnitsEquivAut k A)

@[simp, grind =]
theorem subtypeGroupLikeUnitsEquivAut_apply
    (u : { u : (Algebra.FiniteDual k (CoendAlg k A A))ˣ //
      _root_.IsGroupLikeElem k (u : Algebra.FiniteDual k (CoendAlg k A A)) }) (a : A) :
    subtypeGroupLikeUnitsEquivAut k A u a =
      finiteDualGroupLikeUnitsEquivAut k A
        ((Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits k (CoendAlg k A A)).symm u) a := rfl

/-- Explicit basis expansion for `subtypeGroupLikeUnitsEquivAut`. -/
theorem subtypeGroupLikeUnitsEquivAut_basis_apply {ι : Type*} [Fintype ι]
    (bA : Module.Basis ι k A)
    (u : { u : (Algebra.FiniteDual k (CoendAlg k A A))ˣ //
      _root_.IsGroupLikeElem k (u : Algebra.FiniteDual k (CoendAlg k A A)) }) (i : ι) :
    subtypeGroupLikeUnitsEquivAut k A u (bA i) =
      ∑ s : ι, (u.1 : Algebra.FiniteDual k (CoendAlg k A A)) (basisGen k bA bA s i) • bA s :=
  finiteDualGroupLikeUnitsEquivAut_basis_apply k A bA _ i

variable {k A}

/-- Relative to any finite basis `bA` of `A`, the matrix of `homFieldEquiv k A A θ` is
`(s, i) ↦ θ (basisGen k bA bA s i)`. -/
theorem toMatrixAlgEquiv_homFieldEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (θ : CoendAlg k A A →ₐ[k] k) :
    LinearMap.toMatrixAlgEquiv bA (homFieldEquiv k A A θ).toLinearMap =
      Matrix.of (fun s i ↦ θ (basisGen k bA bA s i)) := by
  ext s i
  rw [LinearMap.toMatrixAlgEquiv_apply, AlgHom.toLinearMap_apply, ← Module.Basis.coord_apply,
    homFieldEquiv_basis_apply bA bA θ i, map_sum, Matrix.of_apply]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Matrix invertibility criterion: an algebra character `θ : CoendAlg k A A →ₐ[k] k` is a
convolution unit in `WithConv (CoendAlg k A A →ₐ[k] k)` if and only if its matrix
`Matrix.of (fun s i ↦ θ (basisGen k bA bA s i))` is invertible in `Matrix ι ι k`. -/
theorem isUnit_withConv_algHom_iff_isUnit_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (θ : CoendAlg k A A →ₐ[k] k) :
    IsUnit (WithConv.toConv θ) ↔ IsUnit (Matrix.of (fun s i : ι ↦ θ (basisGen k bA bA s i))) := by
  rw [← MulEquiv.isUnit_map (convAlgHomEquivEndAlg k A) (x := WithConv.toConv θ),
    convAlgHomEquivEndAlg_apply, ← toMatrixAlgEquiv_homFieldEquiv bA θ,
    MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv bA), Module.End.isUnit_iff]
  constructor
  · rintro ⟨u, hu⟩
    let w : A ≃ₐ[k] A := AlgEquiv.algHomUnitsEquiv k A u
    have hw : w.toAlgHom = homFieldEquiv k A A θ := hu
    rw [← hw]
    exact w.bijective
  · intro hbij
    let w : A ≃ₐ[k] A := AlgEquiv.ofBijective (homFieldEquiv k A A θ) hbij
    exact ⟨(AlgEquiv.algHomUnitsEquiv k A).symm w, rfl⟩

end AutomorphismGroup

/-! ### 2. Classification of gradings via bialgebra maps `a(A) → k[G]` -/

section GradingClassification

variable (k : Type u) (G : Type w) (A : Type v)
  [Field k] [Monoid G] [Ring A] [Algebra k A] [FiniteDimensional k A]

omit [FiniteDimensional k A] in
/-- Grading-isomorphism criterion: for an algebra automorphism `w : A ≃ₐ[k] A` and
two `G`-gradings `𝒜, ℬ` on `A`, `w(𝒜 g) ⊆ ℬ g` for all `g : G` if and only if
`(𝒜 g).map w.toLinearMap = ℬ g` for all `g : G`. -/
theorem groupGrading_forall_map_mem_iff_map_eq
    (𝒜 ℬ : Algebra.GroupGrading k G A) (w : A ≃ₐ[k] A) :
    (∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) ↔ (∀ g, (𝒜 g).map w.toLinearMap = ℬ g) :=
  Algebra.GroupGrading.forall_map_mem_iff_map_eq 𝒜 ℬ w

omit [FiniteDimensional k A] in
/-- Grading-isomorphism equality criterion: two `G`-gradings `𝒜` and `ℬ` on `A` are
isomorphic if and only if there exists an algebra automorphism `w : A ≃ₐ[k] A` such that
`(𝒜 g).map w.toLinearMap = ℬ g` for all `g : G`. -/
theorem groupGrading_isomorphic_iff_map_eq (𝒜 ℬ : Algebra.GroupGrading k G A) :
    𝒜.Isomorphic ℬ ↔ ∃ w : A ≃ₐ[k] A, ∀ g, (𝒜 g).map w.toLinearMap = ℬ g :=
  Algebra.GroupGrading.isomorphic_iff_map_eq 𝒜 ℬ

/-- Montgomery's correspondence: canonical bijection between internal `G`-gradings on `A`
and right `k[G]`-comodule algebra structures on `A`. -/
noncomputable abbrev groupGradingEquivComoduleAlgebra :=
  @TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra

omit [FiniteDimensional k A] in
/-- Homogeneous component characterization for Montgomery's correspondence: for a right
`k[G]`-comodule algebra `c`, `x : A` lies in the `σ`-component of
`(TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).symm c` if and only if
`c.toComodule.coact x = x ⊗ₜ[k] MonoidAlgebra.single σ (1 : k)`. -/
theorem mem_groupGradingEquivComoduleAlgebra_symm_iff
    (c : TauCeti.ComoduleAlgebra k (MonoidAlgebra k G) A) (σ : G) (x : A) :
    x ∈ (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).symm c σ ↔
      c.toComodule.coact x = x ⊗ₜ[k] MonoidAlgebra.single σ (1 : k) := by
  rw [Algebra.GroupGrading.groupGradingEquivComoduleAlgebra_symm_apply,
    @TauCeti.Comodule.mem_weightSpace k G A _ _ _ c.toComodule σ x]

/-- Canonical bijection between bialgebra homomorphisms
`CoendAlg k A A →ₐc[k] MonoidAlgebra k G` and internal `G`-gradings on `A`. -/
noncomputable def bialgHomEquivGroupGrading :
    (CoendAlg k A A →ₐc[k] MonoidAlgebra k G) ≃ Algebra.GroupGrading k G A :=
  (equivBialgHomOfComoduleAlgebra k A (MonoidAlgebra k G)).trans
    (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).symm

/-- Definitional factorization of `CoendAlg.bialgHomEquivGroupGrading`. -/
theorem bialgHomEquivGroupGrading_def (θ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    bialgHomEquivGroupGrading k G A θ =
      (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).symm
        (toComoduleAlgebraOfBialgHom θ) := by
  dsimp only [bialgHomEquivGroupGrading, Equiv.trans_apply]
  rw [equivBialgHomOfComoduleAlgebra_apply]

/-- Homogeneous component characterization: an element `x : A` lies in
`(bialgHomEquivGroupGrading k G A θ) σ` iff `((Id_A ⊗ θ) ∘ η_A)(x) = x ⊗ [σ]`. -/
@[simp, grind =]
theorem mem_bialgHomEquivGroupGrading_iff (θ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G)
    (σ : G) (x : A) :
    x ∈ bialgHomEquivGroupGrading k G A θ σ ↔
      (Algebra.TensorProduct.map (AlgHom.id k A)
          (θ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)) (unit k A A x) =
        x ⊗ₜ[k] MonoidAlgebra.single σ (1 : k) := by
  rw [bialgHomEquivGroupGrading_def,
    Algebra.GroupGrading.groupGradingEquivComoduleAlgebra_symm_apply,
    @TauCeti.Comodule.mem_weightSpace k G A _ _ _ (toComoduleAlgebraOfBialgHom θ).toComodule σ x,
    ← @TauCeti.ComoduleAlgebra.coactAlgHom_apply k (MonoidAlgebra k G) A _ _ _ _ _
      (toComoduleAlgebraOfBialgHom θ) x,
    coactAlgHom_toComoduleAlgebraOfBialgHom]
  rfl

/-- Trivial bialgebra homomorphism `a(A) → k[G]` sending `x ↦ algebraMap k (k[G]) (ε x)`. -/
noncomputable def trivialMonoidAlgebraBialgHom :
    CoendAlg k A A →ₐc[k] MonoidAlgebra k G where
  toLinearMap := (Algebra.ofId k (MonoidAlgebra k G)).toLinearMap ∘ₗ
    Coalgebra.counit (R := k) (A := CoendAlg k A A)
  counit_comp := by
    ext x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
      Bialgebra.counit_algebraMap]
  map_comp_comul := by
    ext x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply]
    have hmap : _root_.TensorProduct.map
        ((Algebra.ofId k (MonoidAlgebra k G)).toLinearMap ∘ₗ
          Coalgebra.counit (R := k) (A := CoendAlg k A A))
        ((Algebra.ofId k (MonoidAlgebra k G)).toLinearMap ∘ₗ
          Coalgebra.counit (R := k) (A := CoendAlg k A A))
        (Coalgebra.comul (R := k) x) =
        Coalgebra.counit (R := k) ((_root_.TensorProduct.rid k (CoendAlg k A A))
          ((Coalgebra.counit (R := k) (A := CoendAlg k A A)).lTensor (CoendAlg k A A)
            (Coalgebra.comul (R := k) x))) •
          ((1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : MonoidAlgebra k G)) := by
      generalize Coalgebra.comul (R := k) x = z
      induction z using _root_.TensorProduct.inductionOn with
      | tmul a b =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, LinearMap.lTensor_tmul,
          _root_.TensorProduct.rid_tmul, map_smul, smul_eq_mul, _root_.TensorProduct.smul_tmul,
          _root_.TensorProduct.tmul_smul, smul_smul, mul_comm]
      | add u v hu hv =>
        simp only [map_add, hu, hv, add_smul]
    have hc := congrArg (fun w : CoendAlg k A A ⊗[k] k ↦
      (Coalgebra.counit (R := k) ((_root_.TensorProduct.rid k (CoendAlg k A A)) w)) •
        ((1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : MonoidAlgebra k G)))
      (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := CoendAlg k A A)) x)
    rw [LinearMap.comp_apply] at hc
    rw [hmap, hc, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
      _root_.TensorProduct.rid_tmul, one_smul]
    change _ = Coalgebra.comul (R := k) (algebraMap k (MonoidAlgebra k G) (Coalgebra.counit x))
    rw [Bialgebra.comul_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  map_one' := by
    change algebraMap k (MonoidAlgebra k G) (Coalgebra.counit (R := k) (1 : CoendAlg k A A)) = 1
    rw [Bialgebra.counit_one, map_one]
  map_mul' x y := by
    change algebraMap k (MonoidAlgebra k G) (Coalgebra.counit (R := k) (x * y)) =
      algebraMap k (MonoidAlgebra k G) (Coalgebra.counit (R := k) x) *
        algebraMap k (MonoidAlgebra k G) (Coalgebra.counit (R := k) y)
    rw [Bialgebra.counit_mul, map_mul]

@[simp, grind =]
theorem trivialMonoidAlgebraBialgHom_apply (x : CoendAlg k A A) :
    trivialMonoidAlgebraBialgHom k G A x =
      algebraMap k (MonoidAlgebra k G) (Coalgebra.counit (R := k) x) := rfl

/-- Under `bialgHomEquivGroupGrading`, `trivialMonoidAlgebraBialgHom` corresponds to the
trivial `G`-grading `Algebra.GroupGrading.trivial k G A`. -/
@[simp]
theorem bialgHomEquivGroupGrading_trivial :
    bialgHomEquivGroupGrading k G A (trivialMonoidAlgebraBialgHom k G A) =
      Algebra.GroupGrading.trivial k G A := by
  apply (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).injective
  rw [bialgHomEquivGroupGrading_def,
    (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).apply_symm_apply,
    Algebra.GroupGrading.groupGradingEquivComoduleAlgebra_apply,
    Algebra.GroupGrading.toComoduleAlgebra_trivial]
  apply TauCeti.ComoduleAlgebra.ext
  ext a
  rw [← @TauCeti.ComoduleAlgebra.coactAlgHom_apply k (MonoidAlgebra k G) A _ _ _ _ _
      (toComoduleAlgebraOfBialgHom (trivialMonoidAlgebraBialgHom k G A)) a,
    coactAlgHom_toComoduleAlgebraOfBialgHom]
  have hrhs : (TauCeti.ComoduleAlgebra.trivial k (MonoidAlgebra k G) A).toComodule.coact a =
      ((Algebra.TensorProduct.map (AlgHom.id k A)
          (Algebra.ofId k (MonoidAlgebra k G))).comp
        ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)) a := by
    rw [TauCeti.ComoduleAlgebra.toComodule_trivial, TauCeti.Comodule.trivial_coact_apply]
    change a ⊗ₜ[k] (1 : MonoidAlgebra k G) =
      (Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k (MonoidAlgebra k G)))
        (a ⊗ₜ[k] (1 : k))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  rw [hrhs]
  have hmap : (trivialMonoidAlgebraBialgHom k G A : CoendAlg k A A →ₐ[k] MonoidAlgebra k G) =
      (Algebra.ofId k (MonoidAlgebra k G)).comp (counitAlgHom k A) := by
    ext z
    rfl
  rw [AlgHom.comp_apply, hmap]
  calc
    (Algebra.TensorProduct.map (AlgHom.id k A)
          ((Algebra.ofId k (MonoidAlgebra k G)).comp (counitAlgHom k A))) (unit k A A a)
        = ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k (MonoidAlgebra k G))).comp
            ((Algebra.TensorProduct.map (AlgHom.id k A) (counitAlgHom k A)).comp
              (unit k A A))) a := by
          rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
          rfl
    _ = ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k (MonoidAlgebra k G))).comp
            ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)) a := by
          rw [map_counitAlgHom_comp_unit]

/-- Embed an invertible group-like element `g ∈ U(G(a(A)°))` into `(WithConv (a(A) →ₗ[k] k[G]))ˣ`
by postcomposing with `algebraMap k (MonoidAlgebra k G)`. -/
noncomputable def groupLikeUnitToConv
    (g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ) :
    (WithConv (CoendAlg k A A →ₗ[k] MonoidAlgebra k G))ˣ :=
  Units.map (Algebra.FiniteDual.toConvLinearMapHom k (CoendAlg k A A)
      (MonoidAlgebra k G)).toMonoidHom
    (Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits k (CoendAlg k A A) g).1

@[simp, grind =]
theorem groupLikeUnitToConv_apply
    (g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ) (x : CoendAlg k A A) :
    ((groupLikeUnitToConv k G A g).val.ofConv) x =
      algebraMap k (MonoidAlgebra k G) (g.val.val x) := rfl

@[simp, grind =]
theorem groupLikeUnitToConv_inv_apply
    (g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ) (x : CoendAlg k A A) :
    ((↑((groupLikeUnitToConv k G A g)⁻¹) :
        WithConv (CoendAlg k A A →ₗ[k] MonoidAlgebra k G)).ofConv) x =
      algebraMap k (MonoidAlgebra k G) (g.inv.val x) := rfl

/-- Two bialgebra homomorphisms `θ₁, θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G` are
conjugate iff `θ₂ = g ⋆ θ₁ ⋆ g⁻¹` in the convolution algebra
`WithConv (CoendAlg k A A →ₗ[k] MonoidAlgebra k G)` for some `g ∈ U(G(a(A)°))`. -/
def AreConjugate (θ₁ θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) : Prop :=
  ∃ g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ,
    WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) =
      (groupLikeUnitToConv k G A g).val *
        WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
          (groupLikeUnitToConv k G A g).inv

/-- Definitional unfolding of `CoendAlg.AreConjugate`. -/
theorem areConjugate_def (θ₁ θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    AreConjugate k G A θ₁ θ₂ =
      ∃ g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ,
        WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) =
          (groupLikeUnitToConv k G A g).val *
            WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
              (groupLikeUnitToConv k G A g).inv := rfl

/-- Equivalent multiplication form of conjugation: `θ₂ ⋆ g = g ⋆ θ₁`. -/
theorem areConjugate_iff_mul_eq (θ₁ θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    AreConjugate k G A θ₁ θ₂ ↔
      ∃ g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ,
        WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
            (groupLikeUnitToConv k G A g).val =
          (groupLikeUnitToConv k G A g).val *
            WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) := by
  refine exists_congr fun g ↦ ?_
  let u := groupLikeUnitToConv k G A g
  constructor
  · intro h
    calc
      WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) * u.val
          = (u.val * WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
              u.inv) * u.val := by rw [h]
      _ = u.val * WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
            (u.inv * u.val) := by simp only [mul_assoc]
      _ = u.val * WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) := by
            rw [u.inv_val, mul_one]
  · intro h
    calc
      WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G)
          = WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
              (u.val * u.inv) := by rw [u.val_inv, mul_one]
      _ = (WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) * u.val) *
            u.inv := by simp only [mul_assoc]
      _ = u.val * WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
            u.inv := by rw [h]

/-- Conjugation `AreConjugate k G A` is an equivalence relation on bialgebra homomorphisms
`CoendAlg k A A →ₐc[k] MonoidAlgebra k G`. -/
theorem areConjugate_equivalence : Equivalence (AreConjugate k G A) where
  refl θ := ⟨1, by
    have h1 : groupLikeUnitToConv k G A 1 = 1 := Units.ext rfl
    simp [h1]⟩
  symm := fun {θ₁ θ₂} ⟨g, hg⟩ ↦ by
    refine ⟨g⁻¹, ?_⟩
    have huv : (groupLikeUnitToConv k G A g⁻¹).val = (groupLikeUnitToConv k G A g).inv := rfl
    have hui : (groupLikeUnitToConv k G A g⁻¹).inv = (groupLikeUnitToConv k G A g).val := rfl
    rw [huv, hui, hg]
    calc
      WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G)
          = ((groupLikeUnitToConv k G A g).inv * (groupLikeUnitToConv k G A g).val) *
              WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
              ((groupLikeUnitToConv k G A g).inv * (groupLikeUnitToConv k G A g).val) := by
            rw [(groupLikeUnitToConv k G A g).inv_val, one_mul, mul_one]
      _ = (groupLikeUnitToConv k G A g).inv *
            ((groupLikeUnitToConv k G A g).val *
              WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
              (groupLikeUnitToConv k G A g).inv) *
          (groupLikeUnitToConv k G A g).val := by simp only [mul_assoc]
  trans := fun {θ₁ θ₂ θ₃} ⟨g, hg⟩ ⟨h, hh⟩ ↦ by
    refine ⟨h * g, ?_⟩
    have hug : groupLikeUnitToConv k G A (h * g) =
        groupLikeUnitToConv k G A h * groupLikeUnitToConv k G A g := by
      dsimp only [groupLikeUnitToConv]
      rw [map_mul]
      change Units.map _ ((Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits k
          (CoendAlg k A A) h).1 *
        (Algebra.FiniteDual.groupLikeUnitsEquivSubtypeUnits k (CoendAlg k A A) g).1) = _
      rw [map_mul]
    have hug_val : (groupLikeUnitToConv k G A (h * g)).val =
        (groupLikeUnitToConv k G A h).val * (groupLikeUnitToConv k G A g).val := by
      rw [hug]; rfl
    have hug_inv : (groupLikeUnitToConv k G A (h * g)).inv =
        (groupLikeUnitToConv k G A g).inv * (groupLikeUnitToConv k G A h).inv := by
      rw [hug]; rfl
    rw [hug_val, hug_inv, hh, hg]
    simp only [mul_assoc]

/-- Setoid of conjugation equivalence on `CoendAlg k A A →ₐc[k] MonoidAlgebra k G`. -/
def conjugateSetoid : Setoid (CoendAlg k A A →ₐc[k] MonoidAlgebra k G) where
  r := AreConjugate k G A
  iseqv := areConjugate_equivalence k G A

@[simp]
theorem conjugateSetoid_r (θ₁ θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    (conjugateSetoid k G A).r θ₁ θ₂ ↔ AreConjugate k G A θ₁ θ₂ := Iff.rfl

omit [FiniteDimensional k A] in
private theorem convMul_tensor_mul (a b : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)
    (hcomm : ∀ x y, a x * b y = b y * a x)
    (z₁ z₂ : CoendAlg k A A ⊗[k] CoendAlg k A A) :
    LinearMap.mul' k (MonoidAlgebra k G)
        (_root_.TensorProduct.map a.toLinearMap b.toLinearMap (z₁ * z₂)) =
      LinearMap.mul' k (MonoidAlgebra k G)
          (_root_.TensorProduct.map a.toLinearMap b.toLinearMap z₁) *
        LinearMap.mul' k (MonoidAlgebra k G)
          (_root_.TensorProduct.map a.toLinearMap b.toLinearMap z₂) := by
  induction z₁ using _root_.TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ =>
    simp only [add_mul, map_add] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]
  | tmul x₁ x₂ =>
    induction z₂ using _root_.TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ =>
      simp only [mul_add, map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
    | tmul y₁ y₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul,
        LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul]
      calc
        a x₁ * a y₁ * (b x₂ * b y₂) = a x₁ * (a y₁ * b x₂) * b y₂ := by simp only [mul_assoc]
        _ = a x₁ * (b x₂ * a y₁) * b y₂ := by rw [hcomm y₁ x₂]
        _ = a x₁ * b x₂ * (a y₁ * b y₂) := by simp only [mul_assoc]

private noncomputable def convMulAlgHom (a b : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)
    (hcomm : ∀ x y, a x * b y = b y * a x) : CoendAlg k A A →ₐ[k] MonoidAlgebra k G :=
  AlgHom.ofLinearMap
    ((WithConv.toConv a.toLinearMap * WithConv.toConv b.toLinearMap).ofConv)
    (by
      rw [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, map_one, map_one, one_mul])
    (fun x y ↦ by
      rw [LinearMap.convMul_apply, LinearMap.convMul_apply, LinearMap.convMul_apply,
        Bialgebra.comul_mul]
      exact convMul_tensor_mul k G A a b hcomm (Coalgebra.comul (R := k) x)
        (Coalgebra.comul (R := k) y))

private noncomputable def groupLikeToMonoidAlgebraHom
    (g : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))) :
    CoendAlg k A A →ₐ[k] MonoidAlgebra k G :=
  (Algebra.ofId k (MonoidAlgebra k G)).comp
    (Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A) g).ofConv

private theorem groupLikeToMonoidAlgebraHom_toLinearMap
    (g : _root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A))) :
    (groupLikeToMonoidAlgebraHom k G A g).toLinearMap =
      (Algebra.FiniteDual.toConvLinearMapHom k (CoendAlg k A A)
        (MonoidAlgebra k G) g.val).ofConv :=
  rfl

/-- Isomorphism criterion for induced `G`-gradings: the `G`-gradings associated with
`θ₁, θ₂ : a(A) →ₐc[k] k[G]` are isomorphic if and only if `θ₁` and `θ₂` are conjugate. -/
theorem isomorphic_grading_iff_areConjugate
    (θ₁ θ₂ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    (bialgHomEquivGroupGrading k G A θ₁).Isomorphic (bialgHomEquivGroupGrading k G A θ₂) ↔
      AreConjugate k G A θ₁ θ₂ := by
  let 𝒜₁ := bialgHomEquivGroupGrading k G A θ₁
  let 𝒜₂ := bialgHomEquivGroupGrading k G A θ₂
  rw [Algebra.GroupGrading.isomorphic_iff_nonempty_comoduleEquiv 𝒜₁ 𝒜₂,
    areConjugate_iff_mul_eq k G A θ₁ θ₂]
  have hc₁ : 𝒜₁.toComoduleAlgebra = toComoduleAlgebraOfBialgHom θ₁ := by
    dsimp only [𝒜₁]
    rw [bialgHomEquivGroupGrading_def]
    exact (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).apply_symm_apply _
  have hc₂ : 𝒜₂.toComoduleAlgebra = toComoduleAlgebraOfBialgHom θ₂ := by
    dsimp only [𝒜₂]
    rw [bialgHomEquivGroupGrading_def]
    exact (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra k G A).apply_symm_apply _
  let bA := Module.finBasis k A
  have hco_eq : ∀ (g : (_root_.GroupLike k (Algebra.FiniteDual k (CoendAlg k A A)))ˣ),
      ((@TauCeti.ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k G) A _ _ _ _ _
          𝒜₂.toComoduleAlgebra).comp
          (finiteDualGroupLikeUnitsEquivAut k A g).toAlgHom =
        (Algebra.TensorProduct.map (finiteDualGroupLikeUnitsEquivAut k A g).toAlgHom
          (AlgHom.id k (MonoidAlgebra k G))).comp
          (@TauCeti.ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k G) A _ _ _ _ _
            𝒜₁.toComoduleAlgebra)) ↔
      (WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
          (groupLikeUnitToConv k G A g).val =
        (groupLikeUnitToConv k G A g).val *
          WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G)) := by
    intro g
    have hact₁ : @TauCeti.ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k G) A _ _ _ _ _
        𝒜₁.toComoduleAlgebra =
        (Algebra.TensorProduct.map (AlgHom.id k A)
          (θ₁ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)).comp (unit k A A) := by
      rw [← coactAlgHom_toComoduleAlgebraOfBialgHom θ₁, hc₁]
    have hact₂ : @TauCeti.ComoduleAlgebra.coactAlgHom k (MonoidAlgebra k G) A _ _ _ _ _
        𝒜₂.toComoduleAlgebra =
        (Algebra.TensorProduct.map (AlgHom.id k A)
          (θ₂ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)).comp (unit k A A) := by
      rw [← coactAlgHom_toComoduleAlgebraOfBialgHom θ₂, hc₂]
    rw [hact₁, hact₂]
    let w := finiteDualGroupLikeUnitsEquivAut k A g
    let gHom := groupLikeToMonoidAlgebraHom k G A g.val
    let rightConv := convMulAlgHom k G A (θ₂ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G) gHom
      fun y x ↦ (Algebra.commutes
        ((Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A) g.val).ofConv x)
        (θ₂ y)).symm
    let leftConv := convMulAlgHom k G A gHom (θ₁ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)
      fun x y ↦ Algebra.commutes
        ((Algebra.FiniteDual.groupLikeEquivAlgHom k (CoendAlg k A A) g.val).ofConv x) (θ₁ y)
    have hlhs : ∀ a i, dualEvalEquiv k A (MonoidAlgebra k G)
        (((Algebra.TensorProduct.map (AlgHom.id k A)
            (θ₂ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)).comp (unit k A A)).comp
          w.toAlgHom (bA i)) (bA.coord a) =
        rightConv (basisGen k bA bA a i) := by
      intro a i
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      change dualEvalEquiv k A (MonoidAlgebra k G)
        ((Algebra.TensorProduct.map (AlgHom.id k A)
          (θ₂ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)) (unit k A A (w (bA i)))) (bA.coord a) = _
      rw [finiteDualGroupLikeUnitsEquivAut_basis_apply k A bA g i, map_sum, map_sum, map_sum,
        LinearMap.sum_apply]
      have hterm : ∀ s : Fin (Module.finrank k A),
          dualEvalEquiv k A (MonoidAlgebra k G)
            ((Algebra.TensorProduct.map (AlgHom.id k A)
                (θ₂ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G))
              (unit k A A (g.val.val (basisGen k bA bA s i) • bA s))) (bA.coord a) =
            θ₂ (basisGen k bA bA a s) *
              algebraMap k (MonoidAlgebra k G) (g.val.val (basisGen k bA bA s i)) := by
        intro s
        rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, unit_basis_apply bA bA s,
          map_sum, map_sum, LinearMap.sum_apply]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.CoendAlg.dualEvalEquiv_tmul_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_smul]
          rw [Algebra.smul_def, Algebra.commutes]
          rfl
        · intro x _ hx
          simp [hx]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      simp_rw [hterm]
      change ∑ s, θ₂ (basisGen k bA bA a s) *
          algebraMap k (MonoidAlgebra k G) (g.val.val (basisGen k bA bA s i)) =
        (WithConv.toConv (θ₂ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G) *
          WithConv.toConv gHom.toLinearMap).ofConv (basisGen k bA bA a i)
      rw [LinearMap.convMul_apply, comul_basisGen, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
      rfl
    have hrhs : ∀ a i, dualEvalEquiv k A (MonoidAlgebra k G)
        ((Algebra.TensorProduct.map w.toAlgHom (AlgHom.id k (MonoidAlgebra k G))).comp
          ((Algebra.TensorProduct.map (AlgHom.id k A)
            (θ₁ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G)).comp (unit k A A)) (bA i))
          (bA.coord a) =
        leftConv (basisGen k bA bA a i) := by
      intro a i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, unit_basis_apply bA bA i, map_sum, map_sum,
        map_sum, LinearMap.sum_apply]
      have hterm : ∀ s : Fin (Module.finrank k A),
          dualEvalEquiv k A (MonoidAlgebra k G)
            ((Algebra.TensorProduct.map w.toAlgHom (AlgHom.id k (MonoidAlgebra k G)))
              ((Algebra.TensorProduct.map (AlgHom.id k A)
                (θ₁ : CoendAlg k A A →ₐ[k] MonoidAlgebra k G))
                (bA s ⊗ₜ[k] basisGen k bA bA s i))) (bA.coord a) =
            algebraMap k (MonoidAlgebra k G) (g.val.val (basisGen k bA bA a s)) *
              θ₁ (basisGen k bA bA s i) := by
        intro s
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change dualEvalEquiv k A (MonoidAlgebra k G)
          (w (bA s) ⊗ₜ[k] θ₁ (basisGen k bA bA s i)) (bA.coord a) = _
        rw [Algebra.CoendAlg.dualEvalEquiv_tmul_apply,
          finiteDualGroupLikeUnitsEquivAut_basis_apply k A bA g s, map_sum]
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
        rw [Finset.sum_eq_single a]
        · simp [Algebra.smul_def]
        · intro x _ hx
          simp [hx]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      simp_rw [hterm]
      change ∑ s, algebraMap k (MonoidAlgebra k G) (g.val.val (basisGen k bA bA a s)) *
          θ₁ (basisGen k bA bA s i) =
        (WithConv.toConv gHom.toLinearMap *
          WithConv.toConv (θ₁ : CoendAlg k A A →ₗ[k] MonoidAlgebra k G)).ofConv
          (basisGen k bA bA a i)
      rw [LinearMap.convMul_apply, comul_basisGen, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
      rfl
    have hgconv : WithConv.toConv gHom.toLinearMap = (groupLikeUnitToConv k G A g).val :=
      WithConv.ext (groupLikeToMonoidAlgebraHom_toLinearMap k G A g.val)
    constructor
    · intro hco
      have halg : rightConv = leftConv := by
        apply Algebra.CoendAlg.hom_ext_basis bA bA
        intro a i
        rw [← hlhs a i, ← hrhs a i, hco]
      rw [← hgconv]
      apply WithConv.ofConv_injective
      exact congrArg AlgHom.toLinearMap halg
    · intro hconv
      rw [← hgconv] at hconv
      apply AlgHom.toLinearMap_injective
      apply bA.ext
      intro i
      apply (dualEvalEquiv k A (MonoidAlgebra k G)).injective
      apply bA.dualBasis.ext
      intro a
      rw [Module.Basis.coe_dualBasis]
      have halg : rightConv = leftConv :=
        AlgHom.toLinearMap_injective (congrArg WithConv.ofConv hconv)
      have hgen := DFunLike.congr_fun halg (basisGen k bA bA a i)
      exact (hlhs a i).trans (hgen.trans (hrhs a i).symm)
  constructor
  · rintro ⟨⟨w, hw⟩⟩
    let g := (finiteDualGroupLikeUnitsEquivAut k A).symm w
    have hg : finiteDualGroupLikeUnitsEquivAut k A g = w :=
      (finiteDualGroupLikeUnitsEquivAut k A).apply_symm_apply w
    refine ⟨g, (hco_eq g).mp ?_⟩
    rw [hg]
    exact hw
  · rintro ⟨g, hg⟩
    refine ⟨@TauCeti.ComoduleAlgebra.Equiv.mk k (MonoidAlgebra k G) A A _ _ _ _ _
      𝒜₁.toComoduleAlgebra _ _ 𝒜₂.toComoduleAlgebra
      (finiteDualGroupLikeUnitsEquivAut k A g) ((hco_eq g).mpr hg)⟩

/-- Canonical bijection between conjugacy classes of bialgebra homomorphisms
`CoendAlg k A A →ₐc[k] MonoidAlgebra k G` and isomorphism classes of `G`-gradings on `A`. -/
noncomputable def conjugateBialgHomEquivGradingClasses :
    Quotient (conjugateSetoid k G A) ≃ Quotient (Algebra.GroupGrading.isomorphicSetoid k G A) where
  toFun := Quotient.lift (fun θ ↦ ⟦bialgHomEquivGroupGrading k G A θ⟧) fun _ _ h ↦
    Quotient.sound ((isomorphic_grading_iff_areConjugate k G A _ _).mpr h)
  invFun := Quotient.lift (fun 𝒜 ↦ ⟦(bialgHomEquivGroupGrading k G A).symm 𝒜⟧) fun 𝒜₁ 𝒜₂ h ↦ by
    apply Quotient.sound
    change AreConjugate k G A ((bialgHomEquivGroupGrading k G A).symm 𝒜₁)
      ((bialgHomEquivGroupGrading k G A).symm 𝒜₂)
    rw [← isomorphic_grading_iff_areConjugate]
    have h' : 𝒜₁.Isomorphic 𝒜₂ := h
    simpa only [Equiv.apply_symm_apply] using h'
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h θ =>
      apply Quotient.sound
      change AreConjugate k G A ((bialgHomEquivGroupGrading k G A).symm
        (bialgHomEquivGroupGrading k G A θ)) θ
      rw [Equiv.symm_apply_apply]
      exact (areConjugate_equivalence k G A).refl θ
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h 𝒜 =>
      apply Quotient.sound
      change Algebra.GroupGrading.Isomorphic (bialgHomEquivGroupGrading k G A
        ((bialgHomEquivGroupGrading k G A).symm 𝒜)) 𝒜
      rw [Equiv.apply_symm_apply]
      exact Algebra.GroupGrading.isomorphic_equivalence.refl 𝒜

@[simp]
theorem conjugateBialgHomEquivGradingClasses_mk
    (θ : CoendAlg k A A →ₐc[k] MonoidAlgebra k G) :
    conjugateBialgHomEquivGradingClasses k G A ⟦θ⟧ =
      ⟦bialgHomEquivGroupGrading k G A θ⟧ := rfl

@[simp]
theorem conjugateBialgHomEquivGradingClasses_symm_mk
    (𝒜 : Algebra.GroupGrading k G A) :
    (conjugateBialgHomEquivGradingClasses k G A).symm ⟦𝒜⟧ =
      ⟦(bialgHomEquivGroupGrading k G A).symm 𝒜⟧ := rfl

end GradingClassification

section NonabelianWitness

/-- Nonabelian `S₃`-grading witness over `ℚ`: the self-grading of `ℚ[S₃]` induces a concrete
bialgebra homomorphism `CoendAlg ℚ ℚ[S₃] ℚ[S₃] →ₐc[ℚ] ℚ[S₃]` under
`bialgHomEquivGroupGrading` whose homogeneous pieces support non-commuting elements. -/
theorem permThreeSelfGrading_witness :
    let A := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))
    let θ : CoendAlg ℚ A A →ₐc[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
      (bialgHomEquivGroupGrading ℚ (Equiv.Perm (Fin 3)) A).symm
        (Algebra.GroupGrading.monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3)))
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    σ * τ ≠ τ * σ ∧
      MonoidAlgebra.single σ (1 : ℚ) * MonoidAlgebra.single τ (1 : ℚ) ∈
        bialgHomEquivGroupGrading ℚ (Equiv.Perm (Fin 3)) A θ (σ * τ) ∧
      conjugateBialgHomEquivGradingClasses ℚ (Equiv.Perm (Fin 3)) A ⟦θ⟧ =
        ⟦Algebra.GroupGrading.monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3))⟧ := by
  intro A θ σ τ
  refine ⟨by decide, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact (Algebra.GroupGrading.monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3))).mul_mem
      (Submodule.subset_span rfl) (Submodule.subset_span rfl)
  · simp [θ]

end NonabelianWitness

end CoendAlg

end Papers.arxiv_2105_12669
