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

public import PaperLib.Algebra.Bialgebra.Coendomorphism.Basic
public import PaperLib.Algebra.Bialgebra.Coendomorphism.Adjunction

/-!
# Section 1: Tambara's Coendomorphism Algebra $a(A, B)$ and Left Adjunction

This module recalls the Section 1 constructions and results of `arXiv:2105.12669v1` on Tambara's
coendomorphism algebra $a(A, B)$, its universal unit $\eta_B : B \to A \otimes a(A, B)$, its left
adjunction $a(A, -) \dashv A \otimes -$, and the scalar specialization
$\mathrm{Hom}_{\mathrm{Alg}_k}(a(A, B), k) \simeq \mathrm{Hom}_{\mathrm{Alg}_k}(B, A)$.

## Main declarations

- `Papers.arxiv_2105_12669.CoendRel`, `Papers.arxiv_2105_12669.CoendAlg`: basis-independent
  defining relations and coendomorphism algebra $a(A, B)$.
- `Papers.arxiv_2105_12669.CoendAlg.dualEvalEquiv`, `Papers.arxiv_2105_12669.CoendAlg.gen`,
  `Papers.arxiv_2105_12669.CoendAlg.basisGen`: dual evaluation equivalence, canonical generators
  $x_{\varphi, b}$, and coordinate basis generators $x_{s, i}$.
- `Papers.arxiv_2105_12669.CoendAlg.unit`, `Papers.arxiv_2105_12669.CoendAlg.lift`,
  `Papers.arxiv_2105_12669.CoendAlg.adjEquiv`, `Papers.arxiv_2105_12669.CoendAlg.functor`,
  `Papers.arxiv_2105_12669.CoendAlg.adjunction`: unit $\eta_B : B \to A \otimes a(A, B)$,
  universal factorization, natural bijection $\gamma_{B, C}$, and left adjunction
  $a(A, -) \dashv A \otimes -$ on `AlgCat k`.
- `Papers.arxiv_2105_12669.CoendAlg.homFieldEquiv`: scalar specialization
  $\gamma : \mathrm{Hom}_{\mathrm{Alg}_k}(a(A, B), k) \simeq \mathrm{Hom}_{\mathrm{Alg}_k}(B, A)$.

## Source correspondence

- `main.tex` (Section 1, `\selabel{prel}`):
  - `\thlabel{adjunctie}`, `\colabel{initialobj}`, `\eqlabel{univerah}`: `CoendAlg.functor`,
    `CoendAlg.adjunction`, `CoendAlg.existsUnique_algHom_comp_unit`.
  - `\eqlabel{unitadj}`: `CoendAlg.unit`, `CoendAlg.unit_apply_eq_sum`,
    `CoendAlg.unit_basis_apply`.
  - `\eqlabel{adjp}`, `\eqlabel{diagrama10}`: `CoendAlg.adjEquiv`, `CoendAlg.adjEquiv_def`,
    `CoendAlg.adjEquiv_apply`, `CoendAlg.adjEquiv_symm_apply`, `CoendAlg.lift`,
    `CoendAlg.lift_gen`, `CoendAlg.lift_basisGen`, `CoendAlg.map_lift_comp_unit`,
    `CoendAlg.lift_unique`.
  - `\colabel{morlbz}`, `\eqlabel{adjpk}`: `CoendAlg.homFieldEquiv`, `CoendAlg.homFieldEquiv_def`,
    `CoendAlg.homFieldEquiv_apply`, `CoendAlg.homFieldEquiv_symm_gen`,
    `CoendAlg.homFieldEquiv_basis_apply`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_12669

open scoped TensorProduct
open CategoryTheory

noncomputable section

universe u v w

/-- Basis-independent defining relations for Tambara's algebra `a(A, B)`. -/
public abbrev CoendRel := @Algebra.CoendRel

/-- Tambara's coendomorphism algebra `a(A, B)` associated with `k`-algebras `A` and `B`. -/
public abbrev CoendAlg := @Algebra.CoendAlg

namespace CoendAlg

/-- Canonical `k`-linear equivalence `A ⊗[k] C ≃ₗ[k] (Module.Dual k A →ₗ[k] C)`. -/
public abbrev dualEvalEquiv := @Algebra.CoendAlg.dualEvalEquiv

/-- Canonical generator `x_{φ, b}` in `CoendAlg k A B`. -/
public abbrev gen := @Algebra.CoendAlg.gen

/-- Coordinate generator `x_{s, i}` in `CoendAlg k A B` relative to bases `bA` and `bB`. -/
public abbrev basisGen := @Algebra.CoendAlg.basisGen

/-- Canonical unit algebra homomorphism `η_B : B →ₐ[k] A ⊗[k] CoendAlg k A B`. -/
public abbrev unit := @Algebra.CoendAlg.unit

/-- Basis expansion formula `η_B b = ∑ s, bA s ⊗ₜ[k] gen k A B (bA.coord s) b`. -/
public theorem unit_apply_eq_sum {k : Type u} {A : Type v} {B : Type w} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] (bA : Module.Basis ι k A) (b : B) :
    unit k A B b = ∑ s : ι, bA s ⊗ₜ[k] gen k A B (bA.coord s) b :=
  Algebra.CoendAlg.unit_apply_eq_sum k A B bA b

/-- Basis expansion formula for `unit k A B` evaluated at `bB i`. -/
public theorem unit_basis_apply {k : Type u} {A : Type v} {B : Type w} {ι κ : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (i : κ) :
    unit k A B (bB i) = ∑ s : ι, bA s ⊗ₜ[k] basisGen k bA bB s i :=
  Algebra.CoendAlg.unit_basis_apply k A B bA bB i

/-- Universal `k`-algebra lift `CoendAlg k A B →ₐ[k] C` induced by `f : B →ₐ[k] A ⊗[k] C`. -/
public abbrev lift := @Algebra.CoendAlg.lift

/-- Evaluation of `CoendAlg.lift f` on a canonical generator `gen k A B φ b`. -/
public theorem lift_gen {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [FiniteDimensional k A]
    {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] A ⊗[k] C) (φ : Module.Dual k A) (b : B) :
    lift f (gen k A B φ b) = dualEvalEquiv k A C (f b) φ :=
  Algebra.CoendAlg.lift_gen f φ b

/-- Evaluation of `CoendAlg.lift f` on a coordinate generator `basisGen k bA bB s i`. -/
public theorem lift_basisGen {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [FiniteDimensional k A]
    {ι κ : Type*} {C : Type*} [Ring C] [Algebra k C]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (f : B →ₐ[k] A ⊗[k] C) (s : ι) (i : κ) :
    lift f (basisGen k bA bB s i) = dualEvalEquiv k A C (f (bB i)) (bA.coord s) :=
  Algebra.CoendAlg.lift_basisGen bA bB f s i

/-- Universal factorization diagram `(Id_A ⊗ lift f) ∘ η_B = f`. -/
public theorem map_lift_comp_unit {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [FiniteDimensional k A]
    {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] A ⊗[k] C) :
    (Algebra.TensorProduct.map (AlgHom.id k A) (lift f)).comp (unit k A B) = f :=
  Algebra.CoendAlg.map_lift_comp_unit f

/-- Uniqueness of the universal factorization through `unit k A B`. -/
public theorem lift_unique {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [FiniteDimensional k A]
    {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] A ⊗[k] C) {θ : CoendAlg k A B →ₐ[k] C}
    (hθ : (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) = f) :
    θ = lift f :=
  Algebra.CoendAlg.lift_unique f hθ

/-- Natural adjunction bijection `γ_{B, C} : (CoendAlg k A B →ₐ[k] C) ≃ (B →ₐ[k] A ⊗[k] C)`. -/
public abbrev adjEquiv := @Algebra.CoendAlg.adjEquiv

/-- Definitional unfolding of `CoendAlg.adjEquiv`. -/
public theorem adjEquiv_def {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (C : Type*) [Ring C] [Algebra k C] (θ : CoendAlg k A B →ₐ[k] C) :
    adjEquiv k A B C θ = (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) :=
  Algebra.CoendAlg.adjEquiv_def C θ

/-- Forward evaluation of `CoendAlg.adjEquiv`. -/
public theorem adjEquiv_apply {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (C : Type*) [Ring C] [Algebra k C] (θ : CoendAlg k A B →ₐ[k] C) :
    adjEquiv k A B C θ = (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) :=
  Algebra.CoendAlg.adjEquiv_apply C θ

/-- Inverse evaluation of `CoendAlg.adjEquiv`. -/
public theorem adjEquiv_symm_apply {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (C : Type*) [Ring C] [Algebra k C] (f : B →ₐ[k] A ⊗[k] C) :
    (adjEquiv k A B C).symm f = lift f :=
  Algebra.CoendAlg.adjEquiv_symm_apply C f

/-- Existence and uniqueness form of the universal property of `(CoendAlg k A B, unit k A B)`. -/
public theorem existsUnique_algHom_comp_unit {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [FiniteDimensional k A]
    {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] A ⊗[k] C) :
    ∃! θ : CoendAlg k A B →ₐ[k] C,
      (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) = f :=
  Algebra.CoendAlg.existsUnique_algHom_comp_unit f

/-- Covariant functorial action of `a(A, -)` on a `k`-algebra homomorphism `g : B₁ →ₐ[k] B₂`. -/
public abbrev map := @Algebra.CoendAlg.map

/-- Congruence equivalence `CoendAlg k A₁ B₁ ≃ₐ[k] CoendAlg k A₂ B₂`. -/
public abbrev congr := @Algebra.CoendAlg.congr

/-- Tambara's left-adjoint functor `a(A, -) : AlgCat k ⥤ AlgCat k`. -/
public abbrev functor := @Algebra.CoendAlg.functor

/-- Left adjunction `a(A, -) ⊣ A ⊗ -` on `AlgCat k` for a finite-dimensional `k`-algebra `A`. -/
public abbrev adjunction := @Algebra.CoendAlg.adjunction

/-- Scalar specialization bijection `γ : (CoendAlg k A B →ₐ[k] k) ≃ (B →ₐ[k] A)`. -/
public abbrev homFieldEquiv := @Algebra.CoendAlg.homFieldEquiv

/-- Definitional formula for `CoendAlg.homFieldEquiv`. -/
public theorem homFieldEquiv_def {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (θ : CoendAlg k A B →ₐ[k] k) :
    homFieldEquiv k A B θ =
      (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A).comp
        ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)) :=
  Algebra.CoendAlg.homFieldEquiv_def k A B θ

/-- Forward evaluation of `CoendAlg.homFieldEquiv`. -/
public theorem homFieldEquiv_apply {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (θ : CoendAlg k A B →ₐ[k] k) :
    homFieldEquiv k A B θ =
      (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A).comp
        ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)) :=
  Algebra.CoendAlg.homFieldEquiv_apply k A B θ

/-- Evaluation of the inverse of `CoendAlg.homFieldEquiv` on a generator `gen k A B φ b`. -/
public theorem homFieldEquiv_symm_gen {k : Type u} {A : Type v} {B : Type w}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    (g : B →ₐ[k] A) (φ : Module.Dual k A) (b : B) :
    (homFieldEquiv k A B).symm g (gen k A B φ b) = φ (g b) :=
  Algebra.CoendAlg.homFieldEquiv_symm_gen k A B g φ b

/-- Basis expansion of `CoendAlg.homFieldEquiv k A B θ` on bases `bA` and `bB`. -/
public theorem homFieldEquiv_basis_apply {k : Type u} {A : Type v} {B : Type w} {ι κ : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] (bA : Module.Basis ι k A) (bB : Module.Basis κ k B)
    (θ : CoendAlg k A B →ₐ[k] k) (i : κ) :
    homFieldEquiv k A B θ (bB i) = ∑ s : ι, θ (basisGen k bA bB s i) • bA s :=
  Algebra.CoendAlg.homFieldEquiv_basis_apply k A B bA bB θ i

end CoendAlg

end

end Papers.arxiv_2105_12669
