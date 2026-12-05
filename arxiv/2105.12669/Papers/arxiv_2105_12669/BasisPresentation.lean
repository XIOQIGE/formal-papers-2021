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

public import PaperLib.Algebra.Bialgebra.Coendomorphism.BasisPresentation
public import Papers.arxiv_2105_12669.CoendAlgebra

/-!
# Section 1: Generators-and-Relations Basis Presentation of $a(A, B)$ and $a(A)$

This module recalls the Section 1 generators-and-relations presentation results of
`arXiv:2105.12669v1` for Tambara's coendomorphism algebra $a(A, B)$ and the quantum symmetry
semigroup $a(A) = a(A, A)$ relative to bases containing $1_A$ and $1_B$.

## Main declarations

- `Papers.arxiv_2105_12669.CoendBasisRel`, `Papers.arxiv_2105_12669.CoendBasisAlg`:
  structure-constant generators-and-relations presentation of $a(A, B)$ (`\eqlabel{const1}`–
  `\eqlabel{relatii}`).
- `Papers.arxiv_2105_12669.CoendBasisAlg.gen`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.gen_mul_rel`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.gen_one_index`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.hom_ext`: coordinate generators, defining relations,
  and extensionality on `CoendBasisAlg`.
- `Papers.arxiv_2105_12669.CoendBasisAlg.unit`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.unit_basis`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.toCoendAlg`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.ofCoendAlg`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.equivCoendAlg`,
  `Papers.arxiv_2105_12669.CoendBasisAlg.map_equivCoendAlg_comp_unit`: explicit unit map
  `\eqlabel{unitadj}` and canonical $k$-algebra isomorphism onto `CoendAlg k A B`.
- `Papers.arxiv_2105_12669.SelfBasisAlg`,
  `Papers.arxiv_2105_12669.SelfBasisAlg.equivCoendAlg`,
  `Papers.arxiv_2105_12669.SelfBasisAlg.map_equivCoendAlg_comp_unit`: self-algebra specialization
  $a(A) = a(A, A)$ (`\eqlabel{relatii2}`, `\eqlabel{unitadj2}`).
- `Papers.arxiv_2105_12669.CoendAlg.exists_basis_one`: existence of a finite basis of any
  nontrivial finite-dimensional $k$-algebra $A$ whose initial vector is $1_A$.

## Source correspondence

- `main.tex` (Section 1, `\eqlabel{const1}`, `\eqlabel{const2}`,
  `\eqlabel{relatii}`, `\eqlabel{unitadj}`, `\eqlabel{relatii2}`, `\eqlabel{unitadj2}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_12669

open scoped TensorProduct

noncomputable section

universe u v w z₁ z₂

/-- Structure-constant defining relations for the basis presentation of `a(A, B)`. -/
public abbrev CoendBasisRel := @Algebra.CoendBasisRel

/-- Explicit generators-and-relations presentation of `a(A, B)` over bases of `A` and `B`. -/
public abbrev CoendBasisAlg := @Algebra.CoendBasisAlg

/-- Explicit generators-and-relations presentation of the quantum symmetry semigroup
`a(A) = a(A, A)` relative to a finite basis of `A` containing `1_A`. -/
public abbrev SelfBasisAlg := @Algebra.SelfBasisAlg

namespace CoendBasisAlg

/-- Coordinate generator `x_{s, i}` in `CoendBasisAlg k bA bB s₀ i₀`. -/
public abbrev gen := @Algebra.CoendBasisAlg.gen

/-- Structure-constant multiplicativity relation in `CoendBasisAlg k bA bB s₀ i₀`. -/
public theorem gen_mul_rel {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)
    (a : ι) (i j : κ) :
    (∑ u ∈ (bB.repr (bB i * bB j)).support,
        bB.repr (bB i * bB j) u • gen bA bB s₀ i₀ a u) =
      ∑ s : ι, ∑ t : ι,
        bA.repr (bA s * bA t) a • (gen bA bB s₀ i₀ s i * gen bA bB s₀ i₀ t j) :=
  Algebra.CoendBasisAlg.gen_mul_rel bA bB s₀ i₀ a i j

/-- Unit normalization relation `x_{a, i₀} = δ_{a, s₀}` in `CoendBasisAlg k bA bB s₀ i₀`. -/
public theorem gen_one_index {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ) (a : ι) :
    gen bA bB s₀ i₀ a i₀ = if a = s₀ then 1 else 0 :=
  Algebra.CoendBasisAlg.gen_one_index bA bB s₀ i₀ a

/-- Extensionality for `k`-algebra homomorphisms out of `CoendBasisAlg k bA bB s₀ i₀`. -/
public theorem hom_ext {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)
    {C : Type*} [Semiring C] [Algebra k C]
    {f g : CoendBasisAlg k bA bB s₀ i₀ →ₐ[k] C}
    (h : ∀ s i, f (gen bA bB s₀ i₀ s i) = g (gen bA bB s₀ i₀ s i)) : f = g :=
  Algebra.CoendBasisAlg.hom_ext bA bB s₀ i₀ h

/-- Explicit unit homomorphism `η_B : B →ₐ[k] A ⊗[k] CoendBasisAlg k bA bB s₀ i₀`. -/
public abbrev unit := @Algebra.CoendBasisAlg.unit

/-- Basis expansion formula for `CoendBasisAlg.unit` on `bB i`. -/
public theorem unit_basis {k : Type u} {A : Type v} {B : Type w} {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    {bA : Module.Basis ι k A} {bB : Module.Basis κ k B} {s₀ : ι} {i₀ : κ}
    (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (i : κ) :
    unit hbA hbB (bB i) = ∑ s : ι, bA s ⊗ₜ[k] gen bA bB s₀ i₀ s i :=
  Algebra.CoendBasisAlg.unit_basis hbA hbB i

/-- Canonical `k`-algebra homomorphism `CoendBasisAlg k bA bB s₀ i₀ →ₐ[k] CoendAlg k A B`. -/
public abbrev toCoendAlg := @Algebra.CoendBasisAlg.toCoendAlg

/-- Canonical `k`-algebra homomorphism `CoendAlg k A B →ₐ[k] CoendBasisAlg k bA bB s₀ i₀`. -/
public abbrev ofCoendAlg := @Algebra.CoendBasisAlg.ofCoendAlg

/-- Canonical `k`-algebra isomorphism `CoendBasisAlg k bA bB s₀ i₀ ≃ₐ[k] CoendAlg k A B`. -/
public abbrev equivCoendAlg := @Algebra.CoendBasisAlg.equivCoendAlg

/-- Forward action of `CoendBasisAlg.equivCoendAlg` on generators `x_{s, i}`. -/
public theorem equivCoendAlg_apply_gen {k : Type u} {A : Type v} {B : Type w}
    {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)
    (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    equivCoendAlg bA bB s₀ i₀ hbA hbB (gen bA bB s₀ i₀ s i) = CoendAlg.basisGen k bA bB s i :=
  Algebra.CoendBasisAlg.equivCoendAlg_apply_gen bA bB s₀ i₀ hbA hbB s i

/-- Inverse action of `CoendBasisAlg.equivCoendAlg` on `CoendAlg.basisGen k bA bB s i`. -/
public theorem equivCoendAlg_symm_basisGen {k : Type u} {A : Type v} {B : Type w}
    {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)
    (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) (s : ι) (i : κ) :
    (equivCoendAlg bA bB s₀ i₀ hbA hbB).symm (CoendAlg.basisGen k bA bB s i) =
      gen bA bB s₀ i₀ s i :=
  Algebra.CoendBasisAlg.equivCoendAlg_symm_basisGen bA bB s₀ i₀ hbA hbB s i

/-- Unit compatibility `(Id_A ⊗ equivCoendAlg) ∘ η_basis = η_B`. -/
public theorem map_equivCoendAlg_comp_unit {k : Type u} {A : Type v} {B : Type w}
    {ι : Type z₁} {κ : Type z₂}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]
    [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (s₀ : ι) (i₀ : κ)
    (hbA : bA s₀ = 1) (hbB : bB i₀ = 1) :
    (Algebra.TensorProduct.map (AlgHom.id k A)
        (equivCoendAlg bA bB s₀ i₀ hbA hbB).toAlgHom).comp (unit hbA hbB) =
      CoendAlg.unit k A B :=
  Algebra.CoendBasisAlg.map_equivCoendAlg_comp_unit bA bB s₀ i₀ hbA hbB

end CoendBasisAlg

namespace SelfBasisAlg

/-- Canonical `k`-algebra isomorphism `SelfBasisAlg k bA s₀ ≃ₐ[k] CoendAlg k A A`. -/
public abbrev equivCoendAlg := @Algebra.SelfBasisAlg.equivCoendAlg

/-- Forward action of `SelfBasisAlg.equivCoendAlg` on generators `x_{s, i}`. -/
public theorem equivCoendAlg_apply_gen {k : Type u} {A : Type v} {ι : Type z₁}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (s₀ : ι) (hbA : bA s₀ = 1) (s i : ι) :
    equivCoendAlg bA s₀ hbA (CoendBasisAlg.gen bA bA s₀ s₀ s i) =
      CoendAlg.basisGen k bA bA s i :=
  Algebra.SelfBasisAlg.equivCoendAlg_apply_gen bA s₀ hbA s i

/-- Inverse action of `SelfBasisAlg.equivCoendAlg` on `CoendAlg.basisGen k bA bA s i`. -/
public theorem equivCoendAlg_symm_basisGen {k : Type u} {A : Type v} {ι : Type z₁}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (s₀ : ι) (hbA : bA s₀ = 1) (s i : ι) :
    (equivCoendAlg bA s₀ hbA).symm (CoendAlg.basisGen k bA bA s i) =
      CoendBasisAlg.gen bA bA s₀ s₀ s i :=
  Algebra.SelfBasisAlg.equivCoendAlg_symm_basisGen bA s₀ hbA s i

/-- Unit compatibility `(Id_A ⊗ equivCoendAlg) ∘ η_basis = η_A` for `SelfBasisAlg k bA s₀`. -/
public theorem map_equivCoendAlg_comp_unit {k : Type u} {A : Type v} {ι : Type z₁}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι k A) (s₀ : ι) (hbA : bA s₀ = 1) :
    (Algebra.TensorProduct.map (AlgHom.id k A)
        (equivCoendAlg bA s₀ hbA).toAlgHom).comp (CoendBasisAlg.unit hbA hbA) =
      CoendAlg.unit k A A :=
  Algebra.SelfBasisAlg.map_equivCoendAlg_comp_unit bA s₀ hbA

end SelfBasisAlg

/-- Any nontrivial finite-dimensional `k`-algebra `A` admits a basis `{e₀, ..., e_{n-1}}` with
`e₀ = 1_A`. -/
public theorem CoendAlg.exists_basis_one (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Nontrivial A] :
    ∃ (hpos : 0 < Module.finrank k A)
      (bA : Module.Basis (Fin (Module.finrank k A)) k A), bA ⟨0, hpos⟩ = 1 :=
  Algebra.CoendAlg.exists_basis_one k A

end

end Papers.arxiv_2105_12669
