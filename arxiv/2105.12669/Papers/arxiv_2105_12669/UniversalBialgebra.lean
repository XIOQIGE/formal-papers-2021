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

public import PaperLib.Algebra.Bialgebra.Coendomorphism.UniversalBialgebra
public import Papers.arxiv_2105_12669.CoendAlgebra

/-!
# Section 1: Universal Coacting Bialgebra Structure on $a(A)$

This module recalls the Section 1 universal coacting bialgebra results of `arXiv:2105.12669v1` on
Tambara's quantum symmetry semigroup $a(A) = a(A, A)$, including its canonical comultiplication and
counit homomorphisms, uniqueness of the bialgebra structure making $(A, \eta_A)$ a right
$a(A)$-comodule algebra (`\prlabel{bialgebra}`), the universal initial-object property in the
category of bialgebras coacting on $A$ (`\thlabel{univbialg}`), and isomorphism invariance.

## Main declarations

- `Papers.arxiv_2105_12669.CoendAlg.comulAlgHom`,
  `Papers.arxiv_2105_12669.CoendAlg.counitAlgHom`: canonical comultiplication and counit
  algebra homomorphisms on `CoendAlg k A A` (`\eqlabel{delta}`, `\eqlabel{epsilo}`).
- `Papers.arxiv_2105_12669.CoendAlg.comul_basisGen`,
  `Papers.arxiv_2105_12669.CoendAlg.comul_gen`,
  `Papers.arxiv_2105_12669.CoendAlg.counit_basisGen`,
  `Papers.arxiv_2105_12669.CoendAlg.counit_gen`: coordinate and generator formulas
  `\eqlabel{deltaeps}` for comultiplication and counit.
- `Papers.arxiv_2105_12669.CoendAlg.eq_instCoalgebra_of_comodule`,
  `Papers.arxiv_2105_12669.CoendAlg.eq_instBialgebra_of_comodule`: uniqueness of the coalgebra
  and bialgebra structures making `(A, η_A)` a right comodule (`\prlabel{bialgebra}`).
- `Papers.arxiv_2105_12669.CoendAlg.liftBialg`,
  `Papers.arxiv_2105_12669.CoendAlg.toComoduleAlgebraOfBialgHom`,
  `Papers.arxiv_2105_12669.CoendAlg.equivBialgHomOfComoduleAlgebra`,
  `Papers.arxiv_2105_12669.CoendAlg.existsUnique_bialgHom_of_comodule`,
  `Papers.arxiv_2105_12669.CoendAlg.selfCongrBialg`: universal coacting bialgebra property
  (`\thlabel{univbialg}`, `\eqlabel{univbialg}`, `\eqlabel{101}`) and isomorphism invariance.

## Source correspondence

- `main.tex` (Section 1, `\delabel{alguniv}`, `\prlabel{bialgebra}`,
  `\eqlabel{deltaeps}`, `\eqlabel{delta}`, `\eqlabel{epsilo}`, `\thlabel{univbialg}`,
  `\eqlabel{univbialg}`, `\eqlabel{101}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_12669.CoendAlg

open scoped TensorProduct

noncomputable section

universe u v

/-- Canonical comultiplication algebra homomorphism
`Δ : CoendAlg k A A →ₐ[k] CoendAlg k A A ⊗[k] CoendAlg k A A`. -/
public abbrev comulAlgHom := @Algebra.CoendAlg.comulAlgHom

/-- Canonical counit algebra homomorphism `ε : CoendAlg k A A →ₐ[k] k`. -/
public abbrev counitAlgHom := @Algebra.CoendAlg.counitAlgHom

/-- Coassociativity compatibility diagram `(Id_A ⊗ Δ) ∘ η_A = (η_A ⊗ Id) ∘ η_A`. -/
public theorem map_comulAlgHom_comp_unit {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    (Algebra.TensorProduct.map (AlgHom.id k A) (comulAlgHom k A)).comp (unit k A A) =
      (Algebra.TensorProduct.assoc k k k A (CoendAlg k A A) (CoendAlg k A A)).toAlgHom.comp
        ((Algebra.TensorProduct.map (unit k A A) (AlgHom.id k (CoendAlg k A A))).comp
          (unit k A A)) :=
  Algebra.CoendAlg.map_comulAlgHom_comp_unit

/-- Counitality compatibility diagram `(Id_A ⊗ ε) ∘ η_A = r_A⁻¹`. -/
public theorem map_counitAlgHom_comp_unit {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    (Algebra.TensorProduct.map (AlgHom.id k A) (counitAlgHom k A)).comp (unit k A A) =
      ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k) :=
  Algebra.CoendAlg.map_counitAlgHom_comp_unit

/-- Evaluating `counitAlgHom` on a canonical generator `gen k A A φ a` gives `φ a`. -/
public theorem counitAlgHom_gen {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (φ : Module.Dual k A) (a : A) :
    counitAlgHom k A (gen k A A φ a) = φ a :=
  Algebra.CoendAlg.counitAlgHom_gen φ a

/-- Evaluating `counitAlgHom` on a coordinate generator `basisGen k bA bA i j` gives `δ_{i, j}`. -/
public theorem counitAlgHom_basisGen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [DecidableEq ι] (bA : Module.Basis ι k A) (i j : ι) :
    counitAlgHom k A (basisGen k bA bA i j) = if i = j then 1 else 0 :=
  Algebra.CoendAlg.counitAlgHom_basisGen bA i j

/-- Evaluating `comulAlgHom` on a canonical generator `gen k A A φ a` over a basis `bA`. -/
public theorem comulAlgHom_gen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [Fintype ι] (bA : Module.Basis ι k A) (φ : Module.Dual k A) (a : A) :
    comulAlgHom k A (gen k A A φ a) =
      ∑ s : ι, gen k A A φ (bA s) ⊗ₜ[k] gen k A A (bA.coord s) a :=
  Algebra.CoendAlg.comulAlgHom_gen bA φ a

/-- Coordinate formula for `comulAlgHom` on basis generators `basisGen k bA bA i j`. -/
public theorem comulAlgHom_basisGen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [Fintype ι] (bA : Module.Basis ι k A) (i j : ι) :
    comulAlgHom k A (basisGen k bA bA i j) =
      ∑ s : ι, basisGen k bA bA i s ⊗ₜ[k] basisGen k bA bA s j :=
  Algebra.CoendAlg.comulAlgHom_basisGen bA i j

/-- Matrix-coalgebra comultiplication formula `Δ(x_{i, j}) = ∑ s, x_{i, s} ⊗ x_{s, j}`. -/
public theorem comul_basisGen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [Fintype ι] (bA : Module.Basis ι k A) (i j : ι) :
    Coalgebra.comul (R := k) (basisGen k bA bA i j) =
      ∑ s : ι, basisGen k bA bA i s ⊗ₜ[k] basisGen k bA bA s j :=
  Algebra.CoendAlg.comul_basisGen bA i j

/-- Generator formula for `Coalgebra.comul` on `CoendAlg k A A`. -/
public theorem comul_gen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [Fintype ι] (bA : Module.Basis ι k A) (φ : Module.Dual k A) (a : A) :
    Coalgebra.comul (R := k) (gen k A A φ a) =
      ∑ s : ι, gen k A A φ (bA s) ⊗ₜ[k] gen k A A (bA.coord s) a :=
  Algebra.CoendAlg.comul_gen bA φ a

/-- Matrix-coalgebra counit formula `ε(x_{i, j}) = δ_{i, j}`. -/
public theorem counit_basisGen {k : Type u} {A : Type v} {ι : Type*}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    [DecidableEq ι] (bA : Module.Basis ι k A) (i j : ι) :
    Coalgebra.counit (R := k) (basisGen k bA bA i j) = if i = j then 1 else 0 :=
  Algebra.CoendAlg.counit_basisGen bA i j

/-- Generator formula for `Coalgebra.counit` on `CoendAlg k A A`. -/
public theorem counit_gen {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (φ : Module.Dual k A) (a : A) :
    Coalgebra.counit (R := k) (gen k A A φ a) = φ a :=
  Algebra.CoendAlg.counit_gen φ a

/-- The comodule algebra coaction on `A` over `CoendAlg k A A` is `CoendAlg.unit k A A`. -/
public theorem coactAlgHom_self_eq_unit (k : Type u) (A : Type v)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    TauCeti.ComoduleAlgebra.coactAlgHom k (CoendAlg k A A) A = unit k A A :=
  Algebra.CoendAlg.coactAlgHom_self_eq_unit k A

/-- Pointwise evaluation of the universal coaction on `A` over `CoendAlg k A A`. -/
public theorem coact_self_apply (k : Type u) (A : Type v)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] (a : A) :
    TauCeti.Comodule.coact (R := k) (C := CoendAlg k A A) a = unit k A A a :=
  Algebra.CoendAlg.coact_self_apply k A a

/-- Uniqueness of the coalgebra structure on `CoendAlg k A A` making `unit k A A` a right
comodule coaction on `A`. -/
public theorem eq_instCoalgebra_of_comodule (k : Type u) (A : Type v)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (B' : Coalgebra k (CoendAlg k A A))
    (hcounit_one : B'.counit 1 = 1)
    (hcounit_mul : ∀ x y, B'.counit (x * y) = B'.counit x * B'.counit y)
    (hcomul_one : B'.comul 1 = 1)
    (hcomul_mul : ∀ x y, B'.comul (x * y) = B'.comul x * B'.comul y)
    (C' : @TauCeti.Comodule k (CoendAlg k A A) A _ _ _ B' _ _)
    (hcoact : C'.coact = (unit k A A).toLinearMap) :
    B' = Algebra.CoendAlg.instCoalgebra k A :=
  Algebra.CoendAlg.eq_instCoalgebra_of_comodule k A B' hcounit_one hcounit_mul hcomul_one
    hcomul_mul C' hcoact

/-- Uniqueness of the bialgebra structure on `CoendAlg k A A` extending its `k`-algebra structure
and making `unit k A A` a right comodule coaction on `A`. -/
public theorem eq_instBialgebra_of_comodule (k : Type u) (A : Type v)
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (B' : Bialgebra k (CoendAlg k A A))
    (halg : B'.toAlgebra = (inferInstance : Algebra k (CoendAlg k A A)))
    (C' : @TauCeti.Comodule k (CoendAlg k A A) A _ _ B'.toAlgebra.toModule B'.toCoalgebra _ _)
    (hcoact : C'.coact = halg.symm ▸ (unit k A A).toLinearMap) :
    B' = Algebra.CoendAlg.instBialgebra k A :=
  Algebra.CoendAlg.eq_instBialgebra_of_comodule k A B' halg C' hcoact

/-- Universal bialgebra homomorphism induced by a right `H`-comodule algebra structure on `A`. -/
public abbrev liftBialg := @Algebra.CoendAlg.liftBialg

/-- Underlying `k`-algebra homomorphism of `liftBialg c`. -/
public theorem liftBialg_toAlgHom {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (c : TauCeti.ComoduleAlgebra k H A) :
    ((liftBialg c : CoendAlg k A A →ₐc[k] H) : CoendAlg k A A →ₐ[k] H) =
      lift (@TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c) :=
  Algebra.CoendAlg.liftBialg_toAlgHom c

/-- Pointwise evaluation of `liftBialg c` on `CoendAlg k A A`. -/
public theorem liftBialg_apply {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H]
    (c : TauCeti.ComoduleAlgebra k H A) (x : CoendAlg k A A) :
    liftBialg c x = lift (@TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ c) x :=
  Algebra.CoendAlg.liftBialg_apply c x

/-- Right `H`-comodule algebra structure on `A` induced by `θ : CoendAlg k A A →ₐc[k] H`. -/
public abbrev toComoduleAlgebraOfBialgHom := @Algebra.CoendAlg.toComoduleAlgebraOfBialgHom

/-- Coaction algebra homomorphism of `toComoduleAlgebraOfBialgHom θ`. -/
public theorem coactAlgHom_toComoduleAlgebraOfBialgHom {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (θ : CoendAlg k A A →ₐc[k] H) :
    @TauCeti.ComoduleAlgebra.coactAlgHom k H A _ _ _ _ _ (toComoduleAlgebraOfBialgHom θ) =
      (Algebra.TensorProduct.map (AlgHom.id k A) (θ : CoendAlg k A A →ₐ[k] H)).comp
        (unit k A A) :=
  Algebra.CoendAlg.coactAlgHom_toComoduleAlgebraOfBialgHom θ

/-- Universal bijection between bialgebra homomorphisms `CoendAlg k A A →ₐc[k] H` and right
`H`-comodule algebra structures on `A`. -/
public abbrev equivBialgHomOfComoduleAlgebra :=
  @Algebra.CoendAlg.equivBialgHomOfComoduleAlgebra

/-- Definitional forward map of `equivBialgHomOfComoduleAlgebra`. -/
public theorem equivBialgHomOfComoduleAlgebra_def {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (θ : CoendAlg k A A →ₐc[k] H) :
    equivBialgHomOfComoduleAlgebra k A H θ = toComoduleAlgebraOfBialgHom θ :=
  Algebra.CoendAlg.equivBialgHomOfComoduleAlgebra_def θ

/-- Forward evaluation of `equivBialgHomOfComoduleAlgebra`. -/
public theorem equivBialgHomOfComoduleAlgebra_apply {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (θ : CoendAlg k A A →ₐc[k] H) :
    equivBialgHomOfComoduleAlgebra k A H θ = toComoduleAlgebraOfBialgHom θ :=
  Algebra.CoendAlg.equivBialgHomOfComoduleAlgebra_apply θ

/-- Inverse evaluation of `equivBialgHomOfComoduleAlgebra`. -/
public theorem equivBialgHomOfComoduleAlgebra_symm_apply {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (c : TauCeti.ComoduleAlgebra k H A) :
    (equivBialgHomOfComoduleAlgebra k A H).symm c = liftBialg c :=
  Algebra.CoendAlg.equivBialgHomOfComoduleAlgebra_symm_apply c

/-- Universal initial-object property of `(CoendAlg k A A, unit k A A)` in the category of
bialgebras coacting on `A`. -/
public theorem existsUnique_bialgHom_of_comodule {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    {H : Type*} [Ring H] [Bialgebra k H] (f : A →ₐ[k] A ⊗[k] H)
    (hcoassoc : _root_.TensorProduct.assoc k A H H ∘ₗ f.toLinearMap.rTensor H ∘ₗ f.toLinearMap =
      Coalgebra.comul.lTensor A ∘ₗ f.toLinearMap)
    (hcounit :
      Coalgebra.counit.lTensor A ∘ₗ f.toLinearMap = (_root_.TensorProduct.mk k A k).flip 1) :
    ∃! θ : CoendAlg k A A →ₐc[k] H,
      (Algebra.TensorProduct.map (AlgHom.id k A) (θ : CoendAlg k A A →ₐ[k] H)).comp
        (unit k A A) = f :=
  Algebra.CoendAlg.existsUnique_bialgHom_of_comodule f hcoassoc hcounit

/-- Bialgebra isomorphism `CoendAlg k A A ≃ₐc[k] CoendAlg k B B` induced by `e : A ≃ₐ[k] B`. -/
public abbrev selfCongrBialg := @Algebra.CoendAlg.selfCongrBialg

end

end Papers.arxiv_2105_12669.CoendAlg
