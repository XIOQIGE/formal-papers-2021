module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, "Representations and
   O-operators of Hom-(pre)-Jacobi-Jordan algebras", arXiv:2105.14650 (v1),
   https://arxiv.org/abs/2105.14650. Original paper copyright (c) 2021 Sylvain Attan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14650.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Representations, Semidirect Products, and Duals of Hom-Jacobi–Jordan Algebras

Formalization of Section 3.2 (part 1) of Sylvain Attan, *"Representations and
$\mathcal{O}$-operators of Hom-(pre)-Jacobi-Jordan algebras"* (`arXiv:2105.14650v1`, `main.tex`
lines 164–308): representations of Hom-Jacobi–Jordan algebras, reduction to `JacobiJordan.IsRep`,
morphism pullbacks (``), regular and Hom-ideal representations, $\beta^n$- and
$\alpha^n$-twisting (``), semidirect products on `HomAlgebra R (A × M)`
(``), dual and coadjoint representations (``), and concrete
non-vacuity witnesses on `jjFourHomAlg`.

## Main declarations

- `IsHomJJRepr`, `isHomJJRepr_def`, `isHomJJRepr_iff`, `isHomJJRepr_iff_pointwise`,
  `isHomJJRepr_ofNonUnitalAlg_iff`, `isHomJJRepr_of_jacobiJordan`:
  representations of Hom-Jacobi–Jordan algebras and reduction at $\alpha = \mathrm{id}$,
  $\phi = \mathrm{id}$ (`main.tex`, lines 165–179).
- `IsHomJJRepr.of_homAlgHom`, `IsHomJacobiJordan.isHomJJRepr_regular`,
  `homIdealTwist`, `homIdealAction`, `IsHomJacobiJordan.isHomJJRepr_homIdeal`,
  `IsHomJJRepr.comp_pow`, `IsHomJJRepr.comp_twist_pow`,
  `IsHomJacobiJordan.isHomJJRepr_regular_pow`:
  morphism pullbacks, regular and Hom-ideal actions, and twisting by $\beta^n$ and $\alpha^n$
  (`main.tex`, lines 181–220).
- `semidirectMul`, `semidirectMul_multiplicative_iff`, `semidirectHomAlg`,
  `IsHomJJRepr.semidirect_isHomJacobiJordan`, `isHomJJRepr_iff_semidirect`,
  `semidirect_isHomJacobiJordan_iff`:
  semidirect product Hom-Jacobi–Jordan algebra $A \ltimes V$ on `HomAlgebra R (A × M)`
  (`main.tex`, lines 222–247).
- `dualAction`, `dualTwistHomModule`, `IsHomJJRepr.dual`,
  `IsHomJacobiJordan.isHomJJRepr_coadjoint`,
  `IsHomJacobiJordan.coadjointSemidirect_isHomJacobiJordan`, `jjFour_rep_witness`:
  dual representations on `Module.Dual R M`, coadjoint representations, coadjoint semidirect
  products, and witnesses on `jjFourHomAlg` (`main.tex`, lines 248–308).

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 164–308):
  - Lines 165–179 (``, ``): definition, $\alpha = \mathrm{id}$,
    $\phi = \mathrm{id}$ reduction, and classical example.
  - Lines 181–207 (``): pullback along morphisms, regular and Hom-ideal actions.
  - Lines 209–220 (``): twisting by $\beta^n$ and $\alpha^n$, and $L^n$ corollary.
  - Lines 222–247 (``, ``, ``): semidirect product.
  - Lines 248–308 (``, ``): dual, coadjoint, and coadjoint
    semidirect product.

## Formalization Notes

- In Theorem `` (`main.tex`, lines 260–266), regularity (invertibility) of
  $\alpha$ is unnecessary: multiplicativity of `H : HomAlgebra R A` together with
  invertibility of the representation twist `φ : M ≃ₗ[R] M` suffices for `IsHomJJRepr.dual`.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Representations of Hom-Jacobi–Jordan algebras -/

section Representations

section Defs

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- A representation `(V, ρ)` of a multiplicative Hom-algebra `(H, A)` consists of a Hom-module
`V : HomModule R M` and an $R$-linear map `ρ : A →ₗ[R] Module.End R M` satisfying ``
($V.\mathrm{twist} \circ \rho(x) = \rho(H.\mathrm{twist}(x)) \circ V.\mathrm{twist}$)
and ``
($\rho(x \ast y) \circ V.\mathrm{twist} = -\rho(H.\mathrm{twist}(x)) \circ \rho(y)
  - \rho(H.\mathrm{twist}(y)) \circ \rho(x)$). -/
@[expose] def IsHomJJRepr (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) : Prop :=
  (∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) ∧
    ∀ x y : A,
      ρ (H.mul x y) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x

/-- Definitional unfolding of `IsHomJJRepr`. -/
theorem isHomJJRepr_def (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) :
    IsHomJJRepr H V ρ =
      ((∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) ∧
        ∀ x y : A,
          ρ (H.mul x y) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x) :=
  rfl

/-- Characterization of `IsHomJJRepr`. -/
@[simp, grind =]
theorem isHomJJRepr_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} :
    IsHomJJRepr H V ρ ↔
      (∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) ∧
        ∀ x y : A,
          ρ (H.mul x y) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x :=
  Iff.rfl

/-- Pointwise characterization of `IsHomJJRepr`. -/
theorem isHomJJRepr_iff_pointwise {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} :
    IsHomJJRepr H V ρ ↔
      (∀ (x : A) (v : M), V.twist (ρ x v) = ρ (H.twist x) (V.twist v)) ∧
        ∀ (x y : A) (v : M),
          ρ (H.mul x y) (V.twist v) = -(ρ (H.twist x) (ρ y v)) - ρ (H.twist y) (ρ x v) := by
  rw [isHomJJRepr_iff]
  refine and_congr
    (forall_congr' fun x ↦ ⟨fun h v ↦ DFunLike.congr_fun h v, fun h ↦ LinearMap.ext h⟩)
    ⟨fun h x y v ↦ DFunLike.congr_fun (h x y) v,
      fun h x y ↦ LinearMap.ext fun v ↦ h x y v⟩

/-- Twist commutation in a Hom-Jacobi–Jordan representation (``). -/
theorem IsHomJJRepr.comp_twist {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (x : A) :
    V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist :=
  hρ.1 x

/-- Pointwise twist commutation in a Hom-Jacobi–Jordan representation. -/
theorem IsHomJJRepr.comp_twist_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (x : A) (v : M) :
    V.twist (ρ x v) = ρ (H.twist x) (V.twist v) :=
  DFunLike.congr_fun (hρ.1 x) v

/-- Action-multiplication compatibility in a Hom-Jacobi–Jordan representation (``). -/
theorem IsHomJJRepr.map_mul_comp {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (x y : A) :
    ρ (H.mul x y) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x :=
  hρ.2 x y

/-- Pointwise action-multiplication compatibility in a Hom-Jacobi–Jordan representation. -/
theorem IsHomJJRepr.map_mul_comp_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (x y : A) (v : M) :
    ρ (H.mul x y) (V.twist v) = -(ρ (H.twist x) (ρ y v)) - ρ (H.twist y) (ρ x v) :=
  DFunLike.congr_fun (hρ.2 x y) v

/-- Reduction of `IsHomJJRepr` at $\alpha = \mathrm{id}_A$ and $\phi = \mathrm{id}_V$ to an
ordinary representation `JacobiJordan.IsRep` (`main.tex`, lines 173–179). -/
theorem isHomJJRepr_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocCommRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (ρ : A₀ →ₗ[R] Module.End R M) :
    IsHomJJRepr (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ ↔
      JacobiJordan.IsRep ρ := by
  rw [isHomJJRepr_iff_pointwise, JacobiJordan.isRep_iff]
  refine ⟨fun ⟨_, hmul⟩ x y v ↦ ?_, fun hrep ↦ ⟨fun x v ↦ ?_, fun x y v ↦ ?_⟩⟩
  · simpa using hmul x y v
  · simp
  · simpa using hrep x y v

/-- Example (`main.tex`, lines 177–179): any representation `(M, ρ)` of a Jacobi–Jordan algebra
`A₀` makes `HomAlgebra.ofNonUnitalAlg R A₀` Hom-Jacobi–Jordan with representation
`(HomModule.id R M, ρ)`. -/
theorem isHomJJRepr_of_jacobiJordan {A₀ : Type*} [NonUnitalNonAssocCommRing A₀]
    [IsJacobiJordan A₀] [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    {ρ : A₀ →ₗ[R] Module.End R M} (hρ : JacobiJordan.IsRep ρ) :
    IsHomJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) ∧
      IsHomJJRepr (HomAlgebra.ofNonUnitalAlg R A₀) (HomModule.id R M) ρ :=
  ⟨isHomJacobiJordan_ofNonUnitalAlg_iff.mpr inferInstance,
    (isHomJJRepr_ofNonUnitalAlg_iff ρ).mpr hρ⟩

end Defs

section MorphismRegularAndTwist

variable {R A A₁ A₂ M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A₁]
  [AddCommGroup A₂] [AddCommGroup M] [Module R A] [Module R A₁] [Module R A₂] [Module R M]

/-- Proposition `` (`main.tex`, lines 181–198): a Hom-algebra morphism
`f : HomAlgebraHom H₁ H₂` into a Hom-Jacobi–Jordan algebra `H₂` induces a representation of
`H₁` on `H₂.toHomModule` via `x ↦ H₂.mul (f x)`. -/
theorem IsHomJJRepr.of_homAlgHom {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    (hH₂ : IsHomJacobiJordan H₂) (f : HomAlgebraHom H₁ H₂) :
    IsHomJJRepr H₁ H₂.toHomModule (H₂.mul.comp f.toLinearMap) := by
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x b ↦ ?_, fun x y b ↦ ?_⟩
  · simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap, HomAlgebraHom.coe_toHomModuleHom,
      H₂.map_mul, f.map_twist]
  · have hJ := hH₂.homJacobian_eq_zero (f x) (f y) b
    rw [homJacobian_apply] at hJ
    simp only [LinearMap.comp_apply, HomModuleHom.coe_toLinearMap,
      HomAlgebraHom.coe_toHomModuleHom, f.map_mul, f.map_twist]
    have hmul : H₂.mul (H₂.mul (f x) (f y)) (H₂.twist b) =
        -(H₂.mul (H₂.twist (f x)) (H₂.mul (f y) b)) -
          H₂.mul (H₂.twist (f y)) (H₂.mul (f x) b) := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
      calc H₂.mul (H₂.mul (f x) (f y)) (H₂.twist b) +
            H₂.mul (H₂.twist (f y)) (H₂.mul (f x) b) +
            H₂.mul (H₂.twist (f x)) (H₂.mul (f y) b)
          = H₂.mul (H₂.mul (f x) (f y)) (H₂.twist b) +
              H₂.mul (H₂.mul (f y) b) (H₂.twist (f x)) +
              H₂.mul (H₂.mul b (f x)) (H₂.twist (f y)) := by
            rw [hH₂.mul_comm (H₂.twist (f x)) (H₂.mul (f y) b),
              hH₂.mul_comm (H₂.twist (f y)) (H₂.mul (f x) b), hH₂.mul_comm (f x) b]
            abel
        _ = 0 := hJ
    exact hmul

/-- Example 1 (`main.tex`, lines 202–203): the regular representation `(H.toHomModule, H.mul)`
of a Hom-Jacobi–Jordan algebra `H`. -/
theorem IsHomJacobiJordan.isHomJJRepr_regular {H : HomAlgebra R A} (hH : IsHomJacobiJordan H) :
    IsHomJJRepr H H.toHomModule H.mul := by
  have h := IsHomJJRepr.of_homAlgHom hH (HomAlgebraHom.id H)
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x b ↦ ?_, fun x y b ↦ ?_⟩
  · simp
  · simpa using h.map_mul_comp_apply x y b

/-- Restriction of the twisting map of a Hom-module `V` to an invariant submodule `B`. -/
@[expose] def homIdealTwist (V : HomModule R A) (B : Submodule R A)
    (hBtw : ∀ ⦃b : A⦄, b ∈ B → V.twist b ∈ B) : HomModule R B where
  twist := V.twist.restrict fun _ hb ↦ hBtw hb

/-- Definitional unfolding of `homIdealTwist`. -/
theorem homIdealTwist_def (V : HomModule R A) (B : Submodule R A)
    (hBtw : ∀ ⦃b : A⦄, b ∈ B → V.twist b ∈ B) :
    (homIdealTwist V B hBtw).twist = V.twist.restrict fun _ hb ↦ hBtw hb :=
  rfl

/-- Evaluation of the twisting map on `homIdealTwist`. -/
@[simp, grind =]
theorem homIdealTwist_apply (V : HomModule R A) (B : Submodule R A)
    (hBtw : ∀ ⦃b : A⦄, b ∈ B → V.twist b ∈ B) (b : B) :
    ((homIdealTwist V B hBtw).twist b : A) = V.twist b :=
  rfl

/-- Left multiplication action of a Hom-algebra `H` restricted to a left-invariant submodule `B`. -/
@[expose] def homIdealAction (H : HomAlgebra R A) (B : Submodule R A)
    (hBmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul a b ∈ B) : A →ₗ[R] Module.End R B where
  toFun a :=
    { toFun := fun b ↦ ⟨H.mul a b.1, hBmul a b.2⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (map_add (H.mul a) b₁.1 b₂.1)
      map_smul' := fun r b ↦ Subtype.ext (map_smul (H.mul a) r b.1) }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ Subtype.ext (by simp)
  map_smul' r a := LinearMap.ext fun b ↦ Subtype.ext (by simp)

/-- Definitional unfolding of `homIdealAction`. -/
theorem homIdealAction_def (H : HomAlgebra R A) (B : Submodule R A)
    (hBmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul a b ∈ B) (a : A) :
    homIdealAction H B hBmul a =
      { toFun := fun b ↦ ⟨H.mul a b.1, hBmul a b.2⟩
        map_add' := fun b₁ b₂ ↦ Subtype.ext (map_add (H.mul a) b₁.1 b₂.1)
        map_smul' := fun r b ↦ Subtype.ext (map_smul (H.mul a) r b.1) } :=
  rfl

/-- Evaluation of `homIdealAction`. -/
@[simp, grind =]
theorem homIdealAction_apply (H : HomAlgebra R A) (B : Submodule R A)
    (hBmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul a b ∈ B) (a : A) (b : B) :
    (homIdealAction H B hBmul a b : A) = H.mul a b.1 :=
  rfl

/-- Example 2 (`main.tex`, lines 204–206): any Hom-ideal `B` of a Hom-Jacobi–Jordan algebra `H`
inherits a representation of `H`. -/
theorem IsHomJacobiJordan.isHomJJRepr_homIdeal {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    (B : Submodule R A) (hBtw : ∀ ⦃b : A⦄, b ∈ B → H.twist b ∈ B)
    (hBmul : ∀ (a : A) ⦃b : A⦄, b ∈ B → H.mul a b ∈ B) :
    IsHomJJRepr H (homIdealTwist H.toHomModule B hBtw) (homIdealAction H B hBmul) := by
  have hreg := hH.isHomJJRepr_regular
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x b ↦ Subtype.ext ?_, fun x y b ↦ Subtype.ext ?_⟩
  · simp
  · simpa using hreg.map_mul_comp_apply x y b.1

/-- Proposition `` (`main.tex`, lines 209–212): composing a representation
`(V, ρ)` of `H` with the $n$-th iterate `β^n` of a Hom-algebra self-morphism `β` yields a
representation of `H` for every $n \in \mathbb{N}$. -/
theorem IsHomJJRepr.comp_pow {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (β : HomAlgebraHom H H) (n : ℕ) :
    IsHomJJRepr H V (ρ.comp (β.toLinearMap ^ n)) := by
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x v ↦ ?_, fun x y v ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hρ.comp_twist_apply, homAlgHom_pow_map_twist]
  · simp only [LinearMap.comp_apply]
    rw [homAlgHom_pow_map_mul, hρ.map_mul_comp_apply, homAlgHom_pow_map_twist,
      homAlgHom_pow_map_twist]

/-- Twisting a representation `(V, ρ)` of `H` by the $n$-th iterate `H.twist ^ n` preserves
`IsHomJJRepr` (`main.tex`, lines 211–212). -/
theorem IsHomJJRepr.comp_twist_pow {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hρ : IsHomJJRepr H V ρ) (n : ℕ) :
    IsHomJJRepr H V (ρ.comp (H.twist ^ n)) :=
  hρ.comp_pow (twistHomAlgHom H) n

/-- Corollary (`main.tex`, lines 213–220): for every $n \in \mathbb{N}$,
$L^n(x)(y) = \alpha^n(x) \ast y$ defines a representation of a Hom-Jacobi–Jordan algebra `H`. -/
theorem IsHomJacobiJordan.isHomJJRepr_regular_pow {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    (n : ℕ) : IsHomJJRepr H H.toHomModule (H.mul.comp (H.twist ^ n)) :=
  hH.isHomJJRepr_regular.comp_twist_pow n

end MorphismRegularAndTwist

end Representations

/-! ### 2. Semidirect product on `HomAlgebra R (A × M)` -/

section SemidirectProduct

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Semidirect product bilinear multiplication `(x, u) ⋄ (y, v) = (x * y, ρ x v + ρ y u)`
on `A × M` (``, lines 227–230). -/
@[expose] def semidirectMul (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) :
    (A × M) →ₗ[R] (A × M) →ₗ[R] (A × M) where
  toFun p :=
    { toFun := fun q ↦ (H.mul p.1 q.1, ρ p.1 q.2 + ρ q.1 p.2)
      map_add' := fun q₁ q₂ ↦ Prod.ext (map_add (H.mul p.1) q₁.1 q₂.1) (by simp; abel)
      map_smul' := fun r q ↦ Prod.ext (map_smul (H.mul p.1) r q.1) (by simp [smul_add]) }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦
    Prod.ext (by simp) (by simp; abel)
  map_smul' r p := LinearMap.ext fun q ↦
    Prod.ext (by simp) (by simp [smul_add])

/-- Definitional unfolding of `semidirectMul`. -/
theorem semidirectMul_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (p q : A × M) :
    semidirectMul H ρ p q = (H.mul p.1 q.1, ρ p.1 q.2 + ρ q.1 p.2) :=
  rfl

/-- Evaluation of `semidirectMul`. -/
@[simp, grind =]
theorem semidirectMul_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (p q : A × M) :
    semidirectMul H ρ p q = (H.mul p.1 q.1, ρ p.1 q.2 + ρ q.1 p.2) :=
  rfl

/-- Multiplicativity of the direct-sum twist `H.toHomModule.prod V` with respect to
`semidirectMul H ρ` holds if and only if `∀ x, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist`. -/
theorem semidirectMul_multiplicative_iff (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) :
    (∀ p q : A × M,
      (H.toHomModule.prod V).twist (semidirectMul H ρ p q) =
        semidirectMul H ρ ((H.toHomModule.prod V).twist p) ((H.toHomModule.prod V).twist q)) ↔
      ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist := by
  refine ⟨fun hm x ↦ LinearMap.ext fun v ↦ ?_, fun hcomp p q ↦ ?_⟩
  · have h := congrArg Prod.snd (hm (x, 0) (0, v))
    simpa using h
  · simp only [HomModule.prod_twist_apply, semidirectMul_apply, map_add, H.map_mul]
    have h1 := DFunLike.congr_fun (hcomp p.1) q.2
    have h2 := DFunLike.congr_fun (hcomp q.1) p.2
    simp only [LinearMap.comp_apply] at h1 h2
    exact Prod.ext rfl (congrArg₂ (· + ·) h1 h2)

/-- Semidirect product multiplicative Hom-algebra $A \ltimes V$ as a `HomAlgebra R (A × M)`
(`main.tex`, ``, lines 222–231). -/
@[expose] def semidirectHomAlg (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) :
    HomAlgebra R (A × M) where
  twist := (H.toHomModule.prod V).twist
  mul := semidirectMul H ρ
  map_mul' := (semidirectMul_multiplicative_iff H V ρ).mpr hcomp

/-- The underlying Hom-module of `semidirectHomAlg` is `H.toHomModule.prod V`. -/
@[simp, grind =]
theorem semidirectHomAlg_toHomModule (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) :
    (semidirectHomAlg H V ρ hcomp).toHomModule = H.toHomModule.prod V :=
  rfl

/-- Evaluation of the twist map of `semidirectHomAlg`. -/
@[simp, grind =]
theorem semidirectHomAlg_twist (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (p : A × M) :
    (semidirectHomAlg H V ρ hcomp).twist p = (H.twist p.1, V.twist p.2) :=
  rfl

/-- Evaluation of the multiplication of `semidirectHomAlg`. -/
@[simp, grind =]
theorem semidirectHomAlg_mul_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (p q : A × M) :
    (semidirectHomAlg H V ρ hcomp).mul p q = (H.mul p.1 q.1, ρ p.1 q.2 + ρ q.1 p.2) :=
  rfl

private lemma semidirect_homJacobian_iff (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (hH : IsHomJacobiJordan H) :
    (∀ a b c : A × M, homJacobian (semidirectHomAlg H V ρ hcomp) a b c = 0) ↔
      ∀ x y : A, ρ (H.mul x y) ∘ₗ V.twist = -(ρ (H.twist x) ∘ₗ ρ y) - ρ (H.twist y) ∘ₗ ρ x := by
  refine ⟨fun hjac x y ↦ LinearMap.ext fun w ↦ ?_, fun h2 a b c ↦ ?_⟩
  · have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, w))
    simp only [homJacobian_apply, semidirectHomAlg_mul_apply, semidirectHomAlg_twist,
      map_zero, LinearMap.zero_apply, zero_add, add_zero, Prod.snd_add, Prod.snd_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]
    abel
  · have hJ := hH.homJacobian_eq_zero a.1 b.1 c.1
    rw [homJacobian_apply] at hJ
    have hw := DFunLike.congr_fun (h2 a.1 b.1) c.2
    have hu := DFunLike.congr_fun (h2 b.1 c.1) a.2
    have hv := DFunLike.congr_fun (h2 c.1 a.1) b.2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply] at hw hu hv
    simp only [homJacobian_apply, semidirectHomAlg_mul_apply, semidirectHomAlg_twist, map_add]
    refine Prod.ext hJ ?_
    simp only [Prod.snd_add, hw, hu, hv, Prod.snd_zero]
    abel

/-- Proposition `` (forward direction): if `H` is Hom-Jacobi–Jordan and
`hρ : IsHomJJRepr H V ρ`, then `semidirectHomAlg H V ρ hρ.1` is a Hom-Jacobi–Jordan algebra. -/
theorem IsHomJJRepr.semidirect_isHomJacobiJordan {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H) (hρ : IsHomJJRepr H V ρ) :
    IsHomJacobiJordan (semidirectHomAlg H V ρ hρ.1) :=
  isHomJacobiJordan_iff.mpr
    ⟨fun a b ↦ Prod.ext (hH.mul_comm a.1 b.1) (add_comm _ _),
      (semidirect_homJacobian_iff H V ρ hρ.1 hH).mpr hρ.2⟩

/-- Proposition `` (`main.tex`, lines 222–247): `(V, ρ)` is a representation of a
Hom-Jacobi–Jordan algebra `H` if and only if `(A × M, semidirectMul H ρ, H.toHomModule.prod V)`
forms a multiplicative Hom-Jacobi–Jordan algebra `S : HomAlgebra R (A × M)`. -/
theorem isHomJJRepr_iff_semidirect {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H) :
    IsHomJJRepr H V ρ ↔
      ∃ S : HomAlgebra R (A × M),
        S.toHomModule = H.toHomModule.prod V ∧ S.mul = semidirectMul H ρ ∧
          IsHomJacobiJordan S := by
  refine ⟨fun hρ ↦ ⟨semidirectHomAlg H V ρ hρ.1, rfl, rfl,
      hρ.semidirect_isHomJacobiJordan hH⟩, ?_⟩
  rintro ⟨S, htw, hmul, hS⟩
  have hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist := by
    refine (semidirectMul_multiplicative_iff H V ρ).mp fun p q ↦ ?_
    have hm := S.map_mul p q
    have htwp (z : A × M) : S.twist z = (H.toHomModule.prod V).twist z := by rw [htw]
    rw [htwp, htwp, htwp, hmul] at hm
    exact hm
  have heq : S = semidirectHomAlg H V ρ hcomp :=
    HomAlgebra.ext (congrArg HomModule.twist htw) hmul
  subst heq
  exact ⟨hcomp, (semidirect_homJacobian_iff H V ρ hcomp hH).mp hS.2⟩

/-- Equivalence form of `` when twist commutation `hcomp` is given. -/
theorem semidirect_isHomJacobiJordan_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) :
    IsHomJJRepr H V ρ ↔ IsHomJacobiJordan (semidirectHomAlg H V ρ hcomp) :=
  ⟨fun hρ ↦ isHomJJRepr_iff_semidirect (H := H) (V := V) (ρ := ρ) hH |>.mp hρ |>.rec
      fun S ⟨htw, hmul, hS⟩ ↦ by
        have heq : S = semidirectHomAlg H V ρ hcomp :=
          HomAlgebra.ext (congrArg HomModule.twist htw) hmul
        exact heq ▸ hS,
    fun hS ↦ (isHomJJRepr_iff_semidirect hH).mpr ⟨semidirectHomAlg H V ρ hcomp, rfl, rfl, hS⟩⟩

end SemidirectProduct

/-! ### 3. Dual and coadjoint representations -/

section DualAndCoadjoint

section Dual

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- The dual representation action
$\rho^*(x)(\xi) = \rho(\alpha(x))^*(((\phi^{-1})^2)^*(\xi))$ on `Module.Dual R M`
(``, lines 253–258). -/
@[expose] def dualAction (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) : A →ₗ[R] Module.End R (Module.Dual R M) where
  toFun x := (ρ (H.twist x)).dualMap ∘ₗ (φInv ^ 2).dualMap
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.dualMap_apply]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.dualMap_apply]

/-- Definitional unfolding of `dualAction`. -/
theorem dualAction_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) (x : A) :
    dualAction H ρ φInv x = (ρ (H.twist x)).dualMap ∘ₗ (φInv ^ 2).dualMap :=
  rfl

/-- Evaluation of `dualAction`. -/
theorem dualAction_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) (x : A) :
    dualAction H ρ φInv x = (ρ (H.twist x)).dualMap ∘ₗ (φInv ^ 2).dualMap :=
  rfl

/-- Pointwise pairing evaluation of `dualAction`. -/
@[simp, grind =]
theorem dualAction_apply_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (φInv : Module.End R M) (x : A) (ξ : Module.Dual R M) (u : M) :
    dualAction H ρ φInv x ξ u = ξ (φInv (φInv (ρ (H.twist x) u))) := by
  simp [dualAction_apply, LinearMap.dualMap_apply, sq]

/-- The dual Hom-module on `Module.Dual R M` twisted by `φInv.dualMap`. -/
@[expose] def dualTwistHomModule (φInv : Module.End R M) : HomModule R (Module.Dual R M) where
  twist := φInv.dualMap

/-- Definitional unfolding of `dualTwistHomModule`. -/
theorem dualTwistHomModule_def (φInv : Module.End R M) :
    (dualTwistHomModule φInv).twist = φInv.dualMap :=
  rfl

/-- Evaluation of the twist map of `dualTwistHomModule`. -/
@[simp, grind =]
theorem dualTwistHomModule_twist (φInv : Module.End R M) (ξ : Module.Dual R M) :
    (dualTwistHomModule φInv).twist ξ = φInv.dualMap ξ :=
  rfl

/-- Theorem `` (`main.tex`, lines 260–289): if `(V, ρ)` is a representation of a
multiplicative Hom-algebra `H` whose twist map is given by a linear equivalence `φ : M ≃ₗ[R] M`,
then `dualAction H ρ φ.symm.toLinearMap` is a representation of `H` on
`dualTwistHomModule φ.symm.toLinearMap`. (Regularity of `H.twist` is not required.) -/
theorem IsHomJJRepr.dual {H : HomAlgebra R A} {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M}
    {φ : M ≃ₗ[R] M} (hV : V.twist = φ.toLinearMap) (hρ : IsHomJJRepr H V ρ) :
    IsHomJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction H ρ φ.symm.toLinearMap) := by
  have hcomm_inv : ∀ (z : A) (w : M), ρ z (φ.symm w) = φ.symm (ρ (H.twist z) w) := fun z w ↦ by
    have h1 := hρ.comp_twist_apply z (φ.symm w)
    rw [hV] at h1
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm h1)
  refine isHomJJRepr_iff_pointwise.mpr
    ⟨fun x ξ ↦ LinearMap.ext fun u ↦ ?_, fun x y ξ ↦ LinearMap.ext fun u ↦ ?_⟩
  · simp only [dualTwistHomModule_twist, LinearMap.dualMap_apply, dualAction_apply_apply,
      LinearEquiv.coe_coe, hcomm_inv (H.twist x) u]
  · simp only [dualTwistHomModule_twist, LinearMap.dualMap_apply, dualAction_apply_apply,
      LinearEquiv.coe_coe, LinearMap.sub_apply, LinearMap.neg_apply]
    have hxy := hρ.map_mul_comp_apply (H.twist x) (H.twist y) (φ.symm u)
    rw [hV] at hxy
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hxy
    rw [H.map_mul, hxy, map_sub, map_neg, map_sub, map_neg, map_sub, map_neg, map_sub, map_neg,
      hcomm_inv (H.twist y) u, hcomm_inv (H.twist (H.twist x)) (ρ (H.twist (H.twist y)) u),
      hcomm_inv (H.twist x) u, hcomm_inv (H.twist (H.twist y)) (ρ (H.twist (H.twist x)) u),
      hcomm_inv (H.twist y) (φ.symm (ρ (H.twist (H.twist x)) u)),
      hcomm_inv (H.twist (H.twist y)) (ρ (H.twist (H.twist x)) u),
      hcomm_inv (H.twist x) (φ.symm (ρ (H.twist (H.twist y)) u)),
      hcomm_inv (H.twist (H.twist x)) (ρ (H.twist (H.twist y)) u)]
    abel

end Dual

section Coadjoint

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Corollary (`main.tex`, lines 290–297): the coadjoint representation of a regular
Hom-Jacobi–Jordan algebra `H` (with `H.twist = e.toLinearMap`) on `Module.Dual R A`. -/
theorem IsHomJacobiJordan.isHomJJRepr_coadjoint {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    {e : A ≃ₗ[R] A} (he : H.twist = e.toLinearMap) :
    IsHomJJRepr H (dualTwistHomModule e.symm.toLinearMap)
      (dualAction H H.mul e.symm.toLinearMap) :=
  hH.isHomJJRepr_regular.dual he

/-- Corollary (`main.tex`, lines 299–308): the coadjoint semidirect product Hom-Jacobi–Jordan
algebra on `HomAlgebra R (A × Module.Dual R A)` for a regular Hom-Jacobi–Jordan algebra `H`. -/
theorem IsHomJacobiJordan.coadjointSemidirect_isHomJacobiJordan {H : HomAlgebra R A}
    (hH : IsHomJacobiJordan H) {e : A ≃ₗ[R] A} (he : H.twist = e.toLinearMap) :
    IsHomJacobiJordan (semidirectHomAlg H (dualTwistHomModule e.symm.toLinearMap)
      (dualAction H H.mul e.symm.toLinearMap) (hH.isHomJJRepr_coadjoint he).1) :=
  (hH.isHomJJRepr_coadjoint he).semidirect_isHomJacobiJordan hH

end Coadjoint

end DualAndCoadjoint

/-! ### 4. Concrete non-vacuity witness on `jjFourHomAlg` -/

section Witness

/-- The involution twist of `jjFourHomAlg` viewed as a `ℚ`-linear equivalence
`JJFourAlg ≃ₗ[ℚ] JJFourAlg`. -/
@[expose] def jjFourTwistEquiv : JJFourAlg ≃ₗ[ℚ] JJFourAlg :=
  jjFourTwist.toLinearEquiv

/-- `jjFourTwistEquiv.toLinearMap` equals `jjFourHomAlg.twist`. -/
@[simp, grind =]
theorem jjFourTwistEquiv_toLinearMap : jjFourTwistEquiv.toLinearMap = jjFourHomAlg.twist :=
  rfl

/-- Concrete non-vacuity witness on `jjFourHomAlg` exercising regular, semidirect, coadjoint,
and coadjoint semidirect Hom-Jacobi–Jordan constructions. -/
theorem jjFour_rep_witness :
    let H := jjFourHomAlg
    let adStar := dualAction H H.mul jjFourTwistEquiv.symm.toLinearMap
    let hreg := jjFour_homJJ_witness.2.2.2.2.1.isHomJJRepr_regular
    let hcoadj := jjFour_homJJ_witness.2.2.2.2.1.isHomJJRepr_coadjoint
      (e := jjFourTwistEquiv) rfl
    let S := semidirectHomAlg H H.toHomModule H.mul hreg.1
    let SStar := semidirectHomAlg H (dualTwistHomModule jjFourTwistEquiv.symm.toLinearMap)
      adStar hcoadj.1
    Nontrivial (JJFourAlg × JJFourAlg) ∧
      IsHomJJRepr H H.toHomModule H.mul ∧
      IsHomJacobiJordan S ∧
      S.twist ≠ LinearMap.id ∧
      (∃ a b : JJFourAlg × JJFourAlg, (S.mul a b).1 ≠ 0 ∧ (S.mul a b).2 ≠ 0) ∧
      IsHomJJRepr H (dualTwistHomModule jjFourTwistEquiv.symm.toLinearMap) adStar ∧
      adStar ≠ 0 ∧
      IsHomJacobiJordan SStar ∧
      ∃ p q : JJFourAlg × Module.Dual ℚ JJFourAlg, (SStar.mul p q).2 ≠ 0 := by
  have hH : IsHomJacobiJordan jjFourHomAlg := jjFour_homJJ_witness.2.2.2.2.1
  have hreg := hH.isHomJJRepr_regular
  have hcoadj := hH.isHomJJRepr_coadjoint (e := jjFourTwistEquiv) rfl
  let S := semidirectHomAlg jjFourHomAlg jjFourHomAlg.toHomModule jjFourHomAlg.mul hreg.1
  let adStar := dualAction jjFourHomAlg jjFourHomAlg.mul jjFourTwistEquiv.symm.toLinearMap
  let SStar := semidirectHomAlg jjFourHomAlg
    (dualTwistHomModule jjFourTwistEquiv.symm.toLinearMap) adStar hcoadj.1
  let e₀ : JJFourAlg := JJFourAlg.ofProd (1, 0, 0, 0)
  let ξ₁ : Module.Dual ℚ JJFourAlg :=
    { toFun := fun x ↦ (JJFourAlg.ofProd.symm x).2.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoadj_ne : adStar e₀ ξ₁ ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 e₀
    simp only [adStar, dualAction_apply_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply] at hval
    have hmul : jjFourHomAlg.mul (jjFourHomAlg.twist e₀) e₀ =
        JJFourAlg.ofProd (0, -1, 0, 1) := by
      apply JJFourAlg.ofProd.symm.injective
      ext <;> simp [e₀]
    have hinv : jjFourTwistEquiv.symm (jjFourTwistEquiv.symm
          (jjFourHomAlg.mul (jjFourHomAlg.twist e₀) e₀)) =
        JJFourAlg.ofProd (0, -1, 0, 1) := by
      rw [hmul]
      have hact (w : JJFourAlg) : jjFourTwistEquiv w = jjFourTwist w := rfl
      have hsymm : jjFourTwistEquiv.symm (JJFourAlg.ofProd (0, -1, 0, 1)) =
          JJFourAlg.ofProd (0, -1, 0, 1) :=
        jjFourTwistEquiv.injective (by
          apply JJFourAlg.ofProd.symm.injective
          rw [jjFourTwistEquiv.apply_symm_apply, hact]
          ext <;> simp
          norm_num)
      rw [hsymm, hsymm]
    rw [hinv] at hval
    change (-1 : ℚ) = 0 at hval
    norm_num at hval
  refine ⟨inferInstance, hreg, hreg.semidirect_isHomJacobiJordan hH, fun h ↦ ?_,
    ⟨(e₀, e₀), (e₀, e₀), ?_, ?_⟩, hcoadj, fun h ↦ ?_,
    hH.coadjointSemidirect_isHomJacobiJordan (e := jjFourTwistEquiv) rfl,
    ⟨(e₀, 0), (0, ξ₁), ?_⟩⟩
  · have h0 := congrArg (fun p ↦ (JJFourAlg.ofProd.symm p.1).1)
      (DFunLike.congr_fun h (e₀, 0))
    simp [e₀] at h0
    norm_num at h0
  · intro h0
    have h1 := congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1) h0
    simp [e₀] at h1
  · intro h0
    have h1 := congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1) h0
    simp [e₀] at h1
  · apply hcoadj_ne
    simp [adStar, h]
  · intro h0
    apply hcoadj_ne
    simpa [SStar, adStar] using h0

end Witness

end Papers.arxiv_2105_14650
