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

public import Papers.arxiv_2105_14650.RepHomJacobiJordan
public import PaperLib.Algebra.NonAssociative.NijenhuisOperator

/-!
# Matched Pairs, $\mathcal{O}$-Operators, and Hom-Nijenhuis Operators (`arXiv:2105.14650`)

Section 3.2 (part 2) of Sylvain Attan (*"Representations and $\mathcal{O}$-operators of
Hom-(pre)-Jacobi-Jordan algebras"*, `arXiv:2105.14650v1`, `main.tex` lines 309–440): matched pairs
and bicrossed products on `HomAlgebra R (A₁ × A₂)`, $\mathcal{O}$-operators, Rota–Baxter and
direct-sum analysis, graph subalgebras, Hom-Nijenhuis operators and deformations (bridged to
`LinearMap.IsNijenhuisOp`), block lifts, and `jjFourHomAlg` witnesses under standard Lean axioms.

## Main declarations

- Matched pairs & bicrossed products (309–374): `IsHomJJMatchedPair`, `bicrossedMul`,
  `bicrossedHomAlg`, `isHomJJMatchedPair_iff_bicrossed`, `bicrossed_isHomJacobiJordan_iff`,
  `isHomJJMatchedPair_self_regular_zero`, `jjFour_matchedPair_witness`.
- $\mathcal{O}$-operators, direct sum, graph & RB lift (375–410): `IsHomJJOOperator`,
  `isHomRotaBaxterOp_zero_iff_isHomJJOOperator_regular`, `jjDirectSumAction`, `jjDirectSumFst`,
  `isHomJJRepr_directSum`, `isHomJJOOperator_directSumFst_iff`,
  `isHomJJOOperator_comp_directSumFst`, `jjFour_directSumFst_not_oOperator`,
  `jjOOperatorGraphSubmodule`, `isHomJJOOperator_iff_graph_closed`, `jjOOperatorGraphHomAlg`,
  `jjOOperatorGraphInclusion`, `jjOOperatorGraphHomAlg_isHomJacobiJordan`, `jjLiftHat`,
  `isHomJJOOperator_iff_jjLiftHat_isHomRotaBaxterOp`.
- Hom-Nijenhuis & block lifts (412–440): `IsHomNijenhuisOp`,
  `isHomNijenhuisOp_ofNonUnitalAlg_iff`, `nijenhuisDeformMul`, `nijenhuisDeformHomAlg`,
  `nijenhuisHomAlgHom`, `IsHomJacobiJordan.nijenhuisDeform`, `jjNijenhuisBlock`,
  `isHomJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp`, `IsHomJJRepr.semidirect_isHomJordan`,
  `jjFourOOperator`, `jjFour_oOperator_witness`.

## Source correspondence & errata (`main.tex`, lines 309–440)

- Line 325 (``): `(x + b) \diamond (y + b)` for `(x + a) \diamond (y + b)`.
- Lines 384–392: `T(a + v) = a` is an $\mathcal{O}$-operator iff $a_1 \ast a_2 = 0$
  (`isHomJJOOperator_directSumFst_iff`, `jjFour_directSumFst_not_oOperator`), while
  `P ∘ₗ jjDirectSumFst` succeeds (`isHomJJOOperator_comp_directSumFst`).
- Line 417: `N(x \cdot y)` for `N(x \ast y)`; line 420: `\ast_N : A \oplus A \to A`.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Matched pairs and bicrossed products of Hom-Jacobi–Jordan algebras -/

section MatchedPairsAndBicrossed

variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [AddCommGroup A₂]
  [Module R A₁] [Module R A₂]

/-- A matched pair `(H₁, H₂, ρ₁, ρ₂)` consists of Hom-Jacobi–Jordan algebras `H₁`, `H₂`,
representations `ρ₁`, `ρ₂` on each other, and ``, ``. -/
@[expose] def IsHomJJMatchedPair (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) : Prop :=
  IsHomJacobiJordan H₁ ∧ IsHomJacobiJordan H₂ ∧
    IsHomJJRepr H₁ H₂.toHomModule ρ₁ ∧ IsHomJJRepr H₂ H₁.toHomModule ρ₂ ∧
    (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) + H₂.mul (ρ₁ x a) (H₂.twist b) +
      H₂.mul (ρ₁ x b) (H₂.twist a) + ρ₁ (ρ₂ a x) (H₂.twist b) +
      ρ₁ (ρ₂ b x) (H₂.twist a) = 0) ∧
    ∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) + H₁.mul (ρ₂ a x) (H₁.twist y) +
      H₁.mul (ρ₂ a y) (H₁.twist x) + ρ₂ (ρ₁ x a) (H₁.twist y) +
      ρ₂ (ρ₁ y a) (H₁.twist x) = 0

/-- Definitional unfolding of `IsHomJJMatchedPair`. -/
theorem isHomJJMatchedPair_def (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsHomJJMatchedPair H₁ H₂ ρ₁ ρ₂ = (IsHomJacobiJordan H₁ ∧ IsHomJacobiJordan H₂ ∧
      IsHomJJRepr H₁ H₂.toHomModule ρ₁ ∧ IsHomJJRepr H₂ H₁.toHomModule ρ₂ ∧
      (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) + H₂.mul (ρ₁ x a) (H₂.twist b) +
        H₂.mul (ρ₁ x b) (H₂.twist a) + ρ₁ (ρ₂ a x) (H₂.twist b) +
        ρ₁ (ρ₂ b x) (H₂.twist a) = 0) ∧
      ∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) + H₁.mul (ρ₂ a x) (H₁.twist y) +
        H₁.mul (ρ₂ a y) (H₁.twist x) + ρ₂ (ρ₁ x a) (H₁.twist y) +
        ρ₂ (ρ₁ y a) (H₁.twist x) = 0) := rfl

/-- Characterization of `IsHomJJMatchedPair`. -/
@[simp, grind =]
theorem isHomJJMatchedPair_iff {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ : A₂ →ₗ[R] Module.End R A₁} :
    IsHomJJMatchedPair H₁ H₂ ρ₁ ρ₂ ↔ IsHomJacobiJordan H₁ ∧ IsHomJacobiJordan H₂ ∧
      IsHomJJRepr H₁ H₂.toHomModule ρ₁ ∧ IsHomJJRepr H₂ H₁.toHomModule ρ₂ ∧
      (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) + H₂.mul (ρ₁ x a) (H₂.twist b) +
        H₂.mul (ρ₁ x b) (H₂.twist a) + ρ₁ (ρ₂ a x) (H₂.twist b) +
        ρ₁ (ρ₂ b x) (H₂.twist a) = 0) ∧
      ∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) + H₁.mul (ρ₂ a x) (H₁.twist y) +
        H₁.mul (ρ₂ a y) (H₁.twist x) + ρ₂ (ρ₁ x a) (H₁.twist y) +
        ρ₂ (ρ₁ y a) (H₁.twist x) = 0 := Iff.rfl

/-- Bicrossed product $R$-bilinear multiplication on `A₁ × A₂` (``). -/
@[expose] def bicrossedMul (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) where
  toFun p :=
    { toFun := fun q ↦
        (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + ρ₂ q.2 p.1, H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + ρ₁ q.1 p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp; abel) (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp; abel) (by simp; abel)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add])

/-- Definitional unfolding of `bicrossedMul`. -/
theorem bicrossedMul_def (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) (p q : A₁ × A₂) :
    bicrossedMul H₁ H₂ ρ₁ ρ₂ p q = (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + ρ₂ q.2 p.1,
      H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + ρ₁ q.1 p.2) := rfl

/-- Evaluation of `bicrossedMul`. -/
@[simp, grind =]
theorem bicrossedMul_apply (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) (p q : A₁ × A₂) :
    bicrossedMul H₁ H₂ ρ₁ ρ₂ p q = (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + ρ₂ q.2 p.1,
      H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + ρ₁ q.1 p.2) := rfl

/-- Multiplicativity of `H₁.toHomModule.prod H₂.toHomModule` with respect to `bicrossedMul`
holds iff both actions commute with the twist maps. -/
theorem bicrossedMul_multiplicative_iff (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) :
    (∀ p q : A₁ × A₂,
      (H₁.toHomModule.prod H₂.toHomModule).twist (bicrossedMul H₁ H₂ ρ₁ ρ₂ p q) =
        bicrossedMul H₁ H₂ ρ₁ ρ₂ ((H₁.toHomModule.prod H₂.toHomModule).twist p)
          ((H₁.toHomModule.prod H₂.toHomModule).twist q)) ↔
      (∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
        ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist := by
  refine ⟨fun hm ↦ ⟨fun x ↦ LinearMap.ext fun a ↦ by
        simpa using congrArg Prod.snd (hm (x, 0) (0, a)),
      fun a ↦ LinearMap.ext fun x ↦ by simpa using congrArg Prod.fst (hm (x, 0) (0, a))⟩,
      fun ⟨h1, h2⟩ p q ↦ ?_⟩
  have h1a := DFunLike.congr_fun (h1 p.1) q.2; have h1b := DFunLike.congr_fun (h1 q.1) p.2
  have h2a := DFunLike.congr_fun (h2 p.2) q.1; have h2b := DFunLike.congr_fun (h2 q.2) p.1
  simp only [LinearMap.comp_apply] at h1a h1b h2a h2b
  simp only [HomModule.prod_twist_apply, bicrossedMul_apply, map_add, H₁.map_mul, H₂.map_mul,
    h1a, h1b, h2a, h2b]

/-- Bicrossed product multiplicative Hom-algebra on `A₁ × A₂` (``). -/
@[expose] def bicrossedHomAlg (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) :
    HomAlgebra R (A₁ × A₂) where
  twist := (H₁.toHomModule.prod H₂.toHomModule).twist
  mul := bicrossedMul H₁ H₂ ρ₁ ρ₂
  map_mul' := (bicrossedMul_multiplicative_iff H₁ H₂ ρ₁ ρ₂).mpr ⟨hcomp₁, hcomp₂⟩

/-- The underlying Hom-module of `bicrossedHomAlg` is `H₁.toHomModule.prod H₂.toHomModule`. -/
@[simp, grind =]
theorem bicrossedHomAlg_toHomModule (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) :
    (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂).toHomModule =
      H₁.toHomModule.prod H₂.toHomModule := rfl

/-- Evaluation of the twist map of `bicrossedHomAlg`. -/
@[simp, grind =]
theorem bicrossedHomAlg_twist (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) (p : A₁ × A₂) :
    (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂).twist p = (H₁.twist p.1, H₂.twist p.2) := rfl

/-- Evaluation of the multiplication of `bicrossedHomAlg`. -/
@[simp, grind =]
theorem bicrossedHomAlg_mul_apply (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) (p q : A₁ × A₂) :
    (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂).mul p q =
      (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + ρ₂ q.2 p.1,
        H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + ρ₁ q.1 p.2) := rfl

private lemma bicrossed_jacobi_coord {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R B₁] [Module R B₂] (H₁ : HomAlgebra R B₁) (H₂ : HomAlgebra R B₂)
    (ρ₁ : B₁ →ₗ[R] Module.End R B₂) (ρ₂ : B₂ →ₗ[R] Module.End R B₁)
    (hj : ∀ x y z : B₁, homJacobian H₁ x y z = 0)
    (hr : ∀ a b : B₂,
      ρ₂ (H₂.mul a b) ∘ₗ H₁.twist = -(ρ₂ (H₂.twist a) ∘ₗ ρ₂ b) - ρ₂ (H₂.twist b) ∘ₗ ρ₂ a)
    (hc : ∀ (a : B₂) (x y : B₁), ρ₂ (H₂.twist a) (H₁.mul x y) + H₁.mul (ρ₂ a x) (H₁.twist y) +
      H₁.mul (ρ₂ a y) (H₁.twist x) + ρ₂ (ρ₁ x a) (H₁.twist y) +
      ρ₂ (ρ₁ y a) (H₁.twist x) = 0) (x y z : B₁) (a b c : B₂) :
    (H₁.mul (H₁.mul x y + ρ₂ a y + ρ₂ b x) (H₁.twist z) +
        ρ₂ (H₂.mul a b + ρ₁ x b + ρ₁ y a) (H₁.twist z) +
        ρ₂ (H₂.twist c) (H₁.mul x y + ρ₂ a y + ρ₂ b x)) +
      (H₁.mul (H₁.mul y z + ρ₂ b z + ρ₂ c y) (H₁.twist x) +
        ρ₂ (H₂.mul b c + ρ₁ y c + ρ₁ z b) (H₁.twist x) +
        ρ₂ (H₂.twist a) (H₁.mul y z + ρ₂ b z + ρ₂ c y)) +
      (H₁.mul (H₁.mul z x + ρ₂ c x + ρ₂ a z) (H₁.twist y) +
        ρ₂ (H₂.mul c a + ρ₁ z a + ρ₁ x c) (H₁.twist y) +
        ρ₂ (H₂.twist b) (H₁.mul z x + ρ₂ c x + ρ₂ a z)) = 0 := by
  have hz := congrArg₂ (· + ·) (hj x y z) (congrArg₂ (· + ·) (hc c x y)
    (congrArg₂ (· + ·) (hc a y z) (hc b z x)))
  rw [add_zero, add_zero, add_zero, homJacobian_apply] at hz
  have hr_eq (u v : B₂) (w : B₁) := DFunLike.congr_fun (hr u v) w
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply] at hr_eq
  rw [← hz]; simp only [map_add, LinearMap.add_apply, hr_eq]; abel

private lemma bicrossed_homJacobian_iff (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) :
    (∀ p q r : A₁ × A₂, homJacobian (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂) p q r = 0) ↔
      (∀ x y z : A₁, homJacobian H₁ x y z = 0) ∧ (∀ a b c : A₂, homJacobian H₂ a b c = 0) ∧
        (∀ x y : A₁, ρ₁ (H₁.mul x y) ∘ₗ H₂.twist =
          -(ρ₁ (H₁.twist x) ∘ₗ ρ₁ y) - ρ₁ (H₁.twist y) ∘ₗ ρ₁ x) ∧
        (∀ a b : A₂, ρ₂ (H₂.mul a b) ∘ₗ H₁.twist =
          -(ρ₂ (H₂.twist a) ∘ₗ ρ₂ b) - ρ₂ (H₂.twist b) ∘ₗ ρ₂ a) ∧
        (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) + H₂.mul (ρ₁ x a) (H₂.twist b) +
          H₂.mul (ρ₁ x b) (H₂.twist a) + ρ₁ (ρ₂ a x) (H₂.twist b) +
          ρ₁ (ρ₂ b x) (H₂.twist a) = 0) ∧
        ∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) + H₁.mul (ρ₂ a x) (H₁.twist y) +
          H₁.mul (ρ₂ a y) (H₁.twist x) + ρ₂ (ρ₁ x a) (H₁.twist y) +
          ρ₂ (ρ₁ y a) (H₁.twist x) = 0 := by
  refine ⟨fun hjac ↦ ⟨fun x y z ↦ by simpa using congrArg Prod.fst (hjac (x, 0) (y, 0) (z, 0)),
      fun a b c ↦ by simpa using congrArg Prod.snd (hjac (0, a) (0, b) (0, c)),
      fun x y ↦ LinearMap.ext fun b ↦ ?_, fun a b ↦ LinearMap.ext fun x ↦ ?_,
      fun x a b ↦ ?_, fun a x y ↦ ?_⟩, ?_⟩
  · have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, b)); simp only [homJacobian_apply,
      bicrossedHomAlg_mul_apply, bicrossedHomAlg_twist, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.fst (hjac (0, a) (0, b) (x, 0)); simp only [homJacobian_apply,
      bicrossedHomAlg_mul_apply, bicrossedHomAlg_twist, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.fst_add, Prod.fst_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.snd (hjac (x, 0) (0, a) (0, b)); simp only [homJacobian_apply,
      bicrossedHomAlg_mul_apply, bicrossedHomAlg_twist, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_zero] at h; rw [← h]; abel
  · have h := congrArg Prod.fst (hjac (0, a) (x, 0) (y, 0)); simp only [homJacobian_apply,
      bicrossedHomAlg_mul_apply, bicrossedHomAlg_twist, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.fst_add, Prod.fst_zero] at h; rw [← h]; abel
  · rintro ⟨hj₁, hj₂, hr₁, hr₂, hc₁, hc₂⟩ p q r
    simp only [homJacobian_apply, bicrossedHomAlg_mul_apply, bicrossedHomAlg_twist]
    exact Prod.ext (by simpa only [Prod.fst_add, Prod.fst_zero] using
        bicrossed_jacobi_coord H₁ H₂ ρ₁ ρ₂ hj₁ hr₂ hc₂ p.1 q.1 r.1 p.2 q.2 r.2)
      (by simpa only [Prod.snd_add, Prod.snd_zero] using
        bicrossed_jacobi_coord H₂ H₁ ρ₂ ρ₁ hj₂ hr₁ hc₁ p.2 q.2 r.2 p.1 q.1 r.1)

/-- Forward direction of ``: the bicrossed product of a matched pair is
Hom-Jacobi–Jordan. -/
theorem IsHomJJMatchedPair.bicrossed_isHomJacobiJordan {H₁ : HomAlgebra R A₁}
    {H₂ : HomAlgebra R A₂} {ρ₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomJJMatchedPair H₁ H₂ ρ₁ ρ₂) :
    IsHomJacobiJordan (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hmp.2.2.1.1 hmp.2.2.2.1.1) := by
  refine isHomJacobiJordan_iff.mpr ⟨fun p q ↦ Prod.ext
      (by simp only [bicrossedHomAlg_mul_apply, hmp.1.mul_comm p.1 q.1]; abel)
      (by simp only [bicrossedHomAlg_mul_apply, hmp.2.1.mul_comm p.2 q.2]; abel),
    (bicrossed_homJacobian_iff H₁ H₂ ρ₁ ρ₂ hmp.2.2.1.1 hmp.2.2.2.1.1).mpr
      ⟨hmp.1.homJacobian_eq_zero, hmp.2.1.homJacobian_eq_zero, hmp.2.2.1.2, hmp.2.2.2.1.2,
        hmp.2.2.2.2.1, hmp.2.2.2.2.2⟩⟩

/-- Theorem ``: `(H₁, H₂, ρ₁, ρ₂)` is a matched pair iff `bicrossedMul` equips
`H₁.toHomModule.prod H₂.toHomModule` with a Hom-Jacobi–Jordan structure. -/
theorem isHomJJMatchedPair_iff_bicrossed (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsHomJJMatchedPair H₁ H₂ ρ₁ ρ₂ ↔ ∃ B : HomAlgebra R (A₁ × A₂),
      B.toHomModule = H₁.toHomModule.prod H₂.toHomModule ∧
        B.mul = bicrossedMul H₁ H₂ ρ₁ ρ₂ ∧ IsHomJacobiJordan B := by
  refine ⟨fun hmp ↦ ⟨bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hmp.2.2.1.1 hmp.2.2.2.1.1, rfl, rfl,
      hmp.bicrossed_isHomJacobiJordan⟩, ?_⟩
  rintro ⟨B, htw, hmul, hB⟩
  have hcomp : (∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
      ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist := by
    refine (bicrossedMul_multiplicative_iff H₁ H₂ ρ₁ ρ₂).mp fun p q ↦ ?_
    have hw (z) : B.twist z = (H₁.toHomModule.prod H₂.toHomModule).twist z := by rw [htw]
    simpa only [hw, hmul] using B.map_mul p q
  have heq : B = bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp.1 hcomp.2 :=
    HomAlgebra.ext (congrArg HomModule.twist htw) hmul
  subst heq
  obtain ⟨hj₁, hj₂, hr₁, hr₂, hmp₁, hmp₂⟩ :=
    (bicrossed_homJacobian_iff H₁ H₂ ρ₁ ρ₂ hcomp.1 hcomp.2).mp hB.2
  exact ⟨⟨fun x y ↦ by simpa using congrArg Prod.fst (hB.mul_comm (x, 0) (y, 0)), hj₁⟩,
    ⟨fun a b ↦ by simpa using congrArg Prod.snd (hB.mul_comm (0, a) (0, b)), hj₂⟩,
    ⟨hcomp.1, hr₁⟩, ⟨hcomp.2, hr₂⟩, hmp₁, hmp₂⟩

/-- Equivalence form of `` when twist commutations `hcomp₁`, `hcomp₂` hold. -/
theorem bicrossed_isHomJacobiJordan_iff {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ : A₂ →ₗ[R] Module.End R A₁}
    (hcomp₁ : ∀ x, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ a, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) :
    IsHomJJMatchedPair H₁ H₂ ρ₁ ρ₂ ↔
      IsHomJacobiJordan (bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂) :=
  ⟨fun hmp ↦ hmp.bicrossed_isHomJacobiJordan, fun hB ↦ (isHomJJMatchedPair_iff_bicrossed H₁ H₂
    ρ₁ ρ₂).mpr ⟨bicrossedHomAlg H₁ H₂ ρ₁ ρ₂ hcomp₁ hcomp₂, rfl, rfl, hB⟩⟩

/-- Any Hom-Jacobi–Jordan algebra `H` forms a matched pair `(H, H, H.mul, 0)`. -/
theorem isHomJJMatchedPair_self_regular_zero {A : Type*} [AddCommGroup A] [Module R A]
    {H : HomAlgebra R A} (hH : IsHomJacobiJordan H) :
    IsHomJJMatchedPair H H H.mul (0 : A →ₗ[R] Module.End R A) := by
  refine ⟨hH, hH, hH.isHomJJRepr_regular,
    isHomJJRepr_iff.mpr ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩, fun x a b ↦ ?_, fun _ _ _ ↦ by simp⟩
  have hJ := hH.homJacobian_eq_zero a b x
  rw [homJacobian_apply, hH.mul_comm (H.mul a b) (H.twist x), hH.mul_comm b x] at hJ
  simp only [LinearMap.zero_apply, map_zero, add_zero]; rw [← hJ]; abel

end MatchedPairsAndBicrossed

/-! ### 2. $\mathcal{O}$-operators, direct-sum analysis, graph subalgebra, and Rota–Baxter lift -/

section OOperators

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- An $\mathcal{O}$-operator of `H` associated to `(V, ρ)` is an $R$-linear map `T : M →ₗ[R] A`
satisfying `` and ``. -/
@[expose] def IsHomJJOOperator (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) : Prop :=
  T ∘ₗ V.twist = H.twist ∘ₗ T ∧ ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + ρ (T v) u)

/-- Definitional unfolding of `IsHomJJOOperator`. -/
theorem isHomJJOOperator_def (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) :
    IsHomJJOOperator H V ρ T = (T ∘ₗ V.twist = H.twist ∘ₗ T ∧
      ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + ρ (T v) u)) := rfl

/-- Characterization of `IsHomJJOOperator`. -/
@[simp, grind =]
theorem isHomJJOOperator_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} :
    IsHomJJOOperator H V ρ T ↔ T ∘ₗ V.twist = H.twist ∘ₗ T ∧
      ∀ u v : M, H.mul (T u) (T v) = T (ρ (T u) v + ρ (T v) u) := Iff.rfl

/-- Weight-zero Hom-Rota–Baxter operators on `H` coincide with $\mathcal{O}$-operators
associated to the regular representation `(H.toHomModule, H.mul)`. -/
theorem isHomRotaBaxterOp_zero_iff_isHomJJOOperator_regular {H : HomAlgebra R A}
    (hH : IsHomJacobiJordan H) (P : A →ₗ[R] A) :
    IsHomRotaBaxterOp H (0 : R) P ↔ IsHomJJOOperator H H.toHomModule H.mul P := by
  rw [isHomRotaBaxterOp_zero_iff, isHomJJOOperator_iff]
  exact and_congr Iff.rfl (forall₂_congr fun x y ↦ by rw [hH.mul_comm x (P y)])

/-- Direct-sum action `ρ_{A ⊕ M}(a)(b, v) = (H.mul a b, ρ a v)` on `A × M`. -/
@[expose] def jjDirectSumAction (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) :
    A →ₗ[R] Module.End R (A × M) where
  toFun a :=
    { toFun := fun p ↦ (H.mul a p.1, ρ a p.2)
      map_add' := fun p q ↦ Prod.ext (map_add (H.mul a) p.1 q.1) (map_add (ρ a) p.2 q.2)
      map_smul' := fun r p ↦ Prod.ext (map_smul (H.mul a) r p.1) (map_smul (ρ a) r p.2) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

/-- Definitional unfolding of `jjDirectSumAction`. -/
theorem jjDirectSumAction_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (a : A) (p : A × M) : jjDirectSumAction H ρ a p = (H.mul a p.1, ρ a p.2) := rfl

/-- Evaluation of `jjDirectSumAction`. -/
@[simp, grind =]
theorem jjDirectSumAction_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (a : A) (p : A × M) : jjDirectSumAction H ρ a p = (H.mul a p.1, ρ a p.2) := rfl

/-- First-coordinate projection `A × M →ₗ[R] A`. -/
@[expose] def jjDirectSumFst : (A × M) →ₗ[R] A := LinearMap.fst R A M

/-- Definitional unfolding of `jjDirectSumFst`. -/
theorem jjDirectSumFst_def : (jjDirectSumFst : (A × M) →ₗ[R] A) = LinearMap.fst R A M := rfl

/-- Evaluation of `jjDirectSumFst`. -/
@[simp, grind =]
theorem jjDirectSumFst_apply (p : A × M) : (jjDirectSumFst : (A × M) →ₗ[R] A) p = p.1 := rfl

/-- `jjDirectSumAction H ρ` makes `H.toHomModule.prod V` a representation of `H`. -/
theorem isHomJJRepr_directSum {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H) (hρ : IsHomJJRepr H V ρ) :
    IsHomJJRepr H (H.toHomModule.prod V) (jjDirectSumAction H ρ) := by
  have hreg := hH.isHomJJRepr_regular
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun x p ↦ Prod.ext (by simp)
    (by simpa using hρ.comp_twist_apply x p.2), fun x y p ↦ Prod.ext
    (by simpa using hreg.map_mul_comp_apply x y p.1)
    (by simpa using hρ.map_mul_comp_apply x y p.2)⟩

/-- `jjDirectSumFst` is an $\mathcal{O}$-operator for `jjDirectSumAction H ρ` iff `H.mul = 0`. -/
theorem isHomJJOOperator_directSumFst_iff (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) :
    IsHomJJOOperator H (H.toHomModule.prod V) (jjDirectSumAction H ρ) jjDirectSumFst ↔
      ∀ x y : A, H.mul x y = 0 := by
  rw [isHomJJOOperator_iff]
  refine ⟨fun ⟨_, hm⟩ x y ↦ ?_, fun h0 ↦ ⟨LinearMap.ext fun _ ↦ rfl, fun _ _ ↦ by simp [h0]⟩⟩
  exact (add_left_cancel (show H.mul y x + 0 = H.mul y x + H.mul x y by
    simpa using hm (y, 0) (x, 0))).symm

/-- Composing `jjDirectSumFst` with a weight-zero Hom-Rota–Baxter operator `P` yields an
$\mathcal{O}$-operator `P ∘ₗ jjDirectSumFst`. -/
theorem isHomJJOOperator_comp_directSumFst {H : HomAlgebra R A} (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (hH : IsHomJacobiJordan H) {P : A →ₗ[R] A}
    (hP : IsHomRotaBaxterOp H (0 : R) P) :
    IsHomJJOOperator H (H.toHomModule.prod V) (jjDirectSumAction H ρ) (P ∘ₗ jjDirectSumFst) := by
  refine isHomJJOOperator_iff.mpr ⟨LinearMap.ext fun p ↦ by
      simpa using DFunLike.congr_fun hP.1 p.1, fun u v ↦ ?_⟩
  have hrb := hP.2 u.1 v.1; rw [zero_smul, add_zero, hH.mul_comm u.1 (P v.1)] at hrb
  simpa [LinearMap.comp_apply, jjDirectSumFst_apply, jjDirectSumAction_apply] using hrb

/-- Graph submodule `{(T v, v) | v ∈ M} ⊆ A × M` of `T : M →ₗ[R] A`. -/
@[expose] def jjOOperatorGraphSubmodule (T : M →ₗ[R] A) : Submodule R (A × M) where
  carrier := {p : A × M | p.1 = T p.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := (congrArg₂ (· + ·) hp hq).trans (map_add T p.2 q.2).symm
  smul_mem' r {p} hp := (congrArg (r • ·) hp).trans (map_smul T r p.2).symm

/-- Membership characterization for `jjOOperatorGraphSubmodule`. -/
@[simp, grind =]
theorem mem_jjOOperatorGraphSubmodule_iff (T : M →ₗ[R] A) (p : A × M) :
    p ∈ jjOOperatorGraphSubmodule T ↔ p.1 = T p.2 := Iff.rfl

/-- `T` is an $\mathcal{O}$-operator iff `jjOOperatorGraphSubmodule T` is closed under
`(semidirectHomAlg H V ρ hcomp).twist` and `.mul`. -/
theorem isHomJJOOperator_iff_graph_closed {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (T : M →ₗ[R] A) :
    IsHomJJOOperator H V ρ T ↔
      (∀ p ∈ jjOOperatorGraphSubmodule T,
        (semidirectHomAlg H V ρ hcomp).twist p ∈ jjOOperatorGraphSubmodule T) ∧
        ∀ p ∈ jjOOperatorGraphSubmodule T, ∀ q ∈ jjOOperatorGraphSubmodule T,
          (semidirectHomAlg H V ρ hcomp).mul p q ∈ jjOOperatorGraphSubmodule T := by
  rw [isHomJJOOperator_iff]
  refine ⟨fun ⟨htw, hmul⟩ ↦ ⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩,
      fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun v ↦
          ((mem_jjOOperatorGraphSubmodule_iff T _).mp (htw (T v, v) rfl)).symm,
        fun u v ↦ (mem_jjOOperatorGraphSubmodule_iff T _).mp (hmul (T u, u) rfl (T v, v) rfl)⟩⟩
  · rw [mem_jjOOperatorGraphSubmodule_iff] at hp ⊢
    simp only [semidirectHomAlg_twist, hp]; exact (DFunLike.congr_fun htw p.2).symm
  · rw [mem_jjOOperatorGraphSubmodule_iff] at hp hq ⊢
    simp only [semidirectHomAlg_mul_apply, hp, hq]; exact hmul p.2 q.2

/-- Graph Hom-algebra on `jjOOperatorGraphSubmodule T` from an $\mathcal{O}$-operator `T`. -/
@[expose] def jjOOperatorGraphHomAlg {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebra R (jjOOperatorGraphSubmodule T) where
  twist := (semidirectHomAlg H V ρ hcomp).twist.restrict
    ((isHomJJOOperator_iff_graph_closed hcomp T).mp hT).1
  mul := LinearMap.mk₂ R
    (fun p q ↦ ⟨(semidirectHomAlg H V ρ hcomp).mul p.1 q.1,
      ((isHomJJOOperator_iff_graph_closed hcomp T).mp hT).2 _ p.2 _ q.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul]))
  map_mul' p q := Subtype.ext ((semidirectHomAlg H V ρ hcomp).map_mul p.1 q.1)

/-- Evaluation of the twist map on `jjOOperatorGraphHomAlg`. -/
@[simp, grind =]
theorem jjOOperatorGraphHomAlg_twist_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) (p : jjOOperatorGraphSubmodule T) :
    ((jjOOperatorGraphHomAlg hcomp hT).twist p : A × M) =
      (semidirectHomAlg H V ρ hcomp).twist p.1 := rfl

/-- Evaluation of multiplication on `jjOOperatorGraphHomAlg`. -/
@[simp, grind =]
theorem jjOOperatorGraphHomAlg_mul_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) (p q : jjOOperatorGraphSubmodule T) :
    ((jjOOperatorGraphHomAlg hcomp hT).mul p q : A × M) =
      (semidirectHomAlg H V ρ hcomp).mul p.1 q.1 := rfl

/-- Canonical embedding of `jjOOperatorGraphHomAlg hcomp hT` into `semidirectHomAlg`. -/
@[expose] def jjOOperatorGraphInclusion {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebraHom (jjOOperatorGraphHomAlg hcomp hT) (semidirectHomAlg H V ρ hcomp) where
  toLinearMap := (jjOOperatorGraphSubmodule T).subtype
  map_twist' _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `jjOOperatorGraphInclusion`. -/
@[simp, grind =]
theorem jjOOperatorGraphInclusion_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) (p : jjOOperatorGraphSubmodule T) :
    jjOOperatorGraphInclusion hcomp hT p = p.1 := rfl

/-- Any multiplicative Hom-algebra admitting an injective Hom-algebra morphism into a
Hom-Jacobi–Jordan algebra is Hom-Jacobi–Jordan. -/
theorem IsHomJacobiJordan.of_homAlgHom_injective {B : Type*} [AddCommGroup B] [Module R B]
    {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} (hH₂ : IsHomJacobiJordan H₂)
    (f : HomAlgebraHom H₁ H₂) (hf : Function.Injective f) : IsHomJacobiJordan H₁ :=
  isHomJacobiJordan_iff.mpr ⟨fun x y ↦ hf (by simp [hH₂.mul_comm (f x) (f y)]), fun x y z ↦ hf
    (by simp only [homJacobian_apply, f.map_add, f.map_mul, f.map_twist, f.map_zero]
        exact hH₂.homJacobian_eq_zero (f x) (f y) (f z))⟩

/-- The graph Hom-algebra `jjOOperatorGraphHomAlg hρ.1 hT` is Hom-Jacobi–Jordan. -/
theorem jjOOperatorGraphHomAlg_isHomJacobiJordan {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H) (hρ : IsHomJJRepr H V ρ)
    {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) :
    IsHomJacobiJordan (jjOOperatorGraphHomAlg hρ.1 hT) :=
  (hρ.semidirect_isHomJacobiJordan hH).of_homAlgHom_injective
    (jjOOperatorGraphInclusion hρ.1 hT) Subtype.val_injective

/-- Lift $\widehat{T}(a, v) = (T v, 0)$ of `T : M →ₗ[R] A` to `A × M`. -/
@[expose] def jjLiftHat (T : M →ₗ[R] A) : (A × M) →ₗ[R] (A × M) where
  toFun p := (T p.2, 0)
  map_add' p q := Prod.ext (map_add T p.2 q.2) (add_zero 0).symm
  map_smul' r p := Prod.ext (map_smul T r p.2) (smul_zero r).symm

/-- Definitional unfolding of `jjLiftHat`. -/
theorem jjLiftHat_def (T : M →ₗ[R] A) (p : A × M) : jjLiftHat T p = (T p.2, 0) := rfl

/-- Evaluation of `jjLiftHat`. -/
@[simp, grind =]
theorem jjLiftHat_apply (T : M →ₗ[R] A) (p : A × M) : jjLiftHat T p = (T p.2, 0) := rfl

/-- `T : M →ₗ[R] A` is an $\mathcal{O}$-operator iff `jjLiftHat T` is a weight-zero
Hom-Rota–Baxter operator on `semidirectHomAlg H V ρ hcomp`. -/
theorem isHomJJOOperator_iff_jjLiftHat_isHomRotaBaxterOp {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (T : M →ₗ[R] A) :
    IsHomJJOOperator H V ρ T ↔
      IsHomRotaBaxterOp (semidirectHomAlg H V ρ hcomp) (0 : R) (jjLiftHat T) := by
  rw [isHomJJOOperator_iff, isHomRotaBaxterOp_zero_iff]
  refine ⟨fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun p ↦ Prod.ext (by
          simpa using DFunLike.congr_fun htw p.2) (by simp), fun p q ↦ by simp [hmul p.2 q.2]⟩,
      fun ⟨htw, hmul⟩ ↦ ⟨LinearMap.ext fun v ↦ by
          simpa using congrArg Prod.fst (DFunLike.congr_fun htw (0, v)),
        fun u v ↦ by simpa using congrArg Prod.fst (hmul (0, u) (0, v))⟩⟩

end OOperators

/-! ### 3. Hom-Nijenhuis operators, deformations, and block lifts -/

section HomNijenhuis

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- A linear endomorphism `N : A →ₗ[R] A` of `H` is a *Hom-Nijenhuis operator* if
`N ∘ₗ H.twist = H.twist ∘ₗ N` and its Nijenhuis torsion vanishes. -/
@[expose] def IsHomNijenhuisOp (H : HomAlgebra R A) (N : A →ₗ[R] A) : Prop :=
  N ∘ₗ H.twist = H.twist ∘ₗ N ∧
    ∀ x y : A, H.mul (N x) (N y) = N (H.mul (N x) y + H.mul x (N y) - N (H.mul x y))

/-- Definitional unfolding of `IsHomNijenhuisOp`. -/
theorem isHomNijenhuisOp_def (H : HomAlgebra R A) (N : A →ₗ[R] A) :
    IsHomNijenhuisOp H N = (N ∘ₗ H.twist = H.twist ∘ₗ N ∧
      ∀ x y : A, H.mul (N x) (N y) = N (H.mul (N x) y + H.mul x (N y) - N (H.mul x y))) := rfl

/-- Characterization of `IsHomNijenhuisOp`. -/
@[simp, grind =]
theorem isHomNijenhuisOp_iff {H : HomAlgebra R A} {N : A →ₗ[R] A} :
    IsHomNijenhuisOp H N ↔ N ∘ₗ H.twist = H.twist ∘ₗ N ∧
      ∀ x y : A, H.mul (N x) (N y) = N (H.mul (N x) y + H.mul x (N y) - N (H.mul x y)) := Iff.rfl

/-- On an untwisted ordinary non-unital algebra `HomAlgebra.ofNonUnitalAlg R A₀`,
`IsHomNijenhuisOp` coincides with `LinearMap.IsNijenhuisOp`. -/
theorem isHomNijenhuisOp_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (N : A₀ →ₗ[R] A₀) :
    IsHomNijenhuisOp (HomAlgebra.ofNonUnitalAlg R A₀) N ↔ PaperLib.LinearMap.IsNijenhuisOp N := by
  rw [isHomNijenhuisOp_iff, PaperLib.LinearMap.isNijenhuisOp_iff]
  exact ⟨fun ⟨_, h⟩ x y ↦ by simpa only [HomAlgebra.ofNonUnitalAlg_mul] using h x y, fun h ↦
    ⟨LinearMap.ext fun _ ↦ rfl, fun x y ↦ by
      simpa only [HomAlgebra.ofNonUnitalAlg_mul] using h x y⟩⟩

/-- The Nijenhuis-deformed $R$-bilinear multiplication
$x \ast_N y = H.\mathrm{mul}(N x, y) + H.\mathrm{mul}(x, N y) - N(H.\mathrm{mul}(x, y))$. -/
@[expose] def nijenhuisDeformMul (H : HomAlgebra R A) (N : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ H.mul (N x) y + H.mul x (N y) - N (H.mul x y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Definitional unfolding of `nijenhuisDeformMul`. -/
theorem nijenhuisDeformMul_def (H : HomAlgebra R A) (N : A →ₗ[R] A) (x y : A) :
    nijenhuisDeformMul H N x y = H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := rfl

/-- Evaluation of `nijenhuisDeformMul`. -/
@[simp, grind =]
theorem nijenhuisDeformMul_apply (H : HomAlgebra R A) (N : A →ₗ[R] A) (x y : A) :
    nijenhuisDeformMul H N x y = H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := rfl

/-- The Nijenhuis-deformed multiplicative Hom-algebra `(A, *_N, H.twist)` induced by `N`. -/
@[expose] def nijenhuisDeformHomAlg (H : HomAlgebra R A) (N : A →ₗ[R] A)
    (hN : IsHomNijenhuisOp H N) : HomAlgebra R A where
  twist := H.twist
  mul := nijenhuisDeformMul H N
  map_mul' x y := by
    have htw (z : A) : H.twist (N z) = N (H.twist z) := (DFunLike.congr_fun hN.1 z).symm
    simp only [nijenhuisDeformMul_apply, map_sub, map_add, H.map_mul, htw]

/-- The twist map of `nijenhuisDeformHomAlg H N hN` is `H.twist`. -/
@[simp, grind =]
theorem nijenhuisDeformHomAlg_twist (H : HomAlgebra R A) (N : A →ₗ[R] A)
    (hN : IsHomNijenhuisOp H N) : (nijenhuisDeformHomAlg H N hN).twist = H.twist := rfl

/-- Evaluation of the multiplication of `nijenhuisDeformHomAlg H N hN`. -/
@[simp, grind =]
theorem nijenhuisDeformHomAlg_mul_apply (H : HomAlgebra R A) (N : A →ₗ[R] A)
    (hN : IsHomNijenhuisOp H N) (x y : A) :
    (nijenhuisDeformHomAlg H N hN).mul x y = H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := rfl

/-- `N` is a Hom-algebra morphism from `nijenhuisDeformHomAlg H N hN` to `H`. -/
@[expose] def nijenhuisHomAlgHom (H : HomAlgebra R A) (N : A →ₗ[R] A)
    (hN : IsHomNijenhuisOp H N) : HomAlgebraHom (nijenhuisDeformHomAlg H N hN) H where
  toLinearMap := N
  map_twist' x := DFunLike.congr_fun hN.1 x
  map_mul' x y := (hN.2 x y).symm

/-- Evaluation of `nijenhuisHomAlgHom`. -/
@[simp, grind =]
theorem nijenhuisHomAlgHom_apply (H : HomAlgebra R A) (N : A →ₗ[R] A)
    (hN : IsHomNijenhuisOp H N) (x : A) : nijenhuisHomAlgHom H N hN x = N x := rfl

/-- Nijenhuis deformation of a Hom-Jacobi–Jordan algebra `H` along `N` is Hom-Jacobi–Jordan. -/
theorem IsHomJacobiJordan.nijenhuisDeform {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    {N : A →ₗ[R] A} (hN : IsHomNijenhuisOp H N) :
    IsHomJacobiJordan (nijenhuisDeformHomAlg H N hN) := by
  have htw (z : A) : N (H.twist z) = H.twist (N z) := DFunLike.congr_fun hN.1 z
  refine isHomJacobiJordan_iff.mpr ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [nijenhuisDeformHomAlg_mul_apply, hH.mul_comm x y, hH.mul_comm (N x) y,
      hH.mul_comm x (N y)]; abel
  · have hcross (a b c : A) : H.mul (N (H.mul a b)) (H.twist (N c)) = N (H.mul (N (H.mul a b))
        (H.twist c)) + N (H.mul (H.mul a b) (H.twist (N c))) -
        N (N (H.mul (H.mul a b) (H.twist c))) := by
      rw [← htw c, hN.2 (H.mul a b) (H.twist c), map_sub, map_add, htw c]
    have hmul_deform (a b c : A) :
        (nijenhuisDeformHomAlg H N hN).mul ((nijenhuisDeformHomAlg H N hN).mul a b)
            ((nijenhuisDeformHomAlg H N hN).twist c) =
          H.mul (H.mul (N a) (N b)) (H.twist c) + H.mul (H.mul (N a) b) (H.twist (N c)) +
            H.mul (H.mul a (N b)) (H.twist (N c)) - N (H.mul (H.mul (N a) b) (H.twist c)) -
            N (H.mul (H.mul a (N b)) (H.twist c)) - N (H.mul (H.mul a b) (H.twist (N c))) +
            N (N (H.mul (H.mul a b) (H.twist c))) := by
      simp only [nijenhuisDeformHomAlg_mul_apply, nijenhuisDeformHomAlg_twist]
      rw [← hN.2 a b, htw c]
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
      rw [hcross a b c]; abel
    have hj_sum : homJacobian H (N x) (N y) z + homJacobian H (N y) (N z) x +
          homJacobian H (N z) (N x) y -
          N (homJacobian H (N x) y z + homJacobian H x (N y) z + homJacobian H x y (N z)) +
          N (N (homJacobian H x y z)) = 0 := by
      simp only [hH.homJacobian_eq_zero, add_zero, sub_zero, map_zero]
    rw [← hj_sum]; simp only [homJacobian_apply, hmul_deform, map_add]; abel

/-- Block Nijenhuis lift $N_T(a, v) = (T v, 0)$ on `A × M`. -/
@[expose] def jjNijenhuisBlock (T : M →ₗ[R] A) : (A × M) →ₗ[R] (A × M) := jjLiftHat T

/-- Definitional unfolding of `jjNijenhuisBlock`. -/
theorem jjNijenhuisBlock_def (T : M →ₗ[R] A) : jjNijenhuisBlock T = jjLiftHat T := rfl

/-- Evaluation of `jjNijenhuisBlock`. -/
@[simp, grind =]
theorem jjNijenhuisBlock_apply (T : M →ₗ[R] A) (p : A × M) : jjNijenhuisBlock T p = (T p.2, 0) :=
  rfl

/-- The block operator `jjNijenhuisBlock T` is square-zero. -/
theorem jjNijenhuisBlock_sq (T : M →ₗ[R] A) (p : A × M) :
    jjNijenhuisBlock T (jjNijenhuisBlock T p) = 0 := by simp

/-- Any semidirect product `semidirectHomAlg H V ρ hρ.1` of a Hom-Jacobi–Jordan algebra `H` with
a representation `(V, ρ)` is a Hom-Jordan algebra. -/
theorem IsHomJJRepr.semidirect_isHomJordan {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} (hH : IsHomJacobiJordan H) (hρ : IsHomJJRepr H V ρ) :
    (semidirectHomAlg H V ρ hρ.1).IsHomJordan :=
  (hρ.semidirect_isHomJacobiJordan hH).toIsHomJordan

/-- `T : M →ₗ[R] A` is an $\mathcal{O}$-operator iff `jjNijenhuisBlock T` is a Hom-Nijenhuis
operator on `semidirectHomAlg H V ρ hcomp`. -/
theorem isHomJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp {H : HomAlgebra R A}
    {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (T : M →ₗ[R] A) :
    IsHomJJOOperator H V ρ T ↔
      IsHomNijenhuisOp (semidirectHomAlg H V ρ hcomp) (jjNijenhuisBlock T) := by
  rw [isHomJJOOperator_iff_jjLiftHat_isHomRotaBaxterOp hcomp T, isHomRotaBaxterOp_zero_iff,
    isHomNijenhuisOp_iff]
  exact and_congr Iff.rfl (forall₂_congr fun p q ↦ by simp [jjNijenhuisBlock_def])

end HomNijenhuis

/-! ### 4. Concrete non-vacuity witnesses on `jjFourHomAlg` -/

section Witness

private lemma jjFourHomAlg_mul_mul_left (x y z : JJFourAlg) :
    jjFourHomAlg.mul (jjFourHomAlg.mul x y) z = 0 := by
  apply JJFourAlg.ofProd.symm.injective; ext <;> simp

private lemma jjFourHomAlg_mul_mul_right (x y z : JJFourAlg) :
    jjFourHomAlg.mul x (jjFourHomAlg.mul y z) = 0 := by
  apply JJFourAlg.ofProd.symm.injective; ext <;> simp

/-- Concrete non-vacuity witness on `jjFourHomAlg` exercising `IsHomJJMatchedPair` and
`bicrossedHomAlg` with both cross-actions nonzero. -/
theorem jjFour_matchedPair_witness :
    let H := jjFourHomAlg; let hreg := jjFour_homJJ_witness.2.2.2.2.1.isHomJJRepr_regular
    let B := bicrossedHomAlg H H H.mul H.mul hreg.1 hreg.1
    Nontrivial (JJFourAlg × JJFourAlg) ∧ IsHomJJMatchedPair H H H.mul H.mul ∧ H.mul ≠ 0 ∧
      IsHomJacobiJordan B ∧ B.twist ≠ LinearMap.id ∧
      ∃ p q : JJFourAlg × JJFourAlg, (B.mul p q).1 ≠ 0 ∧ (B.mul p q).2 ≠ 0 := by
  have hH : IsHomJacobiJordan jjFourHomAlg := jjFour_homJJ_witness.2.2.2.2.1
  have hreg := hH.isHomJJRepr_regular
  have hmp : IsHomJJMatchedPair jjFourHomAlg jjFourHomAlg jjFourHomAlg.mul jjFourHomAlg.mul := by
    refine ⟨hH, hH, hreg, hreg, fun x a b ↦ ?_, fun a x y ↦ ?_⟩ <;>
      simp only [jjFourHomAlg_mul_mul_left, jjFourHomAlg_mul_mul_right, add_zero]
  let B := bicrossedHomAlg _ _ _ _ hreg.1 hreg.1
  let e₀ : JJFourAlg := JJFourAlg.ofProd (1, 0, 0, 0)
  have hmul_ne : jjFourHomAlg.mul e₀ e₀ ≠ 0 := fun h0 ↦ by
    simpa [e₀] using congrArg (fun w : JJFourAlg ↦ (JJFourAlg.ofProd.symm w).2.1) h0
  refine ⟨inferInstance, hmp, fun h0 ↦ hmul_ne (by simp [h0]), hmp.bicrossed_isHomJacobiJordan,
    fun htw ↦ ?_, ⟨(e₀, 0), (0, e₀), fun h0 ↦ hmul_ne (by simpa [B] using h0),
      fun h0 ↦ hmul_ne (by simpa [B] using h0)⟩⟩
  have h0 := congrArg (fun p : JJFourAlg × JJFourAlg ↦ (JJFourAlg.ofProd.symm p.1).1)
    (DFunLike.congr_fun htw (e₀, 0)); simp [e₀] at h0; norm_num at h0

/-- Counterexample on `jjFourHomAlg`: `jjDirectSumAction` defines a valid representation of
`jjFourHomAlg`, yet `jjDirectSumFst` is not an $\mathcal{O}$-operator associated to it. -/
theorem jjFour_directSumFst_not_oOperator :
    IsHomJJRepr jjFourHomAlg (jjFourHomAlg.toHomModule.prod jjFourHomAlg.toHomModule)
        (jjDirectSumAction jjFourHomAlg jjFourHomAlg.mul) ∧
      ¬ IsHomJJOOperator jjFourHomAlg (jjFourHomAlg.toHomModule.prod jjFourHomAlg.toHomModule)
          (jjDirectSumAction jjFourHomAlg jjFourHomAlg.mul)
          (jjDirectSumFst (R := ℚ) (A := JJFourAlg) (M := JJFourAlg)) := by
  have hH : IsHomJacobiJordan jjFourHomAlg := jjFour_homJJ_witness.2.2.2.2.1
  refine ⟨isHomJJRepr_directSum hH hH.isHomJJRepr_regular, fun hT ↦ ?_⟩
  obtain ⟨y, hy⟩ := jjFour_homJJ_witness.2.2.2.2.2.2
  exact hy ((isHomJJOOperator_directSumFst_iff _ jjFourHomAlg.toHomModule _).mp hT y y)

/-- Concrete $\mathcal{O}$-operator
$(x_0, x_1, x_2, x_3) \mapsto (x_0, 2^{-1} x_1, x_2, 2^{-1} x_3)$ on `jjFourHomAlg`. -/
@[expose] def jjFourOOperator : JJFourAlg →ₗ[ℚ] JJFourAlg where
  toFun x := let c := JJFourAlg.ofProd.symm x
    JJFourAlg.ofProd (c.1, (2 : ℚ)⁻¹ * c.2.1, c.2.2.1, (2 : ℚ)⁻¹ * c.2.2.2)
  map_add' _ _ := JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring
  map_smul' _ _ := JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring

/-- Definitional unfolding of `jjFourOOperator`. -/
theorem jjFourOOperator_def (x : JJFourAlg) : JJFourAlg.ofProd.symm (jjFourOOperator x) =
    ((JJFourAlg.ofProd.symm x).1, (2 : ℚ)⁻¹ * (JJFourAlg.ofProd.symm x).2.1,
      (JJFourAlg.ofProd.symm x).2.2.1, (2 : ℚ)⁻¹ * (JJFourAlg.ofProd.symm x).2.2.2) := rfl

/-- Coordinatewise evaluation of `jjFourOOperator`. -/
@[simp, grind =]
theorem jjFourOOperator_apply (x : JJFourAlg) : JJFourAlg.ofProd.symm (jjFourOOperator x) =
    ((JJFourAlg.ofProd.symm x).1, (2 : ℚ)⁻¹ * (JJFourAlg.ofProd.symm x).2.1,
      (JJFourAlg.ofProd.symm x).2.2.1, (2 : ℚ)⁻¹ * (JJFourAlg.ofProd.symm x).2.2.2) := rfl

/-- `jjFourOOperator` is a weight-zero Hom-Rota–Baxter operator on `jjFourHomAlg`. -/
theorem jjFour_isHomRotaBaxterOp : IsHomRotaBaxterOp jjFourHomAlg (0 : ℚ) jjFourOOperator := by
  refine (isHomRotaBaxterOp_zero_iff jjFourHomAlg jjFourOOperator).mpr ⟨LinearMap.ext fun _ ↦
      JJFourAlg.ofProd.symm.injective <| Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext
        (by simp) (by simp; ring))),
    fun _ _ ↦ JJFourAlg.ofProd.symm.injective <| Prod.ext (by simp) (Prod.ext (by simp; ring)
      (Prod.ext (by simp) (by simp; ring)))⟩

/-- `jjFourOOperator` is an $\mathcal{O}$-operator on `jjFourHomAlg` for the regular action. -/
theorem jjFour_isHomJJOOperator :
    IsHomJJOOperator jjFourHomAlg jjFourHomAlg.toHomModule jjFourHomAlg.mul jjFourOOperator :=
  (isHomRotaBaxterOp_zero_iff_isHomJJOOperator_regular jjFour_homJJ_witness.2.2.2.2.1 _).mp
    jjFour_isHomRotaBaxterOp

/-- Concrete non-vacuity witness on `jjFourHomAlg` exercising `jjFourOOperator`, graph
subalgebras, Rota–Baxter lifts, Hom-Jordan semidirect products, block Nijenhuis lifts, and
Nijenhuis deformations. -/
theorem jjFour_oOperator_witness :
    let H := jjFourHomAlg; let T := jjFourOOperator
    let hreg := jjFour_homJJ_witness.2.2.2.2.1.isHomJJRepr_regular
    let S := semidirectHomAlg H H.toHomModule H.mul hreg.1
    let hN := (isHomJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp hreg.1 T).mp
      jjFour_isHomJJOOperator
    T ≠ 0 ∧ T ≠ LinearMap.id ∧ IsHomRotaBaxterOp H (0 : ℚ) T ∧
      IsHomJJOOperator H H.toHomModule H.mul T ∧
      IsHomJacobiJordan (jjOOperatorGraphHomAlg hreg.1 jjFour_isHomJJOOperator) ∧
      (∃ u v : jjOOperatorGraphSubmodule T,
        (jjOOperatorGraphHomAlg hreg.1 jjFour_isHomJJOOperator).mul u v ≠ 0) ∧
      IsHomRotaBaxterOp S (0 : ℚ) (jjLiftHat T) ∧ S.IsHomJordan ∧
      IsHomNijenhuisOp S (jjNijenhuisBlock T) ∧
      IsHomJacobiJordan (nijenhuisDeformHomAlg S (jjNijenhuisBlock T) hN) ∧
      ∃ p q : JJFourAlg × JJFourAlg,
        (nijenhuisDeformHomAlg S (jjNijenhuisBlock T) hN).mul p q ≠ 0 := by
  have hH := jjFour_homJJ_witness.2.2.2.2.1; have hreg := hH.isHomJJRepr_regular
  let S := semidirectHomAlg jjFourHomAlg jjFourHomAlg.toHomModule jjFourHomAlg.mul hreg.1
  have hN := (isHomJJOOperator_iff_jjNijenhuisBlock_isHomNijenhuisOp hreg.1 _).mp
    jjFour_isHomJJOOperator
  let e₀ := JJFourAlg.ofProd (1, 0, 0, 0)
  let ge₀ : jjOOperatorGraphSubmodule jjFourOOperator := ⟨(jjFourOOperator e₀, e₀), rfl⟩
  refine ⟨fun h0 ↦ ?_, fun hid ↦ ?_, jjFour_isHomRotaBaxterOp, jjFour_isHomJJOOperator,
    jjOOperatorGraphHomAlg_isHomJacobiJordan hH hreg jjFour_isHomJJOOperator,
    ⟨ge₀, ge₀, fun h ↦ ?_⟩,
    (isHomJJOOperator_iff_jjLiftHat_isHomRotaBaxterOp hreg.1 _).mp jjFour_isHomJJOOperator,
    hreg.semidirect_isHomJordan hH, hN, (hreg.semidirect_isHomJacobiJordan hH).nijenhuisDeform hN,
    ⟨(0, e₀), (0, e₀), fun h ↦ ?_⟩⟩
  · simpa [e₀] using congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).1) (DFunLike.congr_fun h0 e₀)
  · let e₁ := JJFourAlg.ofProd (0, 1, 0, 0)
    simpa [e₁] using congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1)
      (DFunLike.congr_fun hid e₁)
  · simpa [ge₀, e₀] using congrArg
      (fun u : jjOOperatorGraphSubmodule jjFourOOperator ↦ (JJFourAlg.ofProd.symm u.1.1).2.1) h
  · simpa [e₀] using congrArg (fun p : JJFourAlg × JJFourAlg ↦ (JJFourAlg.ofProd.symm p.2).2.1) h

end Witness

end Papers.arxiv_2105_14650
