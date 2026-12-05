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

public import Papers.arxiv_2105_14650.MatchedPairOOpHomJJ
public import Papers.arxiv_2105_14650.RepHomPreJacobiJordan

/-!
# Matched Pairs and Bicrossed Products of Left Hom-Pre-Jacobi–Jordan Algebras (`arXiv:2105.14650`)

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 851–990) under standard Lean axioms:
matched pairs of left Hom-pre-Jacobi–Jordan algebras (``–``),
bicrossed product algebras `preJJBicrossedHomAlg` on `HomAlgebra R (A₁ × A₂)` (``),
the regular self-matched pair, passage to the sub-adjacent Hom-Jacobi–Jordan matched pair
`(H₁.plus, H₂.plus, ρ₁ + lam₁, ρ₂ + lam₂)` (`main.tex`, lines 947–990), and a concrete
non-vacuity witness on `leftPreJJHomAlg`.

## Main declarations

- `IsHomPreJJMatchedPair`, `isHomPreJJMatchedPair_def`, `isHomPreJJMatchedPair_iff`,
  `IsHomPreJJMatchedPair.symm`: matched pairs of left Hom-pre-Jacobi–Jordan algebras
  (`main.tex`, lines 851–868, ``–``).
- `preJJBicrossedMul`, `preJJBicrossedMul_multiplicative_iff`, `preJJBicrossedHomAlg`,
  `IsHomPreJJMatchedPair.bicrossed_isLeftHomPreJacobiJordan`,
  `isHomPreJJMatchedPair_iff_bicrossed`, `preJJBicrossed_isLeftHomPreJacobiJordan_iff`,
  `isHomPreJJMatchedPair_self_regular_zero`: bicrossed product characterization on
  `HomAlgebra R (A₁ × A₂)` (`main.tex`, lines 869–946, ``) and self-matched pairs.
- `IsHomPreJJMatchedPair.toSubAdjacent`, `preJJBicrossedHomAlg_plus`: passage from a left
  Hom-pre-Jacobi–Jordan matched pair to its sub-adjacent Hom-Jacobi–Jordan matched pair
  (`main.tex`, lines 947–990) and identification of the plus bicrossed product.
- `leftPreJJ_matchedPair_witness`: concrete non-vacuity witness on `leftPreJJHomAlg`.

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 851–990):
  - Lines 851–868 (``, ``, ``, ``):
    matched pairs of left Hom-pre-Jacobi–Jordan algebras.
  - Lines 869–946 (``): bicrossed product left Hom-pre-Jacobi–Jordan theorem.
  - Lines 947–990: sub-adjacent Hom-Jacobi–Jordan matched pair proposition.

## Formalization Notes

- Line 853 writes $\rho_1, \mu_1 : A_1 \to \mathrm{gl}(A_2)$ and
  $\rho_2, \mu_2 : A_2 \to \mathrm{gl}(A_1)$ in place of $\rho_1, \lambda_1$ and
  $\rho_2, \lambda_2$ used in the tuple and equations `(\ref{mppHJJ1})`–`(\ref{mppHJJ4})`.
- Line 878 states *"Fist, the commutativity of $\diamond$ ... and Condition (\ref{rHJJ1})"*:
  left Hom-pre-Jacobi–Jordan algebras are not assumed commutative, and multiplicativity of
  $\diamond$ with respect to $\alpha_1 \oplus \alpha_2$ requires multiplicativity of both algebras
  together with twist commutation for all four actions (`(\ref{rHJJ1})` and `(\ref{rppHJJ1})`,
  see `preJJBicrossedMul_multiplicative_iff`).
- Minor proof typos: lines 920 and 937 omit a closing parenthesis in
  $\lambda_1(\alpha_1(z)(a \circledast b)$, and line 928 cites `(\ref{rHJJ2})` for the
  sub-adjacent Hom-Jacobi–Jordan representation identity.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Matched pairs and bicrossed products of left Hom-pre-Jacobi–Jordan algebras -/

section MatchedPairsAndBicrossed

variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [AddCommGroup A₂]
  [Module R A₁] [Module R A₂]

/-- A matched pair `(H₁, H₂, ρ₁, lam₁, ρ₂, lam₂)` consists of left Hom-pre-Jacobi–Jordan algebras
`H₁`, `H₂`, representations `(ρ₁, lam₁)` and `(ρ₂, lam₂)` on each other, and compatibility
conditions ``–``. -/
def IsHomPreJJMatchedPair (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) : Prop :=
  IsLeftHomPreJacobiJordan H₁ ∧ IsLeftHomPreJacobiJordan H₂ ∧
    IsHomPreJJRepr H₁ H₂.toHomModule ρ₁ lam₁ ∧ IsHomPreJJRepr H₂ H₁.toHomModule ρ₂ lam₂ ∧
    (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
      -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
        lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b)) ∧
    (∀ (x : A₁) (a b : A₂), lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
      -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
        lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a)) ∧
    (∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) =
      -ρ₂ (ρ₁ x a + lam₁ x a) (H₁.twist y) - H₁.mul (ρ₂ a x + lam₂ a x) (H₁.twist y) -
        lam₂ (lam₁ y a) (H₁.twist x) - H₁.mul (H₁.twist x) (ρ₂ a y)) ∧
    ∀ (a : A₂) (x y : A₁), lam₂ (H₂.twist a) (H₁.mul x y + H₁.mul y x) =
      -H₁.mul (H₁.twist x) (lam₂ a y) - H₁.mul (H₁.twist y) (lam₂ a x) -
        lam₂ (ρ₁ x a) (H₁.twist y) - lam₂ (ρ₁ y a) (H₁.twist x)

/-- Definitional unfolding of `IsHomPreJJMatchedPair`. -/
theorem isHomPreJJMatchedPair_def (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ =
      (IsLeftHomPreJacobiJordan H₁ ∧ IsLeftHomPreJacobiJordan H₂ ∧
        IsHomPreJJRepr H₁ H₂.toHomModule ρ₁ lam₁ ∧ IsHomPreJJRepr H₂ H₁.toHomModule ρ₂ lam₂ ∧
        (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
          -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
            lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b)) ∧
        (∀ (x : A₁) (a b : A₂), lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
          -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
            lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a)) ∧
        (∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) =
          -ρ₂ (ρ₁ x a + lam₁ x a) (H₁.twist y) - H₁.mul (ρ₂ a x + lam₂ a x) (H₁.twist y) -
            lam₂ (lam₁ y a) (H₁.twist x) - H₁.mul (H₁.twist x) (ρ₂ a y)) ∧
        ∀ (a : A₂) (x y : A₁), lam₂ (H₂.twist a) (H₁.mul x y + H₁.mul y x) =
          -H₁.mul (H₁.twist x) (lam₂ a y) - H₁.mul (H₁.twist y) (lam₂ a x) -
            lam₂ (ρ₁ x a) (H₁.twist y) - lam₂ (ρ₁ y a) (H₁.twist x)) := by
  rfl

/-- Characterization of `IsHomPreJJMatchedPair`. -/
@[simp, grind =]
theorem isHomPreJJMatchedPair_iff {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁} :
    IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ ↔
      IsLeftHomPreJacobiJordan H₁ ∧ IsLeftHomPreJacobiJordan H₂ ∧
        IsHomPreJJRepr H₁ H₂.toHomModule ρ₁ lam₁ ∧ IsHomPreJJRepr H₂ H₁.toHomModule ρ₂ lam₂ ∧
        (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
          -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
            lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b)) ∧
        (∀ (x : A₁) (a b : A₂), lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
          -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
            lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a)) ∧
        (∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) =
          -ρ₂ (ρ₁ x a + lam₁ x a) (H₁.twist y) - H₁.mul (ρ₂ a x + lam₂ a x) (H₁.twist y) -
            lam₂ (lam₁ y a) (H₁.twist x) - H₁.mul (H₁.twist x) (ρ₂ a y)) ∧
        ∀ (a : A₂) (x y : A₁), lam₂ (H₂.twist a) (H₁.mul x y + H₁.mul y x) =
          -H₁.mul (H₁.twist x) (lam₂ a y) - H₁.mul (H₁.twist y) (lam₂ a x) -
            lam₂ (ρ₁ x a) (H₁.twist y) - lam₂ (ρ₁ y a) (H₁.twist x) := by
  exact Iff.rfl

/-- First algebra of a matched pair is left Hom-pre-Jacobi–Jordan. -/
theorem IsHomPreJJMatchedPair.isLeftHomPreJacobiJordan_fst {H₁ : HomAlgebra R A₁}
    {H₂ : HomAlgebra R A₂} {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂}
    {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁} (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsLeftHomPreJacobiJordan H₁ :=
  (isHomPreJJMatchedPair_iff.mp hmp).1

/-- Second algebra of a matched pair is left Hom-pre-Jacobi–Jordan. -/
theorem IsHomPreJJMatchedPair.isLeftHomPreJacobiJordan_snd {H₁ : HomAlgebra R A₁}
    {H₂ : HomAlgebra R A₂} {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂}
    {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁} (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsLeftHomPreJacobiJordan H₂ :=
  (isHomPreJJMatchedPair_iff.mp hmp).2.1

/-- First representation `(H₂.toHomModule, ρ₁, lam₁)` of `H₁` in a matched pair. -/
theorem IsHomPreJJMatchedPair.isHomPreJJRepr_fst {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsHomPreJJRepr H₁ H₂.toHomModule ρ₁ lam₁ :=
  (isHomPreJJMatchedPair_iff.mp hmp).2.2.1

/-- Second representation `(H₁.toHomModule, ρ₂, lam₂)` of `H₂` in a matched pair. -/
theorem IsHomPreJJMatchedPair.isHomPreJJRepr_snd {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsHomPreJJRepr H₂ H₁.toHomModule ρ₂ lam₂ :=
  (isHomPreJJMatchedPair_iff.mp hmp).2.2.2.1

/-- Swapping the two components of a matched pair preserves `IsHomPreJJMatchedPair`. -/
theorem IsHomPreJJMatchedPair.symm {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsHomPreJJMatchedPair H₂ H₁ ρ₂ lam₂ ρ₁ lam₁ := by
  obtain ⟨h1, h2, hr1, hr2, m1, m2, m3, m4⟩ := isHomPreJJMatchedPair_iff.mp hmp
  exact isHomPreJJMatchedPair_iff.mpr ⟨h2, h1, hr2, hr1, m3, m4, m1, m2⟩

/-- Bicrossed product $R$-bilinear multiplication on `A₁ × A₂` (``). -/
def preJJBicrossedMul (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) where
  toFun p :=
    { toFun := fun q ↦
        (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + lam₂ q.2 p.1,
          H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + lam₁ q.1 p.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp; abel) (by simp; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp; abel) (by simp; abel)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add])

/-- Definitional unfolding of `preJJBicrossedMul`. -/
theorem preJJBicrossedMul_def (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) (p q : A₁ × A₂) :
    preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ p q =
      (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + lam₂ q.2 p.1,
        H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + lam₁ q.1 p.2) := by
  rfl

/-- Evaluation of `preJJBicrossedMul`. -/
@[simp, grind =]
theorem preJJBicrossedMul_apply (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) (p q : A₁ × A₂) :
    preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ p q =
      (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + lam₂ q.2 p.1,
        H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + lam₁ q.1 p.2) := by
  rfl

/-- Multiplicativity of `H₁.toHomModule.prod H₂.toHomModule` with respect to
`preJJBicrossedMul` holds iff all four actions intertwine the twist maps. -/
theorem preJJBicrossedMul_multiplicative_iff (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) :
    (∀ p q : A₁ × A₂,
      (H₁.toHomModule.prod H₂.toHomModule).twist (preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ p q) =
        preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
          ((H₁.toHomModule.prod H₂.toHomModule).twist p)
          ((H₁.toHomModule.prod H₂.toHomModule).twist q)) ↔
      (∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
        (∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
        (∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) ∧
        ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist := by
  refine ⟨fun hm ↦ ⟨fun x ↦ LinearMap.ext fun a ↦ by
        simpa using congrArg Prod.snd (hm (x, 0) (0, a)),
      fun x ↦ LinearMap.ext fun a ↦ by simpa using congrArg Prod.snd (hm (0, a) (x, 0)),
      fun a ↦ LinearMap.ext fun x ↦ by simpa using congrArg Prod.fst (hm (0, a) (x, 0)),
      fun a ↦ LinearMap.ext fun x ↦ by simpa using congrArg Prod.fst (hm (x, 0) (0, a))⟩,
      fun ⟨h1, h2, h3, h4⟩ p q ↦ ?_⟩
  have h1' := DFunLike.congr_fun (h1 p.1) q.2
  have h2' := DFunLike.congr_fun (h2 q.1) p.2
  have h3' := DFunLike.congr_fun (h3 p.2) q.1
  have h4' := DFunLike.congr_fun (h4 q.2) p.1
  simp only [LinearMap.comp_apply] at h1' h2' h3' h4'
  simp only [HomModule.prod_twist_apply, preJJBicrossedMul_apply, map_add, H₁.map_mul, H₂.map_mul,
    h1', h2', h3', h4']

/-- Bicrossed product multiplicative Hom-algebra on `A₁ × A₂` (``). -/
def preJJBicrossedHomAlg (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) :
    HomAlgebra R (A₁ × A₂) where
  twist := (H₁.toHomModule.prod H₂.toHomModule).twist
  mul := preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
  map_mul' := (preJJBicrossedMul_multiplicative_iff H₁ H₂ ρ₁ lam₁ ρ₂ lam₂).mpr
    ⟨hcomp₁, hcomp₂, hcomp₃, hcomp₄⟩

/-- The underlying Hom-module of `preJJBicrossedHomAlg` is
`H₁.toHomModule.prod H₂.toHomModule`. -/
@[simp, grind =]
theorem preJJBicrossedHomAlg_toHomModule (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) :
    (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄).toHomModule =
      H₁.toHomModule.prod H₂.toHomModule := by
  rfl

/-- Evaluation of the twist map of `preJJBicrossedHomAlg`. -/
@[grind =]
theorem preJJBicrossedHomAlg_twist (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) (p : A₁ × A₂) :
    (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄).twist p =
      (H₁.twist p.1, H₂.twist p.2) := by
  rfl

/-- The multiplication map of `preJJBicrossedHomAlg` is `preJJBicrossedMul`. -/
theorem preJJBicrossedHomAlg_mul (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) :
    (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄).mul =
      preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ := by
  rfl

/-- Evaluation of the multiplication of `preJJBicrossedHomAlg`. -/
@[simp, grind =]
theorem preJJBicrossedHomAlg_mul_apply (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) (p q : A₁ × A₂) :
    (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄).mul p q =
      (H₁.mul p.1 q.1 + ρ₂ p.2 q.1 + lam₂ q.2 p.1,
        H₂.mul p.2 q.2 + ρ₁ p.1 q.2 + lam₁ q.1 p.2) := by
  rfl

private lemma eq_neg_sub_sub_sub_iff {M : Type*} [AddCommGroup M] (x a b c d : M) :
    x = -a - b - c - d ↔ x + a + b + c + d = 0 := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
  constructor <;> intro h <;> (rw [← h]; abel)

private lemma bicrossed_antiHomAssoc_coord {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R B₁] [Module R B₂] (H₁ : HomAlgebra R B₁) (H₂ : HomAlgebra R B₂)
    (ρ₁ lam₁ : B₁ →ₗ[R] Module.End R B₂) (ρ₂ lam₂ : B₂ →ₗ[R] Module.End R B₁)
    (hH₁ : IsLeftHomPreJacobiJordan H₁)
    (hrep_ρ₂ : ∀ a b : B₂,
      ρ₂ (H₂.mul a b + H₂.mul b a) ∘ₗ H₁.twist =
        -(ρ₂ (H₂.twist a) ∘ₗ ρ₂ b) - ρ₂ (H₂.twist b) ∘ₗ ρ₂ a)
    (hrep_lam₂ : ∀ a b : B₂,
      lam₂ (H₂.twist b) ∘ₗ lam₂ a + lam₂ (H₂.mul a b) ∘ₗ H₁.twist =
        -(lam₂ (H₂.twist b) ∘ₗ ρ₂ a) - ρ₂ (H₂.twist a) ∘ₗ lam₂ b)
    (hm3 : ∀ (a : B₂) (x y : B₁), ρ₂ (H₂.twist a) (H₁.mul x y) =
      -ρ₂ (ρ₁ x a + lam₁ x a) (H₁.twist y) - H₁.mul (ρ₂ a x + lam₂ a x) (H₁.twist y) -
        lam₂ (lam₁ y a) (H₁.twist x) - H₁.mul (H₁.twist x) (ρ₂ a y))
    (hm4 : ∀ (a : B₂) (x y : B₁), lam₂ (H₂.twist a) (H₁.mul x y + H₁.mul y x) =
      -H₁.mul (H₁.twist x) (lam₂ a y) - H₁.mul (H₁.twist y) (lam₂ a x) -
        lam₂ (ρ₁ x a) (H₁.twist y) - lam₂ (ρ₁ y a) (H₁.twist x))
    (x y z : B₁) (a b c : B₂) :
    (H₁.mul (H₁.mul x y + ρ₂ a y + lam₂ b x) (H₁.twist z) +
        ρ₂ (H₂.mul a b + ρ₁ x b + lam₁ y a) (H₁.twist z) +
        lam₂ (H₂.twist c) (H₁.mul x y + ρ₂ a y + lam₂ b x) +
      (H₁.mul (H₁.twist x) (H₁.mul y z + ρ₂ b z + lam₂ c y) +
        ρ₂ (H₂.twist a) (H₁.mul y z + ρ₂ b z + lam₂ c y) +
        lam₂ (H₂.mul b c + ρ₁ y c + lam₁ z b) (H₁.twist x))) +
    (H₁.mul (H₁.mul y x + ρ₂ b x + lam₂ a y) (H₁.twist z) +
        ρ₂ (H₂.mul b a + ρ₁ y a + lam₁ x b) (H₁.twist z) +
        lam₂ (H₂.twist c) (H₁.mul y x + ρ₂ b x + lam₂ a y) +
      (H₁.mul (H₁.twist y) (H₁.mul x z + ρ₂ a z + lam₂ c x) +
        ρ₂ (H₂.twist b) (H₁.mul x z + ρ₂ a z + lam₂ c x) +
        lam₂ (H₂.mul a c + ρ₁ x c + lam₁ z a) (H₁.twist y))) = 0 := by
  have hA := add_eq_zero_iff_eq_neg.mpr (hH₁.antiHomAssociator_swap x y z)
  rw [antiHomAssociator_apply, antiHomAssociator_apply] at hA
  have hr := DFunLike.congr_fun (hrep_ρ₂ a b) z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    map_add, LinearMap.add_apply] at hr
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at hr
  have hlbc := DFunLike.congr_fun (hrep_lam₂ b c) x
  have hlac := DFunLike.congr_fun (hrep_lam₂ a c) y
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.neg_apply] at hlbc hlac
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at hlbc hlac
  have e3ay := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm3 a y z)
  have e3bx := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm3 b x z)
  have e4cxy := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm4 c x y)
  have hsum :
      ((H₁.mul (H₁.mul x y) (H₁.twist z) + H₁.mul (H₁.twist x) (H₁.mul y z)) +
          (H₁.mul (H₁.mul y x) (H₁.twist z) + H₁.mul (H₁.twist y) (H₁.mul x z))) +
        (ρ₂ (H₂.mul a b) (H₁.twist z) + ρ₂ (H₂.mul b a) (H₁.twist z) +
          ρ₂ (H₂.twist b) (ρ₂ a z) + ρ₂ (H₂.twist a) (ρ₂ b z)) +
        (lam₂ (H₂.twist c) (lam₂ b x) + lam₂ (H₂.mul b c) (H₁.twist x) +
          ρ₂ (H₂.twist b) (lam₂ c x) + lam₂ (H₂.twist c) (ρ₂ b x)) +
        (lam₂ (H₂.twist c) (lam₂ a y) + lam₂ (H₂.mul a c) (H₁.twist y) +
          ρ₂ (H₂.twist a) (lam₂ c y) + lam₂ (H₂.twist c) (ρ₂ a y)) +
        (ρ₂ (H₂.twist a) (H₁.mul y z) + ρ₂ (ρ₁ y a + lam₁ y a) (H₁.twist z) +
          H₁.mul (ρ₂ a y + lam₂ a y) (H₁.twist z) + lam₂ (lam₁ z a) (H₁.twist y) +
          H₁.mul (H₁.twist y) (ρ₂ a z)) +
        (ρ₂ (H₂.twist b) (H₁.mul x z) + ρ₂ (ρ₁ x b + lam₁ x b) (H₁.twist z) +
          H₁.mul (ρ₂ b x + lam₂ b x) (H₁.twist z) + lam₂ (lam₁ z b) (H₁.twist x) +
          H₁.mul (H₁.twist x) (ρ₂ b z)) +
        (lam₂ (H₂.twist c) (H₁.mul x y + H₁.mul y x) + H₁.mul (H₁.twist x) (lam₂ c y) +
          H₁.mul (H₁.twist y) (lam₂ c x) + lam₂ (ρ₁ x c) (H₁.twist y) +
          lam₂ (ρ₁ y c) (H₁.twist x)) = 0 := by
    rw [hA, hr, hlbc, hlac, e3ay, e3bx, e4cxy]; simp only [add_zero]
  rw [← hsum]
  simp only [map_add, LinearMap.add_apply]
  abel

private lemma preJJBicrossed_antiHomAssociator_iff (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁)
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) :
    (∀ p q r : A₁ × A₂,
      antiHomAssociator (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄)
          p q r =
        -antiHomAssociator
            (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄)
          q p r) ↔
      IsLeftHomPreJacobiJordan H₁ ∧ IsLeftHomPreJacobiJordan H₂ ∧
        (∀ x y : A₁, ρ₁ (H₁.mul x y + H₁.mul y x) ∘ₗ H₂.twist =
          -(ρ₁ (H₁.twist x) ∘ₗ ρ₁ y) - ρ₁ (H₁.twist y) ∘ₗ ρ₁ x) ∧
        (∀ x y : A₁, lam₁ (H₁.twist y) ∘ₗ lam₁ x + lam₁ (H₁.mul x y) ∘ₗ H₂.twist =
          -(lam₁ (H₁.twist y) ∘ₗ ρ₁ x) - ρ₁ (H₁.twist x) ∘ₗ lam₁ y) ∧
        (∀ a b : A₂, ρ₂ (H₂.mul a b + H₂.mul b a) ∘ₗ H₁.twist =
          -(ρ₂ (H₂.twist a) ∘ₗ ρ₂ b) - ρ₂ (H₂.twist b) ∘ₗ ρ₂ a) ∧
        (∀ a b : A₂, lam₂ (H₂.twist b) ∘ₗ lam₂ a + lam₂ (H₂.mul a b) ∘ₗ H₁.twist =
          -(lam₂ (H₂.twist b) ∘ₗ ρ₂ a) - ρ₂ (H₂.twist a) ∘ₗ lam₂ b) ∧
        (∀ (x : A₁) (a b : A₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
          -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
            lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b)) ∧
        (∀ (x : A₁) (a b : A₂), lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
          -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
            lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a)) ∧
        (∀ (a : A₂) (x y : A₁), ρ₂ (H₂.twist a) (H₁.mul x y) =
          -ρ₂ (ρ₁ x a + lam₁ x a) (H₁.twist y) - H₁.mul (ρ₂ a x + lam₂ a x) (H₁.twist y) -
            lam₂ (lam₁ y a) (H₁.twist x) - H₁.mul (H₁.twist x) (ρ₂ a y)) ∧
        ∀ (a : A₂) (x y : A₁), lam₂ (H₂.twist a) (H₁.mul x y + H₁.mul y x) =
          -H₁.mul (H₁.twist x) (lam₂ a y) - H₁.mul (H₁.twist y) (lam₂ a x) -
            lam₂ (ρ₁ x a) (H₁.twist y) - lam₂ (ρ₁ y a) (H₁.twist x) := by
  refine ⟨fun hpre ↦ ⟨fun x y z ↦ by
        simpa [antiHomAssociator_apply] using congrArg Prod.fst (hpre (x, 0) (y, 0) (z, 0)),
      fun a b c ↦ by
        simpa [antiHomAssociator_apply] using congrArg Prod.snd (hpre (0, a) (0, b) (0, c)),
      fun x y ↦ LinearMap.ext fun b ↦ ?_, fun x y ↦ LinearMap.ext fun a ↦ ?_,
      fun a b ↦ LinearMap.ext fun z ↦ ?_, fun a b ↦ LinearMap.ext fun x ↦ ?_,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_⟩, ?_⟩
  · have h := congrArg Prod.snd (add_eq_zero_iff_eq_neg.mpr (hpre (x, 0) (y, 0) (0, b)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply, map_add,
      LinearMap.add_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.snd (add_eq_zero_iff_eq_neg.mpr (hpre (x, 0) (0, a) (y, 0)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.fst (add_eq_zero_iff_eq_neg.mpr (hpre (0, a) (0, b) (z, 0)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply, map_add,
      LinearMap.add_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.fst (add_eq_zero_iff_eq_neg.mpr (hpre (0, a) (x, 0) (0, b)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.neg_apply]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]; abel
  · have h := congrArg Prod.snd (add_eq_zero_iff_eq_neg.mpr (hpre (0, a) (x, 0) (0, b)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h
    rw [eq_neg_sub_sub_sub_iff, ← h]; simp only [map_add, LinearMap.add_apply]; abel
  · have h := congrArg Prod.snd (add_eq_zero_iff_eq_neg.mpr (hpre (0, a) (0, b) (x, 0)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h
    rw [eq_neg_sub_sub_sub_iff, ← h]; simp only [map_add]; abel
  · have h := congrArg Prod.fst (add_eq_zero_iff_eq_neg.mpr (hpre (x, 0) (0, a) (y, 0)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero] at h
    rw [eq_neg_sub_sub_sub_iff, ← h]; simp only [map_add, LinearMap.add_apply]; abel
  · have h := congrArg Prod.fst (add_eq_zero_iff_eq_neg.mpr (hpre (x, 0) (y, 0) (0, a)))
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero] at h
    rw [eq_neg_sub_sub_sub_iff, ← h]; simp only [map_add]; abel
  · rintro ⟨hH₁, hH₂, hr1, hl1, hr2, hl2, hm1, hm2, hm3, hm4⟩ p q r
    rw [← add_eq_zero_iff_eq_neg]
    simp only [antiHomAssociator_apply, preJJBicrossedHomAlg_mul_apply,
      preJJBicrossedHomAlg_twist]
    exact Prod.ext
      (by
        rw [Prod.fst_add]
        exact bicrossed_antiHomAssoc_coord H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hH₁ hr2 hl2 hm3 hm4
          p.1 q.1 r.1 p.2 q.2 r.2)
      (by
        rw [Prod.snd_add]
        exact bicrossed_antiHomAssoc_coord H₂ H₁ ρ₂ lam₂ ρ₁ lam₁ hH₂ hr1 hl1 hm1 hm2
          p.2 q.2 r.2 p.1 q.1 r.1)

/-- Forward direction of ``: the bicrossed product of a matched pair is a left
Hom-pre-Jacobi–Jordan algebra. -/
theorem IsHomPreJJMatchedPair.bicrossed_isLeftHomPreJacobiJordan
    {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsLeftHomPreJacobiJordan (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
      hmp.isHomPreJJRepr_fst.comp_twist_left hmp.isHomPreJJRepr_fst.comp_twist_right
      hmp.isHomPreJJRepr_snd.comp_twist_left hmp.isHomPreJJRepr_snd.comp_twist_right) := by
  obtain ⟨hH₁, hH₂, hr1, hr2, hm1, hm2, hm3, hm4⟩ := isHomPreJJMatchedPair_iff.mp hmp
  exact (isLeftHomPreJacobiJordan_iff _).mpr
    ((preJJBicrossed_antiHomAssociator_iff H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
        hr1.comp_twist_left hr1.comp_twist_right hr2.comp_twist_left hr2.comp_twist_right).mpr
      ⟨hH₁, hH₂, hr1.plus_mul_comp, hr1.mul_comp_twist_right,
        hr2.plus_mul_comp, hr2.mul_comp_twist_right, hm1, hm2, hm3, hm4⟩)

/-- Theorem `` (`main.tex`, lines 869–946): `(H₁, H₂, ρ₁, lam₁, ρ₂, lam₂)` is a
matched pair of left Hom-pre-Jacobi–Jordan algebras if and only if `preJJBicrossedMul` equips
`H₁.toHomModule.prod H₂.toHomModule` with a left Hom-pre-Jacobi–Jordan algebra structure.
(The hypotheses `IsLeftHomPreJacobiJordan H₁` and `IsLeftHomPreJacobiJordan H₂` are deduced
automatically from the bicrossed product.) -/
theorem isHomPreJJMatchedPair_iff_bicrossed (H₁ : HomAlgebra R A₁) (H₂ : HomAlgebra R A₂)
    (ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂) (ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ ↔ ∃ B : HomAlgebra R (A₁ × A₂),
      B.toHomModule = H₁.toHomModule.prod H₂.toHomModule ∧
        B.mul = preJJBicrossedMul H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ ∧ IsLeftHomPreJacobiJordan B := by
  refine ⟨fun hmp ↦ ⟨preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
      hmp.isHomPreJJRepr_fst.comp_twist_left hmp.isHomPreJJRepr_fst.comp_twist_right
      hmp.isHomPreJJRepr_snd.comp_twist_left hmp.isHomPreJJRepr_snd.comp_twist_right,
      rfl, rfl, hmp.bicrossed_isLeftHomPreJacobiJordan⟩, ?_⟩
  rintro ⟨B, htw, hmul, hB⟩
  have hcomp :
      (∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
        (∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist) ∧
        (∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist) ∧
        ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist := by
    refine (preJJBicrossedMul_multiplicative_iff H₁ H₂ ρ₁ lam₁ ρ₂ lam₂).mp fun p q ↦ ?_
    have hw (z) : B.twist z = (H₁.toHomModule.prod H₂.toHomModule).twist z := by rw [htw]
    simpa only [hw, hmul] using B.map_mul p q
  have heq : B = preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
      hcomp.1 hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2 :=
    HomAlgebra.ext (congrArg HomModule.twist htw) hmul
  subst heq
  obtain ⟨hH₁, hH₂, hr1, hl1, hr2, hl2, hm1, hm2, hm3, hm4⟩ :=
    (preJJBicrossed_antiHomAssociator_iff H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
      hcomp.1 hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2).mp ((isLeftHomPreJacobiJordan_iff _).mp hB)
  exact isHomPreJJMatchedPair_iff.mpr ⟨hH₁, hH₂,
    isHomPreJJRepr_iff.mpr ⟨isHomJJRepr_iff.mpr ⟨hcomp.1, fun x y ↦ by simpa using hr1 x y⟩,
      hcomp.2.1, hl1⟩,
    isHomPreJJRepr_iff.mpr ⟨isHomJJRepr_iff.mpr ⟨hcomp.2.2.1, fun a b ↦ by simpa using hr2 a b⟩,
      hcomp.2.2.2, hl2⟩,
    hm1, hm2, hm3, hm4⟩

/-- Equivalence form of `` when twist commutation hypotheses are given. -/
theorem preJJBicrossed_isLeftHomPreJacobiJordan_iff {H₁ : HomAlgebra R A₁}
    {H₂ : HomAlgebra R A₂} {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂}
    {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hcomp₁ : ∀ x : A₁, H₂.twist ∘ₗ ρ₁ x = ρ₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₂ : ∀ x : A₁, H₂.twist ∘ₗ lam₁ x = lam₁ (H₁.twist x) ∘ₗ H₂.twist)
    (hcomp₃ : ∀ a : A₂, H₁.twist ∘ₗ ρ₂ a = ρ₂ (H₂.twist a) ∘ₗ H₁.twist)
    (hcomp₄ : ∀ a : A₂, H₁.twist ∘ₗ lam₂ a = lam₂ (H₂.twist a) ∘ₗ H₁.twist) :
    IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ ↔
      IsLeftHomPreJacobiJordan
        (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄) :=
  ⟨fun hmp ↦ hmp.bicrossed_isLeftHomPreJacobiJordan, fun hB ↦
    (isHomPreJJMatchedPair_iff_bicrossed H₁ H₂ ρ₁ lam₁ ρ₂ lam₂).mpr
      ⟨preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hcomp₁ hcomp₂ hcomp₃ hcomp₄, rfl, rfl, hB⟩⟩

/-- Any left Hom-pre-Jacobi–Jordan algebra `H` forms a matched pair
`(H, H, H.mul, H.mul.flip, 0, 0)`. -/
theorem isHomPreJJMatchedPair_self_regular_zero {A : Type*} [AddCommGroup A] [Module R A]
    {H : HomAlgebra R A} (hH : IsLeftHomPreJacobiJordan H) :
    IsHomPreJJMatchedPair H H H.mul H.mul.flip (0 : A →ₗ[R] Module.End R A)
      (0 : A →ₗ[R] Module.End R A) := by
  refine isHomPreJJMatchedPair_iff.mpr ⟨hH, hH, hH.isHomPreJJRepr_regular,
    isHomPreJJRepr_iff.mpr ⟨isHomJJRepr_iff.mpr ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩,
      fun _ ↦ by simp, fun _ _ ↦ by simp⟩,
    fun x a b ↦ ?_, fun x a b ↦ ?_, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  · have hA := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x a b)
    rw [antiHomAssociator_apply, antiHomAssociator_apply] at hA
    simp only [LinearMap.zero_apply, LinearMap.flip_apply, add_zero, map_zero, neg_zero, zero_sub,
      sub_zero]
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hA]
    simp only [map_add, LinearMap.add_apply]; abel
  · have hc := (isLeftHomPreJacobiJordan_iff_antiCommutator H).mp hH a b x
    simp only [LinearMap.flip_apply, LinearMap.zero_apply, map_zero, sub_zero]
    rw [hc]

end MatchedPairsAndBicrossed

/-! ### 2. Sub-adjacent matched pairs (`main.tex`, lines 947–990) -/

section SubAdjacentMatchedPair

variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [AddCommGroup A₂]
  [Module R A₁] [Module R A₂]

private lemma subAdjacent_mp_coord {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R B₁] [Module R B₂] (H₁ : HomAlgebra R B₁) (H₂ : HomAlgebra R B₂)
    (ρ₁ lam₁ : B₁ →ₗ[R] Module.End R B₂) (ρ₂ lam₂ : B₂ →ₗ[R] Module.End R B₁)
    (hm1 : ∀ (x : B₁) (a b : B₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
      -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
        lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b))
    (hm2 : ∀ (x : B₁) (a b : B₂), lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
      -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
        lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a))
    (x : B₁) (a b : B₂) :
    (ρ₁ + lam₁) (H₁.plus.twist x) (H₂.plus.mul a b) +
        H₂.plus.mul ((ρ₁ + lam₁) x a) (H₂.plus.twist b) +
        H₂.plus.mul ((ρ₁ + lam₁) x b) (H₂.plus.twist a) +
        (ρ₁ + lam₁) ((ρ₂ + lam₂) a x) (H₂.plus.twist b) +
        (ρ₁ + lam₁) ((ρ₂ + lam₂) b x) (H₂.plus.twist a) = 0 := by
  have e1 := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm1 x a b)
  have e1' := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm1 x b a)
  have e2 := (eq_neg_sub_sub_sub_iff _ _ _ _ _).mp (hm2 x a b)
  have hsum :
      (ρ₁ (H₁.twist x) (H₂.mul a b) + ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) +
          H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) + lam₁ (lam₂ b x) (H₂.twist a) +
          H₂.mul (H₂.twist a) (ρ₁ x b)) +
        (ρ₁ (H₁.twist x) (H₂.mul b a) + ρ₁ (ρ₂ b x + lam₂ b x) (H₂.twist a) +
          H₂.mul (ρ₁ x b + lam₁ x b) (H₂.twist a) + lam₁ (lam₂ a x) (H₂.twist b) +
          H₂.mul (H₂.twist b) (ρ₁ x a)) +
        (lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) + H₂.mul (H₂.twist a) (lam₁ x b) +
          H₂.mul (H₂.twist b) (lam₁ x a) + lam₁ (ρ₂ a x) (H₂.twist b) +
          lam₁ (ρ₂ b x) (H₂.twist a)) = 0 := by
    rw [e1, e1', e2, add_zero, add_zero]
  rw [← hsum]
  simp only [HomAlgebra.plus_twist, HomAlgebra.plus_mul_apply, LinearMap.add_apply, map_add]
  abel

/-- Proposition (`main.tex`, lines 947–990): every matched pair `(H₁, H₂, ρ₁, lam₁, ρ₂, lam₂)`
of left Hom-pre-Jacobi–Jordan algebras induces a matched pair
`(H₁.plus, H₂.plus, ρ₁ + lam₁, ρ₂ + lam₂)` of the sub-adjacent Hom-Jacobi–Jordan algebras. -/
theorem IsHomPreJJMatchedPair.toSubAdjacent {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    IsHomJJMatchedPair H₁.plus H₂.plus (ρ₁ + lam₁) (ρ₂ + lam₂) := by
  obtain ⟨hH₁, hH₂, hr1, hr2, hm1, hm2, hm3, hm4⟩ := isHomPreJJMatchedPair_iff.mp hmp
  exact isHomJJMatchedPair_iff.mpr
    ⟨hH₁.plus_isHomJacobiJordan, hH₂.plus_isHomJacobiJordan, hr1.toSubAdjacent, hr2.toSubAdjacent,
      subAdjacent_mp_coord H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ hm1 hm2,
      subAdjacent_mp_coord H₂ H₁ ρ₂ lam₂ ρ₁ lam₁ hm3 hm4⟩

/-- The plus Hom-algebra `(preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂ ...).plus` equals the
Hom-Jacobi–Jordan bicrossed product `bicrossedHomAlg H₁.plus H₂.plus (ρ₁ + lam₁) (ρ₂ + lam₂)`. -/
theorem preJJBicrossedHomAlg_plus {H₁ : HomAlgebra R A₁} {H₂ : HomAlgebra R A₂}
    {ρ₁ lam₁ : A₁ →ₗ[R] Module.End R A₂} {ρ₂ lam₂ : A₂ →ₗ[R] Module.End R A₁}
    (hmp : IsHomPreJJMatchedPair H₁ H₂ ρ₁ lam₁ ρ₂ lam₂) :
    (preJJBicrossedHomAlg H₁ H₂ ρ₁ lam₁ ρ₂ lam₂
        hmp.isHomPreJJRepr_fst.comp_twist_left hmp.isHomPreJJRepr_fst.comp_twist_right
        hmp.isHomPreJJRepr_snd.comp_twist_left hmp.isHomPreJJRepr_snd.comp_twist_right).plus =
      bicrossedHomAlg H₁.plus H₂.plus (ρ₁ + lam₁) (ρ₂ + lam₂)
        hmp.toSubAdjacent.2.2.1.1 hmp.toSubAdjacent.2.2.2.1.1 := by
  refine HomAlgebra.ext rfl (LinearMap.ext₂ fun p q ↦ Prod.ext ?_ ?_)
  · simp only [HomAlgebra.plus_mul_apply, preJJBicrossedHomAlg_mul_apply,
      bicrossedHomAlg_mul_apply, LinearMap.add_apply, Prod.fst_add]
    abel
  · simp only [HomAlgebra.plus_mul_apply, preJJBicrossedHomAlg_mul_apply,
      bicrossedHomAlg_mul_apply, LinearMap.add_apply, Prod.snd_add]
    abel

end SubAdjacentMatchedPair

/-! ### 3. Concrete non-vacuity witness on `leftPreJJHomAlg` -/

section Witness

/-- Concrete non-vacuity witness on `leftPreJJHomAlg` (`ℚ × ℚ × ℚ × ℚ`) exercising
`IsHomPreJJMatchedPair`, `preJJBicrossedHomAlg`, `IsHomPreJJMatchedPair.toSubAdjacent`,
and `bicrossedHomAlg` with nonzero cross-actions and bicrossed products. -/
theorem leftPreJJ_matchedPair_witness :
    let H := leftPreJJHomAlg
    let hmp := isHomPreJJMatchedPair_self_regular_zero leftPreJJ_witness.2.1
    let B := preJJBicrossedHomAlg H H H.mul H.mul.flip 0 0
      hmp.isHomPreJJRepr_fst.comp_twist_left hmp.isHomPreJJRepr_fst.comp_twist_right
      hmp.isHomPreJJRepr_snd.comp_twist_left hmp.isHomPreJJRepr_snd.comp_twist_right
    let BPlus := bicrossedHomAlg H.plus H.plus (H.mul + H.mul.flip) 0
      hmp.toSubAdjacent.2.2.1.1 (fun _ ↦ by simp)
    Nontrivial ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) ∧
      IsHomPreJJMatchedPair H H H.mul H.mul.flip 0 0 ∧
      IsLeftHomPreJacobiJordan B ∧
      B.twist ≠ LinearMap.id ∧
      H.mul ≠ 0 ∧ H.mul.flip ≠ 0 ∧
      (∃ p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ), (B.mul p q).1 ≠ 0 ∧ (B.mul p q).2 ≠ 0) ∧
      (∃ p q : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ), (B.mul (p.1, 0) (0, q.2)).2 ≠ 0) ∧
      IsHomJJMatchedPair H.plus H.plus (H.mul + H.mul.flip) 0 ∧
      H.mul + H.mul.flip ≠ 0 ∧
      IsHomJacobiJordan BPlus ∧
      ∃ u v : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ),
        (BPlus.mul u v).1 ≠ 0 ∧ (BPlus.mul u v).2 ≠ 0 := by
  have hmp := isHomPreJJMatchedPair_self_regular_zero leftPreJJ_witness.2.1
  have hsub : IsHomJJMatchedPair leftPreJJHomAlg.plus leftPreJJHomAlg.plus
      (leftPreJJHomAlg.mul + leftPreJJHomAlg.mul.flip) 0 := by
    simpa only [add_zero] using hmp.toSubAdjacent
  let e₀ : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 0)
  let e₁ : ℚ × ℚ × ℚ × ℚ := (0, 1, 0, 0)
  let e₂ : ℚ × ℚ × ℚ × ℚ := (0, 0, 1, 0)
  refine ⟨inferInstance, hmp, hmp.bicrossed_isLeftHomPreJacobiJordan, fun htw ↦ ?_,
    fun h0 ↦ ?_, fun h0 ↦ ?_, ⟨(e₀, e₀), (e₁, e₁), ?_, ?_⟩, ⟨(e₀, 0), (0, e₁), ?_⟩,
    hsub, fun h0 ↦ ?_, hsub.bicrossed_isHomJacobiJordan, ⟨(e₂, e₂), (e₀, e₀), ?_, ?_⟩⟩
  · have h0 := congrArg (fun p : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ) ↦ p.1.1)
      (DFunLike.congr_fun htw (e₀, 0))
    simp [e₀] at h0
  · have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1)
      (DFunLike.congr_fun (DFunLike.congr_fun h0 e₀) e₁)
    simp [e₀, e₁] at h2
  · have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1)
      (DFunLike.congr_fun (DFunLike.congr_fun h0 e₀) e₁)
    simp [e₀, e₁] at h2
  · intro h0; have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h0; simp [e₀, e₁] at h2
  · intro h0; have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h0
    simp [e₀, e₁] at h2; norm_num at h2
  · intro h0; have h2 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.1) h0; simp [e₀, e₁] at h2
  · have h3 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.2)
      (DFunLike.congr_fun (DFunLike.congr_fun h0 e₂) e₀)
    simp [e₀, e₂] at h3
  · intro h0; have h3 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.2) h0; simp [e₀, e₂] at h3
  · intro h0; have h3 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.2) h0
    simp [e₀, e₂] at h3; norm_num at h3

end Witness

end Papers.arxiv_2105_14650
