module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mafoya Landry Dassoundo, Sergei Silvestrov,
   "Nearly associative and nearly Hom-associative algebras and bialgebras", arXiv:2101.12377,
   https://arxiv.org/abs/2101.12377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2101_12377.MatchedPairs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

open scoped NonUnitalAlgEquiv

/-!
# Manin Triples of Nearly Associative Algebras

Formalization under standard Lean axioms of the first half of Section 5 (`\label{section4}`,
lines 1795–1893) of Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly
Hom-associative algebras and bialgebras* (`arXiv:2101.12377v1`).

## Main declarations

- `IsLeftInvariantForm`, `IsLeftInvariantForm.cyclic`, `IsLeftInvariantForm.regularCoadjointEquiv`,
  `NearlyBimoduleEquiv.toLeftInvariantBilinForm`,
  `exists_nondegenerate_leftInvariantForm_of_regular_coadjoint_equiv`
- `instIsNearlyAssociativeNonUnitalSubalgebra`, `ManinTriple`, `ManinTripleEquiv`,
  `stdPairingForm`, `IsStandardManinTriple`, `IsStandardManinTriple.toManinTriple`,
  `ManinTriple.exists_equiv_standard`
- `matchedPairDualBilin`, `IsStandardManinTriple.starMul_eq_matchedPairDualBilin`,
  `matchedPairDualBilinAlgEquiv`, `isStandardManinTriple_matchedPairDualBilin_iff`,
  `exists_isStandardManinTriple_iff_isNearlyMatchedPair`

## Source correspondence

- Section 5 (`\label{section4}`, lines 1795–1893 of `main.tex` in `arXiv:2101.12377v1`):
  - Def. 5.1 & Prop. 5.2 (lines 1802–1821): `IsLeftInvariantForm`, `IsLeftInvariantForm.cyclic`,
    `IsLeftInvariantForm.regularCoadjointEquiv`,
    `exists_nondegenerate_leftInvariantForm_of_regular_coadjoint_equiv`.
  - Defs. 5.3–5.4, `\label{eq:sbl}` & Prop. 5.5 (lines 1824–1861):
    `instIsNearlyAssociativeNonUnitalSubalgebra`, `ManinTriple`, `ManinTripleEquiv`,
    `stdPairingForm`, `IsStandardManinTriple`, `IsStandardManinTriple.toManinTriple`,
    `ManinTriple.exists_equiv_standard`.
  - Prop. 5.6 (`\label{Propo}`, lines 1865–1893): `matchedPairDualBilin`,
    `IsStandardManinTriple.starMul_eq_matchedPairDualBilin`, `matchedPairDualBilinAlgEquiv`,
    `isStandardManinTriple_matchedPairDualBilin_iff`,
    `exists_isStandardManinTriple_iff_isNearlyMatchedPair`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

/-! ### 1. Left-invariant bilinear forms and regular–coadjoint bimodule equivalence -/

section LeftInvariantForm
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-bilinear form `B` on a non-unital `R`-algebra `A` is left-invariant if
`B (x * y) z = B x (y * z)` for all `x, y, z : A`. -/
def IsLeftInvariantForm (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B (x * y) z = B x (y * z)
/-- Definitional unfolding of `IsLeftInvariantForm`. -/
theorem isLeftInvariantForm_def (B : LinearMap.BilinForm R A) :
    IsLeftInvariantForm B = ∀ x y z : A, B (x * y) z = B x (y * z) := rfl
@[simp, grind =] theorem isLeftInvariantForm_iff (B : LinearMap.BilinForm R A) :
    IsLeftInvariantForm B ↔ ∀ x y z : A, B (x * y) z = B x (y * z) := Iff.rfl

/-- Cyclic invariance `B (x * y) z = B y (z * x)` of a symmetric left-invariant bilinear form. -/
theorem IsLeftInvariantForm.cyclic {B : LinearMap.BilinForm R A}
    (hinv : IsLeftInvariantForm B) (hsym : B.IsSymm) (x y z : A) :
    B (x * y) z = B y (z * x) :=
  (hinv x y z).trans ((hsym.eq x (y * z)).trans (hinv y z x))
/-- Cyclic identity `B (x * y) z = B (z * x) y` for a symmetric left-invariant bilinear form. -/
theorem IsLeftInvariantForm.cyclic_symm {B : LinearMap.BilinForm R A}
    (hinv : IsLeftInvariantForm B) (hsym : B.IsSymm) (x y z : A) :
    B (x * y) z = B (z * x) y :=
  (hinv.cyclic hsym x y z).trans (hsym.eq y (z * x))
end LeftInvariantForm

section RegularCoadjointEquivForward
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A] {B : LinearMap.BilinForm K A}

/-- A nondegenerate symmetric left-invariant bilinear form `B` intertwines `leftMulOp K A` with
`dualAct (rightMulOp K A)` via `B.toDual`. -/
theorem IsLeftInvariantForm.toDual_leftMulOp
    (hB : B.Nondegenerate) (hsym : B.IsSymm) (hinv : IsLeftInvariantForm B) (x y : A) :
    B.toDual hB (leftMulOp K A x y) = dualAct (rightMulOp K A) x (B.toDual hB y) :=
  LinearMap.ext fun z ↦ hinv.cyclic hsym x y z
/-- A nondegenerate left-invariant bilinear form `B` intertwines `rightMulOp K A` with
`dualAct (leftMulOp K A)` via `B.toDual`. -/
theorem IsLeftInvariantForm.toDual_rightMulOp
    (hB : B.Nondegenerate) (hinv : IsLeftInvariantForm B) (x y : A) :
    B.toDual hB (rightMulOp K A x y) = dualAct (leftMulOp K A) x (B.toDual hB y) :=
  LinearMap.ext fun z ↦ hinv y x z
/-- If a finite-dimensional nearly associative `K`-algebra `A` admits a nondegenerate symmetric
left-invariant bilinear form `B`, then `(R*, L*, A*)` is a bimodule of `A`. -/
theorem IsLeftInvariantForm.isNearlyBimodule_coadjoint [IsNearlyAssociative A]
    (hB : B.Nondegenerate) (hsym : B.IsSymm) (hinv : IsLeftInvariantForm B) :
    IsNearlyBimodule (dualAct (rightMulOp K A)) (dualAct (leftMulOp K A)) :=
  (isNearlyBimodule_congr (B.toDual hB)
    (hinv.toDual_leftMulOp hB hsym) (hinv.toDual_rightMulOp hB)).mp (isNearlyBimodule_regular K A)
/-- Bundled equivalence between `(L, R, A)` and `(R*, L*, A*)` induced by a nondegenerate symmetric
left-invariant bilinear form `B` on a finite-dimensional nearly associative `K`-algebra `A`. -/
noncomputable def IsLeftInvariantForm.regularCoadjointEquiv [IsNearlyAssociative A]
    (hB : B.Nondegenerate) (hsym : B.IsSymm) (hinv : IsLeftInvariantForm B) :
    NearlyBimoduleEquiv (NearlyBimodule.regular K A)
      ⟨dualAct (rightMulOp K A), dualAct (leftMulOp K A),
        hinv.isNearlyBimodule_coadjoint hB hsym⟩ where
  toLinearEquiv := B.toDual hB
  map_l := hinv.toDual_leftMulOp hB hsym
  map_r := hinv.toDual_rightMulOp hB
@[simp, grind =] theorem IsLeftInvariantForm.regularCoadjointEquiv_apply [IsNearlyAssociative A]
    (hB : B.Nondegenerate) (hsym : B.IsSymm) (hinv : IsLeftInvariantForm B) (u v : A) :
    (hinv.regularCoadjointEquiv hB hsym).toLinearEquiv u v = B u v := rfl
end RegularCoadjointEquivForward

section RegularCoadjointEquivConverse
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsNearlyAssociative A]
  {hcoadj : IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A))}
  (e : NearlyBimoduleEquiv (NearlyBimodule.regular R A)
    ⟨dualAct (rightMulOp R A), dualAct (leftMulOp R A), hcoadj⟩)

/-- Bilinear form `B u v = e u v` induced by a bimodule equivalence `e` between `(L, R, A)` and
`(R*, L*, A*)`. -/
def NearlyBimoduleEquiv.toLeftInvariantBilinForm : LinearMap.BilinForm R A :=
  e.toLinearEquiv.toLinearMap
@[simp, grind =] theorem NearlyBimoduleEquiv.toLeftInvariantBilinForm_apply (u v : A) :
    e.toLeftInvariantBilinForm u v = e.toLinearEquiv u v := rfl
/-- The bilinear form induced by a bimodule equivalence between `(L, R, A)` and `(R*, L*, A*)` is
left-invariant. -/
theorem NearlyBimoduleEquiv.isLeftInvariantForm_toLeftInvariantBilinForm :
    IsLeftInvariantForm e.toLeftInvariantBilinForm :=
  fun u v w ↦ DFunLike.congr_fun (e.map_r v u) w
/-- On a projective `R`-module `A` (in particular over any field), the bilinear form induced by a
bimodule equivalence between `(L, R, A)` and `(R*, L*, A*)` is nondegenerate. -/
theorem NearlyBimoduleEquiv.nondegenerate_toLeftInvariantBilinForm [Module.Projective R A] :
    e.toLeftInvariantBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ e.toLinearEquiv.injective (LinearMap.ext fun v ↦ by simpa using hu v),
    fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff R v).mp fun φ ↦ by
      simpa using hv (e.toLinearEquiv.symm φ)⟩
/-- If `(L, R, A)` and `(R*, L*, A*)` are equivalent bimodules of a projective nearly associative
`R`-algebra `A` (in particular over any field), then `A` admits a nondegenerate left-invariant
bilinear form. -/
theorem exists_nondegenerate_leftInvariantForm_of_regular_coadjoint_equiv [Module.Projective R A]
    (hcoadj : IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)))
    (e : NearlyBimoduleEquiv (NearlyBimodule.regular R A)
      ⟨dualAct (rightMulOp R A), dualAct (leftMulOp R A), hcoadj⟩) :
    ∃ B : LinearMap.BilinForm R A, B.Nondegenerate ∧ IsLeftInvariantForm B :=
  ⟨e.toLeftInvariantBilinForm, e.nondegenerate_toLeftInvariantBilinForm,
    e.isLeftInvariantForm_toLeftInvariantBilinForm⟩
end RegularCoadjointEquivConverse

/-! ### 2. Manin triples, standard Manin triples, and classification up to isomorphism -/

/-- Every non-unital subalgebra of a nearly associative algebra inherits nearly associativity. -/
instance instIsNearlyAssociativeNonUnitalSubalgebra {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsNearlyAssociative A]
    (S : NonUnitalSubalgebra R A) : IsNearlyAssociative S where
  nearly_assoc x y z := Subtype.ext (IsNearlyAssociative.mul_mul x.1 y.1 z.1)

/-- A Manin triple `(E, A₁, A₂, B)` of nearly associative `R`-algebras consists of a nearly
associative ambient algebra `E`, a nondegenerate symmetric left-invariant bilinear form `B` on `E`,
and complementary isotropic non-unital subalgebras `A₁, A₂ ≤ E`. -/
structure ManinTriple (R E : Type*) [CommRing R] [NonUnitalNonAssocRing E] [Module R E] where
  /-- Nearly associativity of the ambient algebra `E`. -/
  isNearlyAssociative : IsNearlyAssociative E
  /-- Underlying `R`-bilinear form on `E`. -/
  B : LinearMap.BilinForm R E
  /-- Nondegeneracy of `B`. -/
  nondegenerate : B.Nondegenerate
  /-- Symmetry of `B`. -/
  isSymm : B.IsSymm
  /-- Left-invariance `B (x * y) z = B x (y * z)` of `B`. -/
  leftInvariant : IsLeftInvariantForm B
  /-- First isotropic subalgebra `A₁ ≤ E`. -/
  A₁ : NonUnitalSubalgebra R E
  /-- Second isotropic subalgebra `A₂ ≤ E`. -/
  A₂ : NonUnitalSubalgebra R E
  /-- Linear direct-sum decomposition `E = A₁ ⊕ A₂`. -/
  isCompl : IsCompl A₁.toSubmodule A₂.toSubmodule
  /-- Isotropy of `A₁` with respect to `B`. -/
  isotropic₁ : ∀ x ∈ A₁, ∀ y ∈ A₁, B x y = 0
  /-- Isotropy of `A₂` with respect to `B`. -/
  isotropic₂ : ∀ x ∈ A₂, ∀ y ∈ A₂, B x y = 0

namespace ManinTriple
variable {R E : Type*} [CommRing R] [NonUnitalNonAssocRing E] [Module R E] (M : ManinTriple R E)
/-- The first subalgebra `M.A₁` of a Manin triple is nearly associative. -/
instance instIsNearlyAssociativeA₁ : IsNearlyAssociative M.A₁ :=
  have := M.isNearlyAssociative; inferInstance
/-- The second subalgebra `M.A₂` of a Manin triple is nearly associative. -/
instance instIsNearlyAssociativeA₂ : IsNearlyAssociative M.A₂ :=
  have := M.isNearlyAssociative; inferInstance
end ManinTriple

section ManinTripleEquiv
variable {R E E' E'' : Type*} [CommRing R] [NonUnitalNonAssocRing E] [Module R E]
  [NonUnitalNonAssocRing E'] [Module R E'] [NonUnitalNonAssocRing E''] [Module R E'']

/-- Isomorphism of Manin triples `M` and `M'`: a non-unital `R`-algebra equivalence `E ≃ₙₐ[R] E'`
mapping `M.A₁` onto `M'.A₁`, mapping `M.A₂` onto `M'.A₂`, and preserving the bilinear forms. -/
@[ext]
structure ManinTripleEquiv (M : ManinTriple R E) (M' : ManinTriple R E') where
  /-- Underlying non-unital `R`-algebra isomorphism `E ≃ₙₐ[R] E'`. -/
  toAlgEquiv : E ≃ₙₐ[R] E'
  /-- Preservation of the first isotropic subalgebra. -/
  map_A₁ : M.A₁.map toAlgEquiv.toNonUnitalAlgHom = M'.A₁
  /-- Preservation of the second isotropic subalgebra. -/
  map_A₂ : M.A₂.map toAlgEquiv.toNonUnitalAlgHom = M'.A₂
  /-- Isometric preservation of the bilinear form. -/
  map_B : ∀ u v : E, M'.B (toAlgEquiv u) (toAlgEquiv v) = M.B u v

namespace ManinTripleEquiv
/-- Identity isomorphism of a Manin triple `M`. -/
def refl (M : ManinTriple R E) : ManinTripleEquiv M M where
  toAlgEquiv := NonUnitalAlgEquiv.refl R E
  map_A₁ := (by exact NonUnitalSubalgebra.map_id M.A₁)
  map_A₂ := (by exact NonUnitalSubalgebra.map_id M.A₂)
  map_B _ _ := rfl
@[simp, grind =] theorem refl_toAlgEquiv (M : ManinTriple R E) :
    (refl M).toAlgEquiv = NonUnitalAlgEquiv.refl R E := rfl
/-- Inverse of an isomorphism of Manin triples. -/
def symm {M : ManinTriple R E} {M' : ManinTriple R E'} (e : ManinTripleEquiv M M') :
    ManinTripleEquiv M' M where
  toAlgEquiv := e.toAlgEquiv.symm
  map_A₁ := (by rw [← e.map_A₁, NonUnitalSubalgebra.map_map]; ext x; simp)
  map_A₂ := (by rw [← e.map_A₂, NonUnitalSubalgebra.map_map]; ext x; simp)
  map_B u v := (by
    simpa [e.toAlgEquiv.apply_symm_apply] using
      (e.map_B (e.toAlgEquiv.symm u) (e.toAlgEquiv.symm v)).symm)
@[simp, grind =] theorem symm_toAlgEquiv {M : ManinTriple R E} {M' : ManinTriple R E'}
    (e : ManinTripleEquiv M M') : e.symm.toAlgEquiv = e.toAlgEquiv.symm := rfl
/-- Composition of isomorphisms of Manin triples. -/
def trans {M : ManinTriple R E} {M' : ManinTriple R E'} {M'' : ManinTriple R E''}
    (e₁ : ManinTripleEquiv M M') (e₂ : ManinTripleEquiv M' M'') : ManinTripleEquiv M M'' where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_A₁ := (by rw [← e₂.map_A₁, ← e₁.map_A₁, NonUnitalSubalgebra.map_map]; rfl)
  map_A₂ := (by rw [← e₂.map_A₂, ← e₁.map_A₂, NonUnitalSubalgebra.map_map]; rfl)
  map_B u v := (by simp [e₂.map_B, e₁.map_B])
@[simp, grind =] theorem trans_toAlgEquiv {M : ManinTriple R E} {M' : ManinTriple R E'}
    {M'' : ManinTriple R E''} (e₁ : ManinTripleEquiv M M') (e₂ : ManinTripleEquiv M' M'') :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := rfl
end ManinTripleEquiv
end ManinTripleEquiv

section StdPairingForm
variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
/-- Canonical symmetric pairing bilinear form `B_d((x, a), (y, b)) = a y + b x` on
`A × Module.Dual R A`. -/
def stdPairingForm : LinearMap.BilinForm R (A × Module.Dual R A) :=
  LinearMap.mk₂ R (fun p q ↦ p.2 q.1 + q.2 p.1)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [mul_add])
variable {R A}
@[simp, grind =] theorem stdPairingForm_apply (p q : A × Module.Dual R A) :
    stdPairingForm R A p q = p.2 q.1 + q.2 p.1 := rfl
/-- The canonical pairing form `stdPairingForm R A` is symmetric. -/
theorem stdPairingForm_isSymm : (stdPairingForm R A).IsSymm := ⟨fun p q ↦ add_comm (p.2 q.1) _⟩
/-- For any reflexive `R`-module `A`, `stdPairingForm R A` is nondegenerate. -/
theorem stdPairingForm_nondegenerate [Module.IsReflexive R A] :
    (stdPairingForm R A).Nondegenerate := by
  have hleft : (stdPairingForm R A).SeparatingLeft := fun ⟨x, a⟩ h ↦
    Prod.ext ((Module.bijective_dual_eval R A).injective <| LinearMap.ext fun b ↦ by
        have ha : a = 0 := LinearMap.ext fun y ↦ by simpa using h (y, 0)
        simpa [ha] using h (0, b))
      (LinearMap.ext fun y ↦ by simpa using h (y, 0))
  exact ⟨hleft, fun q hq ↦ hleft q fun p ↦ (stdPairingForm_isSymm.eq q p).trans (hq p)⟩
end StdPairingForm

section StandardManinTriple
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
  (starMul : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A))

/-- A bilinear multiplication `starMul` on `A × Module.Dual R A` forms a standard Manin triple of
nearly associative algebras for `(A, *)` and `(DualAlg μ, *)` if `A`, `DualAlg μ`, and
`BilinAlg starMul` are nearly associative, `A × {0}` and `{0} × A*` multiply via `*` and `μ`, and
`stdPairingForm R A` is left-invariant with respect to `starMul`. -/
def IsStandardManinTriple : Prop :=
  IsNearlyAssociative A ∧ IsNearlyAssociative (DualAlg μ) ∧
    IsNearlyAssociative (BilinAlg starMul) ∧
    (∀ x y : A, starMul (x, 0) (y, 0) = (x * y, 0)) ∧
    (∀ a b : Module.Dual R A, starMul (0, a) (0, b) = (0, μ a b)) ∧
    (∀ p q s : A × Module.Dual R A,
      stdPairingForm R A (starMul p q) s = stdPairingForm R A p (starMul q s))
/-- Definitional unfolding of `IsStandardManinTriple`. -/
theorem isStandardManinTriple_def :
    IsStandardManinTriple μ starMul =
      (IsNearlyAssociative A ∧ IsNearlyAssociative (DualAlg μ) ∧
        IsNearlyAssociative (BilinAlg starMul) ∧
        (∀ x y : A, starMul (x, 0) (y, 0) = (x * y, 0)) ∧
        (∀ a b : Module.Dual R A, starMul (0, a) (0, b) = (0, μ a b)) ∧
        (∀ p q s : A × Module.Dual R A,
          stdPairingForm R A (starMul p q) s = stdPairingForm R A p (starMul q s))) := rfl
@[simp, grind =] theorem isStandardManinTriple_iff :
    IsStandardManinTriple μ starMul ↔
      IsNearlyAssociative A ∧ IsNearlyAssociative (DualAlg μ) ∧
        IsNearlyAssociative (BilinAlg starMul) ∧
        (∀ x y : A, starMul (x, 0) (y, 0) = (x * y, 0)) ∧
        (∀ a b : Module.Dual R A, starMul (0, a) (0, b) = (0, μ a b)) ∧
        (∀ p q s : A × Module.Dual R A,
          stdPairingForm R A (starMul p q) s = stdPairingForm R A p (starMul q s)) := Iff.rfl

section ToManinTriple
variable [Module.IsReflexive R A] {μ starMul}

/-- Every standard Manin triple on a reflexive `R`-algebra `A` defines a bundled `ManinTriple` on
`BilinAlg starMul` with isotropic subalgebras `A × {0}` and `{0} × A*`. -/
def IsStandardManinTriple.toManinTriple (hstd : IsStandardManinTriple μ starMul) :
    ManinTriple R (BilinAlg starMul) where
  isNearlyAssociative := hstd.2.2.1
  B := LinearMap.BilinForm.congr (BilinAlg.toLinearEquiv starMul).symm (stdPairingForm R A)
  nondegenerate := (by
    exact LinearMap.BilinForm.Nondegenerate.congr
      (BilinAlg.toLinearEquiv starMul).symm stdPairingForm_nondegenerate)
  isSymm := ⟨fun p q ↦ stdPairingForm_isSymm.eq p.val q.val⟩
  leftInvariant := fun p q s ↦ hstd.2.2.2.2.2 p.val q.val s.val
  A₁ :=
    { carrier := {p : BilinAlg starMul | p.val.2 = 0}, zero_mem' := rfl
      add_mem' := fun {p q} hp hq ↦ (by change p.val.2 + q.val.2 = 0; rw [hp, hq, add_zero])
      mul_mem' := fun {p q} hp hq ↦ (by
        have hp' : p.val = (p.val.1, 0) := Prod.ext rfl hp
        have hq' : q.val = (q.val.1, 0) := Prod.ext rfl hq
        change (starMul p.val q.val).2 = 0; rw [hp', hq', hstd.2.2.2.1])
      smul_mem' := fun c {p} hp ↦ (by change c • p.val.2 = 0; rw [hp, smul_zero]) }
  A₂ :=
    { carrier := {p : BilinAlg starMul | p.val.1 = 0}, zero_mem' := rfl
      add_mem' := fun {p q} hp hq ↦ (by change p.val.1 + q.val.1 = 0; rw [hp, hq, add_zero])
      mul_mem' := fun {p q} hp hq ↦ (by
        have hp' : p.val = (0, p.val.2) := Prod.ext hp rfl
        have hq' : q.val = (0, q.val.2) := Prod.ext hq rfl
        change (starMul p.val q.val).1 = 0; rw [hp', hq', hstd.2.2.2.2.1])
      smul_mem' := fun c {p} hp ↦ (by change c • p.val.1 = 0; rw [hp, smul_zero]) }
  isCompl := (by
    refine ⟨Submodule.disjoint_def.mpr fun p hp₁ hp₂ ↦ BilinAlg.ext (Prod.ext hp₂ hp₁),
      codisjoint_iff_le_sup.mpr fun p _ ↦ ?_⟩
    rw [(BilinAlg.ext (Prod.ext (add_zero _).symm (zero_add _).symm) :
      p = (⟨(p.val.1, 0)⟩ : BilinAlg starMul) + ⟨(0, p.val.2)⟩)]
    exact Submodule.add_mem_sup (rfl : ((p.val.1, (0 : Module.Dual R A))).2 = 0)
      (rfl : (((0 : A), p.val.2)).1 = 0))
  isotropic₁ := fun p hp q hq ↦ (by
    have hp' : p.val.2 = 0 := hp; have hq' : q.val.2 = 0 := hq
    change p.val.2 q.val.1 + q.val.2 p.val.1 = 0; rw [hp', hq']; simp)
  isotropic₂ := fun p hp q hq ↦ (by
    have hp' : p.val.1 = 0 := hp; have hq' : q.val.1 = 0 := hq
    change p.val.2 q.val.1 + q.val.2 p.val.1 = 0; rw [hp', hq']; simp)
@[simp, grind =] theorem IsStandardManinTriple.toManinTriple_B_apply
    (hstd : IsStandardManinTriple μ starMul) (p q : BilinAlg starMul) :
    hstd.toManinTriple.B p q = stdPairingForm R A p.val q.val := rfl
@[simp, grind =] theorem IsStandardManinTriple.mem_toManinTriple_A₁_iff
    (hstd : IsStandardManinTriple μ starMul) (p : BilinAlg starMul) :
    p ∈ hstd.toManinTriple.A₁ ↔ p.val.2 = 0 := Iff.rfl
@[simp, grind =] theorem IsStandardManinTriple.mem_toManinTriple_A₂_iff
    (hstd : IsStandardManinTriple μ starMul) (p : BilinAlg starMul) :
    p ∈ hstd.toManinTriple.A₂ ↔ p.val.1 = 0 := Iff.rfl
end ToManinTriple
end StandardManinTriple

section EveryManinTripleIsStandard
variable {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
/-- Every finite-dimensional Manin triple of nearly associative algebras over a field `K` is
isomorphic to a standard Manin triple on `M.A₁ × Module.Dual K M.A₁`. -/
theorem ManinTriple.exists_equiv_standard (M : ManinTriple K E) :
    have : FiniteDimensional K M.A₁ := Module.Finite.equiv M.A₁.toSubmoduleEquiv
    ∃ (μ : Module.Dual K M.A₁ →ₗ[K] Module.Dual K M.A₁ →ₗ[K] Module.Dual K M.A₁)
      (starMul : (M.A₁ × Module.Dual K M.A₁) →ₗ[K] (M.A₁ × Module.Dual K M.A₁) →ₗ[K]
        (M.A₁ × Module.Dual K M.A₁))
      (hstd : IsStandardManinTriple μ starMul),
      Nonempty (ManinTripleEquiv M hstd.toManinTriple) := by
  have hfin₁ : FiniteDimensional K M.A₁ := Module.Finite.equiv M.A₁.toSubmoduleEquiv
  have hfin₂ : FiniteDimensional K M.A₂ := Module.Finite.equiv M.A₂.toSubmoduleEquiv
  have hEA : IsNearlyAssociative E := M.isNearlyAssociative
  let φ : M.A₂ →ₗ[K] Module.Dual K M.A₁ :=
    M.B.compl₁₂ M.A₂.toSubmodule.subtype M.A₁.toSubmodule.subtype
  have hφ_inj : Function.Injective φ := fun x₂ y₂ hxy ↦ by
    rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy
    refine Subtype.ext (M.nondegenerate.1 (x₂ - y₂).1 fun z ↦ ?_)
    have hz : z ∈ M.A₁.toSubmodule ⊔ M.A₂.toSubmodule := by rw [M.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁0 : M.B (x₂ - y₂).1 u₁ = 0 := DFunLike.congr_fun hxy ⟨u₁, hu₁⟩
    rw [map_add, hu₁0, M.isotropic₂ (x₂ - y₂).1 (x₂ - y₂).2 u₂ hu₂, add_zero]
  let ψ : M.A₁ →ₗ[K] Module.Dual K M.A₂ :=
    M.B.compl₁₂ M.A₁.toSubmodule.subtype M.A₂.toSubmodule.subtype
  have hψ_inj : Function.Injective ψ := fun x₁ y₁ hxy ↦ by
    rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy
    refine Subtype.ext (M.nondegenerate.1 (x₁ - y₁).1 fun z ↦ ?_)
    have hz : z ∈ M.A₁.toSubmodule ⊔ M.A₂.toSubmodule := by rw [M.isCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₂0 : M.B (x₁ - y₁).1 u₂ = 0 := DFunLike.congr_fun hxy ⟨u₂, hu₂⟩
    rw [map_add, M.isotropic₁ (x₁ - y₁).1 (x₁ - y₁).2 u₁ hu₁, hu₂0, add_zero]
  have hdim : Module.finrank K M.A₂ = Module.finrank K (Module.Dual K M.A₁) := by
    have hle₁ := LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hle₂ := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Subspace.dual_finrank_eq] at hle₁ hle₂ ⊢; exact le_antisymm hle₁ hle₂
  let φEquiv : M.A₂ ≃ₗ[K] Module.Dual K M.A₁ := φ.linearEquivOfInjective hφ_inj hdim
  have hφEquiv_apply (x₂ : M.A₂) (y₁ : M.A₁) : φEquiv x₂ y₁ = M.B x₂.1 y₁.1 := rfl
  let eLin : (M.A₁ × Module.Dual K M.A₁) ≃ₗ[K] E :=
    (M.A₁.toSubmoduleEquiv.symm.prodCongr
      (φEquiv.symm.trans M.A₂.toSubmoduleEquiv.symm)).trans
      (Submodule.prodEquivOfIsCompl M.A₁.toSubmodule M.A₂.toSubmodule M.isCompl)
  have heLin_apply (p : M.A₁ × Module.Dual K M.A₁) : eLin p = p.1.1 + (φEquiv.symm p.2).1 := rfl
  let μ : Module.Dual K M.A₁ →ₗ[K] Module.Dual K M.A₁ →ₗ[K] Module.Dual K M.A₁ :=
    LinearMap.mk₂ K (fun a b ↦ φEquiv (φEquiv.symm a * φEquiv.symm b))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
  let eDualAlg : DualAlg μ ≃ₙₐ[K] M.A₂ :=
    { toFun := fun a ↦ φEquiv.symm a.val, invFun := fun x₂ ↦ ⟨φEquiv x₂⟩
      left_inv := fun a ↦ BilinAlg.ext (φEquiv.apply_symm_apply a.val)
      right_inv := φEquiv.symm_apply_apply
      map_add' := fun a b ↦ φEquiv.symm.map_add a.val b.val
      map_smul' := fun c a ↦ φEquiv.symm.map_smul c a.val
      map_mul' := fun a b ↦ φEquiv.symm_apply_apply (φEquiv.symm a.val * φEquiv.symm b.val) }
  have hDualNA : IsNearlyAssociative (DualAlg μ) :=
    (isNearlyAssociative_algEquiv_congr eDualAlg).mpr inferInstance
  let starMul : (M.A₁ × Module.Dual K M.A₁) →ₗ[K] (M.A₁ × Module.Dual K M.A₁) →ₗ[K]
      (M.A₁ × Module.Dual K M.A₁) :=
    LinearMap.mk₂ K (fun p q ↦ eLin.symm (eLin p * eLin q))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
  let eAlg : BilinAlg starMul ≃ₙₐ[K] E :=
    { toFun := fun p ↦ eLin p.val, invFun := fun z ↦ ⟨eLin.symm z⟩
      left_inv := fun p ↦ BilinAlg.ext (eLin.symm_apply_apply p.val)
      right_inv := eLin.apply_symm_apply, map_add' := fun p q ↦ eLin.map_add p.val q.val
      map_smul' := fun c p ↦ eLin.map_smul c p.val
      map_mul' := fun p q ↦ eLin.apply_symm_apply (eLin p.val * eLin q.val) }
  have hTotalNA : IsNearlyAssociative (BilinAlg starMul) :=
    (isNearlyAssociative_algEquiv_congr eAlg).mpr hEA
  have hB_pull (p q : M.A₁ × Module.Dual K M.A₁) :
      M.B (eLin p) (eLin q) = stdPairingForm K M.A₁ p q := by
    rw [heLin_apply p, heLin_apply q]
    simp only [map_add, LinearMap.add_apply, M.isotropic₁ p.1.1 p.1.2 q.1.1 q.1.2,
      M.isotropic₂ (φEquiv.symm p.2).1 (φEquiv.symm p.2).2 (φEquiv.symm q.2).1 (φEquiv.symm q.2).2,
      zero_add, add_zero]
    have h₁ : M.B (φEquiv.symm p.2).1 q.1.1 = p.2 q.1 := by
      rw [← hφEquiv_apply, φEquiv.apply_symm_apply]
    have h₂ : M.B p.1.1 (φEquiv.symm q.2).1 = q.2 p.1 := by
      rw [M.isSymm.eq, ← hφEquiv_apply, φEquiv.apply_symm_apply]
    rw [h₁, h₂, stdPairingForm_apply, add_comm]
  have hstd : IsStandardManinTriple μ starMul := by
    refine ⟨inferInstance, hDualNA, hTotalNA, fun x y ↦ ?_, fun a b ↦ ?_, fun p q s ↦ ?_⟩
    · apply eLin.injective
      change eLin (eLin.symm (eLin (x, 0) * eLin (y, 0))) = eLin (x * y, 0)
      rw [eLin.apply_symm_apply, heLin_apply, heLin_apply, heLin_apply]; simp
    · apply eLin.injective
      change eLin (eLin.symm (eLin (0, a) * eLin (0, b))) = eLin (0, μ a b)
      rw [eLin.apply_symm_apply, heLin_apply, heLin_apply, heLin_apply]; simp [μ]
    · rw [← hB_pull, ← hB_pull]
      change M.B (eLin (eLin.symm (eLin p * eLin q))) (eLin s) =
        M.B (eLin p) (eLin (eLin.symm (eLin q * eLin s)))
      rw [eLin.apply_symm_apply, eLin.apply_symm_apply, M.leftInvariant]
  refine ⟨μ, starMul, hstd, ⟨⟨eAlg.symm, ?_, ?_, fun u v ↦ ?_⟩⟩⟩
  · ext p; simp only [NonUnitalSubalgebra.mem_map, hstd.mem_toManinTriple_A₁_iff]
    refine ⟨fun ⟨z, hz, hzp⟩ ↦ ?_, fun hp₂ ↦ ⟨p.val.1.1, p.val.1.2, ?_⟩⟩
    · have hmem : p.val.1.1 + (φEquiv.symm p.val.2).1 ∈ M.A₁.toSubmodule := by
        change eAlg p ∈ M.A₁
        rw [← hzp, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom, eAlg.apply_symm_apply]; exact hz
      have h₂mem₁ := (Submodule.add_mem_iff_right M.A₁.toSubmodule p.val.1.2).mp hmem
      have hzero : φEquiv.symm p.val.2 = 0 :=
        Subtype.ext (Submodule.disjoint_def.mp M.isCompl.disjoint _ h₂mem₁ (φEquiv.symm p.val.2).2)
      simpa using congrArg φEquiv hzero
    · exact BilinAlg.ext (eLin.injective (by
        change eLin (eLin.symm p.val.1.1) = eLin p.val
        rw [eLin.apply_symm_apply, heLin_apply]; simp [hp₂]))
  · ext p; simp only [NonUnitalSubalgebra.mem_map, hstd.mem_toManinTriple_A₂_iff]
    refine ⟨fun ⟨z, hz, hzp⟩ ↦ ?_,
      fun hp₁ ↦ ⟨(φEquiv.symm p.val.2).1, (φEquiv.symm p.val.2).2, ?_⟩⟩
    · have hmem : p.val.1.1 + (φEquiv.symm p.val.2).1 ∈ M.A₂.toSubmodule := by
        change eAlg p ∈ M.A₂
        rw [← hzp, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom, eAlg.apply_symm_apply]; exact hz
      have h₁mem₂ := (Submodule.add_mem_iff_left M.A₂.toSubmodule (φEquiv.symm p.val.2).2).mp hmem
      exact Subtype.ext (Submodule.disjoint_def.mp M.isCompl.disjoint _ p.val.1.2 h₁mem₂)
    · exact BilinAlg.ext (eLin.injective (by
        change eLin (eLin.symm (φEquiv.symm p.val.2).1) = eLin p.val
        rw [eLin.apply_symm_apply, heLin_apply]; simp [hp₁]))
  · change stdPairingForm K M.A₁ (eLin.symm u) (eLin.symm v) = M.B u v
    rw [← hB_pull, eLin.apply_symm_apply, eLin.apply_symm_apply]
end EveryManinTripleIsStandard

/-! ### 3. Equivalence between standard Manin triples and matched pairs `(A, A*)` -/

section StandardManinMatchedPair
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.IsReflexive R A]
  (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
variable (R) in
omit [IsScalarTower R A A] [SMulCommClass R A A] in
private theorem eq_zero_of_forall_dual_apply_eq_zero {x : A}
    (h : ∀ b : Module.Dual R A, b x = 0) : x = 0 :=
  (Module.bijective_dual_eval R A).injective (LinearMap.ext fun b ↦ by simpa using h b)
/-- Canonical matched-pair bilinear multiplication on `A × Module.Dual R A` induced by `(A, *)` and
`μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A`:
`((x, a), (y, b)) ↦ (x * y + R_∘*(a) y + L_∘*(b) x, μ a b + R_·*(x) b + L_·*(y) a)`. -/
noncomputable def matchedPairDualBilin :
    (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) :=
  LinearMap.mk₂ R
    (fun p q ↦ (p.1 * q.1 + dualRightOnPrimal μ p.2 q.1 + dualLeftOnPrimal μ q.2 p.1,
      μ p.2 q.2 + dualAct (rightMulOp R A) p.1 q.2 + dualAct (leftMulOp R A) q.1 p.2))
    (fun _ _ _ ↦ by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul,
        LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul,
        LinearMap.smul_apply, smul_add])
@[simp, grind =] theorem matchedPairDualBilin_apply (x y : A) (a b : Module.Dual R A) :
    matchedPairDualBilin μ (x, a) (y, b) =
      (x * y + dualRightOnPrimal μ a y + dualLeftOnPrimal μ b x,
        μ a b + dualAct (rightMulOp R A) x b + dualAct (leftMulOp R A) y a) := rfl
/-- Left-invariance of `stdPairingForm R A` with respect to `matchedPairDualBilin μ` holds
identically for every bilinear multiplication `μ` on `Module.Dual R A`. -/
theorem isLeftInvariantForm_stdPairingForm_matchedPairDualBilin (p q s : A × Module.Dual R A) :
    stdPairingForm R A (matchedPairDualBilin μ p q) s =
      stdPairingForm R A p (matchedPairDualBilin μ q s) := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases s with ⟨z, c⟩
  simp only [matchedPairDualBilin_apply, stdPairingForm_apply, LinearMap.add_apply, map_add,
    apply_dualLeftOnPrimal, apply_dualRightOnPrimal, dualAct_apply, leftMulOp_apply,
    rightMulOp_apply]; abel
/-- Uniqueness of the ambient multiplication in a standard Manin triple: any `starMul` satisfying
`IsStandardManinTriple μ starMul` equals `matchedPairDualBilin μ`. -/
theorem IsStandardManinTriple.starMul_eq_matchedPairDualBilin {μ}
    {starMul : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (hstd : IsStandardManinTriple μ starMul) : starMul = matchedPairDualBilin μ := by
  rcases hstd with ⟨_, _, _, hA, hD, hinv⟩
  have hcyc (p q s : A × Module.Dual R A) :
      stdPairingForm R A (starMul p q) s = stdPairingForm R A q (starMul s p) :=
    (hinv p q s).trans ((stdPairingForm_isSymm.eq p (starMul q s)).trans (hinv q s p))
  have hxb (x : A) (b : Module.Dual R A) :
      starMul (x, 0) (0, b) = (dualLeftOnPrimal μ b x, dualAct (rightMulOp R A) x b) := by
    apply Prod.ext
    · rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero R fun c ↦ ?_
      have hc := hinv (x, 0) (0, b) (0, c); rw [hD] at hc
      simp only [stdPairingForm_apply, map_zero, zero_add] at hc
      rw [map_sub, hc, apply_dualLeftOnPrimal, sub_self]
    · ext z; have hz := hcyc (x, 0) (0, b) (z, 0); rw [hA] at hz
      simpa [stdPairingForm_apply, dualAct_apply, rightMulOp_apply] using hz
  have hay (a : Module.Dual R A) (y : A) :
      starMul (0, a) (y, 0) = (dualRightOnPrimal μ a y, dualAct (leftMulOp R A) y a) := by
    apply Prod.ext
    · rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero R fun c ↦ ?_
      have hc := hcyc (0, a) (y, 0) (0, c); rw [hD] at hc
      simp only [stdPairingForm_apply, map_zero, zero_add] at hc
      rw [map_sub, hc, apply_dualRightOnPrimal, sub_self]
    · ext z; have hz := hinv (0, a) (y, 0) (z, 0); rw [hA] at hz
      simpa [stdPairingForm_apply, dualAct_apply, leftMulOp_apply] using hz
  refine LinearMap.ext fun ⟨x, a⟩ ↦ LinearMap.ext fun ⟨y, b⟩ ↦ ?_
  have hx : (x, a) = (x, (0 : Module.Dual R A)) + ((0 : A), a) :=
    Prod.ext (add_zero x).symm (zero_add a).symm
  have hy : (y, b) = (y, (0 : Module.Dual R A)) + ((0 : A), b) :=
    Prod.ext (add_zero y).symm (zero_add b).symm
  rw [matchedPairDualBilin_apply, hx, hy]
  simp only [map_add, LinearMap.add_apply, hA, hD, hxb, hay]
  exact Prod.ext (by simp) (by simp; abel)

/-- Explicit formula for `starMul (x, a) (y, b)` in any standard Manin triple. -/
theorem IsStandardManinTriple.starMul_apply {μ}
    {starMul : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (hstd : IsStandardManinTriple μ starMul) (x y : A) (a b : Module.Dual R A) :
    starMul (x, a) (y, b) =
      (x * y + dualRightOnPrimal μ a y + dualLeftOnPrimal μ b x,
        μ a b + dualAct (rightMulOp R A) x b + dualAct (leftMulOp R A) y a) := by
  rw [hstd.starMul_eq_matchedPairDualBilin, matchedPairDualBilin_apply]

/-- Canonical non-unital `R`-algebra isomorphism between `BilinAlg (matchedPairDualBilin μ)` and
`NearlyMatchedPairSum (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
(DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ)`. -/
noncomputable def matchedPairDualBilinAlgEquiv :
    BilinAlg (matchedPairDualBilin μ) ≃ₙₐ[R]
      NearlyMatchedPairSum (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) where
  toFun p := ⟨p.val.1, ⟨p.val.2⟩⟩; invFun q := ⟨(q.fst, q.snd.val)⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_mul' _ _ := rfl

/-- `matchedPairDualBilin μ` defines a standard Manin triple iff `(A, DualAlg μ, R_·*, L_·*,
R_∘*, L_∘*)` is a matched pair of nearly associative algebras. -/
theorem isStandardManinTriple_matchedPairDualBilin_iff :
    IsStandardManinTriple μ (matchedPairDualBilin μ) ↔
      IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) := by
  have hsum := (isNearlyAssociative_algEquiv_congr (matchedPairDualBilinAlgEquiv μ)).trans
    isNearlyAssociative_nearlyMatchedPairSum_iff
  refine ⟨fun hstd ↦ hsum.mp hstd.2.2.1, fun hmp ↦ ⟨hmp.1, hmp.2.1, hsum.mpr hmp,
    fun x y ↦ ?_, fun a b ↦ ?_, isLeftInvariantForm_stdPairingForm_matchedPairDualBilin μ⟩⟩
  · ext <;> simp
  · ext <;> simp

/-- On a reflexive `R`-algebra `A`, there exists `starMul` on `A × Module.Dual R A` forming a
standard Manin triple for `(A, *)` and `(DualAlg μ, *)` if and only if
`(A, DualAlg μ, R_·*, L_·*, R_∘*, L_∘*)` is a matched pair of nearly associative algebras. -/
theorem exists_isStandardManinTriple_iff_isNearlyMatchedPair :
    (∃ starMul, IsStandardManinTriple μ starMul) ↔
      IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) :=
  ⟨fun ⟨_, hstd⟩ ↦ (isStandardManinTriple_matchedPairDualBilin_iff μ).mp
      (hstd.starMul_eq_matchedPairDualBilin ▸ hstd),
    fun hmp ↦ ⟨matchedPairDualBilin μ, (isStandardManinTriple_matchedPairDualBilin_iff μ).mpr hmp⟩⟩
end StandardManinMatchedPair

end Papers.arxiv_2101_12377
