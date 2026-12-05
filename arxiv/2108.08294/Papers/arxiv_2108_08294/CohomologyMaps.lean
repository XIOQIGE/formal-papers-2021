module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, Yunhe Sheng, "Representations
   and cohomologies of relative Rota-Baxter Lie algebras and applications", arXiv:2108.08294,
   https://arxiv.org/abs/2108.08294, DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08294.Cohomology
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieCohomology
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Derivations, Exact Sequences of Cohomology, and the Pre-Lie Cochain Map

This module formalizes derivations on relative Rota--Baxter Lie algebras and Rota--Baxter Lie
algebras, their equivalence with 1-cocycles in the adjoint representation and with block-diagonal
derivations on the semidirect product Rota--Baxter Lie algebra, the short exact sequence of
cochain complexes relating the operator subcomplex, full relative Rota--Baxter complex, and
LieRep quotient complex together with its induced long exact sequence of cohomology and explicit
connecting map `c^n([α]) = [h_T α]`, and the cochain complex morphism `Ξ` from operator cochains
to Dzhumadil'daev pre-Lie cochains together with the induced map on cohomology, under standard
Lean axioms over an arbitrary commutative ring `R`.

## Main declarations

* `Papers.arxiv_2108_08294.RelRBDerivation`, `Papers.arxiv_2108_08294.RBDerivation`:
  derivations on a relative Rota--Baxter Lie algebra `(g, V, T)` and on a Rota--Baxter Lie
  algebra `(g, T)`.
* `Papers.arxiv_2108_08294.relRBDerivationEquivOneCocycle`: `R`-linear equivalence between
  `RelRBDerivation T` and `LinearMap.ker (dRelRBAdj T 1)`.
* `Papers.arxiv_2108_08294.semidirectRBOp`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterOp_semidirectRBOp`,
  `Papers.arxiv_2108_08294.semidirectDiagMap`,
  `Papers.arxiv_2108_08294.isRBDerivation_semidirect_iff`,
  `Papers.arxiv_2108_08294.relRBDerivationToSemidirect`,
  `Papers.arxiv_2108_08294.relRBDerivationEquivSemidirect`: characterization of derivations on
  `(g, V, T)` via block-diagonal derivations on `(SemidirectLie g V, semidirectRBOp T)`.
* `Papers.arxiv_2108_08294.opToRelRBHom`, `Papers.arxiv_2108_08294.relRBToLieRepHom`,
  `Papers.arxiv_2108_08294.cochainShortComplex`,
  `Papers.arxiv_2108_08294.cochainShortComplex_exact_deg`,
  `Papers.arxiv_2108_08294.shortExact_cochainShortComplex`,
  `Papers.arxiv_2108_08294.homology_exact₁`, `Papers.arxiv_2108_08294.homology_exact₂`,
  `Papers.arxiv_2108_08294.homology_exact₃`, `Papers.arxiv_2108_08294.connectingMap`,
  `Papers.arxiv_2108_08294.connectingMap_apply`,
  `Papers.arxiv_2108_08294.connectingMap_cyclesMk_apply`,
  `Papers.arxiv_2108_08294.connectingMap_liftCycles`: short exact sequence of cochain
  complexes, induced long exact sequence in cohomology, and `c^n([α]) = [h_T α]`.
* `Papers.arxiv_2108_08294.xiLinearMap`, `Papers.arxiv_2108_08294.xiLinearMap_apply`,
  `Papers.arxiv_2108_08294.xiLinearMap_comp_dRelRBOp`,
  `Papers.arxiv_2108_08294.xiCochainHom`, `Papers.arxiv_2108_08294.xiCohomologyMap`:
  cochain map `Ξ : C̃^•(T; ρ_h, μ) → C^•_preLie(V, W)` and induced map `Ξ_*` on cohomology.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 3.2, lines 740--900):
* Definition 3.5 (``, lines 742--760): `RelRBDerivation`, `RBDerivation`.
* Proposition 3.6 (``, lines 763--765): `relRBDerivationEquivOneCocycle`.
* Equations (767--769) and Proposition 3.7 (lines 770--794): `semidirectRBOp`,
  `isLieRotaBaxterOp_semidirectRBOp`, `isRBDerivation_semidirect_iff`,
  `relRBDerivationEquivSemidirect`.
* Theorem 3.8 (``, lines 822--841): `opToRelRBHom`, `relRBToLieRepHom`,
  `cochainShortComplex`, `shortExact_cochainShortComplex`, `homology_exact₁`, `homology_exact₂`,
  `homology_exact₃`, `connectingMap_apply`, `connectingMap_cyclesMk_apply`.
* Theorem 3.9 (lines 862--900): `xiLinearMap`, `xiLinearMap_comp_dRelRBOp`, `xiCochainHom`,
  `xiCohomologyMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open CategoryTheory LieAlgebra

/-! ### 1. Derivations on Relative Rota--Baxter and Rota--Baxter Lie Algebras -/

section Derivations

section Defs

/-- A **derivation** on a relative Rota--Baxter Lie algebra `(g, V, T)` consists of a Lie
derivation `toLieDerivation : LieDerivation R g g` and an `R`-linear map `toLinearMap : V →ₗ[R] V`
satisfying `T ∘ₗ toLinearMap = toLieDerivation.toLinearMap ∘ₗ T` and
`toLinearMap ⁅x, u⁆ = ⁅x, toLinearMap u⁆ + ⁅toLieDerivation x, u⁆`. -/
@[ext]
structure RelRBDerivation {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    (T : V →ₗ[R] g) where
  /-- The underlying Lie derivation `f_g` on `g`. -/
  toLieDerivation : LieDerivation R g g
  /-- The underlying `R`-linear map `f_V` on `V`. -/
  toLinearMap : V →ₗ[R] V
  /-- Compatibility with `T`: `T ∘ₗ toLinearMap = toLieDerivation.toLinearMap ∘ₗ T`. -/
  comp_eq : T ∘ₗ toLinearMap = toLieDerivation.toLinearMap ∘ₗ T
  /-- Module derivation identity `f_V ⁅x, u⁆ = ⁅x, f_V u⁆ + ⁅f_g x, u⁆`. -/
  map_lie' (x : g) (u : V) :
    toLinearMap ⁅x, u⁆ = ⁅x, toLinearMap u⁆ + ⁅toLieDerivation x, u⁆

namespace RelRBDerivation

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  {T : V →ₗ[R] g}

/-- Pointwise intertwining `T (D.toLinearMap u) = D.toLieDerivation (T u)`. -/
@[simp, grind =]
theorem map_apply (D : RelRBDerivation T) (u : V) :
    T (D.toLinearMap u) = D.toLieDerivation (T u) :=
  LinearMap.congr_fun D.comp_eq u

/-- Pointwise module derivation identity
`D.toLinearMap ⁅x, u⁆ = ⁅x, D.toLinearMap u⁆ + ⁅D.toLieDerivation x, u⁆`. -/
@[simp, grind =]
theorem map_lie (D : RelRBDerivation T) (x : g) (u : V) :
    D.toLinearMap ⁅x, u⁆ = ⁅x, D.toLinearMap u⁆ + ⁅D.toLieDerivation x, u⁆ :=
  D.map_lie' x u

/-- Pointwise additive commutative group structure on `RelRBDerivation T`. -/
instance instAddCommGroup : AddCommGroup (RelRBDerivation T) where
  zero := ⟨0, 0, by ext; simp, fun _ _ ↦ by simp⟩
  add D₁ D₂ := ⟨D₁.toLieDerivation + D₂.toLieDerivation, D₁.toLinearMap + D₂.toLinearMap,
    by ext u; simp, fun x u ↦ by simp [lie_add, add_lie]; abel⟩
  neg D := ⟨-D.toLieDerivation, -D.toLinearMap,
    by ext u; simp, fun x u ↦ by simp [lie_neg, neg_lie]; abel⟩
  sub D₁ D₂ := ⟨D₁.toLieDerivation - D₂.toLieDerivation, D₁.toLinearMap - D₂.toLinearMap,
    by ext u; simp, fun x u ↦ by simp [lie_sub, sub_lie]; abel⟩
  nsmul n D := ⟨n • D.toLieDerivation, n • D.toLinearMap,
    by ext u; simp [map_nsmul], fun x u ↦ by simp [lie_nsmul, nsmul_lie, smul_add]⟩
  zsmul z D := ⟨z • D.toLieDerivation, z • D.toLinearMap,
    by ext u; simp [map_zsmul], fun x u ↦ by simp [smul_add]⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n D := by
    ext x
    · exact congrArg (fun f : LieDerivation R g g ↦ f x)
        (SubNegMonoid.zsmul_succ' n D.toLieDerivation)
    · exact congrArg (fun f : V →ₗ[R] V ↦ f x)
        (SubNegMonoid.zsmul_succ' n D.toLinearMap)
  zsmul_neg' n D := by
    ext x
    · exact congrArg (fun f : LieDerivation R g g ↦ f x)
        (SubNegMonoid.zsmul_neg' n D.toLieDerivation)
    · exact congrArg (fun f : V →ₗ[R] V ↦ f x)
        (SubNegMonoid.zsmul_neg' n D.toLinearMap)
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

@[simp] theorem zero_toLieDerivation : (0 : RelRBDerivation T).toLieDerivation = 0 := by rfl
@[simp] theorem zero_toLinearMap : (0 : RelRBDerivation T).toLinearMap = 0 := by rfl
@[simp] theorem add_toLieDerivation (D₁ D₂ : RelRBDerivation T) :
    (D₁ + D₂).toLieDerivation = D₁.toLieDerivation + D₂.toLieDerivation := by rfl
@[simp] theorem add_toLinearMap (D₁ D₂ : RelRBDerivation T) :
    (D₁ + D₂).toLinearMap = D₁.toLinearMap + D₂.toLinearMap := by rfl
@[simp] theorem neg_toLieDerivation (D : RelRBDerivation T) :
    (-D).toLieDerivation = -D.toLieDerivation := by rfl
@[simp] theorem neg_toLinearMap (D : RelRBDerivation T) :
    (-D).toLinearMap = -D.toLinearMap := by rfl
@[simp] theorem sub_toLieDerivation (D₁ D₂ : RelRBDerivation T) :
    (D₁ - D₂).toLieDerivation = D₁.toLieDerivation - D₂.toLieDerivation := by rfl
@[simp] theorem sub_toLinearMap (D₁ D₂ : RelRBDerivation T) :
    (D₁ - D₂).toLinearMap = D₁.toLinearMap - D₂.toLinearMap := by rfl

/-- Pointwise `R`-module structure on `RelRBDerivation T`. -/
instance instModule : Module R (RelRBDerivation T) where
  smul r D := ⟨r • D.toLieDerivation, r • D.toLinearMap,
    by ext u; simp, fun x u ↦ by simp [lie_smul, smul_lie, smul_add]⟩
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

@[simp] theorem smul_toLieDerivation (r : R) (D : RelRBDerivation T) :
    (r • D).toLieDerivation = r • D.toLieDerivation := by rfl
@[simp] theorem smul_toLinearMap (r : R) (D : RelRBDerivation T) :
    (r • D).toLinearMap = r • D.toLinearMap := by rfl

end RelRBDerivation

/-- A **derivation** on a Rota--Baxter Lie algebra `(g, T)` is a Lie algebra derivation
`toLieDerivation : LieDerivation R g g` commuting with `T`:
`T ∘ₗ toLinearMap = toLinearMap ∘ₗ T`. -/
structure RBDerivation {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    (T : g →ₗ[R] g) extends LieDerivation R g g where
  /-- Commutation with the Rota--Baxter operator `T`. -/
  comm : T ∘ₗ toLinearMap = toLinearMap ∘ₗ T

namespace RBDerivation

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {T : g →ₗ[R] g}

/-- Function coercion for `RBDerivation T` via `toLieDerivation`. -/
instance instFunLike : FunLike (RBDerivation T) g g where
  coe D := D.toLieDerivation
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr; exact LieDerivation.coe_injective h

/-- `R`-linear map class instance for `RBDerivation T`. -/
instance instLinearMapClass : LinearMapClass (RBDerivation T) R g g where
  map_add D := D.toLinearMap.map_add'
  map_smulₛₗ D := D.toLinearMap.map_smul

/-- Extensionality for derivations on `(g, T)` by pointwise equality. -/
@[ext]
theorem ext {D₁ D₂ : RBDerivation T} (h : ∀ x : g, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext _ _ h

@[simp] theorem coe_toLieDerivation (D : RBDerivation T) : ⇑D.toLieDerivation = D := by rfl
theorem toLinearMap_apply (D : RBDerivation T) (x : g) : D.toLinearMap x = D x := by rfl

/-- Pointwise commutation `T (D x) = D (T x)`. -/
@[simp, grind =]
theorem map_apply (D : RBDerivation T) (x : g) : T (D x) = D (T x) :=
  LinearMap.congr_fun D.comm x

/-- Pointwise Leibniz identity `D ⁅x, y⁆ = ⁅x, D y⁆ + ⁅D x, y⁆`. -/
@[simp, grind =]
theorem map_lie (D : RBDerivation T) (x y : g) : D ⁅x, y⁆ = ⁅x, D y⁆ + ⁅D x, y⁆ :=
  D.toLieDerivation.apply_lie_eq_add x y

/-- Pointwise additive commutative group structure on `RBDerivation T`. -/
instance instAddCommGroup : AddCommGroup (RBDerivation T) where
  zero := ⟨0, by ext; simp⟩
  add D₁ D₂ := ⟨D₁.toLieDerivation + D₂.toLieDerivation, by ext; simp⟩
  neg D := ⟨-D.toLieDerivation, by ext; simp⟩
  sub D₁ D₂ := ⟨D₁.toLieDerivation - D₂.toLieDerivation, by ext; simp⟩
  nsmul n D := ⟨n • D.toLieDerivation, by ext; simp [map_nsmul]⟩
  zsmul z D := ⟨z • D.toLieDerivation, by ext; simp [map_zsmul]⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' n D := by
    ext x
    exact congrArg (fun f : LieDerivation R g g ↦ f x)
      (SubNegMonoid.zsmul_succ' n D.toLieDerivation)
  zsmul_neg' n D := by
    ext x
    exact congrArg (fun f : LieDerivation R g g ↦ f x)
      (SubNegMonoid.zsmul_neg' n D.toLieDerivation)
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

@[simp] theorem zero_apply (x : g) : (0 : RBDerivation T) x = 0 := by rfl
@[simp] theorem add_apply (D₁ D₂ : RBDerivation T) (x : g) : (D₁ + D₂) x = D₁ x + D₂ x := by rfl
@[simp] theorem neg_apply (D : RBDerivation T) (x : g) : (-D) x = -D x := by rfl
@[simp] theorem sub_apply (D₁ D₂ : RBDerivation T) (x : g) : (D₁ - D₂) x = D₁ x - D₂ x := by rfl
@[simp] theorem zero_toLieDerivation : (0 : RBDerivation T).toLieDerivation = 0 := by rfl
@[simp] theorem add_toLieDerivation (D₁ D₂ : RBDerivation T) :
    (D₁ + D₂).toLieDerivation = D₁.toLieDerivation + D₂.toLieDerivation := by rfl
@[simp] theorem neg_toLieDerivation (D : RBDerivation T) :
    (-D).toLieDerivation = -D.toLieDerivation := by rfl
@[simp] theorem sub_toLieDerivation (D₁ D₂ : RBDerivation T) :
    (D₁ - D₂).toLieDerivation = D₁.toLieDerivation - D₂.toLieDerivation := by rfl

/-- Pointwise `R`-module structure on `RBDerivation T`. -/
instance instModule : Module R (RBDerivation T) where
  smul r D := ⟨r • D.toLieDerivation, by ext; simp⟩
  one_smul D := by ext x; exact one_smul R (D x)
  mul_smul r s D := by ext x; exact mul_smul r s (D x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r D₁ D₂ := by ext x; exact smul_add r (D₁ x) (D₂ x)
  add_smul r s D := by ext x; exact add_smul r s (D x)
  zero_smul D := by ext x; exact zero_smul R (D x)

@[simp] theorem smul_apply (r : R) (D : RBDerivation T) (x : g) : (r • D) x = r • D x := by rfl
@[simp] theorem smul_toLieDerivation (r : R) (D : RBDerivation T) :
    (r • D).toLieDerivation = r • D.toLieDerivation := by rfl

end RBDerivation

end Defs

section AdjointOneCocycle

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  (T : V →ₗ[R] g) [IsRelRotaBaxterOp T]

/-- `R`-linear equivalence identifying derivations on a relative Rota--Baxter Lie algebra
`(g, V, T)` with 1-cocycles `LinearMap.ker (dRelRBAdj T 1)` in the adjoint representation. -/
def relRBDerivationEquivOneCocycle :
    RelRBDerivation T ≃ₗ[R] LinearMap.ker (dRelRBAdj T 1) where
  toFun D :=
    ⟨((D.toLieDerivation.toLinearMap, D.toLinearMap), 0), by
      rw [dRelRBAdj_def, mem_ker_dRelRB_one_iff_pointwise]
      refine ⟨fun x y ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_⟩
      · change ⁅x, D.toLieDerivation y⁆ - ⁅y, D.toLieDerivation x⁆ -
          D.toLieDerivation ⁅x, y⁆ = 0
        rw [D.toLieDerivation.apply_lie_eq_sub, sub_self]
      · change -adjMu R g V v (D.toLieDerivation x) + ⁅x, D.toLinearMap v⁆ -
          D.toLinearMap ⁅x, v⁆ = 0
        rw [adjMu_apply, neg_neg, D.map_lie x v]; abel
      · change -D.toLieDerivation (T v) + T (D.toLinearMap v) = 0
        rw [D.map_apply v]; abel⟩
  invFun := fun ⟨c, hc⟩ ↦
    have hc' : (∀ x y : g, ⁅x, c.1.1 y⁆ - ⁅y, c.1.1 x⁆ - c.1.1 ⁅x, y⁆ = 0) ∧
        (∀ (x : g) (v : V), -adjMu R g V v (c.1.1 x) + ⁅x, c.1.2 v⁆ - c.1.2 ⁅x, v⁆ = 0) ∧
        (∀ v : V, -c.1.1 (T v) + T (c.1.2 v) = 0) := by
      rwa [dRelRBAdj_def, mem_ker_dRelRB_one_iff_pointwise] at hc
    { toLieDerivation :=
        { toLinearMap := c.1.1
          leibniz' x y := (sub_eq_zero.mp (hc'.1 x y)).symm }
      toLinearMap := c.1.2
      comp_eq := by
        ext v
        exact eq_of_sub_eq_zero (by
          calc T (c.1.2 v) - c.1.1 (T v) = -c.1.1 (T v) + T (c.1.2 v) := by abel
            _ = 0 := hc'.2.2 v)
      map_lie' x u := by
        have hu := hc'.2.1 x u
        rw [adjMu_apply, neg_neg] at hu
        exact eq_of_sub_eq_zero (by
          calc c.1.2 ⁅x, u⁆ - (⁅x, c.1.2 u⁆ + ⁅c.1.1 x, u⁆)
              = -(⁅c.1.1 x, u⁆ + ⁅x, c.1.2 u⁆ - c.1.2 ⁅x, u⁆) := by abel
            _ = 0 := by rw [hu, neg_zero]) }
  left_inv D := by ext <;> rfl
  right_inv := fun ⟨c, _⟩ ↦ by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl rfl) (Subsingleton.elim _ _)
  map_add' D₁ D₂ := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) (Subsingleton.elim _ _)
    · ext x; simp
    · ext u; simp
  map_smul' r D := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) (Subsingleton.elim _ _)
    · ext x; simp
    · ext u; simp

/-- Evaluation of `relRBDerivationEquivOneCocycle` as a degree-`1` adjoint cochain. -/
theorem coe_relRBDerivationEquivOneCocycle (D : RelRBDerivation T) :
    (relRBDerivationEquivOneCocycle T D : relRBAdjCochain R g V 1) =
      ((D.toLieDerivation.toLinearMap, D.toLinearMap), 0) := by rfl

end AdjointOneCocycle

section SemidirectLinear

variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

/-- The linear operator `⟨x, u⟩ ↦ ⟨T u, 0⟩` on the semidirect product Lie algebra
`SemidirectLie g V`, corresponding to the block matrix `[[0, T], [0, 0]]`. -/
def semidirectRBOp (T : V →ₗ[R] g) : SemidirectLie g V →ₗ[R] SemidirectLie g V where
  toFun z := ⟨T z.snd, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `semidirectRBOp`. -/
theorem semidirectRBOp_def (T : V →ₗ[R] g) (z : SemidirectLie g V) :
    semidirectRBOp T z = ⟨T z.snd, 0⟩ := by rfl

/-- Evaluation of `semidirectRBOp T` on `z : SemidirectLie g V`. -/
@[simp, grind =] theorem semidirectRBOp_apply (T : V →ₗ[R] g) (z : SemidirectLie g V) :
    semidirectRBOp T z = ⟨T z.snd, 0⟩ := by rfl

/-- The block-diagonal `R`-linear endomorphism `⟨x, u⟩ ↦ ⟨fg x, fV u⟩` on `SemidirectLie g V`. -/
def semidirectDiagMap (fg : g →ₗ[R] g) (fV : V →ₗ[R] V) :
    SemidirectLie g V →ₗ[R] SemidirectLie g V where
  toFun z := ⟨fg z.fst, fV z.snd⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `semidirectDiagMap`. -/
theorem semidirectDiagMap_def (fg : g →ₗ[R] g) (fV : V →ₗ[R] V) (z : SemidirectLie g V) :
    semidirectDiagMap fg fV z = ⟨fg z.fst, fV z.snd⟩ := by rfl

/-- Evaluation of `semidirectDiagMap fg fV` on `z : SemidirectLie g V`. -/
@[simp, grind =] theorem semidirectDiagMap_apply (fg : g →ₗ[R] g) (fV : V →ₗ[R] V)
    (z : SemidirectLie g V) : semidirectDiagMap fg fV z = ⟨fg z.fst, fV z.snd⟩ := by rfl

end SemidirectLinear

section SemidirectCharacterization

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

/-- `semidirectRBOp T` is a weight-`0` Rota--Baxter operator on `SemidirectLie g V` whenever `T`
is a relative Rota--Baxter operator. -/
theorem isLieRotaBaxterOp_semidirectRBOp (T : V →ₗ[R] g) [hT : IsRelRotaBaxterOp T] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOp T) where
  map_lie_rotaBaxter z₁ z₂ := by
    ext
    · simp only [semidirectRBOp_apply, SemidirectLie.lie_fst, zero_smul, add_zero,
        SemidirectLie.add_snd, SemidirectLie.lie_snd, sub_zero, lie_zero, zero_sub,
        hT.map_lie_relRB, ← sub_eq_add_neg]
    · simp

/-- Typeclass instance registering `semidirectRBOp T` as a weight-`0` Rota--Baxter operator on
`SemidirectLie g V`. -/
instance instIsLieRotaBaxterOpSemidirectRBOp (T : V →ₗ[R] g) [IsRelRotaBaxterOp T] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOp T) :=
  isLieRotaBaxterOp_semidirectRBOp T

/-- `semidirectRBOp T` is a weight-`0` Rota--Baxter operator on `SemidirectLie g V` if and only if
`T` is a relative Rota--Baxter operator. -/
theorem isLieRotaBaxterOp_semidirectRBOp_iff (T : V →ₗ[R] g) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOp T) ↔ IsRelRotaBaxterOp T := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h ↦ ?_⟩
  · have huv := congrArg SemidirectLie.fst (h.map_lie_rotaBaxter ⟨0, u⟩ ⟨0, v⟩)
    simpa only [semidirectRBOp_apply, SemidirectLie.lie_fst, zero_smul, add_zero,
      SemidirectLie.add_snd, SemidirectLie.lie_snd, sub_zero, lie_zero, zero_sub,
      ← sub_eq_add_neg] using huv
  · exact @isLieRotaBaxterOp_semidirectRBOp R g V _ _ _ _ _ _ _ T h

/-- Canonical embedding of a derivation `D : RelRBDerivation T` as a block-diagonal derivation
on `(SemidirectLie g V, semidirectRBOp T)`. -/
def relRBDerivationToSemidirect (T : V →ₗ[R] g) :
    RelRBDerivation T →ₗ[R] RBDerivation (semidirectRBOp T) where
  toFun D :=
    { toLinearMap := semidirectDiagMap D.toLieDerivation.toLinearMap D.toLinearMap
      leibniz' z₁ z₂ := by
        ext
        · exact D.toLieDerivation.apply_lie_eq_sub z₁.fst z₂.fst
        · simp only [semidirectDiagMap_apply, SemidirectLie.lie_snd, SemidirectLie.sub_snd,
            SemidirectLie.lie_fst, LieDerivation.coeFn_coe, map_sub, D.map_lie]
          abel
      comm := by
        ext z
        · exact D.map_apply z.snd
        · simp }
  map_add' D₁ D₂ := by
    refine RBDerivation.ext fun z ↦ ?_
    rw [RBDerivation.add_apply]
    change semidirectDiagMap (D₁ + D₂).toLieDerivation.toLinearMap (D₁ + D₂).toLinearMap z =
      semidirectDiagMap D₁.toLieDerivation.toLinearMap D₁.toLinearMap z +
        semidirectDiagMap D₂.toLieDerivation.toLinearMap D₂.toLinearMap z
    ext <;> simp
  map_smul' r D := by
    refine RBDerivation.ext fun z ↦ ?_
    rw [RingHom.id_apply, RBDerivation.smul_apply]
    change semidirectDiagMap (r • D).toLieDerivation.toLinearMap (r • D).toLinearMap z =
      r • semidirectDiagMap D.toLieDerivation.toLinearMap D.toLinearMap z
    ext <;> simp

/-- Pointwise evaluation of `relRBDerivationToSemidirect`. -/
@[simp, grind =] theorem relRBDerivationToSemidirect_apply (T : V →ₗ[R] g) (D : RelRBDerivation T)
    (z : SemidirectLie g V) :
    relRBDerivationToSemidirect T D z = ⟨D.toLieDerivation z.fst, D.toLinearMap z.snd⟩ := by rfl

/-- Underlying linear map of `relRBDerivationToSemidirect T D`. -/
@[simp] theorem relRBDerivationToSemidirect_toLinearMap (T : V →ₗ[R] g) (D : RelRBDerivation T) :
    (relRBDerivationToSemidirect T D).toLinearMap =
      semidirectDiagMap D.toLieDerivation.toLinearMap D.toLinearMap := by rfl

/-- `relRBDerivationToSemidirect T` is injective. -/
theorem relRBDerivationToSemidirect_injective (T : V →ₗ[R] g) :
    Function.Injective (relRBDerivationToSemidirect T) := by
  intro D₁ D₂ h
  ext x
  · have hx := congrArg SemidirectLie.fst (RBDerivation.ext_iff.mp h ⟨x, 0⟩)
    simpa only [relRBDerivationToSemidirect_apply] using hx
  · have hx := congrArg SemidirectLie.snd (RBDerivation.ext_iff.mp h ⟨0, x⟩)
    simpa only [relRBDerivationToSemidirect_apply] using hx

/-- A pair `(fg, fV)` of `R`-linear maps defines a derivation on the relative Rota--Baxter Lie
algebra `(g, V, T)` if and only if the block-diagonal map `semidirectDiagMap fg fV` defines a
derivation on the Rota--Baxter Lie algebra `(SemidirectLie g V, semidirectRBOp T)`. -/
theorem isRBDerivation_semidirect_iff (T : V →ₗ[R] g) (fg : g →ₗ[R] g) (fV : V →ₗ[R] V) :
    (∃ D : RelRBDerivation T, D.toLieDerivation.toLinearMap = fg ∧ D.toLinearMap = fV) ↔
      (∃ D' : RBDerivation (semidirectRBOp T), D'.toLinearMap = semidirectDiagMap fg fV) := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    exact ⟨relRBDerivationToSemidirect T D, relRBDerivationToSemidirect_toLinearMap T D⟩
  · rintro ⟨D', hD'⟩
    have happ : ∀ z : SemidirectLie g V, D' z = ⟨fg z.fst, fV z.snd⟩ := fun z ↦ by
      rw [← D'.toLinearMap_apply, hD', semidirectDiagMap_apply]
    refine ⟨{
      toLieDerivation :=
        { toLinearMap := fg
          leibniz' x y := by
            have h := D'.toLieDerivation.apply_lie_eq_sub ⟨x, 0⟩ ⟨y, 0⟩
            rw [RBDerivation.coe_toLieDerivation] at h
            have h1 := congrArg SemidirectLie.fst h
            simp only [SemidirectLie.lie_fst, SemidirectLie.sub_fst, happ] at h1
            exact h1 }
      toLinearMap := fV
      comp_eq := by
        ext u
        have h1 := congrArg SemidirectLie.fst (D'.map_apply ⟨0, u⟩)
        simp only [semidirectRBOp_apply, happ] at h1
        exact h1
      map_lie' x u := by
        have h := D'.toLieDerivation.apply_lie_eq_sub ⟨x, 0⟩ ⟨0, u⟩
        rw [RBDerivation.coe_toLieDerivation] at h
        have h1 := congrArg SemidirectLie.snd h
        simp only [SemidirectLie.lie_snd, SemidirectLie.sub_snd, happ, lie_zero, sub_zero,
          zero_lie, zero_sub, sub_neg_eq_add] at h1
        exact h1 }, rfl, rfl⟩

/-- `R`-linear equivalence between `RelRBDerivation T` and the submodule of block-diagonal
derivations `LinearMap.range (relRBDerivationToSemidirect T)` on
`(SemidirectLie g V, semidirectRBOp T)`. -/
noncomputable def relRBDerivationEquivSemidirect (T : V →ₗ[R] g) :
    RelRBDerivation T ≃ₗ[R] LinearMap.range (relRBDerivationToSemidirect T) :=
  LinearEquiv.ofInjective (relRBDerivationToSemidirect T)
    (relRBDerivationToSemidirect_injective T)

end SemidirectCharacterization

end Derivations

/-! ### 2. Short Exact Sequence of Cochain Complexes and Long Exact Sequence of Cohomology -/

section ExactSequence

section DegreewiseLinear

variable (R g V h W : Type*) [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V] [AddCommGroup h] [Module R h] [AddCommGroup W] [Module R W]

/-- Degree-`n` `R`-linear inclusion `ι : relRBOpCochain R V h n →ₗ[R] relRBCochain R g V h W n`
sending `θ ↦ (0, θ)`. -/
def opToRelRBLinearMap (n : ℕ) : relRBOpCochain R V h n →ₗ[R] relRBCochain R g V h W n :=
  LinearMap.inr R (lieRepCochain R g V h W n) (relRBOpCochain R V h n)

/-- Definitional formula for `opToRelRBLinearMap`. -/
theorem opToRelRBLinearMap_def (n : ℕ) :
    opToRelRBLinearMap R g V h W n =
      LinearMap.inr R (lieRepCochain R g V h W n) (relRBOpCochain R V h n) := by
  rfl

/-- Evaluation of `opToRelRBLinearMap` on `θ`. -/
@[simp, grind =]
theorem opToRelRBLinearMap_apply (n : ℕ) (θ : relRBOpCochain R V h n) :
    opToRelRBLinearMap R g V h W n θ = (0, θ) := by
  rfl

/-- Degree-`n` `R`-linear projection
`p : relRBCochain R g V h W n →ₗ[R] lieRepCochain R g V h W n` sending `(f, θ) ↦ f`. -/
def relRBToLieRepLinearMap (n : ℕ) : relRBCochain R g V h W n →ₗ[R] lieRepCochain R g V h W n :=
  LinearMap.fst R (lieRepCochain R g V h W n) (relRBOpCochain R V h n)

/-- Definitional formula for `relRBToLieRepLinearMap`. -/
theorem relRBToLieRepLinearMap_def (n : ℕ) :
    relRBToLieRepLinearMap R g V h W n =
      LinearMap.fst R (lieRepCochain R g V h W n) (relRBOpCochain R V h n) := by
  rfl

/-- Evaluation of `relRBToLieRepLinearMap` on `c`. -/
@[simp, grind =]
theorem relRBToLieRepLinearMap_apply (n : ℕ) (c : relRBCochain R g V h W n) :
    relRBToLieRepLinearMap R g V h W n c = c.1 := by
  rfl

/-- Degreewise injectivity of `opToRelRBLinearMap`. -/
theorem opToRelRBLinearMap_injective (n : ℕ) :
    Function.Injective (opToRelRBLinearMap R g V h W n) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- Degreewise surjectivity of `relRBToLieRepLinearMap`. -/
theorem relRBToLieRepLinearMap_surjective (n : ℕ) :
    Function.Surjective (relRBToLieRepLinearMap R g V h W n) :=
  fun f ↦ ⟨(f, 0), rfl⟩

/-- Degreewise exactness of
`0 → C̃^n(T; ρ_h, μ) → C^n(g, ρ, T; ρ_h, ρ_W, μ) → C̄^n(g, ρ; ρ_h, ρ_W) → 0`
over independent universes. -/
theorem cochainShortComplex_exact_deg (n : ℕ) :
    Function.Exact (opToRelRBLinearMap R g V h W n) (relRBToLieRepLinearMap R g V h W n) :=
  fun c ↦ ⟨fun hc ↦ ⟨c.2, Prod.ext hc.symm rfl⟩, by rintro ⟨θ, rfl⟩; rfl⟩

end DegreewiseLinear

section DegreewiseChainMaps

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- `opToRelRBLinearMap` commutes with the differentials `∂` and `𝒟_R`. -/
theorem dRelRB_comp_opToRelRBLinearMap (n : ℕ) :
    (dRelRB T tau mu n).comp (opToRelRBLinearMap R g V h W n) =
      (opToRelRBLinearMap R g V h W (n + 1)).comp (dRelRBOp T tau mu n) := by
  ext θ : 1
  refine Prod.ext ?_ ?_ <;> simp

/-- `relRBToLieRepLinearMap` commutes with the differentials `𝒟_R` and `δ`. -/
theorem deltaLieRep_comp_relRBToLieRepLinearMap (n : ℕ) :
    (deltaLieRep mu n).comp (relRBToLieRepLinearMap R g V h W n) =
      (relRBToLieRepLinearMap R g V h W (n + 1)).comp (dRelRB T tau mu n) :=
  LinearMap.ext fun c ↦ by simp

/-- For any LieRep `n`-cocycle `α` (`deltaLieRep mu n α = 0`), `hMap T tau n α` is an
`(n + 1)`-cocycle in the operator subcomplex
(`dRelRBOp T tau mu (n + 1) (hMap T tau n α) = 0`). -/
theorem dRelRBOp_hMap_eq_zero_of_deltaLieRep_eq_zero (n : ℕ) (α : lieRepCochain R g V h W n)
    (hα : deltaLieRep mu n α = 0) :
    dRelRBOp T tau mu (n + 1) (hMap T tau n α) = 0 := by
  have h := dRelRBOp_hMap_add_hMap_deltaLieRep T tau mu n α
  rwa [hα, map_zero, add_zero] at h

end DegreewiseChainMaps

section HomologySequence

universe u v

variable {R : Type u} {g V h W : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- Cochain complex inclusion morphism
`ι : opCochainComplex T tau mu ⟶ cochainComplex T tau mu`. -/
noncomputable def opToRelRBHom : opCochainComplex T tau mu ⟶ cochainComplex T tau mu where
  f n := ModuleCat.ofHom (opToRelRBLinearMap R g V h W n)
  comm' := by
    rintro n _ rfl
    have hcomm :
        ModuleCat.ofHom (opToRelRBLinearMap R g V h W n) ≫
          ModuleCat.ofHom (dRelRB T tau mu n) =
        ModuleCat.ofHom (dRelRBOp T tau mu n) ≫
          ModuleCat.ofHom (opToRelRBLinearMap R g V h W (n + 1)) := by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, dRelRB_comp_opToRelRBLinearMap]
    rw [opCochainComplex_d_succ, cochainComplex_d_succ]
    exact hcomm

/-- Degree-`n` component of `opToRelRBHom`. -/
@[simp]
theorem opToRelRBHom_f (n : ℕ) :
    (opToRelRBHom T tau mu).f n = ModuleCat.ofHom (opToRelRBLinearMap R g V h W n) := by
  rfl

/-- Cochain complex projection morphism
`p : cochainComplex T tau mu ⟶ lieRepCochainComplex T tau mu`. -/
noncomputable def relRBToLieRepHom :
    cochainComplex T tau mu ⟶ lieRepCochainComplex T tau mu where
  f n := ModuleCat.ofHom (relRBToLieRepLinearMap R g V h W n)
  comm' := by
    rintro n _ rfl
    have hcomm :
        ModuleCat.ofHom (relRBToLieRepLinearMap R g V h W n) ≫
          ModuleCat.ofHom (deltaLieRep mu n) =
        ModuleCat.ofHom (dRelRB T tau mu n) ≫
          ModuleCat.ofHom (relRBToLieRepLinearMap R g V h W (n + 1)) := by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        deltaLieRep_comp_relRBToLieRepLinearMap T tau mu]
    rw [cochainComplex_d_succ, lieRepCochainComplex_d_succ]
    exact hcomm

/-- Degree-`n` component of `relRBToLieRepHom`. -/
@[simp]
theorem relRBToLieRepHom_f (n : ℕ) :
    (relRBToLieRepHom T tau mu).f n = ModuleCat.ofHom (relRBToLieRepLinearMap R g V h W n) := by
  rfl

/-- The short complex of cochain complexes
`opCochainComplex T tau mu ⟶ cochainComplex T tau mu ⟶ lieRepCochainComplex T tau mu`. -/
@[expose] noncomputable def cochainShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  ShortComplex.mk (opToRelRBHom T tau mu) (relRBToLieRepHom T tau mu) (by
    ext n : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, opToRelRBHom_f, relRBToLieRepHom_f]
    have hz :
        ModuleCat.ofHom (opToRelRBLinearMap R g V h W n) ≫
          ModuleCat.ofHom (relRBToLieRepLinearMap R g V h W n) = 0 := by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_zero]
      exact congrArg ModuleCat.ofHom
        (cochainShortComplex_exact_deg R g V h W n).linearMap_comp_eq_zero
    exact hz)

/-- `cochainShortComplex T tau mu` is a short exact sequence of cochain complexes:
`0 → C̃^•(T; ρ_h, μ) → C^•(g, ρ, T; ρ_h, ρ_W, μ) → C̄^•(g, ρ; ρ_h, ρ_W) → 0`. -/
theorem shortExact_cochainShortComplex : (cochainShortComplex T tau mu).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    apply ModuleCat.shortComplex_shortExact
    · change Function.Exact ((opToRelRBHom T tau mu).f n).hom
        ((relRBToLieRepHom T tau mu).f n).hom
      rw [opToRelRBHom_f, relRBToLieRepHom_f]
      exact cochainShortComplex_exact_deg R g V h W n
    · change Function.Injective ((opToRelRBHom T tau mu).f n).hom
      rw [opToRelRBHom_f]
      exact opToRelRBLinearMap_injective R g V h W n
    · change Function.Surjective ((relRBToLieRepHom T tau mu).f n).hom
      rw [relRBToLieRepHom_f]
      exact relRBToLieRepLinearMap_surjective R g V h W n

/-- The connecting morphism `c^n : lieRepCohomology T tau mu n ⟶ opCohomology T tau mu (n + 1)`
in the long exact sequence of cohomology. -/
noncomputable abbrev connectingMap (n : ℕ) :
    lieRepCohomology T tau mu n ⟶ opCohomology T tau mu (n + 1) :=
  (shortExact_cochainShortComplex T tau mu).δ n (n + 1) rfl

/-- Exactness of `lieRepCohomology n ⟶ opCohomology (n + 1) ⟶ cohomology (n + 1)` at
`opCohomology (n + 1)`. -/
theorem homology_exact₁ (n : ℕ) :
    (ShortComplex.mk _ _
      ((shortExact_cochainShortComplex T tau mu).δ_comp n (n + 1) rfl)).Exact :=
  (shortExact_cochainShortComplex T tau mu).homology_exact₁ n (n + 1) rfl

/-- Exactness of `opCohomology n ⟶ cohomology n ⟶ lieRepCohomology n` at `cohomology n`. -/
theorem homology_exact₂ (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (cochainShortComplex T tau mu).f n)
      (HomologicalComplex.homologyMap (cochainShortComplex T tau mu).g n)
      (by rw [← HomologicalComplex.homologyMap_comp, (cochainShortComplex T tau mu).zero,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (shortExact_cochainShortComplex T tau mu).homology_exact₂ n

/-- Exactness of `cohomology n ⟶ lieRepCohomology n ⟶ opCohomology (n + 1)` at
`lieRepCohomology n`. -/
theorem homology_exact₃ (n : ℕ) :
    (ShortComplex.mk _ _
      ((shortExact_cochainShortComplex T tau mu).comp_δ n (n + 1) rfl)).Exact :=
  (shortExact_cochainShortComplex T tau mu).homology_exact₃ n (n + 1) rfl

omit [IsRelRotaBaxterOp T] in
/-- A LieRep `n`-cocycle `α` vanishes under `(lieRepCochainComplex T tau mu).d n (n + 1)`. -/
theorem lieRepComplex_d_eq_zero_of_delta {n : ℕ} {α : lieRepCochain R g V h W n}
    (hα : deltaLieRep mu n α = 0) :
    (lieRepCochainComplex T tau mu).d n (n + 1) α = 0 := by
  rw [lieRepCochainComplex_d_succ]
  exact hα

/-- For any LieRep `n`-cocycle `α`, `hMap T tau n α` vanishes under
`(opCochainComplex T tau mu).d (n + 1) (n + 2)`. -/
theorem opComplex_d_hMap_eq_zero_of_delta {n : ℕ} {α : lieRepCochain R g V h W n}
    (hα : deltaLieRep mu n α = 0) :
    (opCochainComplex T tau mu).d (n + 1) (n + 2) (hMap T tau n α) = 0 := by
  rw [opCochainComplex_d_succ]
  exact dRelRBOp_hMap_eq_zero_of_deltaLieRep_eq_zero T tau mu n α hα

omit [IsRelRotaBaxterOp T] in
/-- Underlying cocycle equation `deltaLieRep mu n (iCycles z) = 0` for any degree-`n` cycle `z`
of `lieRepCochainComplex T tau mu`. -/
theorem delta_iCycles_eq_zero (n : ℕ) (z : (lieRepCochainComplex T tau mu).cycles n) :
    deltaLieRep mu n ((lieRepCochainComplex T tau mu).iCycles n z) = 0 := by
  have h := (lieRepCochainComplex T tau mu).iCycles_d_apply n (n + 1) z
  rwa [lieRepCochainComplex_d_succ] at h

/-- Explicit formula `c^n([z]) = [h_T z]` for the connecting homomorphism on any degree-`n` cycle
`z : (lieRepCochainComplex T tau mu).cycles n`. -/
theorem connectingMap_apply (n : ℕ) (z : (lieRepCochainComplex T tau mu).cycles n) :
    ((shortExact_cochainShortComplex T tau mu).δ n (n + 1) rfl)
        ((lieRepCochainComplex T tau mu).homologyπ n z) =
      (opCochainComplex T tau mu).homologyπ (n + 1)
        ((opCochainComplex T tau mu).moduleCatCyclesMk
          (hMap T tau n ((lieRepCochainComplex T tau mu).iCycles n z))
          (n + 2) (CochainComplex.next ℕ (n + 1))
          (opComplex_d_hMap_eq_zero_of_delta T tau mu
            (delta_iCycles_eq_zero T tau mu n z))) := by
  have hz := delta_iCycles_eq_zero T tau mu n z
  let α : lieRepCochain R g V h W n := (lieRepCochainComplex T tau mu).iCycles n z
  refine (shortExact_cochainShortComplex T tau mu).moduleCat_δ_homologyπ n (n + 1) rfl z
    ((α, 0) : relRBCochain R g V h W n) ?_ _ ?_
  · change ((relRBToLieRepHom T tau mu).f n) (α, 0) = α
    rw [relRBToLieRepHom_f]
    rfl
  · have hi :
        ((opCochainComplex T tau mu).iCycles (n + 1))
          ((opCochainComplex T tau mu).moduleCatCyclesMk (hMap T tau n α) (n + 2)
            (CochainComplex.next ℕ (n + 1)) (opComplex_d_hMap_eq_zero_of_delta T tau mu hz)) =
          hMap T tau n α :=
      (opCochainComplex T tau mu).iCycles_moduleCatCyclesMk (n + 1) _ _ _ _
    change ((opToRelRBHom T tau mu).f (n + 1))
        (((opCochainComplex T tau mu).iCycles (n + 1))
          ((opCochainComplex T tau mu).moduleCatCyclesMk (hMap T tau n α) (n + 2)
            (CochainComplex.next ℕ (n + 1)) (opComplex_d_hMap_eq_zero_of_delta T tau mu hz))) =
      ((cochainComplex T tau mu).d n (n + 1)) (α, 0)
    rw [hi, opToRelRBHom_f, cochainComplex_d_succ]
    change (0, hMap T tau n α) = dRelRB T tau mu n (α, 0)
    refine Prod.ext ?_ ?_
    · rw [dRelRB_apply_fst, hz]
    · rw [dRelRB_apply_snd, map_zero, zero_add]

/-- Explicit cocycle-element formula `c^n([α]) = [h_T α]` for any `α : lieRepCochain R g V h W n`
satisfying `deltaLieRep mu n α = 0`. -/
theorem connectingMap_cyclesMk_apply (n : ℕ) (α : lieRepCochain R g V h W n)
    (hα : deltaLieRep mu n α = 0) :
    ((shortExact_cochainShortComplex T tau mu).δ n (n + 1) rfl)
        ((lieRepCochainComplex T tau mu).homologyπ n
          ((lieRepCochainComplex T tau mu).moduleCatCyclesMk α (n + 1)
            (CochainComplex.next ℕ n) (lieRepComplex_d_eq_zero_of_delta T tau mu hα))) =
      (opCochainComplex T tau mu).homologyπ (n + 1)
        ((opCochainComplex T tau mu).moduleCatCyclesMk (hMap T tau n α) (n + 2)
          (CochainComplex.next ℕ (n + 1)) (opComplex_d_hMap_eq_zero_of_delta T tau mu hα)) := by
  rw [connectingMap_apply]
  congr 3
  exact (lieRepCochainComplex T tau mu).iCycles_moduleCatCyclesMk n α (n + 1)
    (CochainComplex.next ℕ n) (lieRepComplex_d_eq_zero_of_delta T tau mu hα)

/-- Categorical `liftCycles` form of `c^n([α]) = [h_T α]` via `ShortComplex.ShortExact.δ_eq`. -/
theorem connectingMap_liftCycles {A : ModuleCat.{v} R} (n : ℕ)
    (x₃ : A ⟶ (lieRepCochainComplex T tau mu).X n)
    (hx₃ : x₃ ≫ (lieRepCochainComplex T tau mu).d n (n + 1) = 0) :
    (lieRepCochainComplex T tau mu).liftCycles x₃ (n + 1) (CochainComplex.next ℕ n) hx₃ ≫
        (lieRepCochainComplex T tau mu).homologyπ n ≫
        (shortExact_cochainShortComplex T tau mu).δ n (n + 1) rfl =
      (opCochainComplex T tau mu).liftCycles
        (x₃ ≫ (ModuleCat.ofHom (hMap T tau n) :
          (lieRepCochainComplex T tau mu).X n ⟶ (opCochainComplex T tau mu).X (n + 1)))
        (n + 2) (CochainComplex.next ℕ (n + 1)) (by
          ext a
          have ha : deltaLieRep mu n (x₃ a) = 0 := by
            have h0 := ConcreteCategory.congr_hom hx₃ a
            rw [lieRepCochainComplex_d_succ] at h0
            exact h0
          change ((opCochainComplex T tau mu).d (n + 1) (n + 2)) (hMap T tau n (x₃ a)) = 0
          exact opComplex_d_hMap_eq_zero_of_delta T tau mu ha) ≫
        (opCochainComplex T tau mu).homologyπ (n + 1) := by
  let inlX : (lieRepCochainComplex T tau mu).X n ⟶ (cochainComplex T tau mu).X n :=
    ModuleCat.ofHom (LinearMap.inl R (lieRepCochain R g V h W n) (relRBOpCochain R V h n))
  let hMapHom : (lieRepCochainComplex T tau mu).X n ⟶ (opCochainComplex T tau mu).X (n + 1) :=
    ModuleCat.ofHom (hMap T tau n)
  exact (shortExact_cochainShortComplex T tau mu).δ_eq n (n + 1) rfl x₃ hx₃ (x₃ ≫ inlX)
    (by ext a; rfl) (x₃ ≫ hMapHom)
    (by
      ext a
      have ha : deltaLieRep mu n (x₃ a) = 0 := by
        have h0 := ConcreteCategory.congr_hom hx₃ a
        rw [lieRepCochainComplex_d_succ] at h0
        exact h0
      change ((opToRelRBHom T tau mu).f (n + 1)) (hMap T tau n (x₃ a)) =
        ((cochainComplex T tau mu).d n (n + 1)) ((x₃ a, 0) : relRBCochain R g V h W n)
      rw [opToRelRBHom_f, cochainComplex_d_succ]
      change (0, hMap T tau n (x₃ a)) = dRelRB T tau mu n (x₃ a, 0)
      refine Prod.ext ?_ ?_
      · rw [dRelRB_apply_fst, ha]
      · rw [dRelRB_apply_snd, map_zero, zero_add])
    (n + 2) (CochainComplex.next ℕ (n + 1))

end HomologySequence

end ExactSequence

/-! ### 3. Cochain Complex Homomorphism `Ξ` to Pre-Lie Cohomology -/

section PreLieMap

attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

section LinearChainMap

variable {R g V h W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private def muPullPreLie (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) :
    h →ₗ[R] (RelRBPreLie T →ₗ[R] W) where
  toFun α := (mu.flip α).comp (RelRBPreLie.ofRelRBLinearEquiv T).symm.toLinearMap
  map_add' _ _ := by ext u; simp
  map_smul' _ _ := by ext u; simp

@[simp]
private theorem muPullPreLie_apply (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) (α : h)
    (u : RelRBPreLie T) :
    muPullPreLie T mu α u = mu ((RelRBPreLie.ofRelRB T).symm u) α := by
  change mu ((RelRBPreLie.ofRelRBLinearEquiv T).symm u) α = _
  rw [RelRBPreLie.ofRelRBLinearEquiv_symm_apply]

/-- The `R`-linear cochain map
`Ξ : relRBOpCochain R V h n →ₗ[R] LeftPreLieAlgebra.preLieCochain R (RelRBPreLie T) W n`,
vanishing in degrees `0` and `1` and sending `ω` in degree `n + 2` to
`v ↦ u ↦ mu ((ofRelRB T).symm u) (ω ((ofRelRB T).symm ∘ v))`. -/
def xiLinearMap (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) :
    (n : ℕ) → relRBOpCochain R V h n →ₗ[R]
      LeftPreLieAlgebra.preLieCochain R (RelRBPreLie T) W n
  | 0 => 0
  | 1 => 0
  | _ + 2 =>
    { toFun ω :=
        (muPullPreLie T mu).compAlternatingMap
          (ω.compLinearMap (RelRBPreLie.ofRelRBLinearEquiv T).symm.toLinearMap)
      map_add' _ _ := by ext v u; simp
      map_smul' _ _ := by ext v u; simp }

/-- In degree `0`, `xiLinearMap` vanishes identically. -/
@[simp] theorem xiLinearMap_zero (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) :
    xiLinearMap T mu 0 = 0 := by rfl

/-- In degree `1`, `xiLinearMap` vanishes identically since `relRBOpCochain R V h 1 = 0`. -/
@[simp] theorem xiLinearMap_one (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) :
    xiLinearMap T mu 1 = 0 := by rfl

/-- Explicit evaluation formula for `xiLinearMap` in degrees `n + 2`:
`Ξ(ω)(v)(u) = mu ((ofRelRB T).symm u) (ω ((ofRelRB T).symm ∘ v))`. -/
theorem xiLinearMap_apply (T : V →ₗ[R] g) (mu : V →ₗ[R] h →ₗ[R] W) {n : ℕ}
    (ω : relRBOpCochain R V h (n + 2)) (v : Fin (n + 1) → RelRBPreLie T)
    (u : RelRBPreLie T) :
    xiLinearMap T mu (n + 2) ω v u =
      mu ((RelRBPreLie.ofRelRB T).symm u) (ω ((RelRBPreLie.ofRelRB T).symm ∘ v)) := by
  change muPullPreLie T mu (ω (⇑(RelRBPreLie.ofRelRBLinearEquiv T).symm.toLinearMap ∘ v)) u = _
  rw [muPullPreLie_apply]
  congr 2
  funext i
  exact RelRBPreLie.ofRelRBLinearEquiv_symm_apply (v i)

/-- Chain map identity `Ξ^{n+1} ∘ ∂^n = d_preLie^n ∘ Ξ^n` relating the relative Rota--Baxter
operator differential `dRelRBOp` and the Dzhumadil'daev pre-Lie differential `dPreLie`. -/
theorem xiLinearMap_comp_dRelRBOp [LieRingModule g h] [LieModule R g h]
    [LieRingModule g V] [LieModule R g V] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [hrep : IsRelRotaBaxterRep T tau mu] (n : ℕ) :
    (xiLinearMap T mu (n + 1)).comp (dRelRBOp T tau mu n) =
      (LeftPreLieAlgebra.dPreLie (relRBPreLieTheta W T)
        (relRBPreLieVartheta T tau mu) n).comp (xiLinearMap T mu n) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ k =>
      change (xiLinearMap T mu (k + 3)).comp (dRelRBOp T tau mu (k + 2)) =
        (LeftPreLieAlgebra.dPreLie (relRBPreLieTheta W T)
          (relRBPreLieVartheta T tau mu) (k + 2)).comp (xiLinearMap T mu (k + 2))
      refine LinearMap.ext fun ω ↦ AlternatingMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xiLinearMap_apply (n := k + 1),
        dRelRBOp_succ_apply, LeftPreLieAlgebra.dPreLie_succ_apply, map_add, map_sum, map_sum]
      set u : Fin (k + 2) → V := (RelRBPreLie.ofRelRB T).symm ∘ x
      set w : V := (RelRBPreLie.ofRelRB T).symm y
      have hrem : ∀ i : Fin (k + 2),
          (RelRBPreLie.ofRelRB T).symm ∘ i.removeNth x = i.removeNth u :=
        fun i ↦ funext fun r ↦ by simp [u, Fin.removeNth_apply]
      have hfirst :
          (∑ i : Fin (k + 2),
              (mu w) ((-1 : ℤ) ^ (i : ℕ) •
                (⁅T (u i), ω (i.removeNth u)⁆ - tau (mu (u i) (ω (i.removeNth u)))))) =
            (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
                relRBPreLieTheta W T (x i) (xiLinearMap T mu (k + 2) ω (i.removeNth x) y)) +
              (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
                relRBPreLieVartheta T tau mu y
                  (xiLinearMap T mu (k + 2) ω (i.removeNth x) (x i))) -
              (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
                xiLinearMap T mu (k + 2) ω (i.removeNth x) (x i * y)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, ← smul_add, ← smul_sub]
        congr 1
        rw [xiLinearMap_apply, xiLinearMap_apply, xiLinearMap_apply, hrem i,
          relRBPreLieTheta_apply, relRBPreLieVartheta_apply, RelRBPreLie.symm_mul]
        change mu w (⁅T (u i), ω (i.removeNth u)⁆ - tau (mu (u i) (ω (i.removeNth u)))) =
          ⁅T (u i), mu w (ω (i.removeNth u))⁆ + -mu w (tau (mu (u i) (ω (i.removeNth u)))) -
            mu ⁅T (u i), w⁆ (ω (i.removeNth u))
        rw [map_sub, hrep.map_lie_mu (T (u i)) w (ω (i.removeNth u))]
        abel
      have hsecond :
          (∑ i : Fin (k + 1),
              (mu w) (∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
                ω (Matrix.vecCons (⁅T (u i.castSucc), u j.succ⁆ -
                    ⁅T (u j.succ), u i.castSucc⁆)
                  (j.removeNth (i.castSucc.removeNth u))))) =
            ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
              xiLinearMap T mu (k + 2) ω
                (Matrix.vecCons ⁅x i.castSucc, x j.succ⁆
                  (j.removeNth (i.castSucc.removeNth x))) y := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul]
        congr 1
        rw [xiLinearMap_apply]
        congr 2
        funext r
        cases r using Fin.cases with
        | zero => simp [u, RelRBPreLie.symm_lie]
        | succ r => simp [u, Fin.removeNth_apply]
      rw [hfirst, hsecond]

/-- Pointwise form of `xiLinearMap_comp_dRelRBOp`. -/
theorem xiLinearMap_dRelRBOp_apply [LieRingModule g h] [LieModule R g h]
    [LieRingModule g V] [LieModule R g V] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (n : ℕ) (ω : relRBOpCochain R V h n) :
    xiLinearMap T mu (n + 1) (dRelRBOp T tau mu n ω) =
      LeftPreLieAlgebra.dPreLie (relRBPreLieTheta W T) (relRBPreLieVartheta T tau mu) n
        (xiLinearMap T mu n ω) :=
  LinearMap.congr_fun (xiLinearMap_comp_dRelRBOp T tau mu n) ω

end LinearChainMap

section ComplexMap

universe u v

variable {R : Type u} {g V h W : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
  [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]

/-- Cochain complex homomorphism
`Ξ : opCochainComplex T tau mu ⟶ LeftPreLieAlgebra.cochainComplex ...` from the operator
subcomplex of `T` to the Dzhumadil'daev pre-Lie cochain complex of `RelRBPreLie T` with
coefficients in `(relRBPreLieTheta W T, relRBPreLieVartheta T tau mu)`. -/
noncomputable def xiCochainHom :
    opCochainComplex T tau mu ⟶
      LeftPreLieAlgebra.cochainComplex (relRBPreLieTheta W T)
        (relRBPreLieVartheta T tau mu) where
  f n := ModuleCat.ofHom (xiLinearMap T mu n)
  comm' := by
    rintro n _ rfl
    have hcomm :
        ModuleCat.ofHom (xiLinearMap T mu n) ≫
          ModuleCat.ofHom (LeftPreLieAlgebra.dPreLie (relRBPreLieTheta W T)
            (relRBPreLieVartheta T tau mu) n) =
        ModuleCat.ofHom (dRelRBOp T tau mu n) ≫
          ModuleCat.ofHom (xiLinearMap T mu (n + 1)) := by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, xiLinearMap_comp_dRelRBOp]
    rw [opCochainComplex_d_succ, LeftPreLieAlgebra.cochainComplex_d_succ]
    exact hcomm

/-- Degree-`n` component of `xiCochainHom`. -/
@[simp]
theorem xiCochainHom_f (n : ℕ) :
    (xiCochainHom T tau mu).f n = ModuleCat.ofHom (xiLinearMap T mu n) := by
  rfl

/-- Induced morphism `Ξ_* : opCohomology T tau mu n ⟶ LeftPreLieAlgebra.cohomology ... n` from
relative Rota--Baxter operator cohomology to Dzhumadil'daev pre-Lie cohomology. -/
noncomputable def xiCohomologyMap (n : ℕ) :
    opCohomology T tau mu n ⟶
      LeftPreLieAlgebra.cohomology (relRBPreLieTheta W T)
        (relRBPreLieVartheta T tau mu) n :=
  HomologicalComplex.homologyMap (xiCochainHom T tau mu) n

/-- Definitional formula for `xiCohomologyMap`. -/
theorem xiCohomologyMap_def (n : ℕ) :
    xiCohomologyMap T tau mu n = HomologicalComplex.homologyMap (xiCochainHom T tau mu) n := by
  rfl

end ComplexMap

end PreLieMap

end Papers.arxiv_2108_08294
