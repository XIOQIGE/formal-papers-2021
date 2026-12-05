module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13950.NS3LieAlgebra
public import PaperLib.Algebra.NonAssociative.ThreeLie.Nijenhuis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nijenhuis Operators on 3-Lie Algebras (§4.1)

This module formalizes Section 4.1 (`main.tex` L945–1212) of Shuai Hou and Yunhe Sheng,
*Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950v1`),
building on the deformed 3-Lie algebra `ThreeLie.Deformed R L N` and Nijenhuis identity
`ThreeLie.IsNijenhuisOp R L N` from `PaperLib.Algebra.NonAssociative.ThreeLie.Nijenhuis`, all
under standard Lean axioms:

1. **Representation of the deformed 3-Lie algebra** (`nijenhuisRep`, `nijenhuisRep_act_apply`):
   pulling back the adjoint representation along `ThreeLie.Deformed.toHom` yields the
   representation `ρ_N(x, y)z = ⦃N x, N y, z⦄` of `g_N` on `g`.
2. **2-cocycle and twisted Rota-Baxter operator from a Nijenhuis operator** (`nijenhuisCocycle2`,
   `nijenhuisCocycle2_eq_neg_dZeroAlt3`, `isCocycle2_nijenhuisCocycle2`,
   `isTwistedRotaBaxterOp_nijenhuis_id`): recognizing `Φ` as `-d₀ Id` yields both the 2-cocycle
   property and the fact that `Id : g → g_N` is a `Φ`-twisted Rota-Baxter operator.
3. **Induced NS-3-Lie algebra** (`NijenhuisNSThreeLie`, `nijenhuisNSThreeLieRing`,
   `nijenhuisNSThreeLieAlgebra`, `subAdjacentEquivDeformed`): transporting the induced NS-3-Lie
   structure from `InducedNSThreeLie` recovers `{x, y, z} = ⦃N x, N y, z⦄`,
   `[x, y, z] = -N(⦃N x, y, z⦄ + ⦃x, N y, z⦄ + ⦃x, y, N z⦄) + N²⦃x, y, z⦄`, and sub-adjacent
   bracket `[·, ·, ·]_N`.
4. **Three-dimensional matrix example** (`matrixOpCanonicalThreeDim`, `complementaryMinor`,
   `permSignFin3`, `canonicalBasis`): explicit NS-3-Lie algebra formulas on all 27 basis triples
   of `ThreeLie.CanonicalThreeDim R` in terms of complementary `2 × 2` minors `M_{ij}` of the
   representing `3 × 3` matrix `A`.

## Main declarations

- `Papers.arxiv_2107_13950.nijenhuisRep`, `Papers.arxiv_2107_13950.nijenhuisRep_act_apply`
- `Papers.arxiv_2107_13950.nijenhuisCocycle2`,
  `Papers.arxiv_2107_13950.nijenhuisCocycle2_eq_neg_dZeroAlt3`,
  `Papers.arxiv_2107_13950.isCocycle2_nijenhuisCocycle2`,
  `Papers.arxiv_2107_13950.isTwistedRotaBaxterOp_nijenhuis_id`
- `Papers.arxiv_2107_13950.NijenhuisNSThreeLie`,
  `Papers.arxiv_2107_13950.nijenhuisNSThreeLieRing`,
  `Papers.arxiv_2107_13950.nijenhuisNSThreeLieAlgebra`,
  `Papers.arxiv_2107_13950.subAdjacentEquivDeformed`
- `Papers.arxiv_2107_13950.matrixOpCanonicalThreeDim`,
  `Papers.arxiv_2107_13950.complementaryMinor`,
  `Papers.arxiv_2107_13950.permSignFin3`,
  `Papers.arxiv_2107_13950.canonicalBasis`

## Source correspondence

- `main.tex` (§4.1, L945–1212):
  - Preliminaries L951–964 (``, ``) —
    `ThreeLie.IsNijenhuisOp`, `ThreeLie.deformedBracket`, `ThreeLie.Deformed`,
    `ThreeLie.Deformed.toHom`
  - Lemma L965 (``, ``) —
    `nijenhuisRep`, `nijenhuisRep_act_apply`
  - Theorem L992 (``, ``) —
    `nijenhuisCocycle2`, `nijenhuisCocycle2_apply`, `nijenhuisCocycle2_eq_neg_dZeroAlt3`,
    `isCocycle2_nijenhuisCocycle2`, `isTwistedRotaBaxterOp_nijenhuis_id`
  - Corollary L1101 (``, ``, ``) —
    `NijenhuisNSThreeLie`, `nijenhuisNSThreeLieRing`, `nijenhuisNSThreeLieAlgebra`,
    `NijenhuisNSThreeLie.nsCurl_val`, `NijenhuisNSThreeLie.nsBracket_val`,
    `NijenhuisNSThreeLie.courantBracket_val`, `subAdjacentEquivDeformed`
  - Example L1164–1212 — `matrixOpCanonicalThreeDim`, `complementaryMinor`, `permSignFin3`,
    `permSignFin3_eq_perm_sign`, `canonicalBasis`, `canonicalBasis_nsCurl_distinct`,
    `canonicalBasis_nsBracket_distinct`, `canonicalBasis_nsBracket_eq_zero_of_not_distinct`, and
    the repeated-index `nsCurl` formulas
-/

public section

universe u v

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

/-! ### Representation and 2-Cocycle from a Nijenhuis Operator (L965–1098) -/

/-- Representation `(L; ρ_N)` of the deformed 3-Lie algebra `ThreeLie.Deformed R L N` on `L`
given by `ρ_N(x, y)z = ⦃N x, N y, z⦄`, obtained as the pullback of `ThreeLie.Rep.adjoint R L`
along `ThreeLie.Deformed.toHom` (``, ``).
-/
def nijenhuisRep (R : Type u) (L : Type v) [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (N : L →ₗ[R] L) [hN : Fact (ThreeLie.IsNijenhuisOp R L N)] :
    ThreeLie.Rep R (ThreeLie.Deformed R L N) L :=
  (ThreeLie.Rep.adjoint R L).ofHom (ThreeLie.Deformed.toHom hN.out)

/-- Evaluation formula `ρ_N(x, y)z = ⦃N x, N y, z⦄` (``). -/
@[simp, grind =] theorem nijenhuisRep_act_apply {R : Type u} {L : Type v}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] {N : L →ₗ[R] L}
    [Fact (ThreeLie.IsNijenhuisOp R L N)] (x y : ThreeLie.Deformed R L N) (z : L) :
    (nijenhuisRep R L N).act x y z = ⦃N x.toVal, N y.toVal, z⦄ := by
  simp [nijenhuisRep]

private lemma nijenhuisCocycle_eq_neg_dZeroAlt3_aux {R : Type u} {L : Type v}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (N : L →ₗ[R] L)
    [Fact (ThreeLie.IsNijenhuisOp R L N)] (v : Fin 3 → ThreeLie.Deformed R L N) :
    -N (⦃N (v 0).toVal, (v 1).toVal, (v 2).toVal⦄ +
        ⦃(v 0).toVal, N (v 1).toVal, (v 2).toVal⦄ +
        ⦃(v 0).toVal, (v 1).toVal, N (v 2).toVal⦄) +
        N (N ⦃(v 0).toVal, (v 1).toVal, (v 2).toVal⦄) =
      (-ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (ThreeLie.Deformed.toOriginal R L N).toLinearMap) v := by
  have hneg :
      (-ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (ThreeLie.Deformed.toOriginal R L N).toLinearMap) v =
        -(ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (ThreeLie.Deformed.toOriginal R L N).toLinearMap v) := rfl
  rw [hneg, ThreeLie.Cochain.dZeroAlt3_apply]
  simp only [LinearEquiv.coe_coe, ThreeLie.Deformed.toOriginal_apply, nijenhuisRep_act_apply,
    ThreeLie.Deformed.bracket_toVal, ThreeLie.deformedBracket_def]
  rw [← ThreeLie.Ring.bracket_cycle (v 0).toVal (N (v 1).toVal) (N (v 2).toVal),
    ThreeLie.Ring.bracket_cycle (N (v 2).toVal) (N (v 0).toVal) (v 1).toVal]
  simp only [map_add]
  abel

/-- Alternating trilinear map `Φ(x, y, z) = -N(⦃N x, y, z⦄ + ⦃x, N y, z⦄ + ⦃x, y, N z⦄) +
N²⦃x, y, z⦄` on `ThreeLie.Deformed R L N` with values in `L` (``). -/
def nijenhuisCocycle2 (R : Type u) (L : Type v) [CommRing R] [ThreeLie.Ring L]
    [ThreeLie.Algebra R L] (N : L →ₗ[R] L) [Fact (ThreeLie.IsNijenhuisOp R L N)] :
    ThreeLie.Deformed R L N [⋀^Fin 3]→ₗ[R] L where
  toFun v :=
    -N (⦃N (v 0).toVal, (v 1).toVal, (v 2).toVal⦄ +
        ⦃(v 0).toVal, N (v 1).toVal, (v 2).toVal⦄ +
        ⦃(v 0).toVal, (v 1).toVal, N (v 2).toVal⦄) +
      N (N ⦃(v 0).toVal, (v 1).toVal, (v 2).toVal⦄)
  map_update_add' := by
    intro dec v i x y
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    simp only [nijenhuisCocycle_eq_neg_dZeroAlt3_aux]
    exact (-ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (ThreeLie.Deformed.toOriginal R L N).toLinearMap).map_update_add v i x y
  map_update_smul' := by
    intro dec v i r x
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    simp only [nijenhuisCocycle_eq_neg_dZeroAlt3_aux]
    exact (-ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (ThreeLie.Deformed.toOriginal R L N).toLinearMap).map_update_smul v i r x
  map_eq_zero_of_eq' v i j h hij := by
    rw [nijenhuisCocycle_eq_neg_dZeroAlt3_aux]
    exact (-ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (ThreeLie.Deformed.toOriginal R L N).toLinearMap).map_eq_zero_of_eq v h hij

/-- Pointwise evaluation formula for `nijenhuisCocycle2` (``). -/
@[simp, grind =] theorem nijenhuisCocycle2_apply {R : Type u} {L : Type v}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] {N : L →ₗ[R] L}
    [Fact (ThreeLie.IsNijenhuisOp R L N)] (v : Fin 3 → ThreeLie.Deformed R L N) :
    nijenhuisCocycle2 R L N v =
      -N (⦃N (v 0).toVal, (v 1).toVal, (v 2).toVal⦄ +
          ⦃(v 0).toVal, N (v 1).toVal, (v 2).toVal⦄ +
          ⦃(v 0).toVal, (v 1).toVal, N (v 2).toVal⦄) +
        N (N ⦃(v 0).toVal, (v 1).toVal, (v 2).toVal⦄) := by
  rfl

/-- Conceptual identification `Φ = -d₀(Id)` in `ThreeLie.Deformed R L N [⋀^Fin 3]→ₗ[R] L`. -/
theorem nijenhuisCocycle2_eq_neg_dZeroAlt3 (R : Type u) (L : Type v)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (N : L →ₗ[R] L)
    [Fact (ThreeLie.IsNijenhuisOp R L N)] :
    nijenhuisCocycle2 R L N =
      -ThreeLie.Cochain.dZeroAlt3 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (ThreeLie.Deformed.toOriginal R L N).toLinearMap := by
  ext v
  exact nijenhuisCocycle_eq_neg_dZeroAlt3_aux N v

/-- First part of Theorem ``: `nijenhuisCocycle2 R L N` is a 2-cocycle of
`ThreeLie.Deformed R L N` with coefficients in `nijenhuisRep R L N`. -/
theorem isCocycle2_nijenhuisCocycle2 (R : Type u) (L : Type v)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (N : L →ₗ[R] L)
    [Fact (ThreeLie.IsNijenhuisOp R L N)] :
    ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) := by
  rw [nijenhuisCocycle2_eq_neg_dZeroAlt3]
  exact isCocycle2_neg_dZeroAlt3 (nijenhuisRep R L N)
    (ThreeLie.Deformed.toOriginal R L N).toLinearMap

/-- Second part of Theorem ``: the identity linear map `L → g_N` is a
`nijenhuisCocycle2`-twisted Rota-Baxter operator on `ThreeLie.Deformed R L N` with respect to
`nijenhuisRep R L N`. -/
theorem isTwistedRotaBaxterOp_nijenhuis_id (R : Type u) (L : Type v)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (N : L →ₗ[R] L)
    [Fact (ThreeLie.IsNijenhuisOp R L N)] :
    IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap := by
  rw [nijenhuisCocycle2_eq_neg_dZeroAlt3]
  exact isTwistedRotaBaxterOp_symm_neg_dZeroAlt3 (nijenhuisRep R L N)
    (ThreeLie.Deformed.toOriginal R L N)

/-! ### Induced NS-3-Lie Algebra from a Nijenhuis Operator (Corollary ``) -/

/-- Single-field wrapper equipping `L` with the NS-3-Lie algebra structure induced by a
Nijenhuis operator `N : L →ₗ[R] L` (``). -/
structure NijenhuisNSThreeLie (R : Type u) (L : Type v) [CommRing R] [ThreeLie.Ring L]
    [ThreeLie.Algebra R L] (N : L →ₗ[R] L) where
  /-- Underlying element of the ambient 3-Lie algebra `L`. -/
  val : L

namespace NijenhuisNSThreeLie

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {N : L →ₗ[R] L}

/-- Extensionality for `NijenhuisNSThreeLie`. -/
@[ext] theorem ext {x y : NijenhuisNSThreeLie R L N} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `NijenhuisNSThreeLie.val` is injective. -/
theorem val_injective : Function.Injective (val : NijenhuisNSThreeLie R L N → L) :=
  fun _ _ h ↦ ext h

instance instZero : Zero (NijenhuisNSThreeLie R L N) := ⟨⟨0⟩⟩
instance instAdd : Add (NijenhuisNSThreeLie R L N) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (NijenhuisNSThreeLie R L N) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (NijenhuisNSThreeLie R L N) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (NijenhuisNSThreeLie R L N) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (NijenhuisNSThreeLie R L N) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (NijenhuisNSThreeLie R L N) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (NijenhuisNSThreeLie R L N) := ⟨0⟩

@[simp] theorem zero_val : (0 : NijenhuisNSThreeLie R L N).val = 0 := by rfl
@[simp] theorem add_val (x y : NijenhuisNSThreeLie R L N) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : NijenhuisNSThreeLie R L N) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : NijenhuisNSThreeLie R L N) :
    (x - y).val = x.val - y.val := by rfl
@[simp] theorem nsmul_val (n : ℕ) (x : NijenhuisNSThreeLie R L N) :
    (n • x).val = n • x.val := by rfl
@[simp] theorem zsmul_val (k : ℤ) (x : NijenhuisNSThreeLie R L N) :
    (k • x).val = k • x.val := by rfl
@[simp] theorem smul_val (r : R) (x : NijenhuisNSThreeLie R L N) :
    (r • x).val = r • x.val := by rfl

instance instAddCommGroup : AddCommGroup (NijenhuisNSThreeLie R L N) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (NijenhuisNSThreeLie R L N) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence identifying `NijenhuisNSThreeLie R L N` with `L`. -/
def toModule : NijenhuisNSThreeLie R L N ≃ₗ[R] L where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : NijenhuisNSThreeLie R L N) :
    toModule x = x.val := by rfl

@[simp, grind =] theorem toModule_symm_val (a : L) :
    (toModule.symm a : NijenhuisNSThreeLie R L N).val = a := by rfl

end ModuleStructure

end NijenhuisNSThreeLie

section InducedStructure

variable {R : Type u} {L : Type v} [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
variable {N : L →ₗ[R] L}

private lemma induced_nsCurl_val [Fact (ThreeLie.IsNijenhuisOp R L N)]
    [Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N))]
    [Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)]
    (x y z : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :
    (NSThreeLieRing.nsCurl x y z).val = ⦃N x.val, N y.val, z.val⦄ := by
  rw [InducedNSThreeLie.nsCurl_val]
  simp only [LinearEquiv.coe_coe, ThreeLie.Deformed.toOriginal_symm_apply,
    nijenhuisRep_act_apply]

private lemma induced_nsBracket_val [Fact (ThreeLie.IsNijenhuisOp R L N)]
    [Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N))]
    [Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)]
    (x y z : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
      (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :
    (NSThreeLieRing.nsBracket x y z).val =
      -N (⦃N x.val, y.val, z.val⦄ + ⦃x.val, N y.val, z.val⦄ + ⦃x.val, y.val, N z.val⦄) +
        N (N ⦃x.val, y.val, z.val⦄) := by
  have h0 (a b c : ThreeLie.Deformed R L N) :
      (![a, b, c] : Fin 3 → ThreeLie.Deformed R L N) 0 = a := rfl
  have h1 (a b c : ThreeLie.Deformed R L N) :
      (![a, b, c] : Fin 3 → ThreeLie.Deformed R L N) 1 = b := rfl
  have h2 (a b c : ThreeLie.Deformed R L N) :
      (![a, b, c] : Fin 3 → ThreeLie.Deformed R L N) 2 = c := rfl
  rw [InducedNSThreeLie.nsBracket_val, nijenhuisCocycle2_apply]
  simp only [LinearEquiv.coe_coe, ThreeLie.Deformed.toOriginal_symm_apply, h0, h1, h2]

/-- Explicit `NSThreeLieRing` constructor on `NijenhuisNSThreeLie R L N` induced by a Nijenhuis
operator `N`, transported from `InducedNSThreeLie` via `isCocycle2_nijenhuisCocycle2` and
`isTwistedRotaBaxterOp_nijenhuis_id` (``). -/
@[expose, instance_reducible]
def nijenhuisNSThreeLieRing (hN : ThreeLie.IsNijenhuisOp R L N) :
    NSThreeLieRing (NijenhuisNSThreeLie R L N) where
  toAddCommGroup := NijenhuisNSThreeLie.instAddCommGroup
  nsCurl x y z := ⟨⦃N x.val, N y.val, z.val⦄⟩
  nsBracket x y z :=
    ⟨-N (⦃N x.val, y.val, z.val⦄ + ⦃x.val, N y.val, z.val⦄ + ⦃x.val, y.val, N z.val⦄) +
      N (N ⦃x.val, y.val, z.val⦄)⟩
  add_nsCurl x₁ x₂ y z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.add_nsCurl
        (⟨x₁.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨x₂.val⟩ ⟨y.val⟩ ⟨z.val⟩)
    simpa only [induced_nsCurl_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  nsCurl_add_mid x y₁ y₂ z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsCurl_add_mid
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨y₁.val⟩ ⟨y₂.val⟩ ⟨z.val⟩)
    simpa only [induced_nsCurl_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  nsCurl_add_right x y z₁ z₂ := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsCurl_add_right
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨y.val⟩ ⟨z₁.val⟩ ⟨z₂.val⟩)
    simpa only [induced_nsCurl_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  add_nsBracket x₁ x₂ y z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.add_nsBracket
        (⟨x₁.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨x₂.val⟩ ⟨y.val⟩ ⟨z.val⟩)
    simpa only [induced_nsBracket_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  nsBracket_add_mid x y₁ y₂ z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsBracket_add_mid
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨y₁.val⟩ ⟨y₂.val⟩ ⟨z.val⟩)
    simpa only [induced_nsBracket_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  nsBracket_add_right x y z₁ z₂ := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsBracket_add_right
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨y.val⟩ ⟨z₁.val⟩ ⟨z₂.val⟩)
    simpa only [induced_nsBracket_val, InducedNSThreeLie.add_val,
      NijenhuisNSThreeLie.add_val] using h
  nsCurl_self_left x z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsCurl_self_left
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨z.val⟩)
    simpa only [induced_nsCurl_val, InducedNSThreeLie.zero_val,
      NijenhuisNSThreeLie.zero_val] using h
  nsBracket_self_left x z := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsBracket_self_left
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨z.val⟩)
    simpa only [induced_nsBracket_val, InducedNSThreeLie.zero_val,
      NijenhuisNSThreeLie.zero_val] using h
  nsBracket_self_right x y := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.nsBracket_self_right
        (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨y.val⟩)
    simpa only [induced_nsBracket_val, InducedNSThreeLie.zero_val,
      NijenhuisNSThreeLie.zero_val] using h
  ns_lie_two x₁ x₂ x₃ x₄ x₅ := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_two
        (⟨x₁.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨x₂.val⟩ ⟨x₃.val⟩ ⟨x₄.val⟩ ⟨x₅.val⟩)
    simpa only [induced_nsCurl_val, induced_nsBracket_val,
      InducedNSThreeLie.add_val, NijenhuisNSThreeLie.add_val] using h
  ns_lie_three x₁ x₂ x₃ x₄ x₅ := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_three
        (⟨x₁.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨x₂.val⟩ ⟨x₃.val⟩ ⟨x₄.val⟩ ⟨x₅.val⟩)
    simpa only [induced_nsCurl_val, induced_nsBracket_val,
      InducedNSThreeLie.add_val, NijenhuisNSThreeLie.add_val] using h
  ns_lie_four x₁ x₂ x₃ x₄ x₅ := NijenhuisNSThreeLie.ext <| by
    have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
    have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
    have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
        (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
      ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
    have h := congrArg InducedNSThreeLie.val
      (NSThreeLieRing.ns_lie_four
        (⟨x₁.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
        ⟨x₂.val⟩ ⟨x₃.val⟩ ⟨x₄.val⟩ ⟨x₅.val⟩)
    simpa only [induced_nsCurl_val, induced_nsBracket_val,
      InducedNSThreeLie.add_val, InducedNSThreeLie.sub_val,
      NijenhuisNSThreeLie.add_val, NijenhuisNSThreeLie.sub_val] using h

/-- Explicit `NSThreeLieAlgebra R` constructor on `NijenhuisNSThreeLie R L N` induced by a
Nijenhuis operator `N`, transported from `InducedNSThreeLie` (``). -/
@[expose, instance_reducible]
def nijenhuisNSThreeLieAlgebra (hN : ThreeLie.IsNijenhuisOp R L N) :
    @NSThreeLieAlgebra R (NijenhuisNSThreeLie R L N) _ (nijenhuisNSThreeLieRing hN) :=
  @NSThreeLieAlgebra.mk R (NijenhuisNSThreeLie R L N) _ (nijenhuisNSThreeLieRing hN)
    NijenhuisNSThreeLie.instModule
    (fun r x y z ↦ NijenhuisNSThreeLie.ext <| by
      change ⦃N (r • x.val), N y.val, z.val⦄ = r • ⦃N x.val, N y.val, z.val⦄
      have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
      have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
      have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
        ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
      have h := congrArg InducedNSThreeLie.val
        (NSThreeLieAlgebra.smul_nsCurl r
          (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
            (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
          ⟨y.val⟩ ⟨z.val⟩)
      simpa only [induced_nsCurl_val, InducedNSThreeLie.smul_val] using h)
    (fun r x y z ↦ NijenhuisNSThreeLie.ext <| by
      change ⦃N x.val, N y.val, r • z.val⦄ = r • ⦃N x.val, N y.val, z.val⦄
      have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
      have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
      have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
        ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
      have h := congrArg InducedNSThreeLie.val
        (NSThreeLieAlgebra.nsCurl_smul_right r
          (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
            (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
          ⟨y.val⟩ ⟨z.val⟩)
      simpa only [induced_nsCurl_val, InducedNSThreeLie.smul_val] using h)
    (fun r x y z ↦ NijenhuisNSThreeLie.ext <| by
      change -N (⦃N (r • x.val), y.val, z.val⦄ + ⦃r • x.val, N y.val, z.val⦄ +
            ⦃r • x.val, y.val, N z.val⦄) + N (N ⦃r • x.val, y.val, z.val⦄) =
        r • (-N (⦃N x.val, y.val, z.val⦄ + ⦃x.val, N y.val, z.val⦄ +
            ⦃x.val, y.val, N z.val⦄) + N (N ⦃x.val, y.val, z.val⦄))
      have : Fact (ThreeLie.IsNijenhuisOp R L N) := ⟨hN⟩
      have : Fact (ThreeLie.IsCocycle2 R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N)) := ⟨isCocycle2_nijenhuisCocycle2 R L N⟩
      have : Fact (IsTwistedRotaBaxterOp R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
          (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap) :=
        ⟨isTwistedRotaBaxterOp_nijenhuis_id R L N⟩
      have h := congrArg InducedNSThreeLie.val
        (NSThreeLieAlgebra.smul_nsBracket r
          (⟨x.val⟩ : InducedNSThreeLie R (ThreeLie.Deformed R L N) L (nijenhuisRep R L N)
            (nijenhuisCocycle2 R L N) (ThreeLie.Deformed.toOriginal R L N).symm.toLinearMap)
          ⟨y.val⟩ ⟨z.val⟩)
      simpa only [induced_nsBracket_val, InducedNSThreeLie.smul_val] using h)

namespace NijenhuisNSThreeLie

/-- Automatic `NSThreeLieRing` instance on `NijenhuisNSThreeLie R L N` under
`[Fact (ThreeLie.IsNijenhuisOp R L N)]`. -/
instance instNSThreeLieRing [hN : Fact (ThreeLie.IsNijenhuisOp R L N)] :
    NSThreeLieRing (NijenhuisNSThreeLie R L N) :=
  nijenhuisNSThreeLieRing hN.out

/-- Automatic `NSThreeLieAlgebra R` instance on `NijenhuisNSThreeLie R L N` under
`[Fact (ThreeLie.IsNijenhuisOp R L N)]`. -/
instance instNSThreeLieAlgebra [hN : Fact (ThreeLie.IsNijenhuisOp R L N)] :
    NSThreeLieAlgebra R (NijenhuisNSThreeLie R L N) :=
  nijenhuisNSThreeLieAlgebra hN.out

/-- Formula `` for the first NS-3-Lie bracket `{x, y, z} = ⦃N x, N y, z⦄`. -/
@[simp, grind =] theorem nsCurl_val [Fact (ThreeLie.IsNijenhuisOp R L N)]
    (x y z : NijenhuisNSThreeLie R L N) :
    (NSThreeLieRing.nsCurl x y z).val = ⦃N x.val, N y.val, z.val⦄ := by
  rfl

/-- Formula `` for the second NS-3-Lie bracket `[x, y, z]`. -/
@[simp, grind =] theorem nsBracket_val [Fact (ThreeLie.IsNijenhuisOp R L N)]
    (x y z : NijenhuisNSThreeLie R L N) :
    (NSThreeLieRing.nsBracket x y z).val =
      -N (⦃N x.val, y.val, z.val⦄ + ⦃x.val, N y.val, z.val⦄ + ⦃x.val, y.val, N z.val⦄) +
        N (N ⦃x.val, y.val, z.val⦄) := by
  rfl

/-- The sub-adjacent 3-Lie bracket of `NijenhuisNSThreeLie R L N` agrees with
`ThreeLie.deformedBracket R L N`. -/
@[simp, grind =] theorem courantBracket_val [Fact (ThreeLie.IsNijenhuisOp R L N)]
    (x y z : NijenhuisNSThreeLie R L N) :
    (NSThreeLieRing.courantBracket x y z).val =
      ThreeLie.deformedBracket R L N x.val y.val z.val := by
  rw [NSThreeLieRing.courantBracket_def, add_val, add_val, add_val, nsCurl_val, nsCurl_val,
    nsCurl_val, nsBracket_val, ThreeLie.deformedBracket_def,
    ← ThreeLie.Ring.bracket_cycle x.val (N y.val) (N z.val),
    ThreeLie.Ring.bracket_cycle (N z.val) (N x.val) y.val]
  simp only [map_add]
  abel

end NijenhuisNSThreeLie

/-- Canonical 3-Lie algebra isomorphism identifying the sub-adjacent 3-Lie algebra of
`NijenhuisNSThreeLie R L N` with `ThreeLie.Deformed R L N`. -/
def subAdjacentEquivDeformed [Fact (ThreeLie.IsNijenhuisOp R L N)] :
    ThreeLie.Equiv R (SubAdjacentThreeLie (NijenhuisNSThreeLie R L N))
      (ThreeLie.Deformed R L N) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.val.val⟩
      invFun := fun y ↦ ⟨⟨y.toVal⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket' x y z := ThreeLie.Deformed.ext <| by
    change (NSThreeLieRing.courantBracket x.val y.val z.val).val =
      (⦃(⟨x.val.val⟩ : ThreeLie.Deformed R L N), ⟨y.val.val⟩, ⟨z.val.val⟩⦄).toVal
    rw [NijenhuisNSThreeLie.courantBracket_val, ThreeLie.Deformed.bracket_toVal]

@[simp, grind =] theorem subAdjacentEquivDeformed_toVal [Fact (ThreeLie.IsNijenhuisOp R L N)]
    (x : SubAdjacentThreeLie (NijenhuisNSThreeLie R L N)) :
    (subAdjacentEquivDeformed x).toVal = x.val.val := by
  rfl

end InducedStructure

/-! ### Three-Dimensional Matrix Example (`main.tex` L1164–1212) -/

section CanonicalThreeDimExample

/-- `R`-linear endomorphism of `ThreeLie.CanonicalThreeDim R` represented in the standard basis
`{e₀, e₁, e₂}` by the `3 × 3` matrix `A = (a_{ij})`, so `N e_j = ∑ i, A i j • e_i`. -/
def matrixOpCanonicalThreeDim {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    ThreeLie.CanonicalThreeDim R →ₗ[R] ThreeLie.CanonicalThreeDim R :=
  (ThreeLie.CanonicalThreeDim.toFin3 R).symm.toLinearMap.comp
    ((Matrix.toLin' A).comp (ThreeLie.CanonicalThreeDim.toFin3 R).toLinearMap)

/-- Coordinate expansion of `matrixOpCanonicalThreeDim A x`. -/
@[simp, grind =] theorem matrixOpCanonicalThreeDim_toFun {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (x : ThreeLie.CanonicalThreeDim R) (i : Fin 3) :
    (matrixOpCanonicalThreeDim A x).toFun i =
      A i 0 * x.toFun 0 + A i 1 * x.toFun 1 + A i 2 * x.toFun 2 := by
  dsimp [matrixOpCanonicalThreeDim]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    ThreeLie.CanonicalThreeDim.toFin3_apply, ThreeLie.CanonicalThreeDim.toFin3_symm_apply]

/-- Column convention `N e_j = ∑ i, A i j • e_i` (`main.tex` L1188). -/
@[grind =] theorem matrixOpCanonicalThreeDim_basisVec_toFun {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (matrixOpCanonicalThreeDim A (ThreeLie.CanonicalThreeDim.basisVec R j)).toFun i = A i j := by
  rw [matrixOpCanonicalThreeDim_toFun]
  fin_cases j <;> simp

/-- Every matrix-defined endomorphism on `ThreeLie.CanonicalThreeDim R` is a Nijenhuis operator.
-/
theorem isNijenhuisOp_matrixOpCanonicalThreeDim {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    ThreeLie.IsNijenhuisOp R (ThreeLie.CanonicalThreeDim R) (matrixOpCanonicalThreeDim A) :=
  ThreeLie.isNijenhuisOp_canonicalThreeDim (matrixOpCanonicalThreeDim A)

/-- Non-orphan `Fact (ThreeLie.IsNijenhuisOp ...)` instance for any `3 × 3` matrix endomorphism
of `ThreeLie.CanonicalThreeDim R`. -/
instance instFactIsNijenhuisOpMatrixCanonicalThreeDim {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    Fact (ThreeLie.IsNijenhuisOp R (ThreeLie.CanonicalThreeDim R)
      (matrixOpCanonicalThreeDim A)) :=
  ⟨isNijenhuisOp_matrixOpCanonicalThreeDim A⟩

/-- Non-orphan `NSThreeLieRing` instance on `NijenhuisNSThreeLie` for any `3 × 3` matrix
endomorphism of `ThreeLie.CanonicalThreeDim R`. -/
instance instNSThreeLieRingCanonicalThreeDim {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    NSThreeLieRing
      (NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R) (matrixOpCanonicalThreeDim A)) :=
  nijenhuisNSThreeLieRing (isNijenhuisOp_matrixOpCanonicalThreeDim A)

/-- Non-orphan `NSThreeLieAlgebra R` instance on `NijenhuisNSThreeLie` for any `3 × 3` matrix
endomorphism of `ThreeLie.CanonicalThreeDim R`. -/
instance instNSThreeLieAlgebraCanonicalThreeDim {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    NSThreeLieAlgebra R
      (NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R) (matrixOpCanonicalThreeDim A)) :=
  nijenhuisNSThreeLieAlgebra (isNijenhuisOp_matrixOpCanonicalThreeDim A)

/-- Complementary `2 × 2` minor `M_{ij}` obtained by deleting row `i` and column `j` of `A`
(`main.tex` L1183). -/
def complementaryMinor {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) : R :=
  (A.submatrix i.succAbove j.succAbove).det

/-- Explicit `2 × 2` determinant formula for `complementaryMinor A i j`. -/
theorem complementaryMinor_apply {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) :
    complementaryMinor A i j =
      A (i.succAbove 0) (j.succAbove 0) * A (i.succAbove 1) (j.succAbove 1) -
        A (i.succAbove 0) (j.succAbove 1) * A (i.succAbove 1) (j.succAbove 0) :=
  Matrix.det_fin_two _

private lemma fin3_succAbove_0_0 : (0 : Fin 3).succAbove 0 = 1 := rfl
private lemma fin3_succAbove_0_1 : (0 : Fin 3).succAbove 1 = 2 := rfl
private lemma fin3_succAbove_1_0 : (1 : Fin 3).succAbove 0 = 0 := rfl
private lemma fin3_succAbove_1_1 : (1 : Fin 3).succAbove 1 = 2 := rfl
private lemma fin3_succAbove_2_0 : (2 : Fin 3).succAbove 0 = 0 := rfl
private lemma fin3_succAbove_2_1 : (2 : Fin 3).succAbove 1 = 1 := rfl

/-- Sign `(-1)^{τ(ijk)}` of a triple `(i, j, k)` in `Fin 3`, returning `1` on even permutations,
`-1` on odd permutations, and `0` whenever two indices coincide (`main.tex` L1177, L1181, L1183). -/
def permSignFin3 (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) then -1
  else 0

/-- `permSignFin3 i j k` vanishes whenever `(i, j, k)` has a repeated index. -/
theorem permSignFin3_eq_zero_of_not_injective {i j k : Fin 3}
    (h : ¬ Function.Injective ![i, j, k]) :
    permSignFin3 i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only
  all_goals
    try (simp [permSignFin3]; done)
  all_goals
    exact absurd (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> cases hab <;> rfl) h

/-- When `![i, j, k]` is injective, `permSignFin3 i j k` equals the permutation sign
`Equiv.Perm.sign` of the induced permutation of `Fin 3`. -/
theorem permSignFin3_eq_perm_sign {i j k : Fin 3} (h : Function.Injective ![i, j, k]) :
    permSignFin3 i j k =
      (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k]
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩)) : ℤ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only
  all_goals
    try exact absurd (@h 0 1 rfl) (by decide)
    try exact absurd (@h 0 2 rfl) (by decide)
    try exact absurd (@h 1 2 rfl) (by decide)
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        (1 : Equiv.Perm (Fin 3)) := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        Equiv.swap (1 : Fin 3) 2 := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        Equiv.swap (0 : Fin 3) 1 := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]
  · have he : Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩) =
        Equiv.swap (0 : Fin 3) 2 := by
      ext x; fin_cases x <;> rfl
    rw [he]; simp [permSignFin3]

/-- `i`-th standard basis vector `e_i` of the canonical three-dimensional NS-3-Lie algebra
associated with the matrix operator `A`. -/
def canonicalBasis (R : Type u) [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R) (matrixOpCanonicalThreeDim A) :=
  ⟨ThreeLie.CanonicalThreeDim.basisVec R i⟩

@[simp] theorem canonicalBasis_val {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (i : Fin 3) :
    (canonicalBasis R A i).val = ThreeLie.CanonicalThreeDim.basisVec R i := by
  rfl

private theorem canonical_nsCurl_val {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (x y z : NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R)
      (matrixOpCanonicalThreeDim A)) :
    (NSThreeLieRing.nsCurl x y z).val =
      ⦃matrixOpCanonicalThreeDim A x.val, matrixOpCanonicalThreeDim A y.val, z.val⦄ := by
  rfl

private theorem canonical_nsBracket_val {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (x y z : NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R)
      (matrixOpCanonicalThreeDim A)) :
    (NSThreeLieRing.nsBracket x y z).val =
      -matrixOpCanonicalThreeDim A
          (⦃matrixOpCanonicalThreeDim A x.val, y.val, z.val⦄ +
            ⦃x.val, matrixOpCanonicalThreeDim A y.val, z.val⦄ +
            ⦃x.val, y.val, matrixOpCanonicalThreeDim A z.val⦄) +
        matrixOpCanonicalThreeDim A (matrixOpCanonicalThreeDim A ⦃x.val, y.val, z.val⦄) := by
  rfl

section BasisFormulas

variable {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)

private lemma complementaryMinor_diag (k : Fin 3) :
    complementaryMinor A k k =
      if k = 0 then A 1 1 * A 2 2 - A 1 2 * A 2 1
      else if k = 1 then A 0 0 * A 2 2 - A 0 2 * A 2 0
      else A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  fin_cases k
  · simp [complementaryMinor_apply]
  · simp [complementaryMinor_apply]
  · simp [complementaryMinor_apply, fin3_succAbove_2_1]

private lemma canonicalBasis_nsCurl_eq_smul {i j k : Fin 3} {c : R}
    (h0 : (⦃matrixOpCanonicalThreeDim A (ThreeLie.CanonicalThreeDim.basisVec R i),
      matrixOpCanonicalThreeDim A (ThreeLie.CanonicalThreeDim.basisVec R j),
      ThreeLie.CanonicalThreeDim.basisVec R k⦄).toFun 0 = c) :
    NSThreeLieRing.nsCurl (canonicalBasis R A i) (canonicalBasis R A j)
      (canonicalBasis R A k) = c • canonicalBasis R A 0 := by
  ext m
  rw [canonical_nsCurl_val]
  fin_cases m
  · simpa [canonicalBasis_val, NijenhuisNSThreeLie.smul_val] using h0
  · simp [canonicalBasis_val, NijenhuisNSThreeLie.smul_val]
  · simp [canonicalBasis_val, NijenhuisNSThreeLie.smul_val]

/-- First basis formula (`main.tex` L1177): for pairwise distinct `i, j, k : Fin 3`,
`{e_i, e_j, e_k} = (-1)^{τ(ijk)} M_{kk} e₀`. -/
theorem canonicalBasis_nsCurl_distinct {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    NSThreeLieRing.nsCurl (canonicalBasis R A i) (canonicalBasis R A j) (canonicalBasis R A k) =
      permSignFin3 i j k • (complementaryMinor A k k • canonicalBasis R A 0) := by
  have hzero :
      permSignFin3 i j k • (complementaryMinor A k k • canonicalBasis R A 0) =
        ((permSignFin3 i j k : R) * complementaryMinor A k k) • canonicalBasis R A 0 := by
    rw [← Int.cast_smul_eq_zsmul R, smul_smul]
  rw [hzero]
  apply canonicalBasis_nsCurl_eq_smul
  rw [complementaryMinor_diag]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    try exact absurd rfl hij
    try exact absurd rfl hjk
    try exact absurd rfl hik
  all_goals
    simp [permSignFin3]
    ring

/-- Repeated-index `nsCurl` formulas for `k = 0` (`main.tex` L1178). -/
theorem canonicalBasis_nsCurl_zero_one_zero :
    NSThreeLieRing.nsCurl (canonicalBasis R A 0) (canonicalBasis R A 1) (canonicalBasis R A 0) =
      complementaryMinor A 0 2 • canonicalBasis R A 0 := by
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply, fin3_succAbove_2_1]
  ring

/-- Negated pair for `k = 0` (`main.tex` L1178). -/
theorem canonicalBasis_nsCurl_one_zero_zero :
    NSThreeLieRing.nsCurl (canonicalBasis R A 1) (canonicalBasis R A 0) (canonicalBasis R A 0) =
      -(complementaryMinor A 0 2 • canonicalBasis R A 0) := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_zero_one_zero]

/-- Second repeated-index `nsCurl` formula for `k = 0` (`main.tex` L1178). -/
theorem canonicalBasis_nsCurl_zero_two_zero :
    NSThreeLieRing.nsCurl (canonicalBasis R A 0) (canonicalBasis R A 2) (canonicalBasis R A 0) =
      complementaryMinor A 0 1 • canonicalBasis R A 0 := by
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply]
  ring

/-- Negated second pair for `k = 0` (`main.tex` L1178). -/
theorem canonicalBasis_nsCurl_two_zero_zero :
    NSThreeLieRing.nsCurl (canonicalBasis R A 2) (canonicalBasis R A 0) (canonicalBasis R A 0) =
      -(complementaryMinor A 0 1 • canonicalBasis R A 0) := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_zero_two_zero]

/-- Repeated-index `nsCurl` formulas for `k = 1` (`main.tex` L1179). -/
theorem canonicalBasis_nsCurl_one_zero_one :
    NSThreeLieRing.nsCurl (canonicalBasis R A 1) (canonicalBasis R A 0) (canonicalBasis R A 1) =
      complementaryMinor A 1 2 • canonicalBasis R A 0 := by
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply, fin3_succAbove_2_1]
  ring

/-- Negated pair for `k = 1` (`main.tex` L1179). -/
theorem canonicalBasis_nsCurl_zero_one_one :
    NSThreeLieRing.nsCurl (canonicalBasis R A 0) (canonicalBasis R A 1) (canonicalBasis R A 1) =
      -(complementaryMinor A 1 2 • canonicalBasis R A 0) := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_one_zero_one]

/-- Second repeated-index `nsCurl` formula for `k = 1` (`main.tex` L1179). -/
theorem canonicalBasis_nsCurl_one_two_one :
    NSThreeLieRing.nsCurl (canonicalBasis R A 1) (canonicalBasis R A 2) (canonicalBasis R A 1) =
      -(complementaryMinor A 1 0 • canonicalBasis R A 0) := by
  rw [← neg_smul]
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply]
  ring

/-- Negated second pair for `k = 1` (`main.tex` L1179). -/
theorem canonicalBasis_nsCurl_two_one_one :
    NSThreeLieRing.nsCurl (canonicalBasis R A 2) (canonicalBasis R A 1) (canonicalBasis R A 1) =
      complementaryMinor A 1 0 • canonicalBasis R A 0 := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_one_two_one, neg_neg]

/-- Repeated-index `nsCurl` formulas for `k = 2` (`main.tex` L1180). -/
theorem canonicalBasis_nsCurl_two_zero_two :
    NSThreeLieRing.nsCurl (canonicalBasis R A 2) (canonicalBasis R A 0) (canonicalBasis R A 2) =
      -(complementaryMinor A 2 1 • canonicalBasis R A 0) := by
  rw [← neg_smul]
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply, fin3_succAbove_2_1]
  ring

/-- Negated pair for `k = 2` (`main.tex` L1180). -/
theorem canonicalBasis_nsCurl_zero_two_two :
    NSThreeLieRing.nsCurl (canonicalBasis R A 0) (canonicalBasis R A 2) (canonicalBasis R A 2) =
      complementaryMinor A 2 1 • canonicalBasis R A 0 := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_two_zero_two, neg_neg]

/-- Second repeated-index `nsCurl` formula for `k = 2` (`main.tex` L1180). -/
theorem canonicalBasis_nsCurl_two_one_two :
    NSThreeLieRing.nsCurl (canonicalBasis R A 2) (canonicalBasis R A 1) (canonicalBasis R A 2) =
      -(complementaryMinor A 2 0 • canonicalBasis R A 0) := by
  rw [← neg_smul]
  apply canonicalBasis_nsCurl_eq_smul
  simp [complementaryMinor_apply, fin3_succAbove_2_1]
  ring

/-- Negated second pair for `k = 2` (`main.tex` L1180). -/
theorem canonicalBasis_nsCurl_one_two_two :
    NSThreeLieRing.nsCurl (canonicalBasis R A 1) (canonicalBasis R A 2) (canonicalBasis R A 2) =
      complementaryMinor A 2 0 • canonicalBasis R A 0 := by
  rw [NSThreeLieRing.nsCurl_swap_left, canonicalBasis_nsCurl_two_one_two, neg_neg]

/-- Remaining `nsCurl` basis triples with equal first two indices vanish (`main.tex` L1183). -/
theorem canonicalBasis_nsCurl_self_left (i k : Fin 3) :
    NSThreeLieRing.nsCurl (canonicalBasis R A i) (canonicalBasis R A i) (canonicalBasis R A k) =
      0 :=
  NSThreeLieRing.nsCurl_self_left _ _

/-- Second basis bracket `[e_i, e_j, e_k]` for pairwise distinct `i, j, k : Fin 3`
(`main.tex` L1181, where the source prints `(-M_{22} - M_{33}e_1 - M_{12}e_2 + M_{13}e_3)` with
missing parentheses and basis vector `e_1` on `-M_{22}`). -/
theorem canonicalBasis_nsBracket_distinct {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    NSThreeLieRing.nsBracket (canonicalBasis R A i) (canonicalBasis R A j)
        (canonicalBasis R A k) =
      permSignFin3 i j k •
        ((-(complementaryMinor A 1 1 + complementaryMinor A 2 2)) • canonicalBasis R A 0 -
          complementaryMinor A 0 1 • canonicalBasis R A 1 +
          complementaryMinor A 0 2 • canonicalBasis R A 2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    try exact absurd rfl hij
    try exact absurd rfl hjk
    try exact absurd rfl hik
  all_goals
    ext m
    rw [canonical_nsBracket_val]
    simp only [canonicalBasis_val, NijenhuisNSThreeLie.zsmul_val,
      NijenhuisNSThreeLie.add_val, NijenhuisNSThreeLie.sub_val, NijenhuisNSThreeLie.smul_val,
      ThreeLie.CanonicalThreeDim.add_toFun, ThreeLie.CanonicalThreeDim.neg_toFun,
      ThreeLie.CanonicalThreeDim.bracket_toFun, matrixOpCanonicalThreeDim_toFun,
      ThreeLie.CanonicalThreeDim.basisVec_toFun, complementaryMinor_apply, permSignFin3,
      fin3_succAbove_0_0, fin3_succAbove_0_1, fin3_succAbove_1_0, fin3_succAbove_1_1,
      fin3_succAbove_2_0, fin3_succAbove_2_1]
    fin_cases m <;> first | (simp; done) | (simp; ring)

/-- All remaining `nsBracket` basis triples with repeated indices vanish (`main.tex` L1183). -/
theorem canonicalBasis_nsBracket_eq_zero_of_not_distinct {i j k : Fin 3}
    (h : i = j ∨ j = k ∨ i = k) :
    NSThreeLieRing.nsBracket (canonicalBasis R A i) (canonicalBasis R A j)
      (canonicalBasis R A k) = 0 := by
  rcases h with rfl | rfl | rfl
  · exact NSThreeLieRing.nsBracket_self_left _ _
  · exact NSThreeLieRing.nsBracket_self_right _ _
  · exact NSThreeLieRing.nsBracket_self_outer _ _

end BasisFormulas

/-- Explicit diagonal matrix `diag(1, 1, -1)` whose induced Nijenhuis operator on
`ThreeLie.CanonicalThreeDim R` has vanishing `nsBracket`, giving a non-trivial 3-pre-Lie
algebra structure. -/
def canonicalPreLieMatrix (R : Type u) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, 1, -1]

/-- The matrix `canonicalPreLieMatrix R` induces an identically zero `nsBracket`. -/
theorem canonicalPreLieMatrix_nsBracket_eq_zero (R : Type u) [CommRing R]
    (x y z : NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R)
      (matrixOpCanonicalThreeDim (canonicalPreLieMatrix R))) :
    NSThreeLieRing.nsBracket x y z = 0 := by
  ext m
  rw [canonical_nsBracket_val]
  simp only [canonicalPreLieMatrix,
    ThreeLie.CanonicalThreeDim.add_toFun, ThreeLie.CanonicalThreeDim.neg_toFun,
    ThreeLie.CanonicalThreeDim.bracket_toFun, matrixOpCanonicalThreeDim_toFun]
  fin_cases m <;> first | (simp; done) | (simp; ring)

/-- Non-orphan `ThreePreLieRing` instance on `NijenhuisNSThreeLie` for `canonicalPreLieMatrix R`.
-/
instance instThreePreLieRingCanonicalPreLie {R : Type u} [CommRing R] :
    ThreePreLieRing
      (NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R)
        (matrixOpCanonicalThreeDim (canonicalPreLieMatrix R))) :=
  ThreePreLieRing.ofNSThreeLie (canonicalPreLieMatrix_nsBracket_eq_zero R)

/-- Non-orphan `ThreePreLieAlgebra R` instance on `NijenhuisNSThreeLie` for
`canonicalPreLieMatrix R`. -/
instance instThreePreLieAlgebraCanonicalPreLie {R : Type u} [CommRing R] :
    ThreePreLieAlgebra R
      (NijenhuisNSThreeLie R (ThreeLie.CanonicalThreeDim R)
        (matrixOpCanonicalThreeDim (canonicalPreLieMatrix R))) :=
  ThreePreLieAlgebra.ofNSThreeLie R (canonicalPreLieMatrix_nsBracket_eq_zero R)

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the `canonicalPreLieMatrix R`
NS-3-Lie / 3-pre-Lie algebra has non-zero `{e₀, e₁, e₂} = e₀`. -/
theorem canonicalPreLieMatrix_nsCurl_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    NSThreeLieRing.nsCurl
        (canonicalBasis R (canonicalPreLieMatrix R) 0)
        (canonicalBasis R (canonicalPreLieMatrix R) 1)
        (canonicalBasis R (canonicalPreLieMatrix R) 2) ≠ 0 := by
  rw [canonicalBasis_nsCurl_distinct (canonicalPreLieMatrix R)
    (by decide) (by decide) (by decide)]
  have h1 : permSignFin3 0 1 2 = 1 := rfl
  have h2 : complementaryMinor (canonicalPreLieMatrix R) 2 2 = 1 := by
    simp [complementaryMinor_apply, canonicalPreLieMatrix, fin3_succAbove_2_1]
  rw [h1, h2, one_zsmul, one_smul]
  intro h
  have h0 := congrArg (fun u ↦ u.val.toFun 0) h
  simp at h0

/-- Non-vacuity witness for the 3-pre-Lie product on `canonicalPreLieMatrix R`. -/
theorem canonicalPreLieMatrix_preBracket_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ThreePreLieRing.preBracket
        (canonicalBasis R (canonicalPreLieMatrix R) 0)
        (canonicalBasis R (canonicalPreLieMatrix R) 1)
        (canonicalBasis R (canonicalPreLieMatrix R) 2) ≠ 0 :=
  canonicalPreLieMatrix_nsCurl_ne_zero R

end CanonicalThreeDimExample

end Papers.arxiv_2107_13950
