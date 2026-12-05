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

public import Papers.arxiv_2101_12377.Bimodules

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matched Pairs of Nearly Associative Algebras

Formalization under standard Lean axioms of the second half of Section 4 (`\label{section3}`,
lines 1519–1791) of Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly
Hom-associative algebras and bialgebras* (`arXiv:2101.12377v1`).

## Main declarations

- `IsNearlyMatchedPair`, `NearlyMatchedPairSum`, `isNearlyAssociative_nearlyMatchedPairSum_iff`,
  `IsNearlyMatchedPair.isNearlyAssociative_sum`
- `IsLieMatchedPair`, `nearlyBimoduleSubLieEnd`, `IsNearlyMatchedPair.isLieMatchedPair`
- `DualAlg`, `dualLeftOnPrimal`, `dualRightOnPrimal`, `DualAlg.rightOnPrimal`,
  `DualAlg.leftOnPrimal`, `DualAlg.coadjointLeft`, `DualAlg.coadjointRight`,
  `isNearlyMatchedPair_dual_iff`, `isNearlyMatchedPair_dual_comm_iff`
- `DualSignTwoAlg`, `exists_dual_matchedPair_sign_counterexample`

## Source correspondence

- Section 4 (`\label{section3}`, lines 1519–1791 of `main.tex` in `arXiv:2101.12377v1`):
  - Matched pairs of nearly associative algebras (`\label{theo_matched_pair}`, lines 1519–1586):
    `IsNearlyMatchedPair`, `NearlyMatchedPairSum`, `isNearlyAssociative_nearlyMatchedPairSum_iff`,
    `IsNearlyMatchedPair.isNearlyAssociative_sum`.
  - Matched pairs of Lie algebras and induced commutator Lie matched pair
    (`\label{Dfn_Matched_pair_Lie}`, lines 1587–1618): `IsLieMatchedPair`,
    `nearlyBimoduleSubLieEnd`, `IsNearlyMatchedPair.isLieMatchedPair`.
  - Dual matched pairs (`\label{eq:matchedpair1}`–`\label{eq:matchedpair3}`, lines 1619–1791):
    `DualAlg`, `dualLeftOnPrimal`, `dualRightOnPrimal`, `isNearlyMatchedPair_dual_iff`,
    `isNearlyMatchedPair_dual_comm_iff`, `DualSignTwoAlg`,
    `exists_dual_matchedPair_sign_counterexample`.

## Formalization notes

- Definition 4.9 (`\label{Dfn_Matched_pair_Lie}`, line 1593 of `arXiv:2101.12377v1`):
  $[a, b]_{\mathcal{G}}$ for $a, b \in \mathcal{H}$ is a subscript typo for $[a, b]_{\mathcal{H}}$.
- Proposition 4.11 (`\label{eq:matchedpair1}`, line 1629 of `arXiv:2101.12377v1`): substituting
  $r_B = L_\circ^*$ gives $+ y \cdot (L_\circ^*(a)x)$ rather than $- y \cdot (L_\circ^*(a)x)$
  (`exists_dual_matchedPair_sign_counterexample`), and equation `(5d)` yields the additional primal
  condition in `isNearlyMatchedPair_dual_iff` (automatic in the commutative case via
  `isNearlyMatchedPair_dual_comm_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

/-! ### 1. Matched pairs of nearly associative algebras -/

section MatchedPairDefs
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Four `R`-linear maps `lA, rA : A →ₗ[R] Module.End R B` and `lB, rB : B →ₗ[R] Module.End R A`
form a matched pair of nearly associative `R`-algebras `(A, B)` if `A` and `B` are nearly
associative, `(lA, rA)` and `(lB, rB)` are bimodules, and the six compatibility identities hold. -/
def IsNearlyMatchedPair (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) : Prop :=
  IsNearlyAssociative A ∧ IsNearlyAssociative B ∧
    IsNearlyBimodule lA rA ∧ IsNearlyBimodule lB rB ∧
    (∀ (x y : A) (a : B), rB (lA x a) y + y * (rB a x) - (lB a y) * x - lB (rA y a) x = 0) ∧
    (∀ (x y : A) (a : B), rB a (x * y) - y * (lB a x) - rB (rA x a) y = 0) ∧
    (∀ (x y : A) (a : B), lB a (x * y) - (rB a y) * x - lB (lA y a) x = 0) ∧
    (∀ (x : A) (a b : B), rA (lB a x) b + b * (rA x a) - (lA x b) * a - lA (rB b x) a = 0) ∧
    (∀ (x : A) (a b : B), rA x (a * b) - b * (lA x a) - rA (rB a x) b = 0) ∧
    (∀ (x : A) (a b : B), lA x (a * b) - (rA x b) * a - lA (lB b x) a = 0)

/-- Definitional unfolding of `IsNearlyMatchedPair`. -/
theorem isNearlyMatchedPair_def (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) :
    IsNearlyMatchedPair lA rA lB rB =
      (IsNearlyAssociative A ∧ IsNearlyAssociative B ∧
        IsNearlyBimodule lA rA ∧ IsNearlyBimodule lB rB ∧
        (∀ (x y : A) (a : B), rB (lA x a) y + y * (rB a x) - (lB a y) * x - lB (rA y a) x = 0) ∧
        (∀ (x y : A) (a : B), rB a (x * y) - y * (lB a x) - rB (rA x a) y = 0) ∧
        (∀ (x y : A) (a : B), lB a (x * y) - (rB a y) * x - lB (lA y a) x = 0) ∧
        (∀ (x : A) (a b : B), rA (lB a x) b + b * (rA x a) - (lA x b) * a - lA (rB b x) a = 0) ∧
        (∀ (x : A) (a b : B), rA x (a * b) - b * (lA x a) - rA (rB a x) b = 0) ∧
        (∀ (x : A) (a b : B), lA x (a * b) - (rA x b) * a - lA (lB b x) a = 0)) := rfl

@[simp, grind =] theorem isNearlyMatchedPair_iff (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) :
    IsNearlyMatchedPair lA rA lB rB ↔
      IsNearlyAssociative A ∧ IsNearlyAssociative B ∧
        IsNearlyBimodule lA rA ∧ IsNearlyBimodule lB rB ∧
        (∀ (x y : A) (a : B), rB (lA x a) y + y * (rB a x) - (lB a y) * x - lB (rA y a) x = 0) ∧
        (∀ (x y : A) (a : B), rB a (x * y) - y * (lB a x) - rB (rA x a) y = 0) ∧
        (∀ (x y : A) (a : B), lB a (x * y) - (rB a y) * x - lB (lA y a) x = 0) ∧
        (∀ (x : A) (a b : B), rA (lB a x) b + b * (rA x a) - (lA x b) * a - lA (rB b x) a = 0) ∧
        (∀ (x : A) (a b : B), rA x (a * b) - b * (lA x a) - rA (rB a x) b = 0) ∧
        (∀ (x : A) (a b : B), lA x (a * b) - (rA x b) * a - lA (lB b x) a = 0) := Iff.rfl

end MatchedPairDefs

/-- Direct sum carrier `A ⊕ B` equipped with multiplication
`(x, a) * (y, b) = (x * y + lB a y + rB b x, a * b + lA x b + rA y a)`. -/
@[ext]
structure NearlyMatchedPairSum {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) where
  /-- First algebra component in `A`. -/
  fst : A
  /-- Second algebra component in `B`. -/
  snd : B

namespace NearlyMatchedPairSum
section Ring
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]
  {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}

/-- Zero element `(0, 0)` of `NearlyMatchedPairSum lA rA lB rB`. -/
instance instZero : Zero (NearlyMatchedPairSum lA rA lB rB) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instAdd : Add (NearlyMatchedPairSum lA rA lB rB) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
/-- Componentwise negation on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instNeg : Neg (NearlyMatchedPairSum lA rA lB rB) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
/-- Componentwise subtraction on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instSub : Sub (NearlyMatchedPairSum lA rA lB rB) :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
/-- Componentwise scalar action on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instSMul {M : Type*} [SMul M A] [SMul M B] : SMul M (NearlyMatchedPairSum lA rA lB rB) :=
  ⟨fun c p ↦ ⟨c • p.fst, c • p.snd⟩⟩
/-- Matched-pair multiplication on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instMul : Mul (NearlyMatchedPairSum lA rA lB rB) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst + lB p.snd q.fst + rB q.snd p.fst,
    p.snd * q.snd + lA p.fst q.snd + rA q.fst p.snd⟩⟩
@[simp, grind =] theorem zero_fst : (0 : NearlyMatchedPairSum lA rA lB rB).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : NearlyMatchedPairSum lA rA lB rB).snd = 0 := rfl
@[simp, grind =] theorem add_fst (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p + q).fst = p.fst + q.fst := rfl
@[simp, grind =] theorem add_snd (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p + q).snd = p.snd + q.snd := rfl
@[simp, grind =] theorem neg_fst (p : NearlyMatchedPairSum lA rA lB rB) : (-p).fst = -p.fst := rfl
@[simp, grind =] theorem neg_snd (p : NearlyMatchedPairSum lA rA lB rB) : (-p).snd = -p.snd := rfl
@[simp, grind =] theorem sub_fst (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p - q).fst = p.fst - q.fst := rfl
@[simp, grind =] theorem sub_snd (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p - q).snd = p.snd - q.snd := rfl
@[simp, grind =] theorem smul_fst {M : Type*} [SMul M A] [SMul M B] (c : M)
    (p : NearlyMatchedPairSum lA rA lB rB) : (c • p).fst = c • p.fst := rfl
@[simp, grind =] theorem smul_snd {M : Type*} [SMul M A] [SMul M B] (c : M)
    (p : NearlyMatchedPairSum lA rA lB rB) : (c • p).snd = c • p.snd := rfl
@[simp, grind =] theorem mul_fst (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p * q).fst = p.fst * q.fst + lB p.snd q.fst + rB q.snd p.fst := rfl
@[simp, grind =] theorem mul_snd (p q : NearlyMatchedPairSum lA rA lB rB) :
    (p * q).snd = p.snd * q.snd + lA p.fst q.snd + rA q.fst p.snd := rfl

/-- Non-unital non-associative ring structure on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NearlyMatchedPairSum lA rA lB rB) where
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  nsmul n p := ⟨n • p.fst, n • p.snd⟩; nsmul_zero _ := (by ext <;> exact zero_nsmul _)
  nsmul_succ _ _ := (by ext <;> exact succ_nsmul _ _)
  zsmul z p := ⟨z • p.fst, z • p.snd⟩; zsmul_zero' _ := (by ext <;> exact zero_zsmul _)
  zsmul_succ' _ _ := (by ext <;> exact SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := (by ext <;> exact SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  sub_eq_add_neg _ _ := (by ext <;> exact sub_eq_add_neg _ _)
  left_distrib _ _ _ := (by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd, left_distrib, map_add,
      LinearMap.add_apply] <;> abel)
  right_distrib _ _ _ := (by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd, right_distrib, map_add,
      LinearMap.add_apply] <;> abel)
  zero_mul _ := (by ext <;> simp); mul_zero _ := (by ext <;> simp)

/-- Componentwise `R`-module structure on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instModule : Module R (NearlyMatchedPairSum lA rA lB rB) where
  one_smul _ := (by ext <;> exact one_smul _ _); mul_smul _ _ _ := (by ext <;> exact mul_smul _ _ _)
  smul_zero _ := (by ext <;> exact smul_zero _); smul_add _ _ _ := (by ext <;> exact smul_add _ _ _)
  add_smul _ _ _ := (by ext <;> exact add_smul _ _ _)
  zero_smul _ := (by ext <;> exact zero_smul _ _)

/-- Left scalar-multiplication compatibility on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instIsScalarTower [IsScalarTower R A A] [IsScalarTower R B B] :
    IsScalarTower R (NearlyMatchedPairSum lA rA lB rB) (NearlyMatchedPairSum lA rA lB rB) where
  smul_assoc _ _ _ := (by ext <;> simp [smul_add, smul_mul_assoc])
/-- Right scalar-multiplication compatibility on `NearlyMatchedPairSum lA rA lB rB`. -/
instance instSMulCommClass [SMulCommClass R A A] [SMulCommClass R B B] :
    SMulCommClass R (NearlyMatchedPairSum lA rA lB rB) (NearlyMatchedPairSum lA rA lB rB) where
  smul_comm _ _ _ := (by ext <;> simp [smul_add, mul_smul_comm])
end Ring
end NearlyMatchedPairSum

section MatchedPairTheorem
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]
  {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}

/-- Biconditional matched-pair theorem: `NearlyMatchedPairSum lA rA lB rB` is nearly associative
if and only if `(A, B, lA, rA, lB, rB)` satisfies `IsNearlyMatchedPair lA rA lB rB`. -/
theorem isNearlyAssociative_nearlyMatchedPairSum_iff :
    IsNearlyAssociative (NearlyMatchedPairSum lA rA lB rB) ↔ IsNearlyMatchedPair lA rA lB rB := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hbA, hbB, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨fun p q s ↦ ?_⟩⟩
  · refine ⟨⟨fun x y z ↦ ?_⟩, ⟨fun a b c ↦ ?_⟩,
      (isNearlyBimodule_iff_apply lA rA).mpr ⟨fun x y c ↦ ?_, fun x z b ↦ ?_, fun y z a ↦ ?_⟩,
      (isNearlyBimodule_iff_apply lB rB).mpr ⟨fun a b z ↦ ?_, fun a c y ↦ ?_, fun b c x ↦ ?_⟩,
      fun x y a ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_⟩
    · simpa using congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩)
    · simpa using congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨0, a⟩ ⟨0, b⟩ ⟨0, c⟩)
    · simpa using congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨x, 0⟩ ⟨y, 0⟩ ⟨0, c⟩)
    · simpa using congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨x, 0⟩ ⟨0, b⟩ ⟨z, 0⟩)
    · simpa using (congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨0, a⟩ ⟨y, 0⟩ ⟨z, 0⟩)).symm
    · simpa using congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨0, a⟩ ⟨0, b⟩ ⟨z, 0⟩)
    · simpa using congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨0, a⟩ ⟨y, 0⟩ ⟨0, c⟩)
    · simpa using (congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨x, 0⟩ ⟨0, b⟩ ⟨0, c⟩)).symm
    · have hp := congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨y, 0⟩ ⟨x, 0⟩ ⟨0, a⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, add_comm (rB (lA x a) y), hp, sub_self]
    · have hp := congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨y, 0⟩ ⟨0, a⟩ ⟨x, 0⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, ← hp, sub_self]
    · have hp := congrArg NearlyMatchedPairSum.fst (h.nearly_assoc ⟨0, a⟩ ⟨x, 0⟩ ⟨y, 0⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, hp, sub_self]
    · have hp := congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨0, b⟩ ⟨0, a⟩ ⟨x, 0⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, add_comm (rA (lB a x) b), hp, sub_self]
    · have hp := congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨0, b⟩ ⟨x, 0⟩ ⟨0, a⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, ← hp, sub_self]
    · have hp := congrArg NearlyMatchedPairSum.snd (h.nearly_assoc ⟨x, 0⟩ ⟨0, a⟩ ⟨0, b⟩)
      simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, zero_mul, mul_zero,
        map_zero, LinearMap.zero_apply, zero_add, add_zero] at hp
      rw [sub_sub, hp, sub_self]
  · rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases s with ⟨z, c⟩
    ext
    · simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, left_distrib,
        right_distrib, map_add, LinearMap.add_apply, hA.nearly_assoc x y z,
        hbB.l_apply_l_apply a b z, hbB.l_apply_r_apply a c y, hbB.r_apply_l_apply b c x]
      rw [← sub_eq_zero]
      trans (rB (lA y c) x + x * rB c y - lB c x * y - lB (rA x c) y) -
        (rB b (z * x) - x * lB b z - rB (rA z b) x) + (lB a (y * z) - rB a z * y - lB (lA z a) y)
      · abel
      · rw [h1 y x c, h2 z x b, h3 y z a]; abel
    · simp only [NearlyMatchedPairSum.mul_fst, NearlyMatchedPairSum.mul_snd, left_distrib,
        right_distrib, map_add, LinearMap.add_apply, hB.nearly_assoc a b c,
        hbA.l_apply_l_apply x y c, hbA.l_apply_r_apply x z b, hbA.r_apply_l_apply y z a]
      rw [← sub_eq_zero]
      trans (rA (lB b z) a + a * rA z b - lA z a * b - lA (rB a z) b) -
        (rA y (c * a) - a * lA y c - rA (rB c y) a) + (lA x (b * c) - rA x c * b - lA (lB c x) b)
      · abel
      · rw [h4 z b a, h5 y c a, h6 x b c]; abel

/-- Forward matched-pair theorem: `NearlyMatchedPairSum` of a matched pair is nearly associative. -/
theorem IsNearlyMatchedPair.isNearlyAssociative_sum (h : IsNearlyMatchedPair lA rA lB rB) :
    IsNearlyAssociative (NearlyMatchedPairSum lA rA lB rB) :=
  isNearlyAssociative_nearlyMatchedPairSum_iff.mpr h

end MatchedPairTheorem

/-! ### 2. Matched pairs of Lie algebras and induced commutator Lie matched pair -/

section LieMatchedPair
variable {R G H : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [LieRing H] [LieAlgebra R H]

/-- Two `R`-linear maps `ρ : G →ₗ[R] Module.End R H` and `μ : H →ₗ[R] Module.End R G` form a
matched pair of Lie algebras `(G, H)` if both are Lie algebra representations satisfying the two
derivational matched-pair identities. -/
def IsLieMatchedPair (ρ : G →ₗ[R] Module.End R H) (μ : H →ₗ[R] Module.End R G) : Prop :=
  IsLieAlgebraRep ρ ∧ IsLieAlgebraRep μ ∧
    (∀ (x : G) (a b : H), ρ x ⁅a, b⁆ - ⁅ρ x a, b⁆ - ⁅a, ρ x b⁆ + ρ (μ a x) b - ρ (μ b x) a = 0) ∧
    (∀ (x y : G) (a : H), μ a ⁅x, y⁆ - ⁅μ a x, y⁆ - ⁅x, μ a y⁆ + μ (ρ x a) y - μ (ρ y a) x = 0)

/-- Definitional unfolding of `IsLieMatchedPair`. -/
theorem isLieMatchedPair_def (ρ : G →ₗ[R] Module.End R H) (μ : H →ₗ[R] Module.End R G) :
    IsLieMatchedPair ρ μ = (IsLieAlgebraRep ρ ∧ IsLieAlgebraRep μ ∧
      (∀ (x : G) (a b : H), ρ x ⁅a, b⁆ - ⁅ρ x a, b⁆ - ⁅a, ρ x b⁆ + ρ (μ a x) b - ρ (μ b x) a = 0) ∧
      (∀ (x y : G) (a : H),
        μ a ⁅x, y⁆ - ⁅μ a x, y⁆ - ⁅x, μ a y⁆ + μ (ρ x a) y - μ (ρ y a) x = 0)) := rfl

@[simp, grind =] theorem isLieMatchedPair_iff (ρ : G →ₗ[R] Module.End R H)
    (μ : H →ₗ[R] Module.End R G) :
    IsLieMatchedPair ρ μ ↔ IsLieAlgebraRep ρ ∧ IsLieAlgebraRep μ ∧
      (∀ (x : G) (a b : H), ρ x ⁅a, b⁆ - ⁅ρ x a, b⁆ - ⁅a, ρ x b⁆ + ρ (μ a x) b - ρ (μ b x) a = 0) ∧
      (∀ (x y : G) (a : H),
        μ a ⁅x, y⁆ - ⁅μ a x, y⁆ - ⁅x, μ a y⁆ + μ (ρ x a) y - μ (ρ y a) x = 0) := Iff.rfl

end LieMatchedPair

section InducedLieMatchedPair
variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]

/-- Difference action `x ↦ l x - r x` transported to `Module.End R (UnderlyingLie B)`. -/
def nearlyBimoduleSubLieEnd (l r : A →ₗ[R] Module.End R B) :
    UnderlyingLie A →ₗ[R] Module.End R (UnderlyingLie B) :=
  (UnderlyingLie.toLinearEquiv R B).conj.toLinearMap.comp (nearlyBimoduleSubLinearMap l r)

@[simp, grind =] theorem nearlyBimoduleSubLieEnd_apply_val (l r : A →ₗ[R] Module.End R B)
    (x : UnderlyingLie A) (b : UnderlyingLie B) :
    (nearlyBimoduleSubLieEnd l r x b).val = (l x.val - r x.val) b.val := rfl

/-- Every matched pair `(A, B, lA, rA, lB, rB)` of nearly associative `R`-algebras induces a
matched pair `(UnderlyingLie A, UnderlyingLie B, lA - rA, lB - rB)` of commutator Lie algebras. -/
theorem IsNearlyMatchedPair.isLieMatchedPair
    [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
    [IsNearlyAssociative A] [IsNearlyAssociative B]
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (h : IsNearlyMatchedPair lA rA lB rB) :
    IsLieMatchedPair (nearlyBimoduleSubLieEnd lA rA) (nearlyBimoduleSubLieEnd lB rB) := by
  rcases h with ⟨_, _, hbA, hbB, h1, h2, h3, h4, h5, h6⟩
  have hrepA : IsLieAlgebraRep (nearlyBimoduleSubLieEnd lA rA) := fun x y ↦ by
    ext b; simpa [nearlyBimoduleSubLieEnd_apply_val] using
      DFunLike.congr_fun (hbA.isLieAlgebraRep_sub x y) b.val
  have hrepB : IsLieAlgebraRep (nearlyBimoduleSubLieEnd lB rB) := fun a b ↦ by
    ext x; simpa [nearlyBimoduleSubLieEnd_apply_val] using
      DFunLike.congr_fun (hbB.isLieAlgebraRep_sub a b) x.val
  refine ⟨hrepA, hrepB, fun ⟨x⟩ ⟨a⟩ ⟨b⟩ ↦ ?_, fun ⟨x⟩ ⟨y⟩ ⟨a⟩ ↦ ?_⟩
  · ext; simp only [nearlyBimoduleSubLieEnd_apply_val, UnderlyingLie.bracket_val,
      UnderlyingLie.sub_val, UnderlyingLie.add_val, UnderlyingLie.zero_val,
      map_sub, LinearMap.sub_apply, mul_sub, sub_mul]
    trans (lA x (a * b) - rA x b * a - lA (lB b x) a) -
        (lA x (b * a) - rA x a * b - lA (lB a x) b) - (rA x (a * b) - b * lA x a - rA (rB a x) b) +
        (rA x (b * a) - a * lA x b - rA (rB b x) a) -
        (rA (lB a x) b + b * rA x a - lA x b * a - lA (rB b x) a) +
        (rA (lB b x) a + a * rA x b - lA x a * b - lA (rB a x) b)
    · abel
    · rw [h6 x a b, h6 x b a, h5 x a b, h5 x b a, h4 x a b, h4 x b a]; abel
  · ext; simp only [nearlyBimoduleSubLieEnd_apply_val, UnderlyingLie.bracket_val,
      UnderlyingLie.sub_val, UnderlyingLie.add_val, UnderlyingLie.zero_val,
      map_sub, LinearMap.sub_apply, mul_sub, sub_mul]
    trans (lB a (x * y) - rB a y * x - lB (lA y a) x) -
        (lB a (y * x) - rB a x * y - lB (lA x a) y) - (rB a (x * y) - y * lB a x - rB (rA x a) y) +
        (rB a (y * x) - x * lB a y - rB (rA y a) x) -
        (rB (lA x a) y + y * rB a x - lB a y * x - lB (rA y a) x) +
        (rB (lA y a) x + x * rB a y - lB a x * y - lB (rA x a) y)
    · abel
    · rw [h3 x y a, h3 y x a, h2 x y a, h2 y x a, h1 x y a, h1 y x a]; abel

end InducedLieMatchedPair

/-! ### 3. Dual matched-pair criterion and sign erratum counterexample -/

/-- Algebra carrier on `Module.Dual R A` associated with an `R`-bilinear multiplication `μ`. -/
abbrev DualAlg {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) := BilinAlg μ

/-- Canonical `R`-linear equivalence between `DualAlg μ` and `Module.Dual R A`. -/
abbrev DualAlg.toDualEquiv {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    DualAlg μ ≃ₗ[R] Module.Dual R A := BilinAlg.toLinearEquiv μ

section DualPrimalDefs
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module.IsReflexive R A]

/-- Primal action `L_∘* : Module.Dual R A →ₗ[R] Module.End R A` (`b (L_∘*(a) x) = μ a b x`). -/
noncomputable def dualLeftOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Dual R A →ₗ[R] Module.End R A where
  toFun a :=
    (Module.evalEquiv R A).symm.toLinearMap.comp ((μ a).dualMap.comp (Module.Dual.eval R A))
  map_add' _ _ := (by ext x; apply (Module.evalEquiv R A).injective; ext b; simp)
  map_smul' _ _ := (by ext x; apply (Module.evalEquiv R A).injective; ext b; simp)

/-- Primal action `R_∘* : Module.Dual R A →ₗ[R] Module.End R A` (`b (R_∘*(a) x) = μ b a x`). -/
noncomputable def dualRightOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Dual R A →ₗ[R] Module.End R A where
  toFun a :=
    (Module.evalEquiv R A).symm.toLinearMap.comp ((μ.flip a).dualMap.comp (Module.Dual.eval R A))
  map_add' _ _ := (by ext x; apply (Module.evalEquiv R A).injective; ext b; simp)
  map_smul' _ _ := (by ext x; apply (Module.evalEquiv R A).injective; ext b; simp)

@[simp, grind =] theorem apply_dualLeftOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (b a : Module.Dual R A) (x : A) : b (dualLeftOnPrimal μ a x) = μ a b x := by
  simp [dualLeftOnPrimal]
@[simp, grind =] theorem apply_dualRightOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (b a : Module.Dual R A) (x : A) : b (dualRightOnPrimal μ a x) = μ b a x := by
  simp [dualRightOnPrimal]

variable (R) in
private theorem eq_zero_iff_forall_dual_eq_zero (x : A) :
    x = 0 ↔ ∀ b : Module.Dual R A, b x = 0 :=
  ⟨fun h b ↦ by simp [h], fun h ↦ (Module.bijective_dual_eval R A).injective
    (LinearMap.ext fun b ↦ by simpa using h b)⟩

/-- Left action `R_∘* : DualAlg μ →ₗ[R] Module.End R A` of `DualAlg μ` on `A`. -/
noncomputable def DualAlg.rightOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    DualAlg μ →ₗ[R] Module.End R A :=
  (dualRightOnPrimal μ).comp (DualAlg.toDualEquiv μ).toLinearMap
/-- Right action `L_∘* : DualAlg μ →ₗ[R] Module.End R A` of `DualAlg μ` on `A`. -/
noncomputable def DualAlg.leftOnPrimal
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    DualAlg μ →ₗ[R] Module.End R A :=
  (dualLeftOnPrimal μ).comp (DualAlg.toDualEquiv μ).toLinearMap
@[simp, grind =] theorem DualAlg.rightOnPrimal_apply
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (a : DualAlg μ) (x : A) :
    DualAlg.rightOnPrimal μ a x = dualRightOnPrimal μ a.val x := rfl
@[simp, grind =] theorem DualAlg.leftOnPrimal_apply
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (a : DualAlg μ) (x : A) :
    DualAlg.leftOnPrimal μ a x = dualLeftOnPrimal μ a.val x := rfl
end DualPrimalDefs

section DualCoadjointDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left action `R_·* : A →ₗ[R] Module.End R (DualAlg μ)` on `DualAlg μ`. -/
def DualAlg.coadjointLeft (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    A →ₗ[R] Module.End R (DualAlg μ) where
  toFun x := (DualAlg.toDualEquiv μ).symm.conj (dualAct (rightMulOp R A) x)
  map_add' _ _ := (by apply LinearMap.ext; intro a; apply BilinAlg.ext; ext z; simp)
  map_smul' _ _ := (by apply LinearMap.ext; intro a; apply BilinAlg.ext; ext z; simp)
/-- Right action `L_·* : A →ₗ[R] Module.End R (DualAlg μ)` on `DualAlg μ`. -/
def DualAlg.coadjointRight (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    A →ₗ[R] Module.End R (DualAlg μ) where
  toFun x := (DualAlg.toDualEquiv μ).symm.conj (dualAct (leftMulOp R A) x)
  map_add' _ _ := (by apply LinearMap.ext; intro a; apply BilinAlg.ext; ext z; simp)
  map_smul' _ _ := (by apply LinearMap.ext; intro a; apply BilinAlg.ext; ext z; simp)
@[simp, grind =] theorem DualAlg.coadjointLeft_val
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (x : A) (a : DualAlg μ) :
    (DualAlg.coadjointLeft μ x a).val = dualAct (rightMulOp R A) x a.val := rfl
@[simp, grind =] theorem DualAlg.coadjointRight_val
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) (x : A) (a : DualAlg μ) :
    (DualAlg.coadjointRight μ x a).val = dualAct (leftMulOp R A) x a.val := rfl
end DualCoadjointDefs

section DualPrimalTheorems
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.IsReflexive R A]

private theorem dual_mp4_pairing (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (x y : A) (a b : Module.Dual R A) :
    b (dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
        dualRightOnPrimal μ a y * x - dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x) =
      (DualAlg.coadjointRight μ (DualAlg.rightOnPrimal μ ⟨a⟩ x) ⟨b⟩ +
        (⟨b⟩ : DualAlg μ) * DualAlg.coadjointRight μ x ⟨a⟩ -
        DualAlg.coadjointLeft μ x ⟨b⟩ * ⟨a⟩ -
        DualAlg.coadjointLeft μ (DualAlg.leftOnPrimal μ ⟨b⟩ x) ⟨a⟩).val y := by
  have t3 : b (dualRightOnPrimal μ a y * x) = μ (dualAct (rightMulOp R A) x b) a y :=
    apply_dualRightOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  have t4 : b (dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x) =
      a (y * dualLeftOnPrimal μ b x) :=
    (apply_dualRightOnPrimal μ b (dualAct (leftMulOp R A) y a) x).trans
      (apply_dualLeftOnPrimal μ (dualAct (leftMulOp R A) y a) b x).symm
  simp only [map_sub, map_add, t3, t4, apply_dualRightOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.rightOnPrimal_apply, DualAlg.leftOnPrimal_apply,
    BilinAlg.sub_val, BilinAlg.add_val, BilinAlg.mul_val, LinearMap.sub_apply, LinearMap.add_apply,
    dualAct_apply, leftMulOp_apply, rightMulOp_apply]

private theorem dual_mp5_pairing (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (x y : A) (a b : Module.Dual R A) :
    b (dualRightOnPrimal μ a (x * y) - dualLeftOnPrimal μ a y * x -
        dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x) =
      (DualAlg.coadjointRight μ x (⟨b⟩ * ⟨a⟩) - (⟨a⟩ : DualAlg μ) * DualAlg.coadjointLeft μ x ⟨b⟩ -
        DualAlg.coadjointRight μ (DualAlg.leftOnPrimal μ ⟨b⟩ x) ⟨a⟩).val y := by
  have t2 : b (dualLeftOnPrimal μ a y * x) = μ a (dualAct (rightMulOp R A) x b) y :=
    apply_dualLeftOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  have t3 : b (dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x) =
      a (dualLeftOnPrimal μ b x * y) :=
    (apply_dualRightOnPrimal μ b (dualAct (rightMulOp R A) y a) x).trans
      (apply_dualLeftOnPrimal μ (dualAct (rightMulOp R A) y a) b x).symm
  simp only [map_sub, t2, t3, apply_dualRightOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.leftOnPrimal_apply, BilinAlg.sub_val, BilinAlg.mul_val,
    LinearMap.sub_apply, dualAct_apply, leftMulOp_apply]

private theorem dual_mp6_pairing (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    (x y : A) (a b : Module.Dual R A) :
    b (dualLeftOnPrimal μ a (x * y) - y * dualRightOnPrimal μ a x -
        dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y) =
      (DualAlg.coadjointLeft μ y (⟨a⟩ * ⟨b⟩) - DualAlg.coadjointRight μ y ⟨b⟩ * ⟨a⟩ -
        DualAlg.coadjointLeft μ (DualAlg.rightOnPrimal μ ⟨b⟩ y) ⟨a⟩).val x := by
  have t2 : b (y * dualRightOnPrimal μ a x) = μ (dualAct (leftMulOp R A) y b) a x :=
    apply_dualRightOnPrimal μ (dualAct (leftMulOp R A) y b) a x
  have t3 : b (dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y) =
      a (x * dualRightOnPrimal μ b y) :=
    (apply_dualLeftOnPrimal μ b (dualAct (leftMulOp R A) x a) y).trans
      (apply_dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) b y).symm
  simp only [map_sub, t2, t3, apply_dualLeftOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.rightOnPrimal_apply, BilinAlg.sub_val, BilinAlg.mul_val,
    LinearMap.sub_apply, dualAct_apply, rightMulOp_apply]

/-- Sharp characterization of when `(A, DualAlg μ, R_·*, L_·*, R_∘*, L_∘*)` is a matched pair of
nearly associative algebras for a reflexive `R`-algebra `A`. -/
theorem isNearlyMatchedPair_dual_iff
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) ↔
      IsNearlyAssociative A ∧ IsNearlyAssociative (DualAlg μ) ∧
        IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) ∧
        IsNearlyBimodule (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) ∧
        (∀ (x y : A) (a : Module.Dual R A),
          dualLeftOnPrimal μ (dualAct (rightMulOp R A) x a) y + y * dualLeftOnPrimal μ a x -
            dualRightOnPrimal μ a y * x -
            dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0) ∧
        (∀ (x y : A) (a : Module.Dual R A),
          dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
            dualRightOnPrimal μ a y * x -
            dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0) ∧
        (∀ (x y : A) (a : Module.Dual R A),
          dualLeftOnPrimal μ a (x * y) - y * dualRightOnPrimal μ a x -
            dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y = 0) ∧
        (∀ (x y : A) (a : Module.Dual R A),
          dualRightOnPrimal μ a (x * y) - dualLeftOnPrimal μ a y * x -
            dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x = 0) := by
  have hbA : IsNearlyBimodule (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ) ↔
      IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) :=
    isNearlyBimodule_congr (DualAlg.toDualEquiv μ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hmp4 : (∀ (x : A) (a b : DualAlg μ),
        DualAlg.coadjointRight μ (DualAlg.rightOnPrimal μ a x) b +
          b * DualAlg.coadjointRight μ x a - DualAlg.coadjointLeft μ x b * a -
          DualAlg.coadjointLeft μ (DualAlg.leftOnPrimal μ b x) a = 0) ↔
      ∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
          dualRightOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0 :=
    ⟨fun h x y a ↦ (eq_zero_iff_forall_dual_eq_zero R _).mpr fun b ↦ by
        rw [dual_mp4_pairing, h x ⟨a⟩ ⟨b⟩]; rfl,
      fun h x a b ↦ BilinAlg.ext (LinearMap.ext fun y ↦ by
        rw [← dual_mp4_pairing μ x y a.val b.val, h x y a.val, map_zero]; rfl)⟩
  have hmp5 : (∀ (x : A) (a b : DualAlg μ),
        DualAlg.coadjointRight μ x (a * b) - b * DualAlg.coadjointLeft μ x a -
          DualAlg.coadjointRight μ (DualAlg.leftOnPrimal μ a x) b = 0) ↔
      ∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal μ a (x * y) - dualLeftOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x = 0 :=
    ⟨fun h x y a ↦ (eq_zero_iff_forall_dual_eq_zero R _).mpr fun b ↦ by
        rw [dual_mp5_pairing, h x ⟨b⟩ ⟨a⟩]; rfl,
      fun h x a b ↦ BilinAlg.ext (LinearMap.ext fun y ↦ by
        rw [← dual_mp5_pairing μ x y b.val a.val, h x y b.val, map_zero]; rfl)⟩
  have hmp6 : (∀ (x : A) (a b : DualAlg μ),
        DualAlg.coadjointLeft μ x (a * b) - DualAlg.coadjointRight μ x b * a -
          DualAlg.coadjointLeft μ (DualAlg.rightOnPrimal μ b x) a = 0) ↔
      ∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal μ a (x * y) - y * dualRightOnPrimal μ a x -
          dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y = 0 :=
    ⟨fun h x y a ↦ (eq_zero_iff_forall_dual_eq_zero R _).mpr fun b ↦ by
        rw [dual_mp6_pairing, h y ⟨a⟩ ⟨b⟩]; rfl,
      fun h x a b ↦ BilinAlg.ext (LinearMap.ext fun y ↦ by
        rw [← dual_mp6_pairing μ y x a.val b.val, h y x a.val, map_zero]; rfl)⟩
  rw [isNearlyMatchedPair_iff, hbA, hmp4, hmp5, hmp6]
  exact ⟨fun ⟨hA, hB, hcA, hcB, h1, h2, h3, hd4, _, _⟩ ↦
      ⟨hA, hB, hcA, hcB, fun x y a ↦ h1 x y ⟨a⟩, hd4, fun x y a ↦ h2 x y ⟨a⟩,
        fun x y a ↦ h3 x y ⟨a⟩⟩,
    fun ⟨hA, hB, hcA, hcB, h1, hd4, h2, h3⟩ ↦
      ⟨hA, hB, hcA, hcB, fun x y a ↦ h1 x y a.val, fun x y a ↦ h2 x y a.val,
        fun x y a ↦ h3 x y a.val, hd4, h3, h2⟩⟩

/-- When `A` and `DualAlg μ` are commutative nearly associative algebras on reflexive `A`,
`(A, DualAlg μ, R_·*, L_·*, R_∘*, L_∘*)` is a matched pair iff the three primal equations hold. -/
theorem isNearlyMatchedPair_dual_comm_iff [IsNearlyAssociative A]
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
    [IsNearlyAssociative (DualAlg μ)] (hcommA : ∀ x y : A, x * y = y * x)
    (hcommD : ∀ a b : Module.Dual R A, μ a b = μ b a) :
    IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) ↔
      (∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal μ (dualAct (rightMulOp R A) x a) y + y * dualLeftOnPrimal μ a x -
          dualRightOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal μ a (x * y) - y * dualRightOnPrimal μ a x -
          dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal μ a (x * y) - dualLeftOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x = 0) := by
  have hLR : leftMulOp R A = rightMulOp R A := by ext x y; exact hcommA x y
  have hLROnP : dualRightOnPrimal μ = dualLeftOnPrimal μ := by
    ext a x; apply (Module.evalEquiv R A).injective; ext b; simp [hcommD b a]
  have hbD : IsNearlyBimodule (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) := by
    have hassoc : ∀ a b c : Module.Dual R A, μ (μ a b) c = μ a (μ b c) := fun a b c ↦
      congrArg BilinAlg.val ((IsNearlyAssociative.mul_assoc_of_mul_comm
        (fun p q : DualAlg μ ↦ BilinAlg.ext (hcommD p.val q.val))) ⟨a⟩ ⟨b⟩ ⟨c⟩)
    rw [isNearlyBimodule_iff_apply]
    refine ⟨fun a b x ↦ ?_, fun a b x ↦ ?_, fun a b x ↦ ?_⟩
    · rw [← sub_eq_zero]; apply (eq_zero_iff_forall_dual_eq_zero R _).mpr; intro c
      simp only [DualAlg.rightOnPrimal_apply, DualAlg.leftOnPrimal_apply, map_sub,
        apply_dualRightOnPrimal, apply_dualLeftOnPrimal, sub_eq_zero]
      rw [hcommD c a.val, hassoc a.val c b.val, hcommD c b.val]
    · rw [← sub_eq_zero]; apply (eq_zero_iff_forall_dual_eq_zero R _).mpr; intro c
      simp only [DualAlg.rightOnPrimal_apply, DualAlg.leftOnPrimal_apply, BilinAlg.mul_val,
        map_sub, apply_dualRightOnPrimal, apply_dualLeftOnPrimal, sub_eq_zero]
      rw [hcommD c a.val, ← hassoc b.val a.val c, hcommD (μ b.val a.val) c]
    · rw [← sub_eq_zero]; apply (eq_zero_iff_forall_dual_eq_zero R _).mpr; intro c
      simp only [DualAlg.rightOnPrimal_apply, DualAlg.leftOnPrimal_apply, BilinAlg.mul_val,
        map_sub, apply_dualRightOnPrimal, apply_dualLeftOnPrimal, sub_eq_zero]
      rw [hassoc a.val c b.val, hcommD c b.val, ← hassoc a.val b.val c]
  rw [isNearlyMatchedPair_dual_iff]
  refine ⟨fun ⟨_, _, _, _, h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨‹_›, ‹_›, isNearlyBimodule_coadjoint_of_mul_comm hcommA, hbD,
      h1, fun x y a ↦ ?_, h2, h3⟩⟩
  have h1' := h1 x y a
  rw [← hLR, hLROnP] at h1'
  rw [hLROnP, hcommA (dualLeftOnPrimal μ a x) y, add_comm (y * dualLeftOnPrimal μ a x)]
  exact h1'

end DualPrimalTheorems

/-- Bilinear multiplication `(x₀, x₁) * (y₀, y₁) = (0, x₁ * y₁)` on `Fin 2 → R`. -/
def dualSignBilin (R : Type*) [CommRing R] :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R (fun u v ↦ ![0, u 1 * v 1])
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)

/-- Two-dimensional commutative associative algebra `(x₀, x₁) * (y₀, y₁) = (0, x₁ * y₁)`. -/
abbrev DualSignTwoAlg (R : Type*) [CommRing R] := BilinAlg (dualSignBilin R)

namespace DualSignTwoAlg
/-- First basis vector `e₀ = (1, 0)` of `DualSignTwoAlg R`. -/
def e₀ (R : Type*) [CommRing R] : DualSignTwoAlg R := ⟨(![1, 0] : Fin 2 → R)⟩
/-- Second basis vector `e₁ = (0, 1)` of `DualSignTwoAlg R`. -/
def e₁ (R : Type*) [CommRing R] : DualSignTwoAlg R := ⟨(![0, 1] : Fin 2 → R)⟩

section CommRing
variable {R : Type*} [CommRing R]

/-- `DualSignTwoAlg R` is nearly associative over any commutative ring `R`. -/
instance instIsNearlyAssociative : IsNearlyAssociative (DualSignTwoAlg R) where
  nearly_assoc _ _ _ := (by apply BilinAlg.ext; ext i; (fin_cases i <;> simp [dualSignBilin]); ring)

private theorem mul_comm (x y : DualSignTwoAlg R) : x * y = y * x := by
  apply BilinAlg.ext; ext i; (fin_cases i <;> simp [dualSignBilin]); ring
private theorem e₀_mul (x : DualSignTwoAlg R) : e₀ R * x = 0 := by
  apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.zero_val]; ext i
  fin_cases i <;> simp [e₀, dualSignBilin]
private theorem mul_e₀ (x : DualSignTwoAlg R) : x * e₀ R = 0 := by
  apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.zero_val]; ext i
  fin_cases i <;> simp [e₀, dualSignBilin]
private theorem e₁_mul (x : DualSignTwoAlg R) : e₁ R * x = x.val 1 • e₁ R := by
  apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.smul_val]; ext i
  fin_cases i <;> simp [e₁, dualSignBilin]
private theorem mul_e₁ (x : DualSignTwoAlg R) : x * e₁ R = x.val 1 • e₁ R := by
  apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.smul_val]; ext i
  fin_cases i <;> simp [e₁, dualSignBilin]
private theorem mk_eq_linear_comb (c₀ c₁ : R) :
    (⟨(![c₀, c₁] : Fin 2 → R)⟩ : DualSignTwoAlg R) = c₀ • e₀ R + c₁ • e₁ R := by
  apply BilinAlg.ext; rw [BilinAlg.add_val, BilinAlg.smul_val, BilinAlg.smul_val]; ext i
  fin_cases i <;> simp [e₀, e₁]

private def primalAct (b : Module.Dual R (DualSignTwoAlg R)) (z : DualSignTwoAlg R) :
    DualSignTwoAlg R :=
  ⟨(![b (e₀ R) * z.val 0 + b (e₁ R) * z.val 1, b (e₀ R) * z.val 1] : Fin 2 → R)⟩

private theorem primal_act_eqs (x y : DualSignTwoAlg R) (a : Module.Dual R (DualSignTwoAlg R)) :
    (primalAct (dualAct (rightMulOp R (DualSignTwoAlg R)) x a) y + y * primalAct a x -
        primalAct a y * x - primalAct (dualAct (leftMulOp R (DualSignTwoAlg R)) y a) x = 0) ∧
      (primalAct a (x * y) - y * primalAct a x -
        primalAct (dualAct (leftMulOp R (DualSignTwoAlg R)) x a) y = 0) ∧
      (primalAct a (x * y) - primalAct a y * x -
        primalAct (dualAct (rightMulOp R (DualSignTwoAlg R)) y a) x = 0) := by
  refine ⟨by
      simp only [primalAct, dualAct_apply, leftMulOp_apply, rightMulOp_apply, e₀_mul, mul_e₀,
        e₁_mul, mul_e₁, map_zero, map_smul, smul_eq_mul]
      apply BilinAlg.ext; rw [BilinAlg.sub_val, BilinAlg.sub_val, BilinAlg.add_val,
        BilinAlg.mul_val, BilinAlg.mul_val, BilinAlg.zero_val]
      ext i; (fin_cases i <;> simp [dualSignBilin]); all_goals ring,
    by
      simp only [primalAct, dualAct_apply, leftMulOp_apply, mul_e₀, mul_e₁, map_zero, map_smul,
        smul_eq_mul]
      apply BilinAlg.ext; rw [BilinAlg.sub_val, BilinAlg.sub_val, BilinAlg.mul_val,
        BilinAlg.mul_val, BilinAlg.zero_val]
      ext i; (fin_cases i <;> simp [dualSignBilin]); all_goals ring,
    by
      simp only [primalAct, dualAct_apply, rightMulOp_apply, e₀_mul, e₁_mul, map_zero, map_smul,
        smul_eq_mul]
      apply BilinAlg.ext; rw [BilinAlg.sub_val, BilinAlg.sub_val, BilinAlg.mul_val,
        BilinAlg.mul_val, BilinAlg.zero_val]
      ext i; (fin_cases i <;> simp [dualSignBilin]); all_goals ring⟩

private theorem sign_witness_snd (a : Module.Dual R (DualSignTwoAlg R))
    (ha₀ : a (e₀ R) = 1) (ha₁ : a (e₁ R) = 0) :
    (primalAct (dualAct (rightMulOp R (DualSignTwoAlg R)) (e₁ R) a) (e₁ R) -
      e₁ R * primalAct a (e₁ R) - primalAct a (e₁ R) * e₁ R -
      primalAct (dualAct (leftMulOp R (DualSignTwoAlg R)) (e₁ R) a) (e₁ R)).val 1 = -1 - 1 := by
  simp only [primalAct, dualAct_apply, leftMulOp_apply, rightMulOp_apply, e₁_mul, mul_e₁,
    map_smul, smul_eq_mul, ha₀, ha₁]
  rw [BilinAlg.sub_val, BilinAlg.sub_val, BilinAlg.sub_val, BilinAlg.smul_val]
  simp [e₁, Fin.isValue]
end CommRing
end DualSignTwoAlg

/-- Over any characteristic-zero field `K`, the `2`-dimensional commutative associative algebra
`DualSignTwoAlg K` admits a commutative associative dual-numbers multiplication `μ` on its dual
space forming a matched pair `(DualSignTwoAlg K, DualAlg μ)`, yet replacing `+ y * L_∘*(a) x` with
`- y * L_∘*(a) x` in the first primal matched-pair identity fails (`(0, -2) ≠ 0`). -/
theorem exists_dual_matchedPair_sign_counterexample (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (DualSignTwoAlg K) = 2 ∧
    ∃ μ : Module.Dual K (DualSignTwoAlg K) →ₗ[K]
        Module.Dual K (DualSignTwoAlg K) →ₗ[K] Module.Dual K (DualSignTwoAlg K),
      (∀ x y : DualSignTwoAlg K,
        (leftMulOp K (DualSignTwoAlg K) x).comp (rightMulOp K (DualSignTwoAlg K) y) =
          (rightMulOp K (DualSignTwoAlg K) y).comp (leftMulOp K (DualSignTwoAlg K) x)) ∧
      IsNearlyAssociative (DualAlg μ) ∧
      IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
        (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) ∧
      ∃ (x y : DualSignTwoAlg K) (a : Module.Dual K (DualSignTwoAlg K)),
        dualLeftOnPrimal μ (dualAct (rightMulOp K (DualSignTwoAlg K)) x a) y -
          y * dualLeftOnPrimal μ a x - dualRightOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (leftMulOp K (DualSignTwoAlg K)) y a) x ≠ 0 := by
  have hfin : Module.finrank K (DualSignTwoAlg K) = 2 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv (dualSignBilin K)),
      Module.finrank_pi, Fintype.card_fin]
  let e₀ := DualSignTwoAlg.e₀ K; let e₁ := DualSignTwoAlg.e₁ K
  let μ : Module.Dual K (DualSignTwoAlg K) →ₗ[K]
      Module.Dual K (DualSignTwoAlg K) →ₗ[K] Module.Dual K (DualSignTwoAlg K) :=
    LinearMap.mk₂ K
      (fun a b ↦
        { toFun := fun u ↦ (a e₀ * b e₀) * u.val 0 + (a e₀ * b e₁ + a e₁ * b e₀) * u.val 1
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring })
      (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)
      (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)
  have hLRcomm : ∀ x y : DualSignTwoAlg K,
      (leftMulOp K (DualSignTwoAlg K) x).comp (rightMulOp K (DualSignTwoAlg K) y) =
        (rightMulOp K (DualSignTwoAlg K) y).comp (leftMulOp K (DualSignTwoAlg K) x) :=
    fun x y ↦ LinearMap.ext fun z ↦
      (IsNearlyAssociative.mul_assoc_of_mul_comm DualSignTwoAlg.mul_comm x z y).symm
  have hD : IsNearlyAssociative (DualAlg μ) := BilinAlg.isNearlyAssociative_iff_bilin.mpr
    fun a b c ↦ by ext u; simp [μ, e₀, e₁, DualSignTwoAlg.e₀, DualSignTwoAlg.e₁]; ring
  have hcommD : ∀ a b : Module.Dual K (DualSignTwoAlg K), μ a b = μ b a := fun a b ↦ by
    ext u; simp [μ]; ring
  have hLval : ∀ (a : Module.Dual K (DualSignTwoAlg K)) (x : DualSignTwoAlg K),
      dualLeftOnPrimal μ a x = DualSignTwoAlg.primalAct a x := by
    intro a x; rw [← sub_eq_zero]; apply (eq_zero_iff_forall_dual_eq_zero K _).mpr; intro b
    rw [map_sub, apply_dualLeftOnPrimal, DualSignTwoAlg.primalAct,
      DualSignTwoAlg.mk_eq_linear_comb, map_add, map_smul, map_smul]; simp [μ, e₀, e₁]; ring
  have hRval : ∀ (a : Module.Dual K (DualSignTwoAlg K)) (x : DualSignTwoAlg K),
      dualRightOnPrimal μ a x = DualSignTwoAlg.primalAct a x := by
    intro a x; rw [← sub_eq_zero]; apply (eq_zero_iff_forall_dual_eq_zero K _).mpr; intro b
    rw [map_sub, apply_dualRightOnPrimal, DualSignTwoAlg.primalAct,
      DualSignTwoAlg.mk_eq_linear_comb, map_add, map_smul, map_smul]; simp [μ, e₀, e₁]; ring
  have hMP : IsNearlyMatchedPair (DualAlg.coadjointLeft μ) (DualAlg.coadjointRight μ)
      (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) := by
    have : IsNearlyAssociative (DualAlg μ) := hD
    exact (isNearlyMatchedPair_dual_comm_iff μ DualSignTwoAlg.mul_comm hcommD).mpr
      ⟨fun x y a ↦ by simpa only [hLval, hRval] using (DualSignTwoAlg.primal_act_eqs x y a).1,
        fun x y a ↦ by simpa only [hLval, hRval] using (DualSignTwoAlg.primal_act_eqs x y a).2.1,
        fun x y a ↦ by simpa only [hLval, hRval] using (DualSignTwoAlg.primal_act_eqs x y a).2.2⟩
  let a₀ : Module.Dual K (DualSignTwoAlg K) :=
    (LinearMap.proj 0).comp (BilinAlg.toLinearEquiv (dualSignBilin K)).toLinearMap
  refine ⟨hfin, μ, hLRcomm, hD, hMP, e₁, e₁, a₀, fun hbad ↦ ?_⟩
  have hsnd : (-1 : K) - 1 = 0 := by
    have hval := congrArg (fun w ↦ w.val 1) hbad
    rw [BilinAlg.zero_val, Pi.zero_apply] at hval
    simp only [hLval, hRval] at hval
    exact (DualSignTwoAlg.sign_witness_snd a₀ rfl rfl).symm.trans hval
  have htwo : (2 : K) = 0 := by linear_combination -hsnd
  exact two_ne_zero htwo

end Papers.arxiv_2101_12377
