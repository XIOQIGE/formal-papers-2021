module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2112_00276.SymmetricSporadic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Projective Special Linear Sub-Orbit Sporadic `(13, 6)`-Regular Graph

This module formalizes the sporadic arc-transitive `PSL(2, 13)` sub-orbit construction of a
`(13, 6)`-regular simple graph of order `28` from Conder, Schillewaert, and Verret, *Parameters for
certain locally-regular graphs* (`arXiv:2112.00276v1`), proved under standard Lean axioms:
`metacyclic39Group` (`C_{13} ⋊_3 C_3`) of order `39`, `Nat.card PSL(2, ZMod 13) = 1092`, single
conjugacy class of subgroups of order `39` in `PSL(2, ZMod 13)`, the `28`-element signed-ray model
`SignedRay13` with self-paired sub-orbit lengths `[1, 1, 13, 13]`, connectedness, arc-transitivity,
and `(13, 6)`-regularity of `psl2_13SporadicGraph`, isomorphism with `psl2_13AltSporadicGraph`,
`(PSL(2, ZMod 13) × Multiplicative (ZMod 2)) ≃* Aut(psl2_13SporadicGraph)`, and transfer to any
subgroup `K ≤ PSL(2, ZMod 13)` of order `39` and either length-`13` sub-orbit.

## Main declarations

- `Papers.arxiv_2112_00276.metacyclic39Group`, `Papers.arxiv_2112_00276.card_psl2_13`,
  `Papers.arxiv_2112_00276.psl2_13Subgroup39`,
  `Papers.arxiv_2112_00276.exists_conj_psl2_13Subgroup39_of_card_eq`,
  `Papers.arxiv_2112_00276.SignedRay13`, `Papers.arxiv_2112_00276.psl2_13SubOrbit`,
  `Papers.arxiv_2112_00276.ncard_psl2_13SubOrbit`,
  `Papers.arxiv_2112_00276.forall_isSelfPairedSubOrbit_psl2_13Subgroup39`,
  `Papers.arxiv_2112_00276.psl2_13SporadicGraph`,
  `Papers.arxiv_2112_00276.psl2_13SporadicIsoAlt`,
  `Papers.arxiv_2112_00276.isArcTransitive_psl2_13SporadicGraph`,
  `Papers.arxiv_2112_00276.isKTRegular_psl2_13SporadicGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_thirteen_six`,
  `Papers.arxiv_2112_00276.psl2_13SporadicAutMulEquiv`,
  `Papers.arxiv_2112_00276.exists_psl2_13Subgroup39_sporadicGraph`.

## Source correspondence

`main.tex` (Section 5, , ,
lines 379--386): `metacyclic39Group`, `card_psl2_13`, `psl2_13Subgroup39`,
`exists_conj_psl2_13Subgroup39_of_card_eq`, `psl2_13SubOrbit`, `ncard_psl2_13SubOrbit`,
`forall_isSelfPairedSubOrbit_psl2_13Subgroup39`, `psl2_13SporadicGraph`,
`isArcTransitive_psl2_13SporadicGraph`, `isKTRegular_psl2_13SporadicGraph`,
`existsKTRegular_thirteen_six`, `psl2_13SporadicAutMulEquiv`,
`exists_psl2_13Subgroup39_sporadicGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open SimpleGraph
open scoped MatrixGroups

/-! ### 1. Metacyclic Group `C_{13} ⋊_3 C_3`, Order of `PSL(2, 13)`, and Subgroup of Order `39` -/

section MetacyclicAndPSL2Order

private lemma three_pow_add_val_mod3 (a b : ZMod 3) :
    (3 : ZMod 13) ^ (a + b).val = (3 : ZMod 13) ^ a.val * (3 : ZMod 13) ^ b.val := by
  revert a b; decide
private lemma three_pow_neg_val_mul (a : ZMod 3) :
    (3 : ZMod 13) ^ (-a).val * (3 : ZMod 13) ^ a.val = 1 := by revert a; decide
private lemma zmod13_mul_pow_eleven {x : ZMod 13} (hx : x ≠ 0) : x * x ^ 11 = 1 := by
  revert x hx; decide
private lemma zmod13_pow_eleven_mul {x : ZMod 13} (hx : x ≠ 0) : x ^ 11 * x = 1 := by
  revert x hx; decide
private lemma zmod13_mul_eq_zero {x y : ZMod 13} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  revert x y h; decide

/-- Action of `Multiplicative (ZMod 3)` on `Multiplicative (ZMod 13)` scaling by `3 : ZMod 13`. -/
def metacyclic39Act : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 13)) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        ((3 : ZMod 13) ^ (Multiplicative.toAdd u).val * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd
        ((3 : ZMod 13) ^ (-Multiplicative.toAdd u).val * Multiplicative.toAdd x)
      left_inv := by
        intro x; exact Multiplicative.toAdd.injective (by simp [← mul_assoc, three_pow_neg_val_mul])
      right_inv := by
        intro x; apply Multiplicative.toAdd.injective
        have h := three_pow_neg_val_mul (-Multiplicative.toAdd u)
        rw [neg_neg] at h; simp [← mul_assoc, h]
      map_mul' := by
        intro x y; exact Multiplicative.toAdd.injective (by simp [toAdd_mul, mul_add]) }
  map_one' := by ext x; exact Multiplicative.toAdd.injective (by simp)
  map_mul' u v := by
    ext x; exact Multiplicative.toAdd.injective
      (by simp [toAdd_mul, three_pow_add_val_mod3, mul_assoc])
@[simp]
theorem toAdd_metacyclic39Act_apply (u : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 13)) :
    Multiplicative.toAdd (metacyclic39Act u x) =
      (3 : ZMod 13) ^ (Multiplicative.toAdd u).val * Multiplicative.toAdd x := rfl
/-- The metacyclic group `C_{13} ⋊_3 C_3` of order `39`. -/
abbrev metacyclic39Group : Type :=
  Multiplicative (ZMod 13) ⋊[metacyclic39Act] Multiplicative (ZMod 3)
/-- `metacyclic39Group` has cardinality `39`. -/
theorem card_metacyclic39Group : Nat.card metacyclic39Group = 39 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]; simp [Nat.card_eq_fintype_card]

private lemma sl2_mul_apply (A B : SL(2, ZMod 13)) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
private lemma sl2_smul_apply (A : SL(2, ZMod 13)) (v : Fin 2 → ZMod 13) (i : Fin 2) :
    (A • v) i = A.1 i 0 * v 0 + A.1 i 1 * v 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private abbrev NonzeroVec13 : Type := {v : Fin 2 → ZMod 13 // v ≠ 0}
private lemma sl2_smul_ne_zero (A : SL(2, ZMod 13)) {v : Fin 2 → ZMod 13} (hv : v ≠ 0) :
    A • v ≠ 0 := fun h0 ↦ hv <| by
  calc v = A⁻¹ • (A • v) := by rw [← mul_smul]; simp
    _ = 0 := by rw [h0, smul_zero]
private instance instMulActionSL2NonzeroVec13 : MulAction SL(2, ZMod 13) NonzeroVec13 where
  smul A v := ⟨A • v.1, sl2_smul_ne_zero A v.2⟩
  one_smul v := Subtype.ext (one_smul _ v.1)
  mul_smul A B v := Subtype.ext (mul_smul A B v.1)
private def e0NonzeroVec13 : NonzeroVec13 := ⟨![1, 0], by decide⟩
private lemma exists_sl2_smul_e0_eq (v : NonzeroVec13) :
    ∃ A : SL(2, ZMod 13), A • e0NonzeroVec13 = v := by
  by_cases hv0 : v.1 0 ≠ 0
  · let A : SL(2, ZMod 13) := ⟨Matrix.of ![![v.1 0, 0], ![v.1 1, (v.1 0) ^ 11]],
      by simp [Matrix.det_fin_two, zmod13_mul_pow_eleven hv0]⟩
    refine ⟨A, Subtype.ext <| funext fun i ↦ ?_⟩
    change (A • e0NonzeroVec13.1) i = v.1 i
    rw [sl2_smul_apply]; fin_cases i <;> simp [A, e0NonzeroVec13]
  · push Not at hv0
    have hv1 : v.1 1 ≠ 0 := fun hv1 ↦ v.2 (by ext i; fin_cases i <;> simp [hv0, hv1])
    let A : SL(2, ZMod 13) := ⟨Matrix.of ![![0, -((v.1 1) ^ 11)], ![v.1 1, 0]],
      by simp [Matrix.det_fin_two, zmod13_pow_eleven_mul hv1]⟩
    refine ⟨A, Subtype.ext <| funext fun i ↦ ?_⟩
    change (A • e0NonzeroVec13.1) i = v.1 i
    rw [sl2_smul_apply]; fin_cases i <;> simp [A, e0NonzeroVec13, hv0]

/-- Upper unitriangular transvection `[![1, a], ![0, 1]]` in `SL(2, ZMod 13)`. -/
def transSL13 (a : ZMod 13) : SL(2, ZMod 13) :=
  ⟨Matrix.of ![![1, a], ![0, 1]], by simp [Matrix.det_fin_two]⟩
private lemma transSL13_zero : transSL13 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transSL13]
private lemma transSL13_add (a b : ZMod 13) :
    transSL13 (a + b) = transSL13 a * transSL13 b := by
  ext i j; rw [sl2_mul_apply]; fin_cases i <;> fin_cases j <;> simp [transSL13, add_comm]
private lemma mem_stabilizer_e0NonzeroVec13_iff (A : SL(2, ZMod 13)) :
    A ∈ MulAction.stabilizer SL(2, ZMod 13) e0NonzeroVec13 ↔ A = transSL13 (A.1 0 1) := by
  rw [MulAction.mem_stabilizer_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : A.1 0 0 = 1 := by
      have := congrArg (fun u : NonzeroVec13 ↦ u.1 0) h
      change (A • e0NonzeroVec13.1) 0 = 1 at this; simpa [sl2_smul_apply, e0NonzeroVec13] using this
    have h1 : A.1 1 0 = 0 := by
      have := congrArg (fun u : NonzeroVec13 ↦ u.1 1) h
      change (A • e0NonzeroVec13.1) 1 = 0 at this; simpa [sl2_smul_apply, e0NonzeroVec13] using this
    have hdet : A.1.det = 1 := A.2; rw [Matrix.det_fin_two, h0, h1] at hdet
    have h11 : A.1 1 1 = 1 := by simpa using hdet
    ext i j; fin_cases i <;> fin_cases j <;> simp [transSL13, h0, h1, h11]
  · rw [h]; apply Subtype.ext; ext i
    change (transSL13 (A.1 0 1) • e0NonzeroVec13.1) i = e0NonzeroVec13.1 i
    rw [sl2_smul_apply]; fin_cases i <;> simp [transSL13, e0NonzeroVec13]

/-- `SL(2, ZMod 13)` has cardinality `2184`. -/
theorem card_sl2_13 : Nat.card SL(2, ZMod 13) = 2184 := by
  classical
  have horb : MulAction.orbit SL(2, ZMod 13) e0NonzeroVec13 = Set.univ :=
    Set.eq_univ_of_forall exists_sl2_smul_e0_eq
  have hcard_vec : Fintype.card NonzeroVec13 = 168 := by
    have hcompl := Fintype.card_subtype_compl (fun v : Fin 2 → ZMod 13 ↦ v ≠ 0)
    have hle := Fintype.card_subtype_le (fun v : Fin 2 → ZMod 13 ↦ v ≠ 0)
    have heq : Fintype.card {v : Fin 2 → ZMod 13 // ¬ v ≠ 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, not_not.mpr rfl⟩, fun x ↦ Subtype.ext (not_not.mp x.2)⟩
    have hall : Fintype.card (Fin 2 → ZMod 13) = 169 := by simp
    change Fintype.card {v : Fin 2 → ZMod 13 // v ≠ 0} = 168; omega
  have horb_card : Fintype.card (MulAction.orbit SL(2, ZMod 13) e0NonzeroVec13) = 168 := by
    rw [Fintype.card_congr ((Set.equivOfEq horb).trans (Equiv.Set.univ _)), hcard_vec]
  let eStab : ZMod 13 ≃ MulAction.stabilizer SL(2, ZMod 13) e0NonzeroVec13 :=
    { toFun := fun b ↦ ⟨transSL13 b, (mem_stabilizer_e0NonzeroVec13_iff (transSL13 b)).mpr rfl⟩
      invFun := fun A ↦ A.1.1 0 1, left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ Subtype.ext ((mem_stabilizer_e0NonzeroVec13_iff A.1).mp A.2).symm }
  have hstab_card : Fintype.card (MulAction.stabilizer SL(2, ZMod 13) e0NonzeroVec13) = 13 := by
    rw [← Fintype.card_congr eStab, ZMod.card]
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group SL(2, ZMod 13) e0NonzeroVec13
  rw [horb_card, hstab_card, ← Nat.card_eq_fintype_card] at hmul; omega

private def negOneSL13 : SL(2, ZMod 13) := ⟨Matrix.of ![![-1, 0], ![0, -1]], by decide⟩
private lemma mem_center_sl2_13_iff (A : SL(2, ZMod 13)) :
    A ∈ Subgroup.center SL(2, ZMod 13) ↔ A = 1 ∨ A = negOneSL13 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  have hsq : ∀ r : ZMod 13, r ^ 2 = 1 ↔ r = 1 ∨ r = -1 := by decide
  refine ⟨fun ⟨r, hr, hA⟩ ↦ ?_, ?_⟩
  · rcases (hsq r).mp hr with rfl | rfl
    · refine Or.inl ?_; ext i j; have hij := (congrFun (congrFun hA i) j).symm
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply] using hij
    · refine Or.inr ?_; ext i j; have hij := (congrFun (congrFun hA i) j).symm
      fin_cases i <;> fin_cases j <;>
        simpa [negOneSL13, Matrix.scalar_apply, Matrix.diagonal_apply] using hij
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · exact ⟨-1, (hsq (-1)).mpr (Or.inr rfl),
        by ext i j; fin_cases i <;> fin_cases j <;> simp [negOneSL13]⟩

/-- The center of `SL(2, ZMod 13)` has cardinality `2`. -/
theorem card_center_sl2_13 : Nat.card (Subgroup.center SL(2, ZMod 13)) = 2 := by
  have h1 : (1 : SL(2, ZMod 13)) ∈ Subgroup.center SL(2, ZMod 13) := Subgroup.one_mem _
  have hneg : negOneSL13 ∈ Subgroup.center SL(2, ZMod 13) :=
    (mem_center_sl2_13_iff negOneSL13).mpr (Or.inr rfl)
  have hne : (1 : SL(2, ZMod 13)) ≠ negOneSL13 := fun h ↦ by
    have h00 : (1 : ZMod 13) = -1 := congrArg (fun M : SL(2, ZMod 13) ↦ M.1 0 0) h
    exact absurd h00 (by decide)
  classical
  let e : Bool ≃ Subgroup.center SL(2, ZMod 13) :=
    { toFun := fun b ↦ if b then ⟨negOneSL13, hneg⟩ else ⟨1, h1⟩
      invFun := fun A ↦ decide (A.1 = negOneSL13), left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun A ↦ by
        rcases (mem_center_sl2_13_iff A.1).mp A.2 with hA | hA <;> simp [Subtype.ext_iff, hA, hne] }
  simpa using (Nat.card_congr e).symm
/-- `PSL(2, ZMod 13)` has cardinality `1092`. -/
theorem card_psl2_13 : Nat.card PSL(2, ZMod 13) = 1092 := by
  have hmul := (Subgroup.center SL(2, ZMod 13)).index_mul_card
  rw [card_center_sl2_13, card_sl2_13] at hmul
  change (Subgroup.center SL(2, ZMod 13)).index = 1092; omega

/-- Diagonal order-`3` element `[![9 ^ k, 0], ![0, 3 ^ k]]` in `SL(2, ZMod 13)`. -/
def diag3SL13 (k : ZMod 3) : SL(2, ZMod 13) :=
  ⟨Matrix.of ![![(9 : ZMod 13) ^ k.val, 0], ![0, (3 : ZMod 13) ^ k.val]], by revert k; decide⟩
private lemma diag3SL13_zero : diag3SL13 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
private lemma diag3SL13_add (a b : ZMod 3) :
    diag3SL13 (a + b) = diag3SL13 a * diag3SL13 b := by
  have h9 : ∀ x y : ZMod 3,
      (9 : ZMod 13) ^ (x + y).val = (9 : ZMod 13) ^ x.val * (9 : ZMod 13) ^ y.val := by decide
  ext i j; rw [sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [diag3SL13, h9 a b, three_pow_add_val_mod3 a b]
private lemma diag3SL13_conj_transSL13 (k : ZMod 3) (x : ZMod 13) :
    diag3SL13 k * transSL13 x * (diag3SL13 k)⁻¹ = transSL13 ((3 : ZMod 13) ^ k.val * x) := by
  revert k x; decide

/-- Embedding of `Multiplicative (ZMod 13)` into `SL(2, ZMod 13)` via `transSL13`. -/
def c13ToSL13 : Multiplicative (ZMod 13) →* SL(2, ZMod 13) where
  toFun x := transSL13 (Multiplicative.toAdd x)
  map_one' := by exact transSL13_zero
  map_mul' x y := by exact transSL13_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
/-- Embedding of `Multiplicative (ZMod 3)` into `SL(2, ZMod 13)` via `diag3SL13`. -/
def c3ToSL13 : Multiplicative (ZMod 3) →* SL(2, ZMod 13) where
  toFun u := diag3SL13 (Multiplicative.toAdd u)
  map_one' := by exact diag3SL13_zero
  map_mul' u v := by exact diag3SL13_add (Multiplicative.toAdd u) (Multiplicative.toAdd v)
/-- Lift of `metacyclic39Group` into `SL(2, ZMod 13)`. -/
def metacyclic39ToSL : metacyclic39Group →* SL(2, ZMod 13) :=
  SemidirectProduct.lift c13ToSL13 c3ToSL13 (by
    intro u; apply MonoidHom.ext; intro x
    exact (diag3SL13_conj_transSL13 (Multiplicative.toAdd u) (Multiplicative.toAdd x)).symm)
/-- Canonical injective group homomorphism `metacyclic39Group →* PSL(2, ZMod 13)`. -/
def metacyclic39ToPSL : metacyclic39Group →* PSL(2, ZMod 13) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 13))).comp metacyclic39ToSL

/-- `metacyclic39ToPSL` is injective. -/
theorem injective_metacyclic39ToPSL : Function.Injective metacyclic39ToPSL := by
  rw [injective_iff_map_eq_one]; rintro ⟨x, u⟩ hg
  have hmem : transSL13 (Multiplicative.toAdd x) * diag3SL13 (Multiplicative.toAdd u) ∈
      Subgroup.center SL(2, ZMod 13) := by rwa [← QuotientGroup.eq_one_iff]
  rw [mem_center_sl2_13_iff] at hmem
  have hchk : ∀ (a : ZMod 13) (k : ZMod 3),
      transSL13 a * diag3SL13 k = 1 ∨ transSL13 a * diag3SL13 k = negOneSL13 →
        a = 0 ∧ k = 0 := by decide
  obtain ⟨ha, hk⟩ := hchk (Multiplicative.toAdd x) (Multiplicative.toAdd u) hmem
  exact SemidirectProduct.ext
    (Multiplicative.toAdd.injective ha) (Multiplicative.toAdd.injective hk)

/-- Canonical subgroup of `PSL(2, ZMod 13)` of order `39`, defined as `metacyclic39ToPSL.range`. -/
def psl2_13Subgroup39 : Subgroup PSL(2, ZMod 13) := metacyclic39ToPSL.range
/-- Definitional unfolding of `psl2_13Subgroup39`. -/
theorem psl2_13Subgroup39_def : psl2_13Subgroup39 = metacyclic39ToPSL.range := rfl
/-- Explicit group isomorphism `metacyclic39Group ≃* psl2_13Subgroup39`. -/
noncomputable def metacyclic39MulEquivSubgroup39 : metacyclic39Group ≃* psl2_13Subgroup39 :=
  MonoidHom.ofInjective injective_metacyclic39ToPSL
/-- `psl2_13Subgroup39` has order `39`. -/
theorem card_psl2_13Subgroup39 : Nat.card psl2_13Subgroup39 = 39 := by
  rw [← Nat.card_congr metacyclic39MulEquivSubgroup39.toEquiv, card_metacyclic39Group]
/-- `psl2_13Subgroup39` has index `28` in `PSL(2, ZMod 13)`. -/
theorem index_psl2_13Subgroup39 : psl2_13Subgroup39.index = 28 := by
  have hmul := psl2_13Subgroup39.index_mul_card
  rw [card_psl2_13Subgroup39, card_psl2_13] at hmul; omega
/-- The coset space `PSL(2, ZMod 13) ⧸ psl2_13Subgroup39` has cardinality `28`. -/
theorem card_quotient_psl2_13Subgroup39 :
    Nat.card (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) = 28 := index_psl2_13Subgroup39

end MetacyclicAndPSL2Order

/-! ### 2. Single Conjugacy Class of Subgroups of Order `39` in `PSL(2, 13)` -/

section ConjugacyClassOrder39

private def psl2_13Sylow13Subgroup : Subgroup PSL(2, ZMod 13) :=
  (metacyclic39ToPSL.comp SemidirectProduct.inl).range
private lemma card_psl2_13Sylow13Subgroup : Nat.card psl2_13Sylow13Subgroup = 13 := by
  have hinj : Function.Injective (metacyclic39ToPSL.comp SemidirectProduct.inl) := by
    rw [MonoidHom.coe_comp]; exact injective_metacyclic39ToPSL.comp SemidirectProduct.inl_injective
  rw [psl2_13Sylow13Subgroup, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private def upperTriSL13 : Subgroup SL(2, ZMod 13) where
  carrier := {A | A.1 1 0 = 0}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by change (A * B).1 1 0 = 0; rw [sl2_mul_apply, hA, hB]; ring
  inv_mem' {A} hA := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; exact neg_eq_zero.mpr hA

private lemma card_upperTriSL13 : Nat.card upperTriSL13 = 156 := by
  let e : {a : ZMod 13 // a ≠ 0} × ZMod 13 ≃ upperTriSL13 :=
    { toFun := fun p ↦ ⟨⟨Matrix.of ![![p.1.1, p.2], ![0, p.1.1 ^ 11]],
        by simp [Matrix.det_fin_two, zmod13_mul_pow_eleven p.1.2]⟩, rfl⟩
      invFun := fun A ↦ (⟨A.1.1 0 0, fun h0 ↦ by
        have hdet := A.1.2; rw [Matrix.det_fin_two, A.2, h0] at hdet
        exact absurd (by simpa using hdet : (0 : ZMod 13) = 1) (by decide)⟩, A.1.1 0 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ by
        apply Subtype.ext; have hdet := A.1.2; rw [Matrix.det_fin_two, A.2] at hdet
        have had : A.1.1 0 0 * A.1.1 1 1 = 1 := by simpa using hdet
        have ha0 : A.1.1 0 0 ≠ 0 := fun h0 ↦
          absurd (by rw [h0, zero_mul] at had; exact had) (by decide)
        have h11 : A.1.1 0 0 ^ 11 = A.1.1 1 1 := by
          calc A.1.1 0 0 ^ 11 = (A.1.1 0 0 ^ 11 * A.1.1 0 0) * A.1.1 1 1 := by
                rw [mul_assoc, had, mul_one]
            _ = A.1.1 1 1 := by rw [zmod13_pow_eleven_mul ha0, one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact A.2.symm | exact h11 }
  have h12 : Nat.card {a : ZMod 13 // a ≠ 0} = 12 := by rw [Nat.card_eq_fintype_card]; decide
  rw [← Nat.card_congr e, Nat.card_prod, h12, Nat.card_eq_fintype_card, ZMod.card]

private def borelPSL13 : Subgroup PSL(2, ZMod 13) :=
  upperTriSL13.map (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 13)))
private lemma card_borelPSL13 : Nat.card borelPSL13 = 78 := by
  let f : upperTriSL13 →* PSL(2, ZMod 13) :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 13))).comp upperTriSL13.subtype
  have hrange : f.range = borelPSL13 := by ext q; simp [f, borelPSL13]
  have h1 : (1 : SL(2, ZMod 13)) ∈ upperTriSL13 := upperTriSL13.one_mem
  have hneg : negOneSL13 ∈ upperTriSL13 := rfl
  have hne : (⟨1, h1⟩ : upperTriSL13) ≠ ⟨negOneSL13, hneg⟩ := fun h ↦ by
    have h00 : (1 : ZMod 13) = -1 := congrArg (fun x : upperTriSL13 ↦ x.1.1 0 0) h
    exact absurd h00 (by decide)
  have hmem_ker : ∀ x : upperTriSL13, x ∈ f.ker ↔ x = ⟨1, h1⟩ ∨ x = ⟨negOneSL13, hneg⟩ := fun x ↦ by
    rw [MonoidHom.mem_ker]; change QuotientGroup.mk x.1 = (1 : PSL(2, ZMod 13)) ↔ _
    rw [QuotientGroup.eq_one_iff, mem_center_sl2_13_iff]
    exact ⟨fun h ↦ h.imp Subtype.ext Subtype.ext,
      fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  classical
  let eKer : Bool ≃ f.ker :=
    { toFun := fun b ↦ if b then ⟨⟨negOneSL13, hneg⟩, (hmem_ker _).mpr (Or.inr rfl)⟩
        else ⟨⟨1, h1⟩, (hmem_ker _).mpr (Or.inl rfl)⟩
      invFun := fun x ↦ decide (x.1 = ⟨negOneSL13, hneg⟩)
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun x ↦ by
        rcases (hmem_ker x.1).mp x.2 with hx | hx <;> simp [Subtype.ext_iff, hx, hne] }
  have hker_card : Nat.card f.ker = 2 := by simpa using (Nat.card_congr eKer).symm
  have hquot : Nat.card (upperTriSL13 ⧸ f.ker) = Nat.card borelPSL13 := by
    rw [← hrange]; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [card_upperTriSL13, hquot, hker_card] at hmul; omega

private lemma psl2_13Subgroup39_le_borelPSL13 : psl2_13Subgroup39 ≤ borelPSL13 := by
  rintro _ ⟨⟨x, u⟩, rfl⟩; exact ⟨c13ToSL13 x * c3ToSL13 u, upperTriSL13.mul_mem rfl rfl, rfl⟩

private lemma normalizer_psl2_13Sylow13Subgroup_le_borelPSL13 :
    Subgroup.normalizer psl2_13Sylow13Subgroup ≤ borelPSL13 := by
  intro q hq; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q; refine ⟨A, ?_, rfl⟩
  have ht1_mem : (QuotientGroup.mk (transSL13 1) : PSL(2, ZMod 13)) ∈ psl2_13Sylow13Subgroup :=
    ⟨Multiplicative.ofAdd 1, by simp [metacyclic39ToPSL, metacyclic39ToSL, c13ToSL13, c3ToSL13]⟩
  obtain ⟨y, hy⟩ :
      (QuotientGroup.mk (A * transSL13 1 * A⁻¹) : PSL(2, ZMod 13)) ∈ psl2_13Sylow13Subgroup := by
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using
      (Subgroup.mem_normalizer_iff.mp hq (QuotientGroup.mk (transSL13 1))).mp ht1_mem
  have heq : QuotientGroup.mk (transSL13 (Multiplicative.toAdd y)) =
      (QuotientGroup.mk (A * transSL13 1 * A⁻¹) : PSL(2, ZMod 13)) := by
    simpa [metacyclic39ToPSL, metacyclic39ToSL, c13ToSL13, c3ToSL13] using hy
  rw [QuotientGroup.eq, mem_center_sl2_13_iff] at heq
  rcases heq with h1 | hneg
  · have hm : A * transSL13 1 = transSL13 (Multiplicative.toAdd y) * A := by
      rw [inv_mul_eq_one.mp h1, mul_assoc, inv_mul_cancel, mul_one]
    have h11 : (A * transSL13 1).1 1 1 = (transSL13 (Multiplicative.toAdd y) * A).1 1 1 := by
      rw [hm]
    rw [sl2_mul_apply, sl2_mul_apply] at h11
    simp only [transSL13, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    change A.1 1 0 = 0; linear_combination h11
  · have hm : A * transSL13 1 = transSL13 (Multiplicative.toAdd y) * negOneSL13 * A := by
      calc A * transSL13 1 = transSL13 (Multiplicative.toAdd y) *
            ((transSL13 (Multiplicative.toAdd y))⁻¹ * (A * transSL13 1 * A⁻¹)) * A := by group
        _ = transSL13 (Multiplicative.toAdd y) * negOneSL13 * A := by rw [hneg]
    have h10 : (A * transSL13 1).1 1 0 =
        (transSL13 (Multiplicative.toAdd y) * negOneSL13 * A).1 1 0 := by rw [hm]
    rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply, sl2_mul_apply] at h10
    simp only [transSL13, negOneSL13, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h10
    have h2 : (2 : ZMod 13) * A.1 1 0 = 0 := by linear_combination h10
    exact (zmod13_mul_eq_zero h2).resolve_left (by decide)

/-- Every subgroup `K ≤ PSL(2, ZMod 13)` of order `39` is conjugate in `PSL(2, ZMod 13)` to
`psl2_13Subgroup39`. -/
theorem exists_conj_psl2_13Subgroup39_of_card_eq {K : Subgroup PSL(2, ZMod 13)}
    (hK : Nat.card K = 39) :
    ∃ g : PSL(2, ZMod 13), Subgroup.map (MulAut.conj g).toMonoidHom psl2_13Subgroup39 = K := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have _ : Finite PSL(2, ZMod 13) := Finite.of_surjective _ QuotientGroup.mk_surjective
  classical
  obtain ⟨Q, hQ_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) 13 (n := 1)
    (by rw [pow_one, hK]; decide)
  have hQ_idx : Q.index = 3 := by
    have hmul := Q.index_mul_card; rw [pow_one] at hQ_card; rw [hQ_card, hK] at hmul; omega
  let PK : Sylow 13 K :=
    (IsPGroup.of_card (p := 13) (n := 1) hQ_card).toSylow (by rw [hQ_idx]; decide)
  have hmod : Nat.card (Sylow 13 K) % 13 = 1 := card_sylow_modEq_one 13 K
  have hle3 : Nat.card (Sylow 13 K) ≤ 3 :=
    Nat.le_of_dvd (by omega) (by simpa [PK, hQ_idx] using PK.card_dvd_index)
  have _ : Subsingleton (Sylow 13 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hQ_norm : Q.Normal := PK.normal_of_subsingleton
  let P₁ : Subgroup PSL(2, ZMod 13) := Q.map K.subtype
  have hP₁_card : Nat.card P₁ = 13 := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, hQ_card, pow_one]
  have hP₁_idx : P₁.index = 84 := by
    have hmul := P₁.index_mul_card; rw [hP₁_card, card_psl2_13] at hmul; omega
  have hK_norm_P₁ : K ≤ Subgroup.normalizer P₁ := fun k hk ↦
    Subgroup.mem_normalizer_fintype fun _ ⟨q, hq, hxq⟩ ↦
      ⟨⟨k, hk⟩ * q * ⟨k, hk⟩⁻¹, hQ_norm.conj_mem q hq ⟨k, hk⟩, hxq ▸ rfl⟩
  let S₁ : Sylow 13 PSL(2, ZMod 13) :=
    (IsPGroup.of_card (p := 13) (n := 1) (by rw [pow_one]; exact hP₁_card)).toSylow
      (by rw [hP₁_idx]; decide)
  have hP₀_idx : psl2_13Sylow13Subgroup.index = 84 := by
    have hmul := psl2_13Sylow13Subgroup.index_mul_card
    rw [card_psl2_13Sylow13Subgroup, card_psl2_13] at hmul; omega
  have hP₀_card1 : Nat.card psl2_13Sylow13Subgroup = 13 ^ 1 := by
    rw [pow_one]; exact card_psl2_13Sylow13Subgroup
  let S₀ : Sylow 13 PSL(2, ZMod 13) :=
    (IsPGroup.of_card (p := 13) (n := 1) hP₀_card1).toSylow (by rw [hP₀_idx]; decide)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ZMod 13) S₁ S₀
  have hg_sub : Subgroup.map (MulAut.conj g).toMonoidHom P₁ = psl2_13Sylow13Subgroup := by
    have := congrArg Sylow.toSubgroup hg
    rwa [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at this
  let K' : Subgroup PSL(2, ZMod 13) := Subgroup.map (MulAut.conj g).toMonoidHom K
  have hK'_card : Nat.card K' = 39 := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hK]
  have hK'_le_B : K' ≤ borelPSL13 := fun _ ⟨k, hk, heq⟩ ↦
    normalizer_psl2_13Sylow13Subgroup_le_borelPSL13 <| heq ▸
      Subgroup.mem_normalizer_fintype fun z hz ↦ by
        rw [← hg_sub] at hz ⊢; rcases hz with ⟨x, hx, rfl⟩
        exact ⟨k * x * k⁻¹, (Subgroup.mem_normalizer_iff.mp (hK_norm_P₁ hk) x).mp hx,
          by simp [MulAut.conj_apply, mul_assoc]⟩
  let H₀ : Subgroup borelPSL13 := psl2_13Subgroup39.subgroupOf borelPSL13
  let H' : Subgroup borelPSL13 := K'.subgroupOf borelPSL13
  have hH₀_card : Nat.card H₀ = 39 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe psl2_13Subgroup39_le_borelPSL13).toEquiv,
      card_psl2_13Subgroup39]
  have hH'_card : Nat.card H' = 39 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK'_le_B).toEquiv, hK'_card]
  have hH₀_idx : H₀.index = 2 := by
    have hmul := H₀.index_mul_card; rw [hH₀_card, card_borelPSL13] at hmul; omega
  have _ : H₀.Normal := Subgroup.normal_of_index_eq_two hH₀_idx
  have hK'_le : K' ≤ psl2_13Subgroup39 := fun x hx ↦ by
    let b : borelPSL13 := ⟨x, hK'_le_B hx⟩; let π := QuotientGroup.mk' H₀
    have h2 : (π b) ^ 2 = 1 := by
      have hp := pow_card_eq_one' (G := borelPSL13 ⧸ H₀) (x := π b)
      have hq : Nat.card (borelPSL13 ⧸ H₀) = 2 := hH₀_idx; rwa [hq] at hp
    have hb39 : (⟨b, hx⟩ : H') ^ 39 = 1 := by
      have hp := pow_card_eq_one' (G := H') (x := ⟨b, hx⟩); rwa [hH'_card] at hp
    have hb39' : b ^ 39 = 1 := congrArg Subtype.val hb39
    have h39 : (π b) ^ 39 = 1 := by rw [← map_pow, hb39', map_one]
    have h1 : π b = 1 := by
      calc π b = ((π b) ^ 2) ^ 19 * π b := by rw [h2, one_pow, one_mul]
        _ = 1 := by rw [← pow_mul, ← pow_succ, h39]
    have hbH₀ : b ∈ H₀ := by rwa [← QuotientGroup.ker_mk' H₀, MonoidHom.mem_ker]
    exact hbH₀
  have hK'_eq : K' = psl2_13Subgroup39 :=
    Subgroup.eq_of_le_of_card_ge hK'_le (by rw [card_psl2_13Subgroup39, hK'_card])
  refine ⟨g⁻¹, ?_⟩; rw [← hK'_eq, Subgroup.map_map]
  have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro y
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, MonoidHom.id_apply]; group
  rw [hid, Subgroup.map_id]

/-- A subgroup of `PSL(2, ZMod 13)` has order `39` iff it is conjugate to `psl2_13Subgroup39`. -/
theorem card_eq_39_iff_exists_conj_psl2_13Subgroup39 {K : Subgroup PSL(2, ZMod 13)} :
    Nat.card K = 39 ↔
      ∃ g : PSL(2, ZMod 13), Subgroup.map (MulAut.conj g).toMonoidHom psl2_13Subgroup39 = K := by
  refine ⟨exists_conj_psl2_13Subgroup39_of_card_eq, fun ⟨g, hg⟩ ↦ ?_⟩
  rw [← hg, Subgroup.card_map_of_injective (MulAut.conj g).injective, card_psl2_13Subgroup39]

/-- Every subgroup `K ≤ PSL(2, ZMod 13)` of order `39` is isomorphic to `metacyclic39Group`. -/
theorem nonempty_mulEquiv_metacyclic39Group_of_card_eq {K : Subgroup PSL(2, ZMod 13)}
    (hK : Nat.card K = 39) : Nonempty (K ≃* metacyclic39Group) := by
  obtain ⟨g, rfl⟩ := exists_conj_psl2_13Subgroup39_of_card_eq hK
  exact ⟨(psl2_13Subgroup39.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).symm.trans metacyclic39MulEquivSubgroup39.symm⟩

end ConjugacyClassOrder39

/-! ### 3. `28`-Element Signed-Ray Model `SignedRay13` and Sub-Orbit Classification -/

section SignedRay13AndSubOrbits

/-- Predicate for the `6`-element subgroup of nonzero squares in `ZMod 13`. -/
def IsNonzeroSq13 (x : ZMod 13) : Prop := x ≠ 0 ∧ ∃ y : ZMod 13, y ^ 2 = x
/-- Decidable membership in `IsNonzeroSq13`. -/
instance instDecidablePredIsNonzeroSq13 : DecidablePred IsNonzeroSq13 := fun x ↦
  inferInstanceAs (Decidable (x ≠ 0 ∧ ∃ y : ZMod 13, y ^ 2 = x))
private lemma isNonzeroSq13_neg_iff (x : ZMod 13) : IsNonzeroSq13 (-x) ↔ IsNonzeroSq13 x := by
  revert x; decide
private lemma isNonzeroSq13_mul {x y : ZMod 13} (hx : IsNonzeroSq13 x) (hy : IsNonzeroSq13 y) :
    IsNonzeroSq13 (x * y) := by revert x y hx hy; decide
private lemma isNonzeroSq13_mul_left_iff {s : ZMod 13} (hs : IsNonzeroSq13 s) (x : ZMod 13) :
    IsNonzeroSq13 (s * x) ↔ IsNonzeroSq13 x := by revert s x hs; decide

/-- Canonical normalization predicate for `Sq13`-orbit representatives in `Fin 2 → ZMod 13`. -/
def IsSignedRay13Rep (v : Fin 2 → ZMod 13) : Prop :=
  (v 0 = 1 ∨ v 0 = 2) ∨ (v 0 = 0 ∧ (v 1 = 1 ∨ v 1 = 2))
/-- Decidable representative predicate `IsSignedRay13Rep`. -/
instance instDecidablePredIsSignedRay13Rep : DecidablePred IsSignedRay13Rep := fun v ↦
  inferInstanceAs (Decidable ((v 0 = 1 ∨ v 0 = 2) ∨ (v 0 = 0 ∧ (v 1 = 1 ∨ v 1 = 2))))
/-- The `28` signed projective rays in `(Fin 2 → ZMod 13) \ {0}` modulo nonzero squares. -/
abbrev SignedRay13 : Type := {v : Fin 2 → ZMod 13 // IsSignedRay13Rep v}
/-- `SignedRay13` has `28` elements. -/
theorem card_signedRay13 : Fintype.card SignedRay13 = 28 := by decide
/-- Base ray `![1, 0]` in `SignedRay13`. -/
def baseSignedRay13 : SignedRay13 := ⟨![1, 0], Or.inl (Or.inl rfl)⟩
/-- Antipodal ray `![2, 0]` of `baseSignedRay13` in `SignedRay13`. -/
def antipodeSignedRay13 : SignedRay13 := ⟨![2, 0], Or.inl (Or.inr rfl)⟩
private lemma signedRay13_ne_zero (u : SignedRay13) : u.1 ≠ 0 := by revert u; decide

/-- Polynomial square-class normalization scalar in `ZMod 13`. -/
def normScalar13 (x : ZMod 13) : ZMod 13 := if x ^ 6 = 1 then x ^ 11 else 2 * x ^ 11
private lemma isNonzeroSq13_normScalar13 {x : ZMod 13} (hx : x ≠ 0) :
    IsNonzeroSq13 (normScalar13 x) := by revert x hx; decide
private lemma normScalar13_mul_eq_one_or_two {x : ZMod 13} (hx : x ≠ 0) :
    normScalar13 x * x = 1 ∨ normScalar13 x * x = 2 := by revert x hx; decide
private lemma normScalar13_mul_sq {s x : ZMod 13} (hs : IsNonzeroSq13 s) (hx : x ≠ 0) :
    normScalar13 (s * x) * s = normScalar13 x := by revert s x hs hx; decide

/-- Normalization scalar sending a nonzero vector in `Fin 2 → ZMod 13` into `IsSignedRay13Rep`. -/
def rayScale13 (v : Fin 2 → ZMod 13) : ZMod 13 :=
  if v 0 = 0 then normScalar13 (v 1) else normScalar13 (v 0)
/-- Normalized representative vector in `Fin 2 → ZMod 13`. -/
def toSignedRay13Vec (v : Fin 2 → ZMod 13) : Fin 2 → ZMod 13 :=
  if v = 0 then ![1, 0] else rayScale13 v • v

private lemma isNonzeroSq13_rayScale13 {v : Fin 2 → ZMod 13} (hv : v ≠ 0) :
    IsNonzeroSq13 (rayScale13 v) := by
  dsimp [rayScale13]; split_ifs with hv0
  · exact isNonzeroSq13_normScalar13 fun hv1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, hv1])
  · exact isNonzeroSq13_normScalar13 hv0
private lemma toSignedRay13Vec_eq_smul {v : Fin 2 → ZMod 13} (hv : v ≠ 0) :
    toSignedRay13Vec v = rayScale13 v • v := by simp [toSignedRay13Vec, hv]
private lemma isSignedRay13Rep_toSignedRay13Vec (v : Fin 2 → ZMod 13) :
    IsSignedRay13Rep (toSignedRay13Vec v) := by
  by_cases hv : v = 0
  · simp [toSignedRay13Vec, hv, IsSignedRay13Rep]
  · rw [toSignedRay13Vec_eq_smul hv]; dsimp [rayScale13]; split_ifs with hv0
    · exact Or.inr ⟨by simp [hv0], normScalar13_mul_eq_one_or_two
        fun hv1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, hv1])⟩
    · exact Or.inl (normScalar13_mul_eq_one_or_two hv0)

private lemma toSignedRay13Vec_smul_sq {s : ZMod 13} (hs : IsNonzeroSq13 s)
    {v : Fin 2 → ZMod 13} (hv : v ≠ 0) : toSignedRay13Vec (s • v) = toSignedRay13Vec v := by
  have hsv : s • v ≠ 0 := fun h0 ↦ hv <| by
    have h1 := congrArg ((s ^ 11) • ·) h0
    rw [smul_smul, zmod13_pow_eleven_mul hs.1, one_smul, smul_zero] at h1; exact h1
  rw [toSignedRay13Vec_eq_smul hsv, toSignedRay13Vec_eq_smul hv, smul_smul]
  refine congrArg (· • v) ?_; by_cases hv0 : v 0 = 0
  · dsimp [rayScale13]; simp only [hv0, mul_zero, ↓reduceIte]
    exact normScalar13_mul_sq hs fun hv1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, hv1])
  · have hsv0 : s * v 0 ≠ 0 := fun h0 ↦ (zmod13_mul_eq_zero h0).elim hs.1 hv0
    dsimp [rayScale13]; simp only [hsv0, hv0, ↓reduceIte]; exact normScalar13_mul_sq hs hv0

private lemma toSignedRay13Vec_self (u : SignedRay13) : toSignedRay13Vec u.1 = u.1 := by
  revert u; decide
/-- Projection of `Fin 2 → ZMod 13` onto `SignedRay13`. -/
def toSignedRay13 (v : Fin 2 → ZMod 13) : SignedRay13 :=
  ⟨toSignedRay13Vec v, by exact isSignedRay13Rep_toSignedRay13Vec v⟩
/-- Action of `SL(2, ZMod 13)` on `SignedRay13`. -/
def slSmulRay13 (A : SL(2, ZMod 13)) (u : SignedRay13) : SignedRay13 := toSignedRay13 (A • u.1)
private lemma slSmulRay13_one (u : SignedRay13) : slSmulRay13 1 u = u := Subtype.ext <| by
  change toSignedRay13Vec ((1 : SL(2, ZMod 13)) • u.1) = u.1; rw [one_smul, toSignedRay13Vec_self]
private lemma slSmulRay13_mul (A B : SL(2, ZMod 13)) (u : SignedRay13) :
    slSmulRay13 (A * B) u = slSmulRay13 A (slSmulRay13 B u) := Subtype.ext <| by
  have hBu : B • u.1 ≠ 0 := sl2_smul_ne_zero B (signedRay13_ne_zero u)
  have hABu : (A * B) • u.1 ≠ 0 := sl2_smul_ne_zero (A * B) (signedRay13_ne_zero u)
  change toSignedRay13Vec ((A * B) • u.1) = toSignedRay13Vec (A • toSignedRay13Vec (B • u.1))
  rw [toSignedRay13Vec_eq_smul hBu, smul_comm A (rayScale13 (B • u.1)) (B • u.1),
    ← mul_smul A B u.1, toSignedRay13Vec_smul_sq (isNonzeroSq13_rayScale13 hBu) hABu]
private lemma slSmulRay13_negOne (u : SignedRay13) : slSmulRay13 negOneSL13 u = u := by
  apply Subtype.ext
  have hneg : negOneSL13 • u.1 = (-1 : ZMod 13) • u.1 := by
    ext i; rw [sl2_smul_apply]; fin_cases i <;> simp [negOneSL13]
  change toSignedRay13Vec (negOneSL13 • u.1) = u.1
  rw [hneg, toSignedRay13Vec_smul_sq (by decide : IsNonzeroSq13 (-1)) (signedRay13_ne_zero u),
    toSignedRay13Vec_self]
/-- Scalar action of `PSL(2, ZMod 13)` on `SignedRay13`. -/
scoped instance instSMulPSL2SignedRay13 : SMul PSL(2, ZMod 13) SignedRay13 where
  smul g u := Quotient.liftOn' g (fun A ↦ slSmulRay13 A u) (by
    intro A B hAB
    have hfix : slSmulRay13 (A⁻¹ * B) u = u := by
      rcases (mem_center_sl2_13_iff (A⁻¹ * B)).mp (QuotientGroup.leftRel_apply.mp hAB) with
        h | h <;> simp [h, slSmulRay13_one, slSmulRay13_negOne]
    calc slSmulRay13 A u = slSmulRay13 A (slSmulRay13 (A⁻¹ * B) u) := by rw [hfix]
      _ = slSmulRay13 B u := by rw [← slSmulRay13_mul, mul_inv_cancel_left])
@[simp] theorem psl2_mk_smul_signedRay13 (A : SL(2, ZMod 13)) (u : SignedRay13) :
    (QuotientGroup.mk A : PSL(2, ZMod 13)) • u = slSmulRay13 A u := rfl
/-- Multiplicative action of `PSL(2, ZMod 13)` on `SignedRay13`. -/
scoped instance instMulActionPSL2SignedRay13 : MulAction PSL(2, ZMod 13) SignedRay13 where
  one_smul := by intro u; exact slSmulRay13_one u
  mul_smul := by intro g₁ g₂ u; exact Quotient.inductionOn₂' g₁ g₂ fun A B ↦ slSmulRay13_mul A B u
/-- Transitivity of the `PSL(2, ZMod 13)` action on `SignedRay13`. -/
scoped instance instIsPretransitivePSL2SignedRay13 :
    MulAction.IsPretransitive PSL(2, ZMod 13) SignedRay13 where
  exists_smul_eq := by
    intro u v
    obtain ⟨A, hA⟩ := exists_sl2_smul_e0_eq ⟨u.1, signedRay13_ne_zero u⟩
    obtain ⟨B, hB⟩ := exists_sl2_smul_e0_eq ⟨v.1, signedRay13_ne_zero v⟩
    have hAu : (QuotientGroup.mk A : PSL(2, ZMod 13)) • baseSignedRay13 = u := Subtype.ext <| by
      have hA' : A • baseSignedRay13.1 = u.1 := congrArg Subtype.val hA
      change toSignedRay13Vec (A • baseSignedRay13.1) = u.1; rw [hA', toSignedRay13Vec_self]
    have hBv : (QuotientGroup.mk B : PSL(2, ZMod 13)) • baseSignedRay13 = v := Subtype.ext <| by
      have hB' : B • baseSignedRay13.1 = v.1 := congrArg Subtype.val hB
      change toSignedRay13Vec (B • baseSignedRay13.1) = v.1; rw [hB', toSignedRay13Vec_self]
    exact ⟨QuotientGroup.mk (B * A⁻¹), by
      rw [← hAu, ← hBv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul, inv_smul_smul]⟩

/-- The point-stabilizer of `baseSignedRay13` in `PSL(2, ZMod 13)` is `psl2_13Subgroup39`. -/
theorem stabilizer_baseSignedRay13 :
    MulAction.stabilizer PSL(2, ZMod 13) baseSignedRay13 = psl2_13Subgroup39 := by
  have hle : psl2_13Subgroup39 ≤ MulAction.stabilizer PSL(2, ZMod 13) baseSignedRay13 := by
    rintro _ ⟨⟨x, u⟩, rfl⟩; rw [MulAction.mem_stabilizer_iff]
    change slSmulRay13 (c13ToSL13 x * c3ToSL13 u) baseSignedRay13 = baseSignedRay13
    rw [slSmulRay13_mul]
    have hu : slSmulRay13 (diag3SL13 (Multiplicative.toAdd u)) baseSignedRay13 =
        baseSignedRay13 := by generalize Multiplicative.toAdd u = k; revert k; decide
    have hx : slSmulRay13 (transSL13 (Multiplicative.toAdd x)) baseSignedRay13 =
        baseSignedRay13 := by generalize Multiplicative.toAdd x = a; revert a; decide
    exact (congrArg (slSmulRay13 (c13ToSL13 x)) hu).trans hx
  symm; have _ : Finite PSL(2, ZMod 13) := Finite.of_surjective _ QuotientGroup.mk_surjective
  refine Subgroup.eq_of_le_of_card_ge hle ?_; classical
  let _ : Fintype PSL(2, ZMod 13) := Fintype.ofFinite _
  have horb : MulAction.orbit PSL(2, ZMod 13) baseSignedRay13 = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ MulAction.exists_smul_eq _ baseSignedRay13 u
  have horb28 : Fintype.card (MulAction.orbit PSL(2, ZMod 13) baseSignedRay13) = 28 := by
    rw [Fintype.card_congr ((Set.equivOfEq horb).trans (Equiv.Set.univ _)), card_signedRay13]
  have hmul :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group PSL(2, ZMod 13) baseSignedRay13
  rw [horb28, ← Nat.card_eq_fintype_card (α := PSL(2, ZMod 13)), card_psl2_13,
    ← Nat.card_eq_fintype_card] at hmul; rw [card_psl2_13Subgroup39]; omega

/-- Canonical `PSL(2, ZMod 13)`-equivariant map from left cosets of `psl2_13Subgroup39` to
`SignedRay13`. -/
def psl2_13CosetToSignedRay (q : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) : SignedRay13 :=
  Quotient.liftOn' q (· • baseSignedRay13) (by
    intro g₁ g₂ h
    have hmem : g₁⁻¹ * g₂ ∈ psl2_13Subgroup39 := QuotientGroup.leftRel_apply.mp h
    rw [← stabilizer_baseSignedRay13, MulAction.mem_stabilizer_iff] at hmem
    calc g₁ • baseSignedRay13 = g₁ • ((g₁⁻¹ * g₂) • baseSignedRay13) := by rw [hmem]
      _ = g₂ • baseSignedRay13 := by rw [← mul_smul, mul_inv_cancel_left])
private lemma bijective_psl2_13CosetToSignedRay : Function.Bijective psl2_13CosetToSignedRay := by
  have _ : Finite PSL(2, ZMod 13) := Finite.of_surjective _ QuotientGroup.mk_surjective; classical
  let _ : Fintype (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    card_quotient_psl2_13Subgroup39, card_signedRay13]
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂
    fun g₁ g₂ (h : g₁ • baseSignedRay13 = g₂ • baseSignedRay13) ↦ Quotient.sound' ?_, rfl⟩
  rw [QuotientGroup.leftRel_apply, ← stabilizer_baseSignedRay13, MulAction.mem_stabilizer_iff,
    mul_smul, ← h, inv_smul_smul]

/-- Canonical `PSL(2, ZMod 13)`-equivariant bijection between
`PSL(2, ZMod 13) ⧸ psl2_13Subgroup39` and `SignedRay13`. -/
noncomputable def psl2_13CosetEquivSignedRay :
    (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ≃ SignedRay13 :=
  Equiv.ofBijective psl2_13CosetToSignedRay (by exact bijective_psl2_13CosetToSignedRay)
@[simp]
theorem psl2_13CosetEquivSignedRay_mk (g : PSL(2, ZMod 13)) :
    psl2_13CosetEquivSignedRay (g : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) = g • baseSignedRay13 :=
  rfl
/-- `psl2_13CosetEquivSignedRay` maps the identity coset to `baseSignedRay13`. -/
theorem psl2_13CosetEquivSignedRay_one :
    psl2_13CosetEquivSignedRay ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      baseSignedRay13 := by simp
/-- `psl2_13CosetEquivSignedRay` is `PSL(2, ZMod 13)`-equivariant. -/
theorem psl2_13CosetEquivSignedRay_smul (g : PSL(2, ZMod 13))
    (q : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :
    psl2_13CosetEquivSignedRay (g • q) = g • psl2_13CosetEquivSignedRay q := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q; exact mul_smul g k baseSignedRay13

/-- Standard alternating determinant form `u_0 v_1 - u_1 v_0` on `SignedRay13`. -/
def detForm13 (u v : SignedRay13) : ZMod 13 := u.1 0 * v.1 1 - u.1 1 * v.1 0
/-- Definitional unfolding of `detForm13`. -/
theorem detForm13_def (u v : SignedRay13) : detForm13 u v = u.1 0 * v.1 1 - u.1 1 * v.1 0 := rfl
private lemma detForm13_self (u : SignedRay13) : detForm13 u u = 0 := by simp [detForm13]; ring
private lemma detForm13_swap (u v : SignedRay13) : detForm13 v u = -detForm13 u v := by
  simp [detForm13]; ring
private lemma exists_sq_detForm13_smul (g : PSL(2, ZMod 13)) (u v : SignedRay13) :
    ∃ s : ZMod 13, IsNonzeroSq13 s ∧ detForm13 (g • u) (g • v) = s * detForm13 u v := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hAu : A • u.1 ≠ 0 := sl2_smul_ne_zero A (signedRay13_ne_zero u)
  have hAv : A • v.1 ≠ 0 := sl2_smul_ne_zero A (signedRay13_ne_zero v)
  let s₁ := rayScale13 (A • u.1); let s₂ := rayScale13 (A • v.1)
  refine ⟨s₁ * s₂, isNonzeroSq13_mul (isNonzeroSq13_rayScale13 hAu)
    (isNonzeroSq13_rayScale13 hAv), ?_⟩
  have hu' : toSignedRay13Vec (A • u.1) = s₁ • (A • u.1) := toSignedRay13Vec_eq_smul hAu
  have hv' : toSignedRay13Vec (A • v.1) = s₂ • (A • v.1) := toSignedRay13Vec_eq_smul hAv
  have hdetA : A.1.det = 1 := A.2; rw [Matrix.det_fin_two] at hdetA
  change toSignedRay13Vec (A • u.1) 0 * toSignedRay13Vec (A • v.1) 1 -
    toSignedRay13Vec (A • u.1) 1 * toSignedRay13Vec (A • v.1) 0 = _
  simp only [hu', hv', Pi.smul_apply, smul_eq_mul, sl2_smul_apply]
  calc s₁ * (A.1 0 0 * u.1 0 + A.1 0 1 * u.1 1) * (s₂ * (A.1 1 0 * v.1 0 + A.1 1 1 * v.1 1)) -
        s₁ * (A.1 1 0 * u.1 0 + A.1 1 1 * u.1 1) * (s₂ * (A.1 0 0 * v.1 0 + A.1 0 1 * v.1 1))
      = s₁ * s₂ * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * (u.1 0 * v.1 1 - u.1 1 * v.1 0) := by
        ring
    _ = s₁ * s₂ * (u.1 0 * v.1 1 - u.1 1 * v.1 0) := by rw [hdetA, mul_one]
private lemma detForm13_smul_eq_zero_iff (g : PSL(2, ZMod 13)) (u v : SignedRay13) :
    detForm13 (g • u) (g • v) = 0 ↔ detForm13 u v = 0 := by
  obtain ⟨s, hs, hdet⟩ := exists_sq_detForm13_smul g u v; rw [hdet]
  exact ⟨fun h ↦ (zmod13_mul_eq_zero h).resolve_left hs.1, fun h ↦ by rw [h, mul_zero]⟩
private lemma isNonzeroSq13_detForm13_smul_iff (g : PSL(2, ZMod 13)) (u v : SignedRay13) :
    IsNonzeroSq13 (detForm13 (g • u) (g • v)) ↔ IsNonzeroSq13 (detForm13 u v) := by
  obtain ⟨s, hs, hdet⟩ := exists_sq_detForm13_smul g u v; rw [hdet, isNonzeroSq13_mul_left_iff hs]

/-- `4`-valued `PSL(2, ZMod 13)`-invariant orbital tag classifying pairs in `SignedRay13`. -/
def rayOrbitTag13 (u v : SignedRay13) : Fin 4 :=
  if u = v then 0 else if detForm13 u v = 0 then 1 else if IsNonzeroSq13 (detForm13 u v) then 2
  else 3
@[simp]
theorem rayOrbitTag13_smul (g : PSL(2, ZMod 13)) (u v : SignedRay13) :
    rayOrbitTag13 (g • u) (g • v) = rayOrbitTag13 u v := by
  simp only [rayOrbitTag13, (MulAction.bijective g).injective.eq_iff, detForm13_smul_eq_zero_iff,
    isNonzeroSq13_detForm13_smul_iff]
/-- Symmetry of `rayOrbitTag13` (since `-1 = 12` is a square in `ZMod 13`). -/
theorem rayOrbitTag13_symm (u v : SignedRay13) : rayOrbitTag13 v u = rayOrbitTag13 u v := by
  have h0 : detForm13 v u = 0 ↔ detForm13 u v = 0 := by rw [detForm13_swap, neg_eq_zero]
  have hsq : IsNonzeroSq13 (detForm13 v u) ↔ IsNonzeroSq13 (detForm13 u v) := by
    rw [detForm13_swap, isNonzeroSq13_neg_iff]
  simp only [rayOrbitTag13, eq_comm (a := v) (b := u), h0, hsq]

/-- Matrix representatives in `SL(2, ZMod 13)` for the `4` sub-orbits of `psl2_13Subgroup39`. -/
def psl2_13SubOrbitRepSL : Fin 4 → SL(2, ZMod 13)
  | 0 => 1 | 1 => ⟨Matrix.of ![![2, 0], ![0, 7]], by decide⟩
  | 2 => ⟨Matrix.of ![![0, -1], ![1, 0]], by decide⟩
  | 3 => ⟨Matrix.of ![![0, -7], ![2, 0]], by decide⟩
/-- Explicit `PSL(2, ZMod 13)` representatives for the `4` sub-orbits of `psl2_13Subgroup39`. -/
def psl2_13SubOrbitRep (i : Fin 4) : PSL(2, ZMod 13) := QuotientGroup.mk (psl2_13SubOrbitRepSL i)
private lemma rayOrbitTag13_psl2_13SubOrbitRep (i : Fin 4) :
    rayOrbitTag13 baseSignedRay13 (psl2_13SubOrbitRep i • baseSignedRay13) = i := by
  fin_cases i <;> decide
private lemma mem_orbit_psl2_13Subgroup39_subOrbitRep (v : SignedRay13) :
    v ∈ MulAction.orbit psl2_13Subgroup39
        (psl2_13SubOrbitRep (rayOrbitTag13 baseSignedRay13 v) • baseSignedRay13) := by
  let x : ZMod 13 := v.1 0 * (v.1 1) ^ 11
  refine ⟨⟨metacyclic39ToPSL (SemidirectProduct.inl (Multiplicative.ofAdd x)),
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd x), rfl⟩⟩, ?_⟩
  change (QuotientGroup.mk (transSL13 x * 1) : PSL(2, ZMod 13)) •
    (QuotientGroup.mk (psl2_13SubOrbitRepSL (rayOrbitTag13 baseSignedRay13 v)) •
      baseSignedRay13) = v
  rw [mul_one, ← mul_smul, ← QuotientGroup.mk_mul, psl2_mk_smul_signedRay13]; revert v; decide

/-- Two rays in `SignedRay13` lie in the same `psl2_13Subgroup39`-orbit iff they have the same
`rayOrbitTag13` relative to `baseSignedRay13`. -/
theorem mem_orbit_psl2_13Subgroup39_signedRay_iff {u v : SignedRay13} :
    v ∈ MulAction.orbit psl2_13Subgroup39 u ↔
      rayOrbitTag13 baseSignedRay13 v = rayOrbitTag13 baseSignedRay13 u := by
  refine ⟨fun ⟨⟨h, hh⟩, hv⟩ ↦ ?_, fun htag ↦ ?_⟩
  · subst hv
    have hfix : h • baseSignedRay13 = baseSignedRay13 := by
      rwa [← stabilizer_baseSignedRay13, MulAction.mem_stabilizer_iff] at hh
    calc rayOrbitTag13 baseSignedRay13 (h • u) = rayOrbitTag13 (h • baseSignedRay13) (h • u) := by
          rw [hfix]
      _ = rayOrbitTag13 baseSignedRay13 u := rayOrbitTag13_smul h baseSignedRay13 u
  · have hu := mem_orbit_psl2_13Subgroup39_subOrbitRep u
    have hv := mem_orbit_psl2_13Subgroup39_subOrbitRep v
    rw [htag] at hv; rwa [MulAction.orbit_eq_iff.mpr hu]

/-- Enumeration of the `4` sub-orbits of `psl2_13Subgroup39` on
`PSL(2, ZMod 13) ⧸ psl2_13Subgroup39`. -/
def psl2_13SubOrbit (i : Fin 4) : Set (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :=
  MulAction.orbit psl2_13Subgroup39 (psl2_13SubOrbitRep i : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39)
private lemma mem_psl2_13SubOrbit_iff (i : Fin 4) (q : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :
    q ∈ psl2_13SubOrbit i ↔
      rayOrbitTag13 baseSignedRay13 (psl2_13CosetEquivSignedRay q) = i := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hiff : (g : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∈ psl2_13SubOrbit i ↔
      g • baseSignedRay13 ∈
        MulAction.orbit psl2_13Subgroup39 (psl2_13SubOrbitRep i • baseSignedRay13) :=
    ⟨fun ⟨⟨h, hh⟩, heq⟩ ↦ ⟨⟨h, hh⟩,
      by simpa [Subgroup.mk_smul, mul_smul] using congrArg psl2_13CosetEquivSignedRay heq⟩,
     fun ⟨⟨h, hh⟩, heq⟩ ↦ ⟨⟨h, hh⟩, psl2_13CosetEquivSignedRay.injective
      (by simpa [Subgroup.mk_smul, mul_smul] using heq)⟩⟩
  rw [hiff, mem_orbit_psl2_13Subgroup39_signedRay_iff, rayOrbitTag13_psl2_13SubOrbitRep,
    psl2_13CosetEquivSignedRay_mk]
/-- `psl2_13SubOrbit` is injective on `Fin 4`. -/
theorem injective_psl2_13SubOrbit : Function.Injective psl2_13SubOrbit := fun i j hij ↦ by
  have hmem : (psl2_13SubOrbitRep i : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∈ psl2_13SubOrbit j :=
    hij ▸ MulAction.mem_orbit_self _
  rwa [mem_psl2_13SubOrbit_iff, psl2_13CosetEquivSignedRay_mk, rayOrbitTag13_psl2_13SubOrbitRep]
    at hmem
/-- `SubOrbitSet psl2_13Subgroup39` consists of the `4` sub-orbits `psl2_13SubOrbit 0, 1, 2, 3`. -/
theorem subOrbitSet_psl2_13Subgroup39_eq_range :
    SubOrbitSet psl2_13Subgroup39 = Set.range psl2_13SubOrbit := by
  ext O; refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨_, rfl⟩⟩; rintro ⟨q, rfl⟩
  exact ⟨rayOrbitTag13 baseSignedRay13 (psl2_13CosetEquivSignedRay q),
    (MulAction.orbit_eq_iff.mpr ((mem_psl2_13SubOrbit_iff _ q).mpr rfl)).symm⟩
/-- There are `4` sub-orbits of `psl2_13Subgroup39` on `PSL(2, ZMod 13) ⧸ psl2_13Subgroup39`. -/
theorem ncard_subOrbitSet_psl2_13Subgroup39 : (SubOrbitSet psl2_13Subgroup39).ncard = 4 := by
  rw [subOrbitSet_psl2_13Subgroup39_eq_range,
    Set.ncard_range_of_injective injective_psl2_13SubOrbit, Nat.card_fin]
/-- Cardinalities `[1, 1, 13, 13]` of the `4` sub-orbits of `psl2_13Subgroup39`. -/
theorem ncard_psl2_13SubOrbit (i : Fin 4) :
    (psl2_13SubOrbit i).ncard = (![1, 1, 13, 13] : Fin 4 → ℕ) i := by
  have himg : psl2_13CosetEquivSignedRay '' psl2_13SubOrbit i =
      (((Finset.univ : Finset SignedRay13).filter
        fun v ↦ rayOrbitTag13 baseSignedRay13 v = i) : Set SignedRay13) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq, hqv⟩ ↦ hqv ▸ (mem_psl2_13SubOrbit_iff i q).mp hq, fun hv ↦
      ⟨psl2_13CosetEquivSignedRay.symm v, (mem_psl2_13SubOrbit_iff i _).mpr (by simpa using hv),
        psl2_13CosetEquivSignedRay.apply_symm_apply v⟩⟩
  rw [← Set.ncard_image_of_injective _ psl2_13CosetEquivSignedRay.injective, himg,
    Set.ncard_coe_finset]; fin_cases i <;> decide
/-- Each of the `4` sub-orbits `psl2_13SubOrbit i` is self-paired. -/
theorem isSelfPairedSubOrbit_psl2_13SubOrbit (i : Fin 4) :
    IsSelfPairedSubOrbit psl2_13Subgroup39 (psl2_13SubOrbit i) := by
  rw [psl2_13SubOrbit, isSelfPairedSubOrbit_orbit_iff]
  change (((psl2_13SubOrbitRep i)⁻¹ : PSL(2, ZMod 13)) :
    PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∈ psl2_13SubOrbit i
  rw [mem_psl2_13SubOrbit_iff, psl2_13CosetEquivSignedRay_mk]
  calc rayOrbitTag13 baseSignedRay13 ((psl2_13SubOrbitRep i)⁻¹ • baseSignedRay13)
      = rayOrbitTag13 (psl2_13SubOrbitRep i • baseSignedRay13) baseSignedRay13 := by
        rw [← rayOrbitTag13_smul (psl2_13SubOrbitRep i) baseSignedRay13, smul_inv_smul]
    _ = i := (rayOrbitTag13_symm _ _).trans (rayOrbitTag13_psl2_13SubOrbitRep i)
/-- Every sub-orbit of `psl2_13Subgroup39` on `PSL(2, ZMod 13) ⧸ psl2_13Subgroup39` is
self-paired. -/
theorem forall_isSelfPairedSubOrbit_psl2_13Subgroup39 :
    ∀ O ∈ SubOrbitSet psl2_13Subgroup39, IsSelfPairedSubOrbit psl2_13Subgroup39 O := by
  intro O hO; rw [subOrbitSet_psl2_13Subgroup39_eq_range] at hO
  rcases hO with ⟨i, rfl⟩; exact isSelfPairedSubOrbit_psl2_13SubOrbit i

end SignedRay13AndSubOrbits

/-! ### 4. The `(13, 6)`-Regular Arc-Transitive Graph and Automorphism Group `PSL(2, 13) × C_2` -/

section PSL2_13SporadicGraphAndAutomorphisms

/-- Combinatorial signed-ray model of `psl2_13SporadicGraph` on `SignedRay13`. -/
def psl2_13RayGraph : SimpleGraph SignedRay13 where
  Adj u v := IsNonzeroSq13 (detForm13 u v)
  symm := by refine ⟨fun u v h ↦ by rwa [detForm13_swap, isNonzeroSq13_neg_iff]⟩
  loopless := by refine ⟨fun u h ↦ by rw [detForm13_self] at h; exact h.1 rfl⟩

@[simp, grind =]
theorem psl2_13RayGraph_adj {u v : SignedRay13} :
    psl2_13RayGraph.Adj u v ↔ IsNonzeroSq13 (detForm13 u v) := Iff.rfl
/-- Decidable adjacency relation on `psl2_13RayGraph`. -/
instance instDecidableRelPSL2_13RayGraphAdj : DecidableRel psl2_13RayGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (IsNonzeroSq13 (detForm13 u v)))
private lemma psl2_13RayGraph_adj_iff_tag_eq_two {u v : SignedRay13} :
    psl2_13RayGraph.Adj u v ↔ rayOrbitTag13 u v = 2 := by
  rw [psl2_13RayGraph_adj]; by_cases huv : u = v
  · subst huv; simp [rayOrbitTag13, detForm13_self, IsNonzeroSq13]
  · by_cases h0 : detForm13 u v = 0
    · simp [rayOrbitTag13, huv, h0, IsNonzeroSq13]
    · by_cases hsq : IsNonzeroSq13 (detForm13 u v) <;> simp [rayOrbitTag13, huv, h0, hsq]
private lemma psl2_13RayGraph_adj_smul (g : PSL(2, ZMod 13)) (u v : SignedRay13) :
    psl2_13RayGraph.Adj (g • u) (g • v) ↔ psl2_13RayGraph.Adj u v := by
  rw [psl2_13RayGraph_adj, psl2_13RayGraph_adj, isNonzeroSq13_detForm13_smul_iff]
private lemma exists_smul_mem_psl2_13SubOrbit_iff (i : Fin 4)
    (u v : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :
    (∃ g : PSL(2, ZMod 13),
        g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∧
          g • v ∈ psl2_13SubOrbit i) ↔
      rayOrbitTag13 (psl2_13CosetEquivSignedRay u) (psl2_13CosetEquivSignedRay v) = i := by
  refine ⟨?_, fun htag ↦ ?_⟩
  · rintro ⟨g, hu, hv⟩; rw [mem_psl2_13SubOrbit_iff, psl2_13CosetEquivSignedRay_smul] at hv
    have hu' : baseSignedRay13 = g • psl2_13CosetEquivSignedRay u := by
      have := congrArg psl2_13CosetEquivSignedRay hu
      rwa [psl2_13CosetEquivSignedRay_smul, psl2_13CosetEquivSignedRay_one, eq_comm] at this
    rwa [hu', rayOrbitTag13_smul] at hv
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective u; refine ⟨k⁻¹, by simp, ?_⟩
    rw [mem_psl2_13SubOrbit_iff, psl2_13CosetEquivSignedRay_smul]
    have hk : baseSignedRay13 =
        k⁻¹ • psl2_13CosetEquivSignedRay (k : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) := by
      rw [psl2_13CosetEquivSignedRay_mk, inv_smul_smul]
    rwa [hk, rayOrbitTag13_smul]

/-- Orbital graph on `PSL(2, ZMod 13) ⧸ psl2_13Subgroup39` attached to `psl2_13SubOrbit i`. -/
def psl2_13OrbitalGraph (i : Fin 4) (hi : i ≠ 0) :
    SimpleGraph (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) where
  Adj u v := ∃ g : PSL(2, ZMod 13),
    g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∧
      g • v ∈ psl2_13SubOrbit i
  symm := by
    refine ⟨fun u v h ↦ (exists_smul_mem_psl2_13SubOrbit_iff i v u).mpr ?_⟩
    rw [rayOrbitTag13_symm]; exact (exists_smul_mem_psl2_13SubOrbit_iff i u v).mp h
  loopless := by
    refine ⟨fun u h ↦ hi ?_⟩
    have := (exists_smul_mem_psl2_13SubOrbit_iff i u u).mp h; simpa [rayOrbitTag13] using this.symm
@[simp]
private lemma neighborSet_psl2_13OrbitalGraph_one (i : Fin 4) (hi : i ≠ 0) :
    (psl2_13OrbitalGraph i hi).neighborSet
        ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      psl2_13SubOrbit i := by
  ext v; simp only [mem_neighborSet, psl2_13OrbitalGraph]
  refine ⟨fun ⟨g, hg1, hgv⟩ ↦ ?_, fun hv ↦ ⟨1, one_smul _ _, by simpa using hv⟩⟩
  have hg_mem : g ∈ psl2_13Subgroup39 := by
    rwa [← MulAction.stabilizer_quotient psl2_13Subgroup39, MulAction.mem_stabilizer_iff]
  change (⟨g, hg_mem⟩ : psl2_13Subgroup39) • v ∈ psl2_13SubOrbit i at hgv
  change v ∈ MulAction.orbit psl2_13Subgroup39 _
  simpa [← mul_smul] using
    MulAction.mem_orbit_of_mem_orbit ⟨g⁻¹, psl2_13Subgroup39.inv_mem hg_mem⟩ hgv

/-- The `(13, 6)`-regular arc-transitive sporadic graph of order `28` on
`PSL(2, ZMod 13) ⧸ psl2_13Subgroup39`, defined from `psl2_13SubOrbit 2`. -/
abbrev psl2_13SporadicGraph : SimpleGraph (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :=
  psl2_13OrbitalGraph 2 (by decide)
/-- Definitional unfolding of adjacency in `psl2_13SporadicGraph`. -/
theorem psl2_13SporadicGraph_adj_def (u v : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :
    psl2_13SporadicGraph.Adj u v = (∃ g : PSL(2, ZMod 13),
      g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∧
        g • v ∈ psl2_13SubOrbit 2) := rfl
@[simp, grind =]
theorem psl2_13SporadicGraph_adj {u v : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39} :
    psl2_13SporadicGraph.Adj u v ↔ ∃ g : PSL(2, ZMod 13),
      g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∧
        g • v ∈ psl2_13SubOrbit 2 := Iff.rfl
/-- Open neighborhood of the identity coset in `psl2_13SporadicGraph` is `psl2_13SubOrbit 2`. -/
theorem neighborSet_psl2_13SporadicGraph_one :
    psl2_13SporadicGraph.neighborSet
        ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      psl2_13SubOrbit 2 := neighborSet_psl2_13OrbitalGraph_one 2 (by decide)
/-- Companion sporadic graph on `PSL(2, ZMod 13) ⧸ psl2_13Subgroup39` from `psl2_13SubOrbit 3`. -/
abbrev psl2_13AltSporadicGraph : SimpleGraph (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :=
  psl2_13OrbitalGraph 3 (by decide)
/-- Open neighborhood of the identity coset in `psl2_13AltSporadicGraph` is `psl2_13SubOrbit 3`. -/
theorem neighborSet_psl2_13AltSporadicGraph_one :
    psl2_13AltSporadicGraph.neighborSet
        ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      psl2_13SubOrbit 3 := neighborSet_psl2_13OrbitalGraph_one 3 (by decide)
/-- Graph isomorphism between `psl2_13SporadicGraph` and `psl2_13RayGraph`. -/
noncomputable def psl2_13SporadicGraphIsoRay : psl2_13SporadicGraph ≃g psl2_13RayGraph where
  toEquiv := psl2_13CosetEquivSignedRay
  map_rel_iff' := by
    intro u v
    exact psl2_13RayGraph_adj_iff_tag_eq_two.trans (exists_smul_mem_psl2_13SubOrbit_iff 2 u v).symm
/-- Projective general linear swap `[![2, 0], ![0, 1]]` on `SignedRay13`. -/
def pgl2SwapRayEquiv : SignedRay13 ≃ SignedRay13 where
  toFun u := toSignedRay13 ![2 * u.1 0, u.1 1]
  invFun u := toSignedRay13 ![7 * u.1 0, u.1 1]
  left_inv := by intro u; revert u; decide
  right_inv := by intro u; revert u; decide
/-- Explicit graph isomorphism between `psl2_13SporadicGraph` and `psl2_13AltSporadicGraph`. -/
noncomputable def psl2_13SporadicIsoAlt : psl2_13SporadicGraph ≃g psl2_13AltSporadicGraph where
  toEquiv := psl2_13CosetEquivSignedRay.trans
    (pgl2SwapRayEquiv.trans psl2_13CosetEquivSignedRay.symm)
  map_rel_iff' := by
    intro u v
    rw [show psl2_13AltSporadicGraph.Adj _ _ ↔ _ from exists_smul_mem_psl2_13SubOrbit_iff 3 _ _,
      psl2_13SporadicGraph_adj, exists_smul_mem_psl2_13SubOrbit_iff 2 u v,
      ← psl2_13RayGraph_adj_iff_tag_eq_two]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    generalize psl2_13CosetEquivSignedRay u = x, psl2_13CosetEquivSignedRay v = y
    have hvec : ∀ w : SignedRay13, (![2 * w.1 0, w.1 1] : Fin 2 → ZMod 13) ≠ 0 := by decide
    let s₁ := rayScale13 ![2 * x.1 0, x.1 1]; let s₂ := rayScale13 ![2 * y.1 0, y.1 1]
    have hs : IsNonzeroSq13 (s₁ * s₂) :=
      isNonzeroSq13_mul (isNonzeroSq13_rayScale13 (hvec x)) (isNonzeroSq13_rayScale13 (hvec y))
    have hdet : detForm13 (pgl2SwapRayEquiv x) (pgl2SwapRayEquiv y) =
        (s₁ * s₂) * (2 * detForm13 x y) := by
      have hx' := toSignedRay13Vec_eq_smul (hvec x)
      have hy' := toSignedRay13Vec_eq_smul (hvec y)
      change detForm13 ⟨toSignedRay13Vec _, _⟩ ⟨toSignedRay13Vec _, _⟩ = _
      simp only [detForm13_def, hx', hy', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have htwo_iff : ∀ a : ZMod 13, (a ≠ 0 ∧ ¬ IsNonzeroSq13 (2 * a)) ↔ IsNonzeroSq13 a := by decide
    rw [psl2_13RayGraph_adj, ← htwo_iff (detForm13 x y)]
    by_cases hxy : x = y
    · subst hxy; simp [rayOrbitTag13, detForm13_self]
    · have hne' : pgl2SwapRayEquiv x ≠ pgl2SwapRayEquiv y := pgl2SwapRayEquiv.injective.ne hxy
      have h0_iff :
          detForm13 (pgl2SwapRayEquiv x) (pgl2SwapRayEquiv y) = 0 ↔ detForm13 x y = 0 := by
        rw [hdet]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero, mul_zero]⟩
        exact (zmod13_mul_eq_zero ((zmod13_mul_eq_zero h).resolve_left hs.1)).resolve_left
          (by decide)
      have hsq_iff : IsNonzeroSq13 (detForm13 (pgl2SwapRayEquiv x) (pgl2SwapRayEquiv y)) ↔
          IsNonzeroSq13 (2 * detForm13 x y) := by rw [hdet, isNonzeroSq13_mul_left_iff hs]
      by_cases h0 : detForm13 x y = 0
      · simp [rayOrbitTag13, hne', h0_iff.mpr h0, h0]
      · by_cases hsq2 : IsNonzeroSq13 (2 * detForm13 x y) <;>
          simp [rayOrbitTag13, hne', h0_iff.not.mpr h0, h0, hsq_iff, hsq2]

/-- Action of `PSL(2, ZMod 13)` by automorphisms on `psl2_13RayGraph`. -/
def psl2_13RayAutHom : PSL(2, ZMod 13) →* (psl2_13RayGraph ≃g psl2_13RayGraph) where
  toFun g := { toEquiv := MulAction.toPerm g
               map_rel_iff' := by intro u v; exact psl2_13RayGraph_adj_smul g u v }
  map_one' := by ext u : 1; exact one_smul PSL(2, ZMod 13) u
  map_mul' g₁ g₂ := by ext u : 1; exact mul_smul g₁ g₂ u
@[simp]
private lemma psl2_13RayAutHom_apply (g : PSL(2, ZMod 13)) (u : SignedRay13) :
    psl2_13RayAutHom g u = g • u := rfl
/-- Action of `PSL(2, ZMod 13)` by automorphisms on `psl2_13SporadicGraph`. -/
def psl2_13SporadicAutHom :
    PSL(2, ZMod 13) →* (psl2_13SporadicGraph ≃g psl2_13SporadicGraph) where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := by
        intro u v; simp only [MulAction.toPerm_apply, psl2_13SporadicGraph_adj]
        exact ⟨fun ⟨k, hku, hkv⟩ ↦ ⟨k * g, by rwa [mul_smul], by rwa [mul_smul]⟩,
          fun ⟨k, hku, hkv⟩ ↦ ⟨k * g⁻¹, by simpa [mul_smul] using hku,
            by simpa [mul_smul] using hkv⟩⟩ }
  map_one' := by ext u; exact one_smul PSL(2, ZMod 13) u
  map_mul' g₁ g₂ := by ext u; exact mul_smul g₁ g₂ u
@[simp]
theorem psl2_13SporadicAutHom_apply (g : PSL(2, ZMod 13))
    (u : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :
    psl2_13SporadicAutHom g u = g • u := rfl
/-- `psl2_13SporadicGraph` is arc-transitive (already under the action of `PSL(2, ZMod 13)`). -/
theorem isArcTransitive_psl2_13SporadicGraph : IsArcTransitive psl2_13SporadicGraph := by
  intro u₁ v₁ u₂ v₂ ⟨g₁, hu₁, hv₁⟩ ⟨g₂, hu₂, hv₂⟩
  obtain ⟨⟨h, hh⟩, hgv⟩ := MulAction.orbit_eq_iff.mp
    ((MulAction.orbit_eq_iff.mpr hv₁).trans (MulAction.orbit_eq_iff.mpr hv₂).symm).symm
  change h • (g₁ • v₁) = g₂ • v₂ at hgv
  have hh1 : h • ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) := by
    rwa [← MulAction.stabilizer_quotient psl2_13Subgroup39, MulAction.mem_stabilizer_iff] at hh
  exact ⟨psl2_13SporadicAutHom (g₂⁻¹ * h * g₁),
    by rw [psl2_13SporadicAutHom_apply, mul_smul, mul_smul, hu₁, hh1, ← hu₂, inv_smul_smul],
    by rw [psl2_13SporadicAutHom_apply, mul_smul, mul_smul, hgv, inv_smul_smul]⟩
private lemma isArcTransitive_psl2_13RayGraph : IsArcTransitive psl2_13RayGraph :=
  (Iso.isArcTransitive_iff psl2_13SporadicGraphIsoRay).mp isArcTransitive_psl2_13SporadicGraph
private lemma connected_psl2_13RayGraph : psl2_13RayGraph.Connected := by
  let w₀ : SignedRay13 := ⟨![0, 1], Or.inr ⟨rfl, Or.inl rfl⟩⟩
  let m₀ : SignedRay13 := ⟨![1, 2], Or.inl (Or.inl rfl)⟩
  have hstep : ∀ x : SignedRay13, baseSignedRay13 = x ∨ psl2_13RayGraph.Adj baseSignedRay13 x ∨
      (∃ y : SignedRay13, psl2_13RayGraph.Adj baseSignedRay13 y ∧ psl2_13RayGraph.Adj y x) ∨
      (psl2_13RayGraph.Adj baseSignedRay13 w₀ ∧ psl2_13RayGraph.Adj w₀ m₀ ∧
        psl2_13RayGraph.Adj m₀ x) := by decide
  have _ : Nonempty SignedRay13 := ⟨baseSignedRay13⟩
  have hreach : ∀ x : SignedRay13, psl2_13RayGraph.Reachable baseSignedRay13 x := fun x ↦ by
    rcases hstep x with rfl | h1 | ⟨y, hy1, hy2⟩ | ⟨h1, h2, h3⟩
    · exact Reachable.refl _
    · exact h1.reachable
    · exact hy1.reachable.trans hy2.reachable
    · exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
/-- `psl2_13SporadicGraph` is connected. -/
theorem connected_psl2_13SporadicGraph : psl2_13SporadicGraph.Connected := by
  have _ : Nonempty (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) :=
    ⟨((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39)⟩
  exact ⟨fun u v ↦ by
    have hr := connected_psl2_13RayGraph.preconnected (psl2_13SporadicGraphIsoRay u)
      (psl2_13SporadicGraphIsoRay v)
    simpa using hr.map psl2_13SporadicGraphIsoRay.symm.toHom⟩
/-- `psl2_13SporadicGraph` is vertex-transitive. -/
theorem isVertexTransitive_psl2_13SporadicGraph :
    psl2_13SporadicGraph.IsVertexTransitive := fun u v ↦ by
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective v
  refine ⟨psl2_13SporadicAutHom (g₂ * g₁⁻¹), ?_⟩
  change ((g₂ * g₁⁻¹ * g₁ : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) = _; simp
private lemma isKTRegular_psl2_13RayGraph : IsKTRegular psl2_13RayGraph 13 6 := by
  rw [isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors]
  have hdeg0 : psl2_13RayGraph.degree baseSignedRay13 = 13 := by decide
  let w₀ : SignedRay13 := ⟨![0, 1], Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hadj0 : psl2_13RayGraph.Adj baseSignedRay13 w₀ := by decide
  have hcn0 : Fintype.card (psl2_13RayGraph.commonNeighbors baseSignedRay13 w₀) = 6 := by decide
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ZMod 13) baseSignedRay13 u
    let φ := psl2_13RayAutHom g
    rw [← psl2_13RayGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    have himg : φ '' psl2_13RayGraph.neighborSet baseSignedRay13 =
        psl2_13RayGraph.neighborSet (φ baseSignedRay13) := by
      ext z; simp only [Set.mem_image, mem_neighborSet]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ φ.map_adj_iff.mpr hx,
        fun hz ↦ ⟨φ.symm z, by simpa using φ.symm.map_adj_iff.mpr hz, φ.apply_symm_apply z⟩⟩
    rw [← psl2_13RayAutHom_apply]
    rw [← himg, Set.ncard_image_of_injective _ φ.injective, ← Set.fintypeCard_eq_ncard,
      psl2_13RayGraph.card_neighborSet_eq_degree, hdeg0]
  · obtain ⟨φ, rfl, rfl⟩ := isArcTransitive_psl2_13RayGraph hadj0 huv
    rw [Set.fintypeCard_eq_ncard, Iso.ncard_commonNeighbors_eq φ, ← Set.fintypeCard_eq_ncard, hcn0]
/-- `psl2_13SporadicGraph` is `(13, 6)`-regular. -/
theorem isKTRegular_psl2_13SporadicGraph : IsKTRegular psl2_13SporadicGraph 13 6 :=
  (Iso.isKTRegular_iff psl2_13SporadicGraphIsoRay).mpr isKTRegular_psl2_13RayGraph
/-- Existence of a `(13, 6)`-regular simple graph. -/
theorem existsKTRegular_thirteen_six : ExistsKTRegular 13 6 :=
  ExistsKTRegular.of_isKTRegular isKTRegular_psl2_13SporadicGraph
/-- Antipodal involution on `SignedRay13` scaling representatives by `2 : ZMod 13`. -/
def antipodeRay13 (u : SignedRay13) : SignedRay13 := toSignedRay13 ((2 : ZMod 13) • u.1)
private lemma antipodeRay13_involutive : Function.Involutive antipodeRay13 := fun u ↦ by
  revert u; decide
private lemma antipodeRay13_smul (g : PSL(2, ZMod 13)) (u : SignedRay13) :
    antipodeRay13 (g • u) = g • antipodeRay13 u := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g; apply Subtype.ext
  have hAu : A • u.1 ≠ 0 := sl2_smul_ne_zero A (signedRay13_ne_zero u)
  have h2u : ∀ w : SignedRay13, (2 : ZMod 13) • w.1 ≠ 0 := by decide
  have hA2u : (2 : ZMod 13) • (A • u.1) ≠ 0 := fun h0 ↦ hAu <| by
    simpa [smul_smul, (by decide : (7 * 2 : ZMod 13) = 1)] using congrArg ((7 : ZMod 13) • ·) h0
  change toSignedRay13Vec ((2 : ZMod 13) • toSignedRay13Vec (A • u.1)) =
    toSignedRay13Vec (A • toSignedRay13Vec ((2 : ZMod 13) • u.1))
  rw [toSignedRay13Vec_eq_smul hAu, toSignedRay13Vec_eq_smul (h2u u),
    smul_comm (2 : ZMod 13) (rayScale13 (A • u.1)) (A • u.1),
    smul_comm A (rayScale13 ((2 : ZMod 13) • u.1)) ((2 : ZMod 13) • u.1), smul_comm A (2 : ZMod 13),
    toSignedRay13Vec_smul_sq (isNonzeroSq13_rayScale13 hAu) hA2u,
    toSignedRay13Vec_smul_sq (isNonzeroSq13_rayScale13 (h2u u)) hA2u]
/-- Antipodal order-`2` graph automorphism of `psl2_13RayGraph`. -/
def antipodeRayGraphAut : psl2_13RayGraph ≃g psl2_13RayGraph where
  toEquiv := { toFun := antipodeRay13, invFun := antipodeRay13
               left_inv := by exact antipodeRay13_involutive
               right_inv := by exact antipodeRay13_involutive }
  map_rel_iff' := by
    intro u v; have h2 : ∀ w : SignedRay13, (2 : ZMod 13) • w.1 ≠ 0 := by decide
    let s₁ := rayScale13 ((2 : ZMod 13) • u.1); let s₂ := rayScale13 ((2 : ZMod 13) • v.1)
    have hs4 : IsNonzeroSq13 (s₁ * s₂ * 4) := isNonzeroSq13_mul
      (isNonzeroSq13_mul (isNonzeroSq13_rayScale13 (h2 u)) (isNonzeroSq13_rayScale13 (h2 v)))
      (by decide)
    have hdet : detForm13 (antipodeRay13 u) (antipodeRay13 v) =
        (s₁ * s₂ * 4) * detForm13 u v := by
      have hu' : (antipodeRay13 u).1 = s₁ • ((2 : ZMod 13) • u.1) := toSignedRay13Vec_eq_smul (h2 u)
      have hv' : (antipodeRay13 v).1 = s₂ • ((2 : ZMod 13) • v.1) := toSignedRay13Vec_eq_smul (h2 v)
      simp only [detForm13_def, hu', hv', Pi.smul_apply, smul_eq_mul]; ring
    change IsNonzeroSq13 (detForm13 (antipodeRay13 u) (antipodeRay13 v)) ↔
      IsNonzeroSq13 (detForm13 u v)
    rw [hdet, isNonzeroSq13_mul_left_iff hs4]
@[simp]
private lemma antipodeRayGraphAut_apply (u : SignedRay13) :
    antipodeRayGraphAut u = antipodeRay13 u := rfl
/-- Central `C_2` action on `psl2_13RayGraph` generated by `antipodeRayGraphAut`. -/
def c2RayAutHom : Multiplicative (ZMod 2) →* (psl2_13RayGraph ≃g psl2_13RayGraph) where
  toFun z := if z = 1 then 1 else antipodeRayGraphAut
  map_one' := rfl
  map_mul' := by
    intro z₁ z₂; ext u : 1; by_cases h1 : z₁ = 1 <;> by_cases h2 : z₂ = 1
    · subst h1 h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · have h12 : z₁ * z₂ = 1 :=
        (by decide : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1) z₁ z₂ h1 h2
      simp only [h1, h2, h12, ↓reduceIte, RelIso.coe_one, id_eq, RelIso.mul_apply,
        antipodeRayGraphAut_apply]
      exact (antipodeRay13_involutive u).symm
@[simp]
private lemma c2RayAutHom_of_ne_one {z : Multiplicative (ZMod 2)} (hz : z ≠ 1) :
    c2RayAutHom z = antipodeRayGraphAut := by
  change (if z = 1 then 1 else antipodeRayGraphAut) = _; simp [hz]
/-- Full automorphism homomorphism
`PSL(2, ZMod 13) × Multiplicative (ZMod 2) →* (psl2_13RayGraph ≃g psl2_13RayGraph)`. -/
def psl2_13RayFullAutHom :
    PSL(2, ZMod 13) × Multiplicative (ZMod 2) →* (psl2_13RayGraph ≃g psl2_13RayGraph) where
  toFun p := psl2_13RayAutHom p.1 * c2RayAutHom p.2
  map_one' := by simp
  map_mul' := by
    intro p₁ p₂
    have hcomm : ∀ (g : PSL(2, ZMod 13)) (z : Multiplicative (ZMod 2)),
        c2RayAutHom z * psl2_13RayAutHom g = psl2_13RayAutHom g * c2RayAutHom z := fun g z ↦ by
      by_cases hz : z = 1
      · subst hz; simp
      · ext u : 1; simp [c2RayAutHom_of_ne_one hz, antipodeRay13_smul]
    calc psl2_13RayAutHom (p₁.1 * p₂.1) * c2RayAutHom (p₁.2 * p₂.2)
        = psl2_13RayAutHom p₁.1 * (psl2_13RayAutHom p₂.1 * c2RayAutHom p₁.2) *
            c2RayAutHom p₂.2 := by simp [map_mul, mul_assoc]
      _ = psl2_13RayAutHom p₁.1 * (c2RayAutHom p₁.2 * psl2_13RayAutHom p₂.1) *
            c2RayAutHom p₂.2 := by rw [hcomm p₂.1 p₁.2]
      _ = (psl2_13RayAutHom p₁.1 * c2RayAutHom p₁.2) *
            (psl2_13RayAutHom p₂.1 * c2RayAutHom p₂.2) := by simp [mul_assoc]
private def w₀Ray13 : SignedRay13 := ⟨![0, 1], Or.inr ⟨rfl, Or.inl rfl⟩⟩
private def z₀Ray13 : SignedRay13 := ⟨![1, 1], Or.inl (Or.inl rfl)⟩
private lemma injective_psl2_13RayFullAutHom : Function.Injective psl2_13RayFullAutHom := by
  rw [injective_iff_map_eq_one]; rintro ⟨g, z⟩ h1
  by_cases hz : z = 1
  · subst hz
    have hall : ∀ u : SignedRay13, g • u = u := fun u ↦ by
      have hu := congrArg (fun φ : psl2_13RayGraph ≃g psl2_13RayGraph ↦ φ u) h1
      change (psl2_13RayAutHom g * c2RayAutHom 1) u = u at hu
      rwa [map_one, mul_one, psl2_13RayAutHom_apply] at hu
    obtain ⟨⟨x, u⟩, rfl⟩ : g ∈ psl2_13Subgroup39 := by
      rw [← stabilizer_baseSignedRay13, MulAction.mem_stabilizer_iff]; exact hall baseSignedRay13
    have hchk : ∀ (a : ZMod 13) (k : ZMod 3),
        slSmulRay13 (transSL13 a * diag3SL13 k) w₀Ray13 = w₀Ray13 →
          slSmulRay13 (transSL13 a * diag3SL13 k) z₀Ray13 = z₀Ray13 → a = 0 ∧ k = 0 := by decide
    obtain ⟨ha, hk⟩ := hchk (Multiplicative.toAdd x) (Multiplicative.toAdd u) (hall w₀Ray13)
      (hall z₀Ray13)
    have hxu : (⟨x, u⟩ : metacyclic39Group) = 1 :=
      SemidirectProduct.ext (Multiplicative.toAdd.injective ha) (Multiplicative.toAdd.injective hk)
    have hg1 : metacyclic39ToPSL ⟨x, u⟩ = 1 := by rw [hxu, map_one]
    exact Prod.ext hg1 rfl
  · exfalso
    have hall : ∀ u : SignedRay13, g • u = antipodeRay13 u := fun u ↦ by
      have hu := congrArg (fun φ : psl2_13RayGraph ≃g psl2_13RayGraph ↦ φ (antipodeRay13 u)) h1
      change (psl2_13RayAutHom g * c2RayAutHom z) (antipodeRay13 u) = antipodeRay13 u at hu
      rwa [c2RayAutHom_of_ne_one hz, RelIso.mul_apply, antipodeRayGraphAut_apply,
        antipodeRay13_involutive, psl2_13RayAutHom_apply] at hu
    obtain ⟨⟨x, u⟩, hxu⟩ : psl2_13SubOrbitRep 1 * g ∈ psl2_13Subgroup39 := by
      rw [← stabilizer_baseSignedRay13, MulAction.mem_stabilizer_iff, mul_smul]
      rw [hall baseSignedRay13]; decide
    have hw : slSmulRay13 (transSL13 (Multiplicative.toAdd x) * diag3SL13 (Multiplicative.toAdd u))
        w₀Ray13 = slSmulRay13 (psl2_13SubOrbitRepSL 1) (antipodeRay13 w₀Ray13) := by
      change metacyclic39ToPSL ⟨x, u⟩ • w₀Ray13 = psl2_13SubOrbitRep 1 • antipodeRay13 w₀Ray13
      rw [hxu, mul_smul, hall w₀Ray13]
    have hz0 : slSmulRay13 (transSL13 (Multiplicative.toAdd x) * diag3SL13 (Multiplicative.toAdd u))
        z₀Ray13 = slSmulRay13 (psl2_13SubOrbitRepSL 1) (antipodeRay13 z₀Ray13) := by
      change metacyclic39ToPSL ⟨x, u⟩ • z₀Ray13 = psl2_13SubOrbitRep 1 • antipodeRay13 z₀Ray13
      rw [hxu, mul_smul, hall z₀Ray13]
    have hno : ∀ (a : ZMod 13) (k : ZMod 3),
        ¬ (slSmulRay13 (transSL13 a * diag3SL13 k) w₀Ray13 =
            slSmulRay13 (psl2_13SubOrbitRepSL 1) (antipodeRay13 w₀Ray13) ∧
           slSmulRay13 (transSL13 a * diag3SL13 k) z₀Ray13 =
            slSmulRay13 (psl2_13SubOrbitRepSL 1) (antipodeRay13 z₀Ray13)) := by decide
    exact hno (Multiplicative.toAdd x) (Multiplicative.toAdd u) ⟨hw, hz0⟩
private def rayAnchor : Fin 8 → SignedRay13
  | 0 => baseSignedRay13 | 1 => w₀Ray13 | 2 => z₀Ray13 | 3 => ⟨![2, 1], Or.inl (Or.inr rfl)⟩
  | 4 => ⟨![1, 3], Or.inl (Or.inl rfl)⟩ | 5 => ⟨![1, 11], Or.inl (Or.inl rfl)⟩
  | 6 => ⟨![2, 6], Or.inl (Or.inr rfl)⟩ | 7 => ⟨![2, 9], Or.inl (Or.inr rfl)⟩
private def raySig4 (u : SignedRay13) : Fin 4 → Bool :=
  fun j ↦ decide (psl2_13RayGraph.Adj u (rayAnchor ⟨j.1, by omega⟩))
private def raySig8 (u : SignedRay13) : Fin 8 → Bool :=
  fun j ↦ decide (psl2_13RayGraph.Adj u (rayAnchor j))
private def allSignedRays13 : List SignedRay13 :=
  (List.finRange 13).flatMap fun a ↦ (List.finRange 13).filterMap fun b ↦
    if h : IsSignedRay13Rep ![a, b] then some ⟨![a, b], h⟩ else none
private def decodeRaySig8 (s : Fin 8 → Bool) : SignedRay13 :=
  (allSignedRays13.find? fun v ↦ decide (raySig8 v = s)).getD baseSignedRay13
private lemma eq_rayAnchor4_of_raySig4 (k : Fin 4) (u : SignedRay13)
    (h : raySig4 u = raySig4 (rayAnchor ⟨k.1 + 4, by omega⟩)) :
    u = rayAnchor ⟨k.1 + 4, by omega⟩ := by revert k u h; decide
private lemma decodeRaySig8_raySig8 (u : SignedRay13) : decodeRaySig8 (raySig8 u) = u := by
  revert u; decide

private lemma ray_aut_eq_one_of_fix_base_triangle (ψ : psl2_13RayGraph ≃g psl2_13RayGraph)
    (hv₀ : ψ baseSignedRay13 = baseSignedRay13)
    (hw₀ : ψ w₀Ray13 = w₀Ray13) (hz₀ : ψ z₀Ray13 = z₀Ray13) : ψ = 1 := by
  let P3 (u : SignedRay13) : Prop :=
    psl2_13RayGraph.Adj baseSignedRay13 u ∧ psl2_13RayGraph.Adj z₀Ray13 u ∧
      ¬ psl2_13RayGraph.Adj w₀Ray13 u ∧ ∀ a : SignedRay13, psl2_13RayGraph.Adj baseSignedRay13 a ∧
        psl2_13RayGraph.Adj w₀Ray13 a ∧ psl2_13RayGraph.Adj z₀Ray13 a → ¬ psl2_13RayGraph.Adj u a
  have hP3_iff : ∀ u : SignedRay13, P3 u ↔ u = rayAnchor 3 := by decide
  have hP3_0 : P3 (rayAnchor 3) := (hP3_iff (rayAnchor 3)).mpr rfl
  have hfix3 : ψ (rayAnchor 3) = rayAnchor 3 := by
    refine (hP3_iff (ψ (rayAnchor 3))).mp ⟨by rw [← hv₀, ψ.map_adj_iff]; exact hP3_0.1,
      by rw [← hz₀, ψ.map_adj_iff]; exact hP3_0.2.1,
      by rw [← hw₀, ψ.map_adj_iff]; exact hP3_0.2.2.1, fun b ⟨hb0, hb1, hb2⟩ hbad ↦ ?_⟩
    exact hP3_0.2.2.2 (ψ.symm b)
      ⟨by simpa [ψ.symm_apply_eq.mpr hv₀.symm] using ψ.symm.map_adj_iff.mpr hb0,
       by simpa [ψ.symm_apply_eq.mpr hw₀.symm] using ψ.symm.map_adj_iff.mpr hb1,
       by simpa [ψ.symm_apply_eq.mpr hz₀.symm] using ψ.symm.map_adj_iff.mpr hb2⟩
      (by simpa using ψ.symm.map_adj_iff.mpr hbad)
  have hfix4 : ∀ j : Fin 4, ψ (rayAnchor ⟨j.1, by omega⟩) = rayAnchor ⟨j.1, by omega⟩ := fun j ↦ by
    fin_cases j <;> first | exact hv₀ | exact hw₀ | exact hz₀ | exact hfix3
  have hsig4 : ∀ u : SignedRay13, raySig4 (ψ u) = raySig4 u := fun u ↦ by
    ext j; simp only [raySig4, decide_eq_decide]; rw [← hfix4 j, ψ.map_adj_iff, hfix4 j]
  have hfix8 : ∀ j : Fin 8, ψ (rayAnchor j) = rayAnchor j
    | 0 => hv₀ | 1 => hw₀ | 2 => hz₀ | 3 => hfix3
    | 4 => eq_rayAnchor4_of_raySig4 0 _ (hsig4 _) | 5 => eq_rayAnchor4_of_raySig4 1 _ (hsig4 _)
    | 6 => eq_rayAnchor4_of_raySig4 2 _ (hsig4 _) | 7 => eq_rayAnchor4_of_raySig4 3 _ (hsig4 _)
  have hsig8 : ∀ u : SignedRay13, raySig8 (ψ u) = raySig8 u := fun u ↦ by
    ext j; simp only [raySig8, decide_eq_decide]; rw [← hfix8 j, ψ.map_adj_iff, hfix8 j]
  ext u : 1; change ψ u = u
  rw [← decodeRaySig8_raySig8 (ψ u), hsig8 u, decodeRaySig8_raySig8 u]

private lemma bijective_psl2_13RayFullAutHom : Function.Bijective psl2_13RayFullAutHom := by
  have _ : Finite PSL(2, ZMod 13) := Finite.of_surjective _ QuotientGroup.mk_surjective
  classical
  let _ : Fintype PSL(2, ZMod 13) := Fintype.ofFinite _
  let _ : Fintype (psl2_13RayGraph ≃g psl2_13RayGraph) :=
    Fintype.ofInjective (fun φ : psl2_13RayGraph ≃g psl2_13RayGraph ↦ φ.toEquiv)
      fun φ₁ φ₂ h ↦ RelIso.ext fun x ↦ Equiv.congr_fun h x
  let Tri := Σ (v : SignedRay13) (w : psl2_13RayGraph.neighborSet v),
    psl2_13RayGraph.commonNeighbors v w.1
  have hKT := isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors.mp
    isKTRegular_psl2_13RayGraph
  have hTri_card : Fintype.card Tri = 2184 := by
    simp only [Tri, Fintype.card_sigma]
    have hinner : ∀ (v : SignedRay13) (w : psl2_13RayGraph.neighborSet v),
        Fintype.card (psl2_13RayGraph.commonNeighbors v w.1) = 6 := fun v w ↦ hKT.2 v w.1 w.2
    have hmid : ∀ v : SignedRay13, Fintype.card (psl2_13RayGraph.neighborSet v) = 13 := fun v ↦ by
      rw [psl2_13RayGraph.card_neighborSet_eq_degree, hKT.1 v]
    simp [hinner, hmid, card_signedRay13]
  have hw0 : psl2_13RayGraph.Adj baseSignedRay13 w₀Ray13 := by decide
  have hz0 : psl2_13RayGraph.Adj baseSignedRay13 z₀Ray13 := by decide
  have hwz0 : psl2_13RayGraph.Adj w₀Ray13 z₀Ray13 := by decide
  let evalTri : (psl2_13RayGraph ≃g psl2_13RayGraph) → Tri := fun φ ↦
    ⟨φ baseSignedRay13, ⟨φ w₀Ray13, φ.map_adj_iff.mpr hw0⟩,
      ⟨φ z₀Ray13, φ.map_adj_iff.mpr hz0, φ.map_adj_iff.mpr hwz0⟩⟩
  have heval_inj : Function.Injective evalTri := fun φ₁ φ₂ h ↦ by
    have hv : φ₁ baseSignedRay13 = φ₂ baseSignedRay13 := congrArg Sigma.fst h
    have hw : φ₁ w₀Ray13 = φ₂ w₀Ray13 := congrArg (fun t : Tri ↦ t.2.1.1) h
    have hz : φ₁ z₀Ray13 = φ₂ z₀Ray13 := congrArg (fun t : Tri ↦ t.2.2.1) h
    exact inv_mul_eq_one.mp <| ray_aut_eq_one_of_fix_base_triangle (φ₁⁻¹ * φ₂)
      (by change φ₁.symm (φ₂ baseSignedRay13) = _; rw [← hv, φ₁.symm_apply_apply])
      (by change φ₁.symm (φ₂ w₀Ray13) = _; rw [← hw, φ₁.symm_apply_apply])
      (by change φ₁.symm (φ₂ z₀Ray13) = _; rw [← hz, φ₁.symm_apply_apply])
  have hle : Fintype.card (psl2_13RayGraph ≃g psl2_13RayGraph) ≤ 2184 :=
    hTri_card ▸ Fintype.card_le_of_injective evalTri heval_inj
  have hdom_card : Fintype.card (PSL(2, ZMod 13) × Multiplicative (ZMod 2)) = 2184 := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := PSL(2, ZMod 13)), card_psl2_13,
      Fintype.card_multiplicative, ZMod.card]
  have hge : 2184 ≤ Fintype.card (psl2_13RayGraph ≃g psl2_13RayGraph) :=
    hdom_card ▸ Fintype.card_le_of_injective psl2_13RayFullAutHom injective_psl2_13RayFullAutHom
  exact (Fintype.bijective_iff_injective_and_card psl2_13RayFullAutHom).mpr
    ⟨injective_psl2_13RayFullAutHom, by omega⟩

/-- Explicit group isomorphism
`(PSL(2, ZMod 13) × Multiplicative (ZMod 2)) ≃* (psl2_13SporadicGraph ≃g psl2_13SporadicGraph)`. -/
noncomputable def psl2_13SporadicAutMulEquiv :
    (PSL(2, ZMod 13) × Multiplicative (ZMod 2)) ≃*
      (psl2_13SporadicGraph ≃g psl2_13SporadicGraph) :=
  (MulEquiv.ofBijective psl2_13RayFullAutHom (by exact bijective_psl2_13RayFullAutHom)).trans
    psl2_13SporadicGraphIsoRay.symm.autCongr
/-- The full automorphism group of `psl2_13SporadicGraph` is isomorphic to
`PSL(2, ZMod 13) × Multiplicative (ZMod 2)`. -/
theorem nonempty_mulEquiv_aut_psl2_13SporadicGraph :
    Nonempty ((PSL(2, ZMod 13) × Multiplicative (ZMod 2)) ≃*
      (psl2_13SporadicGraph ≃g psl2_13SporadicGraph)) := ⟨psl2_13SporadicAutMulEquiv⟩
/-- The full automorphism group of `psl2_13SporadicGraph` has cardinality `2184`. -/
theorem card_aut_psl2_13SporadicGraph :
    Nat.card (psl2_13SporadicGraph ≃g psl2_13SporadicGraph) = 2184 := by
  rw [← Nat.card_congr psl2_13SporadicAutMulEquiv.toEquiv, Nat.card_prod, card_psl2_13,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end PSL2_13SporadicGraphAndAutomorphisms

/-! ### 5. General Transfer to Any Subgroup of Order `39` and Either Length-`13` Sub-Orbit -/

section GeneralSubgroup39Transfer

private def mapQuotientEquivPSL13 {G : Type*} [Group G] (φ : G ≃* G) {H₁ H₂ : Subgroup G}
    (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) : (G ⧸ H₁) ≃ (G ⧸ H₂) where
  toFun q := Quotient.liftOn' q (fun g ↦ (φ g : G ⧸ H₂)) fun g₁ g₂ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact hH ▸ Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.mp h)
  invFun q := Quotient.liftOn' q (fun g ↦ (φ.symm g : G ⧸ H₁)) fun g₁ g₂ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    obtain ⟨k, hk, heq⟩ := hH ▸ QuotientGroup.leftRel_apply.mp h
    exact (φ.symm_apply_eq.mpr heq.symm) ▸ hk
  left_inv q := Quotient.inductionOn' q fun g ↦ congrArg QuotientGroup.mk (φ.symm_apply_apply g)
  right_inv q := Quotient.inductionOn' q fun g ↦ congrArg QuotientGroup.mk (φ.apply_symm_apply g)

private lemma mapQuotientEquivPSL13_smul {G : Type*} [Group G] (φ : G ≃* G) {H₁ H₂ : Subgroup G}
    (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (g : G) (q : G ⧸ H₁) :
    mapQuotientEquivPSL13 φ hH (g • q) = φ g • mapQuotientEquivPSL13 φ hH q := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  change (φ (g * k) : G ⧸ H₂) = φ g • (φ k : G ⧸ H₂); rw [map_mul]; rfl

private lemma image_mapQuotientEquivPSL13_orbit {G : Type*} [Group G] (φ : G ≃* G)
    {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (q : G ⧸ H₁) :
    mapQuotientEquivPSL13 φ hH '' MulAction.orbit H₁ q =
      MulAction.orbit H₂ (mapQuotientEquivPSL13 φ hH q) := by
  ext y; simp only [Set.mem_image, MulAction.mem_orbit_iff, Subtype.exists]
  exact ⟨fun ⟨_, ⟨h, hh, hq⟩, hy⟩ ↦ ⟨φ h, hH ▸ Subgroup.mem_map_of_mem _ hh,
      hy ▸ hq ▸ (mapQuotientEquivPSL13_smul φ hH h q).symm⟩,
    fun ⟨h', hh', hy⟩ ↦ by
      obtain ⟨h, hh, rfl⟩ := hH ▸ hh'
      exact ⟨h • q, ⟨h, hh, rfl⟩, hy ▸ mapQuotientEquivPSL13_smul φ hH h q⟩⟩

private lemma image_mapQuotientEquivPSL13_mem_subOrbitSet_iff {G : Type*} [Group G] (φ : G ≃* G)
    {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (O : Set (G ⧸ H₁)) :
    mapQuotientEquivPSL13 φ hH '' O ∈ SubOrbitSet H₂ ↔ O ∈ SubOrbitSet H₁ := by
  let e := mapQuotientEquivPSL13 φ hH
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, (Set.image_injective.mpr e.injective) ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨e q, hq ▸ image_mapQuotientEquivPSL13_orbit φ hH q⟩⟩
  rw [hy, image_mapQuotientEquivPSL13_orbit φ hH (e.symm y), e.apply_symm_apply]

private lemma isSelfPairedSubOrbit_image_mapQuotientEquivPSL13_iff {G : Type*} [Group G]
    (φ : G ≃* G) {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂)
    (O : Set (G ⧸ H₁)) :
    IsSelfPairedSubOrbit H₂ (mapQuotientEquivPSL13 φ hH '' O) ↔ IsSelfPairedSubOrbit H₁ O := by
  let e := mapQuotientEquivPSL13 φ hH
  by_cases hO : O ∈ SubOrbitSet H₁
  · obtain ⟨q, rfl⟩ := hO; obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have horb : e '' MulAction.orbit H₁ (g₀ : G ⧸ H₁) =
        MulAction.orbit H₂ (φ g₀ : G ⧸ H₂) := image_mapQuotientEquivPSL13_orbit φ hH _
    have hinv : (((φ g₀)⁻¹ : G) : G ⧸ H₂) = e ((g₀⁻¹ : G) : G ⧸ H₁) := by rw [← map_inv]; rfl
    rw [horb, isSelfPairedSubOrbit_orbit_iff, isSelfPairedSubOrbit_orbit_iff, hinv, ← horb]
    exact ⟨fun ⟨z, hz, he⟩ ↦ e.injective he ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩
  · have hO' := mt (image_mapQuotientEquivPSL13_mem_subOrbitSet_iff φ hH O).mp hO
    exact ⟨fun h ↦ absurd h.1 hO', fun h ↦ absurd h.1 hO⟩

private lemma exists_base_graph_for_len13_subOrbit (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    ∃ (Γ₀ : SimpleGraph (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39)) (_ : psl2_13SporadicGraph ≃g Γ₀),
      (∀ u v, Γ₀.Adj u v ↔ ∃ g : PSL(2, ZMod 13),
        g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ∧
          g • v ∈ psl2_13SubOrbit i) ∧
      Γ₀.neighborSet ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
        psl2_13SubOrbit i := by
  rcases hi with rfl | rfl
  · exact ⟨psl2_13SporadicGraph, SimpleGraph.Iso.refl, fun _ _ ↦ Iff.rfl,
      neighborSet_psl2_13SporadicGraph_one⟩
  · exact ⟨psl2_13AltSporadicGraph, psl2_13SporadicIsoAlt, fun _ _ ↦ Iff.rfl,
      neighborSet_psl2_13AltSporadicGraph_one⟩

/-- General theorem for **any** subgroup `K ≤ PSL(2, ZMod 13)` of order `39`: `K` is conjugate to
`psl2_13Subgroup39` and isomorphic to `metacyclic39Group`, its coset space has order `28` and `4`
sub-orbits of lengths `[1, 1, 13, 13]` (all self-paired), and taking **either** sub-orbit `O` of
length `13` defines a connected arc-transitive `(13, 6)`-regular graph on `PSL(2, ZMod 13) ⧸ K`
whose full automorphism group is isomorphic to `PSL(2, ZMod 13) × Multiplicative (ZMod 2)`. -/
theorem exists_psl2_13Subgroup39_sporadicGraph {K : Subgroup PSL(2, ZMod 13)}
    (hK : Nat.card K = 39) :
    (∃ g : PSL(2, ZMod 13), Subgroup.map (MulAut.conj g).toMonoidHom psl2_13Subgroup39 = K) ∧
      Nonempty (K ≃* metacyclic39Group) ∧ Nat.card (PSL(2, ZMod 13) ⧸ K) = 28 ∧
      (∀ O ∈ SubOrbitSet K, IsSelfPairedSubOrbit K O) ∧
      (∃ sub : Fin 4 → Set (PSL(2, ZMod 13) ⧸ K),
        Function.Injective sub ∧ SubOrbitSet K = Set.range sub ∧ (SubOrbitSet K).ncard = 4 ∧
          (∀ i : Fin 4, (sub i).ncard = (![1, 1, 13, 13] : Fin 4 → ℕ) i)) ∧
      ∀ O ∈ SubOrbitSet K, O.ncard = 13 →
        ∃ Γ : SimpleGraph (PSL(2, ZMod 13) ⧸ K),
          (∀ u v : PSL(2, ZMod 13) ⧸ K, Γ.Adj u v ↔ ∃ g : PSL(2, ZMod 13),
            g • u = ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ K) ∧ g • v ∈ O) ∧
          Γ.neighborSet ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ K) = O ∧
          Γ.Connected ∧ IsArcTransitive Γ ∧ Γ.IsVertexTransitive ∧ IsKTRegular Γ 13 6 ∧
          Nonempty ((PSL(2, ZMod 13) × Multiplicative (ZMod 2)) ≃* (Γ ≃g Γ)) := by
  obtain ⟨g₀, hg₀⟩ := exists_conj_psl2_13Subgroup39_of_card_eq hK
  let φ : PSL(2, ZMod 13) ≃* PSL(2, ZMod 13) := MulAut.conj g₀
  let eCoset : (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) ≃ (PSL(2, ZMod 13) ⧸ K) :=
    mapQuotientEquivPSL13 φ hg₀
  let sub : Fin 4 → Set (PSL(2, ZMod 13) ⧸ K) := fun i ↦ eCoset '' psl2_13SubOrbit i
  have hsub_inj : Function.Injective sub :=
    (Set.image_injective.mpr eCoset.injective).comp injective_psl2_13SubOrbit
  have hsub_range : SubOrbitSet K = Set.range sub := by
    ext O'; have hpre : eCoset '' (eCoset ⁻¹' O') = O' := Set.image_preimage_eq O' eCoset.surjective
    rw [← hpre, image_mapQuotientEquivPSL13_mem_subOrbitSet_iff φ hg₀,
      subOrbitSet_psl2_13Subgroup39_eq_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg (eCoset '' ·) hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Set.image_injective.mpr eCoset.injective hi⟩⟩
  have hsub_ncard : ∀ i : Fin 4, (sub i).ncard = (![1, 1, 13, 13] : Fin 4 → ℕ) i := fun i ↦ by
    rw [Set.ncard_image_of_injective _ eCoset.injective, ncard_psl2_13SubOrbit]
  have hall_sp : ∀ O ∈ SubOrbitSet K, IsSelfPairedSubOrbit K O := fun O hO ↦ by
    rw [hsub_range] at hO; rcases hO with ⟨i, rfl⟩
    exact (isSelfPairedSubOrbit_image_mapQuotientEquivPSL13_iff φ hg₀ _).mpr
      (isSelfPairedSubOrbit_psl2_13SubOrbit i)
  have he1 : eCoset ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) =
      ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ K) := congrArg QuotientGroup.mk (map_one φ)
  refine ⟨⟨g₀, hg₀⟩, nonempty_mulEquiv_metacyclic39Group_of_card_eq hK,
    (Nat.card_congr eCoset).symm.trans card_quotient_psl2_13Subgroup39, hall_sp,
    ⟨sub, hsub_inj, hsub_range,
      by rw [hsub_range, Set.ncard_range_of_injective hsub_inj, Nat.card_fin], hsub_ncard⟩,
    fun O hO hO13 ↦ ?_⟩
  rw [hsub_range] at hO; rcases hO with ⟨i, rfl⟩; rw [hsub_ncard i] at hO13
  obtain ⟨Γ₀, iso₀, hadj₀, hnbhd₀⟩ :=
    exists_base_graph_for_len13_subOrbit i (by fin_cases i <;> simp at hO13 ⊢)
  let Γ : SimpleGraph (PSL(2, ZMod 13) ⧸ K) := Γ₀.comap eCoset.symm
  let isoΓ : psl2_13SporadicGraph ≃g Γ := iso₀.trans (Iso.comap eCoset.symm Γ₀).symm
  have hconn : Γ.Connected := by
    have _ : Nonempty (PSL(2, ZMod 13) ⧸ K) :=
      Nonempty.map eCoset connected_psl2_13SporadicGraph.nonempty
    exact ⟨connected_psl2_13SporadicGraph.preconnected.map isoΓ.toHom isoΓ.surjective⟩
  have harc : IsArcTransitive Γ :=
    (Iso.isArcTransitive_iff isoΓ).mp isArcTransitive_psl2_13SporadicGraph
  have _ : Nontrivial (PSL(2, ZMod 13) ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [(Nat.card_congr eCoset).symm.trans card_quotient_psl2_13Subgroup39]; omega)
  refine ⟨Γ, ?_, ?_, hconn, harc, harc.isVertexTransitive hconn,
    (Iso.isKTRegular_iff isoΓ).mp isKTRegular_psl2_13SporadicGraph,
    ⟨psl2_13SporadicAutMulEquiv.trans isoΓ.autCongr⟩⟩
  · intro u v; change Γ₀.Adj (eCoset.symm u) (eCoset.symm v) ↔ _; rw [hadj₀]
    refine ⟨fun ⟨k, hku, hkv⟩ ↦ ⟨φ k, ?_, ?_⟩, fun ⟨g, hgu, hgv⟩ ↦ ⟨φ.symm g, ?_, ?_⟩⟩
    · have := congrArg eCoset hku
      rwa [mapQuotientEquivPSL13_smul φ hg₀, eCoset.apply_symm_apply, he1] at this
    · exact ⟨k • eCoset.symm v, hkv,
        by rw [mapQuotientEquivPSL13_smul φ hg₀, eCoset.apply_symm_apply]⟩
    · apply eCoset.injective
      rw [mapQuotientEquivPSL13_smul φ hg₀, φ.apply_symm_apply, eCoset.apply_symm_apply, he1, hgu]
    · obtain ⟨z, hz, hez⟩ := hgv
      have hz' : eCoset (φ.symm g • eCoset.symm v) = eCoset z := by
        rw [mapQuotientEquivPSL13_smul φ hg₀, φ.apply_symm_apply, eCoset.apply_symm_apply, hez]
      exact eCoset.injective hz' ▸ hz
  · ext v
    change Γ₀.Adj (eCoset.symm ((1 : PSL(2, ZMod 13)) : PSL(2, ZMod 13) ⧸ K)) (eCoset.symm v) ↔
      v ∈ sub i
    rw [eCoset.symm_apply_eq.mpr he1.symm, ← mem_neighborSet, hnbhd₀]
    exact ⟨fun hv ↦ ⟨eCoset.symm v, hv, eCoset.apply_symm_apply v⟩,
      fun ⟨z, hz, hez⟩ ↦ (eCoset.symm_apply_eq.mpr hez.symm).symm ▸ hz⟩

end GeneralSubgroup39Transfer

end Papers.arxiv_2112_00276

end
