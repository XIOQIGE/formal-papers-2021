module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00899.Realization
public import PaperLib.GroupTheory.GroupAction.WeightedBurnside
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Real.Irrational

/-!
# Burnside Enumeration and Closed-Form Fixed-Point Counts

Orbit enumeration, Burnside's lemma, conjugacy-class reduction on `\mathfrak{S}_4` and
`\mathfrak{A}_4`, fixed-point characterizations, closed-form formulas for the `3`-cycle and
`4`-cycle classes, asymptotic `n^4` upper bounds, small-parameter evaluations, and chirality
witnesses from East–Hendriksen–Park, *"On the enumeration of integer tetrahedra"*
(`arXiv:2112.00899`), under standard Lean axioms.

## Main declarations

- `tn`, `tn'`, `td`, `td'`, `tnd`, `tnd'`, `tn_eq_card_tetClassPerimeter`,
  `tn'_eq_card_tetProperClassPerimeter`, `td_eq_card_tetClassDiameter`,
  `td'_eq_card_tetProperClassDiameter`, `tnd_eq_card_tetClassPerimDiam`,
  `tnd'_eq_card_tetProperClassPerimDiam`, `tn_le_tn'`, `td_le_td'`, `tnd_le_tnd'`
- `fix`, `fixDiam`, `fixPerimDiam`, `twentyFour_mul_tn_eq_sum_fix`, `tn_eq_div_twentyFour_sum_fix`,
  `twelve_mul_tn'_eq_sum_fix`, `tn'_eq_div_twelve_sum_fix`, and diameter / mixed counterparts
- `natCard_fixedBy_eq_of_isConj`, `permId4`..`permCycle0132`, `classId4`..`classCycle0132`,
  `twentyFour_mul_tn_eq_collapsed`, `twelve_mul_tn'_eq_collapsed`, `mem_fixedBy_*_iff`
- `fix_permCycle012`, `fix_permCycle0132`, `fix_le_pow_four_of_ne_one`
- `card_orbit_triRectGraph`, `card_orbit_rotSymGraph`, `tn_eq_zero_of_lt_six`,
  `tn_six`..`tn_twelve`, `tn'_six`..`tn'_twelve`, `tn_fifteen_lt_tn'_fifteen`

## Source correspondence

- Section  (`\ref{e:Fix}`, `\ref{e:BS1}`, `\ref{e:BS2}`, Figure ):
  `tn`, `tn'`, `fix`, `twentyFour_mul_tn_eq_sum_fix`, `tn_eq_div_twentyFour_sum_fix`,
  `twelve_mul_tn'_eq_sum_fix`, `tn'_eq_div_twelve_sum_fix`, `tn_le_tn'`, `card_orbit_*`.
- Conjugacy classes `\ref{fix1}`–`\ref{fix5}`, Lemmas , ,
  and Remark : `permId4`..`permCycle0132`, `classId4`..`classCycle0132`,
  collapsed Burnside identities, `mem_fixedBy_*_iff`, `fix_permCycle012`, `fix_permCycle0132`,
  `td`, `td'`, `tnd`, `tnd'`, `fixDiam`, `fixPerimDiam`.
- Section , Lemma , Table , Section :
  `three_mul_diameter_add_three_le_of_mem_Tn`, `le_six_mul_diameter_of_mem_Tn`,
  `tn_eq_zero_of_lt_six`, `tn_six`..`tn_twelve`, `tn'_six`..`tn'_twelve`,
  `tn_fifteen_lt_tn'_fifteen`, `fix_le_pow_four_of_ne_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

/-! ### 1. Enumerative counts and congruence-class cardinalities -/

/-- Number of full congruence classes of integer tetrahedra of perimeter `n`. -/
@[expose] noncomputable def tn (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tn n))
/-- Number of proper (orientation-preserving) congruence classes of perimeter `n`. -/
@[expose] noncomputable def tn' (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tn n))
/-- Number of full congruence classes of integer tetrahedra of diameter `d`. -/
@[expose] noncomputable def td (d : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Td d))
/-- Number of proper (orientation-preserving) congruence classes of diameter `d`. -/
@[expose] noncomputable def td' (d : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Td d))
/-- Number of full congruence classes of integer tetrahedra of perimeter `n` and diameter `d`. -/
@[expose] noncomputable def tnd (n d : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd n d))
/-- Number of proper congruence classes of perimeter `n` and diameter `d`. -/
@[expose] noncomputable def tnd' (n d : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tnd n d))

theorem tn_def (n : ℕ) :
    tn n = Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tn n)) := rfl
theorem tn'_def (n : ℕ) :
    tn' n = Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tn n)) := rfl
theorem td_def (d : ℕ) :
    td d = Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Td d)) := rfl
theorem td'_def (d : ℕ) :
    td' d = Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Td d)) := rfl
theorem tnd_def (n d : ℕ) :
    tnd n d = Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Tnd n d)) := rfl
theorem tnd'_def (n d : ℕ) :
    tnd' n d = Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) (Tnd n d)) := rfl

/-- `tn n` equals the cardinality of `TetClassPerimeter n`. -/
theorem tn_eq_card_tetClassPerimeter (n : ℕ) : tn n = Nat.card (TetClassPerimeter n) :=
  (Nat.card_congr (tetClassPerimeterEquiv n)).symm
/-- `tn' n` equals the cardinality of `TetProperClassPerimeter n`. -/
theorem tn'_eq_card_tetProperClassPerimeter (n : ℕ) :
    tn' n = Nat.card (TetProperClassPerimeter n) :=
  (Nat.card_congr (tetProperClassPerimeterEquiv n)).symm
/-- `td d` equals the cardinality of `TetClassDiameter d`. -/
theorem td_eq_card_tetClassDiameter (d : ℕ) : td d = Nat.card (TetClassDiameter d) :=
  (Nat.card_congr (tetClassDiameterEquiv d)).symm
/-- `td' d` equals the cardinality of `TetProperClassDiameter d`. -/
theorem td'_eq_card_tetProperClassDiameter (d : ℕ) :
    td' d = Nat.card (TetProperClassDiameter d) :=
  (Nat.card_congr (tetProperClassDiameterEquiv d)).symm
/-- `tnd n d` equals the cardinality of `TetClassPerimDiam n d`. -/
theorem tnd_eq_card_tetClassPerimDiam (n d : ℕ) :
    tnd n d = Nat.card (TetClassPerimDiam n d) :=
  (Nat.card_congr (tetClassPerimDiamEquiv n d)).symm
/-- `tnd' n d` equals the cardinality of `TetProperClassPerimDiam n d`. -/
theorem tnd'_eq_card_tetProperClassPerimDiam (n d : ℕ) :
    tnd' n d = Nat.card (TetProperClassPerimDiam n d) :=
  (Nat.card_congr (tetProperClassPerimDiamEquiv n d)).symm

private lemma natCard_le_of_surj {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Surjective f) : Nat.card B ≤ Nat.card A := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_surjective f hf

private lemma natCard_le_of_inj {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Injective f) : Nat.card A ≤ Nat.card B := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective f hf

private def subgroupOrbitProj {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) :
    MulAction.orbitRel.Quotient H X → MulAction.orbitRel.Quotient G X :=
  Quotient.lift (Quotient.mk (MulAction.orbitRel G X)) fun _ _ hab ↦ Quotient.sound <| by
    rcases MulAction.orbitRel_apply.mp hab with ⟨h, rfl⟩
    exact MulAction.orbitRel_apply.mpr ⟨h, rfl⟩

private lemma subgroupOrbitProj_surjective {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) : Function.Surjective (subgroupOrbitProj H (X := X)) := fun q ↦ by
  induction q using Quotient.ind with | _ x => exact ⟨Quotient.mk _ x, rfl⟩

private lemma natCard_orbit_le_subgroup {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (H : Subgroup G) :
    Nat.card (MulAction.orbitRel.Quotient G X) ≤ Nat.card (MulAction.orbitRel.Quotient H X) :=
  natCard_le_of_surj (subgroupOrbitProj H) (subgroupOrbitProj_surjective H)

/-- Full congruence count is at most proper congruence count for fixed perimeter. -/
theorem tn_le_tn' (n : ℕ) : tn n ≤ tn' n := natCard_orbit_le_subgroup (alternatingGroup (Fin 4))
/-- Full congruence count is at most proper congruence count for fixed diameter. -/
theorem td_le_td' (d : ℕ) : td d ≤ td' d := natCard_orbit_le_subgroup (alternatingGroup (Fin 4))
/-- Full congruence count is at most proper congruence count for fixed perimeter and diameter. -/
theorem tnd_le_tnd' (n d : ℕ) : tnd n d ≤ tnd' n d :=
  natCard_orbit_le_subgroup (alternatingGroup (Fin 4))

/-! ### 2. Fixed-point counts and Burnside's lemma -/

/-- Number of elements of `Tn n` fixed by permutation `σ`. -/
@[expose] noncomputable def fix (n : ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ :=
  Nat.card (MulAction.fixedBy (Tn n) σ)
/-- Number of elements of `Td d` fixed by permutation `σ`. -/
@[expose] noncomputable def fixDiam (d : ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ :=
  Nat.card (MulAction.fixedBy (Td d) σ)
/-- Number of elements of `Tnd n d` fixed by permutation `σ`. -/
@[expose] noncomputable def fixPerimDiam (n d : ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ :=
  Nat.card (MulAction.fixedBy (Tnd n d) σ)

theorem fix_def (n : ℕ) (σ : Equiv.Perm (Fin 4)) :
    fix n σ = Nat.card (MulAction.fixedBy (Tn n) σ) := rfl
theorem fixDiam_def (d : ℕ) (σ : Equiv.Perm (Fin 4)) :
    fixDiam d σ = Nat.card (MulAction.fixedBy (Td d) σ) := rfl
theorem fixPerimDiam_def (n d : ℕ) (σ : Equiv.Perm (Fin 4)) :
    fixPerimDiam n d σ = Nat.card (MulAction.fixedBy (Tnd n d) σ) := rfl

private lemma natCard_perm_fin4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

private lemma natCard_alternating_fin4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

private lemma burnside_perm_fin4 {X : Type*} [MulAction (Equiv.Perm (Fin 4)) X] [Finite X] :
    24 * Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) X) =
      ∑ σ : Equiv.Perm (Fin 4), Nat.card (MulAction.fixedBy X σ) := by
  have h := MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    (G := Equiv.Perm (Fin 4)) (X := X)
  rwa [natCard_perm_fin4, mul_comm, finsum_eq_sum_of_fintype] at h

private lemma burnside_alternating_fin4 {X : Type*} [MulAction (Equiv.Perm (Fin 4)) X]
    [Finite X] :
    12 * Nat.card (MulAction.orbitRel.Quotient (alternatingGroup (Fin 4)) X) =
      ∑ σ : alternatingGroup (Fin 4), Nat.card (MulAction.fixedBy X (σ : Equiv.Perm (Fin 4))) := by
  have h := MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    (G := alternatingGroup (Fin 4)) (X := X)
  rw [natCard_alternating_fin4, mul_comm, finsum_eq_sum_of_fintype] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦
    Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)

private lemma div_twentyFour_of_mul {m : ℕ} {f : Equiv.Perm (Fin 4) → ℕ}
    (h : 24 * m = ∑ σ : Equiv.Perm (Fin 4), f σ) (R : Type*) [Field R] [CharZero R] :
    (m : R) = (∑ σ : Equiv.Perm (Fin 4), (f σ : R)) / 24 :=
  eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact_mod_cast h)

private lemma div_twelve_of_mul {m : ℕ} {f : Equiv.Perm (Fin 4) → ℕ}
    (h : 12 * m = ∑ σ : alternatingGroup (Fin 4), f (σ : Equiv.Perm (Fin 4)))
    (R : Type*) [Field R] [CharZero R] :
    (m : R) = (∑ σ : alternatingGroup (Fin 4), (f (σ : Equiv.Perm (Fin 4)) : R)) / 12 :=
  eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact_mod_cast h)

/-- Burnside's lemma (`ℕ` form) for `tn n`. -/
theorem twentyFour_mul_tn_eq_sum_fix (n : ℕ) :
    24 * tn n = ∑ σ : Equiv.Perm (Fin 4), fix n σ := burnside_perm_fin4
/-- Burnside's lemma (`ℚ` form) for `tn n`. -/
theorem tn_eq_div_twentyFour_sum_fix (n : ℕ) :
    (tn n : ℚ) = (∑ σ : Equiv.Perm (Fin 4), (fix n σ : ℚ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_tn_eq_sum_fix n) ℚ
/-- Burnside's lemma (`ℝ` form) for `tn n`. -/
theorem tn_eq_div_twentyFour_sum_fix_real (n : ℕ) :
    (tn n : ℝ) = (∑ σ : Equiv.Perm (Fin 4), (fix n σ : ℝ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_tn_eq_sum_fix n) ℝ
/-- Burnside's lemma (`ℕ` form) for `tn' n`. -/
theorem twelve_mul_tn'_eq_sum_fix (n : ℕ) :
    12 * tn' n = ∑ σ : alternatingGroup (Fin 4), fix n σ := burnside_alternating_fin4
/-- Burnside's lemma (`ℚ` form) for `tn' n`. -/
theorem tn'_eq_div_twelve_sum_fix (n : ℕ) :
    (tn' n : ℚ) = (∑ σ : alternatingGroup (Fin 4), (fix n (σ : Equiv.Perm (Fin 4)) : ℚ)) / 12 :=
  div_twelve_of_mul (twelve_mul_tn'_eq_sum_fix n) ℚ
/-- Burnside's lemma (`ℝ` form) for `tn' n`. -/
theorem tn'_eq_div_twelve_sum_fix_real (n : ℕ) :
    (tn' n : ℝ) = (∑ σ : alternatingGroup (Fin 4), (fix n (σ : Equiv.Perm (Fin 4)) : ℝ)) / 12 :=
  div_twelve_of_mul (twelve_mul_tn'_eq_sum_fix n) ℝ
/-- Burnside's lemma (`ℕ` form) for `td d`. -/
theorem twentyFour_mul_td_eq_sum_fixDiam (d : ℕ) :
    24 * td d = ∑ σ : Equiv.Perm (Fin 4), fixDiam d σ := burnside_perm_fin4
/-- Burnside's lemma (`ℚ` form) for `td d`. -/
theorem td_eq_div_twentyFour_sum_fixDiam (d : ℕ) :
    (td d : ℚ) = (∑ σ : Equiv.Perm (Fin 4), (fixDiam d σ : ℚ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_td_eq_sum_fixDiam d) ℚ
/-- Burnside's lemma (`ℝ` form) for `td d`. -/
theorem td_eq_div_twentyFour_sum_fixDiam_real (d : ℕ) :
    (td d : ℝ) = (∑ σ : Equiv.Perm (Fin 4), (fixDiam d σ : ℝ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_td_eq_sum_fixDiam d) ℝ
/-- Burnside's lemma (`ℕ` form) for `td' d`. -/
theorem twelve_mul_td'_eq_sum_fixDiam (d : ℕ) :
    12 * td' d = ∑ σ : alternatingGroup (Fin 4), fixDiam d σ := burnside_alternating_fin4
/-- Burnside's lemma (`ℚ` form) for `td' d`. -/
theorem td'_eq_div_twelve_sum_fixDiam (d : ℕ) : (td' d : ℚ) =
    (∑ σ : alternatingGroup (Fin 4), (fixDiam d (σ : Equiv.Perm (Fin 4)) : ℚ)) / 12 :=
  div_twelve_of_mul (twelve_mul_td'_eq_sum_fixDiam d) ℚ
/-- Burnside's lemma (`ℝ` form) for `td' d`. -/
theorem td'_eq_div_twelve_sum_fixDiam_real (d : ℕ) : (td' d : ℝ) =
    (∑ σ : alternatingGroup (Fin 4), (fixDiam d (σ : Equiv.Perm (Fin 4)) : ℝ)) / 12 :=
  div_twelve_of_mul (twelve_mul_td'_eq_sum_fixDiam d) ℝ
/-- Burnside's lemma (`ℕ` form) for `tnd n d`. -/
theorem twentyFour_mul_tnd_eq_sum_fixPerimDiam (n d : ℕ) :
    24 * tnd n d = ∑ σ : Equiv.Perm (Fin 4), fixPerimDiam n d σ := burnside_perm_fin4
/-- Burnside's lemma (`ℚ` form) for `tnd n d`. -/
theorem tnd_eq_div_twentyFour_sum_fixPerimDiam (n d : ℕ) :
    (tnd n d : ℚ) = (∑ σ : Equiv.Perm (Fin 4), (fixPerimDiam n d σ : ℚ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_tnd_eq_sum_fixPerimDiam n d) ℚ
/-- Burnside's lemma (`ℝ` form) for `tnd n d`. -/
theorem tnd_eq_div_twentyFour_sum_fixPerimDiam_real (n d : ℕ) :
    (tnd n d : ℝ) = (∑ σ : Equiv.Perm (Fin 4), (fixPerimDiam n d σ : ℝ)) / 24 :=
  div_twentyFour_of_mul (twentyFour_mul_tnd_eq_sum_fixPerimDiam n d) ℝ
/-- Burnside's lemma (`ℕ` form) for `tnd' n d`. -/
theorem twelve_mul_tnd'_eq_sum_fixPerimDiam (n d : ℕ) :
    12 * tnd' n d = ∑ σ : alternatingGroup (Fin 4), fixPerimDiam n d σ := burnside_alternating_fin4
/-- Burnside's lemma (`ℚ` form) for `tnd' n d`. -/
theorem tnd'_eq_div_twelve_sum_fixPerimDiam (n d : ℕ) : (tnd' n d : ℚ) =
    (∑ σ : alternatingGroup (Fin 4), (fixPerimDiam n d (σ : Equiv.Perm (Fin 4)) : ℚ)) / 12 :=
  div_twelve_of_mul (twelve_mul_tnd'_eq_sum_fixPerimDiam n d) ℚ
/-- Burnside's lemma (`ℝ` form) for `tnd' n d`. -/
theorem tnd'_eq_div_twelve_sum_fixPerimDiam_real (n d : ℕ) : (tnd' n d : ℝ) =
    (∑ σ : alternatingGroup (Fin 4), (fixPerimDiam n d (σ : Equiv.Perm (Fin 4)) : ℝ)) / 12 :=
  div_twelve_of_mul (twelve_mul_tnd'_eq_sum_fixPerimDiam n d) ℝ

/-! ### 3. Conjugation invariance, `S₄` and `A₄` conjugacy classes, and fixed sets -/

/-- Explicit bijection between fixed sets of conjugate group elements. -/
def fixedByEquivConj {G X : Type*} [Group G] [MulAction G X] (g h : G) :
    MulAction.fixedBy X (h * g * h⁻¹) ≃ MulAction.fixedBy X g where
  toFun x := ⟨h⁻¹ • x.1, by
    have hx := x.2; rw [MulAction.mem_fixedBy] at hx ⊢
    calc g • (h⁻¹ • x.1) = h⁻¹ • ((h * g * h⁻¹) • x.1) := by simp [mul_assoc, smul_smul]
      _ = h⁻¹ • x.1 := by rw [hx]⟩
  invFun y := ⟨h • y.1, by
    have hy := y.2; rw [MulAction.mem_fixedBy] at hy ⊢
    calc (h * g * h⁻¹) • (h • y.1) = h • (g • y.1) := by simp [mul_assoc, smul_smul]
      _ = h • y.1 := by rw [hy]⟩
  left_inv x := Subtype.ext (smul_inv_smul h x.1)
  right_inv y := Subtype.ext (inv_smul_smul h y.1)

/-- Cardinality of fixed-point sets is invariant under conjugation by an element `h`. -/
theorem natCard_fixedBy_conj {G X : Type*} [Group G] [MulAction G X] (g h : G) :
    Nat.card (MulAction.fixedBy X (h * g * h⁻¹)) = Nat.card (MulAction.fixedBy X g) :=
  Nat.card_congr (fixedByEquivConj g h)

/-- Conjugate elements in any group acting on a set have equinumerous fixed-point sets. -/
theorem natCard_fixedBy_eq_of_isConj {G X : Type*} [Group G] [MulAction G X] {g₁ g₂ : G}
    (h : IsConj g₁ g₂) :
    Nat.card (MulAction.fixedBy X g₁) = Nat.card (MulAction.fixedBy X g₂) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h; rw [← hc]; exact (natCard_fixedBy_conj g₁ c).symm

/-- Conjugate permutations fix the same number of elements in `Tn n`. -/
theorem fix_eq_of_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin 4)} (h : IsConj σ τ) :
    fix n σ = fix n τ := natCard_fixedBy_eq_of_isConj h
/-- Conjugate permutations fix the same number of elements in `Td d`. -/
theorem fixDiam_eq_of_isConj {d : ℕ} {σ τ : Equiv.Perm (Fin 4)} (h : IsConj σ τ) :
    fixDiam d σ = fixDiam d τ := natCard_fixedBy_eq_of_isConj h
/-- Conjugate permutations fix the same number of elements in `Tnd n d`. -/
theorem fixPerimDiam_eq_of_isConj {n d : ℕ} {σ τ : Equiv.Perm (Fin 4)} (h : IsConj σ τ) :
    fixPerimDiam n d σ = fixPerimDiam n d τ := natCard_fixedBy_eq_of_isConj h

/-- Identity permutation in `Equiv.Perm (Fin 4)`. -/
@[expose] def permId4 : Equiv.Perm (Fin 4) := 1
/-- `3`-cycle `(0 1 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permCycle012 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
/-- Double transposition `(0 3)(1 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permDoubleSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
/-- Transposition `(1 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
/-- `4`-cycle `(0 1 3 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permCycle0132 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3

theorem permId4_def : permId4 = (1 : Equiv.Perm (Fin 4)) := rfl
theorem permCycle012_def : permCycle012 = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 := rfl
theorem permDoubleSwap_def : permDoubleSwap = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := rfl
theorem permSwap12_def : permSwap12 = Equiv.swap (1 : Fin 4) 2 := rfl
theorem permCycle0132_def :
    permCycle0132 = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 * Equiv.swap 2 3 := rfl

/-- Conjugacy class of the identity in `Equiv.Perm (Fin 4)`. -/
@[expose] def classId4 : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun σ ↦ σ = 1
/-- Conjugacy class of `3`-cycles in `Equiv.Perm (Fin 4)`. -/
@[expose] def classCycle012 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ ≠ 1 ∧ σ ^ 3 = 1
/-- Conjugacy class of double transpositions in `Equiv.Perm (Fin 4)`. -/
@[expose] def classDoubleSwap : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ ≠ 1 ∧ σ ^ 2 = 1 ∧ ∀ i : Fin 4, σ i ≠ i
/-- Conjugacy class of single transpositions in `Equiv.Perm (Fin 4)`. -/
@[expose] def classSwap12 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ ≠ 1 ∧ σ ^ 2 = 1 ∧ ∃ i : Fin 4, σ i = i
/-- Conjugacy class of `4`-cycles in `Equiv.Perm (Fin 4)`. -/
@[expose] def classCycle0132 : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ ^ 2 ≠ 1 ∧ σ ^ 3 ≠ 1

theorem classId4_def : classId4 = Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ = 1 := rfl
theorem classCycle012_def :
    classCycle012 = Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ ≠ 1 ∧ σ ^ 3 = 1 := rfl
theorem classDoubleSwap_def : classDoubleSwap = Finset.univ.filter
    fun σ : Equiv.Perm (Fin 4) ↦ σ ≠ 1 ∧ σ ^ 2 = 1 ∧ ∀ i : Fin 4, σ i ≠ i := rfl
theorem classSwap12_def : classSwap12 = Finset.univ.filter
    fun σ : Equiv.Perm (Fin 4) ↦ σ ≠ 1 ∧ σ ^ 2 = 1 ∧ ∃ i : Fin 4, σ i = i := rfl
theorem classCycle0132_def :
    classCycle0132 = Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ ^ 2 ≠ 1 ∧ σ ^ 3 ≠ 1 := rfl

theorem card_classId4 : classId4.card = 1 := by decide
theorem card_classCycle012 : classCycle012.card = 8 := by decide
theorem card_classDoubleSwap : classDoubleSwap.card = 3 := by decide
theorem card_classSwap12 : classSwap12.card = 6 := by decide
theorem card_classCycle0132 : classCycle0132.card = 6 := by decide

private lemma cycleType_three_cycle_of_mem {σ : Equiv.Perm (Fin 4)}
    (hne : σ ≠ 1) (hp : σ ^ 3 = 1) : σ.cycleType = {3} := by
  have hord : orderOf σ = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one hp)).resolve_left (mt orderOf_eq_one_iff.mp hne)
  have hcyc : σ.IsCycle := Equiv.Perm.isCycle_of_prime_order'
    (by rw [hord]; decide) (by rw [hord, Fintype.card_fin]; decide)
  rw [hcyc.cycleType, ← hcyc.orderOf, hord]

private lemma cycleType_swap_of_mem {σ : Equiv.Perm (Fin 4)}
    (hne : σ ≠ 1) (hp : σ ^ 2 = 1) {i : Fin 4} (hi : σ i = i) : σ.cycleType = {2} := by
  have hord : orderOf σ = 2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
    (orderOf_dvd_of_pow_eq_one hp)).resolve_left (mt orderOf_eq_one_iff.mp hne)
  have hsupp : σ.support.card ≤ 3 :=
    (Finset.card_le_card fun j hj ↦ Finset.mem_erase.mpr ⟨fun hji ↦ by
      rw [Equiv.Perm.mem_support, hji] at hj; exact hj hi, Finset.mem_univ j⟩).trans (by simp)
  have hcyc : σ.IsCycle :=
    Equiv.Perm.isCycle_of_prime_order (by rw [hord]; decide) (by rw [hord]; omega)
  rw [hcyc.cycleType, ← hcyc.orderOf, hord]

private lemma cycleType_doubleSwap_of_mem {σ : Equiv.Perm (Fin 4)}
    (hp : σ ^ 2 = 1) (hno : ∀ i : Fin 4, σ i ≠ i) : σ.cycleType = {2, 2} := by
  have hrep := @Equiv.Perm.cycleType_of_pow_prime_eq_one _ _ _ σ 2 ⟨by decide⟩ hp
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i ↦ Equiv.Perm.mem_support.mpr (hno i)
  have hsum : σ.cycleType.sum = 4 := by rw [Equiv.Perm.sum_cycleType, hsupp]; decide
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [hrep, show σ.cycleType.card = 2 by omega]; rfl

private lemma cycleType_fourCycle_of_mem {σ : Equiv.Perm (Fin 4)}
    (hp2 : σ ^ 2 ≠ 1) (hp3 : σ ^ 3 ≠ 1) : σ.cycleType = {4} := by
  have hsum_le : σ.cycleType.sum ≤ 4 := by
    simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le σ
  have hge2 : ∀ k ∈ σ.cycleType, 2 ≤ k := fun _ hk ↦ Equiv.Perm.two_le_of_mem_cycleType hk
  have hcard_ne0 : σ.cycleType.card ≠ 0 := fun h0 ↦
    hp2 (by rw [Equiv.Perm.card_cycleType_eq_zero.mp h0, one_pow])
  have hcard_lt2 : σ.cycleType.card < 2 := by
    by_contra hge
    have h2 : 2 ≤ σ.cycleType.card := Nat.le_of_not_lt hge
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (by omega : 0 < σ.cycleType.card))
    let s := σ.cycleType.erase a; have hs : σ.cycleType = a ::ₘ s := (Multiset.cons_erase ha).symm
    have hcs : σ.cycleType.card = s.card + 1 := by rw [hs, Multiset.card_cons]
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < s.card))
    let t := s.erase b; have ht : s = b ::ₘ t := (Multiset.cons_erase hb).symm
    have ha2 := hge2 a ha; have hb2 := hge2 b (by rw [hs]; exact Multiset.mem_cons_of_mem hb)
    have hsum_eq : σ.cycleType.sum = a + (b + t.sum) := by
      rw [hs, ht, Multiset.sum_cons, Multiset.sum_cons]
    have ht0 : t = 0 := by
      by_contra htc; obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero htc
      have hc2 := hge2 c
        (by rw [hs, ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
      have hct := Multiset.le_sum_of_mem hc; omega
    have hct : σ.cycleType = {2, 2} := by
      rw [hs, ht, ht0, show a = 2 by omega, show b = 2 by omega]; rfl
    exact hp2 (by rw [← (by rw [← Equiv.Perm.lcm_cycleType, hct]; decide : orderOf σ = 2),
      pow_orderOf_eq_one])
  obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp (by omega : σ.cycleType.card = 1)
  have hk2 := hge2 k (by rw [hk]; exact Multiset.mem_singleton_self k)
  have hk4 : k ≤ 4 := by have := hsum_le; rw [hk, Multiset.sum_singleton] at this; exact this
  have hord : orderOf σ = k := by rw [← Equiv.Perm.lcm_cycleType, hk]; simp
  have hne2 : k ≠ 2 := fun h ↦ hp2 (by rw [← h, ← hord, pow_orderOf_eq_one])
  have hne3 : k ≠ 3 := fun h ↦ hp3 (by rw [← h, ← hord, pow_orderOf_eq_one])
  rw [hk, show k = 4 by omega]

private lemma ne_one_of_cycleType_eq {σ : Equiv.Perm (Fin 4)} {c : Multiset ℕ}
    (h : σ.cycleType = c) (hc : c ≠ 0) : σ ≠ 1 := fun h1 ↦ by
  rw [h1, Equiv.Perm.cycleType_one] at h; exact hc h.symm

/-- Elements of `classId4` are precisely conjugates of `permId4`. -/
theorem mem_classId4_iff_isConj {σ : Equiv.Perm (Fin 4)} :
    σ ∈ classId4 ↔ IsConj σ permId4 := by simp [classId4_def, permId4_def]

/-- Elements of `classCycle012` are precisely conjugates of `permCycle012`. -/
theorem mem_classCycle012_iff_isConj {σ : Equiv.Perm (Fin 4)} :
    σ ∈ classCycle012 ↔ IsConj σ permCycle012 := by
  have hrep : permCycle012.cycleType = {3} := cycleType_three_cycle_of_mem (by decide) (by decide)
  rw [classCycle012_def, Finset.mem_filter, Equiv.Perm.isConj_iff_cycleType_eq, hrep]
  exact ⟨fun ⟨_, hne, hp⟩ ↦ cycleType_three_cycle_of_mem hne hp, fun hct ↦
    ⟨Finset.mem_univ _, ne_one_of_cycleType_eq hct (by simp), by
      rw [← (by rw [← Equiv.Perm.lcm_cycleType, hct]; simp : orderOf σ = 3), pow_orderOf_eq_one]⟩⟩

/-- Elements of `classDoubleSwap` are precisely conjugates of `permDoubleSwap`. -/
theorem mem_classDoubleSwap_iff_isConj {σ : Equiv.Perm (Fin 4)} :
    σ ∈ classDoubleSwap ↔ IsConj σ permDoubleSwap := by
  have hrep : permDoubleSwap.cycleType = {2, 2} :=
    cycleType_doubleSwap_of_mem (by decide) (by decide)
  rw [classDoubleSwap_def, Finset.mem_filter, Equiv.Perm.isConj_iff_cycleType_eq, hrep]
  refine ⟨fun ⟨_, _, hp, hno⟩ ↦ cycleType_doubleSwap_of_mem hp hno, fun hct ↦
    ⟨Finset.mem_univ _, ne_one_of_cycleType_eq hct (by simp), by
      rw [← (by rw [← Equiv.Perm.lcm_cycleType, hct]; decide : orderOf σ = 2),
        pow_orderOf_eq_one], fun i hi ↦ by
        have hle : σ.support.card ≤ 3 :=
          (Finset.card_le_card fun j hj ↦ Finset.mem_erase.mpr ⟨fun hji ↦ by
            rw [Equiv.Perm.mem_support, hji] at hj; exact hj hi, Finset.mem_univ j⟩).trans (by simp)
        have h4 : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hct]; decide
        omega⟩⟩

/-- Elements of `classSwap12` are precisely conjugates of `permSwap12`. -/
theorem mem_classSwap12_iff_isConj {σ : Equiv.Perm (Fin 4)} :
    σ ∈ classSwap12 ↔ IsConj σ permSwap12 := by
  have hrep : permSwap12.cycleType = {2} :=
    cycleType_swap_of_mem (by decide) (by decide) (by decide : permSwap12 0 = 0)
  rw [classSwap12_def, Finset.mem_filter, Equiv.Perm.isConj_iff_cycleType_eq, hrep]
  refine ⟨fun ⟨_, hne, hp, _, hi⟩ ↦ cycleType_swap_of_mem hne hp hi, fun hct ↦
    ⟨Finset.mem_univ _, ne_one_of_cycleType_eq hct (by simp), by
      rw [← (by rw [← Equiv.Perm.lcm_cycleType, hct]; simp : orderOf σ = 2),
        pow_orderOf_eq_one], ?_⟩⟩
  have hsupp : σ.support.card = 2 := by rw [← Equiv.Perm.sum_cycleType, hct]; simp
  have hne_univ : σ.support ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_fin] at hsupp; omega
  obtain ⟨i, _, hi⟩ := Finset.not_subset.mp fun h ↦
    hne_univ (Finset.Subset.antisymm (Finset.subset_univ _) h)
  exact ⟨i, not_not.mp (by simpa [Equiv.Perm.mem_support] using hi)⟩

/-- Elements of `classCycle0132` are precisely conjugates of `permCycle0132`. -/
theorem mem_classCycle0132_iff_isConj {σ : Equiv.Perm (Fin 4)} :
    σ ∈ classCycle0132 ↔ IsConj σ permCycle0132 := by
  have hrep : permCycle0132.cycleType = {4} := cycleType_fourCycle_of_mem (by decide) (by decide)
  rw [classCycle0132_def, Finset.mem_filter, Equiv.Perm.isConj_iff_cycleType_eq, hrep]
  refine ⟨fun ⟨_, hp2, hp3⟩ ↦ cycleType_fourCycle_of_mem hp2 hp3, fun hct ↦ ?_⟩
  have hord : orderOf σ = 4 := by rw [← Equiv.Perm.lcm_cycleType, hct]; simp
  exact ⟨Finset.mem_univ _,
    fun hp ↦ (by decide : ¬ (4 ∣ 2)) (hord ▸ orderOf_dvd_of_pow_eq_one hp),
    fun hp ↦ (by decide : ¬ (4 ∣ 3)) (hord ▸ orderOf_dvd_of_pow_eq_one hp)⟩

private lemma mem_perm_fin4_partition (σ : Equiv.Perm (Fin 4)) :
    σ ∈ classId4 ∨ σ ∈ classCycle012 ∨ σ ∈ classDoubleSwap ∨
      σ ∈ classSwap12 ∨ σ ∈ classCycle0132 := by revert σ; decide

private lemma classes_pairwise_disjoint :
    Disjoint classId4 classCycle012 ∧ Disjoint classId4 classDoubleSwap ∧
    Disjoint classId4 classSwap12 ∧ Disjoint classId4 classCycle0132 ∧
    Disjoint classCycle012 classDoubleSwap ∧ Disjoint classCycle012 classSwap12 ∧
    Disjoint classCycle012 classCycle0132 ∧ Disjoint classDoubleSwap classSwap12 ∧
    Disjoint classDoubleSwap classCycle0132 ∧ Disjoint classSwap12 classCycle0132 := by decide

private lemma mem_alternating_fin4_iff_classes (σ : Equiv.Perm (Fin 4)) :
    σ ∈ alternatingGroup (Fin 4) ↔
      σ ∈ classId4 ∨ σ ∈ classCycle012 ∨ σ ∈ classDoubleSwap := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType]
  have hd := classes_pairwise_disjoint
  rcases mem_perm_fin4_partition σ with h | h | h | h | h
  · have h1 : σ = 1 := by simpa [classId4_def] using h
    rw [h1]; simp [h1 ▸ h]
  · have hct := (Equiv.Perm.isConj_iff_cycleType_eq.mp (mem_classCycle012_iff_isConj.mp h)).trans
      (cycleType_three_cycle_of_mem (by decide) (by decide))
    have hs : (-1 : ℤˣ) ^ 4 = 1 := by decide
    simp [hct, hs, h]
  · have hct := (Equiv.Perm.isConj_iff_cycleType_eq.mp (mem_classDoubleSwap_iff_isConj.mp h)).trans
      (cycleType_doubleSwap_of_mem (by decide) (by decide))
    have hs : (-1 : ℤˣ) ^ 6 = 1 := by decide
    simp [hct, hs, h]
  · have hct := (Equiv.Perm.isConj_iff_cycleType_eq.mp (mem_classSwap12_iff_isConj.mp h)).trans
      (cycleType_swap_of_mem (by decide) (by decide) (by decide : permSwap12 0 = 0))
    have hs : (-1 : ℤˣ) ^ 3 ≠ 1 := by decide
    simp [hct, hs, Finset.disjoint_right.mp hd.2.2.1 h, Finset.disjoint_right.mp hd.2.2.2.2.2.1 h,
      Finset.disjoint_right.mp hd.2.2.2.2.2.2.2.1 h]
  · have hct := (Equiv.Perm.isConj_iff_cycleType_eq.mp (mem_classCycle0132_iff_isConj.mp h)).trans
      (cycleType_fourCycle_of_mem (by decide) (by decide))
    have hs : (-1 : ℤˣ) ^ 5 ≠ 1 := by decide
    simp [hct, hs, Finset.disjoint_right.mp hd.2.2.2.1 h,
      Finset.disjoint_right.mp hd.2.2.2.2.2.2.1 h,
      Finset.disjoint_right.mp hd.2.2.2.2.2.2.2.2.1 h]

private lemma sum_class_eq {f : Equiv.Perm (Fin 4) → ℕ} (hf : ∀ σ τ, IsConj σ τ → f σ = f τ)
    (s : Finset (Equiv.Perm (Fin 4))) (rep : Equiv.Perm (Fin 4)) (k : ℕ)
    (hc : s.card = k) (hconj : ∀ σ ∈ s, IsConj σ rep) : ∑ σ ∈ s, f σ = k * f rep := by
  rw [Finset.sum_congr rfl fun σ h ↦ hf σ rep (hconj σ h), Finset.sum_const, hc, smul_eq_mul]

private lemma sum_perm_fin4_eq_of_isConj (f : Equiv.Perm (Fin 4) → ℕ)
    (hf : ∀ σ τ, IsConj σ τ → f σ = f τ) :
    ∑ σ : Equiv.Perm (Fin 4), f σ = f permId4 + 8 * f permCycle012 +
      3 * f permDoubleSwap + 6 * f permSwap12 + 6 * f permCycle0132 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 4))) =
      classId4 ∪ (classCycle012 ∪ (classDoubleSwap ∪ (classSwap12 ∪ classCycle0132))) := by
    ext σ; simp [mem_perm_fin4_partition σ]
  have hd := classes_pairwise_disjoint; have hd4 := hd.2.2.2.2.2.2.2.2.2
  have hd3 := Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1⟩
  have hd2 := Finset.disjoint_union_right.mpr
    ⟨hd.2.2.2.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩⟩
  have hd1 := Finset.disjoint_union_right.mpr ⟨hd.1, Finset.disjoint_union_right.mpr
    ⟨hd.2.1, Finset.disjoint_union_right.mpr ⟨hd.2.2.1, hd.2.2.2.1⟩⟩⟩
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3, Finset.sum_union hd4,
    sum_class_eq hf classId4 permId4 1 card_classId4 (fun _ ↦ mem_classId4_iff_isConj.mp),
    sum_class_eq hf classCycle012 permCycle012 8 card_classCycle012
      (fun _ ↦ mem_classCycle012_iff_isConj.mp),
    sum_class_eq hf classDoubleSwap permDoubleSwap 3 card_classDoubleSwap
      (fun _ ↦ mem_classDoubleSwap_iff_isConj.mp),
    sum_class_eq hf classSwap12 permSwap12 6 card_classSwap12
      (fun _ ↦ mem_classSwap12_iff_isConj.mp),
    sum_class_eq hf classCycle0132 permCycle0132 6 card_classCycle0132
      (fun _ ↦ mem_classCycle0132_iff_isConj.mp)]; omega

private lemma sum_alternating_fin4_eq_of_isConj (f : Equiv.Perm (Fin 4) → ℕ)
    (hf : ∀ σ τ, IsConj σ τ → f σ = f τ) :
    ∑ σ : alternatingGroup (Fin 4), f σ =
      f permId4 + 8 * f permCycle012 + 3 * f permDoubleSwap := by
  let S : Finset (Equiv.Perm (Fin 4)) := classId4 ∪ (classCycle012 ∪ classDoubleSwap)
  have hsum_sub : (∑ σ : alternatingGroup (Fin 4), f σ) = ∑ σ ∈ S, f σ := by
    rw [← Finset.sum_subtype S (fun σ ↦ by
      rw [mem_alternating_fin4_iff_classes]; simp only [S, Finset.mem_union]) f]
  have hd := classes_pairwise_disjoint; rw [hsum_sub]; dsimp only [S]
  rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd.1, hd.2.1⟩),
    Finset.sum_union hd.2.2.2.2.1,
    sum_class_eq hf classId4 permId4 1 card_classId4 (fun _ ↦ mem_classId4_iff_isConj.mp),
    sum_class_eq hf classCycle012 permCycle012 8 card_classCycle012
      (fun _ ↦ mem_classCycle012_iff_isConj.mp),
    sum_class_eq hf classDoubleSwap permDoubleSwap 3 card_classDoubleSwap
      (fun _ ↦ mem_classDoubleSwap_iff_isConj.mp)]; omega

private lemma cast_collapsed_full (m c1 c2 c3 c4 c5 : ℕ)
    (h : 24 * m = c1 + 8 * c2 + 3 * c3 + 6 * c4 + 6 * c5) (R : Type*) [Field R] [CharZero R] :
    (m : R) = ((c1 : R) + 8 * c2 + 3 * c3 + 6 * c4 + 6 * c5) / 24 :=
  eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact_mod_cast h)

private lemma cast_collapsed_alt (m c1 c2 c3 : ℕ)
    (h : 12 * m = c1 + 8 * c2 + 3 * c3) (R : Type*) [Field R] [CharZero R] :
    (m : R) = ((c1 : R) + 8 * c2 + 3 * c3) / 12 :=
  eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact_mod_cast h)

/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `tn n`. -/
theorem twentyFour_mul_tn_eq_collapsed (n : ℕ) :
    24 * tn n = fix n permId4 + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap +
      6 * fix n permSwap12 + 6 * fix n permCycle0132 :=
  (twentyFour_mul_tn_eq_sum_fix n).trans
    (sum_perm_fin4_eq_of_isConj (fix n) (fun _ _ h ↦ fix_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `tn n`. -/
theorem tn_eq_collapsed (n : ℕ) :
    (tn n : ℚ) = ((fix n permId4 : ℚ) + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap +
      6 * fix n permSwap12 + 6 * fix n permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_tn_eq_collapsed n) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `tn n`. -/
theorem tn_eq_collapsed_real (n : ℕ) :
    (tn n : ℝ) = ((fix n permId4 : ℝ) + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap +
      6 * fix n permSwap12 + 6 * fix n permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_tn_eq_collapsed n) ℝ
/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `tn' n`. -/
theorem twelve_mul_tn'_eq_collapsed (n : ℕ) :
    12 * tn' n = fix n permId4 + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap :=
  (twelve_mul_tn'_eq_sum_fix n).trans
    (sum_alternating_fin4_eq_of_isConj (fix n) (fun _ _ h ↦ fix_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `tn' n`. -/
theorem tn'_eq_collapsed (n : ℕ) :
    (tn' n : ℚ) = ((fix n permId4 : ℚ) + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_tn'_eq_collapsed n) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `tn' n`. -/
theorem tn'_eq_collapsed_real (n : ℕ) :
    (tn' n : ℝ) = ((fix n permId4 : ℝ) + 8 * fix n permCycle012 + 3 * fix n permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_tn'_eq_collapsed n) ℝ
/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `td d`. -/
theorem twentyFour_mul_td_eq_collapsed (d : ℕ) :
    24 * td d = fixDiam d permId4 + 8 * fixDiam d permCycle012 + 3 * fixDiam d permDoubleSwap +
      6 * fixDiam d permSwap12 + 6 * fixDiam d permCycle0132 :=
  (twentyFour_mul_td_eq_sum_fixDiam d).trans
    (sum_perm_fin4_eq_of_isConj (fixDiam d) (fun _ _ h ↦ fixDiam_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `td d`. -/
theorem td_eq_collapsed (d : ℕ) :
    (td d : ℚ) = ((fixDiam d permId4 : ℚ) + 8 * fixDiam d permCycle012 +
      3 * fixDiam d permDoubleSwap + 6 * fixDiam d permSwap12 + 6 * fixDiam d permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_td_eq_collapsed d) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `td d`. -/
theorem td_eq_collapsed_real (d : ℕ) :
    (td d : ℝ) = ((fixDiam d permId4 : ℝ) + 8 * fixDiam d permCycle012 +
      3 * fixDiam d permDoubleSwap + 6 * fixDiam d permSwap12 + 6 * fixDiam d permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_td_eq_collapsed d) ℝ
/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `td' d`. -/
theorem twelve_mul_td'_eq_collapsed (d : ℕ) :
    12 * td' d = fixDiam d permId4 + 8 * fixDiam d permCycle012 + 3 * fixDiam d permDoubleSwap :=
  (twelve_mul_td'_eq_sum_fixDiam d).trans
    (sum_alternating_fin4_eq_of_isConj (fixDiam d) (fun _ _ h ↦ fixDiam_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `td' d`. -/
theorem td'_eq_collapsed (d : ℕ) : (td' d : ℚ) =
    ((fixDiam d permId4 : ℚ) + 8 * fixDiam d permCycle012 + 3 * fixDiam d permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_td'_eq_collapsed d) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `td' d`. -/
theorem td'_eq_collapsed_real (d : ℕ) : (td' d : ℝ) =
    ((fixDiam d permId4 : ℝ) + 8 * fixDiam d permCycle012 + 3 * fixDiam d permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_td'_eq_collapsed d) ℝ
/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `tnd n d`. -/
theorem twentyFour_mul_tnd_eq_collapsed (n d : ℕ) :
    24 * tnd n d = fixPerimDiam n d permId4 + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap + 6 * fixPerimDiam n d permSwap12 +
      6 * fixPerimDiam n d permCycle0132 :=
  (twentyFour_mul_tnd_eq_sum_fixPerimDiam n d).trans
    (sum_perm_fin4_eq_of_isConj (fixPerimDiam n d) (fun _ _ h ↦ fixPerimDiam_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `tnd n d`. -/
theorem tnd_eq_collapsed (n d : ℕ) :
    (tnd n d : ℚ) = ((fixPerimDiam n d permId4 : ℚ) + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap + 6 * fixPerimDiam n d permSwap12 +
      6 * fixPerimDiam n d permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_tnd_eq_collapsed n d) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `tnd n d`. -/
theorem tnd_eq_collapsed_real (n d : ℕ) :
    (tnd n d : ℝ) = ((fixPerimDiam n d permId4 : ℝ) + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap + 6 * fixPerimDiam n d permSwap12 +
      6 * fixPerimDiam n d permCycle0132) / 24 :=
  cast_collapsed_full _ _ _ _ _ _ (twentyFour_mul_tnd_eq_collapsed n d) ℝ
/-- Conjugacy-class collapsed Burnside identity (`ℕ` form) for `tnd' n d`. -/
theorem twelve_mul_tnd'_eq_collapsed (n d : ℕ) :
    12 * tnd' n d = fixPerimDiam n d permId4 + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap :=
  (twelve_mul_tnd'_eq_sum_fixPerimDiam n d).trans
    (sum_alternating_fin4_eq_of_isConj (fixPerimDiam n d) (fun _ _ h ↦ fixPerimDiam_eq_of_isConj h))
/-- Conjugacy-class collapsed Burnside identity (`ℚ` form) for `tnd' n d`. -/
theorem tnd'_eq_collapsed (n d : ℕ) :
    (tnd' n d : ℚ) = ((fixPerimDiam n d permId4 : ℚ) + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_tnd'_eq_collapsed n d) ℚ
/-- Conjugacy-class collapsed Burnside identity (`ℝ` form) for `tnd' n d`. -/
theorem tnd'_eq_collapsed_real (n d : ℕ) :
    (tnd' n d : ℝ) = ((fixPerimDiam n d permId4 : ℝ) + 8 * fixPerimDiam n d permCycle012 +
      3 * fixPerimDiam n d permDoubleSwap) / 12 :=
  cast_collapsed_alt _ _ _ _ (twelve_mul_tnd'_eq_collapsed n d) ℝ

/-- Every graph in `Tn n` is fixed by the identity permutation `permId4`. -/
theorem fix_permId4_eq_card_Tn (n : ℕ) : fix n permId4 = Nat.card (Tn n) :=
  Nat.card_congr ⟨fun x ↦ x.1, fun G ↦ ⟨G, one_smul _ G⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Every graph in `Td d` is fixed by the identity permutation `permId4`. -/
theorem fixDiam_permId4_eq_card_Td (d : ℕ) : fixDiam d permId4 = Nat.card (Td d) :=
  Nat.card_congr ⟨fun x ↦ x.1, fun G ↦ ⟨G, one_smul _ G⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Every graph in `Tnd n d` is fixed by the identity permutation `permId4`. -/
theorem fixPerimDiam_permId4_eq_card_Tnd (n d : ℕ) :
    fixPerimDiam n d permId4 = Nat.card (Tnd n d) :=
  Nat.card_congr ⟨fun x ↦ x.1, fun G ↦ ⟨G, one_smul _ G⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Fixed-point equation for `permCycle012` on `K4EdgeGraph`. -/
theorem permCycle012_smul_eq_self_iff (G : K4EdgeGraph) :
    permCycle012 • G = G ↔ G.A = G.B ∧ G.B = G.C ∧ G.a = G.b ∧ G.b = G.c := by
  rw [permCycle012_def, K4EdgeGraph.cycle012_smul, K4EdgeGraph.ext_iff]; dsimp only; omega
/-- Fixed-point equation for `permDoubleSwap` on `K4EdgeGraph`. -/
theorem permDoubleSwap_smul_eq_self_iff (G : K4EdgeGraph) :
    permDoubleSwap • G = G ↔ G.B = G.b ∧ G.C = G.c := by
  rw [permDoubleSwap_def, K4EdgeGraph.swap03_swap12_smul, K4EdgeGraph.ext_iff]; dsimp only; omega
/-- Fixed-point equation for `permSwap12` on `K4EdgeGraph`. -/
theorem permSwap12_smul_eq_self_iff (G : K4EdgeGraph) :
    permSwap12 • G = G ↔ G.B = G.C ∧ G.b = G.c := by
  rw [permSwap12_def, K4EdgeGraph.swap12_smul, K4EdgeGraph.ext_iff]; dsimp only; omega
/-- Fixed-point equation for `permCycle0132` on `K4EdgeGraph`. -/
theorem permCycle0132_smul_eq_self_iff (G : K4EdgeGraph) :
    permCycle0132 • G = G ↔ G.A = G.a ∧ G.B = G.C ∧ G.C = G.b ∧ G.b = G.c := by
  rw [permCycle0132_def, K4EdgeGraph.cycle0132_smul, K4EdgeGraph.ext_iff]; dsimp only; omega

/-- Characterization of `MulAction.fixedBy (Tn n) permCycle012`. -/
theorem mem_fixedBy_permCycle012_iff {n : ℕ} (G : Tn n) :
    G ∈ MulAction.fixedBy (Tn n) permCycle012 ↔
      G.1.A = G.1.B ∧ G.1.B = G.1.C ∧ G.1.a = G.1.b ∧ G.1.b = G.1.c := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, smul_tn_coe, permCycle012_smul_eq_self_iff]
/-- Characterization of `MulAction.fixedBy (Tn n) permDoubleSwap`. -/
theorem mem_fixedBy_permDoubleSwap_iff {n : ℕ} (G : Tn n) :
    G ∈ MulAction.fixedBy (Tn n) permDoubleSwap ↔ G.1.B = G.1.b ∧ G.1.C = G.1.c := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, smul_tn_coe, permDoubleSwap_smul_eq_self_iff]
/-- Characterization of `MulAction.fixedBy (Tn n) permSwap12`. -/
theorem mem_fixedBy_permSwap12_iff {n : ℕ} (G : Tn n) :
    G ∈ MulAction.fixedBy (Tn n) permSwap12 ↔ G.1.B = G.1.C ∧ G.1.b = G.1.c := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, smul_tn_coe, permSwap12_smul_eq_self_iff]
/-- Characterization of `MulAction.fixedBy (Tn n) permCycle0132`. -/
theorem mem_fixedBy_permCycle0132_iff {n : ℕ} (G : Tn n) :
    G ∈ MulAction.fixedBy (Tn n) permCycle0132 ↔
      G.1.A = G.1.a ∧ G.1.B = G.1.C ∧ G.1.C = G.1.b ∧ G.1.b = G.1.c := by
  rw [MulAction.mem_fixedBy, Subtype.ext_iff, smul_tn_coe, permCycle0132_smul_eq_self_iff]

/-! ### 4. Closed-form formulas for `(0 1 2)` and `(0 1 3 2)`, and `n⁴` upper bound -/

private lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  simpa using (by decide : Nat.Prime 3).irrational_sqrt

private lemma nat_div_add_sqrt_three_ne_nat {n A : ℕ} (hA : 0 < A) :
    (n : ℝ) / (3 + Real.sqrt 3) ≠ (A : ℝ) := fun heq ↦ by
  have hpos : (0 : ℝ) < 3 + Real.sqrt 3 := by positivity
  have hmul : (n : ℝ) = (A : ℝ) * (3 + Real.sqrt 3) := (div_eq_iff hpos.ne').mp heq
  have hA0 : (A : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA).ne'
  have hrat : Real.sqrt 3 = ((n - 3 * (A : ℤ) : ℤ) : ℚ) / (A : ℚ) := by
    push_cast; field_simp [hA0]; linarith
  exact irrational_sqrt_three.ne_rat (((n - 3 * (A : ℤ) : ℤ) : ℚ) / (A : ℚ)) (by simpa using hrat)

private lemma nat_div_add_two_sqrt_two_ne_nat {n A : ℕ} (hA : 0 < A) :
    (n : ℝ) / (2 + 2 * Real.sqrt 2) ≠ (A : ℝ) := fun heq ↦ by
  have hpos : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
  have hmul : (n : ℝ) = (A : ℝ) * (2 + 2 * Real.sqrt 2) := (div_eq_iff hpos.ne').mp heq
  have hA0 : (2 * (A : ℝ)) ≠ 0 := by positivity
  have hrat : Real.sqrt 2 = ((n - 2 * (A : ℤ) : ℤ) : ℚ) / (2 * (A : ℚ)) := by
    push_cast; field_simp [hA0]; linarith
  exact irrational_sqrt_two.ne_rat (((n - 2 * (A : ℤ) : ℤ) : ℚ) / (2 * (A : ℚ)))
    (by simpa using hrat)

private lemma condT2_T6_cycle012 {A a : ℕ} (hA : 0 < A) (ha : 0 < a) :
    CondT2_T6 ⟨A, A, A, a, a, a, hA, hA, hA, ha, ha, ha⟩ ↔ A ^ 2 < 3 * a ^ 2 := by
  rw [← T2_T3_T6_iff_T2_T3_T4_T5_T6]
  have h2 : CondT2 ⟨A, A, A, a, a, a, hA, hA, hA, ha, ha, ha⟩ := by
    rw [condT2_def]; dsimp only; omega
  have h3_of : A ^ 2 < 3 * a ^ 2 → CondT3 ⟨A, A, A, a, a, a, hA, hA, hA, ha, ha, ha⟩ :=
    fun hsq ↦ by
      have : A < 2 * a := by nlinarith
      rw [condT3_def]; dsimp only; omega
  have h6 : CondT6Int ⟨A, A, A, a, a, a, hA, hA, hA, ha, ha, ha⟩ ↔ A ^ 2 < 3 * a ^ 2 := by
    rw [condT6Int_def]; dsimp only
    have hl : (2 * (A : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (A : ℤ) ^ 2 - (a : ℤ) ^ 2) +
        ((A : ℤ) ^ 2 + (A : ℤ) ^ 2 - (A : ℤ) ^ 2) *
          ((A : ℤ) ^ 2 + (a : ℤ) ^ 2 - (a : ℤ) ^ 2)) ^ 2 = (A : ℤ) ^ 8 := by ring
    have hr : (4 * (A : ℤ) ^ 2 * (A : ℤ) ^ 2 - ((A : ℤ) ^ 2 + (A : ℤ) ^ 2 - (A : ℤ) ^ 2) ^ 2) *
        (4 * (A : ℤ) ^ 2 * (a : ℤ) ^ 2 - ((A : ℤ) ^ 2 + (a : ℤ) ^ 2 - (a : ℤ) ^ 2) ^ 2) =
        3 * (A : ℤ) ^ 4 * (4 * (A : ℤ) ^ 2 * (a : ℤ) ^ 2 - (A : ℤ) ^ 4) := by ring
    rw [hl, hr]; have hAp : (0 : ℤ) < (A : ℤ) ^ 6 := by positivity
    constructor
    · intro hlt
      have := pos_of_mul_pos_right
        (by linarith : (0 : ℤ) < (A : ℤ) ^ 6 * (12 * (a : ℤ) ^ 2 - 4 * (A : ℤ) ^ 2)) hAp.le
      exact_mod_cast (by linarith : (A : ℤ) ^ 2 < 3 * (a : ℤ) ^ 2)
    · intro hsq; have hsqz : (A : ℤ) ^ 2 < 3 * (a : ℤ) ^ 2 := by exact_mod_cast hsq
      linarith [mul_pos hAp (by linarith : (0 : ℤ) < 12 * (a : ℤ) ^ 2 - 4 * (A : ℤ) ^ 2)]
  rw [condT6_iff_condT6Int]
  exact ⟨fun ⟨_, _, h6'⟩ ↦ h6.mp h6', fun hsq ↦ ⟨h2, h3_of hsq, h6.mpr hsq⟩⟩

/-- Closed-form formula for the number of `Tn n` graphs fixed by the `3`-cycle `(0 1 2)`. -/
theorem fix_permCycle012 (n : ℕ) :
    fix n permCycle012 =
      if ¬ (3 ∣ n) then 0 else Nat.floor ((n : ℝ) / (3 + Real.sqrt 3)) := by
  by_cases hdiv : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hdiv; have h3m : 3 ∣ 3 * m := ⟨m, rfl⟩
    simp only [h3m, not_true_eq_false, ↓reduceIte]
    let K : ℕ := Nat.floor (((3 * m : ℕ) : ℝ) / (3 + Real.sqrt 3))
    have hden_pos : (0 : ℝ) < 3 + Real.sqrt 3 := by positivity
    have heqv : MulAction.fixedBy (Tn (3 * m)) permCycle012 ≃ Fin K :=
      { toFun := fun ⟨G, hG⟩ ↦ ⟨G.1.A - 1, by
          obtain ⟨hAB, hBC, hab, hbc⟩ := (mem_fixedBy_permCycle012_iff G).mp hG
          have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
          have hGeq : G.1 = ⟨G.1.A, G.1.A, G.1.A, G.1.a, G.1.a, G.1.a,
              G.1.hA, G.1.hA, G.1.hA, G.1.ha, G.1.ha, G.1.ha⟩ :=
            K4EdgeGraph.ext rfl hAB.symm (hAB.trans hBC).symm rfl hab.symm (hab.trans hbc).symm
          have hsq := (condT2_T6_cycle012 G.1.hA G.1.ha).mp (by rw [← hGeq]; exact G.2.2)
          have hAr : (0 : ℝ) < G.1.A := Nat.cast_pos.mpr G.1.hA
          have hA_lt_sqrt : (G.1.A : ℝ) < Real.sqrt 3 * G.1.a := by
            rw [← sq_lt_sq₀ hAr.le (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
            exact_mod_cast hsq
          have hm_real : ((3 * m : ℕ) : ℝ) = 3 * G.1.A + 3 * G.1.a := by
            exact_mod_cast (by omega : 3 * m = 3 * G.1.A + 3 * G.1.a)
          have hlt_real : (G.1.A : ℝ) < ((3 * m : ℕ) : ℝ) / (3 + Real.sqrt 3) := by
            rw [lt_div_iff₀ hden_pos, hm_real]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
          have := Nat.le_floor hlt_real.le; have := G.1.hA; omega⟩
        invFun := fun k ↦ by
          let A : ℕ := k.1 + 1; have hA_pos : 0 < A := Nat.succ_pos _
          have hA_lt_real := lt_of_le_of_ne (le_trans (Nat.cast_le.mpr k.2)
            (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hden_pos.le)))
            (nat_div_add_sqrt_three_ne_nat hA_pos).symm
          have h1 : (A : ℝ) * (3 + Real.sqrt 3) < 3 * m := by
            have := (lt_div_iff₀ hden_pos).mp hA_lt_real; push_cast at this; simpa [A] using this
          have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have hm_lt : A < m := by exact_mod_cast (by nlinarith : (A : ℝ) < m)
          have ha_pos : 0 < m - A := by omega
          let G : K4EdgeGraph :=
            ⟨A, A, A, m - A, m - A, m - A, hA_pos, hA_pos, hA_pos, ha_pos, ha_pos, ha_pos⟩
          have hsq : A ^ 2 < 3 * (m - A) ^ 2 := by
            have hmr : ((m - A : ℕ) : ℝ) = (m : ℝ) - A := by rw [Nat.cast_sub hm_lt.le]
            have hsq2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr
              (by rw [hmr]; linarith : Real.sqrt 3 * A < 3 * ((m - A : ℕ) : ℝ))
            rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq2
            exact_mod_cast (by linarith : (A : ℝ) ^ 2 < 3 * ((m - A : ℕ) : ℝ) ^ 2)
          have hp : CondT1 (3 * m) G := by
            rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [G]; omega
          exact ⟨⟨G, hp, (condT2_T6_cycle012 hA_pos ha_pos).mpr hsq⟩,
            (mem_fixedBy_permCycle012_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨G, hG⟩ ↦ by
          obtain ⟨hAB, hBC, hab, hbc⟩ := (mem_fixedBy_permCycle012_iff G).mp hG
          have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp; have := G.1.hA
          apply Subtype.ext; apply Subtype.ext; apply K4EdgeGraph.ext <;> dsimp <;> omega
        right_inv := fun _ ↦ Fin.ext (by simp) }
    rw [fix_def, Nat.card_congr heqv, Nat.card_fin]
  · simp only [hdiv, not_false_eq_true, ↓reduceIte]; rw [fix_def, Nat.card_eq_zero]; left
    refine ⟨fun ⟨G, hG⟩ ↦ hdiv ?_⟩
    obtain ⟨hAB, hBC, hab, hbc⟩ := (mem_fixedBy_permCycle012_iff G).mp hG
    have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
    exact ⟨G.1.A + G.1.a, by omega⟩

private lemma condT2_T6_cycle0132 {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    CondT2_T6 ⟨A, B, B, A, B, B, hA, hB, hB, hA, hB, hB⟩ ↔ A ^ 2 < 2 * B ^ 2 := by
  rw [← T2_T3_T6_iff_T2_T3_T4_T5_T6]
  have h2_of : A ^ 2 < 2 * B ^ 2 → CondT2 ⟨A, B, B, A, B, B, hA, hB, hB, hA, hB, hB⟩ :=
    fun hsq ↦ by
      have : A < 2 * B := by nlinarith
      rw [condT2_def]; dsimp only; omega
  have h3_of : A ^ 2 < 2 * B ^ 2 → CondT3 ⟨A, B, B, A, B, B, hA, hB, hB, hA, hB, hB⟩ :=
    fun hsq ↦ by
      have : A < 2 * B := by nlinarith
      rw [condT3_def]; dsimp only; omega
  have h6 : CondT6Int ⟨A, B, B, A, B, B, hA, hB, hB, hA, hB, hB⟩ ↔ A ^ 2 < 2 * B ^ 2 := by
    rw [condT6Int_def]; dsimp only
    have hdiff : (4 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 -
          ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 - (B : ℤ) ^ 2) ^ 2) *
        (4 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 -
          ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 - (B : ℤ) ^ 2) ^ 2) -
        (2 * (A : ℤ) ^ 2 * ((A : ℤ) ^ 2 - (B : ℤ) ^ 2 - (B : ℤ) ^ 2) +
          ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 - (B : ℤ) ^ 2) *
            ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 - (B : ℤ) ^ 2)) ^ 2 =
        8 * (A : ℤ) ^ 6 * (2 * (B : ℤ) ^ 2 - (A : ℤ) ^ 2) := by ring
    rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left (by positivity : (0 : ℤ) < 8 * (A : ℤ) ^ 6),
      sub_pos]; exact_mod_cast Iff.rfl
  rw [condT6_iff_condT6Int]
  exact ⟨fun ⟨_, _, h6'⟩ ↦ h6.mp h6', fun hsq ↦ ⟨h2_of hsq, h3_of hsq, h6.mpr hsq⟩⟩

private lemma nat_floor_div_two {x : ℝ} (hx : 0 ≤ x) : Nat.floor x / 2 = Nat.floor (x / 2) := by
  apply Nat.le_antisymm
  · rw [Nat.le_floor_iff (by positivity)]
    have h1 : ((Nat.floor x / 2 : ℕ) : ℝ) * 2 ≤ Nat.floor x := by
      exact_mod_cast Nat.div_mul_le_self (Nat.floor x) 2
    linarith [Nat.floor_le hx]
  · rw [Nat.le_div_iff_mul_le (by decide), Nat.le_floor_iff hx]
    have h := Nat.floor_le (by positivity : 0 ≤ x / 2); push_cast; linarith

private lemma nat_floor_add_one_div_two {x : ℝ} (hx : 0 ≤ x) :
    (Nat.floor x + 1) / 2 = Nat.floor ((x + 1) / 2) := by
  apply Nat.le_antisymm
  · rw [Nat.le_floor_iff (by positivity)]
    have h1 : 2 * (((Nat.floor x + 1) / 2 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_le (Nat.floor x + 1) 2
    linarith [Nat.floor_le hx]
  · have h := Nat.floor_le (by positivity : 0 ≤ (x + 1) / 2)
    by_cases hm : Nat.floor ((x + 1) / 2) = 0
    · rw [hm]; exact Nat.zero_le _
    · have hm1 : 1 ≤ Nat.floor ((x + 1) / 2) := Nat.pos_of_ne_zero hm
      have h2m : 2 * Nat.floor ((x + 1) / 2) - 1 ≤ Nat.floor x := by
        rw [Nat.le_floor_iff hx, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; linarith
      omega

private lemma card_filter_parity (K r : ℕ) (hr : r = 0 ∨ r = 1) :
    (Finset.univ.filter fun k : Fin K ↦ (k.1 + 1) % 2 = r).card =
      if r = 0 then K / 2 else (K + 1) / 2 := by
  induction K with
  | zero => rcases hr with rfl | rfl <;> simp
  | succ K ih =>
    have hsplit : (Finset.univ.filter fun k : Fin (K + 1) ↦ (k.1 + 1) % 2 = r).card =
        (Finset.univ.filter fun k : Fin K ↦ (k.1 + 1) % 2 = r).card +
          if (K + 1) % 2 = r then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; simp
    rw [hsplit, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' K <;> rcases hr with rfl | rfl <;>
      simp [Nat.add_assoc] <;> omega

private lemma fix_permCycle0132_even (m : ℕ) :
    let x : ℝ := ((2 * m : ℕ) : ℝ) / (2 + 2 * Real.sqrt 2)
    fix (2 * m) permCycle0132 =
      if m % 2 = 0 then Nat.floor x / 2 else (Nat.floor x + 1) / 2 := by
  intro x; let K : ℕ := Nat.floor x
  have hx_nonneg : 0 ≤ x := by positivity
  have hden_pos : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
  have heqv : MulAction.fixedBy (Tn (2 * m)) permCycle0132 ≃
      { k : Fin K // (k.1 + 1) % 2 = m % 2 } :=
    { toFun := fun ⟨G, hG⟩ ↦ ⟨⟨G.1.A - 1, by
        obtain ⟨hAa, hBC, hCb, hbc⟩ := (mem_fixedBy_permCycle0132_iff G).mp hG
        have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
        have hGeq : G.1 = ⟨G.1.A, G.1.B, G.1.B, G.1.A, G.1.B, G.1.B,
            G.1.hA, G.1.hB, G.1.hB, G.1.hA, G.1.hB, G.1.hB⟩ :=
          K4EdgeGraph.ext rfl rfl hBC.symm hAa.symm (hBC.trans hCb).symm
            (hBC.trans (hCb.trans hbc)).symm
        have hsq := (condT2_T6_cycle0132 G.1.hA G.1.hB).mp (by rw [← hGeq]; exact G.2.2)
        have hAr : (0 : ℝ) < G.1.A := Nat.cast_pos.mpr G.1.hA
        have hA_lt_sqrt : (G.1.A : ℝ) < Real.sqrt 2 * G.1.B := by
          rw [← sq_lt_sq₀ hAr.le (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
          exact_mod_cast hsq
        have hm_real : ((2 * m : ℕ) : ℝ) = 2 * G.1.A + 4 * G.1.B := by
          exact_mod_cast (by omega : 2 * m = 2 * G.1.A + 4 * G.1.B)
        have hlt_real : (G.1.A : ℝ) < x := by
          dsimp [x]; rw [lt_div_iff₀ hden_pos, hm_real]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        have := Nat.le_floor hlt_real.le; have := G.1.hA; omega⟩, by
        obtain ⟨hAa, hBC, hCb, hbc⟩ := (mem_fixedBy_permCycle0132_iff G).mp hG
        have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
        have := G.1.hA; rw [show G.1.A - 1 + 1 = G.1.A by omega]; omega⟩
      invFun := fun ⟨k, hk⟩ ↦ by
        let A : ℕ := k.1 + 1; have hA_pos : 0 < A := Nat.succ_pos _
        have hA_lt_real := lt_of_le_of_ne (le_trans (Nat.cast_le.mpr k.2) (Nat.floor_le hx_nonneg))
          (nat_div_add_two_sqrt_two_ne_nat hA_pos).symm
        have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
          rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num
        have h1 : (A : ℝ) * (2 + 2 * Real.sqrt 2) < 2 * m := by
          have := (lt_div_iff₀ hden_pos).mp hA_lt_real; push_cast at this; simpa [A] using this
        have h4A_lt : 2 * A < m := by exact_mod_cast (by nlinarith : (2 * A : ℝ) < m)
        have hB_pos : 0 < (m - A) / 2 := by omega
        let B : ℕ := (m - A) / 2; have h2B : 2 * B = m - A := by omega
        have hsq : A ^ 2 < 2 * B ^ 2 := by
          have hBr : 4 * (B : ℝ) = (2 * m : ℝ) - 2 * A := by
            have h4Br : ((4 * B + 2 * A : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by congr 1; omega
            push_cast at h4Br; linarith
          have hsq2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr
            (by linarith : 2 * Real.sqrt 2 * A < 4 * B)
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq2
          exact_mod_cast (by linarith : (A : ℝ) ^ 2 < 2 * (B : ℝ) ^ 2)
        let G : K4EdgeGraph := ⟨A, B, B, A, B, B, hA_pos, hB_pos, hB_pos, hA_pos, hB_pos, hB_pos⟩
        have hp : CondT1 (2 * m) G := by
          rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [G]; omega
        exact ⟨⟨G, hp, (condT2_T6_cycle0132 hA_pos hB_pos).mpr hsq⟩,
          (mem_fixedBy_permCycle0132_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨G, hG⟩ ↦ by
        obtain ⟨hAa, hBC, hCb, hbc⟩ := (mem_fixedBy_permCycle0132_iff G).mp hG
        have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp; have := G.1.hA
        apply Subtype.ext; apply Subtype.ext; apply K4EdgeGraph.ext <;> dsimp <;> omega
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }
  rw [fix_def, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_parity K (m % 2) (Nat.mod_two_eq_zero_or_one m)

/-- Closed-form formula for the number of `Tn n` graphs fixed by the `4`-cycle `(0 1 3 2)`. -/
theorem fix_permCycle0132 (n : ℕ) :
    fix n permCycle0132 =
      if ¬ (2 ∣ n) then 0
      else if 4 ∣ n then Nat.floor ((n : ℝ) / (4 + 4 * Real.sqrt 2))
      else Nat.floor (((n : ℝ) + 2 + 2 * Real.sqrt 2) / (4 + 4 * Real.sqrt 2)) := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2; have h2m : 2 ∣ 2 * m := ⟨m, rfl⟩
    simp only [h2m, not_true_eq_false, ↓reduceIte]
    have hx_nonneg : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) / (2 + 2 * Real.sqrt 2) := by positivity
    have hden_pos : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
    rw [fix_permCycle0132_even]
    by_cases h4 : 4 ∣ 2 * m
    · have hm : m % 2 = 0 := by omega
      simp only [h4, hm, ↓reduceIte, nat_floor_div_two hx_nonneg]
      congr 1; field_simp [hden_pos.ne']; ring
    · have hm : m % 2 = 1 := by omega
      simp only [h4, hm, Nat.one_ne_zero, ↓reduceIte, nat_floor_add_one_div_two hx_nonneg]
      congr 1; field_simp [hden_pos.ne']; ring
  · simp only [h2, not_false_eq_true, ↓reduceIte]; rw [fix_def, Nat.card_eq_zero]; left
    refine ⟨fun ⟨G, hG⟩ ↦ h2 ?_⟩
    obtain ⟨hAa, hBC, hCb, hbc⟩ := (mem_fixedBy_permCycle0132_iff G).mp hG
    have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
    exact ⟨G.1.A + 2 * G.1.B, by omega⟩

private lemma edge_pos_sub_one_lt_of_Tn {n : ℕ} (G : Tn n) :
    G.1.A - 1 < n ∧ G.1.B - 1 < n ∧ G.1.C - 1 < n ∧
      G.1.a - 1 < n ∧ G.1.b - 1 < n ∧ G.1.c - 1 < n := by
  have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
  have := G.1.hA; have := G.1.hB; have := G.1.hC
  have := G.1.ha; have := G.1.hb; have := G.1.hc; omega

private lemma sub_one_eq_of_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x - 1 = y - 1) : x = y := by omega

/-- Every non-identity permutation in `Equiv.Perm (Fin 4)` fixes at most `n⁴` graphs in `Tn n`. -/
theorem fix_le_pow_four_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin 4)} (hσ : σ ≠ 1) :
    fix n σ ≤ n ^ 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (Tn 0) := ⟨fun G ↦ by
      have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp; have := G.1.hA; omega⟩
    rw [fix_def, Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨G, _⟩ ↦ IsEmpty.false G⟩)]; exact Nat.zero_le _
  have le_fin4 {τ : Equiv.Perm (Fin 4)}
      (f : MulAction.fixedBy (Tn n) τ → Fin n × Fin n × Fin n × Fin n)
      (hf : Function.Injective f) : fix n τ ≤ n ^ 4 := by
    rw [fix_def]
    calc Nat.card (MulAction.fixedBy (Tn n) τ)
        ≤ Nat.card (Fin n × Fin n × Fin n × Fin n) := natCard_le_of_inj f hf
      _ = n ^ 4 := by simp; ring
  let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩; let p (G : Tn n) := edge_pos_sub_one_lt_of_Tn G
  rcases mem_perm_fin4_partition σ with h1 | h2 | h3 | h4 | h5
  · exact absurd (by simpa [classId4_def] using h1) hσ
  · rw [fix_eq_of_isConj (mem_classCycle012_iff_isConj.mp h2)]
    refine le_fin4 (fun ⟨G, _⟩ ↦ (⟨G.1.A - 1, (p G).1⟩, ⟨G.1.a - 1, (p G).2.2.2.1⟩, z0, z0)) ?_
    rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ h
    obtain ⟨hAB₁, hBC₁, hab₁, hbc₁⟩ := (mem_fixedBy_permCycle012_iff G₁).mp hG₁
    obtain ⟨hAB₂, hBC₂, hab₂, hbc₂⟩ := (mem_fixedBy_permCycle012_iff G₂).mp hG₂
    have eA := sub_one_eq_of_pos G₁.1.hA G₂.1.hA (congrArg (fun x ↦ x.1.1) h)
    have ea := sub_one_eq_of_pos G₁.1.ha G₂.1.ha (congrArg (fun x ↦ x.2.1.1) h)
    exact Subtype.ext (Subtype.ext (K4EdgeGraph.ext eA (by rw [← hAB₁, ← hAB₂, eA])
      (by rw [← hBC₁, ← hBC₂, ← hAB₁, ← hAB₂, eA]) ea (by rw [← hab₁, ← hab₂, ea])
      (by rw [← hbc₁, ← hbc₂, ← hab₁, ← hab₂, ea])))
  · rw [fix_eq_of_isConj (mem_classDoubleSwap_iff_isConj.mp h3)]
    refine le_fin4 (fun ⟨G, _⟩ ↦ (⟨G.1.A - 1, (p G).1⟩, ⟨G.1.B - 1, (p G).2.1⟩,
      ⟨G.1.C - 1, (p G).2.2.1⟩, ⟨G.1.a - 1, (p G).2.2.2.1⟩)) ?_
    rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ h
    obtain ⟨hBb₁, hCc₁⟩ := (mem_fixedBy_permDoubleSwap_iff G₁).mp hG₁
    obtain ⟨hBb₂, hCc₂⟩ := (mem_fixedBy_permDoubleSwap_iff G₂).mp hG₂
    have eA := sub_one_eq_of_pos G₁.1.hA G₂.1.hA (congrArg (fun x ↦ x.1.1) h)
    have eB := sub_one_eq_of_pos G₁.1.hB G₂.1.hB (congrArg (fun x ↦ x.2.1.1) h)
    have eC := sub_one_eq_of_pos G₁.1.hC G₂.1.hC (congrArg (fun x ↦ x.2.2.1.1) h)
    have ea := sub_one_eq_of_pos G₁.1.ha G₂.1.ha (congrArg (fun x ↦ x.2.2.2.1) h)
    exact Subtype.ext (Subtype.ext (K4EdgeGraph.ext eA eB eC ea
      (by rw [← hBb₁, ← hBb₂, eB]) (by rw [← hCc₁, ← hCc₂, eC])))
  · rw [fix_eq_of_isConj (mem_classSwap12_iff_isConj.mp h4)]
    refine le_fin4 (fun ⟨G, _⟩ ↦ (⟨G.1.A - 1, (p G).1⟩, ⟨G.1.B - 1, (p G).2.1⟩,
      ⟨G.1.a - 1, (p G).2.2.2.1⟩, ⟨G.1.b - 1, (p G).2.2.2.2.1⟩)) ?_
    rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ h
    obtain ⟨hBC₁, hbc₁⟩ := (mem_fixedBy_permSwap12_iff G₁).mp hG₁
    obtain ⟨hBC₂, hbc₂⟩ := (mem_fixedBy_permSwap12_iff G₂).mp hG₂
    have eA := sub_one_eq_of_pos G₁.1.hA G₂.1.hA (congrArg (fun x ↦ x.1.1) h)
    have eB := sub_one_eq_of_pos G₁.1.hB G₂.1.hB (congrArg (fun x ↦ x.2.1.1) h)
    have ea := sub_one_eq_of_pos G₁.1.ha G₂.1.ha (congrArg (fun x ↦ x.2.2.1.1) h)
    have eb := sub_one_eq_of_pos G₁.1.hb G₂.1.hb (congrArg (fun x ↦ x.2.2.2.1) h)
    exact Subtype.ext (Subtype.ext (K4EdgeGraph.ext eA eB
      (by rw [← hBC₁, ← hBC₂, eB]) ea eb (by rw [← hbc₁, ← hbc₂, eb])))
  · rw [fix_eq_of_isConj (mem_classCycle0132_iff_isConj.mp h5)]
    refine le_fin4 (fun ⟨G, _⟩ ↦ (⟨G.1.A - 1, (p G).1⟩, ⟨G.1.B - 1, (p G).2.1⟩, z0, z0)) ?_
    rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ h
    obtain ⟨hAa₁, hBC₁, hCb₁, hbc₁⟩ := (mem_fixedBy_permCycle0132_iff G₁).mp hG₁
    obtain ⟨hAa₂, hBC₂, hCb₂, hbc₂⟩ := (mem_fixedBy_permCycle0132_iff G₂).mp hG₂
    have eA := sub_one_eq_of_pos G₁.1.hA G₂.1.hA (congrArg (fun x ↦ x.1.1) h)
    have eB := sub_one_eq_of_pos G₁.1.hB G₂.1.hB (congrArg (fun x ↦ x.2.1.1) h)
    exact Subtype.ext (Subtype.ext (K4EdgeGraph.ext eA eB (by rw [← hBC₁, ← hBC₂, eB])
      (by rw [← hAa₁, ← hAa₂, eA]) (by rw [← hCb₁, ← hCb₂, ← hBC₁, ← hBC₂, eB])
      (by rw [← hbc₁, ← hbc₂, ← hCb₁, ← hCb₂, ← hBC₁, ← hBC₂, eB])))

/-! ### 5. Orbit sizes, edge bounds, small-`n` table values, and chirality witness -/

/-- The `S₄`-orbit of the tri-rectangular graph `triRectGraph` has size `24`. -/
theorem card_orbit_triRectGraph :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 4)) triRectGraph) = 24 := by
  have htriv : ∀ σ : Equiv.Perm (Fin 4), σ • triRectGraph = triRectGraph → σ = 1 := by decide
  have heqv : Equiv.Perm (Fin 4) ≃ MulAction.orbit (Equiv.Perm (Fin 4)) triRectGraph :=
    ⟨fun σ ↦ ⟨σ • triRectGraph, MulAction.mem_orbit _ _⟩,
     fun y ↦ Classical.choose (MulAction.mem_orbit_iff.mp y.2),
     fun σ ↦ by
       have hs := Classical.choose_spec
         (MulAction.mem_orbit_iff.mp (MulAction.mem_orbit triRectGraph σ))
       have h2 : σ⁻¹ * Classical.choose
           (MulAction.mem_orbit_iff.mp (MulAction.mem_orbit triRectGraph σ)) = 1 :=
         htriv _ (by rw [mul_smul, hs, inv_smul_smul])
       simpa using congrArg (σ * ·) h2,
     fun y ↦ Subtype.ext (Classical.choose_spec (MulAction.mem_orbit_iff.mp y.2))⟩
  rw [← Nat.card_congr heqv, natCard_perm_fin4]

/-- The `S₄`-orbit of the `120°`-symmetric graph `rotSymGraph` has size `4`. -/
theorem card_orbit_rotSymGraph :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 4)) rotSymGraph) = 4 := by
  have hstab : Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) rotSymGraph) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ • rotSymGraph = rotSymGraph).card = 6
    decide
  have hmul : Nat.card (MulAction.orbit (Equiv.Perm (Fin 4)) rotSymGraph) *
      Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) rotSymGraph) = 24 := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _), mul_comm, ← natCard_perm_fin4]
    exact Subgroup.card_mul_index _
  rw [hstab] at hmul; omega

/-- Every element of `Tn n` satisfies `3 * diameter + 3 ≤ n`. -/
theorem three_mul_diameter_add_three_le_of_mem_Tn {n : ℕ} (G : Tn n) :
    3 * G.1.diameter + 3 ≤ n := by
  have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
  obtain ⟨h2, h3, h4, h5, _⟩ := G.2.2
  rw [condT2_def] at h2; rw [condT3_def] at h3; rw [condT4_def] at h4; rw [condT5_def] at h5
  have := G.1.hA; have := G.1.hB; have := G.1.hC
  have := G.1.ha; have := G.1.hb; have := G.1.hc; rw [K4EdgeGraph.diameter_def]; omega

/-- Every element of `Tn n` satisfies `n ≤ 6 * diameter`. -/
theorem le_six_mul_diameter_of_mem_Tn {n : ℕ} (G : Tn n) : n ≤ 6 * G.1.diameter := by
  have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
  rw [K4EdgeGraph.diameter_def]; omega

/-- Every edge label of an element of `Tn n` is at most `(n - 3) / 3`. -/
theorem edge_le_sub_three_div_three_of_mem_Tn {n : ℕ} (G : Tn n) :
    G.1.A ≤ (n - 3) / 3 ∧ G.1.B ≤ (n - 3) / 3 ∧ G.1.C ≤ (n - 3) / 3 ∧
      G.1.a ≤ (n - 3) / 3 ∧ G.1.b ≤ (n - 3) / 3 ∧ G.1.c ≤ (n - 3) / 3 := by
  have h3 := three_mul_diameter_add_three_le_of_mem_Tn G
  rw [K4EdgeGraph.diameter_def] at h3; omega

private lemma isEmpty_tn_of_lt_six {n : ℕ} (hn : n < 6) : IsEmpty (Tn n) := ⟨fun G ↦ by
  have hp := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
  have := G.1.hA; have := G.1.hB; have := G.1.hC
  have := G.1.ha; have := G.1.hb; have := G.1.hc; omega⟩

/-- There are no integer tetrahedra of perimeter `n < 6`. -/
theorem tn_eq_zero_of_lt_six {n : ℕ} (hn : n < 6) : tn n = 0 := by
  have h := isEmpty_tn_of_lt_six hn; rw [tn_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun q ↦ Quotient.inductionOn' q (fun G ↦ h.false G)⟩

/-- There are no properly congruent integer tetrahedra of perimeter `n < 6`. -/
theorem tn'_eq_zero_of_lt_six {n : ℕ} (hn : n < 6) : tn' n = 0 := by
  have h := isEmpty_tn_of_lt_six hn; rw [tn'_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun q ↦ Quotient.inductionOn' q (fun G ↦ h.false G)⟩

/-- Every permutation fixes zero elements of `Tn n` for `n < 6`. -/
theorem fix_eq_zero_of_lt_six {n : ℕ} (hn : n < 6) (σ : Equiv.Perm (Fin 4)) : fix n σ = 0 := by
  have h := isEmpty_tn_of_lt_six hn; rw [fix_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨G, _⟩ ↦ h.false G⟩

private def edgeFin {n : ℕ} {x : ℕ} (hx : 0 < x) (hle : x ≤ (n - 3) / 3) :
    Fin ((n - 3) / 3) := ⟨x - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hx Nat.one_pos) hle⟩

private def mkK4 (M : ℕ) (A B C a b : Fin M) (c : ℕ) (hc : 0 < c) : K4EdgeGraph :=
  ⟨A.1 + 1, B.1 + 1, C.1 + 1, a.1 + 1, b.1 + 1, c,
    Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, hc⟩

private lemma tn_perim_sum {n : ℕ} (G : Tn n) :
    G.1.A + G.1.B + G.1.C + G.1.a + G.1.b + G.1.c = n := by
  have h := G.2.1; rw [condT1_def, K4EdgeGraph.perimeter_def] at h; exact h

private lemma fix_permId4_eq_sum_fin (n : ℕ) :
    let M := (n - 3) / 3
    fix n permId4 = ∑ A : Fin M, ∑ B : Fin M,
      (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
        if h : A.1 + 1 + (B.1 + 1) + (t.1.1 + 1) + (t.2.1.1 + 1) + (t.2.2.1 + 1) < n then
          CondT2_T6 (mkK4 M A B t.1 t.2.1 t.2.2
            (n - (A.1 + 1 + (B.1 + 1) + (t.1.1 + 1) + (t.2.1.1 + 1) + (t.2.2.1 + 1)))
            (Nat.sub_pos_of_lt h))
        else False).card := by
  intro M
  let P (A B C a b : Fin M) : Prop :=
    if h : A.1 + 1 + (B.1 + 1) + (C.1 + 1) + (a.1 + 1) + (b.1 + 1) < n then
      CondT2_T6 (mkK4 M A B C a b
        (n - (A.1 + 1 + (B.1 + 1) + (C.1 + 1) + (a.1 + 1) + (b.1 + 1))) (Nat.sub_pos_of_lt h))
    else False
  have heqv : Tn n ≃ Σ A : Fin M, Σ B : Fin M,
      { t : Fin M × Fin M × Fin M // P A B t.1 t.2.1 t.2.2 } :=
    { toFun := fun G ↦ by
        have hb := edge_le_sub_three_div_three_of_mem_Tn G; have hp := tn_perim_sum G
        have := G.1.hA; have := G.1.hB; have := G.1.hC
        have := G.1.ha; have := G.1.hb; have := G.1.hc
        let fA := edgeFin G.1.hA hb.1; let fB := edgeFin G.1.hB hb.2.1
        let fC := edgeFin G.1.hC hb.2.2.1; let fa := edgeFin G.1.ha hb.2.2.2.1
        let fb := edgeFin G.1.hb hb.2.2.2.2.1
        have hlt : fA.1 + 1 + (fB.1 + 1) + (fC.1 + 1) + (fa.1 + 1) + (fb.1 + 1) < n := by
          dsimp [fA, fB, fC, fa, fb, edgeFin]; omega
        refine ⟨fA, fB, ⟨(fC, fa, fb), ?_⟩⟩; dsimp only [P]; rw [dite_eq_left hlt]
        have hGeq : G.1 = mkK4 M fA fB fC fa fb
            (n - (fA.1 + 1 + (fB.1 + 1) + (fC.1 + 1) + (fa.1 + 1) + (fb.1 + 1)))
            (Nat.sub_pos_of_lt hlt) := by
          apply K4EdgeGraph.ext <;> dsimp only [mkK4, fA, fB, fC, fa, fb, edgeFin] <;> omega
        rw [← hGeq]; exact G.2.2
      invFun := fun ⟨A, B, ⟨⟨C, a, b⟩, hP⟩⟩ ↦ by
        have hlt : A.1 + 1 + (B.1 + 1) + (C.1 + 1) + (a.1 + 1) + (b.1 + 1) < n := by
          by_contra hn; dsimp only [P] at hP; rw [dite_eq_right hn] at hP; exact hP
        have h26 : CondT2_T6 (mkK4 M A B C a b
            (n - (A.1 + 1 + (B.1 + 1) + (C.1 + 1) + (a.1 + 1) + (b.1 + 1)))
            (Nat.sub_pos_of_lt hlt)) := by dsimp only [P] at hP; rwa [dite_eq_left hlt] at hP
        exact ⟨mkK4 M A B C a b (n - (A.1 + 1 + (B.1 + 1) + (C.1 + 1) + (a.1 + 1) + (b.1 + 1)))
            (Nat.sub_pos_of_lt hlt),
          by rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [mkK4]; omega, h26⟩
      left_inv := fun G ↦ by
        have hp := tn_perim_sum G
        have := G.1.hA; have := G.1.hB; have := G.1.hC
        have := G.1.ha; have := G.1.hb; have := G.1.hc
        apply Subtype.ext; apply K4EdgeGraph.ext <;> dsimp [mkK4, edgeFin] <;> omega
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  rw [fix_permId4_eq_card_Tn, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Fintype.card_sigma]; refine Finset.sum_congr rfl fun B _ ↦ ?_; rw [Fintype.card_subtype]

private lemma card_fixedBy_fin3_aux {n : ℕ} {σ : Equiv.Perm (Fin 4)}
    (mk : ∀ (M : ℕ), Fin M → Fin M → Fin M → K4EdgeGraph)
    (hperim : ∀ (M : ℕ) (t : Fin M × Fin M × Fin M),
      t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n →
      (mk M t.1 t.2.1 t.2.2).A + (mk M t.1 t.2.1 t.2.2).B + (mk M t.1 t.2.1 t.2.2).C +
      (mk M t.1 t.2.1 t.2.2).a + (mk M t.1 t.2.1 t.2.2).b + (mk M t.1 t.2.1 t.2.2).c = n)
    (hfix : ∀ (M : ℕ) (t : Fin M × Fin M × Fin M),
      σ • mk M t.1 t.2.1 t.2.2 = mk M t.1 t.2.1 t.2.2)
    (to3 : MulAction.fixedBy (Tn n) σ → Fin ((n - 3) / 3) × Fin ((n - 3) / 3) × Fin ((n - 3) / 3))
    (hbounds : ∀ G, (to3 G).1.1 + 1 + 2 * ((to3 G).2.1.1 + 1) + 2 * ((to3 G).2.2.1 + 1) < n)
    (hleft : ∀ G, mk ((n - 3) / 3) (to3 G).1 (to3 G).2.1 (to3 G).2.2 = G.1.1)
    (hright : ∀ t : Fin ((n - 3) / 3) × Fin ((n - 3) / 3) × Fin ((n - 3) / 3),
      ∀ _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n,
      ∀ hG, to3 ⟨⟨mk ((n - 3) / 3) t.1 t.2.1 t.2.2, hG⟩,
        Subtype.ext (by rw [smul_tn_coe]; exact hfix _ t)⟩ = t) :
    let M := (n - 3) / 3
    fix n σ = (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
      if _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n then
        CondT2_T6 (mk M t.1 t.2.1 t.2.2) else False).card := by
  intro M
  let P (t : Fin M × Fin M × Fin M) : Prop :=
    if _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n then
      CondT2_T6 (mk M t.1 t.2.1 t.2.2) else False
  have heqv : MulAction.fixedBy (Tn n) σ ≃ { t : Fin M × Fin M × Fin M // P t } :=
    { toFun := fun G ↦ ⟨to3 G, by
        dsimp only [P]; rw [dite_eq_left (hbounds G), hleft G]; exact G.1.2.2⟩
      invFun := fun ⟨t, hP⟩ ↦ by
        have hlt : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n := by
          by_contra hn; dsimp only [P] at hP; rw [dite_eq_right hn] at hP; exact hP
        have h26 : CondT2_T6 (mk M t.1 t.2.1 t.2.2) := by
          dsimp only [P] at hP; rwa [dite_eq_left hlt] at hP
        have hp : CondT1 n (mk M t.1 t.2.1 t.2.2) := by
          rw [condT1_def, K4EdgeGraph.perimeter_def]; exact hperim M t hlt
        exact ⟨⟨mk M t.1 t.2.1 t.2.2, hp, h26⟩, Subtype.ext (by rw [smul_tn_coe]; exact hfix M t)⟩
      left_inv := fun G ↦ Subtype.ext (Subtype.ext (hleft G))
      right_inv := fun ⟨t, hP⟩ ↦ by
        have hlt : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n := by
          by_contra hn; dsimp only [P] at hP; rw [dite_eq_right hn] at hP; exact hP
        exact Subtype.ext (hright t hlt _) }
  rw [fix_def, Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def mkDoubleSwap (n M : ℕ) (A B C : Fin M) : K4EdgeGraph :=
  ⟨A.1 + 1, B.1 + 1, C.1 + 1, max 1 (n - (A.1 + 1 + 2 * (B.1 + 1) + 2 * (C.1 + 1))),
    B.1 + 1, C.1 + 1, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), Nat.succ_pos _, Nat.succ_pos _⟩

private lemma fix_permDoubleSwap_eq_card_fin (n : ℕ) :
    let M := (n - 3) / 3
    fix n permDoubleSwap = (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
      if _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n then
        CondT2_T6 (mkDoubleSwap n M t.1 t.2.1 t.2.2) else False).card := by
  refine card_fixedBy_fin3_aux (mkDoubleSwap n) (fun _ t h ↦ ?_) (fun _ t ↦ ?_)
    (fun ⟨G, _⟩ ↦ let h := edge_le_sub_three_div_three_of_mem_Tn G
      (edgeFin G.1.hA h.1, edgeFin G.1.hB h.2.1, edgeFin G.1.hC h.2.2.1))
    (fun ⟨G, hG⟩ ↦ ?_) (fun ⟨G, hG⟩ ↦ ?_) (fun t _ _ ↦ ?_)
  · dsimp [mkDoubleSwap]; omega
  · rw [permDoubleSwap_smul_eq_self_iff]; exact ⟨rfl, rfl⟩
  · have ⟨hBb, hCc⟩ := (mem_fixedBy_permDoubleSwap_iff G).mp hG; have hp := tn_perim_sum G
    have := G.1.hA; have := G.1.hB; have := G.1.hC; have := G.1.ha; dsimp only [edgeFin]; omega
  · have ⟨hBb, hCc⟩ := (mem_fixedBy_permDoubleSwap_iff G).mp hG; have hp := tn_perim_sum G
    have := G.1.hA; have := G.1.hB; have := G.1.hC; have := G.1.ha
    apply K4EdgeGraph.ext <;> dsimp [mkDoubleSwap, edgeFin] <;> omega
  · ext <;> simp [mkDoubleSwap, edgeFin]

private def mkSwap12 (n M : ℕ) (A B b : Fin M) : K4EdgeGraph :=
  ⟨A.1 + 1, B.1 + 1, B.1 + 1, max 1 (n - (A.1 + 1 + 2 * (B.1 + 1) + 2 * (b.1 + 1))),
    b.1 + 1, b.1 + 1, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), Nat.succ_pos _, Nat.succ_pos _⟩

private lemma fix_permSwap12_eq_card_fin (n : ℕ) :
    let M := (n - 3) / 3
    fix n permSwap12 = (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
      if _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n then
        CondT2_T6 (mkSwap12 n M t.1 t.2.1 t.2.2) else False).card := by
  refine card_fixedBy_fin3_aux (mkSwap12 n) (fun _ t h ↦ ?_) (fun _ t ↦ ?_)
    (fun ⟨G, _⟩ ↦ let h := edge_le_sub_three_div_three_of_mem_Tn G
      (edgeFin G.1.hA h.1, edgeFin G.1.hB h.2.1, edgeFin G.1.hb h.2.2.2.2.1))
    (fun ⟨G, hG⟩ ↦ ?_) (fun ⟨G, hG⟩ ↦ ?_) (fun t _ _ ↦ ?_)
  · dsimp [mkSwap12]; omega
  · rw [permSwap12_smul_eq_self_iff]; exact ⟨rfl, rfl⟩
  · have ⟨hBC, hbc⟩ := (mem_fixedBy_permSwap12_iff G).mp hG; have hp := tn_perim_sum G
    have := G.1.hA; have := G.1.hB; have := G.1.hb; have := G.1.ha; dsimp only [edgeFin]; omega
  · have ⟨hBC, hbc⟩ := (mem_fixedBy_permSwap12_iff G).mp hG; have hp := tn_perim_sum G
    have := G.1.hA; have := G.1.hB; have := G.1.hb; have := G.1.ha
    apply K4EdgeGraph.ext <;> dsimp [mkSwap12, edgeFin] <;> omega
  · ext <;> simp [mkSwap12, edgeFin]

private lemma fx_ds (n : ℕ) :
    let M := (n - 3) / 3
    fix n permDoubleSwap = (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
      if _ : t.1.1 + 1 + 2 * (t.2.1.1 + 1) + 2 * (t.2.2.1 + 1) < n then
        CondT2_T6 (mkDoubleSwap n M t.1 t.2.1 t.2.2) else False).card :=
  fix_permDoubleSwap_eq_card_fin n

private lemma sqrt3_lt : Real.sqrt 3 < 9 / 5 := by
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
private lemma lt_sqrt3 : 3 / 2 < Real.sqrt 3 := by
  rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 3), Real.sq_sqrt (by norm_num)]; norm_num
private lemma sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
private lemma lt_sqrt2 : 7 / 5 < Real.sqrt 2 := by
  rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num

private lemma fx_c3 {n k : ℕ} (hd : 3 ∣ n := by decide)
    (hlo : (k : ℝ) * (24 / 5) ≤ n := by norm_num)
    (hhi : (n : ℝ) ≤ (k + 1 : ℝ) * (9 / 2) := by norm_num) : fix n permCycle012 = k := by
  have hp : (0 : ℝ) < 3 + Real.sqrt 3 := by positivity
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have h1 := sqrt3_lt; have h2 := lt_sqrt3; rw [fix_permCycle012, ite_eq_right (not_not.mpr hd)]
  exact (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) hp.le)).mpr
    ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

private lemma fx_c4e {n k : ℕ} (h2 : 2 ∣ n := by decide) (h4 : 4 ∣ n := by decide)
    (hlo : (k : ℝ) * 10 ≤ n := by norm_num)
    (hhi : (n : ℝ) ≤ (k + 1 : ℝ) * (48 / 5) := by norm_num) : fix n permCycle0132 = k := by
  have hp : (0 : ℝ) < 4 + 4 * Real.sqrt 2 := by positivity
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have h1 := sqrt2_lt; have h2' := lt_sqrt2
  rw [fix_permCycle0132, ite_eq_right (not_not.mpr h2), ite_eq_left h4]
  exact (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) hp.le)).mpr
    ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

private lemma fx_c4o {n k : ℕ} (h2 : 2 ∣ n := by decide) (h4 : ¬ (4 ∣ n) := by decide)
    (hlo : (k : ℝ) * 10 ≤ (n : ℝ) + 2 + 2 * (7 / 5) := by norm_num)
    (hhi : (n : ℝ) + 2 + 2 * (3 / 2) ≤ (k + 1 : ℝ) * (48 / 5) := by norm_num) :
    fix n permCycle0132 = k := by
  have hp : (0 : ℝ) < 4 + 4 * Real.sqrt 2 := by positivity
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have h1 := sqrt2_lt; have h2' := lt_sqrt2
  rw [fix_permCycle0132, ite_eq_right (not_not.mpr h2), ite_eq_right h4]
  exact (Nat.floor_eq_iff (div_nonneg (by positivity) hp.le)).mpr
    ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

private lemma tn_of_fixes {n a b c d e k : ℕ} (h1 : fix n permId4 = a)
    (h2 : fix n permCycle012 = b) (h3 : fix n permDoubleSwap = c) (h4 : fix n permSwap12 = d)
    (h5 : fix n permCycle0132 = e) (hk : 24 * k = a + 8 * b + 3 * c + 6 * d + 6 * e) :
    tn n = k := by
  have h := twentyFour_mul_tn_eq_collapsed n; rw [h1, h2, h3, h4, h5] at h; omega

private lemma tn'_of_fixes {n a b c k : ℕ} (h1 : fix n permId4 = a)
    (h2 : fix n permCycle012 = b) (h3 : fix n permDoubleSwap = c)
    (hk : 12 * k = a + 8 * b + 3 * c) : tn' n = k := by
  have h := twelve_mul_tn'_eq_collapsed n; rw [h1, h2, h3] at h; omega

-- Table values for `n = 6 .. 12`
theorem fix_six_permId4 : fix 6 permId4 = 1 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_six_permCycle012 : fix 6 permCycle012 = 1 := fx_c3
theorem fix_six_permDoubleSwap : fix 6 permDoubleSwap = 1 := by rw [fx_ds]; decide
theorem fix_six_permSwap12 : fix 6 permSwap12 = 1 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_six_permCycle0132 : fix 6 permCycle0132 = 1 := fx_c4o
theorem tn_six : tn 6 = 1 := tn_of_fixes fix_six_permId4 fix_six_permCycle012
  fix_six_permDoubleSwap fix_six_permSwap12 fix_six_permCycle0132 (by decide)
theorem tn'_six : tn' 6 = 1 :=
  tn'_of_fixes fix_six_permId4 fix_six_permCycle012 fix_six_permDoubleSwap (by decide)

theorem fix_seven_permId4 : fix 7 permId4 = 0 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_seven_permCycle012 : fix 7 permCycle012 = 0 := by simp [fix_permCycle012]
theorem fix_seven_permDoubleSwap : fix 7 permDoubleSwap = 0 := by rw [fx_ds]; decide
theorem fix_seven_permSwap12 : fix 7 permSwap12 = 0 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_seven_permCycle0132 : fix 7 permCycle0132 = 0 := by simp [fix_permCycle0132]
theorem tn_seven : tn 7 = 0 := tn_of_fixes fix_seven_permId4 fix_seven_permCycle012
  fix_seven_permDoubleSwap fix_seven_permSwap12 fix_seven_permCycle0132 (by decide)
theorem tn'_seven : tn' 7 = 0 :=
  tn'_of_fixes fix_seven_permId4 fix_seven_permCycle012 fix_seven_permDoubleSwap (by decide)

theorem fix_eight_permId4 : fix 8 permId4 = 0 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_eight_permCycle012 : fix 8 permCycle012 = 0 := by simp [fix_permCycle012]
theorem fix_eight_permDoubleSwap : fix 8 permDoubleSwap = 0 := by rw [fx_ds]; decide
theorem fix_eight_permSwap12 : fix 8 permSwap12 = 0 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_eight_permCycle0132 : fix 8 permCycle0132 = 0 := fx_c4e
theorem tn_eight : tn 8 = 0 := tn_of_fixes fix_eight_permId4 fix_eight_permCycle012
  fix_eight_permDoubleSwap fix_eight_permSwap12 fix_eight_permCycle0132 (by decide)
theorem tn'_eight : tn' 8 = 0 :=
  tn'_of_fixes fix_eight_permId4 fix_eight_permCycle012 fix_eight_permDoubleSwap (by decide)

theorem fix_nine_permId4 : fix 9 permId4 = 4 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_nine_permCycle012 : fix 9 permCycle012 = 1 := fx_c3
theorem fix_nine_permDoubleSwap : fix 9 permDoubleSwap = 0 := by rw [fx_ds]; decide
theorem fix_nine_permSwap12 : fix 9 permSwap12 = 2 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_nine_permCycle0132 : fix 9 permCycle0132 = 0 := by simp [fix_permCycle0132]
theorem tn_nine : tn 9 = 1 := tn_of_fixes fix_nine_permId4 fix_nine_permCycle012
  fix_nine_permDoubleSwap fix_nine_permSwap12 fix_nine_permCycle0132 (by decide)
theorem tn'_nine : tn' 9 = 1 :=
  tn'_of_fixes fix_nine_permId4 fix_nine_permCycle012 fix_nine_permDoubleSwap (by decide)

theorem fix_ten_permId4 : fix 10 permId4 = 3 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_ten_permCycle012 : fix 10 permCycle012 = 0 := by simp [fix_permCycle012]
theorem fix_ten_permDoubleSwap : fix 10 permDoubleSwap = 3 := by rw [fx_ds]; decide
theorem fix_ten_permSwap12 : fix 10 permSwap12 = 1 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_ten_permCycle0132 : fix 10 permCycle0132 = 1 := fx_c4o
theorem tn_ten : tn 10 = 1 := tn_of_fixes fix_ten_permId4 fix_ten_permCycle012
  fix_ten_permDoubleSwap fix_ten_permSwap12 fix_ten_permCycle0132 (by decide)
theorem tn'_ten : tn' 10 = 1 :=
  tn'_of_fixes fix_ten_permId4 fix_ten_permCycle012 fix_ten_permDoubleSwap (by decide)

theorem fix_eleven_permId4 : fix 11 permId4 = 6 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_eleven_permCycle012 : fix 11 permCycle012 = 0 := by simp [fix_permCycle012]
theorem fix_eleven_permDoubleSwap : fix 11 permDoubleSwap = 2 := by rw [fx_ds]; decide
theorem fix_eleven_permSwap12 : fix 11 permSwap12 = 2 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_eleven_permCycle0132 : fix 11 permCycle0132 = 0 := by simp [fix_permCycle0132]
theorem tn_eleven : tn 11 = 1 := tn_of_fixes fix_eleven_permId4 fix_eleven_permCycle012
  fix_eleven_permDoubleSwap fix_eleven_permSwap12 fix_eleven_permCycle0132 (by decide)
theorem tn'_eleven : tn' 11 = 1 :=
  tn'_of_fixes fix_eleven_permId4 fix_eleven_permCycle012 fix_eleven_permDoubleSwap (by decide)

theorem fix_twelve_permId4 : fix 12 permId4 = 11 := by rw [fix_permId4_eq_sum_fin]; decide
theorem fix_twelve_permCycle012 : fix 12 permCycle012 = 2 := fx_c3
theorem fix_twelve_permDoubleSwap : fix 12 permDoubleSwap = 3 := by rw [fx_ds]; decide
theorem fix_twelve_permSwap12 : fix 12 permSwap12 = 5 := by rw [fix_permSwap12_eq_card_fin]; decide
theorem fix_twelve_permCycle0132 : fix 12 permCycle0132 = 1 := fx_c4e
theorem tn_twelve : tn 12 = 3 := tn_of_fixes fix_twelve_permId4 fix_twelve_permCycle012
  fix_twelve_permDoubleSwap fix_twelve_permSwap12 fix_twelve_permCycle0132 (by decide)
theorem tn'_twelve : tn' 12 = 3 :=
  tn'_of_fixes fix_twelve_permId4 fix_twelve_permCycle012 fix_twelve_permDoubleSwap (by decide)

/-- Chiral tetrahedral graph `(2, 2, 3, 2, 3, 3)` of perimeter `15`. -/
@[expose] def chiralGraph15 : K4EdgeGraph :=
  ⟨2, 2, 3, 2, 3, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem chiralGraph15_def : chiralGraph15 = ⟨2, 2, 3, 2, 3, 3,
    by decide, by decide, by decide, by decide, by decide, by decide⟩ := rfl
/-- `chiralGraph15` belongs to `Tn 15`. -/
theorem chiralGraph15_mem_Tn : CondT1 15 chiralGraph15 ∧ CondT2_T6 chiralGraph15 := by decide

/-- Every permutation fixing `chiralGraph15` is even (lies in `alternatingGroup (Fin 4)`). -/
theorem chiralGraph15_stabilizer_le_alternating :
    ∀ σ : Equiv.Perm (Fin 4), σ • chiralGraph15 = chiralGraph15 → σ ∈ alternatingGroup (Fin 4) :=
  fun σ hσ ↦ (mem_alternating_fin4_iff_classes σ).mpr ((by decide : ∀ τ : Equiv.Perm (Fin 4),
    τ • chiralGraph15 = chiralGraph15 →
    τ ∈ classId4 ∨ τ ∈ classCycle012 ∨ τ ∈ classDoubleSwap) σ hσ)

/-- The `S₄`-orbit of `chiralGraph15` in `Tn 15` splits into exactly two disjoint `A₄`-orbits,
generated by `chiralGraph15` and `(0 1) • chiralGraph15`. -/
theorem chiralGraph15_orbit_splits :
    let x : Tn 15 := ⟨chiralGraph15, chiralGraph15_mem_Tn⟩
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    (Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) (τ • x) ≠
      Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) x) ∧
    (∀ σ : Equiv.Perm (Fin 4),
      Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) (σ • x) =
        Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) x ∨
      Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) (σ • x) =
        Quotient.mk (MulAction.orbitRel (alternatingGroup (Fin 4)) (Tn 15)) (τ • x)) := by
  intro x τ
  have hτ : τ ∉ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]; decide
  refine ⟨fun heq ↦ ?_, fun σ ↦ ?_⟩
  · rcases MulAction.orbitRel_apply.mp (Quotient.exact heq) with ⟨γ, hγ⟩
    have hγ' : (γ : Equiv.Perm (Fin 4)) • x = τ • x := hγ
    have hfix : (τ⁻¹ * (γ : Equiv.Perm (Fin 4))) • chiralGraph15 = chiralGraph15 :=
      congrArg Subtype.val (by rw [mul_smul, hγ', inv_smul_smul] :
        (τ⁻¹ * (γ : Equiv.Perm (Fin 4))) • x = x)
    have hinv := (Subgroup.mul_mem_cancel_right (alternatingGroup (Fin 4)) γ.2).mp
      (chiralGraph15_stabilizer_le_alternating _ hfix)
    exact hτ (inv_inv τ ▸ (alternatingGroup (Fin 4)).inv_mem hinv)
  · by_cases hσ : σ ∈ alternatingGroup (Fin 4)
    · left; exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨σ, hσ⟩, rfl⟩)
    · right
      have hsign : Equiv.Perm.sign (σ * τ⁻¹) = 1 := by
        have hσ_sign : Equiv.Perm.sign σ = -1 :=
          (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left
            (fun h ↦ hσ (Equiv.Perm.mem_alternatingGroup.mpr h))
        rw [map_mul, map_inv, hσ_sign, Equiv.Perm.sign_swap (by decide)]; decide
      refine Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨⟨σ * τ⁻¹, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, ?_⟩)
      change (σ * τ⁻¹) • (τ • x) = σ • x; rw [← mul_smul, inv_mul_cancel_right]

private lemma natCard_lt_of_surj_not_inj {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hs : Function.Surjective f) (hn : ¬ Function.Injective f) :
    Nat.card B < Nat.card A := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  have ⟨a₁, a₂, hfa, hne⟩ : ∃ a₁ a₂ : A, f a₁ = f a₂ ∧ a₁ ≠ a₂ := by
    by_contra h; push Not at h; exact hn fun _ _ hf ↦ h _ _ hf
  have hle := natCard_le_of_surj (fun a : { a : A // a ≠ a₁ } ↦ f a.1) fun b ↦ by
    obtain ⟨a, rfl⟩ := hs b; exact if ha : a = a₁ then ⟨⟨a₂, hne.symm⟩, by simp [ha, hfa]⟩
      else ⟨⟨a, ha⟩, rfl⟩
  have hca : Nat.card { a : A // a ≠ a₁ } + 1 = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun a ↦ a = a₁), Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr ⟨a₁⟩; omega
  omega

/-- Strict chirality witness at perimeter `15`: `tn 15 < tn' 15`. -/
theorem tn_fifteen_lt_tn'_fifteen : tn 15 < tn' 15 := by
  let x : Tn 15 := ⟨chiralGraph15, chiralGraph15_mem_Tn⟩
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  exact natCard_lt_of_surj_not_inj (subgroupOrbitProj (alternatingGroup (Fin 4)) (X := Tn 15))
    (subgroupOrbitProj_surjective _) fun hinj ↦ chiralGraph15_orbit_splits.1 (hinj <| by
      change Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tn 15)) (τ • x) =
        Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Tn 15)) x
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨τ, rfl⟩))

end Papers.arxiv_2112_00899
