module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan G. Murray, "More Counterexamples to
   the Unit Conjecture for Group Rings", arXiv:2106.02147v1, https://arxiv.org/abs/2106.02147.
   Original paper copyright (c) 2021 Alan G. Murray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2106_02147.LaurentRing

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples in Characteristic 2

This module formalizes Gardam's counterexample in $\mathbb{F}_2[P]$, the family of 18 distinct
non-trivial units in $\mathbb{F}_2[P]$ formed by pairing three choices of $(p, s)$ with six
choices of $(q, r)$, and the resulting disproof of Kaplansky's unit conjecture over $\mathbb{F}_2$
and globally (`arXiv:2106.02147v1`, Section 1). All results are proved under standard Lean axioms
using Gardam's two-equation reduction and symmetry lemmas from `LaurentRing`.

## Main declarations

- `Papers.arxiv_2106_02147.gardamP`, `Papers.arxiv_2106_02147.gardamQ`,
  `Papers.arxiv_2106_02147.gardamR`, `Papers.arxiv_2106_02147.gardamS`,
  `Papers.arxiv_2106_02147.gardamUnit`: Gardam's Laurent polynomials and non-trivial unit in
  $\mathbb{F}_2[P]$.
- `Papers.arxiv_2106_02147.f2PSChoice`, `Papers.arxiv_2106_02147.f2QRChoice`,
  `Papers.arxiv_2106_02147.f2FamilyUnit`: the 3 choices for $(p, s)$, the 6 repaired choices for
  $(q, r)$, and the resulting 18-element family in $\mathbb{F}_2[P]$.
- `Papers.arxiv_2106_02147.isUnit_f2FamilyUnit`,
  `Papers.arxiv_2106_02147.not_isTrivialUnit_f2FamilyUnit`,
  `Papers.arxiv_2106_02147.f2FamilyUnit_injective`: all 18 elements are pairwise distinct
  non-trivial units in $\mathbb{F}_2[P]$.
- `Papers.arxiv_2106_02147.gardam_counterexample`,
  `Papers.arxiv_2106_02147.not_unitConjecture_zmod_two`,
  `Papers.arxiv_2106_02147.not_globalUnitConjecture`: Gardam's counterexample and disproof of
  Kaplansky's unit conjecture.
- `Papers.arxiv_2106_02147.not_isUnit_f2PrintedPair_q_zrz`,
  `Papers.arxiv_2106_02147.not_isUnit_f2PrintedPair_qx_zryz`: non-unit counterexamples for the
  two printed $(q, r)$ pairs on line 104 of `main.tex`.

## Source correspondence

- `main.tex`, Section 1, Theorem 1 (lines 79–92): Gardam's
  counterexample in $\mathbb{F}_2[P]$.
- `main.tex`, Section 1 (lines 94–106): 18 solutions in
  $\mathbb{F}_2[P]$ formed by 3 choices for $(p, s)$ and 6 choices for $(q, r)$.

## Formalization Notes

In `main.tex`, Section 1 (line 104), the second and fourth $(q, r)$
pairs are printed as $(q, z r_z)$ and $(q_x, z r_{yz})$, omitting the $z$-inversion subscript on
$q$. Under the notation of lines 40–42 and 85–88, pairing any of the three $(p, s)$ choices with
$(q, z r_z)$ or $(q_x, z r_{yz})$ yields a non-unit in $\mathbb{F}_2[P]$ (proved below in
`not_isUnit_f2PrintedPair_q_zrz` and `not_isUnit_f2PrintedPair_qx_zryz`). Replacing these two
pairs by $(q_z, z r_z)$ and $(q_{xz}, z r_{yz})$ restores all 18 distinct degree-$\le 1$
non-trivial units (`f2QRChoice`, `isUnit_f2FamilyUnit`, `not_isTrivialUnit_f2FamilyUnit`,
`f2FamilyUnit_injective`).
-/

public section

namespace Papers.arxiv_2106_02147

/-! ### Gardam's polynomials and the 18-solution family in `F₂[P]` -/

/-- Gardam's polynomial `p = (1 + x)(1 + y)(1 + z⁻¹)` over `ZMod 2`. -/
noncomputable def gardamP : LaurentPoly3 (ZMod 2) :=
  (1 + lx) * (1 + ly) * (1 + lzInv)

/-- Unfolding equation for `gardamP`. -/
theorem gardamP_def : gardamP = (1 + lx) * (1 + ly) * (1 + lzInv) := by
  rfl

/-- Gardam's polynomial `q = x⁻¹ y⁻¹ + x + y⁻¹ z + z` over `ZMod 2`. -/
noncomputable def gardamQ : LaurentPoly3 (ZMod 2) :=
  lxInv * lyInv + lx + lyInv * lz + lz

/-- Unfolding equation for `gardamQ`. -/
theorem gardamQ_def : gardamQ = lxInv * lyInv + lx + lyInv * lz + lz := by
  rfl

/-- Gardam's polynomial `r = 1 + x + y⁻¹ z + x y z` over `ZMod 2`. -/
noncomputable def gardamR : LaurentPoly3 (ZMod 2) :=
  1 + lx + lyInv * lz + lx * ly * lz

/-- Unfolding equation for `gardamR`. -/
theorem gardamR_def : gardamR = 1 + lx + lyInv * lz + lx * ly * lz := by
  rfl

/-- Gardam's polynomial `s = 1 + (x + x⁻¹ + y + y⁻¹) z⁻¹` over `ZMod 2`. -/
noncomputable def gardamS : LaurentPoly3 (ZMod 2) :=
  1 + (lx + lxInv + ly + lyInv) * lzInv

/-- Unfolding equation for `gardamS`. -/
theorem gardamS_def : gardamS = 1 + (lx + lxInv + ly + lyInv) * lzInv := by
  rfl

/-- Gardam's non-trivial unit `p + qa + rb + sab` in `F₂[P]`. -/
noncomputable def gardamUnit : MonoidAlgebra (ZMod 2) P :=
  quadElem gardamP gardamQ gardamR gardamS

/-- Unfolding equation for `gardamUnit`. -/
theorem gardamUnit_def : gardamUnit = quadElem gardamP gardamQ gardamR gardamS := by
  rfl

/-- The three `(p, s)` pairs in `F₂[P]` producing identical left-hand sides in Gardam's
equations. -/
noncomputable def f2PSChoice : Fin 3 → LaurentPoly3 (ZMod 2) × LaurentPoly3 (ZMod 2)
  | ⟨0, _⟩ => (gardamP, gardamS)
  | ⟨1, _⟩ => (invZ (ZMod 2) gardamP, lz * gardamS)
  | ⟨2, _⟩ => (invZ (ZMod 2) gardamP, lzInv * invZ (ZMod 2) gardamS)

@[simp] theorem f2PSChoice_zero : f2PSChoice 0 = (gardamP, gardamS) := by rfl
@[simp] theorem f2PSChoice_one : f2PSChoice 1 = (invZ (ZMod 2) gardamP, lz * gardamS) := by rfl
@[simp] theorem f2PSChoice_two :
    f2PSChoice 2 = (invZ (ZMod 2) gardamP, lzInv * invZ (ZMod 2) gardamS) := by rfl

/-- The six `(q, r)` pairs in `F₂[P]` of degree at most `1` in `{x^{±1}, y^{±1}, z^{±1}}`
matching Gardam's right-hand sides: `(q, r)`, `(q_z, z r_z)`, `(q_x, r_y)`, `(q_{xz}, z r_{yz})`,
`(z⁻¹ q, z⁻¹ r)`, and `(z⁻¹ q_x, z⁻¹ r_y)`. -/
noncomputable def f2QRChoice : Fin 6 → LaurentPoly3 (ZMod 2) × LaurentPoly3 (ZMod 2)
  | ⟨0, _⟩ => (gardamQ, gardamR)
  | ⟨1, _⟩ => (invZ (ZMod 2) gardamQ, lz * invZ (ZMod 2) gardamR)
  | ⟨2, _⟩ => (invX (ZMod 2) gardamQ, invY (ZMod 2) gardamR)
  | ⟨3, _⟩ => (invXZ (ZMod 2) gardamQ, lz * invYZ (ZMod 2) gardamR)
  | ⟨4, _⟩ => (lzInv * gardamQ, lzInv * gardamR)
  | ⟨5, _⟩ => (lzInv * invX (ZMod 2) gardamQ, lzInv * invY (ZMod 2) gardamR)

@[simp] theorem f2QRChoice_zero : f2QRChoice 0 = (gardamQ, gardamR) := by rfl
@[simp] theorem f2QRChoice_one :
    f2QRChoice 1 = (invZ (ZMod 2) gardamQ, lz * invZ (ZMod 2) gardamR) := by rfl
@[simp] theorem f2QRChoice_two :
    f2QRChoice 2 = (invX (ZMod 2) gardamQ, invY (ZMod 2) gardamR) := by rfl
@[simp] theorem f2QRChoice_three :
    f2QRChoice 3 = (invXZ (ZMod 2) gardamQ, lz * invYZ (ZMod 2) gardamR) := by rfl
@[simp] theorem f2QRChoice_four :
    f2QRChoice 4 = (lzInv * gardamQ, lzInv * gardamR) := by rfl
@[simp] theorem f2QRChoice_five :
    f2QRChoice 5 = (lzInv * invX (ZMod 2) gardamQ, lzInv * invY (ZMod 2) gardamR) := by rfl

/-- The 18-element family of non-trivial units in `F₂[P]`. -/
noncomputable def f2FamilyUnit (i : Fin 3) (j : Fin 6) : MonoidAlgebra (ZMod 2) P :=
  quadElem (f2PSChoice i).1 (f2QRChoice j).1 (f2QRChoice j).2 (f2PSChoice i).2

/-- Unfolding equation for `f2FamilyUnit`. -/
theorem f2FamilyUnit_def (i : Fin 3) (j : Fin 6) :
    f2FamilyUnit i j =
      quadElem (f2PSChoice i).1 (f2QRChoice j).1 (f2QRChoice j).2 (f2PSChoice i).2 := by
  rfl

/-- The `(0, 0)` member of the 18-element family is Gardam's unit. -/
@[simp] theorem f2FamilyUnit_zero_zero : f2FamilyUnit 0 0 = gardamUnit := by
  rfl

/-! ### Variable-inversion symmetries and cleared-denominator identities -/

private lemma two_eq_zero_laurentPoly3 : (2 : LaurentPoly3 (ZMod 2)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← map_ofNat (algebraMap (ZMod 2) (LaurentPoly3 (ZMod 2))) 2, h2, map_zero]

private lemma invY_invZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invY R (invZ R f) = invYZ R f := by
  rw [← invYZ_invZ (invZ R f), invZ_invZ]

private lemma invZ_invYZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invZ R (invYZ R f) = invY R f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invZ R (invYZ R (monom3 i j k r)) = invY R (monom3 i j k r)
    simp

private lemma invX_gardamP : invX (ZMod 2) gardamP = lxInv * gardamP := by
  calc invX (ZMod 2) gardamP
      = (1 + lxInv) * (1 + ly) * (1 + lzInv) := by simp [gardamP_def]
    _ = (lxInv + lxInv * lx) * (1 + ly) * (1 + lzInv) := by rw [lxInv_mul_lx]; ring
    _ = lxInv * gardamP := by rw [gardamP_def]; ring

private lemma invY_gardamP : invY (ZMod 2) gardamP = lyInv * gardamP := by
  calc invY (ZMod 2) gardamP
      = (1 + lx) * (1 + lyInv) * (1 + lzInv) := by simp [gardamP_def]
    _ = (1 + lx) * (lyInv + lyInv * ly) * (1 + lzInv) := by rw [lyInv_mul_ly]; ring
    _ = lyInv * gardamP := by rw [gardamP_def]; ring

private lemma invZ_gardamP : invZ (ZMod 2) gardamP = lz * gardamP := by
  calc invZ (ZMod 2) gardamP
      = (1 + lx) * (1 + ly) * (1 + lz) := by simp [gardamP_def]
    _ = (1 + lx) * (1 + ly) * (lz * lzInv + lz) := by rw [lz_mul_lzInv]
    _ = lz * gardamP := by rw [gardamP_def]; ring

private lemma invYZ_gardamP : invYZ (ZMod 2) gardamP = lyInv * lz * gardamP := by
  calc invYZ (ZMod 2) gardamP
      = invY (ZMod 2) (invZ (ZMod 2) gardamP) := (invY_invZ gardamP).symm
    _ = invY (ZMod 2) (lz * gardamP) := by rw [invZ_gardamP]
    _ = lz * (lyInv * gardamP) := by rw [map_mul, invY_lz, invY_gardamP]
    _ = lyInv * lz * gardamP := by ring

private lemma invXY_gardamP : invXY (ZMod 2) gardamP = lxInv * lyInv * gardamP := by
  calc invXY (ZMod 2) gardamP
      = (1 + lxInv) * (1 + lyInv) * (1 + lzInv) := by simp [gardamP_def]
    _ = (lxInv + lxInv * lx) * (lyInv + lyInv * ly) * (1 + lzInv) := by
          rw [lxInv_mul_lx, lyInv_mul_ly]; ring
    _ = lxInv * lyInv * gardamP := by rw [gardamP_def]; ring

private lemma invX_gardamS : invX (ZMod 2) gardamS = gardamS := by
  simp only [gardamS_def, map_add, map_mul, map_one,
    invX_lx, invX_lxInv, invX_ly, invX_lyInv, invX_lzInv]
  ring

private lemma invY_gardamS : invY (ZMod 2) gardamS = gardamS := by
  simp only [gardamS_def, map_add, map_mul, map_one,
    invY_lx, invY_lxInv, invY_ly, invY_lyInv, invY_lzInv]
  ring

private lemma invXY_gardamS : invXY (ZMod 2) gardamS = gardamS := by
  simp only [gardamS_def, map_add, map_mul, map_one,
    invXY_lx, invXY_lxInv, invXY_ly, invXY_lyInv, invXY_lzInv]
  ring

private lemma invZ_gardamS_eq_invYZ : invZ (ZMod 2) gardamS = invYZ (ZMod 2) gardamS := by
  rw [← invYZ_invY gardamS, invY_gardamS]

private lemma invXY_gardamQ : invXY (ZMod 2) gardamQ = ly * gardamQ := by
  calc invXY (ZMod 2) gardamQ
      = lx * ly + lxInv + ly * lz + lz := by
          simp only [gardamQ_def, map_add, map_mul, invXY_lx, invXY_lxInv, invXY_lyInv, invXY_lz]
    _ = lx * ly + lxInv * (ly * lyInv) + ly * lz + (ly * lyInv) * lz := by
          rw [ly_mul_lyInv]; ring
    _ = ly * gardamQ := by rw [gardamQ_def]; ring

private lemma invXY_gardamR : invXY (ZMod 2) gardamR = lxInv * gardamR := by
  calc invXY (ZMod 2) gardamR
      = 1 + lxInv + ly * lz + lxInv * lyInv * lz := by
          simp only [gardamR_def, map_add, map_mul, map_one,
            invXY_lx, invXY_ly, invXY_lyInv, invXY_lz]
    _ = lxInv * lx + lxInv + (lxInv * lx) * ly * lz + lxInv * lyInv * lz := by
          rw [lxInv_mul_lx]; ring
    _ = lxInv * gardamR := by rw [gardamR_def]; ring

private lemma lz_mul_gardamP :
    (lz : LaurentPoly3 (ZMod 2)) * gardamP = (1 + lx) * (1 + ly) * (lz + 1) := by
  calc (lz : LaurentPoly3 (ZMod 2)) * gardamP
      = (1 + lx) * (1 + ly) * (lz + lz * lzInv) := by rw [gardamP_def]; ring
    _ = (1 + lx) * (1 + ly) * (lz + 1) := by rw [lz_mul_lzInv]

private lemma ly_mul_invYZ_gardamP :
    (ly : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamP = (1 + lx) * (ly + 1) * (1 + lz) := by
  calc (ly : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamP
      = (1 + lx) * (ly + ly * lyInv) * (1 + lz) := by
          simp only [gardamP_def, map_add, map_mul, map_one, invYZ_lx, invYZ_ly, invYZ_lzInv]
          ring
    _ = (1 + lx) * (ly + 1) * (1 + lz) := by rw [ly_mul_lyInv]

private lemma lx_ly_lz_mul_gardamS :
    (lx * ly * lz : LaurentPoly3 (ZMod 2)) * gardamS =
      lx * ly * lz + lx ^ 2 * ly + ly + lx + lx * ly ^ 2 := by
  calc (lx * ly * lz : LaurentPoly3 (ZMod 2)) * gardamS
      = lx * ly * lz + (lx ^ 2 * ly + (lx * lxInv) * ly + lx * ly ^ 2 +
          lx * (ly * lyInv)) * (lz * lzInv) := by rw [gardamS_def]; ring
    _ = lx * ly * lz + lx ^ 2 * ly + ly + lx + lx * ly ^ 2 := by
          rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring

private lemma lx_ly_mul_invYZ_gardamS :
    (lx * ly : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamS =
      lx * ly + (lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * lz := by
  calc (lx * ly : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamS
      = lx * ly + (lx ^ 2 * ly + (lx * lxInv) * ly + lx * ly ^ 2 +
          lx * (ly * lyInv)) * lz := by
          simp only [gardamS_def, map_add, map_mul, map_one,
            invYZ_lx, invYZ_lxInv, invYZ_ly, invYZ_lyInv, invYZ_lzInv]
          ring
    _ = lx * ly + (lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * lz := by
          rw [lx_mul_lxInv, ly_mul_lyInv]; ring

private lemma lx_ly_mul_gardamQ :
    (lx * ly : LaurentPoly3 (ZMod 2)) * gardamQ =
      1 + lx ^ 2 * ly + lx * lz + lx * ly * lz := by
  calc (lx * ly : LaurentPoly3 (ZMod 2)) * gardamQ
      = (lx * lxInv) * (ly * lyInv) + lx ^ 2 * ly + lx * (ly * lyInv) * lz +
          lx * ly * lz := by rw [gardamQ_def]; ring
    _ = 1 + lx ^ 2 * ly + lx * lz + lx * ly * lz := by rw [lx_mul_lxInv, ly_mul_lyInv]; ring

private lemma lx_lz_mul_invYZ_gardamQ :
    (lx * lz : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamQ =
      ly * lz + lx ^ 2 * lz + lx * ly + lx := by
  calc (lx * lz : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamQ
      = (lx * lxInv) * ly * lz + lx ^ 2 * lz + lx * ly * (lz * lzInv) +
          lx * (lz * lzInv) := by
          simp only [gardamQ_def, map_add, map_mul,
            invYZ_lx, invYZ_lxInv, invYZ_lyInv, invYZ_lz]
          ring
    _ = ly * lz + lx ^ 2 * lz + lx * ly + lx := by rw [lx_mul_lxInv, lz_mul_lzInv]; ring

private lemma ly_mul_gardamR :
    (ly : LaurentPoly3 (ZMod 2)) * gardamR = ly + lx * ly + lz + lx * ly ^ 2 * lz := by
  calc (ly : LaurentPoly3 (ZMod 2)) * gardamR
      = ly + lx * ly + (ly * lyInv) * lz + lx * ly ^ 2 * lz := by rw [gardamR_def]; ring
    _ = ly + lx * ly + lz + lx * ly ^ 2 * lz := by rw [ly_mul_lyInv]; ring

private lemma ly_lz_mul_invYZ_gardamR :
    (ly * lz : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamR =
      ly * lz + lx * ly * lz + ly ^ 2 + lx := by
  calc (ly * lz : LaurentPoly3 (ZMod 2)) * invYZ (ZMod 2) gardamR
      = ly * lz + lx * ly * lz + ly ^ 2 * (lz * lzInv) +
          lx * (ly * lyInv) * (lz * lzInv) := by
          simp only [gardamR_def, map_add, map_mul, map_one,
            invYZ_lx, invYZ_ly, invYZ_lyInv, invYZ_lz]
          ring
    _ = ly * lz + lx * ly * lz + ly ^ 2 + lx := by rw [ly_mul_lyInv, lz_mul_lzInv]; ring

/-! ### Verification of Gardam's equations across the 18-element family -/

private noncomputable def f2LHS1 : LaurentPoly3 (ZMod 2) :=
  gardamP * invYZ (ZMod 2) gardamP + lx * gardamS * invYZ (ZMod 2) gardamS

private noncomputable def f2LHS2 : LaurentPoly3 (ZMod 2) :=
  gardamP * invYZ (ZMod 2) gardamS + ly * lz * invYZ (ZMod 2) gardamP * gardamS

private lemma invZ_f2LHS1 : invZ (ZMod 2) f2LHS1 = f2LHS1 := by
  simp only [f2LHS1, map_add, map_mul, invZ_lx, invZ_invYZ]
  rw [invZ_gardamP, invY_gardamP, invYZ_gardamP, invZ_gardamS_eq_invYZ, invY_gardamS]
  ring

private lemma lz_mul_invZ_f2LHS2 : lz * invZ (ZMod 2) f2LHS2 = f2LHS2 := by
  simp only [f2LHS2, map_add, map_mul, invZ_ly, invZ_lz, invZ_invYZ]
  rw [invZ_gardamP, invY_gardamP, invYZ_gardamP, invZ_gardamS_eq_invYZ, invY_gardamS]
  calc lz * (lz * gardamP * gardamS + ly * lzInv * (lyInv * gardamP) * invYZ (ZMod 2) gardamS)
      = (ly * lyInv) * (lz * lzInv) * (gardamP * invYZ (ZMod 2) gardamS) +
          lz ^ 2 * gardamP * gardamS := by ring
    _ = gardamP * invYZ (ZMod 2) gardamS + (ly * lyInv) * (lz ^ 2 * gardamP * gardamS) := by
          rw [ly_mul_lyInv, lz_mul_lzInv]; ring
    _ = gardamP * invYZ (ZMod 2) gardamS + ly * lz * (lyInv * lz * gardamP) * gardamS := by ring

private lemma f2PSChoice_spec (i : Fin 3) :
    let p := (f2PSChoice i).1
    let s := (f2PSChoice i).2
    invXY (ZMod 2) p = lxInv * lyInv * p ∧
    invXY (ZMod 2) s = s ∧
    p * invYZ (ZMod 2) p + lx * s * invYZ (ZMod 2) s = f2LHS1 ∧
    p * invYZ (ZMod 2) s + ly * lz * invYZ (ZMod 2) p * s = f2LHS2 := by
  fin_cases i
  · exact ⟨invXY_gardamP, invXY_gardamS, rfl, rfl⟩
  · simp only [Fin.mk_one, f2PSChoice_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invXY_comm_invZ, invXY_gardamP, map_mul, map_mul, invZ_lxInv, invZ_lyInv]
    · rw [map_mul, invXY_lz, invXY_gardamS]
    · rw [f2LHS1, invYZ_invZ, map_mul, invYZ_lz, invZ_gardamP, invY_gardamP, invYZ_gardamP]
      calc lz * gardamP * (lyInv * gardamP) +
              lx * (lz * gardamS) * (lzInv * invYZ (ZMod 2) gardamS)
          = gardamP * (lyInv * lz * gardamP) +
              (lz * lzInv) * (lx * gardamS * invYZ (ZMod 2) gardamS) := by ring
        _ = gardamP * (lyInv * lz * gardamP) + lx * gardamS * invYZ (ZMod 2) gardamS := by
              rw [lz_mul_lzInv, one_mul]
    · rw [f2LHS2, invYZ_invZ, map_mul, invYZ_lz, invZ_gardamP, invY_gardamP, invYZ_gardamP]
      calc lz * gardamP * (lzInv * invYZ (ZMod 2) gardamS) +
              ly * lz * (lyInv * gardamP) * (lz * gardamS)
          = (lz * lzInv) * (gardamP * invYZ (ZMod 2) gardamS) +
              ly * lz * (lyInv * lz * gardamP) * gardamS := by ring
        _ = gardamP * invYZ (ZMod 2) gardamS + ly * lz * (lyInv * lz * gardamP) * gardamS := by
              rw [lz_mul_lzInv, one_mul]
  · simp only [Fin.reduceFinMk, f2PSChoice_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invXY_comm_invZ, invXY_gardamP, map_mul, map_mul, invZ_lxInv, invZ_lyInv]
    · rw [map_mul, invXY_lzInv, invXY_comm_invZ, invXY_gardamS]
    · rw [f2LHS1, invYZ_invZ, map_mul, invYZ_lzInv, invYZ_invZ,
        invZ_gardamP, invY_gardamP, invYZ_gardamP, invZ_gardamS_eq_invYZ, invY_gardamS]
      calc lz * gardamP * (lyInv * gardamP) +
              lx * (lzInv * invYZ (ZMod 2) gardamS) * (lz * gardamS)
          = gardamP * (lyInv * lz * gardamP) +
              (lz * lzInv) * (lx * gardamS * invYZ (ZMod 2) gardamS) := by ring
        _ = gardamP * (lyInv * lz * gardamP) + lx * gardamS * invYZ (ZMod 2) gardamS := by
              rw [lz_mul_lzInv, one_mul]
    · rw [f2LHS2, invYZ_invZ, map_mul, invYZ_lzInv, invYZ_invZ,
        invZ_gardamP, invY_gardamP, invYZ_gardamP, invZ_gardamS_eq_invYZ, invY_gardamS]
      calc lz * gardamP * (lz * gardamS) +
              ly * lz * (lyInv * gardamP) * (lzInv * invYZ (ZMod 2) gardamS)
          = (ly * lyInv) * (lz * lzInv) * (gardamP * invYZ (ZMod 2) gardamS) +
              lz ^ 2 * gardamP * gardamS := by ring
        _ = gardamP * invYZ (ZMod 2) gardamS + (ly * lyInv) * (lz ^ 2 * gardamP * gardamS) := by
              rw [ly_mul_lyInv, lz_mul_lzInv]; ring
        _ = gardamP * invYZ (ZMod 2) gardamS + ly * lz * (lyInv * lz * gardamP) * gardamS := by
              ring

private lemma f2QRChoice_0_eq1 :
    gardamR * invYZ (ZMod 2) gardamR + lx * gardamQ * invYZ (ZMod 2) gardamQ + lx = f2LHS1 := by
  apply eq_of_mul_xyz_pow 2
  have h1 : (lx * ly * lz : LaurentPoly3 (ZMod 2)) ^ 2 * f2LHS1 =
      lx ^ 2 * ly * lz * (lz * gardamP) * (ly * invYZ (ZMod 2) gardamP) +
        lx * lz * ((lx * ly * lz) * gardamS) * ((lx * ly) * invYZ (ZMod 2) gardamS) := by
    simp only [f2LHS1]; ring
  have h2 : (lx * ly * lz : LaurentPoly3 (ZMod 2)) ^ 2 *
      (gardamR * invYZ (ZMod 2) gardamR + lx * gardamQ * invYZ (ZMod 2) gardamQ + lx) =
      lx ^ 2 * lz * (ly * gardamR) * ((ly * lz) * invYZ (ZMod 2) gardamR) +
        lx * ly * lz * ((lx * ly) * gardamQ) * ((lx * lz) * invYZ (ZMod 2) gardamQ) +
        lx ^ 3 * ly ^ 2 * lz ^ 2 := by
    ring
  rw [h1, h2, lz_mul_gardamP, ly_mul_invYZ_gardamP, lx_ly_lz_mul_gardamS,
    lx_ly_mul_invYZ_gardamS, ly_mul_gardamR, ly_lz_mul_invYZ_gardamR, lx_ly_mul_gardamQ,
    lx_lz_mul_invYZ_gardamQ]
  calc (lx ^ 2 * lz * (ly + lx * ly + lz + lx * ly ^ 2 * lz) *
        (ly * lz + lx * ly * lz + ly ^ 2 + lx) +
        lx * ly * lz * (1 + lx ^ 2 * ly + lx * lz + lx * ly * lz) *
          (ly * lz + lx ^ 2 * lz + lx * ly + lx) +
        lx ^ 3 * ly ^ 2 * lz ^ 2 : LaurentPoly3 (ZMod 2))
      = lx ^ 2 * ly * lz * ((1 + lx) * (1 + ly) * (lz + 1)) * ((1 + lx) * (ly + 1) * (1 + lz)) +
          lx * lz * (lx * ly * lz + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) *
            (lx * ly + (lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * lz) -
          2 * (lx ^ 2 * (1 + lx ^ 2) *
                (2 * ly * lz ^ 2 * (1 + ly ^ 2) + ly ^ 2 * lz * (1 + lz + lz ^ 2)) +
              lx ^ 3 * (ly * (1 + ly ^ 2) * (lz + lz ^ 2 + lz ^ 3) +
                2 * ly ^ 2 * lz * (1 + 2 * lz + lz ^ 2))) := by
        ring
    _ = _ := by rw [two_eq_zero_laurentPoly3]; ring

private lemma f2QRChoice_0_eq2 :
    gardamR * invYZ (ZMod 2) gardamQ + ly * lz * gardamQ * invYZ (ZMod 2) gardamR = f2LHS2 := by
  apply eq_of_mul_xyz_pow 2
  have h1 : (lx * ly * lz : LaurentPoly3 (ZMod 2)) ^ 2 * f2LHS2 =
      lx * ly * lz * (lz * gardamP) * ((lx * ly) * invYZ (ZMod 2) gardamS) +
        lx * ly * lz ^ 2 * (ly * invYZ (ZMod 2) gardamP) * ((lx * ly * lz) * gardamS) := by
    simp only [f2LHS2]; ring
  have h2 : (lx * ly * lz : LaurentPoly3 (ZMod 2)) ^ 2 *
      (gardamR * invYZ (ZMod 2) gardamQ + ly * lz * gardamQ * invYZ (ZMod 2) gardamR) =
      lx * ly * lz * (ly * gardamR) * ((lx * lz) * invYZ (ZMod 2) gardamQ) +
        lx * ly * lz ^ 2 * ((lx * ly) * gardamQ) * ((ly * lz) * invYZ (ZMod 2) gardamR) := by
    ring
  rw [h1, h2, lz_mul_gardamP, lx_ly_mul_invYZ_gardamS, ly_mul_invYZ_gardamP,
    lx_ly_lz_mul_gardamS, ly_mul_gardamR, lx_lz_mul_invYZ_gardamQ, lx_ly_mul_gardamQ,
    ly_lz_mul_invYZ_gardamR]
  calc (lx * ly * lz * (ly + lx * ly + lz + lx * ly ^ 2 * lz) *
        (ly * lz + lx ^ 2 * lz + lx * ly + lx) +
        lx * ly * lz ^ 2 * (1 + lx ^ 2 * ly + lx * lz + lx * ly * lz) *
          (ly * lz + lx * ly * lz + ly ^ 2 + lx) : LaurentPoly3 (ZMod 2))
      = lx * ly * lz * ((1 + lx) * (1 + ly) * (lz + 1)) *
          (lx * ly + (lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * lz) +
          lx * ly * lz ^ 2 * ((1 + lx) * (ly + 1) * (1 + lz)) *
            (lx * ly * lz + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) -
          2 * (lx * ly ^ 2 * lz ^ 2 * (1 + ly * lz) +
              lx ^ 2 * ly * lz ^ 2 * (lz + ly ^ 3) +
              lx ^ 3 * ly * lz ^ 2 * (1 + ly ^ 3 * lz) +
              2 * lx ^ 2 * ly ^ 2 * lz ^ 2 * (1 + lx) * (1 + ly) * (1 + lz) +
              lx ^ 4 * ly ^ 2 * lz ^ 2 * (lz + ly)) := by
        ring
    _ = _ := by rw [two_eq_zero_laurentPoly3]; ring

private lemma qr_invZ_gardam {R : Type*} [CommRing R] {q r t₁ t₂ : LaurentPoly3 R}
    (hqxy : invXY R q = ly * q) (hrxy : invXY R r = lxInv * r)
    (heq₁ : r * invYZ R r + lx * q * invYZ R q + lx = t₁)
    (heq₂ : r * invYZ R q + ly * lz * q * invYZ R r = t₂)
    (ht₁z : invZ R t₁ = t₁) (ht₂z : lz * invZ R t₂ = t₂) :
    invXY R (invZ R q) = ly * invZ R q ∧
    invXY R (lz * invZ R r) = lxInv * (lz * invZ R r) ∧
    (lz * invZ R r) * invYZ R (lz * invZ R r) +
      lx * invZ R q * invYZ R (invZ R q) + lx = t₁ ∧
    (lz * invZ R r) * invYZ R (invZ R q) +
      ly * lz * invZ R q * invYZ R (lz * invZ R r) = t₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [invXY_comm_invZ, hqxy, map_mul, invZ_ly]
  · rw [map_mul, invXY_lz, invXY_comm_invZ, hrxy, map_mul, invZ_lxInv]; ring
  · have hz1 := congrArg (invZ R) heq₁
    simp only [map_add, map_mul, invZ_lx, invZ_invYZ, ht₁z] at hz1
    simp only [map_mul, invYZ_lz, invYZ_invZ]
    calc (lz * invZ R r) * (lzInv * invY R r) + lx * invZ R q * invY R q + lx
        = (lz * lzInv) * (invZ R r * invY R r) + lx * invZ R q * invY R q + lx := by ring
      _ = t₁ := by rw [lz_mul_lzInv, one_mul, hz1]
  · have hz2 := congrArg (fun u : LaurentPoly3 R ↦ lz * invZ R u) heq₂
    simp only [map_add, map_mul, invZ_ly, invZ_lz, invZ_invYZ, ht₂z] at hz2
    simp only [map_mul, invYZ_lz, invYZ_invZ]
    calc (lz * invZ R r) * invY R q + ly * lz * invZ R q * (lzInv * invY R r)
        = lz * (invZ R r * invY R q + ly * lzInv * invZ R q * invY R r) := by ring
      _ = t₂ := hz2

private lemma f2QRChoice_spec (j : Fin 6) :
    let q := (f2QRChoice j).1
    let r := (f2QRChoice j).2
    invXY (ZMod 2) q = ly * q ∧
    invXY (ZMod 2) r = lxInv * r ∧
    r * invYZ (ZMod 2) r + lx * q * invYZ (ZMod 2) q + lx = f2LHS1 ∧
    r * invYZ (ZMod 2) q + ly * lz * q * invYZ (ZMod 2) r = f2LHS2 := by
  have h1 := qr_invZ_gardam invXY_gardamQ invXY_gardamR f2QRChoice_0_eq1 f2QRChoice_0_eq2
    invZ_f2LHS1 lz_mul_invZ_f2LHS2
  have h2 := qr_swap_xy_gardam invX_gardamP invX_gardamS invXY_gardamQ invXY_gardamR
    rfl rfl f2QRChoice_0_eq1 f2QRChoice_0_eq2
  have h3 := qr_swap_xy_gardam invX_gardamP invX_gardamS h1.1 h1.2.1 rfl rfl
    h1.2.2.1 h1.2.2.2
  have h3q : invX (ZMod 2) (invZ (ZMod 2) gardamQ) = invXZ (ZMod 2) gardamQ :=
    invX_invZ gardamQ
  have h3r : invY (ZMod 2) (lz * invZ (ZMod 2) gardamR) = lz * invYZ (ZMod 2) gardamR := by
    rw [map_mul, invY_lz, invY_invZ]
  fin_cases j
  · exact ⟨invXY_gardamQ, invXY_gardamR, f2QRChoice_0_eq1, f2QRChoice_0_eq2⟩
  · exact h1
  · exact h2
  · simp only [Fin.reduceFinMk, f2QRChoice_three]
    rw [← h3q, ← h3r]
    exact h3
  · exact qr_mul_lzInv_gardam invXY_gardamQ invXY_gardamR f2QRChoice_0_eq1 f2QRChoice_0_eq2
  · exact qr_mul_lzInv_gardam h2.1 h2.2.1 h2.2.2.1 h2.2.2.2

/-- Every element of the 18-solution family in `F₂[P]` is a unit. -/
theorem isUnit_f2FamilyUnit (i : Fin 3) (j : Fin 6) : IsUnit (f2FamilyUnit i j) := by
  obtain ⟨hpxy, hsxy, hpseq₁, hpseq₂⟩ := f2PSChoice_spec i
  obtain ⟨hqxy, hrxy, hqreq₁, hqreq₂⟩ := f2QRChoice_spec j
  rw [f2FamilyUnit_def]
  exact isUnit_quadElem_of_gardam_eqs hpxy hqxy hrxy hsxy
    (hpseq₁.trans hqreq₁.symm) (hpseq₂.trans hqreq₂.symm)

/-! ### Non-triviality, pairwise distinctness, and disproof of the unit conjecture -/

private lemma ne_zero_of_coeff {R : Type*} [Semiring R] {f : LaurentPoly3 R} (i j k : ℤ)
    (h : f.coeff (Multiplicative.ofAdd (i, j, k)) ≠ 0) : f ≠ 0 := by
  intro hf
  rw [hf] at h
  simp at h

private lemma gardamP_ne_zero : (gardamP : LaurentPoly3 (ZMod 2)) ≠ 0 := by
  refine ne_zero_of_coeff 0 0 0 ?_
  have hexp : gardamP =
      monom3 0 0 0 1 + monom3 0 0 (-1) 1 + monom3 0 1 0 1 + monom3 0 1 (-1) 1 +
      monom3 1 0 0 1 + monom3 1 0 (-1) 1 + monom3 1 1 0 1 + monom3 1 1 (-1) 1 := by
    simp only [gardamP_def, lx_def, ly_def, lzInv_def, one_eq_monom3, add_mul, mul_add,
      monom3_mul, mul_one, add_zero, zero_add]
    ring
  rw [hexp]
  simp [coeff_monom3]

private lemma invZ_gardamP_ne_zero : invZ (ZMod 2) gardamP ≠ 0 := by
  intro h
  have h2 := congrArg (invZ (ZMod 2)) h
  rw [invZ_invZ, map_zero] at h2
  exact gardamP_ne_zero h2

private lemma gardamS_expand : (gardamS : LaurentPoly3 (ZMod 2)) =
    monom3 0 0 0 1 + monom3 1 0 (-1) 1 + monom3 (-1) 0 (-1) 1 +
    monom3 0 1 (-1) 1 + monom3 0 (-1) (-1) 1 := by
  simp only [gardamS_def, lx_def, ly_def, lxInv_def, lyInv_def, lzInv_def, one_eq_monom3,
    add_mul, monom3_mul, mul_one, add_zero, zero_add]
  ring

private lemma lz_mul_gardamS_expand : (lz * gardamS : LaurentPoly3 (ZMod 2)) =
    monom3 0 0 1 1 + monom3 1 0 0 1 + monom3 (-1) 0 0 1 +
    monom3 0 1 0 1 + monom3 0 (-1) 0 1 := by
  rw [gardamS_expand, lz_def]
  simp only [mul_add, monom3_mul, mul_one, add_zero, zero_add]
  ring

private lemma lzInv_invZ_gardamS_expand :
    (lzInv * invZ (ZMod 2) gardamS : LaurentPoly3 (ZMod 2)) =
      monom3 0 0 (-1) 1 + monom3 1 0 0 1 + monom3 (-1) 0 0 1 +
      monom3 0 1 0 1 + monom3 0 (-1) 0 1 := by
  rw [gardamS_expand, lzInv_def]
  simp only [map_add, invZ_monom3, mul_add, monom3_mul, mul_one, add_zero, zero_add]
  ring

private lemma gardamS_ne_zero : (gardamS : LaurentPoly3 (ZMod 2)) ≠ 0 := by
  refine ne_zero_of_coeff 0 0 0 ?_
  rw [gardamS_expand]
  simp [coeff_monom3]

private lemma lz_mul_gardamS_ne_zero : (lz * gardamS : LaurentPoly3 (ZMod 2)) ≠ 0 := by
  refine ne_zero_of_coeff 0 0 1 ?_
  rw [lz_mul_gardamS_expand]
  simp [coeff_monom3]

private lemma lzInv_invZ_gardamS_ne_zero :
    (lzInv * invZ (ZMod 2) gardamS : LaurentPoly3 (ZMod 2)) ≠ 0 := by
  refine ne_zero_of_coeff 0 0 (-1) ?_
  rw [lzInv_invZ_gardamS_expand]
  simp [coeff_monom3]

/-- Every element of the 18-solution family in `F₂[P]` is a non-trivial unit. -/
theorem not_isTrivialUnit_f2FamilyUnit (i : Fin 3) (j : Fin 6) :
    ¬ IsTrivialUnit (f2FamilyUnit i j) := by
  rw [f2FamilyUnit_def]
  refine not_isTrivialUnit_quadElem ?_ ?_
  · fin_cases i
    · exact gardamP_ne_zero
    · exact invZ_gardamP_ne_zero
    · exact invZ_gardamP_ne_zero
  · fin_cases i
    · exact gardamS_ne_zero
    · exact lz_mul_gardamS_ne_zero
    · exact lzInv_invZ_gardamS_ne_zero

private lemma gardamQ_expand : (gardamQ : LaurentPoly3 (ZMod 2)) =
    monom3 (-1) (-1) 0 1 + monom3 1 0 0 1 + monom3 0 (-1) 1 1 + monom3 0 0 1 1 := by
  simp only [gardamQ_def, lx_def, lxInv_def, lyInv_def, lz_def, monom3_mul, mul_one,
    add_zero, zero_add]

private lemma f2PSChoice_injective : Function.Injective f2PSChoice := by
  have s_class (i : Fin 3) :
      ((f2PSChoice i).2).coeff (Multiplicative.ofAdd (0, 0, 0)) =
        (if i = 0 then 1 else 0) ∧
      ((f2PSChoice i).2).coeff (Multiplicative.ofAdd (0, 0, 1)) =
        (if i = 1 then 1 else 0) := by
    fin_cases i
    · simp [gardamS_expand, coeff_monom3]
    · simp [lz_mul_gardamS_expand, coeff_monom3]
    · simp [lzInv_invZ_gardamS_expand, coeff_monom3]
  intro i₁ i₂ h
  have hs : (f2PSChoice i₁).2 = (f2PSChoice i₂).2 := congrArg Prod.snd h
  have hc1 := (s_class i₁).1.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (0, 0, 0))) hs).trans (s_class i₂).1)
  have hc2 := (s_class i₁).2.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (0, 0, 1))) hs).trans (s_class i₂).2)
  fin_cases i₁ <;> fin_cases i₂ <;> simp at hc1 hc2 ⊢

private lemma f2QRChoice_injective : Function.Injective f2QRChoice := by
  have hqz_exp : invZ (ZMod 2) gardamQ =
      monom3 (-1) (-1) 0 1 + monom3 1 0 0 1 + monom3 0 (-1) (-1) 1 + monom3 0 0 (-1) 1 := by
    rw [gardamQ_expand]
    simp only [map_add, invZ_monom3]
    ring
  have hqx_exp : invX (ZMod 2) gardamQ =
      monom3 1 (-1) 0 1 + monom3 (-1) 0 0 1 + monom3 0 (-1) 1 1 + monom3 0 0 1 1 := by
    rw [gardamQ_expand]
    simp only [map_add, invX_monom3]
    ring
  have hqxz_exp : invXZ (ZMod 2) gardamQ =
      monom3 1 (-1) 0 1 + monom3 (-1) 0 0 1 + monom3 0 (-1) (-1) 1 + monom3 0 0 (-1) 1 := by
    rw [gardamQ_expand]
    simp only [map_add, invXZ_monom3]
    ring
  have hzq_exp : lzInv * gardamQ =
      monom3 (-1) (-1) (-1) 1 + monom3 1 0 (-1) 1 + monom3 0 (-1) 0 1 + monom3 0 0 0 1 := by
    rw [gardamQ_expand, lzInv_def]
    simp only [mul_add, monom3_mul, mul_one, add_zero, zero_add]
    ring
  have hzqx_exp : lzInv * invX (ZMod 2) gardamQ =
      monom3 1 (-1) (-1) 1 + monom3 (-1) 0 (-1) 1 + monom3 0 (-1) 0 1 + monom3 0 0 0 1 := by
    rw [hqx_exp, lzInv_def]
    simp only [mul_add, monom3_mul, mul_one, add_zero, zero_add]
    ring
  have q_class (j : Fin 6) :
      ((f2QRChoice j).1).coeff (Multiplicative.ofAdd (1, 0, 0)) =
        (if j = 0 ∨ j = 1 then 1 else 0) ∧
      ((f2QRChoice j).1).coeff (Multiplicative.ofAdd (-1, 0, 0)) =
        (if j = 2 ∨ j = 3 then 1 else 0) ∧
      ((f2QRChoice j).1).coeff (Multiplicative.ofAdd (1, 0, -1)) =
        (if j = 4 then 1 else 0) ∧
      ((f2QRChoice j).1).coeff (Multiplicative.ofAdd (-1, 0, -1)) =
        (if j = 5 then 1 else 0) ∧
      ((f2QRChoice j).1).coeff (Multiplicative.ofAdd (0, 0, 1)) =
        (if j = 0 ∨ j = 2 then 1 else 0) := by
    fin_cases j
    · simp [gardamQ_expand, coeff_monom3]
    · simp [hqz_exp, coeff_monom3]
    · simp [hqx_exp, coeff_monom3]
    · simp [hqxz_exp, coeff_monom3]
    · simp [hzq_exp, coeff_monom3]
    · simp [hzqx_exp, coeff_monom3]
  intro j₁ j₂ h
  have hq : (f2QRChoice j₁).1 = (f2QRChoice j₂).1 := congrArg Prod.fst h
  have hc1 := (q_class j₁).1.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (1, 0, 0))) hq).trans (q_class j₂).1)
  have hc2 := (q_class j₁).2.1.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (-1, 0, 0))) hq).trans (q_class j₂).2.1)
  have hc3 := (q_class j₁).2.2.1.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (1, 0, -1))) hq).trans (q_class j₂).2.2.1)
  have hc4 := (q_class j₁).2.2.2.1.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (-1, 0, -1))) hq).trans (q_class j₂).2.2.2.1)
  have hc5 := (q_class j₁).2.2.2.2.symm.trans ((congrArg (fun u : LaurentPoly3 (ZMod 2) ↦
    u.coeff (Multiplicative.ofAdd (0, 0, 1))) hq).trans (q_class j₂).2.2.2.2)
  fin_cases j₁ <;> fin_cases j₂ <;> simp at hc1 hc2 hc3 hc4 hc5 ⊢

/-- All 18 solutions in `F₂[P]` are pairwise distinct. -/
theorem f2FamilyUnit_injective :
    Function.Injective (fun ij : Fin 3 × Fin 6 ↦ f2FamilyUnit ij.1 ij.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [f2FamilyUnit_def, quadElem_inj_iff] at h
  rcases h with ⟨hp, hq, hr, hs⟩
  have hi : i₁ = i₂ := f2PSChoice_injective (Prod.ext hp hs)
  have hj : j₁ = j₂ := f2QRChoice_injective (Prod.ext hq hr)
  exact Prod.ext hi hj

/-- Gardam's counterexample: `p + qa + rb + sab` is a non-trivial unit in `F₂[P]`. -/
theorem gardam_counterexample :
    IsUnit gardamUnit ∧ ¬ IsTrivialUnit gardamUnit := by
  rw [← f2FamilyUnit_zero_zero]
  exact ⟨isUnit_f2FamilyUnit 0 0, not_isTrivialUnit_f2FamilyUnit 0 0⟩

/-- Kaplansky's unit conjecture fails for `K = ZMod 2` and `G = P`. -/
theorem not_unitConjecture_zmod_two : ¬ UnitConjecture (ZMod 2) P := by
  intro h
  exact gardam_counterexample.2 (h gardamUnit gardam_counterexample.1)

private lemma unitConjecture_of_equiv {K₁ K₂ G₁ G₂ : Type*} [Ring K₁] [Ring K₂]
    [Group G₁] [Group G₂] (eK : K₁ ≃+* K₂) (eG : G₁ ≃* G₂)
    (h : UnitConjecture K₂ G₂) : UnitConjecture K₁ G₁ := by
  intro u hu
  let φ : MonoidAlgebra K₁ G₁ ≃+* MonoidAlgebra K₂ G₂ :=
    (MonoidAlgebra.mapRingEquiv G₁ eK).trans (MonoidAlgebra.mapDomainRingEquiv K₂ eG)
  obtain ⟨g₂, r₂, hr₂, hφu⟩ := h (φ u) (hu.map φ)
  refine ⟨eG.symm g₂, eK.symm r₂, hr₂.map eK.symm, ?_⟩
  apply φ.injective
  rw [hφu]
  simp [φ]

universe u v in
private lemma not_globalUnitConjecture_aux (K : Type u) [Field K] (eK : ZMod 2 ≃+* K)
    (h : GlobalUnitConjecture.{u, v}) : False := by
  have hTF : IsMulTorsionFree (ULift.{v} P) := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder]
    intro g hg hfin
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨n, hn, hgn⟩ := hfin
    have hdown_ne : g.down ≠ 1 := fun hd ↦ hg (ULift.ext hd)
    have hdown_fin : IsOfFinOrder g.down :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg ULift.down hgn⟩
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp instIsMulTorsionFreeP hdown_ne hdown_fin
  exact not_unitConjecture_zmod_two
    (unitConjecture_of_equiv eK MulEquiv.ulift.symm (@h K _ (ULift.{v} P) _ hTF))

universe u v in
/-- Kaplansky's global unit conjecture is false in all universes `u, v`. -/
theorem not_globalUnitConjecture : ¬ GlobalUnitConjecture.{u, v} := by
  intro h
  exact @not_globalUnitConjecture_aux.{u, v} (ULift.{u} (ZMod 2))
    Equiv.ulift.field (Equiv.ringEquiv Equiv.ulift).symm h

/-! ### Non-unit counterexamples for the printed `(q, z r_z)` and `(q_x, z r_{yz})` pairs -/

private def c3Hom : Multiplicative (ℤ × ℤ × ℤ) →* Multiplicative (ZMod 3) where
  toFun m :=
    let p := Multiplicative.toAdd m
    Multiplicative.ofAdd ((p.2.1 + p.2.2 : ℤ) : ZMod 3)
  map_one' := by simp [toAdd_one]
  map_mul' m₁ m₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add, ← ofAdd_add]
    congr 1
    ring

private noncomputable def evalC3 :
    LaurentPoly3 (ZMod 2) →+* MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)) :=
  MonoidAlgebra.mapDomainRingHom (ZMod 2) c3Hom

private noncomputable def c3t : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1

private noncomputable def c3t2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) 1

private lemma two_eq_zero_c3 :
    (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)))) 2,
    h2, map_zero]

private lemma c3t_mul_c3t : c3t * c3t = c3t2 := by
  simp only [c3t, c3t2, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
  rfl

private lemma c3t_mul_c3t2 : c3t * c3t2 = 1 := by
  simp only [c3t, c3t2, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add,
    MonoidAlgebra.one_def, ← ofAdd_zero]
  rfl

private lemma c3t2_mul_c3t : c3t2 * c3t = 1 := by
  rw [mul_comm, c3t_mul_c3t2]

private lemma c3t2_mul_c3t2 : c3t2 * c3t2 = c3t := by
  simp only [c3t, c3t2, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
  rfl

private lemma evalC3_monom3 (i j k : ℤ) (r : ZMod 2) :
    evalC3 (monom3 i j k r) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((j + k : ℤ) : ZMod 3)) r := by
  simp [evalC3, monom3_def, c3Hom]

private lemma evalC3_lx : evalC3 lx = 1 := by
  simp [lx_def, evalC3_monom3, MonoidAlgebra.one_def, ← ofAdd_zero]

private lemma evalC3_lxInv : evalC3 lxInv = 1 := by
  simp [lxInv_def, evalC3_monom3, MonoidAlgebra.one_def, ← ofAdd_zero]

private lemma evalC3_ly : evalC3 ly = c3t := by
  simp [ly_def, evalC3_monom3, c3t]

private lemma evalC3_lyInv : evalC3 lyInv = c3t2 := by
  have h : ((-1 : ℤ) : ZMod 3) = (2 : ZMod 3) := rfl
  simp [lyInv_def, evalC3_monom3, c3t2, h]

private lemma evalC3_lz : evalC3 lz = c3t := by
  simp [lz_def, evalC3_monom3, c3t]

private lemma evalC3_lzInv : evalC3 lzInv = c3t2 := by
  have h : ((-1 : ℤ) : ZMod 3) = (2 : ZMod 3) := rfl
  simp [lzInv_def, evalC3_monom3, c3t2, h]

private lemma evalC3_invX (f : LaurentPoly3 (ZMod 2)) :
    evalC3 (invX (ZMod 2) f) = evalC3 f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change evalC3 (invX (ZMod 2) (monom3 i j k r)) = evalC3 (monom3 i j k r)
    simp [evalC3_monom3]

private lemma evalC3_gardamP : evalC3 gardamP = 0 := by
  have h11 : (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))) + 1 = 0 := by
    calc (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))) + 1 = 2 := by ring
      _ = 0 := two_eq_zero_c3
  simp [gardamP_def, evalC3_lx, evalC3_ly, evalC3_lzInv, h11]

private lemma evalC3_invZ_gardamP : evalC3 (invZ (ZMod 2) gardamP) = 0 := by
  rw [invZ_gardamP, map_mul, evalC3_gardamP, mul_zero]

private lemma evalC3_invYZ_gardamP : evalC3 (invYZ (ZMod 2) gardamP) = 0 := by
  rw [invYZ_gardamP, map_mul, evalC3_gardamP, mul_zero]

private lemma evalC3_invXZ_gardamP : evalC3 (invXZ (ZMod 2) gardamP) = 0 := by
  rw [invXZ_eq_invYZ_invXY, invXY_gardamP, map_mul, map_mul, evalC3_invYZ_gardamP, mul_zero]

private lemma evalC3_invXY_gardamP : evalC3 (invXY (ZMod 2) gardamP) = 0 := by
  rw [invXY_gardamP, map_mul, evalC3_gardamP, mul_zero]

private lemma evalC3_invY_gardamP : evalC3 (invY (ZMod 2) gardamP) = 0 := by
  rw [invY_gardamP, map_mul, evalC3_gardamP, mul_zero]

private lemma evalC3_gardamS : evalC3 gardamS = c3t := by
  simp only [gardamS_def, map_add, map_mul, map_one,
    evalC3_lx, evalC3_lxInv, evalC3_ly, evalC3_lyInv, evalC3_lzInv]
  calc 1 + (1 + 1 + c3t + c3t2) * c3t2
      = 1 + 2 * c3t2 + c3t * c3t2 + c3t2 * c3t2 := by ring
    _ = 2 * (1 + c3t2) + c3t := by rw [c3t_mul_c3t2, c3t2_mul_c3t2]; ring
    _ = c3t := by rw [two_eq_zero_c3]; ring

private lemma evalC3_invYZ_gardamS : evalC3 (invYZ (ZMod 2) gardamS) = c3t2 := by
  simp only [gardamS_def, map_add, map_mul, map_one,
    invYZ_lx, invYZ_lxInv, invYZ_ly, invYZ_lyInv, invYZ_lzInv,
    evalC3_lx, evalC3_lxInv, evalC3_ly, evalC3_lyInv, evalC3_lz]
  calc 1 + (1 + 1 + c3t2 + c3t) * c3t
      = 1 + 2 * c3t + c3t2 * c3t + c3t * c3t := by ring
    _ = 2 * (1 + c3t) + c3t2 := by rw [c3t2_mul_c3t, c3t_mul_c3t]; ring
    _ = c3t2 := by rw [two_eq_zero_c3]; ring

private lemma c3t_pow_three : c3t ^ 3 = 1 := by
  calc c3t ^ 3 = c3t * (c3t * c3t) := by ring
    _ = c3t * c3t2 := by rw [c3t_mul_c3t]
    _ = 1 := c3t_mul_c3t2

private lemma c3t2_eq_sq : c3t2 = c3t ^ 2 := by
  rw [sq, c3t_mul_c3t]

private lemma c3_poly_zero {a : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))}
    (q r : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)))
    (h : a = (c3t ^ 3 - 1) * q + 2 * r) : a = 0 := by
  rw [h, c3t_pow_three, sub_self, zero_mul, two_eq_zero_c3, zero_mul, add_zero]

private lemma toMatrix4_quadElem_row0 (p q r s : LaurentPoly3 (ZMod 2)) :
    toMatrix4 (ZMod 2) (quadElem p q r s) 0 0 = p ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 0 1 = q ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 0 2 = r ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 0 3 = s := by
  have h0 : MonoidAlgebra.single (cosetRep 0) (1 : ZMod 2) = 1 := by
    simp [MonoidAlgebra.one_def]
  have hrow : ∀ j : Fin 4,
      toMatrix4 (ZMod 2) (quadElem p q r s) 0 j = ![p, q, r, s] j := fun j ↦ by
    change quadCoords (MonoidAlgebra.single (cosetRep 0) 1 * quadElem p q r s) j = _
    rw [h0, one_mul, quadCoords_quadElem]
  exact ⟨hrow 0, hrow 1, hrow 2, hrow 3⟩

private lemma toMatrix4_quadElem_row1 (p q r s : LaurentPoly3 (ZMod 2)) :
    toMatrix4 (ZMod 2) (quadElem p q r s) 1 0 = lx * invYZ (ZMod 2) q ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 1 1 = invYZ (ZMod 2) p ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 1 2 = lx * invYZ (ZMod 2) s ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 1 3 = invYZ (ZMod 2) r := by
  have h1 : MonoidAlgebra.single (cosetRep 1) (1 : ZMod 2) = quadElem 0 1 0 0 := by
    simp [quadElem_def]
  have hrow : ∀ j : Fin 4,
      toMatrix4 (ZMod 2) (quadElem p q r s) 1 j =
        ![lx * invYZ (ZMod 2) q, invYZ (ZMod 2) p,
          lx * invYZ (ZMod 2) s, invYZ (ZMod 2) r] j := fun j ↦ by
    change quadCoords (MonoidAlgebra.single (cosetRep 1) 1 * quadElem p q r s) j = _
    rw [h1, quadElem_mul, quadCoords_quadElem]
    fin_cases j <;> simp
  exact ⟨hrow 0, hrow 1, hrow 2, hrow 3⟩

private lemma toMatrix4_quadElem_row2 (p q r s : LaurentPoly3 (ZMod 2)) :
    toMatrix4 (ZMod 2) (quadElem p q r s) 2 0 = ly * invXZ (ZMod 2) r ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 2 1 = lxInv * lzInv * invXZ (ZMod 2) s ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 2 2 = invXZ (ZMod 2) p ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 2 3 = lxInv * ly * lzInv * invXZ (ZMod 2) q := by
  have h2 : MonoidAlgebra.single (cosetRep 2) (1 : ZMod 2) = quadElem 0 0 1 0 := by
    simp [quadElem_def]
  have hrow : ∀ j : Fin 4,
      toMatrix4 (ZMod 2) (quadElem p q r s) 2 j =
        ![ly * invXZ (ZMod 2) r, lxInv * lzInv * invXZ (ZMod 2) s,
          invXZ (ZMod 2) p, lxInv * ly * lzInv * invXZ (ZMod 2) q] j := fun j ↦ by
    change quadCoords (MonoidAlgebra.single (cosetRep 2) 1 * quadElem p q r s) j = _
    rw [h2, quadElem_mul, quadCoords_quadElem]
    fin_cases j <;> simp
  exact ⟨hrow 0, hrow 1, hrow 2, hrow 3⟩

private lemma toMatrix4_quadElem_row3 (p q r s : LaurentPoly3 (ZMod 2)) :
    toMatrix4 (ZMod 2) (quadElem p q r s) 3 0 = lz * invXY (ZMod 2) s ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 3 1 = lyInv * invXY (ZMod 2) r ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 3 2 = lyInv * lz * invXY (ZMod 2) q ∧
    toMatrix4 (ZMod 2) (quadElem p q r s) 3 3 = invXY (ZMod 2) p := by
  have h3 : MonoidAlgebra.single (cosetRep 3) (1 : ZMod 2) = quadElem 0 0 0 1 := by
    simp [quadElem_def]
  have hrow : ∀ j : Fin 4,
      toMatrix4 (ZMod 2) (quadElem p q r s) 3 j =
        ![lz * invXY (ZMod 2) s, lyInv * invXY (ZMod 2) r,
          lyInv * lz * invXY (ZMod 2) q, invXY (ZMod 2) p] j := fun j ↦ by
    change quadCoords (MonoidAlgebra.single (cosetRep 3) 1 * quadElem p q r s) j = _
    rw [h3, quadElem_mul, quadCoords_quadElem]
    fin_cases j <;> simp
  exact ⟨hrow 0, hrow 1, hrow 2, hrow 3⟩

private lemma not_isUnit_of_evalC3_ker (u : MonoidAlgebra (ZMod 2) P)
    (w : Fin 4 → MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)))
    (hw0 : w 0 ≠ 0)
    (hker : ∀ k : Fin 4, ∑ j : Fin 4, evalC3 (toMatrix4 (ZMod 2) u k j) * w j = 0) :
    ¬ IsUnit u := by
  rintro ⟨U, rfl⟩
  have hmul : toMatrix4 (ZMod 2) (↑U⁻¹ : MonoidAlgebra (ZMod 2) P) *
      toMatrix4 (ZMod 2) (U : MonoidAlgebra (ZMod 2) P) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hentry : ∀ j : Fin 4,
      ∑ k : Fin 4, evalC3 (toMatrix4 (ZMod 2) (↑U⁻¹ : MonoidAlgebra (ZMod 2) P) 0 k) *
        evalC3 (toMatrix4 (ZMod 2) (U : MonoidAlgebra (ZMod 2) P) k j) =
        if (0 : Fin 4) = j then 1 else 0 := by
    intro j
    have h0j := congrFun (congrFun hmul 0) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h0j
    have hmap := congrArg evalC3 h0j
    simp only [map_sum, map_mul] at hmap
    split_ifs at hmap ⊢ <;> simpa using hmap
  have hsum : w 0 = 0 := by
    calc w 0
        = ∑ j : Fin 4, (if (0 : Fin 4) = j then (1 : MonoidAlgebra (ZMod 2)
            (Multiplicative (ZMod 3))) else 0) * w j := by simp
      _ = ∑ j : Fin 4,
            (∑ k : Fin 4, evalC3 (toMatrix4 (ZMod 2) (↑U⁻¹ : MonoidAlgebra (ZMod 2) P) 0 k) *
              evalC3 (toMatrix4 (ZMod 2) (U : MonoidAlgebra (ZMod 2) P) k j)) * w j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hentry j]
      _ = ∑ k : Fin 4, evalC3 (toMatrix4 (ZMod 2) (↑U⁻¹ : MonoidAlgebra (ZMod 2) P) 0 k) *
            (∑ j : Fin 4, evalC3 (toMatrix4 (ZMod 2) (U : MonoidAlgebra (ZMod 2) P) k j) *
              w j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = 0 := by simp [hker]
  exact hw0 hsum

private lemma one_add_c3t_ne_zero :
    (1 + c3t : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))) ≠ 0 := by
  intro h
  have hc := congrArg (fun u : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)) ↦
    u.coeff (Multiplicative.ofAdd (0 : ZMod 3))) h
  simp only [c3t, MonoidAlgebra.coeff_add, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.single_apply,
    EmbeddingLike.apply_eq_iff_eq] at hc
  have h01 : (1 : ZMod 3) ≠ 0 := by decide
  simp [h01] at hc

private lemma not_isUnit_of_evalC3_caseA (p' q' r' s' : LaurentPoly3 (ZMod 2))
    (hp : evalC3 p' = 0) (hpyz : evalC3 (invYZ (ZMod 2) p') = 0)
    (hpxz : evalC3 (invXZ (ZMod 2) p') = 0) (hpxy : evalC3 (invXY (ZMod 2) p') = 0)
    (hq : evalC3 q' = c3t + c3t2) (hqyz : evalC3 (invYZ (ZMod 2) q') = c3t + c3t2)
    (hqxz : evalC3 (invXZ (ZMod 2) q') = 1 + c3t) (hqxy : evalC3 (invXY (ZMod 2) q') = 1 + c3t2)
    (hr : evalC3 r' = c3t + c3t2) (hryz : evalC3 (invYZ (ZMod 2) r') = c3t + c3t2)
    (hrxz : evalC3 (invXZ (ZMod 2) r') = c3t + c3t2)
    (hrxy : evalC3 (invXY (ZMod 2) r') = c3t + c3t2)
    (hs : evalC3 s' = c3t) (hsyz : evalC3 (invYZ (ZMod 2) s') = c3t2)
    (hsxz : evalC3 (invXZ (ZMod 2) s') = c3t2) (hsxy : evalC3 (invXY (ZMod 2) s') = c3t) :
    ¬ IsUnit (quadElem p' q' r' s') := by
  let w : Fin 4 → MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))
    | ⟨0, _⟩ => 1 + c3t
    | ⟨1, _⟩ => c3t + c3t2
    | ⟨2, _⟩ => 1 + c3t
    | ⟨3, _⟩ => c3t + c3t2
  refine not_isUnit_of_evalC3_ker _ w one_add_c3t_ne_zero fun k ↦ ?_
  rw [Fin.sum_univ_four]
  fin_cases k
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row0 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 1) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 2) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, hp, hq, hr, hs, c3t2_eq_sq]
    exact c3_poly_zero (c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row1 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 1) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 2) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, evalC3_lx, hqyz, hpyz, hsyz, hryz, c3t2_eq_sq]
    exact c3_poly_zero (c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row2 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 1) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 2) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      evalC3_lxInv, evalC3_ly, evalC3_lzInv, hrxz, hsxz, hpxz, hqxz, c3t2_eq_sq]
    exact c3_poly_zero (2 * c3t ^ 3 + 3 * c3t ^ 2 + 2 * c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row3 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 1) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 2) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, map_mul, map_mul,
      evalC3_lz, evalC3_lyInv, hsxy, hrxy, hqxy, hpxy, c3t2_eq_sq]
    exact c3_poly_zero (2 * c3t ^ 3 + 3 * c3t ^ 2 + 2 * c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)

private lemma not_isUnit_of_evalC3_caseB (p' q' r' s' : LaurentPoly3 (ZMod 2))
    (hp : evalC3 p' = 0) (hpyz : evalC3 (invYZ (ZMod 2) p') = 0)
    (hpxz : evalC3 (invXZ (ZMod 2) p') = 0) (hpxy : evalC3 (invXY (ZMod 2) p') = 0)
    (hq : evalC3 q' = c3t + c3t2) (hqyz : evalC3 (invYZ (ZMod 2) q') = c3t + c3t2)
    (hqxz : evalC3 (invXZ (ZMod 2) q') = 1 + c3t) (hqxy : evalC3 (invXY (ZMod 2) q') = 1 + c3t2)
    (hr : evalC3 r' = c3t + c3t2) (hryz : evalC3 (invYZ (ZMod 2) r') = c3t + c3t2)
    (hrxz : evalC3 (invXZ (ZMod 2) r') = c3t + c3t2)
    (hrxy : evalC3 (invXY (ZMod 2) r') = c3t + c3t2)
    (hs : evalC3 s' = c3t2) (hsyz : evalC3 (invYZ (ZMod 2) s') = c3t)
    (hsxz : evalC3 (invXZ (ZMod 2) s') = c3t) (hsxy : evalC3 (invXY (ZMod 2) s') = c3t2) :
    ¬ IsUnit (quadElem p' q' r' s') := by
  let w : Fin 4 → MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))
    | ⟨0, _⟩ => 1 + c3t
    | ⟨1, _⟩ => 1 + c3t2
    | ⟨2, _⟩ => c3t + c3t2
    | ⟨3, _⟩ => c3t + c3t2
  refine not_isUnit_of_evalC3_ker _ w one_add_c3t_ne_zero fun k ↦ ?_
  rw [Fin.sum_univ_four]
  fin_cases k
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row0 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 1) * (1 + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 2) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 0 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, hp, hq, hr, hs, c3t2_eq_sq]
    exact c3_poly_zero (3 * c3t + 4) (c3t ^ 2 + 2 * c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row1 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 1) * (1 + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 2) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 1 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, evalC3_lx, hqyz, hpyz, hsyz, hryz, c3t2_eq_sq]
    exact c3_poly_zero (c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row2 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 1) * (1 + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 2) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 2 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      evalC3_lxInv, evalC3_ly, evalC3_lzInv, hrxz, hsxz, hpxz, hqxz, c3t2_eq_sq]
    exact c3_poly_zero (c3t ^ 3 + 3 * c3t ^ 2 + 2 * c3t + 4) (2 * c3t ^ 2 + c3t + 2) (by ring)
  · obtain ⟨m0, m1, m2, m3⟩ := toMatrix4_quadElem_row3 p' q' r' s'
    change evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 0) * (1 + c3t) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 1) * (1 + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 2) * (c3t + c3t2) +
      evalC3 (toMatrix4 (ZMod 2) (quadElem p' q' r' s') 3 3) * (c3t + c3t2) = 0
    rw [m0, m1, m2, m3, map_mul, map_mul, map_mul, map_mul,
      evalC3_lz, evalC3_lyInv, hsxy, hrxy, hqxy, hpxy, c3t2_eq_sq]
    exact c3_poly_zero (c3t ^ 4 + 2 * c3t ^ 3 + 2 * c3t ^ 2 + 4 * c3t + 4)
      (c3t ^ 2 + 2 * c3t + 2) (by ring)

private lemma not_isUnit_of_evalC3_printed_qr (i : Fin 3) (q' r' : LaurentPoly3 (ZMod 2))
    (hq : evalC3 q' = c3t + c3t2) (hqyz : evalC3 (invYZ (ZMod 2) q') = c3t + c3t2)
    (hqxz : evalC3 (invXZ (ZMod 2) q') = 1 + c3t) (hqxy : evalC3 (invXY (ZMod 2) q') = 1 + c3t2)
    (hr : evalC3 r' = c3t + c3t2) (hryz : evalC3 (invYZ (ZMod 2) r') = c3t + c3t2)
    (hrxz : evalC3 (invXZ (ZMod 2) r') = c3t + c3t2)
    (hrxy : evalC3 (invXY (ZMod 2) r') = c3t + c3t2) :
    ¬ IsUnit (quadElem (f2PSChoice i).1 q' r' (f2PSChoice i).2) := by
  have hsxz : evalC3 (invXZ (ZMod 2) gardamS) = c3t2 := by
    rw [invXZ_eq_invYZ_invXY, invXY_gardamS, evalC3_invYZ_gardamS]
  have hsxy : evalC3 (invXY (ZMod 2) gardamS) = c3t := by
    rw [invXY_gardamS, evalC3_gardamS]
  have hpz_yz : evalC3 (invYZ (ZMod 2) (invZ (ZMod 2) gardamP)) = 0 := by
    rw [invYZ_invZ, evalC3_invY_gardamP]
  have hpz_xz : evalC3 (invXZ (ZMod 2) (invZ (ZMod 2) gardamP)) = 0 := by
    rw [invXZ_eq_invYZ_invXY, invXY_comm_invZ, invXY_gardamP, map_mul, map_mul,
      map_mul, map_mul, invYZ_invZ, evalC3_invY_gardamP, mul_zero]
  have hpz_xy : evalC3 (invXY (ZMod 2) (invZ (ZMod 2) gardamP)) = 0 := by
    rw [invXY_comm_invZ, invXY_gardamP, map_mul, map_mul, evalC3_invZ_gardamP, mul_zero]
  fin_cases i
  · exact not_isUnit_of_evalC3_caseA _ _ _ _ evalC3_gardamP evalC3_invYZ_gardamP
      evalC3_invXZ_gardamP evalC3_invXY_gardamP hq hqyz hqxz hqxy hr hryz hrxz hrxy
      evalC3_gardamS evalC3_invYZ_gardamS hsxz hsxy
  · simp only [Fin.mk_one, f2PSChoice_one]
    refine not_isUnit_of_evalC3_caseB _ _ _ _ evalC3_invZ_gardamP hpz_yz hpz_xz hpz_xy
      hq hqyz hqxz hqxy hr hryz hrxz hrxy ?_ ?_ ?_ ?_
    · rw [map_mul, evalC3_lz, evalC3_gardamS, c3t_mul_c3t]
    · rw [map_mul, invYZ_lz, map_mul, evalC3_lzInv, evalC3_invYZ_gardamS, c3t2_mul_c3t2]
    · rw [map_mul, invXZ_lz, map_mul, evalC3_lzInv, hsxz, c3t2_mul_c3t2]
    · rw [map_mul, invXY_lz, map_mul, evalC3_lz, hsxy, c3t_mul_c3t]
  · simp only [Fin.reduceFinMk, f2PSChoice_two]
    refine not_isUnit_of_evalC3_caseA _ _ _ _ evalC3_invZ_gardamP hpz_yz hpz_xz hpz_xy
      hq hqyz hqxz hqxy hr hryz hrxz hrxy ?_ ?_ ?_ ?_
    · rw [map_mul, evalC3_lzInv, invZ_gardamS_eq_invYZ, evalC3_invYZ_gardamS, c3t2_mul_c3t2]
    · rw [map_mul, invYZ_lzInv, invYZ_invZ, invY_gardamS, map_mul, evalC3_lz, evalC3_gardamS,
        c3t_mul_c3t]
    · rw [invXZ_eq_invYZ_invXY, map_mul, invXY_lzInv, invXY_comm_invZ, invXY_gardamS,
        map_mul, invYZ_lzInv, invYZ_invZ, invY_gardamS, map_mul, evalC3_lz, evalC3_gardamS,
        c3t_mul_c3t]
    · rw [map_mul, invXY_lzInv, invXY_comm_invZ, invXY_gardamS, map_mul, evalC3_lzInv,
        invZ_gardamS_eq_invYZ, evalC3_invYZ_gardamS, c3t2_mul_c3t2]

private lemma evalC3_gardamQ_all :
    evalC3 gardamQ = c3t + c3t2 ∧
    evalC3 (invYZ (ZMod 2) gardamQ) = c3t + c3t2 ∧
    evalC3 (invXZ (ZMod 2) gardamQ) = 1 + c3t ∧
    evalC3 (invXY (ZMod 2) gardamQ) = 1 + c3t2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gardamQ_def, map_add, map_mul, evalC3_lx, evalC3_lxInv, evalC3_lyInv, evalC3_lz]
    rw [one_mul, c3t2_mul_c3t]
    calc c3t2 + 1 + 1 + c3t = 2 + (c3t + c3t2) := by ring
      _ = c3t + c3t2 := by rw [two_eq_zero_c3, zero_add]
  · simp only [gardamQ_def, map_add, map_mul, invYZ_lx, invYZ_lxInv, invYZ_lyInv, invYZ_lz,
      evalC3_lx, evalC3_lxInv, evalC3_ly, evalC3_lzInv]
    rw [one_mul, c3t_mul_c3t2]
    calc c3t + 1 + 1 + c3t2 = 2 + (c3t + c3t2) := by ring
      _ = c3t + c3t2 := by rw [two_eq_zero_c3, zero_add]
  · simp only [gardamQ_def, map_add, map_mul, invXZ_lx, invXZ_lxInv, invXZ_lyInv, invXZ_lz,
      evalC3_lx, evalC3_lxInv, evalC3_lyInv, evalC3_lzInv]
    rw [one_mul, c3t2_mul_c3t2]
    calc c3t2 + 1 + c3t + c3t2 = 2 * c3t2 + (1 + c3t) := by ring
      _ = 1 + c3t := by rw [two_eq_zero_c3]; ring
  · simp only [gardamQ_def, map_add, map_mul, invXY_lx, invXY_lxInv, invXY_lyInv, invXY_lz,
      evalC3_lx, evalC3_lxInv, evalC3_ly, evalC3_lz]
    rw [one_mul, c3t_mul_c3t]
    calc c3t + 1 + c3t2 + c3t = 2 * c3t + (1 + c3t2) := by ring
      _ = 1 + c3t2 := by rw [two_eq_zero_c3]; ring

private lemma evalC3_gardamR_invs :
    evalC3 gardamR = 1 + c3t2 ∧
    evalC3 (invY (ZMod 2) gardamR) = 1 + c3t2 ∧
    evalC3 (invZ (ZMod 2) gardamR) = 1 + c3t ∧
    evalC3 (invYZ (ZMod 2) gardamR) = 1 + c3t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gardamR_def, map_add, map_mul, map_one,
      evalC3_lx, evalC3_ly, evalC3_lyInv, evalC3_lz]
    rw [one_mul, c3t2_mul_c3t, c3t_mul_c3t]
    calc 1 + 1 + 1 + c3t2 = 2 + (1 + c3t2) := by ring
      _ = 1 + c3t2 := by rw [two_eq_zero_c3, zero_add]
  · simp only [gardamR_def, map_add, map_mul, map_one,
      invY_lx, invY_ly, invY_lyInv, invY_lz,
      evalC3_lx, evalC3_ly, evalC3_lyInv, evalC3_lz]
    rw [one_mul, c3t_mul_c3t, c3t2_mul_c3t]
    calc 1 + 1 + c3t2 + 1 = 2 + (1 + c3t2) := by ring
      _ = 1 + c3t2 := by rw [two_eq_zero_c3, zero_add]
  · simp only [gardamR_def, map_add, map_mul, map_one,
      invZ_lx, invZ_ly, invZ_lyInv, invZ_lz,
      evalC3_lx, evalC3_ly, evalC3_lyInv, evalC3_lzInv]
    rw [one_mul, c3t2_mul_c3t2, c3t_mul_c3t2]
    calc 1 + 1 + c3t + 1 = 2 + (1 + c3t) := by ring
      _ = 1 + c3t := by rw [two_eq_zero_c3, zero_add]
  · simp only [gardamR_def, map_add, map_mul, map_one,
      invYZ_lx, invYZ_ly, invYZ_lyInv, invYZ_lz,
      evalC3_lx, evalC3_ly, evalC3_lyInv, evalC3_lzInv]
    rw [one_mul, c3t_mul_c3t2, c3t2_mul_c3t2]
    calc 1 + 1 + 1 + c3t = 2 + (1 + c3t) := by ring
      _ = 1 + c3t := by rw [two_eq_zero_c3, zero_add]

private lemma invYZ_invYZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invYZ R (invYZ R f) = f := by
  rw [← invY_invZ, invZ_invYZ, invY_invY]

private lemma invXY_comm_invYZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invXY R (invYZ R f) = invYZ R (invXY R f) := by
  rw [← invY_invZ, invXY_comm_invY, invXY_comm_invZ, invY_invZ]

/-- Pairing any of the three `(p, s)` choices with `(q, z r_z)` yields a non-unit in `F₂[P]`. -/
theorem not_isUnit_f2PrintedPair_q_zrz (i : Fin 3) :
    ¬ IsUnit (quadElem (f2PSChoice i).1 gardamQ (lz * invZ (ZMod 2) gardamR)
      (f2PSChoice i).2) := by
  obtain ⟨hq, hqyz, hqxz, hqxy⟩ := evalC3_gardamQ_all
  obtain ⟨_, hry, hrz, _⟩ := evalC3_gardamR_invs
  refine not_isUnit_of_evalC3_printed_qr i _ _ hq hqyz hqxz hqxy ?_ ?_ ?_ ?_
  · rw [map_mul, evalC3_lz, hrz, mul_add, mul_one, c3t_mul_c3t]
  · rw [map_mul, invYZ_lz, invYZ_invZ, map_mul, evalC3_lzInv, hry, mul_add, mul_one,
      c3t2_mul_c3t2, add_comm]
  · simp only [invXZ_eq_invYZ_invXY, map_mul, invXY_lz, invXY_comm_invZ, invXY_gardamR,
      invZ_lxInv, invYZ_lz, invYZ_lxInv, invYZ_invZ, evalC3_lzInv, evalC3_lxInv, hry]
    rw [one_mul, mul_add, mul_one, c3t2_mul_c3t2, add_comm]
  · simp only [map_mul, invXY_lz, invXY_comm_invZ, invXY_gardamR, invZ_lxInv,
      evalC3_lz, evalC3_lxInv, hrz]
    rw [one_mul, mul_add, mul_one, c3t_mul_c3t]

/-- Pairing any of the three `(p, s)` choices with `(q_x, z r_{yz})` yields a non-unit in
`F₂[P]`. -/
theorem not_isUnit_f2PrintedPair_qx_zryz (i : Fin 3) :
    ¬ IsUnit (quadElem (f2PSChoice i).1 (invX (ZMod 2) gardamQ) (lz * invYZ (ZMod 2) gardamR)
      (f2PSChoice i).2) := by
  obtain ⟨hq, hqyz, hqxz, hqxy⟩ := evalC3_gardamQ_all
  obtain ⟨hr0, _, _, hryz⟩ := evalC3_gardamR_invs
  refine not_isUnit_of_evalC3_printed_qr i _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [evalC3_invX, hq]
  · rw [invYZ_comm_invX, evalC3_invX, hqyz]
  · rw [invXZ_eq_invYZ_invXY, invXY_comm_invX, invYZ_comm_invX, evalC3_invX,
      ← invXZ_eq_invYZ_invXY, hqxz]
  · rw [invXY_comm_invX, evalC3_invX, hqxy]
  · rw [map_mul, evalC3_lz, hryz, mul_add, mul_one, c3t_mul_c3t]
  · rw [map_mul, invYZ_lz, invYZ_invYZ, map_mul, evalC3_lzInv, hr0, mul_add, mul_one,
      c3t2_mul_c3t2, add_comm]
  · simp only [invXZ_eq_invYZ_invXY, map_mul, invXY_lz, invXY_comm_invYZ, invXY_gardamR,
      invYZ_lz, invYZ_lxInv, invYZ_invYZ, evalC3_lzInv, evalC3_lxInv, hr0]
    rw [one_mul, mul_add, mul_one, c3t2_mul_c3t2, add_comm]
  · simp only [map_mul, invXY_lz, invXY_comm_invYZ, invXY_gardamR, invYZ_lxInv,
      evalC3_lz, evalC3_lxInv, hryz]
    rw [one_mul, mul_add, mul_one, c3t_mul_c3t]

end Papers.arxiv_2106_02147
