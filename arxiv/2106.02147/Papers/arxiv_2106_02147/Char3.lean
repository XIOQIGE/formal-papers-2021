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

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Counterexamples in Characteristic 3

This module formalizes Murray's two distinct non-trivial units in $\mathbb{F}_3[P]$ and the
resulting disproof of Kaplansky's unit conjecture over $\mathbb{F}_3$ (`arXiv:2106.02147v1`,
Section 2, Theorem 2). All results are proved under standard Lean axioms using Gardam's
two-equation reduction and $(q, r)$ symmetry from `LaurentRing`.

## Main declarations

- `Papers.arxiv_2106_02147.f3P`, `Papers.arxiv_2106_02147.f3Q`,
  `Papers.arxiv_2106_02147.f3R`, `Papers.arxiv_2106_02147.f3S`: Laurent polynomials
  $p, q, r, s \in \mathbb{F}_3[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$.
- `Papers.arxiv_2106_02147.f3Unit₁`, `Papers.arxiv_2106_02147.f3Unit₂`: the elements
  $p + qa + rb + sab$ and $p + q_x a + r_y b + sab$ in $\mathbb{F}_3[P]$.
- `Papers.arxiv_2106_02147.murray_f3_counterexamples`: proof that `f3Unit₁` and `f3Unit₂` are
  distinct non-trivial units in $\mathbb{F}_3[P]$.
- `Papers.arxiv_2106_02147.not_unitConjecture_zmod_three`: disproof of Kaplansky's unit
  conjecture for `ZMod 3` and `P`.

## Source correspondence

- `main.tex`, Section 2, Theorem 2 (lines 115–129): Murray's two
  counterexamples in $\mathbb{F}_3[P]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_02147

/-! ### Characteristic-3 Laurent polynomials and units -/

/-- Murray's characteristic-3 polynomial `p = (1 + x)(1 + y)(z⁻¹ - z)` over `ZMod 3`. -/
noncomputable def f3P : LaurentPoly3 (ZMod 3) :=
  (1 + lx) * (1 + ly) * (lzInv - lz)

/-- Unfolding equation for `f3P`. -/
theorem f3P_def : f3P = (1 + lx) * (1 + ly) * (lzInv - lz) := by
  rfl

/-- Murray's characteristic-3 polynomial
`q = (1 + x)(x⁻¹ + y⁻¹)(1 - z⁻¹) + (1 + y⁻¹)(z - z⁻¹)` over `ZMod 3`. -/
noncomputable def f3Q : LaurentPoly3 (ZMod 3) :=
  (1 + lx) * (lxInv + lyInv) * (1 - lzInv) + (1 + lyInv) * (lz - lzInv)

/-- Unfolding equation for `f3Q`. -/
theorem f3Q_def :
    f3Q = (1 + lx) * (lxInv + lyInv) * (1 - lzInv) + (1 + lyInv) * (lz - lzInv) := by
  rfl

/-- Murray's characteristic-3 polynomial
`r = (1 + y⁻¹)(x + y)(z - 1) + (1 + x)(z - z⁻¹)` over `ZMod 3`. -/
noncomputable def f3R : LaurentPoly3 (ZMod 3) :=
  (1 + lyInv) * (lx + ly) * (lz - 1) + (1 + lx) * (lz - lzInv)

/-- Unfolding equation for `f3R`. -/
theorem f3R_def :
    f3R = (1 + lyInv) * (lx + ly) * (lz - 1) + (1 + lx) * (lz - lzInv) := by
  rfl

/-- Murray's characteristic-3 polynomial
`s = -z + (1 + x + x⁻¹ + y + y⁻¹)(z⁻¹ - 1)` over `ZMod 3`. -/
noncomputable def f3S : LaurentPoly3 (ZMod 3) :=
  -lz + (1 + lx + lxInv + ly + lyInv) * (lzInv - 1)

/-- Unfolding equation for `f3S`. -/
theorem f3S_def :
    f3S = -lz + (1 + lx + lxInv + ly + lyInv) * (lzInv - 1) := by
  rfl

/-- First non-trivial unit `p + qa + rb + sab` in `F₃[P]`. -/
noncomputable def f3Unit₁ : MonoidAlgebra (ZMod 3) P :=
  quadElem f3P f3Q f3R f3S

/-- Unfolding equation for `f3Unit₁`. -/
theorem f3Unit₁_def : f3Unit₁ = quadElem f3P f3Q f3R f3S := by
  rfl

/-- Second non-trivial unit `p + q_x a + r_y b + sab` in `F₃[P]`. -/
noncomputable def f3Unit₂ : MonoidAlgebra (ZMod 3) P :=
  quadElem f3P (invX (ZMod 3) f3Q) (invY (ZMod 3) f3R) f3S

/-- Unfolding equation for `f3Unit₂`. -/
theorem f3Unit₂_def :
    f3Unit₂ = quadElem f3P (invX (ZMod 3) f3Q) (invY (ZMod 3) f3R) f3S := by
  rfl

/-! ### Cleared-denominator polynomial identities -/

private lemma three_eq_zero_laurentPoly3 : (3 : LaurentPoly3 (ZMod 3)) = 0 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [← map_ofNat (algebraMap (ZMod 3) (LaurentPoly3 (ZMod 3))) 3, h3, map_zero]

private lemma lz_mul_f3P :
    (lz : LaurentPoly3 (ZMod 3)) * f3P = (1 + lx) * (1 + ly) * (1 - lz ^ 2) := by
  calc (lz : LaurentPoly3 (ZMod 3)) * f3P
      = (1 + lx) * (1 + ly) * (lz * lzInv - lz ^ 2) := by rw [f3P_def]; ring
    _ = (1 + lx) * (1 + ly) * (1 - lz ^ 2) := by rw [lz_mul_lzInv]

private lemma ly_lz_mul_invYZ_f3P :
    (ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3P =
      (1 + lx) * (ly + 1) * (lz ^ 2 - 1) := by
  calc (ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3P
      = (1 + lx) * (ly + ly * lyInv) * (lz ^ 2 - lz * lzInv) := by
        simp only [f3P_def, map_add, map_sub, map_mul, map_one, invYZ_lx, invYZ_ly, invYZ_lz,
          invYZ_lzInv]
        ring
    _ = (1 + lx) * (ly + 1) * (lz ^ 2 - 1) := by rw [ly_mul_lyInv, lz_mul_lzInv]

private lemma lx_ly_lz_mul_f3Q :
    (lx * ly * lz : LaurentPoly3 (ZMod 3)) * f3Q =
      (1 + lx) * (ly + lx) * (lz - 1) + lx * (ly + 1) * (lz ^ 2 - 1) := by
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) * f3Q
      = (1 + lx) * (lx * lxInv * ly + lx * (ly * lyInv)) * (lz - lz * lzInv) +
          lx * (ly + ly * lyInv) * (lz ^ 2 - lz * lzInv) := by rw [f3Q_def]; ring
    _ = (1 + lx) * (ly + lx) * (lz - 1) + lx * (ly + 1) * (lz ^ 2 - 1) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring

private lemma lx_lz_mul_invYZ_f3Q :
    (lx * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3Q =
      (1 + lx) * (1 + lx * ly) * (lz - lz ^ 2) + lx * (1 + ly) * (1 - lz ^ 2) := by
  calc (lx * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3Q
      = (1 + lx) * (lx * lxInv + lx * ly) * (lz - lz ^ 2) +
          lx * (1 + ly) * (lz * lzInv - lz ^ 2) := by
        simp only [f3Q_def, map_add, map_sub, map_mul, map_one,
          invYZ_lx, invYZ_lxInv, invYZ_lyInv, invYZ_lz, invYZ_lzInv]
        ring
    _ = (1 + lx) * (1 + lx * ly) * (lz - lz ^ 2) + lx * (1 + ly) * (1 - lz ^ 2) := by
        rw [lx_mul_lxInv, lz_mul_lzInv]

private lemma ly_lz_mul_f3R :
    (ly * lz : LaurentPoly3 (ZMod 3)) * f3R =
      (ly + 1) * (lx + ly) * (lz ^ 2 - lz) + ly * (1 + lx) * (lz ^ 2 - 1) := by
  calc (ly * lz : LaurentPoly3 (ZMod 3)) * f3R
      = (ly + ly * lyInv) * (lx + ly) * (lz ^ 2 - lz) +
          ly * (1 + lx) * (lz ^ 2 - lz * lzInv) := by rw [f3R_def]; ring
    _ = (ly + 1) * (lx + ly) * (lz ^ 2 - lz) + ly * (1 + lx) * (lz ^ 2 - 1) := by
        rw [ly_mul_lyInv, lz_mul_lzInv]

private lemma ly_lz_mul_invYZ_f3R :
    (ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3R =
      (1 + ly) * (lx * ly + 1) * (1 - lz) + ly * (1 + lx) * (1 - lz ^ 2) := by
  calc (ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3R
      = (1 + ly) * (lx * ly + ly * lyInv) * (lz * lzInv - lz) +
          ly * (1 + lx) * (lz * lzInv - lz ^ 2) := by
        simp only [f3R_def, map_add, map_sub, map_mul, map_one,
          invYZ_lx, invYZ_ly, invYZ_lyInv, invYZ_lz, invYZ_lzInv]
        ring
    _ = (1 + ly) * (lx * ly + 1) * (1 - lz) + ly * (1 + lx) * (1 - lz ^ 2) := by
        rw [ly_mul_lyInv, lz_mul_lzInv]

private lemma lx_ly_lz_mul_f3S :
    (lx * ly * lz : LaurentPoly3 (ZMod 3)) * f3S =
      -lx * ly * lz ^ 2 + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (1 - lz) := by
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) * f3S
      = -lx * ly * lz ^ 2 + (lx * ly + lx ^ 2 * ly + (lx * lxInv) * ly + lx * ly ^ 2 +
          lx * (ly * lyInv)) * (lz * lzInv - lz) := by rw [f3S_def]; ring
    _ = -lx * ly * lz ^ 2 + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (1 - lz) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring

private lemma lx_ly_lz_mul_invYZ_f3S :
    (lx * ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3S =
      -lx * ly + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (lz ^ 2 - lz) := by
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) * invYZ (ZMod 3) f3S
      = -lx * ly * (lz * lzInv) + (lx * ly + lx ^ 2 * ly + (lx * lxInv) * ly + lx * ly ^ 2 +
          lx * (ly * lyInv)) * (lz ^ 2 - lz) := by
        simp only [f3S_def, map_add, map_sub, map_neg, map_mul, map_one,
          invYZ_lx, invYZ_lxInv, invYZ_ly, invYZ_lyInv, invYZ_lz, invYZ_lzInv]
        ring
    _ = -lx * ly + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (lz ^ 2 - lz) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring

/-! ### Symmetry relations and Gardam equations -/

private lemma invX_f3P : invX (ZMod 3) f3P = lxInv * f3P := by
  apply eq_of_mul_lx_pow 1
  calc (lx : LaurentPoly3 (ZMod 3)) ^ 1 * invX (ZMod 3) f3P
      = (lx + lx * lxInv) * (1 + ly) * (lzInv - lz) := by
        simp only [f3P_def, map_add, map_sub, map_mul, map_one,
          invX_lx, invX_ly, invX_lz, invX_lzInv]
        ring
    _ = (lx * lxInv) * (1 + lx) * (1 + ly) * (lzInv - lz) := by rw [lx_mul_lxInv]; ring
    _ = (lx : LaurentPoly3 (ZMod 3)) ^ 1 * (lxInv * f3P) := by rw [f3P_def]; ring

private lemma invX_f3S : invX (ZMod 3) f3S = f3S := by
  simp only [f3S_def, map_add, map_sub, map_neg, map_mul, map_one,
    invX_lx, invX_lxInv, invX_ly, invX_lyInv, invX_lz, invX_lzInv]
  ring

private lemma invXY_f3P : invXY (ZMod 3) f3P = lxInv * lyInv * f3P := by
  apply eq_of_mul_xyz_pow 1
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * invXY (ZMod 3) f3P
      = (lx + lx * lxInv) * (ly + ly * lyInv) * (lz * lzInv - lz ^ 2) := by
        simp only [f3P_def, map_add, map_sub, map_mul, map_one,
          invXY_lx, invXY_ly, invXY_lz, invXY_lzInv]
        ring
    _ = (lx * lxInv) * (ly * lyInv) * (1 + lx) * (1 + ly) * (lz * lzInv - lz ^ 2) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
    _ = (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * (lxInv * lyInv * f3P) := by
        rw [f3P_def]; ring

private lemma invXY_f3Q : invXY (ZMod 3) f3Q = ly * f3Q := by
  apply eq_of_mul_xyz_pow 1
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * invXY (ZMod 3) f3Q
      = (lx + lx * lxInv) * (lx * ly + ly ^ 2) * (lz - lz * lzInv) +
          lx * (ly + ly ^ 2) * (lz ^ 2 - lz * lzInv) := by
        simp only [f3Q_def, map_add, map_sub, map_mul, map_one,
          invXY_lx, invXY_lxInv, invXY_lyInv, invXY_lz, invXY_lzInv]
        ring
    _ = (lx + 1) * (lx * ly + ly ^ 2) * (lz - 1) + lx * (ly + ly ^ 2) * (lz ^ 2 - 1) := by
        rw [lx_mul_lxInv, lz_mul_lzInv]
    _ = ly * ((1 + lx) * (lx * lxInv * ly + lx * (ly * lyInv)) * (lz - lz * lzInv) +
          lx * (ly + ly * lyInv) * (lz ^ 2 - lz * lzInv)) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
    _ = (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * (ly * f3Q) := by
        rw [f3Q_def]; ring

private lemma invXY_f3R : invXY (ZMod 3) f3R = lxInv * f3R := by
  apply eq_of_mul_xyz_pow 1
  calc (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * invXY (ZMod 3) f3R
      = (1 + ly) * ((lx * lxInv) * ly + lx * (ly * lyInv)) * (lz ^ 2 - lz) +
          (lx + lx * lxInv) * ly * (lz ^ 2 - lz * lzInv) := by
        simp only [f3R_def, map_add, map_sub, map_mul, map_one,
          invXY_lx, invXY_ly, invXY_lyInv, invXY_lz, invXY_lzInv]
        ring
    _ = (1 + ly) * (ly + lx) * (lz ^ 2 - lz) + (lx + 1) * ly * (lz ^ 2 - 1) := by
        rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
    _ = (lx * lxInv) * ((ly * lz) * f3R) := by
        rw [lx_mul_lxInv, ly_lz_mul_f3R]; ring
    _ = (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 1 * (lxInv * f3R) := by ring

private lemma invXY_f3S : invXY (ZMod 3) f3S = f3S := by
  simp only [f3S_def, map_add, map_sub, map_neg, map_mul, map_one,
    invXY_lx, invXY_lxInv, invXY_ly, invXY_lyInv, invXY_lz, invXY_lzInv]
  ring

private lemma f3_gardam_eq1 :
    f3P * invYZ (ZMod 3) f3P + lx * f3S * invYZ (ZMod 3) f3S =
      f3R * invYZ (ZMod 3) f3R + lx * f3Q * invYZ (ZMod 3) f3Q + lx := by
  apply eq_of_mul_xyz_pow 3
  have h1 : (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 3 *
      (f3P * invYZ (ZMod 3) f3P + lx * f3S * invYZ (ZMod 3) f3S) =
      lx ^ 3 * ly ^ 2 * lz * (lz * f3P) * ((ly * lz) * invYZ (ZMod 3) f3P) +
        lx ^ 2 * ly * lz * ((lx * ly * lz) * f3S) * ((lx * ly * lz) * invYZ (ZMod 3) f3S) := by
    ring
  have h2 : (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 3 *
      (f3R * invYZ (ZMod 3) f3R + lx * f3Q * invYZ (ZMod 3) f3Q + lx) =
      lx ^ 3 * ly * lz * ((ly * lz) * f3R) * ((ly * lz) * invYZ (ZMod 3) f3R) +
        lx ^ 2 * ly ^ 2 * lz * ((lx * ly * lz) * f3Q) * ((lx * lz) * invYZ (ZMod 3) f3Q) +
        lx ^ 4 * ly ^ 3 * lz ^ 3 := by
    ring
  rw [h1, h2, lz_mul_f3P, ly_lz_mul_invYZ_f3P, lx_ly_lz_mul_f3S, lx_ly_lz_mul_invYZ_f3S,
    ly_lz_mul_f3R, ly_lz_mul_invYZ_f3R, lx_ly_lz_mul_f3Q, lx_lz_mul_invYZ_f3Q]
  calc (lx ^ 3 * ly ^ 2 * lz * ((1 + lx) * (1 + ly) * (1 - lz ^ 2)) *
        ((1 + lx) * (ly + 1) * (lz ^ 2 - 1)) +
        lx ^ 2 * ly * lz * (-lx * ly * lz ^ 2 +
          (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (1 - lz)) *
          (-lx * ly + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (lz ^ 2 - lz)) :
          LaurentPoly3 (ZMod 3))
      = lx ^ 3 * ly * lz * ((ly + 1) * (lx + ly) * (lz ^ 2 - lz) +
            ly * (1 + lx) * (lz ^ 2 - 1)) *
          ((1 + ly) * (lx * ly + 1) * (1 - lz) + ly * (1 + lx) * (1 - lz ^ 2)) +
          lx ^ 2 * ly ^ 2 * lz * ((1 + lx) * (ly + lx) * (lz - 1) +
            lx * (ly + 1) * (lz ^ 2 - 1)) *
            ((1 + lx) * (1 + lx * ly) * (lz - lz ^ 2) + lx * (1 + ly) * (1 - lz ^ 2)) +
          lx ^ 4 * ly ^ 3 * lz ^ 3 +
          3 * (lx ^ 3 * ly ^ 2 * lz * (1 - lz) ^ 2 *
            (lz * (ly + lx + lx * ly ^ 2 + lx ^ 2 * ly) + lx * ly * (1 + lz) ^ 2)) := by ring
    _ = _ := by rw [three_eq_zero_laurentPoly3]; ring

private lemma f3_gardam_eq2 :
    f3P * invYZ (ZMod 3) f3S + ly * lz * invYZ (ZMod 3) f3P * f3S =
      f3R * invYZ (ZMod 3) f3Q + ly * lz * f3Q * invYZ (ZMod 3) f3R := by
  apply eq_of_mul_xyz_pow 3
  have h1 : (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 3 *
      (f3P * invYZ (ZMod 3) f3S + ly * lz * invYZ (ZMod 3) f3P * f3S) =
      lx ^ 2 * ly ^ 2 * lz * (lz * f3P) * ((lx * ly * lz) * invYZ (ZMod 3) f3S) +
        lx ^ 2 * ly ^ 2 * lz ^ 2 * ((ly * lz) * invYZ (ZMod 3) f3P) *
          ((lx * ly * lz) * f3S) := by
    ring
  have h2 : (lx * ly * lz : LaurentPoly3 (ZMod 3)) ^ 3 *
      (f3R * invYZ (ZMod 3) f3Q + ly * lz * f3Q * invYZ (ZMod 3) f3R) =
      lx ^ 2 * ly ^ 2 * lz * ((ly * lz) * f3R) * ((lx * lz) * invYZ (ZMod 3) f3Q) +
        lx ^ 2 * ly ^ 2 * lz ^ 2 * ((lx * ly * lz) * f3Q) *
          ((ly * lz) * invYZ (ZMod 3) f3R) := by
    ring
  rw [h1, h2, lz_mul_f3P, lx_ly_lz_mul_invYZ_f3S, ly_lz_mul_invYZ_f3P, lx_ly_lz_mul_f3S,
    ly_lz_mul_f3R, lx_lz_mul_invYZ_f3Q, lx_ly_lz_mul_f3Q, ly_lz_mul_invYZ_f3R]
  calc (lx ^ 2 * ly ^ 2 * lz * ((1 + lx) * (1 + ly) * (1 - lz ^ 2)) *
        (-lx * ly + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (lz ^ 2 - lz)) +
        lx ^ 2 * ly ^ 2 * lz ^ 2 * ((1 + lx) * (ly + 1) * (lz ^ 2 - 1)) *
          (-lx * ly * lz ^ 2 + (lx * ly + lx ^ 2 * ly + ly + lx + lx * ly ^ 2) * (1 - lz)) :
          LaurentPoly3 (ZMod 3))
      = lx ^ 2 * ly ^ 2 * lz * ((ly + 1) * (lx + ly) * (lz ^ 2 - lz) +
            ly * (1 + lx) * (lz ^ 2 - 1)) *
          ((1 + lx) * (1 + lx * ly) * (lz - lz ^ 2) + lx * (1 + ly) * (1 - lz ^ 2)) +
          lx ^ 2 * ly ^ 2 * lz ^ 2 * ((1 + lx) * (ly + lx) * (lz - 1) +
            lx * (ly + 1) * (lz ^ 2 - 1)) *
            ((1 + ly) * (lx * ly + 1) * (1 - lz) + ly * (1 + lx) * (1 - lz ^ 2)) +
          3 * (lx ^ 3 * ly ^ 3 * lz ^ 2 * (1 + lx) * (1 + ly) * (1 - lz) ^ 2 * (1 + lz)) := by
        ring
    _ = _ := by rw [three_eq_zero_laurentPoly3]; ring

/-! ### Non-vanishing and main counterexample theorem -/

private lemma ne_zero_of_coeff {R : Type*} [Semiring R] {f : LaurentPoly3 R} (i j k : ℤ)
    (h : f.coeff (Multiplicative.ofAdd (i, j, k)) ≠ 0) : f ≠ 0 := by
  intro hf
  rw [hf] at h
  simp at h

private lemma f3P_ne_zero : (f3P : LaurentPoly3 (ZMod 3)) ≠ 0 := by
  refine ne_zero_of_coeff 0 0 (-1) ?_
  have hexp : f3P =
      monom3 0 0 (-1) 1 - monom3 0 0 1 1 + monom3 0 1 (-1) 1 - monom3 0 1 1 1 +
      monom3 1 0 (-1) 1 - monom3 1 0 1 1 + monom3 1 1 (-1) 1 - monom3 1 1 1 1 := by
    simp only [f3P_def, lx_def, ly_def, lz_def, lzInv_def, one_eq_monom3, add_mul, mul_add,
      mul_sub, monom3_mul, mul_one, add_zero, zero_add]
    ring
  rw [hexp]
  simp [coeff_monom3]

private lemma f3S_ne_zero : (f3S : LaurentPoly3 (ZMod 3)) ≠ 0 := by
  refine ne_zero_of_coeff 1 0 (-1) ?_
  have hexp : f3S =
      -monom3 0 0 1 1 + (monom3 0 0 (-1) 1 - monom3 0 0 0 1) +
      (monom3 1 0 (-1) 1 - monom3 1 0 0 1) + (monom3 (-1) 0 (-1) 1 - monom3 (-1) 0 0 1) +
      (monom3 0 1 (-1) 1 - monom3 0 1 0 1) + (monom3 0 (-1) (-1) 1 - monom3 0 (-1) 0 1) := by
    simp only [f3S_def, lx_def, ly_def, lxInv_def, lyInv_def, lz_def, lzInv_def, one_eq_monom3,
      add_mul, mul_sub, monom3_mul, mul_one, add_zero, zero_add]
    ring
  rw [hexp]
  simp [coeff_monom3]

/-- Murray's two counterexamples in `F₃[P]`: both `p + qa + rb + sab` and `p + q_x a + r_y b + sab`
are distinct non-trivial units in `MonoidAlgebra (ZMod 3) P`. -/
theorem murray_f3_counterexamples :
    IsUnit f3Unit₁ ∧ ¬ IsTrivialUnit f3Unit₁ ∧
    IsUnit f3Unit₂ ∧ ¬ IsTrivialUnit f3Unit₂ ∧
    f3Unit₁ ≠ f3Unit₂ := by
  obtain ⟨hqx_xy, hry_xy, heq₁', heq₂'⟩ :=
    qr_swap_xy_gardam invX_f3P invX_f3S invXY_f3Q invXY_f3R rfl rfl
      f3_gardam_eq1.symm f3_gardam_eq2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [f3Unit₁_def]
    exact isUnit_quadElem_of_gardam_eqs invXY_f3P invXY_f3Q invXY_f3R invXY_f3S
      f3_gardam_eq1 f3_gardam_eq2
  · rw [f3Unit₁_def]
    exact not_isTrivialUnit_quadElem f3P_ne_zero f3S_ne_zero
  · rw [f3Unit₂_def]
    exact isUnit_quadElem_of_gardam_eqs invXY_f3P hqx_xy hry_xy invXY_f3S
      heq₁'.symm heq₂'.symm
  · rw [f3Unit₂_def]
    exact not_isTrivialUnit_quadElem f3P_ne_zero f3S_ne_zero
  · intro h
    rw [f3Unit₁_def, f3Unit₂_def, quadElem_inj_iff] at h
    have hq_exp : f3Q =
        (monom3 (-1) 0 0 1 - monom3 (-1) 0 (-1) 1) + (monom3 0 (-1) 0 1 - monom3 0 (-1) (-1) 1) +
        (monom3 0 0 0 1 - monom3 0 0 (-1) 1) + (monom3 1 (-1) 0 1 - monom3 1 (-1) (-1) 1) +
        (monom3 0 0 1 1 - monom3 0 0 (-1) 1) + (monom3 0 (-1) 1 1 - monom3 0 (-1) (-1) 1) := by
      simp only [f3Q_def, lx_def, lxInv_def, lyInv_def, lz_def, lzInv_def, one_eq_monom3,
        add_mul, mul_add, mul_sub, monom3_mul, mul_one, add_zero, zero_add]
      abel
    have hqx_exp : invX (ZMod 3) f3Q =
        (monom3 1 0 0 1 - monom3 1 0 (-1) 1) + (monom3 0 (-1) 0 1 - monom3 0 (-1) (-1) 1) +
        (monom3 0 0 0 1 - monom3 0 0 (-1) 1) + (monom3 (-1) (-1) 0 1 - monom3 (-1) (-1) (-1) 1) +
        (monom3 0 0 1 1 - monom3 0 0 (-1) 1) + (monom3 0 (-1) 1 1 - monom3 0 (-1) (-1) 1) := by
      rw [hq_exp]
      simp only [map_add, map_sub, invX_monom3]
      abel
    have hc := congrArg (fun u : LaurentPoly3 (ZMod 3) ↦ u.coeff (Multiplicative.ofAdd (1, 0, 0)))
      h.2.1
    change f3Q.coeff (Multiplicative.ofAdd (1, 0, 0)) =
      (invX (ZMod 3) f3Q).coeff (Multiplicative.ofAdd (1, 0, 0)) at hc
    rw [hqx_exp, hq_exp] at hc
    simp [coeff_monom3] at hc

/-- Kaplansky's unit conjecture fails for `K = ZMod 3` and `G = P`. -/
theorem not_unitConjecture_zmod_three : ¬ UnitConjecture (ZMod 3) P := by
  intro h
  exact murray_f3_counterexamples.2.1 (h f3Unit₁ murray_f3_counterexamples.1)

end Papers.arxiv_2106_02147
