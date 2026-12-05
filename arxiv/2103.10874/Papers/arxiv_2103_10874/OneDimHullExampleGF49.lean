module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqin Qian, Xiwang Cao, Wei Lu, Patrick
   Sole, "A new method for constructing linear codes with small hulls", arXiv:2103.10874 (v1),
   https://arxiv.org/abs/2103.10874. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CodeConstruction
public import Papers.arxiv_2103_10874.LCDConstructions
public import Papers.arxiv_2103_10874.OneDimHull
public import Papers.arxiv_2103_10874.OneDimHullExampleGF4
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.ComputeDegree
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Concrete One-Dimensional Hull Code Example over $\mathbb{F}_{49}$

This module formalizes Section 5.2, Example 5.4 of Qian, Cao, Lu, and Solé
(`arXiv:2103.10874v1`), constructing the $[18, 9, 8]_{49}$ linear code with one-dimensional
Euclidean hull for $r = 3, m = 2, N = 8, p = 7, q = 49$ together with its explicit $9 \times 9$
symmetric parity matrix, minimum Hamming distance $8$, and $[18, 1, 18]_{49}$ quasi-cyclic hull.

## Main declarations

- `Papers.arxiv_2103_10874.example54ParityMatrix`,
  `Papers.arxiv_2103_10874.example54Equiv`,
  `Papers.arxiv_2103_10874.example_5_4_matrix`,
  `Papers.arxiv_2103_10874.example_5_4`,
  `Papers.arxiv_2103_10874.exists_example_5_4`:
  $[18, 9, 8]_{49}$ one-dimensional hull code and $[18, 1, 18]_{49}$ hull
  ($r = 3, m = 2, N = 8, p = 7, q = 49$).

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 5.2, Example 5.4: `example54ParityMatrix`, `example54Equiv`,
  `example_5_4_matrix`, `example_5_4`, `exists_example_5_4`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2103_10874

local instance instFactPrimeThreeGF49 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSevenGF49 : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Local `Fintype` instance on `GaloisField p n`. -/
local instance instFintypeGaloisFieldGF49 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) := Fintype.ofFinite _
/-- Local classical `DecidableEq` instance on `GaloisField p n`. -/
local instance instDecidableEqGaloisFieldGF49 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DecidableEq (GaloisField p n) := Classical.decEq _

/-!
### Parity Matrix, Field Ordering, and Coordinate Tables for Example 5.4
-/

/-- Explicit `9 × 9` symmetric parity matrix `P` over `GaloisField 7 2` for Example 5.4. -/
def example54ParityMatrix (β : (GaloisField 7 2)ˣ) :
    Matrix (Fin 9) (Fin 9) (GaloisField 7 2) :=
  let b (e : ℕ) : GaloisField 7 2 := ((β ^ e : (GaloisField 7 2)ˣ) : GaloisField 7 2)
  Matrix.of
    ![![b 12, b 42, b 6, b 30, 1, b 36, b 18, b 12, 6],
      ![b 18, b 12, 1, b 12, b 36, b 6, b 42, 6, b 30],
      ![b 30, 6, b 12, b 6, b 18, b 42, b 12, 1, b 36],
      ![b 6, b 36, b 30, b 12, b 12, 6, 1, b 18, b 42],
      ![6, b 12, b 42, b 36, b 12, b 18, b 30, b 6, 1],
      ![b 12, b 30, b 18, 1, b 42, b 12, 6, b 36, b 6],
      ![b 42, b 18, b 36, 6, b 6, 1, b 12, b 30, b 12],
      ![b 36, 1, 6, b 42, b 30, b 12, b 6, b 12, b 18],
      ![1, b 6, b 12, b 18, 6, b 30, b 36, b 42, b 12]]

/-- Coordinate bijection `Fin 9 ≃ GaloisField 3 2` ordered as
`(0, α ^ 7, α, α ^ 5, 1, α ^ 6, α ^ 3, α ^ 2, α ^ 4)`. -/
def example54Equiv (α : (GaloisField 3 2)ˣ) (hα : IsPrimitiveRoot α (9 - 1)) :
    Fin 9 ≃ GaloisField 3 2 := by
  let p (e : ℕ) : GaloisField 3 2 := ((α ^ e : (GaloisField 3 2)ˣ) : GaloisField 3 2)
  let f : Fin 9 → GaloisField 3 2 := ![0, p 7, p 1, p 5, p 0, p 6, p 3, p 2, p 4]
  have hp_inj : ∀ e₁ e₂ : ℕ, e₁ < 8 → e₂ < 8 → p e₁ = p e₂ → e₁ = e₂ := fun e₁ e₂ h1 h2 h ↦
    hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr h1))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr h2)) (Units.ext h)
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals
      first
      | exact absurd hij.symm (Units.ne_zero _)
      | exact absurd hij (Units.ne_zero _)
      | exact absurd (hp_inj _ _ (by decide) (by decide) hij) (by decide)
  have hcard9 : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard9]⟩)

private lemma gf49_quad_props {β : (GaloisField 7 2)ˣ} (hβ : IsPrimitiveRoot β (49 - 1))
    (hconway : (β : GaloisField 7 2) ^ 2 + 6 * (β : GaloisField 7 2) + 3 = 0) :
    (β : GaloisField 7 2) ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) +
        ZMod.castHom dvd_rfl (GaloisField 7 2) (1 : ZMod 7) * (β : GaloisField 7 2) ∧
      ∀ z : ZMod 7,
        (β : GaloisField 7 2) ≠ ZMod.castHom dvd_rfl (GaloisField 7 2) z := by
  have h7 : (7 : GaloisField 7 2) = 0 := CharP.cast_eq_zero _ 7
  have hsq : (β : GaloisField 7 2) ^ 2 = (β : GaloisField 7 2) + 4 := by
    linear_combination hconway - ((β : GaloisField 7 2) + 1) * h7
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have h4 : ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) = 4 := by
      simp only [map_ofNat]
    rw [h4, map_one, one_mul, add_comm]
    exact hsq
  · fin_cases z
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) 0 at hz
      rw [map_zero] at hz
      exact Units.ne_zero β hz
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) 1 at hz
      rw [map_one] at hz
      exact hβ.ne_one (by decide) (Units.ext hz)
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) (2 : ZMod 7) at hz
      rw [map_ofNat] at hz
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide : 3 < 49 - 1)
        (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hz]
          linear_combination h7))
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) (3 : ZMod 7) at hz
      rw [map_ofNat] at hz
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 6 ≠ 0) (by decide : 6 < 49 - 1)
        (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hz]
          linear_combination 104 * h7))
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) at hz
      rw [map_ofNat] at hz
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide : 3 < 49 - 1)
        (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hz]
          linear_combination 9 * h7))
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) (5 : ZMod 7) at hz
      rw [map_ofNat] at hz
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 6 ≠ 0) (by decide : 6 < 49 - 1)
        (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hz]
          linear_combination 2232 * h7))
    · change (β : GaloisField 7 2) = ZMod.castHom dvd_rfl (GaloisField 7 2) (6 : ZMod 7) at hz
      rw [map_ofNat] at hz
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide : 2 < 49 - 1)
        (Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one, hz]
          linear_combination 5 * h7))

private def gf49PowCoords : Fin 48 → ZMod 7 × ZMod 7 :=
  ![(1, 0), (0, 1), (4, 1), (4, 5), (6, 2), (1, 1), (4, 2), (1, 6),
    (3, 0), (0, 3), (5, 3), (5, 1), (4, 6), (3, 3), (5, 6), (3, 4),
    (2, 0), (0, 2), (1, 2), (1, 3), (5, 4), (2, 2), (1, 4), (2, 5),
    (6, 0), (0, 6), (3, 6), (3, 2), (1, 5), (6, 6), (3, 5), (6, 1),
    (4, 0), (0, 4), (2, 4), (2, 6), (3, 1), (4, 4), (2, 1), (4, 3),
    (5, 0), (0, 5), (6, 5), (6, 4), (2, 3), (5, 5), (6, 3), (5, 2)]

private lemma gf49PowCoords_val (e : Fin 48) :
    gf49PowCoords e = Nat.iterate (quadMul 4 1 (0, 1)) e.val (1, 0) := by
  fin_cases e <;> decide

private lemma quadEval_iterate_gf49 {β : (GaloisField 7 2)ˣ}
    (hsq : (β : GaloisField 7 2) ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) +
        ZMod.castHom dvd_rfl (GaloisField 7 2) (1 : ZMod 7) * (β : GaloisField 7 2))
    (k : ℕ) :
    quadEval (β : GaloisField 7 2) (Nat.iterate (quadMul 4 1 (0, 1)) k (1, 0)) =
      (β : GaloisField 7 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', quadEval_mul hsq, ih, quadEval_zero_one, pow_succ']

private lemma quadEval_gf49PowCoords {β : (GaloisField 7 2)ˣ}
    (hsq : (β : GaloisField 7 2) ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) +
        ZMod.castHom dvd_rfl (GaloisField 7 2) (1 : ZMod 7) * (β : GaloisField 7 2))
    (e : Fin 48) :
    quadEval (β : GaloisField 7 2) (gf49PowCoords e) = (β : GaloisField 7 2) ^ e.val := by
  rw [gf49PowCoords_val, quadEval_iterate_gf49 hsq]

private def ex54PMat : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7) :=
  let c := gf49PowCoords
  Matrix.of
    ![![c 12, c 42, c 6, c 30, c 0, c 36, c 18, c 12, c 24],
      ![c 18, c 12, c 0, c 12, c 36, c 6, c 42, c 24, c 30],
      ![c 30, c 24, c 12, c 6, c 18, c 42, c 12, c 0, c 36],
      ![c 6, c 36, c 30, c 12, c 12, c 24, c 0, c 18, c 42],
      ![c 24, c 12, c 42, c 36, c 12, c 18, c 30, c 6, c 0],
      ![c 12, c 30, c 18, c 0, c 42, c 12, c 24, c 36, c 6],
      ![c 42, c 18, c 36, c 24, c 6, c 0, c 12, c 30, c 12],
      ![c 36, c 0, c 24, c 42, c 30, c 12, c 6, c 12, c 18],
      ![c 0, c 6, c 12, c 18, c 24, c 30, c 36, c 42, c 12]]

private def ex54QMat : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7) :=
  let c := gf49PowCoords
  Matrix.of
    ![![c 44, c 16, c 41, c 19, c 11, c 3, c 23, c 0, (0, 0)],
      ![c 23, c 44, c 11, c 0, c 3, c 41, c 16, (0, 0), c 19],
      ![c 19, (0, 0), c 44, c 41, c 23, c 16, c 0, c 11, c 3],
      ![c 41, c 3, c 19, c 44, c 0, (0, 0), c 11, c 23, c 16],
      ![(0, 0), c 0, c 16, c 3, c 44, c 23, c 19, c 41, c 11],
      ![c 0, c 19, c 23, c 11, c 16, c 44, (0, 0), c 3, c 41],
      ![c 16, c 23, c 3, (0, 0), c 41, c 11, c 44, c 19, c 0],
      ![c 3, c 11, (0, 0), c 16, c 19, c 0, c 41, c 44, c 23],
      ![c 11, c 41, c 0, c 23, (0, 0), c 19, c 3, c 16, c 44]]

private lemma example54ParityMatrix_eq_map (β : (GaloisField 7 2)ˣ)
    (hβ : IsPrimitiveRoot β (49 - 1))
    (hconway : (β : GaloisField 7 2) ^ 2 + 6 * (β : GaloisField 7 2) + 3 = 0) :
    example54ParityMatrix β = ex54PMat.map (quadEval (β : GaloisField 7 2)) := by
  have hsq := (gf49_quad_props hβ hconway).1
  have h7 : (7 : GaloisField 7 2) = 0 := CharP.cast_eq_zero _ 7
  have h24 : (β : GaloisField 7 2) ^ 24 = 6 := by
    have h48 : (β : GaloisField 7 2) ^ 48 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
    have hne : (β : GaloisField 7 2) ^ 24 ≠ 1 := fun h ↦
      hβ.pow_ne_one_of_pos_of_lt (by decide : 24 ≠ 0) (by decide : 24 < 49 - 1)
        (Units.ext (by simpa using h))
    have hm1 : (β : GaloisField 7 2) ^ 24 = -1 :=
      eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (by linear_combination h48 :
          ((β : GaloisField 7 2) ^ 24 - 1) * ((β : GaloisField 7 2) ^ 24 + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hne))
    linear_combination hm1 - h7
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example54ParityMatrix, ex54PMat, quadEval_gf49PowCoords hsq, h24]

private def qAdd7 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + y.1) % 7, (x.2 + y.2) % 7)

private def qSub7 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + (7 - y.1)) % 7, (x.2 + (7 - y.2)) % 7)

private def qMul7 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 4 * x.2 * y.2) % 7, (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) % 7)

private def qDet2_7 (x₁ y₂ y₁ x₂ : ℕ × ℕ) : ℕ × ℕ :=
  qSub7 (qMul7 x₁ y₂) (qMul7 y₁ x₂)

private def toNatPair7 (x : ZMod 7 × ZMod 7) : ℕ × ℕ :=
  (x.1.val, x.2.val)

private lemma toNatPair7_zero : toNatPair7 (0, 0) = (0, 0) := rfl

private lemma toNatPair7_eq_iff (x y : ZMod 7 × ZMod 7) :
    toNatPair7 x = toNatPair7 y ↔ x = y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [toNatPair7, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1, Fin.ext h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩

private lemma zmod7_val_sub (a b : ZMod 7) :
    (a - b).val = (a.val + (7 - b.val)) % 7 := by
  revert a b
  decide

private lemma toNatPair7_add (x y : ZMod 7 × ZMod 7) :
    toNatPair7 (quadAdd x y) = qAdd7 (toNatPair7 x) (toNatPair7 y) := by
  change ((x.1 + y.1).val, (x.2 + y.2).val) =
    ((x.1.val + y.1.val) % 7, (x.2.val + y.2.val) % 7)
  simp [ZMod.val_add]

private lemma toNatPair7_sub (x y : ZMod 7 × ZMod 7) :
    toNatPair7 (quadSub x y) = qSub7 (toNatPair7 x) (toNatPair7 y) := by
  simp [toNatPair7, qSub7, zmod7_val_sub]

private lemma toNatPair7_mul (x y : ZMod 7 × ZMod 7) :
    toNatPair7 (quadMul 4 1 x y) = qMul7 (toNatPair7 x) (toNatPair7 y) := by
  have h4 : (4 : ZMod 7).val = 4 := rfl
  change ((x.1 * y.1 + 4 * x.2 * y.2).val, (x.1 * y.2 + x.2 * y.1 + 1 * x.2 * y.2).val) =
    ((x.1.val * y.1.val + 4 * x.2.val * y.2.val) % 7,
      (x.1.val * y.2.val + x.2.val * y.1.val + x.2.val * y.2.val) % 7)
  simp only [one_mul, Prod.mk.injEq, ZMod.val_add, ZMod.val_mul, h4]
  constructor <;> simp [Nat.add_mod, Nat.mul_mod]

private def fin9Get {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) (i : Fin 9) : α :=
  if i.val < 4 then
    if i.val < 2 then if i.val == 0 then a0 else a1
    else if i.val == 2 then a2 else a3
  else
    if i.val < 6 then if i.val == 4 then a4 else a5
    else if i.val < 8 then if i.val == 6 then a6 else a7
    else a8

private def ex54PFin : Fin 9 → Fin 9 → ℕ × ℕ :=
  fin9Get
    (fin9Get (4, 6) (6, 5) (4, 2) (3, 5) (1, 0) (3, 1) (1, 2) (4, 6) (6, 0))
    (fin9Get (1, 2) (4, 6) (1, 0) (4, 6) (3, 1) (4, 2) (6, 5) (6, 0) (3, 5))
    (fin9Get (3, 5) (6, 0) (4, 6) (4, 2) (1, 2) (6, 5) (4, 6) (1, 0) (3, 1))
    (fin9Get (4, 2) (3, 1) (3, 5) (4, 6) (4, 6) (6, 0) (1, 0) (1, 2) (6, 5))
    (fin9Get (6, 0) (4, 6) (6, 5) (3, 1) (4, 6) (1, 2) (3, 5) (4, 2) (1, 0))
    (fin9Get (4, 6) (3, 5) (1, 2) (1, 0) (6, 5) (4, 6) (6, 0) (3, 1) (4, 2))
    (fin9Get (6, 5) (1, 2) (3, 1) (6, 0) (4, 2) (1, 0) (4, 6) (3, 5) (4, 6))
    (fin9Get (3, 1) (1, 0) (6, 0) (6, 5) (3, 5) (4, 6) (4, 2) (4, 6) (1, 2))
    (fin9Get (1, 0) (4, 2) (4, 6) (1, 2) (6, 0) (3, 5) (3, 1) (6, 5) (4, 6))

private def ex54QFin : Fin 9 → Fin 9 → ℕ × ℕ :=
  fin9Get
    (fin9Get (2, 3) (2, 0) (0, 5) (1, 3) (5, 1) (4, 5) (2, 5) (1, 0) (0, 0))
    (fin9Get (2, 5) (2, 3) (5, 1) (1, 0) (4, 5) (0, 5) (2, 0) (0, 0) (1, 3))
    (fin9Get (1, 3) (0, 0) (2, 3) (0, 5) (2, 5) (2, 0) (1, 0) (5, 1) (4, 5))
    (fin9Get (0, 5) (4, 5) (1, 3) (2, 3) (1, 0) (0, 0) (5, 1) (2, 5) (2, 0))
    (fin9Get (0, 0) (1, 0) (2, 0) (4, 5) (2, 3) (2, 5) (1, 3) (0, 5) (5, 1))
    (fin9Get (1, 0) (1, 3) (2, 5) (5, 1) (2, 0) (2, 3) (0, 0) (4, 5) (0, 5))
    (fin9Get (2, 0) (2, 5) (4, 5) (0, 0) (0, 5) (5, 1) (2, 3) (1, 3) (1, 0))
    (fin9Get (4, 5) (5, 1) (0, 0) (2, 0) (1, 3) (1, 0) (0, 5) (2, 3) (2, 5))
    (fin9Get (5, 1) (0, 5) (1, 0) (2, 5) (0, 0) (1, 3) (4, 5) (2, 0) (2, 3))

private lemma toNatPair7_ex54PMat :
    ∀ i j : Fin 9, toNatPair7 (ex54PMat i j) = ex54PFin i j := by
  decide

private lemma toNatPair7_ex54QMat :
    ∀ i j : Fin 9, toNatPair7 (ex54QMat i j) = ex54QFin i j := by
  decide

private def allFinGo (n : ℕ) (p : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinGo n p k (Nat.le_of_succ_le hk)

private def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  allFinGo n p n le_rfl

private lemma allFin_eq_true {n : ℕ} {p : Fin n → Bool} (h : allFin n p = true) :
    ∀ j : Fin n, p j = true := by
  have go_spec : ∀ (k : ℕ) (hk : k ≤ n),
      allFinGo n p k hk = true → ∀ j : Fin n, j.val < k → p j = true := by
    intro k
    induction k with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro hk hgo j hjk
      dsimp only [allFinGo] at hgo
      rw [Bool.and_eq_true] at hgo
      rcases (by omega : j.val = k ∨ j.val < k) with hjeq | hjlt
      · rw [show j = ⟨k, hk⟩ from Fin.ext hjeq]; exact hgo.1
      · exact ih (Nat.le_of_succ_le hk) hgo.2 j hjlt
  exact fun j ↦ go_spec n le_rfl h j j.isLt

private def allFinFromGo (n a : ℕ) (p : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    if a < k then p ⟨k, hk⟩ && allFinFromGo n a p k (Nat.le_of_succ_le hk)
    else true

private def allFinFrom (n a : ℕ) (p : Fin n → Bool) : Bool :=
  allFinFromGo n a p n le_rfl

private lemma allFinFrom_eq_true {n a : ℕ} {p : Fin n → Bool} (h : allFinFrom n a p = true) :
    ∀ j : Fin n, a < j.val → p j = true := by
  have go_spec : ∀ (k : ℕ) (hk : k ≤ n),
      allFinFromGo n a p k hk = true → ∀ j : Fin n, a < j.val → j.val < k → p j = true := by
    intro k
    induction k with
    | zero => intro _ _ j _ hj0; omega
    | succ k ih =>
      intro hk hgo j haj hjk
      dsimp only [allFinFromGo] at hgo
      split_ifs at hgo with hak
      · rw [Bool.and_eq_true] at hgo
        rcases (by omega : j.val = k ∨ j.val < k) with hjeq | hjlt
        · rw [show j = ⟨k, hk⟩ from Fin.ext hjeq]; exact hgo.1
        · exact ih (Nat.le_of_succ_le hk) hgo.2 j haj hjlt
      · omega
  exact fun j haj ↦ go_spec n le_rfl h j haj j.isLt

private def countFinGo (n : ℕ) (p : Fin n → Bool) : (k : ℕ) → k ≤ n → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    countFinGo n p k (Nat.le_of_succ_le hk) (if p ⟨k, hk⟩ then acc + 1 else acc)

private def countFin (n : ℕ) (p : Fin n → Bool) : ℕ :=
  countFinGo n p n le_rfl 0

private lemma countFin_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ p j = true).card = countFin n p := by
  have go_spec : ∀ (k : ℕ) (hk : k ≤ n) (acc : ℕ),
      countFinGo n p k hk acc =
        acc + (Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ p j = true).card := by
    intro k
    induction k with
    | zero =>
      intro hk acc
      have hempty : (Finset.univ.filter fun j : Fin n ↦ j.val < 0 ∧ p j = true) = ∅ := by
        ext j; simp
      rw [countFinGo, hempty, Finset.card_empty, add_zero]
    | succ k ih =>
      intro hk acc
      dsimp only [countFinGo]
      rw [ih (Nat.le_of_succ_le hk)]
      have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.val < k + 1 ∧ p j = true) =
          if p ⟨k, hk⟩ = true then
            insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ p j = true)
          else Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ p j = true := by
        split_ifs with hp
        · ext j
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hjk, hpj⟩
            rcases (by omega : j.val = k ∨ j.val < k) with hjeq | hjlt
            · left; exact Fin.ext hjeq
            · right; exact ⟨hjlt, hpj⟩
          · rintro (rfl | ⟨hjlt, hpj⟩)
            · exact ⟨Nat.lt_succ_self k, hp⟩
            · exact ⟨Nat.lt_succ_of_lt hjlt, hpj⟩
        · ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hjk, hpj⟩
            rcases (by omega : j.val = k ∨ j.val < k) with hjeq | hjlt
            · exfalso; exact hp ((congrArg p (Fin.ext hjeq)).symm.trans hpj)
            · exact ⟨hjlt, hpj⟩
          · rintro ⟨hjlt, hpj⟩
            exact ⟨Nat.lt_succ_of_lt hjlt, hpj⟩
      rw [hsplit]
      split_ifs with hp
      · have hnot : (⟨k, hk⟩ : Fin n) ∉
            Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ p j = true := by
          simp
        rw [Finset.card_insert_of_notMem hnot]
        omega
      · rfl
  have h0 := go_spec n le_rfl 0
  rw [zero_add] at h0
  dsimp only [countFin]
  rw [h0]
  congr 1
  ext j
  simp

private def dot9Fin (A B : Fin 9 → Fin 9 → ℕ × ℕ) (i j : Fin 9) : ℕ × ℕ :=
  let a := A i
  let f := fun k ↦ qMul7 (a k) (B k j)
  qAdd7 (qAdd7 (qAdd7 (qAdd7 (qAdd7 (qAdd7 (qAdd7 (qAdd7 (f 0) (f 1)) (f 2)) (f 3))
    (f 4)) (f 5)) (f 6)) (f 7)) (f 8)

private def checkMulOne7 (A B : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun i ↦
    allFin 9 fun j ↦
      dot9Fin A B i j == if i == j then (1, 0) else (0, 0)

private lemma sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    (∑ k : Fin 9, f k) =
      ((((((((f 0 + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private lemma mul_eq_one_of_checkMulOne7
    (A B : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7))
    (AF BF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hAF : ∀ i j : Fin 9, toNatPair7 (A i j) = AF i j)
    (hBF : ∀ i j : Fin 9, toNatPair7 (B i j) = BF i j)
    (hchk : checkMulOne7 AF BF = true) :
    ∀ i j : Fin 9,
      (∑ k : Fin 9, quadMul 4 1 (A i k) (B k j)) = if i = j then (1, 0) else (0, 0) := by
  intro i j
  have hij := allFin_eq_true (allFin_eq_true hchk i) j
  rw [beq_iff_eq] at hij
  rw [← toNatPair7_eq_iff, sum_fin9]
  change toNatPair7 (quadAdd (quadAdd (quadAdd (quadAdd (quadAdd (quadAdd (quadAdd (quadAdd
    (quadMul 4 1 (A i 0) (B 0 j)) (quadMul 4 1 (A i 1) (B 1 j)))
    (quadMul 4 1 (A i 2) (B 2 j))) (quadMul 4 1 (A i 3) (B 3 j)))
    (quadMul 4 1 (A i 4) (B 4 j))) (quadMul 4 1 (A i 5) (B 5 j)))
    (quadMul 4 1 (A i 6) (B 6 j))) (quadMul 4 1 (A i 7) (B 7 j)))
    (quadMul 4 1 (A i 8) (B 8 j))) = _
  simp only [toNatPair7_add, toNatPair7_mul, hAF, hBF]
  change dot9Fin AF BF i j = _
  rw [hij]
  simp only [beq_iff_eq]
  split_ifs <;> rfl

private def checkZ2_7 (M : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun r1 ↦
    allFinFrom 9 r1.val fun r2 ↦
      Nat.ble (countFin 9 fun k ↦ (M r1 k == (0, 0)) && (M r2 k == (0, 0))) 3

private lemma z2_of_checkZ2_7
    (M : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7)) (MF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hMF : ∀ i j : Fin 9, toNatPair7 (M i j) = MF i j) (hchk : checkZ2_7 MF = true) :
    ∀ r₁ r₂ : Fin 9, r₁ ≠ r₂ →
      (Finset.univ.filter fun k : Fin 9 ↦ M r₁ k = (0, 0) ∧ M r₂ k = (0, 0)).card ≤ 3 := by
  have hlt : ∀ r₁ r₂ : Fin 9, r₁ < r₂ →
      (Finset.univ.filter fun k : Fin 9 ↦ M r₁ k = (0, 0) ∧ M r₂ k = (0, 0)).card ≤ 3 := by
    intro r₁ r₂ hr12
    have hble := allFinFrom_eq_true (allFin_eq_true hchk r₁) r₂ hr12
    rw [Nat.ble_eq, ← countFin_eq_card_filter] at hble
    convert hble using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      ← toNatPair7_zero, ← toNatPair7_eq_iff, hMF]
  intro r₁ r₂ hr12
  rcases lt_or_gt_of_ne hr12 with h | h
  · exact hlt r₁ r₂ h
  · convert hlt r₂ r₁ h using 3
    exact and_comm

private def checkDet2_7 (M : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun r1 ↦
    allFinFrom 9 r1.val fun r2 ↦
      let row1 := M r1
      let row2 := M r2
      allFin 9 fun a ↦
        let m1a := row1 a
        let m2a := row2 a
        if m1a == (0, 0) && m2a == (0, 0) then true
        else Nat.ble (countFin 9 fun k ↦ qMul7 m1a (row2 k) == qMul7 (row1 k) m2a) 3

private lemma quadSub_eq_zero_iff (u v : ZMod 7 × ZMod 7) :
    quadSub u v = (0, 0) ↔ u = v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  simp [sub_eq_zero]

private lemma quadMul_comm7 (x y : ZMod 7 × ZMod 7) :
    quadMul 4 1 x y = quadMul 4 1 y x := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  change (x1 * y1 + 4 * x2 * y2, x1 * y2 + x2 * y1 + 1 * x2 * y2) =
    (y1 * x1 + 4 * y2 * x2, y1 * x2 + y2 * x1 + 1 * y2 * x2)
  simp only [Prod.mk.injEq]
  constructor <;> ring

private lemma det2_of_checkDet2_7
    (M : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7)) (MF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hMF : ∀ i j : Fin 9, toNatPair7 (M i j) = MF i j) (hchk : checkDet2_7 MF = true) :
    ∀ r₁ r₂ a : Fin 9, r₁ ≠ r₂ → (M r₁ a ≠ (0, 0) ∨ M r₂ a ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 9 ↦
        quadSub (quadMul 4 1 (M r₁ a) (M r₂ k))
          (quadMul 4 1 (M r₁ k) (M r₂ a)) = (0, 0)).card ≤ 3 := by
  have hlt : ∀ r₁ r₂ a : Fin 9, r₁ < r₂ → (M r₁ a ≠ (0, 0) ∨ M r₂ a ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 9 ↦
        quadSub (quadMul 4 1 (M r₁ a) (M r₂ k))
          (quadMul 4 1 (M r₁ k) (M r₂ a)) = (0, 0)).card ≤ 3 := by
    intro r₁ r₂ a hr12 ha
    have h12 := allFinFrom_eq_true (allFin_eq_true hchk r₁) r₂ hr12
    have ha' := allFin_eq_true h12 a
    have hne : ¬ (MF r₁ a == (0, 0) && MF r₂ a == (0, 0)) = true := by
      intro hall
      simp only [Bool.and_eq_true, beq_iff_eq, ← hMF, ← toNatPair7_zero,
        toNatPair7_eq_iff] at hall
      rcases ha with h | h
      · exact h hall.1
      · exact h hall.2
    dsimp only at ha'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.ble_eq, ← countFin_eq_card_filter] at ha'
    convert ha' using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, ← hMF,
      ← toNatPair7_mul, toNatPair7_eq_iff, quadSub_eq_zero_iff]
  intro r₁ r₂ a hr12 ha
  rcases lt_or_gt_of_ne hr12 with h | h
  · exact hlt r₁ r₂ a h ha
  · convert hlt r₂ r₁ a h ha.symm using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, quadSub_eq_zero_iff]
    rw [quadMul_comm7 (M r₂ a) (M r₁ k), quadMul_comm7 (M r₂ k) (M r₁ a)]
    exact eq_comm

private def checkZ3_7 (M : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun r1 ↦
    allFinFrom 9 r1.val fun r2 ↦
      allFinFrom 9 r2.val fun r3 ↦
        Nat.ble (countFin 9 fun k ↦
          (M r1 k == (0, 0)) && (M r2 k == (0, 0)) && (M r3 k == (0, 0))) 4

private lemma z3_of_checkZ3_7
    (M : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7)) (MF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hMF : ∀ i j : Fin 9, toNatPair7 (M i j) = MF i j) (hchk : checkZ3_7 MF = true) :
    ∀ r₁ r₂ r₃ : Fin 9, r₁ < r₂ → r₂ < r₃ →
      (Finset.univ.filter fun k : Fin 9 ↦
        M r₁ k = (0, 0) ∧ M r₂ k = (0, 0) ∧ M r₃ k = (0, 0)).card ≤ 4 := by
  intro r₁ r₂ r₃ hr12 hr23
  have hble := allFinFrom_eq_true (allFinFrom_eq_true (allFin_eq_true hchk r₁) r₂ hr12) r₃ hr23
  rw [Nat.ble_eq, ← countFin_eq_card_filter] at hble
  convert hble using 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
    ← toNatPair7_zero, ← toNatPair7_eq_iff, hMF, and_assoc]

private def checkCr1_7 (M : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun r1 ↦
    allFinFrom 9 r1.val fun r2 ↦
      allFinFrom 9 r2.val fun r3 ↦
        let row1 := M r1
        let row2 := M r2
        let row3 := M r3
        allFin 9 fun a ↦
          let m1a := row1 a
          let m2a := row2 a
          let m3a := row3 a
          if m1a == (0, 0) && m2a == (0, 0) && m3a == (0, 0) then true
          else Nat.ble (countFin 9 fun k ↦
            (qMul7 m2a (row3 k) == qMul7 m3a (row2 k)) &&
            (qMul7 m3a (row1 k) == qMul7 m1a (row3 k)) &&
            (qMul7 m1a (row2 k) == qMul7 m2a (row1 k))) 4

private lemma cr1_of_checkCr1_7
    (M : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7)) (MF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hMF : ∀ i j : Fin 9, toNatPair7 (M i j) = MF i j) (hchk : checkCr1_7 MF = true) :
    ∀ r₁ r₂ r₃ a : Fin 9, r₁ < r₂ → r₂ < r₃ →
      (M r₁ a ≠ (0, 0) ∨ M r₂ a ≠ (0, 0) ∨ M r₃ a ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 9 ↦
        quadSub (quadMul 4 1 (M r₂ a) (M r₃ k)) (quadMul 4 1 (M r₃ a) (M r₂ k)) = (0, 0) ∧
        quadSub (quadMul 4 1 (M r₃ a) (M r₁ k)) (quadMul 4 1 (M r₁ a) (M r₃ k)) = (0, 0) ∧
        quadSub (quadMul 4 1 (M r₁ a) (M r₂ k))
          (quadMul 4 1 (M r₂ a) (M r₁ k)) = (0, 0)).card ≤ 4 := by
  intro r₁ r₂ r₃ a hr12 hr23 ha
  have h123 := allFinFrom_eq_true (allFinFrom_eq_true (allFin_eq_true hchk r₁) r₂ hr12) r₃ hr23
  have ha' := allFin_eq_true h123 a
  have hne : ¬ ((MF r₁ a == (0, 0)) && (MF r₂ a == (0, 0)) && (MF r₃ a == (0, 0))) = true := by
    intro hall
    simp only [Bool.and_eq_true, beq_iff_eq, ← hMF, ← toNatPair7_zero,
      toNatPair7_eq_iff] at hall
    rcases ha with h | h | h
    · exact h hall.1.1
    · exact h hall.1.2
    · exact h hall.2
  dsimp only at ha'
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.ble_eq, ← countFin_eq_card_filter] at ha'
  convert ha' using 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
    ← hMF, ← toNatPair7_mul, toNatPair7_eq_iff, quadSub_eq_zero_iff, and_assoc]

private def cr2Zero7 (d1 d2 d3 x y z : ℕ × ℕ) : Bool :=
  ((d1.1 * x.1 + 4 * d1.2 * x.2 + d2.1 * y.1 + 4 * d2.2 * y.2 +
    d3.1 * z.1 + 4 * d3.2 * z.2) % 7 == 0) &&
  ((d1.1 * x.2 + d1.2 * (x.1 + x.2) + d2.1 * y.2 + d2.2 * (y.1 + y.2) +
    d3.1 * z.2 + d3.2 * (z.1 + z.2)) % 7 == 0)

private lemma cr2Zero7_eq_true_iff (d1 d2 d3 x y z : ℕ × ℕ) :
    cr2Zero7 d1 d2 d3 x y z = true ↔
      qAdd7 (qAdd7 (qMul7 d1 x) (qMul7 d2 y)) (qMul7 d3 z) = (0, 0) := by
  simp only [cr2Zero7, qAdd7, qMul7, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq,
    Nat.mod_add_mod, Nat.add_mod_mod]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · convert h1 using 2; ring
  · convert h2 using 2; ring
  · convert h1 using 2; ring
  · convert h2 using 2; ring

private def checkCr2_7 (M : Fin 9 → Fin 9 → ℕ × ℕ) : Bool :=
  allFin 9 fun r1 ↦
    allFinFrom 9 r1.val fun r2 ↦
      allFinFrom 9 r2.val fun r3 ↦
        let row1 := M r1
        let row2 := M r2
        let row3 := M r3
        allFin 9 fun ca ↦
          allFinFrom 9 ca.val fun cb ↦
            let d1 := qDet2_7 (row2 ca) (row3 cb) (row3 ca) (row2 cb)
            let d2 := qDet2_7 (row3 ca) (row1 cb) (row1 ca) (row3 cb)
            let d3 := qDet2_7 (row1 ca) (row2 cb) (row2 ca) (row1 cb)
            if d1 == (0, 0) && d2 == (0, 0) && d3 == (0, 0) then true
            else Nat.ble (countFin 9 fun k ↦ cr2Zero7 d1 d2 d3 (row1 k) (row2 k) (row3 k)) 4

private lemma cr2_of_checkCr2_7
    (M : Matrix (Fin 9) (Fin 9) (ZMod 7 × ZMod 7)) (MF : Fin 9 → Fin 9 → ℕ × ℕ)
    (hMF : ∀ i j : Fin 9, toNatPair7 (M i j) = MF i j) (hchk : checkCr2_7 MF = true) :
    ∀ r₁ r₂ r₃ ca cb : Fin 9, r₁ < r₂ → r₂ < r₃ → ca < cb →
      (quadSub (quadMul 4 1 (M r₂ ca) (M r₃ cb))
        (quadMul 4 1 (M r₃ ca) (M r₂ cb)) ≠ (0, 0) ∨
       quadSub (quadMul 4 1 (M r₃ ca) (M r₁ cb))
        (quadMul 4 1 (M r₁ ca) (M r₃ cb)) ≠ (0, 0) ∨
       quadSub (quadMul 4 1 (M r₁ ca) (M r₂ cb))
        (quadMul 4 1 (M r₂ ca) (M r₁ cb)) ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 9 ↦
        quadAdd (quadAdd
          (quadMul 4 1 (quadSub (quadMul 4 1 (M r₂ ca) (M r₃ cb))
            (quadMul 4 1 (M r₃ ca) (M r₂ cb))) (M r₁ k))
          (quadMul 4 1 (quadSub (quadMul 4 1 (M r₃ ca) (M r₁ cb))
            (quadMul 4 1 (M r₁ ca) (M r₃ cb))) (M r₂ k)))
          (quadMul 4 1 (quadSub (quadMul 4 1 (M r₁ ca) (M r₂ cb))
            (quadMul 4 1 (M r₂ ca) (M r₁ cb))) (M r₃ k)) = (0, 0)).card ≤ 4 := by
  intro r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr
  have h123 := allFinFrom_eq_true (allFinFrom_eq_true (allFin_eq_true hchk r₁) r₂ hr12) r₃ hr23
  have hcb := allFinFrom_eq_true (allFin_eq_true h123 ca) cb hcab
  have hd1 : qDet2_7 (MF r₂ ca) (MF r₃ cb) (MF r₃ ca) (MF r₂ cb) =
      toNatPair7 (quadSub (quadMul 4 1 (M r₂ ca) (M r₃ cb))
        (quadMul 4 1 (M r₃ ca) (M r₂ cb))) := by
    rw [qDet2_7, ← hMF, ← hMF, ← hMF, ← hMF, ← toNatPair7_mul, ← toNatPair7_mul, ← toNatPair7_sub]
  have hd2 : qDet2_7 (MF r₃ ca) (MF r₁ cb) (MF r₁ ca) (MF r₃ cb) =
      toNatPair7 (quadSub (quadMul 4 1 (M r₃ ca) (M r₁ cb))
        (quadMul 4 1 (M r₁ ca) (M r₃ cb))) := by
    rw [qDet2_7, ← hMF, ← hMF, ← hMF, ← hMF, ← toNatPair7_mul, ← toNatPair7_mul, ← toNatPair7_sub]
  have hd3 : qDet2_7 (MF r₁ ca) (MF r₂ cb) (MF r₂ ca) (MF r₁ cb) =
      toNatPair7 (quadSub (quadMul 4 1 (M r₁ ca) (M r₂ cb))
        (quadMul 4 1 (M r₂ ca) (M r₁ cb))) := by
    rw [qDet2_7, ← hMF, ← hMF, ← hMF, ← hMF, ← toNatPair7_mul, ← toNatPair7_mul, ← toNatPair7_sub]
  have hne : ¬ ((qDet2_7 (MF r₂ ca) (MF r₃ cb) (MF r₃ ca) (MF r₂ cb) == (0, 0)) &&
      (qDet2_7 (MF r₃ ca) (MF r₁ cb) (MF r₁ ca) (MF r₃ cb) == (0, 0)) &&
      (qDet2_7 (MF r₁ ca) (MF r₂ cb) (MF r₂ ca) (MF r₁ cb) == (0, 0))) = true := by
    intro hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [hd1, hd2, hd3, ← toNatPair7_zero] at hall
    simp only [toNatPair7_eq_iff] at hall
    rcases hcr with h | h | h
    · exact h hall.1.1
    · exact h hall.1.2
    · exact h hall.2
  dsimp only at hcb
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.ble_eq, ← countFin_eq_card_filter] at hcb
  convert hcb using 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cr2Zero7_eq_true_iff]
  rw [hd1, hd2, hd3, ← hMF, ← hMF, ← hMF, ← toNatPair7_mul, ← toNatPair7_mul, ← toNatPair7_mul,
    ← toNatPair7_add, ← toNatPair7_add, ← toNatPair7_zero, toNatPair7_eq_iff]

private lemma ex54PQ_mul_ok : checkMulOne7 ex54PFin ex54QFin = true := by decide

private lemma ex54P_no0_ok :
    allFin 9 (fun i ↦ allFin 9 (fun j ↦ ex54PFin i j != (0, 0))) = true := by
  decide

private lemma ex54P_det2_ok : checkDet2_7 ex54PFin = true := by decide
private lemma ex54P_cr1_ok : checkCr1_7 ex54PFin = true := by decide
private lemma ex54P_cr2_ok : checkCr2_7 ex54PFin = true := by decide
private lemma ex54Q_z2_ok : checkZ2_7 ex54QFin = true := by decide
private lemma ex54Q_det2_ok : checkDet2_7 ex54QFin = true := by decide
private lemma ex54Q_z3_ok : checkZ3_7 ex54QFin = true := by decide
private lemma ex54Q_cr1_ok : checkCr1_7 ex54QFin = true := by decide
private lemma ex54Q_cr2_ok : checkCr2_7 ex54QFin = true := by decide

private lemma example_5_4_dist_lower (β : (GaloisField 7 2)ˣ)
    (hβ : IsPrimitiveRoot β (49 - 1))
    (hconway : (β : GaloisField 7 2) ^ 2 + 6 * (β : GaloisField 7 2) + 3 = 0) :
    8 ≤ ((Matrix.fromCols (1 : Matrix (Fin 9) (Fin 9) (GaloisField 7 2))
      (example54ParityMatrix β)).generatedBy :
        Set (Fin 9 ⊕ Fin 9 → GaloisField 7 2)).hammingMinDist := by
  obtain ⟨hsq, hnot_base⟩ := gf49_quad_props hβ hconway
  let b : GaloisField 7 2 := β
  let Q : Matrix (Fin 9) (Fin 9) (GaloisField 7 2) := ex54QMat.map (quadEval b)
  change b ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 7 2) (4 : ZMod 7) +
        ZMod.castHom dvd_rfl (GaloisField 7 2) (1 : ZMod 7) * b at hsq
  change ∀ z : ZMod 7, b ≠ ZMod.castHom dvd_rfl (GaloisField 7 2) z at hnot_base
  have hP_eq : example54ParityMatrix β = ex54PMat.map (quadEval b) :=
    example54ParityMatrix_eq_map β hβ hconway
  have hPQ : example54ParityMatrix β * Q = 1 := by
    rw [hP_eq]
    exact quad_matrix_mul_eq_one hsq ex54PMat ex54QMat
      (mul_eq_one_of_checkMulOne7 ex54PMat ex54QMat ex54PFin ex54QFin
        toNatPair7_ex54PMat toNatPair7_ex54QMat ex54PQ_mul_ok)
  have hP_no0 : ∀ i j : Fin 9, ex54PMat i j ≠ (0, 0) := fun i j ↦ by
    have h := allFin_eq_true (allFin_eq_true ex54P_no0_ok i) j
    rw [bne_iff_ne, ← toNatPair7_ex54PMat, ← toNatPair7_zero, ne_eq, toNatPair7_eq_iff] at h
    exact h
  have hP_det2 := det2_of_checkDet2_7 ex54PMat ex54PFin toNatPair7_ex54PMat ex54P_det2_ok
  have hP_cr1 := cr1_of_checkCr1_7 ex54PMat ex54PFin toNatPair7_ex54PMat ex54P_cr1_ok
  have hP_cr2 := cr2_of_checkCr2_7 ex54PMat ex54PFin toNatPair7_ex54PMat ex54P_cr2_ok
  have hQ_z2 := z2_of_checkZ2_7 ex54QMat ex54QFin toNatPair7_ex54QMat ex54Q_z2_ok
  have hQ_det2 := det2_of_checkDet2_7 ex54QMat ex54QFin toNatPair7_ex54QMat ex54Q_det2_ok
  have hQ_z3 := z3_of_checkZ3_7 ex54QMat ex54QFin toNatPair7_ex54QMat ex54Q_z3_ok
  have hQ_cr1 := cr1_of_checkCr1_7 ex54QMat ex54QFin toNatPair7_ex54QMat ex54Q_cr1_ok
  have hQ_cr2 := cr2_of_checkCr2_7 ex54QMat ex54QFin toNatPair7_ex54QMat ex54Q_cr2_ok
  refine le_hammingMinDist_of_invertible_block (example54ParityMatrix β)
    Q hPQ 8 3 (by decide) ?_ ?_
  · intro a ha0 hale
    rw [hP_eq]
    have hpos : 0 < hammingNorm a := Finset.card_pos.mpr
      (let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2 ∨ hammingNorm a = 3) with
      h1 | h2 | h3
    · have h := weight1_ge_of_no_zero (ex54PMat.map (quadEval b))
        (fun i j ↦ by
          rw [Matrix.map_apply, ne_eq, quadEval_eq_zero_iff hnot_base]; exact hP_no0 i j) a h1
      omega
    · have h := weight2_ge_of_det2_bound (ex54PMat.map (quadEval b)) 3
        (fun r₁ r₂ hr12 ↦ by
          have hempty : (Finset.univ.filter fun k : Fin 9 ↦
              (ex54PMat.map (quadEval b)) r₁ k = 0 ∧
              (ex54PMat.map (quadEval b)) r₂ k = 0) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h0'
            rw [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at h0'
            exact absurd h0' (hP_no0 r₁ k)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
        (fun r₁ r₂ col hr12 hcol ↦ by
          have hcol' : ex54PMat r₁ col ≠ (0, 0) ∨ ex54PMat r₂ col ≠ (0, 0) := by
            rcases hcol with h1' | h2'
            · left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
          convert hP_det2 r₁ r₂ col hr12 hcol' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.map_apply]
          rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            quadEval_eq_zero_iff hnot_base]) a h2
      omega
    · have h := weight3_ge_of_cross3_bound (ex54PMat.map (quadEval b)) 4
        (fun r₁ r₂ r₃ hr12 hr23 ↦ by
          have hempty : (Finset.univ.filter fun k : Fin 9 ↦
              (ex54PMat.map (quadEval b)) r₁ k = 0 ∧
              (ex54PMat.map (quadEval b)) r₂ k = 0 ∧
              (ex54PMat.map (quadEval b)) r₃ k = 0) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h0'
            rw [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at h0'
            exact absurd h0' (hP_no0 r₁ k)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
        (fun r₁ r₂ r₃ col hr12 hr23 hcol ↦ by
          have hcol' :
              ex54PMat r₁ col ≠ (0, 0) ∨ ex54PMat r₂ col ≠ (0, 0) ∨ ex54PMat r₃ col ≠ (0, 0) := by
            rcases hcol with h1' | h2' | h3'
            · left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; right; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
          convert hP_cr1 r₁ r₂ r₃ col hr12 hr23 hcol' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.map_apply]
          rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            ← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            ← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            quadEval_eq_zero_iff hnot_base, quadEval_eq_zero_iff hnot_base,
            quadEval_eq_zero_iff hnot_base])
        (fun r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr ↦ by
          have hcr' :
              quadSub (quadMul 4 1 (ex54PMat r₂ ca) (ex54PMat r₃ cb))
                (quadMul 4 1 (ex54PMat r₃ ca) (ex54PMat r₂ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 4 1 (ex54PMat r₃ ca) (ex54PMat r₁ cb))
                (quadMul 4 1 (ex54PMat r₁ ca) (ex54PMat r₃ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 4 1 (ex54PMat r₁ ca) (ex54PMat r₂ cb))
                (quadMul 4 1 (ex54PMat r₂ ca) (ex54PMat r₁ cb)) ≠ (0, 0) := by
            rcases hcr with h1' | h2' | h3'
            · refine Or.inl ?_
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h1'
            · refine Or.inr (Or.inl ?_)
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h2'
            · refine Or.inr (Or.inr ?_)
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h3'
          convert hP_cr2 r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.map_apply]
          simp only [← quadEval_mul hsq, ← quadEval_sub, ← quadEval_add,
            quadEval_eq_zero_iff hnot_base])
        a h3
      omega
  · intro a ha0 hale
    have hpos : 0 < hammingNorm a := Finset.card_pos.mpr
      (let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2 ∨ hammingNorm a = 3) with
      h1 | h2 | h3
    · have hcard1 : (Finset.univ.filter fun i : Fin 9 ↦ a i ≠ 0).card = 1 := h1
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr₀_ne : a r₀ ≠ 0 := by
        have : r₀ ∈ Finset.univ.filter fun i : Fin 9 ↦ a i ≠ 0 :=
          hr₀_eq ▸ Finset.mem_singleton_self r₀
        exact (Finset.mem_filter.mp this).2
      have haQ : ∀ j : Fin 9, (a ᵥ* Q) j = a r₀ * Q r₀ j := fun j ↦ by
        rw [Matrix.vecMul_apply, dotProduct,
          sum_eq_sum_filter_ne_zero a _ (fun i hi ↦ by rw [hi, zero_mul]),
          hr₀_eq, Finset.sum_singleton, Matrix.col_apply]
      have hrow_norm : 8 ≤ (Finset.univ.filter fun j : Fin 9 ↦ ex54QMat r₀ j ≠ (0, 0)).card := by
        fin_cases r₀ <;> decide
      have hcard_eq : (Finset.univ.filter fun j : Fin 9 ↦ (a ᵥ* Q) j ≠ 0) =
          Finset.univ.filter fun j : Fin 9 ↦ ex54QMat r₀ j ≠ (0, 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [haQ j, mul_ne_zero_iff, ne_eq, Q, Matrix.map_apply,
          quadEval_eq_zero_iff hnot_base]
        exact and_iff_right hr₀_ne
      have hnorm : hammingNorm (a ᵥ* Q) =
          (Finset.univ.filter fun j : Fin 9 ↦ ex54QMat r₀ j ≠ (0, 0)).card := by
        rw [hammingNorm, hcard_eq]
      omega
    · have h := weight2_ge_of_det2_bound Q 3
        (fun r₁ r₂ hr12 ↦ by
          convert hQ_z2 r₁ r₂ hr12 using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Q, Matrix.map_apply]
          rw [quadEval_eq_zero_iff hnot_base, quadEval_eq_zero_iff hnot_base])
        (fun r₁ r₂ col hr12 hcol ↦ by
          have hcol' : ex54QMat r₁ col ≠ (0, 0) ∨ ex54QMat r₂ col ≠ (0, 0) := by
            rcases hcol with h1' | h2'
            · left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
          convert hQ_det2 r₁ r₂ col hr12 hcol' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Q, Matrix.map_apply]
          rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            quadEval_eq_zero_iff hnot_base]) a h2
      omega
    · have h := weight3_ge_of_cross3_bound Q 4
        (fun r₁ r₂ r₃ hr12 hr23 ↦ by
          convert hQ_z3 r₁ r₂ r₃ hr12 hr23 using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Q, Matrix.map_apply]
          rw [quadEval_eq_zero_iff hnot_base, quadEval_eq_zero_iff hnot_base,
            quadEval_eq_zero_iff hnot_base])
        (fun r₁ r₂ r₃ col hr12 hr23 hcol ↦ by
          have hcol' :
              ex54QMat r₁ col ≠ (0, 0) ∨ ex54QMat r₂ col ≠ (0, 0) ∨ ex54QMat r₃ col ≠ (0, 0) := by
            rcases hcol with h1' | h2' | h3'
            · left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; left; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
            · right; right; rwa [ne_eq, ← quadEval_eq_zero_iff hnot_base]
          convert hQ_cr1 r₁ r₂ r₃ col hr12 hr23 hcol' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Q, Matrix.map_apply]
          rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            ← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            ← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub,
            quadEval_eq_zero_iff hnot_base, quadEval_eq_zero_iff hnot_base,
            quadEval_eq_zero_iff hnot_base])
        (fun r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr ↦ by
          have hcr' :
              quadSub (quadMul 4 1 (ex54QMat r₂ ca) (ex54QMat r₃ cb))
                (quadMul 4 1 (ex54QMat r₃ ca) (ex54QMat r₂ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 4 1 (ex54QMat r₃ ca) (ex54QMat r₁ cb))
                (quadMul 4 1 (ex54QMat r₁ ca) (ex54QMat r₃ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 4 1 (ex54QMat r₁ ca) (ex54QMat r₂ cb))
                (quadMul 4 1 (ex54QMat r₂ ca) (ex54QMat r₁ cb)) ≠ (0, 0) := by
            rcases hcr with h1' | h2' | h3'
            · refine Or.inl ?_
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h1'
            · refine Or.inr (Or.inl ?_)
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h2'
            · refine Or.inr (Or.inr ?_)
              rw [ne_eq, ← quadEval_eq_zero_iff hnot_base, quadEval_sub, quadEval_mul hsq,
                quadEval_mul hsq]
              exact h3'
          convert hQ_cr2 r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr' using 2
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Q, Matrix.map_apply]
          simp only [← quadEval_mul hsq, ← quadEval_sub, ← quadEval_add,
            quadEval_eq_zero_iff hnot_base])
        a h3
      omega

private def gf9PowCoords : Fin 8 → ZMod 3 × ZMod 3 :=
  ![(1, 0), (0, 1), (1, 1), (1, 2), (2, 0), (0, 2), (2, 2), (2, 1)]

private lemma gf9PowCoords_val (e : Fin 8) :
    gf9PowCoords e = Nat.iterate (quadMul 1 1 (0, 1)) e.val (1, 0) := by
  fin_cases e <;> decide

private lemma quadEval_iterate_gf9 {α : (GaloisField 3 2)ˣ}
    (hsq : (α : GaloisField 3 2) ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 3 2) (1 : ZMod 3) +
        ZMod.castHom dvd_rfl (GaloisField 3 2) (1 : ZMod 3) * (α : GaloisField 3 2))
    (k : ℕ) :
    quadEval (α : GaloisField 3 2) (Nat.iterate (quadMul 1 1 (0, 1)) k (1, 0)) =
      (α : GaloisField 3 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', quadEval_mul hsq, ih, quadEval_zero_one, pow_succ']

private lemma quadEval_gf9PowCoords {α : (GaloisField 3 2)ˣ}
    (hsq : (α : GaloisField 3 2) ^ 2 =
      ZMod.castHom dvd_rfl (GaloisField 3 2) (1 : ZMod 3) +
        ZMod.castHom dvd_rfl (GaloisField 3 2) (1 : ZMod 3) * (α : GaloisField 3 2))
    (e : Fin 8) :
    quadEval (α : GaloisField 3 2) (gf9PowCoords e) =
      ((α ^ e.val : (GaloisField 3 2)ˣ) : GaloisField 3 2) := by
  rw [gf9PowCoords_val, quadEval_iterate_gf9 hsq, Units.val_pow_eq_pow_val]

private def ex54EquivCoords : Fin 9 → ZMod 3 × ZMod 3 :=
  let c := gf9PowCoords
  ![(0, 0), c 7, c 1, c 5, c 0, c 6, c 3, c 2, c 4]

private def ex54PowTable : Fin 9 → Fin 9 → Option (Fin 8) :=
  ![![none, some 7, some 1, some 5, some 0, some 6, some 3, some 2, some 4],
    ![some 3, none, some 0, some 2, some 6, some 1, some 7, some 4, some 5],
    ![some 5, some 4, none, some 1, some 3, some 7, some 2, some 0, some 6],
    ![some 1, some 6, some 5, none, some 2, some 4, some 0, some 3, some 7],
    ![some 4, some 2, some 7, some 6, none, some 3, some 5, some 1, some 0],
    ![some 2, some 5, some 3, some 0, some 7, none, some 4, some 6, some 1],
    ![some 7, some 3, some 6, some 4, some 1, some 0, none, some 5, some 2],
    ![some 6, some 0, some 4, some 7, some 5, some 2, some 1, none, some 3],
    ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, none]]

private def checkPowTable (i j : Fin 9) : Bool :=
  match ex54PowTable i j with
  | none => ex54EquivCoords j == ex54EquivCoords i
  | some k => quadSub (ex54EquivCoords j) (ex54EquivCoords i) == gf9PowCoords k

private lemma checkPowTable_ok :
    allFin 9 (fun i ↦ allFin 9 (fun j ↦ checkPowTable i j)) = true := by
  decide

private lemma ex54PowTable_spec (i j : Fin 9) :
    match ex54PowTable i j with
    | none => ex54EquivCoords j = ex54EquivCoords i
    | some k => quadSub (ex54EquivCoords j) (ex54EquivCoords i) = gf9PowCoords k := by
  have h := allFin_eq_true (allFin_eq_true checkPowTable_ok i) j
  dsimp only [checkPowTable] at h
  cases htab : ex54PowTable i j with
  | none => rw [htab] at h; exact beq_iff_eq.mp h
  | some k => rw [htab] at h; exact beq_iff_eq.mp h

private def ex54ParityEntry (β : (GaloisField 7 2)ˣ) : Option (Fin 8) → GaloisField 7 2
  | none => ((β ^ 12 : (GaloisField 7 2)ˣ) : GaloisField 7 2)
  | some k => ((β ^ (6 * k.val) : (GaloisField 7 2)ˣ) : GaloisField 7 2)

private lemma example54ParityMatrix_eq_table (β : (GaloisField 7 2)ˣ)
    (h24 : (β : GaloisField 7 2) ^ 24 = 6) :
    ∀ i j : Fin 9, example54ParityMatrix β i j = ex54ParityEntry β (ex54PowTable i j) := by
  intro i j
  have h0 : (1 : GaloisField 7 2) = ((β ^ 0 : (GaloisField 7 2)ˣ) : GaloisField 7 2) := by
    simp
  have h6 : (6 : GaloisField 7 2) = ((β ^ 24 : (GaloisField 7 2)ˣ) : GaloisField 7 2) := by
    rw [Units.val_pow_eq_pow_val, h24]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h0 | exact h6

/-- Identification of the Example 5.4 parity matrix over `GaloisField 7 2` for `r = 3, m = 2,
N = 8` with `example54ParityMatrix` under `example54Equiv` when `α ^ 2 - α - 1 = 0`. -/
theorem example_5_4_matrix
    (α : (GaloisField 3 2)ˣ) (hα : IsPrimitiveRoot α (9 - 1))
    (hα_poly : (α : GaloisField 3 2) ^ 2 - (α : GaloisField 3 2) - 1 = 0)
    (β : (GaloisField 7 2)ˣ) (hβ : IsPrimitiveRoot β (49 - 1)) :
    (codeMatrix (mulHomOfPrimRoots hα hβ
      (card_units_sub_one
        (by rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num))
      (card_units_sub_one
        (by rw [← Nat.card_eq_fintype_card, GaloisField.card 7 2 (by decide)]; norm_num))
      (by decide : 8 ∣ 9 - 1) (by decide : 8 ∣ 49 - 1))
      ((β ^ ((49 - 1) / 4) : (GaloisField 7 2)ˣ) : GaloisField 7 2)).submatrix
      (example54Equiv α hα) (example54Equiv α hα) = example54ParityMatrix β := by
  let E9 := GaloisField 3 2
  let F49 := GaloisField 7 2
  let φ := mulHomOfPrimRoots hα hβ
    (card_units_sub_one
      (by rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num))
    (card_units_sub_one
      (by rw [← Nat.card_eq_fintype_card, GaloisField.card 7 2 (by decide)]; norm_num))
    (by decide : 8 ∣ 9 - 1) (by decide : 8 ∣ 49 - 1)
  have hsq : (α : E9) ^ 2 =
      ZMod.castHom dvd_rfl E9 (1 : ZMod 3) +
        ZMod.castHom dvd_rfl E9 (1 : ZMod 3) * (α : E9) := by
    rw [map_one, one_mul]
    linear_combination hα_poly
  have h00 : quadEval (α : E9) (0, 0) = 0 := quadEval_zero _
  have heq_coords : ∀ i : Fin 9,
      example54Equiv α hα i = quadEval (α : E9) (ex54EquivCoords i) := by
    intro i
    fin_cases i <;>
      simp [example54Equiv, ex54EquivCoords, h00, quadEval_gf9PowCoords hsq]
  have h7F : (7 : F49) = 0 := CharP.cast_eq_zero _ 7
  have h48 : (β : F49) ^ 48 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
  have hne24 : (β : F49) ^ 24 ≠ 1 := fun h ↦
    hβ.pow_ne_one_of_pos_of_lt (by decide : 24 ≠ 0) (by decide : 24 < 49 - 1)
      (Units.ext (by simpa using h))
  have h24 : (β : F49) ^ 24 = 6 := by
    have hm1 : (β : F49) ^ 24 = -1 :=
      eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (by linear_combination h48 :
          ((β : F49) ^ 24 - 1) * ((β : F49) ^ 24 + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hne24))
    linear_combination hm1 - h7F
  have hφ : ∀ k : ℕ, (φ (α ^ k) : F49) = ((β ^ (6 * k) : F49ˣ) : F49) := fun k ↦ by
    rw [mulHomOfPrimRoots_apply_pow, ← pow_mul]
  ext i j
  rw [Matrix.submatrix_apply, codeMatrix_apply, example54ParityMatrix_eq_table β h24 i j]
  have hspec := ex54PowTable_spec i j
  cases htab : ex54PowTable i j with
  | none =>
    rw [htab] at hspec
    rw [heq_coords j, heq_coords i, hspec, sub_self, codeMatrixEntry_zero]
    rfl
  | some k =>
    rw [htab] at hspec
    rw [heq_coords j, heq_coords i, ← quadEval_sub, hspec, quadEval_gf9PowCoords hsq k,
      codeMatrixEntry_units, hφ k.val]
    rfl

/-- For `r = 3, m = 2, N = 8, p = 7, q = 49` with `α ^ 2 - α - 1 = 0` and
`β ^ 2 + 6 β + 3 = 0`, `C` is an `[18, 9, 8]_{49}` linear code with one-dimensional Euclidean
hull, and `C.hull` is an `[18, 1, 18]_{49}` code spanned by `(1, …, 1, β ^ 12, …, β ^ 12)`. -/
theorem example_5_4
    (α : (GaloisField 3 2)ˣ) (hα : IsPrimitiveRoot α (9 - 1))
    (hα_poly : (α : GaloisField 3 2) ^ 2 - (α : GaloisField 3 2) - 1 = 0)
    (β : (GaloisField 7 2)ˣ) (hβ : IsPrimitiveRoot β (49 - 1))
    (hconway : (β : GaloisField 7 2) ^ 2 + 6 * (β : GaloisField 7 2) + 3 = 0) :
    let E9 := GaloisField 3 2
    let F49 := GaloisField 7 2
    let φ := mulHomOfPrimRoots hα hβ
      (card_units_sub_one
        (by rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num))
      (card_units_sub_one
        (by rw [← Nat.card_eq_fintype_card, GaloisField.card 7 2 (by decide)]; norm_num))
      (by decide : 8 ∣ 9 - 1) (by decide : 8 ∣ 49 - 1)
    let v : F49 := ((β ^ ((49 - 1) / 4) : F49ˣ) : F49)
    let C := systematicCode φ v
    C.IsOneDimHull ∧
      Module.finrank F49 C = 9 ∧
      (C : Set (E9 ⊕ E9 → F49)).hammingMinDist = 8 ∧
      C.hull = Submodule.span F49 {hullGenerator v} ∧
      (C.hull : Set (E9 ⊕ E9 → F49)).hammingMinDist = 18 := by
  intro E9 F49 φ v C
  have hE9 : Fintype.card E9 = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  have hF49 : Fintype.card F49 = 49 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 7 2 (by decide)]
    norm_num
  have h1dim : C.IsOneDimHull :=
    isOneDimHull_of_odd_div (by decide : Nat.Prime 3) (by decide : Odd 3) (by decide : 0 < 2)
      hE9 (by decide : 1 < 8) (by decide : 8 ∣ 3 ^ 2 - 1) (by decide : Nat.Prime 7)
      (by decide : 7 ≠ 3) hF49 (by decide : 8 ∣ 49 - 1) (by decide : 4 ∣ 49 - 1)
      (by decide : Odd ((3 ^ 2 - 1) / 8)) hα hβ
  have hdim : Module.finrank F49 C = 9 := by
    simpa [hE9] using finrank_systematicCode_of_card_eq hE9 φ v
  have hperm : TauCeti.IsPermutationEquivalent C
      (Matrix.fromCols (1 : Matrix (Fin 9) (Fin 9) F49)
        (example54ParityMatrix β)).generatedBy := by
    rw [← example_5_4_matrix α hα hα_poly β hβ]
    exact systematicCode_perm_submatrix φ v (example54Equiv α hα)
  have hP_eq : example54ParityMatrix β = ex54PMat.map (quadEval (β : F49)) :=
    example54ParityMatrix_eq_map β hβ hconway
  obtain ⟨hsq, hnot_base⟩ := gf49_quad_props hβ hconway
  let a₀Coords : Fin 9 → ZMod 7 × ZMod 7 :=
    fun i ↦ if i = 0 then (1, 0) else if i = 4 then gf49PowCoords 12 else (0, 0)
  let a₀ : Fin 9 → F49 := fun i ↦ quadEval (β : F49) (a₀Coords i)
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have ha00 : a₀ 0 = 0 := congrFun h0 0
    simp only [a₀, a₀Coords, ↓reduceIte, quadEval_one] at ha00
    exact one_ne_zero ha00
  have ha₀_norm : hammingNorm a₀ = 2 := by
    have hflt : (Finset.univ.filter fun i : Fin 9 ↦ a₀ i ≠ 0) =
        Finset.univ.filter fun i : Fin 9 ↦ a₀Coords i ≠ (0, 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, a₀,
        quadEval_eq_zero_iff hnot_base]
    rw [hammingNorm, hflt]
    decide
  have ha₀P_norm : hammingNorm (a₀ ᵥ* example54ParityMatrix β) ≤ 6 := by
    have hsum : ∀ (s : Finset (Fin 9)) (f : Fin 9 → ZMod 7 × ZMod 7),
        quadEval (β : F49) (∑ i ∈ s, f i) = ∑ i ∈ s, quadEval (β : F49) (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [quadEval_zero]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change quadEval (β : F49) (quadAdd (f x) (∑ i ∈ s, f i)) = _
        rw [quadEval_add, ih]
    have hflt : (Finset.univ.filter fun j : Fin 9 ↦ (a₀ ᵥ* example54ParityMatrix β) j ≠ 0) =
        Finset.univ.filter fun j : Fin 9 ↦
          (∑ i : Fin 9, quadMul 4 1 (a₀Coords i) (ex54PMat i j)) ≠ (0, 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      have hval : (a₀ ᵥ* example54ParityMatrix β) j =
          quadEval (β : F49) (∑ i : Fin 9, quadMul 4 1 (a₀Coords i) (ex54PMat i j)) := by
        rw [Matrix.vecMul_apply, dotProduct, hP_eq, hsum Finset.univ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a₀, Matrix.col_apply, Matrix.map_apply, quadEval_mul hsq]
      rw [hval, quadEval_eq_zero_iff hnot_base]
    rw [hammingNorm, hflt]
    decide
  let G : Matrix (Fin 9) (Fin 9 ⊕ Fin 9) F49 :=
    Matrix.fromCols (1 : Matrix (Fin 9) (Fin 9) F49) (example54ParityMatrix β)
  have hx_mem : a₀ ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
  have hx_ne : a₀ ᵥ* G ≠ 0 := fun h0 ↦ ha₀_ne (funext fun i ↦ by
    simpa [G, Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun h0 (Sum.inl i))
  have hdist_le : (G.generatedBy : Set (Fin 9 ⊕ Fin 9 → F49)).hammingMinDist ≤ 8 := by
    calc (G.generatedBy : Set (Fin 9 ⊕ Fin 9 → F49)).hammingMinDist
        ≤ hammingNorm (a₀ ᵥ* G) :=
          Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hx_mem hx_ne
      _ = hammingNorm a₀ + hammingNorm (a₀ ᵥ* example54ParityMatrix β) :=
          hammingNorm_vecMul_one_fromCols (example54ParityMatrix β) a₀
      _ ≤ 8 := by omega
  have hdist : (C : Set (E9 ⊕ E9 → F49)).hammingMinDist = 8 :=
    hperm.hammingMinDist_eq.trans (le_antisymm hdist_le (example_5_4_dist_lower β hβ hconway))
  have hφ_ne : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ _ _ (by decide)
  have hv_sq : v ^ 2 = -1 := quarter_pow_sq_eq_neg_one hF49 (by decide : 4 ∣ 49 - 1) hβ
  obtain ⟨hhull_span, hhull_dist⟩ := hull_eq_span_hullGenerator hφ_ne hv_sq h1dim
  exact ⟨h1dim, hdim, hdist, hhull_span, by rw [hhull_dist, hE9]; norm_num⟩

private lemma exists_root_quad_gf {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hf_deg : f.natDegree = 2) (hdvd : f ∣ (X ^ (p ^ 2) - X : (ZMod p)[X])) :
    ∃ a : GaloisField p 2, aeval a f = 0 := by
  let F := GaloisField p 2
  have hcard : Fintype.card F = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]
  have hsplits_big : Splits (map (algebraMap (ZMod p) F) (X ^ (p ^ 2) - X)) := by
    have hsp := FiniteField.splits_X_pow_card_sub_X (p := p) (K := F)
    rw [hcard] at hsp; simpa using hsp
  have hne : map (algebraMap (ZMod p) F) (X ^ (p ^ 2) - X : (ZMod p)[X]) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    exact Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt)
  have hsplits_f : Splits (map (algebraMap (ZMod p) F) f) :=
    hsplits_big.of_dvd hne (Polynomial.map_dvd _ hdvd)
  have hdeg : (map (algebraMap (ZMod p) F) f).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hf_deg),
      hf_deg]
    decide
  obtain ⟨a, ha⟩ := hsplits_f.exists_eval_eq_zero hdeg
  exact ⟨a, by simpa [Polynomial.aeval_def] using ha⟩

/-- Existence of primitive roots witnessing `example_5_4`. -/
theorem exists_example_5_4 :
    ∃ (α : (GaloisField 3 2)ˣ) (β : (GaloisField 7 2)ˣ),
      IsPrimitiveRoot α (9 - 1) ∧
      (α : GaloisField 3 2) ^ 2 - (α : GaloisField 3 2) - 1 = 0 ∧
      IsPrimitiveRoot β (49 - 1) ∧
      (β : GaloisField 7 2) ^ 2 + 6 * (β : GaloisField 7 2) + 3 = 0 := by
  let E9 := GaloisField 3 2
  let F49 := GaloisField 7 2
  let f3 : (ZMod 3)[X] := X ^ 2 - X - 1
  have hdvd3 : f3 ∣ (X ^ (3 ^ 2) - X : (ZMod 3)[X]) := by
    have h3X : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    refine ⟨X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 3 + 2 * X ^ 2 + X, ?_⟩
    dsimp only [f3]
    linear_combination (X ^ 6 + X ^ 3 + X ^ 2) * h3X
  obtain ⟨a, ha⟩ := exists_root_quad_gf f3 (by dsimp only [f3]; compute_degree!) hdvd3
  have ha_poly : a ^ 2 - a - 1 = 0 := by simpa [f3] using ha
  have ha0 : a ≠ 0 := fun h ↦ one_ne_zero (by linear_combination -ha_poly + (a - 1) * h)
  let α : E9ˣ := Units.mk0 a ha0
  have h3E : (3 : E9) = 0 := CharP.cast_eq_zero _ 3
  have ha2 : a ^ 2 = a + 1 := by linear_combination ha_poly
  have ha3 : a ^ 3 = 2 * a + 1 := by linear_combination (a + 1) * ha2
  have ha4 : a ^ 4 = 2 := by linear_combination a * ha3 + 2 * ha2 + a * h3E
  have ha8 : a ^ 8 = 1 := by linear_combination (a ^ 4 + 2) * ha4 + h3E
  have hα : IsPrimitiveRoot α (9 - 1) := by
    refine isPrimitiveRoot_of_pow_eq_one α (by decide) (Units.ext (by simpa [α] using ha8))
      fun d hd hpowd ↦ ?_
    have hd_val := congrArg Units.val hpowd
    simp only [α, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hd_val
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd8 : d < 8 := (Finset.mem_Ico.mp hd).2
    interval_cases d
    · exact one_ne_zero (by linear_combination -ha2 + a * hd_val)
    · exact one_ne_zero (by linear_combination (a - 1) * hd_val - a * ha2)
    · exact one_ne_zero (by linear_combination ha2 - (a + 1) * ha4 + a * (a + 1) * hd_val)
    · exact one_ne_zero (by linear_combination hd_val - ha4)
    · have h3 : a ^ 3 = 1 := by linear_combination ha8 - a ^ 3 * hd_val
      exact one_ne_zero (by linear_combination ha2 - (a + 1) * ha4 + a * (a + 1) * h3)
    · have h2 : a ^ 2 = 1 := by linear_combination ha8 - a ^ 2 * hd_val
      exact one_ne_zero (by linear_combination (a - 1) * h2 - a * ha2)
    · have h1 : a = 1 := by linear_combination ha8 - a * hd_val
      exact one_ne_zero (by linear_combination -ha2 + a * h1)
  let f7 : (ZMod 7)[X] := X ^ 2 + 6 * X + 3
  have hdvd7 : f7 ∣ (X ^ (7 ^ 2) - X : (ZMod 7)[X]) := by
    have h7X : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
    have h7_eq : (X ^ 7 - (1 - X) : (ZMod 7)[X]) =
        f7 * (X ^ 5 + X ^ 4 + 5 * X ^ 3 + 2 * X ^ 2 + X + 2) := by
      dsimp only [f7]
      linear_combination -(X ^ 6 + 2 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1) * h7X
    have hdvd7' : f7 ∣ (X ^ 7 - (1 - X) : (ZMod 7)[X]) := ⟨_, h7_eq⟩
    have h49_eq : (X ^ (7 ^ 2) - X : (ZMod 7)[X]) =
        ((X ^ 7) ^ 7 - (1 - X) ^ 7) - (X ^ 7 - (1 - X)) := by
      have hrem : ((1 - X : (ZMod 7)[X]) ^ 7 + X ^ 7 - 1 : (ZMod 7)[X]) =
          7 * (X ^ 6 - 3 * X ^ 5 + 5 * X ^ 4 - 5 * X ^ 3 + 3 * X ^ 2 - X) := by ring
      linear_combination -hrem +
        (X ^ 6 - 3 * X ^ 5 + 5 * X ^ 4 - 5 * X ^ 3 + 3 * X ^ 2 - X) * h7X
    rw [h49_eq]
    exact dvd_sub (dvd_trans hdvd7' (sub_dvd_pow_sub_pow _ _ 7)) hdvd7'
  obtain ⟨b, hb⟩ := exists_root_quad_gf f7 (by dsimp only [f7]; compute_degree!) hdvd7
  have hb_poly : b ^ 2 + 6 * b + 3 = 0 := by
    simp only [f7, map_add, map_mul, map_pow, aeval_X, map_ofNat] at hb
    exact hb
  have h7F : (7 : F49) = 0 := CharP.cast_eq_zero _ 7
  have hb0 : b ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F49) ≠ 0)
      (by linear_combination 5 * hb_poly - (5 * b + 30) * h - 2 * h7F)
  let β : F49ˣ := Units.mk0 b hb0
  have hsq : b ^ 2 = b + 4 := by linear_combination hb_poly - (b + 1) * h7F
  have hnot_base : ∀ z : ZMod 7, b ≠ ZMod.castHom dvd_rfl F49 z := fun z hz ↦ by
    fin_cases z
    · change b = ZMod.castHom dvd_rfl F49 0 at hz
      rw [map_zero] at hz
      exact hb0 hz
    · change b = ZMod.castHom dvd_rfl F49 1 at hz
      rw [map_one] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination 5 * hb_poly - 7 * h7F)
    · change b = ZMod.castHom dvd_rfl F49 (2 : ZMod 7) at hz
      rw [map_ofNat] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination 3 * hb_poly - 8 * h7F)
    · change b = ZMod.castHom dvd_rfl F49 (3 : ZMod 7) at hz
      rw [map_ofNat] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination 4 * hb_poly - 17 * h7F)
    · change b = ZMod.castHom dvd_rfl F49 (4 : ZMod 7) at hz
      rw [map_ofNat] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination hb_poly - 6 * h7F)
    · change b = ZMod.castHom dvd_rfl F49 (5 : ZMod 7) at hz
      rw [map_ofNat] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination 4 * hb_poly - 33 * h7F)
    · change b = ZMod.castHom dvd_rfl F49 (6 : ZMod 7) at hz
      rw [map_ofNat] at hz
      rw [hz] at hb_poly
      exact (one_ne_zero : (1 : F49) ≠ 0) (by linear_combination 3 * hb_poly - 32 * h7F)
  have hsq' : (β : F49) ^ 2 =
      ZMod.castHom dvd_rfl F49 (4 : ZMod 7) +
        ZMod.castHom dvd_rfl F49 (1 : ZMod 7) * (β : F49) := by
    have h4 : ZMod.castHom dvd_rfl F49 (4 : ZMod 7) = 4 := by simp only [map_ofNat]
    rw [h4, map_one, one_mul, add_comm]
    exact hsq
  have hpow_eval : ∀ e : Fin 48, quadEval b (gf49PowCoords e) = b ^ e.val := fun e ↦
    quadEval_gf49PowCoords (β := β) hsq' e
  have hb48 : b ^ 48 = 1 := by
    have h47 := hpow_eval ⟨47, by decide⟩
    have h47c : gf49PowCoords ⟨47, by decide⟩ = (5, 2) := rfl
    rw [h47c] at h47
    change quadEval b (5, 2) = b ^ 47 at h47
    have hsq_b : b ^ 2 =
        ZMod.castHom dvd_rfl F49 (4 : ZMod 7) + ZMod.castHom dvd_rfl F49 (1 : ZMod 7) * b := hsq'
    have h48' : b ^ 48 = quadEval b (quadMul 4 1 (5, 2) (0, 1)) := by
      rw [quadEval_mul hsq_b, h47, quadEval_zero_one]; ring
    rw [h48', show quadMul 4 1 (5, 2) (0, 1) = (1, 0) by decide, quadEval_one]
  have hβ : IsPrimitiveRoot β (49 - 1) := by
    refine isPrimitiveRoot_of_pow_eq_one β (by decide) (Units.ext (by simpa [β] using hb48))
      fun d hd hpowd ↦ ?_
    have hd_val := congrArg Units.val hpowd
    simp only [β, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hd_val
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd48 : d < 48 := (Finset.mem_Ico.mp hd).2
    have hcoord : gf49PowCoords ⟨d, by omega⟩ = (1, 0) := by
      have hev := hpow_eval ⟨d, by omega⟩
      rw [hd_val, ← quadEval_one (p := 7) b] at hev
      have hsub := quadEval_sub b (gf49PowCoords ⟨d, by omega⟩) (1, 0)
      rw [hev, sub_self, quadEval_eq_zero_iff (β := b) hnot_base] at hsub
      simp only [quadSub_apply, Prod.mk.injEq] at hsub
      exact Prod.ext (sub_eq_zero.mp hsub.1) (sub_eq_zero.mp hsub.2)
    have hno : ∀ k ∈ Finset.Ico 1 48, ∀ hk : k < 48, gf49PowCoords ⟨k, hk⟩ ≠ (1, 0) := by decide
    exact hno d hd (by omega) hcoord
  exact ⟨α, β, hα, ha_poly, hβ, hb_poly⟩

end Papers.arxiv_2103_10874

end
