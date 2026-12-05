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
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Concrete One-Dimensional Hull Code Examples over $\mathbb{F}_{25}$

This module formalizes Section 5.2, Examples 5.5 and 5.8 of Qian, Cao, Lu, and
Solé (`arXiv:2103.10874v1`), constructing concrete systematic linear codes with one-dimensional
Euclidean hull over $\mathbb{F}_{25}$ (`r = 7, m = 1`, `N = 6` and `N = 3`) together with their
explicit circulant parity matrices, minimum Hamming distances, Almost MDS property, and
quasi-cyclic hull generators.

## Main declarations

- `Papers.arxiv_2103_10874.example55ParityMatrix`,
  `Papers.arxiv_2103_10874.example_5_5_matrix`,
  `Papers.arxiv_2103_10874.example_5_5`,
  `Papers.arxiv_2103_10874.exists_example_5_5`:
  quinary-extension $[14, 7, 7]_{25}$ Almost MDS one-dimensional hull code and $[14, 1, 14]_{25}$
  hull ($r = 7, m = 1, N = 6, p = 5, q = 25$).
- `Papers.arxiv_2103_10874.example58ParityMatrix`,
  `Papers.arxiv_2103_10874.example_5_8_matrix`,
  `Papers.arxiv_2103_10874.example_5_8`,
  `Papers.arxiv_2103_10874.exists_example_5_8`:
  quinary-extension $[14, 7, 6]_{25}$ one-dimensional hull code and $[14, 1, 14]_{25}$ hull
  ($r = 7, m = 1, N = 3, p = 5, q = 25$).

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 5.2, Example 5.5: `example55ParityMatrix`, `example_5_5_matrix`,
  `example_5_5`, `exists_example_5_5`.
- Section 5.2, Example 5.8: `example58ParityMatrix`, `example_5_8_matrix`, `example_5_8`,
  `exists_example_5_8`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2103_10874

local instance instFactPrimeFiveGF25 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenGF25 : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Local `Fintype` instance on `GaloisField p n`. -/
local instance instFintypeGaloisFieldGF25 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) := Fintype.ofFinite _
/-- Local classical `DecidableEq` instance on `GaloisField p n`. -/
local instance instDecidableEqGaloisFieldGF25 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DecidableEq (GaloisField p n) := Classical.decEq _

/-!
### Parity Matrices and Coordinate Tables over `GaloisField 5 2`
-/

/-- Explicit `7 × 7` circulant parity matrix `P` over `GaloisField 5 2` for Example 5.5. -/
def example55ParityMatrix (β : (GaloisField 5 2)ˣ) :
    Matrix (Fin 7) (Fin 7) (GaloisField 5 2) :=
  let row0 : Fin 7 → GaloisField 5 2 :=
    ![2, 1, (β ^ 8 : (GaloisField 5 2)ˣ), (β ^ 4 : (GaloisField 5 2)ˣ),
      (β ^ 16 : (GaloisField 5 2)ˣ), (β ^ 20 : (GaloisField 5 2)ˣ), 4]
  Matrix.of fun i j : Fin 7 ↦ row0 (j - i)

/-- Explicit `7 × 7` circulant parity matrix `P` over `GaloisField 5 2` for Example 5.8. -/
def example58ParityMatrix (β : (GaloisField 5 2)ˣ) :
    Matrix (Fin 7) (Fin 7) (GaloisField 5 2) :=
  let row0 : Fin 7 → GaloisField 5 2 :=
    ![2, 1, (β ^ 16 : (GaloisField 5 2)ˣ), (β ^ 8 : (GaloisField 5 2)ˣ),
      (β ^ 8 : (GaloisField 5 2)ˣ), (β ^ 16 : (GaloisField 5 2)ˣ), 1]
  Matrix.of fun i j : Fin 7 ↦ row0 (j - i)

private lemma gf25_quad_props {β : (GaloisField 5 2)ˣ} (hβ : IsPrimitiveRoot β (25 - 1))
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    ∃ b : GaloisField 5 2,
      (b = (β : GaloisField 5 2) ∨ b = -(β : GaloisField 5 2)) ∧
      b ^ 2 = ZMod.castHom dvd_rfl (GaloisField 5 2) (3 : ZMod 5) +
        ZMod.castHom dvd_rfl (GaloisField 5 2) (1 : ZMod 5) * b ∧
      ∀ z : ZMod 5, b ≠ ZMod.castHom dvd_rfl (GaloisField 5 2) z := by
  let F25 := GaloisField 5 2
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  let b₀ : F25 := β
  have hne2 : b₀ ^ 2 + 2 ≠ 0 := by
    intro h0
    have hb2 : b₀ ^ 2 = -2 := eq_neg_of_add_eq_zero_left h0
    have hb8 : b₀ ^ 8 = 1 := by
      calc b₀ ^ 8 = (b₀ ^ 2) ^ 4 := by ring
        _ = (-2) ^ 4 := by rw [hb2]
        _ = 1 := by linear_combination 3 * h5
    exact hβ.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide : 8 < 25 - 1)
      (Units.ext (by simpa [b₀] using hb8))
  have hfac : (b₀ ^ 2 + 2) * ((b₀ ^ 2 + 4 * b₀ + 2) * (b₀ ^ 2 + b₀ + 2)) = 0 := by
    have h6 : b₀ ^ 6 = 2 := hv2
    linear_combination h6 +
      (b₀ ^ 5 + 2 * b₀ ^ 4 + 4 * b₀ ^ 3 + 4 * b₀ ^ 2 + 4 * b₀ + 2) * h5
  have hnot_base : ∀ b : F25, (b = b₀ ∨ b = -b₀) →
      ∀ z : ZMod 5, b ≠ ZMod.castHom dvd_rfl F25 z := by
    intro b hb_eq z hz
    have hb4 : b ^ 4 = b₀ ^ 4 := by rcases hb_eq with rfl | rfl <;> ring
    by_cases hz0 : z = 0
    · rw [hz0, map_zero] at hz
      rcases hb_eq with rfl | rfl
      · exact Units.ne_zero β hz
      · exact Units.ne_zero β (neg_eq_zero.mp hz)
    · have hzd : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1 := by decide
      have hpow4 : (β : F25) ^ 4 = 1 := by
        calc (β : F25) ^ 4 = b₀ ^ 4 := rfl
          _ = b ^ 4 := hb4.symm
          _ = (ZMod.castHom dvd_rfl F25 z) ^ 4 := by rw [hz]
          _ = ZMod.castHom dvd_rfl F25 (z ^ 4) := (map_pow _ z 4).symm
          _ = 1 := by rw [hzd z hz0, map_one]
      exact hβ.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) (by decide : 4 < 25 - 1)
        (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow4))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne2) with hpos | hneg
  · refine ⟨b₀, Or.inl rfl, ?_, hnot_base b₀ (Or.inl rfl)⟩
    change b₀ ^ 2 = ZMod.castHom dvd_rfl F25 ((3 : ℕ) : ZMod 5) +
      ZMod.castHom dvd_rfl F25 1 * b₀
    rw [map_natCast, map_one, one_mul]
    linear_combination hpos - (b₀ + 1) * h5
  · refine ⟨-b₀, Or.inr rfl, ?_, hnot_base (-b₀) (Or.inr rfl)⟩
    change (-b₀) ^ 2 = ZMod.castHom dvd_rfl F25 ((3 : ℕ) : ZMod 5) +
      ZMod.castHom dvd_rfl F25 1 * (-b₀)
    rw [map_natCast, map_one, one_mul]
    linear_combination hneg - h5

private def gf25PowCoords : Fin 24 → ZMod 5 × ZMod 5 :=
  ![(1, 0), (0, 1), (3, 1), (3, 4), (2, 2), (1, 4), (2, 0), (0, 2),
    (1, 2), (1, 3), (4, 4), (2, 3), (4, 0), (0, 4), (2, 4), (2, 1),
    (3, 3), (4, 1), (3, 0), (0, 3), (4, 3), (4, 2), (1, 1), (3, 2)]

private lemma gf25PowCoords_val (e : Fin 24) :
    gf25PowCoords e = Nat.iterate (quadMul 3 1 (0, 1)) e.val (1, 0) := by
  fin_cases e <;> decide

private lemma quadEval_gf25PowCoords {b : GaloisField 5 2}
    (hsq : b ^ 2 = ZMod.castHom dvd_rfl (GaloisField 5 2) (3 : ZMod 5) +
      ZMod.castHom dvd_rfl (GaloisField 5 2) (1 : ZMod 5) * b)
    (e : Fin 24) :
    quadEval b (gf25PowCoords e) = b ^ e.val := by
  have hnat : ∀ k : ℕ, quadEval b (Nat.iterate (quadMul 3 1 (0, 1)) k (1, 0)) = b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', quadEval_mul hsq, ih, pow_succ']
      simp [quadEval_zero_one]
  rw [gf25PowCoords_val]
  exact hnat e.val

private def ex55PRow0 : Fin 7 → ZMod 5 × ZMod 5 :=
  ![gf25PowCoords 6, gf25PowCoords 0, gf25PowCoords 8, gf25PowCoords 4,
    gf25PowCoords 16, gf25PowCoords 20, gf25PowCoords 12]

private def ex55QRow0 : Fin 7 → ZMod 5 × ZMod 5 :=
  ![gf25PowCoords 19, gf25PowCoords 15, gf25PowCoords 3, gf25PowCoords 20,
    gf25PowCoords 21, gf25PowCoords 17, gf25PowCoords 22]

private def ex55PMat : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5) :=
  Matrix.of fun i j : Fin 7 ↦ ex55PRow0 (j - i)

private def ex55QMat : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5) :=
  Matrix.of fun i j : Fin 7 ↦ ex55QRow0 (j - i)

private def ex58PRow0 : Fin 7 → ZMod 5 × ZMod 5 :=
  ![gf25PowCoords 6, gf25PowCoords 0, gf25PowCoords 16, gf25PowCoords 8,
    gf25PowCoords 8, gf25PowCoords 16, gf25PowCoords 0]

private def ex58QRow0 : Fin 7 → ZMod 5 × ZMod 5 :=
  ![gf25PowCoords 9, gf25PowCoords 20, gf25PowCoords 11, (0, 0),
    (0, 0), gf25PowCoords 11, gf25PowCoords 20]

private def ex58PMat : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5) :=
  Matrix.of fun i j : Fin 7 ↦ ex58PRow0 (j - i)

private def ex58QMat : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5) :=
  Matrix.of fun i j : Fin 7 ↦ ex58QRow0 (j - i)

private lemma example55ParityMatrix_eq_map (β : (GaloisField 5 2)ˣ)
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) {b : GaloisField 5 2}
    (hb_eq : b = (β : GaloisField 5 2) ∨ b = -(β : GaloisField 5 2))
    (hsq : b ^ 2 = ZMod.castHom dvd_rfl (GaloisField 5 2) (3 : ZMod 5) +
      ZMod.castHom dvd_rfl (GaloisField 5 2) (1 : ZMod 5) * b) :
    example55ParityMatrix β = ex55PMat.map (quadEval b) := by
  have hb2 : b ^ 2 = (β : GaloisField 5 2) ^ 2 := by rcases hb_eq with rfl | rfl <;> ring
  have hb4 : b ^ 4 = ((β ^ 4 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = ((β : GaloisField 5 2) ^ 2) ^ 2 := by rw [hb2]
      _ = (β : GaloisField 5 2) ^ 4 := by ring
  have hb6 : b ^ 6 = 2 := by
    calc b ^ 6 = (b ^ 2) ^ 3 := by ring
      _ = ((β : GaloisField 5 2) ^ 2) ^ 3 := by rw [hb2]
      _ = (β : GaloisField 5 2) ^ 6 := by ring
      _ = 2 := hv2
  have hb8 : b ^ 8 = ((β ^ 8 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 8 = (b ^ 4) ^ 2 := by ring
      _ = ((β ^ 4 : (GaloisField 5 2)ˣ) : GaloisField 5 2) ^ 2 := by rw [hb4]
      _ = (β : GaloisField 5 2) ^ 8 := by rw [Units.val_pow_eq_pow_val]; ring
  have hb12 : b ^ 12 = 4 := by
    calc b ^ 12 = (b ^ 6) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hb6]
      _ = 4 := by norm_num
  have hb16 : b ^ 16 = ((β ^ 16 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 16 = (b ^ 8) ^ 2 := by ring
      _ = ((β ^ 8 : (GaloisField 5 2)ˣ) : GaloisField 5 2) ^ 2 := by rw [hb8]
      _ = (β : GaloisField 5 2) ^ 16 := by rw [Units.val_pow_eq_pow_val]; ring
  have hb20 : b ^ 20 = ((β ^ 20 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 20 = b ^ 16 * b ^ 4 := by ring
      _ = ((β ^ 16 : (GaloisField 5 2)ˣ) : GaloisField 5 2) *
          ((β ^ 4 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by rw [hb16, hb4]
      _ = (β : GaloisField 5 2) ^ 20 := by
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; ring
  ext i j
  simp only [example55ParityMatrix, ex55PMat, Matrix.map_apply, Matrix.of_apply]
  generalize j - i = d
  fin_cases d <;>
    simp [ex55PRow0, quadEval_gf25PowCoords hsq, hb4, hb6, hb8, hb12, hb16, hb20]

private lemma example58ParityMatrix_eq_map (β : (GaloisField 5 2)ˣ)
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) {b : GaloisField 5 2}
    (hb_eq : b = (β : GaloisField 5 2) ∨ b = -(β : GaloisField 5 2))
    (hsq : b ^ 2 = ZMod.castHom dvd_rfl (GaloisField 5 2) (3 : ZMod 5) +
      ZMod.castHom dvd_rfl (GaloisField 5 2) (1 : ZMod 5) * b) :
    example58ParityMatrix β = ex58PMat.map (quadEval b) := by
  have hb2 : b ^ 2 = (β : GaloisField 5 2) ^ 2 := by rcases hb_eq with rfl | rfl <;> ring
  have hb6 : b ^ 6 = 2 := by
    calc b ^ 6 = (b ^ 2) ^ 3 := by ring
      _ = ((β : GaloisField 5 2) ^ 2) ^ 3 := by rw [hb2]
      _ = (β : GaloisField 5 2) ^ 6 := by ring
      _ = 2 := hv2
  have hb8 : b ^ 8 = ((β ^ 8 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 8 = (b ^ 2) ^ 4 := by ring
      _ = ((β : GaloisField 5 2) ^ 2) ^ 4 := by rw [hb2]
      _ = (β : GaloisField 5 2) ^ 8 := by ring
  have hb16 : b ^ 16 = ((β ^ 16 : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    rw [Units.val_pow_eq_pow_val]; calc b ^ 16 = (b ^ 8) ^ 2 := by ring
      _ = ((β ^ 8 : (GaloisField 5 2)ˣ) : GaloisField 5 2) ^ 2 := by rw [hb8]
      _ = (β : GaloisField 5 2) ^ 16 := by rw [Units.val_pow_eq_pow_val]; ring
  ext i j
  simp only [example58ParityMatrix, ex58PMat, Matrix.map_apply, Matrix.of_apply]
  generalize j - i = d
  fin_cases d <;>
    simp [ex58PRow0, quadEval_gf25PowCoords hsq, hb6, hb8, hb16]

private def isZeroPair (x : ZMod 5 × ZMod 5) : Bool :=
  x.1.val == 0 && x.2.val == 0

private lemma isZeroPair_eq_true (x : ZMod 5 × ZMod 5) :
    isZeroPair x = true ↔ x = (0, 0) := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private def countFin7 (p : Fin 7 → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
    (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
    (if p 6 then 1 else 0)

private lemma card_filter_fin7_eq_countFin7 (p : Fin 7 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = countFin7 (fun k ↦ decide (p k)) := by
  rw [Finset.card_filter, Fin.sum_univ_seven]
  simp [countFin7]

private lemma card_filter_eq_zero_le_iff (f : Fin 7 → ZMod 5 × ZMod 5) (m : ℕ) :
    (Finset.univ.filter fun k : Fin 7 ↦ f k = (0, 0)).card ≤ m ↔
      countFin7 (fun k ↦ isZeroPair (f k)) ≤ m := by
  rw [card_filter_fin7_eq_countFin7]
  have hfun : (fun k ↦ decide (f k = (0, 0))) = fun k ↦ isZeroPair (f k) := by
    ext k
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, isZeroPair_eq_true]
  rw [hfun]

private lemma card_filter_and3_eq_zero_le_iff (f1 f2 f3 : Fin 7 → ZMod 5 × ZMod 5) (m : ℕ) :
    (Finset.univ.filter fun k : Fin 7 ↦
      f1 k = (0, 0) ∧ f2 k = (0, 0) ∧ f3 k = (0, 0)).card ≤ m ↔
      countFin7 (fun k ↦ isZeroPair (f1 k) && isZeroPair (f2 k) && isZeroPair (f3 k)) ≤ m := by
  rw [card_filter_fin7_eq_countFin7]
  have hfun : (fun k ↦ decide (f1 k = (0, 0) ∧ f2 k = (0, 0) ∧ f3 k = (0, 0))) =
      fun k ↦ isZeroPair (f1 k) && isZeroPair (f2 k) && isZeroPair (f3 k) := by
    ext k
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, isZeroPair_eq_true, and_assoc]
  rw [hfun]

private def allFin7 (p : Fin 7 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

private lemma allFin7_eq_true (p : Fin 7 → Bool) :
    allFin7 p = true ↔ ∀ i : Fin 7, p i = true := by
  simp only [allFin7, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

private def checkNoZero7 (M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)) : Bool :=
  allFin7 fun i ↦ allFin7 fun j ↦ !isZeroPair (M i j)

private lemma no_zero_of_checkNoZero7 {M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)}
    (h : checkNoZero7 M = true) : ∀ i j : Fin 7, M i j ≠ (0, 0) := by
  intro i j hij
  have hb := (allFin7_eq_true _).mp ((allFin7_eq_true _).mp h i) j
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isZeroPair_eq_true] at hb
  exact hb hij

private def checkDet2_7 (M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)) (zmax : ℕ) : Bool :=
  allFin7 fun r₁ ↦ allFin7 fun r₂ ↦
    if r₁ == r₂ then true
    else allFin7 fun a ↦
      if isZeroPair (M r₁ a) && isZeroPair (M r₂ a) then true
      else decide (countFin7 (fun k ↦
        isZeroPair (quadSub (quadMul 3 1 (M r₁ a) (M r₂ k))
          (quadMul 3 1 (M r₁ k) (M r₂ a)))) ≤ zmax)

private lemma det2_le_of_checkDet2_7 {M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)} {zmax : ℕ}
    (h : checkDet2_7 M zmax = true) :
    ∀ r₁ r₂ a : Fin 7, r₁ ≠ r₂ → (M r₁ a ≠ (0, 0) ∨ M r₂ a ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 7 ↦
        quadSub (quadMul 3 1 (M r₁ a) (M r₂ k))
          (quadMul 3 1 (M r₁ k) (M r₂ a)) = (0, 0)).card ≤ zmax := by
  intro r₁ r₂ a hr12 hcol
  have hb1 := (allFin7_eq_true _).mp ((allFin7_eq_true _).mp h r₁) r₂
  have hne_b : (r₁ == r₂) = false := beq_false_of_ne hr12
  simp only [hne_b, Bool.false_eq_true, ite_false] at hb1
  have hb2 := (allFin7_eq_true _).mp hb1 a
  have hzero_b : (isZeroPair (M r₁ a) && isZeroPair (M r₂ a)) = false := by
    rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, isZeroPair_eq_true, isZeroPair_eq_true]
    exact fun ⟨h1, h2⟩ ↦ hcol.elim (fun ha ↦ ha h1) (fun hb ↦ hb h2)
  simp only [hzero_b, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hb2
  exact (card_filter_eq_zero_le_iff _ zmax).mpr hb2

private def checkCr1_7 (M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)) : Bool :=
  allFin7 fun r₁ ↦ allFin7 fun r₂ ↦ allFin7 fun r₃ ↦
    if !(decide (r₁ < r₂) && decide (r₂ < r₃)) then true
    else allFin7 fun a ↦ decide (countFin7 (fun k ↦
      isZeroPair (quadSub (quadMul 3 1 (M r₂ a) (M r₃ k)) (quadMul 3 1 (M r₃ a) (M r₂ k))) &&
      isZeroPair (quadSub (quadMul 3 1 (M r₃ a) (M r₁ k)) (quadMul 3 1 (M r₁ a) (M r₃ k))) &&
      isZeroPair (quadSub (quadMul 3 1 (M r₁ a) (M r₂ k)) (quadMul 3 1 (M r₂ a) (M r₁ k)))) ≤ 3)

private lemma cr1_le_of_checkCr1_7 {M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)}
    (h : checkCr1_7 M = true) :
    ∀ r₁ r₂ r₃ a : Fin 7, r₁ < r₂ → r₂ < r₃ →
      (Finset.univ.filter fun k : Fin 7 ↦
        quadSub (quadMul 3 1 (M r₂ a) (M r₃ k)) (quadMul 3 1 (M r₃ a) (M r₂ k)) = (0, 0) ∧
        quadSub (quadMul 3 1 (M r₃ a) (M r₁ k)) (quadMul 3 1 (M r₁ a) (M r₃ k)) = (0, 0) ∧
        quadSub (quadMul 3 1 (M r₁ a) (M r₂ k)) (quadMul 3 1 (M r₂ a) (M r₁ k)) = (0, 0)).card ≤
        3 := by
  intro r₁ r₂ r₃ a hr12 hr23
  have hb1 := (allFin7_eq_true _).mp ((allFin7_eq_true _).mp ((allFin7_eq_true _).mp h r₁) r₂) r₃
  have hlt : (!(decide (r₁ < r₂) && decide (r₂ < r₃))) = false := by
    simp [hr12, hr23]
  simp only [hlt, Bool.false_eq_true, ite_false] at hb1
  have hb2 := (allFin7_eq_true _).mp hb1 a
  rw [decide_eq_true_eq] at hb2
  exact (card_filter_and3_eq_zero_le_iff _ _ _ 3).mpr hb2

private def natToZMod5Pair (x : ℕ × ℕ) : ZMod 5 × ZMod 5 :=
  ((x.1 : ZMod 5), (x.2 : ZMod 5))

private def isZeroNat5 (x : ℕ × ℕ) : Bool :=
  (x.1 % 5 == 0) && (x.2 % 5 == 0)

private def quadAddNat5 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + y.1) % 5, (x.2 + y.2) % 5)

private def quadSubNat5 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + 5 - y.1 % 5) % 5, (x.2 + 5 - y.2 % 5) % 5)

private def quadMulNat5 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 3 * x.2 * y.2) % 5, (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) % 5)

private lemma mod5_zmod_eq (a : ℕ) : ((a % 5 : ℕ) : ZMod 5) = (a : ZMod 5) := by
  have h := congrArg (Nat.cast (R := ZMod 5)) (Nat.mod_add_div a 5)
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [Nat.cast_add, Nat.cast_mul, h5, zero_mul, add_zero] at h
  exact h

private lemma mod5_eq_zero_iff_zmod (a : ℕ) : a % 5 = 0 ↔ (a : ZMod 5) = 0 := by
  rw [← mod5_zmod_eq a]
  have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
  generalize a % 5 = r at hlt ⊢
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma isZeroNat5_eq_true (x : ℕ × ℕ) :
    isZeroNat5 x = true ↔ natToZMod5Pair x = (0, 0) := by
  rcases x with ⟨a, b⟩
  simp only [isZeroNat5, natToZMod5Pair, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq,
    mod5_eq_zero_iff_zmod]

private lemma natToZMod5Pair_add (x y : ℕ × ℕ) :
    natToZMod5Pair (quadAddNat5 x y) = quadAdd (natToZMod5Pair x) (natToZMod5Pair y) := by
  change ((((x.1 + y.1) % 5 : ℕ) : ZMod 5), (((x.2 + y.2) % 5 : ℕ) : ZMod 5)) =
    ((x.1 : ZMod 5) + (y.1 : ZMod 5), (x.2 : ZMod 5) + (y.2 : ZMod 5))
  simp only [mod5_zmod_eq, Nat.cast_add]

private lemma natToZMod5Pair_sub (x y : ℕ × ℕ) :
    natToZMod5Pair (quadSubNat5 x y) = quadSub (natToZMod5Pair x) (natToZMod5Pair y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  have hsub : ∀ a b : ℕ, ((a + 5 - b % 5 : ℕ) : ZMod 5) = (a : ZMod 5) - (b : ZMod 5) := by
    intro a b
    have hle : b % 5 ≤ a + 5 := (Nat.mod_lt b (by decide)).le.trans (Nat.le_add_left 5 a)
    have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
    have hc := congrArg (Nat.cast (R := ZMod 5)) (Nat.sub_add_cancel hle)
    rw [Nat.cast_add, Nat.cast_add, h5, add_zero, mod5_zmod_eq] at hc
    exact eq_sub_of_add_eq hc
  simp only [natToZMod5Pair, quadSubNat5, quadSub_apply, mod5_zmod_eq, hsub]

private lemma natToZMod5Pair_mul (x y : ℕ × ℕ) :
    natToZMod5Pair (quadMulNat5 x y) = quadMul 3 1 (natToZMod5Pair x) (natToZMod5Pair y) := by
  have h3 : ((3 : ℕ) : ZMod 5) = 3 := by decide
  change ((((x.1 * y.1 + 3 * x.2 * y.2) % 5 : ℕ) : ZMod 5),
      (((x.1 * y.2 + x.2 * y.1 + x.2 * y.2) % 5 : ℕ) : ZMod 5)) =
    ((x.1 : ZMod 5) * (y.1 : ZMod 5) + 3 * (x.2 : ZMod 5) * (y.2 : ZMod 5),
      (x.1 : ZMod 5) * (y.2 : ZMod 5) + (x.2 : ZMod 5) * (y.1 : ZMod 5) +
        1 * (x.2 : ZMod 5) * (y.2 : ZMod 5))
  simp only [mod5_zmod_eq, Nat.cast_add, Nat.cast_mul, h3, one_mul]

private def ex55PRow0Nat : ℕ → ℕ × ℕ
  | 0 => (2, 0) | 1 => (1, 0) | 2 => (1, 2) | 3 => (2, 2)
  | 4 => (3, 3) | 5 => (4, 3) | _ => (4, 0)

private def ex55QRow0Nat : ℕ → ℕ × ℕ
  | 0 => (0, 3) | 1 => (2, 1) | 2 => (3, 4) | 3 => (4, 3)
  | 4 => (4, 2) | 5 => (4, 1) | _ => (1, 1)

private lemma ex55PRow0_eq_nat (d : Fin 7) :
    ex55PRow0 d = natToZMod5Pair (ex55PRow0Nat d.val) := by
  fin_cases d <;> decide

private lemma ex55QRow0_eq_nat (d : Fin 7) :
    ex55QRow0 d = natToZMod5Pair (ex55QRow0Nat d.val) := by
  fin_cases d <;> decide

private def all7Nat (p : ℕ → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

private lemma all7Nat_eq_true (p : ℕ → Bool) :
    all7Nat p = true ↔ ∀ i : Fin 7, p i.val = true := by
  simp only [all7Nat, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

private def count7Nat (p : ℕ → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
    (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
    (if p 6 then 1 else 0)

private lemma count7Nat_eq_sum (p : ℕ → Bool) :
    count7Nat p = ∑ k : Fin 7, if p k.val = true then 1 else 0 := by
  rw [Fin.sum_univ_seven]
  simp [count7Nat]

private def circEntryNat (row : ℕ → ℕ × ℕ) (i j : ℕ) : ℕ × ℕ :=
  row ((7 + j - i) % 7)

private def checkCr2CircNat7 (row : ℕ → ℕ × ℕ) : Bool :=
  all7Nat fun r2 ↦ all7Nat fun r3 ↦
    if !(decide (0 < r2) && decide (r2 < r3)) then true
    else all7Nat fun ca ↦ all7Nat fun cb ↦
      if ca == cb then true
      else
        let a1 := circEntryNat row 0 ca
        let b1 := circEntryNat row 0 cb
        let a2 := circEntryNat row r2 ca
        let b2 := circEntryNat row r2 cb
        let a3 := circEntryNat row r3 ca
        let b3 := circEntryNat row r3 cb
        let d1 := quadSubNat5 (quadMulNat5 a2 b3) (quadMulNat5 a3 b2)
        let d2 := quadSubNat5 (quadMulNat5 a3 b1) (quadMulNat5 a1 b3)
        let d3 := quadSubNat5 (quadMulNat5 a1 b2) (quadMulNat5 a2 b1)
        if isZeroNat5 d1 && isZeroNat5 d2 && isZeroNat5 d3 then true
        else decide (count7Nat (fun k ↦ isZeroNat5 (quadAddNat5 (quadAddNat5
          (quadMulNat5 d1 (circEntryNat row 0 k)) (quadMulNat5 d2 (circEntryNat row r2 k)))
          (quadMulNat5 d3 (circEntryNat row r3 k)))) ≤ 3)

private lemma cr2_le_of_checkCr2CircNat7 {rowZ : Fin 7 → ZMod 5 × ZMod 5} {rowNat : ℕ → ℕ × ℕ}
    (hrow : ∀ d : Fin 7, rowZ d = natToZMod5Pair (rowNat d.val))
    (hchk : checkCr2CircNat7 rowNat = true) :
    let M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5) := Matrix.of fun i j : Fin 7 ↦ rowZ (j - i)
    ∀ r₁ r₂ r₃ ca cb : Fin 7, r₁ < r₂ → r₂ < r₃ → ca < cb →
      (quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb)) (quadMul 3 1 (M r₃ ca) (M r₂ cb)) ≠ (0, 0) ∨
       quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb)) (quadMul 3 1 (M r₁ ca) (M r₃ cb)) ≠ (0, 0) ∨
       quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb)) (quadMul 3 1 (M r₂ ca) (M r₁ cb)) ≠ (0, 0)) →
      (Finset.univ.filter fun k : Fin 7 ↦
        quadAdd (quadAdd
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb))
            (quadMul 3 1 (M r₃ ca) (M r₂ cb))) (M r₁ k))
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb))
            (quadMul 3 1 (M r₁ ca) (M r₃ cb))) (M r₂ k)))
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb))
            (quadMul 3 1 (M r₂ ca) (M r₁ cb))) (M r₃ k)) = (0, 0)).card ≤ 3 := by
  intro M r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr
  have hsub_val : ∀ a b : Fin 7, (a - b).val = (7 + a.val - b.val) % 7 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  let r₂' : Fin 7 := r₂ - r₁
  let r₃' : Fin 7 := r₃ - r₁
  let ca' : Fin 7 := ca - r₁
  let cb' : Fin 7 := cb - r₁
  have h0r2 : 0 < r₂'.val := by
    have h1 : r₁.val < r₂.val := hr12
    have h2 : r₂.val < 7 := r₂.isLt
    have hv := hsub_val r₂ r₁
    change 0 < (r₂ - r₁).val
    omega
  have hr23' : r₂'.val < r₃'.val := by
    have h1 : r₁.val < r₂.val := hr12
    have h2 : r₂.val < r₃.val := hr23
    have h3 : r₃.val < 7 := r₃.isLt
    have hv2 := hsub_val r₂ r₁
    have hv3 := hsub_val r₃ r₁
    change (r₂ - r₁).val < (r₃ - r₁).val
    omega
  have hca_ne_cb : ca'.val ≠ cb'.val := by
    intro h
    exact hcab.ne (sub_left_inj.mp (Fin.ext h))
  have hM_shift : ∀ u v : Fin 7,
      M u v = natToZMod5Pair (circEntryNat rowNat (u - r₁).val (v - r₁).val) := by
    intro u v
    simp only [M, Matrix.of_apply, circEntryNat]
    have hvu : v - u = (v - r₁) - (u - r₁) := by abel
    rw [hvu, hrow, hsub_val (v - r₁) (u - r₁)]
  have hr1_shift : (r₁ - r₁).val = 0 := by simp
  have h0_eq : ∀ j, circEntryNat rowNat 0 j = circEntryNat rowNat (r₁ - r₁).val j :=
    fun j ↦ by rw [hr1_shift]
  have hb1 := (all7Nat_eq_true _).mp ((all7Nat_eq_true _).mp hchk r₂') r₃'
  have hcond1 : (!(decide (0 < r₂'.val) && decide (r₂'.val < r₃'.val))) = false := by
    simp [h0r2, hr23']
  simp only [hcond1, Bool.false_eq_true, ite_false] at hb1
  have hb2 := (all7Nat_eq_true _).mp ((all7Nat_eq_true _).mp hb1 ca') cb'
  have hcond2 : (ca'.val == cb'.val) = false := beq_false_of_ne hca_ne_cb
  simp only [hcond2, Bool.false_eq_true, ite_false] at hb2
  have hnz :
      (isZeroNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat r₂'.val ca'.val)
          (circEntryNat rowNat r₃'.val cb'.val))
        (quadMulNat5 (circEntryNat rowNat r₃'.val ca'.val)
          (circEntryNat rowNat r₂'.val cb'.val))) &&
       isZeroNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat r₃'.val ca'.val)
          (circEntryNat rowNat 0 cb'.val))
        (quadMulNat5 (circEntryNat rowNat 0 ca'.val)
          (circEntryNat rowNat r₃'.val cb'.val))) &&
       isZeroNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat 0 ca'.val)
          (circEntryNat rowNat r₂'.val cb'.val))
        (quadMulNat5 (circEntryNat rowNat r₂'.val ca'.val)
          (circEntryNat rowNat 0 cb'.val)))) = false := by
    rw [Bool.eq_false_iff, ne_eq]
    simp only [Bool.and_eq_true, isZeroNat5_eq_true, natToZMod5Pair_sub, natToZMod5Pair_mul,
      r₂', r₃', ca', cb', h0_eq, ← hM_shift]
    exact fun ⟨⟨h1, h2⟩, h3⟩ ↦
      hcr.elim (fun ha ↦ ha h1) (fun hbc ↦ hbc.elim (fun hb ↦ hb h2) (fun hc ↦ hc h3))
  simp only [hnz, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hb2
  rw [Finset.card_filter]
  have hsum :
      (∑ k : Fin 7, if
        quadAdd (quadAdd
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb))
            (quadMul 3 1 (M r₃ ca) (M r₂ cb))) (M r₁ k))
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb))
            (quadMul 3 1 (M r₁ ca) (M r₃ cb))) (M r₂ k)))
          (quadMul 3 1 (quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb))
            (quadMul 3 1 (M r₂ ca) (M r₁ cb))) (M r₃ k)) = (0, 0) then 1 else 0) =
      count7Nat (fun k ↦ isZeroNat5 (quadAddNat5 (quadAddNat5
        (quadMulNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat r₂'.val ca'.val)
            (circEntryNat rowNat r₃'.val cb'.val))
          (quadMulNat5 (circEntryNat rowNat r₃'.val ca'.val)
            (circEntryNat rowNat r₂'.val cb'.val)))
          (circEntryNat rowNat 0 k))
        (quadMulNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat r₃'.val ca'.val)
            (circEntryNat rowNat 0 cb'.val))
          (quadMulNat5 (circEntryNat rowNat 0 ca'.val)
            (circEntryNat rowNat r₃'.val cb'.val)))
          (circEntryNat rowNat r₂'.val k)))
        (quadMulNat5 (quadSubNat5 (quadMulNat5 (circEntryNat rowNat 0 ca'.val)
            (circEntryNat rowNat r₂'.val cb'.val))
          (quadMulNat5 (circEntryNat rowNat r₂'.val ca'.val)
            (circEntryNat rowNat 0 cb'.val)))
          (circEntryNat rowNat r₃'.val k)))) := by
    rw [count7Nat_eq_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-r₁)) _ _ fun k ↦ ?_
    simp only [Equiv.coe_addRight, ← sub_eq_add_neg, isZeroNat5_eq_true, natToZMod5Pair_add,
      natToZMod5Pair_sub, natToZMod5Pair_mul, r₂', r₃', ca', cb', h0_eq, ← hM_shift]
  exact hsum ▸ hb2

private lemma example_5_5_dist_lower (β : (GaloisField 5 2)ˣ)
    (hβ : IsPrimitiveRoot β (25 - 1)) (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    7 ≤ ((Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) (GaloisField 5 2))
      (example55ParityMatrix β)).generatedBy :
        Set (Fin 7 ⊕ Fin 7 → GaloisField 5 2)).hammingMinDist := by
  obtain ⟨b, hb_eq, hsq, hnot_base⟩ := gf25_quad_props hβ hv2
  have hdet_eval_iff : ∀ x1 y1 x2 y2 : ZMod 5 × ZMod 5,
      quadEval b x1 * quadEval b y1 - quadEval b x2 * quadEval b y2 = 0 ↔
      quadSub (quadMul 3 1 x1 y1) (quadMul 3 1 x2 y2) = (0, 0) := by
    intro x1 y1 x2 y2
    rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub, quadEval_eq_zero_iff hnot_base]
  have hcr3_eval_iff : ∀ a1 b1 a2 b2 a3 b3 c1 c2 c3 : ZMod 5 × ZMod 5,
      (quadEval b a2 * quadEval b b3 - quadEval b a3 * quadEval b b2) * quadEval b c1 +
      (quadEval b a3 * quadEval b b1 - quadEval b a1 * quadEval b b3) * quadEval b c2 +
      (quadEval b a1 * quadEval b b2 - quadEval b a2 * quadEval b b1) * quadEval b c3 = 0 ↔
      quadAdd (quadAdd
        (quadMul 3 1 (quadSub (quadMul 3 1 a2 b3) (quadMul 3 1 a3 b2)) c1)
        (quadMul 3 1 (quadSub (quadMul 3 1 a3 b1) (quadMul 3 1 a1 b3)) c2))
        (quadMul 3 1 (quadSub (quadMul 3 1 a1 b2) (quadMul 3 1 a2 b1)) c3) = (0, 0) := by
    intro a1 b1 a2 b2 a3 b3 c1 c2 c3
    rw [← quadEval_mul hsq a2 b3, ← quadEval_mul hsq a3 b2, ← quadEval_sub,
      ← quadEval_mul hsq a3 b1, ← quadEval_mul hsq a1 b3, ← quadEval_sub,
      ← quadEval_mul hsq a1 b2, ← quadEval_mul hsq a2 b1, ← quadEval_sub,
      ← quadEval_mul hsq _ c1, ← quadEval_mul hsq _ c2, ← quadEval_mul hsq _ c3,
      ← quadEval_add, ← quadEval_add, quadEval_eq_zero_iff hnot_base]
  let Q : Matrix (Fin 7) (Fin 7) (GaloisField 5 2) := ex55QMat.map (quadEval b)
  have hP_eq : example55ParityMatrix β = ex55PMat.map (quadEval b) :=
    example55ParityMatrix_eq_map β hv2 hb_eq hsq
  have hPQ : example55ParityMatrix β * Q = 1 := by
    rw [hP_eq]
    exact quad_matrix_mul_eq_one hsq ex55PMat ex55QMat (by decide)
  have hP_no0 : ∀ i j : Fin 7, ex55PMat i j ≠ (0, 0) :=
    no_zero_of_checkNoZero7 (by decide : checkNoZero7 ex55PMat = true)
  have hQ_no0 : ∀ i j : Fin 7, ex55QMat i j ≠ (0, 0) :=
    no_zero_of_checkNoZero7 (by decide : checkNoZero7 ex55QMat = true)
  have hP_det2 := det2_le_of_checkDet2_7 (by decide : checkDet2_7 ex55PMat 2 = true)
  have hQ_det2 := det2_le_of_checkDet2_7 (by decide : checkDet2_7 ex55QMat 2 = true)
  have hP_cr1 := cr1_le_of_checkCr1_7 (by decide : checkCr1_7 ex55PMat = true)
  have hQ_cr1 := cr1_le_of_checkCr1_7 (by decide : checkCr1_7 ex55QMat = true)
  have hP_cr2 := cr2_le_of_checkCr2CircNat7 ex55PRow0_eq_nat
    (by decide : checkCr2CircNat7 ex55PRow0Nat = true)
  have hQ_cr2 := cr2_le_of_checkCr2CircNat7 ex55QRow0_eq_nat
    (by decide : checkCr2CircNat7 ex55QRow0Nat = true)
  have hbound : ∀ (M : Matrix (Fin 7) (Fin 7) (ZMod 5 × ZMod 5)),
      (∀ i j, M i j ≠ (0, 0)) →
      (∀ r₁ r₂ a, r₁ ≠ r₂ → (M r₁ a ≠ (0, 0) ∨ M r₂ a ≠ (0, 0)) →
        (Finset.univ.filter fun k ↦ quadSub (quadMul 3 1 (M r₁ a) (M r₂ k))
          (quadMul 3 1 (M r₁ k) (M r₂ a)) = (0, 0)).card ≤ 2) →
      (∀ r₁ r₂ r₃ a, r₁ < r₂ → r₂ < r₃ →
        (Finset.univ.filter fun k ↦
          quadSub (quadMul 3 1 (M r₂ a) (M r₃ k)) (quadMul 3 1 (M r₃ a) (M r₂ k)) = (0, 0) ∧
          quadSub (quadMul 3 1 (M r₃ a) (M r₁ k)) (quadMul 3 1 (M r₁ a) (M r₃ k)) = (0, 0) ∧
          quadSub (quadMul 3 1 (M r₁ a) (M r₂ k)) (quadMul 3 1 (M r₂ a) (M r₁ k)) = (0, 0)).card ≤
          3) →
      (∀ r₁ r₂ r₃ ca cb, r₁ < r₂ → r₂ < r₃ → ca < cb →
        (quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb)) (quadMul 3 1 (M r₃ ca) (M r₂ cb)) ≠ (0, 0) ∨
         quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb)) (quadMul 3 1 (M r₁ ca) (M r₃ cb)) ≠ (0, 0) ∨
         quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb)) (quadMul 3 1 (M r₂ ca) (M r₁ cb)) ≠ (0, 0)) →
        (Finset.univ.filter fun k ↦
          quadAdd (quadAdd
            (quadMul 3 1 (quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb))
              (quadMul 3 1 (M r₃ ca) (M r₂ cb))) (M r₁ k))
            (quadMul 3 1 (quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb))
              (quadMul 3 1 (M r₁ ca) (M r₃ cb))) (M r₂ k)))
            (quadMul 3 1 (quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb))
              (quadMul 3 1 (M r₂ ca) (M r₁ cb))) (M r₃ k)) = (0, 0)).card ≤ 3) →
      ∀ a : Fin 7 → GaloisField 5 2, a ≠ 0 → hammingNorm a ≤ 3 →
        7 ≤ hammingNorm a + hammingNorm (a ᵥ* M.map (quadEval b)) := by
    intro M hno0 hd2 hc1 hc2 a ha0 hale
    have hpos : 0 < hammingNorm a := Finset.card_pos.mpr
      (let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2 ∨ hammingNorm a = 3) with
      h1 | h2 | h3
    · have h := weight1_ge_of_no_zero (M.map (quadEval b))
        (fun i j ↦ by
          simp only [Matrix.map_apply, ne_eq, quadEval_eq_zero_iff hnot_base]
          exact hno0 i j) a h1
      omega
    · have h := weight2_ge_of_det2_bound (M.map (quadEval b)) 2
        (fun r₁ r₂ hr12 ↦ by
          have hempty : (Finset.univ.filter fun k : Fin 7 ↦
              (M.map (quadEval b)) r₁ k = 0 ∧ (M.map (quadEval b)) r₂ k = 0) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h0'
            simp only [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at h0'
            exact absurd h0' (hno0 r₁ k)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
        (fun r₁ r₂ col hr12 hcol ↦ by
          have hcol' : M r₁ col ≠ (0, 0) ∨ M r₂ col ≠ (0, 0) := by
            rcases hcol with h1' | h2'
            · left; simpa [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h1'
            · right; simpa [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h2'
          refine (Finset.card_le_card ?_).trans (hd2 r₁ r₂ col hr12 hcol')
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Matrix.map_apply] at hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hdet_eval_iff _ _ _ _).mp hkp⟩) a h2
      omega
    · have h := weight3_ge_of_cross3_bound (M.map (quadEval b)) 3
        (fun r₁ r₂ r₃ hr12 hr23 ↦ by
          have hempty : (Finset.univ.filter fun k : Fin 7 ↦
              (M.map (quadEval b)) r₁ k = 0 ∧ (M.map (quadEval b)) r₂ k = 0 ∧
              (M.map (quadEval b)) r₃ k = 0) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h0'
            simp only [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at h0'
            exact absurd h0' (hno0 r₁ k)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
        (fun r₁ r₂ r₃ col hr12 hr23 _ ↦ by
          refine (Finset.card_le_card ?_).trans (hc1 r₁ r₂ r₃ col hr12 hr23)
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Matrix.map_apply] at hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            ⟨(hdet_eval_iff _ _ _ _).mp hkp.1,
             (hdet_eval_iff _ _ _ _).mp hkp.2.1,
             (hdet_eval_iff _ _ _ _).mp hkp.2.2⟩⟩)
        (fun r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr ↦ by
          have hcr' :
              quadSub (quadMul 3 1 (M r₂ ca) (M r₃ cb))
                (quadMul 3 1 (M r₃ ca) (M r₂ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 3 1 (M r₃ ca) (M r₁ cb))
                (quadMul 3 1 (M r₁ ca) (M r₃ cb)) ≠ (0, 0) ∨
              quadSub (quadMul 3 1 (M r₁ ca) (M r₂ cb))
                (quadMul 3 1 (M r₂ ca) (M r₁ cb)) ≠ (0, 0) := by
            simp only [Matrix.map_apply, ne_eq, hdet_eval_iff] at hcr
            exact hcr
          refine (Finset.card_le_card ?_).trans (hc2 r₁ r₂ r₃ ca cb hr12 hr23 hcab hcr')
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Matrix.map_apply] at hkp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ k, (hcr3_eval_iff _ _ _ _ _ _ _ _ _).mp hkp⟩)
        a h3
      omega
  refine le_hammingMinDist_of_invertible_block (example55ParityMatrix β) Q hPQ 7 3 (by decide) ?_ ?_
  · rw [hP_eq]
    exact hbound ex55PMat hP_no0 hP_det2 hP_cr1 hP_cr2
  · exact hbound ex55QMat hQ_no0 hQ_det2 hQ_cr1 hQ_cr2

private lemma example_5_8_dist_lower (β : (GaloisField 5 2)ˣ)
    (hβ : IsPrimitiveRoot β (25 - 1)) (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    6 ≤ ((Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) (GaloisField 5 2))
      (example58ParityMatrix β)).generatedBy :
        Set (Fin 7 ⊕ Fin 7 → GaloisField 5 2)).hammingMinDist := by
  obtain ⟨b, hb_eq, hsq, hnot_base⟩ := gf25_quad_props hβ hv2
  have hdet_eval_iff : ∀ x1 y1 x2 y2 : ZMod 5 × ZMod 5,
      quadEval b x1 * quadEval b y1 - quadEval b x2 * quadEval b y2 = 0 ↔
      quadSub (quadMul 3 1 x1 y1) (quadMul 3 1 x2 y2) = (0, 0) := by
    intro x1 y1 x2 y2
    rw [← quadEval_mul hsq, ← quadEval_mul hsq, ← quadEval_sub, quadEval_eq_zero_iff hnot_base]
  let Q : Matrix (Fin 7) (Fin 7) (GaloisField 5 2) := ex58QMat.map (quadEval b)
  have hP_eq : example58ParityMatrix β = ex58PMat.map (quadEval b) :=
    example58ParityMatrix_eq_map β hv2 hb_eq hsq
  have hPQ : example58ParityMatrix β * Q = 1 := by
    rw [hP_eq]
    exact quad_matrix_mul_eq_one hsq ex58PMat ex58QMat (by decide)
  have hP_no0 : ∀ i j : Fin 7, ex58PMat i j ≠ (0, 0) :=
    no_zero_of_checkNoZero7 (by decide : checkNoZero7 ex58PMat = true)
  have hP_det2 := det2_le_of_checkDet2_7 (by decide : checkDet2_7 ex58PMat 3 = true)
  have hQ_z0 : ∀ r₁ r₂ : Fin 7, r₁ ≠ r₂ →
      (Finset.univ.filter fun k : Fin 7 ↦
        ex58QMat r₁ k = (0, 0) ∧ ex58QMat r₂ k = (0, 0)).card ≤ 3 := by decide
  have hQ_det2 := det2_le_of_checkDet2_7 (by decide : checkDet2_7 ex58QMat 3 = true)
  refine le_hammingMinDist_of_invertible_block (example58ParityMatrix β) Q hPQ 6 2 (by decide) ?_ ?_
  · intro a ha0 hale
    rw [hP_eq]
    have hpos : 0 < hammingNorm a := Finset.card_pos.mpr
      (let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2) with h1 | h2
    · have h := weight1_ge_of_no_zero (ex58PMat.map (quadEval b))
        (fun i j ↦ by
          simp only [Matrix.map_apply, ne_eq, quadEval_eq_zero_iff hnot_base]
          exact hP_no0 i j) a h1
      omega
    · have h := weight2_ge_of_det2_bound (ex58PMat.map (quadEval b)) 3
        (fun r₁ r₂ hr12 ↦ by
          have hempty : (Finset.univ.filter fun k : Fin 7 ↦
              (ex58PMat.map (quadEval b)) r₁ k = 0 ∧
              (ex58PMat.map (quadEval b)) r₂ k = 0) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h0'
            simp only [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at h0'
            exact absurd h0' (hP_no0 r₁ k)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
        (fun r₁ r₂ col hr12 hcol ↦ by
          have hcol' : ex58PMat r₁ col ≠ (0, 0) ∨ ex58PMat r₂ col ≠ (0, 0) := by
            rcases hcol with h1' | h2'
            · left; simpa [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h1'
            · right; simpa [Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h2'
          refine (Finset.card_le_card ?_).trans (hP_det2 r₁ r₂ col hr12 hcol')
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Matrix.map_apply] at hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hdet_eval_iff _ _ _ _).mp hkp⟩) a h2
      omega
  · intro a ha0 hale
    have hpos : 0 < hammingNorm a := Finset.card_pos.mpr
      (let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2) with h1 | h2
    · have hcard1 : (Finset.univ.filter fun i : Fin 7 ↦ a i ≠ 0).card = 1 := h1
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr₀_ne : a r₀ ≠ 0 := by
        have : r₀ ∈ Finset.univ.filter fun i : Fin 7 ↦ a i ≠ 0 :=
          hr₀_eq ▸ Finset.mem_singleton_self r₀
        exact (Finset.mem_filter.mp this).2
      have haQ : ∀ j : Fin 7, (a ᵥ* Q) j = a r₀ * Q r₀ j := fun j ↦ by
        rw [Matrix.vecMul_apply, dotProduct,
          sum_eq_sum_filter_ne_zero a _ (fun i hi ↦ by rw [hi, zero_mul]),
          hr₀_eq, Finset.sum_singleton, Matrix.col_apply]
      have hrow_norm : 5 ≤ (Finset.univ.filter fun j : Fin 7 ↦ ex58QMat r₀ j ≠ (0, 0)).card := by
        fin_cases r₀ <;> decide
      have hcard_eq : (Finset.univ.filter fun j : Fin 7 ↦ (a ᵥ* Q) j ≠ 0) =
          Finset.univ.filter fun j : Fin 7 ↦ ex58QMat r₀ j ≠ (0, 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, haQ j, mul_ne_zero_iff, Q,
          Matrix.map_apply, ne_eq, quadEval_eq_zero_iff hnot_base]
        exact and_iff_right hr₀_ne
      rw [h1, hammingNorm, hcard_eq]
      omega
    · have h := weight2_ge_of_det2_bound Q 3
        (fun r₁ r₂ hr12 ↦ by
          refine (Finset.card_le_card ?_).trans (hQ_z0 r₁ r₂ hr12)
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Q, Matrix.map_apply, quadEval_eq_zero_iff hnot_base] at hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkp⟩)
        (fun r₁ r₂ col hr12 hcol ↦ by
          have hcol' : ex58QMat r₁ col ≠ (0, 0) ∨ ex58QMat r₂ col ≠ (0, 0) := by
            rcases hcol with h1' | h2'
            · left; simpa [Q, Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h1'
            · right; simpa [Q, Matrix.map_apply, quadEval_eq_zero_iff hnot_base] using h2'
          refine (Finset.card_le_card ?_).trans (hQ_det2 r₁ r₂ col hr12 hcol')
          intro k hk
          have hkp := (Finset.mem_filter.mp hk).2
          simp only [Q, Matrix.map_apply] at hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hdet_eval_iff _ _ _ _).mp hkp⟩) a h2
      omega

private lemma zmod7_units_three_pows (α : (ZMod 7)ˣ) (hα : (α : ZMod 7) = 3) :
    ((1 : ℕ) : ZMod 7) = ((α ^ 0 : (ZMod 7)ˣ) : ZMod 7) ∧
    ((2 : ℕ) : ZMod 7) = ((α ^ 2 : (ZMod 7)ˣ) : ZMod 7) ∧
    ((3 : ℕ) : ZMod 7) = ((α ^ 1 : (ZMod 7)ˣ) : ZMod 7) ∧
    ((4 : ℕ) : ZMod 7) = ((α ^ 4 : (ZMod 7)ˣ) : ZMod 7) ∧
    ((5 : ℕ) : ZMod 7) = ((α ^ 5 : (ZMod 7)ˣ) : ZMod 7) ∧
    ((6 : ℕ) : ZMod 7) = ((α ^ 3 : (ZMod 7)ˣ) : ZMod 7) := by
  simp only [Units.val_pow_eq_pow_val, hα]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-!
### Example 5.5 (`[14, 7, 7]_{25}` Almost MDS) and Example 5.8 (`[14, 7, 6]_{25}`)
-/

/-- Identification of the Example 5.5 parity matrix over `GaloisField 5 2` for `r = 7, m = 1,
N = 6` with `example55ParityMatrix` when `α = 3` in `(ZMod 7)ˣ` and `β ^ 6 = 2`. -/
theorem example_5_5_matrix
    (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    (codeMatrix (mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_five_two) (by decide : 6 ∣ 7 - 1)
      (by decide : 6 ∣ 25 - 1)) ((β ^ ((25 - 1) / 4) : (GaloisField 5 2)ˣ) :
        GaloisField 5 2)).submatrix
      (ZMod.finEquiv 7).toEquiv (ZMod.finEquiv 7).toEquiv = example55ParityMatrix β := by
  let α : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
    (card_units_sub_one card_galoisField_five_two) (by decide : 6 ∣ 7 - 1) (by decide : 6 ∣ 25 - 1)
  have h12 : (β : GaloisField 5 2) ^ 12 = 4 := by
    have h := congrArg (· ^ 2) hv2
    linear_combination h
  have hφ_pow : ∀ k : ℕ, (φ (α ^ k) : GaloisField 5 2) =
      ((β ^ (4 * k) : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    intro k
    have h := congrArg (fun u : (GaloisField 5 2)ˣ ↦ (u : GaloisField 5 2))
      (mulHomOfPrimRoots_apply_pow hα hβ (card_units_sub_one (ZMod.card 7))
        (card_units_sub_one card_galoisField_five_two) (by decide : 6 ∣ 7 - 1)
        (by decide : 6 ∣ 25 - 1) k)
    rw [← pow_mul] at h
    convert h using 2
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := zmod7_units_three_pows α rfl
  have hsub (i j : Fin 7) :
      (ZMod.finEquiv 7 j : ZMod 7) - (ZMod.finEquiv 7 i : ZMod 7) =
        (((j - i : Fin 7).val : ℕ) : ZMod 7) := by
    rw [← map_sub (ZMod.finEquiv 7) j i]
    generalize j - i = d
    fin_cases d <;> rfl
  ext i j
  simp only [Matrix.submatrix_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    example55ParityMatrix, Matrix.of_apply, codeMatrix_apply, hsub]
  generalize j - i = d
  fin_cases d
  · simp [codeMatrixEntry_zero, Units.val_pow_eq_pow_val, hv2]
  · rw [hu1, codeMatrixEntry_units, hφ_pow 0]; simp
  · rw [hu2, codeMatrixEntry_units, hφ_pow 2]; simp
  · rw [hu3, codeMatrixEntry_units, hφ_pow 1]; simp
  · rw [hu4, codeMatrixEntry_units, hφ_pow 4]; simp
  · rw [hu5, codeMatrixEntry_units, hφ_pow 5]; simp
  · rw [hu6, codeMatrixEntry_units, hφ_pow 3, Units.val_pow_eq_pow_val]; simp [h12]

/-- For `r = 7, m = 1, N = 6, p = 5, q = 25`, `α = 3`, and `β ^ 6 = 2`, `C` is a `[14, 7, 7]_{25}`
Almost MDS linear code with one-dimensional Euclidean hull, and `C.hull` is a `[14, 1, 14]_{25}`
code spanned by `(1, …, 1, 2, …, 2)`. -/
theorem example_5_5
    (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    let F25 := GaloisField 5 2
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_five_two) (by decide : 6 ∣ 7 - 1)
      (by decide : 6 ∣ 25 - 1)
    let v : F25 := ((β ^ ((25 - 1) / 4) : F25ˣ) : F25)
    let C := systematicCode φ v
    C.IsOneDimHull ∧
      Module.finrank F25 C = 7 ∧
      (C : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 7 ∧
      C.IsAlmostMDS ∧
      C.hull = Submodule.span F25 {hullGenerator (2 : F25)} ∧
      (C.hull : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 14 := by
  intro F25 φ v C
  have hv_eq : v = 2 := by simpa [v] using hv2
  have h1dim : C.IsOneDimHull :=
    isOneDimHull_of_odd_div (by decide : Nat.Prime 7) (by decide : Odd 7) (by decide : 0 < 1)
      (ZMod.card 7) (by decide : 1 < 6) (by decide : 6 ∣ 7 ^ 1 - 1) (by decide : Nat.Prime 5)
      (by decide : 5 ≠ 7) card_galoisField_five_two (by decide : 6 ∣ 25 - 1)
      (by decide : 4 ∣ 25 - 1) (by decide : Odd ((7 ^ 1 - 1) / 6)) hα hβ
  have hcard7 : Fintype.card (ZMod 7) = 7 ^ 1 := by rw [ZMod.card, pow_one]
  have hdim : Module.finrank F25 C = 7 := by
    simpa using finrank_systematicCode_of_card_eq hcard7 φ v
  have hperm : TauCeti.IsPermutationEquivalent C
      (Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) F25) (example55ParityMatrix β)).generatedBy := by
    rw [← example_5_5_matrix hα β hβ hv2]
    exact systematicCode_perm_submatrix φ v (ZMod.finEquiv 7).toEquiv
  obtain ⟨b, hb_eq, hsq, hnot_base⟩ := gf25_quad_props hβ hv2
  have hP_eq : example55ParityMatrix β = ex55PMat.map (quadEval b) :=
    example55ParityMatrix_eq_map β hv2 hb_eq hsq
  let a₀Coords : Fin 7 → ZMod 5 × ZMod 5 :=
    ![(1, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  let a₀ : Fin 7 → F25 := fun i ↦ quadEval b (a₀Coords i)
  have ha₀_norm : hammingNorm a₀ = 2 := by
    have hflt : (Finset.univ.filter fun i : Fin 7 ↦ a₀ i ≠ 0) =
        Finset.univ.filter fun i : Fin 7 ↦ isZeroPair (a₀Coords i) = false := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, a₀,
        quadEval_eq_zero_iff hnot_base, Bool.eq_false_iff, isZeroPair_eq_true]
    rw [hammingNorm, hflt, card_filter_fin7_eq_countFin7]
    decide
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hnorm0 : hammingNorm a₀ = 0 := by
      rw [h0, hammingNorm, Finset.filter_false_of_mem (fun _ _ ↦ by simp), Finset.card_empty]
    omega
  have ha₀P_norm : hammingNorm (a₀ ᵥ* example55ParityMatrix β) = 5 := by
    have hsum : ∀ (s : Finset (Fin 7)) (f : Fin 7 → ZMod 5 × ZMod 5),
        quadEval b (∑ i ∈ s, f i) = ∑ i ∈ s, quadEval b (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [quadEval_zero]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change quadEval b (quadAdd (f x) (∑ i ∈ s, f i)) = _
        rw [quadEval_add, ih]
    have hflt : (Finset.univ.filter fun j : Fin 7 ↦ (a₀ ᵥ* example55ParityMatrix β) j ≠ 0) =
        Finset.univ.filter fun j : Fin 7 ↦
          isZeroPair (∑ i : Fin 7, quadMul 3 1 (a₀Coords i) (ex55PMat i j)) = false := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      have hval : (a₀ ᵥ* example55ParityMatrix β) j =
          quadEval b (∑ i : Fin 7, quadMul 3 1 (a₀Coords i) (ex55PMat i j)) := by
        rw [Matrix.vecMul_apply, dotProduct, hP_eq, hsum Finset.univ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a₀, Matrix.col_apply, Matrix.map_apply, quadEval_mul hsq]
      rw [hval, quadEval_eq_zero_iff hnot_base, ← isZeroPair_eq_true, Bool.eq_false_iff]
    rw [hammingNorm, hflt, card_filter_fin7_eq_countFin7]
    decide
  let G : Matrix (Fin 7) (Fin 7 ⊕ Fin 7) F25 :=
    Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) F25) (example55ParityMatrix β)
  have hx_mem : a₀ ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
  have hx_ne : a₀ ᵥ* G ≠ 0 := fun h0 ↦ ha₀_ne (funext fun i ↦ by
    simpa [G, Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun h0 (Sum.inl i))
  have hdist_le : (G.generatedBy : Set (Fin 7 ⊕ Fin 7 → F25)).hammingMinDist ≤ 7 := by
    calc (G.generatedBy : Set (Fin 7 ⊕ Fin 7 → F25)).hammingMinDist
        ≤ hammingNorm (a₀ ᵥ* G) :=
          Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hx_mem hx_ne
      _ = hammingNorm a₀ + hammingNorm (a₀ ᵥ* example55ParityMatrix β) :=
          hammingNorm_vecMul_one_fromCols (example55ParityMatrix β) a₀
      _ ≤ 7 := by omega
  have hdist : (C : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 7 :=
    hperm.hammingMinDist_eq.trans (le_antisymm hdist_le (example_5_5_dist_lower β hβ hv2))
  have hne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hamds : C.IsAlmostMDS := by
    rw [Submodule.isAlmostMDS_iff_of_ne_bot hne, hdim, hdist, Fintype.card_sum, ZMod.card 7]
  have hφ_ne : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ _ _ (by decide)
  have hv_sq : v ^ 2 = -1 := quarter_pow_sq_eq_neg_one card_galoisField_five_two (by decide) hβ
  obtain ⟨hhull_span, hhull_dist⟩ := hull_eq_span_hullGenerator hφ_ne hv_sq h1dim
  exact ⟨h1dim, hdim, hdist, hamds, by rw [← hv_eq]; exact hhull_span,
    by simpa [ZMod.card 7] using hhull_dist⟩

/-- Existence of primitive roots witnessing `example_5_5` and `example_5_8` (with `β ^ 6 = 2`). -/
theorem exists_example_5_5 :
    ∃ (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
      (β : (GaloisField 5 2)ˣ),
      IsPrimitiveRoot β (25 - 1) ∧ (β : GaloisField 5 2) ^ 6 = 2 := by
  let F25 := GaloisField 5 2
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  obtain ⟨γ, hγ_gen⟩ := IsCyclic.exists_generator (α := F25ˣ)
  have hcard_units : Fintype.card F25ˣ = 24 := by
    rw [Fintype.card_units]
    change Fintype.card (GaloisField 5 2) - 1 = 24
    rw [card_galoisField_five_two]
  have hγ : IsPrimitiveRoot γ (25 - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [show 25 - 1 = Fintype.card F25ˣ from hcard_units.symm]
      exact pow_card_eq_one
    · rw [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_card_of_forall_mem_zpowers hγ_gen,
        Nat.card_eq_fintype_card, hcard_units] at hl
      exact hl
  have hγ12 : (γ : F25) ^ 12 = -1 := by
    have h24 : (γ : F25) ^ 24 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hγ.pow_eq_one, Units.val_one]
    have hne1 : (γ : F25) ^ 12 ≠ 1 := fun h ↦
      hγ.pow_ne_one_of_pos_of_lt (by decide : 12 ≠ 0) (by decide : 12 < 25 - 1) (Units.ext h)
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination h24 :
        ((γ : F25) ^ 12 - 1) * ((γ : F25) ^ 12 + 1) = 0)).resolve_left (sub_ne_zero.mpr hne1))
  have hγ6_cases : (γ : F25) ^ 6 = 2 ∨ (γ : F25) ^ 6 = 3 := by
    have hprod : ((γ : F25) ^ 6 - 2) * ((γ : F25) ^ 6 - 3) = 0 := by
      linear_combination hγ12 - ((γ : F25) ^ 6 - 1) * h5
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1) :=
    isPrimitiveRoot_of_pow_eq_one _ (by decide) (by decide) (by decide)
  rcases hγ6_cases with h2 | h3
  · exact ⟨hα, γ, hγ, h2⟩
  · refine ⟨hα, γ ^ 7, hγ.pow_of_coprime 7 (by decide), ?_⟩
    simp only [Units.val_pow_eq_pow_val]
    calc ((γ : F25) ^ 7) ^ 6 = ((γ : F25) ^ 6) ^ 7 := by ring
      _ = 3 ^ 7 := by rw [h3]
      _ = 2 := by linear_combination 437 * h5

/-- Identification of the Example 5.8 parity matrix over `GaloisField 5 2` for `r = 7, m = 1,
N = 3` with `example58ParityMatrix` when `α = 3` in `(ZMod 7)ˣ` and `β ^ 6 = 2`. -/
theorem example_5_8_matrix
    (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    (codeMatrix (mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 7 - 1)
      (by decide : 3 ∣ 25 - 1)) ((β ^ ((25 - 1) / 4) : (GaloisField 5 2)ˣ) :
        GaloisField 5 2)).submatrix
      (ZMod.finEquiv 7).toEquiv (ZMod.finEquiv 7).toEquiv = example58ParityMatrix β := by
  let α : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
    (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 7 - 1) (by decide : 3 ∣ 25 - 1)
  have h24 : (β : GaloisField 5 2) ^ 24 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
  have hφ_pow : ∀ k : ℕ, (φ (α ^ k) : GaloisField 5 2) =
      ((β ^ (8 * k) : (GaloisField 5 2)ˣ) : GaloisField 5 2) := by
    intro k
    have h := congrArg (fun u : (GaloisField 5 2)ˣ ↦ (u : GaloisField 5 2))
      (mulHomOfPrimRoots_apply_pow hα hβ (card_units_sub_one (ZMod.card 7))
        (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 7 - 1)
        (by decide : 3 ∣ 25 - 1) k)
    rw [← pow_mul] at h
    convert h using 2
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := zmod7_units_three_pows α rfl
  have hsub (i j : Fin 7) :
      (ZMod.finEquiv 7 j : ZMod 7) - (ZMod.finEquiv 7 i : ZMod 7) =
        (((j - i : Fin 7).val : ℕ) : ZMod 7) := by
    rw [← map_sub (ZMod.finEquiv 7) j i]
    generalize j - i = d
    fin_cases d <;> rfl
  ext i j
  simp only [Matrix.submatrix_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    example58ParityMatrix, Matrix.of_apply, codeMatrix_apply, hsub]
  generalize j - i = d
  fin_cases d
  · simp [codeMatrixEntry_zero, Units.val_pow_eq_pow_val, hv2]
  · rw [hu1, codeMatrixEntry_units, hφ_pow 0]; simp
  · rw [hu2, codeMatrixEntry_units, hφ_pow 2]; simp
  · rw [hu3, codeMatrixEntry_units, hφ_pow 1]; simp
  · rw [hu4, codeMatrixEntry_units, hφ_pow 4, Units.val_pow_eq_pow_val]
    simp only [Units.val_pow_eq_pow_val]
    calc (β : GaloisField 5 2) ^ 32 = (β : GaloisField 5 2) ^ 24 * (β : GaloisField 5 2) ^ 8 := by
          ring
      _ = (β : GaloisField 5 2) ^ 8 := by rw [h24, one_mul]
  · rw [hu5, codeMatrixEntry_units, hφ_pow 5, Units.val_pow_eq_pow_val]
    simp only [Units.val_pow_eq_pow_val]
    calc (β : GaloisField 5 2) ^ 40 = (β : GaloisField 5 2) ^ 24 * (β : GaloisField 5 2) ^ 16 := by
          ring
      _ = (β : GaloisField 5 2) ^ 16 := by rw [h24, one_mul]
  · rw [hu6, codeMatrixEntry_units, hφ_pow 3, Units.val_pow_eq_pow_val]; simp [h24]

/-- For `r = 7, m = 1, N = 3, p = 5, q = 25`, `α = 3`, and `β ^ 6 = 2`, `C` is a `[14, 7, 6]_{25}`
linear code with one-dimensional Euclidean hull, and `C.hull` is a `[14, 1, 14]_{25}` code
spanned by `(1, …, 1, 2, …, 2)`. -/
theorem example_5_8
    (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hv2 : (β : GaloisField 5 2) ^ 6 = 2) :
    let F25 := GaloisField 5 2
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 7 - 1)
      (by decide : 3 ∣ 25 - 1)
    let v : F25 := ((β ^ ((25 - 1) / 4) : F25ˣ) : F25)
    let C := systematicCode φ v
    C.IsOneDimHull ∧
      Module.finrank F25 C = 7 ∧
      (C : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 6 ∧
      C.hull = Submodule.span F25 {hullGenerator (2 : F25)} ∧
      (C.hull : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 14 := by
  intro F25 φ v C
  have hv_eq : v = 2 := by simpa [v] using hv2
  have hq_ne : (φ (Units.mk0 ((25 : ℕ) : ZMod 7)
      (natCast_card_ne_zero (by decide : Nat.Prime 7) (by decide : 0 < 1) (ZMod.card 7)
        (by decide : Nat.Prime 5) card_galoisField_five_two (by decide : 5 ≠ 7))) : F25) ≠ 1 := by
    have hu25 : Units.mk0 ((25 : ℕ) : ZMod 7)
        (natCast_card_ne_zero (by decide : Nat.Prime 7) (by decide : 0 < 1) (ZMod.card 7)
          (by decide : Nat.Prime 5) card_galoisField_five_two (by decide : 5 ≠ 7)) =
        (Units.mk0 (3 : ZMod 7) (by decide)) ^ 4 := by ext; decide
    rw [hu25]
    have hmul := congrArg (fun u : F25ˣ ↦ (u : F25))
      (mulHomOfPrimRoots_apply_pow hα hβ (card_units_sub_one (ZMod.card 7))
        (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 7 - 1)
        (by decide : 3 ∣ 25 - 1) 4)
    have hmul' : (φ ((Units.mk0 (3 : ZMod 7) (by decide)) ^ 4) : F25) =
        ((β ^ 32 : F25ˣ) : F25) := by
      rw [← pow_mul] at hmul
      convert hmul using 2
    rw [hmul']
    intro h1
    have h32 : β ^ 32 = 1 := Units.ext (by simpa using h1)
    have h8 : β ^ 8 = 1 := by
      calc β ^ 8 = β ^ 24 * β ^ 8 := by rw [hβ.pow_eq_one, one_mul]
        _ = β ^ 32 := by rw [← pow_add]
        _ = 1 := h32
    exact hβ.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide : 8 < 25 - 1) h8
  have h1dim : C.IsOneDimHull :=
    isOneDimHull_of_even_div_of_map_card_ne_one (by decide : Nat.Prime 7) (by decide : 0 < 1)
      (ZMod.card 7) (by decide : 1 < 3) (by decide : 3 ∣ 7 ^ 1 - 1) (by decide : Nat.Prime 5)
      (by decide : 5 ≠ 7) card_galoisField_five_two (by decide : 3 ∣ 25 - 1)
      (by decide : 4 ∣ 25 - 1) (by decide : Even ((7 ^ 1 - 1) / 3)) hα hβ hq_ne
  have hcard7 : Fintype.card (ZMod 7) = 7 ^ 1 := by rw [ZMod.card, pow_one]
  have hdim : Module.finrank F25 C = 7 := by
    simpa using finrank_systematicCode_of_card_eq hcard7 φ v
  have hperm : TauCeti.IsPermutationEquivalent C
      (Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) F25) (example58ParityMatrix β)).generatedBy := by
    rw [← example_5_8_matrix hα β hβ hv2]
    exact systematicCode_perm_submatrix φ v (ZMod.finEquiv 7).toEquiv
  obtain ⟨b, hb_eq, hsq, hnot_base⟩ := gf25_quad_props hβ hv2
  have hP_eq : example58ParityMatrix β = ex58PMat.map (quadEval b) :=
    example58ParityMatrix_eq_map β hv2 hb_eq hsq
  let a₀Coords : Fin 7 → ZMod 5 × ZMod 5 := fun j ↦ ex58QMat 0 j
  let a₀ : Fin 7 → F25 := fun i ↦ quadEval b (a₀Coords i)
  have ha₀_norm : hammingNorm a₀ = 5 := by
    have hflt : (Finset.univ.filter fun i : Fin 7 ↦ a₀ i ≠ 0) =
        Finset.univ.filter fun i : Fin 7 ↦ isZeroPair (a₀Coords i) = false := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, a₀,
        quadEval_eq_zero_iff hnot_base, Bool.eq_false_iff, isZeroPair_eq_true]
    rw [hammingNorm, hflt, card_filter_fin7_eq_countFin7]
    decide
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hnorm0 : hammingNorm a₀ = 0 := by
      rw [h0, hammingNorm, Finset.filter_false_of_mem (fun _ _ ↦ by simp), Finset.card_empty]
    omega
  have ha₀P_norm : hammingNorm (a₀ ᵥ* example58ParityMatrix β) = 1 := by
    have hsum : ∀ (s : Finset (Fin 7)) (f : Fin 7 → ZMod 5 × ZMod 5),
        quadEval b (∑ i ∈ s, f i) = ∑ i ∈ s, quadEval b (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [quadEval_zero]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change quadEval b (quadAdd (f x) (∑ i ∈ s, f i)) = _
        rw [quadEval_add, ih]
    have hflt : (Finset.univ.filter fun j : Fin 7 ↦ (a₀ ᵥ* example58ParityMatrix β) j ≠ 0) =
        Finset.univ.filter fun j : Fin 7 ↦
          isZeroPair (∑ i : Fin 7, quadMul 3 1 (a₀Coords i) (ex58PMat i j)) = false := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      have hval : (a₀ ᵥ* example58ParityMatrix β) j =
          quadEval b (∑ i : Fin 7, quadMul 3 1 (a₀Coords i) (ex58PMat i j)) := by
        rw [Matrix.vecMul_apply, dotProduct, hP_eq, hsum Finset.univ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a₀, Matrix.col_apply, Matrix.map_apply, quadEval_mul hsq]
      rw [hval, quadEval_eq_zero_iff hnot_base, ← isZeroPair_eq_true, Bool.eq_false_iff]
    rw [hammingNorm, hflt, card_filter_fin7_eq_countFin7]
    decide
  let G : Matrix (Fin 7) (Fin 7 ⊕ Fin 7) F25 :=
    Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) F25) (example58ParityMatrix β)
  have hx_mem : a₀ ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
  have hx_ne : a₀ ᵥ* G ≠ 0 := fun h0 ↦ ha₀_ne (funext fun i ↦ by
    simpa [G, Matrix.vecMul_fromCols, Matrix.vecMul_one] using congrFun h0 (Sum.inl i))
  have hdist_le : (G.generatedBy : Set (Fin 7 ⊕ Fin 7 → F25)).hammingMinDist ≤ 6 := by
    calc (G.generatedBy : Set (Fin 7 ⊕ Fin 7 → F25)).hammingMinDist
        ≤ hammingNorm (a₀ ᵥ* G) :=
          Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem hx_mem hx_ne
      _ = hammingNorm a₀ + hammingNorm (a₀ ᵥ* example58ParityMatrix β) :=
          hammingNorm_vecMul_one_fromCols (example58ParityMatrix β) a₀
      _ ≤ 6 := by omega
  have hdist : (C : Set (ZMod 7 ⊕ ZMod 7 → F25)).hammingMinDist = 6 :=
    hperm.hammingMinDist_eq.trans (le_antisymm hdist_le (example_5_8_dist_lower β hβ hv2))
  have hφ_ne : φ ≠ 1 := ne_one_mulHomOfPrimRoots hα hβ _ _ _ _ (by decide)
  have hv_sq : v ^ 2 = -1 := quarter_pow_sq_eq_neg_one card_galoisField_five_two (by decide) hβ
  obtain ⟨hhull_span, hhull_dist⟩ := hull_eq_span_hullGenerator hφ_ne hv_sq h1dim
  exact ⟨h1dim, hdim, hdist, by rw [← hv_eq]; exact hhull_span,
    by simpa [ZMod.card 7] using hhull_dist⟩

/-- Existence of primitive roots witnessing `example_5_8`. -/
theorem exists_example_5_8 :
    ∃ (hα : IsPrimitiveRoot (Units.mk0 (3 : ZMod 7) (by decide)) (7 - 1))
      (β : (GaloisField 5 2)ˣ),
      IsPrimitiveRoot β (25 - 1) ∧ (β : GaloisField 5 2) ^ 6 = 2 :=
  exists_example_5_5

end Papers.arxiv_2103_10874

end
