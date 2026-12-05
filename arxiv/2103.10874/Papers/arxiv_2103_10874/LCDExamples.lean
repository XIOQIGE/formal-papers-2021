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

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CodeConstruction
public import Papers.arxiv_2103_10874.LCDConstructions
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.ZMod.Units
import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix

/-!
# Concrete Construction A LCD Code Examples

This module formalizes Examples 4.2 and 4.3 of Section 4 of Qian, Cao, Lu, and Solé
(`arXiv:2103.10874v1`), constructing concrete systematic LCD codes and their Euclidean duals via
Construction A (`v = 0`) together with their explicit parity matrices, minimum Hamming distances,
and primitive-root witnesses.

## Main declarations

- `Papers.arxiv_2103_10874.example42ParityMatrix`,
  `Papers.arxiv_2103_10874.example_4_2_matrix`,
  `Papers.arxiv_2103_10874.example_4_2`,
  `Papers.arxiv_2103_10874.exists_example_4_2`:
  quaternary $[14, 7, 5]_4$ LCD code and dual from Construction A ($r = 7, m = 1, N = 3$).
- `Papers.arxiv_2103_10874.example43ParityMatrix`,
  `Papers.arxiv_2103_10874.example_4_3_matrix`,
  `Papers.arxiv_2103_10874.example_4_3`,
  `Papers.arxiv_2103_10874.exists_example_4_3`:
  quinary $[6, 3, 3]_5$ Almost MDS LCD code and dual from Construction A ($r = 3, m = 1, N = 2$).

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 4, Example 4.2: `example42ParityMatrix`, `example_4_2_matrix`, `example_4_2`,
  `exists_example_4_2`.
- Section 4, Example 4.3: `example43ParityMatrix`, `example_4_3_matrix`,
  `example_4_3`, `exists_example_4_3`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2103_10874

local instance instFactPrimeSevenLCDExamples : Fact (Nat.Prime 7) := ⟨by decide⟩

/-!
### Quinary `[6, 3, 3]_5` Construction A Almost MDS LCD Code
-/

/-- Explicit `3 × 3` skew-circulant parity matrix `P` over `ZMod 5` for the quinary `[6, 3, 3]_5`
Construction A code. -/
def example43ParityMatrix : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of
    ![![0, 1, -1],
      ![-1, 0, 1],
      ![1, -1, 0]]

private lemma zmod3_unit_eq_neg_one {α : (ZMod 3)ˣ} (hα : IsPrimitiveRoot α (3 - 1)) :
    (α : ZMod 3) = 2 := by
  have hpow : (α : ZMod 3) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hα.pow_eq_one, Units.val_one]
  have hne : (α : ZMod 3) ≠ 1 := fun h ↦ hα.ne_one (by decide) (Units.ext h)
  have hdec : ∀ x : ZMod 3, x ^ 2 = 1 → x ≠ 1 → x = 2 := by decide
  exact hdec (α : ZMod 3) hpow hne

private lemma zmod5_primRoot_sq_eq_four {β : (ZMod 5)ˣ} (hβ : IsPrimitiveRoot β (5 - 1)) :
    (β : ZMod 5) ^ 2 = 4 := by
  have hpow : (β : ZMod 5) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
  have hne : (β : ZMod 5) ^ 2 ≠ 1 := fun h ↦
    hβ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide : 2 < 5 - 1)
      (Units.ext (by simpa using h))
  have hdec : ∀ x : ZMod 5, x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 = 4 := by decide
  exact hdec (β : ZMod 5) hpow hne

private lemma zmod5_inv_four_sq_ne : (4 : ZMod 5)⁻¹ ^ 2 ≠ (3 : ZMod 5) ^ (2 * 1) := by
  have hinv : (4 : ZMod 5)⁻¹ = 4 := by
    apply inv_eq_of_mul_eq_one_right
    decide
  rw [hinv]
  decide

/-- Identification of the Construction A parity matrix over `ZMod 5` for `r = 3, m = 1, N = 2`
with `example43ParityMatrix`. -/
theorem example_4_3_matrix
    (α : (ZMod 3)ˣ) (hα : IsPrimitiveRoot α (3 - 1))
    (β : (ZMod 5)ˣ) (hβ : IsPrimitiveRoot β (5 - 1)) :
    (codeMatrix (mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 3))
      (card_units_sub_one (ZMod.card 5)) (by decide : 2 ∣ 3 - 1)
      (by decide : 2 ∣ 5 - 1)) 0).submatrix
      (ZMod.finEquiv 3).toEquiv (ZMod.finEquiv 3).toEquiv = example43ParityMatrix := by
  have hα2 : (α : ZMod 3) = 2 := zmod3_unit_eq_neg_one hα
  have hβ2 : (β : ZMod 5) ^ 2 = 4 := zmod5_primRoot_sq_eq_four hβ
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 3))
    (card_units_sub_one (ZMod.card 5)) (by decide : 2 ∣ 3 - 1) (by decide : 2 ∣ 5 - 1)
  have hφ0 : (φ (α ^ 0) : ZMod 5) = 1 := by simp
  have hφ1 : (φ (α ^ 1) : ZMod 5) = -1 := by
    rw [mulHomOfPrimRoots_apply_pow]
    simp only [Nat.add_one_sub_one, Nat.reduceDiv, pow_one, Units.val_pow_eq_pow_val, hβ2]
    decide
  have hsub (i j : Fin 3) :
      (ZMod.finEquiv 3 j : ZMod 3) - (ZMod.finEquiv 3 i : ZMod 3) =
        (((j - i : Fin 3).val : ℕ) : ZMod 3) := by
    rw [← map_sub (ZMod.finEquiv 3) j i]
    generalize j - i = d
    fin_cases d <;> rfl
  have hlhs : ∀ d : Fin 3, codeMatrixEntry φ 0 (((d.val : ℕ) : ZMod 3)) =
      ![0, 1, -1] d := by
    intro d
    fin_cases d
    · change codeMatrixEntry φ 0 0 = 0
      rw [codeMatrixEntry_zero]
    · change codeMatrixEntry φ 0 1 = 1
      have hu1 : (1 : ZMod 3) = ((α ^ 0 : (ZMod 3)ˣ) : ZMod 3) := by simp
      rw [hu1, codeMatrixEntry_units, hφ0]
    · change codeMatrixEntry φ 0 2 = -1
      have hu2 : (2 : ZMod 3) = ((α ^ 1 : (ZMod 3)ˣ) : ZMod 3) := by
        rw [Units.val_pow_eq_pow_val, pow_one, hα2]
      rw [hu2, codeMatrixEntry_units, hφ1]
  ext i j
  dsimp only [Matrix.submatrix_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    example43ParityMatrix, Matrix.of_apply, codeMatrix_apply]
  rw [hsub]
  change codeMatrixEntry φ 0 (((j - i : Fin 3).val : ℕ) : ZMod 3) =
    ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] i j
  rw [hlhs (j - i)]
  fin_cases i <;> fin_cases j <;> decide

/-- For `r = 3, m = 1, N = 2, p = 5, q = 5` and `v = 0`, the Construction A code `C` and its
Euclidean dual are quinary `[6, 3, 3]_5` Almost MDS LCD codes. -/
theorem example_4_3
    (α : (ZMod 3)ˣ) (hα : IsPrimitiveRoot α (3 - 1))
    (β : (ZMod 5)ˣ) (hβ : IsPrimitiveRoot β (5 - 1)) :
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 3))
      (card_units_sub_one (ZMod.card 5)) (by decide : 2 ∣ 3 - 1) (by decide : 2 ∣ 5 - 1)
    let C := systematicCode φ 0
    C.IsLCD ∧
      Module.finrank (ZMod 5) C = 3 ∧
      (C : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5)).hammingMinDist = 3 ∧
      C.IsAlmostMDS ∧
      C.euclideanDual.IsLCD ∧
      Module.finrank (ZMod 5) C.euclideanDual = 3 ∧
      (C.euclideanDual : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5)).hammingMinDist = 3 ∧
      C.euclideanDual.IsAlmostMDS := by
  intro φ C
  have hα2 : (α : ZMod 3) = 2 := zmod3_unit_eq_neg_one hα
  have hβ2 : (β : ZMod 5) ^ 2 = 4 := zmod5_primRoot_sq_eq_four hβ
  have hLCD : C.IsLCD := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine lcd_constructionA_of_dvd_prime_pow_add (by decide : Nat.Prime 3) (by decide : 0 < 1)
      (ZMod.card 3) (by decide : 1 < 2) (by decide : 2 ∣ 3 ^ 1 - 1)
      (by decide : Nat.Prime 5) (by decide : 5 ≠ 3) (ZMod.card 5) (by decide : 2 ∣ 5 - 1)
      hα hβ ⟨1, by decide, by decide, ?_⟩
    have hu5 : Units.mk0 ((5 ^ 1 : ℕ) : ZMod 3) (by decide) = α ^ 1 := by
      ext; rw [Units.val_mk0, pow_one, Units.val_pow_eq_pow_val, pow_one, hα2]; decide
    rw [hu5, mulHomOfPrimRoots_apply_pow, pow_one, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, show (5 - 1) / 2 = 2 from rfl, hβ2]
    exact zmod5_inv_four_sq_ne
  have hcard3 : Fintype.card (ZMod 3) = 3 ^ 1 := by rw [ZMod.card 3, pow_one]
  have hdim : Module.finrank (ZMod 5) C = 3 := by
    simpa using finrank_systematicCode_of_card_eq hcard3 φ 0
  have hperm : TauCeti.IsPermutationEquivalent C
      (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 5))
        example43ParityMatrix).generatedBy := by
    rw [← example_4_3_matrix α hα β hβ]
    exact systematicCode_perm_submatrix φ 0 (ZMod.finEquiv 3).toEquiv
  have hbound3 : ∀ x₀ x₁ x₂ : ZMod 5, (![x₀, x₁, x₂] : Fin 3 → ZMod 5) ≠ 0 →
      3 ≤ hammingNorm (![x₀, x₁, x₂] : Fin 3 → ZMod 5) +
        hammingNorm ((![x₀, x₁, x₂] : Fin 3 → ZMod 5) ᵥ* example43ParityMatrix) := by
    decide
  have hbound : ∀ a : Fin 3 → ZMod 5, a ≠ 0 →
      3 ≤ hammingNorm a + hammingNorm (a ᵥ* example43ParityMatrix) := by
    intro a ha
    have ha_eq : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    rw [ha_eq] at ha ⊢
    exact hbound3 (a 0) (a 1) (a 2) ha
  have hdist_P :
      ((Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 5))
        example43ParityMatrix).generatedBy : Set (Fin 3 ⊕ Fin 3 → ZMod 5)).hammingMinDist = 3 :=
    hammingMinDist_systematicCode_eq example43ParityMatrix hbound (fun _ ↦ 1) (by decide)
      (by decide)
  have hdist : (C : Set (ZMod 3 ⊕ ZMod 3 → ZMod 5)).hammingMinDist = 3 :=
    hperm.hammingMinDist_eq.trans hdist_P
  have hne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hamds : C.IsAlmostMDS := by
    rw [Submodule.isAlmostMDS_iff_of_ne_bot hne, hdim, hdist]; decide
  have hdual_perm : TauCeti.IsPermutationEquivalent
      (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) example43ParityMatrix).generatedBy
      (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 5))
        example43ParityMatrix).generatedBy.euclideanDual :=
    isPermutationEquivalent_euclideanDual_of_transpose_eq_neg example43ParityMatrix (by decide)
  have hdual_equiv : TauCeti.IsPermutationEquivalent C C.euclideanDual :=
    hperm.trans (hdual_perm.trans (TauCeti.IsPermutationEquivalent.euclideanDual hperm.symm))
  exact ⟨hLCD, hdim, hdist, hamds, Submodule.isLCD_euclideanDual_iff.mpr hLCD,
    hdual_equiv.finrank_eq.symm.trans hdim, hdual_equiv.hammingMinDist_eq.symm.trans hdist,
    hdual_equiv.isAlmostMDS_iff.mp hamds⟩

/-- Existence of primitive roots witnessing `example_4_3`. -/
theorem exists_example_4_3 :
    ∃ (α : (ZMod 3)ˣ) (β : (ZMod 5)ˣ),
      IsPrimitiveRoot α (3 - 1) ∧ IsPrimitiveRoot β (5 - 1) :=
  ⟨Units.mk0 2 (by decide), Units.mk0 2 (by decide),
    isPrimitiveRoot_of_pow_eq_one _ (by decide) (by decide) (by decide),
    isPrimitiveRoot_of_pow_eq_one _ (by decide) (by decide) (by decide)⟩

/-!
### Quaternary `[14, 7, 5]_4` Construction A LCD Code
-/

/-- Explicit `7 × 7` circulant parity matrix `P` over `GaloisField 2 2` for the quaternary
`[14, 7, 5]_4` Construction A code. -/
def example42ParityMatrix (β : (GaloisField 2 2)ˣ) :
    Matrix (Fin 7) (Fin 7) (GaloisField 2 2) :=
  let b : GaloisField 2 2 := β
  let b2 : GaloisField 2 2 := (β ^ 2 : (GaloisField 2 2)ˣ)
  Matrix.of
    ![![0, 1, b2, b, b, b2, 1],
      ![1, 0, 1, b2, b, b, b2],
      ![b2, 1, 0, 1, b2, b, b],
      ![b, b2, 1, 0, 1, b2, b],
      ![b, b, b2, 1, 0, 1, b2],
      ![b2, b, b, b2, 1, 0, 1],
      ![1, b2, b, b, b2, 1, 0]]

private def example42Alpha : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)

private lemma example42Alpha_prim : IsPrimitiveRoot example42Alpha (7 - 1) := by
  refine isPrimitiveRoot_of_pow_eq_one example42Alpha (by decide)
    (Units.ext (by rw [Units.val_pow_eq_pow_val]; decide)) fun d hd hpow ↦ ?_
  have hval : (3 : ZMod 7) ^ d = 1 := by
    simpa [example42Alpha] using congrArg Units.val hpow
  rcases Finset.mem_Ico.mp hd with ⟨hd1, hd6⟩
  interval_cases d <;> exact absurd hval (by decide)

/-- Identification of the Construction A parity matrix over `GaloisField 2 2` for
`r = 7, m = 1, N = 3` and primitive root `α = 3` with `example42ParityMatrix β`. -/
theorem example_4_2_matrix
    (β : (GaloisField 2 2)ˣ) (hβ : IsPrimitiveRoot β (4 - 1)) :
    let α : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    have hα : IsPrimitiveRoot α (7 - 1) :=
      isPrimitiveRoot_of_pow_eq_one α (by decide)
        (Units.ext (by rw [Units.val_pow_eq_pow_val]; decide))
        (fun d hd hpow ↦ by
          have hval : (3 : ZMod 7) ^ d = 1 := by
            simpa [α] using congrArg Units.val hpow
          rcases Finset.mem_Ico.mp hd with ⟨hd1, hd6⟩
          interval_cases d <;> exact absurd hval (by decide))
    (codeMatrix (mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_two_two) (by decide : 3 ∣ 7 - 1)
      (by decide : 3 ∣ 4 - 1)) 0).submatrix
      (ZMod.finEquiv 7).toEquiv (ZMod.finEquiv 7).toEquiv = example42ParityMatrix β := by
  intro α hα
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
    (card_units_sub_one card_galoisField_two_two) (by decide : 3 ∣ 7 - 1) (by decide : 3 ∣ 4 - 1)
  have hβ3 : β ^ 3 = 1 := hβ.pow_eq_one
  have hβ3' : (β : GaloisField 2 2) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hβ3, Units.val_one]
  have hφ0 : (φ (α ^ 0) : GaloisField 2 2) = 1 := by simp
  have hφ1 : (φ (α ^ 1) : GaloisField 2 2) = (β : GaloisField 2 2) := by
    rw [mulHomOfPrimRoots_apply_pow]; simp
  have hφ2 : (φ (α ^ 2) : GaloisField 2 2) = ((β ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) := by
    rw [mulHomOfPrimRoots_apply_pow]; simp
  have hφ3 : (φ (α ^ 3) : GaloisField 2 2) = 1 := by
    rw [mulHomOfPrimRoots_apply_pow]; simp [hβ3]
  have hφ4 : (φ (α ^ 4) : GaloisField 2 2) = (β : GaloisField 2 2) := by
    rw [mulHomOfPrimRoots_apply_pow, show (4 - 1) / 3 = 1 from rfl, pow_one,
      Units.val_pow_eq_pow_val]
    calc (β : GaloisField 2 2) ^ 4 = (β : GaloisField 2 2) ^ 3 * (β : GaloisField 2 2) := by ring
      _ = (β : GaloisField 2 2) := by rw [hβ3', one_mul]
  have hφ5 : (φ (α ^ 5) : GaloisField 2 2) = ((β ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) := by
    rw [mulHomOfPrimRoots_apply_pow, show (4 - 1) / 3 = 1 from rfl, pow_one,
      Units.val_pow_eq_pow_val]
    calc (β : GaloisField 2 2) ^ 5
        = (β : GaloisField 2 2) ^ 3 * (β : GaloisField 2 2) ^ 2 := by ring
      _ = (β : GaloisField 2 2) ^ 2 := by rw [hβ3', one_mul]
      _ = ((β ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) :=
        (Units.val_pow_eq_pow_val β 2).symm
  have hsub (i j : Fin 7) :
      (ZMod.finEquiv 7 j : ZMod 7) - (ZMod.finEquiv 7 i : ZMod 7) =
        (((j - i : Fin 7).val : ℕ) : ZMod 7) := by
    rw [← map_sub (ZMod.finEquiv 7) j i]
    generalize j - i = d
    fin_cases d <;> rfl
  let b : GaloisField 2 2 := β
  let b2 : GaloisField 2 2 := (β ^ 2 : (GaloisField 2 2)ˣ)
  have hlhs : ∀ d : Fin 7, codeMatrixEntry φ 0 (((d.val : ℕ) : ZMod 7)) =
      ![0, 1, b2, b, b, b2, 1] d := by
    intro d
    fin_cases d
    · change codeMatrixEntry φ 0 0 = 0
      rw [codeMatrixEntry_zero]
    · change codeMatrixEntry φ 0 1 = 1
      have hu : (1 : ZMod 7) = ((α ^ 0 : (ZMod 7)ˣ) : ZMod 7) := by simp
      rw [hu, codeMatrixEntry_units, hφ0]
    · change codeMatrixEntry φ 0 2 = b2
      have hu : (2 : ZMod 7) = ((α ^ 2 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [α]; rfl
      rw [hu, codeMatrixEntry_units, hφ2]
    · change codeMatrixEntry φ 0 3 = b
      have hu : (3 : ZMod 7) = ((α ^ 1 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [α]; rfl
      rw [hu, codeMatrixEntry_units, hφ1]
    · change codeMatrixEntry φ 0 4 = b
      have hu : (4 : ZMod 7) = ((α ^ 4 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [α]; rfl
      rw [hu, codeMatrixEntry_units, hφ4]
    · change codeMatrixEntry φ 0 5 = b2
      have hu : (5 : ZMod 7) = ((α ^ 5 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [α]; rfl
      rw [hu, codeMatrixEntry_units, hφ5]
    · change codeMatrixEntry φ 0 6 = 1
      have hu : (6 : ZMod 7) = ((α ^ 3 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [α]; rfl
      rw [hu, codeMatrixEntry_units, hφ3]
  ext i j
  dsimp only [Matrix.submatrix_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    example42ParityMatrix, Matrix.of_apply, codeMatrix_apply]
  rw [hsub]
  change codeMatrixEntry φ 0 (((j - i : Fin 7).val : ℕ) : ZMod 7) =
    ![![0, 1, b2, b, b, b2, 1],
      ![1, 0, 1, b2, b, b, b2],
      ![b2, 1, 0, 1, b2, b, b],
      ![b, b2, 1, 0, 1, b2, b],
      ![b, b, b2, 1, 0, 1, b2],
      ![b2, b, b, b2, 1, 0, 1],
      ![1, b2, b, b, b2, 1, 0]] i j
  rw [hlhs (j - i)]
  fin_cases i <;> fin_cases j <;> rfl

private lemma zmod7_natCast_val (i : Fin 7) : (((i.val : ℕ) : ZMod 7)) = ZMod.finEquiv 7 i := by
  fin_cases i <;> rfl

private lemma fin7_sum {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
  ac_rfl

private lemma zmod7_sum_eq {M : Type*} [AddCommMonoid M] (f : ZMod 7 → M) :
    ∑ x : ZMod 7, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [← Fintype.sum_equiv (ZMod.finEquiv 7).toEquiv (fun i ↦ f (ZMod.finEquiv 7 i)) f
    (fun _ ↦ rfl)]
  exact fin7_sum _

private lemma zmod7_sum_fin {M : Type*} [AddCommMonoid M] (f : ZMod 7 → M) :
    ∑ x : ZMod 7, f x = ∑ i : Fin 7, f (((i.val : ℕ) : ZMod 7)) :=
  (Fintype.sum_equiv (ZMod.finEquiv 7).toEquiv (fun i ↦ f (((i.val : ℕ) : ZMod 7))) f
    (fun i ↦ congrArg f (zmod7_natCast_val i))).symm

private lemma zmod7_fin_sub (i j : Fin 7) :
    (((j.val : ℕ) : ZMod 7)) - (((i.val : ℕ) : ZMod 7)) = (((j - i : Fin 7).val : ℕ) : ZMod 7) := by
  rw [zmod7_natCast_val, zmod7_natCast_val, zmod7_natCast_val, ← map_sub (ZMod.finEquiv 7) j i]

private lemma ite_of_false {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (x y : α) :
    (if P then x else y) = y :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma ite_of_true {α : Type*} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x :=
  ite_eq_left_iff.mpr fun hnp ↦ absurd h hnp

private lemma zmod7_symm_if {α : Type*} (a b c d : α) (x : ZMod 7) :
    (if -x = 0 then a else if -x = 1 ∨ -x = 6 then b
      else if -x = 2 ∨ -x = 5 then c else d) =
    (if x = 0 then a else if x = 1 ∨ x = 6 then b
      else if x = 2 ∨ x = 5 then c else d) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 7, x = ZMod.finEquiv 7 k :=
    ⟨(ZMod.finEquiv 7).symm x, ((ZMod.finEquiv 7).apply_symm_apply x).symm⟩
  rw [hk]
  fin_cases k
  · change (if -(0 : ZMod 7) = 0 then a else _) = (if (0 : ZMod 7) = 0 then a else _)
    rw [ite_of_true (by decide), ite_of_true rfl]
  · change (if -(1 : ZMod 7) = 0 then a else if -(1 : ZMod 7) = 1 ∨ -(1 : ZMod 7) = 6 then b
      else _) = (if (1 : ZMod 7) = 0 then a else if (1 : ZMod 7) = 1 ∨ (1 : ZMod 7) = 6 then b
      else _)
    rw [ite_of_false (by decide), ite_of_true (Or.inr (by decide)), ite_of_false (by decide),
      ite_of_true (Or.inl (by decide))]
  · change (if -(2 : ZMod 7) = 0 then a else if -(2 : ZMod 7) = 1 ∨ -(2 : ZMod 7) = 6 then b
      else if -(2 : ZMod 7) = 2 ∨ -(2 : ZMod 7) = 5 then c else d) =
      (if (2 : ZMod 7) = 0 then a else if (2 : ZMod 7) = 1 ∨ (2 : ZMod 7) = 6 then b
      else if (2 : ZMod 7) = 2 ∨ (2 : ZMod 7) = 5 then c else d)
    rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inr (by decide)),
      ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl (by decide))]
  · change (if -(3 : ZMod 7) = 0 then a else if -(3 : ZMod 7) = 1 ∨ -(3 : ZMod 7) = 6 then b
      else if -(3 : ZMod 7) = 2 ∨ -(3 : ZMod 7) = 5 then c else d) =
      (if (3 : ZMod 7) = 0 then a else if (3 : ZMod 7) = 1 ∨ (3 : ZMod 7) = 6 then b
      else if (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 5 then c else d)
    rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide),
      ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
  · change (if -(4 : ZMod 7) = 0 then a else if -(4 : ZMod 7) = 1 ∨ -(4 : ZMod 7) = 6 then b
      else if -(4 : ZMod 7) = 2 ∨ -(4 : ZMod 7) = 5 then c else d) =
      (if (4 : ZMod 7) = 0 then a else if (4 : ZMod 7) = 1 ∨ (4 : ZMod 7) = 6 then b
      else if (4 : ZMod 7) = 2 ∨ (4 : ZMod 7) = 5 then c else d)
    rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide),
      ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
  · change (if -(5 : ZMod 7) = 0 then a else if -(5 : ZMod 7) = 1 ∨ -(5 : ZMod 7) = 6 then b
      else if -(5 : ZMod 7) = 2 ∨ -(5 : ZMod 7) = 5 then c else d) =
      (if (5 : ZMod 7) = 0 then a else if (5 : ZMod 7) = 1 ∨ (5 : ZMod 7) = 6 then b
      else if (5 : ZMod 7) = 2 ∨ (5 : ZMod 7) = 5 then c else d)
    rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
      ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inr (by decide))]
  · change (if -(6 : ZMod 7) = 0 then a else if -(6 : ZMod 7) = 1 ∨ -(6 : ZMod 7) = 6 then b
      else _) = (if (6 : ZMod 7) = 0 then a else if (6 : ZMod 7) = 1 ∨ (6 : ZMod 7) = 6 then b
      else _)
    rw [ite_of_false (by decide), ite_of_true (Or.inl (by decide)), ite_of_false (by decide),
      ite_of_true (Or.inr (by decide))]

private lemma example_4_2_kernel_const
    {F : Type*} [Field F] [CharP F 2] (w : F) (hw3 : w ^ 3 = 1)
    (P : Matrix (ZMod 7) (ZMod 7) F)
    (hP : ∀ x y : ZMod 7, P x y =
      if y - x = 0 then 0 else if y - x = 1 ∨ y - x = 6 then 1
      else if y - x = 2 ∨ y - x = 5 then w else w ^ 2)
    (a : ZMod 7 → F) (ha : a ᵥ* P = 0) : ∀ x : ZMod 7, a x = a 0 := by
  have hchar2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  have hP_sub : ∀ x y : ZMod 7, P x y = P 0 (y - x) := fun x y ↦ by
    rw [hP x y, hP 0 (y - x), sub_zero]
  let r0 : Fin 7 → F := ![0, 1, w, w ^ 2, w ^ 2, w, 1]
  have hP0_fin : ∀ d : Fin 7, P 0 (((d.val : ℕ) : ZMod 7)) = r0 d := by
    intro d
    fin_cases d
    · change P 0 0 = 0
      rw [hP, sub_zero, ite_of_true rfl]
    · change P 0 1 = 1
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_true (Or.inl rfl)]
    · change P 0 2 = w
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
        ite_of_true (Or.inl rfl)]
    · change P 0 3 = w ^ 2
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
        ite_of_false (by decide)]
    · change P 0 4 = w ^ 2
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
        ite_of_false (by decide)]
    · change P 0 5 = w
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
        ite_of_true (Or.inr rfl)]
    · change P 0 6 = 1
      rw [hP, sub_zero, ite_of_false (by decide), ite_of_true (Or.inr rfl)]
  let r2 : Fin 7 → F := ![0, w, 1, w ^ 2, w ^ 2, 1, w]
  have hP2_fin : ∀ z : Fin 7, (P * P) 0 (((z.val : ℕ) : ZMod 7)) = r2 z := by
    intro z
    rw [Matrix.mul_apply, zmod7_sum_fin, fin7_sum]
    have hterm : ∀ k : Fin 7,
        P 0 (((k.val : ℕ) : ZMod 7)) * P (((k.val : ℕ) : ZMod 7)) (((z.val : ℕ) : ZMod 7)) =
          r0 k * r0 (z - k) := fun k ↦ by
      rw [hP_sub (((k.val : ℕ) : ZMod 7)), zmod7_fin_sub, hP0_fin, hP0_fin]
    simp_rw [hterm]
    fin_cases z
    · change 0 * 0 + 1 * 1 + w * w + w ^ 2 * (w ^ 2) + w ^ 2 * (w ^ 2) + w * w + 1 * 1 = 0
      ring_nf
      linear_combination hchar2 1 + hchar2 (w ^ 2) + hchar2 (w ^ 4)
    · change 0 * 1 + 1 * 0 + w * 1 + w ^ 2 * w + w ^ 2 * (w ^ 2) + w * (w ^ 2) + 1 * w = w
      ring_nf
      linear_combination hchar2 w + hchar2 (w ^ 3) + w * hw3
    · change 0 * w + 1 * 1 + w * 0 + w ^ 2 * 1 + w ^ 2 * w + w * (w ^ 2) + 1 * (w ^ 2) = 1
      ring_nf
      linear_combination hchar2 (w ^ 2) + hchar2 (w ^ 3)
    · change 0 * (w ^ 2) + 1 * w + w * 1 + w ^ 2 * 0 + w ^ 2 * 1 + w * w + 1 * (w ^ 2) = w ^ 2
      ring_nf
      linear_combination hchar2 w + hchar2 (w ^ 2)
    · change 0 * (w ^ 2) + 1 * (w ^ 2) + w * w + w ^ 2 * 1 + w ^ 2 * 0 + w * 1 + 1 * w = w ^ 2
      ring_nf
      linear_combination hchar2 w + hchar2 (w ^ 2)
    · change 0 * w + 1 * (w ^ 2) + w * (w ^ 2) + w ^ 2 * w + w ^ 2 * 1 + w * 0 + 1 * 1 = 1
      ring_nf
      linear_combination hchar2 (w ^ 2) + hchar2 (w ^ 3)
    · change 0 * 1 + 1 * w + w * (w ^ 2) + w ^ 2 * (w ^ 2) + w ^ 2 * w + w * 1 + 1 * 0 = w
      ring_nf
      linear_combination hchar2 w + hchar2 (w ^ 3) + w * hw3
  have hP2 : ∀ x y : ZMod 7, (P * P) x y = (P * P) 0 (y - x) := by
    intro x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun k ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [hP_sub x k, hP_sub k y, hP_sub 0 (k - x), hP_sub (k - x) (y - x)]
    have heq1 : k - x - 0 = k - x := by ring
    have heq2 : y - x - (k - x) = y - k := by ring
    rw [heq1, heq2]
  let r3 : Fin 7 → F := ![0, w, w, w, w, w, w]
  have hcube_fin : ∀ z : Fin 7,
      (∑ k : ZMod 7, (P * P) 0 k * P k (((z.val : ℕ) : ZMod 7))) = r3 z := by
    intro z
    rw [zmod7_sum_fin, fin7_sum]
    have hterm : ∀ k : Fin 7,
        (P * P) 0 (((k.val : ℕ) : ZMod 7)) * P (((k.val : ℕ) : ZMod 7)) (((z.val : ℕ) : ZMod 7)) =
          r2 k * r0 (z - k) := fun k ↦ by
      rw [hP_sub (((k.val : ℕ) : ZMod 7)), zmod7_fin_sub, hP2_fin, hP0_fin]
    simp_rw [hterm]
    fin_cases z
    · change 0 * 0 + w * 1 + 1 * w + w ^ 2 * (w ^ 2) + w ^ 2 * (w ^ 2) + 1 * w + w * 1 = 0
      ring_nf
      linear_combination hchar2 w + hchar2 w + hchar2 (w ^ 4)
    · change 0 * 1 + w * 0 + 1 * 1 + w ^ 2 * w + w ^ 2 * (w ^ 2) + 1 * (w ^ 2) + w * w = w
      ring_nf
      linear_combination hchar2 1 + hw3 + hchar2 (w ^ 2) + w * hw3
    · change 0 * w + w * 1 + 1 * 0 + w ^ 2 * 1 + w ^ 2 * w + 1 * (w ^ 2) + w * (w ^ 2) = w
      ring_nf
      linear_combination hchar2 (w ^ 2) + hchar2 (w ^ 3)
    · change 0 * (w ^ 2) + w * w + 1 * 1 + w ^ 2 * 0 + w ^ 2 * 1 + 1 * w + w * (w ^ 2) = w
      ring_nf
      linear_combination hchar2 1 + hw3 + hchar2 (w ^ 2)
    · change 0 * (w ^ 2) + w * (w ^ 2) + 1 * w + w ^ 2 * 1 + w ^ 2 * 0 + 1 * 1 + w * w = w
      ring_nf
      linear_combination hchar2 1 + hw3 + hchar2 (w ^ 2)
    · change 0 * w + w * (w ^ 2) + 1 * (w ^ 2) + w ^ 2 * w + w ^ 2 * 1 + 1 * 0 + w * 1 = w
      ring_nf
      linear_combination hchar2 (w ^ 2) + hchar2 (w ^ 3)
    · change 0 * 1 + w * w + 1 * (w ^ 2) + w ^ 2 * (w ^ 2) + w ^ 2 * w + 1 * 1 + w * 0 = w
      ring_nf
      linear_combination hchar2 1 + hw3 + hchar2 (w ^ 2) + w * hw3
  have hcube : ∀ x y : ZMod 7, (P * P * P) x y = if y - x = 0 then 0 else w := by
    intro x y
    rw [Matrix.mul_apply]
    obtain ⟨d, hd_eq⟩ : ∃ d : Fin 7, y - x = ZMod.finEquiv 7 d :=
      ⟨(ZMod.finEquiv 7).symm (y - x), ((ZMod.finEquiv 7).apply_symm_apply (y - x)).symm⟩
    have hd : (((d.val : ℕ) : ZMod 7)) = y - x :=
      (zmod7_natCast_val d).trans hd_eq.symm
    have hshift : (∑ k : ZMod 7, (P * P) x k * P k y) =
        ∑ k : ZMod 7, (P * P) 0 k * P k (((d.val : ℕ) : ZMod 7)) := by
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun k ↦ ?_
      simp only [Equiv.subRight_apply]
      rw [hP2 x k, hP_sub k y, hP_sub (k - x) (((d.val : ℕ) : ZMod 7)), hd]
      have heq : y - x - (k - x) = y - k := by ring
      rw [heq]
    rw [hshift, hcube_fin d]
    by_cases hyx : y - x = 0
    · have hd0 : d = 0 := by
        apply (ZMod.finEquiv 7).injective
        rw [← hd_eq, hyx, map_zero]
      rw [hd0, ite_of_true hyx]
      rfl
    · have hd0 : d ≠ 0 := fun h ↦ hyx (by rw [hd_eq, h, map_zero])
      rw [ite_of_false hyx]
      fin_cases d
      · exact absurd rfl hd0
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
  have ha3 : a ᵥ* (P * P * P) = 0 := by
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ha,
      Matrix.zero_vecMul, Matrix.zero_vecMul]
  have hsum_eq : ∀ x : ZMod 7, a x = ∑ k : ZMod 7, a k := by
    intro x
    have hx0 : (a ᵥ* (P * P * P)) x = 0 := congrFun ha3 x
    rw [Matrix.vecMul_apply, dotProduct] at hx0
    simp_rw [Matrix.col_apply, hcube] at hx0
    have hsplit : (∑ k : ZMod 7, a k * if x - k = 0 then (0 : F) else w) =
        w * ((∑ k : ZMod 7, a k) + a x) := by
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hx_self : a x * (if x - x = (0 : ZMod 7) then (0 : F) else w) = 0 := by simp
      have hrest :
          (∑ k ∈ Finset.univ.erase x, a k * if x - k = 0 then (0 : F) else w) =
            w * ∑ k ∈ Finset.univ.erase x, a k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_of_false (sub_ne_zero.mpr (Finset.ne_of_mem_erase hk).symm), mul_comm]
      rw [hx_self, zero_add, hrest, add_right_comm (a x) (∑ k ∈ Finset.univ.erase x, a k) (a x),
        hchar2 (a x), zero_add]
    rw [hsplit] at hx0
    have hw_ne0 : w ≠ 0 :=
      fun hw0 ↦ zero_ne_one (by rw [hw0, zero_pow (by decide)] at hw3; exact hw3)
    have hadd0 : (∑ k : ZMod 7, a k) + a x = 0 := (mul_eq_zero.mp hx0).resolve_left hw_ne0
    calc a x = ((∑ k : ZMod 7, a k) + a x) + ∑ k : ZMod 7, a k := by
          rw [add_comm (∑ k, a k) (a x), add_assoc, hchar2, add_zero]
      _ = ∑ k : ZMod 7, a k := by rw [hadd0, zero_add]
  intro x
  rw [hsum_eq x, hsum_eq 0]

private lemma example_4_2_dist_lower
    {F4 : Type*} [Field F4] [CharP F4 2] [DecidableEq F4]
    (w : F4) (hw3 : w ^ 3 = 1) (hw_ne : w ≠ 1) (hw2 : w ^ 2 + w + 1 = 0)
    (P : Matrix (ZMod 7) (ZMod 7) F4)
    (hP_entry : ∀ x y : ZMod 7, P x y =
      if y - x = 0 then 0 else if y - x = 1 ∨ y - x = 6 then 1
      else if y - x = 2 ∨ y - x = 5 then w else w ^ 2)
    (hP_symm : Pᵀ = P) :
    ∀ a : ZMod 7 → F4, a ≠ 0 → 5 ≤ hammingNorm a + hammingNorm (a ᵥ* P) := by
  have hchar2 : ∀ z : F4, z + z = 0 := CharTwo.add_self_eq_zero
  have hw_ne0 : w ≠ 0 :=
    fun h ↦ zero_ne_one (by rw [h, zero_pow (by decide)] at hw3; exact hw3)
  have hP0_0 : P 0 0 = 0 := by rw [hP_entry, sub_zero, ite_of_true rfl]
  have hP0_1 : P 0 1 = 1 := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_true (Or.inl rfl)]
  have hP0_2 : P 0 2 = w := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
      ite_of_true (Or.inl rfl)]
  have hP0_3 : P 0 3 = w ^ 2 := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
      ite_of_false (by decide)]
  have hP0_4 : P 0 4 = w ^ 2 := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
      ite_of_false (by decide)]
  have hP0_5 : P 0 5 = w := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_false (by decide),
      ite_of_true (Or.inr rfl)]
  have hP0_6 : P 0 6 = 1 := by
    rw [hP_entry, sub_zero, ite_of_false (by decide), ite_of_true (Or.inr rfl)]
  have hrow_sum : ∀ x : ZMod 7, ∑ y : ZMod 7, P x y = 0 := by
    intro x
    have hshift : (∑ y : ZMod 7, P x y) = ∑ d : ZMod 7, P 0 d :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ by
        simp only [Equiv.subRight_apply]
        rw [hP_entry x y, hP_entry 0 (y - x), sub_zero]
    rw [hshift, zmod7_sum_eq, hP0_0, hP0_1, hP0_2, hP0_3, hP0_4, hP0_5, hP0_6]
    ring_nf
    linear_combination hchar2 (w ^ 2) + hchar2 w + hchar2 1
  have hvec_sum : ∀ a : ZMod 7 → F4, ∑ y : ZMod 7, (a ᵥ* P) y = 0 := by
    intro a
    simp_rw [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← Finset.mul_sum, hrow_sum x, mul_zero]
  have hP_ne_zero : ∀ x y : ZMod 7, x ≠ y → P x y ≠ 0 := by
    intro x y hxy
    rw [hP_entry]
    have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne0
    split_ifs with h0
    · exact absurd h0 hd
    · exact one_ne_zero
    · exact hw_ne0
    · exact hw2_ne
  have hdiff_off : ∀ x₁ x₂ : ZMod 7, x₁ ≠ x₂ →
      ∃ y : ZMod 7, y ≠ x₁ ∧ y ≠ x₂ ∧ P x₁ y ≠ P x₂ y := by
    intro x₁ x₂ hne
    have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hw2_ne_1 : w ^ 2 ≠ 1 := fun h ↦ hw_ne0 (by linear_combination hw2 - h - hchar2 1)
    have hw2_ne_w : w ^ 2 ≠ w := fun h ↦ zero_ne_one (by
      calc (0 : F4) = w ^ 2 + w + 1 := hw2.symm
        _ = w + w + 1 := by rw [h]
        _ = 1 := by rw [hchar2 w, zero_add])
    obtain ⟨d₀, hd₀1, hd₀2, hd₀P⟩ :
        ∃ d₀ : ZMod 7, d₀ ≠ 0 ∧ d₀ ≠ x₂ - x₁ ∧ P 0 d₀ ≠ P (x₂ - x₁) d₀ := by
      obtain ⟨k, hk_eq⟩ : ∃ k : Fin 7, x₂ - x₁ = ZMod.finEquiv 7 k :=
        ⟨(ZMod.finEquiv 7).symm (x₂ - x₁), ((ZMod.finEquiv 7).apply_symm_apply _).symm⟩
      rw [hk_eq] at hd ⊢
      fin_cases k
      · exact absurd (map_zero _) hd
      · refine ⟨2, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (2 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (2 : ZMod 7) - 0 = 1 ∨ (2 : ZMod 7) - 0 = 6 then 1
            else if (2 : ZMod 7) - 0 = 2 ∨ (2 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (2 : ZMod 7) - 1 = 0 then (0 : F4)
            else if (2 : ZMod 7) - 1 = 1 ∨ (2 : ZMod 7) - 1 = 6 then 1
            else if (2 : ZMod 7) - 1 = 2 ∨ (2 : ZMod 7) - 1 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
          ite_of_false (by decide), ite_of_true (Or.inl (by decide))]
        exact hw_ne
      · refine ⟨3, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (3 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (3 : ZMod 7) - 0 = 1 ∨ (3 : ZMod 7) - 0 = 6 then 1
            else if (3 : ZMod 7) - 0 = 2 ∨ (3 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (3 : ZMod 7) - 2 = 0 then (0 : F4)
            else if (3 : ZMod 7) - 2 = 1 ∨ (3 : ZMod 7) - 2 = 6 then 1
            else if (3 : ZMod 7) - 2 = 2 ∨ (3 : ZMod 7) - 2 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide),
          ite_of_false (by decide), ite_of_true (Or.inl (by decide))]
        exact hw2_ne_1
      · refine ⟨1, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (1 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 0 = 1 ∨ (1 : ZMod 7) - 0 = 6 then 1
            else if (1 : ZMod 7) - 0 = 2 ∨ (1 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (1 : ZMod 7) - 3 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 3 = 1 ∨ (1 : ZMod 7) - 3 = 6 then 1
            else if (1 : ZMod 7) - 3 = 2 ∨ (1 : ZMod 7) - 3 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
          ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inr (by decide))]
        exact hw_ne.symm
      · refine ⟨1, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (1 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 0 = 1 ∨ (1 : ZMod 7) - 0 = 6 then 1
            else if (1 : ZMod 7) - 0 = 2 ∨ (1 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (1 : ZMod 7) - 4 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 4 = 1 ∨ (1 : ZMod 7) - 4 = 6 then 1
            else if (1 : ZMod 7) - 4 = 2 ∨ (1 : ZMod 7) - 4 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
          ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
        exact hw2_ne_1.symm
      · refine ⟨1, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (1 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 0 = 1 ∨ (1 : ZMod 7) - 0 = 6 then 1
            else if (1 : ZMod 7) - 0 = 2 ∨ (1 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (1 : ZMod 7) - 5 = 0 then (0 : F4)
            else if (1 : ZMod 7) - 5 = 1 ∨ (1 : ZMod 7) - 5 = 6 then 1
            else if (1 : ZMod 7) - 5 = 2 ∨ (1 : ZMod 7) - 5 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
          ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
        exact hw2_ne_1.symm
      · refine ⟨2, by decide, by decide, ?_⟩
        rw [hP_entry, hP_entry]
        change (if (2 : ZMod 7) - 0 = 0 then (0 : F4)
            else if (2 : ZMod 7) - 0 = 1 ∨ (2 : ZMod 7) - 0 = 6 then 1
            else if (2 : ZMod 7) - 0 = 2 ∨ (2 : ZMod 7) - 0 = 5 then w else w ^ 2) ≠
          (if (2 : ZMod 7) - 6 = 0 then (0 : F4)
            else if (2 : ZMod 7) - 6 = 1 ∨ (2 : ZMod 7) - 6 = 6 then 1
            else if (2 : ZMod 7) - 6 = 2 ∨ (2 : ZMod 7) - 6 = 5 then w else w ^ 2)
        rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl (by decide)),
          ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
        exact hw2_ne_w.symm
    refine ⟨x₁ + d₀, fun h ↦ hd₀1 (by linear_combination h),
      fun h ↦ hd₀2 (by linear_combination h), ?_⟩
    rw [hP_entry x₁ (x₁ + d₀), hP_entry x₂ (x₁ + d₀)]
    rw [hP_entry 0 d₀, hP_entry (x₂ - x₁) d₀] at hd₀P
    have heq1 : x₁ + d₀ - x₁ = d₀ := by ring
    have heq2 : x₁ + d₀ - x₂ = d₀ - (x₂ - x₁) := by ring
    have heq3 : d₀ - 0 = d₀ := by ring
    rw [heq1, heq2]
    rw [heq3] at hd₀P
    exact hd₀P
  intro a ha0
  by_cases ha5 : 5 ≤ hammingNorm a
  · omega
  · have ha_lt7 : hammingNorm a < 7 := by omega
    have haP_ne : a ᵥ* P ≠ 0 := by
      intro h0
      have hconst := example_4_2_kernel_const w hw3 P hP_entry a h0
      have ha0_ne : a 0 ≠ 0 := fun hz ↦ ha0 (funext fun x ↦ (hconst x).trans hz)
      have hall : (Finset.univ.filter fun x : ZMod 7 ↦ a x ≠ 0) = Finset.univ := by
        ext x; simp [hconst x, ha0_ne]
      rw [hammingNorm, hall, Finset.card_univ, ZMod.card] at ha_lt7
      omega
    have haP_pos : 1 ≤ hammingNorm (a ᵥ* P) := hammingNorm_pos_iff.mpr haP_ne
    have haP_ne1 : hammingNorm (a ᵥ* P) ≠ 1 := by
      intro h1
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp h1
      have hy₀_mem : y₀ ∈ Finset.univ.filter (fun y : ZMod 7 ↦ (a ᵥ* P) y ≠ 0) := by
        rw [hy₀]; exact Finset.mem_singleton_self y₀
      have hy₀_ne : (a ᵥ* P) y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
      have hsum0 := hvec_sum a
      rw [sum_eq_sum_filter_ne_zero (a ᵥ* P) (a ᵥ* P) (fun _ h ↦ h), hy₀,
        Finset.sum_singleton] at hsum0
      exact hy₀_ne hsum0
    have haP_ge2 : 2 ≤ hammingNorm (a ᵥ* P) := by omega
    have ha_pos : 1 ≤ hammingNorm a := hammingNorm_pos_iff.mpr ha0
    rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2 ∨ 3 ≤ hammingNorm a) with
      ha1 | ha2 | ha3
    · obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp ha1
      have hx₁_mem : x₁ ∈ Finset.univ.filter (fun x : ZMod 7 ↦ a x ≠ 0) := by
        rw [hx₁]; exact Finset.mem_singleton_self x₁
      have hx₁_ne : a x₁ ≠ 0 := (Finset.mem_filter.mp hx₁_mem).2
      have haP_val : ∀ y : ZMod 7, (a ᵥ* P) y = a x₁ * P x₁ y := fun y ↦ by
        rw [Matrix.vecMul_apply, dotProduct,
          sum_eq_sum_filter_ne_zero a _ (fun x hx ↦ by rw [hx, zero_mul]),
          hx₁, Finset.sum_singleton, Matrix.col_apply]
      have hsub_eq : (Finset.univ.filter fun y : ZMod 7 ↦ (a ᵥ* P) y ≠ 0) =
          Finset.univ.erase x₁ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          haP_val y, mul_ne_zero_iff, and_iff_right hx₁_ne]
        exact ⟨fun hP0 hxy ↦ by subst hxy; rw [hP_entry] at hP0; simp at hP0,
          fun hyx ↦ hP_ne_zero x₁ y hyx.symm⟩
      have haP6 : hammingNorm (a ᵥ* P) = 6 := by
        rw [hammingNorm, hsub_eq, Finset.card_erase_of_mem (Finset.mem_univ x₁),
          Finset.card_univ, ZMod.card]
      omega
    · obtain ⟨x₁, x₂, hx12, hx12_set⟩ := Finset.card_eq_two.mp ha2
      have hx₁_mem : x₁ ∈ Finset.univ.filter (fun x : ZMod 7 ↦ a x ≠ 0) := by
        rw [hx12_set]; exact Finset.mem_insert_self x₁ {x₂}
      have hx₂_mem : x₂ ∈ Finset.univ.filter (fun x : ZMod 7 ↦ a x ≠ 0) := by
        rw [hx12_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
      have hx₁_ne : a x₁ ≠ 0 := (Finset.mem_filter.mp hx₁_mem).2
      have hx₂_ne : a x₂ ≠ 0 := (Finset.mem_filter.mp hx₂_mem).2
      have haP_val : ∀ y : ZMod 7, (a ᵥ* P) y = a x₁ * P x₁ y + a x₂ * P x₂ y := fun y ↦ by
        rw [Matrix.vecMul_apply, dotProduct,
          sum_eq_sum_filter_ne_zero a _ (fun x hx ↦ by rw [hx, zero_mul]),
          hx12_set, Finset.sum_pair hx12, Matrix.col_apply, Matrix.col_apply]
      have hy1_ne : (a ᵥ* P) x₁ ≠ 0 := by
        rw [haP_val x₁, show P x₁ x₁ = 0 by rw [hP_entry]; simp, mul_zero, zero_add]
        exact mul_ne_zero hx₂_ne (hP_ne_zero x₂ x₁ hx12.symm)
      have hy2_ne : (a ᵥ* P) x₂ ≠ 0 := by
        rw [haP_val x₂, show P x₂ x₂ = 0 by rw [hP_entry]; simp, mul_zero, add_zero]
        exact mul_ne_zero hx₁_ne (hP_ne_zero x₁ x₂ hx12)
      obtain ⟨y₃, hy₃_ne1, hy₃_ne2, hy₃_P⟩ := hdiff_off x₁ x₂ hx12
      by_contra hlt5
      have haP2 : hammingNorm (a ᵥ* P) = 2 := by omega
      have hsub12 : ({x₁, x₂} : Finset (ZMod 7)) ⊆
          Finset.univ.filter (fun y : ZMod 7 ↦ (a ᵥ* P) y ≠ 0) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1_ne⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2_ne⟩
      have heq12 : (Finset.univ.filter fun y : ZMod 7 ↦ (a ᵥ* P) y ≠ 0) = {x₁, x₂} :=
        (Finset.eq_of_subset_of_card_le hsub12
          (by rw [Finset.card_pair hx12]; exact haP2.le)).symm
      have hy₃_zero : (a ᵥ* P) y₃ = 0 := by
        by_contra hny
        have hmem : y₃ ∈ ({x₁, x₂} : Finset (ZMod 7)) := by
          rw [← heq12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hy₃_ne1 rfl
        · exact hy₃_ne2 (Finset.mem_singleton.mp hmem')
      have hsum0 := hvec_sum a
      have hP12 : P x₂ x₁ = P x₁ x₂ := congrFun (congrFun hP_symm x₁) x₂
      rw [sum_eq_sum_filter_ne_zero (a ᵥ* P) (a ᵥ* P) (fun _ h ↦ h), heq12,
        Finset.sum_pair hx12, haP_val x₁, haP_val x₂,
        show P x₁ x₁ = 0 by rw [hP_entry]; simp,
        show P x₂ x₂ = 0 by rw [hP_entry]; simp,
        hP12] at hsum0
      have hsum0' : (a x₂ + a x₁) * P x₁ x₂ = 0 := by linear_combination hsum0
      have ha_eq : a x₁ = a x₂ := by
        have hadd : a x₂ + a x₁ = 0 :=
          (mul_eq_zero.mp hsum0').resolve_right (hP_ne_zero x₁ x₂ hx12)
        calc a x₁ = (a x₂ + a x₁) + a x₂ := by
              rw [add_comm (a x₂) (a x₁), add_assoc, hchar2, add_zero]
          _ = a x₂ := by rw [hadd, zero_add]
      rw [haP_val y₃, ← ha_eq, ← mul_add] at hy₃_zero
      have hP_add0 : P x₁ y₃ + P x₂ y₃ = 0 := (mul_eq_zero.mp hy₃_zero).resolve_left hx₁_ne
      exact hy₃_P (by
        calc P x₁ y₃ = (P x₁ y₃ + P x₂ y₃) + P x₂ y₃ := by rw [add_assoc, hchar2, add_zero]
          _ = P x₂ y₃ := by rw [hP_add0, zero_add])
    · omega

/-- For `r = 7, m = 1, N = 3, p = 2, q = 4` and `v = 0`, the Construction A code `C` and its
Euclidean dual are quaternary `[14, 7, 5]_4` LCD codes. -/
theorem example_4_2
    (α : (ZMod 7)ˣ) (hα : IsPrimitiveRoot α (7 - 1))
    (β : (GaloisField 2 2)ˣ) (hβ : IsPrimitiveRoot β (4 - 1)) :
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one (ZMod.card 7))
      (card_units_sub_one card_galoisField_two_two) (by decide : 3 ∣ 7 - 1)
      (by decide : 3 ∣ 4 - 1)
    let C := systematicCode φ 0
    C.IsLCD ∧
      Module.finrank (GaloisField 2 2) C = 7 ∧
      (C : Set (ZMod 7 ⊕ ZMod 7 → GaloisField 2 2)).hammingMinDist = 5 ∧
      C.euclideanDual.IsLCD ∧
      Module.finrank (GaloisField 2 2) C.euclideanDual = 7 ∧
      (C.euclideanDual : Set (ZMod 7 ⊕ ZMod 7 → GaloisField 2 2)).hammingMinDist = 5 := by
  intro φ C
  let F4 := GaloisField 2 2
  let hk := card_units_sub_one (ZMod.card 7)
  let hm' := card_units_sub_one card_galoisField_two_two
  let u2 : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
  let w : F4 := φ u2
  have hw3 : w ^ 3 = 1 := by
    have hu2_3 : u2 ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; decide)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hu2_3, map_one, Units.val_one]
  have hw_ne : w ≠ 1 := by
    intro hw1
    obtain ⟨i, hi⟩ := (mem_ker_mulHomOfPrimRoots_iff hα hβ hk hm'
      (by decide : 3 ∣ 7 - 1) (by decide : 3 ∣ 4 - 1) u2).mp
      ((MonoidHom.mem_ker (f := φ)).mpr (Units.ext hw1))
    have hpow2 : u2 ^ 2 = 1 := by
      calc u2 ^ 2 = ((α ^ 3) ^ i) ^ 2 := by rw [hi]
        _ = (α ^ 6) ^ i := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, show 3 * (i * 2) = 6 * i by ring]
        _ = 1 := by rw [hα.pow_eq_one, one_pow]
    exact absurd (congrArg Units.val hpow2) (by decide)
  have hw2 : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hw3 : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hw_ne)
  have hLCD : C.IsLCD := by
    refine lcd_constructionA_of_card_sq (by decide : Nat.Prime 7) (by decide : 0 < 1)
      (ZMod.card 7) (by decide : 1 < 3) (by decide : 3 ∣ 7 ^ 1 - 1)
      (by decide : Nat.Prime 2) (by decide : 2 ≠ 7) card_galoisField_two_two
      (by decide : 3 ∣ 4 - 1) hα hβ ?_
    have hu16 : Units.mk0 ((4 ^ 2 : ℕ) : ZMod 7) (by decide) = u2 := Units.ext (by decide)
    rw [hu16]
    exact hw_ne
  have hcard7 : Fintype.card (ZMod 7) = 7 ^ 1 := by simp
  have hdim : Module.finrank F4 C = 7 := by
    simpa using finrank_systematicCode_of_card_eq hcard7 φ 0
  have hφN : φ ^ 3 = 1 := pow_order_mulHomOfPrimRoots hα hβ hk hm' _ _
  let u6 : (ZMod 7)ˣ := Units.mk0 (6 : ZMod 7) (by decide)
  have hm1_val : (φ u6 : F4) = 1 := by
    have hm1_sq : u6 ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; decide)
    have hm1_cube : φ u6 ^ 3 = 1 := by
      rw [← MonoidHom.pow_apply, hφN, MonoidHom.one_apply]
    have hm1_sq' : φ u6 ^ 2 = 1 := by
      rw [← map_pow, hm1_sq, map_one]
    have hm1_one : φ u6 = 1 := by
      calc φ u6 = (φ u6 ^ 3) * φ u6 := by rw [hm1_cube, one_mul]
        _ = (φ u6 ^ 2) ^ 2 := by rw [← pow_succ, ← pow_mul]
        _ = 1 := by rw [hm1_sq', one_pow]
    exact congrArg Units.val hm1_one
  have hP_entry : ∀ x y : ZMod 7, codeMatrix φ 0 x y =
      if y - x = 0 then 0 else if y - x = 1 ∨ y - x = 6 then 1
      else if y - x = 2 ∨ y - x = 5 then w else w ^ 2 := by
    intro x y
    obtain ⟨k, hk_eq⟩ : ∃ k : Fin 7, y - x = ZMod.finEquiv 7 k :=
      ⟨(ZMod.finEquiv 7).symm (y - x), ((ZMod.finEquiv 7).apply_symm_apply _).symm⟩
    rw [codeMatrix_apply, hk_eq]
    fin_cases k
    · change codeMatrixEntry φ 0 0 =
        if (0 : ZMod 7) = 0 then 0 else if (0 : ZMod 7) = 1 ∨ (0 : ZMod 7) = 6 then 1
        else if (0 : ZMod 7) = 2 ∨ (0 : ZMod 7) = 5 then w else w ^ 2
      rw [codeMatrixEntry_zero, ite_of_true rfl]
    · change codeMatrixEntry φ 0 1 =
        if (1 : ZMod 7) = 0 then 0 else if (1 : ZMod 7) = 1 ∨ (1 : ZMod 7) = 6 then 1
        else if (1 : ZMod 7) = 2 ∨ (1 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_true (Or.inl rfl)]
      have hu : (1 : ZMod 7) = ((1 : (ZMod 7)ˣ) : ZMod 7) := rfl
      rw [hu, codeMatrixEntry_units, map_one, Units.val_one]
    · change codeMatrixEntry φ 0 2 =
        if (2 : ZMod 7) = 0 then 0 else if (2 : ZMod 7) = 1 ∨ (2 : ZMod 7) = 6 then 1
        else if (2 : ZMod 7) = 2 ∨ (2 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl rfl)]
      have hu : (2 : ZMod 7) = (u2 : ZMod 7) := rfl
      rw [hu, codeMatrixEntry_units]
    · change codeMatrixEntry φ 0 3 =
        if (3 : ZMod 7) = 0 then 0 else if (3 : ZMod 7) = 1 ∨ (3 : ZMod 7) = 6 then 1
        else if (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
      have hu : (3 : ZMod 7) = ((u6 * u2 ^ 2 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_mul, Units.val_pow_eq_pow_val]; dsimp only [u6, u2]; rfl
      rw [hu, codeMatrixEntry_units, map_mul, map_pow,
        Units.val_mul, Units.val_pow_eq_pow_val, hm1_val, one_mul]
    · change codeMatrixEntry φ 0 4 =
        if (4 : ZMod 7) = 0 then 0 else if (4 : ZMod 7) = 1 ∨ (4 : ZMod 7) = 6 then 1
        else if (4 : ZMod 7) = 2 ∨ (4 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
      have hu : (4 : ZMod 7) = ((u2 ^ 2 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_pow_eq_pow_val]; dsimp only [u2]; rfl
      rw [hu, codeMatrixEntry_units, map_pow, Units.val_pow_eq_pow_val]
    · change codeMatrixEntry φ 0 5 =
        if (5 : ZMod 7) = 0 then 0 else if (5 : ZMod 7) = 1 ∨ (5 : ZMod 7) = 6 then 1
        else if (5 : ZMod 7) = 2 ∨ (5 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inr rfl)]
      have hu : (5 : ZMod 7) = ((u6 * u2 : (ZMod 7)ˣ) : ZMod 7) := by
        rw [Units.val_mul]; dsimp only [u6, u2]; rfl
      rw [hu, codeMatrixEntry_units, map_mul, Units.val_mul, hm1_val, one_mul]
    · change codeMatrixEntry φ 0 6 =
        if (6 : ZMod 7) = 0 then 0 else if (6 : ZMod 7) = 1 ∨ (6 : ZMod 7) = 6 then 1
        else if (6 : ZMod 7) = 2 ∨ (6 : ZMod 7) = 5 then w else w ^ 2
      rw [ite_of_false (by decide), ite_of_true (Or.inr rfl)]
      have hu : (6 : ZMod 7) = (u6 : ZMod 7) := rfl
      rw [hu, codeMatrixEntry_units, hm1_val]
  have hP_symm : (codeMatrix φ 0)ᵀ = codeMatrix φ 0 := by
    ext x y
    rw [Matrix.transpose_apply, hP_entry y x, hP_entry x y, show x - y = -(y - x) by ring]
    exact zmod7_symm_if _ _ _ _ (y - x)
  have hchar2 : ∀ z : F4, z + z = 0 := CharTwo.add_self_eq_zero
  have hdist : (C : Set (ZMod 7 ⊕ ZMod 7 → F4)).hammingMinDist = 5 := by
    let a₀ : ZMod 7 → F4 := fun x ↦ if x = 0 ∨ x = 2 then 1 else if x = 1 then w else 0
    have ha₀_ne : a₀ ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by simpa [a₀] using congrFun h 0)
    have ha₀_0 : a₀ 0 = 1 := by
      change (if (0 : ZMod 7) = 0 ∨ (0 : ZMod 7) = 2 then (1 : F4) else _) = 1
      rw [ite_of_true (Or.inl rfl)]
    have ha₀_1 : a₀ 1 = w := by
      change (if (1 : ZMod 7) = 0 ∨ (1 : ZMod 7) = 2 then (1 : F4)
        else if (1 : ZMod 7) = 1 then w else 0) = w
      rw [ite_of_false (by decide), ite_of_true rfl]
    have ha₀_2 : a₀ 2 = 1 := by
      change (if (2 : ZMod 7) = 0 ∨ (2 : ZMod 7) = 2 then (1 : F4) else _) = 1
      rw [ite_of_true (Or.inr rfl)]
    have ha₀_3 : a₀ 3 = 0 := by
      change (if (3 : ZMod 7) = 0 ∨ (3 : ZMod 7) = 2 then (1 : F4)
        else if (3 : ZMod 7) = 1 then w else 0) = 0
      rw [ite_of_false (by decide), ite_of_false (by decide)]
    have ha₀_4 : a₀ 4 = 0 := by
      change (if (4 : ZMod 7) = 0 ∨ (4 : ZMod 7) = 2 then (1 : F4)
        else if (4 : ZMod 7) = 1 then w else 0) = 0
      rw [ite_of_false (by decide), ite_of_false (by decide)]
    have ha₀_5 : a₀ 5 = 0 := by
      change (if (5 : ZMod 7) = 0 ∨ (5 : ZMod 7) = 2 then (1 : F4)
        else if (5 : ZMod 7) = 1 then w else 0) = 0
      rw [ite_of_false (by decide), ite_of_false (by decide)]
    have ha₀_6 : a₀ 6 = 0 := by
      change (if (6 : ZMod 7) = 0 ∨ (6 : ZMod 7) = 2 then (1 : F4)
        else if (6 : ZMod 7) = 1 then w else 0) = 0
      rw [ite_of_false (by decide), ite_of_false (by decide)]
    have hw_ne0 : w ≠ 0 :=
      fun h ↦ zero_ne_one (by rw [h, zero_pow (by decide)] at hw3; exact hw3)
    have ha₀_norm : hammingNorm a₀ = 3 := by
      have hflt : (Finset.univ.filter fun x : ZMod 7 ↦ a₀ x ≠ 0) = {0, 1, 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨k, hk⟩ : ∃ k : Fin 7, x = ZMod.finEquiv 7 k :=
          ⟨(ZMod.finEquiv 7).symm x, ((ZMod.finEquiv 7).apply_symm_apply x).symm⟩
        rw [hk]
        fin_cases k
        · change a₀ 0 ≠ 0 ↔ (0 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_0]
          exact ⟨fun _ ↦ by decide, fun _ ↦ one_ne_zero⟩
        · change a₀ 1 ≠ 0 ↔ (1 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_1]
          exact ⟨fun _ ↦ by decide, fun _ ↦ hw_ne0⟩
        · change a₀ 2 ≠ 0 ↔ (2 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_2]
          exact ⟨fun _ ↦ by decide, fun _ ↦ one_ne_zero⟩
        · change a₀ 3 ≠ 0 ↔ (3 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_3]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · change a₀ 4 ≠ 0 ↔ (4 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_4]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · change a₀ 5 ≠ 0 ↔ (5 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_5]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · change a₀ 6 ≠ 0 ↔ (6 : ZMod 7) ∈ ({0, 1, 2} : Finset (ZMod 7))
          rw [ha₀_6]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
      rw [hammingNorm, hflt]; decide
    have ha₀P_norm : hammingNorm (a₀ ᵥ* codeMatrix φ 0) = 2 := by
      let r0 : Fin 7 → F4 := ![0, 1, w, w ^ 2, w ^ 2, w, 1]
      have hP_fin : ∀ i j : Fin 7,
          codeMatrix φ 0 (ZMod.finEquiv 7 i) (ZMod.finEquiv 7 j) = r0 (j - i) := by
        intro i j
        rw [hP_entry, ← map_sub (ZMod.finEquiv 7) j i]
        generalize j - i = d
        fin_cases d
        · change (if (0 : ZMod 7) = 0 then (0 : F4) else _) = 0
          rw [ite_of_true rfl]
        · change (if (1 : ZMod 7) = 0 then (0 : F4)
            else if (1 : ZMod 7) = 1 ∨ (1 : ZMod 7) = 6 then 1 else _) = 1
          rw [ite_of_false (by decide), ite_of_true (Or.inl rfl)]
        · change (if (2 : ZMod 7) = 0 then (0 : F4)
            else if (2 : ZMod 7) = 1 ∨ (2 : ZMod 7) = 6 then 1
            else if (2 : ZMod 7) = 2 ∨ (2 : ZMod 7) = 5 then w else _) = w
          rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inl rfl)]
        · change (if (3 : ZMod 7) = 0 then (0 : F4)
            else if (3 : ZMod 7) = 1 ∨ (3 : ZMod 7) = 6 then 1
            else if (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 5 then w else w ^ 2) = w ^ 2
          rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
        · change (if (4 : ZMod 7) = 0 then (0 : F4)
            else if (4 : ZMod 7) = 1 ∨ (4 : ZMod 7) = 6 then 1
            else if (4 : ZMod 7) = 2 ∨ (4 : ZMod 7) = 5 then w else w ^ 2) = w ^ 2
          rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_false (by decide)]
        · change (if (5 : ZMod 7) = 0 then (0 : F4)
            else if (5 : ZMod 7) = 1 ∨ (5 : ZMod 7) = 6 then 1
            else if (5 : ZMod 7) = 2 ∨ (5 : ZMod 7) = 5 then w else _) = w
          rw [ite_of_false (by decide), ite_of_false (by decide), ite_of_true (Or.inr rfl)]
        · change (if (6 : ZMod 7) = 0 then (0 : F4)
            else if (6 : ZMod 7) = 1 ∨ (6 : ZMod 7) = 6 then 1 else _) = 1
          rw [ite_of_false (by decide), ite_of_true (Or.inr rfl)]
      have hval : ∀ y : ZMod 7, (a₀ ᵥ* codeMatrix φ 0) y = if y = 3 ∨ y = 6 then 1 else 0 := by
        intro y
        obtain ⟨k, hk⟩ : ∃ k : Fin 7, y = ZMod.finEquiv 7 k :=
          ⟨(ZMod.finEquiv 7).symm y, ((ZMod.finEquiv 7).apply_symm_apply y).symm⟩
        rw [hk, Matrix.vecMul_apply, dotProduct, zmod7_sum_eq]
        simp only [Matrix.col_apply]
        rw [ha₀_0, ha₀_1, ha₀_2, ha₀_3, ha₀_4, ha₀_5, ha₀_6]
        simp only [one_mul, zero_mul, add_zero]
        change codeMatrix φ 0 (ZMod.finEquiv 7 0) (ZMod.finEquiv 7 k) +
            w * codeMatrix φ 0 (ZMod.finEquiv 7 1) (ZMod.finEquiv 7 k) +
            codeMatrix φ 0 (ZMod.finEquiv 7 2) (ZMod.finEquiv 7 k) =
          if ZMod.finEquiv 7 k = 3 ∨ ZMod.finEquiv 7 k = 6 then 1 else 0
        rw [hP_fin 0 k, hP_fin 1 k, hP_fin 2 k]
        fin_cases k
        · rw [ite_of_false (by decide)]
          change 0 + w * 1 + w = 0
          ring_nf; linear_combination hchar2 w
        · rw [ite_of_false (by decide)]
          change 1 + w * 0 + 1 = 0
          ring_nf; linear_combination hchar2 (1 : F4)
        · rw [ite_of_false (by decide)]
          change w + w * 1 + 0 = 0
          ring_nf; linear_combination hchar2 w
        · rw [ite_of_true (Or.inl (by decide))]
          change w ^ 2 + w * w + 1 = 1
          ring_nf; linear_combination hchar2 (w ^ 2)
        · rw [ite_of_false (by decide)]
          change w ^ 2 + w * (w ^ 2) + w = 0
          ring_nf; linear_combination hw3 + hw2
        · rw [ite_of_false (by decide)]
          change w + w * (w ^ 2) + w ^ 2 = 0
          ring_nf; linear_combination hw3 + hw2
        · rw [ite_of_true (Or.inr (by decide))]
          change 1 + w * w + w ^ 2 = 1
          ring_nf; linear_combination hchar2 (w ^ 2)
      have hflt :
          (Finset.univ.filter fun y : ZMod 7 ↦ (a₀ ᵥ* codeMatrix φ 0) y ≠ 0) = {3, 6} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval y]
        obtain ⟨k, hk⟩ : ∃ k : Fin 7, y = ZMod.finEquiv 7 k :=
          ⟨(ZMod.finEquiv 7).symm y, ((ZMod.finEquiv 7).apply_symm_apply y).symm⟩
        rw [hk]
        fin_cases k
        · rw [ite_of_false (by decide)]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · rw [ite_of_false (by decide)]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · rw [ite_of_false (by decide)]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · rw [ite_of_true (Or.inl (by decide))]
          exact ⟨fun _ ↦ by decide, fun _ ↦ one_ne_zero⟩
        · rw [ite_of_false (by decide)]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · rw [ite_of_false (by decide)]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
        · rw [ite_of_true (Or.inr (by decide))]
          exact ⟨fun _ ↦ by decide, fun _ ↦ one_ne_zero⟩
      rw [hammingNorm, hflt]; decide
    exact hammingMinDist_systematicCode_eq (codeMatrix φ 0)
      (example_4_2_dist_lower w hw3 hw_ne hw2 (codeMatrix φ 0) hP_entry hP_symm)
      a₀ ha₀_ne (by omega)
  have hdual_equiv : TauCeti.IsMonomialEquivalent C C.euclideanDual :=
    isMonomialEquivalent_euclideanDual_of_transpose_eq (codeMatrix φ 0) hP_symm
  exact ⟨hLCD, hdim, hdist, Submodule.isLCD_euclideanDual_iff.mpr hLCD,
    hdual_equiv.finrank_eq.symm.trans hdim, hdual_equiv.hammingMinDist_eq.symm.trans hdist⟩

/-- Existence of primitive roots witnessing `example_4_2`. -/
theorem exists_example_4_2 :
    ∃ (α : (ZMod 7)ˣ) (β : (GaloisField 2 2)ˣ),
      IsPrimitiveRoot α (7 - 1) ∧ IsPrimitiveRoot β (4 - 1) := by
  obtain ⟨β, hβ⟩ := exists_primRoot_galoisField_two_two
  exact ⟨example42Alpha, β, example42Alpha_prim, hβ⟩

end Papers.arxiv_2103_10874

end
