module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10905.Defs
public import Papers.arxiv_2111_10905.LinearDifference

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Variation of Parameters for the Third-Order Linear Difference Equation

Formalizes **Theorem `\label{gensol}`** (`main.tex:713-769`: `eq (vopsol)`, `eq (req)`,
`eq (varp)`, `eq (vop)`) solving the inhomogeneous third-order linear difference equation `IsLin3`
and the general odd Somos-4 equation `IsOddSomos4` via discrete variation of parameters.

## Main declarations

- `varParamStep`, `varParamStep_def`, `varParamStep_apply`, `varParamStep_eq_cofactors`
- `varParamCoeff`, `varParamCoeff_def`, `varParamCoeff_nat`
- `varParamSol`, `varParamSol_def`, `varParamSol_apply`
- `varParamSol_diffOpL_eq_diffOpF`, `existsUnique_varParamSol_nat`, `varParamSol_isLin3`,
  `varParamSol_isOddSomos4`, `existsUnique_isOddSomos4_varParamSol`

## Source correspondence

`Theorem \label{gensol}` (`main.tex:713-769`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

section VariationOfParameters

variable {K : Type*} [Field K]

/-- Variation-of-parameters increment `v_n^(j)` (`eq (vop)`, `main.tex:744-764`). -/
def varParamStep (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K) (n : ℤ) :
    Fin 3 → K :=
  fun j ↦ (casoratianDet yBasis n)⁻¹ *
    ((casoratianMatrix yBasis n).cramer
      ![0, 0, x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n] j)

/-- Function-level unfolding of `varParamStep`. -/
theorem varParamStep_def (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K) (n : ℤ) :
    varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n = fun j ↦ (casoratianDet yBasis n)⁻¹ *
      ((casoratianMatrix yBasis n).cramer
        ![0, 0, x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n] j) := (rfl)

/-- Componentwise evaluation of `varParamStep`. -/
@[simp, grind =] theorem varParamStep_apply (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K)
    (yBasis : Fin 3 → ℤ → K) (n : ℤ) (j : Fin 3) :
    varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n j = (casoratianDet yBasis n)⁻¹ *
      ((casoratianMatrix yBasis n).cramer
        ![0, 0, x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n] j) := (rfl)

/-- Explicit `2 × 2` cofactor formulas for `varParamStep` matching `eq (vop)`
(`main.tex:753-763`). -/
theorem varParamStep_eq_cofactors (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K)
    (n : ℤ) :
    let fac := (x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n) /
      casoratianDet yBasis n
    varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n 0 =
        fac * (yBasis 1 (n + 1) * yBasis 2 (n + 2) - yBasis 2 (n + 1) * yBasis 1 (n + 2)) ∧
      varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n 1 =
        fac * (yBasis 2 (n + 1) * yBasis 0 (n + 2) - yBasis 0 (n + 1) * yBasis 2 (n + 2)) ∧
      varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n 2 =
        fac * (yBasis 0 (n + 1) * yBasis 1 (n + 2) - yBasis 1 (n + 1) * yBasis 0 (n + 2)) := by
  intro fac
  simp only [varParamStep_apply, Matrix.cramer_apply, Matrix.det_fin_three,
    Matrix.updateCol_apply, casoratianMatrix_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [fac, div_eq_mul_inv, show n + 1 + 1 = n + 2 by ring] <;> ring

private lemma casoratianMatrix_mulVec_varParamStep (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K)
    (yBasis : Fin 3 → ℤ → K) {n : ℤ} (hW : casoratianDet yBasis n ≠ 0) :
    Matrix.mulVec (casoratianMatrix yBasis n) (varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n) =
      ![0, 0, x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n] := by
  let b : Fin 3 → K := ![0, 0, x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n]
  have hcr := Matrix.mulVec_cramer (casoratianMatrix yBasis n) b
  have hsm : varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n =
      (casoratianDet yBasis n)⁻¹ • (casoratianMatrix yBasis n).cramer b := by
    ext j; simp [varParamStep_apply, b, smul_eq_mul]
  rw [hsm, Matrix.mulVec_smul, hcr, smul_smul, ← casoratianDet_def, inv_mul_cancel₀ hW, one_smul]

/-- Variation-of-parameters coefficient `f_n^(j)` (`eq (varp)` for `n ≥ 0`, extended to `ℤ`). -/
def varParamCoeff (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K) (f₀ : Fin 3 → K)
    (n : ℤ) (j : Fin 3) : K :=
  if 0 ≤ n then
    f₀ j + ∑ k ∈ Finset.range n.toNat, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis k j
  else
    f₀ j - ∑ k ∈ Finset.range (-n).toNat, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis (n + k) j

/-- Function-level unfolding of `varParamCoeff`. -/
theorem varParamCoeff_def (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K)
    (f₀ : Fin 3 → K) (n : ℤ) :
    varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n = fun j ↦
      if 0 ≤ n then
        f₀ j + ∑ k ∈ Finset.range n.toNat, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis k j
      else
        f₀ j - ∑ k ∈ Finset.range (-n).toNat, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis (n + k) j :=
  (rfl)

/-- For `n : ℕ`, `varParamCoeff ... (n : ℤ) j` matches `eq (varp)` (`main.tex:741`). -/
@[simp, grind =] theorem varParamCoeff_nat (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K)
    (yBasis : Fin 3 → ℤ → K) (f₀ : Fin 3 → K) (n : ℕ) (j : Fin 3) :
    varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j =
      f₀ j + ∑ k ∈ Finset.range n, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis k j := by
  simp only [varParamCoeff, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private lemma varParamCoeff_succ (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K)
    (f₀ : Fin 3 → K) (n : ℤ) (j : Fin 3) :
    varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ (n + 1) j =
      varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j +
        varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n j := by
  let v := varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis
  by_cases hn0 : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      varParamCoeff_nat, varParamCoeff_nat, Finset.sum_range_succ]
    ring
  · have hn_neg : n < 0 := not_le.mp hn0
    by_cases hn1 : n = -1
    · subst hn1
      simp only [varParamCoeff, neg_add_cancel, le_refl, ↓reduceIte, Int.toNat_zero,
        Finset.range_zero, Finset.sum_empty, add_zero, show ¬(0 ≤ (-1 : ℤ)) by omega,
        neg_neg, Int.toNat_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
      ring
    · have hn1_neg : n + 1 < 0 := by omega
      obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m + 1 : ℕ) :=
        ⟨(-n - 1).toNat, by omega⟩
      have hm1 : -(n + 1) = (m : ℤ) := by omega
      rw [varParamCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hn1_neg)),
        varParamCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
      have hto1 : (-(n + 1)).toNat = m := by rw [hm1]; exact Int.toNat_natCast m
      have hto2 : (-n).toNat = m + 1 := by rw [hm]; exact Int.toNat_natCast (m + 1)
      rw [hto1, hto2, Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      have hsum : ∑ k ∈ Finset.range m, v (n + 1 + (k : ℤ)) j =
          ∑ k ∈ Finset.range m, v (n + ((k : ℤ) + 1)) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
      rw [hsum]; ring

/-- Variation-of-parameters ansatz `y_n = ∑ j, f_n^(j) y_n^(j)` (`eq (vopsol)`, `main.tex:720`). -/
def varParamSol (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K) (f₀ : Fin 3 → K)
    (n : ℤ) : K :=
  ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j * yBasis j n

/-- Function-level unfolding of `varParamSol`. -/
theorem varParamSol_def (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K) (yBasis : Fin 3 → ℤ → K)
    (f₀ : Fin 3 → K) :
    varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ = fun n ↦
      ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j * yBasis j n := (rfl)

/-- Pointwise evaluation of `varParamSol`. -/
@[simp, grind =] theorem varParamSol_apply (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K)
    (yBasis : Fin 3 → ℤ → K) (f₀ : Fin 3 → K) (n : ℤ) :
    varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n =
      ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j * yBasis j n := (rfl)

private lemma varParamSol_shift_identities (α₀ α₁ β₀ β₁ J₁ : K) (x : ℤ → K)
    (yBasis : Fin 3 → ℤ → K) (f₀ : Fin 3 → K) (n : ℤ)
    (hW0 : casoratianDet yBasis n ≠ 0) (hW1 : casoratianDet yBasis (n + 1) ≠ 0)
    (hW2 : casoratianDet yBasis (n + 2) ≠ 0) :
    let f := varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀
    let y := varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀
    y n = ∑ j : Fin 3, f n j * yBasis j n ∧
    y (n + 1) = ∑ j : Fin 3, f n j * yBasis j (n + 1) ∧
    y (n + 2) = ∑ j : Fin 3, f n j * yBasis j (n + 2) ∧
    y (n + 3) = ∑ j : Fin 3, f n j * yBasis j (n + 3) +
      x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n := by
  intro f y
  have hrow (m : ℤ) (hWm : casoratianDet yBasis m ≠ 0) (i : Fin 3) :
      ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis m j *
          yBasis j (m + 1 + (i.val : ℤ)) =
        ![0, 0, x (m + 3) * diffOpF α₁ β₁ J₁ x m / linCoeffC3 α₀ β₀ x m] i := by
    have hm := congrFun (casoratianMatrix_mulVec_varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis hWm) i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hm
  have hr00 : ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n j * yBasis j (n + 1) = 0 := by
    simpa [show ((0 : Fin 3).val : ℤ) = 0 from rfl] using hrow n hW0 0
  have hr01 : ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n j * yBasis j (n + 2) = 0 := by
    simpa [show ((1 : Fin 3).val : ℤ) = 1 from rfl,
      show n + 1 + 1 = n + 2 by omega] using hrow n hW0 1
  have hr02 : ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis n j * yBasis j (n + 3) =
      x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n := by
    simpa [show ((2 : Fin 3).val : ℤ) = 2 from rfl,
      show n + 1 + 2 = n + 3 by omega] using hrow n hW0 2
  have hr10 :
      ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis (n + 1) j * yBasis j (n + 2) = 0 := by
    simpa [show ((0 : Fin 3).val : ℤ) = 0 from rfl,
      show n + 1 + 1 = n + 2 by omega] using hrow (n + 1) hW1 0
  have hr11 :
      ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis (n + 1) j * yBasis j (n + 3) = 0 := by
    simpa [show ((1 : Fin 3).val : ℤ) = 1 from rfl,
      show n + 1 + 1 + 1 = n + 3 by omega] using hrow (n + 1) hW1 1
  have hr20 :
      ∑ j : Fin 3, varParamStep α₀ α₁ β₀ β₁ J₁ x yBasis (n + 2) j * yBasis j (n + 3) = 0 := by
    simpa [show ((0 : Fin 3).val : ℤ) = 0 from rfl,
      show n + 2 + 1 = n + 3 by omega] using hrow (n + 2) hW2 0
  have hy1 : y (n + 1) = ∑ j : Fin 3, f n j * yBasis j (n + 1) := by
    simp only [y, varParamSol_apply, f, varParamCoeff_succ, add_mul, Finset.sum_add_distrib]
    linear_combination hr00
  have hy2 : y (n + 2) = ∑ j : Fin 3, f n j * yBasis j (n + 2) := by
    simp only [y, varParamSol_apply, f, show n + 2 = n + 1 + 1 by omega, varParamCoeff_succ,
      add_mul, Finset.sum_add_distrib]
    rw [show n + 1 + 1 = n + 2 by omega]
    linear_combination hr01 + hr10
  have hy3 : y (n + 3) = ∑ j : Fin 3, f n j * yBasis j (n + 3) +
      x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n := by
    simp only [y, varParamSol_apply, f, show n + 3 = n + 2 + 1 by omega,
      show n + 2 = n + 1 + 1 by omega, varParamCoeff_succ, add_mul, Finset.sum_add_distrib]
    rw [show n + 1 + 1 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
    linear_combination hr02 + hr11 + hr20
  exact ⟨rfl, hy1, hy2, hy3⟩

private lemma varParamSol_diffOpL_step (α₀ α₁ β₀ β₁ J₁ : K) {x : ℤ → K}
    {yBasis : Fin 3 → ℤ → K} (f₀ : Fin 3 → K) (n : ℤ)
    (hx3 : x (n + 3) ≠ 0) (hC3 : linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ j : Fin 3, diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW0 : casoratianDet yBasis n ≠ 0) (hW1 : casoratianDet yBasis (n + 1) ≠ 0)
    (hW2 : casoratianDet yBasis (n + 2) ≠ 0) :
    diffOpL α₀ β₀ x (varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀) n = diffOpF α₁ β₁ J₁ x n := by
  obtain ⟨hy0, hy1, hy2, hy3⟩ := varParamSol_shift_identities α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n
    hW0 hW1 hW2
  rw [diffOpL_def, hy0, hy1, hy2, hy3]
  have hlin : ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j *
      diffOpL α₀ β₀ x (yBasis j) n = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ by rw [hbasis j, mul_zero]
  have hsum_eq (c : K) (g : Fin 3 → K) :
      ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j * (c * g j) =
        c * ∑ j : Fin 3, varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n j * g j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [diffOpL_def, mul_add, Finset.sum_add_distrib] at hlin ⊢
  rw [hsum_eq, hsum_eq, hsum_eq, hsum_eq] at hlin
  rw [show linCoeffC3 α₀ β₀ x n * (x (n + 3))⁻¹ *
      (x (n + 3) * diffOpF α₁ β₁ J₁ x n / linCoeffC3 α₀ β₀ x n) = diffOpF α₁ β₁ J₁ x n by
      field_simp [hx3, hC3]]
  linear_combination hlin

/-- **Theorem `\label{gensol}` (`main.tex:738-769`, forward direction on `ℕ`)**: for any
homogeneous basis `yBasis` solving `diffOpL α₀ β₀ x (yBasis j) n = 0` for `n : ℕ` with
nonvanishing `x`, `C_n^(3)`, and `W_n`, `varParamSol` solves `L_n(y_n) = F_n` for all `n : ℕ`. -/
theorem varParamSol_diffOpL_eq_diffOpF (α₀ α₁ β₀ β₁ J₁ : K) {x : ℤ → K}
    {yBasis : Fin 3 → ℤ → K} (f₀ : Fin 3 → K)
    (hx : ∀ n : ℕ, x (n : ℤ) ≠ 0) (hC3 : ∀ n : ℕ, linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ (j : Fin 3) (n : ℕ), diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW : ∀ n : ℕ, casoratianDet yBasis n ≠ 0) (n : ℕ) :
    diffOpL α₀ β₀ x (varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀) n = diffOpF α₁ β₁ J₁ x n :=
  varParamSol_diffOpL_step α₀ α₁ β₀ β₁ J₁ f₀ n
    (by simpa [Nat.cast_add] using hx (n + 3)) (hC3 n) (fun j ↦ hbasis j n)
    (hW n) (by simpa [Nat.cast_add] using hW (n + 1)) (by simpa [Nat.cast_add] using hW (n + 2))

/-- **Theorem `\label{gensol}` (`main.tex:738-769`, existence and uniqueness on `ℕ`)**: every
solution `y` of `L_n(y_n) = F_n` for `n : ℕ` is uniquely represented on `ℕ` by `varParamSol` for
a unique initial parameter triple `f₀ : Fin 3 → K`. -/
theorem existsUnique_varParamSol_nat (α₀ α₁ β₀ β₁ J₁ : K) {x y : ℤ → K}
    {yBasis : Fin 3 → ℤ → K}
    (hx : ∀ n : ℕ, x (n : ℤ) ≠ 0) (hC0 : linCoeffC0 α₀ β₀ x 0 ≠ 0)
    (hC3 : ∀ n : ℕ, linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ (j : Fin 3) (n : ℕ), diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW : ∀ n : ℕ, casoratianDet yBasis n ≠ 0)
    (hy : ∀ n : ℕ, diffOpL α₀ β₀ x y n = diffOpF α₁ β₁ J₁ x n) :
    ∃! f₀ : Fin 3 → K, ∀ n : ℕ, varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n = y n := by
  let b₀ : Fin 3 → K := ![y 1, y 2, y 3 - x 3 * diffOpF α₁ β₁ J₁ x 0 / linCoeffC3 α₀ β₀ x 0]
  let f₀ : Fin 3 → K := (casoratianDet yBasis 0)⁻¹ • (casoratianMatrix yBasis 0).cramer b₀
  have hmul : Matrix.mulVec (casoratianMatrix yBasis 0) f₀ = b₀ := by
    dsimp only [f₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, ← casoratianDet_def,
      inv_mul_cancel₀ (by simpa using hW 0), one_smul]
  have hmatch (i : Fin 3) :
      ∑ j : Fin 3, f₀ j * yBasis j (1 + (i.val : ℤ)) = b₀ i := by
    have hi := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, mul_comm, zero_add] using hi
  have hm1 : ∑ j : Fin 3, f₀ j * yBasis j 1 = y 1 := by simpa [b₀] using hmatch 0
  have hm2 : ∑ j : Fin 3, f₀ j * yBasis j 2 = y 2 := by
    simpa [b₀, show (1 : ℤ) + 1 = 2 by omega] using hmatch 1
  have hm3 : ∑ j : Fin 3, f₀ j * yBasis j 3 =
      y 3 - x 3 * diffOpF α₁ β₁ J₁ x 0 / linCoeffC3 α₀ β₀ x 0 := by
    simpa [b₀, show (1 : ℤ) + 2 = 3 by omega] using hmatch 2
  let yG := varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀
  have hs0 := varParamSol_shift_identities α₀ α₁ β₀ β₁ J₁ x yBasis f₀ 0
    (by simpa using hW 0) (by simpa using hW 1) (by simpa using hW 2)
  have hf0 (j : Fin 3) : varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀ 0 j = f₀ j := by
    simpa using varParamCoeff_nat α₀ α₁ β₀ β₁ J₁ x yBasis f₀ 0 j
  simp only [zero_add, hf0] at hs0
  have hyG1 : yG 1 = y 1 := hs0.2.1.trans hm1
  have hyG2 : yG 2 = y 2 := hs0.2.2.1.trans hm2
  have hyG3 : yG 3 = y 3 := by
    dsimp only [yG]; rw [hs0.2.2.2, hm3]; ring
  have hyG0 : yG 0 = y 0 := by
    have hL_yG := varParamSol_diffOpL_eq_diffOpF α₀ α₁ β₀ β₁ J₁ f₀ hx hC3 hbasis hW 0
    have hL_y := hy 0
    have hdiff := hL_yG.trans hL_y.symm
    simp only [diffOpL_def, Nat.cast_zero, zero_add] at hdiff
    rw [show varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ = yG from rfl] at hdiff
    rw [hyG1, hyG2, hyG3] at hdiff
    have hx0 : x 0 ≠ 0 := by simpa using hx 0
    apply mul_left_cancel₀ (mul_ne_zero hC0 (inv_ne_zero hx0))
    linear_combination hdiff
  have hall : ∀ n : ℕ, yG n = y n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | k
      · exact hyG0
      · exact hyG1
      · exact hyG2
      · have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hk2 := ih (k + 2) (by omega)
        have hL_yG := varParamSol_diffOpL_eq_diffOpF α₀ α₁ β₀ β₁ J₁ f₀ hx hC3 hbasis hW k
        have hL_y := hy k
        have hdiff := hL_yG.trans hL_y.symm
        simp only [diffOpL_def] at hdiff
        rw [show ((k + 1 + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 3 by push_cast; ring]
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
          show varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ = yG from rfl] at hdiff
        rw [hk0, hk1, hk2] at hdiff
        have hx3 : x ((k : ℤ) + 3) ≠ 0 := by simpa [Nat.cast_add] using hx (k + 3)
        apply mul_left_cancel₀ (mul_ne_zero (hC3 k) (inv_ne_zero hx3))
        linear_combination hdiff
  refine ⟨f₀, hall, ?_⟩
  intro f₀' hf₀'
  have hs' := varParamSol_shift_identities α₀ α₁ β₀ β₁ J₁ x yBasis f₀' 0
    (by simpa using hW 0) (by simpa using hW 1) (by simpa using hW 2)
  have hf0' (j : Fin 3) : varParamCoeff α₀ α₁ β₀ β₁ J₁ x yBasis f₀' 0 j = f₀' j := by
    simpa using varParamCoeff_nat α₀ α₁ β₀ β₁ J₁ x yBasis f₀' 0 j
  simp only [zero_add, hf0'] at hs'
  have h1' : ∑ j : Fin 3, f₀' j * yBasis j 1 = y 1 := hs'.2.1.symm.trans (by simpa using hf₀' 1)
  have h2' : ∑ j : Fin 3, f₀' j * yBasis j 2 = y 2 := hs'.2.2.1.symm.trans (by simpa using hf₀' 2)
  have h3' : ∑ j : Fin 3, f₀' j * yBasis j 3 =
      y 3 - x 3 * diffOpF α₁ β₁ J₁ x 0 / linCoeffC3 α₀ β₀ x 0 := by
    have h3eq := hs'.2.2.2.symm.trans (by simpa using hf₀' 3)
    linear_combination h3eq
  have hmul' : Matrix.mulVec (casoratianMatrix yBasis 0) f₀' = b₀ := by
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, mul_comm, b₀] using h1'
    · simpa [Matrix.mulVec, dotProduct, mul_comm, b₀] using h2'
    · simpa [Matrix.mulVec, dotProduct, mul_comm, b₀] using h3'
  have hdiff_mv : Matrix.mulVec (casoratianMatrix yBasis 0) (f₀' - f₀) = 0 := by
    rw [Matrix.mulVec_sub, hmul', hmul, sub_self]
  have hunit : IsUnit (casoratianMatrix yBasis 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (by rw [← casoratianDet_def]; simpa using hW 0))
  have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  exact sub_eq_zero.mp (hinj (by simpa using hdiff_mv))

/-- Full `ℤ`-indexed `IsLin3` solution property for `varParamSol`. -/
theorem varParamSol_isLin3 (α₀ α₁ β₀ β₁ J₁ : K) {x : ℤ → K} {yBasis : Fin 3 → ℤ → K}
    (f₀ : Fin 3 → K) (hx : ∀ n : ℤ, x n ≠ 0) (hC3 : ∀ n : ℤ, linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ (j : Fin 3) (n : ℤ), diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW : ∀ n : ℤ, casoratianDet yBasis n ≠ 0) :
    IsLin3 α₀ α₁ β₀ β₁ J₁ x (varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀) := by
  rw [isLin3_iff]
  intro n
  exact varParamSol_diffOpL_step α₀ α₁ β₀ β₁ J₁ f₀ n
    (hx (n + 3)) (hC3 n) (fun j ↦ hbasis j n) (hW n) (hW (n + 1)) (hW (n + 2))

/-- **Corollary to Theorem `\label{gensol}` (`main.tex:765-769`)**: `varParamSol` solves the odd
Somos-4 recurrence `IsOddSomos4` whenever `x` solves Somos-4 and
`x_{n+1}^2 x_{n+4} - x_n x_{n+3}^2` is nonzero. -/
theorem varParamSol_isOddSomos4 (α₀ α₁ β₀ β₁ J₁ : K) {x : ℤ → K} {yBasis : Fin 3 → ℤ → K}
    (f₀ : Fin 3 → K) (hx : IsSomos4 α₀ β₀ x) (hne : ∀ n : ℤ, x n ≠ 0)
    (hnd : ∀ n : ℤ, x (n + 1) ^ 2 * x (n + 4) - x n * x (n + 3) ^ 2 ≠ 0)
    (hC3 : ∀ n : ℤ, linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ (j : Fin 3) (n : ℤ), diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW : ∀ n : ℤ, casoratianDet yBasis n ≠ 0) :
    IsOddSomos4 α₀ α₁ β₀ β₁ x (varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀) :=
  isOddSomos4_of_isLin3 hx hne hnd (varParamSol_isLin3 α₀ α₁ β₀ β₁ J₁ f₀ hne hC3 hbasis hW)

/-- **Completeness of `varParamSol` for `IsOddSomos4` (`main.tex:765-769`)**: every solution `y` of
`IsOddSomos4` is uniquely given by `varParamSol` with `J₁ = j1Invariant α₀ α₁ β₀ β₁ x y 0` and
unique initial constants `f₀ : Fin 3 → K`. -/
theorem existsUnique_isOddSomos4_varParamSol (α₀ α₁ β₀ β₁ : K) {x y : ℤ → K}
    {yBasis : Fin 3 → ℤ → K} (hx : IsSomos4 α₀ β₀ x) (hne : ∀ n : ℤ, x n ≠ 0)
    (hC0 : ∀ n : ℤ, n ≤ 0 → linCoeffC0 α₀ β₀ x n ≠ 0)
    (hC3 : ∀ n : ℤ, linCoeffC3 α₀ β₀ x n ≠ 0)
    (hbasis : ∀ (j : Fin 3) (n : ℤ), diffOpL α₀ β₀ x (yBasis j) n = 0)
    (hW : ∀ n : ℤ, casoratianDet yBasis n ≠ 0)
    (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y) :
    let J₁ := j1Invariant α₀ α₁ β₀ β₁ x y 0
    ∃! f₀ : Fin 3 → K, ∀ n : ℤ, varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀ n = y n := by
  intro J₁
  have hlin := hy.to_isLin3 hx hne
  rw [isLin3_iff] at hlin
  obtain ⟨f₀, hnat, huniq⟩ := existsUnique_varParamSol_nat α₀ α₁ β₀ β₁ J₁
    (fun n ↦ hne n) (hC0 0 (le_refl 0)) (fun n ↦ hC3 n) (fun j n ↦ hbasis j n)
    (fun n ↦ hW n) (fun n ↦ hlin n)
  let yG := varParamSol α₀ α₁ β₀ β₁ J₁ x yBasis f₀
  have hlinG := varParamSol_isLin3 α₀ α₁ β₀ β₁ J₁ f₀ hne hC3 hbasis hW
  rw [isLin3_iff] at hlinG
  have hbwd : ∀ m : ℕ, yG (-(m : ℤ)) = y (-(m : ℤ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | k
      · simpa [yG] using hnat 0
      · have hpos : ∀ r : ℤ, -(k + 1 : ℤ) < r → yG r = y r := by
          intro r hr
          by_cases hr0 : 0 ≤ r
          · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
            exact hnat t
          · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -r by omega)
            have ht_lt : t < k + 1 := by omega
            simpa [show r = -(t : ℤ) by omega] using ih t ht_lt
        have hk := hlinG (-(k + 1 : ℤ))
        have hk' := hlin (-(k + 1 : ℤ))
        have hdiff := hk.trans hk'.symm
        simp only [diffOpL_def] at hdiff
        change linCoeffC0 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ)))⁻¹ * yG (-(k + 1 : ℤ)) +
            linCoeffC1 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ) + 1))⁻¹ *
              yG (-(k + 1 : ℤ) + 1) +
            linCoeffC2 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ) + 2))⁻¹ *
              yG (-(k + 1 : ℤ) + 2) +
            linCoeffC3 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ) + 3))⁻¹ *
              yG (-(k + 1 : ℤ) + 3) = _ at hdiff
        rw [hpos (-(k + 1 : ℤ) + 1) (by omega), hpos (-(k + 1 : ℤ) + 2) (by omega),
          hpos (-(k + 1 : ℤ) + 3) (by omega)] at hdiff
        have hC0k := hC0 (-(k + 1 : ℤ)) (by omega)
        have hxk := hne (-(k + 1 : ℤ))
        apply mul_left_cancel₀ (mul_ne_zero hC0k (inv_ne_zero hxk))
        simpa [yG] using (by linear_combination hdiff :
          linCoeffC0 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ)))⁻¹ * yG (-(k + 1 : ℤ)) =
            linCoeffC0 α₀ β₀ x (-(k + 1 : ℤ)) * (x (-(k + 1 : ℤ)))⁻¹ * y (-(k + 1 : ℤ)))
  refine ⟨f₀, fun n ↦ ?_, fun f₀' hf₀' ↦ huniq f₀' (fun n ↦ hf₀' n)⟩
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hnat m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    change yG n = y n
    rw [show n = -(m : ℤ) by omega]
    exact hbwd m

end VariationOfParameters

end

end Papers.arxiv_2111_10905
