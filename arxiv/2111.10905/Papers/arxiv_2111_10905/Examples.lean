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

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2111_10905.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2111_10905.DiscreteToda
import Papers.arxiv_2111_10905.HankelFormulae
import Papers.arxiv_2111_10905.LaurentPhenomenon
import Papers.arxiv_2111_10905.LinearDifference

/-!
# Worked Examples: Classical Somos-4 Shadows and Dual Hankel Determinants

Formalizes the worked examples in Sections 3 and 4 of `main.tex`
(`arXiv:2111.10905`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Example `\label{orig}` (`main.tex:800-820`) and Table 1 (`\label{factortable}`,
   `main.tex:771-797`): the original Somos-4 sequence `origSomos4` (`x_{-1..2} = 1`) and its four
   linearly independent homogeneous shadow sequences `y^{(i)} .. y^{(iv)}`, positivity of
   `y^{(i)}`, `y^{(ii)}` (`n ≥ 1`), and `y^{(iii)}` (`n ≥ 1`), discrete Toda variables with
   `H = -2`, second integral `J^{(1)} = -1`, integrality of `y^{(i)}` and `y^{(iv)}`, and Table 1.
2. Three dual-number Hankel determinant examples in Section 4 (`main.tex:908-1012`) over
   `DualNumber ℚ`, reproducing `(origSomos4, shadowEx4)`, `(origSomos4, s4beOdd)`, and
   `(origSomos4, s4alOdd)`.

## Main declarations

- `Papers.arxiv_2111_10905.origSomos4`, `Papers.arxiv_2111_10905.shadowEx2`,
  `Papers.arxiv_2111_10905.origTodaD`, `Papers.arxiv_2111_10905.origTodaV`,
  `Papers.arxiv_2111_10905.shadowEx3`, `Papers.arxiv_2111_10905.shadowEx4`,
  `Papers.arxiv_2111_10905.shadowBasis_linearIndependent`
- `Papers.arxiv_2111_10905.hankelEx1Moments`, `Papers.arxiv_2111_10905.hankelEx1Det`,
  `Papers.arxiv_2111_10905.hankelEx1_det_eq`
- `Papers.arxiv_2111_10905.s4beOdd`, `Papers.arxiv_2111_10905.hankelEx2Moments`,
  `Papers.arxiv_2111_10905.hankelEx2Det`, `Papers.arxiv_2111_10905.hankelEx2_det_eq`
- `Papers.arxiv_2111_10905.s4alOdd`, `Papers.arxiv_2111_10905.hankelEx3Moments`,
  `Papers.arxiv_2111_10905.hankelEx3Det`, `Papers.arxiv_2111_10905.hankelEx3_det_eq`

## Source correspondence

Table `\label{factortable}`, Example `\label{orig}` (`main.tex:771-820`), and Section 4
(`main.tex:908-1012`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

/-! ### Section 3: Original Somos-4 Sequence and Four Shadow Sequences -/

section OriginalSomos4

private def origSomos4Aux : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | k + 4 =>
      (origSomos4Aux (k + 3) * origSomos4Aux (k + 1) + origSomos4Aux (k + 2) ^ 2) /
        origSomos4Aux k

private lemma origSomos4Aux_pos (m : ℕ) : 0 < origSomos4Aux m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · simp [origSomos4Aux]
    · simp [origSomos4Aux]
    · simp [origSomos4Aux]
    · simp [origSomos4Aux]
    · rw [origSomos4Aux]
      have h0 : 0 < origSomos4Aux k := ih k (by omega)
      have h1 : 0 < origSomos4Aux (k + 1) := ih (k + 1) (by omega)
      have h2 : 0 < origSomos4Aux (k + 2) := ih (k + 2) (by omega)
      have h3 : 0 < origSomos4Aux (k + 3) := ih (k + 3) (by omega)
      positivity

/-- Original Somos-4 sequence `x_n` with `α = β = 1` and `x_{-1} = x_0 = x_1 = x_2 = 1`
(Table `\label{factortable}`, Example `\label{orig}`). -/
def origSomos4 (n : ℤ) : ℚ :=
  if -1 ≤ n then origSomos4Aux (n + 1).toNat else origSomos4Aux (2 - n).toNat

/-- Initial value `origSomos4 (-1) = 1`. -/
theorem origSomos4_neg_one : origSomos4 (-1) = 1 := by simp [origSomos4, origSomos4Aux]

/-- Initial value `origSomos4 0 = 1`. -/
@[simp, grind =] theorem origSomos4_zero : origSomos4 0 = 1 := by simp [origSomos4, origSomos4Aux]

/-- Initial value `origSomos4 1 = 1`. -/
@[simp, grind =] theorem origSomos4_one : origSomos4 1 = 1 := by simp [origSomos4, origSomos4Aux]

/-- Initial value `origSomos4 2 = 1`. -/
@[simp, grind =] theorem origSomos4_two : origSomos4 2 = 1 := by simp [origSomos4, origSomos4Aux]

/-- Every term of `origSomos4` is strictly positive. -/
theorem origSomos4_pos (n : ℤ) : 0 < origSomos4 n := by
  dsimp only [origSomos4]
  split_ifs <;> exact origSomos4Aux_pos _

/-- Every term of `origSomos4` is nonzero. -/
theorem origSomos4_ne_zero (n : ℤ) : origSomos4 n ≠ 0 :=
  (origSomos4_pos n).ne'

/-- Time-reversal symmetry `origSomos4 (1 - n) = origSomos4 n` for all `n : ℤ`. -/
theorem origSomos4_rev (n : ℤ) : origSomos4 (1 - n) = origSomos4 n := by
  dsimp only [origSomos4]
  split_ifs with h1 h2 h3
  · have hcase : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> simp [origSomos4Aux]
  · congr 1; omega
  · congr 1; omega
  · omega

private lemma origSomos4_nonneg_rec {n : ℤ} (hn : -1 ≤ n) :
    origSomos4 (n + 4) * origSomos4 n =
      1 * origSomos4 (n + 3) * origSomos4 (n + 1) + 1 * origSomos4 (n + 2) ^ 2 := by
  have hk (m : ℤ) (hm : -1 ≤ m) : origSomos4 m = origSomos4Aux (m + 1).toNat := by
    rw [origSomos4, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
  set k : ℕ := (n + 1).toNat
  rw [hk n hn, hk (n + 1) (by omega), hk (n + 2) (by omega), hk (n + 3) (by omega),
    hk (n + 4) (by omega)]
  rw [show (n + 4 + 1).toNat = k + 4 by omega, show (n + 3 + 1).toNat = k + 3 by omega,
    show (n + 2 + 1).toNat = k + 2 by omega, show (n + 1 + 1).toNat = k + 1 by omega]
  rw [origSomos4Aux, div_mul_cancel₀ _ (origSomos4Aux_pos k).ne']
  ring

/-- `origSomos4` satisfies the Somos-4 recurrence `IsSomos4 1 1` for all `n : ℤ`. -/
theorem isSomos4_origSomos4 : IsSomos4 (1 : ℚ) 1 origSomos4 := by
  rw [isSomos4_def]
  intro n
  by_cases hn : -1 ≤ n
  · exact origSomos4_nonneg_rec hn
  · set m : ℤ := -3 - n
    have hrec := origSomos4_nonneg_rec (by omega : -1 ≤ m)
    rw [show m + 4 = 1 - n by omega, show m + 3 = 1 - (n + 1) by omega,
      show m + 2 = 1 - (n + 2) by omega, show m + 1 = 1 - (n + 3) by omega,
      show m = 1 - (n + 4) by omega, origSomos4_rev, origSomos4_rev, origSomos4_rev,
      origSomos4_rev, origSomos4_rev] at hrec
    linear_combination hrec

/-- Forward step formula for `origSomos4`. -/
theorem origSomos4_add_four (n : ℤ) :
    origSomos4 (n + 4) =
      (origSomos4 (n + 3) * origSomos4 (n + 1) + origSomos4 (n + 2) ^ 2) / origSomos4 n := by
  have h := (isSomos4_def _ _ _).mp isSomos4_origSomos4 n
  rw [eq_div_iff (origSomos4_ne_zero n)]
  linear_combination h

/-- Every term of `origSomos4` is a positive integer. -/
theorem origSomos4_int (n : ℤ) : ∃ k : ℤ, 0 < k ∧ origSomos4 n = (k : ℚ) := by
  let x : ℤ → ℚ := fun k ↦ origSomos4 (k - 1)
  have hx : IsSomos4 (1 : ℚ) 1 x := by
    rw [isSomos4_def]; intro k
    have h := (isSomos4_def _ _ _).mp isSomos4_origSomos4 (k - 1)
    simpa only [x, show k - 1 + 4 = k + 4 - 1 by omega, show k - 1 + 3 = k + 3 - 1 by omega,
      show k - 1 + 2 = k + 2 - 1 by omega, show k - 1 + 1 = k + 1 - 1 by omega] using h
  have hy : IsOddSomos4 (1 : ℚ) 0 1 0 x (fun _ ↦ 0) := by
    rw [isOddSomos4_def]; intro _; ring
  have hres := (dualSomos4_int_of_charZero (A := ℚ) 0 0 0 0 0 0 hx hy
    (by simp [x, origSomos4_neg_one]) (by simp [x]) (by simp [x]) (by simp [x])
    rfl rfl rfl rfl (n + 1)).1
  simpa only [x, add_sub_cancel_right] using hres

/-- The conserved quantity `somos4Invariant 1 1 origSomos4 n` equals `4` for all `n : ℤ`. -/
theorem somos4Invariant_origSomos4 (n : ℤ) :
    somos4Invariant (1 : ℚ) 1 origSomos4 n = 4 := by
  have h3 : origSomos4 3 = 2 := by
    rw [show (3 : ℤ) = (-1 : ℤ) + 4 by omega, origSomos4_add_four]
    norm_num [origSomos4_neg_one]
  have h0 : somos4Invariant (1 : ℚ) 1 origSomos4 0 = 4 := by
    rw [somos4Invariant_def]; norm_num [h3]
  induction n using Int.induction_on with
  | zero => exact h0
  | succ k ih =>
    rw [somos4Invariant_succ isSomos4_origSomos4 origSomos4_ne_zero k, ih]
  | pred k ih =>
    have hstep := somos4Invariant_succ isSomos4_origSomos4 origSomos4_ne_zero (-(k : ℤ) - 1)
    simp only [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hstep
    exact hstep.symm.trans ih

/-- Exact values of `origSomos4` (`y_n^{(i)}`) for `n = -1..12`. -/
theorem origSomos4_table :
    origSomos4 (-1) = 1 ∧ origSomos4 0 = 1 ∧ origSomos4 1 = 1 ∧ origSomos4 2 = 1 ∧
      origSomos4 3 = 2 ∧ origSomos4 4 = 3 ∧ origSomos4 5 = 7 ∧ origSomos4 6 = 23 ∧
      origSomos4 7 = 59 ∧ origSomos4 8 = 314 ∧ origSomos4 9 = 1529 ∧
      origSomos4 10 = 8209 ∧ origSomos4 11 = 83313 ∧ origSomos4 12 = 620297 := by
  have hm1 := origSomos4_neg_one; have h0 := origSomos4_zero
  have h1 := origSomos4_one; have h2 := origSomos4_two
  have step (n : ℤ) (a b c d r : ℚ) (ha : origSomos4 n = a) (hb : origSomos4 (n + 1) = b)
      (hc : origSomos4 (n + 2) = c) (hd : origSomos4 (n + 3) = d)
      (hr : (d * b + c ^ 2) / a = r) : origSomos4 (n + 4) = r := by
    rw [origSomos4_add_four, ha, hb, hc, hd, hr]
  have h3 := step (-1) 1 1 1 1 2 hm1 h0 h1 h2 (by norm_num)
  have h4 := step 0 1 1 1 2 3 h0 h1 h2 h3 (by norm_num)
  have h5 := step 1 1 1 2 3 7 h1 h2 h3 h4 (by norm_num)
  have h6 := step 2 1 2 3 7 23 h2 h3 h4 h5 (by norm_num)
  have h7 := step 3 2 3 7 23 59 h3 h4 h5 h6 (by norm_num)
  have h8 := step 4 3 7 23 59 314 h4 h5 h6 h7 (by norm_num)
  have h9 := step 5 7 23 59 314 1529 h5 h6 h7 h8 (by norm_num)
  have h10 := step 6 23 59 314 1529 8209 h6 h7 h8 h9 (by norm_num)
  have h11 := step 7 59 314 1529 8209 83313 h7 h8 h9 h10 (by norm_num)
  have h12 := step 8 314 1529 8209 83313 620297 h8 h9 h10 h11 (by norm_num)
  exact ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end OriginalSomos4

section ShadowTwo

/-- Second shadow sequence `y_n^{(ii)} = n x_n` for `origSomos4`. -/
def shadowEx2 (n : ℤ) : ℚ := (n : ℚ) * origSomos4 n

/-- Function-level unfolding of `shadowEx2`. -/
theorem shadowEx2_def : shadowEx2 = fun (n : ℤ) ↦ (n : ℚ) * origSomos4 n := (rfl)

/-- Pointwise evaluation of `shadowEx2`. -/
@[simp, grind =] theorem shadowEx2_apply (n : ℤ) : shadowEx2 n = (n : ℚ) * origSomos4 n := (rfl)

/-- `shadowEx2` solves the homogeneous shadow Somos-4 equation for `origSomos4`. -/
theorem isHomogShadow_shadowEx2 : IsHomogShadow (1 : ℚ) 1 origSomos4 shadowEx2 :=
  isHomogShadow_id_mul isSomos4_origSomos4

/-- `shadowEx2` lies in the kernel of `diffOpL 1 1 origSomos4`. -/
theorem diffOpL_shadowEx2 (n : ℤ) : diffOpL (1 : ℚ) 1 origSomos4 shadowEx2 n = 0 :=
  diffOpL_id_mul (1 : ℚ) 1 origSomos4_ne_zero n

/-- `shadowEx2 n` is strictly positive for `n ≥ 1`. -/
theorem shadowEx2_pos {n : ℤ} (hn : 1 ≤ n) : 0 < shadowEx2 n :=
  mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < n)) (origSomos4_pos n)

/-- Exact values of `shadowEx2` (`y_n^{(ii)}`) for `n = -1..12`. -/
theorem shadowEx2_table :
    shadowEx2 (-1) = -1 ∧ shadowEx2 0 = 0 ∧ shadowEx2 1 = 1 ∧ shadowEx2 2 = 2 ∧
      shadowEx2 3 = 6 ∧ shadowEx2 4 = 12 ∧ shadowEx2 5 = 35 ∧ shadowEx2 6 = 138 ∧
      shadowEx2 7 = 413 ∧ shadowEx2 8 = 2512 ∧ shadowEx2 9 = 13761 ∧
      shadowEx2 10 = 82090 ∧ shadowEx2 11 = 916443 ∧ shadowEx2 12 = 7443564 := by
  obtain ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := origSomos4_table
  simp only [shadowEx2_apply, hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end ShadowTwo

section OddSomos4Rec

private def oddSomos4Fwd (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) : ℕ → ℚ
  | 0 => ym1
  | 1 => y₀
  | 2 => y₁
  | 3 => y₂
  | k + 4 =>
      (α₁ * origSomos4 k * origSomos4 (k + 2) + β₁ * origSomos4 (k + 1) ^ 2 +
        origSomos4 k * oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 3) +
        2 * origSomos4 (k + 1) * oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 2) +
        origSomos4 (k + 2) * oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 1) -
        origSomos4 (k + 3) * oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ k) / origSomos4 ((k : ℤ) - 1)

private def oddSomos4Bwd (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) : ℕ → ℚ
  | 0 => y₂
  | 1 => y₁
  | 2 => y₀
  | 3 => ym1
  | k + 4 =>
      (α₁ * origSomos4 (-(k : ℤ) - 1) * origSomos4 (1 - (k : ℤ)) +
        β₁ * origSomos4 (-(k : ℤ)) ^ 2 +
        origSomos4 (-(k : ℤ) - 1) * oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 1) +
        2 * origSomos4 (-(k : ℤ)) * oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 2) +
        origSomos4 (1 - (k : ℤ)) * oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (k + 3) -
        origSomos4 (-(k : ℤ) - 2) * oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ k) /
          origSomos4 (2 - (k : ℤ))

private def oddSomos4Rec (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) (n : ℤ) : ℚ :=
  if -1 ≤ n then oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ (n + 1).toNat
  else oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (2 - n).toNat

private lemma oddSomos4Rec_init (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) :
    oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂ (-1) = ym1 ∧
      oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂ 0 = y₀ ∧
      oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂ 1 = y₁ ∧
      oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂ 2 = y₂ := by
  simp [oddSomos4Rec, oddSomos4Fwd]

private lemma oddSomos4Rec_eq_bwd_of_le_two {α₁ β₁ ym1 y₀ y₁ y₂ : ℚ} {n : ℤ} (hn : n ≤ 2) :
    oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂ n = oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (2 - n).toNat := by
  by_cases hn1 : -1 ≤ n
  · have hcase : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> simp [oddSomos4Rec, oddSomos4Fwd, oddSomos4Bwd]
  · simp [oddSomos4Rec, hn1]

private lemma isOddSomos4_oddSomos4Rec (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) :
    IsOddSomos4 1 α₁ 1 β₁ origSomos4 (oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂) := by
  rw [isOddSomos4_def]
  intro n
  let y := oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂
  change origSomos4 n * y (n + 4) - 1 * origSomos4 (n + 1) * y (n + 3) -
      2 * 1 * origSomos4 (n + 2) * y (n + 2) - 1 * origSomos4 (n + 3) * y (n + 1) +
      origSomos4 (n + 4) * y n =
    α₁ * origSomos4 (n + 1) * origSomos4 (n + 3) + β₁ * origSomos4 (n + 2) ^ 2
  by_cases hn : -1 ≤ n
  · set k : ℕ := (n + 1).toNat
    have hfwd (m : ℤ) (hm : -1 ≤ m) :
        y m = oddSomos4Fwd α₁ β₁ ym1 y₀ y₁ y₂ (m + 1).toNat := by
      simp [y, oddSomos4Rec, hm]
    rw [hfwd n hn, hfwd (n + 1) (by omega), hfwd (n + 2) (by omega), hfwd (n + 3) (by omega),
      hfwd (n + 4) (by omega), show (n + 4 + 1).toNat = k + 4 by omega,
      show (n + 3 + 1).toNat = k + 3 by omega, show (n + 2 + 1).toNat = k + 2 by omega,
      show (n + 1 + 1).toNat = k + 1 by omega, oddSomos4Fwd, show (k : ℤ) - 1 = n by omega,
      mul_div_cancel₀ _ (origSomos4_ne_zero n), show (k : ℤ) + 3 = n + 4 by omega,
      show (k : ℤ) + 2 = n + 3 by omega, show (k : ℤ) + 1 = n + 2 by omega,
      show (k : ℤ) = n + 1 by omega]
    ring
  · set k : ℕ := (-n - 2).toNat
    have hbwd (m : ℤ) (hm : m ≤ 2) :
        y m = oddSomos4Bwd α₁ β₁ ym1 y₀ y₁ y₂ (2 - m).toNat :=
      oddSomos4Rec_eq_bwd_of_le_two hm
    rw [hbwd n (by omega), hbwd (n + 1) (by omega), hbwd (n + 2) (by omega),
      hbwd (n + 3) (by omega), hbwd (n + 4) (by omega), show (2 - n).toNat = k + 4 by omega,
      show (2 - (n + 1)).toNat = k + 3 by omega, show (2 - (n + 2)).toNat = k + 2 by omega,
      show (2 - (n + 3)).toNat = k + 1 by omega, show (2 - (n + 4)).toNat = k by omega,
      oddSomos4Bwd, show (2 - (k : ℤ)) = n + 4 by omega, show (1 - (k : ℤ)) = n + 3 by omega,
      show (-(k : ℤ) - 2) = n by omega, show (-(k : ℤ) - 1) = n + 1 by omega,
      show (-(k : ℤ)) = n + 2 by omega, mul_div_cancel₀ _ (origSomos4_ne_zero (n + 4))]
    ring

private lemma oddSomos4Rec_add_four (α₁ β₁ ym1 y₀ y₁ y₂ : ℚ) (n : ℤ) :
    let y := oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂
    y (n + 4) =
      (α₁ * origSomos4 (n + 1) * origSomos4 (n + 3) + β₁ * origSomos4 (n + 2) ^ 2 +
        origSomos4 (n + 1) * y (n + 3) + 2 * origSomos4 (n + 2) * y (n + 2) +
        origSomos4 (n + 3) * y (n + 1) - origSomos4 (n + 4) * y n) / origSomos4 n := by
  intro y
  have h := (isOddSomos4_def _ _ _ _ _ _).mp (isOddSomos4_oddSomos4Rec α₁ β₁ ym1 y₀ y₁ y₂) n
  rw [eq_div_iff (origSomos4_ne_zero n)]
  linear_combination h

private lemma isSomos4_origSomos4_shift : IsSomos4 (1 : ℚ) 1 (fun k ↦ origSomos4 (k - 1)) := by
  rw [isSomos4_def]; intro k
  have h := (isSomos4_def _ _ _).mp isSomos4_origSomos4 (k - 1)
  simpa only [show k - 1 + 4 = k + 4 - 1 by omega, show k - 1 + 3 = k + 3 - 1 by omega,
    show k - 1 + 2 = k + 2 - 1 by omega, show k - 1 + 1 = k + 1 - 1 by omega] using h

private lemma isOddSomos4_shift {α₁ β₁ : ℚ} {y : ℤ → ℚ}
    (hy : IsOddSomos4 1 α₁ 1 β₁ origSomos4 y) :
    IsOddSomos4 (1 : ℚ) α₁ 1 β₁ (fun k ↦ origSomos4 (k - 1)) (fun k ↦ y (k - 1)) := by
  rw [isOddSomos4_def]; intro k
  have h := (isOddSomos4_def _ _ _ _ _ _).mp hy (k - 1)
  simpa only [show k - 1 + 4 = k + 4 - 1 by omega, show k - 1 + 3 = k + 3 - 1 by omega,
    show k - 1 + 2 = k + 2 - 1 by omega, show k - 1 + 1 = k + 1 - 1 by omega] using h

private lemma oddSomos4_int_of_isOddSomos4 (α₁ β₁ : ℤ) (ym1 y₀ y₁ y₂ : ℤ) {y : ℤ → ℚ}
    (hy : IsOddSomos4 1 (α₁ : ℚ) 1 (β₁ : ℚ) origSomos4 y)
    (hym1 : y (-1) = ym1) (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (n : ℤ) :
    ∃ m : ℤ, y n = (m : ℚ) := by
  have hres := (dualSomos4_int_of_charZero (A := ℚ) α₁ β₁ ym1 y₀ y₁ y₂
    isSomos4_origSomos4_shift (isOddSomos4_shift hy)
    (by simp [origSomos4_neg_one]) (by simp) (by simp) (by simp)
    (by simp [hym1]) (by simp [hy0]) (by simp [hy1]) (by simp [hy2]) (n + 1)).2
  simpa only [add_sub_cancel_right] using hres

private lemma dualSomos4_orig_init_zero {α₁ β₁ : ℚ} {y : ℤ → ℚ}
    (hy : IsOddSomos4 1 α₁ 1 β₁ origSomos4 y) (hm1 : y (-1) = 0) (h0 : y 0 = 0)
    (h1 : y 1 = 0) (h2 : y 2 = 0) :
    let X : ℤ → DualNumber ℚ := fun k ↦
      TrivSqZeroExt.inl (origSomos4 (k - 1)) + TrivSqZeroExt.inr (y (k - 1))
    IsSomos4 (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr α₁ : DualNumber ℚ)
      (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr β₁) X ∧
      X 0 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 0 ∧
      X 1 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 0 ∧
      X 2 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 0 ∧
      X 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 0 := by
  intro X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isSomos4_dualNumber_iff]
    simp only [X, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    exact ⟨isSomos4_origSomos4_shift, isOddSomos4_shift hy⟩
  · ext <;> simp [X, origSomos4_neg_one, hm1]
  · ext <;> simp [X, h0]
  · ext <;> simp [X, h1]
  · ext <;> simp [X, h2]

private lemma oddSomos4_step_eval {α₁ β₁ : ℚ} {y : ℤ → ℚ}
    (hy : IsOddSomos4 1 α₁ 1 β₁ origSomos4 y) (n : ℤ) (a b c d e ya yb yc yd r : ℚ)
    (ha : origSomos4 n = a) (hb : origSomos4 (n + 1) = b) (hc : origSomos4 (n + 2) = c)
    (hd : origSomos4 (n + 3) = d) (he : origSomos4 (n + 4) = e)
    (hya : y n = ya) (hyb : y (n + 1) = yb) (hyc : y (n + 2) = yc) (hyd : y (n + 3) = yd)
    (hr : (α₁ * b * d + β₁ * c ^ 2 + b * yd + 2 * c * yc + d * yb - e * ya) / a = r) :
    y (n + 4) = r := by
  have h := (isOddSomos4_def _ _ _ _ _ _).mp hy n
  rw [ha, hb, hc, hd, he, hya, hyb, hyc, hyd] at h
  rw [← hr, eq_div_iff (by rw [← ha]; exact origSomos4_ne_zero n)]
  linear_combination h

end OddSomos4Rec

section ShadowThree

/-- Ratio sequence `d_n = x_{n+1} x_{n-1} / x_n^2` associated with `origSomos4`. -/
def origTodaD (n : ℤ) : ℚ := ratioSeq origSomos4 n

/-- Function-level unfolding of `origTodaD`. -/
theorem origTodaD_def : origTodaD = ratioSeq origSomos4 := (rfl)

/-- Pointwise evaluation of `origTodaD`. -/
@[simp, grind =] theorem origTodaD_apply (n : ℤ) : origTodaD n = ratioSeq origSomos4 n := (rfl)

/-- Every term `origTodaD n` is strictly positive. -/
theorem origTodaD_pos (n : ℤ) : 0 < origTodaD n := by
  rw [origTodaD_apply, ratioSeq_def]
  exact div_pos (mul_pos (origSomos4_pos _) (origSomos4_pos _)) (sq_pos_of_pos (origSomos4_pos _))

/-- `origTodaD` satisfies the symmetric QRT recurrence `IsQRT 1 1`. -/
theorem isQRT_origTodaD : IsQRT (1 : ℚ) 1 origTodaD :=
  isQRT_ratioSeq isSomos4_origSomos4 origSomos4_ne_zero

/-- The QRT invariant `qrtInvariant 1 1 (origTodaD n) (origTodaD (n + 1))` equals `4`. -/
theorem qrtInvariant_origTodaD (n : ℤ) :
    qrtInvariant (1 : ℚ) 1 (origTodaD n) (origTodaD (n + 1)) = 4 := by
  have h := somos4Invariant_eq_qrtInvariant (1 : ℚ) 1 origSomos4_ne_zero (n - 1)
  simp only [sub_add_cancel, show n - 1 + 2 = n + 1 by omega] at h
  rw [← origTodaD_apply, ← origTodaD_apply] at h
  rw [← h, somos4Invariant_origSomos4]

/-- Auxiliary Toda momentum sequence `v_n = d_{n+1} d_n - 2` for `origSomos4`. -/
def origTodaV (n : ℤ) : ℚ := origTodaD (n + 1) * origTodaD n - 2

/-- Function-level unfolding of `origTodaV`. -/
theorem origTodaV_def : origTodaV = fun n ↦ origTodaD (n + 1) * origTodaD n - 2 := (rfl)

/-- Pointwise evaluation of `origTodaV`. -/
@[simp, grind =] theorem origTodaV_apply (n : ℤ) :
    origTodaV n = origTodaD (n + 1) * origTodaD n - 2 := (rfl)

/-- `(origTodaV, origTodaD)` satisfies `IsDiscreteToda (-1) (-3)`. -/
theorem isDiscreteToda_origToda : IsDiscreteToda (-1 : ℚ) (-3) origTodaV origTodaD := by
  rw [isDiscreteToda_iff]
  intro n
  have hd0 : origTodaD n ≠ 0 := (origTodaD_pos n).ne'
  have hd1 : origTodaD (n + 1) ≠ 0 := (origTodaD_pos (n + 1)).ne'
  have hqrt := (isQRT_def _ _ _).mp isQRT_origTodaD n
  have hJ := qrtInvariant_origTodaD n
  rw [qrtInvariant_def] at hJ
  have hJ1 : origTodaD (n + 1) ^ 2 * origTodaD n ^ 2 + origTodaD (n + 1) + origTodaD n + 1 =
      4 * origTodaD (n + 1) * origTodaD n := by
    field_simp [hd0, hd1] at hJ
    linear_combination hJ
  constructor
  · have hq : origTodaD (n + 1) * origTodaD (n - 1) * origTodaD n ^ 2 = origTodaD n + 1 := by
      rw [hqrt]; field_simp [hd0]
    rw [origTodaV_apply, origTodaV_apply, sub_add_cancel]
    field_simp [hd0]
    apply mul_left_cancel₀ hd1
    linear_combination hJ1 + hq
  · rw [origTodaV_apply]
    linear_combination hJ1

/-- Initial data `v_{-1} = 0, v_0 = -1, d_0 = 1, d_1 = 1` for `(origTodaV, origTodaD)`. -/
theorem origToda_init :
    origTodaV (-1) = 0 ∧ origTodaV 0 = -1 ∧ origTodaD 0 = 1 ∧ origTodaD 1 = 1 := by
  have hm2 : origSomos4 (-2) = 2 := by
    have hr := origSomos4_rev (-2)
    rw [show (1 - (-2 : ℤ)) = 3 by omega] at hr
    rw [← hr]
    exact origSomos4_table.2.2.2.2.1
  obtain ⟨hm1, h0, h1, h2, _⟩ := origSomos4_table
  have hd0 : origTodaD 0 = 1 := by rw [origTodaD_apply, ratioSeq_def]; simp [hm1, h0, h1]
  have hd1 : origTodaD 1 = 1 := by rw [origTodaD_apply, ratioSeq_def]; simp [h0, h1, h2]
  have hdm1 : origTodaD (-1) = 2 := by
    rw [origTodaD_apply, ratioSeq_def]
    simp only [show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) - 1 = -2 by omega, h0, hm2, hm1]
    norm_num
  refine ⟨?_, ?_, hd0, hd1⟩
  · rw [origTodaV_apply, show (-1 : ℤ) + 1 = 0 by omega, hd0, hdm1]; norm_num
  · rw [origTodaV_apply, zero_add, hd1, hd0]; norm_num

/-- Conservation of `discreteTodaH (-1) (-3) (origTodaV (n - 1)) (origTodaD n) = -2`. -/
theorem discreteTodaH_origToda (n : ℤ) :
    discreteTodaH (-1 : ℚ) (-3) (origTodaV (n - 1)) (origTodaD n) = -2 := by
  rw [discreteTodaH_const isDiscreteToda_origToda (fun k ↦ (origTodaD_pos k).ne') n]
  obtain ⟨hvm1, _, hd0, _⟩ := origToda_init
  rw [discreteTodaH_def, hvm1, hd0]
  norm_num

/-- Identity `-(v_n + v_{n-1}) = 1 / d_n` for `(origTodaV, origTodaD)`. -/
theorem neg_origTodaV_add_prev (n : ℤ) :
    -(origTodaV n + origTodaV (n - 1)) = 1 / origTodaD n := by
  have h := ((isDiscreteToda_iff _ _ _ _).mp isDiscreteToda_origToda n).1
  linear_combination -h

/-- Positivity `-(v_n + v_{n-1}) > 0` for all `n : ℤ`. -/
theorem neg_origTodaV_add_prev_pos (n : ℤ) :
    0 < -(origTodaV n + origTodaV (n - 1)) := by
  rw [neg_origTodaV_add_prev]
  exact div_pos one_pos (origTodaD_pos n)

private def shadowEx3Ratio (n : ℤ) : ℚ :=
  if 0 ≤ n then -∑ j ∈ Finset.range n.toNat, origTodaV (j : ℤ)
  else ∑ j ∈ Finset.range (-n).toNat, origTodaV (-1 - (j : ℤ))

private lemma shadowEx3Ratio_step (n : ℤ) :
    shadowEx3Ratio (n + 1) - shadowEx3Ratio n = -origTodaV n := by
  dsimp only [shadowEx3Ratio]
  by_cases hn0 : 0 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hn0).elim),
      show (n + 1).toNat = n.toNat + 1 by omega, Finset.sum_range_succ,
      show ((n.toNat : ℤ)) = n by omega]
    ring
  · by_cases hnm1 : n = -1
    · subst hnm1
      simp only [neg_add_cancel, le_refl, ↓reduceIte, Int.toNat_zero, Finset.range_zero,
        Finset.sum_empty, neg_zero, show ¬(0 ≤ (-1 : ℤ)) by omega,
        show (-(-1 : ℤ)).toNat = 1 by omega, Finset.sum_range_one, Nat.cast_zero, sub_zero,
        zero_sub]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hn0 (by omega)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
        show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show -1 - ((-(n + 1)).toNat : ℤ) = n by omega]
      ring

/-- Third shadow sequence `y_n^{(iii)}` defined by the Toda telescoping sum `eq (vsum)`. -/
def shadowEx3 (n : ℤ) : ℚ :=
  if 0 ≤ n then -origSomos4 n * ∑ j ∈ Finset.range n.toNat, origTodaV (j : ℤ)
  else origSomos4 n * ∑ j ∈ Finset.range (-n).toNat, origTodaV (-1 - (j : ℤ))

/-- Function-level unfolding of `shadowEx3`. -/
theorem shadowEx3_def :
    shadowEx3 = fun n ↦
      if 0 ≤ n then -origSomos4 n * ∑ j ∈ Finset.range n.toNat, origTodaV (j : ℤ)
      else origSomos4 n * ∑ j ∈ Finset.range (-n).toNat, origTodaV (-1 - (j : ℤ)) := (rfl)

/-- Pointwise evaluation of `shadowEx3`. -/
@[simp, grind =] theorem shadowEx3_apply (n : ℤ) :
    shadowEx3 n =
      if 0 ≤ n then -origSomos4 n * ∑ j ∈ Finset.range n.toNat, origTodaV (j : ℤ)
      else origSomos4 n * ∑ j ∈ Finset.range (-n).toNat, origTodaV (-1 - (j : ℤ)) := (rfl)

/-- Evaluation of `shadowEx3 n` for `0 ≤ n`. -/
theorem shadowEx3_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    shadowEx3 n = -origSomos4 n * ∑ j ∈ Finset.range n.toNat, origTodaV (j : ℤ) := by
  rw [shadowEx3_apply, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]

/-- Evaluation of `shadowEx3 n` for `n < 0`. -/
theorem shadowEx3_of_neg {n : ℤ} (hn : n < 0) :
    shadowEx3 n = origSomos4 n * ∑ j ∈ Finset.range (-n).toNat, origTodaV (-1 - (j : ℤ)) := by
  rw [shadowEx3_apply, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hn h).elim)]

private lemma shadowEx3_eq_mul_ratio (n : ℤ) : shadowEx3 n = origSomos4 n * shadowEx3Ratio n := by
  rw [shadowEx3_apply, shadowEx3Ratio]
  split_ifs <;> ring

/-- Value `shadowEx3 (-1) = 0`. -/
theorem shadowEx3_neg_one : shadowEx3 (-1) = 0 := by
  rw [shadowEx3_of_neg (by omega), show (-(-1 : ℤ)).toNat = 1 by omega, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero]
  rw [origToda_init.1, mul_zero]

/-- `shadowEx3` lies in the kernel of `diffOpL 1 1 origSomos4`. -/
theorem diffOpL_shadowEx3 (n : ℤ) : diffOpL (1 : ℚ) 1 origSomos4 shadowEx3 n = 0 := by
  rw [diffOpL_eq_factorized 1 1 origSomos4_ne_zero shadowEx3_eq_mul_ratio n]
  set d₁ := origTodaD (n + 1)
  set d₂ := origTodaD (n + 2)
  set v₁ := origTodaV (n + 1)
  have hd₁ : d₁ ≠ 0 := (origTodaD_pos (n + 1)).ne'
  have hd₂ : d₂ ≠ 0 := (origTodaD_pos (n + 2)).ne'
  have hΔ0 : shadowEx3Ratio (n + 2) - 2 * shadowEx3Ratio (n + 1) + shadowEx3Ratio n =
      -(2 * v₁ + 1 / d₁) := by
    have hs0 := shadowEx3Ratio_step n
    have hs1 := shadowEx3Ratio_step (n + 1)
    rw [show n + 1 + 1 = n + 2 by omega] at hs1
    have hv := neg_origTodaV_add_prev (n + 1)
    simp only [add_sub_cancel_right] at hv
    change -(v₁ + origTodaV n) = 1 / d₁ at hv
    linear_combination hs1 - hs0 - hv
  have hΔ1 : shadowEx3Ratio (n + 3) - 2 * shadowEx3Ratio (n + 2) + shadowEx3Ratio (n + 1) =
      2 * v₁ + 1 / d₂ := by
    have hs1 := shadowEx3Ratio_step (n + 1)
    have hs2 := shadowEx3Ratio_step (n + 2)
    have hv := neg_origTodaV_add_prev (n + 2)
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 + 1 = n + 2 by omega,
      show n + 2 + 1 = n + 3 by omega] at hs1 hs2 hv
    change -(origTodaV (n + 2) + v₁) = 1 / d₂ at hv
    linear_combination hs2 - hs1 + hv
  have hv₁ : v₁ = d₂ * d₁ - 2 := by
    dsimp only [v₁, d₁, d₂]; rw [origTodaV_apply, show n + 1 + 1 = n + 2 by omega]
  have hJ := qrtInvariant_origTodaD (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at hJ
  change qrtInvariant 1 1 d₁ d₂ = 4 at hJ
  rw [qrtInvariant_def] at hJ
  change _ * ((1 / (d₁ * d₂) - d₁ * d₂) * _ + (1 / d₂) * _ + (1 / d₁) * _) = 0
  rw [hΔ0, hΔ1, hv₁]
  have hinner :
      (1 / (d₁ * d₂) - d₁ * d₂) * ((2 * (d₂ * d₁ - 2) + 1 / d₂) + -(2 * (d₂ * d₁ - 2) + 1 / d₁)) +
        1 / d₂ * (2 * (d₂ * d₁ - 2) + 1 / d₂) + 1 / d₁ * -(2 * (d₂ * d₁ - 2) + 1 / d₁) = 0 := by
    field_simp [hd₁, hd₂]
    field_simp [hd₁, hd₂] at hJ
    linear_combination (d₁ - d₂) * hJ
  rw [hinner, mul_zero]

/-- `shadowEx3` satisfies the homogeneous shadow Somos-4 equation for `origSomos4`. -/
theorem isHomogShadow_shadowEx3 : IsHomogShadow (1 : ℚ) 1 origSomos4 shadowEx3 := by
  rw [isHomogShadow_iff]
  intro n
  set x := origSomos4
  set Y := shadowEx3Ratio
  have hx := (isSomos4_def _ _ _).mp isSomos4_origSomos4 n; simp only [one_mul] at hx
  have hs0 := shadowEx3Ratio_step n
  have hs1 := shadowEx3Ratio_step (n + 1); rw [show n + 1 + 1 = n + 2 by omega] at hs1
  have hs2 := shadowEx3Ratio_step (n + 2); rw [show n + 2 + 1 = n + 3 by omega] at hs2
  have hs3 := shadowEx3Ratio_step (n + 3); rw [show n + 3 + 1 = n + 4 by omega] at hs3
  rw [shadowEx3_eq_mul_ratio, shadowEx3_eq_mul_ratio, shadowEx3_eq_mul_ratio,
    shadowEx3_eq_mul_ratio, shadowEx3_eq_mul_ratio]
  change x n * (x (n + 4) * Y (n + 4)) - 1 * x (n + 1) * (x (n + 3) * Y (n + 3)) -
      2 * 1 * x (n + 2) * (x (n + 2) * Y (n + 2)) - 1 * x (n + 3) * (x (n + 1) * Y (n + 1)) +
      x (n + 4) * (x n * Y n) = 0
  have hY2_cancel :
      x n * (x (n + 4) * Y (n + 4)) - 1 * x (n + 1) * (x (n + 3) * Y (n + 3)) -
        2 * 1 * x (n + 2) * (x (n + 2) * Y (n + 2)) - 1 * x (n + 3) * (x (n + 1) * Y (n + 1)) +
        x (n + 4) * (x n * Y n) =
      x (n + 4) * x n * (-(origTodaV (n + 3) + origTodaV (n + 2)) +
          (origTodaV (n + 1) + origTodaV n)) +
        x (n + 3) * x (n + 1) * (origTodaV (n + 2) - origTodaV (n + 1)) := by
    linear_combination 2 * Y (n + 2) * hx + x n * x (n + 4) * (hs3 + hs2 - hs1 - hs0) -
      x (n + 1) * x (n + 3) * (hs2 - hs1)
  rw [hY2_cancel]
  set d₁ := origTodaD (n + 1); set d₂ := origTodaD (n + 2); set d₃ := origTodaD (n + 3)
  have hd₁ : d₁ ≠ 0 := (origTodaD_pos (n + 1)).ne'
  have hd₂ : d₂ ≠ 0 := (origTodaD_pos (n + 2)).ne'
  have hd₃ : d₃ ≠ 0 := (origTodaD_pos (n + 3)).ne'
  have hx2_ne : x (n + 2) ^ 2 ≠ 0 := pow_ne_zero 2 (origSomos4_ne_zero (n + 2))
  have hx31 : x (n + 3) * x (n + 1) = d₂ * x (n + 2) ^ 2 := by
    have hd2_def : d₂ = x (n + 3) * x (n + 1) / x (n + 2) ^ 2 := by
      dsimp only [d₂, x]; rw [origTodaD_apply, ratioSeq_def]
      simp only [show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega]
    rw [hd2_def, div_mul_cancel₀ _ hx2_ne]
  have hx40 : x (n + 4) * x n = (d₂ + 1) * x (n + 2) ^ 2 := by linear_combination hx + hx31
  have hv32 : -(origTodaV (n + 3) + origTodaV (n + 2)) = 1 / d₃ := by
    simpa only [show n + 3 - 1 = n + 2 by omega] using neg_origTodaV_add_prev (n + 3)
  have hv10 : origTodaV (n + 1) + origTodaV n = -(1 / d₁) := by
    have h := neg_origTodaV_add_prev (n + 1); simp only [add_sub_cancel_right] at h
    linear_combination -h
  have hv21_sum : origTodaV (n + 2) + origTodaV (n + 1) = -(1 / d₂) := by
    have h := neg_origTodaV_add_prev (n + 2)
    simp only [show n + 2 - 1 = n + 1 by omega] at h; linear_combination -h
  have hd_diff : d₃ - d₁ = origTodaV (n + 1) ^ 2 - origTodaV (n + 2) ^ 2 := by
    have h1 := ((isDiscreteToda_iff _ _ _ _).mp isDiscreteToda_origToda (n + 1)).2
    have h2 := ((isDiscreteToda_iff _ _ _ _).mp isDiscreteToda_origToda (n + 2)).2
    simp only [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega] at h1 h2
    linear_combination h2 - h1
  have hqrt2 : d₃ * d₁ = (d₂ + 1) / d₂ ^ 2 := by
    have h := (isQRT_def _ _ _).mp isQRT_origTodaD (n + 2)
    simpa only [show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega, one_mul] using h
  have hdiff_v : origTodaV (n + 2) - origTodaV (n + 1) = d₂ * (d₃ - d₁) := by
    have hmul : (origTodaV (n + 1) + origTodaV (n + 2)) * (origTodaV (n + 1) - origTodaV (n + 2)) =
        d₃ - d₁ := by rw [hd_diff]; ring
    rw [show origTodaV (n + 1) + origTodaV (n + 2) = -(1 / d₂) by
      linear_combination hv21_sum] at hmul
    field_simp [hd₂] at hmul ⊢; linear_combination hmul
  rw [hx40, hx31, hv32, hv10, hdiff_v]
  have hcoef : (d₂ + 1) * (1 / d₃ + -(1 / d₁)) + d₂ * (d₂ * (d₃ - d₁)) = 0 := by
    field_simp [hd₁, hd₃]
    have hqrt2' : d₃ * d₁ * d₂ ^ 2 = d₂ + 1 := by rw [hqrt2]; field_simp [hd₂]
    linear_combination (d₃ - d₁) * hqrt2'
  linear_combination x (n + 2) ^ 2 * hcoef

private lemma sum_origTodaV_neg {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, origTodaV (j : ℤ) < 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · omega
    · rw [Finset.sum_range_one, Nat.cast_zero, origToda_init.2.1]; norm_num
    · have hp := neg_origTodaV_add_prev_pos 1
      simp only [sub_self] at hp
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one]
      linarith
    · have hk : ∑ j ∈ Finset.range (k + 1), origTodaV (j : ℤ) < 0 :=
        ih (k + 1) (by omega) (by omega)
      have hpair : origTodaV ((k + 1 : ℕ) : ℤ) + origTodaV ((k + 2 : ℕ) : ℤ) < 0 := by
        have hp := neg_origTodaV_add_prev_pos ((k + 2 : ℕ) : ℤ)
        rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega] at hp
        linarith
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- `shadowEx3 n` is strictly positive for `n ≥ 1`. -/
theorem shadowEx3_pos {n : ℤ} (hn : 1 ≤ n) : 0 < shadowEx3 n := by
  rw [shadowEx3_of_nonneg (by omega)]
  have hsum := sum_origTodaV_neg (m := n.toNat) (by omega)
  nlinarith [origSomos4_pos n]

/-- Exact values of `shadowEx3` (`y_n^{(iii)}`) for `n = -1..12`. -/
theorem shadowEx3_table :
    shadowEx3 (-1) = 0 ∧ shadowEx3 0 = 0 ∧ shadowEx3 1 = 1 ∧ shadowEx3 2 = 1 ∧
      shadowEx3 3 = 3 ∧ shadowEx3 4 = 7 ∧ shadowEx3 5 = 15 ∧ shadowEx3 6 = 70 ∧
      shadowEx3 7 = 202 ∧ shadowEx3 8 = 1107 ∧ shadowEx3 9 = 6906 ∧
      shadowEx3 10 = 36386 ∧ shadowEx3 11 = 420371 ∧ shadowEx3 12 = 3594979 := by
  obtain ⟨xm1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := origSomos4_table
  have hm1 := shadowEx3_neg_one
  have h0 : shadowEx3 0 = 0 := by rw [shadowEx3_of_nonneg le_rfl]; simp
  have h1 : shadowEx3 1 = 1 := by
    rw [shadowEx3_of_nonneg (by omega), show (1 : ℤ).toNat = 1 by omega, Finset.sum_range_one,
      Nat.cast_zero, x1, origToda_init.2.1]; norm_num
  have h2 : shadowEx3 2 = 1 := by
    have hv1 : origTodaV 1 = 0 := by
      have hp := neg_origTodaV_add_prev 1
      rw [sub_self, origToda_init.2.1, origToda_init.2.2.2] at hp; linarith
    rw [shadowEx3_of_nonneg (by omega), show (2 : ℤ).toNat = 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, x2, origToda_init.2.1, hv1]; norm_num
  have hy : IsOddSomos4 (1 : ℚ) 0 1 0 origSomos4 shadowEx3 := by
    rw [isOddSomos4_def]; intro n
    have h := (isHomogShadow_iff _ _ _ _).mp isHomogShadow_shadowEx3 n
    simpa only [zero_mul, add_zero] using h
  have step := oddSomos4_step_eval hy
  have h3 := step (-1) 1 1 1 1 2 0 0 1 1 3 xm1 x0 x1 x2 x3 hm1 h0 h1 h2 (by norm_num)
  have h4 := step 0 1 1 1 2 3 0 1 1 3 7 x0 x1 x2 x3 x4 h0 h1 h2 h3 (by norm_num)
  have h5 := step 1 1 1 2 3 7 1 1 3 7 15 x1 x2 x3 x4 x5 h1 h2 h3 h4 (by norm_num)
  have h6 := step 2 1 2 3 7 23 1 3 7 15 70 x2 x3 x4 x5 x6 h2 h3 h4 h5 (by norm_num)
  have h7 := step 3 2 3 7 23 59 3 7 15 70 202 x3 x4 x5 x6 x7 h3 h4 h5 h6 (by norm_num)
  have h8 := step 4 3 7 23 59 314 7 15 70 202 1107 x4 x5 x6 x7 x8 h4 h5 h6 h7 (by norm_num)
  have h9 := step 5 7 23 59 314 1529 15 70 202 1107 6906 x5 x6 x7 x8 x9 h5 h6 h7 h8 (by norm_num)
  have h10 := step 6 23 59 314 1529 8209 70 202 1107 6906 36386
    x6 x7 x8 x9 x10 h6 h7 h8 h9 (by norm_num)
  have h11 := step 7 59 314 1529 8209 83313 202 1107 6906 36386 420371
    x7 x8 x9 x10 x11 h7 h8 h9 h10 (by norm_num)
  have h12 := step 8 314 1529 8209 83313 620297 1107 6906 36386 420371 3594979
    x8 x9 x10 x11 x12 h8 h9 h10 h11 (by norm_num)
  exact ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end ShadowThree

section ShadowFour

/-- Fourth independent shadow sequence `y_n^{(iv)}` for `origSomos4` with `y_{-1..2} = 0, 0, 0, 1`
(Example `\label{orig}` and Table `\label{factortable}`). -/
def shadowEx4 (n : ℤ) : ℚ := oddSomos4Rec 0 0 0 0 0 1 n

/-- Initial value `shadowEx4 (-1) = 0`. -/
theorem shadowEx4_neg_one : shadowEx4 (-1) = 0 := (oddSomos4Rec_init 0 0 0 0 0 1).1

/-- Initial value `shadowEx4 0 = 0`. -/
@[simp, grind =] theorem shadowEx4_zero : shadowEx4 0 = 0 := (oddSomos4Rec_init 0 0 0 0 0 1).2.1

/-- Initial value `shadowEx4 1 = 0`. -/
@[simp, grind =] theorem shadowEx4_one : shadowEx4 1 = 0 := (oddSomos4Rec_init 0 0 0 0 0 1).2.2.1

/-- Initial value `shadowEx4 2 = 1`. -/
@[simp, grind =] theorem shadowEx4_two : shadowEx4 2 = 1 := (oddSomos4Rec_init 0 0 0 0 0 1).2.2.2

private lemma isOddSomos4_shadowEx4 : IsOddSomos4 (1 : ℚ) 0 1 0 origSomos4 shadowEx4 :=
  isOddSomos4_oddSomos4Rec 0 0 0 0 0 1

/-- `shadowEx4` satisfies the homogeneous shadow Somos-4 equation for `origSomos4`. -/
theorem isHomogShadow_shadowEx4 : IsHomogShadow (1 : ℚ) 1 origSomos4 shadowEx4 := by
  rw [isHomogShadow_iff]
  intro n
  have h := (isOddSomos4_def _ _ _ _ _ _).mp isOddSomos4_shadowEx4 n
  simpa only [zero_mul, add_zero] using h

/-- Forward step formula for `shadowEx4`. -/
theorem shadowEx4_add_four (n : ℤ) :
    shadowEx4 (n + 4) =
      (origSomos4 (n + 1) * shadowEx4 (n + 3) + 2 * origSomos4 (n + 2) * shadowEx4 (n + 2) +
        origSomos4 (n + 3) * shadowEx4 (n + 1) - origSomos4 (n + 4) * shadowEx4 n) /
          origSomos4 n := by
  dsimp only [shadowEx4]
  simpa using oddSomos4Rec_add_four 0 0 0 0 0 1 n

private lemma j1Invariant_shadowEx4_zero :
    j1Invariant (1 : ℚ) 0 1 0 origSomos4 shadowEx4 0 = -1 := by
  have hm1 : j1Invariant (1 : ℚ) 0 1 0 origSomos4 shadowEx4 (-1) = -1 := by
    rw [j1Invariant_def, diffOpL_def, linCoeffC0_def, linCoeffC1_def, linCoeffC2_def,
      linCoeffC3_def, linInhomD_def]
    simp only [show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) + 2 = 1 by omega,
      show (-1 : ℤ) + 3 = 2 by omega, origSomos4_neg_one, origSomos4_zero, origSomos4_one,
      origSomos4_two, shadowEx4_neg_one, shadowEx4_zero, shadowEx4_one, shadowEx4_two]
    norm_num
  have hs := j1Invariant_succ isSomos4_origSomos4 isOddSomos4_shadowEx4 origSomos4_ne_zero (-1)
  simp only [show (-1 : ℤ) + 1 = 0 by omega] at hs
  exact hs.trans hm1

/-- `shadowEx4` solves the third-order linear difference equation `IsLin3 1 0 1 0 (-1)` for
`origSomos4`. -/
theorem isLin3_shadowEx4 : IsLin3 (1 : ℚ) 0 1 0 (-1) origSomos4 shadowEx4 := by
  simpa only [j1Invariant_shadowEx4_zero] using
    isOddSomos4_shadowEx4.to_isLin3 isSomos4_origSomos4 origSomos4_ne_zero

/-- The second invariant `j1Invariant 1 0 1 0 origSomos4 shadowEx4 n` equals `-1` for all
`n : ℤ`. -/
theorem j1Invariant_shadowEx4 (n : ℤ) :
    j1Invariant (1 : ℚ) 0 1 0 origSomos4 shadowEx4 n = -1 :=
  (diffOpL_eq_diffOpF_iff_j1Invariant 1 0 1 0 (-1) n (origSomos4_ne_zero _)
    (origSomos4_ne_zero _) (origSomos4_ne_zero _) (origSomos4_ne_zero _)).mp
    ((isLin3_iff _ _ _ _ _ _ _).mp isLin3_shadowEx4 n)

/-- Every term of `shadowEx4` is an integer. -/
theorem shadowEx4_int (n : ℤ) : ∃ m : ℤ, shadowEx4 n = (m : ℚ) :=
  oddSomos4_int_of_isOddSomos4 0 0 0 0 0 1 isOddSomos4_shadowEx4
    shadowEx4_neg_one shadowEx4_zero shadowEx4_one shadowEx4_two n

/-- Exact values of `shadowEx4` (`y_n^{(iv)}`) for `n = -1..12`. -/
theorem shadowEx4_table :
    shadowEx4 (-1) = 0 ∧ shadowEx4 0 = 0 ∧ shadowEx4 1 = 0 ∧ shadowEx4 2 = 1 ∧
      shadowEx4 3 = 1 ∧ shadowEx4 4 = 3 ∧ shadowEx4 5 = 10 ∧ shadowEx4 6 = 22 ∧
      shadowEx4 7 = 108 ∧ shadowEx4 8 = 472 ∧ shadowEx4 9 = 2174 ∧
      shadowEx4 10 = 17792 ∧ shadowEx4 11 = 120536 ∧ shadowEx4 12 = 1161627 := by
  obtain ⟨xm1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := origSomos4_table
  have hm1 := shadowEx4_neg_one; have h0 := shadowEx4_zero
  have h1 := shadowEx4_one; have h2 := shadowEx4_two
  have step := oddSomos4_step_eval isOddSomos4_shadowEx4
  have h3 := step (-1) 1 1 1 1 2 0 0 0 1 1 xm1 x0 x1 x2 x3 hm1 h0 h1 h2 (by norm_num)
  have h4 := step 0 1 1 1 2 3 0 0 1 1 3 x0 x1 x2 x3 x4 h0 h1 h2 h3 (by norm_num)
  have h5 := step 1 1 1 2 3 7 0 1 1 3 10 x1 x2 x3 x4 x5 h1 h2 h3 h4 (by norm_num)
  have h6 := step 2 1 2 3 7 23 1 1 3 10 22 x2 x3 x4 x5 x6 h2 h3 h4 h5 (by norm_num)
  have h7 := step 3 2 3 7 23 59 1 3 10 22 108 x3 x4 x5 x6 x7 h3 h4 h5 h6 (by norm_num)
  have h8 := step 4 3 7 23 59 314 3 10 22 108 472 x4 x5 x6 x7 x8 h4 h5 h6 h7 (by norm_num)
  have h9 := step 5 7 23 59 314 1529 10 22 108 472 2174 x5 x6 x7 x8 x9 h5 h6 h7 h8 (by norm_num)
  have h10 := step 6 23 59 314 1529 8209 22 108 472 2174 17792
    x6 x7 x8 x9 x10 h6 h7 h8 h9 (by norm_num)
  have h11 := step 7 59 314 1529 8209 83313 108 472 2174 17792 120536
    x7 x8 x9 x10 x11 h7 h8 h9 h10 (by norm_num)
  have h12 := step 8 314 1529 8209 83313 620297 472 2174 17792 120536 1161627
    x8 x9 x10 x11 x12 h8 h9 h10 h11 (by norm_num)
  exact ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Linear independence over `ℚ` of the four shadow sequences
`origSomos4`, `shadowEx2`, `shadowEx3`, `shadowEx4` (Example `\label{orig}`). -/
theorem shadowBasis_linearIndependent :
    LinearIndependent ℚ ![origSomos4, shadowEx2, shadowEx3, shadowEx4] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at (n : ℤ) :
      c 0 * origSomos4 n + c 1 * shadowEx2 n + c 2 * shadowEx3 n + c 3 * shadowEx4 n = 0 := by
    have hn := congrFun hc n
    simpa [Fin.sum_univ_four] using hn
  have h0 := eval_at 0; have hm1 := eval_at (-1)
  have h1 := eval_at 1; have h2 := eval_at 2
  rw [origSomos4_zero, shadowEx2_table.2.1, shadowEx3_table.2.1, shadowEx4_zero] at h0
  rw [origSomos4_neg_one, shadowEx2_table.1, shadowEx3_neg_one, shadowEx4_neg_one] at hm1
  rw [origSomos4_one, shadowEx2_table.2.2.1, shadowEx3_table.2.2.1, shadowEx4_one] at h1
  rw [origSomos4_two, shadowEx2_table.2.2.2.1, shadowEx3_table.2.2.2.1, shadowEx4_two] at h2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

end ShadowFour

/-! ### Section 4: Three Dual-Number Hankel Determinant Examples -/

section HankelHelpers

private lemma dual_two : (2 : DualNumber ℚ) = TrivSqZeroExt.inl 2 := by
  ext <;> simp [← one_add_one_eq_two]

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
        A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
        A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
        A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
        A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
        A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
        A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs0 : (0 : Fin 3).succ = 1 := rfl; have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl; have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl; have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl; have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl; have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl; have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl; have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl; have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two, hv3,
    hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

private lemma hankelDet_small_dual {s : ℕ → DualNumber ℚ} {s₀ s₁ s₂ s₃ s₄ s₅ s₆ d₂ d₃ d₄ :
    DualNumber ℚ} (hs0 : s 0 = s₀) (hs1 : s 1 = s₁) (hs2 : s 2 = s₂) (hs3 : s 3 = s₃)
    (hs4 : s 4 = s₄) (hs5 : s 5 = s₅) (hs6 : s 6 = s₆)
    (h2 : s₀ * s₂ - s₁ * s₁ = d₂)
    (h3 : s₀ * s₂ * s₄ - s₀ * s₃ * s₃ - s₁ * s₁ * s₄ +
      TrivSqZeroExt.inl 2 * s₁ * s₂ * s₃ - s₂ * s₂ * s₂ = d₃)
    (h4 : s₀ * (s₂ * s₄ * s₆ - s₂ * s₅ ^ 2 - s₃ ^ 2 * s₆ +
        TrivSqZeroExt.inl 2 * s₃ * s₄ * s₅ - s₄ ^ 3) -
      s₁ * (s₁ * s₄ * s₆ - s₁ * s₅ ^ 2 - s₂ * s₃ * s₆ + s₃ ^ 2 * s₅ +
        s₂ * s₄ * s₅ - s₃ * s₄ ^ 2) +
      s₂ * (s₁ * s₃ * s₆ - s₁ * s₄ * s₅ - s₂ ^ 2 * s₆ + s₂ * s₃ * s₅ +
        s₂ * s₄ ^ 2 - s₄ * s₃ ^ 2) -
      s₃ * (s₁ * s₃ * s₅ - s₁ * s₄ ^ 2 - s₂ ^ 2 * s₅ +
        TrivSqZeroExt.inl 2 * s₂ * s₃ * s₄ - s₃ ^ 3) = d₄) :
    (PaperLib.Matrix.hankel 0 0 s).det = TrivSqZeroExt.inl 1 ∧
      (PaperLib.Matrix.hankel 1 1 s).det = s₀ ∧ (PaperLib.Matrix.hankel 2 2 s).det = d₂ ∧
      (PaperLib.Matrix.hankel 3 3 s).det = d₃ ∧ (PaperLib.Matrix.hankel 4 4 s).det = d₄ := by
  refine ⟨by simp, by rw [Matrix.det_fin_one, PaperLib.Matrix.hankel_apply]; exact hs0,
    ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [PaperLib.Matrix.hankel_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add,
      Nat.reduceAdd, hs0, hs1, hs2, h2]
  · rw [Matrix.det_fin_three]
    simp only [PaperLib.Matrix.hankel_apply, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
      zero_add, Nat.reduceAdd, hs0, hs1, hs2, hs3, hs4]
    rw [← dual_two] at h3; linear_combination h3
  · have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [det_fin_four]
    simp only [PaperLib.Matrix.hankel_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      add_zero, zero_add, Nat.reduceAdd, hs0, hs1, hs2, hs3, hs4, hs5, hs6]
    rw [← dual_two] at h4; linear_combination h4

private lemma momentSeq_succ_succ_range {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R)
    (j : ℕ) :
    momentSeq αHat βHat γHat s₀ s₁ (j + 2) =
      αHat * momentSeq αHat βHat γHat s₀ s₁ j +
        βHat * ∑ i ∈ Finset.range (j + 1),
          momentSeq αHat βHat γHat s₀ s₁ i * momentSeq αHat βHat γHat s₀ s₁ (j - i) +
        γHat * ∑ i ∈ Finset.range j,
          momentSeq αHat βHat γHat s₀ s₁ i * momentSeq αHat βHat γHat s₀ s₁ (j - 1 - i) := by
  rw [momentSeq_succ_succ]
  congr 2
  · congr 1
    exact Fin.sum_univ_eq_sum_range (fun i ↦
      momentSeq αHat βHat γHat s₀ s₁ i * momentSeq αHat βHat γHat s₀ s₁ (j - i)) (j + 1)
  · exact Fin.sum_univ_eq_sum_range (fun i ↦
      momentSeq αHat βHat γHat s₀ s₁ i * momentSeq αHat βHat γHat s₀ s₁ (j - 1 - i)) j

private lemma momentSeq_ten_dual (aH bH cH s₀ s₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : DualNumber ℚ)
    (h2 : aH * s₀ + bH * s₀ ^ 2 = t₂)
    (h3 : aH * s₁ + bH * (TrivSqZeroExt.inl 2 * s₀ * s₁) + cH * s₀ ^ 2 = t₃)
    (h4 : aH * t₂ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₂ + s₁ ^ 2) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * s₁) = t₄)
    (h5 : aH * t₃ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₃ + TrivSqZeroExt.inl 2 * s₁ * t₂) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * t₂ + s₁ ^ 2) = t₅)
    (h6 : aH * t₄ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₄ + TrivSqZeroExt.inl 2 * s₁ * t₃ +
        t₂ ^ 2) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * t₃ + TrivSqZeroExt.inl 2 * s₁ * t₂) = t₆)
    (h7 : aH * t₅ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₅ + TrivSqZeroExt.inl 2 * s₁ * t₄ +
        TrivSqZeroExt.inl 2 * t₂ * t₃) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * t₄ + TrivSqZeroExt.inl 2 * s₁ * t₃ + t₂ ^ 2) = t₇)
    (h8 : aH * t₆ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₆ + TrivSqZeroExt.inl 2 * s₁ * t₅ +
        TrivSqZeroExt.inl 2 * t₂ * t₄ + t₃ ^ 2) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * t₅ + TrivSqZeroExt.inl 2 * s₁ * t₄ +
        TrivSqZeroExt.inl 2 * t₂ * t₃) = t₈)
    (h9 : aH * t₇ + bH * (TrivSqZeroExt.inl 2 * s₀ * t₇ + TrivSqZeroExt.inl 2 * s₁ * t₆ +
        TrivSqZeroExt.inl 2 * t₂ * t₅ + TrivSqZeroExt.inl 2 * t₃ * t₄) +
      cH * (TrivSqZeroExt.inl 2 * s₀ * t₆ + TrivSqZeroExt.inl 2 * s₁ * t₅ +
        TrivSqZeroExt.inl 2 * t₂ * t₄ + t₃ ^ 2) = t₉) :
    let s := momentSeq aH bH cH s₀ s₁
    s 0 = s₀ ∧ s 1 = s₁ ∧ s 2 = t₂ ∧ s 3 = t₃ ∧ s 4 = t₄ ∧ s 5 = t₅ ∧ s 6 = t₆ ∧
      s 7 = t₇ ∧ s 8 = t₈ ∧ s 9 = t₉ := by
  dsimp only
  have step (j : ℕ) := momentSeq_succ_succ_range aH bH cH s₀ s₁ j
  have hs2 : momentSeq aH bH cH s₀ s₁ 2 = t₂ := by
    have h := step 0; simp only [zero_add, momentSeq_zero, Finset.range_one, zero_tsub,
      Finset.sum_singleton, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h
    rw [← h2, h]; ring
  have hs3 : momentSeq aH bH cH s₀ s₁ 3 = t₃ := by
    have h := step 1; simp only [Nat.reduceAdd, momentSeq_one, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, momentSeq_zero, tsub_zero, tsub_self, zero_tsub] at h
    rw [← h3, h, ← dual_two]; ring
  have hs4 : momentSeq aH bH cH s₀ s₁ 4 = t₄ := by
    have h := step 2; simp only [Nat.reduceAdd, hs2, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one,
      tsub_self] at h; rw [← h4, h, ← dual_two]; ring
  have hs5 : momentSeq aH bH cH s₀ s₁ 5 = t₅ := by
    have h := step 3; simp only [Nat.reduceAdd, hs3, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one, hs2,
      Nat.reduceSub, tsub_self] at h; rw [← h5, h, ← dual_two]; ring
  have hs6 : momentSeq aH bH cH s₀ s₁ 6 = t₆ := by
    have h := step 4; simp only [Nat.reduceAdd, hs4, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one, hs3,
      hs2, Nat.reduceSub, tsub_self] at h; rw [← h6, h, ← dual_two]; ring
  have hs7 : momentSeq aH bH cH s₀ s₁ 7 = t₇ := by
    have h := step 5; simp only [Nat.reduceAdd, hs5, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one, hs4,
      hs2, Nat.reduceSub, hs3, tsub_self] at h; rw [← h7, h, ← dual_two]; ring
  have hs8 : momentSeq aH bH cH s₀ s₁ 8 = t₈ := by
    have h := step 6; simp only [Nat.reduceAdd, hs6, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one, hs5,
      hs2, Nat.reduceSub, hs4, hs3, tsub_self] at h; rw [← h8, h, ← dual_two]; ring
  have hs9 : momentSeq aH bH cH s₀ s₁ 9 = t₉ := by
    have h := step 7; simp only [Nat.reduceAdd, hs7, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, momentSeq_zero, tsub_zero, momentSeq_one, Nat.add_one_sub_one, hs6,
      hs2, Nat.reduceSub, hs5, hs3, hs4, tsub_self] at h; rw [← h9, h, ← dual_two]; ring
  exact ⟨momentSeq_zero _ _ _ _ _, momentSeq_one _ _ _ _ _,
    hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩

private lemma hankelDet_dual_agree {αHat βHat γHat s₀ s₁ : DualNumber ℚ} {α₁ β₁ : ℚ}
    {y : ℤ → ℚ}
    (hα : hankelAlpha βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr α₁)
    (hβ : hankelBeta αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr β₁)
    (hy : IsOddSomos4 1 α₁ 1 β₁ origSomos4 y)
    (h0 : (PaperLib.Matrix.hankel 0 0 (momentSeq αHat βHat γHat s₀ s₁)).det =
      TrivSqZeroExt.inl (origSomos4 1) + TrivSqZeroExt.inr (y 1))
    (h1 : (PaperLib.Matrix.hankel 1 1 (momentSeq αHat βHat γHat s₀ s₁)).det =
      TrivSqZeroExt.inl (origSomos4 2) + TrivSqZeroExt.inr (y 2))
    (h2 : (PaperLib.Matrix.hankel 2 2 (momentSeq αHat βHat γHat s₀ s₁)).det =
      TrivSqZeroExt.inl (origSomos4 3) + TrivSqZeroExt.inr (y 3))
    (h3 : (PaperLib.Matrix.hankel 3 3 (momentSeq αHat βHat γHat s₀ s₁)).det =
      TrivSqZeroExt.inl (origSomos4 4) + TrivSqZeroExt.inr (y 4))
    (m : ℕ) :
    (PaperLib.Matrix.hankel m m (momentSeq αHat βHat γHat s₀ s₁)).det =
      TrivSqZeroExt.inl (origSomos4 (m + 1)) + TrivSqZeroExt.inr (y (m + 1)) := by
  let Δ : ℕ → DualNumber ℚ := fun k ↦
    (PaperLib.Matrix.hankel k k (momentSeq αHat βHat γHat s₀ s₁)).det
  let E : ℤ → DualNumber ℚ := fun n ↦ TrivSqZeroExt.inl (origSomos4 n) + TrivSqZeroExt.inr (y n)
  have hE : IsSomos4 (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr α₁ : DualNumber ℚ)
      (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr β₁) E := by
    rw [isSomos4_dualNumber_iff]
    simpa only [E, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] using
      ⟨isSomos4_origSomos4, hy⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · have ih0 : Δ k = E (k + 1) := ih k (by omega)
      have ih1 : Δ (k + 1) = E (k + 2) := ih (k + 1) (by omega)
      have ih2 : Δ (k + 2) = E (k + 3) := ih (k + 2) (by omega)
      have ih3 : Δ (k + 3) = E (k + 4) := ih (k + 3) (by omega)
      have hΔrec := hankelDet_somos4_nat αHat βHat γHat s₀ s₁ k
      dsimp only at hΔrec; rw [hα, hβ] at hΔrec
      have hErec := (isSomos4_def _ _ _).mp hE ((k : ℤ) + 1)
      simp only [show (k : ℤ) + 1 + 4 = (((k + 4 : ℕ) : ℤ) + 1) by omega,
        show (k : ℤ) + 1 + 3 = (k : ℤ) + 4 by omega,
        show (k : ℤ) + 1 + 2 = (k : ℤ) + 3 by omega,
        show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by omega] at hErec
      change Δ (k + 4) * Δ k =
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr α₁ : DualNumber ℚ) * Δ (k + 3) * Δ (k + 1) +
          (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr β₁) * Δ (k + 2) ^ 2 at hΔrec
      rw [ih0, ih1, ih2, ih3, ← hErec] at hΔrec
      have hunit : IsUnit (E ((k : ℤ) + 1)) :=
        (isUnit_dualNumber_iff (E ((k : ℤ) + 1))).mpr (by simpa [E] using origSomos4_ne_zero _)
      exact hunit.mul_right_cancel hΔrec

end HankelHelpers

section HankelExample1

/-- Moment sequence `(s_j)` for (`eq (spars)`), with
`(α̂, β̂, γ̂, s₀, s₁) = (1 - 4ε, 1, 1 - (3/2)ε, 1 + ε, (1/2)ε)`. -/
def hankelEx1Moments : ℕ → DualNumber ℚ :=
  momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-4)) (TrivSqZeroExt.inl 1)
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-3 / 2))
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr (1 / 2))

/-- Function-level unfolding of `hankelEx1Moments`. -/
theorem hankelEx1Moments_def :
    hankelEx1Moments =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-4)) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-3 / 2))
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr (1 / 2)) := (rfl)

/-- Pointwise evaluation of `hankelEx1Moments`. -/
@[simp, grind =] theorem hankelEx1Moments_apply (j : ℕ) :
    hankelEx1Moments j =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-4)) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-3 / 2))
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr (1 / 2)) j := (rfl)

/-- Hankel determinants `Δ_m` for (`eq (spars)`). -/
def hankelEx1Det (m : ℕ) : DualNumber ℚ :=
  (PaperLib.Matrix.hankel m m hankelEx1Moments).det

/-- Function-level unfolding of `hankelEx1Det`. -/
theorem hankelEx1Det_def :
    hankelEx1Det = fun m ↦ (PaperLib.Matrix.hankel m m hankelEx1Moments).det := (rfl)

/-- Pointwise evaluation of `hankelEx1Det`. -/
@[simp, grind =] theorem hankelEx1Det_apply (m : ℕ) :
    hankelEx1Det m = (PaperLib.Matrix.hankel m m hankelEx1Moments).det := (rfl)

/-- Hankel parameters `(U, F, α, β, J)` and `DualNumber.eps` correspondence (`eq (spars)`). -/
theorem hankelEx1_params :
    let αHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-4)
    let βHat : DualNumber ℚ := TrivSqZeroExt.inl 1
    let γHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-3 / 2)
    let s₀ : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1
    let s₁ : DualNumber ℚ := TrivSqZeroExt.inr (1 / 2)
    hankelU βHat γHat s₀ s₁ = TrivSqZeroExt.inl (-1) ∧
      hankelF αHat βHat s₀ = TrivSqZeroExt.inl (-3) + TrivSqZeroExt.inr 2 ∧
      hankelAlpha βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 ∧
      hankelBeta αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 ∧
      hankelJ αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 4 + TrivSqZeroExt.inr (-1) ∧
      (αHat = 1 - (4 : ℚ) • DualNumber.eps ∧ βHat = 1 ∧
        γHat = 1 - (3 / 2 : ℚ) • DualNumber.eps ∧ s₀ = 1 + DualNumber.eps ∧
        s₁ = (1 / 2 : ℚ) • DualNumber.eps) := by
  simp only [hankelU_def, hankelF_def, hankelAlpha_def, hankelBeta_def, hankelJ_def, dual_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp) <;> norm_num

/-- First ten dual-number moments `s₀ .. s₉` for (`eq (spars)`). -/
theorem hankelEx1_moments :
    hankelEx1Moments 0 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 ∧
      hankelEx1Moments 1 = TrivSqZeroExt.inr (1 / 2) ∧
      hankelEx1Moments 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr (-1) ∧
      hankelEx1Moments 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 2 ∧
      hankelEx1Moments 4 = TrivSqZeroExt.inl 6 + TrivSqZeroExt.inr (-6) ∧
      hankelEx1Moments 5 = TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr 2 ∧
      hankelEx1Moments 6 = TrivSqZeroExt.inl 24 + TrivSqZeroExt.inr (-28) ∧
      hankelEx1Moments 7 = TrivSqZeroExt.inl 41 + TrivSqZeroExt.inr (-23) ∧
      hankelEx1Moments 8 = TrivSqZeroExt.inl 115 + TrivSqZeroExt.inr (-154) ∧
      hankelEx1Moments 9 = TrivSqZeroExt.inl 236 + TrivSqZeroExt.inr (-527 / 2) := by
  rw [hankelEx1Moments_def]
  refine momentSeq_ten_dual _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- Initial Hankel determinants `Δ₀ .. Δ₄` for (`eq (spars)`). -/
theorem hankelEx1_det_small :
    hankelEx1Det 0 = TrivSqZeroExt.inl 1 ∧
      hankelEx1Det 1 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 ∧
      hankelEx1Det 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 ∧
      hankelEx1Det 3 = TrivSqZeroExt.inl 3 + TrivSqZeroExt.inr 3 ∧
      hankelEx1Det 4 = TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr 10 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, _, _, _⟩ := hankelEx1_moments
  simp only [hankelEx1Det_apply]
  refine hankelDet_small_dual hs0 hs1 hs2 hs3 hs4 hs5 hs6 ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- All-`m : ℕ` agreement `Δ_m = origSomos4 (m + 1) + shadowEx4 (m + 1) ε` (`eq (spars)`). -/
theorem hankelEx1_det_eq (m : ℕ) :
    hankelEx1Det m =
      TrivSqZeroExt.inl (origSomos4 (m + 1)) + TrivSqZeroExt.inr (shadowEx4 (m + 1)) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := hankelEx1_det_small
  obtain ⟨_, _, x1, x2, x3, x4, _⟩ := origSomos4_table
  obtain ⟨_, _, y1, y2, y3, y4, _⟩ := shadowEx4_table
  rw [hankelEx1Det_apply, hankelEx1Moments_def] at h0 h1 h2 h3 ⊢
  exact hankelDet_dual_agree (by simpa using hankelEx1_params.2.2.1)
    (by simpa using hankelEx1_params.2.2.2.1) isOddSomos4_shadowEx4
    (h0.trans (by rw [x1, y1]; simp)) (h1.trans (by rw [x2, y2]))
    (h2.trans (by rw [x3, y3])) (h3.trans (by rw [x4, y4])) m

end HankelExample1

section HankelExample2

/-- Odd part `s4beOdd` for `eq (s4be)` with `X_{-1} = X_0 = X_1 = X_2 = 1`. -/
def s4beOdd (n : ℤ) : ℚ := oddSomos4Rec 0 1 0 0 0 0 n

/-- Initial value `s4beOdd (-1) = 0`. -/
theorem s4beOdd_neg_one : s4beOdd (-1) = 0 := (oddSomos4Rec_init 0 1 0 0 0 0).1

/-- Initial value `s4beOdd 0 = 0`. -/
@[simp, grind =] theorem s4beOdd_zero : s4beOdd 0 = 0 := (oddSomos4Rec_init 0 1 0 0 0 0).2.1

/-- Initial value `s4beOdd 1 = 0`. -/
@[simp, grind =] theorem s4beOdd_one : s4beOdd 1 = 0 := (oddSomos4Rec_init 0 1 0 0 0 0).2.2.1

/-- Initial value `s4beOdd 2 = 0`. -/
@[simp, grind =] theorem s4beOdd_two : s4beOdd 2 = 0 := (oddSomos4Rec_init 0 1 0 0 0 0).2.2.2

/-- `s4beOdd` solves `IsOddSomos4 1 0 1 1 origSomos4 s4beOdd`. -/
theorem isOddSomos4_s4beOdd : IsOddSomos4 (1 : ℚ) 0 1 1 origSomos4 s4beOdd :=
  isOddSomos4_oddSomos4Rec 0 1 0 0 0 0

/-- Forward step formula for `s4beOdd`. -/
theorem s4beOdd_add_four (n : ℤ) :
    s4beOdd (n + 4) =
      (origSomos4 (n + 2) ^ 2 + origSomos4 (n + 1) * s4beOdd (n + 3) +
        2 * origSomos4 (n + 2) * s4beOdd (n + 2) + origSomos4 (n + 3) * s4beOdd (n + 1) -
        origSomos4 (n + 4) * s4beOdd n) / origSomos4 n := by
  dsimp only [s4beOdd]
  simpa using oddSomos4Rec_add_four 0 1 0 0 0 0 n

/-- Every term of `s4beOdd` is an integer, via `dualSomos4_s4be_int`. -/
theorem s4beOdd_int (n : ℤ) : ∃ m : ℤ, s4beOdd n = (m : ℚ) := by
  obtain ⟨hX, h0, h1, h2, h3⟩ :=
    dualSomos4_orig_init_zero isOddSomos4_s4beOdd s4beOdd_neg_one s4beOdd_zero s4beOdd_one
      s4beOdd_two
  rw [show (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (0 : ℚ) : DualNumber ℚ) = 1 by ext <;> simp,
    show (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) = 1 + DualNumber.eps by
      ext <;> simp] at hX
  have hres := (dualSomos4_s4be_int (A := ℚ) 0 0 0 0 hX h0 h1 h2 h3 (n + 1)).2
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
    add_sub_cancel_right] using hres

/-- Exact odd parts for `n = 2..10` (`s4beOdd 3 .. s4beOdd 11`) (`eq (s4be)`). -/
theorem s4beOdd_table :
    s4beOdd 3 = 1 ∧ s4beOdd 4 = 2 ∧ s4beOdd 5 = 10 ∧ s4beOdd 6 = 48 ∧ s4beOdd 7 = 160 ∧
      s4beOdd 8 = 1273 ∧ s4beOdd 9 = 7346 ∧ s4beOdd 10 = 51394 ∧ s4beOdd 11 = 645078 := by
  obtain ⟨xm1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, _⟩ := origSomos4_table
  have hm1 := s4beOdd_neg_one; have h0 := s4beOdd_zero
  have h1 := s4beOdd_one; have h2 := s4beOdd_two
  have step := oddSomos4_step_eval isOddSomos4_s4beOdd
  have h3 := step (-1) 1 1 1 1 2 0 0 0 0 1 xm1 x0 x1 x2 x3 hm1 h0 h1 h2 (by norm_num)
  have h4 := step 0 1 1 1 2 3 0 0 0 1 2 x0 x1 x2 x3 x4 h0 h1 h2 h3 (by norm_num)
  have h5 := step 1 1 1 2 3 7 0 0 1 2 10 x1 x2 x3 x4 x5 h1 h2 h3 h4 (by norm_num)
  have h6 := step 2 1 2 3 7 23 0 1 2 10 48 x2 x3 x4 x5 x6 h2 h3 h4 h5 (by norm_num)
  have h7 := step 3 2 3 7 23 59 1 2 10 48 160 x3 x4 x5 x6 x7 h3 h4 h5 h6 (by norm_num)
  have h8 := step 4 3 7 23 59 314 2 10 48 160 1273 x4 x5 x6 x7 x8 h4 h5 h6 h7 (by norm_num)
  have h9 := step 5 7 23 59 314 1529 10 48 160 1273 7346 x5 x6 x7 x8 x9 h5 h6 h7 h8 (by norm_num)
  have h10 := step 6 23 59 314 1529 8209 48 160 1273 7346 51394
    x6 x7 x8 x9 x10 h6 h7 h8 h9 (by norm_num)
  have h11 := step 7 59 314 1529 8209 83313 160 1273 7346 51394 645078
    x7 x8 x9 x10 x11 h7 h8 h9 h10 (by norm_num)
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Moment sequence `(s_j)` for (`eq (s4be)`), with
`(α̂, β̂, γ̂, s₀, s₁) = (1 + ε, 1, 1 + (1/2)ε, 1, -(1/2)ε)`. -/
def hankelEx2Moments : ℕ → DualNumber ℚ :=
  momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1)
    (TrivSqZeroExt.inr (-1 / 2))

/-- Function-level unfolding of `hankelEx2Moments`. -/
theorem hankelEx2Moments_def :
    hankelEx2Moments =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inr (-1 / 2)) := (rfl)

/-- Pointwise evaluation of `hankelEx2Moments`. -/
@[simp, grind =] theorem hankelEx2Moments_apply (j : ℕ) :
    hankelEx2Moments j =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inr (-1 / 2)) j := (rfl)

/-- Hankel determinants `Δ_m` for (`eq (s4be)`). -/
def hankelEx2Det (m : ℕ) : DualNumber ℚ :=
  (PaperLib.Matrix.hankel m m hankelEx2Moments).det

/-- Function-level unfolding of `hankelEx2Det`. -/
theorem hankelEx2Det_def :
    hankelEx2Det = fun m ↦ (PaperLib.Matrix.hankel m m hankelEx2Moments).det := (rfl)

/-- Pointwise evaluation of `hankelEx2Det`. -/
@[simp, grind =] theorem hankelEx2Det_apply (m : ℕ) :
    hankelEx2Det m = (PaperLib.Matrix.hankel m m hankelEx2Moments).det := (rfl)

/-- Hankel parameters `(U, F, α, β, J)` and `DualNumber.eps` correspondence (`eq (s4be)`). -/
theorem hankelEx2_params :
    let αHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1
    let βHat : DualNumber ℚ := TrivSqZeroExt.inl 1
    let γHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)
    let s₀ : DualNumber ℚ := TrivSqZeroExt.inl 1
    let s₁ : DualNumber ℚ := TrivSqZeroExt.inr (-1 / 2)
    hankelU βHat γHat s₀ s₁ = TrivSqZeroExt.inl (-1) ∧
      hankelF αHat βHat s₀ = TrivSqZeroExt.inl (-3) + TrivSqZeroExt.inr (-1) ∧
      hankelAlpha βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 ∧
      hankelBeta αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 ∧
      hankelJ αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 4 + TrivSqZeroExt.inr 1 ∧
      (αHat = 1 + DualNumber.eps ∧ βHat = 1 ∧ γHat = 1 + (1 / 2 : ℚ) • DualNumber.eps ∧
        s₀ = 1 ∧ s₁ = (-1 / 2 : ℚ) • DualNumber.eps) := by
  simp only [hankelU_def, hankelF_def, hankelAlpha_def, hankelBeta_def, hankelJ_def, dual_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext <;> simp) <;> norm_num

/-- First ten dual-number moments `s₀ .. s₉` for (`eq (s4be)`). -/
theorem hankelEx2_moments :
    hankelEx2Moments 0 = TrivSqZeroExt.inl 1 ∧
      hankelEx2Moments 1 = TrivSqZeroExt.inr (-1 / 2) ∧
      hankelEx2Moments 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 ∧
      hankelEx2Moments 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-1) ∧
      hankelEx2Moments 4 = TrivSqZeroExt.inl 6 + TrivSqZeroExt.inr 4 ∧
      hankelEx2Moments 5 = TrivSqZeroExt.inl 7 ∧
      hankelEx2Moments 6 = TrivSqZeroExt.inl 24 + TrivSqZeroExt.inr 18 ∧
      hankelEx2Moments 7 = TrivSqZeroExt.inl 41 + TrivSqZeroExt.inr 18 ∧
      hankelEx2Moments 8 = TrivSqZeroExt.inl 115 + TrivSqZeroExt.inr 98 ∧
      hankelEx2Moments 9 = TrivSqZeroExt.inl 236 + TrivSqZeroExt.inr (345 / 2) := by
  rw [hankelEx2Moments_def]
  refine momentSeq_ten_dual _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- Initial Hankel determinants `Δ₀ .. Δ₄` for (`eq (s4be)`). -/
theorem hankelEx2_det_small :
    hankelEx2Det 0 = TrivSqZeroExt.inl 1 ∧
      hankelEx2Det 1 = TrivSqZeroExt.inl 1 ∧
      hankelEx2Det 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 ∧
      hankelEx2Det 3 = TrivSqZeroExt.inl 3 + TrivSqZeroExt.inr 2 ∧
      hankelEx2Det 4 = TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr 10 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, _, _, _⟩ := hankelEx2_moments
  simp only [hankelEx2Det_apply]
  refine hankelDet_small_dual hs0 hs1 hs2 hs3 hs4 hs5 hs6 ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- All-`m : ℕ` agreement `Δ_m = origSomos4 (m + 1) + s4beOdd (m + 1) ε` (`eq (s4be)`). -/
theorem hankelEx2_det_eq (m : ℕ) :
    hankelEx2Det m =
      TrivSqZeroExt.inl (origSomos4 (m + 1)) + TrivSqZeroExt.inr (s4beOdd (m + 1)) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := hankelEx2_det_small
  obtain ⟨_, _, x1, x2, x3, x4, _⟩ := origSomos4_table
  obtain ⟨y3, y4, _⟩ := s4beOdd_table
  rw [hankelEx2Det_apply, hankelEx2Moments_def] at h0 h1 h2 h3 ⊢
  exact hankelDet_dual_agree (by simpa using hankelEx2_params.2.2.1)
    hankelEx2_params.2.2.2.1 isOddSomos4_s4beOdd
    (h0.trans (by rw [x1]; simp)) (h1.trans (by rw [x2]; simp))
    (h2.trans (by rw [x3, y3])) (h3.trans (by rw [x4, y4])) m

end HankelExample2

section HankelExample3

/-- Odd part `s4alOdd` for `eq (s4al)` with `X_{-1} = X_0 = X_1 = X_2 = 1`. -/
def s4alOdd (n : ℤ) : ℚ := oddSomos4Rec 1 0 0 0 0 0 n

/-- Initial value `s4alOdd (-1) = 0`. -/
theorem s4alOdd_neg_one : s4alOdd (-1) = 0 := (oddSomos4Rec_init 1 0 0 0 0 0).1

/-- Initial value `s4alOdd 0 = 0`. -/
@[simp, grind =] theorem s4alOdd_zero : s4alOdd 0 = 0 := (oddSomos4Rec_init 1 0 0 0 0 0).2.1

/-- Initial value `s4alOdd 1 = 0`. -/
@[simp, grind =] theorem s4alOdd_one : s4alOdd 1 = 0 := (oddSomos4Rec_init 1 0 0 0 0 0).2.2.1

/-- Initial value `s4alOdd 2 = 0`. -/
@[simp, grind =] theorem s4alOdd_two : s4alOdd 2 = 0 := (oddSomos4Rec_init 1 0 0 0 0 0).2.2.2

/-- `s4alOdd` solves `IsOddSomos4 1 1 1 0 origSomos4 s4alOdd`. -/
theorem isOddSomos4_s4alOdd : IsOddSomos4 (1 : ℚ) 1 1 0 origSomos4 s4alOdd :=
  isOddSomos4_oddSomos4Rec 1 0 0 0 0 0

/-- Forward step formula for `s4alOdd`. -/
theorem s4alOdd_add_four (n : ℤ) :
    s4alOdd (n + 4) =
      (origSomos4 (n + 1) * origSomos4 (n + 3) + origSomos4 (n + 1) * s4alOdd (n + 3) +
        2 * origSomos4 (n + 2) * s4alOdd (n + 2) + origSomos4 (n + 3) * s4alOdd (n + 1) -
        origSomos4 (n + 4) * s4alOdd n) / origSomos4 n := by
  dsimp only [s4alOdd]
  simpa using oddSomos4Rec_add_four 1 0 0 0 0 0 n

/-- Every term of `s4alOdd` is an integer, via `dualSomos4_s4al_int`. -/
theorem s4alOdd_int (n : ℤ) : ∃ m : ℤ, s4alOdd n = (m : ℚ) := by
  obtain ⟨hX, h0, h1, h2, h3⟩ :=
    dualSomos4_orig_init_zero isOddSomos4_s4alOdd s4alOdd_neg_one s4alOdd_zero s4alOdd_one
      s4alOdd_two
  rw [show (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 : ℚ) : DualNumber ℚ) = 1 + DualNumber.eps by
      ext <;> simp,
    show (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (0 : ℚ) : DualNumber ℚ) = 1 by ext <;> simp] at hX
  have hres := (dualSomos4_s4al_int (A := ℚ) 0 0 0 0 hX h0 h1 h2 h3 (n + 1)).2
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
    add_sub_cancel_right] using hres

/-- Exact odd parts for `n = 2..10` (`s4alOdd 3 .. s4alOdd 11`) (`eq (s4al)`). -/
theorem s4alOdd_table :
    s4alOdd 3 = 1 ∧ s4alOdd 4 = 3 ∧ s4alOdd 5 = 10 ∧ s4alOdd 6 = 59 ∧ s4alOdd 7 = 198 ∧
      s4alOdd 8 = 1387 ∧ s4alOdd 9 = 9389 ∧ s4alOdd 10 = 57983 ∧ s4alOdd 11 = 752301 := by
  obtain ⟨xm1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, _⟩ := origSomos4_table
  have hm1 := s4alOdd_neg_one; have h0 := s4alOdd_zero
  have h1 := s4alOdd_one; have h2 := s4alOdd_two
  have step := oddSomos4_step_eval isOddSomos4_s4alOdd
  have h3 := step (-1) 1 1 1 1 2 0 0 0 0 1 xm1 x0 x1 x2 x3 hm1 h0 h1 h2 (by norm_num)
  have h4 := step 0 1 1 1 2 3 0 0 0 1 3 x0 x1 x2 x3 x4 h0 h1 h2 h3 (by norm_num)
  have h5 := step 1 1 1 2 3 7 0 0 1 3 10 x1 x2 x3 x4 x5 h1 h2 h3 h4 (by norm_num)
  have h6 := step 2 1 2 3 7 23 0 1 3 10 59 x2 x3 x4 x5 x6 h2 h3 h4 h5 (by norm_num)
  have h7 := step 3 2 3 7 23 59 1 3 10 59 198 x3 x4 x5 x6 x7 h3 h4 h5 h6 (by norm_num)
  have h8 := step 4 3 7 23 59 314 3 10 59 198 1387 x4 x5 x6 x7 x8 h4 h5 h6 h7 (by norm_num)
  have h9 := step 5 7 23 59 314 1529 10 59 198 1387 9389 x5 x6 x7 x8 x9 h5 h6 h7 h8 (by norm_num)
  have h10 := step 6 23 59 314 1529 8209 59 198 1387 9389 57983
    x6 x7 x8 x9 x10 h6 h7 h8 h9 (by norm_num)
  have h11 := step 7 59 314 1529 8209 83313 198 1387 9389 57983 752301
    x7 x8 x9 x10 x11 h7 h8 h9 h10 (by norm_num)
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Moment sequence `(s_j)` for (`eq (s4al)`), with
`(α̂, β̂, γ̂, s₀, s₁) = (1 + ε, 1, 1 + (1/2)ε, 1, 0)`. -/
def hankelEx3Moments : ℕ → DualNumber ℚ :=
  momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1) 0

/-- Function-level unfolding of `hankelEx3Moments`. -/
theorem hankelEx3Moments_def :
    hankelEx3Moments =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1) 0 := (rfl)

/-- Pointwise evaluation of `hankelEx3Moments`. -/
@[simp, grind =] theorem hankelEx3Moments_apply (j : ℕ) :
    hankelEx3Moments j =
      momentSeq (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1) (TrivSqZeroExt.inl 1)
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)) (TrivSqZeroExt.inl 1) 0 j := (rfl)

/-- Hankel determinants `Δ_m` for (`eq (s4al)`). -/
def hankelEx3Det (m : ℕ) : DualNumber ℚ :=
  (PaperLib.Matrix.hankel m m hankelEx3Moments).det

/-- Function-level unfolding of `hankelEx3Det`. -/
theorem hankelEx3Det_def :
    hankelEx3Det = fun m ↦ (PaperLib.Matrix.hankel m m hankelEx3Moments).det := (rfl)

/-- Pointwise evaluation of `hankelEx3Det`. -/
@[simp, grind =] theorem hankelEx3Det_apply (m : ℕ) :
    hankelEx3Det m = (PaperLib.Matrix.hankel m m hankelEx3Moments).det := (rfl)

/-- Hankel parameters `(U, F, α, β, J)` and `DualNumber.eps` correspondence (`eq (s4al)`). -/
theorem hankelEx3_params :
    let αHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1
    let βHat : DualNumber ℚ := TrivSqZeroExt.inl 1
    let γHat : DualNumber ℚ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2)
    let s₀ : DualNumber ℚ := TrivSqZeroExt.inl 1
    let s₁ : DualNumber ℚ := 0
    hankelU βHat γHat s₀ s₁ = TrivSqZeroExt.inl (-1) + TrivSqZeroExt.inr (-1 / 2) ∧
      hankelF αHat βHat s₀ = TrivSqZeroExt.inl (-3) + TrivSqZeroExt.inr (-1) ∧
      hankelAlpha βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 ∧
      hankelBeta αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 1 ∧
      hankelJ αHat βHat γHat s₀ s₁ = TrivSqZeroExt.inl 4 + TrivSqZeroExt.inr 2 ∧
      (αHat = 1 + DualNumber.eps ∧ βHat = 1 ∧ γHat = 1 + (1 / 2 : ℚ) • DualNumber.eps ∧
        s₀ = 1 ∧ s₁ = 0) := by
  simp only [hankelU_def, hankelF_def, hankelAlpha_def, hankelBeta_def, hankelJ_def, dual_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (ext <;> simp) <;> norm_num

/-- First ten dual-number moments `s₀ .. s₉` for (`eq (s4al)`). -/
theorem hankelEx3_moments :
    hankelEx3Moments 0 = TrivSqZeroExt.inl 1 ∧
      hankelEx3Moments 1 = 0 ∧
      hankelEx3Moments 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 ∧
      hankelEx3Moments 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (1 / 2) ∧
      hankelEx3Moments 4 = TrivSqZeroExt.inl 6 + TrivSqZeroExt.inr 5 ∧
      hankelEx3Moments 5 = TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (13 / 2) ∧
      hankelEx3Moments 6 = TrivSqZeroExt.inl 24 + TrivSqZeroExt.inr 27 ∧
      hankelEx3Moments 7 = TrivSqZeroExt.inl 41 + TrivSqZeroExt.inr (105 / 2) ∧
      hankelEx3Moments 8 = TrivSqZeroExt.inl 115 + TrivSqZeroExt.inr 164 ∧
      hankelEx3Moments 9 = TrivSqZeroExt.inl 236 + TrivSqZeroExt.inr 378 := by
  rw [hankelEx3Moments_def]
  refine momentSeq_ten_dual _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- Initial Hankel determinants `Δ₀ .. Δ₄` for (`eq (s4al)`). -/
theorem hankelEx3_det_small :
    hankelEx3Det 0 = TrivSqZeroExt.inl 1 ∧
      hankelEx3Det 1 = TrivSqZeroExt.inl 1 ∧
      hankelEx3Det 2 = TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 ∧
      hankelEx3Det 3 = TrivSqZeroExt.inl 3 + TrivSqZeroExt.inr 3 ∧
      hankelEx3Det 4 = TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr 10 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, _, _, _⟩ := hankelEx3_moments
  simp only [hankelEx3Det_apply]
  refine hankelDet_small_dual hs0 hs1 hs2 hs3 hs4 hs5 hs6 ?_ ?_ ?_ <;>
    (ext <;> simp) <;> norm_num

/-- All-`m : ℕ` agreement `Δ_m = origSomos4 (m + 1) + s4alOdd (m + 1) ε` (`eq (s4al)`). -/
theorem hankelEx3_det_eq (m : ℕ) :
    hankelEx3Det m =
      TrivSqZeroExt.inl (origSomos4 (m + 1)) + TrivSqZeroExt.inr (s4alOdd (m + 1)) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := hankelEx3_det_small
  obtain ⟨_, _, x1, x2, x3, x4, _⟩ := origSomos4_table
  obtain ⟨y3, y4, _⟩ := s4alOdd_table
  rw [hankelEx3Det_apply, hankelEx3Moments_def] at h0 h1 h2 h3 ⊢
  exact hankelDet_dual_agree hankelEx3_params.2.2.1
    (by simpa using hankelEx3_params.2.2.2.1) isOddSomos4_s4alOdd
    (h0.trans (by rw [x1]; simp)) (h1.trans (by rw [x2]; simp))
    (h2.trans (by rw [x3, y3])) (h3.trans (by rw [x4, y4])) m

end HankelExample3

end Papers.arxiv_2111_10905
