module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12483.BraceletClassification

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Rigid Folding Realization for the `(111232)` Bracelet Pattern on `G₆₀`

Constructs an explicit 1-DOF non-self-intersecting rigid folding of the all-`60°` degree-6
single-vertex crease pattern `g60Pattern` realizing the `3`-color bracelet pattern
`pattern111232` (`(111232)`), under standard Lean axioms.

This settles the global realizability of the additional `3`-color mode discovered in
`BraceletClassification.lean` (`admitsSecondOrderG60_six_three_iff`), showing that `(111232)` is
not merely a second-order infinitesimal mode but integrates to a genuine continuous rigid folding
through the unfolded state `0`.

## Main declarations

- `Papers.arxiv_2108_12483.exists_isRigidFolding_pattern111232`: continuous parameterized rigid
  folding `γ : [-ε, ε] → Fin 6 → ℝ` (`ε > 0`) of `g60Pattern` through `γ 0 = 0` whose every
  nonzero state realizes `pattern111232`.
- `Papers.arxiv_2108_12483.exists_inConfigSpace_pattern111232`: configuration-space witness
  `ρ ∈ InConfigSpace g60Pattern` realizing `pattern111232`.

## Source correspondence

- `FHR-degree-6-origami-2.tex`, Section 3 (``,
  lines 154–188) and Section 4.3 (``, line 273).

## Formalization Notes

See `README.md#formalization-notes` for Table 1 (`k = 3`, columns 3–4) and Section 4.3
(line 273): the `3`-color bracelet pattern `(111232)` admits a genuine 1-DOF rigid folding on
`g60Pattern` (`exists_isRigidFolding_pattern111232`, `exists_inConfigSpace_pattern111232`).
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix
open scoped Combinatorics

private lemma zmod6_cases_111232 (x : ZMod 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

private noncomputable def u111232 (t : ℝ) : ℝ :=
  t * (2 - t ^ 2 + Real.sqrt (t ^ 4 - t ^ 2 + 7)) / (t ^ 2 + 1)

private def polyP111232 (t u : ℝ) : ℝ :=
  2 * t ^ 3 * u + (t ^ 2 + 1) * u ^ 2 - 4 * t * u - 3 * t ^ 2

private def polyA111232 (t u : ℝ) : ℝ :=
  2 * t ^ 3 * u + 5 * t ^ 2 * u ^ 2 + t ^ 2 - 4 * t * u - u ^ 2 - 2

private def polyB111232 (t u : ℝ) : ℝ :=
  t ^ 3 * u ^ 2 - t ^ 3 - 4 * t ^ 2 * u - 2 * t * u ^ 2 + 2 * t - u

private noncomputable def w111232 (t : ℝ) : ℝ :=
  -2 * polyB111232 t (u111232 t) / polyA111232 t (u111232 t)

private noncomputable def curve111232Raw (t : ℝ) : Fin 6 → ℝ :=
  ![2 * Real.arctan t, 2 * Real.arctan t, 2 * Real.arctan (u111232 t),
    2 * Real.arctan (w111232 t), 2 * Real.arctan (u111232 t), 2 * Real.arctan t]

private lemma radicand_u111232_pos (t : ℝ) : 0 < t ^ 4 - t ^ 2 + 7 := by
  have h : t ^ 4 - t ^ 2 + 7 = (t ^ 2 - 1 / 2) ^ 2 + 27 / 4 := by ring
  rw [h]; positivity

private lemma polyP111232_u111232 (t : ℝ) : polyP111232 t (u111232 t) = 0 := by
  have hden : t ^ 2 + 1 ≠ 0 := by positivity
  set r := Real.sqrt (t ^ 4 - t ^ 2 + 7)
  have hsq : r ^ 2 = t ^ 4 - t ^ 2 + 7 := Real.sq_sqrt (radicand_u111232_pos t).le
  dsimp only [polyP111232, u111232]
  change 2 * t ^ 3 * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) +
      (t ^ 2 + 1) * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) ^ 2 -
      4 * t * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) - 3 * t ^ 2 = 0
  have hnum : 2 * t ^ 3 * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) +
      (t ^ 2 + 1) * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) ^ 2 -
      4 * t * (t * (2 - t ^ 2 + r) / (t ^ 2 + 1)) - 3 * t ^ 2 =
    t ^ 2 * (r ^ 2 - (t ^ 4 - t ^ 2 + 7)) / (t ^ 2 + 1) := by
    field_simp [hden]; ring
  rw [hnum, hsq]; ring

private lemma polyA_B_P_identity (t u : ℝ) :
    polyA111232 t u ^ 2 + 4 * polyB111232 t u ^ 2 + 3 * polyP111232 t u ^ 2 =
      4 * (t ^ 2 + 1) ^ 3 * (u ^ 2 + 1) ^ 2 := by
  dsimp only [polyA111232, polyB111232, polyP111232]; ring

private noncomputable def halfProdMat (t u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := (t ^ 2 + 1) * (u ^ 2 + 1)
  Matrix.of ![![(t ^ 2 * u ^ 2 + t ^ 2 + 6 * t * u + u ^ 2 - 2) / (2 * d),
      -Real.sqrt 3 * (t ^ 2 * u ^ 2 + t ^ 2 - 2 * t * u - u ^ 2) / (2 * d),
      -Real.sqrt 3 * (t * u ^ 2 - t - u) / d],
    ![Real.sqrt 3 * (t ^ 2 * u ^ 2 - t ^ 2 - 2 * t * u + u ^ 2) / (2 * d),
      (t ^ 2 * u ^ 2 - t ^ 2 - 2 * t * u - u ^ 2 - 2) / (2 * d),
      (2 * t ^ 2 * u + t * u ^ 2 - t + u) / d],
    ![-Real.sqrt 3 * (t ^ 2 * u - t - u) / d,
      -(t ^ 2 * u + 2 * t * u ^ 2 + t - u) / d,
      (t ^ 2 * u ^ 2 - t ^ 2 - 2 * t * u - u ^ 2 + 1) / d]]

private lemma coe_halfProd_eq (t u : ℝ) :
    (((rotZ (Real.pi / 3) * rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) *
        rotX (2 * Real.arctan u) * rotZ (Real.pi / 3) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
      halfProdMat t u := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  have ht' : t ^ 2 + 1 ≠ 0 := by positivity
  have hu' : u ^ 2 + 1 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotZ_apply,
    coe_rotX_apply, Real.cos_pi_div_three, Real.sin_pi_div_three,
    cos_two_mul_arctan, sin_two_mul_arctan, halfProdMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, one_mul,
      mul_one] <;>
    field_simp [ht, hu, ht', hu'] <;>
    first
      | ring1
      | (ring_nf; simp only [hs3]; ring)

private lemma sixFactor_eq_rotX_neg {t : ℝ} (hA : polyA111232 t (u111232 t) ≠ 0) :
    rotZ (Real.pi / 3) * rotX (2 * Real.arctan (u111232 t)) * rotZ (Real.pi / 3) *
      rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) * rotX (2 * Real.arctan t) *
      rotZ (Real.pi / 3) * rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) *
      rotX (2 * Real.arctan (u111232 t)) * rotZ (Real.pi / 3) =
      rotX (-(2 * Real.arctan (w111232 t))) := by
  set u := u111232 t
  set w := w111232 t
  have hA' : polyA111232 t u ≠ 0 := hA
  have hw_def : w = -2 * polyB111232 t u / polyA111232 t u := rfl
  have hP : polyP111232 t u = 0 := polyP111232_u111232 t
  have hP_exp : 2 * t ^ 3 * u + (t ^ 2 + 1) * u ^ 2 - 4 * t * u - 3 * t ^ 2 = 0 := hP
  have hABP := polyA_B_P_identity t u
  rw [hP] at hABP
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have ht' : t ^ 2 + 1 ≠ 0 := by positivity
  have hu' : u ^ 2 + 1 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext
  have hsplit : (((rotZ (Real.pi / 3) * rotX (2 * Real.arctan u) * rotZ (Real.pi / 3) *
        rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) * rotX (2 * Real.arctan t) *
        rotZ (Real.pi / 3) * rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) *
        rotX (2 * Real.arctan u) * rotZ (Real.pi / 3) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
      halfProdMat u t *
        ((rotX (2 * Real.arctan t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *
        halfProdMat t u := by
    have hL := coe_halfProd_eq u t
    have hR := coe_halfProd_eq t u
    simp only [Submonoid.coe_mul] at hL hR ⊢
    calc _ = ((((rotZ (Real.pi / 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) * rotX (2 * Real.arctan u) * rotZ (Real.pi / 3) *
            rotX (2 * Real.arctan t) * rotZ (Real.pi / 3)) *
          rotX (2 * Real.arctan t) *
          (((rotZ (Real.pi / 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) * rotX (2 * Real.arctan t) * rotZ (Real.pi / 3) *
            rotX (2 * Real.arctan u) * rotZ (Real.pi / 3))) := by simp only [mul_assoc]
      _ = _ := by rw [hL, hR]
  rw [hsplit]
  have h1w : 1 + w ^ 2 = (polyA111232 t u ^ 2 + 4 * polyB111232 t u ^ 2) /
      polyA111232 t u ^ 2 := by
    rw [hw_def]; field_simp [hA']; ring
  have hsum : polyA111232 t u ^ 2 + 4 * polyB111232 t u ^ 2 =
      4 * (t ^ 2 + 1) ^ 3 * (u ^ 2 + 1) ^ 2 := by linarith [hABP]
  have hcos_w : (1 - w ^ 2) / (1 + w ^ 2) =
      (polyA111232 t u ^ 2 - 4 * polyB111232 t u ^ 2) /
        (4 * (t ^ 2 + 1) ^ 3 * (u ^ 2 + 1) ^ 2) := by
    have h1mw : 1 - w ^ 2 = (polyA111232 t u ^ 2 - 4 * polyB111232 t u ^ 2) /
        polyA111232 t u ^ 2 := by
      rw [hw_def]; field_simp [hA']; ring
    rw [h1mw, h1w, hsum]
    field_simp [hA', ht', hu']
  have hsin_w : 2 * w / (1 + w ^ 2) =
      -polyA111232 t u * polyB111232 t u / ((t ^ 2 + 1) ^ 3 * (u ^ 2 + 1) ^ 2) := by
    rw [h1w, hsum, hw_def]
    field_simp [hA', ht', hu']
    ring
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, coe_rotX_apply, Real.cos_neg, Real.sin_neg,
    cos_two_mul_arctan, sin_two_mul_arctan, halfProdMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_one]
  · field_simp [ht, ht', hu']
    ring_nf
    rw [hs3]
    linear_combination -6 * (2 * t ^ 3 * u + (t ^ 2 + 1) * u ^ 2 - 4 * t * u - 3 * t ^ 2) * hP_exp
  · field_simp [ht, ht', hu']
    linear_combination -2 * Real.sqrt 3 *
      (2 * t ^ 3 * u + 5 * t ^ 2 * u ^ 2 + t ^ 2 - 4 * t * u - u ^ 2 - 2) * hP_exp
  · field_simp [ht, ht', hu']
    linear_combination 2 * Real.sqrt 3 *
      (t ^ 3 * u ^ 2 - t ^ 3 - 4 * t ^ 2 * u - 2 * t * u ^ 2 + 2 * t - u) * hP_exp
  · field_simp [ht, ht', hu']
    linear_combination 2 * Real.sqrt 3 *
      (2 * t ^ 3 * u + 5 * t ^ 2 * u ^ 2 + t ^ 2 - 4 * t * u - u ^ 2 - 2) * hP_exp
  · rw [hcos_w]
    dsimp only [polyA111232, polyB111232]
    field_simp [ht, ht', hu']
    ring_nf
    rw [hs3]
    linear_combination
      -12 * (t ^ 2 + 1) * (2 * t ^ 3 * u + (t ^ 2 + 1) * u ^ 2 - 4 * t * u - 3 * t ^ 2) * hP_exp
  · rw [neg_neg, hsin_w]
    dsimp only [polyA111232, polyB111232]
    field_simp [ht, ht', hu']
    ring_nf
    rw [hs3]
    ring
  · field_simp [ht, ht', hu']
    linear_combination 2 * Real.sqrt 3 *
      (t ^ 3 * u ^ 2 - t ^ 3 - 4 * t ^ 2 * u - 2 * t * u ^ 2 + 2 * t - u) * hP_exp
  · rw [← neg_div, hsin_w]
    dsimp only [polyA111232, polyB111232]
    field_simp [ht, ht', hu']
    ring_nf
    rw [hs3]
    ring
  · rw [hcos_w]
    dsimp only [polyA111232, polyB111232]
    field_simp [ht, ht', hu']
    ring_nf
    rw [hs3]
    linear_combination
      3 * (t ^ 2 + 1) * (2 * t ^ 3 * u + (t ^ 2 + 1) * u ^ 2 - 4 * t * u - 3 * t ^ 2) * hP_exp

private lemma belcastroHullProduct_curve111232Raw {t : ℝ}
    (hA : polyA111232 t (u111232 t) ≠ 0) :
    belcastroHullProduct g60Pattern (curve111232Raw t) = 1 := by
  let RZ := rotZ (Real.pi / 3)
  let RXr := rotX (2 * Real.arctan t)
  let RXs := rotX (2 * Real.arctan (u111232 t))
  let RXq := rotX (2 * Real.arctan (w111232 t))
  have hsix : RZ * RXs * RZ * RXr * RZ * RXr * RZ * RXr * RZ * RXs * RZ = RXq⁻¹ := by
    rw [← rotX_neg]
    exact sixFactor_eq_rotX_neg hA
  rw [belcastroHullProduct_def]
  have hprod : (List.ofFn fun i : Fin 6 ↦
      rotX (curve111232Raw t i) * rotZ (g60Pattern.sectorAngle i)).prod =
      (RXr * RZ) * ((RXr * RZ) * ((RXs * RZ) * ((RXq * RZ) * ((RXs * RZ) *
        ((RXr * RZ) * 1))))) := by
    simp [List.ofFn_succ, curve111232Raw, g60Pattern_sectorAngle, RXr, RXs, RXq, RZ]
  rw [hprod]
  let A := RXr * RZ * RXr * RZ * RXs * RZ
  let B := RZ * RXs * RZ * RXr * RZ
  have hab : B * A = RXq⁻¹ := by
    dsimp only [A, B]; simpa only [mul_assoc] using hsix
  have hgoal : A * RXq * B = 1 := by
    calc A * RXq * B = B⁻¹ * (B * A) * RXq * B := by simp [mul_assoc]
      _ = B⁻¹ * RXq⁻¹ * RXq * B := by rw [hab]
      _ = 1 := by simp [mul_assoc]
  calc (RXr * RZ) * ((RXr * RZ) * ((RXs * RZ) * ((RXq * RZ) * ((RXs * RZ) *
        ((RXr * RZ) * 1)))))
      = A * RXq * B := by dsimp only [A, B]; simp only [mul_one, mul_assoc]
    _ = 1 := hgoal

private lemma polyA111232_lt_neg_one {t : ℝ} (ht : |t| ≤ 1 / 10) :
    polyA111232 t (u111232 t) < -1 := by
  have ht2 : t ^ 2 ≤ 1 / 100 := by
    have := abs_le.mp ht
    nlinarith
  have hrad_lt : t ^ 4 - t ^ 2 + 7 < 9 := by nlinarith [sq_nonneg t]
  have hsqrt_lt : Real.sqrt (t ^ 4 - t ^ 2 + 7) < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (radicand_u111232_pos t).le hrad_lt
  have hsqrt_gt : 2 < Real.sqrt (t ^ 4 - t ^ 2 + 7) := by
    have h4 : 4 < t ^ 4 - t ^ 2 + 7 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h4
  have hu_abs : |u111232 t| ≤ 1 / 2 := by
    have hnum_pos : 0 ≤ 2 - t ^ 2 + Real.sqrt (t ^ 4 - t ^ 2 + 7) := by linarith
    have hnum_le : 2 - t ^ 2 + Real.sqrt (t ^ 4 - t ^ 2 + 7) ≤ 5 := by linarith [sq_nonneg t]
    have hden_ge : 1 ≤ t ^ 2 + 1 := by linarith [sq_nonneg t]
    rw [u111232, abs_div, abs_mul, abs_of_nonneg hnum_pos,
      abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 + 1)]
    calc |t| * (2 - t ^ 2 + Real.sqrt (t ^ 4 - t ^ 2 + 7)) / (t ^ 2 + 1)
        ≤ |t| * (2 - t ^ 2 + Real.sqrt (t ^ 4 - t ^ 2 + 7)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hden_ge
      _ ≤ (1 / 10) * 5 := by nlinarith [abs_nonneg t]
      _ = 1 / 2 := by norm_num
  have hu_bounds := abs_le.mp hu_abs
  have ht_bounds := abs_le.mp ht
  have htu : |t * u111232 t| ≤ 1 / 20 := by
    rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (u111232 t)]
  have htu_bounds := abs_le.mp htu
  have ht3u : t ^ 3 * u111232 t ≤ 1 / 2000 := by
    have : t ^ 2 * (t * u111232 t) ≤ (1 / 100) * (1 / 20) := by
      rcases le_or_gt 0 (t * u111232 t) with hpos | hneg
      · nlinarith [sq_nonneg t]
      · nlinarith [sq_nonneg t]
    linarith [show t ^ 3 * u111232 t = t ^ 2 * (t * u111232 t) by ring]
  have ht2u2 : t ^ 2 * u111232 t ^ 2 ≤ 1 / 400 := by
    have hu2 : u111232 t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg t, sq_nonneg (u111232 t)]
  dsimp only [polyA111232]
  nlinarith [sq_nonneg (u111232 t)]

private lemma hasPattern_curve111232Raw {t : ℝ} (ht_ne : t ≠ 0) (ht_le : |t| ≤ 1 / 10) :
    Combinatorics.HasPattern pattern111232
      (fun x : ZMod 6 ↦ curve111232Raw t ⟨x.val, x.val_lt⟩) := by
  have hpos_case : ∀ s : ℝ, 0 < s → s ≤ 1 / 10 →
      w111232 s < 0 ∧ s < u111232 s := by
    intro s hs0 hs1
    have hs2 : s ^ 2 ≤ 1 / 100 := by nlinarith
    have hsqrt_gt : 2 < Real.sqrt (s ^ 4 - s ^ 2 + 7) := by
      have h4 : 4 < s ^ 4 - s ^ 2 + 7 := by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) h4
    have hsqrt_lt : Real.sqrt (s ^ 4 - s ^ 2 + 7) < 3 := by
      have h9 : s ^ 4 - s ^ 2 + 7 < 9 := by nlinarith
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (radicand_u111232_pos s).le h9
    have hu_gt : 3 * s < u111232 s := by
      rw [u111232, lt_div_iff₀ (by positivity)]
      nlinarith
    have hu_lt : u111232 s < 5 * s := by
      rw [u111232, div_lt_iff₀ (by positivity)]
      nlinarith
    have hA_neg : polyA111232 s (u111232 s) < 0 := by
      linarith [polyA111232_lt_neg_one (by rw [abs_of_pos hs0]; exact hs1)]
    have hB_neg : polyB111232 s (u111232 s) < 0 := by
      have hu_lt1 : u111232 s < 1 := by linarith
      have hu_pos : 0 < u111232 s := by linarith
      have hs3u2 : s ^ 3 * (u111232 s ^ 2 - 1) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hs0 3) (by nlinarith)
      dsimp only [polyB111232]
      nlinarith [mul_pos (sq_pos_of_pos hs0) hu_pos, mul_pos hs0 (sq_pos_of_pos hu_pos)]
    have hw_neg : w111232 s < 0 := by
      rw [w111232]
      exact div_neg_of_pos_of_neg (by linarith) hA_neg
    exact ⟨hw_neg, by linarith⟩
  have hodd_u : ∀ s : ℝ, u111232 (-s) = -u111232 s := fun s ↦ by
    simp only [u111232, even_two.neg_pow, Even.neg_pow (by decide : Even 4)]
    ring
  have hodd_w : ∀ s : ℝ, w111232 (-s) = -w111232 s := fun s ↦ by
    have hA : polyA111232 (-s) (u111232 (-s)) = polyA111232 s (u111232 s) := by
      rw [hodd_u]; dsimp only [polyA111232]; ring
    have hB : polyB111232 (-s) (u111232 (-s)) = -polyB111232 s (u111232 s) := by
      rw [hodd_u]; dsimp only [polyB111232]; ring
    simp only [w111232, hA, hB]; ring
  have hdist : t ≠ u111232 t ∧ t ≠ w111232 t ∧ u111232 t ≠ w111232 t := by
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · have hs0 : 0 < -t := by linarith
      have hs1 : -t ≤ 1 / 10 := by linarith [(abs_le.mp ht_le).1]
      obtain ⟨hw, hu⟩ := hpos_case (-t) hs0 hs1
      have hw_pos : 0 < w111232 t := by
        rw [hodd_w] at hw; linarith
      have hu_lt : u111232 t < t := by rw [hodd_u] at hu; linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨hw, hu⟩ := hpos_case t hpos (abs_le.mp ht_le).2
      exact ⟨by linarith, by linarith, by linarith⟩
  have harc_inj : ∀ a b : ℝ, 2 * Real.arctan a = 2 * Real.arctan b ↔ a = b := fun a b ↦
    ⟨fun h ↦ Real.arctan_injective (by linarith), fun h ↦ by rw [h]⟩
  let val3 : Fin 3 → ℝ :=
    ![2 * Real.arctan t, 2 * Real.arctan (u111232 t), 2 * Real.arctan (w111232 t)]
  have hval3_inj : Function.Injective val3 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [val3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
    all_goals try rfl
    all_goals
      exfalso
      simp only [harc_inj] at hab
      exact absurd hab (by tauto)
  rw [pattern111232_def, Combinatorics.hasPattern_mk_iff_comp]
  refine ⟨DihedralGroup.r 1, ?_⟩
  rw [Combinatorics.hasExactPartition_partitionOfColoring_iff]
  have hfactor : ∀ x : ZMod 6,
      curve111232Raw t ⟨(x - 1).val, (x - 1).val_lt⟩ =
        val3 ((![(0 : Fin 3), 0, 0, 1, 2, 1] : Fin 6 → Fin 3) ⟨x.val, x.val_lt⟩) := by
    intro x
    rcases zmod6_cases_111232 x with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  intro x y
  simp only [Function.comp_apply, Combinatorics.dihedralPermZMod_r, Equiv.subRight_apply,
    coloringOfTuple6_apply]
  rw [hfactor x, hfactor y]
  exact hval3_inj.eq_iff

/-- **Genuine non-self-intersecting rigid folding for `(111232)`**: there exists a continuous
parameterized rigid folding `γ : [-ε, ε] → Fin 6 → ℝ` (`ε > 0`) of `g60Pattern` through the
unfolded state `γ 0 = 0` whose every nonzero state `t ≠ 0` realizes `pattern111232`. -/
theorem exists_isRigidFolding_pattern111232 :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
        IsRigidFolding g60Pattern (-ε) ε γ ∧
        (∀ t : Set.Icc (-ε) ε, t.1 = 0 → γ t = 0) ∧
        (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 →
          Combinatorics.HasPattern pattern111232
            (fun x : ZMod 6 ↦ γ t ⟨x.val, x.val_lt⟩)) := by
  let clamp : ℝ → ℝ := fun t ↦ max (-(1 / 10)) (min (1 / 10) t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ t : ℝ, |clamp t| ≤ 1 / 10 := fun t ↦ by
    dsimp only [clamp]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t : ℝ, |t| ≤ 1 / 10 → clamp t = t := fun t ht ↦ by
    have hb := abs_le.mp ht
    simp only [clamp, min_eq_right hb.2, max_eq_right hb.1]
  have hA_ne : ∀ t : ℝ, polyA111232 (clamp t) (u111232 (clamp t)) ≠ 0 := fun t ↦ by
    linarith [polyA111232_lt_neg_one (hclamp_abs t)]
  have hu_cont : Continuous u111232 := by
    unfold u111232
    refine Continuous.div ?_ ?_ (fun t ↦ by positivity)
    · exact continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).add
        (Real.continuous_sqrt.comp
          (((continuous_id.pow 4).sub (continuous_id.pow 2)).add continuous_const)))
    · exact (continuous_id.pow 2).add continuous_const
  have hw_cont_clamp : Continuous (fun t ↦ w111232 (clamp t)) := by
    have hpolyB : Continuous (fun s ↦ polyB111232 s (u111232 s)) := by
      unfold polyB111232
      fun_prop
    have hpolyA : Continuous (fun s ↦ polyA111232 s (u111232 s)) := by
      unfold polyA111232
      fun_prop
    refine Continuous.div (continuous_const.mul (hpolyB.comp hclamp_cont))
      (hpolyA.comp hclamp_cont) hA_ne
  let γ_glob : ℝ → Fin 6 → ℝ := fun t ↦ curve111232Raw (clamp t)
  have hγ_cont : Continuous γ_glob := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp only [γ_glob, curve111232Raw]
    · exact continuous_const.mul (Real.continuous_arctan.comp hclamp_cont)
    · exact continuous_const.mul (Real.continuous_arctan.comp hclamp_cont)
    · exact continuous_const.mul (Real.continuous_arctan.comp (hu_cont.comp hclamp_cont))
    · exact continuous_const.mul (Real.continuous_arctan.comp hw_cont_clamp)
    · exact continuous_const.mul (Real.continuous_arctan.comp (hu_cont.comp hclamp_cont))
    · exact continuous_const.mul (Real.continuous_arctan.comp hclamp_cont)
  have hγ0 : γ_glob 0 = 0 := by
    have hc0 : clamp 0 = 0 := hclamp_eq 0 (by norm_num)
    have hu0 : u111232 0 = 0 := by simp [u111232]
    have hw0 : w111232 0 = 0 := by simp [w111232, polyB111232, polyA111232, hu0]
    ext i; fin_cases i <;> simp [γ_glob, curve111232Raw, hc0, hu0, hw0]
  obtain ⟨ε, hε_pos, hε_le, hfold⟩ :=
    exists_isRigidFolding_of_continuous_closure g60Pattern g60Pattern_sectorAngle_lt_pi
      hγ_cont hγ0 (by norm_num : (0 : ℝ) < 1 / 10) fun t _ ↦
        belcastroHullProduct_curve111232Raw (hA_ne t)
  refine ⟨ε, hε_pos, fun t ↦ γ_glob t.1, hfold, fun t ht0 ↦ by simp [ht0, hγ0], fun t ht_ne ↦ ?_⟩
  have ht_abs : |t.1| ≤ 1 / 10 := (abs_le.mpr ⟨t.2.1, t.2.2⟩).trans hε_le
  change Combinatorics.HasPattern pattern111232
    (fun x : ZMod 6 ↦ curve111232Raw (clamp t.1) ⟨x.val, x.val_lt⟩)
  rw [hclamp_eq t.1 ht_abs]
  exact hasPattern_curve111232Raw ht_ne ht_abs

/-- **Configuration-space witness for `(111232)`**: there exists a genuine non-self-intersecting
folded state `ρ` in `InConfigSpace g60Pattern` realizing the `3`-color bracelet pattern
`pattern111232`. -/
theorem exists_inConfigSpace_pattern111232 :
    ∃ ρ : Fin 6 → ℝ, InConfigSpace g60Pattern ρ ∧
      Combinatorics.HasPattern pattern111232 (fun x : ZMod 6 ↦ ρ ⟨x.val, x.val_lt⟩) := by
  obtain ⟨ε, hε_pos, γ, hfold, _, hp⟩ := exists_isRigidFolding_pattern111232
  rw [isRigidFolding_iff_forall_inConfigSpace] at hfold
  let t₁ : Set.Icc (-ε) ε := ⟨ε, ⟨by linarith, le_rfl⟩⟩
  exact ⟨γ t₁, hfold.2.2 t₁, hp t₁ hε_pos.ne'⟩

end Papers.arxiv_2108_12483
