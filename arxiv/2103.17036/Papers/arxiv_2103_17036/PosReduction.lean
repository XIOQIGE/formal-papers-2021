module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence

import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauss Reduction for Positive Non-Square Determinants (`arXiv:2103.17036v1`, Section 1.3)

This module formalizes Section 1.3 of Celis and Almeida on reduction and cycles of binary quadratic
forms of positive non-square determinant `D > 0`: the bridge between `IsPosReduced` and
`TauCeti.BinaryQuadraticForm.IsGaussReduced`, coefficient bounds, existence and uniqueness of
reduced forms via `TauCeti.BinaryQuadraticForm.reductionStep`, Gauss's termination criterion, the
worked reduction of `(67, 97, 140)`, the enumeration method and finite set `posReducedForms D`, the
32 reduced forms of determinant `79` (with the 3 discarded candidates), periodicity of
`reductionStep` and its bridge to `TauCeti.BinaryQuadraticForm.reductionPerm`, and the 6-form
period of `(3, 8, -5)`.

## Main declarations

* `Papers.arxiv_2103_17036.isPosReduced_iff_isGaussReduced`: bridge to `IsGaussReduced`.
* `Papers.arxiv_2103_17036.posReduced_a_mul_c_neg`, `posReduced_sq_a_lt`,
  `posReduced_b_le_sqrt`: structural inequalities for reduced forms.
* `Papers.arxiv_2103_17036.exists_isPosReduced_isProperlyEquiv`,
  `gaussB_reductionStep_spec`, `IsPosReduced.reductionStep`,
  `isPosReduced_reductionStep_of_abs_le`, `eq_reductionStep_of_isContiguous_isPosReduced`:
  existence, step specification, termination, and uniqueness (`main.tex:447-471`).
* `Papers.arxiv_2103_17036.ex14_chain`, `ex14_isProperlyEquiv`: worked reduction of
  `(67, 97, 140)` (`main.tex:473-510`).
* `Papers.arxiv_2103_17036.isPosReduced_method1_iff`, `posReducedForms`,
  `ex15Forms`, `ex15Forms_card`, `ex15_discarded_not_isPosReduced`: First Method and
  determinant `79` forms (`main.tex:512-590`).
* `Papers.arxiv_2103_17036.posPeriod`, `reductionCycle`, `ex16_posPeriod`,
  `ex16_reductionCycle`: periodicity and period of `(3, 8, -5)` (`main.tex:594-637`).

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), lines 441–637.

## Source notes

* Thm. 1.7 proof (`main.tex:453, 463-469`) writes `a'` once for `a₁`, writes `a < c` instead of
  `|a| < |c|` / `(a_m, b_m, a_{m+1})` termination `|a_{m+1}| ≥ |a_m|`, and omits absolute values
  on `A`.
* Ex. 1.4 (`main.tex:504`) stops because `|a₅| = 4 ≥ 1 = |a₄|`, whereas `4 < -1` fails literally
  without absolute values.
* Ex. 1.5 (`main.tex:568, 572`) misprints `√D - 14 ≈ -4.11` and `√D - 15 ≈ -4.11` (actual values
  `≈ -5.11` and `≈ -6.11`), and (`main.tex:583-586`) duplicates `(-3, 7, 10)` and `(-5, 8, 3)`
  while omitting `(-3, 8, 5)` and `(-9, 4, 7)` (note `(-9, 4, 7)` appears as `F₃` in Ex. 1.6!).
* Ex. 1.6 (`main.tex:626`) misprints `b₅ = 3` right before writing `F₅ = (-10, 7, 3)`.
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Def. 1.8, TauCeti bridge, and structural consequences -/

/-- `4 * d` is a square in `ℤ` iff `d` is a square in `ℤ`. -/
theorem isSquare_four_mul_iff {d : ℤ} : IsSquare (4 * d) ↔ IsSquare d := by
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨2 * k, by rw [hk]; ring⟩⟩
  rintro ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : (2 : ℤ) ∣ k := by
    by_contra h; rw [show k = 2 * (k / 2) + 1 by omega] at hk; ring_nf at hk; omega
  exact ⟨m, by linarith⟩

/-- A Gauss form has non-square discriminant iff its Gauss determinant is non-square. -/
theorem not_isSquare_discrim_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    ¬ IsSquare f.discrim ↔ ¬ IsSquare (gaussDet f) := by
  rw [← four_mul_gaussDet_eq_discrim hf, isSquare_four_mul_iff]

private theorem sqrt_discrim_eq {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    Real.sqrt (f.discrim : ℝ) = 2 * Real.sqrt (gaussDet f : ℝ) := by
  rw [← four_mul_gaussDet_eq_discrim hf]; push_cast
  rw [show (4 : ℝ) * (gaussDet f : ℝ) = 2 ^ 2 * (gaussDet f : ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- A Gauss form is positive-determinant reduced iff it is
`TauCeti.BinaryQuadraticForm.IsGaussReduced` and has non-square Gauss determinant. -/
theorem isPosReduced_iff_isGaussReduced {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    IsPosReduced f ↔ f.IsGaussReduced ∧ ¬ IsSquare (gaussDet f) := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have habs : |2 * Real.sqrt (gaussDet f : ℝ) - 2 * (|f.a| : ℝ)| =
      2 * |Real.sqrt (gaussDet f : ℝ) - (|f.a| : ℝ)| := by rw [← mul_sub, abs_mul, abs_two]
  rw [isPosReduced_iff]; constructor
  · rintro ⟨_, _, hnsq, _, hb_lt, hlo, hhi⟩; refine ⟨?_, hnsq⟩
    rw [isGaussReduced_iff_abs_sqrt_sub_lt, sqrt_discrim_eq hf, hb, habs]
    rw [hgb] at hb_lt hlo hhi
    have hdiff : |Real.sqrt (gaussDet f : ℝ) - (|f.a| : ℝ)| < (b : ℝ) := by
      rw [abs_lt]; push_cast at hlo hhi ⊢; constructor <;> linarith
    push_cast; constructor <;> linarith
  · rintro ⟨hg, hnsq⟩
    have hD : 0 < gaussDet f := by
      have := hg.discrim_pos; rw [← four_mul_gaussDet_eq_discrim hf] at this; omega
    obtain ⟨h1, h2⟩ := isGaussReduced_iff_abs_sqrt_sub_lt.mp hg
    rw [sqrt_discrim_eq hf, hb] at h1 h2; rw [habs] at h1
    have hdiff : |Real.sqrt (gaussDet f : ℝ) - (|f.a| : ℝ)| < (b : ℝ) := by
      push_cast at h1; linarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiff
    have hb_pos : 0 < b := by exact_mod_cast (abs_nonneg _).trans_lt hdiff
    rw [hgb]; push_cast at h2 ⊢
    exact ⟨hf, hD, hnsq, hb_pos, by linarith, by linarith, by linarith⟩

private theorem int_sqrt_lt_real_sqrt {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) :
    (Int.sqrt D : ℝ) < Real.sqrt (D : ℝ) ∧ Real.sqrt (D : ℝ) < (Int.sqrt D : ℝ) + 1 := by
  lift D to ℕ using hD.le
  have h1 : Nat.sqrt D * Nat.sqrt D < D := lt_of_le_of_ne (Nat.sqrt_le D)
    (fun heq ↦ hnsq ⟨(Nat.sqrt D : ℤ), by exact_mod_cast heq.symm⟩)
  have h2 : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
  have hr1 : ((Nat.sqrt D : ℝ)) ^ 2 < (D : ℝ) := by exact_mod_cast (by nlinarith)
  have hr2 : (D : ℝ) < ((Nat.sqrt D : ℝ) + 1) ^ 2 := by exact_mod_cast (by nlinarith)
  have hrs : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  rw [show Int.sqrt (D : ℤ) = (Nat.sqrt D : ℤ) from rfl]; push_cast at hr1 hr2 hrs ⊢
  constructor <;> nlinarith [Real.sqrt_nonneg (D : ℝ), (Nat.cast_nonneg (Nat.sqrt D) : (0 : ℝ) ≤ _)]

/-- Integer square-root characterization of `IsPosReduced`. -/
theorem isPosReduced_iff_le_intSqrt {f : BinaryQuadraticForm ℤ} :
    IsPosReduced f ↔
      IsGaussForm f ∧ 0 < gaussDet f ∧ ¬ IsSquare (gaussDet f) ∧ 0 < gaussB f ∧
        gaussB f ≤ Int.sqrt (gaussDet f) ∧
        Int.sqrt (gaussDet f) < |f.a| + gaussB f ∧
        |f.a| ≤ Int.sqrt (gaussDet f) + gaussB f := by
  rw [isPosReduced_iff]; constructor
  · rintro ⟨hf, hD, hnsq, hb_pos, hb_lt, hlo, hhi⟩
    obtain ⟨_, hs2⟩ := int_sqrt_lt_real_sqrt hD hnsq
    refine ⟨hf, hD, hnsq, hb_pos,
      Int.lt_add_one_iff.mp (by exact_mod_cast hb_lt.trans hs2), ?_, ?_⟩
    · exact_mod_cast (by push_cast at hlo ⊢; linarith :
        (Int.sqrt (gaussDet f) : ℝ) < ((|f.a| : ℤ) : ℝ) + gaussB f)
    · exact Int.lt_add_one_iff.mp (by exact_mod_cast (by push_cast at hhi ⊢; linarith :
        ((|f.a| : ℤ) : ℝ) < (Int.sqrt (gaussDet f) : ℝ) + gaussB f + 1))
  · rintro ⟨hf, hD, hnsq, hb_pos, hb_le, hlo', hhi'⟩
    obtain ⟨hs1, _⟩ := int_sqrt_lt_real_sqrt hD hnsq
    have h1 : (Int.sqrt (gaussDet f) : ℝ) + 1 ≤ ((|f.a| : ℤ) : ℝ) + gaussB f := by
      exact_mod_cast Int.add_one_le_of_lt hlo'
    have h2 : ((|f.a| : ℤ) : ℝ) ≤ (Int.sqrt (gaussDet f) : ℝ) + gaussB f := by exact_mod_cast hhi'
    push_cast at h1 h2 ⊢
    exact ⟨hf, hD, hnsq, hb_pos, lt_of_le_of_lt (by exact_mod_cast hb_le) hs1,
      by linarith, by linarith⟩

/-- A reduced Gauss form of positive non-square determinant has `f.a * f.c < 0`. -/
theorem posReduced_a_mul_c_neg {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : f.a * f.c < 0 :=
  ((isGaussReduced_iff.mp ((isPosReduced_iff_isGaussReduced hf).mp hred).1)).1

/-- A reduced Gauss form of positive non-square determinant satisfies `|f.a + f.c| < 2 * gaussB f`.
-/
theorem posReduced_abs_add_lt {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : |f.a + f.c| < 2 * gaussB f := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  rw [hgb, ← hb]; exact (isGaussReduced_iff.mp ((isPosReduced_iff_isGaussReduced hf).mp hred).1).2

/-- A reduced Gauss form satisfies `(|f.a| + |f.c|) ^ 2 < 4 * gaussDet f`. -/
theorem posReduced_sq_abs_add_abs_lt {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : (|f.a| + |f.c|) ^ 2 < 4 * gaussDet f := by
  rw [four_mul_gaussDet_eq_discrim hf]
  exact ((isPosReduced_iff_isGaussReduced hf).mp hred).1.sq_abs_add_abs_lt

/-- A reduced Gauss form satisfies `|f.a| + |f.c| < 2 * √(gaussDet f)`. -/
theorem posReduced_abs_add_abs_lt_two_sqrt {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : (|f.a| : ℝ) + |f.c| < 2 * Real.sqrt (gaussDet f : ℝ) := by
  have hsq : ((|f.a| : ℝ) + |f.c|) ^ 2 < (2 * Real.sqrt (gaussDet f : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (isPosReduced_iff.mp hred).2.1.le)]
    exact_mod_cast posReduced_sq_abs_add_abs_lt hf hred
  nlinarith [abs_nonneg f.a, abs_nonneg f.c, Real.sqrt_nonneg (gaussDet f : ℝ)]

/-- A reduced Gauss form satisfies `f.a ^ 2 < 4 * gaussDet f`. -/
theorem posReduced_sq_a_lt {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : f.a ^ 2 < 4 * gaussDet f := by
  have hsq := posReduced_sq_abs_add_abs_lt hf hred
  have hc1 : 1 ≤ |f.c| := Int.one_le_abs (right_ne_zero_of_mul (posReduced_a_mul_c_neg hf hred).ne)
  have hle : f.a ^ 2 ≤ (|f.a| + |f.c|) ^ 2 := by rw [← sq_abs f.a]; nlinarith [abs_nonneg f.a]
  linarith

/-- A reduced form of positive non-square determinant has `f.a ≠ 0`. -/
theorem posReduced_a_ne_zero {f : BinaryQuadraticForm ℤ} (hred : IsPosReduced f) : f.a ≠ 0 := by
  intro ha0; obtain ⟨_, _, _, _, _, hlo, _⟩ := isPosReduced_iff.mp hred
  rw [ha0, abs_zero, Int.cast_zero] at hlo; linarith

/-- A reduced Gauss form of positive non-square determinant has `f.c ≠ 0`. -/
theorem posReduced_c_ne_zero {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : f.c ≠ 0 :=
  right_ne_zero_of_mul (posReduced_a_mul_c_neg hf hred).ne

/-- Every reduced form of positive non-square determinant has `gaussB f ≤ Int.sqrt (gaussDet f)`.
-/
theorem posReduced_b_le_sqrt {f : BinaryQuadraticForm ℤ} (hred : IsPosReduced f) :
    gaussB f ≤ Int.sqrt (gaussDet f) :=
  (isPosReduced_iff_le_intSqrt.mp hred).2.2.2.2.1

/-- Negating the outer coefficients `(a, b, c) ↦ (-a, b, -c)` preserves `IsPosReduced`. -/
theorem posReduced_neg_outer {f : BinaryQuadraticForm ℤ} (hred : IsPosReduced f) :
    IsPosReduced (gaussForm (-f.a) (gaussB f) (-f.c)) := by
  obtain ⟨_, hD, hnsq, hb_pos, hb_lt, hlo, hhi⟩ := isPosReduced_iff.mp hred
  have hdet : gaussDet (gaussForm (-f.a) (gaussB f) (-f.c)) = gaussDet f := by
    rw [gaussDet_gaussForm, gaussDet_def]; ring
  refine isPosReduced_iff.mpr ?_; push_cast at hlo hhi ⊢
  simpa [hdet, abs_neg] using ⟨hD, hnsq, hb_pos, hb_lt, hlo, hhi⟩

/-- Swapping the outer coefficients `(a, b, c) ↦ (c, b, a)` preserves `IsPosReduced` on Gauss
forms. -/
theorem posReduced_swap_outer {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : IsPosReduced (gaussForm f.c (gaussB f) f.a) := by
  obtain ⟨hg, hnsq⟩ := (isPosReduced_iff_isGaussReduced hf).mp hred
  have hswap : (gaussForm f.c (gaussB f) f.a).IsGaussReduced := by
    obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
    have hgb : gaussB f = b := by simp [gaussB_def, hb]
    rw [isGaussReduced_iff, gaussForm_a, gaussForm_b, gaussForm_c, hgb]
    simpa [hb] using isGaussReduced_iff.mp ((isGaussReduced_swap (f := f)).mpr hg)
  have hdet : gaussDet (gaussForm f.c (gaussB f) f.a) = gaussDet f := by
    rw [gaussDet_gaussForm, gaussDet_def]; ring
  exact (isPosReduced_iff_isGaussReduced (isGaussForm_gaussForm _ _ _)).mpr
    ⟨hswap, hdet.symm ▸ hnsq⟩

/-! ### Thm. 1.7, TauCeti `reductionStep` alignment, and uniqueness -/

/-- Every Gauss form of positive non-square determinant is properly equivalent to a reduced Gauss
form, bridged directly from `TauCeti.BinaryQuadraticForm.exists_smul_isGaussReduced`. -/
theorem exists_isPosReduced_isProperlyEquiv {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hpos : 0 < gaussDet f) (hnsq : ¬ IsSquare (gaussDet f)) :
    ∃ g, IsGaussForm g ∧ IsPosReduced g ∧ IsProperlyEquiv f g := by
  have hdisc_pos : 0 < f.discrim := by rw [← four_mul_gaussDet_eq_discrim hf]; omega
  obtain ⟨γ, hγ⟩ := exists_smul_isGaussReduced f hdisc_pos ((not_isSquare_discrim_iff hf).mpr hnsq)
  have hg : IsGaussForm (γ • f) :=
    (by rw [substForm_coe_specialLinearGroup, inv_inv] :
      γ • f = substForm (γ⁻¹ : SL(2, ℤ)) f) ▸ isGaussForm_substForm _ hf
  have hdet_g : gaussDet (γ • f) = gaussDet f := by
    have h4 : 4 * gaussDet (γ • f) = 4 * gaussDet f := by
      rw [four_mul_gaussDet_eq_discrim hg, discrim_smul, four_mul_gaussDet_eq_discrim hf]
    omega
  exact ⟨γ • f, hg, (isPosReduced_iff_isGaussReduced hg).mpr ⟨hγ, hdet_g.symm ▸ hnsq⟩,
    (isProperlyEquiv_iff_exists_specialLinearGroup hf hpos.ne').mpr ⟨γ, rfl⟩⟩

/-- `TauCeti.BinaryQuadraticForm.reductionStep` preserves `IsGaussForm`. -/
@[simp]
theorem isGaussForm_reductionStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    IsGaussForm f.reductionStep := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (reductionStep_mem_orbit f)
  have hsub : f.reductionStep = substForm (γ⁻¹ : SL(2, ℤ)) f := by
    rw [substForm_coe_specialLinearGroup, inv_inv, hγ]
  exact hsub ▸ isGaussForm_substForm _ hf

/-- `TauCeti.BinaryQuadraticForm.reductionStep` preserves `gaussDet` on Gauss forms. -/
theorem gaussDet_reductionStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    gaussDet f.reductionStep = gaussDet f := by
  have h4 : 4 * gaussDet f.reductionStep = 4 * gaussDet f := by
    rw [four_mul_gaussDet_eq_discrim (isGaussForm_reductionStep hf), discrim_reductionStep,
      four_mul_gaussDet_eq_discrim hf]
  omega

private theorem int_sqrt_four_mul_bounds {D : ℤ} (hD : 0 ≤ D) :
    2 * Int.sqrt D ≤ Int.sqrt (4 * D) ∧ Int.sqrt (4 * D) ≤ 2 * Int.sqrt D + 1 := by
  lift D to ℕ using hD
  have h1 : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
  have h2 : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
  have hlo : 2 * Nat.sqrt D ≤ Nat.sqrt (4 * D) := Nat.le_sqrt.mpr (by nlinarith)
  have h3 : Nat.sqrt (4 * D) * Nat.sqrt (4 * D) ≤ 4 * D := Nat.sqrt_le (4 * D)
  have hhi : Nat.sqrt (4 * D) ≤ 2 * Nat.sqrt D + 1 := by by_contra!; nlinarith
  have hcast : Int.sqrt (4 * (D : ℤ)) = (Nat.sqrt (4 * D) : ℤ) := by
    change ((4 * (D : ℤ)).toNat.sqrt : ℤ) = _; rw [show (4 * (D : ℤ)).toNat = 4 * D by omega]
  rw [hcast, show Int.sqrt (D : ℤ) = (Nat.sqrt D : ℤ) from rfl]; omega

/-- Exact specification of Gauss's right-contiguous reduction step via
`TauCeti.BinaryQuadraticForm.reductionStep`: `f' = f.reductionStep` satisfies `f'.a = f.c`,
`gaussB f' ≡ -gaussB f [ZMOD f.c]`, `√D - |f.c| < gaussB f' < √D`, `IsContiguous f f'`, and
`IsProperlyEquiv f f'`. -/
theorem gaussB_reductionStep_spec {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hpos : 0 < gaussDet f) (hnsq : ¬ IsSquare (gaussDet f)) (hc : f.c ≠ 0) :
    let f' := f.reductionStep
    f'.a = f.c ∧ gaussB f' ≡ -gaussB f [ZMOD f.c] ∧
      Real.sqrt (gaussDet f : ℝ) - |f.c| < (gaussB f' : ℝ) ∧
      (gaussB f' : ℝ) < Real.sqrt (gaussDet f : ℝ) ∧
      IsContiguous f f' ∧ IsProperlyEquiv f f' := by
  intro f'
  have ha' : f'.a = f.c := reductionStep_a f
  have hf' : IsGaussForm f' := isGaussForm_reductionStep hf
  have hdet' : gaussDet f' = gaussDet f := gaussDet_reductionStep hf
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  obtain ⟨b', hb'⟩ := isGaussForm_iff.mp hf'
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hgb' : gaussB f' = b' := by simp [gaussB_def, hb']
  have hmod : gaussB f' ≡ -gaussB f [ZMOD f.c] := by
    rw [Int.modEq_iff_dvd]
    have hdvd2 : 2 * f.c ∣ (f'.b + f.b) := ⟨(Int.sqrt f.discrim + f.b) / (2 * f.c), by
      linear_combination -Int.mul_ediv_add_emod (Int.sqrt f.discrim + f.b) (2 * f.c) +
        congrArg (· + f.b) (reductionStep_b f)⟩
    obtain ⟨k, hk⟩ := hdvd2
    refine ⟨-k, ?_⟩; rw [hb, hb'] at hk; rw [hgb, hgb', mul_neg]; linarith
  have hioc := reductionStep_b_mem_Ioc hc
  rw [Set.mem_Ioc, ← four_mul_gaussDet_eq_discrim hf, hb'] at hioc
  obtain ⟨hs_lo, hs_hi⟩ := int_sqrt_four_mul_bounds hpos.le
  obtain ⟨hr1, hr2⟩ := int_sqrt_lt_real_sqrt hpos hnsq
  have hb'_lo : Real.sqrt (gaussDet f : ℝ) - |f.c| < (gaussB f' : ℝ) := by
    have h1 : (Int.sqrt (gaussDet f) : ℝ) + 1 - |f.c| ≤ (b' : ℝ) := by
      exact_mod_cast (by omega : Int.sqrt (gaussDet f) + 1 - |f.c| ≤ b')
    rw [hgb']; linarith
  have hb'_hi : (gaussB f' : ℝ) < Real.sqrt (gaussDet f : ℝ) := by
    rw [hgb']; exact lt_of_le_of_lt (by exact_mod_cast (by omega : b' ≤ Int.sqrt (gaussDet f))) hr1
  have hcont : IsContiguous f f' := by
    rw [isContiguous_iff]
    exact ⟨hf, hf', hdet'.symm, ha'.symm, by simpa [neg_neg] using hmod.symm.neg⟩
  exact ⟨ha', hmod, hb'_lo, hb'_hi, hcont, hcont.isProperlyEquiv hf hf' hc⟩

/-- `TauCeti.BinaryQuadraticForm.reductionStep` preserves `IsPosReduced` on Gauss forms. -/
theorem IsPosReduced.reductionStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : IsPosReduced f.reductionStep := by
  obtain ⟨hg, hnsq⟩ := (isPosReduced_iff_isGaussReduced hf).mp hred
  exact (isPosReduced_iff_isGaussReduced (isGaussForm_reductionStep hf)).mpr
    ⟨hg.reductionStep ((not_isSquare_discrim_iff hf).mpr hnsq),
      (gaussDet_reductionStep hf).symm ▸ hnsq⟩

/-- If `f.c ^ 2 < gaussDet f` for a Gauss form of positive non-square determinant, then
`f.reductionStep` is `IsPosReduced`. -/
theorem isPosReduced_reductionStep_of_sq_lt {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hnsq : ¬ IsSquare (gaussDet f)) (h : f.c ^ 2 < gaussDet f) :
    IsPosReduced f.reductionStep := by
  have h4 : 4 * f.c ^ 2 < f.discrim := by rw [← four_mul_gaussDet_eq_discrim hf]; omega
  exact (isPosReduced_iff_isGaussReduced (isGaussForm_reductionStep hf)).mpr
    ⟨isGaussReduced_reductionStep_of_four_mul_sq_lt ((not_isSquare_discrim_iff hf).mpr hnsq) h4,
      (gaussDet_reductionStep hf).symm ▸ hnsq⟩

/-- Gauss's termination criterion: if `|f'.a| ≤ |f'.c|` for `f' = f.reductionStep` (with
`0 < gaussDet f`, `¬ IsSquare (gaussDet f)`, and `f.c ≠ 0`), then `f'` is reduced. -/
theorem isPosReduced_reductionStep_of_abs_le {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hpos : 0 < gaussDet f) (hnsq : ¬ IsSquare (gaussDet f)) (hc : f.c ≠ 0)
    (hle : |f.reductionStep.a| ≤ |f.reductionStep.c|) : IsPosReduced f.reductionStep := by
  let f' := f.reductionStep
  have hdet' : gaussDet f' = gaussDet f := gaussDet_reductionStep hf
  obtain ⟨ha', _, hlo, hhi, _, _⟩ := gaussB_reductionStep_spec hf hpos hnsq hc
  have hr_pos : (0 : ℝ) < (gaussDet f : ℝ) + (f'.a : ℝ) ^ 2 - (gaussB f' : ℝ) ^ 2 := by
    let p : ℝ := Real.sqrt (gaussDet f : ℝ) - gaussB f'
    let q : ℝ := gaussB f' - (Real.sqrt (gaussDet f : ℝ) - |f'.a|)
    have hp : 0 < p := by dsimp [p]; linarith
    have hq : 0 < q := by dsimp [q]; rw [ha']; push_cast at hlo ⊢; linarith
    have hsq : Real.sqrt (gaussDet f : ℝ) ^ 2 = (gaussDet f : ℝ) :=
      Real.sq_sqrt (by exact_mod_cast hpos.le)
    have hid : (gaussDet f : ℝ) + (f'.a : ℝ) ^ 2 - (gaussB f' : ℝ) ^ 2 =
        q ^ 2 + 2 * p * q + 2 * p * Real.sqrt (gaussDet f : ℝ) := by
      dsimp [p, q]; rw [← sq_abs (f'.a : ℝ)]; push_cast; linear_combination -hsq
    rw [hid]; nlinarith [Real.sqrt_nonneg (gaussDet f : ℝ)]
  have hac_neg : f'.a * f'.c < 0 := by
    have hr_int : 0 < f'.a ^ 2 - f'.a * f'.c := by
      have hd : (gaussDet f : ℝ) = (gaussB f' : ℝ) ^ 2 - (f'.a : ℝ) * f'.c := by
        have hdz := gaussDet_def f'; rw [hdet'] at hdz; exact_mod_cast hdz
      exact_mod_cast (by push_cast; linarith : (0 : ℝ) < ((f'.a ^ 2 - f'.a * f'.c : ℤ) : ℝ))
    by_contra! hnn
    have hmul : |f'.a| * |f'.a| ≤ |f'.a| * |f'.c| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg hnn, ← sq] at hmul; omega
  have ha_sq_lt : f'.a ^ 2 < gaussDet f := by
    have hmul : |f'.a| * |f'.a| ≤ |f'.a| * |f'.c| := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_neg hac_neg, ← sq] at hmul
    have hd := gaussDet_def f'; rw [hdet'] at hd
    exact lt_of_le_of_ne (by nlinarith [sq_nonneg (gaussB f')])
      (fun heq ↦ hnsq ⟨f'.a, by rw [← heq, sq]⟩)
  have ha_lt_sqrt : (|f'.a| : ℝ) < Real.sqrt (gaussDet f : ℝ) := by
    have h1 : (|f'.a| : ℝ) ^ 2 < Real.sqrt (gaussDet f : ℝ) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by exact_mod_cast hpos.le)]; exact_mod_cast ha_sq_lt
    nlinarith [abs_nonneg (f'.a : ℝ), Real.sqrt_nonneg (gaussDet f : ℝ)]
  have hb_pos : 0 < gaussB f' := by
    rw [← ha'] at hlo; push_cast at hlo; exact_mod_cast (by linarith : (0 : ℝ) < (gaussB f' : ℝ))
  refine isPosReduced_iff.mpr
    ⟨isGaussForm_reductionStep hf, hdet'.symm ▸ hpos, hdet'.symm ▸ hnsq, hb_pos,
      hdet'.symm ▸ hhi, ?_, ?_⟩
  · rw [hdet', ha']; push_cast at hlo ⊢; linarith
  · rw [hdet']; exact lt_trans ha_lt_sqrt (lt_add_of_pos_right _ (by exact_mod_cast hb_pos))

/-- Uniqueness of the right-contiguous reduced form: `f.reductionStep` is the unique `IsPosReduced`
Gauss form contiguous on the right to `f`. -/
theorem eq_reductionStep_of_isContiguous_isPosReduced {f f' : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hpos : 0 < gaussDet f) (hnsq : ¬ IsSquare (gaussDet f))
    (hf' : IsGaussForm f') (hcont : IsContiguous f f') (hred' : IsPosReduced f') :
    f' = f.reductionStep := by
  have hc : f.c ≠ 0 := fun hc0 ↦
    posReduced_a_ne_zero hred' ((isContiguous_iff.mp hcont).2.2.2.1.symm.trans hc0)
  obtain ⟨ha_step, hmod_step, hlo_s, hhi_s, _, _⟩ := gaussB_reductionStep_spec hf hpos hnsq hc
  obtain ⟨_, _, hdet_eq, hca, hmod'⟩ := isContiguous_iff.mp hcont
  obtain ⟨_, _, _, _, hb'_lt, hlo', _⟩ := isPosReduced_iff.mp hred'
  rw [← hdet_eq] at hb'_lt hlo'; rw [← hca] at hlo'
  have hdiff_abs : |gaussB f' - gaussB f.reductionStep| < |f.c| := by
    exact_mod_cast (by push_cast at hlo_s hlo' ⊢; rw [abs_lt]; constructor <;> linarith :
      ((|gaussB f' - gaussB f.reductionStep| : ℤ) : ℝ) < ((|f.c| : ℤ) : ℝ))
  have hdvd : f.c ∣ gaussB f' - gaussB f.reductionStep := by
    rw [← Int.modEq_iff_dvd]; exact hmod_step.trans (by simpa [neg_neg] using hmod'.neg)
  have hb_eq : gaussB f' = gaussB f.reductionStep :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd) hdiff_abs)
  have hc_eq : f'.c = f.reductionStep.c := by
    have h1 : gaussB f' ^ 2 - f'.a * f'.c =
        gaussB f.reductionStep ^ 2 - f.reductionStep.a * f.reductionStep.c := by
      rw [← gaussDet_def, ← gaussDet_def, ← hdet_eq, gaussDet_reductionStep hf]
    rw [hb_eq, ← hca, ha_step] at h1
    exact Int.eq_of_mul_eq_mul_left hc (by linarith)
  rw [← gaussForm_reconstruct hf', ← gaussForm_reconstruct (isGaussForm_reductionStep hf),
    ← hca, ha_step, hb_eq, hc_eq]

/-! ### Example 1.4: reduction of `(67, 97, 140)` -/

private theorem reductionStep_gaussForm_of_eq (a b c s b' c' : ℤ) (hc : c ≠ 0)
    (hs : Int.sqrt (4 * (b ^ 2 - a * c)) = s) (hb : 2 * b' = s - (s + 2 * b) % (2 * c))
    (hc' : c * c' = b' ^ 2 - (b ^ 2 - a * c)) :
    (gaussForm a b c).reductionStep = gaussForm c b' c' := by
  ext
  · simp
  · rw [reductionStep_b, gaussForm_discrim, gaussForm_b, gaussForm_c, hs, ← hb, gaussForm_b]
  · have h4 := four_mul_c_mul_reductionStep_c (gaussForm a b c)
    rw [gaussForm_c, gaussForm_discrim, reductionStep_b, gaussForm_discrim, gaussForm_b,
      gaussForm_c, hs, ← hb] at h4
    rw [gaussForm_c]
    exact Int.eq_of_mul_eq_mul_left (by omega : 4 * c ≠ 0) (by linear_combination h4 - 4 * hc')

private theorem int_sqrt_116 : Int.sqrt 116 = 10 :=
  congrArg Int.ofNat (Nat.eq_sqrt.mpr (by norm_num)).symm

private theorem int_sqrt_316 : Int.sqrt 316 = 17 :=
  congrArg Int.ofNat (Nat.eq_sqrt.mpr (by norm_num)).symm

/-- The terminal form `(-1, 5, 4)` of determinant `29` is reduced. -/
theorem ex14_isPosReduced : IsPosReduced (gaussForm (-1) 5 4) := by
  have hnsq : ¬ IsSquare (29 : ℤ) := by
    rintro ⟨k, hk⟩
    have h29 : k.natAbs ^ 2 = 29 := by zify; rw [sq_abs, sq, ← hk]
    have hk5 : k.natAbs ≤ 5 := by nlinarith
    interval_cases h : k.natAbs <;> omega
  exact (isPosReduced_iff_isGaussReduced (isGaussForm_gaussForm (-1) 5 4)).mpr
    ⟨by simp [isGaussReduced_iff], by simpa using hnsq⟩

/-- Explicit step-by-step reduction chain for `(67, 97, 140)` to `(-1, 5, 4)`. -/
theorem ex14_chain :
    (gaussForm 67 97 140).reductionStep = gaussForm 140 (-97) 67 ∧
      (gaussForm 140 (-97) 67).reductionStep = gaussForm 67 (-37) 20 ∧
      (gaussForm 67 (-37) 20).reductionStep = gaussForm 20 (-3) (-1) ∧
      (gaussForm 20 (-3) (-1)).reductionStep = gaussForm (-1) 5 4 ∧
      IsPosReduced (gaussForm (-1) 5 4) := by
  refine ⟨?_, ?_, ?_, ?_, ex14_isPosReduced⟩ <;>
    exact reductionStep_gaussForm_of_eq _ _ _ 10 _ _ (by decide) int_sqrt_116 (by decide)
      (by decide)

/-- `(67, 97, 140)` is properly equivalent to the reduced form `(-1, 5, 4)`. -/
theorem ex14_isProperlyEquiv :
    IsProperlyEquiv (gaussForm 67 97 140) (gaussForm (-1) 5 4) := by
  have hstep {f g : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hd : gaussDet f ≠ 0)
      (heq : f.reductionStep = g) : IsProperlyEquiv f g :=
    heq ▸ (isProperlyEquiv_iff_exists_specialLinearGroup hf hd).mpr
      (MulAction.mem_orbit_iff.mp (reductionStep_mem_orbit f))
  obtain ⟨hs1, hs2, hs3, hs4, _⟩ := ex14_chain
  exact (hstep (isGaussForm_gaussForm _ _ _) (by simp) hs1).trans
    ((hstep (isGaussForm_gaussForm _ _ _) (by simp) hs2).trans
    ((hstep (isGaussForm_gaussForm _ _ _) (by simp) hs3).trans
    (hstep (isGaussForm_gaussForm _ _ _) (by simp) hs4)))

/-! ### First enumeration method and finite set of reduced forms -/

/-- For a reduced form of determinant `D`, `f.a ≠ 0` and `D` is a quadratic residue modulo `f.a`.
-/
theorem posReduced_isQuadRes_det {f : BinaryQuadraticForm ℤ} (hred : IsPosReduced f) :
    f.a ≠ 0 ∧ IsQuadRes f.a (gaussDet f) := by
  refine ⟨posReduced_a_ne_zero hred, isQuadRes_iff.mpr ⟨gaussB f, ?_⟩⟩
  rw [Int.modEq_iff_dvd, gaussDet_def]; exact ⟨-f.c, by ring⟩

/-- First enumeration method characterization for positive non-square determinant `D`. -/
theorem isPosReduced_method1_iff {f : BinaryQuadraticForm ℤ} (D : ℤ) :
    gaussDet f = D ∧ IsPosReduced f ↔
      IsGaussForm f ∧ 0 < D ∧ ¬ IsSquare D ∧ (|f.a| : ℝ) < 2 * Real.sqrt (D : ℝ) ∧
        IsQuadRes f.a D ∧ 0 < gaussB f ∧
        Real.sqrt (D : ℝ) - |f.a| < (gaussB f : ℝ) ∧
        (gaussB f : ℝ) < Real.sqrt (D : ℝ) ∧
        f.a ∣ gaussB f ^ 2 - D ∧ f.c = (gaussB f ^ 2 - D) / f.a ∧
        (|f.a| : ℝ) < Real.sqrt (D : ℝ) + gaussB f := by
  constructor
  · rintro ⟨hdet, hred⟩
    obtain ⟨hf, hD, hnsq, hb_pos, hb_lt, hlo, hhi⟩ := isPosReduced_iff.mp hred
    rw [hdet] at hD hnsq hb_lt hlo hhi
    have hmul : f.a * f.c = gaussB f ^ 2 - D := by rw [gaussDet_def] at hdet; linarith
    exact ⟨hf, hD, hnsq, by linarith, hdet ▸ (posReduced_isQuadRes_det hred).2, hb_pos,
      by linarith, hb_lt, ⟨f.c, hmul.symm⟩,
      by rw [← hmul, Int.mul_ediv_cancel_left _ (posReduced_a_ne_zero hred)], hhi⟩
  · rintro ⟨hf, hD, hnsq, _, _, hb_pos, hlo, hb_lt, hdvd, hc, hhi⟩
    have hmul : f.a * f.c = gaussB f ^ 2 - D := by rw [hc, Int.mul_ediv_cancel' hdvd]
    have hdet : gaussDet f = D := by rw [gaussDet_def, hmul]; ring
    exact ⟨hdet, isPosReduced_iff.mpr
      ⟨hf, hdet ▸ hD, hdet ▸ hnsq, hb_pos, hdet ▸ hb_lt, hdet ▸ by linarith, hdet ▸ hhi⟩⟩

/-- The finite set of reduced Gauss forms of positive non-square determinant `D`. -/
def posReducedForms (D : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.Icc (-(Nat.sqrt (4 * D) : ℤ)) (Nat.sqrt (4 * D)) ×ˢ
      Finset.Icc 1 (Nat.sqrt D : ℤ) ×ˢ
      Finset.Icc (-(Nat.sqrt (4 * D) : ℤ)) (Nat.sqrt (4 * D))).image
    (fun t ↦ gaussForm t.1 t.2.1 t.2.2)).filter
    (fun f ↦ gaussDet f = (D : ℤ) ∧ f.a * f.c < 0 ∧ |f.a + f.c| < 2 * gaussB f)

/-- Definitional formula for `posReducedForms`. -/
theorem posReducedForms_def (D : ℕ) :
    posReducedForms D =
      ((Finset.Icc (-(Nat.sqrt (4 * D) : ℤ)) (Nat.sqrt (4 * D)) ×ˢ
          Finset.Icc 1 (Nat.sqrt D : ℤ) ×ˢ
          Finset.Icc (-(Nat.sqrt (4 * D) : ℤ)) (Nat.sqrt (4 * D))).image
        (fun t ↦ gaussForm t.1 t.2.1 t.2.2)).filter
        (fun f ↦ gaussDet f = (D : ℤ) ∧ f.a * f.c < 0 ∧ |f.a + f.c| < 2 * gaussB f) := by
  rfl

/-- For `¬ IsSquare (D : ℤ)`, `posReducedForms D` consists precisely of the reduced Gauss forms of
determinant `D`. -/
theorem mem_posReducedForms {D : ℕ} (hnsq : ¬ IsSquare (D : ℤ)) {f : BinaryQuadraticForm ℤ} :
    f ∈ posReducedForms D ↔ IsGaussForm f ∧ gaussDet f = (D : ℤ) ∧ IsPosReduced f := by
  rw [posReducedForms_def, Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨⟨a, b, c⟩, _, rfl⟩, hdet, hac, habs⟩
    have hf := isGaussForm_gaussForm a b c
    exact ⟨hf, hdet, (isPosReduced_iff_isGaussReduced hf).mpr
      ⟨isGaussReduced_iff.mpr ⟨hac, by simpa using habs⟩, hdet.symm ▸ hnsq⟩⟩
  · rintro ⟨hf, hdet, hred⟩
    obtain ⟨hac, habs⟩ := isGaussReduced_iff.mp ((isPosReduced_iff_isGaussReduced hf).mp hred).1
    have hsq := posReduced_sq_abs_add_abs_lt hf hred; rw [hdet] at hsq
    have hb_le : gaussB f ≤ (Nat.sqrt D : ℤ) := by
      have := posReduced_b_le_sqrt hred; rw [hdet] at this; exact this
    have hbound : ∀ x : ℤ, x ^ 2 ≤ 4 * (D : ℤ) → x.natAbs ≤ Nat.sqrt (4 * D) := fun x hx ↦
      Nat.le_sqrt.2 (by zify; rw [← sq, sq_abs]; omega)
    have hle_ac : f.a ^ 2 ≤ 4 * (D : ℤ) ∧ f.c ^ 2 ≤ 4 * (D : ℤ) := by
      have ha0 := abs_nonneg f.a; have hc0 := abs_nonneg f.c
      rw [← sq_abs f.a, ← sq_abs f.c]; constructor <;> nlinarith
    have habs' : |f.a + f.c| < 2 * gaussB f := by
      obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
      have hgb : gaussB f = b := by simp [gaussB_def, hb]
      rw [hb] at habs; rwa [hgb]
    refine ⟨⟨(f.a, gaussB f, f.c), ?_, gaussForm_reconstruct hf⟩, hdet, hac, habs'⟩
    simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
    exact ⟨Int.ofNat_le.mpr (hbound _ hle_ac.1), ⟨(isPosReduced_iff.mp hred).2.2.2.1, hb_le⟩,
      Int.ofNat_le.mpr (hbound _ hle_ac.2)⟩

/-- Bridge between `posReducedForms D` and
`TauCeti.BinaryQuadraticForm.gaussReducedForms (4 * D)`. -/
theorem mem_posReducedForms_iff_mem_gaussReducedForms {D : ℕ} (hnsq : ¬ IsSquare (D : ℤ))
    {f : BinaryQuadraticForm ℤ} :
    f ∈ posReducedForms D ↔ f ∈ gaussReducedForms (4 * (D : ℤ)) ∧ IsGaussForm f := by
  rw [mem_posReducedForms hnsq, mem_gaussReducedForms]; constructor
  · rintro ⟨hf, hdet, hred⟩
    exact ⟨⟨by rw [← four_mul_gaussDet_eq_discrim hf, hdet],
      ((isPosReduced_iff_isGaussReduced hf).mp hred).1⟩, hf⟩
  · rintro ⟨⟨hdisc, hg⟩, hf⟩
    have hdet : gaussDet f = (D : ℤ) := by have := four_mul_gaussDet_eq_discrim hf; omega
    exact ⟨hf, hdet, (isPosReduced_iff_isGaussReduced hf).mpr ⟨hg, hdet.symm ▸ hnsq⟩⟩

/-! ### Example 1.5: all 32 reduced forms of determinant 79 -/

private def ex15Triples : Finset (ℤ × ℤ × ℤ) :=
  {(1, 8, -15), (2, 7, -15), (3, 7, -10), (3, 8, -5), (5, 7, -6), (5, 8, -3),
   (6, 5, -9), (6, 7, -5), (7, 3, -10), (7, 4, -9), (9, 4, -7), (9, 5, -6),
   (10, 3, -7), (10, 7, -3), (15, 7, -2), (15, 8, -1),
   (-1, 8, 15), (-2, 7, 15), (-3, 7, 10), (-3, 8, 5), (-5, 7, 6), (-5, 8, 3),
   (-6, 5, 9), (-6, 7, 5), (-7, 3, 10), (-7, 4, 9), (-9, 4, 7), (-9, 5, 6),
   (-10, 3, 7), (-10, 7, 3), (-15, 7, 2), (-15, 8, 1)}

/-- The 32 true reduced Gauss forms of determinant `79`. -/
def ex15Forms : Finset (BinaryQuadraticForm ℤ) :=
  {gaussForm 1 8 (-15), gaussForm 2 7 (-15), gaussForm 3 7 (-10), gaussForm 3 8 (-5),
   gaussForm 5 7 (-6), gaussForm 5 8 (-3), gaussForm 6 5 (-9), gaussForm 6 7 (-5),
   gaussForm 7 3 (-10), gaussForm 7 4 (-9), gaussForm 9 4 (-7), gaussForm 9 5 (-6),
   gaussForm 10 3 (-7), gaussForm 10 7 (-3), gaussForm 15 7 (-2), gaussForm 15 8 (-1),
   gaussForm (-1) 8 15, gaussForm (-2) 7 15, gaussForm (-3) 7 10, gaussForm (-3) 8 5,
   gaussForm (-5) 7 6, gaussForm (-5) 8 3, gaussForm (-6) 5 9, gaussForm (-6) 7 5,
   gaussForm (-7) 3 10, gaussForm (-7) 4 9, gaussForm (-9) 4 7, gaussForm (-9) 5 6,
   gaussForm (-10) 3 7, gaussForm (-10) 7 3, gaussForm (-15) 7 2, gaussForm (-15) 8 1}

/-- Definitional formula for `ex15Forms`. -/
theorem ex15Forms_def :
    ex15Forms =
      {gaussForm 1 8 (-15), gaussForm 2 7 (-15), gaussForm 3 7 (-10), gaussForm 3 8 (-5),
       gaussForm 5 7 (-6), gaussForm 5 8 (-3), gaussForm 6 5 (-9), gaussForm 6 7 (-5),
       gaussForm 7 3 (-10), gaussForm 7 4 (-9), gaussForm 9 4 (-7), gaussForm 9 5 (-6),
       gaussForm 10 3 (-7), gaussForm 10 7 (-3), gaussForm 15 7 (-2), gaussForm 15 8 (-1),
       gaussForm (-1) 8 15, gaussForm (-2) 7 15, gaussForm (-3) 7 10, gaussForm (-3) 8 5,
       gaussForm (-5) 7 6, gaussForm (-5) 8 3, gaussForm (-6) 5 9, gaussForm (-6) 7 5,
       gaussForm (-7) 3 10, gaussForm (-7) 4 9, gaussForm (-9) 4 7, gaussForm (-9) 5 6,
       gaussForm (-10) 3 7, gaussForm (-10) 7 3, gaussForm (-15) 7 2, gaussForm (-15) 8 1} := by
  rfl

private theorem ex15Forms_eq_image :
    ex15Forms = ex15Triples.image (fun t ↦ gaussForm t.1 t.2.1 t.2.2) := by
  rw [ex15Forms_def, ex15Triples]; simp only [Finset.image_insert, Finset.image_singleton]

private theorem ex15Triple_inj :
    Function.Injective (fun t : ℤ × ℤ × ℤ ↦ gaussForm t.1 t.2.1 t.2.2) := by
  intro _ _ h; obtain ⟨h1, h2, h3⟩ := gaussForm_inj.mp h; exact Prod.ext h1 (Prod.ext h2 h3)

/-- There are exactly 32 reduced forms of determinant `79`. -/
theorem ex15Forms_card : ex15Forms.card = 32 := by
  rw [ex15Forms_eq_image, Finset.card_image_of_injective _ ex15Triple_inj]; decide

private theorem not_isSquare_79 : ¬ IsSquare (79 : ℤ) := by
  rintro ⟨k, hk⟩
  have h79 : k.natAbs ^ 2 = 79 := by zify; rw [sq_abs, sq, ← hk]
  have hk8 : k.natAbs ≤ 8 := by nlinarith
  interval_cases h : k.natAbs <;> omega

private theorem mem_ex15Triples_pos_of_cond {a b c : ℕ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 8) (ha1 : 1 ≤ a) (ha2 : a ≤ 16)
    (hmul : a * c + b ^ 2 = 79) (hdiff1 : (a : ℤ) - c < 2 * b)
    (hdiff2 : (c : ℤ) - a < 2 * b) : ((a : ℤ), (b : ℤ), -(c : ℤ)) ∈ ex15Triples := by
  have hc_eq : c = (79 - b ^ 2) / a :=
    Nat.eq_div_of_mul_eq_right (Nat.pos_iff_ne_zero.mp ha1) (by omega)
  have hcheck : ∀ b' ∈ Finset.Icc (1 : ℕ) 8, ∀ a' ∈ Finset.Icc (1 : ℕ) 16,
      let c' : ℕ := (79 - b' ^ 2) / a'
      a' * c' + b' ^ 2 = 79 → (a' : ℤ) - (c' : ℤ) < 2 * b' →
      (c' : ℤ) - a' < 2 * b' → ((a' : ℤ), (b' : ℤ), -(c' : ℤ)) ∈ ex15Triples := by decide
  simpa [hc_eq] using hcheck b (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) a (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
    (by rw [← hc_eq]; exact hmul) (by rw [← hc_eq]; exact hdiff1) (by rw [← hc_eq]; exact hdiff2)

private theorem int_sqrt_79 : Int.sqrt 79 = 8 :=
  congrArg Int.ofNat (Nat.eq_sqrt.mpr (by norm_num)).symm

/-- Characterization of all 32 reduced Gauss forms of determinant `79`. -/
theorem mem_ex15Forms_iff {f : BinaryQuadraticForm ℤ} :
    IsGaussForm f ∧ gaussDet f = 79 ∧ IsPosReduced f ↔ f ∈ ex15Forms := by
  rw [ex15Forms_eq_image, Finset.mem_image]; constructor
  · rintro ⟨hf, hdet, hred⟩
    have hb_pos : 0 < gaussB f := (isPosReduced_iff.mp hred).2.2.2.1
    have hb_le : gaussB f ≤ 8 := by
      have := posReduced_b_le_sqrt hred; rwa [hdet, int_sqrt_79] at this
    have hmul : f.a * f.c = gaussB f ^ 2 - 79 := by rw [gaussDet_def] at hdet; linarith
    have hbm : (gaussB f).natAbs ≤ 8 := by zify; rw [abs_of_pos hb_pos]; exact hb_le
    have hb_cast : ((gaussB f).natAbs : ℤ) = gaussB f := by
      rw [← Int.abs_eq_natAbs, abs_of_pos hb_pos]
    have hdiff := abs_lt.mp (posReduced_abs_add_lt hf hred)
    have hpos_mem : ∀ {a c : ℤ}, 0 < a → c < 0 → a * c = gaussB f ^ 2 - 79 →
        a + c < 2 * gaussB f → -(a + c) < 2 * gaussB f → (a, gaussB f, c) ∈ ex15Triples := by
      intro a c ha hc hmul1 h1 h2
      have ha_c : (a.natAbs : ℤ) = a := by rw [← Int.abs_eq_natAbs, abs_of_pos ha]
      have hc_c : (c.natAbs : ℤ) = -c := by rw [← Int.abs_eq_natAbs, abs_of_neg hc]
      have hsq_ac : (a + c) ^ 2 < (2 * gaussB f) ^ 2 := by nlinarith
      have ha_le : a.natAbs ≤ 16 := by
        have : (a.natAbs + c.natAbs) ^ 2 < 316 := by
          zify; rw [abs_of_pos ha, abs_of_neg hc]; nlinarith
        have : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc.ne
        nlinarith
      have hmul_nat : a.natAbs * c.natAbs + (gaussB f).natAbs ^ 2 = 79 := by
        zify; rw [abs_of_pos ha, abs_of_neg hc, abs_of_pos hb_pos]; linarith
      simpa [ha_c, hc_c, hb_cast] using
        mem_ex15Triples_pos_of_cond (Int.natAbs_pos.mpr hb_pos.ne') hbm
          (Int.natAbs_pos.mpr ha.ne') ha_le hmul_nat
          (by rw [ha_c, hc_c, hb_cast]; linarith) (by rw [ha_c, hc_c, hb_cast]; linarith)
    have htri : (f.a, gaussB f, f.c) ∈ ex15Triples := by
      rcases lt_or_gt_of_ne (posReduced_a_ne_zero hred) with ha_neg | ha_pos
      · have hflip : ∀ t ∈ ex15Triples, (-t.1, t.2.1, -t.2.2) ∈ ex15Triples := by decide
        simpa using hflip _ (hpos_mem (by linarith : 0 < -f.a) (by nlinarith : -f.c < 0)
          (by linarith) (by linarith) (by linarith))
      · exact hpos_mem ha_pos (by nlinarith) hmul hdiff.2 (by linarith [hdiff.1])
    exact ⟨(f.a, gaussB f, f.c), htri, gaussForm_reconstruct hf⟩
  · rintro ⟨⟨a, b, c⟩, hmem, rfl⟩
    have hcheck : ∀ t ∈ ex15Triples,
        t.2.1 ^ 2 - t.1 * t.2.2 = 79 ∧ t.1 * t.2.2 < 0 ∧ |t.1 + t.2.2| < 2 * t.2.1 := by decide
    obtain ⟨hdet, hac, habs⟩ := hcheck (a, b, c) hmem
    have hf := isGaussForm_gaussForm a b c
    have hg : (gaussForm a b c).IsGaussReduced := by
      rw [isGaussReduced_iff, gaussForm_a, gaussForm_b, gaussForm_c]; exact ⟨hac, habs⟩
    have hdet' : gaussDet (gaussForm a b c) = 79 := by simpa using hdet
    exact ⟨hf, hdet', (isPosReduced_iff_isGaussReduced hf).mpr ⟨hg, hdet'.symm ▸ not_isSquare_79⟩⟩

/-- `ex15Forms` coincides with `posReducedForms 79`. -/
theorem ex15Forms_eq_posReducedForms : ex15Forms = posReducedForms 79 := by
  ext f; rw [← mem_ex15Forms_iff, mem_posReducedForms not_isSquare_79]; norm_num

/-- The three discarded candidate forms `(13, 1, -6)`, `(14, 3, -5)`, and `(15, 2, -5)` of
determinant `79` are not reduced. -/
theorem ex15_discarded_not_isPosReduced :
    ¬ IsPosReduced (gaussForm 13 1 (-6)) ∧
      ¬ IsPosReduced (gaussForm 14 3 (-5)) ∧
      ¬ IsPosReduced (gaussForm 15 2 (-5)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h
    have hmem : _ ∈ ex15Forms := mem_ex15Forms_iff.mp ⟨isGaussForm_gaussForm _ _ _, by simp, h⟩
    rw [ex15Forms_eq_image, Finset.mem_image] at hmem
    obtain ⟨⟨a, b, c⟩, ht, hteq⟩ := hmem
    rw [gaussForm_inj] at hteq; obtain ⟨rfl, rfl, rfl⟩ := hteq; revert ht; decide

/-! ### Def. 1.9: periodicity and cycles of reduced forms -/

/-- The period of a reduced Gauss form under `TauCeti.BinaryQuadraticForm.reductionStep`. -/
noncomputable def posPeriod (f : BinaryQuadraticForm ℤ) : ℕ :=
  Function.minimalPeriod reductionStep f

/-- Definitional formula for `posPeriod`. -/
theorem posPeriod_def (f : BinaryQuadraticForm ℤ) :
    posPeriod f = Function.minimalPeriod reductionStep f := by rfl

/-- Iterates of `reductionStep` preserve `IsGaussForm`. -/
theorem iterate_reductionStep_isGaussForm {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    ∀ n : ℕ, IsGaussForm (reductionStep^[n] f)
  | 0 => hf
  | n + 1 => Function.iterate_succ_apply' reductionStep n f ▸
      isGaussForm_reductionStep (iterate_reductionStep_isGaussForm hf n)

/-- Iterates of `reductionStep` preserve `gaussDet` on Gauss forms. -/
theorem iterate_reductionStep_gaussDet {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    ∀ n : ℕ, gaussDet (reductionStep^[n] f) = gaussDet f
  | 0 => rfl
  | n + 1 => Function.iterate_succ_apply' reductionStep n f ▸
      (gaussDet_reductionStep (iterate_reductionStep_isGaussForm hf n)).trans
        (iterate_reductionStep_gaussDet hf n)

/-- Iterates of `reductionStep` preserve `IsPosReduced` on Gauss forms. -/
theorem iterate_reductionStep_isPosReduced {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : ∀ n : ℕ, IsPosReduced (reductionStep^[n] f)
  | 0 => hred
  | n + 1 => Function.iterate_succ_apply' reductionStep n f ▸
      (iterate_reductionStep_isPosReduced hf hred n).reductionStep
        (iterate_reductionStep_isGaussForm hf n)

/-- Iterates of `reductionStep` are properly equivalent to `f` when `gaussDet f` is positive
non-square. -/
theorem iterate_reductionStep_isProperlyEquiv {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hpos : 0 < gaussDet f) (hnsq : ¬ IsSquare (gaussDet f)) :
    ∀ n : ℕ, IsProperlyEquiv f (reductionStep^[n] f)
  | 0 => IsProperlyEquiv.refl f
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have hgn := iterate_reductionStep_isGaussForm hf n
    have hdetn := iterate_reductionStep_gaussDet hf n
    have hc := c_ne_zero_of_not_isSquare_discrim
      ((not_isSquare_discrim_iff hgn).mpr (hdetn.symm ▸ hnsq))
    exact (iterate_reductionStep_isProperlyEquiv hf hpos hnsq n).trans
      (gaussB_reductionStep_spec hgn (hdetn.symm ▸ hpos) (hdetn.symm ▸ hnsq) hc).2.2.2.2.2

/-- Iterates of `reductionStep` on a reduced Gauss form match powers of
`TauCeti.BinaryQuadraticForm.reductionPerm`. -/
theorem iterate_reductionStep_eq_reductionPerm (f : BinaryQuadraticForm ℤ)
    [Fact (¬ IsSquare f.discrim)] (hmem : f ∈ gaussReducedForms f.discrim) (n : ℕ) :
    reductionStep^[n] f = ((reductionPerm f.discrim ^ n) ⟨f, hmem⟩ : BinaryQuadraticForm ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply, coe_reductionPerm_apply]

/-- Every iterate `reductionStep^[n] f` lies in the same `reductionPerm` cycle as `f`. -/
theorem iterate_reductionStep_sameCycle (f : BinaryQuadraticForm ℤ)
    [Fact (¬ IsSquare f.discrim)] (hmem : f ∈ gaussReducedForms f.discrim) (n : ℕ) :
    (reductionPerm f.discrim).SameCycle ⟨f, hmem⟩ ((reductionPerm f.discrim ^ n) ⟨f, hmem⟩) :=
  ⟨n, rfl⟩

/-- Every reduced Gauss form returns to itself after finitely many positive steps of
`reductionStep`, proved by finiteness of `gaussReducedForms` and injectivity `reductionStep_injOn`.
-/
theorem exists_pos_iterate_reductionStep_eq {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) : ∃ n > 0, reductionStep^[n] f = f := by
  let S := gaussReducedForms f.discrim
  have hgn := iterate_reductionStep_isGaussForm hf
  have hdet := iterate_reductionStep_gaussDet hf
  have hredn := iterate_reductionStep_isPosReduced hf hred
  have hmaps : ∀ k ∈ Finset.range (S.card + 1), reductionStep^[k] f ∈ S := fun k _ ↦
    mem_gaussReducedForms.mpr
      ⟨by rw [← four_mul_gaussDet_eq_discrim (hgn k), ← four_mul_gaussDet_eq_discrim hf, hdet k],
       ((isPosReduced_iff_isGaussReduced (hgn k)).mp (hredn k)).1⟩
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  wlog hij : i < j generalizing i j
  · exact this j hj i hi hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  have hnsq : ¬ IsSquare f.discrim :=
    (not_isSquare_discrim_iff hf).mpr (isPosReduced_iff.mp hred).2.2.1
  have hmem_red : ∀ k : ℕ,
      (reductionStep^[k] f).IsGaussReduced ∧ ¬ IsSquare (reductionStep^[k] f).discrim :=
    fun k ↦ ⟨((isPosReduced_iff_isGaussReduced (hgn k)).mp (hredn k)).1,
      by rw [← four_mul_gaussDet_eq_discrim (hgn k), hdet k, four_mul_gaussDet_eq_discrim hf]
         exact hnsq⟩
  have hshift : ∀ m : ℕ, m ≤ i → reductionStep^[i - m] f = reductionStep^[j - m] f := by
    intro m hm; induction m with
    | zero => simpa using heq
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      rw [show i - m = (i - (m + 1)) + 1 by omega, show j - m = (j - (m + 1)) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply'] at hprev
      exact reductionStep_injOn (hmem_red _) (hmem_red _) hprev
  have hres := hshift i le_rfl
  rw [Nat.sub_self, Function.iterate_zero_apply] at hres
  exact ⟨j - i, Nat.sub_pos_of_lt hij, hres.symm⟩

/-- The period `posPeriod f` of a reduced Gauss form is strictly positive. -/
theorem posPeriod_pos {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hred : IsPosReduced f) :
    0 < posPeriod f := by
  obtain ⟨n, hn, hper⟩ := exists_pos_iterate_reductionStep_eq hf hred
  exact Function.IsPeriodicPt.minimalPeriod_pos hn hper

/-- Applying `reductionStep` `posPeriod f` times returns to `f`. -/
theorem iterate_posPeriod_reductionStep (f : BinaryQuadraticForm ℤ) :
    reductionStep^[posPeriod f] f = f := Function.iterate_minimalPeriod

/-- The iterates `reductionStep^[i] f` for `0 ≤ i < posPeriod f` are pairwise distinct. -/
theorem iterate_reductionStep_injOn_Iio (f : BinaryQuadraticForm ℤ) :
    Set.InjOn (fun i ↦ reductionStep^[i] f) (Set.Iio (posPeriod f)) :=
  Function.iterate_injOn_Iio_minimalPeriod

/-- Distinct indices below `posPeriod f` yield distinct forms. -/
theorem iterate_reductionStep_ne_of_lt {f : BinaryQuadraticForm ℤ} {i j : ℕ}
    (hij : i < j) (hj : j < posPeriod f) : reductionStep^[i] f ≠ reductionStep^[j] f :=
  fun h ↦ hij.ne ((iterate_reductionStep_injOn_Iio f) (hij.trans hj) hj h)

/-- The finite cycle (period list) of reduced forms starting at `f`. -/
noncomputable def reductionCycle (f : BinaryQuadraticForm ℤ) : List (BinaryQuadraticForm ℤ) :=
  (List.range (posPeriod f)).map (fun i ↦ reductionStep^[i] f)

/-- Definitional formula for `reductionCycle`. -/
theorem reductionCycle_def (f : BinaryQuadraticForm ℤ) :
    reductionCycle f = (List.range (posPeriod f)).map (fun i ↦ reductionStep^[i] f) := by rfl

/-- Length of `reductionCycle f` equals `posPeriod f`. -/
theorem reductionCycle_length (f : BinaryQuadraticForm ℤ) :
    (reductionCycle f).length = posPeriod f := by simp [reductionCycle_def]

/-- All forms in `reductionCycle f` are pairwise distinct. -/
theorem reductionCycle_nodup (f : BinaryQuadraticForm ℤ) : (reductionCycle f).Nodup := by
  rw [reductionCycle_def]
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj ↦ ?_
  rw [List.mem_range] at hi hj; exact iterate_reductionStep_injOn_Iio f hi hj

/-- Every form in `reductionCycle f` is reduced and properly equivalent to `f`. -/
theorem mem_reductionCycle_spec {f g : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hred : IsPosReduced f) (hg : g ∈ reductionCycle f) :
    IsGaussForm g ∧ IsPosReduced g ∧ IsProperlyEquiv f g := by
  rw [reductionCycle_def, List.mem_map] at hg; obtain ⟨i, _, rfl⟩ := hg
  exact ⟨iterate_reductionStep_isGaussForm hf i, iterate_reductionStep_isPosReduced hf hred i,
    iterate_reductionStep_isProperlyEquiv hf (isPosReduced_iff.mp hred).2.1
      (isPosReduced_iff.mp hred).2.2.1 i⟩

/-! ### Example 1.6: the 6-step period of `(3, 8, -5)` -/

/-- The explicit 6-step cycle of `(3, 8, -5)` of determinant `79`. -/
theorem ex16_steps :
    (gaussForm 3 8 (-5)).reductionStep = gaussForm (-5) 7 6 ∧
      (gaussForm (-5) 7 6).reductionStep = gaussForm 6 5 (-9) ∧
      (gaussForm 6 5 (-9)).reductionStep = gaussForm (-9) 4 7 ∧
      (gaussForm (-9) 4 7).reductionStep = gaussForm 7 3 (-10) ∧
      (gaussForm 7 3 (-10)).reductionStep = gaussForm (-10) 7 3 ∧
      (gaussForm (-10) 7 3).reductionStep = gaussForm 3 8 (-5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact reductionStep_gaussForm_of_eq _ _ _ 17 _ _ (by decide) int_sqrt_316 (by decide)
      (by decide)

private theorem ex16_iterates :
    reductionStep^[1] (gaussForm 3 8 (-5)) = gaussForm (-5) 7 6 ∧
      reductionStep^[2] (gaussForm 3 8 (-5)) = gaussForm 6 5 (-9) ∧
      reductionStep^[3] (gaussForm 3 8 (-5)) = gaussForm (-9) 4 7 ∧
      reductionStep^[4] (gaussForm 3 8 (-5)) = gaussForm 7 3 (-10) ∧
      reductionStep^[5] (gaussForm 3 8 (-5)) = gaussForm (-10) 7 3 ∧
      reductionStep^[6] (gaussForm 3 8 (-5)) = gaussForm 3 8 (-5) := by
  let f := gaussForm 3 8 (-5)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := ex16_steps
  have h1 : reductionStep^[1] f = gaussForm (-5) 7 6 := by simpa [f] using s1
  have h2 : reductionStep^[2] f = gaussForm 6 5 (-9) := by rw [Function.iterate_succ_apply', h1, s2]
  have h3 : reductionStep^[3] f = gaussForm (-9) 4 7 := by rw [Function.iterate_succ_apply', h2, s3]
  have h4 : reductionStep^[4] f = gaussForm 7 3 (-10) := by
    rw [Function.iterate_succ_apply', h3, s4]
  have h5 : reductionStep^[5] f = gaussForm (-10) 7 3 := by
    rw [Function.iterate_succ_apply', h4, s5]
  exact ⟨h1, h2, h3, h4, h5, by rw [Function.iterate_succ_apply', h5, s6]⟩

/-- The form `(3, 8, -5)` is reduced and has period `6`. -/
theorem ex16_posPeriod :
    IsPosReduced (gaussForm 3 8 (-5)) ∧ posPeriod (gaussForm 3 8 (-5)) = 6 := by
  have hred : IsPosReduced (gaussForm 3 8 (-5)) :=
    (mem_ex15Forms_iff.mpr (by rw [ex15Forms_def]; simp)).2.2
  obtain ⟨s1, _⟩ := ex16_steps
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := ex16_iterates
  have hpos := posPeriod_pos (isGaussForm_gaussForm 3 8 (-5)) hred
  have hle : posPeriod (gaussForm 3 8 (-5)) ≤ 6 :=
    Function.IsPeriodicPt.minimalPeriod_le (by norm_num) h6
  have hne : ∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      reductionStep^[k] (gaussForm 3 8 (-5)) ≠ gaussForm 3 8 (-5) := by
    intro k hk; fin_cases hk <;> simp [s1, h2, h3, h4, h5]
  have hge : 6 ≤ posPeriod (gaussForm 3 8 (-5)) := by
    by_contra! hlt
    exact hne _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (iterate_posPeriod_reductionStep _)
  exact ⟨hred, by omega⟩

/-- The explicit 6-element period list `reductionCycle (gaussForm 3 8 (-5))`. -/
theorem ex16_reductionCycle :
    reductionCycle (gaussForm 3 8 (-5)) =
      [gaussForm 3 8 (-5), gaussForm (-5) 7 6, gaussForm 6 5 (-9),
       gaussForm (-9) 4 7, gaussForm 7 3 (-10), gaussForm (-10) 7 3] := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := ex16_iterates
  rw [reductionCycle_def, ex16_posPeriod.2]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5]; simp

end Papers.arxiv_2103_17036
