module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Yumi Yamada, "The
   distribution of roots of Ehrhart polynomials for the dual of root polytopes of type C",
   arXiv:2105.11677, https://arxiv.org/abs/2105.11677, DOI:
   https://doi.org/10.1007/s00373-023-02679-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.ComplexLine
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Power-Sum Root Distribution and Critical-Line Interlacing

Develops the root-location and complex-line interlacing theory for the shifted power-sum
polynomials `shiftedPowerSumPoly d = (X + 1) ^ d + X ^ d` and the shifted power-difference
polynomials `shiftedPowerDiffPoly d = (X + 1) ^ (d + 1) - X ^ (d + 1)` over `ℝ[X]` in
`namespace Papers.arxiv_2105_11677`.

Every complex root of `(X + 1) ^ d + X ^ d` (`d ≥ 1`) is parameterized explicitly on the
critical line `Re(z) = -1 / 2` by `z = -1 / 2 + cotHalf (oddPiAngle d m) * I` (`m : Fin d`),
where `cotHalf θ = sin θ / (2 * (1 - cos θ))` is strictly decreasing on `(0, 2π)` with negative
derivative `(cos θ - 1) / (2 * (1 - cos θ) ^ 2)`. Combining this strict monotonicity with the
interlacing of odd-multiple angles `(2m + 1)π / d` establishes that
`((shiftedPowerSumPoly d).map Complex.ofRealHom)` forms a complex-line interlacing sequence along
any parameterization of `Re(z) = -1 / 2`.

## Main declarations

- Shifted power-sum and power-difference polynomials: `shiftedPowerSumPoly`,
  `shiftedPowerSumPoly_def`, `eval_shiftedPowerSumPoly`, `natDegree_shiftedPowerSumPoly`,
  `leadingCoeff_shiftedPowerSumPoly`, `shiftedPowerSumPoly_ne_zero`, `shiftedPowerDiffPoly`,
  `shiftedPowerDiffPoly_def`, `eval_shiftedPowerDiffPoly`, `shiftedPowerDiffPoly_ne_zero`
- Half-cotangent calculus on `(0, 2π)`: `cotHalf`, `cotHalf_def`,
  `one_sub_cos_pos_of_mem_Ioo`, `hasDerivAt_cotHalf`, `deriv_cotHalf_neg`, `strictAntiOn_cotHalf`
- Angle parameterization and explicit roots: `oddPiAngle`, `oddPiAngle_def`,
  `oddPiAngle_mem_Ioo`, `strictMono_oddPiAngle`, `oddPiAngle_succ_lt`, `oddPiAngle_lt_succ`,
  `isRoot_shiftedPowerSumPoly_cotHalf`, `isRoot_shiftedPowerSumPoly_iff`,
  `re_eq_neg_half_of_isRoot_shiftedPowerSumPoly`,
  `re_eq_neg_half_of_isRoot_shiftedPowerDiffPoly`
- Critical-line interlacing: `isLineInterlacedBy_shiftedPowerSumPoly`,
  `isLineInterlacingSeq_shiftedPowerSumPoly`,
  `isLineInterlacingSeq_shiftedPowerSumPoly_of_complexLine_eq`

## Source correspondence

- `main.tex` (`arXiv:2105.11677`):
  - Section 1 (`lines 121–123`, `146–149`): canonical-line root location for `(k + 1) ^ (d + 1)
    - k ^ (d + 1)` (`re_eq_neg_half_of_isRoot_shiftedPowerDiffPoly`) and `(k + 1) ^ d + k ^ d`
    (`re_eq_neg_half_of_isRoot_shiftedPowerSumPoly`) together with the interlacing property
    (`isLineInterlacingSeq_shiftedPowerSumPoly`);
  - Section 3 (`\label{sec:proof2}`, `lines 597–630`):
    - Explicit roots `-1/2 + sin θ / (2(1 - cos θ)) · i` at `θ = (2k - 1)π/d` (`cotHalf`,
      `oddPiAngle`, `isRoot_shiftedPowerSumPoly_cotHalf`, `isRoot_shiftedPowerSumPoly_iff`),
    - Derivative `(cos θ - 1) / (2(1 - cos θ)^2) < 0` on `(0, 2π)` (`hasDerivAt_cotHalf`,
      `deriv_cotHalf_neg`, `strictAntiOn_cotHalf`),
    - Angle interlacing `(2m + 1)π/(d + 1) < (2m + 1)π/d < (2m + 3)π/(d + 1)`
      (`oddPiAngle_succ_lt`, `oddPiAngle_lt_succ`),
    - Interlacing along `Re(z) = -1 / 2` (`isLineInterlacedBy_shiftedPowerSumPoly`,
      `isLineInterlacingSeq_shiftedPowerSumPoly`,
      `isLineInterlacingSeq_shiftedPowerSumPoly_of_complexLine_eq`).

## Formalization Notes

None. Note that `oddPiAngle d m` uses zero-based `m : Fin d` (`(2m + 1)π/d`), matching the
source's one-based `k = 1, ..., d` (`(2k - 1)π/d`), and the algebraic root verification proves
`1 - cos θ > 0` on `(0, 2π)` and avoids division by `z + 1` or `1 - e^{iθ}`.
-/

@[expose] public section

namespace Papers.arxiv_2105_11677

open Polynomial

/-! ### Shifted power-sum and power-difference polynomials -/

section ShiftedPowerPolys

/-- The shifted power-sum polynomial `(X + 1) ^ d + X ^ d` over `ℝ[X]`. -/
noncomputable def shiftedPowerSumPoly (d : ℕ) : ℝ[X] := (X + 1) ^ d + X ^ d

/-- Definitional unfolding of `shiftedPowerSumPoly`. -/
lemma shiftedPowerSumPoly_def (d : ℕ) :
    shiftedPowerSumPoly d = (X + 1) ^ d + X ^ d := rfl

/-- Evaluation formula for `shiftedPowerSumPoly d` on `ℝ`. -/
@[simp] lemma eval_shiftedPowerSumPoly (d : ℕ) (x : ℝ) :
    (shiftedPowerSumPoly d).eval x = (x + 1) ^ d + x ^ d := by
  simp [shiftedPowerSumPoly_def]

private lemma X_add_one_pow_natDegree (d : ℕ) : ((X + 1 : ℝ[X]) ^ d).natDegree = d := by
  have hm : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  rw [hm.natDegree_pow, show (X + 1 : ℝ[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

private lemma X_add_one_pow_coeff_self (d : ℕ) : ((X + 1 : ℝ[X]) ^ d).coeff d = 1 := by
  have hm : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  nth_rw 2 [← X_add_one_pow_natDegree d]
  exact (hm.pow d).leadingCoeff

private lemma coeff_self_shiftedPowerSumPoly (d : ℕ) :
    (shiftedPowerSumPoly d).coeff d = 2 := by
  rw [shiftedPowerSumPoly_def, coeff_add, X_add_one_pow_coeff_self, coeff_X_pow_self]
  norm_num

/-- For every `d : ℕ`, `shiftedPowerSumPoly d` has degree `d`. -/
theorem natDegree_shiftedPowerSumPoly (d : ℕ) : (shiftedPowerSumPoly d).natDegree = d := by
  apply le_antisymm
  · rw [shiftedPowerSumPoly_def]
    exact (natDegree_add_le _ _).trans
      (max_le (X_add_one_pow_natDegree d).le (natDegree_X_pow_le d))
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_self_shiftedPowerSumPoly]
    norm_num

/-- For `d ≥ 1`, `shiftedPowerSumPoly d` has leading coefficient `2`. -/
theorem leadingCoeff_shiftedPowerSumPoly {d : ℕ} (hd : 1 ≤ d) :
    (shiftedPowerSumPoly d).leadingCoeff = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [leadingCoeff, natDegree_shiftedPowerSumPoly, coeff_self_shiftedPowerSumPoly]

/-- For every `d : ℕ`, `shiftedPowerSumPoly d` is nonzero. -/
theorem shiftedPowerSumPoly_ne_zero (d : ℕ) : shiftedPowerSumPoly d ≠ 0 := by
  intro h0
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff d) h0
  rw [coeff_self_shiftedPowerSumPoly, coeff_zero] at h
  norm_num at h

/-- The shifted power-difference polynomial `(X + 1) ^ (d + 1) - X ^ (d + 1)` over `ℝ[X]`. -/
noncomputable def shiftedPowerDiffPoly (d : ℕ) : ℝ[X] :=
  (X + 1) ^ (d + 1) - X ^ (d + 1)

/-- Definitional unfolding of `shiftedPowerDiffPoly`. -/
lemma shiftedPowerDiffPoly_def (d : ℕ) :
    shiftedPowerDiffPoly d = (X + 1) ^ (d + 1) - X ^ (d + 1) := rfl

/-- Evaluation formula for `shiftedPowerDiffPoly d` on `ℝ`. -/
@[simp] lemma eval_shiftedPowerDiffPoly (d : ℕ) (x : ℝ) :
    (shiftedPowerDiffPoly d).eval x = (x + 1) ^ (d + 1) - x ^ (d + 1) := by
  simp [shiftedPowerDiffPoly_def]

/-- For every `d : ℕ`, `shiftedPowerDiffPoly d` is nonzero. -/
theorem shiftedPowerDiffPoly_ne_zero (d : ℕ) : shiftedPowerDiffPoly d ≠ 0 := by
  intro h0
  have h := congrArg (eval 0) h0
  simp at h

end ShiftedPowerPolys

/-! ### Half-cotangent imaginary-part function and calculus on `(0, 2π)` -/

section CotHalfCalculus

/-- Half-cotangent imaginary-part function `θ ↦ sin θ / (2 * (1 - cos θ))` (equal to
`(1 / 2) * cot (θ / 2)` on `(0, 2π)`). -/
noncomputable def cotHalf (θ : ℝ) : ℝ := Real.sin θ / (2 * (1 - Real.cos θ))

/-- Definitional unfolding of `cotHalf`. -/
lemma cotHalf_def (θ : ℝ) :
    cotHalf θ = Real.sin θ / (2 * (1 - Real.cos θ)) := rfl

/-- For `θ ∈ (0, 2π)`, `1 - cos θ` is strictly positive. -/
theorem one_sub_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos θ := by
  have hlt : Real.cos θ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one θ) fun heq ↦ ?_
    have hneg : -(2 * Real.pi) < θ := by linarith [hθ.1, Real.pi_pos]
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hneg hθ.2).mp heq
    linarith [hθ.1]
  linarith

/-- On `(0, 2π)`, `cotHalf` has derivative `(cos θ - 1) / (2 * (1 - cos θ) ^ 2)`. -/
theorem hasDerivAt_cotHalf {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt cotHalf ((Real.cos θ - 1) / (2 * (1 - Real.cos θ) ^ 2)) θ := by
  have hpos : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_mem_Ioo hθ
  have hden_ne : 2 * (1 - Real.cos θ) ≠ 0 := by positivity
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 - Real.cos x)) (2 * Real.sin θ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (Real.sin θ) θ := by
      simpa [sub_eq_add_neg] using ((Real.hasDerivAt_cos θ).neg).const_add (1 : ℝ)
    simpa using h1.const_mul (2 : ℝ)
  have hdiv := (Real.hasDerivAt_sin θ).div hden hden_ne
  have hval : (Real.cos θ * (2 * (1 - Real.cos θ)) - Real.sin θ * (2 * Real.sin θ)) /
      (2 * (1 - Real.cos θ)) ^ 2 =
      (Real.cos θ - 1) / (2 * (1 - Real.cos θ) ^ 2) := by
    have hsq := Real.sin_sq_add_cos_sq θ
    field_simp
    linarith
  have hfun : cotHalf = fun x : ℝ ↦ Real.sin x / (2 * (1 - Real.cos x)) := by
    ext x
    exact cotHalf_def x
  rw [hfun, ← hval]
  exact hdiv

/-- For every `θ ∈ (0, 2π)`, the derivative expression of `cotHalf` at `θ` is strictly negative.
-/
theorem deriv_cotHalf_neg {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    (Real.cos θ - 1) / (2 * (1 - Real.cos θ) ^ 2) < 0 := by
  have hpos : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_mem_Ioo hθ
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `cotHalf` is strictly antitone on the open interval `(0, 2π)`. -/
theorem strictAntiOn_cotHalf : StrictAntiOn cotHalf (Set.Ioo 0 (2 * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * Real.pi)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_cotHalf hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_cotHalf hx).deriv]
    exact deriv_cotHalf_neg hx

end CotHalfCalculus

/-! ### Odd-multiple angles and explicit roots of `(X + 1) ^ d + X ^ d` -/

section OddPiAnglesAndRoots

/-- The `m`-th odd-multiple angle `(2m + 1)π / d` for `m : Fin d`. -/
noncomputable def oddPiAngle (d : ℕ) (m : Fin d) : ℝ :=
  (2 * (m.val : ℝ) + 1) / (d : ℝ) * Real.pi

/-- Definitional unfolding of `oddPiAngle`. -/
lemma oddPiAngle_def (d : ℕ) (m : Fin d) :
    oddPiAngle d m = (2 * (m.val : ℝ) + 1) / (d : ℝ) * Real.pi := rfl

/-- Every odd-multiple angle `oddPiAngle d m` lies in `(0, 2π)`. -/
theorem oddPiAngle_mem_Ioo {d : ℕ} (m : Fin d) :
    oddPiAngle d m ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt
    exact Nat.cast_pos.mpr this
  have hm_lt : (m.val : ℝ) + 1 ≤ (d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt m.isLt
  rw [oddPiAngle_def, Set.mem_Ioo]
  refine ⟨by positivity, ?_⟩
  have hnum : 2 * (m.val : ℝ) + 1 < 2 * (d : ℝ) := by linarith
  have hdiv : (2 * (m.val : ℝ) + 1) / (d : ℝ) < 2 := (div_lt_iff₀ hd_pos).mpr hnum
  nlinarith [Real.pi_pos]

/-- For each `d : ℕ`, `m ↦ oddPiAngle d m` is strictly increasing on `Fin d`. -/
theorem strictMono_oddPiAngle (d : ℕ) : StrictMono (oddPiAngle d) := by
  intro i j hij
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    exact Nat.cast_pos.mpr this
  have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  rw [oddPiAngle_def, oddPiAngle_def]
  have hdiv : (2 * (i.val : ℝ) + 1) / (d : ℝ) < (2 * (j.val : ℝ) + 1) / (d : ℝ) := by
    exact div_lt_div_of_pos_right (by linarith) hd_pos
  exact mul_lt_mul_of_pos_right hdiv Real.pi_pos

/-- Left angle-interlacing inequality: `(2m + 1)π / (d + 1) < (2m + 1)π / d` for `m < d`. -/
theorem oddPiAngle_succ_lt {d m : ℕ} (hm : m < d) :
    oddPiAngle (d + 1) ⟨m, by omega⟩ < oddPiAngle d ⟨m, hm⟩ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hm)
  rw [oddPiAngle_def, oddPiAngle_def]
  simp only [Nat.cast_add, Nat.cast_one]
  refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
  exact div_lt_div_of_pos_left (by positivity) hd_pos (by linarith)

/-- Right angle-interlacing inequality: `(2m + 1)π / d < (2m + 3)π / (d + 1)` for `m < d`. -/
theorem oddPiAngle_lt_succ {d m : ℕ} (hm : m < d) :
    oddPiAngle d ⟨m, hm⟩ < oddPiAngle (d + 1) ⟨m + 1, by omega⟩ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hm)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hm1_le : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  rw [oddPiAngle_def, oddPiAngle_def]
  simp only [Nat.cast_add, Nat.cast_one]
  refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
  rw [div_lt_div_iff₀ hd_pos hd1_pos]
  nlinarith

private lemma eval_map_shiftedPowerSumPoly (d : ℕ) (z : ℂ) :
    ((shiftedPowerSumPoly d).map Complex.ofRealHom).eval z = (z + 1) ^ d + z ^ d := by
  simp only [shiftedPowerSumPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one]

private lemma eval_map_shiftedPowerDiffPoly (d : ℕ) (z : ℂ) :
    ((shiftedPowerDiffPoly d).map Complex.ofRealHom).eval z = (z + 1) ^ (d + 1) - z ^ (d + 1) := by
  simp only [shiftedPowerDiffPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, eval_sub, eval_pow, eval_add, eval_X, eval_one]

/-- Each point `-1 / 2 + cotHalf (oddPiAngle d m) * I` (`m : Fin d`) is a complex root of
`shiftedPowerSumPoly d`. -/
theorem isRoot_shiftedPowerSumPoly_cotHalf {d : ℕ} (m : Fin d) :
    ((shiftedPowerSumPoly d).map Complex.ofRealHom).IsRoot
      ((-1 / 2 : ℂ) + (cotHalf (oddPiAngle d m) : ℂ) * Complex.I) := by
  set θ : ℝ := oddPiAngle d m
  set r : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set z : ℂ := (-1 / 2 : ℂ) + (cotHalf θ : ℂ) * Complex.I
  have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) := oddPiAngle_mem_Ioo m
  have hcos_ne : 1 - Real.cos θ ≠ 0 := (one_sub_cos_pos_of_mem_Ioo hθ_mem).ne'
  have hr_eq : r = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp only [r, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hd_ne : (d : ℝ) ≠ 0 := by
    have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt
    exact Nat.cast_ne_zero.mpr hd_pos.ne'
  have hr_pow : r ^ d = -1 := by
    rw [show r ^ d = Complex.exp ((d : ℕ) * ((θ : ℂ) * Complex.I)) by
      simpa [r] using (Complex.exp_nat_mul ((θ : ℂ) * Complex.I) d).symm]
    have hmul : (d : ℝ) * θ = (m.val : ℝ) * (2 * Real.pi) + Real.pi := by
      dsimp only [θ]
      rw [oddPiAngle_def]
      field_simp
    have hexp : (d : ℕ) * ((θ : ℂ) * Complex.I) =
        (m.val : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
      calc
        (d : ℕ) * ((θ : ℂ) * Complex.I) = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        _ = (((m.val : ℝ) * (2 * Real.pi) + Real.pi : ℝ) : ℂ) * Complex.I := by rw [hmul]
        _ = (m.val : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have hr_re : r.re = Real.cos θ := by
    rw [hr_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hr_im : r.im = Real.sin θ := by
    rw [hr_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hz1_re : (z + 1).re = 1 / 2 := by simp [z]; norm_num
  have hz1_im : (z + 1).im = cotHalf θ := by simp [z]
  have hz_eq : z = r * (z + 1) := by
    apply Complex.ext
    · have hz_re : z.re = -1 / 2 := by simp [z]
      rw [hz_re, Complex.mul_re, hr_re, hr_im, hz1_re, hz1_im, cotHalf_def]
      have hsq := Real.sin_sq_add_cos_sq θ
      field_simp
      linarith
    · have hz_im : z.im = cotHalf θ := by simp [z]
      rw [hz_im, Complex.mul_im, hr_re, hr_im, hz1_re, hz1_im, cotHalf_def]
      field_simp
      ring
  rw [IsRoot.def, eval_map_shiftedPowerSumPoly]
  calc
    (z + 1) ^ d + z ^ d = (z + 1) ^ d + (r * (z + 1)) ^ d := by rw [← hz_eq]
    _ = (1 + r ^ d) * (z + 1) ^ d := by rw [mul_pow]; ring
    _ = 0 := by rw [hr_pow]; ring

/-- For `d ≥ 1`, a complex number `z` is a root of `shiftedPowerSumPoly d` if and only if it is
of the form `-1 / 2 + cotHalf (oddPiAngle d m) * I` for some `m : Fin d`. -/
theorem isRoot_shiftedPowerSumPoly_iff {d : ℕ} (hd : 1 ≤ d) {z : ℂ} :
    ((shiftedPowerSumPoly d).map Complex.ofRealHom).IsRoot z ↔
      ∃ m : Fin d, z = (-1 / 2 : ℂ) + (cotHalf (oddPiAngle d m) : ℂ) * Complex.I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨fun hz ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ isRoot_shiftedPowerSumPoly_cotHalf m⟩
  set P : ℂ[X] := (shiftedPowerSumPoly (k + 1)).map Complex.ofRealHom
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (shiftedPowerSumPoly_ne_zero (k + 1))
  have hPdeg : P.natDegree = k + 1 := by
    rw [natDegree_map, natDegree_shiftedPowerSumPoly]
  set φ : Fin (k + 1) → ℂ :=
    fun m ↦ (-1 / 2 : ℂ) + (cotHalf (oddPiAngle (k + 1) m) : ℂ) * Complex.I
  have hφ_inj : Function.Injective φ := fun m₁ m₂ heq ↦ by
    have him : cotHalf (oddPiAngle (k + 1) m₁) = cotHalf (oddPiAngle (k + 1) m₂) := by
      have := congrArg Complex.im heq
      simpa [φ] using this
    exact (strictMono_oddPiAngle (k + 1)).injective
      (strictAntiOn_cotHalf.injOn (oddPiAngle_mem_Ioo m₁) (oddPiAngle_mem_Ioo m₂) him)
  have hsub : Finset.univ.image φ ⊆ P.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
    exact Multiset.mem_toFinset.mpr
      ((mem_roots hP0).mpr (isRoot_shiftedPowerSumPoly_cotHalf m))
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image φ).card := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
    exact (Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans_eq hPdeg)
  have heq_set : Finset.univ.image φ = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hz_mem : z ∈ Finset.univ.image φ := by
    rw [heq_set]
    exact Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr hz)
  rcases Finset.mem_image.mp hz_mem with ⟨m, _, hm⟩
  exact ⟨m, hm.symm⟩

private lemma re_eq_neg_half_of_norm_add_one_pow_eq {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hpow : ‖z + 1‖ ^ n = ‖z‖ ^ n) : z.re = -1 / 2 := by
  have hnorm : ‖z + 1‖ = ‖z‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).mp hpow
  have hsq : Complex.normSq (z + 1) = Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero] at hsq
  linarith

/-- Every complex root of `shiftedPowerSumPoly d` has real part `-1 / 2`. -/
theorem re_eq_neg_half_of_isRoot_shiftedPowerSumPoly {d : ℕ} {z : ℂ}
    (hz : ((shiftedPowerSumPoly d).map Complex.ofRealHom).IsRoot z) :
    z.re = -1 / 2 := by
  rw [IsRoot.def, eval_map_shiftedPowerSumPoly] at hz
  cases d with
  | zero =>
    simp at hz
  | succ k =>
    have hpow : (z + 1) ^ (k + 1) = -(z ^ (k + 1)) := eq_neg_of_add_eq_zero_left hz
    have hnorm : ‖z + 1‖ ^ (k + 1) = ‖z‖ ^ (k + 1) := by
      calc
        ‖z + 1‖ ^ (k + 1) = ‖(z + 1) ^ (k + 1)‖ := (norm_pow _ _).symm
        _ = ‖-(z ^ (k + 1))‖ := by rw [hpow]
        _ = ‖z ^ (k + 1)‖ := norm_neg _
        _ = ‖z‖ ^ (k + 1) := norm_pow _ _
    exact re_eq_neg_half_of_norm_add_one_pow_eq (Nat.succ_ne_zero k) hnorm

/-- Every complex root of `shiftedPowerDiffPoly d` has real part `-1 / 2`. -/
theorem re_eq_neg_half_of_isRoot_shiftedPowerDiffPoly (d : ℕ) {z : ℂ}
    (hz : ((shiftedPowerDiffPoly d).map Complex.ofRealHom).IsRoot z) :
    z.re = -1 / 2 := by
  rw [IsRoot.def, eval_map_shiftedPowerDiffPoly] at hz
  have hpow : (z + 1) ^ (d + 1) = z ^ (d + 1) := sub_eq_zero.mp hz
  have hnorm : ‖z + 1‖ ^ (d + 1) = ‖z‖ ^ (d + 1) := by
    calc
      ‖z + 1‖ ^ (d + 1) = ‖(z + 1) ^ (d + 1)‖ := (norm_pow _ _).symm
      _ = ‖z ^ (d + 1)‖ := by rw [hpow]
      _ = ‖z‖ ^ (d + 1) := norm_pow _ _
  exact re_eq_neg_half_of_norm_add_one_pow_eq (Nat.succ_ne_zero d) hnorm

end OddPiAnglesAndRoots

/-! ### Complex-line interlacing along `Re(z) = -1 / 2` -/

section PowerSumInterlacing

/-- For every `d ≥ 1`, `shiftedPowerSumPoly (d + 1)` is interlaced along the canonical line
`complexLine (-1 / 2) Complex.I` by `shiftedPowerSumPoly d`. -/
theorem isLineInterlacedBy_shiftedPowerSumPoly {d : ℕ} (hd : 1 ≤ d) :
    IsLineInterlacedBy (-1 / 2) Complex.I
      ((shiftedPowerSumPoly (d + 1)).map Complex.ofRealHom)
      ((shiftedPowerSumPoly d).map Complex.ofRealHom) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set f : ℂ[X] := (shiftedPowerSumPoly (k + 1 + 1)).map Complex.ofRealHom
  set g : ℂ[X] := (shiftedPowerSumPoly (k + 1)).map Complex.ofRealHom
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (shiftedPowerSumPoly_ne_zero (k + 1 + 1))
  have hg0 : g ≠ 0 := Polynomial.map_ne_zero (shiftedPowerSumPoly_ne_zero (k + 1))
  have hf_deg : f.natDegree = k + 1 + 1 := by
    rw [natDegree_map, natDegree_shiftedPowerSumPoly]
  have hg_deg : g.natDegree = k + 1 := by
    rw [natDegree_map, natDegree_shiftedPowerSumPoly]
  let t : Fin (g.natDegree + 1) → ℝ :=
    fun i ↦ cotHalf (oddPiAngle (k + 1 + 1) ⟨i.val, by omega⟩)
  let s : Fin g.natDegree → ℝ := fun j ↦ cotHalf (oddPiAngle (k + 1) ⟨j.val, by omega⟩)
  have ht : StrictAnti t := fun i₁ i₂ hij ↦
    strictAntiOn_cotHalf (oddPiAngle_mem_Ioo _) (oddPiAngle_mem_Ioo _)
      (strictMono_oddPiAngle (k + 1 + 1) hij)
  have hs : StrictAnti s := fun j₁ j₂ hij ↦
    strictAntiOn_cotHalf (oddPiAngle_mem_Ioo _) (oddPiAngle_mem_Ioo _)
      (strictMono_oddPiAngle (k + 1) hij)
  refine isLineInterlacedBy_of_strictAnti Complex.I_ne_zero hf0 hg0 (by rw [hf_deg, hg_deg])
    ht hs (fun i ↦ isRoot_shiftedPowerSumPoly_cotHalf ⟨i.val, by omega⟩)
    (fun j ↦ isRoot_shiftedPowerSumPoly_cotHalf ⟨j.val, by omega⟩) fun i hi ↦ ?_
  have hi' : i < k + 1 := hg_deg ▸ hi
  refine ⟨?_, ?_⟩
  · exact (strictAntiOn_cotHalf (oddPiAngle_mem_Ioo _) (oddPiAngle_mem_Ioo _)
      (oddPiAngle_lt_succ hi')).le
  · exact (strictAntiOn_cotHalf (oddPiAngle_mem_Ioo _) (oddPiAngle_mem_Ioo _)
      (oddPiAngle_succ_lt hi')).le

/-- The sequence `d ↦ (shiftedPowerSumPoly d).map Complex.ofRealHom` is a complex-line
interlacing sequence along `complexLine (-1 / 2) Complex.I`. -/
theorem isLineInterlacingSeq_shiftedPowerSumPoly :
    IsLineInterlacingSeq (-1 / 2) Complex.I
      (fun d ↦ (shiftedPowerSumPoly d).map Complex.ofRealHom) :=
  isLineInterlacingSeq_of_succ
    (by rw [natDegree_map, natDegree_shiftedPowerSumPoly])
    fun _ hd ↦ isLineInterlacedBy_shiftedPowerSumPoly hd

/-- The sequence `d ↦ (shiftedPowerSumPoly d).map Complex.ofRealHom` is a complex-line
interlacing sequence along every affine parameterization `complexLine β γ` (`γ ≠ 0`) of the
canonical line `{z : ℂ | z.re = -1 / 2}`. -/
theorem isLineInterlacingSeq_shiftedPowerSumPoly_of_complexLine_eq
    {β γ : ℂ} (hγ : γ ≠ 0) (hL : complexLine β γ = {z : ℂ | z.re = -1 / 2}) :
    IsLineInterlacingSeq β γ (fun d ↦ (shiftedPowerSumPoly d).map Complex.ofRealHom) := by
  have hβ_re : β.re = -1 / 2 := by
    have hmem : β ∈ complexLine β γ := self_mem_complexLine β γ
    rwa [hL] at hmem
  have hγ_re : γ.re = 0 := by
    have hmem : β + (1 : ℝ) * γ ∈ complexLine β γ := add_real_mul_mem_complexLine β γ 1
    rw [hL] at hmem
    change (β + (1 : ℝ) * γ).re = -1 / 2 at hmem
    simpa [hβ_re] using hmem
  have hγ_im : γ.im ≠ 0 := by
    intro him
    exact hγ (Complex.ext (by simp [hγ_re]) (by simp [him]))
  have hβ_eq : (-1 / 2 : ℂ) + (β.im : ℂ) * Complex.I = β :=
    Complex.ext (by simp [hβ_re]) (by simp)
  have hγ_eq : (γ.im : ℂ) * Complex.I = γ :=
    Complex.ext (by simp [hγ_re]) (by simp)
  rw [← hβ_eq, ← hγ_eq]
  exact (isLineInterlacingSeq_smul_dir hγ_im).mpr
    (isLineInterlacingSeq_shift.mpr isLineInterlacingSeq_shiftedPowerSumPoly)

end PowerSumInterlacing

end Papers.arxiv_2105_11677
