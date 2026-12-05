module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.TransferMatrix
public import Papers.arxiv_2106_12069.DispersionBands
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Chebyshev Recurrence Formulas and Out-of-Band Exponential Decay

Chebyshev polynomial representations of uniform-field transfer recurrences `recurF`, `recurG`, and
`charDenom`, out-of-band exponential divergence, uniform inverse-quadratic domination, and
dominated convergence to zero outside the bulk dispersion bands, under standard Lean axioms.

## Main declarations

- `halfBulkTrace`, `fixedAlpha`, `fixedBeta`, `freeAlpha`, `freeBeta`.
- `uniform_fixed_recurF_eq_chebyshevU`, `uniform_fixed_recurG_eq_chebyshevU`,
  `uniform_fixed_recurG_eq_recurF_pred`, `uniform_fixed_recurF_bandFreq`,
  `uniform_fixed_recurG_bandFreq`, `uniform_fixed_charDenom_bandFreq`,
  `uniform_fixed_charDenom_bandFreq_unit`.
- `uniform_free_recurG_eq_chebyshevU`, `uniform_free_recurF_eq_chebyshevU`,
  `uniform_free_recurG_pred_eq_chebyshevU`, `uniform_free_recurG_last_eq_chebyshevU`,
  `uniform_free_recurF_pred_eq_recurG_last`, `uniform_free_recurF_last_eq_chebyshevU`,
  `uniform_free_recurF_last_bandFreq`, `uniform_free_recurG_pred_bandFreq`,
  `uniform_free_recurG_last_bandFreq`, `uniform_free_charDenom_bandFreq`,
  `uniform_free_charDenom_bandFreq_unit`.
- `chebyshevU_eval_diff_ge`, `chebyshevU_eval_ge_two_mul`, `chebyshevU_eval_ge_rpow`,
  `abs_chebyshevU_eval_ge_rpow`, `mem_band_Ioo_iff_abs_halfBulkTrace_lt`, `mem_outOfBand_iff`,
  `one_lt_abs_halfBulkTrace_of_notMem_Icc`.
- `exists_exp_lower_bound_charDenom`, `tendsto_out_of_band_charDenom_inv_sq`,
  `exists_outOfBand_uniform_bound`, `continuous_charDenom`,
  `tendsto_integral_outOfBand_charDenom_inv_sq`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`, Section 4): `\eqref{eq:defq}`, `\eqref{eq:fl}`,
`\eqref{eq:F_N0}`
(`halfBulkTrace`, `uniform_fixed_*`); free-BC Chebyshev formulas (lines 627–638:
`uniform_free_*`); out-of-band exponential attenuation (line 524:
`exists_exp_lower_bound_charDenom`, `tendsto_out_of_band_charDenom_inv_sq`,
`exists_outOfBand_uniform_bound`, `tendsto_integral_outOfBand_charDenom_inv_sq`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open Polynomial.Chebyshev
open PaperLib.Polynomial.Chebyshev (U_real_cos_eq_div)
open scoped Topology

namespace Papers.arxiv_2106_12069

/-! ### 1. Uniform-Field Chebyshev `Polynomial.Chebyshev.U` Formulas -/

/-- Half-trace `x_s(ω) = 1 - (m ω^2 - sgn(s) e B ω) / (2 k)` along dispersion branch `s`. -/
noncomputable def halfBulkTrace (m k e B : ℝ) (s : Bool) (ω : ℝ) : ℝ :=
  1 - (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k)

theorem halfBulkTrace_def (m k e B : ℝ) (s : Bool) (ω : ℝ) : halfBulkTrace m k e B s ω =
    1 - (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k) := by rfl

@[simp, grind =] theorem halfBulkTrace_true (m k e B ω : ℝ) :
    halfBulkTrace m k e B true ω = 1 - (m * ω ^ 2 - e * B * ω) / (2 * k) := by
  simp [halfBulkTrace_def]

@[simp, grind =] theorem halfBulkTrace_false (m k e B ω : ℝ) :
    halfBulkTrace m k e B false ω = 1 - (m * ω ^ 2 + e * B * ω) / (2 * k) := by
  simp [halfBulkTrace_def, sub_eq_add_neg]

@[simp] theorem halfBulkTrace_neg (m k e B : ℝ) (s : Bool) (ω : ℝ) :
    halfBulkTrace m k e B s (-ω) = halfBulkTrace m k e B (!s) ω := by
  cases s <;> simp [halfBulkTrace_def, sub_eq_add_neg]

/-- Along branch `s`, `halfBulkTrace m k e B s (bandFreq m k e B s q) = Real.cos q`. -/
theorem halfBulkTrace_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    (q : ℝ) : halfBulkTrace m k e B s (bandFreq m k e B s q) = Real.cos q := by
  rw [halfBulkTrace_def, ← cos_eq_of_bandFreq hm hk e B s q]

private lemma evalU_add_one (x : ℝ) (j : ℕ) : (U ℝ ((j + 1 : ℕ) : ℤ)).eval x =
    2 * x * (U ℝ (j : ℤ)).eval x - (U ℝ ((j : ℤ) - 1)).eval x := by
  simpa only [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by omega, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
    congrArg (Polynomial.eval x) (U_add_one ℝ (j : ℤ))
private lemma evalU_add_two (x : ℝ) (j : ℕ) : (U ℝ ((j + 2 : ℕ) : ℤ)).eval x =
    2 * x * (U ℝ ((j + 1 : ℕ) : ℤ)).eval x - (U ℝ (j : ℤ)).eval x := by
  rw [evalU_add_one, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
private lemma twoStep_eq_U {u : ℕ → ℝ} {x : ℝ} {M : ℕ} (h0 : u 0 = 1) (h1 : 1 ≤ M → u 1 = 2 * x)
    (hstep : ∀ j, j + 2 ≤ M → u (j + 2) = 2 * x * u (j + 1) - u j) {n : ℕ} (hn : n ≤ M) :
    u n = (U ℝ (n : ℤ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [U_zero] using h0
  | one => simpa [U_one] using h1 hn
  | more j ih0 ih1 => rw [hstep j hn, ih0 (by omega), ih1 (by omega), evalU_add_two]
private lemma uniform_coeff_eq (N : ℕ) (m : ℝ) {k : ℝ} (hk : k ≠ 0) (e γ B : ℝ)
    (bc : ChainBoundary) (ω : ℝ) (s : Bool) {n : ℕ} (hn : n < N) {c : ℝ}
    (hbc : boundaryCoeff bc N ⟨n, hn⟩ = c) :
    (MagneticChain.uniform N m k e γ B bc).aCoeff ω n +
      (if s then (1 : ℝ) else -1) * (MagneticChain.uniform N m k e γ B bc).bCoeff ω n =
      2 * halfBulkTrace m k e B s ω - (2 - c) := by
  set C := MagneticChain.uniform N m k e γ B bc
  rw [MagneticChain.aCoeff_lt C ω hn, MagneticChain.bCoeff_lt C ω hn]
  simp only [C, MagneticChain.uniform_k, MagneticChain.uniform_m, MagneticChain.uniform_e,
    MagneticChain.uniform_B, MagneticChain.uniform_bc, MagneticChain.uniform_N, hbc]
  rw [halfBulkTrace_def]; field_simp [hk]; ring
private lemma uniform_free_end_coeff {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn : n < N) (hEnd : n = 0 ∨ n = N - 1) :
    (MagneticChain.uniform N m k e γ B .free).aCoeff ω n +
      (if s then (1 : ℝ) else -1) * (MagneticChain.uniform N m k e γ B .free).bCoeff ω n =
      2 * halfBulkTrace m k e B s ω - 1 := by
  have hbc : boundaryCoeff .free N ⟨n, hn⟩ = 1 := by
    rcases hEnd with rfl | rfl; exacts [boundaryCoeff_free_zero hN, boundaryCoeff_free_last hN]
  exact (uniform_coeff_eq N m hk e γ B .free ω s hn hbc).trans (by ring)
private lemma recurG_shift_eq_U (N : ℕ) (m : ℝ) {k : ℝ} (hk : k ≠ 0) (e γ B ω : ℝ)
    (bc : ChainBoundary) (s : Bool) {M : ℕ} (hMN : M + 1 ≤ N)
    (hbc : ∀ j (hj : j + 1 ≤ M), boundaryCoeff bc N ⟨j + 1, by omega⟩ = 2)
    {n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M + 1) :
    (MagneticChain.uniform N m k e γ B bc).recurG ω s n =
      (U ℝ ((n - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  set C := MagneticChain.uniform N m k e γ B bc
  have hc : ∀ j (hj : j + 1 ≤ M), C.aCoeff ω (j + 1) +
      (if s then (1 : ℝ) else -1) * C.bCoeff ω (j + 1) = 2 * halfBulkTrace m k e B s ω :=
    fun j hj ↦ by simpa using uniform_coeff_eq N m hk e γ B bc ω s (by omega) (hbc j hj)
  have h := twoStep_eq_U (u := fun j ↦ C.recurG ω s (j + 1)) (M := M) (C.recurG_one ω s)
    (fun h1 ↦ by rw [C.recurG_succ_succ, C.recurG_one, C.recurG_zero, sub_zero, mul_one, hc 0 h1])
    (fun j hj ↦ by
      rw [show j + 2 + 1 = (j + 1) + 2 by omega, C.recurG_succ_succ, hc (j + 1) (by omega)])
    (by omega : n - 1 ≤ M)
  rwa [show n - 1 + 1 = n by omega] at h

/-- Fixed-BC Chebyshev `U_n` formula for `recurF` on uniform chains (`n ≤ N`). -/
theorem uniform_fixed_recurF_eq_chebyshevU (N : ℕ) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn : n ≤ N) :
    (MagneticChain.uniform N m k e γ B .fixed).recurF ω s n =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  set C := MagneticChain.uniform N m k e γ B .fixed
  have hc : ∀ j (hj : j < N), C.aCoeff ω j + (if s then (1 : ℝ) else -1) * C.bCoeff ω j =
      2 * halfBulkTrace m k e B s ω := fun j hj ↦ by
    simpa using uniform_coeff_eq N m hk e γ B .fixed ω s hj (boundaryCoeff_fixed N ⟨j, hj⟩)
  exact twoStep_eq_U (C.recurF_zero ω s) (fun h ↦ (C.recurF_one ω s).trans (hc 0 h))
    (fun j hj ↦ by rw [C.recurF_succ_succ, hc (j + 1) (by omega)]) hn

/-- Fixed-BC Chebyshev `U_{n-1}` formula for `recurG` on uniform chains (`1 ≤ n ≤ N`). -/
theorem uniform_fixed_recurG_eq_chebyshevU (N : ℕ) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (MagneticChain.uniform N m k e γ B .fixed).recurG ω s n =
      (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) :=
  recurG_shift_eq_U N m hk e γ B ω .fixed s (M := N - 1) (by omega)
    (fun j _ ↦ boundaryCoeff_fixed N ⟨j + 1, by omega⟩) hn1 (by omega)

/-- Fixed-BC shift identity `g_n^± = f_{n-1}^±` for `1 ≤ n ≤ N`. -/
theorem uniform_fixed_recurG_eq_recurF_pred (N : ℕ) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (MagneticChain.uniform N m k e γ B .fixed).recurG ω s n =
      (MagneticChain.uniform N m k e γ B .fixed).recurF ω s (n - 1) := by
  rw [uniform_fixed_recurG_eq_chebyshevU N m hk e γ B ω s hn1 hnN,
    uniform_fixed_recurF_eq_chebyshevU N m hk e γ B ω s (by omega)]
private lemma nat_sub_add_one {a : ℕ} (ha : 1 ≤ a) : ((a - 1 : ℕ) : ℝ) + 1 = a := by
  exact_mod_cast (by omega : a - 1 + 1 = a)

/-- Fixed-BC trigonometric representation `f_n^±(ω^±(q)) = sin((n + 1) q) / sin q`. -/
theorem uniform_fixed_recurF_bandFreq (N : ℕ) {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) {n : ℕ} (hn : n ≤ N) :
    (MagneticChain.uniform N m k e γ B .fixed).recurF (bandFreq m k e B s q) s n =
      Real.sin (((n : ℝ) + 1) * q) / Real.sin q := by
  rw [uniform_fixed_recurF_eq_chebyshevU N m hk.ne' e γ B _ s hn,
    halfBulkTrace_bandFreq hm hk e B s q, U_real_cos_eq_div hsin]

/-- Fixed-BC trigonometric representation `g_n^±(ω^±(q)) = sin(n q) / sin q` (`1 ≤ n ≤ N`). -/
theorem uniform_fixed_recurG_bandFreq (N : ℕ) {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (MagneticChain.uniform N m k e γ B .fixed).recurG (bandFreq m k e B s q) s n =
      Real.sin ((n : ℝ) * q) / Real.sin q := by
  rw [uniform_fixed_recurG_eq_chebyshevU N m hk.ne' e γ B _ s hn1 hnN,
    halfBulkTrace_bandFreq hm hk e B s q, U_real_cos_eq_div hsin, nat_sub_add_one hn1]

/-- Coefficient `α^s(q)` multiplying `sin(N q)` in the fixed-BC characteristic denominator. -/
noncomputable def fixedAlpha (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  ((k - γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.cos q : ℂ) +
    2 * Complex.I * γ * bandFreq m k e B s q
theorem fixedAlpha_def (m k e γ B : ℝ) (s : Bool) (q : ℝ) : fixedAlpha m k e γ B s q =
    ((k - γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.cos q : ℂ) +
      2 * Complex.I * γ * bandFreq m k e B s q := by rfl

/-- Coefficient `β^s(q)` multiplying `cos(N q)` in the fixed-BC characteristic denominator. -/
noncomputable def fixedBeta (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  ((k + γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.sin q : ℂ)
theorem fixedBeta_def (m k e γ B : ℝ) (s : Bool) (q : ℝ) : fixedBeta m k e γ B s q =
    ((k + γ ^ 2 * bandFreq m k e B s q ^ 2 / k) * Real.sin q : ℂ) := by rfl
private lemma sin_succ_pred_eq {N : ℕ} (hN : 1 ≤ N) (q : ℝ) :
    Real.sin (((N : ℝ) + 1) * q) = Real.sin (N * q) * Real.cos q + Real.cos (N * q) * Real.sin q ∧
    Real.sin (((N - 1 : ℕ) : ℝ) * q) =
      Real.sin (N * q) * Real.cos q - Real.cos (N * q) * Real.sin q :=
  ⟨by rw [show ((N : ℝ) + 1) * q = N * q + q by ring, Real.sin_add],
   by rw [Nat.cast_sub hN, Nat.cast_one, show ((N : ℝ) - 1) * q = N * q - q by ring,
     Real.sin_sub]⟩

/-- Fixed-BC characteristic denominator formula along dispersion branch `s`. -/
theorem uniform_fixed_charDenom_bandFreq {N : ℕ} (hN : 1 ≤ N) {m k : ℝ} (hm : 0 < m)
    (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B .fixed).charDenom (bandFreq m k e B s q) s N =
      (fixedAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
        fixedBeta m k e γ B s q * Real.cos ((N : ℝ) * q)) / Real.sin q := by
  set C := MagneticChain.uniform N m k e γ B .fixed
  have hf1 := uniform_fixed_recurF_bandFreq N hm hk e γ B s hsin (by omega : N - 1 ≤ N)
  rw [nat_sub_add_one hN] at hf1
  have hg1 : C.recurG (bandFreq m k e B s q) s (N - 1) =
      Real.sin (((N - 1 : ℕ) : ℝ) * q) / Real.sin q := by
    rcases eq_or_lt_of_le hN with rfl | _; · simp
    · exact uniform_fixed_recurG_bandFreq N hm hk e γ B s hsin (by omega) (by omega)
  rw [MagneticChain.charDenom_def]
  simp only [C, MagneticChain.uniform_k, MagneticChain.uniform_γ] at hf1 hg1 ⊢
  rw [uniform_fixed_recurF_bandFreq N hm hk e γ B s hsin le_rfl, hf1,
    uniform_fixed_recurG_bandFreq N hm hk e γ B s hsin hN le_rfl, hg1,
    (sin_succ_pred_eq hN q).1, (sin_succ_pred_eq hN q).2, fixedAlpha_def, fixedBeta_def]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsin, Complex.ofReal_ne_zero.mpr hk.ne']; ring

/-- Unit-coupling (`k = 1, e = 1`) specialization of `uniform_fixed_charDenom_bandFreq`. -/
theorem uniform_fixed_charDenom_bandFreq_unit {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    (γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m 1 1 γ B .fixed).charDenom (bandFreq m 1 1 B s q) s N =
      ((((1 - γ ^ 2 * bandFreq m 1 1 B s q ^ 2) * Real.cos q : ℂ) +
          2 * Complex.I * γ * bandFreq m 1 1 B s q) * Real.sin ((N : ℝ) * q) +
        ((1 + γ ^ 2 * bandFreq m 1 1 B s q ^ 2) * Real.sin q : ℂ) * Real.cos ((N : ℝ) * q)) /
          Real.sin q := by
  simpa [fixedAlpha_def, fixedBeta_def] using
    uniform_fixed_charDenom_bandFreq hN hm one_pos 1 γ B s hsin

/-- Free-BC Chebyshev `U_{n-1}` formula for `recurG` on `1 ≤ n ≤ N - 1` (`2 ≤ N`). -/
theorem uniform_free_recurG_eq_chebyshevU {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N - 1) :
    (MagneticChain.uniform N m k e γ B .free).recurG ω s n =
      (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) :=
  recurG_shift_eq_U N m hk e γ B ω .free s (M := N - 2) (by omega)
    (fun _ _ ↦ boundaryCoeff_free_interior (by dsimp; omega) (by dsimp; omega)) hn1 (by omega)
private lemma uniform_free_recurF_pred_int {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn : n ≤ N - 1) :
    (MagneticChain.uniform N m k e γ B .free).recurF ω s n =
      (U ℝ (n : ℤ)).eval (halfBulkTrace m k e B s ω) -
        (U ℝ ((n : ℤ) - 1)).eval (halfBulkTrace m k e B s ω) := by
  set C := MagneticChain.uniform N m k e γ B .free
  induction n using Nat.twoStepInduction with
  | zero => simp [U_zero, U_neg_one]
  | one =>
    rw [C.recurF_one, uniform_free_end_coeff hN m hk e γ B ω s (by omega) (Or.inl rfl)]
    simp [U_one, U_zero]
  | more j ih0 ih1 =>
    have hc : C.aCoeff ω (j + 1) + (if s then (1 : ℝ) else -1) * C.bCoeff ω (j + 1) =
        2 * halfBulkTrace m k e B s ω := by
      simpa using uniform_coeff_eq N m hk e γ B .free ω s (by omega)
        (boundaryCoeff_free_interior (by dsimp; omega) (by dsimp; omega))
    rw [C.recurF_succ_succ, ih0 (by omega), ih1 (by omega), hc,
      show (((j + 2 : ℕ) : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) by omega,
      show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by omega, evalU_add_two, evalU_add_one]; ring

/-- Free-BC Chebyshev formula `f_n^± = U_n(x) - U_{n-1}(x)` for `1 ≤ n ≤ N - 1` (`2 ≤ N`). -/
theorem uniform_free_recurF_eq_chebyshevU {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N - 1) :
    (MagneticChain.uniform N m k e γ B .free).recurF ω s n =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (halfBulkTrace m k e B s ω) -
        (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  simpa [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega] using
    uniform_free_recurF_pred_int hN m hk e γ B ω s hnN

/-- Free-BC identity `g_{N-1}^± = U_{N-2}(x)` for `2 ≤ N`. -/
theorem uniform_free_recurG_pred_eq_chebyshevU {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) :
    (MagneticChain.uniform N m k e γ B .free).recurG ω s (N - 1) =
      (Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  simpa [Nat.sub_sub] using
    uniform_free_recurG_eq_chebyshevU hN m hk e γ B ω s (by omega : 1 ≤ N - 1) le_rfl

/-- Free-BC identity `g_N^± = U_{N-1}(x) - U_{N-2}(x)` for `2 ≤ N`. -/
theorem uniform_free_recurG_last_eq_chebyshevU {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) :
    (MagneticChain.uniform N m k e γ B .free).recurG ω s N =
      (Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) -
        (Polynomial.Chebyshev.U ℝ ((N - 2 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  set C := MagneticChain.uniform N m k e γ B .free
  have hG2 : C.recurG ω s (N - 2) =
      (U ℝ (((N - 2 : ℕ) : ℤ) - 1)).eval (halfBulkTrace m k e B s ω) := by
    by_cases h2 : N = 2; · subst h2; simp [U_neg_one]
    · simpa [show ((N - 2 - 1 : ℕ) : ℤ) = ((N - 2 : ℕ) : ℤ) - 1 by omega] using
        uniform_free_recurG_eq_chebyshevU hN m hk e γ B ω s (n := N - 2) (by omega) (by omega)
  have hU := evalU_add_one (halfBulkTrace m k e B s ω) (N - 2)
  rw [show ((N - 2 + 1 : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) by omega] at hU
  have hrec := C.recurG_succ_succ ω s (N - 2)
  rw [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega] at hrec
  rw [hrec, uniform_free_recurG_pred_eq_chebyshevU hN m hk e γ B ω s, hG2,
    uniform_free_end_coeff hN m hk e γ B ω s (n := N - 1) (by omega) (Or.inr rfl), hU]; ring

/-- Free-BC identity `f_{N-1}^± = g_N^±` for `2 ≤ N`. -/
theorem uniform_free_recurF_pred_eq_recurG_last {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) :
    (MagneticChain.uniform N m k e γ B .free).recurF ω s (N - 1) =
      (MagneticChain.uniform N m k e γ B .free).recurG ω s N := by
  rw [uniform_free_recurF_eq_chebyshevU hN m hk e γ B ω s (by omega) le_rfl,
    uniform_free_recurG_last_eq_chebyshevU hN m hk e γ B ω s, Nat.sub_sub]

/-- Free-BC identity `f_N^± = 2 (x - 1) U_{N-1}(x)` for `2 ≤ N`. -/
theorem uniform_free_recurF_last_eq_chebyshevU {N : ℕ} (hN : 2 ≤ N) (m : ℝ) {k : ℝ} (hk : k ≠ 0)
    (e γ B ω : ℝ) (s : Bool) :
    (MagneticChain.uniform N m k e γ B .free).recurF ω s N =
      2 * (halfBulkTrace m k e B s ω - 1) *
        (Polynomial.Chebyshev.U ℝ ((N - 1 : ℕ) : ℤ)).eval (halfBulkTrace m k e B s ω) := by
  set C := MagneticChain.uniform N m k e γ B .free
  have hFprev :=
    uniform_free_recurF_eq_chebyshevU hN m hk e γ B ω s (n := N - 1) (by omega) le_rfl
  rw [Nat.sub_sub] at hFprev
  have hU := evalU_add_one (halfBulkTrace m k e B s ω) (N - 2)
  rw [show ((N - 2 + 1 : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) by omega] at hU
  have hrec := C.recurF_succ_succ ω s (N - 2)
  rw [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega] at hrec
  rw [hrec, hFprev, uniform_free_recurF_pred_int hN m hk e γ B ω s (n := N - 2) (by omega),
    uniform_free_end_coeff hN m hk e γ B ω s (n := N - 1) (by omega) (Or.inr rfl), hU]; ring

/-- Free-BC trigonometric formula `f_N^± = 2 (cos q - 1) sin(N q) / sin q` (`2 ≤ N`). -/
theorem uniform_free_recurF_last_bandFreq {N : ℕ} (hN : 2 ≤ N) {m k : ℝ} (hm : 0 < m)
    (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B .free).recurF (bandFreq m k e B s q) s N =
      2 * (Real.cos q - 1) * Real.sin ((N : ℝ) * q) / Real.sin q := by
  rw [uniform_free_recurF_last_eq_chebyshevU hN m hk.ne' e γ B _ s,
    halfBulkTrace_bandFreq hm hk e B s q, U_real_cos_eq_div hsin,
    nat_sub_add_one (by omega : 1 ≤ N)]; ring

/-- Free-BC trigonometric formula `g_{N-1}^± = sin((N - 1) q) / sin q` (`2 ≤ N`). -/
theorem uniform_free_recurG_pred_bandFreq {N : ℕ} (hN : 2 ≤ N) {m k : ℝ} (hm : 0 < m)
    (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B .free).recurG (bandFreq m k e B s q) s (N - 1) =
      Real.sin (((N - 1 : ℕ) : ℝ) * q) / Real.sin q := by
  rw [uniform_free_recurG_pred_eq_chebyshevU hN m hk.ne' e γ B _ s,
    halfBulkTrace_bandFreq hm hk e B s q, U_real_cos_eq_div hsin,
    show ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : N - 2 + 1 = N - 1)]

/-- Free-BC trigonometric formula `g_N^± = (sin(N q) - sin((N - 1) q)) / sin q` (`2 ≤ N`). -/
theorem uniform_free_recurG_last_bandFreq {N : ℕ} (hN : 2 ≤ N) {m k : ℝ} (hm : 0 < m)
    (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B .free).recurG (bandFreq m k e B s q) s N =
      (Real.sin ((N : ℝ) * q) - Real.sin (((N - 1 : ℕ) : ℝ) * q)) / Real.sin q := by
  rw [uniform_free_recurG_last_eq_chebyshevU hN m hk.ne' e γ B _ s,
    halfBulkTrace_bandFreq hm hk e B s q, U_real_cos_eq_div hsin, U_real_cos_eq_div hsin,
    nat_sub_add_one (by omega : 1 ≤ N),
    show ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : N - 2 + 1 = N - 1),
    sub_div]

/-- Coefficient `α^s(q)` multiplying `sin(N q)` in the free-BC characteristic denominator. -/
noncomputable def freeAlpha (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  (2 * k * (Real.cos q - 1) - γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.cos q : ℂ) +
    2 * Complex.I * γ * bandFreq m k e B s q * (1 - Real.cos q)
theorem freeAlpha_def (m k e γ B : ℝ) (s : Bool) (q : ℝ) : freeAlpha m k e γ B s q =
    (2 * k * (Real.cos q - 1) - γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.cos q : ℂ) +
      2 * Complex.I * γ * bandFreq m k e B s q * (1 - Real.cos q) := by rfl

/-- Coefficient `β^s(q)` multiplying `cos(N q)` in the free-BC characteristic denominator. -/
noncomputable def freeBeta (m k e γ B : ℝ) (s : Bool) (q : ℝ) : ℂ :=
  (γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.sin q : ℂ) +
    2 * Complex.I * γ * bandFreq m k e B s q * Real.sin q
theorem freeBeta_def (m k e γ B : ℝ) (s : Bool) (q : ℝ) : freeBeta m k e γ B s q =
    (γ ^ 2 * bandFreq m k e B s q ^ 2 / k * Real.sin q : ℂ) +
      2 * Complex.I * γ * bandFreq m k e B s q * Real.sin q := by rfl

/-- Free-BC characteristic denominator formula along dispersion branch `s` (`2 ≤ N`). -/
theorem uniform_free_charDenom_bandFreq {N : ℕ} (hN : 2 ≤ N) {m k : ℝ} (hm : 0 < m)
    (hk : 0 < k) (e γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m k e γ B .free).charDenom (bandFreq m k e B s q) s N =
      (freeAlpha m k e γ B s q * Real.sin ((N : ℝ) * q) +
        freeBeta m k e γ B s q * Real.cos ((N : ℝ) * q)) / Real.sin q := by
  set C := MagneticChain.uniform N m k e γ B .free
  have hgN := uniform_free_recurG_last_bandFreq hN hm hk e γ B s hsin
  have hf1 := (uniform_free_recurF_pred_eq_recurG_last hN m hk.ne' e γ B _ s).trans hgN
  rw [MagneticChain.charDenom_def]
  simp only [C, MagneticChain.uniform_k, MagneticChain.uniform_γ] at hf1 hgN ⊢
  rw [uniform_free_recurF_last_bandFreq hN hm hk e γ B s hsin, hf1, hgN,
    uniform_free_recurG_pred_bandFreq hN hm hk e γ B s hsin,
    (sin_succ_pred_eq (by omega : 1 ≤ N) q).2, freeAlpha_def, freeBeta_def]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsin, Complex.ofReal_ne_zero.mpr hk.ne']; ring

/-- Unit-coupling (`k = 1, e = 1`) specialization of `uniform_free_charDenom_bandFreq`. -/
theorem uniform_free_charDenom_bandFreq_unit {N : ℕ} (hN : 2 ≤ N) {m : ℝ} (hm : 0 < m)
    (γ B : ℝ) (s : Bool) {q : ℝ} (hsin : Real.sin q ≠ 0) :
    (MagneticChain.uniform N m 1 1 γ B .free).charDenom (bandFreq m 1 1 B s q) s N =
      (((2 * (Real.cos q - 1) - γ ^ 2 * bandFreq m 1 1 B s q ^ 2 * Real.cos q : ℂ) +
          2 * Complex.I * γ * bandFreq m 1 1 B s q * (1 - Real.cos q)) *
            Real.sin ((N : ℝ) * q) +
        ((γ ^ 2 * bandFreq m 1 1 B s q ^ 2 * Real.sin q : ℂ) +
          2 * Complex.I * γ * bandFreq m 1 1 B s q * Real.sin q) *
            Real.cos ((N : ℝ) * q)) / Real.sin q := by
  simpa [freeAlpha_def, freeBeta_def] using
    uniform_free_charDenom_bandFreq hN hm one_pos 1 γ B s hsin

/-! ### 2. Out-of-Band Exponential Growth and Vanishing Out-of-Band Integral -/

/-- Lower-bound monotonicity for `U_n(y)` when `y ≥ 1`. -/
theorem chebyshevU_eval_diff_ge {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    1 ≤ (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y ∧
      2 * y - 1 ≤ (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval y -
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y := by
  induction n with
  | zero => simp [U_zero, U_one]
  | succ k ih =>
    have hU := evalU_add_two y k
    have : 0 ≤ (2 * y - 2) * (U ℝ ((k + 1 : ℕ) : ℤ)).eval y := by nlinarith
    exact ⟨by linarith, by linarith [ih.2, hU]⟩

/-- Linear lower bound `2 * y ≤ U_n(y)` for `y ≥ 1` and `n ≥ 1`. -/
theorem chebyshevU_eval_ge_two_mul {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    2 * y ≤ (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y := by
  induction n with
  | zero => omega
  | succ k ih => cases k with
    | zero => simp [U_one]
    | succ k' => linarith [ih (by omega), (chebyshevU_eval_diff_ge hy (k' + 1)).2]

/-- Exponential growth lower bound `U_n(y) ≥ (y + √(y^2 - 1)) ^ n` for `y ≥ 1`. -/
theorem chebyshevU_eval_ge_rpow {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    (y + Real.sqrt (y ^ 2 - 1)) ^ n ≤ (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y := by
  set ρ : ℝ := y + Real.sqrt (y ^ 2 - 1)
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hρpos : 0 < ρ := by positivity
  have hinv : ρ⁻¹ = y - Real.sqrt (y ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by dsimp [ρ]; linear_combination -hsq)
  have hsum : ρ + ρ⁻¹ = 2 * y := by rw [hinv]; dsimp [ρ]; ring
  have hdiff : ∀ k : ℕ, (U ℝ ((k + 1 : ℕ) : ℤ)).eval y - ρ * (U ℝ (k : ℤ)).eval y =
      (ρ⁻¹) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp [U_zero, U_one]; linarith [hsum]
    | succ k ih =>
      rw [evalU_add_two y k, show 2 * y = ρ + ρ⁻¹ from hsum.symm]
      linear_combination ρ⁻¹ * ih + (U ℝ (k : ℤ)).eval y * mul_inv_cancel₀ hρpos.ne'
  induction n with
  | zero => simp [U_zero]
  | succ k ih =>
    have : 0 ≤ (ρ⁻¹) ^ (k + 1) := pow_nonneg (inv_nonneg.mpr hρpos.le) _
    rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hρpos.le).trans (by linarith [hdiff k])
private lemma abs_negOnePow_cast (n : ℤ) : |((n.negOnePow : ℤ) : ℝ)| = 1 := by
  rcases Int.even_or_odd n with h | h <;> simp [h]
private lemma abs_U_eval_eq_abs {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    |(U ℝ (n : ℤ)).eval x| = (U ℝ (n : ℤ)).eval |x| := by
  have hpos := le_trans zero_le_one (chebyshevU_eval_diff_ge hx n).1
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hpos ⊢; rw [abs_of_nonneg hpos]
  · rw [abs_of_neg hx0] at hpos ⊢
    have hneg := U_eval_neg ℝ n (-x); rw [neg_neg] at hneg
    rw [hneg, abs_mul, abs_negOnePow_cast, one_mul, abs_of_nonneg hpos]

/-- Absolute Chebyshev growth `|U_n(x)| = U_n(|x|) ≥ (|x| + √(x^2 - 1)) ^ n` for `|x| ≥ 1`. -/
theorem abs_chebyshevU_eval_ge_rpow {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    (|x| + Real.sqrt (x ^ 2 - 1)) ^ n ≤ |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| := by
  rw [abs_U_eval_eq_abs hx, ← sq_abs x]; exact chebyshevU_eval_ge_rpow hx n
private lemma sgn_mul_abs (s : Bool) (x : ℝ) : |(if s then (1 : ℝ) else -1) * x| = |x| := by
  cases s <;> simp
private lemma bandFreq_zero_eq_max {m : ℝ} (hm : 0 < m) (k e B : ℝ) (s : Bool) :
    bandFreq m k e B s 0 = max 0 ((if s then (1 : ℝ) else -1) * e * B / m) := by
  set sgn : ℝ := if s then 1 else -1
  have hsq : |sgn * e * B| = |e * B| := by rw [mul_assoc, sgn_mul_abs]
  rw [bandFreq_zero]; rcases le_or_gt (sgn * e * B) 0 with hle | hgt
  · rw [← hsq, abs_of_nonpos hle, add_neg_cancel, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hm.le)]
  · rw [← hsq, abs_of_pos hgt, max_eq_right (div_nonneg hgt.le hm.le)]; field_simp [hm.ne']; ring
private lemma quad_band_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {ω : ℝ} (hω : 0 ≤ ω) :
    (0 < m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω ↔ bandFreq m k e B s 0 < ω) ∧
    (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω < 4 * k ↔
      ω < bandFreq m k e B s Real.pi) ∧
    (4 * k < m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω ↔
      bandFreq m k e B s Real.pi < ω) := by
  set sgn : ℝ := if s then 1 else -1; set Q : ℝ := m * ω ^ 2 - sgn * e * B * ω
  set R : ℝ := Real.sqrt ((e * B) ^ 2 + 16 * m * k)
  have hRsq : R ^ 2 = (e * B) ^ 2 + 16 * m * k := Real.sq_sqrt (by positivity)
  have hltR : |e * B| < R :=
    Real.sqrt_sq_eq_abs (e * B) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hm hk])
  have hsgn2 : sgn ^ 2 = 1 := by cases s <;> simp [sgn]
  have hpos : 0 < 2 * m * ω - sgn * e * B + R := by
    have : sgn * e * B ≤ |e * B| := (le_abs_self _).trans_eq (by rw [mul_assoc, sgn_mul_abs])
    linarith [mul_nonneg hm.le hω]
  have hfac : 4 * m * (Q - 4 * k) =
      (2 * m * ω - sgn * e * B - R) * (2 * m * ω - sgn * e * B + R) := by
    rw [show (2 * m * ω - sgn * e * B - R) * (2 * m * ω - sgn * e * B + R) =
      (2 * m * ω - sgn * e * B) ^ 2 - R ^ 2 by ring, hRsq]
    linear_combination -e ^ 2 * B ^ 2 * hsgn2
  refine ⟨?_, ?_, ?_⟩
  · rw [bandFreq_zero_eq_max hm, max_lt_iff,
      show Q = ω * (m * ω - sgn * e * B) by dsimp [Q]; ring]
    refine ⟨fun hm' ↦ ?_, fun ⟨hωp, hgt⟩ ↦ mul_pos hωp (by linarith [(div_lt_iff₀ hm).mp hgt])⟩
    have hωp : 0 < ω := lt_of_le_of_ne hω fun h0 ↦ by rw [← h0, zero_mul] at hm'; linarith
    exact ⟨hωp, (div_lt_iff₀ hm).mpr (by linarith [(mul_pos_iff_of_pos_left hωp).mp hm'])⟩
  · rw [bandFreq_pi, lt_div_iff₀ (by positivity)]
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  · rw [bandFreq_pi, div_lt_iff₀ (by positivity)]
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- A nonnegative frequency `ω ≥ 0` lies in `(ω^s(0), ω^s(π))` iff `|halfBulkTrace| < 1`. -/
theorem mem_band_Ioo_iff_abs_halfBulkTrace_lt {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ)
    (s : Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) ↔
      |halfBulkTrace m k e B s ω| < 1 := by
  set Q : ℝ := m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω
  have hq := quad_band_iff hm hk e B s hω
  rw [Set.mem_Ioo, ← hq.1, ← hq.2.1, halfBulkTrace_def, abs_lt, sub_lt_self_iff,
    div_pos_iff_of_pos_right (by positivity),
    show (-1 : ℝ) < 1 - Q / (2 * k) ↔ Q / (2 * k) < 2 by constructor <;> intro h <;> linarith,
    div_lt_iff₀ (by positivity : 0 < 2 * k), show (2 : ℝ) * (2 * k) = 4 * k by ring, and_comm]

/-- Characterization of the nonnegative out-of-band region
`Set.Ici 0 \ Set.Ioo (ω^s(0)) (ω^s(π))`. -/
theorem mem_outOfBand_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool) {ω : ℝ} :
    ω ∈ Set.Ici (0 : ℝ) \ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) ↔
      0 ≤ ω ∧ 1 ≤ |halfBulkTrace m k e B s ω| :=
  ⟨fun ⟨hω, hn⟩ ↦ ⟨hω, le_of_not_gt fun h ↦
    hn ((mem_band_Ioo_iff_abs_halfBulkTrace_lt hm hk e B s hω).mpr h)⟩,
   fun ⟨hω, hg⟩ ↦ ⟨hω, fun hm' ↦
    (not_le_of_gt ((mem_band_Ioo_iff_abs_halfBulkTrace_lt hm hk e B s hω).mp hm')) hg⟩⟩

/-- For `ω > 0` strictly outside the closed band `[ω^s(0), ω^s(π)]`, `|halfBulkTrace| > 1`. -/
theorem one_lt_abs_halfBulkTrace_of_notMem_Icc {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ)
    (s : Bool) {ω : ℝ} (hω : 0 < ω)
    (hnot : ω ∉ Set.Icc (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    1 < |halfBulkTrace m k e B s ω| := by
  set sgn : ℝ := if s then 1 else -1; set Q : ℝ := m * ω ^ 2 - sgn * e * B * ω
  have hx : halfBulkTrace m k e B s ω = 1 - Q / (2 * k) := by rw [halfBulkTrace_def]
  rcases not_and_or.mp hnot with hlo | hhi
  · have hlt0 : ω < max 0 (sgn * e * B / m) := by
      dsimp [sgn]; rw [← bandFreq_zero_eq_max hm k]; exact lt_of_not_ge hlo
    have hgt := (lt_div_iff₀ hm).mp ((lt_max_iff.mp hlt0).resolve_left (not_lt.mpr hω.le))
    have hQ : Q < 0 := by rw [show Q = ω * (m * ω - sgn * e * B) by dsimp [Q]; ring]; nlinarith
    exact (by rw [hx]; linarith [div_neg_of_neg_of_pos hQ (by positivity : 0 < 2 * k)] :
      1 < halfBulkTrace m k e B s ω).trans_le (le_abs_self _)
  · have hQ : 4 * k < Q := (quad_band_iff hm hk e B s hω.le).2.2.mpr (lt_of_not_ge hhi)
    have : 2 < Q / (2 * k) := (lt_div_iff₀ (by positivity : 0 < 2 * k)).mpr (by linarith)
    exact (by rw [hx]; linarith : 1 < -halfBulkTrace m k e B s ω).trans_le (neg_le_abs _)
private lemma re_im_eq {z : ℂ} {r i : ℝ} (h : z = (r : ℂ) + (i : ℂ) * Complex.I) :
    z.re = r ∧ z.im = i := by rw [h]; simp
private lemma charDenom_im_abs_eq_two_mul {m k γ : ℝ} (hk : k ≠ 0) (hγ : 0 ≤ γ) (e B : ℝ)
    (bc : ChainBoundary) (s : Bool) {N : ℕ} (hN : 2 ≤ N) {ω : ℝ} (hω : 0 ≤ ω) :
    |((MagneticChain.uniform N m k e γ B bc).charDenom ω s N).im| =
      2 * γ * ω * |(MagneticChain.uniform N m k e γ B bc).recurG ω s N| := by
  set C := MagneticChain.uniform N m k e γ B bc
  have hfg : C.recurF ω s (N - 1) = C.recurG ω s N := by
    cases bc
    · exact (uniform_fixed_recurG_eq_recurF_pred N m hk e γ B ω s (by omega) le_rfl).symm
    · exact uniform_free_recurF_pred_eq_recurG_last hN m hk e γ B ω s
  have hC : C.charDenom ω s N =
      ((k * C.recurF ω s N - γ ^ 2 / k * ω ^ 2 * C.recurG ω s (N - 1) : ℝ) : ℂ) +
        ((2 * γ * ω * C.recurG ω s N : ℝ) : ℂ) * Complex.I := by
    rw [MagneticChain.charDenom_def]
    simp only [C, MagneticChain.uniform_k, MagneticChain.uniform_γ] at hfg ⊢
    rw [hfg]; push_cast; field_simp [hk]; ring
  rw [(re_im_eq hC).2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * γ * ω)]
private lemma abs_free_diff_U_le_neg_one {x : ℝ} (hx : x ≤ -1) {N : ℕ} (hN : 2 ≤ N) :
    |(U ℝ ((N - 1 : ℕ) : ℤ)).eval x - (U ℝ ((N - 2 : ℕ) : ℤ)).eval x| =
      (U ℝ ((N - 1 : ℕ) : ℤ)).eval (-x) + (U ℝ ((N - 2 : ℕ) : ℤ)).eval (-x) := by
  have hy : 1 ≤ -x := by linarith
  have hneg1 := U_eval_neg ℝ (N - 1) (-x); have hneg2 := U_eval_neg ℝ (N - 2) (-x)
  rw [neg_neg] at hneg1 hneg2
  have hpows : (((N - 1 : ℕ) : ℤ)).negOnePow = -(((N - 2 : ℕ) : ℤ)).negOnePow := by
    rw [show ((N - 1 : ℕ) : ℤ) = ((N - 2 : ℕ) : ℤ) + 1 by omega, Int.negOnePow_add]; simp
  have hsum : (U ℝ ((N - 1 : ℕ) : ℤ)).eval x - (U ℝ ((N - 2 : ℕ) : ℤ)).eval x =
      ((((N - 1 : ℕ) : ℤ)).negOnePow : ℝ) *
        ((U ℝ ((N - 1 : ℕ) : ℤ)).eval (-x) + (U ℝ ((N - 2 : ℕ) : ℤ)).eval (-x)) := by
    rw [hneg1, hneg2, hpows]; simp only [Units.val_neg, Int.cast_neg]; ring
  have hpos : 0 ≤ (U ℝ ((N - 1 : ℕ) : ℤ)).eval (-x) + (U ℝ ((N - 2 : ℕ) : ℤ)).eval (-x) := by
    linarith [(chebyshevU_eval_diff_ge hy (N - 1)).1, (chebyshevU_eval_diff_ge hy (N - 2)).1]
  rw [hsum, abs_mul, abs_negOnePow_cast, one_mul, abs_of_nonneg hpos]
private lemma free_diff_U_ge_one {x : ℝ} (hx : 1 ≤ x) {N : ℕ} (hN : 2 ≤ N) :
    (2 * x - 2) * (U ℝ ((N - 2 : ℕ) : ℤ)).eval x + 1 ≤
      (U ℝ ((N - 1 : ℕ) : ℤ)).eval x - (U ℝ ((N - 2 : ℕ) : ℤ)).eval x := by
  by_cases h2 : N = 2; · subst h2; simp [U_one, U_zero]; linarith
  · have hU := evalU_add_two x (N - 3); have hd := (chebyshevU_eval_diff_ge hx (N - 3)).2
    rw [show (N - 3 + 1 : ℕ) = N - 2 by omega, show (N - 3 + 2 : ℕ) = N - 1 by omega] at hU
    rw [show (N - 3 + 1 : ℕ) = N - 2 by omega] at hd; linarith
private lemma div_pow_mul_rpow {a ρ : ℝ} (hρ : 0 < ρ) {N j : ℕ} (hj : j ≤ N) :
    (a / ρ ^ j) * ρ ^ N = a * ρ ^ (N - j) := by
  conv_lhs => rw [show N = (N - j) + j by omega, pow_add]; field_simp [hρ.ne']

/-- Exponential lower bound on `‖charDenom‖` for `ω > 0` outside `[ω^s(0), ω^s(π)]`. -/
theorem exists_exp_lower_bound_charDenom {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) {ω : ℝ} (hω : 0 < ω)
    (hnot : ω ∉ Set.Icc (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    ∃ c > 0, ∃ ρ > 1, ∀ N ≥ 2,
      c * ρ ^ N ≤ ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖ := by
  set x := halfBulkTrace m k e B s ω
  have hx1 : 1 < |x| := one_lt_abs_halfBulkTrace_of_notMem_Icc hm hk e B s hω hnot
  set ρ := |x| + Real.sqrt (x ^ 2 - 1)
  have hρ_gt : 1 < ρ := by linarith [Real.sqrt_pos.mpr (by nlinarith [sq_abs x] : 0 < x ^ 2 - 1)]
  have him_bd : ∀ N ≥ 2, 2 * γ * ω * |(MagneticChain.uniform N m k e γ B bc).recurG ω s N| ≤
      ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖ := fun N hN ↦
    (charDenom_im_abs_eq_two_mul hk.ne' hγ.le e B bc s hN hω.le).symm ▸ Complex.abs_im_le_norm _
  cases bc with
  | fixed =>
    refine ⟨2 * γ * ω / ρ, by positivity, ρ, hρ_gt, fun N hN ↦ ?_⟩
    rw [show 2 * γ * ω / ρ = 2 * γ * ω / ρ ^ 1 by simp,
      div_pow_mul_rpow (zero_lt_one.trans hρ_gt) (by omega)]
    have hpow := abs_chebyshevU_eval_ge_rpow hx1.le (N - 1)
    rw [← uniform_fixed_recurG_eq_chebyshevU N m hk.ne' e γ B ω s (by omega) le_rfl] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (him_bd N hN)
  | free =>
    rcases le_or_gt 1 x with hx_ge | hx_lt
    · have hxg : 1 < x := lt_of_le_of_ne hx_ge fun h ↦ by rw [← h] at hx1; norm_num at hx1
      have h2x : 0 < 2 * x - 2 := by linarith
      refine ⟨2 * γ * ω * (2 * x - 2) / ρ ^ 2, by positivity, ρ, hρ_gt, fun N hN ↦ ?_⟩
      rw [div_pow_mul_rpow (zero_lt_one.trans hρ_gt) hN, mul_assoc]
      have hUge : ρ ^ (N - 2) ≤ (U ℝ ((N - 2 : ℕ) : ℤ)).eval x := by
        rw [show ρ = x + Real.sqrt (x ^ 2 - 1) by dsimp [ρ]; rw [abs_of_pos (by linarith)]]
        exact chebyshevU_eval_ge_rpow hxg.le (N - 2)
      have hdiff := free_diff_U_ge_one hxg.le hN
      have hU2 := le_trans zero_le_one (chebyshevU_eval_diff_ge hxg.le (N - 2)).1
      have hrec : (2 * x - 2) * ρ ^ (N - 2) ≤
          |(MagneticChain.uniform N m k e γ B .free).recurG ω s N| := by
        rw [uniform_free_recurG_last_eq_chebyshevU hN m hk.ne' e γ B ω s]
        exact ((mul_le_mul_of_nonneg_left hUge (by linarith)).trans (by linarith)).trans
          (le_abs_self _)
      exact (mul_le_mul_of_nonneg_left hrec (by positivity)).trans (him_bd N hN)
    · have hxm1 : x < -1 := by
        rcases lt_or_ge x 0 with h | h <;>
          [rw [abs_of_neg h] at hx1; rw [abs_of_nonneg h] at hx1] <;> linarith
      refine ⟨2 * γ * ω / ρ, by positivity, ρ, hρ_gt, fun N hN ↦ ?_⟩
      rw [show 2 * γ * ω / ρ = 2 * γ * ω / ρ ^ 1 by simp,
        div_pow_mul_rpow (zero_lt_one.trans hρ_gt) (by omega)]
      have hUge : ρ ^ (N - 1) ≤ (U ℝ ((N - 1 : ℕ) : ℤ)).eval (-x) := by
        rw [show ρ = (-x) + Real.sqrt ((-x) ^ 2 - 1) by
          dsimp [ρ]; rw [abs_of_neg (by linarith), neg_sq]]
        exact chebyshevU_eval_ge_rpow (by linarith) (N - 1)
      have hU2 := le_trans zero_le_one (chebyshevU_eval_diff_ge (y := -x) (by linarith) (N - 2)).1
      have hrec : ρ ^ (N - 1) ≤ |(MagneticChain.uniform N m k e γ B .free).recurG ω s N| := by
        rw [uniform_free_recurG_last_eq_chebyshevU hN m hk.ne' e γ B ω s,
          abs_free_diff_U_le_neg_one hxm1.le hN]; linarith
      exact (mul_le_mul_of_nonneg_left hrec (by positivity)).trans (him_bd N hN)

/-- Pointwise convergence to `0` of `ω ^ 2 * ‖charDenom‖⁻¹ ^ 2` outside `[ω^s(0), ω^s(π)]`. -/
theorem tendsto_out_of_band_charDenom_inv_sq {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) {ω : ℝ} (hω : 0 < ω)
    (hnot : ω ∉ Set.Icc (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    Tendsto
      (fun N : ℕ ↦ ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, ρ, hρ, hbd⟩ := exists_exp_lower_bound_charDenom hm hk hγ e B bc s hω hnot
  have hlim : Tendsto (fun N : ℕ ↦ ω ^ 2 * (c * ρ ^ N)⁻¹ ^ 2) atTop (𝓝 0) := by
    have hpow := (((tendsto_pow_atTop_atTop_of_one_lt hρ).inv_tendsto_atTop).pow 2).const_mul
      (ω ^ 2 * c⁻¹ ^ 2)
    rw [zero_pow two_ne_zero, mul_zero] at hpow
    exact hpow.congr fun N ↦ by dsimp only [Pi.inv_apply]; rw [mul_inv, mul_pow]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    (inv_anti₀ (mul_pos hc (pow_pos (zero_lt_one.trans hρ) N)) (hbd N hN)) 2) (sq_nonneg ω)
private lemma outOfBand_im_abs_ge {k γ : ℝ} (hk : k ≠ 0) (hγ : 0 < γ) (m e B : ℝ)
    (bc : ChainBoundary) (s : Bool) {N : ℕ} (hN : 2 ≤ N) {ω : ℝ} (hω : 0 < ω)
    (hx : 1 ≤ |halfBulkTrace m k e B s ω|) :
    2 * γ * ω ≤ ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖ ∧
      (halfBulkTrace m k e B s ω ≤ -1 →
        4 * γ * |halfBulkTrace m k e B s ω| * ω ≤
          ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖) := by
  set x := halfBulkTrace m k e B s ω
  have him : 2 * γ * ω * |(MagneticChain.uniform N m k e γ B bc).recurG ω s N| ≤
      ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖ :=
    (charDenom_im_abs_eq_two_mul hk hγ.le e B bc s hN hω.le).symm ▸ Complex.abs_im_le_norm _
  have hneg : x ≤ -1 → 2 * |x| ≤ |(MagneticChain.uniform N m k e γ B bc).recurG ω s N| :=
    fun hxm ↦ by
      have hy : 1 ≤ -x := by linarith
      have habs_x : |x| = -x := abs_of_neg (by linarith)
      cases bc
      · rw [uniform_fixed_recurG_eq_chebyshevU N m hk e γ B ω s (by omega) le_rfl,
          abs_U_eval_eq_abs (by rwa [habs_x]), habs_x]
        exact chebyshevU_eval_ge_two_mul hy (by omega : 1 ≤ N - 1)
      · rw [uniform_free_recurG_last_eq_chebyshevU hN m hk e γ B ω s,
          abs_free_diff_U_le_neg_one hxm hN, habs_x]
        linarith [chebyshevU_eval_ge_two_mul hy (by omega : 1 ≤ N - 1),
          (chebyshevU_eval_diff_ge hy (N - 2)).1]
  refine ⟨?_, fun hxm ↦ ?_⟩
  · have h1 : 1 ≤ |(MagneticChain.uniform N m k e γ B bc).recurG ω s N| := by
      rcases le_or_gt 1 x with hxp | hlt
      · cases bc
        · rw [uniform_fixed_recurG_eq_chebyshevU N m hk e γ B ω s (by omega) le_rfl]
          have hpos := (chebyshevU_eval_diff_ge hxp (N - 1)).1; rwa [abs_of_nonneg (by linarith)]
        · rw [uniform_free_recurG_last_eq_chebyshevU hN m hk e γ B ω s]
          have hpos := free_diff_U_ge_one hxp hN
          have hnn := le_trans zero_le_one (chebyshevU_eval_diff_ge hxp (N - 2)).1
          have h1' : 1 ≤ (U ℝ ((N - 1 : ℕ) : ℤ)).eval x - (U ℝ ((N - 2 : ℕ) : ℤ)).eval x :=
            by nlinarith
          rwa [abs_of_nonneg (by linarith)]
      · have hxm : x ≤ -1 := by
          rcases lt_or_ge x 0 with h | h <;>
            [rw [abs_of_neg h] at hx; rw [abs_of_nonneg h] at hx] <;> linarith
        linarith [hneg hxm]
    exact le_trans (by simpa using mul_le_mul_of_nonneg_left h1 (by positivity)) him
  · have h := mul_le_mul_of_nonneg_left (hneg hxm) (by positivity : 0 ≤ 2 * γ * ω)
    rw [show 2 * γ * ω * (2 * |x|) = 4 * γ * |x| * ω by ring] at h; exact h.trans him
private lemma sq_mul_norm_inv_sq_le {z : ℂ} {a c : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hge : c * a ≤ ‖z‖) : a ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 1 / c ^ 2 := by
  have hcn : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hc ha) hge
  have hnorm := pow_le_pow_left₀ (by positivity) hge 2
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hcn) (sq_pos_of_pos hc)]
  nlinarith [sq_pos_of_pos ha]
private lemma one_div_le_one_add_sq_inv {c ω₀ ω : ℝ} (hc : 0 < c) (hω : |ω| ≤ ω₀) :
    1 / c ≤ ((1 + ω₀ ^ 2) / c) * (1 + ω ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ hc (by positivity), div_mul_cancel₀ _ hc.ne', one_mul]
  nlinarith [show ω ^ 2 ≤ ω₀ ^ 2 by rw [← sq_abs ω]; nlinarith [abs_nonneg ω]]

/-- Uniform inverse-quadratic out-of-band bound on `ω ^ 2 * ‖charDenom‖⁻¹ ^ 2` for `N ≥ 2`. -/
theorem exists_outOfBand_uniform_bound {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) :
    ∃ M ≥ 0, ∀ (bc : ChainBoundary) (s : Bool) {N : ℕ}, 2 ≤ N → ∀ {ω : ℝ}, 0 ≤ ω →
      1 ≤ |halfBulkTrace m k e B s ω| →
      ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2 ≤
        M * (1 + ω ^ 2)⁻¹ := by
  set ω₁ : ℝ := max 1 (2 * |e * B| / m + Real.sqrt (16 * k / m))
  refine ⟨max ((1 + ω₁ ^ 2) / (4 * γ ^ 2)) (8 * k ^ 2 / (γ ^ 2 * m ^ 2)),
    le_trans (by positivity) (le_max_left _ _), fun bc s N hN ω hω hx ↦ ?_⟩
  rcases hω.eq_or_lt with rfl | hωpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (by positivity)
  have hIm := outOfBand_im_abs_ge hk.ne' hγ m e B bc s hN hωpos hx
  by_cases hω_lt : ω < ω₁
  · have hsmall := sq_mul_norm_inv_sq_le (by positivity : 0 < 2 * γ) hωpos hIm.1
    rw [show (2 * γ) ^ 2 = 4 * γ ^ 2 by ring] at hsmall
    exact hsmall.trans ((one_div_le_one_add_sq_inv (by positivity : 0 < 4 * γ ^ 2)
      (by rw [abs_of_pos hωpos]; exact hω_lt.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hω_ge := le_of_not_gt hω_lt; have hω1 : 1 ≤ ω := (le_max_left _ _).trans hω_ge
    have hω_lin : 2 * |e * B| / m + Real.sqrt (16 * k / m) ≤ ω := (le_max_right _ _).trans hω_ge
    have hmω : 2 * |e * B| ≤ m * ω := by
      have hdiv : 2 * |e * B| / m ≤ ω := by linarith [Real.sqrt_nonneg (16 * k / m)]
      linarith [(div_le_iff₀ hm).mp hdiv]
    have hωsq : 16 * k / m ≤ ω ^ 2 := by
      have hrt : Real.sqrt (16 * k / m) ≤ ω := by
        linarith [div_nonneg (mul_nonneg zero_le_two (abs_nonneg (e * B))) hm.le]
      simpa [Real.sq_sqrt (by positivity : 0 ≤ 16 * k / m)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    have hquad : 1 / 2 * m * ω ^ 2 ≤ m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω := by
      have : (if s then (1 : ℝ) else -1) * e * B * ω ≤ |e * B| * ω := by
        rw [mul_assoc _ e B]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (sgn_mul_abs s (e * B)))
          hωpos.le
      nlinarith
    set x := halfBulkTrace m k e B s ω
    have h1_le : 1 ≤ m / (8 * k) * ω ^ 2 := by
      rw [div_le_iff₀ hm] at hωsq
      rw [show m / (8 * k) * ω ^ 2 = m * ω ^ 2 / (8 * k) by ring, le_div_iff₀ (by positivity)]
      linarith
    have hx_le : x ≤ -(m / (8 * k) * ω ^ 2) := by
      have hdiv2 : 2 * (m / (8 * k) * ω ^ 2) ≤
          (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k) := by
        rw [show 2 * (m / (8 * k) * ω ^ 2) = 1 / 2 * m * ω ^ 2 / (2 * k) by ring]
        exact div_le_div_of_nonneg_right hquad (by positivity)
      have hx' := halfBulkTrace_def m k e B s ω; dsimp [x]; linarith
    have hle := sq_mul_norm_inv_sq_le (by positivity : 0 < 4 * γ * |x|) hωpos
      (by simpa [mul_assoc] using hIm.2 (by linarith))
    rw [show (4 * γ * |x|) ^ 2 = 16 * γ ^ 2 * x ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring] at hle
    have hx2 : (m ^ 2 / (64 * k ^ 2)) * ω ^ 4 ≤ x ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (m / (8 * k)) * ω ^ 2)
        (show (m / (8 * k)) * ω ^ 2 ≤ -x by linarith) 2
      linarith [show ((m / (8 * k)) * ω ^ 2) ^ 2 = (m ^ 2 / (64 * k ^ 2)) * ω ^ 4 by ring,
        show (-x) ^ 2 = x ^ 2 by ring]
    have hbound2 : 1 / (16 * γ ^ 2 * x ^ 2) ≤ (8 * k ^ 2 / (γ ^ 2 * m ^ 2)) * (1 + ω ^ 2)⁻¹ := by
      have hx2_pos : 0 < x ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hω4 : (1 + ω ^ 2) / 2 ≤ ω ^ 4 := by nlinarith [sq_nonneg (ω ^ 2 - 1), hω1]
      have hmul : (8 * k ^ 2 / (γ ^ 2 * m ^ 2)) * (16 * γ ^ 2 * x ^ 2) =
          2 * (64 * k ^ 2 / m ^ 2 * x ^ 2) := by field_simp [hγ.ne', hm.ne', hk.ne']; ring
      have h64 : ω ^ 4 ≤ 64 * k ^ 2 / m ^ 2 * x ^ 2 := by
        have := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 64 * k ^ 2 / m ^ 2)
        rwa [show 64 * k ^ 2 / m ^ 2 * (m ^ 2 / (64 * k ^ 2) * ω ^ 4) = ω ^ 4 by
          field_simp [hm.ne', hk.ne']] at this
      linarith
    exact (hle.trans hbound2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
private lemma continuous_aCoeff_bCoeff (C : MagneticChain) (j : ℕ) :
    Continuous (fun ω : ℝ ↦ C.aCoeff ω j) ∧ Continuous (fun ω : ℝ ↦ C.bCoeff ω j) := by
  by_cases hj : j < C.N
  · exact ⟨by simp_rw [MagneticChain.aCoeff_lt C _ hj]; fun_prop,
      by simp_rw [MagneticChain.bCoeff_lt C _ hj]; fun_prop⟩
  · exact ⟨by simp_rw [MagneticChain.aCoeff_ge C _ (le_of_not_gt hj)]; exact continuous_const,
      by simp_rw [MagneticChain.bCoeff_ge C _ (le_of_not_gt hj)]; exact continuous_const⟩
private lemma continuous_recur_twoStep (C : MagneticChain) (s : Bool) (u : ℝ → ℕ → ℝ)
    (h0 : Continuous fun ω ↦ u ω 0) (h1 : Continuous fun ω ↦ u ω 1)
    (hstep : ∀ ω j, u ω (j + 2) =
      (C.aCoeff ω (j + 1) + (if s then (1 : ℝ) else -1) * C.bCoeff ω (j + 1)) * u ω (j + 1) -
        u ω j) (n : ℕ) : Continuous (fun ω ↦ u ω n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more j ih0 ih1 =>
    simp_rw [hstep _ j]
    exact (((continuous_aCoeff_bCoeff C (j + 1)).1.add
      (continuous_const.mul (continuous_aCoeff_bCoeff C (j + 1)).2)).mul ih1).sub ih0

/-- Continuity of the characteristic denominator `C.charDenom ω s n` in frequency `ω`. -/
theorem continuous_charDenom (C : MagneticChain) (s : Bool) (n : ℕ) :
    Continuous (fun ω : ℝ ↦ C.charDenom ω s n) := by
  have hF : ∀ k, Continuous fun ω ↦ C.recurF ω s k := continuous_recur_twoStep C s _
    (by simp_rw [MagneticChain.recurF_zero]; exact continuous_const)
    (by simp_rw [MagneticChain.recurF_one]
        exact (continuous_aCoeff_bCoeff C 0).1.add
          (continuous_const.mul (continuous_aCoeff_bCoeff C 0).2))
    (fun ω j ↦ C.recurF_succ_succ ω s j)
  have hG : ∀ k, Continuous fun ω ↦ C.recurG ω s k := continuous_recur_twoStep C s _
    (by simp_rw [MagneticChain.recurG_zero]; exact continuous_const)
    (by simp_rw [MagneticChain.recurG_one]; exact continuous_const)
    (fun ω j ↦ C.recurG_succ_succ ω s j)
  simp_rw [MagneticChain.charDenom_def]
  have h1 := Complex.continuous_ofReal.comp (hF n)
  have h2 := Complex.continuous_ofReal.comp (hF (n - 1))
  have h3 := Complex.continuous_ofReal.comp (hG n)
  have h4 := Complex.continuous_ofReal.comp (hG (n - 1)); fun_prop
private lemma measurable_charDenom_inv_sq (C : MagneticChain) (s : Bool) (n : ℕ) :
    Measurable (fun ω : ℝ ↦ ω ^ 2 * ‖C.charDenom ω s n‖⁻¹ ^ 2) :=
  (continuous_pow 2).measurable.mul
    (((continuous_charDenom C s n).norm.measurable.inv).pow_const 2)

/-- Dominated convergence to zero for the out-of-band integral on `[0, ∞) \ (ω^s(0), ω^s(π))`. -/
theorem tendsto_integral_outOfBand_charDenom_inv_sq {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Tendsto (fun N : ℕ ↦
        ∫ ω in Set.Ici (0 : ℝ) \ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi),
          ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 0) := by
  let O := Set.Ici (0 : ℝ) \ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)
  obtain ⟨M, _, hout⟩ := exists_outOfBand_uniform_bound hm hk hγ e B
  let bound : ℝ → ℝ := fun ω ↦ M * (1 + ω ^ 2)⁻¹
  have hF_meas : ∀ᶠ N in atTop, AEStronglyMeasurable
      (fun ω : ℝ ↦ ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      (volume.restrict O) := Eventually.of_forall fun N ↦
    (measurable_charDenom_inv_sq (MagneticChain.uniform N m k e γ B bc) s N).aestronglyMeasurable
  have h_bound : ∀ᶠ N in atTop, ∀ᵐ ω ∂(volume.restrict O),
      ‖ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2‖ ≤ bound ω := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine (ae_restrict_iff' (measurableSet_Ici.diff measurableSet_Ioo)).mpr
      (Eventually.of_forall fun ω hωO ↦ ?_)
    have hmem := (mem_outOfBand_iff hm hk e B s).mp hωO
    rw [Real.norm_of_nonneg (by positivity)]; exact hout bc s hN hmem.1 hmem.2
  have h_lim : ∀ᵐ ω ∂(volume.restrict O), Tendsto
      (fun N : ℕ ↦ ω ^ 2 * ‖(MagneticChain.uniform N m k e γ B bc).charDenom ω s N‖⁻¹ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    refine ae_iff.mpr ?_; rw [Measure.restrict_apply' (measurableSet_Ici.diff measurableSet_Ioo)]
    have hE_fin : ({0, bandFreq m k e B s 0, bandFreq m k e B s Real.pi} : Set ℝ).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    refine measure_mono_null (fun ω ⟨hnt, hωO⟩ ↦ ?_) (hE_fin.countable.measure_zero volume)
    by_contra hnot_pts; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_pts
    have hnotIcc : ω ∉ Set.Icc (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) := by
      rintro ⟨h0, hpi⟩; rcases eq_or_lt_of_le h0 with h0' | h0'
      · exact hnot_pts.2.1 h0'.symm
      · rcases eq_or_lt_of_le hpi with hpi' | hpi'
        · exact hnot_pts.2.2 hpi'
        · exact hωO.2 ⟨h0', hpi'⟩
    exact hnt (tendsto_out_of_band_charDenom_inv_sq hm hk hγ e B bc s
      (lt_of_le_of_ne hωO.1 (Ne.symm hnot_pts.1)) hnotIcc)
  simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    (integrable_inv_one_add_sq.const_mul M).integrableOn h_lim

end Papers.arxiv_2106_12069
