module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2102_03823.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Appendix A: General Results for Snowdrift-Type Games (Sections 1–4)

This module formalizes Sections 1–4 of Appendix A (`\subsection{General results for
Snowdrift-type games}`, ``, lines 562–727) of Jacek Miȩkisz and Marek Bodnar,
*"Evolution of populations with strategy-dependent time delays"* (`arXiv:2102.03823v1`):
pure-state population eigenvalues via the principal Lambert $W$ branch (Remark A.1), column-shift
and scalar-multiplication invariance for non-delayed / equal-delay games vs. non-invariance when
$\tau_C \neq \tau_D$ (lines 590–593), comparison of interior stationary frequencies with the
non-delayed mixed Nash equilibrium when $\bar\lambda > 0$ (Proposition A.2), boundary-sign criteria
and existence of interior roots of $F$ (Equations (A.3)–(A.4), Theorem A.3, Corollaries A.4–A.5),
and explicit derivative, strict monotonicity, and uniqueness of interior roots of $F$ (Theorem A.6,
Corollary A.7, Remark A.8). The small-$\tau_C$ analysis for $d = 0$ (Proposition A.9, Remark A.10,
Equation (A.5)) is formalized in `Papers.arxiv_2102_03823.SnowdriftSmallTauC`.

## Main declarations

* `Papers.arxiv_2102_03823.isStationaryPopEigenvalue_zero_iff`,
  `Papers.arxiv_2102_03823.isStationaryPopEigenvalue_one_iff`,
  `Papers.arxiv_2102_03823.not_isStationaryPopEigenvalue_zero_unshifted`,
  `Papers.arxiv_2102_03823.not_isStationaryPopEigenvalue_one_unshifted`: Remark A.1
  (``, Equations (A.1)–(A.2)).
* `Papers.arxiv_2102_03823.lt_mixedNashFreq_of_stationaryEigenvalue_pos`,
  `Papers.arxiv_2102_03823.mixedNashFreq_lt_of_stationaryEigenvalue_pos`,
  `Papers.arxiv_2102_03823.cmp_mixedNashFreq_of_stationaryEigenvalue_pos`,
  `Papers.arxiv_2102_03823.witness_prop_eig_nonvacuous`: Proposition A.2 (``).
* `Papers.arxiv_2102_03823.cStar`, `Papers.arxiv_2102_03823.cStarPrinted`,
  `Papers.arxiv_2102_03823.dStar`, `Papers.arxiv_2102_03823.dStarPrinted`,
  `Papers.arxiv_2102_03823.stationaryFun_one_pos_iff`,
  `Papers.arxiv_2102_03823.stationaryFun_one_neg_iff`,
  `Papers.arxiv_2102_03823.stationaryFun_zero_pos_iff`,
  `Papers.arxiv_2102_03823.stationaryFun_zero_neg_iff`,
  `Papers.arxiv_2102_03823.counterexample_thm_brzeg_A_printed`,
  `Papers.arxiv_2102_03823.counterexample_thm_brzeg_B_printed`,
  `Papers.arxiv_2102_03823.not_one_lt_and_lt_cStar`,
  `Papers.arxiv_2102_03823.stationaryFun_zero_ne_inverted_printed`,
  `Papers.arxiv_2102_03823.counterexample_cor_brzeg_B_printed_header`,
  `Papers.arxiv_2102_03823.continuousOn_stationaryFun_of_pos`,
  `Papers.arxiv_2102_03823.continuousOn_stationaryFun_Icc`,
  `Papers.arxiv_2102_03823.exists_interior_root_stationaryFun`: Equations (A.3)–(A.4),
  Theorem A.3, Corollaries A.4–A.5 (``, ``, ``,
  ``).
* `Papers.arxiv_2102_03823.hasDerivAt_stationaryFun`,
  `Papers.arxiv_2102_03823.strictAntiOn_stationaryFun_of_gt`,
  `Papers.arxiv_2102_03823.strictMonoOn_stationaryFun_of_lt`,
  `Papers.arxiv_2102_03823.strictAntiOn_stationaryFun_of_eq_or_eq`,
  `Papers.arxiv_2102_03823.strictMonoOn_stationaryFun_of_eq_or_eq`,
  `Papers.arxiv_2102_03823.eq_of_stationaryFun_eq_zero_of_eq_or_eq`,
  `Papers.arxiv_2102_03823.strictAntiOn_stationaryFun_Ioc_of_a_eq_b_d_zero`,
  `Papers.arxiv_2102_03823.strictMonoOn_stationaryFun_Ioc_of_a_eq_b_d_zero`,
  `Papers.arxiv_2102_03823.eq_of_stationaryFun_eq_zero_Ioc_of_a_eq_b_d_zero`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_stationaryFun_iff`,
  `Papers.arxiv_2102_03823.witness_thm_monoton_nonvacuous`: Theorem A.6 (``),
  Corollary A.7, Remark A.8.
* `Papers.arxiv_2102_03823.col0ShiftMatrix`, `Papers.arxiv_2102_03823.col1ShiftMatrix`,
  `Papers.arxiv_2102_03823.mixedNashFreq_col0ShiftMatrix`,
  `Papers.arxiv_2102_03823.mixedNashFreq_col1ShiftMatrix`,
  `Papers.arxiv_2102_03823.mixedNashFreq_smul`,
  `Papers.arxiv_2102_03823.isInteriorStationaryPair_col0ShiftMatrix_same_delay_iff`,
  `Papers.arxiv_2102_03823.isInteriorStationaryPair_col1ShiftMatrix_same_delay_iff`,
  `Papers.arxiv_2102_03823.isInteriorStationaryPair_smul_same_delay_iff`,
  `Papers.arxiv_2102_03823.exists_snowdrift_scaling_changes_rootCount_and_freq`,
  `Papers.arxiv_2102_03823.exists_snowdrift_colShift_changes_rootCount_and_freq`:
  column-shift and scalar-multiplication invariance vs. unequal-delay non-invariance
  (lines 590–593).

## Source correspondence

* Remark A.1 (``, Equations (A.1) `` and (A.2)
  ``, lines 575–585): `isStationaryPopEigenvalue_zero_iff`,
  `isStationaryPopEigenvalue_one_iff`, `not_isStationaryPopEigenvalue_zero_unshifted`,
  `not_isStationaryPopEigenvalue_one_unshifted`.
* Column-shift and positive-scaling invariance for zero / equal delays vs. non-invariance for
  $\tau_C \neq \tau_D$ (Appendix A, Section 1, lines 590–593): `col0ShiftMatrix`,
  `col1ShiftMatrix`, `mixedNashFreq_col0ShiftMatrix`, `mixedNashFreq_col1ShiftMatrix`,
  `mixedNashFreq_smul`, `isInteriorStationaryPair_col0ShiftMatrix_same_delay_iff`,
  `isInteriorStationaryPair_col1ShiftMatrix_same_delay_iff`,
  `isInteriorStationaryPair_smul_same_delay_iff`,
  `exists_snowdrift_scaling_changes_rootCount_and_freq`,
  `exists_snowdrift_colShift_changes_rootCount_and_freq`.
* Proposition A.2 (``, lines 598–616):
  `lt_mixedNashFreq_of_stationaryEigenvalue_pos`, `mixedNashFreq_lt_of_stationaryEigenvalue_pos`,
  `cmp_mixedNashFreq_of_stationaryEigenvalue_pos`, `witness_prop_eig_nonvacuous`.
* Equation (A.3) (``), Theorem A.3 (``), Equation (A.4)
  (``), Corollaries A.4–A.5 (``, lines 618–700):
  `cStar`, `cStarPrinted`, `dStar`, `dStarPrinted`, `stationaryFun_one_pos_iff`,
  `stationaryFun_one_neg_iff`, `stationaryFun_zero_pos_iff`, `stationaryFun_zero_neg_iff`,
  `counterexample_thm_brzeg_A_printed`, `counterexample_thm_brzeg_B_printed`,
  `not_one_lt_and_lt_cStar`, `stationaryFun_zero_ne_inverted_printed`,
  `counterexample_cor_brzeg_B_printed_header`, `exists_interior_root_stationaryFun`.
* Theorem A.6 (``), Corollary A.7, Remark A.8 (lines 704–727):
  `hasDerivAt_stationaryFun`, `strictAntiOn_stationaryFun_of_gt`,
  `strictMonoOn_stationaryFun_of_lt`, `strictAntiOn_stationaryFun_of_eq_or_eq`,
  `strictMonoOn_stationaryFun_of_eq_or_eq`, `eq_of_stationaryFun_eq_zero_of_eq_or_eq`,
  `strictAntiOn_stationaryFun_Ioc_of_a_eq_b_d_zero`,
  `strictMonoOn_stationaryFun_Ioc_of_a_eq_b_d_zero`,
  `eq_of_stationaryFun_eq_zero_Ioc_of_a_eq_b_d_zero`,
  `existsUnique_interior_root_stationaryFun_iff`, `witness_thm_monoton_nonvacuous`.

## Formalization Notes

* **Remark A.1 (Equations (A.1)–(A.2), lines 577–583)**: Solving
  $\lambda + 1 = d e^{-\lambda \tau_D}$ yields
  $(\lambda + 1) \tau_D e^{(\lambda + 1) \tau_D} = d \tau_D e^{\tau_D}$, hence
  $\lambda = W_0(d \tau_D e^{\tau_D}) / \tau_D - 1$ (and
  $\lambda = W_0(a \tau_C e^{\tau_C}) / \tau_C - 1$ at $\bar x = 1$). The printed equations omit
  the $-1$ shift (`not_isStationaryPopEigenvalue_zero_unshifted`,
  `not_isStationaryPopEigenvalue_one_unshifted`).
* **Equation (A.3), Theorem A.3, Corollary A.4 (lines 621–695)**:
  1. Solving $\frac{a}{c} = (u^*)^{1 - \tau_D / \tau_C}$ with
     $u^* = \frac{a \tau_C}{W_0(a \tau_C e^{\tau_C})}$ and
     $\frac{b}{d} = (v^*)^{1 - \tau_D / \tau_C}$
     with $v^* = \frac{b \tau_C}{W_0(b \tau_C e^{\tau_C})}$ gives prefactor exponents
     $a^{+\tau_D / \tau_C}$ and $b^{+\tau_D / \tau_C}$, whereas (A.3) prints
     $a^{-\tau_D / \tau_C}$ and $b^{-\tau_D / \tau_C}$ (`counterexample_thm_brzeg_A_printed`,
     `counterexample_thm_brzeg_B_printed`). Both $c^*(a)$ and $d^*(b)$ genuinely depend on
     $\tau_C$ because $F(0) = \frac{1}{\tau_C - \tau_D} \ln(b/d) + 1 -
     d^{\tau_C / (\tau_C - \tau_D)} / b^{\tau_D / (\tau_C - \tau_D)}$.
  2. In the proof of Theorem A.3(A) (line 672), the condition is printed as $a > 1$ instead of
     $a < 1$; in fact $1 < a \land c < c^*(a)$ is vacuous when $\tau_D < \tau_C$ and $a < c$
     (`not_one_lt_and_lt_cStar`).
  3. In the proof of Theorem A.3(B) (line 678), the display for $F(0)$ inverts both ratios,
     writing $\ln(d/b)$ and $(b/d)^{\tau_C / (\tau_C - \tau_D)}$
     (`stationaryFun_zero_ne_inverted_printed`).
  4. Theorem A.3(B) and Corollary A.4(B) write $b^*(b)$ for $d^*(b)$, and Corollary A.4(B)
     (line 690) prints $F(0) > 0$ in its header instead of $F(0) < 0$
     (`counterexample_cor_brzeg_B_printed_header`, confirmed by Corollary A.5, line 698).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03823

open Filter Set
open scoped Topology

/-! ### 1. Remark A.1: Pure-state eigenvalues via the Lambert $W$ function -/

private theorem add_one_eq_mul_exp_neg_iff_lambertW {p τ μ : ℝ} (hp : 0 < p) (hτ : 0 < τ) :
    μ + 1 = p * Real.exp (-μ * τ) ↔ μ = Real.lambertW (p * τ * Real.exp τ) / τ - 1 := by
  have harg_pos : 0 < p * τ * Real.exp τ := mul_pos (mul_pos hp hτ) (Real.exp_pos τ)
  have harg_ge : -Real.exp (-1) ≤ p * τ * Real.exp τ := by
    linarith [Real.exp_pos (-1), harg_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hμ1_pos : 0 < μ + 1 := h.symm ▸ mul_pos hp (Real.exp_pos (-μ * τ))
    have hW : Real.lambertW (p * τ * Real.exp τ) = (μ + 1) * τ := by
      rw [Real.lambertW_eq_iff harg_ge (by linarith [mul_pos hμ1_pos hτ])]
      calc (μ + 1) * τ * Real.exp ((μ + 1) * τ)
          = p * τ * (Real.exp (-μ * τ) * Real.exp ((μ + 1) * τ)) := by rw [h]; ring
        _ = p * τ * Real.exp (-μ * τ + (μ + 1) * τ) := by rw [← Real.exp_add]
        _ = p * τ * Real.exp τ := by ring_nf
    rw [hW, mul_div_cancel_right₀ _ hτ.ne', add_sub_cancel_right]
  · have hW_eq : (μ + 1) * τ = Real.lambertW (p * τ * Real.exp τ) := by
      rw [h]; field_simp [hτ.ne']; ring
    have hmul := Real.lambertW_mul_exp harg_ge
    rw [← hW_eq, show (μ + 1) * τ = μ * τ + τ by ring, Real.exp_add] at hmul
    have h1 := mul_right_cancel₀ (mul_ne_zero hτ.ne' (Real.exp_ne_zero τ))
      (show (μ + 1) * Real.exp (μ * τ) * (τ * Real.exp τ) = p * (τ * Real.exp τ) by
        linarith [hmul])
    calc μ + 1 = (μ + 1) * Real.exp (μ * τ) * Real.exp (-μ * τ) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = p * Real.exp (-μ * τ) := by rw [h1]

/-- **Remark A.1 (``, Equation (A.1) ``)**: For
$\bar x = 0$ with $d > 0$ and $\tau_D > 0$,
$\mu + 1 = d e^{-\mu \tau_D} \iff \mu = W_0(d \tau_D e^{\tau_D}) / \tau_D - 1$. -/
theorem isStationaryPopEigenvalue_zero_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD μ : ℝ}
    (hd : 0 < U 1 1) (hτD : 0 < τD) :
    IsStationaryPopEigenvalue U τC τD 0 μ ↔
      μ = Real.lambertW (U 1 1 * τD * Real.exp τD) / τD - 1 := by
  rw [isStationaryPopEigenvalue_iff]
  simp only [zero_mul, sub_zero, one_mul, payoffD_zero, zero_add]
  exact add_one_eq_mul_exp_neg_iff_lambertW hd hτD

/-- **Remark A.1 (``, Equation (A.2) ``)**: For
$\bar x = 1$ with $a > 0$ and $\tau_C > 0$,
$\mu + 1 = a e^{-\mu \tau_C} \iff \mu = W_0(a \tau_C e^{\tau_C}) / \tau_C - 1$. -/
theorem isStationaryPopEigenvalue_one_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD μ : ℝ}
    (ha : 0 < U 0 0) (hτC : 0 < τC) :
    IsStationaryPopEigenvalue U τC τD 1 μ ↔
      μ = Real.lambertW (U 0 0 * τC * Real.exp τC) / τC - 1 := by
  rw [isStationaryPopEigenvalue_iff]
  simp only [one_mul, sub_self, zero_mul, payoffC_one, add_zero]
  exact add_one_eq_mul_exp_neg_iff_lambertW ha hτC

/-- Counterexample to the unshifted formula printed in Remark A.1, Equation (A.1)
(``). -/
theorem not_isStationaryPopEigenvalue_zero_unshifted :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 1 1 1
    ¬ IsStationaryPopEigenvalue U 1 1 0
      (Real.lambertW (U 1 1 * 1 * Real.exp 1) / 1) := by
  dsimp only
  rw [isStationaryPopEigenvalue_zero_iff (by simp) (by norm_num)]
  simp [Real.lambertW_exp_one]

/-- Counterexample to the unshifted formula printed in Remark A.1, Equation (A.2)
(``). -/
theorem not_isStationaryPopEigenvalue_one_unshifted :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 1 1 1
    ¬ IsStationaryPopEigenvalue U 1 1 1
      (Real.lambertW (U 0 0 * 1 * Real.exp 1) / 1) := by
  dsimp only
  rw [isStationaryPopEigenvalue_one_iff (by simp) (by norm_num)]
  simp [Real.lambertW_exp_one]

/-! ### 2. Proposition A.2: Comparison with the non-delayed mixed Nash frequency -/

/-- **Proposition A.2 (``, first bullet)**: If $U$ has non-negative entries,
$a < c$, $d < b$, $\bar x \in (0, 1)$, $\bar\lambda(\bar x) > 0$, and $\tau_D < \tau_C$, then
$\bar x < x^* = \mathrm{mixedNashFreq}(U)$. -/
theorem lt_mixedNashFreq_of_stationaryEigenvalue_pos
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hU : IsNonnegPayoffMatrix U) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hx : xBar ∈ Set.Ioo 0 1)
    (heig : 0 < stationaryEigenvalue U τC τD xBar) (hτ : τD < τC) :
    xBar < mixedNashFreq U := by
  have hC : 0 < payoffC U xBar := payoffC_pos_of_b_pos hU.zero_zero (hU.one_one.trans_lt hdb) hx
  have hD : 0 < payoffD U xBar := payoffD_pos_of_c_pos (hU.zero_zero.trans_lt hac) hU.one_one hx
  rw [stationaryEigenvalue_def] at heig
  have hlog_pos := pos_of_mul_pos_right heig (one_div_nonneg.mpr (sub_pos.mpr hτ).le)
  have hDC := (one_lt_div hD).mp ((Real.log_pos_iff (div_nonneg hC.le hD.le)).mp hlog_pos)
  rw [payoffC_def, payoffD_def] at hDC
  rw [mixedNashFreq_def, lt_div_iff₀ (by linarith)]
  linarith

/-- **Proposition A.2 (``, second bullet)**: If $U$ has non-negative entries,
$a < c$, $d < b$, $\bar x \in (0, 1)$, $\bar\lambda(\bar x) > 0$, and $\tau_C < \tau_D$, then
$x^* = \mathrm{mixedNashFreq}(U) < \bar x$. -/
theorem mixedNashFreq_lt_of_stationaryEigenvalue_pos
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hU : IsNonnegPayoffMatrix U) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hx : xBar ∈ Set.Ioo 0 1)
    (heig : 0 < stationaryEigenvalue U τC τD xBar) (hτ : τC < τD) :
    mixedNashFreq U < xBar := by
  have hC : 0 < payoffC U xBar := payoffC_pos_of_b_pos hU.zero_zero (hU.one_one.trans_lt hdb) hx
  have hD : 0 < payoffD U xBar := payoffD_pos_of_c_pos (hU.zero_zero.trans_lt hac) hU.one_one hx
  rw [stationaryEigenvalue_def] at heig
  have hinv_neg : 1 / (τC - τD) < 0 := one_div_neg.mpr (sub_neg.mpr hτ)
  have hlog_neg : Real.log (payoffC U xBar / payoffD U xBar) < 0 := by
    by_contra hge
    push Not at hge
    linarith [mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hge]
  have hCD := (div_lt_one hD).mp ((Real.log_neg_iff (div_pos hC hD)).mp hlog_neg)
  rw [payoffC_def, payoffD_def] at hCD
  rw [mixedNashFreq_def, div_lt_iff₀ (by linarith)]
  linarith

/-- **Proposition A.2 (``, combined statement)**. -/
theorem cmp_mixedNashFreq_of_stationaryEigenvalue_pos
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hU : IsNonnegPayoffMatrix U) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hx : xBar ∈ Set.Ioo 0 1)
    (heig : 0 < stationaryEigenvalue U τC τD xBar) :
    (τD < τC → xBar < mixedNashFreq U) ∧ (τC < τD → mixedNashFreq U < xBar) :=
  ⟨lt_mixedNashFreq_of_stationaryEigenvalue_pos hU hac hdb hx heig,
    mixedNashFreq_lt_of_stationaryEigenvalue_pos hU hac hdb hx heig⟩

/-! ### 3. Theorem A.3, Corollary A.4 & Corollary A.5: Boundary signs and existence of roots -/

/-- Printed threshold $c^*(a)$ from Equation (A.3) (``), with the sign typo
$-\tau_D / \tau_C$ in the exponent of $a$. -/
def cStarPrinted (τC τD a : ℝ) : ℝ :=
  a ^ (-τD / τC) * (Real.lambertW (a * τC * Real.exp τC) / τC) ^ (1 - τD / τC)

/-- Definitional unfolding of `cStarPrinted`. -/
theorem cStarPrinted_def (τC τD a : ℝ) :
    cStarPrinted τC τD a =
      a ^ (-τD / τC) * (Real.lambertW (a * τC * Real.exp τC) / τC) ^ (1 - τD / τC) := by rfl

/-- Threshold $c^*(a)$ characterizing the sign of $F(1)$ in Theorem A.3(A) and Corollary A.4(A)
(Equation (A.3), ``). -/
def cStar (τC τD a : ℝ) : ℝ :=
  a ^ (τD / τC) * (Real.lambertW (a * τC * Real.exp τC) / τC) ^ (1 - τD / τC)

/-- Definitional unfolding of `cStar`. -/
theorem cStar_def (τC τD a : ℝ) :
    cStar τC τD a =
      a ^ (τD / τC) * (Real.lambertW (a * τC * Real.exp τC) / τC) ^ (1 - τD / τC) := by rfl

/-- Printed threshold $d^*(b)$ from Equation (A.3) (``), with the sign typo
$-\tau_D / \tau_C$ in the exponent of $b$. -/
def dStarPrinted (τC τD b : ℝ) : ℝ :=
  b ^ (-τD / τC) * (Real.lambertW (b * τC * Real.exp τC) / τC) ^ (1 - τD / τC)

/-- Definitional unfolding of `dStarPrinted`. -/
theorem dStarPrinted_def (τC τD b : ℝ) :
    dStarPrinted τC τD b =
      b ^ (-τD / τC) * (Real.lambertW (b * τC * Real.exp τC) / τC) ^ (1 - τD / τC) := by rfl

/-- Threshold $d^*(b)$ characterizing the sign of $F(0)$ in Theorem A.3(B) and Corollary A.4(B)
(Equation (A.3), ``). Note that $F(0)$ depends on $b = U_C(0)$, $d = U_D(0)$, and
$\tau_C$ in the same way that $F(1)$ depends on $a = U_C(1)$, $c = U_D(1)$, and $\tau_C$, so
`dStar τC τD b = cStar τC τD b`. -/
def dStar (τC τD b : ℝ) : ℝ :=
  b ^ (τD / τC) * (Real.lambertW (b * τC * Real.exp τC) / τC) ^ (1 - τD / τC)

/-- Definitional unfolding of `dStar`. -/
theorem dStar_def (τC τD b : ℝ) :
    dStar τC τD b =
      b ^ (τD / τC) * (Real.lambertW (b * τC * Real.exp τC) / τC) ^ (1 - τD / τC) := by rfl

private def boundaryAuxFun (τC p u : ℝ) : ℝ := (1 / τC) * Real.log u + 1 - p / u
private def boundaryAuxRoot (τC p : ℝ) : ℝ := (p * τC) / Real.lambertW (p * τC * Real.exp τC)

private lemma boundaryAuxRoot_pos {τC p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    0 < boundaryAuxRoot τC p :=
  div_pos (mul_pos hp hτC) (Real.lambertW_pos (mul_pos (mul_pos hp hτC) (Real.exp_pos τC)))

private lemma boundaryAuxFun_strictMonoOn {τC p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    StrictMonoOn (boundaryAuxFun τC p) (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ _ hlt
  change (1 / τC) * Real.log u₁ + 1 - p / u₁ < (1 / τC) * Real.log u₂ + 1 - p / u₂
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_log hu₁ hlt) (one_div_pos.mpr hτC),
    div_lt_div_of_pos_left hp hu₁ hlt]

private lemma boundaryAuxFun_root {τC p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    boundaryAuxFun τC p (boundaryAuxRoot τC p) = 0 := by
  set w := Real.lambertW (p * τC * Real.exp τC)
  have harg_pos : 0 < p * τC * Real.exp τC := mul_pos (mul_pos hp hτC) (Real.exp_pos τC)
  have hw_pos : 0 < w := Real.lambertW_pos harg_pos
  have hmul : w * Real.exp w = p * τC * Real.exp τC :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1), harg_pos])
  have hu_exp : boundaryAuxRoot τC p = Real.exp (w - τC) := by
    change (p * τC) / w = Real.exp (w - τC)
    rw [Real.exp_sub, div_eq_div_iff hw_pos.ne' (Real.exp_ne_zero τC)]
    linarith [hmul]
  have hdiv_u : p / boundaryAuxRoot τC p = w / τC := by
    change p / ((p * τC) / w) = w / τC
    field_simp [hp.ne', hτC.ne', hw_pos.ne']
  change (1 / τC) * Real.log (boundaryAuxRoot τC p) + 1 - p / boundaryAuxRoot τC p = 0
  rw [hdiv_u, hu_exp, Real.log_exp]
  field_simp [hτC.ne']
  ring

private lemma boundaryAuxFun_pos_iff {τC p u : ℝ} (hτC : 0 < τC) (hp : 0 < p) (hu : 0 < u) :
    0 < boundaryAuxFun τC p u ↔ boundaryAuxRoot τC p < u := by
  rw [← boundaryAuxFun_root hτC hp]
  exact (boundaryAuxFun_strictMonoOn hτC hp).lt_iff_lt (boundaryAuxRoot_pos hτC hp) hu

private lemma boundaryAuxFun_neg_iff {τC p u : ℝ} (hτC : 0 < τC) (hp : 0 < p) (hu : 0 < u) :
    boundaryAuxFun τC p u < 0 ↔ u < boundaryAuxRoot τC p := by
  rw [← boundaryAuxFun_root hτC hp]
  exact (boundaryAuxFun_strictMonoOn hτC hp).lt_iff_lt hu (boundaryAuxRoot_pos hτC hp)

private lemma boundaryAuxRoot_lt_one_iff {τC p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    boundaryAuxRoot τC p < 1 ↔ p < 1 := by
  rw [← boundaryAuxFun_pos_iff hτC hp zero_lt_one]
  change 0 < (1 / τC) * Real.log 1 + 1 - p / 1 ↔ p < 1
  simp only [Real.log_one, mul_zero, zero_add, div_one, sub_pos]

private lemma one_le_boundaryAuxRoot_iff {τC p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    1 ≤ boundaryAuxRoot τC p ↔ 1 ≤ p := by
  rw [← not_lt, boundaryAuxRoot_lt_one_iff hτC hp, not_lt]

private lemma stationaryFun_eq_boundaryAuxFun
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hτC : 0 < τC) (hτ : τC ≠ τD) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x) :
    stationaryFun U τC τD x =
      boundaryAuxFun τC (payoffC U x) ((payoffC U x / payoffD U x) ^ (τC / (τC - τD))) := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  rw [stationaryFun_def]
  change (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1 -
      (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) =
    (1 / τC) * Real.log ((payoffC U x / payoffD U x) ^ (τC / (τC - τD))) + 1 -
      payoffC U x / (payoffC U x / payoffD U x) ^ (τC / (τC - τD))
  have hlog : (1 / τC) * Real.log ((payoffC U x / payoffD U x) ^ (τC / (τC - τD))) =
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) := by
    rw [Real.log_rpow (div_pos hC hD)]
    field_simp [hτC.ne', hΔ]
  have hpow : payoffC U x / (payoffC U x / payoffD U x) ^ (τC / (τC - τD)) =
      (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) := by
    have hexp : τC / (τC - τD) = (τD / (τC - τD)) + 1 := by field_simp [hΔ]; ring
    rw [Real.div_rpow hC.le hD.le, hexp, Real.rpow_add_one hC.ne']
    field_simp [hC.ne', (Real.rpow_pos_of_pos hC _).ne', (Real.rpow_pos_of_pos hD _).ne']
  rw [hlog, hpow]

private lemma cStar_eq_mul_boundaryAuxRoot_rpow {τC τD p : ℝ} (hτC : 0 < τC) (hp : 0 < p) :
    cStar τC τD p = p * (boundaryAuxRoot τC p) ^ (-(1 - τD / τC)) := by
  have hw_pos := Real.lambertW_pos (mul_pos (mul_pos hp hτC) (Real.exp_pos τC))
  have hratio_pos : 0 < Real.lambertW (p * τC * Real.exp τC) / τC := div_pos hw_pos hτC
  rw [cStar_def]
  change p ^ (τD / τC) * (Real.lambertW (p * τC * Real.exp τC) / τC) ^ (1 - τD / τC) =
    p * ((p * τC) / Real.lambertW (p * τC * Real.exp τC)) ^ (-(1 - τD / τC))
  have hinv : (p * τC) / Real.lambertW (p * τC * Real.exp τC) =
      p * (Real.lambertW (p * τC * Real.exp τC) / τC)⁻¹ := by field_simp [hτC.ne', hw_pos.ne']
  have hp_rpow : p * p ^ (-(1 - τD / τC)) = p ^ (τD / τC) := by
    rw [mul_comm, ← Real.rpow_add_one hp.ne' (-(1 - τD / τC))]
    congr 1; ring
  rw [hinv, Real.mul_rpow hp.le (inv_nonneg.mpr hratio_pos.le),
    Real.inv_rpow hratio_pos.le, ← Real.rpow_neg hratio_pos.le, neg_neg, ← mul_assoc, hp_rpow]

private lemma rpow_lt_iff_of_mul_eq_one {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) : a < b ^ α ↔ a ^ β < b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Real.rpow_lt_rpow ha.le h hβ
    rwa [← Real.rpow_mul hb.le, hαβ, Real.rpow_one] at h1
  · have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg ha.le _) h hα
    rwa [← Real.rpow_mul ha.le, mul_comm, hαβ, Real.rpow_one] at h1

private lemma lt_rpow_iff_of_mul_eq_one {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) : b ^ α < a ↔ b < a ^ β :=
  (rpow_lt_iff_of_mul_eq_one hb ha hβ hα (mul_comm β α ▸ hαβ)).symm

private lemma boundaryAuxRoot_lt_rpow_iff_of_gt {τC τD p q : ℝ}
    (hτC : 0 < τC) (hτ : τD < τC) (hp : 0 < p) (hq : 0 < q) :
    boundaryAuxRoot τC p < (p / q) ^ (τC / (τC - τD)) ↔ q < cStar τC τD p := by
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hβ : 0 < 1 - τD / τC := by
    rw [show 1 - τD / τC = (τC - τD) / τC by field_simp [hτC.ne']]; exact div_pos hΔ hτC
  have hroot_pos := boundaryAuxRoot_pos hτC hp
  rw [rpow_lt_iff_of_mul_eq_one hroot_pos (div_pos hp hq) (div_pos hτC hΔ) hβ
      (by field_simp [hτC.ne', hΔ.ne']),
    cStar_eq_mul_boundaryAuxRoot_rpow hτC hp, Real.rpow_neg hroot_pos.le,
    lt_div_iff₀ hq, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hroot_pos _), mul_comm]

private lemma rpow_lt_boundaryAuxRoot_iff_of_gt {τC τD p q : ℝ}
    (hτC : 0 < τC) (hτ : τD < τC) (hp : 0 < p) (hq : 0 < q) :
    (p / q) ^ (τC / (τC - τD)) < boundaryAuxRoot τC p ↔ cStar τC τD p < q := by
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hβ : 0 < 1 - τD / τC := by
    rw [show 1 - τD / τC = (τC - τD) / τC by field_simp [hτC.ne']]; exact div_pos hΔ hτC
  have hroot_pos := boundaryAuxRoot_pos hτC hp
  rw [lt_rpow_iff_of_mul_eq_one hroot_pos (div_pos hp hq) (div_pos hτC hΔ) hβ
      (by field_simp [hτC.ne', hΔ.ne']),
    cStar_eq_mul_boundaryAuxRoot_rpow hτC hp, Real.rpow_neg hroot_pos.le,
    div_lt_iff₀ hq, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hroot_pos _), mul_comm]

private lemma boundaryAuxRoot_lt_rpow_iff_of_lt {τC τD p q : ℝ}
    (hτC : 0 < τC) (hτ : τC < τD) (hp : 0 < p) (hq : 0 < q) :
    boundaryAuxRoot τC p < (p / q) ^ (τC / (τC - τD)) ↔ cStar τC τD p < q := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hβ : 0 < -(1 - τD / τC) := by
    rw [show -(1 - τD / τC) = (τD - τC) / τC by field_simp [hτC.ne']; ring]
    exact div_pos hΔ hτC
  rw [show (p / q) ^ (τC / (τC - τD)) = (q / p) ^ (τC / (τD - τC)) by
    rw [show τC / (τC - τD) = -(τC / (τD - τC)) by rw [← neg_div_neg_eq, neg_sub]; ring,
      Real.rpow_neg (div_nonneg hp.le hq.le), ← Real.inv_rpow (div_nonneg hp.le hq.le), inv_div]]
  rw [rpow_lt_iff_of_mul_eq_one (boundaryAuxRoot_pos hτC hp) (div_pos hq hp) (div_pos hτC hΔ) hβ
      (by field_simp [hτC.ne', hΔ.ne']; ring),
    cStar_eq_mul_boundaryAuxRoot_rpow hτC hp, lt_div_iff₀ hp, mul_comm]

private lemma rpow_lt_boundaryAuxRoot_iff_of_lt {τC τD p q : ℝ}
    (hτC : 0 < τC) (hτ : τC < τD) (hp : 0 < p) (hq : 0 < q) :
    (p / q) ^ (τC / (τC - τD)) < boundaryAuxRoot τC p ↔ q < cStar τC τD p := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hβ : 0 < -(1 - τD / τC) := by
    rw [show -(1 - τD / τC) = (τD - τC) / τC by field_simp [hτC.ne']; ring]
    exact div_pos hΔ hτC
  rw [show (p / q) ^ (τC / (τC - τD)) = (q / p) ^ (τC / (τD - τC)) by
    rw [show τC / (τC - τD) = -(τC / (τD - τC)) by rw [← neg_div_neg_eq, neg_sub]; ring,
      Real.rpow_neg (div_nonneg hp.le hq.le), ← Real.inv_rpow (div_nonneg hp.le hq.le), inv_div]]
  rw [lt_rpow_iff_of_mul_eq_one (boundaryAuxRoot_pos hτC hp) (div_pos hq hp) (div_pos hτC hΔ) hβ
      (by field_simp [hτC.ne', hΔ.ne']; ring),
    cStar_eq_mul_boundaryAuxRoot_rpow hτC hp, div_lt_iff₀ hp, mul_comm]

private lemma one_lt_div_rpow_of_lt {p q τC τD : ℝ}
    (hp : 0 < p) (hpq : p < q) (hτC : 0 < τC) (hτ : τC < τD) :
    1 < (p / q) ^ (τC / (τC - τD)) := by
  have hqc : 0 < q := hp.trans hpq
  rw [show τC / (τC - τD) = -(τC / (τD - τC)) by rw [← neg_div_neg_eq, neg_sub]; ring,
    Real.rpow_neg (div_nonneg hp.le hqc.le), ← Real.inv_rpow (div_nonneg hp.le hqc.le), inv_div]
  exact Real.one_lt_rpow ((one_lt_div hp).mpr hpq) (div_pos hτC (sub_pos.mpr hτ))

private lemma div_rpow_lt_one_of_lt {p q τC τD : ℝ}
    (hq : 0 < q) (hqp : q < p) (hτC : 0 < τC) (hτ : τC < τD) :
    (p / q) ^ (τC / (τC - τD)) < 1 := by
  have hp : 0 < p := hq.trans hqp
  rw [show τC / (τC - τD) = -(τC / (τD - τC)) by rw [← neg_div_neg_eq, neg_sub]; ring,
    Real.rpow_neg (div_nonneg hp.le hq.le), ← Real.inv_rpow (div_nonneg hp.le hq.le), inv_div]
  exact Real.rpow_lt_one (div_nonneg hq.le hp.le) ((div_lt_one hp).mpr hqp)
    (div_pos hτC (sub_pos.mpr hτ))

/-- **Theorem A.3(A) (``, Equation (A.4) ``)**: Criterion for
$F(1) > 0$ when $0 < a < c$. -/
theorem stationaryFun_one_pos_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hac : U 0 0 < U 1 0) (hτC : 0 < τC) (hτ : τC ≠ τD) :
    0 < stationaryFun U τC τD 1 ↔
      (τD < τC ∧ U 0 0 < 1 ∧ U 1 0 < cStar τC τD (U 0 0)) ∨
        (τC < τD ∧ (U 0 0 < 1 ∨ cStar τC τD (U 0 0) < U 1 0)) := by
  have hc : 0 < U 1 0 := ha.trans hac
  rw [stationaryFun_eq_boundaryAuxFun hτC hτ (by simpa using ha) (by simpa using hc),
    payoffC_one, payoffD_one,
    boundaryAuxFun_pos_iff hτC ha (Real.rpow_pos_of_pos (div_pos ha hc) _)]
  rcases hτ.lt_or_gt with hlt | hgt
  · have hu_gt := one_lt_div_rpow_of_lt ha hac hτC hlt
    rw [boundaryAuxRoot_lt_rpow_iff_of_lt hτC hlt ha hc]
    refine ⟨fun hcc ↦ Or.inr ⟨hlt, Or.inr hcc⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, ha1 | hcc⟩)
    · linarith
    · exact (boundaryAuxRoot_lt_rpow_iff_of_lt hτC hlt ha hc).mp
        (((boundaryAuxRoot_lt_one_iff hτC ha).mpr ha1).trans hu_gt)
    · exact hcc
  · have hu_lt := Real.rpow_lt_one (div_nonneg ha.le hc.le) ((div_lt_one hc).mpr hac)
      (div_pos hτC (sub_pos.mpr hgt))
    refine ⟨fun hru ↦ Or.inl ⟨hgt, (boundaryAuxRoot_lt_one_iff hτC ha).mp (hru.trans hu_lt),
      (boundaryAuxRoot_lt_rpow_iff_of_gt hτC hgt ha hc).mp hru⟩, ?_⟩
    rintro (⟨_, _, hcc⟩ | ⟨h1, _⟩)
    · exact (boundaryAuxRoot_lt_rpow_iff_of_gt hτC hgt ha hc).mpr hcc
    · linarith

/-- **Corollary A.4(A) (``)**: Criterion for $F(1) < 0$ when $0 < a < c$. -/
theorem stationaryFun_one_neg_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hac : U 0 0 < U 1 0) (hτC : 0 < τC) (hτ : τC ≠ τD) :
    stationaryFun U τC τD 1 < 0 ↔
      (τD < τC ∧ (1 ≤ U 0 0 ∨ cStar τC τD (U 0 0) < U 1 0)) ∨
        (τC < τD ∧ 1 ≤ U 0 0 ∧ U 1 0 < cStar τC τD (U 0 0)) := by
  have hc : 0 < U 1 0 := ha.trans hac
  rw [stationaryFun_eq_boundaryAuxFun hτC hτ (by simpa using ha) (by simpa using hc),
    payoffC_one, payoffD_one,
    boundaryAuxFun_neg_iff hτC ha (Real.rpow_pos_of_pos (div_pos ha hc) _)]
  rcases hτ.lt_or_gt with hlt | hgt
  · have hu_gt := one_lt_div_rpow_of_lt ha hac hτC hlt
    refine ⟨fun hur ↦ Or.inr ⟨hlt, (one_le_boundaryAuxRoot_iff hτC ha).mp (hu_gt.le.trans hur.le),
      (rpow_lt_boundaryAuxRoot_iff_of_lt hτC hlt ha hc).mp hur⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, _, hcc⟩)
    · linarith
    · exact (rpow_lt_boundaryAuxRoot_iff_of_lt hτC hlt ha hc).mpr hcc
  · have hu_lt := Real.rpow_lt_one (div_nonneg ha.le hc.le) ((div_lt_one hc).mpr hac)
      (div_pos hτC (sub_pos.mpr hgt))
    rw [rpow_lt_boundaryAuxRoot_iff_of_gt hτC hgt ha hc]
    refine ⟨fun hcc ↦ Or.inl ⟨hgt, Or.inr hcc⟩, ?_⟩
    rintro (⟨_, ha1 | hcc⟩ | ⟨h1, _⟩)
    · exact (rpow_lt_boundaryAuxRoot_iff_of_gt hτC hgt ha hc).mp
        (hu_lt.trans_le ((one_le_boundaryAuxRoot_iff hτC ha).mpr ha1))
    · exact hcc
    · linarith

/-- **Theorem A.3(B) (``)**: Criterion for $F(0) > 0$ when $0 < d < b$. -/
theorem stationaryFun_zero_pos_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hd : 0 < U 1 1) (hdb : U 1 1 < U 0 1) (hτC : 0 < τC) (hτ : τC ≠ τD) :
    0 < stationaryFun U τC τD 0 ↔
      (τD < τC ∧ (U 0 1 < 1 ∨ U 1 1 < dStar τC τD (U 0 1))) ∨
        (τC < τD ∧ U 0 1 < 1 ∧ dStar τC τD (U 0 1) < U 1 1) := by
  have hb : 0 < U 0 1 := hd.trans hdb
  rw [stationaryFun_eq_boundaryAuxFun hτC hτ (by simpa using hb) (by simpa using hd),
    payoffC_zero, payoffD_zero,
    (by rw [dStar_def, cStar_def] : dStar τC τD (U 0 1) = cStar τC τD (U 0 1)),
    boundaryAuxFun_pos_iff hτC hb (Real.rpow_pos_of_pos (div_pos hb hd) _)]
  rcases hτ.lt_or_gt with hlt | hgt
  · have hv_lt := div_rpow_lt_one_of_lt hd hdb hτC hlt
    refine ⟨fun hrv ↦ Or.inr ⟨hlt, (boundaryAuxRoot_lt_one_iff hτC hb).mp (hrv.trans hv_lt),
      (boundaryAuxRoot_lt_rpow_iff_of_lt hτC hlt hb hd).mp hrv⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, _, hdd⟩)
    · linarith
    · exact (boundaryAuxRoot_lt_rpow_iff_of_lt hτC hlt hb hd).mpr hdd
  · have hv_gt := Real.one_lt_rpow ((one_lt_div hd).mpr hdb) (div_pos hτC (sub_pos.mpr hgt))
    rw [boundaryAuxRoot_lt_rpow_iff_of_gt hτC hgt hb hd]
    refine ⟨fun hdd ↦ Or.inl ⟨hgt, Or.inr hdd⟩, ?_⟩
    rintro (⟨_, hb1 | hdd⟩ | ⟨h1, _⟩)
    · exact (boundaryAuxRoot_lt_rpow_iff_of_gt hτC hgt hb hd).mp
        (((boundaryAuxRoot_lt_one_iff hτC hb).mpr hb1).trans hv_gt)
    · exact hdd
    · linarith

/-- **Corollary A.4(B) (``)**: Criterion for $F(0) < 0$ when $0 < d < b$. -/
theorem stationaryFun_zero_neg_iff {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hd : 0 < U 1 1) (hdb : U 1 1 < U 0 1) (hτC : 0 < τC) (hτ : τC ≠ τD) :
    stationaryFun U τC τD 0 < 0 ↔
      (τD < τC ∧ 1 ≤ U 0 1 ∧ dStar τC τD (U 0 1) < U 1 1) ∨
        (τC < τD ∧ (1 ≤ U 0 1 ∨ U 1 1 < dStar τC τD (U 0 1))) := by
  have hb : 0 < U 0 1 := hd.trans hdb
  rw [stationaryFun_eq_boundaryAuxFun hτC hτ (by simpa using hb) (by simpa using hd),
    payoffC_zero, payoffD_zero,
    (by rw [dStar_def, cStar_def] : dStar τC τD (U 0 1) = cStar τC τD (U 0 1)),
    boundaryAuxFun_neg_iff hτC hb (Real.rpow_pos_of_pos (div_pos hb hd) _)]
  rcases hτ.lt_or_gt with hlt | hgt
  · have hv_lt := div_rpow_lt_one_of_lt hd hdb hτC hlt
    rw [rpow_lt_boundaryAuxRoot_iff_of_lt hτC hlt hb hd]
    refine ⟨fun hdd ↦ Or.inr ⟨hlt, Or.inr hdd⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, hb1 | hdd⟩)
    · linarith
    · exact (rpow_lt_boundaryAuxRoot_iff_of_lt hτC hlt hb hd).mp
        (hv_lt.trans_le ((one_le_boundaryAuxRoot_iff hτC hb).mpr hb1))
    · exact hdd
  · have hv_gt := Real.one_lt_rpow ((one_lt_div hd).mpr hdb) (div_pos hτC (sub_pos.mpr hgt))
    refine ⟨fun hvr ↦ Or.inl ⟨hgt, (one_le_boundaryAuxRoot_iff hτC hb).mp (hv_gt.le.trans hvr.le),
      (rpow_lt_boundaryAuxRoot_iff_of_gt hτC hgt hb hd).mp hvr⟩, ?_⟩
    rintro (⟨_, _, hdd⟩ | ⟨h1, _⟩)
    · exact (rpow_lt_boundaryAuxRoot_iff_of_gt hτC hgt hb hd).mpr hdd
    · linarith

/-- Counterexample to the printed exponent $-\tau_D / \tau_C$ in $c^*(a)$ (`cStarPrinted`,
Equation (A.3)). -/
theorem counterexample_thm_brzeg_A_printed :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (1 / 4) 1 (1 / 2) 1
    0 < U 0 0 ∧ U 0 0 < U 1 0 ∧ (1 : ℝ) < 2 ∧ U 0 0 < 1 ∧ U 1 0 < cStarPrinted 2 1 (U 0 0) ∧
      stationaryFun U 2 1 1 = -Real.log 2 ∧ stationaryFun U 2 1 1 < 0 := by
  dsimp only
  have hF : stationaryFun (twoPlayerMatrix (1 / 4) 1 (1 / 2) 1) 2 1 1 = -Real.log 2 := by
    rw [stationaryFun_def, payoffC_one, payoffD_one]
    simp only [twoPlayerMatrix_zero_zero, twoPlayerMatrix_one_zero]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num,
      Real.log_inv, Real.rpow_two, Real.rpow_one]
    ring
  refine ⟨by simp, by simp; norm_num, by norm_num, by simp; norm_num, ?_, hF, ?_⟩
  · rw [cStarPrinted_def]
    simp only [twoPlayerMatrix_zero_zero, twoPlayerMatrix_one_zero]
    have hpow1 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hW_gt : (1 : ℝ) < Real.lambertW ((1 / 4 : ℝ) * 2 * Real.exp 2) := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
      have hlt : Real.exp 1 < (1 / 4 : ℝ) * 2 * Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hmono := Real.lambertW_strictMonoOn
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), Real.exp_pos 1]))
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), Real.exp_pos 2])) hlt
      rwa [Real.lambertW_exp_one] at hmono
    have hrpow_gt : (1 / 4 : ℝ) <
        (Real.lambertW ((1 / 4 : ℝ) * 2 * Real.exp 2) / 2) ^ (1 - (1 : ℝ) / 2) := by
      have h14 : (1 / 16 : ℝ) ^ (1 - (1 : ℝ) / 2) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact h14 ▸ Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
    rw [hpow1]
    linarith
  · rw [hF]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Counterexample to the printed exponent $-\tau_D / \tau_C$ in $d^*(b)$ (`dStarPrinted`,
Equation (A.3)). -/
theorem counterexample_thm_brzeg_B_printed :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 4 2 2
    0 < U 1 1 ∧ U 1 1 < U 0 1 ∧ (1 : ℝ) < 2 ∧ 1 ≤ U 0 1 ∧ dStarPrinted 2 1 (U 0 1) < U 1 1 ∧
      stationaryFun U 2 1 0 = Real.log 2 ∧ 0 < stationaryFun U 2 1 0 := by
  dsimp only
  have hF : stationaryFun (twoPlayerMatrix 1 4 2 2) 2 1 0 = Real.log 2 := by
    rw [stationaryFun_def, payoffC_zero, payoffD_zero]
    simp only [twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num,
      Real.rpow_two, Real.rpow_one]
    ring
  refine ⟨by simp, by simp; norm_num, by norm_num, by simp, ?_, hF, ?_⟩
  · rw [dStarPrinted_def]
    simp only [twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    have hpow1 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hW_lt : Real.lambertW ((4 : ℝ) * 2 * Real.exp 2) < 8 := by
      have hmono := Real.lambertW_strictMonoOn (a := (4 : ℝ) * 2 * Real.exp 2) (b := 8 * Real.exp 8)
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), Real.exp_pos 2]))
        (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1), Real.exp_pos 8]))
        (by linarith [Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 8)])
      rwa [Real.lambertW_mul_exp_self (by norm_num)] at hmono
    have hW_nonneg : 0 ≤ Real.lambertW ((4 : ℝ) * 2 * Real.exp 2) / 2 :=
      div_nonneg (Real.lambertW_nonneg (by positivity)) (by norm_num)
    have hW_div_lt : Real.lambertW ((4 : ℝ) * 2 * Real.exp 2) / 2 < 4 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      convert hW_lt using 1
      norm_num
    have hrpow_lt :
        (Real.lambertW ((4 : ℝ) * 2 * Real.exp 2) / 2) ^ (1 - (1 : ℝ) / 2) < 2 := by
      have h4_rpow : (4 : ℝ) ^ (1 - (1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_lt_rpow hW_nonneg hW_div_lt (by norm_num)).trans_eq h4_rpow
    rw [hpow1]
    linarith
  · rw [hF]
    exact Real.log_pos (by norm_num)

/-- Erratum for the proof of Theorem A.3(A) (line 672): when $0 < \tau_C$, $\tau_D < \tau_C$
(in particular $0 \le \tau_D < \tau_C$), and $a < c$, the printed condition
$1 < a \land c < c^*(a)$ is vacuous because $1 < a$ implies $c^*(a) < a$. -/
theorem not_one_lt_and_lt_cStar {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hτC : 0 < τC) (hτ : τD < τC) (hac : U 0 0 < U 1 0) :
    ¬ (1 < U 0 0 ∧ U 1 0 < cStar τC τD (U 0 0)) := by
  rintro ⟨ha1, hc⟩
  have ha : 0 < U 0 0 := zero_lt_one.trans ha1
  have hroot_gt : 1 < boundaryAuxRoot τC (U 0 0) := by
    rw [← boundaryAuxFun_neg_iff hτC ha zero_lt_one]
    change (1 / τC) * Real.log 1 + 1 - U 0 0 / 1 < 0
    simp only [Real.log_one, mul_zero, zero_add, div_one]
    linarith
  have hpos_exp : 0 < 1 - τD / τC := by
    rw [sub_pos, div_lt_one hτC]
    exact hτ
  have hrpow_lt : (boundaryAuxRoot τC (U 0 0)) ^ (-(1 - τD / τC)) < 1 := by
    rw [Real.rpow_neg (boundaryAuxRoot_pos hτC ha).le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hroot_gt hpos_exp)
  have hc_lt : cStar τC τD (U 0 0) < U 0 0 := by
    rw [cStar_eq_mul_boundaryAuxRoot_rpow hτC ha]
    nlinarith [ha]
  linarith

/-- Disproof of the inverted $F(0)$ display on line 678 in the proof of Theorem A.3(B):
for $U = \begin{pmatrix} 1 & 4 \\ 2 & 2 \end{pmatrix}$ and $\tau_C = 2, \tau_D = 1$,
$F(0) = \ln 2 > 0$, whereas the printed formula evaluates to $-\ln 2 - 15 < 0$. -/
theorem stationaryFun_zero_ne_inverted_printed :
    stationaryFun (twoPlayerMatrix 1 4 2 2) 2 1 0 ≠
      (1 / (2 - 1)) * Real.log (2 / 4) + 1 - 4 * (4 / 2 : ℝ) ^ (2 / (2 - 1)) := by
  have hF := counterexample_thm_brzeg_B_printed.2.2.2.2.2
  have hlog : Real.log (2 / 4 : ℝ) = -Real.log 2 := by
    rw [show (2 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hpow : (4 / 2 : ℝ) ^ (2 / (2 - 1)) = 4 := by norm_num
  have hrhs : (1 / (2 - 1)) * Real.log (2 / 4) + 1 - 4 * (4 / 2 : ℝ) ^ (2 / (2 - 1)) =
      -Real.log 2 - 15 := by
    rw [hlog, hpow]
    ring
  rw [hF.1, hrhs]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Counterexample to the printed header $F(0) > 0$ of Corollary A.4(B) (line 690):
for $U = \begin{pmatrix} 1 & 4 \\ 2 & 2 \end{pmatrix}$ and $\tau_C = 1 < \tau_D = 2$, the
condition $0 < d < b$, $\tau_C < \tau_D$, and $b \ge 1$ holds, yet
$F(0) = -\ln 2 - 7 < 0$. -/
theorem counterexample_cor_brzeg_B_printed_header :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 4 2 2
    0 < U 1 1 ∧ U 1 1 < U 0 1 ∧ (1 : ℝ) < 2 ∧ 1 ≤ U 0 1 ∧
      stationaryFun U 1 2 0 = -Real.log 2 - 7 ∧ stationaryFun U 1 2 0 < 0 ∧
      ¬ 0 < stationaryFun U 1 2 0 := by
  dsimp only
  have hF : stationaryFun (twoPlayerMatrix 1 4 2 2) 1 2 0 = -Real.log 2 - 7 := by
    rw [stationaryFun_def, payoffC_zero, payoffD_zero]
    simp only [twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num,
      show (1 : ℝ) / (-1) = -1 by norm_num, show (2 : ℝ) / (-1) = -2 by norm_num,
      Real.rpow_neg_one, Real.rpow_neg (by norm_num), Real.rpow_two]
    ring
  have hneg : stationaryFun (twoPlayerMatrix 1 4 2 2) 1 2 0 < 0 := by
    rw [hF]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨by simp, by simp; norm_num, by norm_num, by simp, hF, hneg, not_lt_of_gt hneg⟩

/-- Continuity of `stationaryFun U τC τD` on any set $s \subseteq \mathbb{R}$ where both average
payoffs $U_C(x)$ and $U_D(x)$ remain strictly positive. -/
theorem continuousOn_stationaryFun_of_pos {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {s : Set ℝ}
    (hC_pos : ∀ x ∈ s, 0 < payoffC U x) (hD_pos : ∀ x ∈ s, 0 < payoffD U x) :
    ContinuousOn (stationaryFun U τC τD) s := by
  have hC_cont : ContinuousOn (payoffC U) s := (continuous_payoffC U).continuousOn
  have hD_cont : ContinuousOn (payoffD U) s := (continuous_payoffD U).continuousOn
  have hdiv_cont := hC_cont.div hD_cont (fun x hx ↦ (hD_pos x hx).ne')
  have hlog_cont := hdiv_cont.log (fun x hx ↦ (div_pos (hC_pos x hx) (hD_pos x hx)).ne')
  have hpowD_cont :=
    hD_cont.rpow_const (p := τC / (τC - τD)) (fun x hx ↦ Or.inl (hD_pos x hx).ne')
  have hpowC_cont :=
    hC_cont.rpow_const (p := τD / (τC - τD)) (fun x hx ↦ Or.inl (hC_pos x hx).ne')
  have hrew : stationaryFun U τC τD = fun x ↦
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1 -
        (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) := by
    ext x; exact stationaryFun_def U τC τD x
  rw [hrew]
  exact ((continuousOn_const.mul hlog_cont).add continuousOn_const).sub
    (hpowD_cont.div hpowC_cont (fun x hx ↦ (Real.rpow_pos_of_pos (hC_pos x hx) _).ne'))

/-- Continuity of `stationaryFun U τC τD` on $[0, 1]$ when all four payoff entries are positive. -/
theorem continuousOn_stationaryFun_Icc {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hb : 0 < U 0 1) (hc : 0 < U 1 0) (hd : 0 < U 1 1) :
    ContinuousOn (stationaryFun U τC τD) (Set.Icc 0 1) :=
  continuousOn_stationaryFun_of_pos (fun _ hx ↦ payoffC_pos_of_Icc ha hb hx)
    (fun _ hx ↦ payoffD_pos_of_Icc hc hd hx)

/-- **Corollary A.5 (lines 697–699)**: Opposite strict signs of $F(0)$ and $F(1)$ guarantee an
interior stationary frequency $\bar x \in (0, 1)$ with $F(\bar x) = 0$. -/
theorem exists_interior_root_stationaryFun {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hac : U 0 0 < U 1 0) (hd : 0 < U 1 1) (hdb : U 1 1 < U 0 1)
    (hsign : (0 < stationaryFun U τC τD 1 ∧ stationaryFun U τC τD 0 < 0) ∨
      (stationaryFun U τC τD 1 < 0 ∧ 0 < stationaryFun U τC τD 0)) :
    ∃ xBar ∈ Set.Ioo 0 1, stationaryFun U τC τD xBar = 0 := by
  have hcont : ContinuousOn (stationaryFun U τC τD) (Set.Icc 0 1) :=
    continuousOn_stationaryFun_Icc ha (hd.trans hdb) (ha.trans hac) hd
  rcases hsign with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · exact intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩
  · exact intermediate_value_Ioo' zero_le_one hcont ⟨h1, h0⟩

/-! ### 4. Theorem A.6, Corollary A.7 & Remark A.8: Derivative, monotonicity, and uniqueness -/

/-- Exact first-derivative formula for `stationaryFun U τC τD` (Theorem A.6, lines 711–715). -/
theorem hasDerivAt_stationaryFun {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x) :
    HasDerivAt (stationaryFun U τC τD)
      ((1 / (τC - τD)) *
        ((U 0 0 * U 1 1 - U 0 1 * U 1 0) / (payoffC U x * payoffD U x) +
          (τC * (U 1 1 - U 1 0) + τD * (U 0 0 - U 0 1) * (payoffD U x / payoffC U x)) *
            (payoffD U x / payoffC U x) ^ (τD / (τC - τD)))) x := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  have hDerivC := hasDerivAt_payoffC U x
  have hDerivD := hasDerivAt_payoffD U x
  have hDerivLog := (hDerivC.div hDerivD hD.ne').log (div_pos hC hD).ne'
  have hDerivPowD := hDerivD.rpow_const (p := τC / (τC - τD)) (Or.inl hD.ne')
  have hDerivPowC := hDerivC.rpow_const (p := τD / (τC - τD)) (Or.inl hC.ne')
  have hPowC_pos : 0 < (payoffC U x) ^ (τD / (τC - τD)) := Real.rpow_pos_of_pos hC _
  have hDerivPowDiv := hDerivPowD.div hDerivPowC hPowC_pos.ne'
  have hfn : stationaryFun U τC τD = fun y ↦
      (1 / (τC - τD)) * Real.log (payoffC U y / payoffD U y) + 1 -
        (payoffD U y) ^ (τC / (τC - τD)) / (payoffC U y) ^ (τD / (τC - τD)) := by
    ext y; exact stationaryFun_def U τC τD y
  rw [hfn]
  convert ((hDerivLog.const_mul (1 / (τC - τD))).add_const 1).sub hDerivPowDiv using 1
  dsimp only [Pi.div_apply]
  have hnum : (U 0 0 - U 0 1) * payoffD U x - payoffC U x * (U 1 0 - U 1 1) =
      U 0 0 * U 1 1 - U 0 1 * U 1 0 := by
    rw [payoffC_def, payoffD_def]; ring
  have hα1 : τC / (τC - τD) - 1 = τD / (τC - τD) := by field_simp [hΔ]; ring
  have hα : τC / (τC - τD) = (τD / (τC - τD)) + 1 := by field_simp [hΔ]; ring
  have hpDα : (payoffD U x) ^ (τC / (τC - τD)) =
      (payoffD U x) ^ (τD / (τC - τD)) * payoffD U x := by rw [hα, Real.rpow_add_one hD.ne']
  rw [hnum, hα1, hpDα, Real.rpow_sub_one hC.ne', Real.div_rpow hD.le hC.le]
  field_simp [hΔ, hC.ne', hD.ne', hPowC_pos.ne']
  ring

private lemma stationaryFun_deriv_inner_neg {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hab : U 0 0 ≤ U 0 1) (hdc : U 1 1 ≤ U 1 0) (hdet : U 0 0 * U 1 1 < U 0 1 * U 1 0)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x) :
    (U 0 0 * U 1 1 - U 0 1 * U 1 0) / (payoffC U x * payoffD U x) +
      (τC * (U 1 1 - U 1 0) + τD * (U 0 0 - U 0 1) * (payoffD U x / payoffC U x)) *
        (payoffD U x / payoffC U x) ^ (τD / (τC - τD)) < 0 := by
  have hterm1 := div_neg_of_neg_of_pos (sub_neg.mpr hdet) (mul_pos hC hD)
  have h1 := mul_nonpos_of_nonneg_of_nonpos hτC (sub_nonpos.mpr hdc)
  have h2 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hτD (sub_nonpos.mpr hab)) (div_nonneg hD.le hC.le)
  have hterm2 := mul_nonpos_of_nonpos_of_nonneg (add_nonpos h1 h2)
    (Real.rpow_nonneg (div_nonneg hD.le hC.le) (τD / (τC - τD)))
  linarith

private lemma strictAntiOn_stationaryFun_aux {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hab : U 0 0 ≤ U 0 1) (hdc : U 1 1 ≤ U 1 0)
    (hdet : U 0 0 * U 1 1 < U 0 1 * U 1 0) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  have hb : 0 < U 0 1 := ha.trans_le hab
  have hc : 0 < U 1 0 := hd.trans_le hdc
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuousOn_stationaryFun_Icc ha hb hc hd) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hC := payoffC_pos_of_Icc ha hb ⟨hx.1.le, hx.2.le⟩
  have hD := payoffD_pos_of_Icc hc hd ⟨hx.1.le, hx.2.le⟩
  rw [(hasDerivAt_stationaryFun hτ.ne' hC hD).deriv]
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr (sub_pos.mpr hτ))
    (stationaryFun_deriv_inner_neg hab hdc hdet hτC hτD hC hD)

private lemma strictMonoOn_stationaryFun_aux {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hab : U 0 0 ≤ U 0 1) (hdc : U 1 1 ≤ U 1 0)
    (hdet : U 0 0 * U 1 1 < U 0 1 * U 1 0) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC < τD) :
    StrictMonoOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  have hb : 0 < U 0 1 := ha.trans_le hab
  have hc : 0 < U 1 0 := hd.trans_le hdc
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuousOn_stationaryFun_Icc ha hb hc hd) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hC := payoffC_pos_of_Icc ha hb ⟨hx.1.le, hx.2.le⟩
  have hD := payoffD_pos_of_Icc hc hd ⟨hx.1.le, hx.2.le⟩
  rw [(hasDerivAt_stationaryFun hτ.ne hC hD).deriv]
  exact mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hτ))
    (stationaryFun_deriv_inner_neg hab hdc hdet hτC hτD hC hD)

private lemma payoff_order_of_thm_monoton {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hord : (U 0 0 < U 1 1 ∧ U 1 1 < U 1 0) ∨ (U 1 1 < U 0 0 ∧ U 0 0 < U 0 1))
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) :
    U 0 0 ≤ U 0 1 ∧ U 1 1 ≤ U 1 0 ∧ U 0 0 * U 1 1 < U 0 1 * U 1 0 := by
  have hab : U 0 0 < U 0 1 := hord.elim (fun h ↦ h.1.trans hdb) And.right
  have hdc : U 1 1 < U 1 0 := hord.elim And.right (fun h ↦ h.1.trans hac)
  exact ⟨hab.le, hdc.le, mul_lt_mul'' hab hdc ha.le hd.le⟩

/-- **Theorem A.6 (``, decreasing case $\tau_D < \tau_C$)**. -/
theorem strictAntiOn_stationaryFun_of_gt {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hord : (U 0 0 < U 1 1 ∧ U 1 1 < U 1 0) ∨ (U 1 1 < U 0 0 ∧ U 0 0 < U 0 1))
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  rcases payoff_order_of_thm_monoton hac hdb hord ha hd with ⟨hab, hdc, hdet⟩
  exact strictAntiOn_stationaryFun_aux ha hd hab hdc hdet hτC hτD hτ

/-- **Theorem A.6 (``, increasing case $\tau_C < \tau_D$)**. -/
theorem strictMonoOn_stationaryFun_of_lt {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hord : (U 0 0 < U 1 1 ∧ U 1 1 < U 1 0) ∨ (U 1 1 < U 0 0 ∧ U 0 0 < U 0 1))
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC < τD) :
    StrictMonoOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  rcases payoff_order_of_thm_monoton hac hdb hord ha hd with ⟨hab, hdc, hdet⟩
  exact strictMonoOn_stationaryFun_aux ha hd hab hdc hdet hτC hτD hτ

private lemma payoff_order_of_eq_or_eq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (heq : U 0 0 = U 0 1 ∨ U 1 0 = U 1 1)
    (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1) (ha : 0 < U 0 0) (hd : 0 < U 1 1) :
    U 0 0 ≤ U 0 1 ∧ U 1 1 ≤ U 1 0 ∧ U 0 0 * U 1 1 < U 0 1 * U 1 0 := by
  rcases heq with hab | hcd
  · refine ⟨hab.le, (by linarith : U 1 1 < U 1 0).le, ?_⟩
    rw [← hab]
    exact mul_lt_mul_of_pos_left (by linarith) ha
  · refine ⟨(by linarith : U 0 0 < U 0 1).le, hcd.symm.le, ?_⟩
    rw [← hcd]
    exact mul_lt_mul_of_pos_right (by linarith) (hcd ▸ hd)

/-- **Corollary A.7 (lines 720–722, decreasing case $\tau_D < \tau_C$)**. -/
theorem strictAntiOn_stationaryFun_of_eq_or_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (heq : U 0 0 = U 0 1 ∨ U 1 0 = U 1 1) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  rcases payoff_order_of_eq_or_eq heq hac hdb ha hd with ⟨hab, hdc, hdet⟩
  exact strictAntiOn_stationaryFun_aux ha hd hab hdc hdet hτC hτD hτ

/-- **Corollary A.7 (lines 720–722, increasing case $\tau_C < \tau_D$)**. -/
theorem strictMonoOn_stationaryFun_of_eq_or_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (heq : U 0 0 = U 0 1 ∨ U 1 0 = U 1 1) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC < τD) :
    StrictMonoOn (stationaryFun U τC τD) (Set.Icc 0 1) := by
  rcases payoff_order_of_eq_or_eq heq hac hdb ha hd with ⟨hab, hdc, hdet⟩
  exact strictMonoOn_stationaryFun_aux ha hd hab hdc hdet hτC hτD hτ

/-- **Corollary A.7 (lines 720–722, at most one root in $[0, 1]$)**. -/
theorem eq_of_stationaryFun_eq_zero_of_eq_or_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (heq : U 0 0 = U 0 1 ∨ U 1 0 = U 1 1) (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) :
    (StrictAntiOn (stationaryFun U τC τD) (Set.Icc 0 1) ∨
      StrictMonoOn (stationaryFun U τC τD) (Set.Icc 0 1)) ∧
      ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1,
        stationaryFun U τC τD x = 0 → stationaryFun U τC τD y = 0 → x = y := by
  rcases hτ.lt_or_gt with hlt | hgt
  · have hmono := strictMonoOn_stationaryFun_of_eq_or_eq heq hac hdb ha hd hτC hτD hlt
    exact ⟨Or.inr hmono, fun x hx y hy hfx hfy ↦ hmono.injOn hx hy (hfx.trans hfy.symm)⟩
  · have hanti := strictAntiOn_stationaryFun_of_eq_or_eq heq hac hdb ha hd hτC hτD hgt
    exact ⟨Or.inl hanti, fun x hx y hy hfx hfy ↦ hanti.injOn hx hy (hfx.trans hfy.symm)⟩

/-- Extension of Corollary A.7 to $(0, 1]$ when $d = 0$ and $0 < a = b < c$
(decreasing case $\tau_D < \tau_C$). -/
theorem strictAntiOn_stationaryFun_Ioc_of_a_eq_b_d_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hab : U 0 0 = U 0 1) (hb : 0 < U 0 1) (hbc : U 0 1 < U 1 0) (hd : U 1 1 = 0)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun U τC τD) (Set.Ioc 0 1) := by
  have ha : 0 < U 0 0 := hab.symm ▸ hb
  have hc : 0 < U 1 0 := hb.trans hbc
  have hcont : ContinuousOn (stationaryFun U τC τD) (Set.Ioc 0 1) :=
    continuousOn_stationaryFun_of_pos
      (fun _ hx ↦ payoffC_pos_of_a_pos_Ioc ha hb.le hx)
      (fun _ hx ↦ payoffD_pos_of_c_pos_Ioc hc (by rw [hd]) hx)
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hC := payoffC_pos_of_a_pos ha hb.le hx
  have hD := payoffD_pos_of_c_pos hc (by rw [hd]) hx
  rw [(hasDerivAt_stationaryFun hτ.ne' hC hD).deriv]
  refine mul_neg_of_pos_of_neg (one_div_pos.mpr (sub_pos.mpr hτ)) ?_
  exact stationaryFun_deriv_inner_neg hab.le (by rw [hd]; exact hc.le)
    (by rw [hd, mul_zero]; exact mul_pos hb hc) hτC hτD hC hD

/-- Extension of Corollary A.7 to $(0, 1]$ when $d = 0$ and $0 < a = b < c$
(increasing case $\tau_C < \tau_D$). -/
theorem strictMonoOn_stationaryFun_Ioc_of_a_eq_b_d_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hab : U 0 0 = U 0 1) (hb : 0 < U 0 1) (hbc : U 0 1 < U 1 0) (hd : U 1 1 = 0)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC < τD) :
    StrictMonoOn (stationaryFun U τC τD) (Set.Ioc 0 1) := by
  have ha : 0 < U 0 0 := hab.symm ▸ hb
  have hc : 0 < U 1 0 := hb.trans hbc
  have hcont : ContinuousOn (stationaryFun U τC τD) (Set.Ioc 0 1) :=
    continuousOn_stationaryFun_of_pos
      (fun _ hx ↦ payoffC_pos_of_a_pos_Ioc ha hb.le hx)
      (fun _ hx ↦ payoffD_pos_of_c_pos_Ioc hc (by rw [hd]) hx)
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hC := payoffC_pos_of_a_pos ha hb.le hx
  have hD := payoffD_pos_of_c_pos hc (by rw [hd]) hx
  rw [(hasDerivAt_stationaryFun hτ.ne hC hD).deriv]
  refine mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hτ)) ?_
  exact stationaryFun_deriv_inner_neg hab.le (by rw [hd]; exact hc.le)
    (by rw [hd, mul_zero]; exact mul_pos hb hc) hτC hτD hC hD

/-- Extension of Corollary A.7 (at most one root in $(0, 1]$) when $d = 0$ and $0 < a = b < c$. -/
theorem eq_of_stationaryFun_eq_zero_Ioc_of_a_eq_b_d_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hab : U 0 0 = U 0 1) (hb : 0 < U 0 1) (hbc : U 0 1 < U 1 0) (hd : U 1 1 = 0)
    (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) :
    (StrictAntiOn (stationaryFun U τC τD) (Set.Ioc 0 1) ∨
      StrictMonoOn (stationaryFun U τC τD) (Set.Ioc 0 1)) ∧
      ∀ x ∈ Set.Ioc 0 1, ∀ y ∈ Set.Ioc 0 1,
        stationaryFun U τC τD x = 0 → stationaryFun U τC τD y = 0 → x = y := by
  rcases hτ.lt_or_gt with hlt | hgt
  · have hmono := strictMonoOn_stationaryFun_Ioc_of_a_eq_b_d_zero hab hb hbc hd hτC hτD hlt
    exact ⟨Or.inr hmono, fun x hx y hy hfx hfy ↦ hmono.injOn hx hy (hfx.trans hfy.symm)⟩
  · have hanti := strictAntiOn_stationaryFun_Ioc_of_a_eq_b_d_zero hab hb hbc hd hτC hτD hgt
    exact ⟨Or.inl hanti, fun x hx y hy hfx hfy ↦ hanti.injOn hx hy (hfx.trans hfy.symm)⟩

/-- **Remark A.8 (lines 724–727)**: Necessary and sufficient boundary-sign condition for a unique
interior stationary frequency $\bar x \in (0, 1)$ under Theorem A.6. -/
theorem existsUnique_interior_root_stationaryFun_iff
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hac : U 0 0 < U 1 0) (hdb : U 1 1 < U 0 1)
    (hord : (U 0 0 < U 1 1 ∧ U 1 1 < U 1 0) ∨ (U 1 1 < U 0 0 ∧ U 0 0 < U 0 1))
    (ha : 0 < U 0 0) (hd : 0 < U 1 1) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) :
    (∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD xBar = 0) ↔
      (τD < τC ∧ 0 < stationaryFun U τC τD 0 ∧ stationaryFun U τC τD 1 < 0) ∨
        (τC < τD ∧ stationaryFun U τC τD 0 < 0 ∧ 0 < stationaryFun U τC τD 1) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rcases hτ.lt_or_gt with hlt | hgt
  · have hmono := strictMonoOn_stationaryFun_of_lt hac hdb hord ha hd hτC hτD hlt
    refine ⟨?_, ?_⟩
    · rintro ⟨xBar, ⟨hx, hFx⟩, _⟩
      exact Or.inr ⟨hlt, (hmono h0_mem ⟨hx.1.le, hx.2.le⟩ hx.1).trans_eq hFx,
        hFx.symm.trans_lt (hmono ⟨hx.1.le, hx.2.le⟩ h1_mem hx.2)⟩
    · rintro (⟨h1, _⟩ | ⟨_, h0, h1⟩)
      · linarith
      · obtain ⟨xBar, hx, hFx⟩ :=
          exists_interior_root_stationaryFun ha hac hd hdb (Or.inl ⟨h1, h0⟩)
        exact ⟨xBar, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ ↦
          hmono.injOn ⟨hy.1.le, hy.2.le⟩ ⟨hx.1.le, hx.2.le⟩ (hFy.trans hFx.symm)⟩
  · have hanti := strictAntiOn_stationaryFun_of_gt hac hdb hord ha hd hτC hτD hgt
    refine ⟨?_, ?_⟩
    · rintro ⟨xBar, ⟨hx, hFx⟩, _⟩
      exact Or.inl ⟨hgt, hFx.symm.trans_lt (hanti h0_mem ⟨hx.1.le, hx.2.le⟩ hx.1),
        (hanti ⟨hx.1.le, hx.2.le⟩ h1_mem hx.2).trans_eq hFx⟩
    · rintro (⟨_, h0, h1⟩ | ⟨h1, _⟩)
      · obtain ⟨xBar, hx, hFx⟩ :=
          exists_interior_root_stationaryFun ha hac hd hdb (Or.inr ⟨h1, h0⟩)
        exact ⟨xBar, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ ↦
          hanti.injOn ⟨hy.1.le, hy.2.le⟩ ⟨hx.1.le, hx.2.le⟩ (hFy.trans hFx.symm)⟩
      · linarith

/-- Non-vacuity witness for Proposition A.2 (``) on the positive Snowdrift matrix
$U = \begin{pmatrix} 2 & 3 \\ 4 & 1 \end{pmatrix}$ with $\tau_C = 2$ and $\tau_D = 1$: an interior
stationary state $\bar x \in (0, 1)$ exists with positive population growth rate
$\bar\lambda(\bar x) > 0$, and satisfies $\bar x < x^* = 1/2$. -/
theorem witness_prop_eig_nonvacuous :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 2 3 4 1
    IsNonnegPayoffMatrix U ∧ 0 < U 0 0 ∧ 0 < U 0 1 ∧ 0 < U 1 0 ∧ 0 < U 1 1 ∧
      U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      ∃ xBar ∈ Set.Ioo 0 1, stationaryFun U 2 1 xBar = 0 ∧
        0 < stationaryEigenvalue U 2 1 xBar ∧ xBar < mixedNashFreq U := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 2 3 4 1
  have hU : IsNonnegPayoffMatrix U := by simp [U]
  have hF0 : 0 < stationaryFun U 2 1 0 := by
    rw [stationaryFun_def, payoffC_zero, payoffD_zero]
    simp only [U, twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, Real.one_rpow, Real.rpow_one, div_one]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hFhalf : stationaryFun U 2 1 (1 / 2) < 0 := by
    rw [stationaryFun_def, payoffC_twoPlayerMatrix, payoffD_twoPlayerMatrix]
    have hC : (2 : ℝ) * (1 / 2) + 3 * (1 - 1 / 2) = 5 / 2 := by norm_num
    have hD : (4 : ℝ) * (1 / 2) + 1 * (1 - 1 / 2) = 5 / 2 := by norm_num
    rw [hC, hD, div_self (by norm_num), Real.log_one, mul_zero, zero_add,
      show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    norm_num
  have hcont : ContinuousOn (stationaryFun U 2 1) (Set.Icc 0 (1 / 2)) :=
    (continuousOn_stationaryFun_Icc (by simp [U]) (by simp [U]) (by simp [U])
      (by simp [U])).mono (Set.Icc_subset_Icc_right (by norm_num))
  obtain ⟨xBar, hxBar, hFxBar⟩ := intermediate_value_Ioo' (by norm_num) hcont ⟨hFhalf, hF0⟩
  have hx_Ioo : xBar ∈ Set.Ioo 0 1 := ⟨hxBar.1, hxBar.2.trans (by norm_num)⟩
  have heig : 0 < stationaryEigenvalue U 2 1 xBar := by
    rw [stationaryEigenvalue_def, show (1 : ℝ) / (2 - 1) = 1 by norm_num, one_mul]
    have hD_pos : 0 < payoffD U xBar :=
      payoffD_pos_of_Icc (by simp [U]) (by simp [U]) ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
    have hC_gt_D : payoffD U xBar < payoffC U xBar := by
      rw [payoffC_twoPlayerMatrix, payoffD_twoPlayerMatrix]
      linarith [hxBar.2]
    exact Real.log_pos ((one_lt_div hD_pos).mpr hC_gt_D)
  exact ⟨hU, by simp [U], by simp [U], by simp [U], by simp [U],
    by simp [U]; norm_num, by simp [U], xBar, hx_Ioo, hFxBar, heig,
    lt_mixedNashFreq_of_stationaryEigenvalue_pos hU (by simp [U]; norm_num)
      (by simp [U]) hx_Ioo heig (by norm_num)⟩

/-- Standing-hypothesis non-vacuity witness for Theorem A.3, Theorem A.6, and Remark A.8,
inhabiting both payoff-order branches $d < a < b < c$ and $a < d < c < b$ with positive entries
and yielding a unique interior stationary frequency. -/
theorem witness_thm_monoton_nonvacuous :
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 2 3 4 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 4 3 2
    IsNonnegPayoffMatrix U₁ ∧ 0 < U₁ 0 0 ∧ 0 < U₁ 0 1 ∧ 0 < U₁ 1 0 ∧ 0 < U₁ 1 1 ∧
      U₁ 1 1 < U₁ 0 0 ∧ U₁ 0 0 < U₁ 0 1 ∧ U₁ 0 1 < U₁ 1 0 ∧
      StrictAntiOn (stationaryFun U₁ 2 1) (Set.Icc 0 1) ∧
      (∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U₁ 2 1 xBar = 0) ∧
    IsNonnegPayoffMatrix U₂ ∧ 0 < U₂ 0 0 ∧ 0 < U₂ 0 1 ∧ 0 < U₂ 1 0 ∧ 0 < U₂ 1 1 ∧
      U₂ 0 0 < U₂ 1 1 ∧ U₂ 1 1 < U₂ 1 0 ∧ U₂ 1 0 < U₂ 0 1 ∧
      StrictMonoOn (stationaryFun U₂ 1 2) (Set.Icc 0 1) := by
  dsimp only
  set U₁ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 2 3 4 1
  set U₂ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 1 4 3 2
  have hanti : StrictAntiOn (stationaryFun U₁ 2 1) (Set.Icc 0 1) :=
    strictAntiOn_stationaryFun_of_gt (by simp [U₁]; norm_num) (by simp [U₁])
      (Or.inr ⟨by simp [U₁], by simp [U₁]; norm_num⟩) (by simp [U₁]) (by simp [U₁])
      (by norm_num) (by norm_num) (by norm_num)
  have hmono : StrictMonoOn (stationaryFun U₂ 1 2) (Set.Icc 0 1) :=
    strictMonoOn_stationaryFun_of_lt (by simp [U₂]) (by simp [U₂]; norm_num)
      (Or.inl ⟨by simp [U₂], by simp [U₂]; norm_num⟩) (by simp [U₂]) (by simp [U₂])
      (by norm_num) (by norm_num) (by norm_num)
  have hF0 : 0 < stationaryFun U₁ 2 1 0 := by
    rw [stationaryFun_def, payoffC_zero, payoffD_zero]
    simp only [U₁, twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, Real.one_rpow, Real.rpow_one, div_one]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hF1 : stationaryFun U₁ 2 1 1 < 0 := by
    rw [stationaryFun_def, payoffC_one, payoffD_one]
    simp only [U₁, twoPlayerMatrix_zero_zero, twoPlayerMatrix_one_zero]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (1 : ℝ) / 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one,
      show (2 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have huniq : ∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U₁ 2 1 xBar = 0 :=
    (existsUnique_interior_root_stationaryFun_iff (by simp [U₁]; norm_num)
      (by simp [U₁]) (Or.inr ⟨by simp [U₁], by simp [U₁]; norm_num⟩)
      (by simp [U₁]) (by simp [U₁]) (by norm_num) (by norm_num) (by norm_num)).mpr
      (Or.inl ⟨by norm_num, hF0, hF1⟩)
  exact ⟨by simp [U₁], by simp [U₁], by simp [U₁], by simp [U₁], by simp [U₁],
    by simp [U₁], by simp [U₁]; norm_num, by simp [U₁]; norm_num, hanti, huniq,
    by simp [U₂], by simp [U₂], by simp [U₂], by simp [U₂], by simp [U₂],
    by simp [U₂], by simp [U₂]; norm_num, by simp [U₂]; norm_num, hmono⟩

/-! ### 5. Appendix A, Section 1: Column-shift and scaling invariance vs. non-invariance -/

/-- Matrix obtained by adding a constant `α` to column `0` (payoff against strategy $C$) of a
$2 \times 2$ payoff matrix `U`. -/
def col0ShiftMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix (U 0 0 + α) (U 0 1) (U 1 0 + α) (U 1 1)

/-- Definitional unfolding of `col0ShiftMatrix`. -/
theorem col0ShiftMatrix_def (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    col0ShiftMatrix U α = twoPlayerMatrix (U 0 0 + α) (U 0 1) (U 1 0 + α) (U 1 1) := by rfl

@[simp, grind =]
theorem col0ShiftMatrix_zero_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    col0ShiftMatrix U α 0 0 = U 0 0 + α := by simp [col0ShiftMatrix_def]

@[simp, grind =]
theorem col0ShiftMatrix_zero_one (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    col0ShiftMatrix U α 0 1 = U 0 1 := by simp [col0ShiftMatrix_def]

@[simp, grind =]
theorem col0ShiftMatrix_one_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    col0ShiftMatrix U α 1 0 = U 1 0 + α := by simp [col0ShiftMatrix_def]

@[simp, grind =]
theorem col0ShiftMatrix_one_one (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    col0ShiftMatrix U α 1 1 = U 1 1 := by simp [col0ShiftMatrix_def]

/-- Matrix obtained by adding a constant `β` to column `1` (payoff against strategy $D$) of a
$2 \times 2$ payoff matrix `U`. -/
def col1ShiftMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix (U 0 0) (U 0 1 + β) (U 1 0) (U 1 1 + β)

/-- Definitional unfolding of `col1ShiftMatrix`. -/
theorem col1ShiftMatrix_def (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    col1ShiftMatrix U β = twoPlayerMatrix (U 0 0) (U 0 1 + β) (U 1 0) (U 1 1 + β) := by rfl

@[simp, grind =]
theorem col1ShiftMatrix_zero_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    col1ShiftMatrix U β 0 0 = U 0 0 := by simp [col1ShiftMatrix_def]

@[simp, grind =]
theorem col1ShiftMatrix_zero_one (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    col1ShiftMatrix U β 0 1 = U 0 1 + β := by simp [col1ShiftMatrix_def]

@[simp, grind =]
theorem col1ShiftMatrix_one_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    col1ShiftMatrix U β 1 0 = U 1 0 := by simp [col1ShiftMatrix_def]

@[simp, grind =]
theorem col1ShiftMatrix_one_one (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    col1ShiftMatrix U β 1 1 = U 1 1 + β := by simp [col1ShiftMatrix_def]

/-- Invariance of the non-delayed mixed Nash frequency `mixedNashFreq` under adding a constant to
column `0` (lines 590–591). -/
theorem mixedNashFreq_col0ShiftMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) :
    mixedNashFreq (col0ShiftMatrix U α) = mixedNashFreq U := by
  rw [mixedNashFreq_def, mixedNashFreq_def, col0ShiftMatrix_zero_one, col0ShiftMatrix_one_one,
    col0ShiftMatrix_one_zero, col0ShiftMatrix_zero_zero,
    show U 0 1 - U 1 1 + (U 1 0 + α) - (U 0 0 + α) = U 0 1 - U 1 1 + U 1 0 - U 0 0 by ring]

/-- Invariance of the non-delayed mixed Nash frequency `mixedNashFreq` under adding a constant to
column `1` (lines 590–591). -/
theorem mixedNashFreq_col1ShiftMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    mixedNashFreq (col1ShiftMatrix U β) = mixedNashFreq U := by
  rw [mixedNashFreq_def, mixedNashFreq_def, col1ShiftMatrix_zero_one, col1ShiftMatrix_one_one,
    col1ShiftMatrix_one_zero, col1ShiftMatrix_zero_zero,
    show U 0 1 + β - (U 1 1 + β) = U 0 1 - U 1 1 by ring]

/-- Invariance of the non-delayed mixed Nash frequency `mixedNashFreq` under nonzero scalar
multiplication of the payoff matrix (lines 590–591). -/
theorem mixedNashFreq_smul {U : Matrix (Fin 2) (Fin 2) ℝ} {k : ℝ} (hk : k ≠ 0) :
    mixedNashFreq (k • U) = mixedNashFreq U := by
  rw [mixedNashFreq_def, mixedNashFreq_def]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show k * U 0 1 - k * U 1 1 = k * (U 0 1 - U 1 1) by ring,
    show k * (U 0 1 - U 1 1) + k * U 1 0 - k * U 0 0 =
      k * (U 0 1 - U 1 1 + U 1 0 - U 0 0) by ring,
    mul_div_mul_left _ _ hk]

/-- Equal-delay invariance ($\tau_C = \tau_D$): adding a constant to column `0` leaves
`IsInteriorStationaryPair U τ τ xBar μ` unchanged (lines 590–591). -/
theorem isInteriorStationaryPair_col0ShiftMatrix_same_delay_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (α τ xBar μ : ℝ) :
    IsInteriorStationaryPair (col0ShiftMatrix U α) τ τ xBar μ ↔
      IsInteriorStationaryPair U τ τ xBar μ := by
  rw [isInteriorStationaryPair_same_delay_iff, isInteriorStationaryPair_same_delay_iff,
    payoffC_def, payoffD_def, payoffC_def, payoffD_def]
  simp only [col0ShiftMatrix_zero_zero, col0ShiftMatrix_zero_one, col0ShiftMatrix_one_zero,
    col0ShiftMatrix_one_one]
  constructor <;> intro h <;> linarith

/-- Equal-delay invariance ($\tau_C = \tau_D$): adding a constant to column `1` leaves
`IsInteriorStationaryPair U τ τ xBar μ` unchanged (lines 590–591). -/
theorem isInteriorStationaryPair_col1ShiftMatrix_same_delay_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (β τ xBar μ : ℝ) :
    IsInteriorStationaryPair (col1ShiftMatrix U β) τ τ xBar μ ↔
      IsInteriorStationaryPair U τ τ xBar μ := by
  rw [isInteriorStationaryPair_same_delay_iff, isInteriorStationaryPair_same_delay_iff,
    payoffC_def, payoffD_def, payoffC_def, payoffD_def]
  simp only [col1ShiftMatrix_zero_zero, col1ShiftMatrix_zero_one, col1ShiftMatrix_one_zero,
    col1ShiftMatrix_one_one]
  constructor <;> intro h <;> linarith

/-- Equal-delay invariance ($\tau_C = \tau_D$): multiplying the payoff matrix by a nonzero scalar
`k` leaves `IsInteriorStationaryPair U τ τ xBar μ` unchanged (lines 590–591). -/
theorem isInteriorStationaryPair_smul_same_delay_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) {k : ℝ} (hk : k ≠ 0) (τ xBar μ : ℝ) :
    IsInteriorStationaryPair (k • U) τ τ xBar μ ↔ IsInteriorStationaryPair U τ τ xBar μ := by
  rw [isInteriorStationaryPair_same_delay_iff, isInteriorStationaryPair_same_delay_iff,
    payoffC_def, payoffD_def, payoffC_def, payoffD_def]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show k * U 0 0 * xBar + k * U 0 1 * (1 - xBar) =
      k * (U 0 0 * xBar + U 0 1 * (1 - xBar)) by ring,
    show k * U 1 0 * xBar + k * U 1 1 * (1 - xBar) =
      k * (U 1 0 * xBar + U 1 1 * (1 - xBar)) by ring,
    mul_right_inj' hk]

private lemma stationaryFun_two_one_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ} :
    stationaryFun U 2 1 x =
      Real.log (payoffC U x / payoffD U x) + 1 - (payoffD U x) ^ 2 / payoffC U x := by
  rw [stationaryFun_def, show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_mul,
    show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two, Real.rpow_one]

private lemma stationaryFun_two_one_zero_pos {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : 0 < W 1 1) (hdb : W 1 1 < W 0 1) (hle : W 1 1 ^ 2 / W 0 1 ≤ 1) :
    0 < stationaryFun W 2 1 0 := by
  rw [stationaryFun_two_one_eq, payoffC_zero, payoffD_zero]
  linarith [Real.log_pos ((one_lt_div hd).mpr hdb)]

private lemma stationaryFun_two_one_one_neg {W : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : 0 < W 0 0) (hac : W 0 0 < W 1 0) (hle : 1 ≤ W 1 0 ^ 2 / W 0 0) :
    stationaryFun W 2 1 1 < 0 := by
  rw [stationaryFun_two_one_eq, payoffC_one, payoffD_one]
  linarith [Real.log_neg (div_pos ha (ha.trans hac)) ((div_lt_one (ha.trans hac)).mpr hac)]

private lemma snowdrift_ex_U0_no_root :
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (1 / 2) 2 (3 / 5) (11 / 20)
    ∀ x ∈ Set.Ioo 0 1, stationaryFun U₀ 2 1 x ≠ 0 := by
  intro U₀ x hx
  have hanti : StrictAntiOn (stationaryFun U₀ 2 1) (Set.Icc 0 1) :=
    strictAntiOn_stationaryFun_of_gt (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)
      (Or.inl ⟨by simp [U₀]; norm_num, by simp [U₀]; norm_num⟩)
      (by simp [U₀]) (by simp [U₀]) (by norm_num) (by norm_num) (by norm_num)
  have hF1 : 0 < stationaryFun U₀ 2 1 1 := by
    rw [stationaryFun_two_one_eq, payoffC_one, payoffD_one]
    simp only [U₀, twoPlayerMatrix_zero_zero, twoPlayerMatrix_one_zero]
    have hlog : Real.log ((1 / 2 : ℝ) / (3 / 5)) = -Real.log (6 / 5) := by
      rw [show (1 / 2 : ℝ) / (3 / 5) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hbd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
    linarith
  exact (hF1.trans (hanti ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2)).ne'

private lemma snowdrift_ex_V_root :
    let V : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (2 / 5) (6 / 5) (8 / 5) (1 / 5)
    ∃ x₀ ∈ Set.Ioo 0 1, stationaryFun V 2 1 x₀ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun V 2 1 y = 0 → y = x₀) ∧ 5 / 11 < x₀ := by
  intro V
  have h0 := stationaryFun_two_one_zero_pos (W := V)
    (by simp [V]) (by simp [V]; norm_num) (by simp [V]; norm_num)
  have h1 := stationaryFun_two_one_one_neg (W := V)
    (by simp [V]) (by simp [V]; norm_num) (by simp [V]; norm_num)
  have hanti := strictAntiOn_stationaryFun_of_gt (U := V) (τC := 2) (τD := 1)
    (by simp [V]; norm_num) (by simp [V]; norm_num)
    (Or.inr ⟨by simp [V]; norm_num, by simp [V]; norm_num⟩)
    (by simp [V]) (by simp [V]) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x₀, ⟨hx₀, hFx₀⟩, huniq⟩ := (existsUnique_interior_root_stationaryFun_iff
    (U := V) (τC := 2) (τD := 1) (by simp [V]; norm_num) (by simp [V]; norm_num)
    (Or.inr ⟨by simp [V]; norm_num, by simp [V]; norm_num⟩)
    (by simp [V]) (by simp [V]) (by norm_num) (by norm_num) (by norm_num)).mpr
    (Or.inl ⟨by norm_num, h0, h1⟩)
  have hmid : 0 < stationaryFun V 2 1 (5 / 11) := by
    rw [stationaryFun_two_one_eq, payoffC_twoPlayerMatrix, payoffD_twoPlayerMatrix]
    rw [show ((2 / 5 : ℝ) * (5 / 11) + 6 / 5 * (1 - 5 / 11)) /
        (8 / 5 * (5 / 11) + 1 / 5 * (1 - 5 / 11)) = 1 by norm_num, Real.log_one]
    norm_num
  refine ⟨x₀, hx₀, hFx₀, fun y hy hFy ↦ huniq y ⟨hy, hFy⟩, ?_⟩
  by_contra hle; push Not at hle
  linarith [hanti.antitoneOn ⟨hx₀.1.le, hx₀.2.le⟩ ⟨by norm_num, by norm_num⟩ hle]

private lemma snowdrift_ex_shifted_V_lt {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hac : W 0 0 < W 1 0) (hdb : W 1 1 < W 0 1)
    (hord : (W 0 0 < W 1 1 ∧ W 1 1 < W 1 0) ∨ (W 1 1 < W 0 0 ∧ W 0 0 < W 0 1))
    (ha : 0 < W 0 0) (hd : 0 < W 1 1)
    (hz : W 1 1 ^ 2 / W 0 1 ≤ 1) (ho : 1 ≤ W 1 0 ^ 2 / W 0 0)
    (heq : payoffC W (5 / 11) = payoffD W (5 / 11)) (hgt : 1 < payoffD W (5 / 11)) :
    ∃ x ∈ Set.Ioo 0 1, stationaryFun W 2 1 x = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun W 2 1 y = 0 → y = x) ∧ x < 5 / 11 := by
  have h0 := stationaryFun_two_one_zero_pos hd hdb hz
  have h1 := stationaryFun_two_one_one_neg ha hac ho
  have hanti := strictAntiOn_stationaryFun_of_gt (U := W) (τC := 2) (τD := 1)
    hac hdb hord ha hd (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, ⟨hx, hFx⟩, huniq⟩ := (existsUnique_interior_root_stationaryFun_iff
    (U := W) (τC := 2) (τD := 1) hac hdb hord ha hd (by norm_num) (by norm_num) (by norm_num)).mpr
    (Or.inl ⟨by norm_num, h0, h1⟩)
  have hmid : stationaryFun W 2 1 (5 / 11) < 0 := by
    rw [stationaryFun_two_one_eq, heq, div_self (by linarith), Real.log_one, sq,
      mul_div_cancel_right₀ _ (by linarith)]
    linarith
  refine ⟨x, hx, hFx, fun y hy hFy ↦ huniq y ⟨hy, hFy⟩, ?_⟩
  by_contra hle; push Not at hle
  linarith [hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hle]

/-- **Appendix A, Section 1 (`predelays1812.tex:590–593`)**: Unlike equal or zero delays,
multiplying a genuine Snowdrift payoff matrix by a positive scalar `k > 0` when `τC ≠ τD` can both
change the number of interior stationary states (from `0` to `1`) and shift a unique interior
stationary frequency. -/
theorem exists_snowdrift_scaling_changes_rootCount_and_freq :
    (∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (k τC τD : ℝ),
      IsNonnegPayoffMatrix U ∧ U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      0 < k ∧ 0 < τC ∧ 0 < τD ∧ τC ≠ τD ∧
      IsNonnegPayoffMatrix (k • U) ∧ (k • U) 0 0 < (k • U) 1 0 ∧
      (k • U) 1 1 < (k • U) 0 1 ∧
      (∀ x ∈ Set.Ioo 0 1, stationaryFun U τC τD x ≠ 0) ∧
      (∃! x, x ∈ Set.Ioo 0 1 ∧ stationaryFun (k • U) τC τD x = 0)) ∧
    (∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (k τC τD x₀ x₁ : ℝ),
      IsNonnegPayoffMatrix U ∧ U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      0 < k ∧ 0 < τC ∧ 0 < τD ∧ τC ≠ τD ∧
      IsNonnegPayoffMatrix (k • U) ∧ (k • U) 0 0 < (k • U) 1 0 ∧
      (k • U) 1 1 < (k • U) 0 1 ∧
      x₀ ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD x₀ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun U τC τD y = 0 → y = x₀) ∧
      x₁ ∈ Set.Ioo 0 1 ∧ stationaryFun (k • U) τC τD x₁ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun (k • U) τC τD y = 0 → y = x₁) ∧
      x₀ ≠ x₁) := by
  set U₀ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (1 / 2) 2 (3 / 5) (11 / 20)
  set V : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (2 / 5) (6 / 5) (8 / 5) (1 / 5)
  have hU4_uniq := (existsUnique_interior_root_stationaryFun_iff
    (U := (4 : ℝ) • U₀) (τC := 2) (τD := 1)
    (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)
    (Or.inl ⟨by simp [U₀]; norm_num, by simp [U₀]; norm_num⟩)
    (by simp [U₀]) (by simp [U₀])
    (by norm_num) (by norm_num) (by norm_num)).mpr (Or.inl ⟨by norm_num,
      stationaryFun_two_one_zero_pos (W := (4 : ℝ) • U₀)
        (by simp [U₀]) (by simp [U₀]; norm_num) (by simp [U₀]; norm_num),
      stationaryFun_two_one_one_neg (W := (4 : ℝ) • U₀)
        (by simp [U₀]) (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)⟩)
  obtain ⟨x₀, hx₀, hFx₀, huniq₀, hgt₀⟩ := snowdrift_ex_V_root
  obtain ⟨x₁, hx₁, hFx₁, huniq₁, hlt₁⟩ := snowdrift_ex_shifted_V_lt (W := (2 : ℝ) • V)
    (by simp [V]; norm_num) (by simp [V]; norm_num)
    (Or.inr ⟨by simp [V]; norm_num, by simp [V]; norm_num⟩)
    (by simp [V]) (by simp [V]) (by simp [V]; norm_num) (by simp [V]; norm_num)
    (by rw [payoffC_def, payoffD_def]; simp [V]; norm_num)
    (by rw [payoffD_def]; simp [V]; norm_num)
  refine ⟨⟨U₀, 4, 2, 1, by simp [U₀]; norm_num, by simp [U₀]; norm_num,
      by simp [U₀]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [U₀]; norm_num, by simp [U₀]; norm_num, by simp [U₀]; norm_num,
      snowdrift_ex_U0_no_root, hU4_uniq⟩,
    ⟨V, 2, 2, 1, x₀, x₁, by simp [V]; norm_num, by simp [V]; norm_num,
      by simp [V]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [V]; norm_num, by simp [V]; norm_num, by simp [V]; norm_num,
      hx₀, hFx₀, huniq₀, hx₁, hFx₁, huniq₁, (hlt₁.trans hgt₀).ne'⟩⟩

/-- **Appendix A, Section 1 (`predelays1812.tex:590–593`)**: Unlike equal or zero delays, adding
a constant to column `0` or column `1` of a genuine Snowdrift payoff matrix when `τC ≠ τD` can
both change the number of interior stationary states (from `0` to `1` or `≥ 1`) and shift a
unique interior stationary frequency. -/
theorem exists_snowdrift_colShift_changes_rootCount_and_freq :
    (∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (α β τC τD : ℝ),
      IsNonnegPayoffMatrix U ∧ U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      0 < α ∧ 0 < β ∧ 0 < τC ∧ 0 < τD ∧ τC ≠ τD ∧
      IsNonnegPayoffMatrix (col0ShiftMatrix U α) ∧
        (col0ShiftMatrix U α) 0 0 < (col0ShiftMatrix U α) 1 0 ∧
        (col0ShiftMatrix U α) 1 1 < (col0ShiftMatrix U α) 0 1 ∧
      IsNonnegPayoffMatrix (col1ShiftMatrix U β) ∧
        (col1ShiftMatrix U β) 0 0 < (col1ShiftMatrix U β) 1 0 ∧
        (col1ShiftMatrix U β) 1 1 < (col1ShiftMatrix U β) 0 1 ∧
      (∀ x ∈ Set.Ioo 0 1, stationaryFun U τC τD x ≠ 0) ∧
      (∃! x, x ∈ Set.Ioo 0 1 ∧ stationaryFun (col0ShiftMatrix U α) τC τD x = 0) ∧
      (∃ x ∈ Set.Ioo 0 1, stationaryFun (col1ShiftMatrix U β) τC τD x = 0)) ∧
    (∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (α τC τD x₀ x₁ : ℝ),
      IsNonnegPayoffMatrix U ∧ U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      0 < α ∧ 0 < τC ∧ 0 < τD ∧ τC ≠ τD ∧
      IsNonnegPayoffMatrix (col0ShiftMatrix U α) ∧
        (col0ShiftMatrix U α) 0 0 < (col0ShiftMatrix U α) 1 0 ∧
        (col0ShiftMatrix U α) 1 1 < (col0ShiftMatrix U α) 0 1 ∧
      x₀ ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD x₀ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun U τC τD y = 0 → y = x₀) ∧
      x₁ ∈ Set.Ioo 0 1 ∧ stationaryFun (col0ShiftMatrix U α) τC τD x₁ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun (col0ShiftMatrix U α) τC τD y = 0 → y = x₁) ∧
      x₀ ≠ x₁) ∧
    (∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (β τC τD x₀ x₂ : ℝ),
      IsNonnegPayoffMatrix U ∧ U 0 0 < U 1 0 ∧ U 1 1 < U 0 1 ∧
      0 < β ∧ 0 < τC ∧ 0 < τD ∧ τC ≠ τD ∧
      IsNonnegPayoffMatrix (col1ShiftMatrix U β) ∧
        (col1ShiftMatrix U β) 0 0 < (col1ShiftMatrix U β) 1 0 ∧
        (col1ShiftMatrix U β) 1 1 < (col1ShiftMatrix U β) 0 1 ∧
      x₀ ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD x₀ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun U τC τD y = 0 → y = x₀) ∧
      x₂ ∈ Set.Ioo 0 1 ∧ stationaryFun (col1ShiftMatrix U β) τC τD x₂ = 0 ∧
      (∀ y ∈ Set.Ioo 0 1, stationaryFun (col1ShiftMatrix U β) τC τD y = 0 → y = x₂) ∧
      x₀ ≠ x₂) := by
  set U₀ : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (1 / 2) 2 (3 / 5) (11 / 20)
  set V : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (2 / 5) (6 / 5) (8 / 5) (1 / 5)
  have hU0_col0_uniq := (existsUnique_interior_root_stationaryFun_iff
    (U := col0ShiftMatrix U₀ 1) (τC := 2) (τD := 1)
    (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)
    (Or.inr ⟨by simp [U₀]; norm_num, by simp [U₀]; norm_num⟩)
    (by simp [U₀]; norm_num) (by simp [U₀])
    (by norm_num) (by norm_num) (by norm_num)).mpr (Or.inl ⟨by norm_num,
      stationaryFun_two_one_zero_pos (W := col0ShiftMatrix U₀ 1)
        (by simp [U₀]) (by simp [U₀]; norm_num) (by simp [U₀]; norm_num),
      stationaryFun_two_one_one_neg (W := col0ShiftMatrix U₀ 1)
        (by simp [U₀]; norm_num) (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)⟩)
  have hC1_0 : stationaryFun (col1ShiftMatrix U₀ 18) 2 1 0 < 0 := by
    rw [stationaryFun_two_one_eq, payoffC_zero, payoffD_zero]
    simp only [U₀, col1ShiftMatrix_zero_one, col1ShiftMatrix_one_one,
      twoPlayerMatrix_zero_one, twoPlayerMatrix_one_one]
    have hbd := Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < (2 + 18) / (11 / 20 + 18))
    linarith
  have hC1_1 : 0 < stationaryFun (col1ShiftMatrix U₀ 18) 2 1 1 := by
    rw [stationaryFun_two_one_eq, payoffC_one, payoffD_one]
    simp only [U₀, col1ShiftMatrix_zero_zero, col1ShiftMatrix_one_zero,
      twoPlayerMatrix_zero_zero, twoPlayerMatrix_one_zero]
    have hlog : Real.log ((1 / 2 : ℝ) / (3 / 5)) = -Real.log (6 / 5) := by
      rw [show (1 / 2 : ℝ) / (3 / 5) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hbd := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
    linarith
  have hU0_col1_root := exists_interior_root_stationaryFun
    (U := col1ShiftMatrix U₀ 18) (τC := 2) (τD := 1)
    (by simp [U₀]) (by simp [U₀]; norm_num) (by simp [U₀]; norm_num)
    (by simp [U₀]; norm_num) (Or.inl ⟨hC1_1, hC1_0⟩)
  obtain ⟨x₀, hx₀, hFx₀, huniq₀, hgt₀⟩ := snowdrift_ex_V_root
  obtain ⟨x₁, hx₁, hFx₁, huniq₁, hlt₁⟩ := snowdrift_ex_shifted_V_lt (W := col0ShiftMatrix V (3 / 5))
    (by simp [V]; norm_num) (by simp [V]; norm_num)
    (Or.inr ⟨by simp [V]; norm_num, by simp [V]; norm_num⟩)
    (by simp [V]; norm_num) (by simp [V]) (by simp [V]; norm_num) (by simp [V]; norm_num)
    (by rw [payoffC_def, payoffD_def]; simp [V]; norm_num)
    (by rw [payoffD_def]; simp [V]; norm_num)
  obtain ⟨x₂, hx₂, hFx₂, huniq₂, hlt₂⟩ := snowdrift_ex_shifted_V_lt (W := col1ShiftMatrix V (1 / 2))
    (by simp [V]; norm_num) (by simp [V]; norm_num)
    (Or.inl ⟨by simp [V]; norm_num, by simp [V]; norm_num⟩)
    (by simp [V]) (by simp [V]; norm_num) (by simp [V]; norm_num) (by simp [V]; norm_num)
    (by rw [payoffC_def, payoffD_def]; simp [V]; norm_num)
    (by rw [payoffD_def]; simp [V]; norm_num)
  refine ⟨⟨U₀, 1, 18, 2, 1, by simp [U₀]; norm_num, by simp [U₀]; norm_num,
      by simp [U₀]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [U₀]; norm_num, by simp [U₀]; norm_num, by simp [U₀]; norm_num,
      by simp [U₀]; norm_num, by simp [U₀]; norm_num, by simp [U₀]; norm_num,
      snowdrift_ex_U0_no_root, hU0_col0_uniq, hU0_col1_root⟩,
    ⟨V, 3 / 5, 2, 1, x₀, x₁, by simp [V]; norm_num, by simp [V]; norm_num,
      by simp [V]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [V]; norm_num, by simp [V]; norm_num, by simp [V]; norm_num,
      hx₀, hFx₀, huniq₀, hx₁, hFx₁, huniq₁, (hlt₁.trans hgt₀).ne'⟩,
    ⟨V, 1 / 2, 2, 1, x₀, x₂, by simp [V]; norm_num, by simp [V]; norm_num,
      by simp [V]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [V]; norm_num, by simp [V]; norm_num, by simp [V]; norm_num,
      hx₀, hFx₀, huniq₀, hx₂, hFx₂, huniq₂, (hlt₂.trans hgt₀).ne'⟩⟩

end Papers.arxiv_2102_03823

end

end
