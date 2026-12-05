module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03922.SQMOperators
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted Isotonic and Urabe Isochronous Potentials

This module formalizes Section 5.3 ("Isochronous potentials", shifted isotonic and Urabe families)
of Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian in a supersymmetric framework*
(`main.tex`, lines 359--393, Eqs. (5.17)--(5.23)), entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

It develops the shifted isotonic superpotential $W(x) = r(\eta x + 1) - s/(\eta x + 1)$ and its
supersymmetric partner potentials $V_\pm$, disproves the missing square in the singular denominator
of Eq. (5.18), proves the direct and converse parameter constraints matching $V_- + \Lambda$ to
the isotonic potential $V_{\mathrm{isotonic}}(x) = \Omega(\eta x + 1 - (\eta x + 1)^{-1})^2$,
formalizes the extended vector potential cancellation, the scaled isotonic potential
$V(x; 1, \beta)$, the two-parameter Dorignac family linking $V(x; 1, \beta)$ to Urabe's potential
$V(x; \zeta)$ as $m \to 0$ with $lm = \zeta$, both harmonic-oscillator limits as
$\beta, \zeta \to 0$, and the exact classical isochronicity theorem showing that the oscillation
period $T(E) = 2\pi / \omega$ is independent of the energy $E$ for both potentials.

## Main declarations

- `Papers.arxiv_2101_03922.isotonicSuperpot`, `Papers.arxiv_2101_03922.deriv_isotonicSuperpot`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_isotonicSuperpot`,
  `Papers.arxiv_2101_03922.erratum_isotonicPartnerPot_denominator`: shifted isotonic
  superpotential, partner potential expansion, and compiling disproof of the missing denominator
  square.
- `Papers.arxiv_2101_03922.isotonicPot`, `Papers.arxiv_2101_03922.isotonicParamS`,
  `Papers.arxiv_2101_03922.isotonicParamLambda`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_false_add_lambda_eq_isotonicPot`,
  `Papers.arxiv_2101_03922.isotonic_params_of_eq`: isotonic potential and exact necessary and
  sufficient SUSY parameter constraints.
- `Papers.arxiv_2101_03922.isotonicExtendedVectorPot`,
  `Papers.arxiv_2101_03922.isotonicExtendedVectorPot_cancel`,
  `Papers.arxiv_2101_03922.scaledIsotonicPot`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_false_eq_scaledIsotonicPot`,
  `Papers.arxiv_2101_03922.tendsto_scaledIsotonicPot_zero`: extended vector potential
  cancellation, scaled isotonic potential, explicit positive SUSY realization, and harmonic limit.
- `Papers.arxiv_2101_03922.urabePot`, `Papers.arxiv_2101_03922.urabePot_bounds`,
  `Papers.arxiv_2101_03922.tendsto_urabePot_zero`, `Papers.arxiv_2101_03922.dorignacCoord`,
  `Papers.arxiv_2101_03922.dorignacPot`,
  `Papers.arxiv_2101_03922.dorignacPot_eq_scaledIsotonicPot`,
  `Papers.arxiv_2101_03922.dorignacPot_zero_eq_urabePot`,
  `Papers.arxiv_2101_03922.tendsto_dorignacPot_zero_eq_urabePot`: Urabe potential, its
  two-parameter Dorignac parent family, and exact reductions/limits.
- `Papers.arxiv_2101_03922.isotonicXOfU`, `Papers.arxiv_2101_03922.urabeXOfU`,
  `Papers.arxiv_2101_03922.urabe_isochronicity_period`,
  `Papers.arxiv_2101_03922.scaledIsotonicPot_classical_period`,
  `Papers.arxiv_2101_03922.scaledIsotonicPot_classical_period_x`,
  `Papers.arxiv_2101_03922.urabePot_classical_period`,
  `Papers.arxiv_2101_03922.urabePot_classical_period_x`: harmonic-coordinate diffeomorphisms,
  change-of-variables bridges, and exact classical period $T(E) = 2\pi / \omega$ for both families.

## Source correspondence

Corresponds to `main.tex` Section 5 (lines 359--393):
- Eqs. (5.17)--(5.18) (lines 361--367): `isotonicSuperpot`, `deriv_isotonicSuperpot`,
  `sqmPartnerPot_isotonicSuperpot`, `erratum_isotonicPartnerPot_denominator`.
- Eqs. (5.19)--(5.20c) (lines 369--379): `isotonicPot`, `isotonicParamS`, `isotonicParamLambda`,
  `isotonicParamS_sq_add`, `sqmPartnerPot_false_add_lambda_eq_isotonicPot`,
  `isotonic_params_of_eq`.
- Eqs. (5.21)--(5.22) (lines 381--388): `isotonicExtendedVectorPot`,
  `isotonicExtendedVectorPot_cancel`, `scaledIsotonicPot`,
  `sqmPartnerPot_false_eq_scaledIsotonicPot`, `tendsto_scaledIsotonicPot_zero`.
- Eq. (5.23) and line 392 (lines 389--392): `urabePot`, `urabePot_bounds`,
  `tendsto_urabePot_zero`, `dorignacCoord`, `dorignacPot`, `dorignacPot_eq_scaledIsotonicPot`,
  `dorignacPot_zero_eq_urabePot`, `tendsto_dorignacPot_zero_eq_urabePot`, and classical
  isochronicity theorems.

## Formalization Notes

1. **Erratum 5.7** (`main.tex` line 366, Eq. (5.18)): the singular term in $V_\pm$ is printed
   with denominator $(\eta x + 1)$ instead of $(\eta x + 1)^2$. Disproved in
   `Papers.arxiv_2101_03922.erratum_isotonicPartnerPot_denominator` at $r = 1$, $s = 2$,
   $\eta = 1$, $x = 1$ for both partner signs, and corrected to $(\eta x + 1)^2$ in
   `sqmPartnerPot_isotonicSuperpot`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2101_03922

section ShiftedIsotonicSuperpotential

/-- Shifted isotonic superpotential $W(x) = r(\eta x + 1) - \frac{s}{\eta x + 1}$. Physically
valid away from the singularity $\eta x + 1 = 0$ with $r, s > 0$. -/
noncomputable def isotonicSuperpot (r s η x : ℝ) : ℝ :=
  r * (η * x + 1) - s / (η * x + 1)

/-- Definitional expansion of `isotonicSuperpot`. -/
lemma isotonicSuperpot_def (r s η : ℝ) :
    isotonicSuperpot r s η = fun x ↦ r * (η * x + 1) - s / (η * x + 1) :=
  funext fun x ↦ isotonicSuperpot.eq_1 r s η x

/-- Pointwise evaluation of `isotonicSuperpot`. -/
@[simp, grind =] lemma isotonicSuperpot_apply (r s η x : ℝ) :
    isotonicSuperpot r s η x = r * (η * x + 1) - s / (η * x + 1) :=
  isotonicSuperpot.eq_1 r s η x

/-- Derivative of the shifted isotonic superpotential away from the singularity
$\eta x + 1 = 0$. -/
lemma hasDerivAt_isotonicSuperpot {r s η x : ℝ} (hx : η * x + 1 ≠ 0) :
    HasDerivAt (isotonicSuperpot r s η) (r * η + s * η / (η * x + 1) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ η * y + 1) η x := by
    simpa using ((hasDerivAt_id' x).const_mul η).add_const (1 : ℝ)
  have h1 : HasDerivAt (fun y : ℝ ↦ r * (η * y + 1)) (r * η) x := hlin.const_mul r
  have h2 : HasDerivAt (fun y : ℝ ↦ s / (η * y + 1)) (-(s * η) / (η * x + 1) ^ 2) x := by
    simpa [zero_mul, zero_sub] using (hasDerivAt_const x s).fun_div hlin hx
  have hsub : HasDerivAt (isotonicSuperpot r s η) (r * η - -(s * η) / (η * x + 1) ^ 2) x :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [isotonicSuperpot_apply])
  have hval : r * η - -(s * η) / (η * x + 1) ^ 2 = r * η + s * η / (η * x + 1) ^ 2 := by ring
  rwa [hval] at hsub

/-- Explicit derivative formula $W'(x) = r\eta + \frac{s\eta}{(\eta x + 1)^2}$ for the shifted
isotonic superpotential away from $\eta x + 1 = 0$. -/
theorem deriv_isotonicSuperpot {r s η x : ℝ} (hx : η * x + 1 ≠ 0) :
    deriv (isotonicSuperpot r s η) x = r * η + s * η / (η * x + 1) ^ 2 :=
  (hasDerivAt_isotonicSuperpot hx).deriv

/-- Exact partner potential expansion for the shifted isotonic superpotential with $m = 1/2$,
$\hbar = 1$, and $\Lambda = 0$:
$$V_\pm(x) = r^2(\eta x + 1)^2 + \frac{s^2 \mp s\eta}{(\eta x + 1)^2} - r(2s \pm \eta),$$
with `plus = true` for $V_+$ and `plus = false` for $V_-$. -/
theorem sqmPartnerPot_isotonicSuperpot (plus : Bool) {r s η x : ℝ} (hx : η * x + 1 ≠ 0) :
    sqmPartnerPot plus (1 / 2) 1 (isotonicSuperpot r s η) 0 x =
      r ^ 2 * (η * x + 1) ^ 2 + (s ^ 2 - (if plus then 1 else -1) * s * η) / (η * x + 1) ^ 2 -
        r * (2 * s + (if plus then 1 else -1) * η) := by
  rw [sqmPartnerPot_apply, isotonicSuperpot_apply, deriv_isotonicSuperpot hx]
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hsqrt, div_one, add_zero]
  cases plus <;> simp only [↓reduceIte, Bool.false_eq_true] <;> field_simp [hx] <;> ring

/-- Upper partner potential $V_+(x)$ for the shifted isotonic superpotential. -/
theorem sqmPartnerPot_true_isotonicSuperpot {r s η x : ℝ} (hx : η * x + 1 ≠ 0) :
    sqmPartnerPot true (1 / 2) 1 (isotonicSuperpot r s η) 0 x =
      r ^ 2 * (η * x + 1) ^ 2 + (s ^ 2 - s * η) / (η * x + 1) ^ 2 - r * (2 * s + η) := by
  rw [sqmPartnerPot_isotonicSuperpot true hx]
  simp

/-- Lower partner potential $V_-(x)$ for the shifted isotonic superpotential. -/
theorem sqmPartnerPot_false_isotonicSuperpot {r s η x : ℝ} (hx : η * x + 1 ≠ 0) :
    sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s η) 0 x =
      r ^ 2 * (η * x + 1) ^ 2 + (s ^ 2 + s * η) / (η * x + 1) ^ 2 - r * (2 * s - η) := by
  rw [sqmPartnerPot_isotonicSuperpot false hx]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **Missing denominator square in shifted isotonic $V_\pm$**: Replacing $(\eta x + 1)^2$ by
$(\eta x + 1)$ in the singular term fails to agree with `sqmPartnerPot` at $r = 1$, $s = 2$,
$\eta = 1$, $x = 1$ (where $r, s > 0$ and $\eta x + 1 = 2 \neq 0$) for both partner signs. -/
theorem erratum_isotonicPartnerPot_denominator (plus : Bool) :
    let r : ℝ := 1
    let s : ℝ := 2
    let η : ℝ := 1
    let x : ℝ := 1
    r ^ 2 * (η * x + 1) ^ 2 + (s ^ 2 - (if plus then 1 else -1) * s * η) / (η * x + 1) -
        r * (2 * s + (if plus then 1 else -1) * η) ≠
      sqmPartnerPot plus (1 / 2) 1 (isotonicSuperpot r s η) 0 x := by
  intro r s η x
  have hx : η * x + 1 ≠ 0 := by norm_num [η, x]
  rw [sqmPartnerPot_isotonicSuperpot plus hx]
  cases plus <;> norm_num [r, s, η, x]

end ShiftedIsotonicSuperpotential

section IsotonicPotential

/-- Shifted isotonic potential
$V_{\mathrm{isotonic}}(x) = \Omega\left(\eta x + 1 - \frac{1}{\eta x + 1}\right)^2$. -/
noncomputable def isotonicPot (Ω η x : ℝ) : ℝ :=
  Ω * (η * x + 1 - 1 / (η * x + 1)) ^ 2

/-- Definitional expansion of `isotonicPot`. -/
lemma isotonicPot_def (Ω η : ℝ) :
    isotonicPot Ω η = fun x ↦ Ω * (η * x + 1 - 1 / (η * x + 1)) ^ 2 :=
  funext fun x ↦ isotonicPot.eq_1 Ω η x

/-- Pointwise evaluation of `isotonicPot`. -/
@[simp, grind =] lemma isotonicPot_apply (Ω η x : ℝ) :
    isotonicPot Ω η x = Ω * (η * x + 1 - 1 / (η * x + 1)) ^ 2 :=
  isotonicPot.eq_1 Ω η x

/-- Laurent-type expansion of `isotonicPot` away from the singularity $\eta x + 1 = 0$. -/
lemma isotonicPot_expand {Ω η x : ℝ} (hx : η * x + 1 ≠ 0) :
    isotonicPot Ω η x = Ω * (η * x + 1) ^ 2 + Ω / (η * x + 1) ^ 2 - 2 * Ω := by
  rw [isotonicPot_apply]
  field_simp [hx]
  ring

/-- Quadratic root parameter $s_\pm(\Omega, \eta) = \frac{-\eta \pm \sqrt{\eta^2 + 4\Omega}}{2}$
solving $s^2 + s\eta = \Omega$, indexed by `plus = true` for the positive branch and
`plus = false` for the negative branch. -/
noncomputable def isotonicParamS (plus : Bool) (Ω η : ℝ) : ℝ :=
  (-η + (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω)) / 2

/-- Definitional expansion of `isotonicParamS`. -/
lemma isotonicParamS_def (plus : Bool) :
    isotonicParamS plus = fun Ω η ↦
      (-η + (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω)) / 2 :=
  funext fun Ω ↦ funext fun η ↦ isotonicParamS.eq_1 plus Ω η

/-- Pointwise evaluation of `isotonicParamS`. -/
@[simp, grind =] lemma isotonicParamS_apply (plus : Bool) (Ω η : ℝ) :
    isotonicParamS plus Ω η =
      (-η + (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω)) / 2 :=
  isotonicParamS.eq_1 plus Ω η

/-- Constant energy shift
$\Lambda_\pm(\Omega, \eta) = -2\Omega - \sqrt{\Omega}\left(2\eta \mp \sqrt{\eta^2 + 4\Omega}\right)$
matching $V_- + \Lambda$ to the shifted isotonic potential $V_{\mathrm{isotonic}}$. -/
noncomputable def isotonicParamLambda (plus : Bool) (Ω η : ℝ) : ℝ :=
  -2 * Ω - Real.sqrt Ω * (2 * η - (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω))

/-- Definitional expansion of `isotonicParamLambda`. -/
lemma isotonicParamLambda_def (plus : Bool) :
    isotonicParamLambda plus = fun Ω η ↦
      -2 * Ω - Real.sqrt Ω * (2 * η - (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω)) :=
  funext fun Ω ↦ funext fun η ↦ isotonicParamLambda.eq_1 plus Ω η

/-- Pointwise evaluation of `isotonicParamLambda`. -/
@[simp, grind =] lemma isotonicParamLambda_apply (plus : Bool) (Ω η : ℝ) :
    isotonicParamLambda plus Ω η =
      -2 * Ω - Real.sqrt Ω * (2 * η - (if plus then 1 else -1) * Real.sqrt (η ^ 2 + 4 * Ω)) :=
  isotonicParamLambda.eq_1 plus Ω η

/-- Both branches of `isotonicParamS` satisfy the quadratic constraint $s^2 + s\eta = \Omega$
for $\Omega \ge 0$. -/
theorem isotonicParamS_sq_add (plus : Bool) {Ω η : ℝ} (hΩ : 0 ≤ Ω) :
    isotonicParamS plus Ω η ^ 2 + isotonicParamS plus Ω η * η = Ω := by
  have hsq : Real.sqrt (η ^ 2 + 4 * Ω) ^ 2 = η ^ 2 + 4 * Ω := Real.sq_sqrt (by positivity)
  cases plus <;> simp only [isotonicParamS_apply, ↓reduceIte, Bool.false_eq_true] <;>
    linear_combination (1 / 4 : ℝ) * hsq

/-- For $\Omega > 0$, the upper branch `isotonicParamS true Ω η` is strictly positive. -/
theorem isotonicParamS_pos_of_true {Ω η : ℝ} (hΩ : 0 < Ω) :
    0 < isotonicParamS true Ω η := by
  rw [isotonicParamS_apply]
  simp only [↓reduceIte, one_mul]
  have hsqrt : |η| < Real.sqrt (η ^ 2 + 4 * Ω) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg η) (by linarith)
  linarith [le_abs_self η]

/-- For $\Omega > 0$, the lower branch `isotonicParamS false Ω η` is strictly negative. -/
theorem isotonicParamS_neg_of_false {Ω η : ℝ} (hΩ : 0 < Ω) :
    isotonicParamS false Ω η < 0 := by
  rw [isotonicParamS_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  have hsqrt : |η| < Real.sqrt (η ^ 2 + 4 * Ω) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg η) (by linarith)
  linarith [neg_le_abs η]

/-- Direct SUSY realization of the shifted isotonic potential: for $\Omega \ge 0$ and
$\eta x + 1 \neq 0$, setting $r = \sqrt{\Omega}$, $s = s_\pm(\Omega, \eta)$, and
$\Lambda = \Lambda_\pm(\Omega, \eta)$ yields $V_-(x) + \Lambda = V_{\mathrm{isotonic}}(x)$. -/
theorem sqmPartnerPot_false_add_lambda_eq_isotonicPot (plus : Bool) {Ω η x : ℝ} (hΩ : 0 ≤ Ω)
    (hx : η * x + 1 ≠ 0) :
    sqmPartnerPot false (1 / 2) 1
        (isotonicSuperpot (Real.sqrt Ω) (isotonicParamS plus Ω η) η)
        (isotonicParamLambda plus Ω η) x =
      isotonicPot Ω η x := by
  have hshift :
      sqmPartnerPot false (1 / 2) 1
          (isotonicSuperpot (Real.sqrt Ω) (isotonicParamS plus Ω η) η)
          (isotonicParamLambda plus Ω η) x =
        sqmPartnerPot false (1 / 2) 1
          (isotonicSuperpot (Real.sqrt Ω) (isotonicParamS plus Ω η) η) 0 x +
        isotonicParamLambda plus Ω η := by
    simp [sqmPartnerPot_apply]
  rw [hshift, sqmPartnerPot_false_isotonicSuperpot hx, Real.sq_sqrt hΩ,
    isotonicParamS_sq_add plus hΩ, isotonicPot_expand hx]
  cases plus <;> simp only [isotonicParamS_apply, isotonicParamLambda_apply, ↓reduceIte,
    Bool.false_eq_true] <;> ring

/-- Converse uniqueness of the shifted isotonic SUSY parameters: if $\Omega > 0$, $\eta \neq 0$,
$r > 0$, and $V_-(x) + \Lambda = V_{\mathrm{isotonic}}(x)$ for all $x$ with $\eta x + 1 \neq 0$,
then $r = \sqrt{\Omega}$ and $(s, \Lambda)$ lies on one of the two exact branches
`(isotonicParamS true Ω η, isotonicParamLambda true Ω η)` or
`(isotonicParamS false Ω η, isotonicParamLambda false Ω η)`. -/
theorem isotonic_params_of_eq {Ω η r s Λ : ℝ} (hΩ : 0 < Ω) (hη : η ≠ 0) (hr : 0 < r)
    (heq : ∀ x, η * x + 1 ≠ 0 →
      sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s η) Λ x = isotonicPot Ω η x) :
    r = Real.sqrt Ω ∧
      ((s = isotonicParamS true Ω η ∧ Λ = isotonicParamLambda true Ω η) ∨
        (s = isotonicParamS false Ω η ∧ Λ = isotonicParamLambda false Ω η)) := by
  have hpoly : ∀ t : ℝ, t ≠ 0 →
      (r ^ 2 - Ω) * t ^ 4 + (-r * (2 * s - η) + Λ + 2 * Ω) * t ^ 2 + (s ^ 2 + s * η - Ω) = 0 := by
    intro t ht
    let x : ℝ := (t - 1) / η
    have hx : η * x + 1 = t := by dsimp only [x]; field_simp [hη]; ring
    have hxne : η * x + 1 ≠ 0 := hx.symm ▸ ht
    have hval := heq x hxne
    have hshift :
        sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s η) Λ x =
          sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s η) 0 x + Λ := by
      simp [sqmPartnerPot_apply]
    rw [hshift, sqmPartnerPot_false_isotonicSuperpot hxne, isotonicPot_expand hxne, hx] at hval
    have hmul : t ^ 2 * (r ^ 2 * t ^ 2 + (s ^ 2 + s * η) / t ^ 2 - r * (2 * s - η) + Λ -
        (Ω * t ^ 2 + Ω / t ^ 2 - 2 * Ω)) = 0 := by rw [sub_eq_zero.mpr hval, mul_zero]
    have hrew : t ^ 2 * (r ^ 2 * t ^ 2 + (s ^ 2 + s * η) / t ^ 2 - r * (2 * s - η) + Λ -
        (Ω * t ^ 2 + Ω / t ^ 2 - 2 * Ω)) =
        (r ^ 2 - Ω) * t ^ 4 + (-r * (2 * s - η) + Λ + 2 * Ω) * t ^ 2 + (s ^ 2 + s * η - Ω) := by
      field_simp [ht]
      ring
    linarith
  have h1 := hpoly 1 (by norm_num)
  have h2 := hpoly 2 (by norm_num)
  have h3 := hpoly 3 (by norm_num)
  have hr2 : r ^ 2 = Ω := by linarith
  have hs2 : s ^ 2 + s * η = Ω := by linarith
  have hΛeq : -r * (2 * s - η) + Λ + 2 * Ω = 0 := by linarith
  have hr_eq : r = Real.sqrt Ω := by rw [← hr2, Real.sqrt_sq hr.le]
  have hquad : (2 * s + η) ^ 2 = Real.sqrt (η ^ 2 + 4 * Ω) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linear_combination 4 * hs2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
  · refine ⟨hr_eq, Or.inl ⟨?_, ?_⟩⟩
    · rw [isotonicParamS_apply]; simp only [↓reduceIte, one_mul]; linarith
    · rw [isotonicParamLambda_apply]; simp only [↓reduceIte, one_mul]
      have hs_val : 2 * s - η = -(2 * η - Real.sqrt (η ^ 2 + 4 * Ω)) := by linarith
      rw [hr_eq, hs_val] at hΛeq; linarith
  · refine ⟨hr_eq, Or.inr ⟨?_, ?_⟩⟩
    · rw [isotonicParamS_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; linarith
    · rw [isotonicParamLambda_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
      have hs_val : 2 * s - η = -(2 * η + Real.sqrt (η ^ 2 + 4 * Ω)) := by linarith
      rw [hr_eq, hs_val] at hΛeq; linarith

/-- Under the positivity condition $r, s > 0$, the shifted isotonic SUSY parameters matching
$V_-(x) + \Lambda = V_{\mathrm{isotonic}}(x)$ are uniquely determined by the positive branch. -/
theorem isotonic_params_of_eq_pos {Ω η r s Λ : ℝ} (hΩ : 0 < Ω) (hη : η ≠ 0) (hr : 0 < r)
    (hs : 0 < s)
    (heq : ∀ x, η * x + 1 ≠ 0 →
      sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s η) Λ x = isotonicPot Ω η x) :
    r = Real.sqrt Ω ∧ s = isotonicParamS true Ω η ∧ Λ = isotonicParamLambda true Ω η := by
  obtain ⟨hr_eq, hbranch⟩ := isotonic_params_of_eq hΩ hη hr heq
  rcases hbranch with ⟨hs_eq, hΛ_eq⟩ | ⟨hs_eq, _⟩
  · exact ⟨hr_eq, hs_eq, hΛ_eq⟩
  · linarith [hs_eq ▸ isotonicParamS_neg_of_false (η := η) hΩ]

end IsotonicPotential

section ExtendedVectorAndScaledIsotonic

/-- Extended $y$-component of the magnetic vector potential
$A_y(x) = r(\eta x + 1) - \frac{s}{\eta x + 1} + \upsilon$. -/
noncomputable def isotonicExtendedVectorPot (r s η υ x : ℝ) : ℝ :=
  r * (η * x + 1) - s / (η * x + 1) + υ

/-- Definitional expansion of `isotonicExtendedVectorPot`. -/
lemma isotonicExtendedVectorPot_def (r s η υ : ℝ) :
    isotonicExtendedVectorPot r s η υ = fun x ↦ r * (η * x + 1) - s / (η * x + 1) + υ :=
  funext fun x ↦ isotonicExtendedVectorPot.eq_1 r s η υ x

/-- Pointwise evaluation of `isotonicExtendedVectorPot`. -/
@[simp, grind =] lemma isotonicExtendedVectorPot_apply (r s η υ x : ℝ) :
    isotonicExtendedVectorPot r s η υ x = r * (η * x + 1) - s / (η * x + 1) + υ :=
  isotonicExtendedVectorPot.eq_1 r s η υ x

/-- Constant-momentum cancellation for the extended vector potential: choosing
$\upsilon = -\frac{kc}{e}$ cancels the wave-number shift $k$, reducing $k + \frac{e}{c} A_y(x)$ to
$\frac{e}{c} W(x)$. -/
lemma isotonicExtendedVectorPot_cancel {r s η k c e x : ℝ} (he : e ≠ 0) (hc : c ≠ 0) :
    k + e / c * isotonicExtendedVectorPot r s η (-(k * c / e)) x =
      (e / c) * isotonicSuperpot r s η x := by
  rw [isotonicExtendedVectorPot_apply, isotonicSuperpot_apply]
  field_simp [he, hc]
  ring

/-- Scalar rescaling of the shifted isotonic superpotential. -/
lemma mul_isotonicSuperpot (a r s η x : ℝ) :
    a * isotonicSuperpot r s η x = isotonicSuperpot (a * r) (a * s) η x := by
  rw [isotonicSuperpot_apply, isotonicSuperpot_apply]
  ring

/-- Scaled isotonic potential
$V(x; 1, \beta) = \frac{\omega^2}{8\beta^2}\left(\beta x + 1 - \frac{1}{\beta x + 1}\right)^2$,
physically considered on $\beta x + 1 > 0$ (i.e., $x > -1/\beta$ for $\beta > 0$) with
$\beta \neq 0$. -/
noncomputable def scaledIsotonicPot (ω β x : ℝ) : ℝ :=
  (ω ^ 2 / (8 * β ^ 2)) * (β * x + 1 - 1 / (β * x + 1)) ^ 2

/-- Definitional expansion of `scaledIsotonicPot`. -/
lemma scaledIsotonicPot_def (ω β : ℝ) :
    scaledIsotonicPot ω β =
      fun x ↦ (ω ^ 2 / (8 * β ^ 2)) * (β * x + 1 - 1 / (β * x + 1)) ^ 2 :=
  funext fun x ↦ scaledIsotonicPot.eq_1 ω β x

/-- Pointwise evaluation of `scaledIsotonicPot`. -/
@[simp, grind =] lemma scaledIsotonicPot_apply (ω β x : ℝ) :
    scaledIsotonicPot ω β x =
      (ω ^ 2 / (8 * β ^ 2)) * (β * x + 1 - 1 / (β * x + 1)) ^ 2 :=
  scaledIsotonicPot.eq_1 ω β x

/-- Identification of the scaled isotonic potential with `isotonicPot` at
$\Omega = \frac{\omega^2}{8\beta^2}$ and $\eta = \beta$. -/
lemma scaledIsotonicPot_eq_isotonicPot (ω β x : ℝ) :
    scaledIsotonicPot ω β x = isotonicPot (ω ^ 2 / (8 * β ^ 2)) β x := by
  rw [scaledIsotonicPot_apply, isotonicPot_apply]

/-- Explicit positive SUSY realization of the scaled isotonic potential $V(x; 1, \beta)$ for
$\omega \neq 0$, $\beta \neq 0$, and $\beta x + 1 \neq 0$, with
$r = \frac{|\omega|}{2\sqrt{2}|\beta|} > 0$, $s = s_+(\omega^2 / (8\beta^2), \beta) > 0$, and
$\Lambda = \Lambda_+(\omega^2 / (8\beta^2), \beta)$. -/
theorem sqmPartnerPot_false_eq_scaledIsotonicPot {ω β x : ℝ} (hω : ω ≠ 0) (hβ : β ≠ 0)
    (hx : β * x + 1 ≠ 0) :
    let Ω := ω ^ 2 / (8 * β ^ 2)
    let r := |ω| / (2 * Real.sqrt 2 * |β|)
    let s := isotonicParamS true Ω β
    let Λ := isotonicParamLambda true Ω β
    0 < r ∧ 0 < s ∧
      sqmPartnerPot false (1 / 2) 1 (isotonicSuperpot r s β) Λ x = scaledIsotonicPot ω β x := by
  intro Ω r s Λ
  have hΩ_pos : 0 < Ω := by dsimp only [Ω]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_eq : r = Real.sqrt Ω := by
    have hr_sq : r ^ 2 = Ω := by
      dsimp only [r, Ω]
      rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [← hr_sq, Real.sqrt_sq hr_pos.le]
  refine ⟨hr_pos, isotonicParamS_pos_of_true hΩ_pos, ?_⟩
  rw [hr_eq, sqmPartnerPot_false_add_lambda_eq_isotonicPot true hΩ_pos.le hx,
    scaledIsotonicPot_eq_isotonicPot]

/-- Harmonic oscillator limit of the scaled isotonic potential: as $\beta \to 0$ with
$\beta \neq 0$, $V(x; 1, \beta) \to \frac{1}{2}\omega^2 x^2$ for every
$\omega, x \in \mathbb{R}$. -/
theorem tendsto_scaledIsotonicPot_zero (ω x : ℝ) :
    Tendsto (fun β ↦ scaledIsotonicPot ω β x) (𝓝[≠] 0) (𝓝 ((1 / 2) * ω ^ 2 * x ^ 2)) := by
  let g : ℝ → ℝ := fun β ↦ (ω ^ 2 / 8) * (x * (β * x + 2) / (β * x + 1)) ^ 2
  have hg_cont : ContinuousAt g 0 := by
    have hden : (0 : ℝ) * x + 1 ≠ 0 := by norm_num
    have h1 : ContinuousAt (fun β : ℝ ↦ x * (β * x + 2)) 0 := by fun_prop
    have h2 : ContinuousAt (fun β : ℝ ↦ β * x + 1) 0 := by fun_prop
    exact continuousAt_const.mul ((h1.div h2 hden).pow 2)
  have hg_val : g 0 = (1 / 2) * ω ^ 2 * x ^ 2 := by dsimp only [g]; ring
  have h_tendsto : Tendsto g (𝓝[≠] 0) (𝓝 ((1 / 2) * ω ^ 2 * x ^ 2)) :=
    hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine h_tendsto.congr' ?_
  have hne : ∀ᶠ β : ℝ in 𝓝[≠] 0, β ≠ 0 := self_mem_nhdsWithin
  have hden : ∀ᶠ β : ℝ in 𝓝[≠] 0, β * x + 1 ≠ 0 := by
    have hc : ContinuousAt (fun β : ℝ ↦ β * x + 1) 0 := by fun_prop
    exact (hc.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, hden] with β hβ hβx
  dsimp only [g]
  rw [scaledIsotonicPot_apply]
  field_simp [hβ, hβx]
  ring

end ExtendedVectorAndScaledIsotonic

section DorignacUrabeFamily

/-- Urabe's isochronous potential
$V(x; \zeta) = \frac{\omega^2}{2\zeta^2}\left(1 - \sqrt{1 + 2\zeta x}\right)^2$, defined on the
well $x \in \left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$ for $\zeta > 0$. -/
noncomputable def urabePot (ω ζ x : ℝ) : ℝ :=
  (ω ^ 2 / (2 * ζ ^ 2)) * (1 - Real.sqrt (1 + 2 * ζ * x)) ^ 2

/-- Definitional expansion of `urabePot`. -/
lemma urabePot_def (ω ζ : ℝ) :
    urabePot ω ζ = fun x ↦ (ω ^ 2 / (2 * ζ ^ 2)) * (1 - Real.sqrt (1 + 2 * ζ * x)) ^ 2 :=
  funext fun x ↦ urabePot.eq_1 ω ζ x

/-- Pointwise evaluation of `urabePot`. -/
@[simp, grind =] lemma urabePot_apply (ω ζ x : ℝ) :
    urabePot ω ζ x = (ω ^ 2 / (2 * ζ ^ 2)) * (1 - Real.sqrt (1 + 2 * ζ * x)) ^ 2 :=
  urabePot.eq_1 ω ζ x

/-- Radicand bounds $0 \le 1 + 2\zeta x \le 4$ on the Urabe domain
$x \in \left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$ for $\zeta > 0$. -/
lemma urabe_radicand_bounds {ζ x : ℝ} (hζ : 0 < ζ)
    (hx : x ∈ Icc (-1 / (2 * ζ)) (3 / (2 * ζ))) :
    0 ≤ 1 + 2 * ζ * x ∧ 1 + 2 * ζ * x ≤ 4 := by
  have h2ζ : 0 ≤ 2 * ζ := by positivity
  have hlo : -1 ≤ 2 * ζ * x := by
    have := mul_le_mul_of_nonneg_left hx.1 h2ζ
    have hcancel : 2 * ζ * (-1 / (2 * ζ)) = -1 := by field_simp [hζ.ne']
    linarith
  have hhi : 2 * ζ * x ≤ 3 := by
    have := mul_le_mul_of_nonneg_left hx.2 h2ζ
    have hcancel : 2 * ζ * (3 / (2 * ζ)) = 3 := by field_simp [hζ.ne']
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Minimum value of Urabe's potential at the origin: $V(0; \zeta) = 0$. -/
lemma urabePot_zero (ω ζ : ℝ) : urabePot ω ζ 0 = 0 := by simp

/-- Value of Urabe's potential at the left boundary $x = -\frac{1}{2\zeta}$. -/
lemma urabePot_left_endpoint (ω : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    urabePot ω ζ (-1 / (2 * ζ)) = ω ^ 2 / (2 * ζ ^ 2) := by
  rw [urabePot_apply]
  have hrad : 1 + 2 * ζ * (-1 / (2 * ζ)) = 0 := by field_simp [hζ]; ring
  rw [hrad, Real.sqrt_zero]
  ring

/-- Value of Urabe's potential at the right boundary $x = \frac{3}{2\zeta}$. -/
lemma urabePot_right_endpoint (ω : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    urabePot ω ζ (3 / (2 * ζ)) = ω ^ 2 / (2 * ζ ^ 2) := by
  rw [urabePot_apply]
  have hrad : 1 + 2 * ζ * (3 / (2 * ζ)) = 4 := by field_simp [hζ]; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, hsqrt4]
  ring

/-- Potential well bounds $0 \le V(x; \zeta) \le \frac{\omega^2}{2\zeta^2}$ on
$x \in \left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$ for $\zeta > 0$. -/
lemma urabePot_bounds (ω : ℝ) {ζ x : ℝ} (hζ : 0 < ζ)
    (hx : x ∈ Icc (-1 / (2 * ζ)) (3 / (2 * ζ))) :
    0 ≤ urabePot ω ζ x ∧ urabePot ω ζ x ≤ ω ^ 2 / (2 * ζ ^ 2) := by
  obtain ⟨_, h4⟩ := urabe_radicand_bounds hζ hx
  have hs0 : 0 ≤ Real.sqrt (1 + 2 * ζ * x) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 + 2 * ζ * x) ≤ 2 := by
    calc
      Real.sqrt (1 + 2 * ζ * x) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : (1 - Real.sqrt (1 + 2 * ζ * x)) ^ 2 ≤ 1 := by nlinarith
  have hcoeff : 0 ≤ ω ^ 2 / (2 * ζ ^ 2) := by positivity
  rw [urabePot_apply]
  exact ⟨by positivity, by nlinarith⟩

/-- Harmonic oscillator limit of Urabe's potential: as $\zeta \to 0$ with $\zeta \neq 0$,
$V(x; \zeta) \to \frac{1}{2}\omega^2 x^2$ for every $\omega, x \in \mathbb{R}$. -/
theorem tendsto_urabePot_zero (ω x : ℝ) :
    Tendsto (fun ζ ↦ urabePot ω ζ x) (𝓝[≠] 0) (𝓝 ((1 / 2) * ω ^ 2 * x ^ 2)) := by
  let g : ℝ → ℝ := fun ζ ↦ (2 * ω ^ 2 * x ^ 2) / (1 + Real.sqrt (1 + 2 * ζ * x)) ^ 2
  have hg_cont : ContinuousAt g 0 := by
    have hden : (1 + Real.sqrt (1 + 2 * (0 : ℝ) * x)) ^ 2 ≠ 0 := by norm_num
    have hinner : ContinuousAt (fun ζ : ℝ ↦ 1 + 2 * ζ * x) 0 := by fun_prop
    have hsqrt : ContinuousAt (fun ζ : ℝ ↦ Real.sqrt (1 + 2 * ζ * x)) 0 :=
      (Real.continuous_sqrt.continuousAt).comp hinner
    exact continuousAt_const.div ((continuousAt_const.add hsqrt).pow 2) hden
  have hg_val : g 0 = (1 / 2) * ω ^ 2 * x ^ 2 := by dsimp only [g]; norm_num; ring
  have h_tendsto : Tendsto g (𝓝[≠] 0) (𝓝 ((1 / 2) * ω ^ 2 * x ^ 2)) :=
    hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine h_tendsto.congr' ?_
  have hne : ∀ᶠ ζ : ℝ in 𝓝[≠] 0, ζ ≠ 0 := self_mem_nhdsWithin
  have hpos : ∀ᶠ ζ : ℝ in 𝓝[≠] 0, 0 < 1 + 2 * ζ * x := by
    have hc : ContinuousAt (fun ζ : ℝ ↦ 1 + 2 * ζ * x) 0 := by fun_prop
    exact (hc.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + 2 * (0 : ℝ) * x))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hne, hpos] with ζ hζ hrad
  dsimp only [g]
  rw [urabePot_apply]
  have hsum_pos : 0 < 1 + Real.sqrt (1 + 2 * ζ * x) := by
    linarith [Real.sqrt_nonneg (1 + 2 * ζ * x)]
  have hrat : 1 - Real.sqrt (1 + 2 * ζ * x) =
      (-2 * ζ * x) / (1 + Real.sqrt (1 + 2 * ζ * x)) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hrad.le]
  rw [hrat]
  field_simp [hζ, hsum_pos.ne']

/-- Harmonic coordinate for the two-parameter Dorignac family with $lm = \zeta$:
$$u(x; \zeta, m) =
\frac{2\zeta x + m^2 x^2}{\zeta\sqrt{1 + 2\zeta x + m^2 x^2} + \zeta + m^2 x}.$$ -/
noncomputable def dorignacCoord (ζ m x : ℝ) : ℝ :=
  (2 * ζ * x + m ^ 2 * x ^ 2) /
    (ζ * Real.sqrt (1 + 2 * ζ * x + m ^ 2 * x ^ 2) + ζ + m ^ 2 * x)

/-- Definitional expansion of `dorignacCoord`. -/
lemma dorignacCoord_def (ζ m : ℝ) :
    dorignacCoord ζ m = fun x ↦
      (2 * ζ * x + m ^ 2 * x ^ 2) /
        (ζ * Real.sqrt (1 + 2 * ζ * x + m ^ 2 * x ^ 2) + ζ + m ^ 2 * x) :=
  funext fun x ↦ dorignacCoord.eq_1 ζ m x

/-- Pointwise evaluation of `dorignacCoord`. -/
@[simp, grind =] lemma dorignacCoord_apply (ζ m x : ℝ) :
    dorignacCoord ζ m x =
      (2 * ζ * x + m ^ 2 * x ^ 2) /
        (ζ * Real.sqrt (1 + 2 * ζ * x + m ^ 2 * x ^ 2) + ζ + m ^ 2 * x) :=
  dorignacCoord.eq_1 ζ m x

/-- Two-parameter Dorignac potential $V_{\mathrm{Dor}}(x; \zeta, m) =
\frac{1}{2}\omega^2 u(x; \zeta, m)^2$ interpolating between the scaled isotonic potential
($\zeta = m = \beta$) and Urabe's potential ($m \to 0$). -/
noncomputable def dorignacPot (ω ζ m x : ℝ) : ℝ :=
  (1 / 2) * ω ^ 2 * (dorignacCoord ζ m x) ^ 2

/-- Definitional expansion of `dorignacPot`. -/
lemma dorignacPot_def (ω ζ m : ℝ) :
    dorignacPot ω ζ m = fun x ↦ (1 / 2) * ω ^ 2 * (dorignacCoord ζ m x) ^ 2 :=
  funext fun x ↦ dorignacPot.eq_1 ω ζ m x

/-- Pointwise evaluation of `dorignacPot`. -/
@[simp, grind =] lemma dorignacPot_apply (ω ζ m x : ℝ) :
    dorignacPot ω ζ m x = (1 / 2) * ω ^ 2 * (dorignacCoord ζ m x) ^ 2 :=
  dorignacPot.eq_1 ω ζ m x

/-- Exact specialization of the Dorignac family at $l = 1$ ($\zeta = m = \beta \neq 0$) on the
physical domain $\beta x + 1 > 0$: $V_{\mathrm{Dor}}(x; \beta, \beta) = V(x; 1, \beta)$. -/
theorem dorignacPot_eq_scaledIsotonicPot (ω : ℝ) {β x : ℝ} (hβ : β ≠ 0) (hx : 0 < β * x + 1) :
    dorignacPot ω β β x = scaledIsotonicPot ω β x := by
  rw [dorignacPot_apply, dorignacCoord_apply, scaledIsotonicPot_apply]
  have hrad : 1 + 2 * β * x + β ^ 2 * x ^ 2 = (β * x + 1) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq hx.le]
  have hden : β * (β * x + 1) + β + β ^ 2 * x = 2 * β * (β * x + 1) := by ring
  rw [hden]
  field_simp [hβ, hx.ne']
  ring

/-- Exact evaluation of the Dorignac family at $m = 0$ ($\zeta \neq 0$, $1 + 2\zeta x \ge 0$):
$V_{\mathrm{Dor}}(x; \zeta, 0) = V(x; \zeta)$. -/
theorem dorignacPot_zero_eq_urabePot (ω : ℝ) {ζ x : ℝ} (hζ : ζ ≠ 0) (hx : 0 ≤ 1 + 2 * ζ * x) :
    dorignacPot ω ζ 0 x = urabePot ω ζ x := by
  rw [dorignacPot_apply, dorignacCoord_apply, urabePot_apply]
  have hsum_pos : 0 < Real.sqrt (1 + 2 * ζ * x) + 1 := by
    linarith [Real.sqrt_nonneg (1 + 2 * ζ * x)]
  have hrat : 1 - Real.sqrt (1 + 2 * ζ * x) =
      (-2 * ζ * x) / (Real.sqrt (1 + 2 * ζ * x) + 1) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hx]
  have hden : ζ * Real.sqrt (1 + 2 * ζ * x + (0 : ℝ) ^ 2 * x ^ 2) + ζ + (0 : ℝ) ^ 2 * x =
      ζ * (Real.sqrt (1 + 2 * ζ * x) + 1) := by ring_nf
  have hnum : 2 * ζ * x + (0 : ℝ) ^ 2 * x ^ 2 = 2 * ζ * x := by ring
  rw [hden, hnum, hrat]
  field_simp [hζ, hsum_pos.ne']

/-- Limit of the two-parameter Dorignac potential as $m \to 0$ with $lm = \zeta \neq 0$ fixed:
for $1 + 2\zeta x \ge 0$ (in particular on the entire Urabe domain
$x \in \left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$ for $\zeta > 0$),
$V_{\mathrm{Dor}}(x; \zeta, m) \to V(x; \zeta)$. -/
theorem tendsto_dorignacPot_zero_eq_urabePot (ω : ℝ) {ζ x : ℝ} (hζ : ζ ≠ 0)
    (hx : 0 ≤ 1 + 2 * ζ * x) :
    Tendsto (fun m ↦ dorignacPot ω ζ m x) (𝓝 0) (𝓝 (urabePot ω ζ x)) := by
  rw [← dorignacPot_zero_eq_urabePot ω hζ hx]
  have hden_ne :
      ζ * Real.sqrt (1 + 2 * ζ * x + (0 : ℝ) ^ 2 * x ^ 2) + ζ + (0 : ℝ) ^ 2 * x ≠ 0 := by
    have hfac :
        ζ * Real.sqrt (1 + 2 * ζ * x + (0 : ℝ) ^ 2 * x ^ 2) + ζ + (0 : ℝ) ^ 2 * x =
          ζ * (Real.sqrt (1 + 2 * ζ * x) + 1) := by ring_nf
    rw [hfac]
    have hpos : 0 < Real.sqrt (1 + 2 * ζ * x) + 1 := by
      linarith [Real.sqrt_nonneg (1 + 2 * ζ * x)]
    exact mul_ne_zero hζ hpos.ne'
  have hnum_cont : ContinuousAt (fun m : ℝ ↦ 2 * ζ * x + m ^ 2 * x ^ 2) 0 := by fun_prop
  have hrad_cont : ContinuousAt (fun m : ℝ ↦ 1 + 2 * ζ * x + m ^ 2 * x ^ 2) 0 := by fun_prop
  have hden_cont : ContinuousAt
      (fun m : ℝ ↦ ζ * Real.sqrt (1 + 2 * ζ * x + m ^ 2 * x ^ 2) + ζ + m ^ 2 * x) 0 := by
    have hs : ContinuousAt (fun m : ℝ ↦ Real.sqrt (1 + 2 * ζ * x + m ^ 2 * x ^ 2)) 0 :=
      (Real.continuous_sqrt.continuousAt).comp hrad_cont
    exact ((continuousAt_const.mul hs).add continuousAt_const).add (by fun_prop)
  have hcoord : ContinuousAt (fun m : ℝ ↦ dorignacCoord ζ m x) 0 :=
    hnum_cont.div hden_cont hden_ne
  exact (continuousAt_const.mul (hcoord.pow 2)).tendsto

end DorignacUrabeFamily

section ClassicalIsochronicity

/-- Harmonic-coordinate diffeomorphism $x_{\mathrm{iso}}(u) = u + \frac{\sqrt{1 + \beta^2 u^2} - 1}
{\beta}$ pulling back the scaled isotonic potential $V(x; 1, \beta)$ to the harmonic oscillator
$\frac{1}{2}\omega^2 u^2$. -/
noncomputable def isotonicXOfU (β u : ℝ) : ℝ :=
  u + (Real.sqrt (1 + β ^ 2 * u ^ 2) - 1) / β

/-- Definitional expansion of `isotonicXOfU`. -/
lemma isotonicXOfU_def (β : ℝ) :
    isotonicXOfU β = fun u ↦ u + (Real.sqrt (1 + β ^ 2 * u ^ 2) - 1) / β :=
  funext fun u ↦ isotonicXOfU.eq_1 β u

/-- Pointwise evaluation of `isotonicXOfU`. -/
@[simp, grind =] lemma isotonicXOfU_apply (β u : ℝ) :
    isotonicXOfU β u = u + (Real.sqrt (1 + β ^ 2 * u ^ 2) - 1) / β :=
  isotonicXOfU.eq_1 β u

/-- For $\beta \neq 0$, `isotonicXOfU β u` always satisfies the shifted isotonic domain condition
$\beta x + 1 > 0$. -/
lemma isotonicXOfU_domain {β u : ℝ} (hβ : β ≠ 0) :
    0 < β * isotonicXOfU β u + 1 := by
  have hval : β * isotonicXOfU β u + 1 = β * u + Real.sqrt (1 + β ^ 2 * u ^ 2) := by
    rw [isotonicXOfU_apply]
    field_simp [hβ]
    ring
  rw [hval]
  have hsqrt : |β * u| < Real.sqrt (1 + β ^ 2 * u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  linarith [neg_le_abs (β * u)]

/-- For $\beta > 0$, `isotonicXOfU β u` lies strictly in the physical domain $x > -1/\beta$. -/
lemma isotonicXOfU_gt_neg_inv {β u : ℝ} (hβ : 0 < β) :
    -1 / β < isotonicXOfU β u := by
  have hdom := isotonicXOfU_domain (u := u) hβ.ne'
  rw [div_lt_iff₀ hβ]
  linarith

/-- Exact pullback of the scaled isotonic potential along `isotonicXOfU`:
$V(x_{\mathrm{iso}}(u); 1, \beta) = \frac{1}{2}\omega^2 u^2$ for all $\beta \neq 0$ and
$u \in \mathbb{R}$. -/
lemma scaledIsotonicPot_comp_isotonicXOfU (ω : ℝ) {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    scaledIsotonicPot ω β (isotonicXOfU β u) = (1 / 2) * ω ^ 2 * u ^ 2 := by
  rw [scaledIsotonicPot_apply]
  have hval : β * isotonicXOfU β u + 1 = β * u + Real.sqrt (1 + β ^ 2 * u ^ 2) := by
    rw [isotonicXOfU_apply]
    field_simp [hβ]
    ring
  have hdom : 0 < β * isotonicXOfU β u + 1 := isotonicXOfU_domain hβ
  have hinv : 1 / (β * isotonicXOfU β u + 1) = Real.sqrt (1 + β ^ 2 * u ^ 2) - β * u := by
    rw [div_eq_iff hdom.ne', hval]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + β ^ 2 * u ^ 2 by positivity)]
  rw [hinv, hval]
  have hdiff : β * u + Real.sqrt (1 + β ^ 2 * u ^ 2) -
      (Real.sqrt (1 + β ^ 2 * u ^ 2) - β * u) = 2 * β * u := by ring
  rw [hdiff]
  field_simp [hβ]
  ring

/-- Urabe's odd-symmetry identity for `isotonicXOfU`:
$x_{\mathrm{iso}}(u) - x_{\mathrm{iso}}(-u) = 2u$. -/
lemma isotonicXOfU_sub_neg (β u : ℝ) :
    isotonicXOfU β u - isotonicXOfU β (-u) = 2 * u := by
  rw [isotonicXOfU_apply, isotonicXOfU_apply]
  ring_nf

/-- Derivative of `isotonicXOfU β` at every $u \in \mathbb{R}$. -/
lemma hasDerivAt_isotonicXOfU (β u : ℝ) :
    HasDerivAt (isotonicXOfU β) (1 + β * u / Real.sqrt (1 + β ^ 2 * u ^ 2)) u := by
  by_cases hβ : β = 0
  · subst hβ
    have hfun : isotonicXOfU 0 = fun t ↦ t := by ext t; simp [isotonicXOfU_apply]
    rw [hfun]
    simpa using hasDerivAt_id' u
  · have hrad : 1 + β ^ 2 * u ^ 2 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + β ^ 2 * t ^ 2) (2 * β ^ 2 * u) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hsq.const_mul (β ^ 2)).const_add 1
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + β ^ 2 * t ^ 2))
        ((2 * β ^ 2 * u) / (2 * Real.sqrt (1 + β ^ 2 * u ^ 2))) u := hinner.sqrt hrad
    have hdiv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + β ^ 2 * t ^ 2) - 1) / β)
        (((2 * β ^ 2 * u) / (2 * Real.sqrt (1 + β ^ 2 * u ^ 2))) / β) u :=
      (hsqrt.sub_const 1).div_const β
    have hsum : HasDerivAt (isotonicXOfU β)
        (1 + 2 * β ^ 2 * u / (2 * Real.sqrt (1 + β ^ 2 * u ^ 2)) / β) u :=
      ((hasDerivAt_id' u).add hdiv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [isotonicXOfU_apply])
    have hval : 1 + 2 * β ^ 2 * u / (2 * Real.sqrt (1 + β ^ 2 * u ^ 2)) / β =
        1 + β * u / Real.sqrt (1 + β ^ 2 * u ^ 2) := by
      field_simp [hβ]
    rwa [hval] at hsum

/-- Explicit derivative formula for `isotonicXOfU`. -/
lemma deriv_isotonicXOfU (β u : ℝ) :
    deriv (isotonicXOfU β) u = 1 + β * u / Real.sqrt (1 + β ^ 2 * u ^ 2) :=
  (hasDerivAt_isotonicXOfU β u).deriv

/-- The derivative of `isotonicXOfU` is strictly positive everywhere. -/
lemma deriv_isotonicXOfU_pos (β u : ℝ) :
    0 < deriv (isotonicXOfU β) u := by
  rw [deriv_isotonicXOfU]
  have hs_pos : 0 < Real.sqrt (1 + β ^ 2 * u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |β * u| < Real.sqrt (1 + β ^ 2 * u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hdiv : -1 < β * u / Real.sqrt (1 + β ^ 2 * u ^ 2) := by
    rw [lt_div_iff₀ hs_pos]
    linarith [neg_le_abs (β * u)]
  linarith

/-- Global strict monotonicity of `isotonicXOfU β`. -/
theorem strictMono_isotonicXOfU (β : ℝ) : StrictMono (isotonicXOfU β) :=
  strictMono_of_deriv_pos (deriv_isotonicXOfU_pos β)

/-- Harmonic-coordinate map $x_{\mathrm{Urabe}}(u) = u + \frac{\zeta}{2} u^2$ pulling back
Urabe's potential $V(x; \zeta)$ on $x \in \left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$ to
the harmonic oscillator $\frac{1}{2}\omega^2 u^2$ on $u \in [-1/\zeta, 1/\zeta]$. -/
noncomputable def urabeXOfU (ζ u : ℝ) : ℝ :=
  u + (ζ / 2) * u ^ 2

/-- Definitional expansion of `urabeXOfU`. -/
lemma urabeXOfU_def (ζ : ℝ) : urabeXOfU ζ = fun u ↦ u + (ζ / 2) * u ^ 2 :=
  funext fun u ↦ urabeXOfU.eq_1 ζ u

/-- Pointwise evaluation of `urabeXOfU`. -/
@[simp, grind =] lemma urabeXOfU_apply (ζ u : ℝ) :
    urabeXOfU ζ u = u + (ζ / 2) * u ^ 2 :=
  urabeXOfU.eq_1 ζ u

/-- For $\zeta > 0$ and $|u| \le 1/\zeta$, `urabeXOfU ζ u` lies in the Urabe potential well
$\left[-\frac{1}{2\zeta}, \frac{3}{2\zeta}\right]$. -/
lemma urabeXOfU_mem_Icc {ζ u : ℝ} (hζ : 0 < ζ) (hu : |u| ≤ 1 / ζ) :
    urabeXOfU ζ u ∈ Icc (-1 / (2 * ζ)) (3 / (2 * ζ)) := by
  have hbounds := abs_le.mp hu
  have h2z : 2 / ζ = 1 / ζ + 1 / ζ := by ring
  have hneg : -1 / (2 * ζ) = -(1 / (2 * ζ)) := by ring
  have hlo : 0 ≤ u + 1 / ζ := by linarith
  have hhi : u + 1 / ζ ≤ 2 / ζ := by linarith
  have hsq_le : (u + 1 / ζ) ^ 2 ≤ (2 / ζ) ^ 2 := by nlinarith
  have hcomp : urabeXOfU ζ u = (ζ / 2) * (u + 1 / ζ) ^ 2 - 1 / (2 * ζ) := by
    rw [urabeXOfU_apply]
    field_simp [hζ.ne']
    ring
  rw [hcomp]
  have hupper : (ζ / 2) * (2 / ζ) ^ 2 - 1 / (2 * ζ) = 3 / (2 * ζ) := by
    field_simp [hζ.ne']
    ring
  constructor
  · have : 0 ≤ (ζ / 2) * (u + 1 / ζ) ^ 2 := by positivity
    linarith
  · have : (ζ / 2) * (u + 1 / ζ) ^ 2 ≤ (ζ / 2) * (2 / ζ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith

/-- Exact pullback of Urabe's potential along `urabeXOfU`: for $\zeta > 0$ and $|u| \le 1/\zeta$,
$V(x_{\mathrm{Urabe}}(u); \zeta) = \frac{1}{2}\omega^2 u^2$. -/
lemma urabePot_comp_urabeXOfU (ω : ℝ) {ζ u : ℝ} (hζ : 0 < ζ) (hu : |u| ≤ 1 / ζ) :
    urabePot ω ζ (urabeXOfU ζ u) = (1 / 2) * ω ^ 2 * u ^ 2 := by
  rw [urabePot_apply, urabeXOfU_apply]
  have hrad : 1 + 2 * ζ * (u + (ζ / 2) * u ^ 2) = (1 + ζ * u) ^ 2 := by ring
  have hnonneg : 0 ≤ 1 + ζ * u := by
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hζ.le
    have hcancel : ζ * -(1 / ζ) = -1 := by field_simp [hζ.ne']
    linarith
  rw [hrad, Real.sqrt_sq hnonneg]
  field_simp [hζ.ne']
  ring

/-- Urabe's odd-symmetry identity for `urabeXOfU`:
$x_{\mathrm{Urabe}}(u) - x_{\mathrm{Urabe}}(-u) = 2u$. -/
lemma urabeXOfU_sub_neg (ζ u : ℝ) :
    urabeXOfU ζ u - urabeXOfU ζ (-u) = 2 * u := by
  rw [urabeXOfU_apply, urabeXOfU_apply]
  ring

/-- Derivative of `urabeXOfU ζ` at every $u \in \mathbb{R}$. -/
lemma hasDerivAt_urabeXOfU (ζ u : ℝ) :
    HasDerivAt (urabeXOfU ζ) (1 + ζ * u) u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hsum : HasDerivAt (urabeXOfU ζ) (1 + ζ / 2 * (2 * u)) u :=
    ((hasDerivAt_id' u).add (hsq.const_mul (ζ / 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [urabeXOfU_apply])
  have hval : 1 + ζ / 2 * (2 * u) = 1 + ζ * u := by ring
  rwa [hval] at hsum

/-- Explicit derivative formula for `urabeXOfU`. -/
lemma deriv_urabeXOfU (ζ u : ℝ) :
    deriv (urabeXOfU ζ) u = 1 + ζ * u :=
  (hasDerivAt_urabeXOfU ζ u).deriv

/-- Strict monotonicity of `urabeXOfU ζ` on $[-1/\zeta, 1/\zeta]$ for $\zeta > 0$. -/
theorem strictMonoOn_urabeXOfU {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (urabeXOfU ζ) (Icc (-1 / ζ) (1 / ζ)) := by
  intro u hu v hv huv
  have hdiff : urabeXOfU ζ v - urabeXOfU ζ u = (v - u) * (1 + (ζ / 2) * (u + v)) := by
    rw [urabeXOfU_apply, urabeXOfU_apply]
    ring
  have h2z : -2 / ζ = -1 / ζ + -1 / ζ := by ring
  have hsum : -2 / ζ < u + v := by linarith [hu.1, hv.1]
  have hfac : 0 < 1 + (ζ / 2) * (u + v) := by
    have hmul := mul_lt_mul_of_pos_left hsum (show (0 : ℝ) < ζ / 2 by positivity)
    have hcancel : (ζ / 2) * (-2 / ζ) = -1 := by field_simp [hζ.ne']
    linarith
  have hpos : 0 < urabeXOfU ζ v - urabeXOfU ζ u := hdiff ▸ mul_pos (sub_pos.mpr huv) hfac
  linarith

private lemma hasDerivAt_harmonicAntideriv {ω E u : ℝ} (hω : 0 < ω) (hE : 0 < E)
    (hu : u ∈ Ioo (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω)) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt 2 / ω) * Real.arcsin (t / (Real.sqrt (2 * E) / ω)))
      (1 / Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2)) u := by
  set u₀ : ℝ := Real.sqrt (2 * E) / ω
  have hu₀_pos : 0 < u₀ := by positivity
  have hlt1 : -1 < u / u₀ := by rw [lt_div_iff₀ hu₀_pos]; linarith [hu.1]
  have hlt2 : u / u₀ < 1 := by rw [div_lt_iff₀ hu₀_pos]; linarith [hu.2]
  have hd_div : HasDerivAt (fun t : ℝ ↦ t / u₀) (1 / u₀) u := by
    simpa using (hasDerivAt_id' u).div_const u₀
  have hd_asin : HasDerivAt (fun t : ℝ ↦ Real.arcsin (t / u₀))
      ((1 / Real.sqrt (1 - (u / u₀) ^ 2)) * (1 / u₀)) u :=
    ((Real.hasDerivAt_arcsin hlt1.ne' hlt2.ne).comp u hd_div).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd := hd_asin.const_mul (Real.sqrt 2 / ω)
  have hu₀_sq : u₀ ^ 2 = 2 * E / ω ^ 2 := by
    dsimp only [u₀]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hfactor : E - (1 / 2) * ω ^ 2 * u ^ 2 = E * (1 - (u / u₀) ^ 2) := by
    rw [div_pow, hu₀_sq]; field_simp [hω.ne', hE.ne']
  have hsqrt_prod :
      Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2) =
        Real.sqrt E * Real.sqrt (1 - (u / u₀) ^ 2) := by
    rw [hfactor, Real.sqrt_mul hE.le]
  have hu₀_split : u₀ = Real.sqrt 2 * Real.sqrt E / ω := by
    dsimp only [u₀]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_rad : Real.sqrt (1 - (u / u₀) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsE : Real.sqrt E ≠ 0 := by positivity
  have hval : (Real.sqrt 2 / ω) * (1 / Real.sqrt (1 - (u / u₀) ^ 2) * (1 / u₀)) =
      1 / Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2) := by
    rw [hsqrt_prod, hu₀_split]
    field_simp [hω.ne', hs2, hsE, hs_rad]
  rwa [hval] at hd

/-- Integrability of the classical harmonic oscillator period integrand
$1 / \sqrt{E - \frac{1}{2}\omega^2 u^2}$ across the endpoint singularities at $u = \pm u_0$,
where $u_0 = \sqrt{2E}/\omega$. -/
theorem harmonic_period_intervalIntegrable {ω E : ℝ} (hω : 0 < ω) (hE : 0 < E) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun u ↦ 1 / Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2))
      volume (-u₀) u₀ := by
  intro u₀
  have hu₀_pos : 0 < u₀ := by positivity
  have hmin : min (-u₀) u₀ = -u₀ := min_eq_left (by linarith)
  have hmax : max (-u₀) u₀ = u₀ := max_eq_right (by linarith)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.sqrt 2 / ω) * Real.arcsin (t / u₀)) (uIcc (-u₀) u₀) :=
    (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const u₀))).continuousOn
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ (fun _ _ ↦ by positivity)
  intro u hu
  rw [hmin, hmax] at hu
  exact hasDerivAt_harmonicAntideriv hω hE hu

/-- Exact classical period of the one-dimensional harmonic oscillator: for $\omega > 0$ and
$E > 0$, with turning points $\pm u_0 = \pm \sqrt{2E}/\omega$,
$$\sqrt{2}\int_{-u_0}^{u_0} \frac{du}{\sqrt{E - \frac{1}{2}\omega^2 u^2}}
  = \frac{2\pi}{\omega}.$$ -/
theorem harmonic_classical_period {ω E : ℝ} (hω : 0 < ω) (hE : 0 < E) :
    let u₀ := Real.sqrt (2 * E) / ω
    Real.sqrt 2 * ∫ u in (-u₀)..u₀, 1 / Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2) =
      2 * Real.pi / ω := by
  intro u₀
  have hu₀_pos : 0 < u₀ := by positivity
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.sqrt 2 / ω) * Real.arcsin (t / u₀)) (Icc (-u₀) u₀) :=
    (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const u₀))).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -u₀ ≤ u₀)
    hcont (fun u hu ↦ hasDerivAt_harmonicAntideriv hω hE hu)
    (harmonic_period_intervalIntegrable hω hE)
  rw [hftc, div_self hu₀_pos.ne', neg_div, div_self hu₀_pos.ne',
    Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.sqrt 2 *
        ((Real.sqrt 2 / ω) * (Real.pi / 2) - (Real.sqrt 2 / ω) * -(Real.pi / 2))
      = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / ω := by ring
    _ = 2 * Real.pi / ω := by rw [hsq2]

/-- General Urabe classical isochronicity theorem: if a $C^1$ monotone coordinate map
$x_{\mathrm{of}\,u}$ pulls back a potential $V$ to $\frac{1}{2}\omega^2 u^2$ on $[-u_0, u_0]$
and satisfies Urabe's symmetry $x_{\mathrm{of}\,u}'(-u) + x_{\mathrm{of}\,u}'(u) = 2$, then both
the pulled-back integral on $[-u_0, u_0]$ and the physical-space period integral between the
turning points $x_{\mathrm{of}\,u}(-u_0)$ and $x_{\mathrm{of}\,u}(u_0)$ equal the energy-independent
period $2\pi / \omega$ (and the physical-space integrand is interval integrable). -/
theorem urabe_isochronicity_period {ω E : ℝ} {xOfU V : ℝ → ℝ} (hω : 0 < ω) (hE : 0 < E)
    (hx_cont : ContinuousOn xOfU (Icc (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω)))
    (hx_diff : ∀ u ∈ Ioo (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω),
      DifferentiableAt ℝ xOfU u)
    (hx'_cont : ContinuousOn (deriv xOfU) (Icc (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω)))
    (hx'_nonneg : ∀ u ∈ Ioo (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω),
      0 ≤ deriv xOfU u)
    (hx_symm : ∀ u ∈ Icc (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω),
      deriv xOfU (-u) + deriv xOfU u = 2)
    (hV : ∀ u ∈ Icc (-(Real.sqrt (2 * E) / ω)) (Real.sqrt (2 * E) / ω),
      V (xOfU u) = (1 / 2) * ω ^ 2 * u ^ 2) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - V x)) volume (xOfU (-u₀)) (xOfU u₀) ∧
      Real.sqrt 2 * ∫ u in (-u₀)..u₀, deriv xOfU u / Real.sqrt (E - V (xOfU u)) =
        2 * Real.pi / ω ∧
      Real.sqrt 2 * ∫ x in (xOfU (-u₀))..(xOfU u₀), 1 / Real.sqrt (E - V x) =
        2 * Real.pi / ω := by
  intro u₀
  have hu₀_pos : 0 < u₀ := by positivity
  have huIcc : uIcc (-u₀) u₀ = Icc (-u₀) u₀ := uIcc_of_le (by linarith)
  have hmin : min (-u₀) u₀ = -u₀ := min_eq_left (by linarith)
  have hmax : max (-u₀) u₀ = u₀ := max_eq_right (by linarith)
  let f : ℝ → ℝ := fun u ↦ 1 / Real.sqrt (E - (1 / 2) * ω ^ 2 * u ^ 2)
  let p : ℝ → ℝ := fun u ↦ deriv xOfU u - 1
  have hf_int : IntervalIntegrable f volume (-u₀) u₀ := harmonic_period_intervalIntegrable hω hE
  have hpf_int : IntervalIntegrable (fun u ↦ p u * f u) volume (-u₀) u₀ :=
    hf_int.continuousOn_mul (huIcc.symm ▸ hx'_cont.sub continuousOn_const)
  have hsum_int : IntervalIntegrable (fun u ↦ deriv xOfU u / Real.sqrt (E - V (xOfU u)))
      volume (-u₀) u₀ := by
    refine (hf_int.add hpf_int).congr ?_
    intro u hu
    have hu' : u ∈ Icc (-u₀) u₀ := huIcc ▸ Ioc_subset_Icc_self hu
    dsimp only [f, p]
    rw [hV u hu']
    ring
  have hodd_zero : ∫ u in (-u₀)..u₀, p u * f u = 0 := by
    have hcomp : ∫ u in (-u₀)..u₀, p (-u) * f (-u) = ∫ u in (-u₀)..u₀, p u * f u := by
      simpa using intervalIntegral.integral_comp_neg (f := fun u ↦ p u * f u) (a := -u₀) (b := u₀)
    have hcongr : ∫ u in (-u₀)..u₀, p (-u) * f (-u) = ∫ u in (-u₀)..u₀, -(p u * f u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [huIcc] at hu
      have hp_odd : p (-u) = -p u := by dsimp only [p]; linarith [hx_symm u hu]
      have hf_even : f (-u) = f u := by dsimp only [f]; ring_nf
      rw [hp_odd, hf_even, neg_mul]
    rw [hcongr, intervalIntegral.integral_neg] at hcomp
    linarith
  have hu_eq : ∫ u in (-u₀)..u₀, deriv xOfU u / Real.sqrt (E - V (xOfU u)) =
      ∫ u in (-u₀)..u₀, f u := by
    have hcongr : ∫ u in (-u₀)..u₀, deriv xOfU u / Real.sqrt (E - V (xOfU u)) =
        ∫ u in (-u₀)..u₀, (f u + p u * f u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [huIcc] at hu
      dsimp only [f, p]
      rw [hV u hu]
      ring
    rw [hcongr, intervalIntegral.integral_add hf_int hpf_int, hodd_zero, add_zero]
  have hcov : ∫ u in (-u₀)..u₀, ((fun x ↦ 1 / Real.sqrt (E - V x)) ∘ xOfU) u * deriv xOfU u =
      ∫ x in (xOfU (-u₀))..(xOfU u₀), 1 / Real.sqrt (E - V x) :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (huIcc.symm ▸ hx_cont)
      (fun u hu ↦ (hx_diff u (by rwa [hmin, hmax] at hu)).hasDerivAt)
      (fun u hu ↦ hx'_nonneg u (by rwa [hmin, hmax] at hu))
  simp only [Function.comp_apply, one_div_mul_eq_div] at hcov
  have hx_int : IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - V x)) volume
      (xOfU (-u₀)) (xOfU u₀) := by
    rw [← intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (huIcc.symm ▸ hx_cont)
      (fun u hu ↦ (hx_diff u (by rwa [hmin, hmax] at hu)).hasDerivAt)
      (fun u hu ↦ hx'_nonneg u (by rwa [hmin, hmax] at hu))]
    simpa only [Function.comp_apply, one_div_mul_eq_div] using hsum_int
  have hperiod_u : Real.sqrt 2 * ∫ u in (-u₀)..u₀, deriv xOfU u / Real.sqrt (E - V (xOfU u)) =
      2 * Real.pi / ω := by
    rw [hu_eq]
    exact harmonic_classical_period hω hE
  exact ⟨hx_int, hperiod_u, hcov ▸ hperiod_u⟩

/-- Change-of-variables bridge for the scaled isotonic potential on any interval $[a, b]$:
pulling back $1 / \sqrt{E - V(x; 1, \beta)}$ along `isotonicXOfU β` preserves the integral. -/
theorem scaledIsotonicPot_period_changeOfVariables (ω β E a b : ℝ) :
    ∫ u in a..b,
        deriv (isotonicXOfU β) u / Real.sqrt (E - scaledIsotonicPot ω β (isotonicXOfU β u)) =
      ∫ x in (isotonicXOfU β a)..(isotonicXOfU β b),
        1 / Real.sqrt (E - scaledIsotonicPot ω β x) := by
  have hcont : ContinuousOn (isotonicXOfU β) (uIcc a b) :=
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_isotonicXOfU β u).continuousAt).continuousOn
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x ↦ 1 / Real.sqrt (E - scaledIsotonicPot ω β x))
    hcont
    (fun u _ ↦ (hasDerivAt_isotonicXOfU β u).differentiableAt.hasDerivAt)
    (fun u _ ↦ (deriv_isotonicXOfU_pos β u).le)
  simpa only [Function.comp_apply, one_div_mul_eq_div] using hcov

private lemma scaledIsotonicPot_isochronicity_aux {ω β E : ℝ} (hω : 0 < ω) (hβ : β ≠ 0)
    (hE : 0 < E) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - scaledIsotonicPot ω β x)) volume
        (isotonicXOfU β (-u₀)) (isotonicXOfU β u₀) ∧
      Real.sqrt 2 *
          ∫ u in (-u₀)..u₀,
            deriv (isotonicXOfU β) u / Real.sqrt (E - scaledIsotonicPot ω β (isotonicXOfU β u)) =
        2 * Real.pi / ω ∧
      Real.sqrt 2 *
          ∫ x in (isotonicXOfU β (-u₀))..(isotonicXOfU β u₀),
            1 / Real.sqrt (E - scaledIsotonicPot ω β x) =
        2 * Real.pi / ω := by
  intro u₀
  have hcont : ContinuousOn (isotonicXOfU β) (Icc (-u₀) u₀) :=
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_isotonicXOfU β u).continuousAt).continuousOn
  have hderiv_cont : ContinuousOn (deriv (isotonicXOfU β)) (Icc (-u₀) u₀) := by
    have hfun : deriv (isotonicXOfU β) =
        fun u ↦ 1 + β * u / Real.sqrt (1 + β ^ 2 * u ^ 2) := funext (deriv_isotonicXOfU β)
    rw [hfun]
    exact continuousOn_const.add
      (ContinuousOn.div (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
        fun u _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  exact urabe_isochronicity_period hω hE hcont
    (fun u _ ↦ (hasDerivAt_isotonicXOfU β u).differentiableAt)
    hderiv_cont
    (fun u _ ↦ (deriv_isotonicXOfU_pos β u).le)
    (fun u _ ↦ by rw [deriv_isotonicXOfU, deriv_isotonicXOfU]; ring_nf)
    (fun u _ ↦ scaledIsotonicPot_comp_isotonicXOfU ω hβ u)

/-- Classical isochronicity of the scaled isotonic potential $V(x; 1, \beta)$ (harmonic-coordinate
form): for every $\omega > 0$, $\beta \neq 0$, and $E > 0$, the classical oscillation period equals
$2\pi / \omega$ independently of $E$. -/
theorem scaledIsotonicPot_classical_period {ω β E : ℝ} (hω : 0 < ω) (hβ : β ≠ 0) (hE : 0 < E) :
    let u₀ := Real.sqrt (2 * E) / ω
    Real.sqrt 2 *
        ∫ u in (-u₀)..u₀,
          deriv (isotonicXOfU β) u / Real.sqrt (E - scaledIsotonicPot ω β (isotonicXOfU β u)) =
      2 * Real.pi / ω :=
  (scaledIsotonicPot_isochronicity_aux hω hβ hE).2.1

/-- Classical isochronicity of the scaled isotonic potential $V(x; 1, \beta)$ in physical
coordinates: between the classical turning points $x_\pm = x_{\mathrm{iso}}(\pm \sqrt{2E}/\omega)$,
the period integrand is interval integrable and
$\sqrt{2}\int_{x_-}^{x_+} \frac{dx}{\sqrt{E - V(x)}} = \frac{2\pi}{\omega}$. -/
theorem scaledIsotonicPot_classical_period_x {ω β E : ℝ} (hω : 0 < ω) (hβ : β ≠ 0) (hE : 0 < E) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - scaledIsotonicPot ω β x)) volume
        (isotonicXOfU β (-u₀)) (isotonicXOfU β u₀) ∧
      Real.sqrt 2 *
          ∫ x in (isotonicXOfU β (-u₀))..(isotonicXOfU β u₀),
            1 / Real.sqrt (E - scaledIsotonicPot ω β x) =
        2 * Real.pi / ω :=
  ⟨(scaledIsotonicPot_isochronicity_aux hω hβ hE).1,
    (scaledIsotonicPot_isochronicity_aux hω hβ hE).2.2⟩

/-- Change-of-variables bridge for Urabe's potential on any subinterval $[a, b] \subseteq
[-1/\zeta, 1/\zeta]$ for $\zeta > 0$: pulling back $1 / \sqrt{E - V(x; \zeta)}$ along
`urabeXOfU ζ` preserves the integral. -/
theorem urabePot_period_changeOfVariables (ω E : ℝ) {ζ a b : ℝ} (hζ : 0 < ζ)
    (ha : a ∈ Icc (-1 / ζ) (1 / ζ)) (hb : b ∈ Icc (-1 / ζ) (1 / ζ)) :
    ∫ u in a..b, deriv (urabeXOfU ζ) u / Real.sqrt (E - urabePot ω ζ (urabeXOfU ζ u)) =
      ∫ x in (urabeXOfU ζ a)..(urabeXOfU ζ b), 1 / Real.sqrt (E - urabePot ω ζ x) := by
  have hcont : ContinuousOn (urabeXOfU ζ) (uIcc a b) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_urabeXOfU ζ u).continuousAt).continuousOn
  have hnonneg : ∀ u ∈ Ioo (min a b) (max a b), 0 ≤ deriv (urabeXOfU ζ) u := by
    intro u hu
    rw [deriv_urabeXOfU]
    have hlo : -1 / ζ < u := lt_of_le_of_lt (le_min ha.1 hb.1) hu.1
    have hmul := mul_lt_mul_of_pos_left hlo hζ
    have hcancel : ζ * (-1 / ζ) = -1 := by field_simp [hζ.ne']
    linarith
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x ↦ 1 / Real.sqrt (E - urabePot ω ζ x))
    hcont
    (fun u _ ↦ (hasDerivAt_urabeXOfU ζ u).differentiableAt.hasDerivAt)
    hnonneg
  simpa only [Function.comp_apply, one_div_mul_eq_div] using hcov

private lemma urabe_turning_le_inv {ω ζ E : ℝ} (hω : 0 < ω) (hζ : 0 < ζ)
    (hE_le : E ≤ ω ^ 2 / (2 * ζ ^ 2)) :
    Real.sqrt (2 * E) / ω ≤ 1 / ζ := by
  have h2E : 2 * E ≤ (ω / ζ) ^ 2 := by
    have : (ω / ζ) ^ 2 = 2 * (ω ^ 2 / (2 * ζ ^ 2)) := by ring
    linarith
  have hsqrt : Real.sqrt (2 * E) ≤ ω / ζ :=
    (Real.sqrt_le_sqrt h2E).trans_eq (Real.sqrt_sq (by positivity))
  rw [div_le_div_iff₀ hω hζ]
  have hmul := mul_le_mul_of_nonneg_right hsqrt hζ.le
  have hcancel : ω / ζ * ζ = ω := by field_simp [hζ.ne']
  linarith

private lemma urabePot_isochronicity_aux {ω ζ E : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hE : 0 < E)
    (hE_le : E ≤ ω ^ 2 / (2 * ζ ^ 2)) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - urabePot ω ζ x)) volume
        (urabeXOfU ζ (-u₀)) (urabeXOfU ζ u₀) ∧
      Real.sqrt 2 *
          ∫ u in (-u₀)..u₀,
            deriv (urabeXOfU ζ) u / Real.sqrt (E - urabePot ω ζ (urabeXOfU ζ u)) =
        2 * Real.pi / ω ∧
      Real.sqrt 2 *
          ∫ x in (urabeXOfU ζ (-u₀))..(urabeXOfU ζ u₀),
            1 / Real.sqrt (E - urabePot ω ζ x) =
        2 * Real.pi / ω := by
  intro u₀
  have hu₀_le : u₀ ≤ 1 / ζ := urabe_turning_le_inv hω hζ hE_le
  have hcont : ContinuousOn (urabeXOfU ζ) (Icc (-u₀) u₀) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_urabeXOfU ζ u).continuousAt).continuousOn
  have hderiv_cont : ContinuousOn (deriv (urabeXOfU ζ)) (Icc (-u₀) u₀) := by
    have hfun : deriv (urabeXOfU ζ) = fun u ↦ 1 + ζ * u := funext (deriv_urabeXOfU ζ)
    rw [hfun]
    fun_prop
  exact urabe_isochronicity_period hω hE hcont
    (fun u _ ↦ (hasDerivAt_urabeXOfU ζ u).differentiableAt)
    hderiv_cont
    (fun u hu ↦ by
      rw [deriv_urabeXOfU]
      have hneg : -1 / ζ = -(1 / ζ) := by ring
      have hlo : -1 / ζ < u := by linarith [hu.1]
      have hmul := mul_lt_mul_of_pos_left hlo hζ
      have hcancel : ζ * (-1 / ζ) = -1 := by field_simp [hζ.ne']
      linarith)
    (fun u _ ↦ by rw [deriv_urabeXOfU, deriv_urabeXOfU]; ring)
    (fun u hu ↦ by
      apply urabePot_comp_urabeXOfU ω hζ
      rw [abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- Classical isochronicity of Urabe's potential $V(x; \zeta)$ (harmonic-coordinate form): for
every $\omega > 0$, $\zeta > 0$, and bound-state energy $0 < E \le \frac{\omega^2}{2\zeta^2}$, the
classical oscillation period equals $2\pi / \omega$ independently of $E$. -/
theorem urabePot_classical_period {ω ζ E : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hE : 0 < E)
    (hE_le : E ≤ ω ^ 2 / (2 * ζ ^ 2)) :
    let u₀ := Real.sqrt (2 * E) / ω
    Real.sqrt 2 *
        ∫ u in (-u₀)..u₀,
          deriv (urabeXOfU ζ) u / Real.sqrt (E - urabePot ω ζ (urabeXOfU ζ u)) =
      2 * Real.pi / ω :=
  (urabePot_isochronicity_aux hω hζ hE hE_le).2.1

/-- Classical isochronicity of Urabe's potential $V(x; \zeta)$ in physical coordinates: for
$\omega > 0$, $\zeta > 0$, and $0 < E \le \frac{\omega^2}{2\zeta^2}$, between the classical
turning points $x_\pm = x_{\mathrm{Urabe}}(\pm \sqrt{2E}/\omega)$, the period integrand is
interval integrable and $\sqrt{2}\int_{x_-}^{x_+} \frac{dx}{\sqrt{E - V(x; \zeta)}} =
\frac{2\pi}{\omega}$. -/
theorem urabePot_classical_period_x {ω ζ E : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hE : 0 < E)
    (hE_le : E ≤ ω ^ 2 / (2 * ζ ^ 2)) :
    let u₀ := Real.sqrt (2 * E) / ω
    IntervalIntegrable (fun x ↦ 1 / Real.sqrt (E - urabePot ω ζ x)) volume
        (urabeXOfU ζ (-u₀)) (urabeXOfU ζ u₀) ∧
      Real.sqrt 2 *
          ∫ x in (urabeXOfU ζ (-u₀))..(urabeXOfU ζ u₀),
            1 / Real.sqrt (E - urabePot ω ζ x) =
        2 * Real.pi / ω :=
  ⟨(urabePot_isochronicity_aux hω hζ hE hE_le).1,
    (urabePot_isochronicity_aux hω hζ hE hE_le).2.2⟩

end ClassicalIsochronicity

end Papers.arxiv_2101_03922
