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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2101_03922.SQMOperators

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Isochronous Potentials and Flügge Confluent Hypergeometric Solutions

This module formalizes the singular superpotential, partner potentials, and Flügge confluent
hypergeometric ODE analysis of Section 5.2 ("Isochronous potentials") of Bijan Bagchi and Rahul
Ghosh, *Dirac Hamiltonian in a supersymmetric framework*
(`main.tex`, lines 300--342, Eqs. (5.4)--(5.8) and (5.10)--(5.12)),
proved under standard Lean axioms.

It introduces the singular vector potential $A_y(x) = px + q/x + r$, the singular superpotential
$W(x) = k + lx + z/x + t$, and the associated supersymmetric partner potentials $V_\pm$, including
the specialization $k = -t$, $l = 1$ giving the singular isochronous pair
$V_\pm(x) = (2z \mp 1) + x^2 + (z^2 \pm z)/x^2$. It then constructs the Flügge confluent
hypergeometric wavefunctions directly on `Complex.kummerM`, proves that they satisfy the
homogeneous Flügge ODE on $(0, \infty)$, establishes polynomial termination in terms of
generalized Laguerre polynomials, and proves $L^2(0, \infty)$ integrability of terminating states
and exponential divergence at $+\infty$ for non-terminating positive-parameter states. The
companion module `Papers.arxiv_2101_03922.SingularSpectrum` derives the singular Schrödinger
eigenvalue problem, general-$\hbar$ and $\hbar = 1$ spectra, isospectrality, and $\beta = 0, -1$
specializations.

## Main declarations

- `Papers.arxiv_2101_03922.singularVectorPot`,
  `Papers.arxiv_2101_03922.singularSuperpot`,
  `Papers.arxiv_2101_03922.singularIsoPot`: singular vector potential, superpotential, and
  unit-scale isochronous partner potentials.
- `Papers.arxiv_2101_03922.singularSuperpot_eq_planar`,
  `Papers.arxiv_2101_03922.deriv_singularSuperpot`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_singularSuperpot`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_singularSuperpot_eq_neg`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_singularSuperpot_unit`: derivative and partner
  potential expansions and specializations.
- `Papers.arxiv_2101_03922.fluggeParamS`, `Papers.arxiv_2101_03922.fluggeExponent`,
  `Papers.arxiv_2101_03922.fluggeKummerA`, `Papers.arxiv_2101_03922.fluggeKummerB`,
  `Papers.arxiv_2101_03922.fluggeSolution`: Flügge confluent hypergeometric parameters and
  wavefunctions built on `Complex.kummerM`.
- `Papers.arxiv_2101_03922.fluggeSolution_ode`,
  `Papers.arxiv_2101_03922.fluggeSolution_terminating_eq_genLaguerre`,
  `Papers.arxiv_2101_03922.memLp_fluggeSolution_of_terminating`,
  `Papers.arxiv_2101_03922.tendsto_norm_fluggeSolution_atTop_of_pos`: homogeneous ODE
  verification, Laguerre polynomial reduction, $L^2(0, \infty)$ normalizability, and large-$x$
  divergence.
- `Papers.arxiv_2101_03922.erratum_singularPartnerPot_sign`,
  `Papers.arxiv_2101_03922.erratum_flugge_ode_missing_y`: compiling counterexamples documenting
  source discrepancies in Eqs. (5.6) and (5.10).

## Source correspondence

Corresponds to `main.tex` Section 5 (lines 300--342):
- Eqs. (5.4)--(5.8) (lines 301--324): `singularVectorPot`, `singularSuperpot`,
  `singularSuperpot_eq_planar`, `deriv_singularSuperpot`, `sqmPartnerPot_singularSuperpot`,
  `singularSuperpot_zero_zero`, `sqmPartnerPot_singularSuperpot_eq_neg`, `singularIsoPot`,
  `sqmPartnerPot_singularSuperpot_unit`.
- Eqs. (5.10)--(5.12) (lines 331--342): `fluggeParamS`, `fluggeExponent`, `fluggeKummerA`,
  `fluggeKummerB`, `fluggeSolution`, `fluggeSolution_ode`,
  `fluggeSolution_terminating_eq_genLaguerre`, `memLp_fluggeSolution_of_terminating`,
  `tendsto_norm_fluggeSolution_atTop_of_pos`.

## Formalization Notes

1. **Erratum 5.2** (`main.tex` line 312): the display writes $V_\pm = W^2 \pm W'$, whereas the
   immediately following expansion on line 313 and the SQM convention of Section 2 evaluate
   $V_\pm = W^2 \mp W'$. Disproved in `erratum_singularPartnerPot_sign`.
2. **Erratum 5.3** (`main.tex` line 332, Eq. (5.10)): the Flügge ODE omits the factor $y(x)$ on
   the potential term, reading $y'' - (a^2 x^4 + b x^2 + c)/x^2 = 0$. Disproved in
   `erratum_flugge_ode_missing_y`.
-/

public section

open scoped Nat Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2101_03922

section SingularPotentials

/-- Singular planar vector potential component $A_y(x) = px + q/x + r$. -/
noncomputable def singularVectorPot (p q r x : ℝ) : ℝ :=
  p * x + q / x + r

/-- Definitional expansion of `singularVectorPot`. -/
lemma singularVectorPot_def (p q r : ℝ) :
    singularVectorPot p q r = fun x ↦ p * x + q / x + r := (rfl)

/-- Pointwise evaluation of `singularVectorPot`. -/
@[simp, grind =] lemma singularVectorPot_apply (p q r x : ℝ) :
    singularVectorPot p q r x = p * x + q / x + r := (rfl)

/-- Singular superpotential $W(x) = k + lx + z/x + t$ associated with the singular vector
potential. -/
noncomputable def singularSuperpot (k l z t x : ℝ) : ℝ :=
  k + l * x + z / x + t

/-- Definitional expansion of `singularSuperpot`. -/
lemma singularSuperpot_def (k l z t : ℝ) :
    singularSuperpot k l z t = fun x ↦ k + l * x + z / x + t := (rfl)

/-- Pointwise evaluation of `singularSuperpot`. -/
@[simp, grind =] lemma singularSuperpot_apply (k l z t x : ℝ) :
    singularSuperpot k l z t x = k + l * x + z / x + t := (rfl)

/-- Planar Dirac bridge relating the singular superpotential parameters
$l = \frac{e}{c}p$, $z = \frac{e}{c}q$, $t = \frac{e}{c}r$ to the vector potential $A_y(x)$ via
$W(x) = k + \frac{e}{c} A_y(x)$. -/
theorem singularSuperpot_eq_planar (k e c p q r x : ℝ) :
    singularSuperpot k (e / c * p) (e / c * q) (e / c * r) x =
      k + e / c * singularVectorPot p q r x := by
  simp only [singularSuperpot_apply, singularVectorPot_apply]
  ring

/-- Derivative of the singular superpotential $W(x) = k + lx + z/x + t$ at any nonzero $x$:
$W'(x) = l - z/x^2$. -/
theorem hasDerivAt_singularSuperpot (k l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (singularSuperpot k l z t) (l - z / x ^ 2) x := by
  rw [singularSuperpot_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ k + l * y) l x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ l * y) l x := by
      simpa using (hasDerivAt_id x).const_mul l
    convert (hasDerivAt_const x k).add hlin using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ z / y) (-(z / x ^ 2)) x := by
    have hinv := (hasDerivAt_inv hx).const_mul z
    convert hinv using 1
    · ext y; simp [div_eq_mul_inv]
    · ring
  have h3 := (h1.add h2).add (hasDerivAt_const x t)
  convert h3 using 1
  ring

/-- Pointwise derivative identity $W'(x) = l - z/x^2$ for the singular superpotential on
$x \ne 0$. -/
theorem deriv_singularSuperpot (k l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (singularSuperpot k l z t) x = l - z / x ^ 2 :=
  (hasDerivAt_singularSuperpot k l z t hx).deriv

/-- Exact expansion of the supersymmetric partner potentials $V_\pm(x) = W(x)^2 \mp W'(x)$
(with $m = 1/2$, $\hbar = 1$, $\Lambda = 0$) for the singular superpotential
$W(x) = k + lx + z/x + t$ on $x \ne 0$. -/
theorem sqmPartnerPot_singularSuperpot (plus : Bool) (k l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sqmPartnerPot plus (1 / 2) 1 (singularSuperpot k l z t) 0 x =
      (k ^ 2 + t ^ 2 + 2 * l * z + 2 * k * t - (if plus then 1 else -1) * l) +
        2 * l * x * (k + t) + 2 * z / x * (k + t) + (l * x) ^ 2 +
        (z ^ 2 + (if plus then 1 else -1) * z) / x ^ 2 := by
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [sqmPartnerPot_apply, singularSuperpot_apply, deriv_singularSuperpot k l z t hx, hsqrt]
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hx] <;> ring

/-- Explicit expansion of the upper partner potential $V_+(x)$ for the singular superpotential. -/
theorem sqmPartnerPot_singularSuperpot_true (k l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sqmPartnerPot true (1 / 2) 1 (singularSuperpot k l z t) 0 x =
      (k ^ 2 + t ^ 2 + 2 * l * z + 2 * k * t - l) +
        2 * l * x * (k + t) + 2 * z / x * (k + t) + (l * x) ^ 2 + (z ^ 2 + z) / x ^ 2 := by
  simpa using sqmPartnerPot_singularSuperpot true k l z t hx

/-- Explicit expansion of the lower partner potential $V_-(x)$ for the singular superpotential. -/
theorem sqmPartnerPot_singularSuperpot_false (k l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sqmPartnerPot false (1 / 2) 1 (singularSuperpot k l z t) 0 x =
      (k ^ 2 + t ^ 2 + 2 * l * z + 2 * k * t + l) +
        2 * l * x * (k + t) + 2 * z / x * (k + t) + (l * x) ^ 2 + (z ^ 2 - z) / x ^ 2 := by
  rw [sqmPartnerPot_singularSuperpot false k l z t hx]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **Sign discrepancy in the singular partner-potential definition**: for any
$k, t \in \mathbb{R}$ (including $k = 0, t = 0$ as well as $t > 0$ under the standing positivity
$l, z, t > 0$), at $l = 1$, $z = 1$, and $x = 2$, the literal expressions $W(x)^2 + W'(x)$ and
$W(x)^2 - W'(x)$ differ from the expanded partner potentials $V_+(x) = W(x)^2 - W'(x)$ and
$V_-(x) = W(x)^2 + W'(x)$. -/
theorem erratum_singularPartnerPot_sign (k t : ℝ) :
    let W := singularSuperpot k 1 1 t
    let x : ℝ := 2
    W x ^ 2 + deriv W x ≠ sqmPartnerPot true (1 / 2) 1 W 0 x ∧
      W x ^ 2 - deriv W x ≠ sqmPartnerPot false (1 / 2) 1 W 0 x := by
  intro W x
  have hx : x ≠ 0 := by norm_num [x]
  have hd : deriv W x = 3 / 4 := by
    rw [deriv_singularSuperpot k 1 1 t hx]
    norm_num [x]
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  constructor
  · rw [sqmPartnerPot_apply, hsqrt, hd]
    intro h
    simp only [↓reduceIte] at h
    linarith
  · rw [sqmPartnerPot_apply, hsqrt, hd]
    intro h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith

/-- Specialization $z = 0, t = 0$ reduces the singular superpotential to the linear superpotential
$W(x) = k + lx$. -/
theorem singularSuperpot_zero_zero (k l x : ℝ) :
    singularSuperpot k l 0 0 x = k + l * x := by
  simp [singularSuperpot_apply]

/-- Partner potentials for the specialization $z = 0, t = 0$ reduce to the shifted harmonic
oscillator potentials $(k + lx)^2 \mp l$. -/
theorem sqmPartnerPot_singularSuperpot_zero_zero (plus : Bool) (k l x : ℝ) :
    sqmPartnerPot plus (1 / 2) 1 (singularSuperpot k l 0 0) 0 x =
      (k + l * x) ^ 2 - (if plus then 1 else -1) * l := by
  have hfun : singularSuperpot k l 0 0 = fun y : ℝ ↦ k + l * y := by
    ext y; exact singularSuperpot_zero_zero k l y
  have hd : deriv (singularSuperpot k l 0 0) x = l := by
    rw [hfun]
    have hlin : HasDerivAt (fun y : ℝ ↦ l * y) l x := by
      simpa using (hasDerivAt_id x).const_mul l
    have h1 : HasDerivAt (fun y : ℝ ↦ k + l * y) l x := by
      convert (hasDerivAt_const x k).add hlin using 1
      ring
    exact h1.deriv
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [sqmPartnerPot_apply, singularSuperpot_zero_zero, hd, hsqrt]
  ring

/-- Partner potentials under the cancellation condition $k = -t$ on $x \ne 0$:
$V_\pm(x) = l(2z \mp 1) + (lx)^2 + (z^2 \pm z)/x^2$. -/
theorem sqmPartnerPot_singularSuperpot_eq_neg (plus : Bool) (l z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sqmPartnerPot plus (1 / 2) 1 (singularSuperpot (-t) l z t) 0 x =
      l * (2 * z - (if plus then 1 else -1)) + (l * x) ^ 2 +
        (z ^ 2 + (if plus then 1 else -1) * z) / x ^ 2 := by
  rw [sqmPartnerPot_singularSuperpot plus (-t) l z t hx]
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Unit-scale singular isochronous partner potential
$V_\pm(x) = (2z \mp 1) + x^2 + (z^2 \pm z)/x^2$, indexed by `plus = true` for $V_+$ and
`plus = false` for $V_-$. -/
noncomputable def singularIsoPot (plus : Bool) (z x : ℝ) : ℝ :=
  (2 * z - (if plus then 1 else -1)) + x ^ 2 + (z ^ 2 + (if plus then 1 else -1) * z) / x ^ 2

/-- Definitional expansion of `singularIsoPot`. -/
lemma singularIsoPot_def (plus : Bool) (z : ℝ) :
    singularIsoPot plus z = fun x ↦
      (2 * z - (if plus then 1 else -1)) + x ^ 2 +
        (z ^ 2 + (if plus then 1 else -1) * z) / x ^ 2 := (rfl)

/-- Pointwise evaluation of `singularIsoPot`. -/
@[simp, grind =] lemma singularIsoPot_apply (plus : Bool) (z x : ℝ) :
    singularIsoPot plus z x =
      (2 * z - (if plus then 1 else -1)) + x ^ 2 +
        (z ^ 2 + (if plus then 1 else -1) * z) / x ^ 2 := (rfl)

/-- Setting $k = -t$ and $l = 1$ specializes the singular partner potentials to `singularIsoPot`
on $x \ne 0$. -/
theorem sqmPartnerPot_singularSuperpot_unit (plus : Bool) (z t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sqmPartnerPot plus (1 / 2) 1 (singularSuperpot (-t) 1 z t) 0 x = singularIsoPot plus z x := by
  rw [sqmPartnerPot_singularSuperpot_eq_neg plus 1 z t hx, singularIsoPot_apply]
  ring

end SingularPotentials

section FluggeODE

/-- Flügge radial parameter $s = \sqrt{\frac{1}{4} + c}$. -/
noncomputable def fluggeParamS (c : ℝ) : ℝ :=
  Real.sqrt (1 / 4 + c)

/-- Definitional expansion of `fluggeParamS`. -/
lemma fluggeParamS_def : fluggeParamS = fun c ↦ Real.sqrt (1 / 4 + c) := (rfl)

/-- Pointwise evaluation of `fluggeParamS`. -/
@[simp, grind =] lemma fluggeParamS_apply (c : ℝ) :
    fluggeParamS c = Real.sqrt (1 / 4 + c) := (rfl)

/-- Power-law exponent $\frac{1}{2} \pm \sqrt{\frac{1}{4} + c}$ of the Flügge confluent
wavefunction at the origin. -/
noncomputable def fluggeExponent (plus : Bool) (c : ℝ) : ℝ :=
  1 / 2 + (if plus then 1 else -1) * fluggeParamS c

/-- Definitional expansion of `fluggeExponent`. -/
lemma fluggeExponent_def (plus : Bool) :
    fluggeExponent plus = fun c ↦ 1 / 2 + (if plus then 1 else -1) * fluggeParamS c := (rfl)

/-- Pointwise evaluation of `fluggeExponent`. -/
@[simp, grind =] lemma fluggeExponent_apply (plus : Bool) (c : ℝ) :
    fluggeExponent plus c = 1 / 2 + (if plus then 1 else -1) * fluggeParamS c := (rfl)

/-- First Kummer parameter $A = \frac{b}{4a} + \frac{1}{2}(1 \pm \sqrt{\frac{1}{4} + c})$ in the
Flügge confluent solution. -/
noncomputable def fluggeKummerA (plus : Bool) (a b c : ℝ) : ℝ :=
  b / (4 * a) + (1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)

/-- Definitional expansion of `fluggeKummerA`. -/
lemma fluggeKummerA_def (plus : Bool) (a b : ℝ) :
    fluggeKummerA plus a b =
      fun c ↦ b / (4 * a) + (1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c) := (rfl)

/-- Pointwise evaluation of `fluggeKummerA`. -/
@[simp, grind =] lemma fluggeKummerA_apply (plus : Bool) (a b c : ℝ) :
    fluggeKummerA plus a b c =
      b / (4 * a) + (1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c) := (rfl)

/-- Second Kummer parameter $B = 1 \pm \sqrt{\frac{1}{4} + c}$ in the Flügge confluent
solution. -/
noncomputable def fluggeKummerB (plus : Bool) (c : ℝ) : ℝ :=
  1 + (if plus then 1 else -1) * fluggeParamS c

/-- Definitional expansion of `fluggeKummerB`. -/
lemma fluggeKummerB_def (plus : Bool) :
    fluggeKummerB plus = fun c ↦ 1 + (if plus then 1 else -1) * fluggeParamS c := (rfl)

/-- Pointwise evaluation of `fluggeKummerB`. -/
@[simp, grind =] lemma fluggeKummerB_apply (plus : Bool) (c : ℝ) :
    fluggeKummerB plus c = 1 + (if plus then 1 else -1) * fluggeParamS c := (rfl)

/-- Flügge confluent hypergeometric wavefunction
$y(x) = a^{\frac{1}{2}(1 \pm s)} x^{\frac{1}{2} \pm s} e^{-ax^2/2} \, {}_1F_1(A; B; ax^2)$
constructed directly on `Complex.kummerM`. -/
noncomputable def fluggeSolution (plus : Bool) (a b c : ℝ) (x : ℝ) : ℂ :=
  ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
      x ^ fluggeExponent plus c * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ) *
    Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
      ((a * x ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `fluggeSolution`. -/
lemma fluggeSolution_def (plus : Bool) (a b c : ℝ) :
    fluggeSolution plus a b c = fun x ↦
      ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
          x ^ fluggeExponent plus c * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ) *
        Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
          ((a * x ^ 2 : ℝ) : ℂ) := (rfl)

/-- Pointwise evaluation of `fluggeSolution`. -/
@[simp, grind =] lemma fluggeSolution_apply (plus : Bool) (a b c : ℝ) (x : ℝ) :
    fluggeSolution plus a b c x =
      ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
          x ^ fluggeExponent plus c * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ) *
        Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
          ((a * x ^ 2 : ℝ) : ℂ) := (rfl)

/-- The positive-branch Kummer parameter $B_+ = 1 + \sqrt{\frac{1}{4} + c} \ge 1$ never hits a
non-positive integer pole. -/
theorem fluggeKummerB_true_add_nat_ne_zero (c : ℝ) (m : ℕ) :
    (fluggeKummerB true c : ℂ) + (m : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [fluggeKummerB_apply, fluggeParamS_apply, ↓reduceIte, one_mul, Complex.add_re,
    Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  have hsq : 0 ≤ Real.sqrt (1 / 4 + c) := Real.sqrt_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The positive-branch radial exponent satisfies $\frac{1}{2} + s > -\frac{1}{2}$ for all
$c \in \mathbb{R}$. -/
theorem neg_half_lt_fluggeExponent_true (c : ℝ) :
    -(1 / 2 : ℝ) < fluggeExponent true c := by
  simp only [fluggeExponent_apply, fluggeParamS_apply, ↓reduceIte, one_mul]
  have hsq : 0 ≤ Real.sqrt (1 / 4 + c) := Real.sqrt_nonneg _
  linarith

private lemma hasDerivAt_rpow_mul_gauss (a α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ α * Real.exp (-(a * y ^ 2) / 2))
      ((α / x - a * x) * (x ^ α * Real.exp (-(a * x ^ 2) / 2))) x := by
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have harg : HasDerivAt (fun y : ℝ ↦ -(a * y ^ 2) / 2) (-(a * x)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert ((hsq.const_mul a).neg).div_const 2 using 1
    ring
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(a * y ^ 2) / 2))
      (Real.exp (-(a * x ^ 2) / 2) * (-(a * x))) x :=
    harg.exp
  convert hrpow.mul hexp using 1
  rw [Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  ring

private lemma hasDerivAt_kummerM_comp_sq (A : ℂ) {B : ℂ} (hB : ∀ m : ℕ, B + m ≠ 0) (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.kummerM A B ((a * y ^ 2 : ℝ) : ℂ))
      (((2 * a * x : ℝ) : ℂ) * deriv (Complex.kummerM A B) ((a * x ^ 2 : ℝ) : ℂ)) x := by
  have hk : HasDerivAt (Complex.kummerM A B)
      (deriv (Complex.kummerM A B) ((a * x ^ 2 : ℝ) : ℂ)) ((a * x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.deriv_kummerM A hB]
    exact Complex.hasDerivAt_kummerM A hB _
  have hu : HasDerivAt (fun y : ℝ ↦ a * y ^ 2) (2 * a * x) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert hsq.const_mul a using 1
    ring
  have hcomp := hk.comp_ofReal.scomp x hu
  simpa [Function.comp_def, Complex.real_smul] using hcomp

private lemma hasDerivAt_deriv_kummerM_comp_sq (A : ℂ) {B : ℂ} (hB : ∀ m : ℕ, B + m ≠ 0)
    (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (Complex.kummerM A B) ((a * y ^ 2 : ℝ) : ℂ))
      (((2 * a * x : ℝ) : ℂ) * deriv (deriv (Complex.kummerM A B)) ((a * x ^ 2 : ℝ) : ℂ)) x := by
  have hB1 : ∀ m : ℕ, (B + 1) + m ≠ 0 := by
    intro m
    have hm := hB (m + 1)
    push_cast at hm ⊢
    convert hm using 1
    ring
  have hderiv_eq : deriv (Complex.kummerM A B) =
      fun z ↦ A / B * Complex.kummerM (A + 1) (B + 1) z := by
    ext z
    exact Complex.deriv_kummerM A hB z
  have hk1 : HasDerivAt (deriv (Complex.kummerM A B))
      (deriv (deriv (Complex.kummerM A B)) ((a * x ^ 2 : ℝ) : ℂ)) ((a * x ^ 2 : ℝ) : ℂ) := by
    have hd : DifferentiableAt ℂ (deriv (Complex.kummerM A B)) ((a * x ^ 2 : ℝ) : ℂ) := by
      rw [hderiv_eq]
      exact (Complex.hasDerivAt_kummerM (A + 1) hB1 _).differentiableAt.const_mul (A / B)
    exact hd.hasDerivAt
  have hu : HasDerivAt (fun y : ℝ ↦ a * y ^ 2) (2 * a * x) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert hsq.const_mul a using 1
    ring
  have hcomp := hk1.comp_ofReal.scomp x hu
  simpa [Function.comp_def, Complex.real_smul] using hcomp

/-- **Flügge confluent ODE**: for $a > 0$, $c \ge -\frac{1}{4}$, non-pole second parameter $B$,
and $x > 0$, the confluent wavefunction `fluggeSolution plus a b c` satisfies the homogeneous
second-order differential equation
$y''(x) - \frac{a^2 x^4 + bx^2 + c}{x^2} y(x) = 0$. -/
theorem fluggeSolution_ode {plus : Bool} {a b c x : ℝ} (ha : 0 < a) (hc : -1 / 4 ≤ c)
    (hb_pole : ∀ m : ℕ, (fluggeKummerB plus c : ℂ) + m ≠ 0) (hx : 0 < x) :
    deriv (deriv (fluggeSolution plus a b c)) x -
      (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) *
        fluggeSolution plus a b c x = 0 := by
  set σ : ℝ := if plus then 1 else -1
  set s : ℝ := fluggeParamS c
  set α : ℝ := fluggeExponent plus c
  set A : ℂ := (fluggeKummerA plus a b c : ℂ)
  set B : ℂ := (fluggeKummerB plus c : ℂ)
  set C₀ : ℂ := ((a ^ ((1 / 2) * (1 + σ * s)) : ℝ) : ℂ)
  let h : ℝ → ℝ := fun y ↦ y ^ α * Real.exp (-(a * y ^ 2) / 2)
  let M : ℝ → ℂ := fun y ↦ Complex.kummerM A B ((a * y ^ 2 : ℝ) : ℂ)
  let M1 : ℝ → ℂ := fun y ↦ deriv (Complex.kummerM A B) ((a * y ^ 2 : ℝ) : ℂ)
  let M2 : ℝ → ℂ := fun y ↦ deriv (deriv (Complex.kummerM A B)) ((a * y ^ 2 : ℝ) : ℂ)
  have hsol : fluggeSolution plus a b c = fun y ↦ C₀ * ((h y : ℂ) * M y) := by
    ext y
    simp only [fluggeSolution_apply, C₀, h, M, A, B, α, s, σ, Complex.ofReal_mul]
    ring
  have h_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ ↦ (h t : ℂ)) (((α / y - a * y) * h y : ℝ) : ℂ) y := by
    intro y hy
    exact (hasDerivAt_rpow_mul_gauss a α hy).ofReal_comp
  have hM_deriv : ∀ y : ℝ, HasDerivAt M (((2 * a * y : ℝ) : ℂ) * M1 y) y :=
    fun y ↦ hasDerivAt_kummerM_comp_sq A hb_pole a y
  have hM1_deriv : ∀ y : ℝ, HasDerivAt M1 (((2 * a * y : ℝ) : ℂ) * M2 y) y :=
    fun y ↦ hasDerivAt_deriv_kummerM_comp_sq A hb_pole a y
  have h1 : ∀ y : ℝ, 0 < y →
      HasDerivAt (fluggeSolution plus a b c)
        (C₀ * ((((α / y - a * y) * h y : ℝ) : ℂ) * M y +
          (h y : ℂ) * (((2 * a * y : ℝ) : ℂ) * M1 y))) y := by
    intro y hy
    rw [hsol]
    exact ((h_deriv y hy).mul (hM_deriv y)).const_mul C₀
  have hderiv_ev :
      deriv (fluggeSolution plus a b c) =ᶠ[𝓝 x]
        fun y ↦ C₀ * ((((α / y - a * y) * h y : ℝ) : ℂ) * M y +
          (h y : ℂ) * (((2 * a * y : ℝ) : ℂ) * M1 y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (h1 y hy).deriv
  have hcoeff : HasDerivAt (fun y : ℝ ↦ ((α / y - a * y : ℝ) : ℂ))
      ((-(α / x ^ 2) - a : ℝ) : ℂ) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ α / y) (-(α / x ^ 2)) x := by
      have hinv := (hasDerivAt_inv hx.ne').const_mul α
      convert hinv using 1
      · ext y; simp [div_eq_mul_inv]
      · ring
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact (hdiv.sub hlin).ofReal_comp
  have hlin2 : HasDerivAt (fun y : ℝ ↦ ((2 * a * y : ℝ) : ℂ)) ((2 * a : ℝ) : ℂ) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * a * y) (2 * a) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * a)
    exact hlin.ofReal_comp
  have hterm1 :
      HasDerivAt (fun y : ℝ ↦ (((α / y - a * y) * h y : ℝ) : ℂ) * M y)
        ((((-(α / x ^ 2) - a : ℝ) : ℂ) * (h x : ℂ) +
            ((α / x - a * x : ℝ) : ℂ) * (((α / x - a * x) * h x : ℝ) : ℂ)) * M x +
          (((α / x - a * x) * h x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M1 x)) x := by
    have hprod := (hcoeff.mul (h_deriv x hx)).mul (hM_deriv x)
    convert hprod using 1
    · ext y
      simp [Complex.ofReal_mul]
    · simp [Complex.ofReal_mul]
  have hterm2 :
      HasDerivAt (fun y : ℝ ↦ (h y : ℂ) * (((2 * a * y : ℝ) : ℂ) * M1 y))
        ((((α / x - a * x) * h x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M1 x) +
          (h x : ℂ) * (((2 * a : ℝ) : ℂ) * M1 x +
            ((2 * a * x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M2 x))) x :=
    (h_deriv x hx).mul (hlin2.mul (hM1_deriv x))
  have h2 :
      HasDerivAt (deriv (fluggeSolution plus a b c))
        (C₀ * (((((-(α / x ^ 2) - a : ℝ) : ℂ) * (h x : ℂ) +
              ((α / x - a * x : ℝ) : ℂ) * (((α / x - a * x) * h x : ℝ) : ℂ)) * M x +
            (((α / x - a * x) * h x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M1 x)) +
          ((((α / x - a * x) * h x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M1 x) +
            (h x : ℂ) * (((2 * a : ℝ) : ℂ) * M1 x +
              ((2 * a * x : ℝ) : ℂ) * (((2 * a * x : ℝ) : ℂ) * M2 x))))) x :=
    ((hterm1.add hterm2).const_mul C₀).congr_of_eventuallyEq hderiv_ev
  rw [h2.deriv, hsol]
  have hode := Complex.kummerM_ode A hb_pole ((a * x ^ 2 : ℝ) : ℂ)
  change ((a * x ^ 2 : ℝ) : ℂ) * M2 x + (B - ((a * x ^ 2 : ℝ) : ℂ)) * M1 x - A * M x = 0 at hode
  have hσ2 : σ ^ 2 = 1 := by
    cases plus <;> simp [σ]
  have hs2 : s ^ 2 = 1 / 4 + c := by
    simp only [s, fluggeParamS_apply]
    exact Real.sq_sqrt (by linarith)
  have hα_rel : α * (α - 1) = c := by
    simp only [α, fluggeExponent_apply]
    change (1 / 2 + σ * s) * (1 / 2 + σ * s - 1) = c
    nlinarith [hσ2, hs2]
  have hB_rel : B = (α : ℂ) + 1 / 2 := by
    simp only [B, α, fluggeKummerB_apply, fluggeExponent_apply]
    push_cast
    ring
  have hA_rel : (4 : ℂ) * (a : ℂ) * A = (b : ℂ) + (a : ℂ) * (2 * (α : ℂ) + 1) := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [A, α, fluggeKummerA_apply, fluggeExponent_apply]
    push_cast
    field_simp [ha']
    ring
  have hαc : (α : ℂ) * ((α : ℂ) - 1) = (c : ℂ) := by
    exact_mod_cast hα_rel
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  push_cast at hode ⊢
  have hcomb :
      C₀ * (h x : ℂ) * (4 * (a : ℂ) * (x : ℂ) ^ 2 *
        (((a : ℂ) * (x : ℂ) ^ 2) * M2 x + ((α : ℂ) + 1 / 2 - (a : ℂ) * (x : ℂ) ^ 2) * M1 x -
          A * M x)) = 0 := by
    rw [← hB_rel, hode, mul_zero, mul_zero]
  field_simp [hx']
  linear_combination hcomb + C₀ * (h x : ℂ) * M x * (x : ℂ) ^ 2 * hA_rel +
    C₀ * (h x : ℂ) * M x * hαc

/-- **Missing factor $y(x)$ in the Flügge ODE**: the literal inhomogeneous equation
$y''(x) - (a^2 x^4 + bx^2 + c)/x^2 = 0$ fails at $a = 1, b = -3, c = 0, x = 1$ both on the
trivial function $y \equiv 0$ and on the confluent ground-state solution
$y(x) = x e^{-x^2/2} = \mathrm{fluggeSolution}\;\mathrm{true}\;1\;(-3)\;0\;x$, whereas the
homogeneous equation with factor $y(x)$ holds identically for both. -/
theorem erratum_flugge_ode_missing_y :
    let a : ℝ := 1
    let b : ℝ := -3
    let c : ℝ := 0
    let x : ℝ := 1
    let y₀ : ℝ → ℂ := fun _ ↦ 0
    let y₁ : ℝ → ℂ := fluggeSolution true a b c
    (deriv (deriv y₀) x - (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) ≠ 0) ∧
    (deriv (deriv y₀) x - (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) * y₀ x = 0) ∧
    (deriv (deriv y₁) x - (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) ≠ 0) ∧
    (deriv (deriv y₁) x - (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) * y₁ x = 0) := by
  intro a b c x y₀ y₁
  have hy₁_ode :
      deriv (deriv y₁) x - (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) * y₁ x = 0 :=
    fluggeSolution_ode (by norm_num [a]) (by norm_num [c])
      (fluggeKummerB_true_add_nat_ne_zero c) (by norm_num [x])
  have hs : fluggeParamS c = 1 / 2 := by
    rw [fluggeParamS_apply, show (1 / 4 : ℝ) + c = (1 / 2) ^ 2 by norm_num [c],
      Real.sqrt_sq (by norm_num)]
  have hA : fluggeKummerA true a b c = 0 := by
    rw [fluggeKummerA_apply, hs]
    norm_num [a, b]
  have hy₁_val : y₁ x = ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simp only [y₁, fluggeSolution_apply, hA, Complex.ofReal_zero, Complex.kummerM_zero_left,
      mul_one, a, x]
    norm_num
  refine ⟨?_, ?_, ?_, hy₁_ode⟩
  · have h0 : deriv (deriv y₀) x = 0 := by simp [y₀]
    rw [h0]
    norm_num [a, b, c, x]
  · simp [y₀]
  · intro hbad
    have hsub := sub_eq_zero.mp hy₁_ode
    rw [hsub] at hbad
    have hcoeff : (((a ^ 2 * x ^ 4 + b * x ^ 2 + c) / x ^ 2 : ℝ) : ℂ) = (-2 : ℂ) := by
      norm_num [a, b, c, x]
    rw [hcoeff, hy₁_val] at hbad
    have hexp_eq : ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
      linear_combination -(1 / 2 : ℂ) * hbad
    have hreal : Real.exp (-(1 / 2 : ℝ)) = 1 := by exact_mod_cast hexp_eq
    rw [Real.exp_eq_one_iff] at hreal
    norm_num at hreal

private lemma ascPochhammer_eval_ne_zero_of_forall {B : ℂ} {n : ℕ} (hB : ∀ k < n, B + k ≠ 0) :
    (ascPochhammer ℂ n).eval B ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero (ih fun k hk ↦ hB k (Nat.lt_succ_of_lt hk)) (hB m (Nat.lt_succ_self m))

/-- Finite polynomial sum representation of a terminating Flügge solution when
$A = -n$ ($n \in \mathbb{N}$). -/
theorem fluggeSolution_terminating_eq_sum {plus : Bool} {a b c : ℝ} {n : ℕ}
    (hn : fluggeKummerA plus a b c = -(n : ℝ)) (x : ℝ) :
    fluggeSolution plus a b c x =
      ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
          x ^ fluggeExponent plus c * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          (ascPochhammer ℂ k).eval (-(n : ℂ)) /
            ((ascPochhammer ℂ k).eval (fluggeKummerB plus c : ℂ) * (k ! : ℂ)) *
            ((a * x ^ 2 : ℝ) : ℂ) ^ k := by
  rw [fluggeSolution_apply, hn]
  push_cast
  rw [Polynomial.kummerM_neg_natCast_eq_sum]

/-- Generalized Laguerre polynomial representation of a terminating Flügge solution when
$A = -n$ and $B + k \ne 0$ for all $k < n$. -/
theorem fluggeSolution_terminating_eq_genLaguerre {plus : Bool} {a b c : ℝ} {n : ℕ}
    (hn : fluggeKummerA plus a b c = -(n : ℝ))
    (hb : ∀ k < n, (fluggeKummerB plus c : ℂ) + k ≠ 0) (x : ℝ) :
    fluggeSolution plus a b c x =
      ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
          x ^ fluggeExponent plus c * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ) *
        ((n ! : ℂ) / (ascPochhammer ℂ n).eval (fluggeKummerB plus c : ℂ) *
          (Polynomial.genLaguerre ℂ (((if plus then 1 else -1) * fluggeParamS c : ℝ) : ℂ) n).eval
            ((a * x ^ 2 : ℝ) : ℂ)) := by
  set α : ℂ := (((if plus then 1 else -1) * fluggeParamS c : ℝ) : ℂ)
  have hα1 : α + 1 = (fluggeKummerB plus c : ℂ) := by
    simp only [α, fluggeKummerB_apply]
    push_cast
    ring
  have hα_pole : ∀ k < n, α + 1 + k ≠ 0 := by
    intro k hk
    rw [hα1]
    exact hb k hk
  have hlag := Polynomial.genLaguerre_eval_eq_mul_kummerM n hα_pole ((a * x ^ 2 : ℝ) : ℂ)
  rw [hα1] at hlag
  have hpoch : (ascPochhammer ℂ n).eval (fluggeKummerB plus c : ℂ) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall hb
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [fluggeSolution_apply, hn]
  congr 1
  rw [Complex.ofReal_neg, Complex.ofReal_natCast, hlag]
  field_simp [hpoch, hfac]

private lemma memLp_rpow_mul_gauss {a γ : ℝ} (ha : 0 < a) (hγ : -(1 / 2 : ℝ) < γ) :
    MemLp (fun x : ℝ ↦ ((x ^ γ * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ)) 2
      (volume.restrict (Ioi 0)) := by
  let f : ℝ → ℂ := fun x ↦ ((x ^ γ * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hr : ContinuousOn (fun x : ℝ ↦ x ^ γ) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
    have he : ContinuousOn (fun x : ℝ ↦ Real.exp (-(a * x ^ 2) / 2)) (Ioi 0) :=
      (Continuous.continuousOn (by fun_prop))
    exact Complex.continuous_ofReal.comp_continuousOn (hr.mul he)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hf_meas]
  have hsq_eq : ∀ x ∈ Ioi (0 : ℝ), ‖f x‖ ^ 2 = x ^ (2 * γ) * Real.exp (-(a * x ^ 2)) := by
    intro x hx
    have hpos : 0 ≤ x ^ γ * Real.exp (-(a * x ^ 2) / 2) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le
    rw [show ‖f x‖ = x ^ γ * Real.exp (-(a * x ^ 2) / 2) by
      simp only [f, Complex.norm_real, Real.norm_of_nonneg hpos]]
    rw [mul_pow, ← Real.rpow_natCast (x ^ γ) 2, ← Real.rpow_mul (le_of_lt hx),
      ← Real.exp_nat_mul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hmeas_sq : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x‖ ^ 2) (volume.restrict (Ioi 0)) :=
    (hf_meas.norm.pow 2)
  change IntegrableOn (fun x : ℝ ↦ ‖f x‖ ^ 2) (Ioi 0)
  rw [hsplit, integrableOn_union]
  constructor
  · have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (2 * γ)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hrpow_int.mono' (hmeas_sq.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hsq_eq x hx.1, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)]
    have hexp_le : Real.exp (-(a * x ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) hexp_le
  · set m : ℕ := Nat.ceil (max (2 * γ) 0)
    have hm : 2 * γ ≤ (m : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    set M : ℝ := (m ! : ℝ) / (a / 2) ^ m
    have hint_exp : IntegrableOn (fun x : ℝ ↦ M * Real.exp (-(a / 2) * x)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 1).const_mul M
    refine hint_exp.mono' (hmeas_sq.mono_set (Ioi_subset_Ioi (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [hsq_eq x hx0, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
    have hrpow_le : x ^ (2 * γ) ≤ x ^ m := by
      rw [← Real.rpow_natCast x m]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hm
    have hsq_ge : x ≤ x ^ 2 := by nlinarith
    have hexp1 : Real.exp (-(a * x ^ 2)) ≤ Real.exp (-(a / 2) * x) * Real.exp (-(a / 2) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpow_le : x ^ m * Real.exp (-(a / 2) * x) ≤ M := by
      have hfac := Real.pow_div_factorial_le_exp ((a / 2) * x) (by positivity) m
      have hpos_a : 0 < (a / 2) ^ m := pow_pos (by positivity) m
      have hpos_f : (0 : ℝ) < m ! := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hmul : (a / 2) ^ m * x ^ m ≤ (m ! : ℝ) * Real.exp ((a / 2) * x) := by
        rw [mul_pow] at hfac
        exact (div_le_iff₀ hpos_f).mp hfac |> fun h ↦ by linarith
      have hdiv : x ^ m ≤ M * Real.exp ((a / 2) * x) := by
        have : x ^ m = ((a / 2) ^ m * x ^ m) / (a / 2) ^ m := by field_simp [hpos_a.ne']
        have hM_eq : M * Real.exp ((a / 2) * x) =
            ((m ! : ℝ) * Real.exp ((a / 2) * x)) / (a / 2) ^ m := by
          simp only [M]
          ring
        rw [this, hM_eq]
        exact div_le_div_of_nonneg_right hmul hpos_a.le
      have hneg : Real.exp (-(a / 2) * x) = (Real.exp ((a / 2) * x))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      calc x ^ m * (Real.exp ((a / 2) * x))⁻¹
          ≤ (M * Real.exp ((a / 2) * x)) * (Real.exp ((a / 2) * x))⁻¹ :=
            mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = M := by field_simp [(Real.exp_pos _).ne']
    calc x ^ (2 * γ) * Real.exp (-(a * x ^ 2))
        ≤ x ^ m * (Real.exp (-(a / 2) * x) * Real.exp (-(a / 2) * x)) :=
          mul_le_mul hrpow_le hexp1 (Real.exp_pos _).le (pow_nonneg hx0.le _)
      _ = (x ^ m * Real.exp (-(a / 2) * x)) * Real.exp (-(a / 2) * x) := by ring
      _ ≤ M * Real.exp (-(a / 2) * x) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

/-- **$L^2(0, \infty)$ integrability and nontriviality of terminating Flügge solutions**:
when $a > 0$, $\frac{1}{2} \pm s > -\frac{1}{2}$, $A = -n$, and $B$ avoids non-positive integer
poles, `fluggeSolution plus a b c` belongs to $L^2(0, \infty)$ and does not vanish identically
on $(0, \infty)$. -/
theorem memLp_fluggeSolution_of_terminating {plus : Bool} {a b c : ℝ} {n : ℕ}
    (ha : 0 < a) (hα : -(1 / 2 : ℝ) < fluggeExponent plus c)
    (hn : fluggeKummerA plus a b c = -(n : ℝ))
    (hb_pole : ∀ m : ℕ, (fluggeKummerB plus c : ℂ) + m ≠ 0) :
    MemLp (fluggeSolution plus a b c) 2 (volume.restrict (Ioi 0)) ∧
      ∃ x > 0, fluggeSolution plus a b c x ≠ 0 := by
  set α : ℝ := fluggeExponent plus c
  set C₀ : ℂ := ((a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) : ℝ) : ℂ)
  constructor
  · let term : ℕ → ℝ → ℂ := fun k x ↦
      (C₀ * ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
        ((ascPochhammer ℂ k).eval (fluggeKummerB plus c : ℂ) * (k ! : ℂ)) * (a : ℂ) ^ k)) *
      ((x ^ (α + 2 * (k : ℝ)) * Real.exp (-(a * x ^ 2) / 2) : ℝ) : ℂ)
    have hterm_mem : ∀ k : ℕ, MemLp (term k) 2 (volume.restrict (Ioi 0)) := fun k ↦
      (memLp_rpow_mul_gauss ha (by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)).const_mul _
    have hsum_mem : ∀ s : Finset ℕ,
        MemLp (fun x ↦ ∑ k ∈ s, term k x) 2 (volume.restrict (Ioi 0)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        have heq : (fun x ↦ ∑ j ∈ insert k s, term j x) =
            fun x ↦ term k x + ∑ j ∈ s, term j x := by
          ext x
          exact Finset.sum_insert hks
        rw [heq]
        exact (hterm_mem k).add ih
    refine (hsum_mem (Finset.range (n + 1))).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [fluggeSolution_terminating_eq_sum hn x]
    simp only [term, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxpow : x ^ (α + 2 * (k : ℝ)) = x ^ α * (x ^ 2) ^ k := by
      rw [Real.rpow_add hx, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]
    rw [hxpow]
    simp only [C₀, α, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have hcont : Continuous (fun x : ℝ ↦
        Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
          ((a * x ^ 2 : ℝ) : ℂ)) := by
      have hk : Continuous (Complex.kummerM (fluggeKummerA plus a b c : ℂ)
          (fluggeKummerB plus c : ℂ)) :=
        continuousOn_univ.mp (Complex.analyticOnNhd_kummerM _ hb_pole).continuousOn
      exact hk.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have h0 : Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
        ((a * (0 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by
      simp [Complex.kummerM_zero_right]
    have hne0 : Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
        ((a * (0 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [h0]; exact one_ne_zero
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
        Complex.kummerM (fluggeKummerA plus a b c : ℂ) (fluggeKummerB plus c : ℂ)
          ((a * x ^ 2 : ℝ) : ℂ) ≠ 0 :=
      hcont.continuousAt.eventually_ne hne0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    rw [fluggeSolution_apply]
    refine mul_ne_zero ?_ (hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      linarith))
    rw [Complex.ofReal_ne_zero]
    positivity

/-- **Divergence of non-terminating Flügge solutions**: when $a > 0$ and $0 < A \le B$, the norm
$\|y(x)\|$ diverges to $+\infty$ as $x \to +\infty$ because $e^{-ax^2/2} \cdot e^{ax^2} =
e^{ax^2/2}$ dominates every power of $x$. -/
theorem tendsto_norm_fluggeSolution_atTop_of_pos {plus : Bool} {a b c : ℝ}
    (ha : 0 < a) (hA : 0 < fluggeKummerA plus a b c)
    (hAB : fluggeKummerA plus a b c ≤ fluggeKummerB plus c) :
    Tendsto (fun x : ℝ ↦ ‖fluggeSolution plus a b c x‖) atTop atTop := by
  set A : ℝ := fluggeKummerA plus a b c
  set B : ℝ := fluggeKummerB plus c
  set α : ℝ := fluggeExponent plus c
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hGammaA : 0 < Real.Gamma A := Real.Gamma_pos_of_pos hA
  have hGammaB : 0 < Real.Gamma B := Real.Gamma_pos_of_pos hB
  have hu : Tendsto (fun x : ℝ ↦ a * x ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hdiv_norm :
      Tendsto (fun x : ℝ ↦
        ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ) /
          (((Real.Gamma B / Real.Gamma A) * Real.exp (a * x ^ 2) *
            (a * x ^ 2) ^ (A - B) : ℝ) : ℂ)‖) atTop (𝓝 1) := by
    have hcomp := (Complex.tendsto_kummerM_ofReal_div_asymptotic hA hAB).comp hu
    simpa [Function.comp_def] using hcomp.norm
  set C₀ : ℝ := a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
    (Real.Gamma B / Real.Gamma A) * a ^ (A - B)
  have hC₀ : 0 < C₀ := by positivity
  set p : ℝ := α + 2 * (A - B)
  let g : ℝ → ℝ := fun x ↦ C₀ * x ^ p * Real.exp (a * x ^ 2 / 2)
  have hg_top : Tendsto g atTop atTop := by
    set m : ℕ := Nat.ceil (max (1 - p) 0)
    have hm : 1 - p ≤ (m : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hcoeff : 0 < C₀ * ((a / 2) ^ m / (m ! : ℝ)) := by positivity
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hcoeff tendsto_id)
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hexp_ge : ((a / 2) * x) ^ m / (m ! : ℝ) ≤ Real.exp (a * x ^ 2 / 2) := by
      refine le_trans (Real.pow_div_factorial_le_exp ((a / 2) * x) (by positivity) m) ?_
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hxpow_ge : x ≤ x ^ p * x ^ m := by
      rw [← Real.rpow_natCast x m, ← Real.rpow_add hx0]
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) ≤ p + (m : ℝ))
    calc C₀ * ((a / 2) ^ m / (m ! : ℝ)) * x
        ≤ C₀ * ((a / 2) ^ m / (m ! : ℝ)) * (x ^ p * x ^ m) :=
          mul_le_mul_of_nonneg_left hxpow_ge hcoeff.le
      _ = C₀ * x ^ p * (((a / 2) * x) ^ m / (m ! : ℝ)) := by rw [mul_pow]; ring
      _ ≤ C₀ * x ^ p * Real.exp (a * x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hC₀.le (Real.rpow_nonneg hx0.le _))
  have hev_ge : ∀ᶠ x in atTop, (1 / 2 : ℝ) * g x ≤ ‖fluggeSolution plus a b c x‖ := by
    have hgt := hdiv_norm.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hgt, Ioi_mem_atTop (0 : ℝ)] with x hx1 hx0
    have hx0' : 0 < x := hx0
    set D : ℝ := (Real.Gamma B / Real.Gamma A) * Real.exp (a * x ^ 2) * (a * x ^ 2) ^ (A - B)
    have hD : 0 < D := by positivity
    have hD_norm : ‖(D : ℂ)‖ = D := by
      rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
    have hkm_ge : (1 / 2 : ℝ) * D ≤
        ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ)‖ := by
      have h1 : (1 / 2 : ℝ) <
          ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ)‖ / D := by
        change (1 / 2 : ℝ) <
          ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ) / (D : ℂ)‖ at hx1
        rwa [norm_div, hD_norm] at hx1
      have h2 := (lt_div_iff₀ hD).mp h1
      linarith
    set P : ℝ := a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
      x ^ α * Real.exp (-(a * x ^ 2) / 2)
    have hP : 0 ≤ P := by positivity
    have hP_norm : ‖(P : ℂ)‖ = P := by
      rw [Complex.norm_real, Real.norm_of_nonneg hP]
    have hPD : P * D = g x := by
      have hrpow_mul : (a * x ^ 2) ^ (A - B) = a ^ (A - B) * x ^ (2 * (A - B)) := by
        rw [Real.mul_rpow ha.le (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0'.le]
        norm_num
      have hexp_mul : Real.exp (-(a * x ^ 2) / 2) * Real.exp (a * x ^ 2) =
          Real.exp (a * x ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hx_add : x ^ α * x ^ (2 * (A - B)) = x ^ p := by
        rw [← Real.rpow_add hx0']
      simp only [P, D, g, C₀]
      rw [hrpow_mul]
      calc a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) * x ^ α *
            Real.exp (-(a * x ^ 2) / 2) *
            (Real.Gamma B / Real.Gamma A * Real.exp (a * x ^ 2) *
              (a ^ (A - B) * x ^ (2 * (A - B))))
          = a ^ ((1 / 2) * (1 + (if plus then 1 else -1) * fluggeParamS c)) *
            (Real.Gamma B / Real.Gamma A) * a ^ (A - B) *
            (x ^ α * x ^ (2 * (A - B))) *
            (Real.exp (-(a * x ^ 2) / 2) * Real.exp (a * x ^ 2)) := by ring
        _ = _ := by rw [hx_add, hexp_mul]
    rw [fluggeSolution_apply, norm_mul]
    change (1 / 2 : ℝ) * g x ≤
      ‖(P : ℂ)‖ * ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ)‖
    rw [hP_norm, ← hPD]
    calc (1 / 2 : ℝ) * (P * D) = P * ((1 / 2 : ℝ) * D) := by ring
      _ ≤ P * ‖Complex.kummerM (A : ℂ) (B : ℂ) ((a * x ^ 2 : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hkm_ge hP
  exact tendsto_atTop_mono' atTop hev_ge (Tendsto.const_mul_atTop (by norm_num) hg_top)

end FluggeODE

end Papers.arxiv_2101_03922
