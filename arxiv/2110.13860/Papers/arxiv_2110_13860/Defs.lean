module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# General q-Difference Operators, Gauge Transformations, and Canonical q-Heun Equations

This module introduces the general second-order linear $q$-difference evaluation operator over an
arbitrary field, formalizes power and infinite $q$-Pochhammer gauge transformations together with
their complex-power and integer-power specializations, and defines the canonical $q$-Heun equation
and its degree-three and degree-four variants, under standard Lean axioms.

## Main declarations

- `qDiffEval`, `qDiffEval_def`, `qDiffEval_mul_left`, `qDiffEval_eq_zero_iff_of_ne_zero`,
  `qDiffEval_mul_factor`: second-order $q$-difference operator evaluation, left-scaling API, and
  multiplicative factor transformation.
- `qDiffEval_gauge_mul`, `qDiffEval_gauge_mul_equiv`, `qDiff_gauge_power`, `qDiff_gauge_power_iff`,
  `qDiff_gauge_zpow`, `qDiff_gauge_zpow_iff`, `cpow_shift_mul`, `cpow_shift_div`,
  `qDiff_gauge_cpow`, `qDiff_gauge_cpow_iff`: multiplicative $q$-character gauge transformations
  over fields, integer powers, and complex powers on `ℂ` with positive real step `q`.
- `qPochhammerInf_shift_div`, `qPochhammerInf_shift_mul`, `qDiffEval_gauge_qPochhammerInf`,
  `qDiff_gauge_qPochhammerInf`, `qDiff_gauge_qPochhammerInf_iff`,
  `qDiffEval_gauge_power_qPochhammerInf`, `qDiff_gauge_power_qPochhammerInf`:
  infinite $q$-Pochhammer shift identities, gauge transformation over complete normed fields with
  `‖q‖ < 1`, and combined power--Pochhammer gauge transformation.
- `qHeunD5Eval`, `qHeunE6Eval`, `qHeunE7Eval` (with `_def` and `_eq_qDiffEval` lemmas):
  canonical $q$-Heun operator and its degree-three and degree-four variants.
- `prop_GT_complex_witness`: explicit complex non-vacuity witness for both gauge transformations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`):
- `\label{eq:qHeun}`, `\label{eq:qHeunD15}`: `qHeunD5Eval`, `qHeunD5Eval_eq_qDiffEval`.
- `\label{eq:qHeunE16}`: `qHeunE6Eval`, `qHeunE6Eval_eq_qDiffEval`.
- `\label{eq:qHeunE17}`: `qHeunE7Eval`, `qHeunE7Eval_eq_qDiffEval`.
- `\label{prop:GT}`: `qDiff_gauge_power`, `qDiff_gauge_cpow`, `qDiff_gauge_zpow`,
  `qDiffEval_gauge_qPochhammerInf`, `qDiff_gauge_qPochhammerInf`,
  `qDiffEval_gauge_power_qPochhammerInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_13860

section Field

variable {K : Type*} [Field K]

/-- Evaluates the second-order linear $q$-difference operator
`y ↦ a z * y (z / q) + b z * y z + c z * y (q * z)` at `z` over a field `K`. -/
def qDiffEval (q : K) (a b c : K → K) (y : K → K) (z : K) : K :=
  a z * y (z / q) + b z * y z + c z * y (q * z)

/-- Definitional expansion of `qDiffEval`. -/
theorem qDiffEval_def (q : K) (a b c : K → K) (y : K → K) (z : K) :
    qDiffEval q a b c y z = a z * y (z / q) + b z * y z + c z * y (q * z) :=
  (rfl)

/-- Congruence for `qDiffEval` when the dependent function agrees at `z / q`, `z`, and `q * z`. -/
theorem qDiffEval_congr_fun {q : K} {a b c y₁ y₂ : K → K} {z : K}
    (hdiv : y₁ (z / q) = y₂ (z / q)) (hz : y₁ z = y₂ z) (hmul : y₁ (q * z) = y₂ (q * z)) :
    qDiffEval q a b c y₁ z = qDiffEval q a b c y₂ z := by
  rw [qDiffEval_def, qDiffEval_def, hdiv, hz, hmul]

/-- Scaling the coefficient functions on the left by `s : K → K` scales `qDiffEval` at `z` by
`s z`. -/
theorem qDiffEval_mul_left (q : K) (s a b c y : K → K) (z : K) :
    qDiffEval q (fun t ↦ s t * a t) (fun t ↦ s t * b t) (fun t ↦ s t * c t) y z =
      s z * qDiffEval q a b c y z := by
  rw [qDiffEval_def, qDiffEval_def]
  ring

/-- Clearing or inserting a nonzero left factor `s z ≠ 0` preserves vanishing of `qDiffEval`. -/
theorem qDiffEval_eq_zero_iff_of_ne_zero {q : K} {s a b c y : K → K} {z : K}
    (hs : s z ≠ 0) :
    qDiffEval q (fun t ↦ s t * a t) (fun t ↦ s t * b t) (fun t ↦ s t * c t) y z = 0 ↔
      qDiffEval q a b c y z = 0 := by
  rw [qDiffEval_mul_left, mul_eq_zero, or_iff_right hs]

/-- Multiplicative factor transformation: evaluating `qDiffEval` on `t ↦ w t * u t` shifts the
factor `w` into the coefficient functions of `u`. -/
theorem qDiffEval_mul_factor (q : K) (a b c w u : K → K) (z : K) :
    qDiffEval q a b c (fun t ↦ w t * u t) z =
      qDiffEval q (fun t ↦ a t * w (t / q)) (fun t ↦ b t * w t) (fun t ↦ c t * w (q * t)) u z := by
  rw [qDiffEval_def, qDiffEval_def]
  ring

/-- Factoring out a $q$-character multiplier `m` satisfying `m (q * x) = qLam * m x` and
`m (x / q) = qLam⁻¹ * m x` from `qDiffEval` at `x`. -/
theorem qDiffEval_gauge_mul {q qLam : K} {m : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    (a b c y : K → K) :
    qDiffEval q a b c (fun z ↦ m z * y z) x =
      m x * qDiffEval q (fun z ↦ qLam⁻¹ * a z) b (fun z ↦ qLam * c z) y x := by
  rw [qDiffEval_mul_factor, qDiffEval_def, qDiffEval_def, hm_mul, hm_div]
  ring

/-- Equivalence form of the $q$-character gauge transformation when `m x ≠ 0`. -/
theorem qDiffEval_gauge_mul_equiv {q qLam : K} {m : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x) (hm_ne : m x ≠ 0)
    (a b c y : K → K) :
    qDiffEval q (fun z ↦ qLam⁻¹ * a z) b (fun z ↦ qLam * c z) y x =
      (m x)⁻¹ * qDiffEval q a b c (fun z ↦ m z * y z) x := by
  rw [qDiffEval_gauge_mul hm_mul hm_div, inv_mul_cancel_left₀ hm_ne]

/-- Multiplicative power-like gauge transformation for solutions at `x`:
if `y` annihilates `(qLam⁻¹ * a, b, qLam * c)` at `x`, then `z ↦ m z * y z` annihilates `(a, b, c)`
at `x`. -/
theorem qDiff_gauge_power {q qLam : K} {m : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    {a b c y : K → K}
    (hy : qDiffEval q (fun z ↦ qLam⁻¹ * a z) b (fun z ↦ qLam * c z) y x = 0) :
    qDiffEval q a b c (fun z ↦ m z * y z) x = 0 := by
  rw [qDiffEval_gauge_mul hm_mul hm_div, hy, mul_zero]

/-- Two-way power-like gauge equivalence for `qDiffEval = 0` when `m x ≠ 0`. -/
theorem qDiff_gauge_power_iff {q qLam : K} {m : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x) (hm_ne : m x ≠ 0)
    (a b c y : K → K) :
    qDiffEval q a b c (fun z ↦ m z * y z) x = 0 ↔
      qDiffEval q (fun z ↦ qLam⁻¹ * a z) b (fun z ↦ qLam * c z) y x = 0 := by
  rw [qDiffEval_gauge_mul hm_mul hm_div, mul_eq_zero, or_iff_right hm_ne]

/-- Integer-power gauge transformation `z ↦ z ^ n * y z` over any field `K`. -/
theorem qDiff_gauge_zpow (q x : K) (n : ℤ) {a b c y : K → K}
    (hy : qDiffEval q (fun z ↦ (q ^ n)⁻¹ * a z) b (fun z ↦ q ^ n * c z) y x = 0) :
    qDiffEval q a b c (fun z ↦ z ^ n * y z) x = 0 :=
  qDiff_gauge_power (m := fun z ↦ z ^ n) (qLam := q ^ n)
    (mul_zpow q x n) (by rw [div_zpow, div_eq_mul_inv, mul_comm]) hy

/-- Two-way integer-power gauge equivalence `z ↦ z ^ n * y z` over any field `K` for nonzero
`x`. -/
theorem qDiff_gauge_zpow_iff (q : K) {x : K} (hx : x ≠ 0) (n : ℤ) (a b c y : K → K) :
    qDiffEval q a b c (fun z ↦ z ^ n * y z) x = 0 ↔
      qDiffEval q (fun z ↦ (q ^ n)⁻¹ * a z) b (fun z ↦ q ^ n * c z) y x = 0 :=
  qDiff_gauge_power_iff (m := fun z ↦ z ^ n) (qLam := q ^ n)
    (mul_zpow q x n) (by rw [div_zpow, div_eq_mul_inv, mul_comm]) (zpow_ne_zero n hx) a b c y

end Field

section Complex

/-- Forward $q$-shift identity `((q : ℂ) * z) ^ lam = (q : ℂ) ^ lam * z ^ lam` for any positive
real step `q > 0` and arbitrary `z, lam : ℂ`. -/
theorem cpow_shift_mul {q : ℝ} (hq : 0 < q) (z lam : ℂ) :
    ((q : ℂ) * z) ^ lam = (q : ℂ) ^ lam * z ^ lam :=
  TauCeti.ofReal_mul_cpow hq.le z lam

/-- Backward $q$-shift identity `(z / (q : ℂ)) ^ lam = ((q : ℂ) ^ lam)⁻¹ * z ^ lam` for any
positive real step `q > 0` and arbitrary `z, lam : ℂ`. -/
theorem cpow_shift_div {q : ℝ} (hq : 0 < q) (z lam : ℂ) :
    (z / (q : ℂ)) ^ lam = ((q : ℂ) ^ lam)⁻¹ * z ^ lam := by
  have hinv_eq : ((q⁻¹ : ℝ) : ℂ) ^ lam = ((q : ℂ) ^ lam)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← Complex.mul_cpow_ofReal_nonneg hq.le (inv_nonneg.mpr hq.le) lam]
    norm_cast
    rw [mul_inv_cancel₀ hq.ne', Complex.ofReal_one, Complex.one_cpow]
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, TauCeti.ofReal_mul_cpow (inv_nonneg.mpr hq.le) z lam,
    hinv_eq]

/-- Complex-power gauge transformation `w ↦ w ^ lam * y w` at an arbitrary `z : ℂ` with positive
real step `q > 0`. -/
theorem qDiff_gauge_cpow {q : ℝ} (hq : 0 < q) (z lam : ℂ) {a b c y : ℂ → ℂ}
    (hy : qDiffEval (q : ℂ) (fun w ↦ ((q : ℂ) ^ lam)⁻¹ * a w) b
      (fun w ↦ (q : ℂ) ^ lam * c w) y z = 0) :
    qDiffEval (q : ℂ) a b c (fun w ↦ w ^ lam * y w) z = 0 :=
  qDiff_gauge_power (m := fun w : ℂ ↦ w ^ lam) (qLam := (q : ℂ) ^ lam)
    (cpow_shift_mul hq z lam) (cpow_shift_div hq z lam) hy

/-- Two-way complex-power gauge equivalence `w ↦ w ^ lam * y w` at any nonzero `z : ℂ` with
positive real step `q > 0`. -/
theorem qDiff_gauge_cpow_iff {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0) (lam : ℂ)
    (a b c y : ℂ → ℂ) :
    qDiffEval (q : ℂ) a b c (fun w ↦ w ^ lam * y w) z = 0 ↔
      qDiffEval (q : ℂ) (fun w ↦ ((q : ℂ) ^ lam)⁻¹ * a w) b
        (fun w ↦ (q : ℂ) ^ lam * c w) y z = 0 := by
  have hne : z ^ lam ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz]
    exact Complex.exp_ne_zero _
  exact qDiff_gauge_power_iff (m := fun w : ℂ ↦ w ^ lam) (qLam := (q : ℂ) ^ lam)
    (cpow_shift_mul hq z lam) (cpow_shift_div hq z lam) hne a b c y

end Complex

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Backward $q$-shift identity for the infinite $q$-Pochhammer factor `(α * q * z; q)_∞` when
`‖q‖ < 1` and `q ≠ 0`. -/
theorem qPochhammerInf_shift_div {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (α x : 𝕜) :
    TauCeti.qPochhammerInf (α * q * (x / q)) q =
      (1 - α * x) * TauCeti.qPochhammerInf (α * q * x) q := by
  have harg₁ : α * q * (x / q) = α * x := by field_simp
  have harg₂ : α * x * q = α * q * x := by ring
  rw [harg₁, TauCeti.qPochhammerInf_eq_mul_shift hq (α * x), harg₂]

/-- Forward $q$-shift identity for the infinite $q$-Pochhammer factor `(α * q * z; q)_∞` when
`‖q‖ < 1`. -/
theorem qPochhammerInf_shift_mul {q : 𝕜} (hq : ‖q‖ < 1) (α x : 𝕜) :
    (1 - α * q * x) * TauCeti.qPochhammerInf (α * q * (q * x)) q =
      TauCeti.qPochhammerInf (α * q * x) q := by
  have harg : α * q * (q * x) = α * q * x * q := by ring
  rw [harg, ← TauCeti.qPochhammerInf_eq_mul_shift hq (α * q * x)]

/-- Infinite $q$-Pochhammer gauge identity for `qDiffEval`: multiplying `y z` by `(α q z; q)_∞`
transfers the linear factor `(1 - α z)` from the backward-shift coefficient to `(1 - α q z)` on
the forward-shift coefficient. -/
theorem qDiffEval_gauge_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (α : 𝕜) (a b c y : 𝕜 → 𝕜) (x : 𝕜) :
    qDiffEval q a b (fun z ↦ (1 - α * q * z) * c z)
        (fun z ↦ TauCeti.qPochhammerInf (α * q * z) q * y z) x =
      TauCeti.qPochhammerInf (α * q * x) q *
        qDiffEval q (fun z ↦ (1 - α * z) * a z) b c y x := by
  rw [qDiffEval_mul_factor, qDiffEval_def, qDiffEval_def,
    qPochhammerInf_shift_div hq hq₀ α x]
  have hshift := qPochhammerInf_shift_mul hq α x
  linear_combination (c x * y (q * x)) * hshift

/-- Infinite $q$-Pochhammer gauge transformation for solutions of a $q$-difference equation when
`‖q‖ < 1` and `q ≠ 0`. -/
theorem qDiff_gauge_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {α : 𝕜} {a b c y : 𝕜 → 𝕜} {x : 𝕜}
    (hy : qDiffEval q (fun z ↦ (1 - α * z) * a z) b c y x = 0) :
    qDiffEval q a b (fun z ↦ (1 - α * q * z) * c z)
      (fun z ↦ TauCeti.qPochhammerInf (α * q * z) q * y z) x = 0 := by
  rw [qDiffEval_gauge_qPochhammerInf hq hq₀, hy, mul_zero]

/-- Two-way infinite $q$-Pochhammer gauge equivalence when `(α q x; q)_∞ ≠ 0`. -/
theorem qDiff_gauge_qPochhammerInf_iff {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {α : 𝕜} (a b c y : 𝕜 → 𝕜) {x : 𝕜}
    (hne : TauCeti.qPochhammerInf (α * q * x) q ≠ 0) :
    qDiffEval q a b (fun z ↦ (1 - α * q * z) * c z)
        (fun z ↦ TauCeti.qPochhammerInf (α * q * z) q * y z) x = 0 ↔
      qDiffEval q (fun z ↦ (1 - α * z) * a z) b c y x = 0 := by
  rw [qDiffEval_gauge_qPochhammerInf hq hq₀, mul_eq_zero, or_iff_right hne]

/-- Combined power-like and infinite $q$-Pochhammer gauge identity for `qDiffEval`, factoring out
`m x * TauCeti.qPochhammerInf (β * x) q` for `β = α * q`. -/
theorem qDiffEval_gauge_power_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {α β qLam : 𝕜} (hβ : β = α * q) {m : 𝕜 → 𝕜} {x : 𝕜}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    (a b c y : 𝕜 → 𝕜) :
    qDiffEval q a b (fun z ↦ (1 - β * z) * c z)
        (fun z ↦ m z * TauCeti.qPochhammerInf (β * z) q * y z) x =
      m x * TauCeti.qPochhammerInf (β * x) q *
        qDiffEval q (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) b (fun z ↦ qLam * c z) y x := by
  subst hβ
  have hfun : (fun z ↦ m z * TauCeti.qPochhammerInf (α * q * z) q * y z) =
      (fun z ↦ m z * (TauCeti.qPochhammerInf (α * q * z) q * y z)) := by
    funext z
    ring
  rw [hfun, qDiffEval_gauge_mul hm_mul hm_div]
  have hcomm : (fun z ↦ qLam * ((1 - α * q * z) * c z)) =
      (fun z ↦ (1 - α * q * z) * (qLam * c z)) := by
    funext z
    ring
  rw [hcomm, qDiffEval_gauge_qPochhammerInf hq hq₀]
  have ha : (fun z ↦ (1 - α * z) * (qLam⁻¹ * a z)) =
      (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) := by
    funext z
    ring
  rw [ha]
  ring

/-- Combined power-like and infinite $q$-Pochhammer gauge transformation for solutions of a
$q$-difference equation. -/
theorem qDiff_gauge_power_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {α β qLam : 𝕜} (hβ : β = α * q) {m : 𝕜 → 𝕜} {x : 𝕜}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    {a b c y : 𝕜 → 𝕜}
    (hy : qDiffEval q (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) b (fun z ↦ qLam * c z) y x = 0) :
    qDiffEval q a b (fun z ↦ (1 - β * z) * c z)
      (fun z ↦ m z * TauCeti.qPochhammerInf (β * z) q * y z) x = 0 := by
  rw [qDiffEval_gauge_power_qPochhammerInf hq hq₀ hβ hm_mul hm_div, hy, mul_zero]

end NormedField

section QHeun

variable {K : Type*} [Field K]

/-- Evaluates the canonical $q$-Heun operator (with $q = \mathrm{qHalf}^2$,
$h_3^{1/2} = \mathrm{h_3Half}$, and $(l_1 l_2 l_3 l_4 h_1 h_2)^{1/2} = \mathrm{prodHalf}$)
on `g` at `x`. -/
def qHeunD5Eval (qHalf h₁ h₂ h₃Half l₁ l₂ l₃ l₄ E prodHalf : K) (g : K → K) (x : K) : K :=
  (x - h₁ * qHalf) * (x - h₂ * qHalf) * g (x / qHalf ^ 2) +
    l₃ * l₄ * (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * g (qHalf ^ 2 * x) -
    ((l₃ + l₄) * x ^ 2 + E * x + prodHalf * (h₃Half + h₃Half⁻¹)) * g x

/-- Definitional expansion of `qHeunD5Eval`. -/
theorem qHeunD5Eval_def (qHalf h₁ h₂ h₃Half l₁ l₂ l₃ l₄ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunD5Eval qHalf h₁ h₂ h₃Half l₁ l₂ l₃ l₄ E prodHalf g x =
      (x - h₁ * qHalf) * (x - h₂ * qHalf) * g (x / qHalf ^ 2) +
        l₃ * l₄ * (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * g (qHalf ^ 2 * x) -
        ((l₃ + l₄) * x ^ 2 + E * x + prodHalf * (h₃Half + h₃Half⁻¹)) * g x :=
  (rfl)

/-- Rewrites `qHeunD5Eval` as `qDiffEval` with step `qHalf ^ 2`. -/
theorem qHeunD5Eval_eq_qDiffEval (qHalf h₁ h₂ h₃Half l₁ l₂ l₃ l₄ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunD5Eval qHalf h₁ h₂ h₃Half l₁ l₂ l₃ l₄ E prodHalf g x =
      qDiffEval (qHalf ^ 2)
        (fun z ↦ (z - h₁ * qHalf) * (z - h₂ * qHalf))
        (fun z ↦ -((l₃ + l₄) * z ^ 2 + E * z + prodHalf * (h₃Half + h₃Half⁻¹)))
        (fun z ↦ l₃ * l₄ * (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹))
        g x := by
  rw [qHeunD5Eval_def, qDiffEval_def]
  ring

/-- Evaluates the degree-three variant of the $q$-Heun operator (with $q = \mathrm{qHalf}^2$,
$h_4^{1/2} = \mathrm{h_4Half}$, and $(l_1 l_2 l_3 h_1 h_2 h_3)^{1/2} = \mathrm{prodHalf}$)
on `g` at `x`. -/
def qHeunE6Eval (qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf : K) (g : K → K) (x : K) : K :=
  (x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf) * g (x / qHalf ^ 2) +
    (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹) * g (qHalf ^ 2 * x) +
    (-(qHalf + qHalf⁻¹) * x ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * x ^ 2 - E * x +
      prodHalf * (h₄Half⁻¹ + h₄Half)) * g x

/-- Definitional expansion of `qHeunE6Eval`. -/
theorem qHeunE6Eval_def (qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunE6Eval qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf g x =
      (x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf) * g (x / qHalf ^ 2) +
        (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹) * g (qHalf ^ 2 * x) +
        (-(qHalf + qHalf⁻¹) * x ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * x ^ 2 - E * x +
          prodHalf * (h₄Half⁻¹ + h₄Half)) * g x :=
  (rfl)

/-- Rewrites `qHeunE6Eval` as `qDiffEval` with step `qHalf ^ 2`. -/
theorem qHeunE6Eval_eq_qDiffEval (qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunE6Eval qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf g x =
      qDiffEval (qHalf ^ 2)
        (fun z ↦ (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf))
        (fun z ↦ -(qHalf + qHalf⁻¹) * z ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * z ^ 2 -
          E * z + prodHalf * (h₄Half⁻¹ + h₄Half))
        (fun z ↦ (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹))
        g x := by
  rw [qHeunE6Eval_def, qDiffEval_def]
  ring

/-- Evaluates the degree-four variant of the $q$-Heun operator (with $q = \mathrm{qHalf}^2$ and
$(h_1 h_2 h_3 h_4 l_1 l_2 l_3 l_4)^{1/2} = \mathrm{prodHalf}$) on `g` at `x`. -/
def qHeunE7Eval (qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf : K) (g : K → K) (x : K) : K :=
  (x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf) * (x - h₄ * qHalf) *
      g (x / qHalf ^ 2) +
    (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹) * (x - l₄ * qHalf⁻¹) *
      g (qHalf ^ 2 * x) +
    (-(qHalf + qHalf⁻¹) * x ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * x ^ 3 + E * x ^ 2 +
      prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * x -
        (qHalf + qHalf⁻¹))) * g x

/-- Definitional expansion of `qHeunE7Eval`. -/
theorem qHeunE7Eval_def (qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf g x =
      (x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf) * (x - h₄ * qHalf) *
          g (x / qHalf ^ 2) +
        (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹) * (x - l₄ * qHalf⁻¹) *
          g (qHalf ^ 2 * x) +
        (-(qHalf + qHalf⁻¹) * x ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * x ^ 3 + E * x ^ 2 +
          prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * x -
            (qHalf + qHalf⁻¹))) * g x :=
  (rfl)

/-- Rewrites `qHeunE7Eval` as `qDiffEval` with step `qHalf ^ 2`. -/
theorem qHeunE7Eval_eq_qDiffEval (qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf : K)
    (g : K → K) (x : K) :
    qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf g x =
      qDiffEval (qHalf ^ 2)
        (fun z ↦ (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf))
        (fun z ↦ -(qHalf + qHalf⁻¹) * z ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * z ^ 3 +
          E * z ^ 2 + prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * z -
            (qHalf + qHalf⁻¹)))
        (fun z ↦ (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹))
        g x := by
  rw [qHeunE7Eval_def, qDiffEval_def]
  ring

end QHeun

section ComplexWitness

/-- Non-vacuity witness on `ℂ` at `q = 1 / 2`, `α = 1`, `x = 1 / 3`, and `λ = 1 / 2`, confirming
that `(1 / 6; 1 / 2)_∞ ≠ 0`, both gauge equivalences hold unconditionally for arbitrary
coefficients, and explicit constant solution `y = 1` produces nontrivial transformed solutions. -/
theorem prop_GT_complex_witness :
    TauCeti.qPochhammerInf (1 / 6 : ℂ) (1 / 2) ≠ 0 ∧
      ((1 / 3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0) ∧
      (∀ a b c y : ℂ → ℂ,
        qDiffEval ((1 / 2 : ℝ) : ℂ) a b c (fun z ↦ z ^ (1 / 2 : ℂ) * y z) ((1 / 3 : ℝ) : ℂ) = 0 ↔
          qDiffEval ((1 / 2 : ℝ) : ℂ) (fun z ↦ (((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ * a z) b
            (fun z ↦ ((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * c z) y ((1 / 3 : ℝ) : ℂ) = 0) ∧
      (∀ a b c y : ℂ → ℂ,
        qDiffEval (1 / 2 : ℂ) a b (fun z ↦ (1 - 1 * (1 / 2 : ℂ) * z) * c z)
            (fun z ↦ TauCeti.qPochhammerInf (1 * (1 / 2 : ℂ) * z) (1 / 2) * y z) (1 / 3 : ℂ) =
              0 ↔
          qDiffEval (1 / 2 : ℂ) (fun z ↦ (1 - 1 * z) * a z) b c y (1 / 3 : ℂ) = 0) ∧
      qDiffEval ((1 / 2 : ℝ) : ℂ) (fun _ ↦ 1)
          (fun _ ↦ -((((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ + ((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)))
          (fun _ ↦ 1) (fun z ↦ z ^ (1 / 2 : ℂ) * 1) ((1 / 3 : ℝ) : ℂ) = 0 ∧
      qDiffEval (1 / 2 : ℂ) (fun _ ↦ 1) (fun z ↦ z - 2) (fun z ↦ (1 - 1 * (1 / 2 : ℂ) * z) * 1)
          (fun z ↦ TauCeti.qPochhammerInf (1 * (1 / 2 : ℂ) * z) (1 / 2) * 1) (1 / 3 : ℂ) = 0 := by
  have hq_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hq_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have ha_norm : ‖(1 / 6 : ℂ)‖ < 1 := by norm_num
  have hpoch_ne : TauCeti.qPochhammerInf (1 / 6 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm ha_norm
  have hcpow_ne : (1 / 3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hpoch_shift_ne : TauCeti.qPochhammerInf (1 * (1 / 2 : ℂ) * (1 / 3 : ℂ)) (1 / 2) ≠ 0 := by
    convert hpoch_ne using 2
    norm_num
  refine ⟨hpoch_ne, hcpow_ne,
    qDiff_gauge_cpow_iff hq_pos (by norm_num) (1 / 2 : ℂ),
    fun a b c y ↦ qDiff_gauge_qPochhammerInf_iff hq_norm hq_ne a b c y hpoch_shift_ne,
    ?_, ?_⟩
  · refine qDiff_gauge_cpow hq_pos ((1 / 3 : ℝ) : ℂ) (1 / 2 : ℂ) ?_
    rw [qDiffEval_def]
    ring
  · refine qDiff_gauge_qPochhammerInf hq_norm hq_ne ?_
    rw [qDiffEval_def]
    norm_num

end ComplexWitness

end Papers.arxiv_2110_13860
