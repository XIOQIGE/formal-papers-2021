module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boris Khesin and Hanchun Wang,
"The Golden Ratio and Hydrodynamics", arXiv:2104.02225 (v1),
https://arxiv.org/abs/2104.02225. Original paper copyright (c) 2021 Boris Khesin and
Hanchun Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Algebra.Field.CrossRatio
public import PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex
public import Mathlib.Analysis.SpecificLimits.Fibonacci

/-!
# Golden Ratio Characterizations, Ordered Cross-Ratios, and Action Balance

This module formalizes the algebraic, projective, and stream-function foundations of Boris Khesin
and Hanchun Wang, *The Golden Ratio and Hydrodynamics* (`arXiv:2104.02225v1`), in Lean with
standard axioms. Building on Mathlib's `Real.goldenRatio` ($\phi = \frac{1 + \sqrt{5}}{2}$),
`Real.goldenConj` ($\psi = \frac{1 - \sqrt{5}}{2}$), and consecutive Fibonacci ratio limits
`tendsto_fib_succ_div_fib_atTop`, we establish:

1. Characterization of $\phi$ as the unique positive root of $x^2 - x - 1 = 0$, the self-similar
   golden-rectangle proportion $a / b = b / (a - b)$, strict $0.5\%$–$0.6\%$ relative-error bounds
   between $\phi$ and the mile-to-kilometer factor $1.6093$, and the cubic identities
   $\phi^3 = 2 + \sqrt{5}$ and $(\phi^3)^{-1} = \sqrt{5} - 2$.
2. The ordered cross-ratio
   $\mathrm{CR}(y_1, y_2, y_3, y_4) = \frac{(y_1 - y_4)(y_2 - y_3)}{(y_1 - y_2)(y_3 - y_4)}$ over a
   field, bridged to `Field.crossRatio`, its Möbius and affine invariance, closed formulas and
   reciprocal invariance on symmetric quadruples $(a, b, -b, -a)$ and $(r, 1, -1, -r)$, golden-ratio
   evaluations at $2 + \sqrt{5}$ and $\sqrt{5} - 2$, and complex mirror formulas for
   $(z_1, z_2, \overline{z}_2, \overline{z}_1)$.
3. The inverse-distance action $c / |p - q|$, showing that balancing the actions of $A$ and $-A$ on
   $E > 0$ against $-E$ uniquely forces $A = (2 + \sqrt{5}) E$ and
   $\mathrm{CR}(A, E, -E, -A) = \phi$, together with the symplectic gradient velocity
   $v_C(z) = (-2 \pi C) K(z)$ and speed law $\|v_C(z)\| = |C| / \|z\|$ for the logarithmic stream
   function $\psi_C(z) = C \log \|z\|$.

## Main declarations

* `Papers.arxiv_2104_02225.goldenRatio_unique_pos_root`,
  `Papers.arxiv_2104_02225.IsGoldenRectangle`, `Papers.arxiv_2104_02225.isGoldenRectangle_def`,
  `Papers.arxiv_2104_02225.isGoldenRectangle_iff`,
  `Papers.arxiv_2104_02225.isGoldenRectangle_iff_div_eq_goldenRatio`,
  `Papers.arxiv_2104_02225.IsGoldenRectangle.div_eq_goldenRatio`,
  `Papers.arxiv_2104_02225.isGoldenRectangle_goldenRatio_one`: quadratic and golden-rectangle
  characterizations of `Real.goldenRatio`.
* `Papers.arxiv_2104_02225.abs_goldenRatio_sub_mileKmFactor_div_lt`,
  `Papers.arxiv_2104_02225.mileKmFactor_rel_error_gt`,
  `Papers.arxiv_2104_02225.two_add_sqrt_five_pos`,
  `Papers.arxiv_2104_02225.sqrt_five_sub_two_pos`,
  `Papers.arxiv_2104_02225.goldenRatio_cube_eq_two_add_sqrt_five`,
  `Papers.arxiv_2104_02225.inv_two_add_sqrt_five`,
  `Papers.arxiv_2104_02225.inv_goldenRatio_cube_eq_sqrt_five_sub_two`: mile-to-kilometer error
  bounds and cubic golden-ratio identities.
* `Papers.arxiv_2104_02225.orderedCrossRatio`, `Papers.arxiv_2104_02225.orderedCrossRatio_def`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_neg_crossRatio`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_moebius`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_affine`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_eq_div`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_unit`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_pair`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_inv_symm_unit`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_two_add_sqrt_five`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_sqrt_five_sub_two`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_conj_pair`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_conj_pair_of_re_eq`: ordered cross-ratio, invariance,
  symmetric and conjugate-pair formulas, and golden-ratio evaluations.
* `Papers.arxiv_2104_02225.inverseDistAction`, `Papers.arxiv_2104_02225.inverseDistAction_def`,
  `Papers.arxiv_2104_02225.inverseDistAction_apply`,
  `Papers.arxiv_2104_02225.inverseDistAction_comm`,
  `Papers.arxiv_2104_02225.action_balance_unit_iff`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_goldenRatio_of_unit_action_balance`,
  `Papers.arxiv_2104_02225.inverseDistAction_balance_iff`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_goldenRatio_of_inverseDistAction_balance`:
  inverse-distance action balance and golden-ratio cross-ratio theorem.
* `Papers.arxiv_2104_02225.logStreamFunction`, `Papers.arxiv_2104_02225.logStreamFunction_def`,
  `Papers.arxiv_2104_02225.logStreamFunction_apply`,
  `Papers.arxiv_2104_02225.logStreamFunction_eq_mul_planarNewtonianKernel`,
  `Papers.arxiv_2104_02225.logStreamVelocity`, `Papers.arxiv_2104_02225.logStreamVelocity_def`,
  `Papers.arxiv_2104_02225.logStreamVelocity_apply`,
  `Papers.arxiv_2104_02225.hasFDerivAt_logStreamFunction`,
  `Papers.arxiv_2104_02225.fderiv_logStreamFunction_eq_inner_I_mul_logStreamVelocity`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity_eq_inverseDistAction`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity_ofReal_sub_eq_inverseDistAction`: logarithmic
  stream function, symplectic gradient relation, and inverse-distance speed law.

## Source correspondence

* *Mysterious Golden Ratios* (`goldenhydro2.tex`, lines 229–279):
  `tendsto_fib_succ_div_fib_atTop`, `tendsto_fib_div_fib_succ_atTop` (Mathlib),
  `Papers.arxiv_2104_02225.abs_goldenRatio_sub_mileKmFactor_div_lt`,
  `Papers.arxiv_2104_02225.mileKmFactor_rel_error_gt`,
  `Papers.arxiv_2104_02225.IsGoldenRectangle`,
  `Papers.arxiv_2104_02225.isGoldenRectangle_iff_div_eq_goldenRatio`,
  `Papers.arxiv_2104_02225.goldenRatio_unique_pos_root`,
  `Papers.arxiv_2104_02225.goldenRatio_cube_eq_two_add_sqrt_five`,
  `Papers.arxiv_2104_02225.inv_goldenRatio_cube_eq_sqrt_five_sub_two`.
* *Ordered cross-ratio and mirror quadruples* (`goldenhydro2.tex`, lines 534–540 and
  ``(iii)): `Papers.arxiv_2104_02225.orderedCrossRatio`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_neg_crossRatio`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_moebius`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_affine`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_unit`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_pair`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_symm_eq_div`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_inv_symm_unit`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_two_add_sqrt_five`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_sqrt_five_sub_two`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_conj_pair`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_conj_pair_of_re_eq`.
* *Inverse-distance action balance and logarithmic stream-function velocity*
  (`goldenhydro2.tex`, lines 558–587): `Papers.arxiv_2104_02225.inverseDistAction`,
  `Papers.arxiv_2104_02225.action_balance_unit_iff`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_goldenRatio_of_unit_action_balance`,
  `Papers.arxiv_2104_02225.inverseDistAction_balance_iff`,
  `Papers.arxiv_2104_02225.orderedCrossRatio_eq_goldenRatio_of_inverseDistAction_balance`,
  `Papers.arxiv_2104_02225.logStreamFunction`, `Papers.arxiv_2104_02225.logStreamVelocity`,
  `Papers.arxiv_2104_02225.fderiv_logStreamFunction_eq_inner_I_mul_logStreamVelocity`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity_eq_inverseDistAction`,
  `Papers.arxiv_2104_02225.norm_logStreamVelocity_ofReal_sub_eq_inverseDistAction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02225

open InnerProductSpace TauCeti.PDE
open scoped InnerProductSpace

/-! ### Golden ratio, golden rectangles, and mile-to-kilometer approximation -/

/-- Among positive real numbers, the golden ratio $\phi = \frac{1 + \sqrt{5}}{2}$ is the unique
root of the quadratic equation $x^2 - x - 1 = 0$. -/
theorem goldenRatio_unique_pos_root {x : ℝ} (hx : 0 < x) :
    x ^ 2 - x - 1 = 0 ↔ x = Real.goldenRatio := by
  have hfac : x ^ 2 - x - 1 = (x - Real.goldenRatio) * (x - Real.goldenConj) := by
    linear_combination -x * Real.goldenRatio_add_goldenConj - Real.goldenRatio_mul_goldenConj
  have hpos : x - Real.goldenConj ≠ 0 := by linarith [Real.goldenConj_neg]
  rw [hfac, mul_eq_zero, or_iff_left hpos, sub_eq_zero]

/-- Side lengths $a, b \in \mathbb{R}$ form a **golden rectangle** when $0 < b < a$ and removing a
$b \times b$ square leaves a rectangle of side lengths $b$ and $a - b$ with the same aspect ratio
$a / b = b / (a - b)$. -/
def IsGoldenRectangle (a b : ℝ) : Prop :=
  0 < b ∧ b < a ∧ a / b = b / (a - b)

/-- Explicit defining formula for `IsGoldenRectangle`. -/
theorem isGoldenRectangle_def (a b : ℝ) :
    IsGoldenRectangle a b = (0 < b ∧ b < a ∧ a / b = b / (a - b)) := rfl

@[simp, grind =]
theorem isGoldenRectangle_iff {a b : ℝ} :
    IsGoldenRectangle a b ↔ 0 < b ∧ b < a ∧ a / b = b / (a - b) := Iff.rfl

/-- For side lengths satisfying $0 < b < a$, the pair $(a, b)$ forms a golden rectangle if and only
if the aspect ratio $a / b$ equals `Real.goldenRatio`. -/
theorem isGoldenRectangle_iff_div_eq_goldenRatio {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    IsGoldenRectangle a b ↔ a / b = Real.goldenRatio := by
  have hb0 : b ≠ 0 := hb.ne'
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [isGoldenRectangle_iff, and_iff_right hb, and_iff_right hab, div_eq_div_iff hb0 hsub,
    ← goldenRatio_unique_pos_root (div_pos (hb.trans hab) hb)]
  have hsq : (a / b) ^ 2 - a / b - 1 = (a * (a - b) - b * b) / b ^ 2 := by field_simp
  rw [hsq, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hb0), sub_eq_zero]

/-- In any golden rectangle with side lengths $a$ and $b$, the aspect ratio $a / b$ equals
`Real.goldenRatio`. -/
theorem IsGoldenRectangle.div_eq_goldenRatio {a b : ℝ} (h : IsGoldenRectangle a b) :
    a / b = Real.goldenRatio :=
  (isGoldenRectangle_iff_div_eq_goldenRatio h.1 h.2.1).mp h

/-- The canonical pair $(\phi, 1)$ forms a golden rectangle. -/
theorem isGoldenRectangle_goldenRatio_one : IsGoldenRectangle Real.goldenRatio 1 :=
  (isGoldenRectangle_iff_div_eq_goldenRatio zero_lt_one Real.one_lt_goldenRatio).mpr
    (div_one Real.goldenRatio)

/-- The relative error $|\phi - 1.6093| / 1.6093$ between the golden ratio and the
mile-to-kilometer conversion factor $1.6093$ is strictly less than $0.6\%$ ($6 / 1000$). -/
theorem abs_goldenRatio_sub_mileKmFactor_div_lt :
    |Real.goldenRatio - (1.6093 : ℝ)| / 1.6093 < 6 / 1000 := by
  have hlow : (2234693 / 1000000 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : √5 < (22379116 / 10000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.goldenRatio - (1.6093 : ℝ) := by rw [Real.goldenRatio]; linarith
  rw [abs_of_pos hpos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.6093), Real.goldenRatio]
  linarith

/-- The relative error $|\phi - 1.6093| / 1.6093$ between the golden ratio and the
mile-to-kilometer conversion factor $1.6093$ is strictly greater than $0.5\%$ ($5 / 1000$). -/
theorem mileKmFactor_rel_error_gt :
    5 / 1000 < |Real.goldenRatio - (1.6093 : ℝ)| / 1.6093 := by
  have hlow : (2234693 / 1000000 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.goldenRatio - (1.6093 : ℝ) := by rw [Real.goldenRatio]; linarith
  rw [abs_of_pos hpos, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.6093), Real.goldenRatio]
  linarith

/-- Positivity of $2 + \sqrt{5}$. -/
theorem two_add_sqrt_five_pos : (0 : ℝ) < 2 + √5 := by positivity

/-- Positivity of $\sqrt{5} - 2$. -/
theorem sqrt_five_sub_two_pos : (0 : ℝ) < √5 - 2 := by
  rw [sub_pos, Real.lt_sqrt zero_le_two]
  norm_num

/-- The cube of the golden ratio satisfies $\phi^3 = 2 + \sqrt{5}$. -/
theorem goldenRatio_cube_eq_two_add_sqrt_five : Real.goldenRatio ^ 3 = 2 + √5 := by
  calc
    Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
    _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
    _ = 2 + √5 := by rw [Real.goldenRatio_sq, Real.goldenRatio]; ring

/-- The multiplicative inverse of $2 + \sqrt{5}$ in $\mathbb{R}$ equals $\sqrt{5} - 2$. -/
theorem inv_two_add_sqrt_five : (2 + √5 : ℝ)⁻¹ = √5 - 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (2 + √5 : ℝ) * (√5 - 2) = √5 ^ 2 - 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

/-- The reciprocal of the cubed golden ratio satisfies $(\phi^3)^{-1} = \sqrt{5} - 2$. -/
theorem inv_goldenRatio_cube_eq_sqrt_five_sub_two : (Real.goldenRatio ^ 3)⁻¹ = √5 - 2 := by
  rw [goldenRatio_cube_eq_two_add_sqrt_five, inv_two_add_sqrt_five]

/-! ### Ordered cross-ratio and symmetric / complex-conjugate mirror quadruples -/

section OrderedCrossRatio

variable {K : Type*} [Field K]

/-- The ordered cross-ratio
$\mathrm{CR}(y_1, y_2, y_3, y_4) = \frac{(y_1 - y_4)(y_2 - y_3)}{(y_1 - y_2)(y_3 - y_4)}$ of four
elements of a field $K$, positive when $y_1 > y_2 > y_3 > y_4$ in an ordered field. -/
def orderedCrossRatio (y₁ y₂ y₃ y₄ : K) : K :=
  (y₁ - y₄) * (y₂ - y₃) / ((y₁ - y₂) * (y₃ - y₄))

/-- Explicit defining formula for `orderedCrossRatio`. -/
theorem orderedCrossRatio_def (y₁ y₂ y₃ y₄ : K) :
    orderedCrossRatio y₁ y₂ y₃ y₄ = (y₁ - y₄) * (y₂ - y₃) / ((y₁ - y₂) * (y₃ - y₄)) := rfl

/-- The ordered cross-ratio `orderedCrossRatio` equals the negation of `Field.crossRatio`. -/
@[simp, grind =]
theorem orderedCrossRatio_eq_neg_crossRatio (y₁ y₂ y₃ y₄ : K) :
    orderedCrossRatio y₁ y₂ y₃ y₄ = -Field.crossRatio y₁ y₂ y₃ y₄ := by
  rw [orderedCrossRatio_def, Field.crossRatio_def, ← neg_div]
  congr 1 <;> ring

/-- **Möbius invariance of the ordered cross-ratio**: any linear fractional transformation
$t \mapsto (\alpha t + \beta) / (\gamma t + \delta)$ with nonzero determinant
$\alpha \delta - \beta \gamma \neq 0$ preserves `orderedCrossRatio` at four points where the
denominator $\gamma t + \delta$ does not vanish. -/
theorem orderedCrossRatio_moebius {α β γ δ y₁ y₂ y₃ y₄ : K} (hdet : α * δ - β * γ ≠ 0)
    (hy₁ : γ * y₁ + δ ≠ 0) (hy₂ : γ * y₂ + δ ≠ 0) (hy₃ : γ * y₃ + δ ≠ 0)
    (hy₄ : γ * y₄ + δ ≠ 0) :
    orderedCrossRatio ((α * y₁ + β) / (γ * y₁ + δ)) ((α * y₂ + β) / (γ * y₂ + δ))
      ((α * y₃ + β) / (γ * y₃ + δ)) ((α * y₄ + β) / (γ * y₄ + δ)) =
      orderedCrossRatio y₁ y₂ y₃ y₄ := by
  rw [orderedCrossRatio_eq_neg_crossRatio, orderedCrossRatio_eq_neg_crossRatio,
    Field.crossRatio_moebius hdet hy₁ hy₂ hy₃ hy₄]

/-- **Affine invariance of the ordered cross-ratio**: any non-degenerate affine map
$y \mapsto u y + v$ with $u \neq 0$ preserves `orderedCrossRatio`. -/
theorem orderedCrossRatio_affine {u v : K} (hu : u ≠ 0) (y₁ y₂ y₃ y₄ : K) :
    orderedCrossRatio (u * y₁ + v) (u * y₂ + v) (u * y₃ + v) (u * y₄ + v) =
      orderedCrossRatio y₁ y₂ y₃ y₄ := by
  simpa using orderedCrossRatio_moebius (α := u) (β := v) (γ := 0) (δ := 1)
    (y₁ := y₁) (y₂ := y₂) (y₃ := y₃) (y₄ := y₄)
    (by simpa using hu) (by simp) (by simp) (by simp) (by simp)

/-- Closed formula for the ordered cross-ratio of an origin-symmetric quadruple $(a, b, -b, -a)$:
$\mathrm{CR}(a, b, -b, -a) = 4 a b / (a - b)^2$. -/
theorem orderedCrossRatio_symm_eq_div (a b : K) :
    orderedCrossRatio a b (-b) (-a) = 4 * a * b / (a - b) ^ 2 := by
  rw [orderedCrossRatio_def]
  congr 1 <;> ring

/-- Closed formula for the ordered cross-ratio of a unit-normalized symmetric quadruple
$(r, 1, -1, -r)$: $\mathrm{CR}(r, 1, -1, -r) = 4 r / (r - 1)^2$. -/
theorem orderedCrossRatio_symm_unit (r : K) :
    orderedCrossRatio r 1 (-1) (-r) = 4 * r / (r - 1) ^ 2 := by
  simpa using orderedCrossRatio_symm_eq_div r 1

/-- Scaling reduction of an origin-symmetric quadruple: when $b \neq 0$,
$\mathrm{CR}(a, b, -b, -a) = \mathrm{CR}(a / b, 1, -1, -(a / b))$. -/
theorem orderedCrossRatio_symm_pair {a b : K} (hb : b ≠ 0) :
    orderedCrossRatio a b (-b) (-a) = orderedCrossRatio (a / b) 1 (-1) (-(a / b)) := by
  have h := orderedCrossRatio_affine (u := b⁻¹) (v := 0) (inv_ne_zero hb) a b (-b) (-a)
  simpa [div_eq_inv_mul, hb] using h.symm

/-- Reciprocal invariance on unit-normalized symmetric quadruples: for $r \neq 0$,
$\mathrm{CR}(r^{-1}, 1, -1, -r^{-1}) = \mathrm{CR}(r, 1, -1, -r)$. -/
theorem orderedCrossRatio_inv_symm_unit {r : K} (hr : r ≠ 0) :
    orderedCrossRatio r⁻¹ 1 (-1) (-r⁻¹) = orderedCrossRatio r 1 (-1) (-r) := by
  have h := orderedCrossRatio_moebius (α := 0) (β := 1) (γ := 1) (δ := 0)
    (y₁ := r) (y₂ := 1) (y₃ := -1) (y₄ := -r)
    (by simp) (by simpa using hr) (by simp) (by simp) (by simpa using hr)
  simpa [inv_neg] using h

end OrderedCrossRatio

/-- Evaluation of the ordered cross-ratio at $r = 2 + \sqrt{5} = \phi^3$:
$\mathrm{CR}(2 + \sqrt{5}, 1, -1, -(2 + \sqrt{5})) = \phi$. -/
theorem orderedCrossRatio_two_add_sqrt_five :
    orderedCrossRatio (2 + √5 : ℝ) 1 (-1) (-(2 + √5)) = Real.goldenRatio := by
  rw [orderedCrossRatio_symm_unit, Real.goldenRatio]
  have hpos : (0 : ℝ) < 1 + √5 := by positivity
  have hden : (2 + √5 - 1 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [div_eq_div_iff hden two_ne_zero]
  have hsq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination -(3 + √5) * hsq

/-- Evaluation of the ordered cross-ratio at $r = \sqrt{5} - 2 = \phi^{-3}$:
$\mathrm{CR}(\sqrt{5} - 2, 1, -1, -(\sqrt{5} - 2)) = \phi$. -/
theorem orderedCrossRatio_sqrt_five_sub_two :
    orderedCrossRatio (√5 - 2 : ℝ) 1 (-1) (-(√5 - 2)) = Real.goldenRatio := by
  rw [← inv_two_add_sqrt_five,
    orderedCrossRatio_inv_symm_unit two_add_sqrt_five_pos.ne',
    orderedCrossRatio_two_add_sqrt_five]

/-- For any two complex numbers $z_1, z_2 \in \mathbb{C}$ and their complex conjugates, the ordered
cross-ratio of $(z_1, z_2, \overline{z}_2, \overline{z}_1)$ is the real quantity
$4\,\mathrm{Im}(z_1)\,\mathrm{Im}(z_2) / \|z_1 - z_2\|^2$. -/
theorem orderedCrossRatio_conj_pair (z₁ z₂ : ℂ) :
    orderedCrossRatio z₁ z₂ (starRingEnd ℂ z₂) (starRingEnd ℂ z₁) =
      Complex.ofReal (4 * z₁.im * z₂.im / ‖z₁ - z₂‖ ^ 2) := by
  rw [orderedCrossRatio_def]
  have hnum : (z₁ - starRingEnd ℂ z₁) * (z₂ - starRingEnd ℂ z₂) =
      -Complex.ofReal (4 * z₁.im * z₂.im) := by
    have hsub : ∀ z : ℂ, z - starRingEnd ℂ z = Complex.ofReal (2 * z.im) * Complex.I := fun z ↦ by
      apply Complex.ext <;> simp [two_mul]
    rw [hsub z₁, hsub z₂, mul_mul_mul_comm, Complex.I_mul_I, mul_neg_one, ← Complex.ofReal_mul]
    congr 2; ring
  have hden : (z₁ - z₂) * (starRingEnd ℂ z₂ - starRingEnd ℂ z₁) =
      -Complex.ofReal (‖z₁ - z₂‖ ^ 2) := by
    rw [show starRingEnd ℂ z₂ - starRingEnd ℂ z₁ = -starRingEnd ℂ (z₁ - z₂) by
      rw [map_sub, neg_sub], mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnum, hden, neg_div_neg_eq, ← Complex.ofReal_div]

/-- When $z_1, z_2 \in \mathbb{C}$ lie on the same vertical line ($\mathrm{Re}(z_1) =
\mathrm{Re}(z_2)$), the complex mirror cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2,
\overline{z}_1)$ reduces to the real symmetric cross-ratio of their imaginary parts. -/
theorem orderedCrossRatio_conj_pair_of_re_eq {z₁ z₂ : ℂ} (hre : z₁.re = z₂.re) :
    orderedCrossRatio z₁ z₂ (starRingEnd ℂ z₂) (starRingEnd ℂ z₁) =
      Complex.ofReal (orderedCrossRatio z₁.im z₂.im (-z₂.im) (-z₁.im)) := by
  rw [orderedCrossRatio_conj_pair, orderedCrossRatio_symm_eq_div]
  have hnorm : ‖z₁ - z₂‖ ^ 2 = (z₁.im - z₂.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hre, sub_self, mul_zero, zero_add]
    ring
  rw [hnorm]

/-! ### Inverse-distance action balance and golden-ratio cross-ratio -/

noncomputable section

/-- Scalar action $c / |p - q|$ between points $p, q \in \mathbb{R}$ inversely proportional to
their Euclidean distance $|p - q|$ with proportionality constant $c \in \mathbb{R}$. -/
def inverseDistAction (c p q : ℝ) : ℝ :=
  c / |p - q|

/-- Explicit defining formula for `inverseDistAction`. -/
theorem inverseDistAction_def (c p q : ℝ) :
    inverseDistAction c p q = c / |p - q| := rfl

@[simp, grind =]
theorem inverseDistAction_apply (c p q : ℝ) :
    inverseDistAction c p q = c / |p - q| := rfl

/-- Symmetry of the inverse-distance action in its two spatial arguments. -/
theorem inverseDistAction_comm (c p q : ℝ) :
    inverseDistAction c p q = inverseDistAction c q p := by
  rw [inverseDistAction_def, inverseDistAction_def, abs_sub_comm]

/-- For $A > 1$, the normalized inverse-distance balance equation
$\frac{1}{A - 1} + \frac{1}{A + 1} = \frac{1}{2}$ holds if and only if $A = 2 + \sqrt{5}$. -/
theorem action_balance_unit_iff {A : ℝ} (hA : 1 < A) :
    1 / (A - 1) + 1 / (A + 1) = (1 / 2 : ℝ) ↔ A = 2 + √5 := by
  have hm : A - 1 ≠ 0 := by linarith
  have hp : A + 1 ≠ 0 := by linarith
  have hquad : 1 / (A - 1) + 1 / (A + 1) = (1 / 2 : ℝ) ↔ A ^ 2 - 4 * A - 1 = 0 := by
    rw [div_add_div _ _ hm hp, div_eq_div_iff (mul_ne_zero hm hp) two_ne_zero]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  have hfac : A ^ 2 - 4 * A - 1 = (A - (2 + √5)) * (A - (2 - √5)) := by
    linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  have hother : A - (2 - √5) ≠ 0 := by linarith [sqrt_five_sub_two_pos]
  rw [hquad, hfac, mul_eq_zero, or_iff_left hother, sub_eq_zero]

/-- If $A > 1$ satisfies the normalized inverse-distance action balance
$\frac{1}{A - 1} + \frac{1}{A + 1} = \frac{1}{2}$, then the ordered cross-ratio of
$(A, 1, -1, -A)$ equals `Real.goldenRatio`. -/
theorem orderedCrossRatio_eq_goldenRatio_of_unit_action_balance {A : ℝ} (hA : 1 < A)
    (hbal : 1 / (A - 1) + 1 / (A + 1) = (1 / 2 : ℝ)) :
    orderedCrossRatio A 1 (-1) (-A) = Real.goldenRatio := by
  rw [(action_balance_unit_iff hA).mp hbal, orderedCrossRatio_two_add_sqrt_five]

/-- For any nonzero proportionality constant $c \neq 0$ and distinct positive coordinates
$E > 0$ and $A > 0$ ($A \neq E$), the combined inverse-distance action of $A$ and $-A$ on $E$
balances the action of the mirror point $-E$ on $E$ if and only if $A = (2 + \sqrt{5}) E$. -/
theorem inverseDistAction_balance_iff {c E A : ℝ} (hc : c ≠ 0) (hE : 0 < E) (hA : 0 < A)
    (hne : A ≠ E) :
    inverseDistAction c A E + inverseDistAction c (-A) E = inverseDistAction c (-E) E ↔
      A = (2 + √5) * E := by
  rw [inverseDistAction_def, inverseDistAction_def, inverseDistAction_def]
  have hsum_pos : 0 < A + E := by linarith
  have hnegA : |-A - E| = A + E := by
    rw [show -A - E = -(A + E) by ring, abs_neg, abs_of_pos hsum_pos]
  have hnegE : |-E - E| = 2 * E := by
    rw [show -E - E = -(2 * E) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [hnegA, hnegE]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub_ne : E - A ≠ 0 := (sub_pos.mpr hlt).ne'
      have hclear : c * (3 * E ^ 2 + A ^ 2) = 0 := by
        rw [div_add_div _ _ hsub_ne hsum_pos.ne',
          div_eq_div_iff (mul_ne_zero hsub_ne hsum_pos.ne') (by positivity)] at h
        linear_combination h
      exact False.elim (mul_ne_zero hc (by positivity) hclear)
    · have h5 : 0 < √5 := by positivity
      exfalso; nlinarith
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    have hr : 1 < A / E := (one_lt_div hE).mpr hgt
    have hE_ne : E ≠ 0 := hE.ne'
    have hscale :
        c / (A - E) + c / (A + E) = c / (2 * E) ↔
          1 / (A / E - 1) + 1 / (A / E + 1) = (1 / 2 : ℝ) := by
      have h1 : A - E = (A / E - 1) * E := by field_simp
      have h2 : A + E = (A / E + 1) * E := by field_simp
      have hrewL : c / (A - E) + c / (A + E) =
          (c / E) * (1 / (A / E - 1) + 1 / (A / E + 1)) := by rw [h1, h2]; field_simp
      have hrewR : c / (2 * E) = (c / E) * (1 / 2 : ℝ) := by field_simp
      rw [hrewL, hrewR, mul_right_inj' (div_ne_zero hc hE_ne)]
    rw [hscale, action_balance_unit_iff hr, div_eq_iff hE_ne]

/-- **Action-balance cross-ratio theorem**: for any nonzero proportionality constant $c \neq 0$ and
$0 < E < A$, if the combined inverse-distance action of $A$ and $-A$ on $E$ equals the action of
$-E$ on $E$, then the ordered cross-ratio $\mathrm{CR}(A, E, -E, -A)$ equals `Real.goldenRatio`. -/
theorem orderedCrossRatio_eq_goldenRatio_of_inverseDistAction_balance {c E A : ℝ}
    (hc : c ≠ 0) (hE : 0 < E) (hAE : E < A)
    (hbal : inverseDistAction c A E + inverseDistAction c (-A) E = inverseDistAction c (-E) E) :
    orderedCrossRatio A E (-E) (-A) = Real.goldenRatio := by
  have hA : A = (2 + √5) * E :=
    (inverseDistAction_balance_iff hc hE (hE.trans hAE) hAE.ne').mp hbal
  rw [orderedCrossRatio_symm_pair hE.ne', (div_eq_iff hE.ne').mpr hA,
    orderedCrossRatio_two_add_sqrt_five]

/-! ### Logarithmic stream function, symplectic gradient velocity, and inverse-distance speed -/

/-- The planar logarithmic stream function $\psi_C(z) = C \log \|z\|$ on $\mathbb{C}$ with
strength coefficient $C \in \mathbb{R}$ (taking value $0$ at $z = 0$ via `Real.log 0 = 0`). -/
def logStreamFunction (C : ℝ) (z : ℂ) : ℝ :=
  C * Real.log ‖z‖

/-- Explicit defining formula for `logStreamFunction`. -/
theorem logStreamFunction_def (C : ℝ) (z : ℂ) :
    logStreamFunction C z = C * Real.log ‖z‖ := rfl

@[simp, grind =]
theorem logStreamFunction_apply (C : ℝ) (z : ℂ) :
    logStreamFunction C z = C * Real.log ‖z‖ := rfl

/-- Bridge expressing `logStreamFunction` as the scalar multiple $(-2 \pi C) G(z)$ of
`TauCeti.planarNewtonianKernel`. -/
theorem logStreamFunction_eq_mul_planarNewtonianKernel (C : ℝ) (z : ℂ) :
    logStreamFunction C z = (-2 * Real.pi * C) * TauCeti.planarNewtonianKernel z := by
  rw [logStreamFunction_def, TauCeti.planarNewtonianKernel_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The symplectic gradient fluid velocity $v_C(z) = (-2 \pi C) K(z)$ induced by the logarithmic
stream function $\psi_C(z) = C \log \|z\|$, expressed via `TauCeti.PDE.planarBiotSavartKernel`. -/
def logStreamVelocity (C : ℝ) (z : ℂ) : ℂ :=
  (-2 * Real.pi * C) • planarBiotSavartKernel z

/-- Explicit defining formula for `logStreamVelocity`. -/
theorem logStreamVelocity_def (C : ℝ) (z : ℂ) :
    logStreamVelocity C z = (-2 * Real.pi * C) • planarBiotSavartKernel z := rfl

@[simp, grind =]
theorem logStreamVelocity_apply (C : ℝ) (z : ℂ) :
    logStreamVelocity C z = (-2 * Real.pi * C) • planarBiotSavartKernel z := rfl

/-- Away from the origin ($z \neq 0$), `logStreamFunction` has Fréchet derivative
$w \mapsto \langle i v_C(z), w \rangle_{\mathbb{R}}$, exhibiting `logStreamVelocity` as its
symplectic gradient. -/
theorem hasFDerivAt_logStreamFunction (C : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (logStreamFunction C) (innerSL ℝ (Complex.I * logStreamVelocity C z)) z := by
  rw [funext (logStreamFunction_eq_mul_planarNewtonianKernel C)]
  refine ((TauCeti.hasFDerivAt_planarNewtonianKernel hz).const_mul
    (-2 * Real.pi * C)).congr_fderiv ?_
  ext w
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, innerSL_apply_apply,
    ← TauCeti.fderiv_planarNewtonianKernel_apply,
    fderiv_planarNewtonianKernel_eq_inner_I_mul_planarBiotSavartKernel, innerSL_apply_apply,
    logStreamVelocity_def, mul_smul_comm, real_inner_smul_left]

/-- **Symplectic gradient relation for the logarithmic stream function**: for all
$C \in \mathbb{R}$ and $z, w \in \mathbb{C}$,
$D \psi_C(z)(w) = \langle i v_C(z), w \rangle_{\mathbb{R}}$ (with both sides equal to $0$ at the
pole $z = 0$). -/
theorem fderiv_logStreamFunction_eq_inner_I_mul_logStreamVelocity (C : ℝ) (z w : ℂ) :
    fderiv ℝ (logStreamFunction C) z w = ⟪Complex.I * logStreamVelocity C z, w⟫_ℝ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne C 0 with rfl | hC
    · have hzero : logStreamFunction 0 = fun _ : ℂ ↦ (0 : ℝ) := by ext u; simp
      simp [hzero]
    · have hnd : ¬ DifferentiableAt ℝ (logStreamFunction C) 0 := fun hd ↦ by
        have hrec : TauCeti.planarNewtonianKernel =
            fun u : ℂ ↦ (-2 * Real.pi * C)⁻¹ * logStreamFunction C u := by
          ext u
          rw [logStreamFunction_eq_mul_planarNewtonianKernel]
          have hne : -2 * Real.pi * C ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hC
          field_simp
        exact TauCeti.not_differentiableAt_planarNewtonianKernel_zero
          (by rw [hrec]; exact hd.const_mul (-2 * Real.pi * C)⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hnd]
      simp
  · rw [(hasFDerivAt_logStreamFunction C hz).fderiv, innerSL_apply_apply]

/-- **Inverse-distance speed law**: away from the origin ($z \neq 0$), the Euclidean speed of the
symplectic gradient velocity `logStreamVelocity` equals $|C| / \|z\|$. -/
theorem norm_logStreamVelocity (C : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖logStreamVelocity C z‖ = |C| / ‖z‖ := by
  rw [logStreamVelocity_def, norm_smul, norm_planarBiotSavartKernel, Real.norm_eq_abs]
  have habs : |-2 * Real.pi * C| = 2 * Real.pi * |C| := by
    rw [show -2 * Real.pi * C = -(2 * Real.pi * C) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [habs]; field_simp

/-- Away from the origin ($z \neq 0$), the speed $\|v_C(z)\|$ induced by the logarithmic stream
function coincides with `inverseDistAction |C| ‖z‖ 0`. -/
theorem norm_logStreamVelocity_eq_inverseDistAction (C : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖logStreamVelocity C z‖ = inverseDistAction |C| ‖z‖ 0 := by
  rw [norm_logStreamVelocity C hz, inverseDistAction_def, sub_zero, abs_norm]

/-- For distinct real coordinates $p \neq q$, the speed induced at $p$ by a logarithmic stream
singularity at $q$ equals `inverseDistAction |C| p q`. -/
theorem norm_logStreamVelocity_ofReal_sub_eq_inverseDistAction (C : ℝ) {p q : ℝ} (hpq : p ≠ q) :
    ‖logStreamVelocity C ((p : ℂ) - (q : ℂ))‖ = inverseDistAction |C| p q := by
  have hne : (p : ℂ) - (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
    exact sub_ne_zero.mpr hpq
  rw [norm_logStreamVelocity C hne, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    inverseDistAction_def]

end

end Papers.arxiv_2104_02225
