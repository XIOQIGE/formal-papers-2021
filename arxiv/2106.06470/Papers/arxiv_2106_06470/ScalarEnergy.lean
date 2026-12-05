module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar Energy Densities and Pointwise Minimization (`arXiv:2106.06470v2`)

This module defines the elementary one-dimensional scalar energy densities $\psi$, $f$, and the
extended-real cohesive surface density, together with the explicit soft-thresholding minimizer
$g^\ast$ of the pointwise and integral elastic-plus-damage energy minimization problem.

## Main declarations

- `Papers.«arxiv-2106.06470».psi`: the quadratic-to-linear volume energy density $\psi(t) = t^2$
  for $t < c_0 / 2$ and $\psi(t) = c_0 t - c_0^2 / 4$ for $t \ge c_0 / 2$, with continuity,
  monotonicity on $[0, \infty)$, convexity, upper bounds, and integrability lemmas.
- `Papers.«arxiv-2106.06470».gOpt`: the optimal eigendeformation density
  $g^\ast(s) = s - \mathrm{sign}(s) c_0 / 2$ for $|s| > c_0 / 2$ and $0$ otherwise, with
  measurability, continuity, $L^1$/$L^2$ bounds, and exact pointwise and integral optimality
  theorems (`sq_sub_gOpt_add_abs_gOpt`, `psi_le_sq_sub_add_abs`, `sq_sub_add_abs_eq_psi_iff`,
  `setIntegral_psi_eq_setIntegral_gOpt`, `setIntegral_psi_le_of_integrableOn`,
  `ae_eq_gOpt_of_setIntegral_eq`).
- `Papers.«arxiv-2106.06470».cohesiveF`: the cohesive surface density $f(t) = c_0 t$ for $t < 1$
  and $c_0$ for $t \ge 1$, with subadditivity, monotonicity, continuity, and asymptotic limits at
  $0^+$ and $\infty$.
- `Papers.«arxiv-2106.06470».cohesiveFExt`: the `ℝ≥0∞`-valued extension of `cohesiveF` matching
  `cohesiveF` under `ENNReal.ofReal` and taking value `ENNReal.ofReal c₀` at `⊤`.

## Source correspondence

- Volume density `psi` and cohesive surface density `cohesiveF` (`arXiv:2106.06470v2`): Section
  `sec:settingoned`, eq. `GF1d` (lines 364–374, 403–406).
- Pointwise and integral optimization problem and explicit minimizer `gOpt`
  (`arXiv:2106.06470v2`): Section `sec:settingoned`, eqs. `optimization_problem` and `gammaaopt`
  (lines 432–441).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### Volume energy density `psi` -/

/-- The quadratic-to-linear volume energy density with transition at `c₀ / 2`:
`psi c₀ t = t ^ 2` for `t < c₀ / 2` and `psi c₀ t = c₀ * t - c₀ ^ 2 / 4` for `t ≥ c₀ / 2`. -/
noncomputable def psi (c₀ t : ℝ) : ℝ :=
  if t < c₀ / 2 then t ^ 2 else c₀ * t - c₀ ^ 2 / 4

theorem psi_def (c₀ t : ℝ) :
    psi c₀ t = if t < c₀ / 2 then t ^ 2 else c₀ * t - c₀ ^ 2 / 4 :=
  rfl

theorem psi_of_lt {c₀ t : ℝ} (h : t < c₀ / 2) : psi c₀ t = t ^ 2 := by
  rw [psi_def, ite_eq_left h]

theorem psi_of_ge {c₀ t : ℝ} (h : c₀ / 2 ≤ t) : psi c₀ t = c₀ * t - c₀ ^ 2 / 4 := by
  rw [psi_def, ite_eq_right (not_lt.mpr h)]

@[simp]
theorem psi_zero {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : psi c₀ 0 = 0 := by
  by_cases h : (0 : ℝ) < c₀ / 2
  · rw [psi_of_lt h, sq, zero_mul]
  · have hc₀0 : c₀ = 0 := by linarith
    subst hc₀0
    rw [psi_of_ge (by norm_num)]
    norm_num

/-- Nonnegativity of `psi c₀ t` whenever `0 ≤ c₀`. -/
theorem psi_nonneg {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (t : ℝ) : 0 ≤ psi c₀ t := by
  rw [psi_def]
  split_ifs with h
  · exact sq_nonneg t
  · push Not at h
    nlinarith

private theorem psi_eq_if_le (c₀ t : ℝ) :
    psi c₀ t = if t ≤ c₀ / 2 then t ^ 2 else c₀ * t - c₀ ^ 2 / 4 := by
  rw [psi_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.le)
  · have heq : t = c₀ / 2 := le_antisymm h2 (not_lt.mp h1)
    rw [heq]
    ring
  · rfl

/-- Continuity of `psi c₀` on `ℝ` for every `c₀ : ℝ`. -/
theorem continuous_psi (c₀ : ℝ) : Continuous (psi c₀) := by
  have hfun : psi c₀ = fun t ↦ if t ≤ c₀ / 2 then t ^ 2 else c₀ * t - c₀ ^ 2 / 4 :=
    funext (psi_eq_if_le c₀)
  rw [hfun]
  refine Continuous.if_le (continuous_pow 2)
    ((continuous_const.mul continuous_id).sub continuous_const) continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  ring

/-- Measurability of `psi c₀` on `ℝ` for every `c₀ : ℝ`. -/
theorem measurable_psi (c₀ : ℝ) : Measurable (psi c₀) :=
  (continuous_psi c₀).measurable

/-- Monotonicity of `psi c₀` on `[0, ∞)` whenever `0 ≤ c₀`. -/
theorem monotoneOn_psi {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : MonotoneOn (psi c₀) (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  rw [psi_def, psi_def]
  split_ifs with hx' hy' hy'
  · nlinarith
  · nlinarith [sq_nonneg (x - c₀ / 2)]
  · linarith
  · nlinarith

/-- Pointwise quadratic upper bound `psi c₀ t ≤ t ^ 2` for all `c₀ t : ℝ`. -/
theorem psi_le_sq (c₀ t : ℝ) : psi c₀ t ≤ t ^ 2 := by
  rw [psi_def]
  split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (t - c₀ / 2)]

/-- Pointwise linear lower bound `c₀ * t - c₀ ^ 2 / 4 ≤ psi c₀ t` for all `c₀ t : ℝ`. -/
theorem psi_ge_linear (c₀ t : ℝ) : c₀ * t - c₀ ^ 2 / 4 ≤ psi c₀ t := by
  rw [psi_def]
  split_ifs
  · nlinarith [sq_nonneg (t - c₀ / 2)]
  · exact le_rfl

/-- Pointwise linear upper bound `psi c₀ t ≤ c₀ * t` for all `0 ≤ t`. -/
theorem psi_le_mul {c₀ t : ℝ} (ht : 0 ≤ t) : psi c₀ t ≤ c₀ * t := by
  rw [psi_def]
  split_ifs with h
  · nlinarith
  · nlinarith [sq_nonneg c₀]

private theorem convexOn_psi_aux {c₀ x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c₀ / 2) (hy : c₀ / 2 ≤ y) (hxy : a * x + b * y < c₀ / 2) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * (c₀ * y - c₀ ^ 2 / 4) := by
  have hx0 : 0 ≤ c₀ / 2 - x := by linarith
  have hy0 : 0 ≤ y - c₀ / 2 := by linarith
  have hdiff : 0 ≤ a * (c₀ / 2 - x) - b * (y - c₀ / 2) := by
    have hlin :
        a * (c₀ / 2 - x) - b * (y - c₀ / 2) = (a + b) * (c₀ / 2) - (a * x + b * y) := by
      ring
    rw [hlin, hab, one_mul]
    linarith
  have hident :
      a * x ^ 2 + b * (c₀ * y - c₀ ^ 2 / 4) - (a * x + b * y) ^ 2 =
        a * b * (c₀ / 2 - x) ^ 2 +
          b * (y - c₀ / 2) * (2 * a * (c₀ / 2 - x) - b * (y - c₀ / 2)) := by
    have hb1 : b = 1 - a := by linarith
    rw [hb1]
    ring
  have hterm1 : 0 ≤ a * b * (c₀ / 2 - x) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h2a : b * (y - c₀ / 2) ≤ 2 * a * (c₀ / 2 - x) := by
    nlinarith [mul_nonneg ha hx0]
  have hterm2 : 0 ≤ b * (y - c₀ / 2) * (2 * a * (c₀ / 2 - x) - b * (y - c₀ / 2)) :=
    mul_nonneg (mul_nonneg hb hy0) (sub_nonneg.mpr h2a)
  linarith

/-- Convexity of `psi c₀` on `ℝ` for every `c₀ : ℝ`. -/
theorem convexOn_psi (c₀ : ℝ) : ConvexOn ℝ univ (psi c₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy : a * x + b * y < c₀ / 2
  · rw [psi_of_lt hxy]
    by_cases hx : x < c₀ / 2 <;> by_cases hy : y < c₀ / 2
    · rw [psi_of_lt hx, psi_of_lt hy]
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]
        ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    · push Not at hy
      rw [psi_of_lt hx, psi_of_ge hy]
      exact convexOn_psi_aux ha hb hab hx hy hxy
    · push Not at hx
      rw [psi_of_ge hx, psi_of_lt hy]
      have hswap := convexOn_psi_aux hb ha (by linarith) hy hx (by linarith)
      linarith
    · push Not at hx hy
      exfalso
      have hlin : c₀ / 2 = a * (c₀ / 2) + b * (c₀ / 2) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]
        ring
      nlinarith
  · push Not at hxy
    rw [psi_of_ge hxy]
    have hx := psi_ge_linear c₀ x
    have hy := psi_ge_linear c₀ y
    have hlin :
        c₀ * (a * x + b * y) - c₀ ^ 2 / 4 =
          a * (c₀ * x - c₀ ^ 2 / 4) + b * (c₀ * y - c₀ ^ 2 / 4) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    rw [hlin]
    nlinarith

/-- Convexity of `s ↦ psi c₀ |s|` on `ℝ` whenever `0 ≤ c₀`. -/
theorem convexOn_psi_abs {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ConvexOn ℝ univ (fun s ↦ psi c₀ |s|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  calc psi c₀ |a * x + b * y|
      ≤ psi c₀ (a * |x| + b * |y|) :=
        monotoneOn_psi hc₀ (abs_nonneg _)
          (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) habs
    _ ≤ a * psi c₀ |x| + b * psi c₀ |y| := by
        simpa [smul_eq_mul] using (convexOn_psi c₀).2 (mem_univ |x|) (mem_univ |y|) ha hb hab

/-- Integrability of `x ↦ psi c₀ |u' x|` on `A` for any `IntegrableOn u' A μ` and `0 ≤ c₀`. -/
theorem integrableOn_psi_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hu' : IntegrableOn u' A μ) :
    IntegrableOn (fun x ↦ psi c₀ |u' x|) A μ := by
  refine Integrable.mono' (hu'.norm.const_mul c₀) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_psi c₀).comp continuous_abs).comp_aestronglyMeasurable
      hu'.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (psi_nonneg hc₀ _)]
    exact psi_le_mul (abs_nonneg _)

/-! ### Optimal eigendeformation density `gOpt` and pointwise minimization -/

/-- The explicit soft-thresholding minimizer of `g ↦ (s - g) ^ 2 + c₀ * |g|`:
`gOpt c₀ s = s - Real.sign s * (c₀ / 2)` if `c₀ / 2 < |s|` and `0` otherwise. -/
noncomputable def gOpt (c₀ s : ℝ) : ℝ :=
  if c₀ / 2 < |s| then s - Real.sign s * (c₀ / 2) else 0

theorem gOpt_def (c₀ s : ℝ) :
    gOpt c₀ s = if c₀ / 2 < |s| then s - Real.sign s * (c₀ / 2) else 0 :=
  rfl

theorem gOpt_of_le {c₀ s : ℝ} (h : |s| ≤ c₀ / 2) : gOpt c₀ s = 0 := by
  rw [gOpt_def, ite_eq_right (not_lt.mpr h)]

theorem gOpt_of_gt {c₀ s : ℝ} (h : c₀ / 2 < |s|) :
    gOpt c₀ s = s - Real.sign s * (c₀ / 2) := by
  rw [gOpt_def, ite_eq_left h]

/-- Closed-form soft-thresholding identity for `gOpt c₀` when `0 ≤ c₀`. -/
theorem gOpt_eq_max_add_min {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    gOpt c₀ s = max (s - c₀ / 2) 0 + min (s + c₀ / 2) 0 := by
  rcases lt_or_ge (c₀ / 2) s with hs1 | hs1
  · have hs0 : 0 < s := by linarith
    rw [gOpt_of_gt (by rwa [abs_of_pos hs0]), Real.sign_of_pos hs0, one_mul,
      max_eq_left (by linarith), min_eq_right (by linarith), add_zero]
  · rcases lt_or_ge s (-(c₀ / 2)) with hs2 | hs2
    · have hs0 : s < 0 := by linarith
      rw [gOpt_of_gt (by rw [abs_of_neg hs0]; linarith), Real.sign_of_neg hs0,
        max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · have habs : |s| ≤ c₀ / 2 := abs_le.mpr ⟨hs2, hs1⟩
      rw [gOpt_of_le habs, max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

/-- Exact magnitude formula `|gOpt c₀ s| = max (|s| - c₀ / 2) 0` for `0 ≤ c₀`. -/
theorem abs_gOpt_eq {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    |gOpt c₀ s| = max (|s| - c₀ / 2) 0 := by
  by_cases h : c₀ / 2 < |s|
  · rw [gOpt_of_gt h, max_eq_left (by linarith)]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Real.sign_of_neg hs, abs_of_neg hs]
      have hneg : s - -1 * (c₀ / 2) < 0 := by
        rw [abs_of_neg hs] at h
        linarith
      rw [abs_of_neg hneg]
      ring
    · simp only [abs_zero] at h
      linarith
    · rw [Real.sign_of_pos hs, abs_of_pos hs, one_mul]
      rw [abs_of_pos hs] at h
      exact abs_of_pos (by linarith)
  · push Not at h
    rw [gOpt_of_le h, abs_zero, max_eq_right (by linarith)]

/-- Shrinkage bound `|gOpt c₀ s| ≤ |s|` whenever `0 ≤ c₀`. -/
theorem abs_gOpt_le_abs {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) : |gOpt c₀ s| ≤ |s| := by
  rw [abs_gOpt_eq hc₀]
  exact max_le (by linarith) (abs_nonneg s)

/-- Elastic strain bound `|s - gOpt c₀ s| ≤ c₀ / 2` whenever `0 ≤ c₀`. -/
theorem abs_sub_gOpt_le {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) : |s - gOpt c₀ s| ≤ c₀ / 2 := by
  by_cases h : c₀ / 2 < |s|
  · rw [gOpt_of_gt h, sub_sub_cancel]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Real.sign_of_neg hs, neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
    · simp only [abs_zero] at h
      linarith
    · rw [Real.sign_of_pos hs, one_mul, abs_of_nonneg (by linarith)]
  · push Not at h
    rw [gOpt_of_le h, sub_zero]
    exact h

private theorem measurable_realSign : Measurable Real.sign := by
  have hfun : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

/-- Measurability of `gOpt c₀` on `ℝ` for every `c₀ : ℝ`. -/
theorem measurable_gOpt (c₀ : ℝ) : Measurable (gOpt c₀) := by
  have hfun : gOpt c₀ = fun s ↦ if c₀ / 2 < |s| then s - Real.sign s * (c₀ / 2) else 0 :=
    funext (gOpt_def c₀)
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    (measurable_id.sub (measurable_realSign.mul measurable_const)) measurable_const

/-- Continuity of `gOpt c₀` on `ℝ` whenever `0 ≤ c₀`. -/
theorem continuous_gOpt {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : Continuous (gOpt c₀) := by
  have hfun : gOpt c₀ = fun s ↦ max (s - c₀ / 2) 0 + min (s + c₀ / 2) 0 :=
    funext (gOpt_eq_max_add_min hc₀)
  rw [hfun]
  exact ((continuous_id.sub continuous_const).max continuous_const).add
    ((continuous_id.add continuous_const).min continuous_const)

/-- If `u'` is integrable on `A`, then `x ↦ gOpt c₀ (u' x)` is integrable on `A` for `0 ≤ c₀`. -/
theorem integrableOn_gOpt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hu' : IntegrableOn u' A μ) :
    IntegrableOn (fun x ↦ gOpt c₀ (u' x)) A μ := by
  refine Integrable.mono' hu'.norm ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (continuous_gOpt hc₀).comp_aestronglyMeasurable hu'.aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using abs_gOpt_le_abs hc₀ (u' x)

/-- On any finite-measure set `A`, the elastic strain `x ↦ u' x - gOpt c₀ (u' x)` is bounded by
`c₀ / 2` and hence lies in `L²(A)` whenever `0 ≤ c₀` and `u'` is a.e. strongly measurable. -/
theorem memLp_two_sub_gOpt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hA : μ A < ⊤)
    (hu' : AEStronglyMeasurable u' (μ.restrict A)) :
    MemLp (fun x ↦ u' x - gOpt c₀ (u' x)) 2 (μ.restrict A) := by
  have : Fact (μ A < ⊤) := ⟨hA⟩
  refine MemLp.of_bound ?_ (c₀ / 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact hu'.sub ((continuous_gOpt hc₀).comp_aestronglyMeasurable hu')
  · simpa [Real.norm_eq_abs] using abs_sub_gOpt_le hc₀ (u' x)

/-- On any finite-measure set `A`, `x ↦ (u' x - gOpt c₀ (u' x)) ^ 2` is integrable on `A`
whenever `0 ≤ c₀` and `u'` is a.e. strongly measurable. -/
theorem integrableOn_sq_sub_gOpt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hA : μ A < ⊤)
    (hu' : AEStronglyMeasurable u' (μ.restrict A)) :
    IntegrableOn (fun x ↦ (u' x - gOpt c₀ (u' x)) ^ 2) A μ :=
  (memLp_two_sub_gOpt hc₀ hA hu').integrable_sq

/-- Exact pointwise energy attainment at `gOpt c₀ s`:
`(s - gOpt c₀ s) ^ 2 + c₀ * |gOpt c₀ s| = psi c₀ |s|` whenever `0 ≤ c₀`. -/
theorem sq_sub_gOpt_add_abs_gOpt {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    (s - gOpt c₀ s) ^ 2 + c₀ * |gOpt c₀ s| = psi c₀ |s| := by
  by_cases h : c₀ / 2 < |s|
  · rw [psi_of_ge h.le, abs_gOpt_eq hc₀, max_eq_left (by linarith)]
    have hsub : (s - gOpt c₀ s) ^ 2 = (c₀ / 2) ^ 2 := by
      rw [gOpt_of_gt h, sub_sub_cancel]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [Real.sign_of_neg hs]; ring
      · simp only [abs_zero] at h; linarith
      · rw [Real.sign_of_pos hs]; ring
    rw [hsub]
    ring
  · push Not at h
    rw [gOpt_of_le h, sub_zero, abs_zero, mul_zero, add_zero]
    rcases lt_or_eq_of_le h with hlt | heq
    · rw [psi_of_lt hlt, sq_abs]
    · rw [psi_of_ge heq.ge, heq]
      have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith

/-- Pointwise lower bound `psi c₀ |s| ≤ (s - g) ^ 2 + c₀ * |g|` for all `0 ≤ c₀` and `s g : ℝ`. -/
theorem psi_le_sq_sub_add_abs {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s g : ℝ) :
    psi c₀ |s| ≤ (s - g) ^ 2 + c₀ * |g| := by
  by_cases h : |s| < c₀ / 2
  · rw [psi_of_lt h, sq_abs]
    have hsg : s * g ≤ |s| * |g| := by
      rw [← abs_mul]
      exact le_abs_self (s * g)
    nlinarith [sq_nonneg g, abs_nonneg g]
  · push Not at h
    rw [psi_of_ge h]
    have htri : |s| - |g| ≤ |s - g| := abs_sub_abs_le_abs_sub s g
    have hsq : |s - g| ^ 2 = (s - g) ^ 2 := sq_abs (s - g)
    nlinarith [sq_nonneg (|s - g| - c₀ / 2)]

/-- Uniqueness of the pointwise minimizer: for `0 ≤ c₀` and `s g : ℝ`,
`(s - g) ^ 2 + c₀ * |g| = psi c₀ |s|` if and only if `g = gOpt c₀ s`. -/
theorem sq_sub_add_abs_eq_psi_iff {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s g : ℝ) :
    (s - g) ^ 2 + c₀ * |g| = psi c₀ |s| ↔ g = gOpt c₀ s := by
  constructor
  · intro heq
    by_cases h : c₀ / 2 < |s|
    · rw [psi_of_ge h.le] at heq
      have htri : |s| - |g| ≤ |s - g| := abs_sub_abs_le_abs_sub s g
      have hsq : |s - g| ^ 2 = (s - g) ^ 2 := sq_abs (s - g)
      have hdecomp :
          (|s - g| - c₀ / 2) ^ 2 + c₀ * (|s - g| - (|s| - |g|)) = 0 := by
        nlinarith
      have h1 : |s - g| = c₀ / 2 := by
        have hterm2 : 0 ≤ c₀ * (|s - g| - (|s| - |g|)) := mul_nonneg hc₀ (by linarith)
        have hsq0 : (|s - g| - c₀ / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (|s - g| - c₀ / 2)]
        linarith [sq_eq_zero_iff.mp hsq0]
      have h2 : c₀ * (|s - g| - (|s| - |g|)) = 0 := by
        rw [h1] at hdecomp
        nlinarith
      rw [gOpt_of_gt h]
      rcases eq_or_lt_of_le hc₀ with rfl | hc₀pos
      · have hsg0 : s - g = 0 := by
          simpa using h1
        have : g = s := by linarith
        simp [this]
      · have htri_eq : |s - g| + |g| = |s| := by
          have : |s - g| - (|s| - |g|) = 0 := (mul_eq_zero.mp h2).resolve_left hc₀pos.ne'
          linarith
        rcases lt_trichotomy s 0 with hs | rfl | hs
        · rw [Real.sign_of_neg hs]
          rw [abs_of_neg hs] at h htri_eq
          rcases abs_eq (by linarith : 0 ≤ c₀ / 2) |>.mp h1 with hcase | hcase
          · have hgneg : g < 0 := by linarith
            rw [h1, abs_of_neg hgneg] at htri_eq
            linarith
          · linarith
        · simp only [abs_zero] at h
          linarith
        · rw [Real.sign_of_pos hs]
          rw [abs_of_pos hs] at h htri_eq
          rcases abs_eq (by linarith : 0 ≤ c₀ / 2) |>.mp h1 with hcase | hcase
          · linarith
          · have hgpos : 0 < g := by linarith
            rw [h1, abs_of_pos hgpos] at htri_eq
            linarith
    · push Not at h
      rw [gOpt_of_le h]
      have hpsi : psi c₀ |s| = s ^ 2 := by
        rcases lt_or_eq_of_le h with hlt | heq'
        · rw [psi_of_lt hlt, sq_abs]
        · rw [psi_of_ge heq'.ge, heq']
          have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
          nlinarith
      rw [hpsi] at heq
      have hsg : s * g ≤ |s| * |g| := by
        rw [← abs_mul]
        exact le_abs_self (s * g)
      have hg2 : g ^ 2 = 0 := by
        nlinarith [sq_nonneg g, abs_nonneg g]
      exact sq_eq_zero_iff.mp hg2
  · rintro rfl
    exact sq_sub_gOpt_add_abs_gOpt hc₀ s

/-- Integral energy attainment at `gOpt c₀ ∘ u'` on any finite-measure set `A`. -/
theorem setIntegral_psi_eq_setIntegral_gOpt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hA : μ A < ⊤)
    (hu' : IntegrableOn u' A μ) :
    ∫ x in A, psi c₀ |u' x| ∂μ =
      (∫ x in A, (u' x - gOpt c₀ (u' x)) ^ 2 ∂μ) + c₀ * ∫ x in A, |gOpt c₀ (u' x)| ∂μ := by
  have hpoint :
      (fun x ↦ psi c₀ |u' x|) =
        fun x ↦ (u' x - gOpt c₀ (u' x)) ^ 2 + c₀ * |gOpt c₀ (u' x)| := by
    funext x
    exact (sq_sub_gOpt_add_abs_gOpt hc₀ (u' x)).symm
  have hsq : IntegrableOn (fun x ↦ (u' x - gOpt c₀ (u' x)) ^ 2) A μ :=
    integrableOn_sq_sub_gOpt hc₀ hA hu'.aestronglyMeasurable
  have hg : IntegrableOn (fun x ↦ c₀ * |gOpt c₀ (u' x)|) A μ := by
    have hnorm : Integrable (fun x ↦ |gOpt c₀ (u' x)|) (μ.restrict A) := by
      simpa only [Real.norm_eq_abs] using (integrableOn_gOpt hc₀ hu').norm
    exact hnorm.const_mul c₀
  rw [hpoint, integral_add hsq hg, integral_const_mul]

/-- Integral lower bound for the elastic-plus-damage energy on any set `A`. -/
theorem setIntegral_psi_le_of_integrableOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' g : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hu' : IntegrableOn u' A μ) (hg : IntegrableOn g A μ)
    (hsq : IntegrableOn (fun x ↦ (u' x - g x) ^ 2) A μ) :
    ∫ x in A, psi c₀ |u' x| ∂μ ≤
      (∫ x in A, (u' x - g x) ^ 2 ∂μ) + c₀ * ∫ x in A, |g x| ∂μ := by
  have hpsi : IntegrableOn (fun x ↦ psi c₀ |u' x|) A μ := integrableOn_psi_abs hc₀ hu'
  have hgabs : IntegrableOn (fun x ↦ c₀ * |g x|) A μ := by
    have hnorm : Integrable (fun x ↦ |g x|) (μ.restrict A) := by
      simpa only [Real.norm_eq_abs] using hg.norm
    exact hnorm.const_mul c₀
  rw [← integral_const_mul, ← integral_add hsq hgabs]
  exact setIntegral_mono hpsi (hsq.add hgabs) fun x ↦ psi_le_sq_sub_add_abs hc₀ (u' x) (g x)

/-- Almost-everywhere uniqueness of the integral minimizer `gOpt c₀ ∘ u'`. -/
theorem ae_eq_gOpt_of_setIntegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u' g : α → ℝ} {A : Set α} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hu' : IntegrableOn u' A μ) (hg : IntegrableOn g A μ)
    (hsq : IntegrableOn (fun x ↦ (u' x - g x) ^ 2) A μ)
    (heq : ∫ x in A, psi c₀ |u' x| ∂μ =
      (∫ x in A, (u' x - g x) ^ 2 ∂μ) + c₀ * ∫ x in A, |g x| ∂μ) :
    g =ᵐ[μ.restrict A] fun x ↦ gOpt c₀ (u' x) := by
  have hpsi : IntegrableOn (fun x ↦ psi c₀ |u' x|) A μ := integrableOn_psi_abs hc₀ hu'
  have hgabs : IntegrableOn (fun x ↦ c₀ * |g x|) A μ := by
    have hnorm : Integrable (fun x ↦ |g x|) (μ.restrict A) := by
      simpa only [Real.norm_eq_abs] using hg.norm
    exact hnorm.const_mul c₀
  have hsum : IntegrableOn (fun x ↦ (u' x - g x) ^ 2 + c₀ * |g x|) A μ := hsq.add hgabs
  have hdiff_int :
      IntegrableOn (fun x ↦ ((u' x - g x) ^ 2 + c₀ * |g x|) - psi c₀ |u' x|) A μ :=
    hsum.sub hpsi
  have hdiff_nonneg :
      0 ≤ᵐ[μ.restrict A] fun x ↦ ((u' x - g x) ^ 2 + c₀ * |g x|) - psi c₀ |u' x| :=
    Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (psi_le_sq_sub_add_abs hc₀ (u' x) (g x))
  have hdiff_zero :
      ∫ x in A, (((u' x - g x) ^ 2 + c₀ * |g x|) - psi c₀ |u' x|) ∂μ = 0 := by
    rw [integral_sub hsum hpsi, integral_add hsq hgabs, integral_const_mul, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero
  filter_upwards [hae] with x hx
  exact (sq_sub_add_abs_eq_psi_iff hc₀ (u' x) (g x)).mp (sub_eq_zero.mp hx)

/-! ### Cohesive surface energy density `cohesiveF` -/

/-- The piecewise-linear cohesive surface energy density:
`cohesiveF c₀ t = c₀ * t` for `t < 1` and `cohesiveF c₀ t = c₀` for `t ≥ 1`. -/
noncomputable def cohesiveF (c₀ t : ℝ) : ℝ :=
  if t < 1 then c₀ * t else c₀

theorem cohesiveF_def (c₀ t : ℝ) :
    cohesiveF c₀ t = if t < 1 then c₀ * t else c₀ :=
  rfl

theorem cohesiveF_of_lt {c₀ t : ℝ} (h : t < 1) : cohesiveF c₀ t = c₀ * t := by
  rw [cohesiveF_def, ite_eq_left h]

theorem cohesiveF_of_ge {c₀ t : ℝ} (h : 1 ≤ t) : cohesiveF c₀ t = c₀ := by
  rw [cohesiveF_def, ite_eq_right (not_lt.mpr h)]

@[simp]
theorem cohesiveF_zero (c₀ : ℝ) : cohesiveF c₀ 0 = 0 := by
  rw [cohesiveF_of_lt (by norm_num), mul_zero]

/-- Representation `cohesiveF c₀ t = c₀ * min t 1` for all `c₀ t : ℝ`. -/
theorem cohesiveF_eq_min (c₀ t : ℝ) : cohesiveF c₀ t = c₀ * min t 1 := by
  rw [cohesiveF_def]
  split_ifs with h
  · rw [min_eq_left h.le]
  · push Not at h
    rw [min_eq_right h, mul_one]

/-- Nonnegativity of `cohesiveF c₀ t` for `0 ≤ c₀` and `0 ≤ t`. -/
theorem cohesiveF_nonneg {c₀ t : ℝ} (hc₀ : 0 ≤ c₀) (ht : 0 ≤ t) : 0 ≤ cohesiveF c₀ t := by
  rw [cohesiveF_eq_min]
  exact mul_nonneg hc₀ (le_min ht zero_le_one)

/-- Constant upper bound `cohesiveF c₀ t ≤ c₀` whenever `0 ≤ c₀`. -/
theorem cohesiveF_le_const {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (t : ℝ) : cohesiveF c₀ t ≤ c₀ := by
  rw [cohesiveF_eq_min]
  simpa using mul_le_mul_of_nonneg_left (min_le_right t 1) hc₀

/-- Linear upper bound `cohesiveF c₀ t ≤ c₀ * t` whenever `0 ≤ c₀`. -/
theorem cohesiveF_le_mul {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (t : ℝ) : cohesiveF c₀ t ≤ c₀ * t := by
  rw [cohesiveF_eq_min]
  exact mul_le_mul_of_nonneg_left (min_le_left t 1) hc₀

/-- Continuity of `cohesiveF c₀` on `ℝ` for every `c₀ : ℝ`. -/
theorem continuous_cohesiveF (c₀ : ℝ) : Continuous (cohesiveF c₀) := by
  have hfun : cohesiveF c₀ = fun t ↦ c₀ * min t 1 := funext (cohesiveF_eq_min c₀)
  rw [hfun]
  exact continuous_const.mul (continuous_id.min continuous_const)

/-- Continuity of `cohesiveF c₀` on `[0, ∞)` for every `c₀ : ℝ`. -/
theorem continuousOn_cohesiveF (c₀ : ℝ) : ContinuousOn (cohesiveF c₀) (Ici 0) :=
  (continuous_cohesiveF c₀).continuousOn

/-- Monotonicity of `cohesiveF c₀` on `ℝ` whenever `0 ≤ c₀`. -/
theorem monotone_cohesiveF {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : Monotone (cohesiveF c₀) := by
  intro x y hxy
  rw [cohesiveF_eq_min, cohesiveF_eq_min]
  exact mul_le_mul_of_nonneg_left (min_le_min_right 1 hxy) hc₀

/-- Monotonicity of `cohesiveF c₀` on `[0, ∞)` whenever `0 ≤ c₀`. -/
theorem monotoneOn_cohesiveF {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : MonotoneOn (cohesiveF c₀) (Ici 0) :=
  (monotone_cohesiveF hc₀).monotoneOn _

/-- Subadditivity of `cohesiveF c₀` on `[0, ∞)` whenever `0 ≤ c₀`. -/
theorem cohesiveF_add_le {c₀ s t : ℝ} (hc₀ : 0 ≤ c₀) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cohesiveF c₀ (s + t) ≤ cohesiveF c₀ s + cohesiveF c₀ t := by
  rw [cohesiveF_eq_min, cohesiveF_eq_min, cohesiveF_eq_min, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc₀
  rcases le_total s 1 with hs1 | hs1
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_left hs1, min_eq_left ht1]
      exact min_le_left (s + t) 1
    · rw [min_eq_right ht1]
      have : 0 ≤ min s 1 := le_min hs zero_le_one
      linarith [min_le_right (s + t) 1]
  · rw [min_eq_right hs1]
    have : 0 ≤ min t 1 := le_min ht zero_le_one
    linarith [min_le_right (s + t) 1]

/-- Finite-sum subadditivity of `cohesiveF c₀` for nonnegative summands whenever `0 ≤ c₀`. -/
theorem cohesiveF_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hf : ∀ i ∈ s, 0 ≤ f i) :
    cohesiveF c₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cohesiveF c₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc cohesiveF c₀ (f a + ∑ i ∈ s, f i)
        ≤ cohesiveF c₀ (f a) + cohesiveF c₀ (∑ i ∈ s, f i) :=
          cohesiveF_add_le hc₀ ha0 (Finset.sum_nonneg hs0)
      _ ≤ cohesiveF c₀ (f a) + ∑ i ∈ s, cohesiveF c₀ (f i) :=
          add_le_add_right (ih hs0) _

/-- Right-hand slope limit `lim_{t → 0⁺} cohesiveF c₀ t / t = c₀`. -/
theorem tendsto_cohesiveF_div_zero (c₀ : ℝ) :
    Tendsto (fun t ↦ cohesiveF c₀ t / t) (𝓝[>] 0) (𝓝 c₀) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [cohesiveF_of_lt ht.2, mul_div_cancel_right₀ c₀ ht.1.ne']

/-- Limit at infinity `lim_{t → ∞} cohesiveF c₀ t = c₀`. -/
theorem tendsto_cohesiveF_atTop (c₀ : ℝ) :
    Tendsto (cohesiveF c₀) atTop (𝓝 c₀) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (cohesiveF_of_ge ht).symm

/-! ### Extended-real cohesive surface density `cohesiveFExt` -/

/-- The `ℝ≥0∞`-valued extension of `cohesiveF`, taking value `ENNReal.ofReal c₀` for `t ≥ 1`
(including `t = ⊤`). -/
noncomputable def cohesiveFExt (c₀ : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t < 1 then ENNReal.ofReal c₀ * t else ENNReal.ofReal c₀

theorem cohesiveFExt_def (c₀ : ℝ) (t : ℝ≥0∞) :
    cohesiveFExt c₀ t = if t < 1 then ENNReal.ofReal c₀ * t else ENNReal.ofReal c₀ :=
  rfl

/-- Representation `cohesiveFExt c₀ t = ENNReal.ofReal c₀ * min t 1` for all `c₀ : ℝ` and
`t : ℝ≥0∞`. -/
theorem cohesiveFExt_eq_min (c₀ : ℝ) (t : ℝ≥0∞) :
    cohesiveFExt c₀ t = ENNReal.ofReal c₀ * min t 1 := by
  rw [cohesiveFExt_def]
  split_ifs with h
  · rw [min_eq_left h.le]
  · push Not at h
    rw [min_eq_right h, mul_one]

@[simp]
theorem cohesiveFExt_zero (c₀ : ℝ) : cohesiveFExt c₀ 0 = 0 := by
  rw [cohesiveFExt_eq_min, min_eq_left zero_le_one, mul_zero]

@[simp]
theorem cohesiveFExt_top (c₀ : ℝ) : cohesiveFExt c₀ ⊤ = ENNReal.ofReal c₀ := by
  rw [cohesiveFExt_eq_min, min_eq_right le_top, mul_one]

/-- Compatibility of `cohesiveFExt` with `cohesiveF` via `ENNReal.ofReal` when `0 ≤ c₀`. -/
theorem cohesiveFExt_ofReal {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (t : ℝ) :
    cohesiveFExt c₀ (ENNReal.ofReal t) = ENNReal.ofReal (cohesiveF c₀ t) := by
  rw [cohesiveFExt_eq_min, cohesiveF_eq_min, ENNReal.ofReal_mul hc₀, ENNReal.ofReal_min,
    ENNReal.ofReal_one]

/-- Constant upper bound `cohesiveFExt c₀ t ≤ ENNReal.ofReal c₀`. -/
theorem cohesiveFExt_le_ofReal (c₀ : ℝ) (t : ℝ≥0∞) :
    cohesiveFExt c₀ t ≤ ENNReal.ofReal c₀ := by
  rw [cohesiveFExt_eq_min]
  simpa using mul_le_mul_right (min_le_right t 1) (ENNReal.ofReal c₀)

/-- Linear upper bound `cohesiveFExt c₀ t ≤ ENNReal.ofReal c₀ * t`. -/
theorem cohesiveFExt_le_mul (c₀ : ℝ) (t : ℝ≥0∞) :
    cohesiveFExt c₀ t ≤ ENNReal.ofReal c₀ * t := by
  rw [cohesiveFExt_eq_min]
  exact mul_le_mul_right (min_le_left t 1) (ENNReal.ofReal c₀)

/-- Monotonicity of `cohesiveFExt c₀` on `ℝ≥0∞`. -/
theorem monotone_cohesiveFExt (c₀ : ℝ) : Monotone (cohesiveFExt c₀) := by
  intro x y hxy
  rw [cohesiveFExt_eq_min, cohesiveFExt_eq_min]
  exact mul_le_mul_right (min_le_min_right 1 hxy) (ENNReal.ofReal c₀)

/-- Subadditivity of `cohesiveFExt c₀` on `ℝ≥0∞`. -/
theorem cohesiveFExt_add_le (c₀ : ℝ) (s t : ℝ≥0∞) :
    cohesiveFExt c₀ (s + t) ≤ cohesiveFExt c₀ s + cohesiveFExt c₀ t := by
  rw [cohesiveFExt_eq_min, cohesiveFExt_eq_min, cohesiveFExt_eq_min, ← mul_add]
  refine mul_le_mul_right ?_ (ENNReal.ofReal c₀)
  rcases le_total s 1 with hs1 | hs1
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_left hs1, min_eq_left ht1]
      exact min_le_left (s + t) 1
    · rw [min_eq_right ht1]
      exact le_trans (min_le_right (s + t) 1) le_add_self
  · rw [min_eq_right hs1]
    exact le_trans (min_le_right (s + t) 1) le_self_add

/-- Finite-sum subadditivity of `cohesiveFExt c₀` on `ℝ≥0∞`. -/
theorem cohesiveFExt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (c₀ : ℝ) :
    cohesiveFExt c₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cohesiveFExt c₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cohesiveFExt_add_le c₀ (f a) _).trans (add_le_add_right ih _)

/-! ### Nonlocal window average on `(a, b)` -/

/-- The intersected `ε`-window `(x - ε, x + ε) ∩ (a, b)` around `x` in `(a, b)`. -/
def nonlocalWindow (a b ε x : ℝ) : Set ℝ :=
  Ioo (x - ε) (x + ε) ∩ Ioo a b

theorem nonlocalWindow_def (a b ε x : ℝ) :
    nonlocalWindow a b ε x = Ioo (x - ε) (x + ε) ∩ Ioo a b :=
  rfl

/-- The nonlocal window average `⨍_{I_ε(x) ∩ (a, b)} |g(t)| dt` of `|g|` on `(a, b)`. -/
noncomputable def nonlocalAvg (a b ε : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (volume.real (nonlocalWindow a b ε x))⁻¹ * ∫ t in nonlocalWindow a b ε x, |g t|

theorem nonlocalAvg_def (a b ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    nonlocalAvg a b ε g x =
      (volume.real (nonlocalWindow a b ε x))⁻¹ * ∫ t in nonlocalWindow a b ε x, |g t| :=
  rfl

/-- Nonnegativity of the nonlocal window average `nonlocalAvg a b ε g x`. -/
theorem nonlocalAvg_nonneg (a b ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    0 ≤ nonlocalAvg a b ε g x :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (setIntegral_nonneg (measurableSet_Ioo.inter
    measurableSet_Ioo) fun _ _ ↦ abs_nonneg _)

/-! ### Concrete evaluation checks -/

example : psi 2 (1 / 2) = 1 / 4 := by
  rw [psi_of_lt (by norm_num)]
  norm_num

example : psi 2 2 = 3 := by
  rw [psi_of_ge (by norm_num)]
  norm_num

example : gOpt 2 2 = 1 := by
  rw [gOpt_of_gt (by norm_num), Real.sign_of_pos (by norm_num)]
  norm_num

example : gOpt 2 (-2) = -1 := by
  rw [gOpt_of_gt (by norm_num), Real.sign_of_neg (by norm_num)]
  norm_num

example : gOpt 2 (1 / 2) = 0 := by
  rw [gOpt_of_le (by norm_num)]

example : cohesiveF 2 (1 / 2) = 1 := by
  rw [cohesiveF_of_lt (by norm_num)]
  norm_num

example : cohesiveF 2 3 = 2 := by
  rw [cohesiveF_of_ge (by norm_num)]

example : cohesiveFExt 2 ⊤ = ENNReal.ofReal 2 :=
  cohesiveFExt_top 2

end Papers.arxiv_2106_06470
