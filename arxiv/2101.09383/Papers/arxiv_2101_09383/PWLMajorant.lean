module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_09383.Operator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 20-Knot Piecewise-Linear Majorant and Exact Rational Quadrature (`arXiv:2101.09383`)

Formalization of the 20-knot piecewise-linear (PWL) interpolation, integral-convexity
majorization for the Lightning Model transfer operator `lightningOp` and its U-turn variant
`uturnOp` at $\epsilon_0 = 1481 / 10000$, and exact rational quadrature matrices `T1Q`, `cutMatQ`,
and `hVecQ`, under standard Lean axioms.

## Main declarations

- **Threshold constants**: `eps0Q`, `eps0Q_def`, `eps0`, `eps0_def`, `eps0Q_cast`,
  `eps0_nonneg`, `eps0Q_nonneg`.
- **Operators & iterates**: `cutStepOp`, `cutStepOp_def`, `uturnOp`, `uturnOp_def`,
  `cutStepOp_eq_intervalIntegral`, `continuousOn_cutStepOp`, `intervalIntegrable_cutStepOp`,
  `cutStepOp_nonneg`, `cutStepOp_mono`, `cutStepOp_mono_on`, `cutStepOp_antitone_thresh`,
  `cutStepOp_add`, `cutStepOp_smul`, `cutStepOp_eq_zero_of_one_le`, `continuousOn_uturnOp`,
  `intervalIntegrable_uturnOp`, `uturnOp_nonneg`, `uturnOp_mono`, `uturnOp_add`, `uturnOp_smul`,
  `uturnOp_eq_zero_of_one_le`, `intervalIntegrable_lightningOp`,
  `intervalIntegrable_lightningOp_iterate`, `lightningOp_iterate_nonneg`,
  `lightningOp_iterate_mono`, `lightningOp_iterate_add`, `lightningOp_iterate_smul`,
  `lightningOp_iterate_one_succ_le`.
- **20-knot PWL & majorization**: `knotQ`, `knotQ_def`, `knotR`, `knotR_def`, `strictMono_knotQ`,
  `knotQ_zero`, `knotQ_18`, `knotQ_last`, `strictMono_knotR`, `knotR_zero`, `knotR_18`,
  `knotR_last`, `knotQ_mem_Icc`, `knotR_mem_Icc`, `hatBasis`, `hatBasis_def`, `pwlEval`,
  `pwlEval_def`, `pwlEval_knot`, `pwlEval_continuous`, `pwlEval_nonneg_of_vec_nonneg`,
  `pwlEval_le_pwlEval`, `pwlEval_add`, `pwlEval_smul`, `pwlEval_const`,
  `pwlEval_mono_of_vec_mono`, `lightningOp_le_pwlEval`, `cutStepOp_le_pwlEval`.
- **Quadrature & matrix bounds**: `segBasisIntegralQ`, `segBasisIntegralQ_def`, `integralRowQ`,
  `integralRowQ_def`, `integral_pwlEval_eq_dotProduct`, `T1Q`, `T1Q_apply`, `cutMatQ`,
  `cutMatQ_apply`, `hVecQ`, `hVecQ_def`, `hVecQ_nonneg`, `lightningOp_pwlEval_le`,
  `uturnOp_pwlEval_le`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex` (``):
  piecewise-linear integral-convexity upper-bounding machinery for exponential decay of
  path-survival integrals at $\epsilon_0 = 0.1481$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2101_09383

/-! ### 0. Threshold Constant -/

/-- Exact rational threshold $\epsilon_0 = 1481 / 10000$. -/
def eps0Q : ℚ := 1481 / 10000

/-- Definitional unfolding lemma for `eps0Q`. -/
theorem eps0Q_def : eps0Q = 1481 / 10000 := rfl

/-- Real threshold $\epsilon_0 = 1481 / 10000$. -/
noncomputable def eps0 : ℝ := 1481 / 10000

/-- Definitional unfolding lemma for `eps0`. -/
theorem eps0_def : eps0 = 1481 / 10000 := rfl

@[simp] theorem eps0Q_cast : (eps0Q : ℝ) = eps0 := by norm_num [eps0Q, eps0]

/-- Nonnegativity of `eps0`. -/
theorem eps0_nonneg : 0 ≤ eps0 := by norm_num [eps0]

/-- Nonnegativity of `eps0Q`. -/
theorem eps0Q_nonneg : 0 ≤ eps0Q := by norm_num [eps0Q]

/-! ### 1. Cut and U-Turn Integral Operators on `[0, 1]` -/

/-- Cut one-step integral operator integrating $f \cdot \mathbf{1}_{[\mathrm{thresh}, \infty)}$
over $[0, \min(x + \epsilon, 1)]$. -/
noncomputable def cutStepOp (ε thresh : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..min (x + ε) 1, (Set.Ici thresh).indicator f t

/-- Definitional unfolding lemma for `cutStepOp`. -/
theorem cutStepOp_def (ε thresh : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cutStepOp ε thresh f x = ∫ t in (0 : ℝ)..min (x + ε) 1, (Set.Ici thresh).indicator f t := rfl

/-- Three-step U-turn integral operator
$U_\epsilon f(x) = \mathscr{L}^\epsilon(\mathscr{L}^\epsilon(\mathrm{cutStepOp}_\epsilon
(x + \epsilon, f)))(x)$. -/
noncomputable def uturnOp (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  lightningOp ε (lightningOp ε (cutStepOp ε (x + ε) f)) x

/-- Definitional unfolding lemma for `uturnOp`. -/
theorem uturnOp_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    uturnOp ε f x = lightningOp ε (lightningOp ε (cutStepOp ε (x + ε) f)) x := rfl

private lemma cutStepOp_eq_lightningOp_indicator (ε thresh : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cutStepOp ε thresh f x = lightningOp ε ((Set.Ici thresh).indicator f) x := rfl

private lemma min_add_mem_Icc {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    min (x + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (add_nonneg hx.1 hε) zero_le_one, min_le_right _ _⟩

private lemma intervalIntegrable_sub_of_Icc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b := by
  refine hf.mono_set ?_
  rw [← Set.uIcc_of_le zero_le_one] at ha hb
  exact Set.uIcc_subset_Icc ha hb

private lemma intervalIntegrable_indicator_Ici {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (thresh : ℝ) :
    IntervalIntegrable ((Set.Ici thresh).indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf ⊢
  exact hf.indicator measurableSet_Ici

/-- Exact evaluation of the cut integral over $[0, \mathrm{hi}] \subseteq [0, 1]$ for an integrable
function on `[0, 1]` and `0 ≤ thresh`. -/
theorem cutStepOp_eq_intervalIntegral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {thresh hi : ℝ} (h0t : 0 ≤ thresh) (h0hi : 0 ≤ hi) (hhi1 : hi ≤ 1) :
    ∫ t in (0 : ℝ)..hi, (Set.Ici thresh).indicator f t =
      if thresh ≤ hi then ∫ t in thresh..hi, f t else 0 := by
  have hfi := intervalIntegrable_indicator_Ici hf thresh
  split_ifs with hth
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_of_Icc hfi ⟨le_rfl, zero_le_one⟩ ⟨h0t, hth.trans hhi1⟩)
      (intervalIntegrable_sub_of_Icc hfi ⟨h0t, hth.trans hhi1⟩ ⟨h0hi, hhi1⟩)]
    have hleft : ∫ t in (0 : ℝ)..thresh, (Set.Ici thresh).indicator f t = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le h0t (g := 0)]
      · simp
      · intro t ht; exact Set.indicator_of_notMem (Set.notMem_Ici.mpr ht.2) f
    have hright : ∫ t in thresh..hi, (Set.Ici thresh).indicator f t = ∫ t in thresh..hi, f t :=
      intervalIntegral.integral_congr_Ioo_of_le hth fun t ht ↦
        Set.indicator_of_mem (Set.mem_Ici.mpr ht.1.le) f
    rw [hleft, zero_add, hright]
  · rw [intervalIntegral.integral_congr_Ioo_of_le h0hi (g := 0)]
    · simp
    · intro t ht
      exact Set.indicator_of_notMem (Set.notMem_Ici.mpr (ht.2.trans (lt_of_not_ge hth))) f

/-- On `[0, 1]`, `lightningOp ε f` is interval integrable when `0 ≤ ε` and `f` is integrable on
`[0, 1]`. -/
theorem intervalIntegrable_lightningOp {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : IntervalIntegrable (lightningOp ε f) volume 0 1 :=
  (continuousOn_lightningOp hε hf).intervalIntegrable_of_Icc zero_le_one

private lemma lightningOp_Icc_nonneg {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ lightningOp ε f x :=
  have hm := min_add_mem_Icc hε hx
  lightningOp_nonneg hm.1 fun t ht ↦ hf t ⟨ht.1, ht.2.trans hm.2⟩

private lemma lightningOp_Icc_mono {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε f x ≤ lightningOp ε g x :=
  have hm := min_add_mem_Icc hε hx
  lightningOp_mono hm.1 (intervalIntegrable_sub_of_Icc hf ⟨le_rfl, zero_le_one⟩ hm)
    (intervalIntegrable_sub_of_Icc hg ⟨le_rfl, zero_le_one⟩ hm)
    fun t ht ↦ hfg t ⟨ht.1, ht.2.trans hm.2⟩

private lemma lightningOp_Icc_mono_on {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) (hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) :
    MonotoneOn (lightningOp ε f) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦
  have hmy := min_add_mem_Icc hε hy
  lightningOp_mono_right (min_add_mem_Icc hε hx).1 hxy
    (intervalIntegrable_sub_of_Icc hf_int ⟨le_rfl, zero_le_one⟩ hmy)
    fun t ht ↦ hf_nonneg t ⟨ht.1, ht.2.trans hmy.2⟩

private lemma lightningOp_Icc_add {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp ε (fun t ↦ f t + g t) x = lightningOp ε f x + lightningOp ε g x :=
  have hm := min_add_mem_Icc hε hx
  lightningOp_add (intervalIntegrable_sub_of_Icc hf ⟨le_rfl, zero_le_one⟩ hm)
    (intervalIntegrable_sub_of_Icc hg ⟨le_rfl, zero_le_one⟩ hm)

private lemma lightningOp_const_mul (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lightningOp ε (fun t ↦ c * f t) x = c * lightningOp ε f x := lightningOp_smul ε c x f

/-- Continuity of `cutStepOp ε thresh f` on `[0, 1]` when `0 ≤ ε` and `f` is integrable on
`[0, 1]`. -/
theorem continuousOn_cutStepOp {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : ContinuousOn (cutStepOp ε thresh f) (Set.Icc 0 1) :=
  continuousOn_lightningOp hε (intervalIntegrable_indicator_Ici hf thresh)

/-- Interval integrability of `cutStepOp ε thresh f` on `[0, 1]`. -/
theorem intervalIntegrable_cutStepOp {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : IntervalIntegrable (cutStepOp ε thresh f) volume 0 1 :=
  (continuousOn_cutStepOp hε thresh hf).intervalIntegrable_of_Icc zero_le_one

/-- Nonnegativity of `cutStepOp ε thresh f` on `[0, 1]` when `f ≥ 0` on `[0, 1]`. -/
theorem cutStepOp_nonneg {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cutStepOp ε thresh f x :=
  lightningOp_Icc_nonneg hε (fun t ht ↦ Set.indicator_nonneg (fun _ _ ↦ hf t ht) t) hx

/-- Monotonicity of `cutStepOp ε thresh` on `[0, 1]`. -/
theorem cutStepOp_mono {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cutStepOp ε thresh f x ≤ cutStepOp ε thresh g x :=
  lightningOp_Icc_mono hε (intervalIntegrable_indicator_Ici hf thresh)
    (intervalIntegrable_indicator_Ici hg thresh) (fun t ht ↦ by
      by_cases hmem : t ∈ Set.Ici thresh
      · simp [Set.indicator_of_mem hmem, hfg t ht]
      · simp [Set.indicator_of_notMem hmem]) hx

/-- Spatial monotonicity of `cutStepOp ε thresh f` on `[0, 1]` when `f ≥ 0` and integrable on
`[0, 1]`. -/
theorem cutStepOp_mono_on {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) (hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) :
    MonotoneOn (cutStepOp ε thresh f) (Set.Icc 0 1) :=
  lightningOp_Icc_mono_on hε (intervalIntegrable_indicator_Ici hf_int thresh)
    fun t ht ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nonneg t ht) t

/-- Antitonicity of `cutStepOp ε thresh f` with respect to the threshold `thresh` when `f ≥ 0` on
`[0, 1]`. -/
theorem cutStepOp_antitone_thresh {ε : ℝ} (hε : 0 ≤ ε) {thresh₁ thresh₂ : ℝ}
    (hth : thresh₁ ≤ thresh₂) {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 1)
    (hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cutStepOp ε thresh₂ f x ≤ cutStepOp ε thresh₁ f x :=
  lightningOp_Icc_mono hε (intervalIntegrable_indicator_Ici hf_int thresh₂)
    (intervalIntegrable_indicator_Ici hf_int thresh₁)
    (fun t ht ↦ Set.indicator_le_indicator_of_subset (Set.Ici_subset_Ici.mpr hth)
      (fun _ ↦ hf_nonneg t ht) t) hx

/-- Additivity of `cutStepOp ε thresh` on `[0, 1]`. -/
theorem cutStepOp_add {ε : ℝ} (hε : 0 ≤ ε) (thresh : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cutStepOp ε thresh (fun t ↦ f t + g t) x = cutStepOp ε thresh f x + cutStepOp ε thresh g x := by
  have hind : (Set.Ici thresh).indicator (fun t ↦ f t + g t) =
      fun t ↦ (Set.Ici thresh).indicator f t + (Set.Ici thresh).indicator g t := by
    ext t; simp only [Set.indicator]; split_ifs <;> ring
  rw [cutStepOp_eq_lightningOp_indicator, hind]
  exact lightningOp_Icc_add hε (intervalIntegrable_indicator_Ici hf thresh)
    (intervalIntegrable_indicator_Ici hg thresh) hx

/-- Scalar homogeneity of `cutStepOp ε thresh`. -/
theorem cutStepOp_smul (ε thresh c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cutStepOp ε thresh (fun t ↦ c * f t) x = c * cutStepOp ε thresh f x := by
  have hind : (Set.Ici thresh).indicator (fun t ↦ c * f t) =
      fun t ↦ c * (Set.Ici thresh).indicator f t := by
    ext t; simp only [Set.indicator]; split_ifs <;> ring
  rw [cutStepOp_eq_lightningOp_indicator, hind, lightningOp_const_mul,
    ← cutStepOp_eq_lightningOp_indicator]

/-- Vanishing of `cutStepOp ε thresh f` on `[0, 1]` when `1 ≤ thresh`. -/
theorem cutStepOp_eq_zero_of_one_le {ε thresh : ℝ} (hε : 0 ≤ ε) (hth : 1 ≤ thresh)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cutStepOp ε thresh f x = 0 := by
  have hm := min_add_mem_Icc hε hx
  rw [cutStepOp_def, intervalIntegral.integral_congr_Ioo_of_le hm.1 (g := 0)]
  · simp
  · intro t ht
    exact Set.indicator_of_notMem (Set.notMem_Ici.mpr (ht.2.trans_le (hm.2.trans hth))) f

private lemma lightningOp_sub_abs_le {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 1) (hg₂ : IntervalIntegrable g₂ volume 0 1)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₁ t - g₂ t| ≤ C) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |lightningOp ε g₁ x - lightningOp ε g₂ x| ≤ C := by
  have hm := min_add_mem_Icc hε hx
  rw [lightningOp_def, lightningOp_def, ← intervalIntegral.integral_sub
    (intervalIntegrable_sub_of_Icc hg₁ ⟨le_rfl, zero_le_one⟩ hm)
    (intervalIntegrable_sub_of_Icc hg₂ ⟨le_rfl, zero_le_one⟩ hm)]
  refine (intervalIntegral.abs_integral_le_integral_abs (f := fun t ↦ g₁ t - g₂ t) (μ := volume)
    hm.1).trans ?_
  have hmono := intervalIntegral.integral_mono_on hm.1
    ((intervalIntegrable_sub_of_Icc hg₁ ⟨le_rfl, zero_le_one⟩ hm).sub
      (intervalIntegrable_sub_of_Icc hg₂ ⟨le_rfl, zero_le_one⟩ hm)).abs
    intervalIntegrable_const fun t ht ↦ hdiff t ⟨ht.1, ht.2.trans hm.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono.trans (mul_le_of_le_one_left hC hm.2)

private lemma cutStepOp_sub_thresh_abs_le {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {x y t₂ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    |cutStepOp ε (y + ε) f t₂ - cutStepOp ε (x + ε) f t₂| ≤
      ∫ t in min (x + ε) 1..min (y + ε) 1, |f t| := by
  have hmt₂ := min_add_mem_Icc hε ht₂
  have hmx := min_add_mem_Icc hε hx; have hmy := min_add_mem_Icc hε hy
  have hmxy : min (x + ε) 1 ≤ min (y + ε) 1 := min_le_min (add_le_add hxy le_rfl) le_rfl
  rw [cutStepOp_def, cutStepOp_def,
    cutStepOp_eq_intervalIntegral hf (add_nonneg hy.1 hε) hmt₂.1 hmt₂.2,
    cutStepOp_eq_intervalIntegral hf (add_nonneg hx.1 hε) hmt₂.1 hmt₂.2]
  by_cases hxu : x + ε ≤ min (t₂ + ε) 1
  · have hx1 : x + ε ≤ 1 := hxu.trans hmt₂.2
    by_cases hyu : y + ε ≤ min (t₂ + ε) 1
    · have hy1 : y + ε ≤ 1 := hyu.trans hmt₂.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_Icc hf ⟨add_nonneg hx.1 hε, hx1⟩ ⟨add_nonneg hy.1 hε, hy1⟩)
        (intervalIntegrable_sub_of_Icc hf ⟨add_nonneg hy.1 hε, hy1⟩ hmt₂)
      rw [ite_eq_left hyu, ite_eq_left hxu, show (∫ t in (y + ε)..min (t₂ + ε) 1, f t) -
          (∫ t in (x + ε)..min (t₂ + ε) 1, f t) = - ∫ t in (x + ε)..(y + ε), f t by linarith,
        abs_neg, min_eq_left hx1, min_eq_left hy1]
      exact intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume)
        (add_le_add hxy le_rfl)
    · rw [ite_eq_right hyu, ite_eq_left hxu, zero_sub, abs_neg, min_eq_left hx1]
      refine (intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume) hxu).trans ?_
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_Icc hf.abs hmx hmt₂)
        (intervalIntegrable_sub_of_Icc hf.abs hmt₂ hmy)
      have htail : 0 ≤ ∫ t in min (t₂ + ε) 1..min (y + ε) 1, |f t| :=
        intervalIntegral.integral_nonneg (le_min (lt_of_not_ge hyu).le hmt₂.2)
          fun _ _ ↦ abs_nonneg _
      rw [min_eq_left hx1] at hadd; linarith
  · have hnyu : ¬ y + ε ≤ min (t₂ + ε) 1 := fun hyu ↦ hxu ((add_le_add hxy le_rfl).trans hyu)
    rw [ite_eq_right hnyu, ite_eq_right hxu, sub_zero, abs_zero]
    exact intervalIntegral.integral_nonneg hmxy fun _ _ ↦ abs_nonneg _

/-- Continuity of `uturnOp ε f` on `[0, 1]` when `0 ≤ ε` and `f` is integrable on `[0, 1]`. -/
theorem continuousOn_uturnOp {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : ContinuousOn (uturnOp ε f) (Set.Icc 0 1) := by
  let M : ℝ := ∫ t in (0 : ℝ)..1, |f t|
  let G : ℝ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..min (z + ε) 1, |f t|
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hGcont : ContinuousOn G (Set.Icc 0 1) := continuousOn_lightningOp hε hf.abs
  have hdiff_le : ∀ {x y}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x ≤ y →
      |uturnOp ε f y - uturnOp ε f x| ≤ |G y - G x| + M * (y - x) := by
    intro x y hx hy hxy
    have hmx := min_add_mem_Icc hε hx; have hmy := min_add_mem_Icc hε hy
    have hmxy : min (x + ε) 1 ≤ min (y + ε) 1 := min_le_min (add_le_add hxy le_rfl) le_rfl
    have hG_eq : G y - G x = ∫ t in min (x + ε) 1..min (y + ε) 1, |f t| := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_Icc hf.abs ⟨le_rfl, zero_le_one⟩ hmx)
        (intervalIntegrable_sub_of_Icc hf.abs hmx hmy)
      linarith
    have hG0 : 0 ≤ G y - G x :=
      hG_eq ▸ intervalIntegral.integral_nonneg hmxy fun _ _ ↦ abs_nonneg _
    have h_mid : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, |lightningOp ε (cutStepOp ε (y + ε) f) t₁ -
        lightningOp ε (cutStepOp ε (x + ε) f) t₁| ≤ |G y - G x| := fun t₁ ht₁ ↦
      lightningOp_sub_abs_le hε (abs_nonneg _) (intervalIntegrable_cutStepOp hε (y + ε) hf)
        (intervalIntegrable_cutStepOp hε (x + ε) hf) (fun t₂ ht₂ ↦ by
          rw [abs_of_nonneg hG0, hG_eq]; exact cutStepOp_sub_thresh_abs_le hε hf hx hy hxy ht₂) ht₁
    have hterm1 : |uturnOp ε f y - lightningOp ε (lightningOp ε (cutStepOp ε (x + ε) f)) y| ≤
        |G y - G x| := lightningOp_sub_abs_le hε (abs_nonneg _)
      (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (y + ε) hf))
      (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hf)) h_mid hy
    have hcut_bdd : ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, |cutStepOp ε (x + ε) f t₂ - 0| ≤ M := fun t₂ ht₂ ↦ by
      have hm := min_add_mem_Icc hε ht₂; rw [sub_zero, cutStepOp_def]
      refine (intervalIntegral.abs_integral_le_integral_abs
        (f := (Set.Ici (x + ε)).indicator f) (μ := volume) hm.1).trans ?_
      have h1 : ∫ t in (0 : ℝ)..min (t₂ + ε) 1, |(Set.Ici (x + ε)).indicator f t| ≤
          ∫ t in (0 : ℝ)..min (t₂ + ε) 1, |f t| := intervalIntegral.integral_mono_on hm.1
        (intervalIntegrable_sub_of_Icc (intervalIntegrable_indicator_Ici hf (x + ε)).abs
          ⟨le_rfl, zero_le_one⟩ hm)
        (intervalIntegrable_sub_of_Icc hf.abs ⟨le_rfl, zero_le_one⟩ hm) fun t _ ↦ by
          by_cases hmem : t ∈ Set.Ici (x + ε) <;> simp [Set.indicator, hmem]
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_Icc hf.abs ⟨le_rfl, zero_le_one⟩ hm)
        (intervalIntegrable_sub_of_Icc hf.abs hm ⟨zero_le_one, le_rfl⟩)
      have h_tail : 0 ≤ ∫ t in min (t₂ + ε) 1..1, |f t| :=
        intervalIntegral.integral_nonneg hm.2 fun _ _ ↦ abs_nonneg _
      linarith
    have hintx := intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hf)
    have hdiff := intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_sub_of_Icc hintx ⟨le_rfl, zero_le_one⟩ hmy)
      (intervalIntegrable_sub_of_Icc hintx ⟨le_rfl, zero_le_one⟩ hmx)
    have hterm2 : |lightningOp ε (lightningOp ε (cutStepOp ε (x + ε) f)) y - uturnOp ε f x| ≤
        M * (y - x) := by
      rw [uturnOp_def, lightningOp_def, lightningOp_def, hdiff]
      refine (intervalIntegral.abs_integral_le_integral_abs
        (f := lightningOp ε (cutStepOp ε (x + ε) f)) (μ := volume) hmxy).trans ?_
      have hmono := intervalIntegral.integral_mono_on hmxy
        (intervalIntegrable_sub_of_Icc hintx hmx hmy).abs intervalIntegrable_const
        fun t₁ ht₁ ↦ by
          simpa [lightningOp_zero] using lightningOp_sub_abs_le hε hM0
            (intervalIntegrable_cutStepOp hε (x + ε) hf) IntervalIntegrable.zero hcut_bdd
            ⟨hmx.1.trans ht₁.1, ht₁.2.trans hmy.2⟩
      have hmin_diff : min (y + ε) 1 - min (x + ε) 1 ≤ y - x := by
        rcases le_total (x + ε) 1 with hx1 | hx1
        · rw [min_eq_left hx1]; linarith [min_le_left (y + ε) 1]
        · rw [min_eq_right hx1]
          exact (sub_nonpos.mpr (min_le_right _ _)).trans (sub_nonneg.mpr hxy)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ M] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hmin_diff hM0)
    have htri := abs_sub_le (uturnOp ε f y)
      (lightningOp ε (lightningOp ε (cutStepOp ε (x + ε) f)) y) (uturnOp ε f x)
    linarith
  rw [Metric.continuousOn_iff]; intro x hx δ hδ
  obtain ⟨η₁, hη₁, hη₁_bound⟩ := Metric.continuousOn_iff.mp hGcont x hx (δ / 2) (half_pos hδ)
  let η₂ : ℝ := δ / (2 * (M + 1)); have hη₂ : 0 < η₂ := div_pos hδ (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y hy hdist ↦ ?_⟩
  have hG_small : |G y - G x| < δ / 2 := hη₁_bound y hy (hdist.trans_le (min_le_left _ _))
  have hM_small : M * |y - x| < δ / 2 := by
    have h1 : M * |y - x| ≤ M * η₂ :=
      mul_le_mul_of_nonneg_left (hdist.trans_le (min_le_right _ _)).le hM0
    have h2 : M * η₂ < (M + 1) * η₂ := mul_lt_mul_of_pos_right (lt_add_one M) hη₂
    have h3 : (M + 1) * η₂ = δ / 2 := by dsimp [η₂]; field_simp
    linarith
  rw [Real.dist_eq] at *; rcases le_total x y with hxy | hyx
  · have h1 := hdiff_le hx hy hxy; rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hM_small; linarith
  · rw [abs_sub_comm]; have h1 := hdiff_le hy hx hyx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hM_small
    rw [abs_sub_comm (G y)] at hG_small; linarith

/-- Interval integrability of `uturnOp ε f` on `[0, 1]` when `0 ≤ ε` and `f` is integrable on
`[0, 1]`. -/
theorem intervalIntegrable_uturnOp {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : IntervalIntegrable (uturnOp ε f) volume 0 1 :=
  (continuousOn_uturnOp hε hf).intervalIntegrable_of_Icc zero_le_one

/-- Nonnegativity of `uturnOp ε f` on `[0, 1]` when `f ≥ 0` on `[0, 1]`. -/
theorem uturnOp_nonneg {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ uturnOp ε f x :=
  lightningOp_Icc_nonneg hε (fun _ ht₁ ↦
    lightningOp_Icc_nonneg hε (fun _ ht₂ ↦ cutStepOp_nonneg hε (x + ε) hf ht₂) ht₁) hx

/-- Monotonicity of `uturnOp ε` on `[0, 1]` for integrable functions on `[0, 1]`. -/
theorem uturnOp_mono {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uturnOp ε f x ≤ uturnOp ε g x :=
  lightningOp_Icc_mono hε
    (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hf))
    (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hg))
    (fun _ ht₁ ↦ lightningOp_Icc_mono hε (intervalIntegrable_cutStepOp hε (x + ε) hf)
      (intervalIntegrable_cutStepOp hε (x + ε) hg)
      (fun _ ht₂ ↦ cutStepOp_mono hε (x + ε) hf hg hfg ht₂) ht₁) hx

/-- Additivity of `uturnOp ε` on `[0, 1]`. -/
theorem uturnOp_add {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uturnOp ε (fun t ↦ f t + g t) x = uturnOp ε f x + uturnOp ε g x := by
  have hmid : Set.EqOn (lightningOp ε (cutStepOp ε (x + ε) fun t ↦ f t + g t))
      (fun t ↦ lightningOp ε (cutStepOp ε (x + ε) f) t +
        lightningOp ε (cutStepOp ε (x + ε) g) t) (Set.Icc 0 1) := fun t₁ ht₁ ↦ by
    rw [lightningOp_congr_Icc hε ht₁ (fun _ ht ↦ cutStepOp_add hε (x + ε) hf hg ht)]
    exact lightningOp_Icc_add hε (intervalIntegrable_cutStepOp hε (x + ε) hf)
      (intervalIntegrable_cutStepOp hε (x + ε) hg) ht₁
  rw [uturnOp_def, uturnOp_def, uturnOp_def, lightningOp_congr_Icc hε hx hmid]
  exact lightningOp_Icc_add hε
    (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hf))
    (intervalIntegrable_lightningOp hε (intervalIntegrable_cutStepOp hε (x + ε) hg)) hx

/-- Scalar homogeneity of `uturnOp ε`. -/
theorem uturnOp_smul (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    uturnOp ε (fun t ↦ c * f t) x = c * uturnOp ε f x := by
  have h1 : cutStepOp ε (x + ε) (fun t ↦ c * f t) = fun t ↦ c * cutStepOp ε (x + ε) f t :=
    funext fun t ↦ cutStepOp_smul ε (x + ε) c f t
  have h2 : lightningOp ε (cutStepOp ε (x + ε) fun t ↦ c * f t) =
      fun t ↦ c * lightningOp ε (cutStepOp ε (x + ε) f) t :=
    funext fun t ↦ by rw [h1]; exact lightningOp_const_mul ε c _ t
  rw [uturnOp_def, h2, lightningOp_const_mul, ← uturnOp_def]

/-- Vanishing of `uturnOp ε f x` on `[0, 1]` when `1 ≤ x + ε`. -/
theorem uturnOp_eq_zero_of_one_le {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxε : 1 ≤ x + ε) : uturnOp ε f x = 0 := by
  have hmid : Set.EqOn (lightningOp ε (cutStepOp ε (x + ε) f)) (fun _ ↦ 0) (Set.Icc 0 1) :=
    fun t₁ ht₁ ↦ by
      rw [lightningOp_congr_Icc hε ht₁ (fun _ ht ↦ cutStepOp_eq_zero_of_one_le hε hxε f ht)]
      exact lightningOp_zero ε t₁
  rw [uturnOp_def, lightningOp_congr_Icc hε hx hmid]; exact lightningOp_zero ε x

/-- Interval integrability of the `r`-th iterate `(lightningOp ε)^[r] f` on `[0, 1]`. -/
theorem intervalIntegrable_lightningOp_iterate {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∀ r : ℕ, IntervalIntegrable ((lightningOp ε)^[r] f) volume 0 1
  | 0 => hf
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact intervalIntegrable_lightningOp hε (intervalIntegrable_lightningOp_iterate hε hf r)

/-- Nonnegativity of `(lightningOp ε)^[r] f` on `[0, 1]` when `f ≥ 0` on `[0, 1]`. -/
theorem lightningOp_iterate_nonneg {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) :
    ∀ r : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (lightningOp ε)^[r] f x
  | 0, x, hx => hf x hx
  | r + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact lightningOp_Icc_nonneg hε (lightningOp_iterate_nonneg hε hf r) hx

/-- Monotonicity of `(lightningOp ε)^[r]` on `[0, 1]`. -/
theorem lightningOp_iterate_mono {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) :
    ∀ r : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (lightningOp ε)^[r] f x ≤ (lightningOp ε)^[r] g x
  | 0, x, hx => hfg x hx
  | r + 1, x, hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lightningOp_Icc_mono hε (intervalIntegrable_lightningOp_iterate hε hf r)
      (intervalIntegrable_lightningOp_iterate hε hg r) (lightningOp_iterate_mono hε hf hg hfg r) hx

/-- Additivity of `(lightningOp ε)^[r]` on `[0, 1]`. -/
theorem lightningOp_iterate_add {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    ∀ r : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (lightningOp ε)^[r] (fun t ↦ f t + g t) x =
        (lightningOp ε)^[r] f x + (lightningOp ε)^[r] g x
  | 0, _, _ => rfl
  | r + 1, x, hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      lightningOp_congr_Icc hε hx (fun t ht ↦ lightningOp_iterate_add hε hf hg r t ht)]
    exact lightningOp_Icc_add hε (intervalIntegrable_lightningOp_iterate hε hf r)
      (intervalIntegrable_lightningOp_iterate hε hg r) hx

/-- Scalar homogeneity of `(lightningOp ε)^[r]`. -/
theorem lightningOp_iterate_smul (ε c : ℝ) (f : ℝ → ℝ) :
    ∀ r : ℕ, ∀ x : ℝ, (lightningOp ε)^[r] (fun t ↦ c * f t) x = c * (lightningOp ε)^[r] f x
  | 0, _ => rfl
  | r + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (lightningOp ε)^[r] (fun t ↦ c * f t) = fun t ↦ c * (lightningOp ε)^[r] f t from
        funext fun t ↦ lightningOp_iterate_smul ε c f r t, lightningOp_const_mul]

/-- Monotonicity of iterates applied to the constant function `1` on `[0, 1]`. -/
theorem lightningOp_iterate_one_succ_le {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (lightningOp ε)^[r + 1] (fun _ ↦ 1) x ≤ (lightningOp ε)^[r] (fun _ ↦ 1) x := by
  rw [Function.iterate_succ_apply]
  exact lightningOp_iterate_mono hε (intervalIntegrable_lightningOp hε intervalIntegrable_const)
    intervalIntegrable_const (fun t _ ↦ lightningOp_const_one ε t ▸ min_le_right _ _) r x hx

/-! ### 2. 20-Knot PWL Interpolation and Integral-Convexity Majorization -/

/-- Exact rational knots `0 = knotQ 0 < knotQ 1 < ... < knotQ 18 = 1 - eps0Q < knotQ 19 = 1`. -/
def knotQ (i : Fin 20) : ℚ :=
  if i.1 = 0 then 0 else if i.1 = 19 then 1
  else 1 - eps0Q - ((18 - i.1 : ℕ) : ℚ) * (eps0Q / 3)

/-- Definitional unfolding lemma for `knotQ`. -/
theorem knotQ_def (i : Fin 20) :
    knotQ i = if i.1 = 0 then 0 else if i.1 = 19 then 1
      else 1 - eps0Q - ((18 - i.1 : ℕ) : ℚ) * (eps0Q / 3) := rfl

/-- Real knots `knotR i = (knotQ i : ℝ)`. -/
noncomputable def knotR (i : Fin 20) : ℝ := (knotQ i : ℝ)

/-- Definitional unfolding lemma for `knotR`. -/
theorem knotR_def (i : Fin 20) : knotR i = (knotQ i : ℝ) := rfl

/-- Strict monotonicity of the 20 rational knots. -/
theorem strictMono_knotQ : StrictMono knotQ := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

@[simp] theorem knotQ_zero : knotQ 0 = 0 := by decide +kernel
@[simp] theorem knotQ_18 : knotQ 18 = 1 - eps0Q := by decide +kernel
@[simp] theorem knotQ_last : knotQ 19 = 1 := by decide +kernel

/-- Strict monotonicity of the 20 real knots. -/
theorem strictMono_knotR : StrictMono knotR := fun _ _ hab ↦
  Rat.cast_strictMono (strictMono_knotQ hab)

@[simp] theorem knotR_zero : knotR 0 = 0 := by simp [knotR]
@[simp] theorem knotR_18 : knotR 18 = 1 - eps0 := by simp [knotR]
@[simp] theorem knotR_last : knotR 19 = 1 := by simp [knotR]

/-- Every rational knot lies in `[0, 1]`. -/
theorem knotQ_mem_Icc (i : Fin 20) : knotQ i ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨knotQ_zero ▸ strictMono_knotQ.monotone (Fin.zero_le i),
    knotQ_last ▸ strictMono_knotQ.monotone (Fin.le_last i)⟩

/-- Every real knot lies in `[0, 1]`. -/
theorem knotR_mem_Icc (i : Fin 20) : knotR i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨knotR_zero ▸ strictMono_knotR.monotone (Fin.zero_le i),
    knotR_last ▸ strictMono_knotR.monotone (Fin.le_last i)⟩

/-- Continuous piecewise-linear hat basis function associated to knot `j : Fin 20`. -/
noncomputable def hatBasis (j : Fin 20) (x : ℝ) : ℝ :=
  if _ : j.1 = 0 then max 0 (min 1 ((knotR 1 - x) / (knotR 1 - knotR 0)))
  else if _ : j.1 = 19 then max 0 (min 1 ((x - knotR 18) / (knotR 19 - knotR 18)))
  else
    let jm : Fin 20 := ⟨j.1 - 1, by have := j.isLt; omega⟩
    let jp : Fin 20 := ⟨j.1 + 1, by have := j.isLt; omega⟩
    max 0 (min ((x - knotR jm) / (knotR j - knotR jm)) ((knotR jp - x) / (knotR jp - knotR j)))

/-- Definitional unfolding lemma for `hatBasis`. -/
theorem hatBasis_def (j : Fin 20) (x : ℝ) :
    hatBasis j x = if _ : j.1 = 0 then max 0 (min 1 ((knotR 1 - x) / (knotR 1 - knotR 0)))
      else if _ : j.1 = 19 then max 0 (min 1 ((x - knotR 18) / (knotR 19 - knotR 18)))
      else max 0 (min ((x - knotR ⟨j.1 - 1, by have := j.isLt; omega⟩) /
        (knotR j - knotR ⟨j.1 - 1, by have := j.isLt; omega⟩))
        ((knotR ⟨j.1 + 1, by have := j.isLt; omega⟩ - x) /
          (knotR ⟨j.1 + 1, by have := j.isLt; omega⟩ - knotR j))) := rfl

private lemma hatBasis_nonneg (j : Fin 20) (x : ℝ) : 0 ≤ hatBasis j x := by
  unfold hatBasis; split_ifs <;> exact le_max_left 0 _

private lemma hatBasis_continuous (j : Fin 20) : Continuous (hatBasis j) := by
  unfold hatBasis; split_ifs
  · exact continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const _))
  · exact continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const _))
  · exact continuous_const.max (Continuous.min
      ((continuous_id.sub continuous_const).div_const _)
      ((continuous_const.sub continuous_id).div_const _))

private lemma max_zero_min_left_nonpos {a b c : ℝ} (ha : a ≤ 0) (hb : 0 < b) :
    max 0 (min (a / b) c) = 0 :=
  max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg ha hb.le))

private lemma max_zero_min_right_nonpos {a b c : ℝ} (ha : a ≤ 0) (hb : 0 < b) :
    max 0 (min c (a / b)) = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg ha hb.le))

private lemma hatBasis_on_knot_Icc (k : Fin 19) {x : ℝ}
    (hx : x ∈ Set.Icc (knotR k.castSucc) (knotR k.succ)) (j : Fin 20) :
    hatBasis j x =
      (if j = k.castSucc then (knotR k.succ - x) / (knotR k.succ - knotR k.castSucc) else 0) +
        (if j = k.succ then (x - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc) else 0) := by
  have hpos : 0 < knotR k.succ - knotR k.castSucc :=
    sub_pos.mpr (strictMono_knotR k.castSucc_lt_succ)
  have hk_lt : k.1 < 19 := k.isLt
  have hkc : k.castSucc.1 = k.1 := Fin.val_castSucc k
  have hks : k.succ.1 = k.1 + 1 := Fin.val_succ k
  have hy0 : 0 ≤ (knotR k.succ - x) / (knotR k.succ - knotR k.castSucc) :=
    div_nonneg (sub_nonneg.mpr hx.2) hpos.le
  have hy1 : (knotR k.succ - x) / (knotR k.succ - knotR k.castSucc) ≤ 1 :=
    (div_le_one hpos).mpr (sub_le_sub_left hx.1 _)
  have hx0 : 0 ≤ (x - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc) :=
    div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have hx1 : (x - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc) ≤ 1 :=
    (div_le_one hpos).mpr (sub_le_sub_right hx.2 _)
  by_cases hjk : j = k.castSucc
  · subst hjk; simp only [Fin.ne_of_lt k.castSucc_lt_succ, ↓reduceIte, add_zero]; unfold hatBasis
    split_ifs with h0 h19
    · have hk0 : k.1 = 0 := by omega
      rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]),
        show k.succ = 1 from Fin.ext (by simp [hk0])] at hy0 hy1 ⊢
      rw [min_eq_right hy1, max_eq_right hy0]
    · exfalso; omega
    · dsimp only
      have hleft_ge : 1 ≤ (x - knotR ⟨k.castSucc.1 - 1, by omega⟩) /
          (knotR k.castSucc - knotR ⟨k.castSucc.1 - 1, by omega⟩) :=
        (one_le_div (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (by omega))))).mpr
          (sub_le_sub_right hx.1 _)
      rw [show (⟨k.castSucc.1 + 1, by omega⟩ : Fin 20) = k.succ from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]),
        min_eq_right (hy1.trans hleft_ge), max_eq_right hy0]
  · by_cases hjs : j = k.succ
    · subst hjs
      simp only [(Fin.ne_of_lt k.castSucc_lt_succ).symm, ↓reduceIte, zero_add]; unfold hatBasis
      split_ifs with h0 h19
      · exfalso; omega
      · rw [show k.castSucc = 18 from Fin.ext (by simp; omega),
          show k.succ = 19 from Fin.ext (by simp; omega)] at hx0 hx1 ⊢
        rw [min_eq_right hx1, max_eq_right hx0]
      · dsimp only
        have hright_ge : 1 ≤ (knotR ⟨k.succ.1 + 1, by omega⟩ - x) /
            (knotR ⟨k.succ.1 + 1, by omega⟩ - knotR k.succ) :=
          (one_le_div (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (by omega))))).mpr
            (sub_le_sub_left hx.2 _)
        rw [show (⟨k.succ.1 - 1, by omega⟩ : Fin 20) = k.castSucc from
            Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
          min_eq_left (hx1.trans hright_ge), max_eq_right hx0]
    · simp only [hjk, hjs, ↓reduceIte, add_zero]; unfold hatBasis
      have h1 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext (by simp [h]))
      have h2 : j.1 ≠ k.1 + 1 := fun h ↦ hjs (Fin.ext (by simp [h]))
      have hj_lt := j.isLt
      rcases lt_or_gt_of_ne h1 with hlt_j | hgt_j
      · split_ifs with h0 h19
        · exact max_zero_min_right_nonpos (sub_nonpos.mpr ((strictMono_knotR.monotone
            (Fin.le_def.mpr (by simp only [Fin.val_one, hkc]; omega))).trans hx.1))
            (sub_pos.mpr (strictMono_knotR (by decide)))
        · exfalso; omega
        · exact max_zero_min_right_nonpos (sub_nonpos.mpr ((strictMono_knotR.monotone
            (Fin.le_def.mpr (by simp only [hkc]; omega) :
              (⟨j.1 + 1, by omega⟩ : Fin 20) ≤ k.castSucc)).trans hx.1))
            (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))))
      · split_ifs with h0 h19
        · exfalso; omega
        · exact max_zero_min_right_nonpos (sub_nonpos.mpr (hx.2.trans (strictMono_knotR.monotone
            (Fin.le_def.mpr (by simp only [hks]; change k.1 + 1 ≤ 18; omega) : k.succ ≤ 18))))
            (sub_pos.mpr (strictMono_knotR (by decide)))
        · exact max_zero_min_left_nonpos (sub_nonpos.mpr (hx.2.trans (strictMono_knotR.monotone
            (Fin.le_def.mpr (by simp only [hks]; omega) :
              k.succ ≤ (⟨j.1 - 1, by omega⟩ : Fin 20)))))
            (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (by omega))))

private lemma hatBasis_le_zero (j : Fin 20) {x : ℝ} (hx : x ≤ 0) :
    hatBasis j x = if j = 0 then 1 else 0 := by
  have hx0 : x ≤ knotR 0 := hx.trans_eq knotR_zero.symm
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl, hatBasis, dite_eq_left (by decide : (0 : Fin 20).1 = (0 : ℕ))]
    have hden : 0 < knotR 1 - knotR 0 := sub_pos.mpr (strictMono_knotR (by decide))
    rw [min_eq_left ((one_le_div hden).mpr (sub_le_sub_left hx0 _)), max_eq_right zero_le_one]
  · have hj0_val : j.1 ≠ 0 := Fin.val_ne_of_ne hj0; have hj_lt := j.isLt
    rw [ite_eq_right hj0, hatBasis, dite_eq_right hj0_val]
    split_ifs with h19
    · exact max_zero_min_right_nonpos (sub_nonpos.mpr (hx0.trans (strictMono_knotR.monotone
        (Fin.zero_le 18)))) (sub_pos.mpr (strictMono_knotR (by decide)))
    · exact max_zero_min_left_nonpos (sub_nonpos.mpr (hx0.trans (strictMono_knotR.monotone
        (Fin.zero_le _)))) (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (by omega))))

private lemma hatBasis_ge_one (j : Fin 20) {x : ℝ} (hx : 1 ≤ x) :
    hatBasis j x = if j = 19 then 1 else 0 := by
  have hx19 : knotR 19 ≤ x := knotR_last.le.trans hx
  by_cases hj19 : j = 19
  · subst hj19
    rw [ite_eq_left rfl, hatBasis, dite_eq_right (by decide : (19 : Fin 20).1 ≠ (0 : ℕ)),
      dite_eq_left (by decide : (19 : Fin 20).1 = (19 : ℕ))]
    have hden : 0 < knotR 19 - knotR 18 := sub_pos.mpr (strictMono_knotR (by decide))
    rw [min_eq_left ((one_le_div hden).mpr (sub_le_sub_right hx19 _)), max_eq_right zero_le_one]
  · have hj19_val : j.1 ≠ 19 := Fin.val_ne_of_ne hj19; have hj_lt := j.isLt
    rw [ite_eq_right hj19, hatBasis]
    split_ifs with hj0
    · exact max_zero_min_right_nonpos (sub_nonpos.mpr ((strictMono_knotR.monotone
        (by decide : (1 : Fin 20) ≤ 19)).trans hx19)) (sub_pos.mpr (strictMono_knotR (by decide)))
    · exact max_zero_min_right_nonpos (sub_nonpos.mpr ((strictMono_knotR.monotone
        (Fin.le_last _)).trans hx19))
        (sub_pos.mpr (strictMono_knotR (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))))

/-- Piecewise-linear evaluation of a 20-knot vector `v : Fin 20 → ℝ` at `x : ℝ`, constant `v 0` on
`(-∞, 0]`, affine on each segment `[knotR k.castSucc, knotR k.succ]`, and constant `v 19` on
`[1, ∞)`. -/
noncomputable def pwlEval (v : Fin 20 → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 20, hatBasis j x * v j

/-- Definitional unfolding lemma for `pwlEval`. -/
theorem pwlEval_def (v : Fin 20 → ℝ) (x : ℝ) :
    pwlEval v x = ∑ j : Fin 20, hatBasis j x * v j := rfl

private lemma exists_knot_Icc_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin 19, x ∈ Set.Icc (knotR k.castSucc) (knotR k.succ) := by
  have haux : ∀ m : ℕ, (hm : m < 20) → x ≤ knotR ⟨m, hm⟩ →
      m = 0 ∨ ∃ k : Fin 19, x ∈ Set.Icc (knotR k.castSucc) (knotR k.succ) := by
    intro m; induction m with
    | zero => intro _ _; exact Or.inl rfl
    | succ m ih =>
      intro hm hxm
      have hm20 : m < 20 := by omega
      rcases le_total x (knotR ⟨m, hm20⟩) with hle | hge
      · rcases ih hm20 hle with hm0 | ⟨k, hk⟩
        · subst hm0
          have h01 : x ≤ knotR 1 :=
            hle.trans (strictMono_knotR.monotone (Fin.mk_le_mk.mpr (by omega)))
          have h00 : knotR (0 : Fin 19).castSucc ≤ x := by
            have hzero : (0 : Fin 19).castSucc = 0 := rfl
            rw [hzero, knotR_zero]; exact hx.1
          exact Or.inr ⟨0, h00, h01⟩
        · exact Or.inr ⟨k, hk⟩
      · exact Or.inr ⟨⟨m, by omega⟩, ⟨hge, hxm⟩⟩
  rcases haux 19 (by omega) (hx.2.trans_eq knotR_last.symm) with h0 | hex
  · omega
  · exact hex

private lemma pwlEval_on_knot_Icc (v : Fin 20 → ℝ) (k : Fin 19) {x : ℝ}
    (hx : x ∈ Set.Icc (knotR k.castSucc) (knotR k.succ)) :
    pwlEval v x = ((knotR k.succ - x) / (knotR k.succ - knotR k.castSucc)) * v k.castSucc +
      ((x - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc)) * v k.succ := by
  rw [pwlEval_def]
  simp only [hatBasis_on_knot_Icc k hx, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pwlEval_le_zero (v : Fin 20 → ℝ) {x : ℝ} (hx : x ≤ 0) : pwlEval v x = v 0 := by
  rw [pwlEval_def]
  simp only [hatBasis_le_zero _ hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma pwlEval_ge_one (v : Fin 20 → ℝ) {x : ℝ} (hx : 1 ≤ x) : pwlEval v x = v 19 := by
  rw [pwlEval_def]
  simp only [hatBasis_ge_one _ hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Evaluation of `pwlEval v` at each knot `knotR i` recovers `v i`. -/
@[simp] theorem pwlEval_knot (v : Fin 20 → ℝ) (i : Fin 20) : pwlEval v (knotR i) = v i := by
  rcases eq_or_ne i 19 with rfl | hi19
  · exact pwlEval_ge_one v knotR_last.ge
  · have hi_lt : i.1 < 19 := by have := i.isLt; have := Fin.val_ne_of_ne hi19; omega
    let k : Fin 19 := ⟨i.1, hi_lt⟩; have hkc : k.castSucc = i := Fin.ext rfl
    have hlt : knotR i < knotR k.succ := strictMono_knotR (hkc ▸ k.castSucc_lt_succ)
    rw [pwlEval_on_knot_Icc v k ⟨hkc ▸ le_rfl, hlt.le⟩, hkc]
    have hne : knotR k.succ - knotR i ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [hne]; ring

/-- Continuity of `pwlEval v` on all of `ℝ`. -/
theorem pwlEval_continuous (v : Fin 20 → ℝ) : Continuous (pwlEval v) := by
  unfold pwlEval; refine Finset.univ.induction_on continuous_const fun j s hj hs ↦ ?_
  simp_rw [Finset.sum_insert hj]; exact ((hatBasis_continuous j).mul continuous_const).add hs

/-- Pointwise nonnegativity of `pwlEval v` when `v` has nonnegative entries. -/
theorem pwlEval_nonneg_of_vec_nonneg {v : Fin 20 → ℝ} (hv : ∀ i : Fin 20, 0 ≤ v i) (x : ℝ) :
    0 ≤ pwlEval v x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hatBasis_nonneg j x) (hv j)

/-- Pointwise monotonicity of `pwlEval` in the knot-value vector. -/
theorem pwlEval_le_pwlEval {u v : Fin 20 → ℝ} (huv : ∀ i : Fin 20, u i ≤ v i) (x : ℝ) :
    pwlEval u x ≤ pwlEval v x :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hatBasis_nonneg j x)

/-- Additivity of `pwlEval` in the knot-value vector. -/
theorem pwlEval_add (u v : Fin 20 → ℝ) (x : ℝ) :
    pwlEval (u + v) x = pwlEval u x + pwlEval v x := by
  simp only [pwlEval_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pwlEval` in the knot-value vector. -/
theorem pwlEval_smul (c : ℝ) (v : Fin 20 → ℝ) (x : ℝ) :
    pwlEval (c • v) x = c * pwlEval v x := by
  simp only [pwlEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Constant vector evaluation `pwlEval (fun _ ↦ c) x = c` for all `x : ℝ`. -/
@[simp] theorem pwlEval_const (c x : ℝ) : pwlEval (fun _ ↦ c) x = c := by
  rcases le_total x 0 with hx0 | hx0
  · exact pwlEval_le_zero _ hx0
  · rcases le_total x 1 with hx1 | hx1
    · obtain ⟨k, hkx⟩ := exists_knot_Icc_of_mem_Icc ⟨hx0, hx1⟩
      rw [pwlEval_on_knot_Icc _ k hkx]
      have hne : knotR k.succ - knotR k.castSucc ≠ 0 :=
        sub_ne_zero.mpr (strictMono_knotR k.castSucc_lt_succ).ne'
      field_simp [hne]; ring
    · exact pwlEval_ge_one _ hx1

/-- Spatial monotonicity of `pwlEval v` when the knot vector `v` is monotone. -/
theorem pwlEval_mono_of_vec_mono {v : Fin 20 → ℝ} (hv : Monotone v) : Monotone (pwlEval v) := by
  have hseg : ∀ k : Fin 19, MonotoneOn (pwlEval v) (Set.Icc (knotR k.castSucc) (knotR k.succ)) :=
    fun k x hx y hy hxy ↦ by
      rw [pwlEval_on_knot_Icc v k hx, pwlEval_on_knot_Icc v k hy]
      have hden : 0 < knotR k.succ - knotR k.castSucc :=
        sub_pos.mpr (strictMono_knotR k.castSucc_lt_succ)
      rw [← sub_nonneg, show ((knotR k.succ - y) / (knotR k.succ - knotR k.castSucc) *
            v k.castSucc + (y - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc) * v k.succ) -
          ((knotR k.succ - x) / (knotR k.succ - knotR k.castSucc) * v k.castSucc +
          (x - knotR k.castSucc) / (knotR k.succ - knotR k.castSucc) * v k.succ) =
          ((y - x) / (knotR k.succ - knotR k.castSucc)) * (v k.succ - v k.castSucc) from by
            field_simp [hden.ne']; ring]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hxy) hden.le)
        (sub_nonneg.mpr (hv k.castSucc_lt_succ.le))
  have hIcc : MonotoneOn (pwlEval v) (Set.Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    obtain ⟨kx, hkx⟩ := exists_knot_Icc_of_mem_Icc hx
    obtain ⟨ky, hky⟩ := exists_knot_Icc_of_mem_Icc hy
    rcases lt_trichotomy kx ky with hlt | rfl | hgt
    · calc pwlEval v x ≤ pwlEval v (knotR kx.succ) :=
          hseg kx hkx ⟨(strictMono_knotR kx.castSucc_lt_succ).le, le_rfl⟩ hkx.2
        _ = v kx.succ := pwlEval_knot v kx.succ
        _ ≤ v ky.castSucc := hv (Fin.le_def.mpr (by
            simpa only [Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt hlt))
        _ = pwlEval v (knotR ky.castSucc) := (pwlEval_knot v ky.castSucc).symm
        _ ≤ pwlEval v y := hseg ky ⟨le_rfl, (strictMono_knotR ky.castSucc_lt_succ).le⟩ hky hky.1
    · exact hseg kx hkx hky hxy
    · exact (le_antisymm hxy (hky.2.trans ((strictMono_knotR.monotone (Fin.le_def.mpr (by
        simpa only [Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt hgt))).trans hkx.1))) ▸
        le_rfl
  intro x y hxy
  have hclamp : ∀ z : ℝ, pwlEval v z = pwlEval v (max 0 (min 1 z)) := fun z ↦ by
    rcases le_total z 0 with hz0 | hz0
    · rw [pwlEval_le_zero v hz0, max_eq_left ((min_le_right _ _).trans hz0), ← knotR_zero,
        pwlEval_knot]
    · rcases le_total z 1 with hz1 | hz1
      · rw [min_eq_right hz1, max_eq_right hz0]
      · rw [pwlEval_ge_one v hz1, min_eq_left hz1, max_eq_right zero_le_one, ← knotR_last,
          pwlEval_knot]
  rw [hclamp x, hclamp y]
  exact hIcc ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    (max_le_max le_rfl (min_le_min le_rfl hxy))

/-- Integral-convexity majorization for `lightningOp eps0`: if `f` is monotone on `[0, 1]` and
integrable on `[0, 1]`, and `lightningOp eps0 f` is bounded by `v` at all 20 knots, then
`lightningOp eps0 f x ≤ pwlEval v x` on all of `[0, 1]`. -/
theorem lightningOp_le_pwlEval {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    {v : Fin 20 → ℝ} (hv : ∀ i : Fin 20, lightningOp eps0 f (knotR i) ≤ v i)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp eps0 f x ≤ pwlEval v x := by
  obtain ⟨k, hkx⟩ := exists_knot_Icc_of_mem_Icc hx
  let a := knotR k.castSucc; let b := knotR k.succ
  have hden : 0 < b - a := sub_pos.mpr (strictMono_knotR k.castSucc_lt_succ)
  have ha_mem := knotR_mem_Icc k.castSucc; have hb_mem := knotR_mem_Icc k.succ
  rw [pwlEval_on_knot_Icc v k hkx]
  by_cases hk18 : k.1 = 18
  · have hka : k.castSucc = 18 := Fin.ext hk18
    have hkb : k.succ = 19 := Fin.ext (by simp [Fin.val_succ, hk18])
    have hx18 : 1 - eps0 ≤ x := by simpa [a, hka] using hkx.1
    have hmin_x : min (x + eps0) 1 = 1 := min_eq_right (by linarith)
    have hmin_a : min (a + eps0) 1 = 1 := by simp [a, hka]
    have hmin_b : min (b + eps0) 1 = 1 := by simp [b, hkb, eps0_nonneg]
    have hva : lightningOp eps0 f x ≤ v k.castSucc :=
      (by simp only [lightningOp_def, hmin_x, hmin_a] :
        lightningOp eps0 f x = lightningOp eps0 f a) ▸ hv k.castSucc
    have hvb : lightningOp eps0 f x ≤ v k.succ :=
      (by simp only [lightningOp_def, hmin_x, hmin_b] :
        lightningOp eps0 f x = lightningOp eps0 f b) ▸ hv k.succ
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hden.ne']; ring
    calc lightningOp eps0 f x
        = ((b - x) / (b - a)) * lightningOp eps0 f x +
            ((x - a) / (b - a)) * lightningOp eps0 f x := by rw [← add_mul, hsum, one_mul]
      _ ≤ ((b - x) / (b - a)) * v k.castSucc + ((x - a) / (b - a)) * v k.succ :=
          add_le_add (mul_le_mul_of_nonneg_left hva (div_nonneg (sub_nonneg.mpr hkx.2) hden.le))
            (mul_le_mul_of_nonneg_left hvb (div_nonneg (sub_nonneg.mpr hkx.1) hden.le))
  · have hks_le : k.succ ≤ 18 := Fin.le_def.mpr (by
      have hk_lt := k.isLt; have h18 : (18 : Fin 20).1 = 18 := rfl
      simp only [Fin.val_succ, h18]; omega)
    have hb_le18 : b ≤ 1 - eps0 := by simpa [b] using strictMono_knotR.monotone hks_le
    have heps : 0 ≤ eps0 := eps0_nonneg
    have hmin_a : min (a + eps0) 1 = a + eps0 := min_eq_left (by linarith)
    have hmin_x : min (x + eps0) 1 = x + eps0 := min_eq_left (by linarith [hkx.2])
    have hmin_b : min (b + eps0) 1 = b + eps0 := min_eq_left (by linarith)
    have hae : a + eps0 ∈ Set.Icc (0 : ℝ) 1 := ⟨add_nonneg ha_mem.1 heps, by linarith⟩
    have hxe : x + eps0 ∈ Set.Icc (0 : ℝ) 1 := ⟨add_nonneg hx.1 heps, by linarith [hkx.2]⟩
    have hbe : b + eps0 ∈ Set.Icc (0 : ℝ) 1 := ⟨add_nonneg hb_mem.1 heps, by linarith⟩
    have hI₁ : lightningOp eps0 f x - lightningOp eps0 f a ≤ (x - a) * f (x + eps0) := by
      rw [lightningOp_def, lightningOp_def, hmin_x, hmin_a,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_sub_of_Icc hf_int ⟨le_rfl, zero_le_one⟩ hxe)
          (intervalIntegrable_sub_of_Icc hf_int ⟨le_rfl, zero_le_one⟩ hae)]
      have hsub : x + eps0 - (a + eps0) = x - a := by ring
      simpa [intervalIntegral.integral_const, smul_eq_mul, hsub] using
        intervalIntegral.integral_mono_on (add_le_add hkx.1 le_rfl)
          (intervalIntegrable_sub_of_Icc hf_int hae hxe)
          (intervalIntegrable_const (c := f (x + eps0))) fun t ht ↦
            hf_mono ⟨hae.1.trans ht.1, ht.2.trans hxe.2⟩ hxe ht.2
    have hI₂ : (b - x) * f (x + eps0) ≤ lightningOp eps0 f b - lightningOp eps0 f x := by
      rw [lightningOp_def, lightningOp_def, hmin_b, hmin_x,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_sub_of_Icc hf_int ⟨le_rfl, zero_le_one⟩ hbe)
          (intervalIntegrable_sub_of_Icc hf_int ⟨le_rfl, zero_le_one⟩ hxe)]
      have hsub : b + eps0 - (x + eps0) = b - x := by ring
      simpa [intervalIntegral.integral_const, smul_eq_mul, hsub] using
        intervalIntegral.integral_mono_on (add_le_add hkx.2 le_rfl)
          (intervalIntegrable_const (c := f (x + eps0)))
          (intervalIntegrable_sub_of_Icc hf_int hxe hbe) fun t ht ↦
            hf_mono hxe ⟨hxe.1.trans ht.1, ht.2.trans hbe.2⟩ ht.1
    have hmul1 := mul_le_mul_of_nonneg_left hI₁ (sub_nonneg.mpr hkx.2)
    have hmul2 := mul_le_mul_of_nonneg_left hI₂ (sub_nonneg.mpr hkx.1)
    have hcomb_v : lightningOp eps0 f x * (b - a) ≤
        (b - x) * v k.castSucc + (x - a) * v k.succ := by
      have hle := add_le_add
        (mul_le_mul_of_nonneg_left (hv k.castSucc) (sub_nonneg.mpr hkx.2))
        (mul_le_mul_of_nonneg_left (hv k.succ) (sub_nonneg.mpr hkx.1))
      linarith
    calc lightningOp eps0 f x ≤ ((b - x) * v k.castSucc + (x - a) * v k.succ) / (b - a) :=
          (le_div_iff₀ hden).mpr hcomb_v
      _ = (b - x) / (b - a) * v k.castSucc + (x - a) / (b - a) * v k.succ := by
          field_simp [hden.ne']

/-- Integral-convexity majorization for `cutStepOp eps0 thresh`: if `f` is nonnegative, monotone
on `[0, 1]`, and integrable on `[0, 1]`, and `cutStepOp eps0 thresh f` is bounded by `v` at all
20 knots, then `cutStepOp eps0 thresh f x ≤ pwlEval v x` on all of `[0, 1]`. -/
theorem cutStepOp_le_pwlEval (thresh : ℝ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1)) (hf_int : IntervalIntegrable f volume 0 1)
    {v : Fin 20 → ℝ} (hv : ∀ i : Fin 20, cutStepOp eps0 thresh f (knotR i) ≤ v i)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cutStepOp eps0 thresh f x ≤ pwlEval v x := by
  refine lightningOp_le_pwlEval (fun s hs t ht hst ↦ ?_)
    (intervalIntegrable_indicator_Ici hf_int thresh) hv hx
  by_cases hs_mem : thresh ≤ s
  · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hs_mem),
      Set.indicator_of_mem (Set.mem_Ici.mpr (hs_mem.trans hst))]; exact hf_mono hs ht hst
  · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_not_ge hs_mem))]
    exact Set.indicator_nonneg (fun _ _ ↦ hf_nonneg t ht) t

/-! ### 3. Exact Rational Quadrature and Matrix Majorization -/

/-- Exact rational integral of the `j`-th hat basis function over the intersection of `[lo, hi]`
with segment `[knotQ k.castSucc, knotQ k.succ]`. -/
def segBasisIntegralQ (lo hi : ℚ) (k : Fin 19) (j : Fin 20) : ℚ :=
  let a := knotQ k.castSucc
  let b := knotQ k.succ
  let u := max a lo
  let v := min b hi
  if u < v then
    let c1 := ((v - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a))
    let c0 := (v - u) - c1
    (if j = k.castSucc then c0 else 0) + (if j = k.succ then c1 else 0)
  else 0

/-- Definitional unfolding lemma for `segBasisIntegralQ`. -/
theorem segBasisIntegralQ_def (lo hi : ℚ) (k : Fin 19) (j : Fin 20) :
    segBasisIntegralQ lo hi k j =
      if max (knotQ k.castSucc) lo < min (knotQ k.succ) hi then
        let c1 := ((min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 -
          (max (knotQ k.castSucc) lo - knotQ k.castSucc) ^ 2) /
          (2 * (knotQ k.succ - knotQ k.castSucc))
        (if j = k.castSucc then (min (knotQ k.succ) hi - max (knotQ k.castSucc) lo) - c1 else 0) +
          (if j = k.succ then c1 else 0)
      else 0 := rfl

/-- Exact rational integral of the `j`-th hat basis function over `[lo, hi]`. -/
def integralRowQ (lo hi : ℚ) (j : Fin 20) : ℚ :=
  ∑ k : Fin 19, segBasisIntegralQ lo hi k j

/-- Definitional unfolding lemma for `integralRowQ`. -/
theorem integralRowQ_def (lo hi : ℚ) (j : Fin 20) :
    integralRowQ lo hi j = ∑ k : Fin 19, segBasisIntegralQ lo hi k j := rfl

private lemma segBasisIntegralQ_c0_eq {a b u v : ℚ} (hba : a < b) :
    (v - u) - ((v - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a)) =
      ((b - u) ^ 2 - (b - v) ^ 2) / (2 * (b - a)) := by
  have hne : (2 : ℚ) * (b - a) ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma segBasisIntegralQ_nonneg (lo hi : ℚ) (k : Fin 19) (j : Fin 20) :
    0 ≤ segBasisIntegralQ lo hi k j := by
  unfold segBasisIntegralQ; dsimp only
  by_cases huv : max (knotQ k.castSucc) lo < min (knotQ k.succ) hi
  · rw [ite_eq_left huv]
    have hlt := strictMono_knotQ k.castSucc_lt_succ
    have hden : 0 < 2 * (knotQ k.succ - knotQ k.castSucc) := by linarith
    have hc1 : 0 ≤ ((min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 -
        (max (knotQ k.castSucc) lo - knotQ k.castSucc) ^ 2) /
        (2 * (knotQ k.succ - knotQ k.castSucc)) := by
      have hsq : (max (knotQ k.castSucc) lo - knotQ k.castSucc) ^ 2 ≤
          (min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _)) (sub_le_sub_right huv.le _) 2
      exact div_nonneg (sub_nonneg.mpr hsq) hden.le
    have hc0 : 0 ≤ (min (knotQ k.succ) hi - max (knotQ k.castSucc) lo) -
        ((min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 -
          (max (knotQ k.castSucc) lo - knotQ k.castSucc) ^ 2) /
          (2 * (knotQ k.succ - knotQ k.castSucc)) := by
      rw [segBasisIntegralQ_c0_eq hlt]
      have hsq : (knotQ k.succ - min (knotQ k.succ) hi) ^ 2 ≤
          (knotQ k.succ - max (knotQ k.castSucc) lo) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) (sub_le_sub_left huv.le _) 2
      exact div_nonneg (sub_nonneg.mpr hsq) hden.le
    split_ifs <;> linarith
  · rw [ite_eq_right huv]

private lemma integralRowQ_nonneg (lo hi : ℚ) (j : Fin 20) : 0 ≤ integralRowQ lo hi j :=
  Finset.sum_nonneg fun k _ ↦ segBasisIntegralQ_nonneg lo hi k j

private lemma segBasisIntegralQ_antitone_lo {lo₁ lo₂ hi : ℚ} (hlo : lo₁ ≤ lo₂)
    (k : Fin 19) (j : Fin 20) : segBasisIntegralQ lo₂ hi k j ≤ segBasisIntegralQ lo₁ hi k j := by
  by_cases huv2 : max (knotQ k.castSucc) lo₂ < min (knotQ k.succ) hi
  · have hle_u : max (knotQ k.castSucc) lo₁ ≤ max (knotQ k.castSucc) lo₂ := max_le_max le_rfl hlo
    have huv1 : max (knotQ k.castSucc) lo₁ < min (knotQ k.succ) hi := hle_u.trans_lt huv2
    have hlt := strictMono_knotQ k.castSucc_lt_succ
    have hden : 0 < 2 * (knotQ k.succ - knotQ k.castSucc) := by linarith
    have hc1_le : ((min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 -
        (max (knotQ k.castSucc) lo₂ - knotQ k.castSucc) ^ 2) /
        (2 * (knotQ k.succ - knotQ k.castSucc)) ≤
        ((min (knotQ k.succ) hi - knotQ k.castSucc) ^ 2 -
          (max (knotQ k.castSucc) lo₁ - knotQ k.castSucc) ^ 2) /
          (2 * (knotQ k.succ - knotQ k.castSucc)) := div_le_div_of_nonneg_right (sub_le_sub_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _)) (sub_le_sub_right hle_u _) 2) _) hden.le
    have hc0_le : ((knotQ k.succ - max (knotQ k.castSucc) lo₂) ^ 2 -
        (knotQ k.succ - min (knotQ k.succ) hi) ^ 2) / (2 * (knotQ k.succ - knotQ k.castSucc)) ≤
        ((knotQ k.succ - max (knotQ k.castSucc) lo₁) ^ 2 -
          (knotQ k.succ - min (knotQ k.succ) hi) ^ 2) / (2 * (knotQ k.succ - knotQ k.castSucc)) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀
        (sub_nonneg.mpr (huv2.le.trans (min_le_left _ _))) (sub_le_sub_left hle_u _) 2) _) hden.le
    unfold segBasisIntegralQ; dsimp only
    rw [ite_eq_left huv2, ite_eq_left huv1, segBasisIntegralQ_c0_eq hlt,
      segBasisIntegralQ_c0_eq hlt]
    split_ifs <;> linarith
  · have h0 : segBasisIntegralQ lo₂ hi k j = 0 := by
      unfold segBasisIntegralQ; dsimp only; exact ite_eq_right huv2
    rw [h0]; exact segBasisIntegralQ_nonneg lo₁ hi k j

private lemma integralRowQ_antitone_lo {lo₁ lo₂ hi : ℚ} (hlo : lo₁ ≤ lo₂) (j : Fin 20) :
    integralRowQ lo₂ hi j ≤ integralRowQ lo₁ hi j := by
  rw [integralRowQ_def, integralRowQ_def]
  exact Finset.sum_le_sum fun k _ ↦ segBasisIntegralQ_antitone_lo hlo k j

/-- Exact rational quadrature formula for `pwlEval v` over `[(lo : ℝ), (hi : ℝ)]` whenever
`0 ≤ lo ≤ hi ≤ 1`. -/
theorem integral_pwlEval_eq_dotProduct {lo hi : ℚ} (h0 : 0 ≤ lo) (hlohi : lo ≤ hi) (h1 : hi ≤ 1)
    (v : Fin 20 → ℝ) :
    ∫ t in (lo : ℝ)..(hi : ℝ), pwlEval v t = ∑ j : Fin 20, (integralRowQ lo hi j : ℝ) * v j := by
  have hsum_v : ∫ t in (lo : ℝ)..(hi : ℝ), pwlEval v t =
      ∑ j : Fin 20, (∫ t in (lo : ℝ)..(hi : ℝ), hatBasis j t) * v j := by
    simp_rw [pwlEval_def]; rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const (v j) (hatBasis j)
    · intro j _; exact ((hatBasis_continuous j).mul continuous_const).intervalIntegrable _ _
  rw [hsum_v]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  let p : ℕ → ℝ := fun m ↦
    if hm : m < 20 then max (lo : ℝ) (min (hi : ℝ) (knotR ⟨m, hm⟩)) else (hi : ℝ)
  have hp0 : p 0 = (lo : ℝ) := by
    simp only [p, Nat.zero_lt_succ, ↓reduceDIte, show knotR ⟨0, by decide⟩ = 0 from knotR_zero]
    rw [min_eq_right (Rat.cast_nonneg.mpr (h0.trans hlohi)), max_eq_left (Rat.cast_nonneg.mpr h0)]
  have hp19 : p 19 = (hi : ℝ) := by
    simp only [p, show (19 : ℕ) < 20 by decide, ↓reduceDIte,
      show knotR ⟨19, by decide⟩ = 1 from knotR_last]
    rw [min_eq_left (by exact_mod_cast h1 : (hi : ℝ) ≤ 1),
      max_eq_right ((Rat.cast_le (K := ℝ)).mpr hlohi)]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := hatBasis j) (μ := volume)
    (a := p) (n := 19) fun k _ ↦ (hatBasis_continuous j).intervalIntegrable _ _
  rw [hp0, hp19] at hadj
  rw [← hadj, ← Fin.sum_univ_eq_sum_range (fun m ↦ ∫ t in p m..p (m + 1), hatBasis j t) 19,
    integralRowQ_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let a := knotR k.castSucc; let b := knotR k.succ; let u := max a (lo : ℝ); let w := min b (hi : ℝ)
  have hk_lt : k.1 < 19 := k.isLt; have hab : a < b := strictMono_knotR k.castSucc_lt_succ
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlt_iff : max (knotQ k.castSucc) lo < min (knotQ k.succ) hi ↔ u < w := by
    rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl
  have h_eq_uv : (segBasisIntegralQ lo hi k j : ℝ) = if u < w then
      (if j = k.castSucc then (w - u) - ((w - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a)) else 0) +
      (if j = k.succ then ((w - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a)) else 0) else 0 := by
    unfold segBasisIntegralQ; dsimp only
    by_cases hlt : max (knotQ k.castSucc) lo < min (knotQ k.succ) hi
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.mp hlt)]; split_ifs <;> push_cast <;> rfl
    · rw [ite_eq_right hlt, Rat.cast_zero, ite_eq_right (fun h ↦ hlt (hlt_iff.mpr h))]
  change ∫ t in p k.1..p (k.1 + 1), hatBasis j t = _
  rw [h_eq_uv, show p k.1 = max (lo : ℝ) (min (hi : ℝ) a) from by
      simp only [p, show k.1 < 20 by omega, ↓reduceDIte]; rfl,
    show p (k.1 + 1) = max (lo : ℝ) (min (hi : ℝ) b) from by
      simp only [p, show k.1 + 1 < 20 by omega, ↓reduceDIte]; rfl]
  have hlo_hi : (lo : ℝ) ≤ (hi : ℝ) := (Rat.cast_le (K := ℝ)).mpr hlohi
  by_cases huw : u < w
  · rw [ite_eq_left huw]
    rw [min_eq_right ((le_max_left a (lo : ℝ)).trans_lt (huw.trans_le (min_le_right b _))).le,
      max_comm (lo : ℝ) a, min_comm (hi : ℝ) b, max_eq_right (le_min
        ((le_max_right a (lo : ℝ)).trans_lt (huw.trans_le (min_le_left b _))).le hlo_hi)]
    have hint_c1 : IntervalIntegrable (fun t ↦ (t - a) / (b - a)) volume u w :=
      ((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _
    have hint_c0 : IntervalIntegrable (fun t ↦ (b - t) / (b - a)) volume u w :=
      ((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _
    have hc1_int : ∫ t in u..w, (t - a) / (b - a) =
        ((w - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a)) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun z ↦ z) a,
        integral_id, div_div, mul_comm 2 (b - a)]
    have hc0_int : ∫ t in u..w, (b - t) / (b - a) =
        (w - u) - ((w - a) ^ 2 - (u - a) ^ 2) / (2 * (b - a)) := by
      rw [show (fun t ↦ (b - t) / (b - a)) = fun t ↦ (1 : ℝ) - (t - a) / (b - a) from by
          ext t; field_simp [hba_ne]; ring,
        intervalIntegral.integral_sub intervalIntegrable_const hint_c1,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, hc1_int]
    rw [intervalIntegral.integral_congr_Ioo_of_le huw.le fun t ht ↦ hatBasis_on_knot_Icc k
        ⟨(le_max_left a _).trans ht.1.le, ht.2.le.trans (min_le_left b _)⟩ j,
      intervalIntegral.integral_add
        (by split_ifs <;> [exact hint_c0; exact IntervalIntegrable.zero])
        (by split_ifs <;> [exact hint_c1; exact IntervalIntegrable.zero])]
    dsimp only [a, b] at hc0_int hc1_int
    split_ifs <;>
      simp only [intervalIntegral.integral_zero, add_zero, zero_add, hc0_int, hc1_int] <;> rfl
  · rw [ite_eq_right huw]
    have hpeq : max (lo : ℝ) (min (hi : ℝ) a) = max (lo : ℝ) (min (hi : ℝ) b) := by
      rcases eq_or_lt_of_le hlo_hi with heq | hlt
      · rw [heq, max_eq_left (min_le_left _ _), max_eq_left (min_le_left _ _)]
      · rcases le_or_gt b (lo : ℝ) with hbl | hlb
        · rw [max_eq_left (min_le_of_right_le (hab.le.trans hbl)),
            max_eq_left (min_le_of_right_le hbl)]
        · rcases le_or_gt (hi : ℝ) a with hha | hah
          · rw [min_eq_left hha, min_eq_left (hha.trans hab.le)]
          · exact absurd (lt_min (max_lt hab hlb) (max_lt hah hlt)) huw
    rw [hpeq, intervalIntegral.integral_same]

/-- Rational one-step quadrature matrix `T1Q` on the 20-knot PWL basis. -/
def T1Q : Matrix (Fin 20) (Fin 20) ℚ :=
  Matrix.of fun i j ↦ integralRowQ 0 (min (knotQ i + eps0Q) 1) j

/-- Entry evaluation lemma for `T1Q`. -/
theorem T1Q_apply (i j : Fin 20) : T1Q i j = integralRowQ 0 (min (knotQ i + eps0Q) 1) j := rfl

/-- Rational cut quadrature matrix `cutMatQ thresh` on the 20-knot PWL basis. -/
def cutMatQ (thresh : ℚ) : Matrix (Fin 20) (Fin 20) ℚ :=
  Matrix.of fun i j ↦
    integralRowQ (min thresh 1) (max (min thresh 1) (min (knotQ i + eps0Q) 1)) j

/-- Entry evaluation lemma for `cutMatQ`. -/
theorem cutMatQ_apply (thresh : ℚ) (i j : Fin 20) :
    cutMatQ thresh i j =
      integralRowQ (min thresh 1) (max (min thresh 1) (min (knotQ i + eps0Q) 1)) j := rfl

/-- Rational 20-knot majorant vector `hVecQ g` for `uturnOp eps0 (pwlEval g)`. -/
def hVecQ (g : Fin 20 → ℚ) (k : Fin 20) : ℚ :=
  if _ : k.1 < 19 then
    let iDom : Fin 20 := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
    (T1Q *ᵥ (T1Q *ᵥ (cutMatQ (knotQ iDom + eps0Q) *ᵥ g))) k
  else 0

/-- Definitional unfolding lemma for `hVecQ`. -/
theorem hVecQ_def (g : Fin 20 → ℚ) (k : Fin 20) :
    hVecQ g k =
      if _ : k.1 < 19 then
        let iDom : Fin 20 := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
        (T1Q *ᵥ (T1Q *ᵥ (cutMatQ (knotQ iDom + eps0Q) *ᵥ g))) k
      else 0 := rfl

private lemma cutMatQ_nonneg (thresh : ℚ) (i j : Fin 20) : 0 ≤ cutMatQ thresh i j :=
  integralRowQ_nonneg _ _ _

private lemma T1Q_nonneg (i j : Fin 20) : 0 ≤ T1Q i j :=
  integralRowQ_nonneg _ _ _

/-- Nonnegativity of `hVecQ g` when `g` is entrywise nonnegative. -/
theorem hVecQ_nonneg {g : Fin 20 → ℚ} (hg : ∀ i, 0 ≤ g i) (k : Fin 20) : 0 ≤ hVecQ g k := by
  by_cases hk : k.1 < 19
  · rw [hVecQ_def, dite_eq_left hk]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (T1Q_nonneg _ _) ?_
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (T1Q_nonneg _ _) ?_
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (cutMatQ_nonneg _ _ _) (hg j)
  · rw [hVecQ_def, dite_eq_right hk]

private lemma cutMatQ_antitone {t₁ t₂ : ℚ} (ht : t₁ ≤ t₂) (i j : Fin 20) :
    cutMatQ t₂ i j ≤ cutMatQ t₁ i j := by
  rw [cutMatQ_apply, cutMatQ_apply]
  have hm : min t₁ 1 ≤ min t₂ 1 := min_le_min ht le_rfl
  set l₁ := min t₁ 1
  set l₂ := min t₂ 1
  set r := min (knotQ i + eps0Q) 1
  rcases le_or_gt r l₂ with hrl₂ | hl₂r
  · have h0 : integralRowQ l₂ (max l₂ r) j = 0 := by
      rw [max_eq_left hrl₂, integralRowQ_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [segBasisIntegralQ_def]
      exact ite_eq_right (not_lt.mpr ((min_le_right _ _).trans (le_max_right _ _)))
    rw [h0]
    exact integralRowQ_nonneg _ _ _
  · rw [max_eq_right hl₂r.le, max_eq_right (hm.trans hl₂r.le)]
    exact integralRowQ_antitone_lo hm j

/-- Majorization of `lightningOp eps0 (pwlEval v)` by the matrix-vector product `T1Q *ᵥ v`. -/
theorem lightningOp_pwlEval_le {v : Fin 20 → ℝ} (hv_mono : Monotone v)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lightningOp eps0 (pwlEval v) x ≤ pwlEval (fun i ↦ ∑ j : Fin 20, (T1Q i j : ℝ) * v j) x := by
  refine lightningOp_le_pwlEval ((pwlEval_mono_of_vec_mono hv_mono).monotoneOn _)
    ((pwlEval_continuous v).intervalIntegrable _ _) (fun i ↦ ?_) hx
  have h0 : (0 : ℚ) ≤ min (knotQ i + eps0Q) 1 :=
    le_min (add_nonneg (knotQ_mem_Icc i).1 eps0Q_nonneg) zero_le_one
  have h1 : min (knotQ i + eps0Q) 1 ≤ 1 := min_le_right _ _
  have hcast : min (knotR i + eps0) 1 = ((min (knotQ i + eps0Q) 1 : ℚ) : ℝ) := by
    push_cast [knotR, eps0Q_cast]; rfl
  rw [lightningOp_def, hcast, ← Rat.cast_zero, integral_pwlEval_eq_dotProduct le_rfl h0 h1 v]
  simp only [T1Q_apply, le_refl]

private lemma lightningOp_pwlEval_knot (v : Fin 20 → ℝ) (i : Fin 20) :
    lightningOp eps0 (pwlEval v) (knotR i) = ∑ j : Fin 20, (T1Q i j : ℝ) * v j := by
  have h0 : (0 : ℚ) ≤ min (knotQ i + eps0Q) 1 :=
    le_min (add_nonneg (knotQ_mem_Icc i).1 eps0Q_nonneg) zero_le_one
  have h1 : min (knotQ i + eps0Q) 1 ≤ 1 := min_le_right _ _
  have hcast : min (knotR i + eps0) 1 = ((min (knotQ i + eps0Q) 1 : ℚ) : ℝ) := by
    push_cast [knotR, eps0Q_cast]; rfl
  rw [lightningOp_def, hcast, ← Rat.cast_zero, integral_pwlEval_eq_dotProduct le_rfl h0 h1 v]
  simp only [T1Q_apply]

/-- Majorization of `uturnOp eps0 (pwlEval g)` by `pwlEval (hVecQ g)`. -/
theorem uturnOp_pwlEval_le {g : Fin 20 → ℚ} (hg_mono : Monotone g) (hg_nonneg : ∀ i, 0 ≤ g i)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uturnOp eps0 (pwlEval (fun i ↦ (g i : ℝ))) x ≤ pwlEval (fun i ↦ (hVecQ g i : ℝ)) x := by
  let gR : Fin 20 → ℝ := fun i ↦ (g i : ℝ)
  have heps : 0 ≤ eps0 := eps0_nonneg
  have hgR_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pwlEval gR t := fun t _ ↦
    pwlEval_nonneg_of_vec_nonneg (fun i ↦ Rat.cast_nonneg.mpr (hg_nonneg i)) t
  have hgR_mono : Monotone (pwlEval gR) :=
    pwlEval_mono_of_vec_mono (fun _ _ hab ↦ (Rat.cast_le (K := ℝ)).mpr (hg_mono hab))
  have hgR_int : IntervalIntegrable (pwlEval gR) volume 0 1 :=
    (pwlEval_continuous gR).intervalIntegrable _ _
  by_cases hx18 : 1 - eps0 ≤ x
  · rw [uturnOp_eq_zero_of_one_le heps (pwlEval gR) hx (by linarith)]
    exact pwlEval_nonneg_of_vec_nonneg (fun i ↦ Rat.cast_nonneg.mpr (hVecQ_nonneg hg_nonneg i)) x
  · obtain ⟨k, hkx⟩ := exists_knot_Icc_of_mem_Icc hx
    have hk18 : k.1 < 18 := by
      by_contra hge
      have hk_eq : k.1 = 18 := by have := k.isLt; omega
      have hk_c : k.castSucc = 18 := Fin.ext hk_eq
      exact hx18 (by simpa [hk_c] using hkx.1 : 1 - eps0 ≤ x)
    let i0 : Fin 20 := k.castSucc; let i1 : Fin 20 := k.succ
    let threshQ : ℚ := knotQ i0 + eps0Q; let thresh : ℝ := (threshQ : ℝ)
    have hth_le : thresh ≤ x + eps0 :=
      (by simp [thresh, threshQ, knotR] : thresh = knotR i0 + eps0) ▸ add_le_add hkx.1 le_rfl
    have hthQ_nonneg : 0 ≤ threshQ := add_nonneg (knotQ_mem_Icc i0).1 eps0Q_nonneg
    have hthQ_le1 : threshQ ≤ 1 := by
      have h18 := strictMono_knotQ.monotone
        (Fin.le_def.mpr (by simp only [i0, Fin.val_castSucc]; omega) : i0 ≤ 18)
      rw [knotQ_18] at h18; linarith
    let F1 := cutStepOp eps0 thresh (pwlEval gR)
    have h_step0 : uturnOp eps0 (pwlEval gR) x ≤ lightningOp eps0 (lightningOp eps0 F1) x :=
      lightningOp_Icc_mono heps
        (intervalIntegrable_lightningOp heps (intervalIntegrable_cutStepOp heps (x + eps0) hgR_int))
        (intervalIntegrable_lightningOp heps (intervalIntegrable_cutStepOp heps thresh hgR_int))
        (fun t₁ ht₁ ↦ lightningOp_Icc_mono heps
          (intervalIntegrable_cutStepOp heps (x + eps0) hgR_int)
          (intervalIntegrable_cutStepOp heps thresh hgR_int)
          (fun t₂ ht₂ ↦ cutStepOp_antitone_thresh heps hth_le hgR_int hgR_nonneg ht₂) ht₁) hx
    let w0Q := cutMatQ threshQ *ᵥ g; let w1Q := T1Q *ᵥ w0Q; let w2Q := T1Q *ᵥ w1Q
    have hF1_knot : ∀ i : Fin 20, F1 (knotR i) ≤ (w0Q i : ℝ) := fun i ↦ by
      have hm := min_add_mem_Icc heps (knotR_mem_Icc i)
      rw [show F1 (knotR i) = cutStepOp eps0 thresh (pwlEval gR) (knotR i) from rfl,
        cutStepOp_def, cutStepOp_eq_intervalIntegral hgR_int (Rat.cast_nonneg.mpr hthQ_nonneg)
        hm.1 hm.2, show min (knotR i + eps0) 1 = ((min (knotQ i + eps0Q) 1 : ℚ) : ℝ) from by
          push_cast [knotR, eps0Q_cast]; rfl,
        show (w0Q i : ℝ) = ∑ j : Fin 20, (cutMatQ threshQ i j : ℝ) * gR j from by
          simp only [w0Q, Matrix.mulVec, dotProduct, gR]; push_cast; rfl]
      by_cases hcmp : threshQ ≤ min (knotQ i + eps0Q) 1
      · rw [ite_eq_left ((Rat.cast_le (K := ℝ)).mpr hcmp),
          integral_pwlEval_eq_dotProduct hthQ_nonneg hcmp (min_le_right _ _) gR]
        refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [cutMatQ_apply, min_eq_left hthQ_le1, max_eq_right hcmp]
      · rw [ite_eq_right (fun h ↦ hcmp ((Rat.cast_le (K := ℝ)).mp h))]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (cutMatQ_nonneg _ _ _))
          (Rat.cast_nonneg.mpr (hg_nonneg j))
    have hF1_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, F1 t ≤ pwlEval (fun i ↦ (w0Q i : ℝ)) t := fun t ht ↦
      cutStepOp_le_pwlEval thresh hgR_nonneg (hgR_mono.monotoneOn _) hgR_int hF1_knot ht
    have hF1_int := intervalIntegrable_cutStepOp heps thresh hgR_int
    have hF1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F1 t := fun t ht ↦
      cutStepOp_nonneg heps thresh hgR_nonneg ht
    have hF2_knot : ∀ i : Fin 20, lightningOp eps0 F1 (knotR i) ≤ (w1Q i : ℝ) := fun i ↦
      (lightningOp_Icc_mono heps hF1_int ((pwlEval_continuous _).intervalIntegrable _ _)
        hF1_le (knotR_mem_Icc i)).trans_eq (by
          rw [lightningOp_pwlEval_knot]; simp only [w1Q, Matrix.mulVec, dotProduct]; push_cast; rfl)
    have hF2_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lightningOp eps0 F1 t ≤ pwlEval (fun i ↦ (w1Q i : ℝ)) t := fun t ht ↦
      lightningOp_le_pwlEval (cutStepOp_mono_on heps thresh hgR_int hgR_nonneg)
        hF1_int hF2_knot ht
    have hF3_knot : ∀ i : Fin 20, lightningOp eps0 (lightningOp eps0 F1) (knotR i) ≤ (w2Q i : ℝ) :=
      fun i ↦ (lightningOp_Icc_mono heps (intervalIntegrable_lightningOp heps hF1_int)
        ((pwlEval_continuous _).intervalIntegrable _ _) hF2_le (knotR_mem_Icc i)).trans_eq (by
          rw [lightningOp_pwlEval_knot]; simp only [w2Q, Matrix.mulVec, dotProduct]; push_cast; rfl)
    have hF3_le : lightningOp eps0 (lightningOp eps0 F1) x ≤ pwlEval (fun i ↦ (w2Q i : ℝ)) x :=
      lightningOp_le_pwlEval (lightningOp_Icc_mono_on heps hF1_int hF1_nonneg)
        (intervalIntegrable_lightningOp heps hF1_int) hF3_knot hx
    have hw2_i0 : w2Q i0 ≤ hVecQ g i0 := by
      rw [hVecQ_def, dite_eq_left (by simp only [i0, Fin.val_castSucc]; omega : i0.1 < 19)]
      let iDom : Fin 20 := ⟨if i0.1 = 0 then 0 else i0.1 - 1, by split_ifs <;> omega⟩
      have hiDom_le : knotQ iDom + eps0Q ≤ threshQ := add_le_add (strictMono_knotQ.monotone
        (Fin.le_def.mpr (by dsimp [iDom]; split_ifs <;> omega) : iDom ≤ i0)) le_rfl
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (T1Q_nonneg _ _)
      refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (T1Q_nonneg _ _)
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (cutMatQ_antitone hiDom_le r j) (hg_nonneg j)
    have hw2_i1 : w2Q i1 = hVecQ g i1 := by
      rw [hVecQ_def, dite_eq_left (by simp only [i1, Fin.val_succ]; omega : i1.1 < 19),
        show (⟨if i1.1 = 0 then 0 else i1.1 - 1, by split_ifs <;> omega⟩ : Fin 20) = i0 from
          Fin.ext (by simp [i0, i1])]
    have hpwl_cmp : pwlEval (fun i ↦ (w2Q i : ℝ)) x ≤ pwlEval (fun i ↦ (hVecQ g i : ℝ)) x := by
      rw [pwlEval_on_knot_Icc _ k hkx, pwlEval_on_knot_Icc _ k hkx]
      have hden : 0 < knotR k.succ - knotR k.castSucc :=
        sub_pos.mpr (strictMono_knotR k.castSucc_lt_succ)
      exact add_le_add (mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hw2_i0)
          (div_nonneg (sub_nonneg.mpr hkx.2) hden.le))
        (mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hw2_i1.le)
          (div_nonneg (sub_nonneg.mpr hkx.1) hden.le))
    exact h_step0.trans (hF3_le.trans hpwl_cmp)

end Papers.arxiv_2101_09383
