/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, Pablo Romero, "Exact reliability optimization for series-parallel graphs using convex
   envelopes", arXiv:2107.13333, https://arxiv.org/abs/2107.13333, DOI:
   https://doi.org/10.1002/net.22089. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConcaveEnvelope
public import PaperLib.Combinatorics.Graph.Reliability
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Concave Envelopes and Tangent Hyperplane Cuts for Series-Parallel Reliability

Formalization of Section 3.2 (``, lines 227–298), the tangent hyperplane
cutting planes `\eqref{eq:cuts}` (Section 3.3, lines 324–330 & 349), and the branch-and-bound
local cuts `` (Section 3.5.2, lines 443–461) of Barrera, Moreno, Muñoz,
and Romero (2022), *Exact reliability optimization for series-parallel graphs using convex
envelopes* (*Networks* 80:235–248, 2022, `arXiv:2107.13333`).

## Main declarations

* Bivariate reduction functions (``, line 229 & footnote 1):
  `f1`, `f2`, `f3`, continuity `continuousOn_f3_unitSquare`, coordinatewise monotonicity
  `f1_mono`, `f2_mono`, `f3_mono`, and non-convexity / non-concavity witnesses on `[0, 1]^2`.
* Bilinear product envelope (``, eq. (2), lines 242–249):
  `paperEq2Piecewise`, disproof `not_concaveOn_paperEq2Piecewise_unitSquare` and
  `not_concaveOn_paperEq2Piecewise`, repaired envelope `Convex.mccormickConcaveEnv` via
  `isConcaveEnvelopeOn_f1` and `mccormickConcaveEnv_f1_mono`.
* Parallel reduction envelope (``, eq. (3), lines 251–258):
  `f2ConcaveEnv`, `f2ConcaveEnv_eq_ite`, `isConcaveEnvelopeOn_f2`, and `f2ConcaveEnv_mono`.
* Series reduction envelope (``, lines 262–286):
  `f3ConcaveEnv`, `f3ConcaveEnv_eq_ite`, `f3_le_f3ConcaveEnv`, `concaveOn_f3ConcaveEnv`,
  `convexOn_f3_ray`, `isConcaveEnvelopeOn_f3`, partial derivative formulas
  `hasDerivAt_f3Branch1_fst` / `hasDerivAt_f3Branch1_snd`, Hessian quadratic form
  `hessianQuadForm_f3Branch1`, and monotonicity `f3ConcaveEnv_mono`.
* Tangent hyperplane cutting planes (`\eqref{eq:cuts}`, lines 324–330 & 349):
  `paperEq6LiteralCut`, disproof `not_valid_paperEq6LiteralCut_at_corner`, repaired linear cut
  `f3TangentCut`, `f3TangentCut_linear`, `f3ConcaveEnv_le_f3TangentCut`, `f3TangentCut_self`,
  and corner specializations `f3TangentCut_zero_Uy`, `f3TangentCut_Ux_zero`.
* Branch-and-bound local cuts (``, eq. (10) `\eqref{eq:convcutImproved}` &
  lines 450–460): `f3FixedFirstTangentCut`, `concaveOn_f3_fixed_fst`,
  `f3_le_f3FixedFirstTangentCut`, `f3BoxCornerCut1`, `f3BoxCornerCut2`, `f3_le_f3BoxCornerCut1`,
  `f3_le_f3BoxCornerCut2`, and strict tightening `f3BoxCornerCut1_lt_f3ConcaveEnv`.

## Source correspondence

* Section 3.2 (``, line 229): `f1`, `f2`, `f3`, `continuousOn_f3_unitSquare`,
  `f1_mono`, `f2_mono`, `f3_mono`, and non-convexity / non-concavity theorems on `[0, 1]^2`.
* Section 3.2, Equation (2) (lines 242–249): `paperEq2Piecewise`,
  `not_concaveOn_paperEq2Piecewise_unitSquare`, `isConcaveEnvelopeOn_f1`.
* Section 3.2, Equation (3) (lines 251–258): `f2ConcaveEnv`, `f2ConcaveEnv_eq_ite`,
  `isConcaveEnvelopeOn_f2`, `f2ConcaveEnv_mono`.
* Section 3.2, Theorem 1 (``, lines 262–286): `f3ConcaveEnv`,
  `f3_le_f3ConcaveEnv`, `concaveOn_f3ConcaveEnv`, `convexOn_f3_ray`, `isConcaveEnvelopeOn_f3`,
  `hessianQuadForm_f3Branch1`, `hasDerivAt_f3Branch1_fst`, `hasDerivAt_f3Branch1_snd`,
  `f3ConcaveEnv_mono`.
* Section 3.3, Equation (6) (`\eqref{eq:cuts}`, lines 324–330 & 349): `paperEq6LiteralCut`,
  `not_valid_paperEq6LiteralCut_at_corner`, `f3TangentCut`, `f3ConcaveEnv_le_f3TangentCut`,
  `f3TangentCut_self`, `f3TangentCut_zero_Uy`, `f3TangentCut_Ux_zero`.
* Section 3.5.2 (``, eq. (10) `\eqref{eq:convcutImproved}` & lines 450–460):
  `f3FixedFirstTangentCut`, `f3_le_f3FixedFirstTangentCut`, `f3BoxCornerCut1`,
  `f3BoxCornerCut2`, `f3_le_f3BoxCornerCut1`, `f3_le_f3BoxCornerCut2`.

## Formalization Notes

1. **Equation (2) (Section 3.2, lines 244–247)**: The piecewise condition
   $y - L_y \ge \frac{U_y - L_y}{U_x - L_x}(x - L_x)$ selects the pointwise maximum of the two
   McCormick overestimating planes (for instance $\max(x, y)$ on $[0, 1]^2$), which is convex
   rather than concave whenever $L_x < U_x$ and $L_y < U_y$. Reversing the inequality to $\le$
   (taking `min`) yields the genuine McCormick concave envelope `Convex.mccormickConcaveEnv`.
2. **Equation (6) (`\eqref{eq:cuts}`, Section 3.3, lines 327–328 & 349)**: The branch condition
   $x / U_x \ge y / U_y$ depends on the evaluation variables $(x, y)$ rather than the tangency
   point $(x^*, y^*)$, violating both affineness and the upper-bound inequality at $(0, U_y)$.
   Switching on $x^* U_y \ge y^* U_x$ yields the valid tangent hyperplane `f3TangentCut`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13333

open Convex

/-! ### 1. Bivariate Reduction Functions: Continuity, Monotonicity, and Non-Convexity -/

section BivariateFunctions

/-- Bilinear product function `f₁(x, y) = x * y` arising from cumulative reliability factors. -/
def f1 (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2

/-- Parallel reduction reliability function `f₂(x, y) = 1 - (1 - x) * (1 - y)`. -/
def f2 (p : ℝ × ℝ) : ℝ :=
  1 - (1 - p.1) * (1 - p.2)

/-- Series reduction conditional reliability function `f₃(x, y) = (x * y) / (x + y - x * y)`,
extended continuously to `(0, 0)` by `f₃(0, 0) = 0`. -/
noncomputable def f3 (p : ℝ × ℝ) : ℝ :=
  if p.1 + p.2 - p.1 * p.2 = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - p.1 * p.2)

theorem f1_def (p : ℝ × ℝ) : f1 p = p.1 * p.2 := rfl

theorem f2_def (p : ℝ × ℝ) : f2 p = 1 - (1 - p.1) * (1 - p.2) := rfl

theorem f3_def (p : ℝ × ℝ) :
    f3 p = if p.1 + p.2 - p.1 * p.2 = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - p.1 * p.2) := rfl

@[simp, grind =]
theorem f1_mk (x y : ℝ) : f1 (x, y) = x * y := rfl

@[simp, grind =]
theorem f2_mk (x y : ℝ) : f2 (x, y) = 1 - (1 - x) * (1 - y) := rfl

theorem f2_eq_parallelReductionProb (p : ℝ × ℝ) :
    f2 p = Graph.parallelReductionProb p.1 p.2 := rfl

theorem f2_eq_add_sub_mul (p : ℝ × ℝ) : f2 p = p.1 + p.2 - p.1 * p.2 := by
  rw [f2_def]; ring

theorem f3_eq_seriesReductionProb (p : ℝ × ℝ) :
    f3 p = Graph.seriesReductionProb p.1 p.2 := by
  rw [f3_def, Graph.seriesReductionProb_def]
  have hd : p.1 + p.2 - p.1 * p.2 = 1 - (1 - p.1) * (1 - p.2) := by ring
  rw [hd]

theorem f3_zero_zero : f3 (0, 0) = 0 := by
  simp [f3_def]

@[simp, grind =]
theorem f3_zero_left (y : ℝ) : f3 (0, y) = 0 := by
  simp [f3_def]

@[simp, grind =]
theorem f3_zero_right (x : ℝ) : f3 (x, 0) = 0 := by
  simp [f3_def]

theorem f3_nonneg {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    0 ≤ f3 p := by
  rw [f3_eq_seriesReductionProb]
  exact (Graph.seriesReductionProb_mem_Icc hp.1 hp.2).1

theorem f3_le_fst {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    f3 p ≤ p.1 := by
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rw [f3_def]
  split_ifs with h0
  · exact hx0
  · have hd_nn : 0 ≤ p.1 + p.2 - p.1 * p.2 := by nlinarith
    have hd_pos : 0 < p.1 + p.2 - p.1 * p.2 := lt_of_le_of_ne hd_nn (Ne.symm h0)
    rw [div_le_iff₀ hd_pos]
    nlinarith [mul_nonneg (sq_nonneg p.1) (sub_nonneg.mpr hy1)]

theorem f3_le_snd {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    f3 p ≤ p.2 := by
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rw [f3_def]
  split_ifs with h0
  · exact hy0
  · have hd_nn : 0 ≤ p.1 + p.2 - p.1 * p.2 := by nlinarith
    have hd_pos : 0 < p.1 + p.2 - p.1 * p.2 := lt_of_le_of_ne hd_nn (Ne.symm h0)
    rw [div_le_iff₀ hd_pos]
    nlinarith [mul_nonneg (sq_nonneg p.2) (sub_nonneg.mpr hx1)]

/-- `f₃` is continuous on the unit square `[0, 1] × [0, 1]`, including at `(0, 0)`. -/
theorem continuousOn_f3_unitSquare :
    ContinuousOn f3 (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro p hp
  by_cases h0 : p.1 + p.2 - p.1 * p.2 = 0
  · have hp0 : p = (0, 0) := by
      have hpar : Graph.parallelReductionProb p.1 p.2 = 0 := by
        rw [Graph.parallelReductionProb_eq_add_sub_mul]; exact h0
      obtain ⟨h1, h2⟩ := (Graph.parallelReductionProb_eq_zero_iff hp.1 hp.2).mp hpar
      exact Prod.ext h1 h2
    subst hp0
    rw [ContinuousWithinAt, f3_zero_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuous_fst.continuousWithinAt) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact f3_nonneg hq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact f3_le_fst hq
  · have hcont_ratio :
        ContinuousWithinAt (fun q : ℝ × ℝ ↦ (q.1 * q.2) / (q.1 + q.2 - q.1 * q.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) p :=
      ((continuous_fst.mul continuous_snd).continuousAt.div
        ((continuous_fst.add continuous_snd).sub
          (continuous_fst.mul continuous_snd)).continuousAt h0).continuousWithinAt
    refine hcont_ratio.congr_of_eventuallyEq ?_ (by simp [f3_def, h0])
    have hopen : IsOpen {q : ℝ × ℝ | q.1 + q.2 - q.1 * q.2 ≠ 0} :=
      isOpen_ne_fun ((continuous_fst.add continuous_snd).sub (continuous_fst.mul continuous_snd))
        continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0)] with q hq
    simp [f3_def, hq]

/-- Coordinatewise monotonicity of `f₁` on `[0, 1] × [0, 1]`. -/
theorem f1_mono {p q : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    f1 p ≤ f1 q :=
  mul_le_mul h1 h2 hp.2.1 hq.1.1

/-- Coordinatewise monotonicity of `f₂` on `[0, 1] × [0, 1]`. -/
theorem f2_mono {p q : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    f2 p ≤ f2 q := by
  rw [f2_def, f2_def]
  have hmul : (1 - q.1) * (1 - q.2) ≤ (1 - p.1) * (1 - p.2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [hq.2.2]) (by linarith [hp.1.2])
  linarith

/-- Coordinatewise monotonicity of `f₃` on `[0, 1] × [0, 1]`. -/
theorem f3_mono {p q : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    f3 p ≤ f3 q := by
  by_cases hp0 : p.1 = 0 ∨ p.2 = 0
  · rcases hp0 with hpx | hpy
    · have : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpx, f3_zero_left]
      rw [this]; exact f3_nonneg hq
    · have : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpy, f3_zero_right]
      rw [this]; exact f3_nonneg hq
  · push Not at hp0
    have hpx : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp0.1)
    have hpy : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp0.2)
    have hqx : 0 < q.1 := hpx.trans_le h1
    have hqy : 0 < q.2 := hpy.trans_le h2
    have hdp : 0 < p.1 + p.2 - p.1 * p.2 := by nlinarith [hp.1.2, hp.2.2]
    have hdq : 0 < q.1 + q.2 - q.1 * q.2 := by nlinarith [hq.1.2, hq.2.2]
    rw [f3_def, f3_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hdp.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdq.ne'), div_le_div_iff₀ hdp hdq]
    have hid :
        (q.1 * q.2) * (p.1 + p.2 - p.1 * p.2) - (p.1 * p.2) * (q.1 + q.2 - q.1 * q.2) =
          p.1 * q.1 * (q.2 - p.2) + p.2 * q.2 * (q.1 - p.1) := by ring
    have hdiff : 0 ≤ p.1 * q.1 * (q.2 - p.2) + p.2 * q.2 * (q.1 - p.1) :=
      add_nonneg (mul_nonneg (mul_nonneg hpx.le hqx.le) (sub_nonneg.mpr h2))
        (mul_nonneg (mul_nonneg hpy.le hqy.le) (sub_nonneg.mpr h1))
    linarith

/-- `f₁` is neither convex nor concave on `[0, 1] × [0, 1]`. -/
theorem not_convexOn_f1_unitSquare :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f1 :=
  Convex.not_convexOn_mul_unitSquare

/-- `f₁` is not concave on `[0, 1] × [0, 1]`. -/
theorem not_concaveOn_f1_unitSquare :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f1 :=
  Convex.not_concaveOn_mul_unitSquare

/-- `f₂` is not convex on `[0, 1] × [0, 1]`. -/
theorem not_convexOn_f2_unitSquare :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f2 := by
  intro hconv
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((1 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h := hconv.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [f2] at h

/-- `f₂` is not concave on `[0, 1] × [0, 1]`. -/
theorem not_concaveOn_f2_unitSquare :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f2 := by
  intro hconc
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [f2] at h

/-- `f₃` is not convex on `[0, 1] × [0, 1]`. -/
theorem not_convexOn_f3_unitSquare :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f3 := by
  intro hconv
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h := hconv.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [f3] at h

/-- `f₃` is not concave on `[0, 1] × [0, 1]`. -/
theorem not_concaveOn_f3_unitSquare :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f3 := by
  intro hconc
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((1 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [f3] at h

end BivariateFunctions

/-! ### 2. Concave Envelopes of `f₁` and `f₂` (Equations (2) and (3)) -/

section EnvelopesF1F2

/-- Literal piecewise expression from Equation (2) of Barrera et al. (2022) using `≥` instead of
`≤`, which selects the maximum of the two McCormick planes rather than their minimum. -/
noncomputable def paperEq2Piecewise (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 - Ly ≥ (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) then
    Ux * p.2 + p.1 * Ly - Ux * Ly
  else
    p.1 * Uy + Lx * p.2 - Lx * Uy

/-- Counterexample on `[0, 1] × [0, 1]`: `paperEq2Piecewise 0 1 0 1` evaluates to `max x y`, which
is strictly convex along the anti-diagonal between `(1, 0)` and `(0, 1)` and hence not concave. -/
theorem not_concaveOn_paperEq2Piecewise_unitSquare :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (paperEq2Piecewise 0 1 0 1) := by
  intro hconc
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have hq : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simp
  have h := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [paperEq2Piecewise] at h

/-- General box counterexample: whenever `Lx < Ux` and `Ly < Uy`, `paperEq2Piecewise Lx Ux Ly Uy`
fails concavity on `[Lx, Ux] × [Ly, Uy]` along the anti-diagonal segment from `(Ux, Ly)` to
`(Lx, Uy)`. -/
theorem not_concaveOn_paperEq2Piecewise {Lx Ux Ly Uy : ℝ} (hLx : Lx < Ux) (hLy : Ly < Uy) :
    ¬ ConcaveOn ℝ (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy) (paperEq2Piecewise Lx Ux Ly Uy) := by
  intro hconc
  have hp : (Ux, Ly) ∈ Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy :=
    ⟨⟨hLx.le, le_rfl⟩, ⟨le_rfl, hLy.le⟩⟩
  have hq : (Lx, Uy) ∈ Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy :=
    ⟨⟨le_rfl, hLx.le⟩, ⟨hLy.le, le_rfl⟩⟩
  have h := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hdx : 0 < Ux - Lx := sub_pos.mpr hLx
  have hdy : 0 < Uy - Ly := sub_pos.mpr hLy
  have hv1 : paperEq2Piecewise Lx Ux Ly Uy (Ux, Ly) = Ux * Uy + Lx * Ly - Lx * Uy := by
    rw [paperEq2Piecewise, ite_eq_right_iff.mpr]
    intro hge
    simp only [sub_self, ge_iff_le] at hge
    linarith [mul_pos (div_pos hdy hdx) hdx]
  have hv2 : paperEq2Piecewise Lx Ux Ly Uy (Lx, Uy) = Ux * Uy + Lx * Ly - Ux * Ly := by
    rw [paperEq2Piecewise, ite_eq_left_iff.mpr]
    intro hnot
    simp only [sub_self, mul_zero, ge_iff_le, not_le] at hnot
    linarith
  have hmid_pt :
      ((1 / 2 : ℝ) • (Ux, Ly) + (1 / 2 : ℝ) • (Lx, Uy)) =
        ((Lx + Ux) / 2, (Ly + Uy) / 2) := by
    ext <;> simp <;> ring
  have hmid :
      paperEq2Piecewise Lx Ux Ly Uy ((Lx + Ux) / 2, (Ly + Uy) / 2) =
        (Ux * Uy + Lx * Ly) / 2 := by
    have hcond :
        ((Lx + Ux) / 2, (Ly + Uy) / 2).2 - Ly ≥
          (Uy - Ly) / (Ux - Lx) * (((Lx + Ux) / 2, (Ly + Uy) / 2).1 - Lx) := by
      dsimp only
      have h1 : (Ly + Uy) / 2 - Ly = (Uy - Ly) / 2 := by ring
      have h2 : (Uy - Ly) / (Ux - Lx) * ((Lx + Ux) / 2 - Lx) = (Uy - Ly) / 2 := by
        field_simp [hdx.ne']
        ring
      rw [h1, h2]
    rw [paperEq2Piecewise, ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
    ring
  rw [hv1, hv2, hmid_pt, hmid] at h
  simp only [smul_eq_mul] at h
  have hprod : 0 < (Ux - Lx) * (Uy - Ly) := mul_pos hdx hdy
  linarith

/-- McCormick's concave envelope `Convex.mccormickConcaveEnv Lx Ux Ly Uy` is the exact concave
envelope of `f₁(x, y) = x * y` on `[Lx, Ux] × [Ly, Uy]`. -/
theorem isConcaveEnvelopeOn_f1 {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    IsConcaveEnvelopeOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy) f1 (mccormickConcaveEnv Lx Ux Ly Uy) :=
  isConcaveEnvelopeOn_mccormickConcaveEnv hLx hLy

/-- Coordinatewise monotonicity of the concave envelope of `f₁` for nonnegative box bounds. -/
theorem mccormickConcaveEnv_f1_mono {Lx Ux Ly Uy : ℝ}
    (hLx0 : 0 ≤ Lx) (hLx : Lx ≤ Ux) (hLy0 : 0 ≤ Ly) (hLy : Ly ≤ Uy)
    {p q : ℝ × ℝ} (hp1 : p.1 ≤ q.1) (hp2 : p.2 ≤ q.2) :
    mccormickConcaveEnv Lx Ux Ly Uy p ≤ mccormickConcaveEnv Lx Ux Ly Uy q :=
  mccormickConcaveEnv_mono hLx0 hLx hLy0 hLy hp1 hp2

/-- Concave envelope of `f₂(x, y) = x + y - x * y` on `[Lx, Ux] × [Ly, Uy]` via McCormick's
convex underestimator of `x * y`. -/
def f2ConcaveEnv (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + p.2 - mccormickConvexEnv Lx Ux Ly Uy p

theorem f2ConcaveEnv_def (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) :
    f2ConcaveEnv Lx Ux Ly Uy p = p.1 + p.2 - mccormickConvexEnv Lx Ux Ly Uy p := rfl

/-- Closed-form minimum of two affine planes for `f2ConcaveEnv`. -/
theorem f2ConcaveEnv_eq_min (Lx Ux Ly Uy : ℝ) (p : ℝ × ℝ) :
    f2ConcaveEnv Lx Ux Ly Uy p =
      min (p.1 * (1 - Ly) + p.2 * (1 - Lx) + Lx * Ly)
        (p.1 * (1 - Uy) + p.2 * (1 - Ux) + Ux * Uy) := by
  rw [f2ConcaveEnv_def, mccormickConvexEnv_def, max_def, min_def]
  split_ifs <;> linarith

/-- Piecewise linear representation of `f2ConcaveEnv` matching Equation (3) when `Lx < Ux`. -/
theorem f2ConcaveEnv_eq_ite {Lx Ux : ℝ} (hLx : Lx < Ux) (Ly Uy : ℝ) (p : ℝ × ℝ) :
    f2ConcaveEnv Lx Ux Ly Uy p =
      if Uy - p.2 ≥ (Uy - Ly) / (Ux - Lx) * (p.1 - Lx) then
        p.1 * (1 - Ly) + p.2 * (1 - Lx) + Lx * Ly
      else
        p.1 * (1 - Uy) + p.2 * (1 - Ux) + Ux * Uy := by
  rw [f2ConcaveEnv_def, mccormickConvexEnv_eq_ite hLx]
  split_ifs <;> ring

/-- `f2ConcaveEnv Lx Ux Ly Uy` is the exact concave envelope of `f₂` on `[Lx, Ux] × [Ly, Uy]`. -/
theorem isConcaveEnvelopeOn_f2 {Lx Ux Ly Uy : ℝ} (hLx : Lx ≤ Ux) (hLy : Ly ≤ Uy) :
    IsConcaveEnvelopeOn (Set.Icc Lx Ux ×ˢ Set.Icc Ly Uy) f2 (f2ConcaveEnv Lx Ux Ly Uy) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have h := (isConvexEnvelopeOn_mccormickConvexEnv hLx hLy).linearMap_sub L
  refine h.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · simp [L, f2_eq_add_sub_mul]
  · simp [L, f2ConcaveEnv_def]

/-- Coordinatewise monotonicity of `f2ConcaveEnv` when upper bounds satisfy `Ux ≤ 1` and
`Uy ≤ 1`. -/
theorem f2ConcaveEnv_mono {Lx Ux Ly Uy : ℝ}
    (hLx : Lx ≤ Ux) (hUx1 : Ux ≤ 1) (hLy : Ly ≤ Uy) (hUy1 : Uy ≤ 1)
    {p q : ℝ × ℝ} (hp1 : p.1 ≤ q.1) (hp2 : p.2 ≤ q.2) :
    f2ConcaveEnv Lx Ux Ly Uy p ≤ f2ConcaveEnv Lx Ux Ly Uy q := by
  rw [f2ConcaveEnv_eq_min, f2ConcaveEnv_eq_min]
  refine min_le_min ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right hp1 (by linarith : 0 ≤ 1 - Ly),
      mul_le_mul_of_nonneg_right hp2 (by linarith : 0 ≤ 1 - Lx)]
  · linarith [mul_le_mul_of_nonneg_right hp1 (by linarith : 0 ≤ 1 - Uy),
      mul_le_mul_of_nonneg_right hp2 (by linarith : 0 ≤ 1 - Ux)]

end EnvelopesF1F2

/-! ### 3. Concave Envelope of `f₃` on `[0, Uₓ] × [0, Uᵧ]` (Theorem 1) -/

section EnvelopeF3

/-- First rational branch `(x, y) ↦ (x * y) / (x + y - Ux * y)` of the concave envelope of `f₃`,
guarded to `0` where the denominator vanishes. -/
noncomputable def f3Branch1 (Ux : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 + p.2 - Ux * p.2 = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - Ux * p.2)

/-- Second rational branch `(x, y) ↦ (x * y) / (x + y - x * Uy)` of the concave envelope of `f₃`,
guarded to `0` where the denominator vanishes. -/
noncomputable def f3Branch2 (Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 + p.2 - p.1 * Uy = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - p.1 * Uy)

theorem f3Branch1_def (Ux : ℝ) (p : ℝ × ℝ) :
    f3Branch1 Ux p =
      if p.1 + p.2 - Ux * p.2 = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - Ux * p.2) := rfl

theorem f3Branch2_def (Uy : ℝ) (p : ℝ × ℝ) :
    f3Branch2 Uy p =
      if p.1 + p.2 - p.1 * Uy = 0 then 0 else (p.1 * p.2) / (p.1 + p.2 - p.1 * Uy) := rfl

/-- Concave envelope of `f₃(x, y) = (x * y) / (x + y - x * y)` on `[0, Ux] × [0, Uy]` for
`0 ≤ Ux ≤ 1` and `0 ≤ Uy ≤ 1`, defined as the pointwise minimum of the two rational branches. -/
noncomputable def f3ConcaveEnv (Ux Uy : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (f3Branch1 Ux p) (f3Branch2 Uy p)

theorem f3ConcaveEnv_def (Ux Uy : ℝ) (p : ℝ × ℝ) :
    f3ConcaveEnv Ux Uy p = min (f3Branch1 Ux p) (f3Branch2 Uy p) := rfl

private lemma f3Branch2_eq_f3Branch1_swap (Uy : ℝ) (p : ℝ × ℝ) :
    f3Branch2 Uy p = f3Branch1 Uy p.swap := by
  simp only [f3Branch2, f3Branch1, Prod.fst_swap, Prod.snd_swap]
  have hd : p.1 + p.2 - p.1 * Uy = p.2 + p.1 - Uy * p.1 := by ring
  have hm : p.1 * p.2 = p.2 * p.1 := mul_comm p.1 p.2
  rw [hd, hm]

private lemma f3Branch1_nonneg {Ux : ℝ} (hUx1 : Ux ≤ 1) {p : ℝ × ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) : 0 ≤ f3Branch1 Ux p := by
  rw [f3Branch1]
  split_ifs with h0
  · exact le_rfl
  · have hd : 0 < p.1 + p.2 - Ux * p.2 := by
      have : 0 ≤ p.1 + (1 - Ux) * p.2 := add_nonneg hp1 (mul_nonneg (sub_nonneg.mpr hUx1) hp2)
      exact lt_of_le_of_ne (by linarith) (Ne.symm h0)
    exact div_nonneg (mul_nonneg hp1 hp2) hd.le

private lemma f3_le_f3Branch1 {Ux : ℝ} (hUx1 : Ux ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) 1) :
    f3 p ≤ f3Branch1 Ux p := by
  rcases hp with ⟨⟨hx0, hxU⟩, ⟨hy0, hy1⟩⟩
  by_cases hxy : p.1 = 0 ∨ p.2 = 0
  · rcases hxy with hx | hy
    · simp [f3_def, f3Branch1, hx]
    · simp [f3_def, f3Branch1, hy]
  · push Not at hxy
    have hxpos : 0 < p.1 := lt_of_le_of_ne hx0 (Ne.symm hxy.1)
    have hypos : 0 < p.2 := lt_of_le_of_ne hy0 (Ne.symm hxy.2)
    have hd_f3 : 0 < p.1 + p.2 - p.1 * p.2 := by nlinarith
    have hd_b1 : 0 < p.1 + p.2 - Ux * p.2 := by nlinarith
    rw [f3_def, f3Branch1, ite_eq_right_iff.mpr (fun h ↦ absurd h hd_f3.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd_b1.ne'), div_le_div_iff₀ hd_f3 hd_b1]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hx0 hy0)

/-- Pointwise overestimation `f₃(x, y) ≤ f3ConcaveEnv Ux Uy (x, y)` on `[0, Ux] × [0, Uy]`. -/
theorem f3_le_f3ConcaveEnv {Ux Uy : ℝ} (hUx1 : Ux ≤ 1) (hUy1 : Uy ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) :
    f3 p ≤ f3ConcaveEnv Ux Uy p := by
  rw [f3ConcaveEnv_def]
  refine le_min (f3_le_f3Branch1 hUx1 ⟨hp.1, ⟨hp.2.1, hp.2.2.trans hUy1⟩⟩) ?_
  rw [f3Branch2_eq_f3Branch1_swap]
  have hf3_swap : f3 p = f3 p.swap := by
    simp only [f3_def, Prod.fst_swap, Prod.snd_swap]
    have hd : p.1 + p.2 - p.1 * p.2 = p.2 + p.1 - p.2 * p.1 := by ring
    have hm : p.1 * p.2 = p.2 * p.1 := mul_comm p.1 p.2
    rw [hd, hm]
  rw [hf3_swap]
  exact f3_le_f3Branch1 hUy1 ⟨hp.2, ⟨hp.1.1, hp.1.2.trans hUx1⟩⟩

/-- Piecewise characterization of `f3ConcaveEnv Ux Uy` matching Theorem 1 for `0 < Ux ≤ 1` and
`0 < Uy ≤ 1`. -/
theorem f3ConcaveEnv_eq_ite {Ux Uy : ℝ} (hUx0 : 0 < Ux) (hUx1 : Ux ≤ 1)
    (hUy0 : 0 < Uy) (hUy1 : Uy ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) :
    f3ConcaveEnv Ux Uy p =
      if p.1 / Ux ≥ p.2 / Uy then f3Branch1 Ux p else f3Branch2 Uy p := by
  rw [f3ConcaveEnv_def]
  by_cases hxy : p.1 = 0 ∨ p.2 = 0
  · rcases hxy with hx | hy
    · simp [f3Branch1, f3Branch2, hx]
    · simp [f3Branch1, f3Branch2, hy]
  · push Not at hxy
    have hxpos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hxy.1)
    have hypos : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hxy.2)
    have hd1 : 0 < p.1 + p.2 - Ux * p.2 := by nlinarith
    have hd2 : 0 < p.1 + p.2 - p.1 * Uy := by nlinarith
    have hb1 : f3Branch1 Ux p = (p.1 * p.2) / (p.1 + p.2 - Ux * p.2) := by
      simp [f3Branch1, hd1.ne']
    have hb2 : f3Branch2 Uy p = (p.1 * p.2) / (p.1 + p.2 - p.1 * Uy) := by
      simp [f3Branch2, hd2.ne']
    rw [hb1, hb2]
    split_ifs with hcond
    · rw [min_eq_left_iff, div_le_div_iff₀ hd1 hd2]
      have hmul : p.2 * Ux ≤ p.1 * Uy := by
        have := (div_le_div_iff₀ hUy0 hUx0).mp hcond
        linarith
      nlinarith [mul_pos hxpos hypos]
    · rw [min_eq_right_iff, div_le_div_iff₀ hd2 hd1]
      have hlt : p.1 / Ux < p.2 / Uy := lt_of_not_ge hcond
      have hmul : p.1 * Uy < p.2 * Ux := by
        have := (div_lt_div_iff₀ hUx0 hUy0).mp hlt
        linarith
      nlinarith [mul_pos hxpos hypos]

/-- Negative-semidefinite quadratic form of the Hessian matrix of `(x, y) ↦ xy / (x + y - Ux * y)`
for `Ux ≤ 1` and `x + y - Ux * y > 0`. -/
theorem hessianQuadForm_f3Branch1 {Ux x y dx dy : ℝ} (hUx1 : Ux ≤ 1)
    (hd : 0 < x + y - Ux * y) :
    let d := x + y - Ux * y
    let scale := 2 * (1 - Ux) / d ^ 3
    scale * (-y ^ 2 * dx ^ 2 + 2 * (x * y) * dx * dy + (-x ^ 2) * dy ^ 2) ≤ 0 := by
  dsimp only
  have hnum : 0 ≤ 2 * (1 - Ux) := by linarith
  have hden : 0 < (x + y - Ux * y) ^ 3 := pow_pos hd 3
  have hsq : -y ^ 2 * dx ^ 2 + 2 * (x * y) * dx * dy + (-x ^ 2) * dy ^ 2 =
      -(y * dx - x * dy) ^ 2 := by ring
  rw [hsq]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hnum hden.le) (neg_nonpos.mpr (sq_nonneg _))

private lemma eq_zero_of_add_mul_eq_zero {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (h : x + c * y = 0) : x = 0 ∧ y = 0 := by
  have hcy : 0 ≤ c * y := mul_nonneg hc.le hy
  have hx0 : x = 0 := by linarith
  have hy0 : y = 0 := (mul_eq_zero.mp (by linarith : c * y = 0)).resolve_left hc.ne'
  exact ⟨hx0, hy0⟩

/-- Concavity of `f3Branch1 Ux` on the nonnegative quadrant `[0, ∞) × [0, ∞)` when `Ux ≤ 1`. -/
theorem concaveOn_f3Branch1 {Ux : ℝ} (hUx1 : Ux ≤ 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (f3Branch1 Ux) := by
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  simp only [Set.mem_Ici] at hp1 hp2 hq1 hq2
  set c : ℝ := 1 - Ux
  have hc : 0 ≤ c := sub_nonneg.mpr hUx1
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · have hUx_eq : Ux = 1 := by linarith
    have hb1_le : ∀ r : ℝ × ℝ, 0 ≤ r.1 → 0 ≤ r.2 → f3Branch1 Ux r ≤ r.2 := by
      intro r hr1 hr2
      simp only [f3Branch1, hUx_eq, one_mul, add_sub_cancel_right]
      split_ifs with hr0
      · exact hr2
      · rw [div_le_iff₀ (lt_of_le_of_ne hr1 (Ne.symm hr0))]
        nlinarith
    have hcomb_x : 0 ≤ a * p.1 + b * q.1 := add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq1)
    by_cases hcx0 : a * p.1 + b * q.1 = 0
    · have hap : a * f3Branch1 Ux p = 0 := by
        rcases eq_or_lt_of_le ha with rfl | hapos
        · simp
        · have hp1_0 : p.1 = 0 := by nlinarith [mul_nonneg hb hq1]
          simp [f3Branch1, hUx_eq, hp1_0]
      have hbq : b * f3Branch1 Ux q = 0 := by
        rcases eq_or_lt_of_le hb with rfl | hbpos
        · simp
        · have hq1_0 : q.1 = 0 := by nlinarith [mul_nonneg ha hp1]
          simp [f3Branch1, hUx_eq, hq1_0]
      simp only [smul_eq_mul]
      have hcomb_eq : f3Branch1 Ux (a • p + b • q) = 0 := by
        simp [f3Branch1, hUx_eq, hcx0]
      rw [hcomb_eq, hap, hbq, add_zero]
    · have hcx_pos : 0 < a * p.1 + b * q.1 := lt_of_le_of_ne hcomb_x (Ne.symm hcx0)
      have hrhs : f3Branch1 Ux (a • p + b • q) = a * p.2 + b * q.2 := by
        simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, f3Branch1,
          hUx_eq, one_mul, add_sub_cancel_right, hcx0, ↓reduceIte]
        field_simp [hcx_pos.ne']
      simp only [smul_eq_mul]
      rw [hrhs]
      linarith [mul_le_mul_of_nonneg_left (hb1_le p hp1 hp2) ha,
        mul_le_mul_of_nonneg_left (hb1_le q hq1 hq2) hb]
  · have hden_eq : ∀ r : ℝ × ℝ, r.1 + r.2 - Ux * r.2 = r.1 + c * r.2 := fun r ↦ by
      dsimp only [c]; ring
    set d1 := p.1 + c * p.2
    set d2 := q.1 + c * q.2
    have hd1_nn : 0 ≤ d1 := add_nonneg hp1 (mul_nonneg hc hp2)
    have hd2_nn : 0 ≤ d2 := add_nonneg hq1 (mul_nonneg hc hq2)
    have hd_eq : (a * p.1 + b * q.1) + (a * p.2 + b * q.2) - Ux * (a * p.2 + b * q.2) =
        a * d1 + b * d2 := by dsimp only [d1, d2, c]; ring
    by_cases hd1_0 : d1 = 0
    · obtain ⟨hp1_0, hp2_0⟩ := eq_zero_of_add_mul_eq_zero hp1 hp2 hcpos hd1_0
      by_cases hd2_0 : d2 = 0
      · obtain ⟨hq1_0, hq2_0⟩ := eq_zero_of_add_mul_eq_zero hq1 hq2 hcpos hd2_0
        simp [f3Branch1, hp1_0, hp2_0, hq1_0, hq2_0]
      · have hd2_pos : 0 < d2 := lt_of_le_of_ne hd2_nn (Ne.symm hd2_0)
        rcases eq_or_lt_of_le hb with rfl | hbpos
        · simp [f3Branch1, hp1_0, hp2_0]
        · have hden_pos : 0 < b * d2 := mul_pos hbpos hd2_pos
          have hden_b : b * q.1 + b * q.2 - Ux * (b * q.2) = b * d2 := by
            dsimp only [d2, c]; ring
          simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            f3Branch1, show q.1 + q.2 - Ux * q.2 = d2 from hden_eq q, hd2_pos.ne', ↓reduceIte,
            hp1_0, hp2_0, mul_zero, sub_self, zero_add, hden_b, hden_pos.ne']
          apply le_of_eq
          field_simp [hbpos.ne', hd2_pos.ne']
    · by_cases hd2_0 : d2 = 0
      · obtain ⟨hq1_0, hq2_0⟩ := eq_zero_of_add_mul_eq_zero hq1 hq2 hcpos hd2_0
        have hd1_pos : 0 < d1 := lt_of_le_of_ne hd1_nn (Ne.symm hd1_0)
        rcases eq_or_lt_of_le ha with rfl | hapos
        · simp [f3Branch1, hq1_0, hq2_0]
        · have hden_pos : 0 < a * d1 := mul_pos hapos hd1_pos
          have hden_a : a * p.1 + a * p.2 - Ux * (a * p.2) = a * d1 := by
            dsimp only [d1, c]; ring
          simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            f3Branch1, show p.1 + p.2 - Ux * p.2 = d1 from hden_eq p, hd1_pos.ne', ↓reduceIte,
            hq1_0, hq2_0, mul_zero, sub_self, add_zero, hden_a, hden_pos.ne']
          apply le_of_eq
          field_simp [hapos.ne', hd1_pos.ne']
      · have hd1_pos : 0 < d1 := lt_of_le_of_ne hd1_nn (Ne.symm hd1_0)
        have hd2_pos : 0 < d2 := lt_of_le_of_ne hd2_nn (Ne.symm hd2_0)
        have hd_pos : 0 < a * d1 + b * d2 := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · have : b = 1 := by linarith
            subst this; simpa using hd2_pos
          · exact add_pos_of_pos_of_nonneg (mul_pos hapos hd1_pos) (mul_nonneg hb hd2_pos.le)
        simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          f3Branch1, hd_eq, show p.1 + p.2 - Ux * p.2 = d1 from hden_eq p,
          show q.1 + q.2 - Ux * q.2 = d2 from hden_eq q, hd1_pos.ne', hd2_pos.ne', hd_pos.ne',
          ↓reduceIte]
        rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hd1_pos.ne' hd2_pos.ne',
          div_le_div_iff₀ (mul_pos hd1_pos hd2_pos) hd_pos]
        have ha_eq : a = 1 - b := by linarith
        have hid :
            (a * p.1 + b * q.1) * (a * p.2 + b * q.2) * (d1 * d2) -
              (a * (p.1 * p.2) * d2 + b * (q.1 * q.2) * d1) * (a * d1 + b * d2) =
              (1 - b) * b * c * (p.1 * q.2 - q.1 * p.2) ^ 2 := by
          rw [ha_eq]; dsimp only [d1, d2]; ring
        have hsq_nn : 0 ≤ (1 - b) * b * c * (p.1 * q.2 - q.1 * p.2) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb) hc) (sq_nonneg _)
        linarith

/-- Concavity of `f3ConcaveEnv Ux Uy` on `[0, Ux] × [0, Uy]` for `Ux ≤ 1` and `Uy ≤ 1`
(Theorem 1, concavity part). -/
theorem concaveOn_f3ConcaveEnv {Ux Uy : ℝ} (hUx1 : Ux ≤ 1) (hUy1 : Uy ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) (f3ConcaveEnv Ux Uy) := by
  have hsub : Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
  have hbox : Convex ℝ (Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) :=
    (convex_Icc (0 : ℝ) Ux).prod (convex_Icc (0 : ℝ) Uy)
  have hc1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) (f3Branch1 Ux) :=
    (concaveOn_f3Branch1 hUx1).subset hsub hbox
  have hswap_pre : (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap ⁻¹'
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
    ext p; simp
  have hc2_quad : ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (f3Branch2 Uy) := by
    have hcomp := (concaveOn_f3Branch1 hUy1).comp_linearMap
      (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
    rw [hswap_pre] at hcomp
    refine hcomp.congr fun p _ ↦ ?_
    exact (f3Branch2_eq_f3Branch1_swap Uy p).symm
  have hc2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) (f3Branch2 Uy) :=
    hc2_quad.subset hsub hbox
  exact hc1.inf hc2

/-- Ray convexity of `x ↦ f₃(x, lam * x)` on `[0, 1]` for any nonnegative slope `lam ≥ 0`. -/
theorem convexOn_f3_ray {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ f3 (x, lam * x)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hray_eq : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      f3 (t, lam * t) = (lam * t) / (1 + lam - lam * t) := by
    intro t ht
    have hden_pos : 0 < 1 + lam - lam * t := by nlinarith [ht.1, ht.2]
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp
    · have hden2 : t + lam * t - t * (lam * t) = t * (1 + lam - lam * t) := by ring
      rw [f3_def, hden2, ite_eq_right_iff.mpr (fun h ↦ absurd h (mul_pos htpos hden_pos).ne')]
      field_simp [htpos.ne', hden_pos.ne']
  have hcomb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [hray_eq x hx, hray_eq y hy, hray_eq (a * x + b * y) hcomb]
  have hdx : 0 < 1 + lam - lam * x := by nlinarith [hx.1, hx.2]
  have hdy : 0 < 1 + lam - lam * y := by nlinarith [hy.1, hy.2]
  have hd : 0 < 1 + lam - lam * (a * x + b * y) := by nlinarith [hcomb.1, hcomb.2]
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hdx.ne' hdy.ne',
    div_le_div_iff₀ hd (mul_pos hdx hdy)]
  have ha_eq : a = 1 - b := by linarith
  have hid :
      (lam * (a * x + b * y)) * ((1 + lam - lam * x) * (1 + lam - lam * y)) -
        (a * (lam * x) * (1 + lam - lam * y) + (1 + lam - lam * x) * (b * (lam * y))) *
          (1 + lam - lam * (a * x + b * y)) =
        -((1 - b) * b * lam ^ 2 * (1 + lam) * (x - y) ^ 2) := by
    rw [ha_eq]; ring
  have hsq_nn : 0 ≤ (1 - b) * b * lam ^ 2 * (1 + lam) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb) (sq_nonneg lam)) (by linarith))
      (sq_nonneg _)
  linarith

/-- **Theorem 1** (``): for `0 ≤ Ux ≤ 1` and `0 ≤ Uy ≤ 1`, `f3ConcaveEnv Ux Uy`
is the exact concave envelope of `f₃(x, y) = (x * y) / (x + y - x * y)` on `[0, Ux] × [0, Uy]`. -/
theorem isConcaveEnvelopeOn_f3 {Ux Uy : ℝ} (hUx0 : 0 ≤ Ux) (hUx1 : Ux ≤ 1)
    (hUy0 : 0 ≤ Uy) (hUy1 : Uy ≤ 1) :
    IsConcaveEnvelopeOn (Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) f3 (f3ConcaveEnv Ux Uy) := by
  refine ⟨⟨concaveOn_f3ConcaveEnv hUx1 hUy1, fun p hp ↦ f3_le_f3ConcaveEnv hUx1 hUy1 hp⟩,
    fun h hh p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hUx0 with rfl | hUxpos
  · have hpx0 : p.1 = 0 := le_antisymm hp.1.2 hp.1.1
    have hval : f3ConcaveEnv 0 Uy p = 0 := by
      simp [f3ConcaveEnv_def, f3Branch1, f3Branch2, hpx0]
    rw [hval]
    have hf3_0 : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpx0, f3_zero_left]
    linarith [hh.2 p hp]
  · rcases eq_or_lt_of_le hUy0 with rfl | hUypos
    · have hpy0 : p.2 = 0 := le_antisymm hp.2.2 hp.2.1
      have hval : f3ConcaveEnv Ux 0 p = 0 := by
        simp [f3ConcaveEnv_def, f3Branch1, f3Branch2, hpy0]
      rw [hval]
      have hf3_0 : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpy0, f3_zero_right]
      linarith [hh.2 p hp]
    · by_cases hxy : p.1 = 0 ∨ p.2 = 0
      · rcases hxy with hpx0 | hpy0
        · have hval : f3ConcaveEnv Ux Uy p = 0 := by
            simp [f3ConcaveEnv_def, f3Branch1, f3Branch2, hpx0]
          rw [hval]
          have hf3_0 : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpx0, f3_zero_left]
          linarith [hh.2 p hp]
        · have hval : f3ConcaveEnv Ux Uy p = 0 := by
            simp [f3ConcaveEnv_def, f3Branch1, f3Branch2, hpy0]
          rw [hval]
          have hf3_0 : f3 p = 0 := by rw [← Prod.mk.eta (p := p), hpy0, f3_zero_right]
          linarith [hh.2 p hp]
      · push Not at hxy
        have hpx : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hxy.1)
        have hpy : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hxy.2)
        have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy :=
          ⟨⟨le_rfl, hUxpos.le⟩, ⟨le_rfl, hUypos.le⟩⟩
        have hh0 : 0 ≤ h (0, 0) := by simpa using hh.2 (0, 0) h0mem
        rw [f3ConcaveEnv_eq_ite hUxpos hUx1 hUypos hUy1 hp]
        split_ifs with hcond
        · set t : ℝ := p.1 / Ux
          have ht0 : 0 ≤ t := div_nonneg hpx.le hUxpos.le
          have ht1 : t ≤ 1 := (div_le_one hUxpos).mpr hp.1.2
          set q : ℝ × ℝ := (Ux, (Ux / p.1) * p.2)
          have hqy_le : (Ux / p.1) * p.2 ≤ Uy := by
            have := (div_le_div_iff₀ hUypos hUxpos).mp hcond
            rw [div_mul_eq_mul_div, div_le_iff₀ hpx]
            linarith
          have hqmem : q ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy :=
            ⟨⟨hUxpos.le, le_rfl⟩, ⟨mul_nonneg (div_nonneg hUxpos.le hpx.le) hpy.le, hqy_le⟩⟩
          have hp_comb : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • q = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add, t, q]
              exact div_mul_cancel₀ _ hUxpos.ne'
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, t, q]
              field_simp [hUxpos.ne', hpx.ne']
          have hconc := hh.1.2 h0mem hqmem (sub_nonneg.mpr ht1) ht0 (by ring)
          rw [hp_comb] at hconc
          simp only [smul_eq_mul] at hconc
          have ht_f3q : t * f3 q = f3Branch1 Ux p := by
            have hdq : 0 < Ux + (Ux / p.1) * p.2 - Ux * ((Ux / p.1) * p.2) := by
              have : 0 < Ux / p.1 := div_pos hUxpos hpx
              have : Ux + (Ux / p.1) * p.2 - Ux * ((Ux / p.1) * p.2) =
                  (Ux / p.1) * (p.1 + p.2 - Ux * p.2) := by field_simp [hpx.ne']
              rw [this]; exact mul_pos ‹0 < Ux / p.1› (by nlinarith)
            have hdp : 0 < p.1 + p.2 - Ux * p.2 := by nlinarith
            simp only [f3_def, q, hdq.ne', ↓reduceIte, f3Branch1, hdp.ne', t]
            field_simp [hUxpos.ne', hpx.ne', hdp.ne']
          nlinarith [hh.2 q hqmem]
        · set t : ℝ := p.2 / Uy
          have ht0 : 0 ≤ t := div_nonneg hpy.le hUypos.le
          have ht1 : t ≤ 1 := (div_le_one hUypos).mpr hp.2.2
          set q : ℝ × ℝ := ((Uy / p.2) * p.1, Uy)
          have hlt : p.1 / Ux < p.2 / Uy := lt_of_not_ge hcond
          have hqx_le : (Uy / p.2) * p.1 ≤ Ux := by
            have := (div_lt_div_iff₀ hUxpos hUypos).mp hlt
            rw [div_mul_eq_mul_div, div_le_iff₀ hpy]
            linarith
          have hqmem : q ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy :=
            ⟨⟨mul_nonneg (div_nonneg hUypos.le hpy.le) hpx.le, hqx_le⟩, ⟨hUypos.le, le_rfl⟩⟩
          have hp_comb : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • q = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add, t, q]
              field_simp [hUypos.ne', hpy.ne']
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, t, q]
              exact div_mul_cancel₀ _ hUypos.ne'
          have hconc := hh.1.2 h0mem hqmem (sub_nonneg.mpr ht1) ht0 (by ring)
          rw [hp_comb] at hconc
          simp only [smul_eq_mul] at hconc
          have ht_f3q : t * f3 q = f3Branch2 Uy p := by
            have hdq : 0 < (Uy / p.2) * p.1 + Uy - ((Uy / p.2) * p.1) * Uy := by
              have : 0 < Uy / p.2 := div_pos hUypos hpy
              have : (Uy / p.2) * p.1 + Uy - ((Uy / p.2) * p.1) * Uy =
                  (Uy / p.2) * (p.1 + p.2 - p.1 * Uy) := by field_simp [hpy.ne']
              rw [this]; exact mul_pos ‹0 < Uy / p.2› (by nlinarith)
            have hdp : 0 < p.1 + p.2 - p.1 * Uy := by nlinarith
            simp only [f3_def, q, hdq.ne', ↓reduceIte, f3Branch2, hdp.ne', t]
            field_simp [hUypos.ne', hpy.ne', hdp.ne']
          nlinarith [hh.2 q hqmem]

/-- Partial derivative of `x ↦ (x * y) / (x + y - Ux * y)` with respect to `x`:
`((1 - Ux) * y ^ 2) / (x + y - Ux * y) ^ 2`. -/
theorem hasDerivAt_f3Branch1_fst {Ux x y : ℝ} (hd : x + y - Ux * y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t * y) / (t + y - Ux * y))
      (((1 - Ux) * y ^ 2) / (x + y - Ux * y) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t * y) (1 * y) x := (hasDerivAt_id x).mul_const y
  have hden : HasDerivAt (fun t : ℝ ↦ t + y - Ux * y) (1 + 0 - 0) x := by
    simpa using ((hasDerivAt_id x).add_const y).sub_const (Ux * y)
  convert hnum.div hden hd using 1
  ring

/-- Partial derivative of `y ↦ (x * y) / (x + y - Ux * y)` with respect to `y`:
`x ^ 2 / (x + y - Ux * y) ^ 2`. -/
theorem hasDerivAt_f3Branch1_snd {Ux x y : ℝ} (hd : x + y - Ux * y ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (x * s) / (x + s - Ux * s))
      (x ^ 2 / (x + y - Ux * y) ^ 2) y := by
  have hnum : HasDerivAt (fun s : ℝ ↦ x * s) (x * 1) y := (hasDerivAt_id y).const_mul x
  have hden : HasDerivAt (fun s : ℝ ↦ x + s - Ux * s) (0 + 1 - Ux * 1) y := by
    have h1 : (fun s : ℝ ↦ x + s - Ux * s) = (fun s : ℝ ↦ x + (1 - Ux) * s) := by
      ext s; ring
    rw [h1]
    simpa using ((hasDerivAt_id y).const_mul (1 - Ux)).const_add x
  convert hnum.div hden hd using 1
  ring

private lemma f3Branch1_mono {Ux : ℝ} (hUx1 : Ux ≤ 1) {p q : ℝ × ℝ}
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    f3Branch1 Ux p ≤ f3Branch1 Ux q := by
  by_cases hxy : p.1 = 0 ∨ p.2 = 0
  · rcases hxy with hx | hy
    · simp only [f3Branch1, hx, zero_mul, zero_div, ite_self]
      exact f3Branch1_nonneg hUx1 (hp1.trans h1) (hp2.trans h2)
    · simp only [f3Branch1, hy, mul_zero, zero_div, ite_self]
      exact f3Branch1_nonneg hUx1 (hp1.trans h1) (hp2.trans h2)
  · push Not at hxy
    have hpx : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm hxy.1)
    have hpy : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm hxy.2)
    have hqx : 0 < q.1 := hpx.trans_le h1
    have hqy : 0 < q.2 := hpy.trans_le h2
    have hdp : 0 < p.1 + p.2 - Ux * p.2 := by nlinarith
    have hdq : 0 < q.1 + q.2 - Ux * q.2 := by nlinarith
    rw [f3Branch1, f3Branch1, ite_eq_right_iff.mpr (fun h ↦ absurd h hdp.ne'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdq.ne'), div_le_div_iff₀ hdp hdq]
    have hid :
        (q.1 * q.2) * (p.1 + p.2 - Ux * p.2) - (p.1 * p.2) * (q.1 + q.2 - Ux * q.2) =
          p.1 * q.1 * (q.2 - p.2) + (1 - Ux) * p.2 * q.2 * (q.1 - p.1) := by ring
    have hdiff : 0 ≤ p.1 * q.1 * (q.2 - p.2) + (1 - Ux) * p.2 * q.2 * (q.1 - p.1) :=
      add_nonneg (mul_nonneg (mul_nonneg hpx.le hqx.le) (sub_nonneg.mpr h2))
        (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hUx1) hpy.le) hqy.le)
          (sub_nonneg.mpr h1))
    linarith

/-- Coordinatewise monotonicity of `f3ConcaveEnv Ux Uy` on `[0, Ux] × [0, Uy]` when `0 ≤ Ux ≤ 1`
and `0 ≤ Uy ≤ 1`. -/
theorem f3ConcaveEnv_mono {Ux Uy : ℝ} (hUx1 : Ux ≤ 1) (hUy1 : Uy ≤ 1)
    {p q : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    f3ConcaveEnv Ux Uy p ≤ f3ConcaveEnv Ux Uy q := by
  rw [f3ConcaveEnv_def, f3ConcaveEnv_def]
  refine min_le_min (f3Branch1_mono hUx1 hp1 hp2 h1 h2) ?_
  rw [f3Branch2_eq_f3Branch1_swap, f3Branch2_eq_f3Branch1_swap]
  exact f3Branch1_mono hUy1 hp2 hp1 h2 h1

end EnvelopeF3

/-! ### 4. Tangent Hyperplane Cutting Planes `\eqref{eq:cuts}` -/

section TangentCuts

/-- Literal formula from Equation (6) (`\eqref{eq:cuts}`) of Barrera et al. (2022), where the
branch condition `x / Ux ≥ y / Uy` depends on `(x, y)` rather than `(x*, y*)`. -/
noncomputable def paperEq6LiteralCut (Ux Uy xStar yStar : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 / Ux ≥ p.2 / Uy then
    (yStar / (xStar + yStar - Ux * yStar)) ^ 2 * (1 - Ux) * p.1 +
      (xStar / (xStar + yStar - Ux * yStar)) ^ 2 * p.2
  else
    (yStar / (xStar + yStar - xStar * Uy)) ^ 2 * p.1 +
      (xStar / (xStar + yStar - xStar * Uy)) ^ 2 * (1 - Uy) * p.2

/-- Counterexample to Equation (6) (`\eqref{eq:cuts}`): at the boundary tangency point
`(x*, y*) = (0, 1)` on `[0, 1] × [0, 1]`, evaluating at `(1, 1/2)` gives
`paperEq6LiteralCut 1 1 0 1 (1, 1/2) = 0 < 1/2 = f3ConcaveEnv 1 1 (1, 1/2)`. -/
theorem not_valid_paperEq6LiteralCut_at_corner :
    paperEq6LiteralCut 1 1 0 1 (1, 1 / 2) < f3ConcaveEnv 1 1 (1, 1 / 2) := by
  norm_num [paperEq6LiteralCut, f3ConcaveEnv_def, f3Branch1, f3Branch2]

/-- Repaired tangent hyperplane cutting plane for `f3ConcaveEnv Ux Uy` at `(x*, y*)`, switching on
the expansion point condition `x* * Uy ≥ y* * Ux` (`x* / Ux ≥ y* / Uy`). -/
noncomputable def f3TangentCut (Ux Uy xStar yStar : ℝ) (p : ℝ × ℝ) : ℝ :=
  if xStar * Uy ≥ yStar * Ux then
    (yStar / (xStar + yStar - Ux * yStar)) ^ 2 * (1 - Ux) * p.1 +
      (xStar / (xStar + yStar - Ux * yStar)) ^ 2 * p.2
  else
    (yStar / (xStar + yStar - xStar * Uy)) ^ 2 * p.1 +
      (xStar / (xStar + yStar - xStar * Uy)) ^ 2 * (1 - Uy) * p.2

/-- `f3TangentCut Ux Uy xStar yStar` is a genuine linear functional `α * x + β * y` with
nonnegative coefficients whenever `Ux ≤ 1` and `Uy ≤ 1`. -/
theorem f3TangentCut_linear {Ux Uy xStar yStar : ℝ} (hUx1 : Ux ≤ 1) (hUy1 : Uy ≤ 1) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      ∀ p : ℝ × ℝ, f3TangentCut Ux Uy xStar yStar p = α * p.1 + β * p.2 := by
  dsimp only [f3TangentCut]
  split_ifs
  · exact ⟨(yStar / (xStar + yStar - Ux * yStar)) ^ 2 * (1 - Ux),
      (xStar / (xStar + yStar - Ux * yStar)) ^ 2,
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hUx1), sq_nonneg _, fun _ ↦ rfl⟩
  · exact ⟨(yStar / (xStar + yStar - xStar * Uy)) ^ 2,
      (xStar / (xStar + yStar - xStar * Uy)) ^ 2 * (1 - Uy),
      sq_nonneg _, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hUy1), fun _ ↦ rfl⟩

/-- Every tangent hyperplane cut `f3TangentCut Ux Uy xStar yStar` globally upper-bounds
`f3ConcaveEnv Ux Uy` on `[0, Ux] × [0, Uy]`. -/
theorem f3ConcaveEnv_le_f3TangentCut {Ux Uy xStar yStar : ℝ}
    (hUx0 : 0 < Ux) (hUx1 : Ux ≤ 1) (hUy0 : 0 < Uy) (hUy1 : Uy ≤ 1)
    (hpStar : (xStar, yStar) ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy)
    (hne : (xStar, yStar) ≠ (0, 0)) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy) :
    f3ConcaveEnv Ux Uy p ≤ f3TangentCut Ux Uy xStar yStar p := by
  rw [f3ConcaveEnv_def, f3TangentCut]
  split_ifs with hcond
  · refine (min_le_left _ _).trans ?_
    have hxStar_pos : 0 < xStar := by
      by_contra hle
      have hx0 : xStar = 0 := le_antisymm (not_lt.mp hle) hpStar.1.1
      have hy0 : yStar = 0 := by nlinarith [hpStar.2.1]
      exact hne (Prod.ext hx0 hy0)
    set dStar : ℝ := xStar + yStar - Ux * yStar
    have hdStar : 0 < dStar := by dsimp only [dStar]; nlinarith [hpStar.2.1]
    rw [f3Branch1]
    split_ifs with hd0
    · exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hUx1)) hp.1.1)
        (mul_nonneg (sq_nonneg _) hp.2.1)
    · have hd : 0 < p.1 + p.2 - Ux * p.2 := by
        have : 0 ≤ p.1 + (1 - Ux) * p.2 :=
          add_nonneg hp.1.1 (mul_nonneg (sub_nonneg.mpr hUx1) hp.2.1)
        exact lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      have hfactor :
          (yStar / dStar) ^ 2 * (1 - Ux) * p.1 + (xStar / dStar) ^ 2 * p.2 =
            ((1 - Ux) * yStar ^ 2 * p.1 + xStar ^ 2 * p.2) / dStar ^ 2 := by
        rw [div_pow, div_pow]; ring
      rw [hfactor, div_le_div_iff₀ hd (sq_pos_of_pos hdStar)]
      have hid :
          ((1 - Ux) * yStar ^ 2 * p.1 + xStar ^ 2 * p.2) * (p.1 + p.2 - Ux * p.2) -
            (p.1 * p.2) * dStar ^ 2 =
            (1 - Ux) * (yStar * p.1 - xStar * p.2) ^ 2 := by dsimp only [dStar]; ring
      have hsq : 0 ≤ (1 - Ux) * (yStar * p.1 - xStar * p.2) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hUx1) (sq_nonneg _)
      linarith
  · refine (min_le_right _ _).trans ?_
    have hyStar_pos : 0 < yStar := by
      by_contra hle
      have hy0 : yStar = 0 := le_antisymm (not_lt.mp hle) hpStar.2.1
      apply hcond
      rw [hy0]; nlinarith [hpStar.1.1]
    set dStar : ℝ := xStar + yStar - xStar * Uy
    have hdStar : 0 < dStar := by dsimp only [dStar]; nlinarith [hpStar.1.1]
    rw [f3Branch2]
    split_ifs with hd0
    · exact add_nonneg (mul_nonneg (sq_nonneg _) hp.1.1)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hUy1)) hp.2.1)
    · have hd : 0 < p.1 + p.2 - p.1 * Uy := by
        have : 0 ≤ (1 - Uy) * p.1 + p.2 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr hUy1) hp.1.1) hp.2.1
        exact lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      have hfactor :
          (yStar / dStar) ^ 2 * p.1 + (xStar / dStar) ^ 2 * (1 - Uy) * p.2 =
            (yStar ^ 2 * p.1 + (1 - Uy) * xStar ^ 2 * p.2) / dStar ^ 2 := by
        rw [div_pow, div_pow]; ring
      rw [hfactor, div_le_div_iff₀ hd (sq_pos_of_pos hdStar)]
      have hid :
          (yStar ^ 2 * p.1 + (1 - Uy) * xStar ^ 2 * p.2) * (p.1 + p.2 - p.1 * Uy) -
            (p.1 * p.2) * dStar ^ 2 =
            (1 - Uy) * (yStar * p.1 - xStar * p.2) ^ 2 := by dsimp only [dStar]; ring
      have hsq : 0 ≤ (1 - Uy) * (yStar * p.1 - xStar * p.2) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hUy1) (sq_nonneg _)
      linarith

/-- Supporting hyperplane exactness: `f3TangentCut Ux Uy xStar yStar` touches `f3ConcaveEnv Ux Uy`
at the expansion point `(xStar, yStar)`. -/
theorem f3TangentCut_self {Ux Uy xStar yStar : ℝ}
    (hUx0 : 0 < Ux) (hUx1 : Ux ≤ 1) (hUy0 : 0 < Uy) (hUy1 : Uy ≤ 1)
    (hpStar : (xStar, yStar) ∈ Set.Icc (0 : ℝ) Ux ×ˢ Set.Icc (0 : ℝ) Uy)
    (hne : (xStar, yStar) ≠ (0, 0)) :
    f3TangentCut Ux Uy xStar yStar (xStar, yStar) = f3ConcaveEnv Ux Uy (xStar, yStar) := by
  rw [f3ConcaveEnv_eq_ite hUx0 hUx1 hUy0 hUy1 hpStar, f3TangentCut]
  have hcond_iff : (xStar, yStar).1 / Ux ≥ (xStar, yStar).2 / Uy ↔ xStar * Uy ≥ yStar * Ux := by
    dsimp only
    simp only [ge_iff_le]
    exact div_le_div_iff₀ hUy0 hUx0
  simp only [hcond_iff]
  split_ifs with hcond
  · have hxStar_pos : 0 < xStar := by
      by_contra hle
      have hx0 : xStar = 0 := le_antisymm (not_lt.mp hle) hpStar.1.1
      have hy0 : yStar = 0 := by nlinarith [hpStar.2.1]
      exact hne (Prod.ext hx0 hy0)
    have hd : 0 < xStar + yStar - Ux * yStar := by nlinarith [hpStar.2.1]
    simp only [f3Branch1, hd.ne', ↓reduceIte]
    have hlhs :
        (yStar / (xStar + yStar - Ux * yStar)) ^ 2 * (1 - Ux) * xStar +
          (xStar / (xStar + yStar - Ux * yStar)) ^ 2 * yStar =
          ((1 - Ux) * yStar ^ 2 * xStar + xStar ^ 2 * yStar) /
            (xStar + yStar - Ux * yStar) ^ 2 := by
      rw [div_pow, div_pow]; ring
    rw [hlhs, div_eq_div_iff (sq_pos_of_pos hd).ne' hd.ne']
    ring
  · have hyStar_pos : 0 < yStar := by
      by_contra hle
      have hy0 : yStar = 0 := le_antisymm (not_lt.mp hle) hpStar.2.1
      apply hcond
      rw [hy0]; nlinarith [hpStar.1.1]
    have hd : 0 < xStar + yStar - xStar * Uy := by nlinarith [hpStar.1.1]
    simp only [f3Branch2, hd.ne', ↓reduceIte]
    have hlhs :
        (yStar / (xStar + yStar - xStar * Uy)) ^ 2 * xStar +
          (xStar / (xStar + yStar - xStar * Uy)) ^ 2 * (1 - Uy) * yStar =
          (yStar ^ 2 * xStar + (1 - Uy) * xStar ^ 2 * yStar) /
            (xStar + yStar - xStar * Uy) ^ 2 := by
      rw [div_pow, div_pow]; ring
    rw [hlhs, div_eq_div_iff (sq_pos_of_pos hd).ne' hd.ne']
    ring

/-- Boundary specialization at `(0, Uy)` (line 349): the tangent hyperplane simplifies to `x`. -/
theorem f3TangentCut_zero_Uy {Ux Uy : ℝ} (hUx0 : 0 < Ux) (hUy0 : 0 < Uy) (p : ℝ × ℝ) :
    f3TangentCut Ux Uy 0 Uy p = p.1 := by
  rw [f3TangentCut, ite_eq_right_iff.mpr]
  · simp [hUy0.ne']
  · intro hge
    simp only [zero_mul, ge_iff_le] at hge
    linarith [mul_pos hUy0 hUx0]

/-- Boundary specialization at `(Ux, 0)` (line 349): the tangent hyperplane simplifies to `y`. -/
theorem f3TangentCut_Ux_zero {Ux Uy : ℝ} (hUx0 : 0 < Ux) (hUy0 : 0 < Uy) (p : ℝ × ℝ) :
    f3TangentCut Ux Uy Ux 0 p = p.2 := by
  rw [f3TangentCut, ite_eq_left_iff.mpr]
  · simp [hUx0.ne']
  · intro hnot
    simp only [zero_mul, ge_iff_le, not_le] at hnot
    linarith [mul_pos hUx0 hUy0]

end TangentCuts

/-! ### 5. Branch-and-Bound Local Cuts (``, Section 3.5.2) -/

section LocalCuts

/-- Local tangent line `\eqref{eq:convcutImproved}` (eq. (10)) for `y ↦ f₃(pj, y)` at `y = y*`
when variable `Xⱼ = 1` fixes `Yⱼ = pj`. -/
noncomputable def f3FixedFirstTangentCut (pj yStar y : ℝ) : ℝ :=
  (pj / (yStar + pj - yStar * pj)) ^ 2 * (y - yStar) +
    (pj * yStar) / (yStar + pj - yStar * pj)

/-- For any fixed `pj ∈ [0, 1]`, the univariate slice `y ↦ f₃(pj, y)` is concave on `[0, 1]`. -/
theorem concaveOn_f3_fixed_fst {pj : ℝ} (hpj : pj ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun y : ℝ ↦ f3 (pj, y)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, fun y1 hy1 y2 hy2 a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hpj.1 with rfl | hpj_pos
  · simp
  · have hd_pos : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → 0 < pj + y - pj * y := fun y hy ↦ by
      nlinarith [hy.1, hy.2, hpj.2]
    have hcomb : a * y1 + b * y2 ∈ Set.Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 hy1 hy2 ha hb hab
    have hd1 := hd_pos y1 hy1
    have hd2 := hd_pos y2 hy2
    have hd := hd_pos (a * y1 + b * y2) hcomb
    simp only [f3_def, hd1.ne', hd2.ne', hd.ne', ↓reduceIte, smul_eq_mul]
    rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hd1.ne' hd2.ne',
      div_le_div_iff₀ (mul_pos hd1 hd2) hd]
    set d1 := pj + y1 - pj * y1
    set d2 := pj + y2 - pj * y2
    have ha_eq : a = 1 - b := by linarith
    have hid :
        pj * (a * y1 + b * y2) * (d1 * d2) -
          (a * (pj * y1) * d2 + b * (pj * y2) * d1) *
            (pj + (a * y1 + b * y2) - pj * (a * y1 + b * y2)) =
          (1 - b) * b * pj ^ 2 * (1 - pj) * (y1 - y2) ^ 2 := by
      rw [ha_eq]; dsimp only [d1, d2]; ring
    have hsq : 0 ≤ (1 - b) * b * pj ^ 2 * (1 - pj) * (y1 - y2) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb) (sq_nonneg pj))
        (sub_nonneg.mpr hpj.2)) (sq_nonneg _)
    linarith

/-- Validity of the fixed-first-variable tangent line `\eqref{eq:convcutImproved}` (eq. (10)) for
all `pj, y*, y ∈ [0, 1]`. -/
theorem f3_le_f3FixedFirstTangentCut {pj yStar y : ℝ}
    (hpj : pj ∈ Set.Icc (0 : ℝ) 1) (hyStar : yStar ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f3 (pj, y) ≤ f3FixedFirstTangentCut pj yStar y := by
  rcases eq_or_lt_of_le hpj.1 with rfl | hpj_pos
  · simp [f3FixedFirstTangentCut]
  · have hdStar : 0 < yStar + pj - yStar * pj := by nlinarith [hyStar.1, hyStar.2, hpj.2]
    have hd : 0 < pj + y - pj * y := by nlinarith [hy.1, hy.2, hpj.2]
    simp only [f3_def, hd.ne', ↓reduceIte, f3FixedFirstTangentCut]
    rw [div_pow, div_mul_eq_mul_div,
      div_add_div _ _ (sq_pos_of_pos hdStar).ne' hdStar.ne',
      div_le_div_iff₀ hd (mul_pos (sq_pos_of_pos hdStar) hdStar)]
    have hid :
        (pj ^ 2 * (y - yStar) * (yStar + pj - yStar * pj) +
            (yStar + pj - yStar * pj) ^ 2 * (pj * yStar)) * (pj + y - pj * y) -
          (pj * y) * ((yStar + pj - yStar * pj) ^ 2 * (yStar + pj - yStar * pj)) =
          pj ^ 2 * (1 - pj) * (yStar + pj - yStar * pj) * (y - yStar) ^ 2 := by ring
    have hsq : 0 ≤ pj ^ 2 * (1 - pj) * (yStar + pj - yStar * pj) * (y - yStar) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg pj) (sub_nonneg.mpr hpj.2)) hdStar.le)
        (sq_nonneg _)
    linarith

/-- First box-corner tangent hyperplane cut at `(Lj, Lk)` (Section 3.5.2, line 452). -/
noncomputable def f3BoxCornerCut1 (Lj Uj Lk : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Lk / (Lj + Lk - Lj * Lk)) ^ 2 * (p.1 - Lj) +
    (Uj / (Uj + Lk - Uj * Lk)) ^ 2 * (p.2 - Lk) +
    (Lj * Lk) / (Lj + Lk - Lj * Lk)

/-- Second box-corner tangent hyperplane cut at `(Lj, Lk)` (Section 3.5.2, line 459). -/
noncomputable def f3BoxCornerCut2 (Lj Lk Uk : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Uk / (Lj + Uk - Lj * Uk)) ^ 2 * (p.1 - Lj) +
    (Lj / (Lj + Lk - Lj * Lk)) ^ 2 * (p.2 - Lk) +
    (Lj * Lk) / (Lj + Lk - Lj * Lk)

private lemma f3_symm (x y : ℝ) : f3 (x, y) = f3 (y, x) := by
  simp only [f3_def]
  have hd : x + y - x * y = y + x - y * x := by ring
  have hm : x * y = y * x := mul_comm x y
  rw [hd, hm]

/-- Validity of `f3BoxCornerCut1 Lj Uj Lk` over the entire sub-box `[Lj, Uj] × [Lk, Uk]` when
`0 < Lj ≤ Uj ≤ 1` and `0 < Lk ≤ Uk ≤ 1` (Section 3.5.2, lines 451–454). -/
theorem f3_le_f3BoxCornerCut1 {Lj Uj Lk Uk : ℝ}
    (hLj0 : 0 < Lj) (hLjU : Lj ≤ Uj) (hUj1 : Uj ≤ 1)
    (hLk0 : 0 < Lk) (hLkU : Lk ≤ Uk) (hUk1 : Uk ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc Lj Uj ×ˢ Set.Icc Lk Uk) :
    f3 p ≤ f3BoxCornerCut1 Lj Uj Lk p := by
  have hx_mem : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hLj0.le.trans hp.1.1, hp.1.2.trans hUj1⟩
  have hy_mem : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hLk0.le.trans hp.2.1, hp.2.2.trans hUk1⟩
  have hLj_mem : Lj ∈ Set.Icc (0 : ℝ) 1 := ⟨hLj0.le, hLjU.trans hUj1⟩
  have hLk_mem : Lk ∈ Set.Icc (0 : ℝ) 1 := ⟨hLk0.le, hLkU.trans hUk1⟩
  have hstep1 : f3 (p.1, p.2) ≤ f3FixedFirstTangentCut p.1 Lk p.2 :=
    f3_le_f3FixedFirstTangentCut hx_mem hLk_mem hy_mem
  have hstep2 : f3 (p.1, Lk) ≤ f3FixedFirstTangentCut Lk Lj p.1 := by
    rw [f3_symm]
    exact f3_le_f3FixedFirstTangentCut hLk_mem hLj_mem hx_mem
  have hslope_le :
      (p.1 / (Lk + p.1 - Lk * p.1)) ^ 2 ≤ (Uj / (Uj + Lk - Uj * Lk)) ^ 2 := by
    have hd1 : 0 < Lk + p.1 - Lk * p.1 := by nlinarith [hx_mem.1, hx_mem.2, hLk_mem.2]
    have hd2 : 0 < Uj + Lk - Uj * Lk := by nlinarith [hLj0, hLjU, hLk_mem.2]
    have hratio : p.1 / (Lk + p.1 - Lk * p.1) ≤ Uj / (Uj + Lk - Uj * Lk) := by
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [hp.1.2, hLk_mem.2]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (div_nonneg hx_mem.1 hd1.le),
        abs_of_nonneg (div_nonneg (hLj0.le.trans hLjU) hd2.le)]
      exact hratio)
  have hdy : 0 ≤ p.2 - Lk := sub_nonneg.mpr hp.2.1
  have hd_corner : 0 < Lj + Lk - Lj * Lk := by nlinarith [hLj_mem.2, hLk_mem.2]
  have hd_xLk : 0 < p.1 + Lk - p.1 * Lk := by nlinarith [hx_mem.1, hx_mem.2, hLk_mem.2]
  have hf3_corner : f3 (Lj, Lk) = (Lj * Lk) / (Lj + Lk - Lj * Lk) := by
    simp [f3_def, hd_corner.ne']
  have hf3_xLk : f3 (p.1, Lk) = (p.1 * Lk) / (p.1 + Lk - p.1 * Lk) := by
    simp [f3_def, hd_xLk.ne']
  have hlin1 :
      f3FixedFirstTangentCut p.1 Lk p.2 =
        (p.1 / (Lk + p.1 - Lk * p.1)) ^ 2 * (p.2 - Lk) + f3 (p.1, Lk) := by
    rw [f3FixedFirstTangentCut, hf3_xLk]
    have hden : Lk + p.1 - Lk * p.1 = p.1 + Lk - p.1 * Lk := by ring
    rw [hden]
  have hlin2 :
      f3FixedFirstTangentCut Lk Lj p.1 =
        (Lk / (Lj + Lk - Lj * Lk)) ^ 2 * (p.1 - Lj) + f3 (Lj, Lk) := by
    rw [f3FixedFirstTangentCut, hf3_corner]
    have hden : Lj + Lk - Lj * Lk = Lk + Lj - Lk * Lj := by ring
    have hmul : Lk * Lj = Lj * Lk := mul_comm Lk Lj
    rw [hden, hmul]
  rw [f3BoxCornerCut1]
  have hslope_mul := mul_le_mul_of_nonneg_right hslope_le hdy
  linarith [hstep1, hstep2, hlin1, hlin2, hf3_corner, hslope_mul]

/-- Validity of `f3BoxCornerCut2 Lj Lk Uk` over the entire sub-box `[Lj, Uj] × [Lk, Uk]` when
`0 < Lj ≤ Uj ≤ 1` and `0 < Lk ≤ Uk ≤ 1` (Section 3.5.2, lines 458–460). -/
theorem f3_le_f3BoxCornerCut2 {Lj Uj Lk Uk : ℝ}
    (hLj0 : 0 < Lj) (hLjU : Lj ≤ Uj) (hUj1 : Uj ≤ 1)
    (hLk0 : 0 < Lk) (hLkU : Lk ≤ Uk) (hUk1 : Uk ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc Lj Uj ×ˢ Set.Icc Lk Uk) :
    f3 p ≤ f3BoxCornerCut2 Lj Lk Uk p := by
  have hswap := f3_le_f3BoxCornerCut1 hLk0 hLkU hUk1 hLj0 hLjU hUj1
    (p := p.swap) ⟨hp.2, hp.1⟩
  have hsymm : f3 p.swap = f3 p := f3_symm p.2 p.1
  rw [hsymm] at hswap
  refine hswap.trans (le_of_eq ?_)
  simp only [f3BoxCornerCut1, f3BoxCornerCut2, Prod.fst_swap, Prod.snd_swap]
  have hden1 : Lk + Lj - Lk * Lj = Lj + Lk - Lj * Lk := by ring
  have hden2 : Uk + Lj - Uk * Lj = Lj + Uk - Lj * Uk := by ring
  have hmul : Lk * Lj = Lj * Lk := mul_comm Lk Lj
  rw [hden1, hden2, hmul]
  ring

/-- First box-corner tangent hyperplane touches `f₃` at the lower-left corner `(Lj, Lk)`. -/
theorem f3BoxCornerCut1_lower_lower (Lj Uj Lk : ℝ) :
    f3BoxCornerCut1 Lj Uj Lk (Lj, Lk) = f3 (Lj, Lk) := by
  rw [f3BoxCornerCut1, f3_def]
  simp only [sub_self, mul_zero, zero_add]
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- Second box-corner tangent hyperplane touches `f₃` at the lower-left corner `(Lj, Lk)`. -/
theorem f3BoxCornerCut2_lower_lower (Lj Lk Uk : ℝ) :
    f3BoxCornerCut2 Lj Lk Uk (Lj, Lk) = f3 (Lj, Lk) := by
  rw [f3BoxCornerCut2, f3_def]
  simp only [sub_self, mul_zero, zero_add]
  split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- Strict tightening at `(Lj, Lk)` (illustrated in Figure `fig:envelopeImproved`): when
`0 < Lj < Uj ≤ 1` and `0 < Lk < Uk ≤ 1`,
`f3BoxCornerCut1 Lj Uj Lk (Lj, Lk) < f3ConcaveEnv Uj Uk (Lj, Lk)`. -/
theorem f3BoxCornerCut1_lt_f3ConcaveEnv {Lj Uj Lk Uk : ℝ}
    (hLj0 : 0 < Lj) (hLjU : Lj < Uj) (hUj1 : Uj ≤ 1)
    (hLk0 : 0 < Lk) (hLkU : Lk < Uk) (hUk1 : Uk ≤ 1) :
    f3BoxCornerCut1 Lj Uj Lk (Lj, Lk) < f3ConcaveEnv Uj Uk (Lj, Lk) := by
  rw [f3BoxCornerCut1_lower_lower, f3ConcaveEnv_def]
  have hd_f3 : 0 < Lj + Lk - Lj * Lk := by nlinarith [hLjU.le.trans hUj1, hLkU.le.trans hUk1]
  have hd1 : 0 < Lj + Lk - Uj * Lk := by nlinarith [hLjU, hUj1, hLkU.le.trans hUk1]
  have hd2 : 0 < Lj + Lk - Lj * Uk := by nlinarith [hLkU, hUk1, hLjU.le.trans hUj1]
  rw [f3_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd_f3.ne'), lt_min_iff]
  refine ⟨?_, ?_⟩
  · rw [f3Branch1, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1.ne'), div_lt_div_iff₀ hd_f3 hd1]
    dsimp only
    nlinarith [mul_pos (mul_pos hLj0 (sq_pos_of_pos hLk0)) (sub_pos.mpr hLjU)]
  · rw [f3Branch2, ite_eq_right_iff.mpr (fun h ↦ absurd h hd2.ne'), div_lt_div_iff₀ hd_f3 hd2]
    dsimp only
    nlinarith [mul_pos (mul_pos (sq_pos_of_pos hLj0) hLk0) (sub_pos.mpr hLkU)]

end LocalCuts

end Papers.arxiv_2107_13333
