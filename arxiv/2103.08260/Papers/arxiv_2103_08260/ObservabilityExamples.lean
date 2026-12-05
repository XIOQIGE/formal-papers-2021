module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Observability
public import Papers.arxiv_2103_08260.WeightExamples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete Boundary Observability Examples (`Example 4.1`)

This module formalizes `Example 4.1` (`main.tex:1053-1076`) of `arXiv:2103.08260` along with
general criteria verifying the outer log-derivative conditions `(4.0.1)`–`(4.0.2)` for power and
rescaled weights. (The closed-form Darboux–Liouville counterexample refuting the literal factor
`max{1, C_a²}` in `Lemma 3.1` is proved in `HiddenRegularityCounterexample.lean`.)

## Main declarations

* `hasOuterLogDerivBounds_of_star_eq_endpoints`, `hasOuterLogDerivBounds_powerWeight`,
  `hasOuterLogDerivBounds_symmPowerWeight`, `HasOuterLogDerivBounds.smul`: verification of the
  outer log-derivative conditions `(4.0.1)`–`(4.0.2)` for power and rescaled power weights.
* `example41Weight`, `example41Weight_a`, `example41_constants`, `example41_min_friedrichs_lt`,
  `example41_min_friedrichs_ge`, `example41_criticalTime_lt`, `example41_criticalTime_ge`,
  `tendsto_example41CriticalTimeFun_zero_right`, `tendsto_example41CriticalTimeFun_two_left`:
  complete formalization of `Example 4.1` (`main.tex:1053-1076`) on `Ω = (0, 2)` with
  `a(x) = |x - 1|^p` (`0 < p < 2`), including both regimes `p ∈ (0, 7/4)` and `p ∈ [7/4, 2)` and
  the limiting behavior `T_a ↘ 2` as `p ↘ 0` and `T_a → +∞` as `p ↗ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Outer log-derivative bounds `(4.0.1)`–`(4.0.2)` for endpoint-star weights -/

lemma hasOuterLogDerivBounds_of_star_eq_endpoints {D : SpatialDomain} (W : DegenerateWeight D)
    (h1 : W.x1Star = D.c) (h2 : W.x2Star = D.d)
    (hk1 : W.kappa1 = 1) (hk2 : W.kappa2 = 1) :
    HasOuterLogDerivBounds W := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxc : x = D.c := le_antisymm (hx.2.trans_eq h1) hx.1
    subst hxc
    have hrat := W.leftWeightRatio_le_kappa1_mul_mu1 ⟨le_rfl, D.hc_lt_one⟩
    rw [hk1, one_mul, leftWeightRatio_def] at hrat
    have h1c : 0 < 1 - D.c := sub_pos.2 D.hc_lt_one
    have hac : 0 < W.a D.c := W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne
    have hneg : -(1 - D.c) * |weightDeriv D W.a D.c| / W.a D.c ≤
        (1 - D.c) * weightDeriv D W.a D.c / W.a D.c := by
      refine div_le_div_of_nonneg_right ?_ hac.le
      nlinarith [neg_abs_le (weightDeriv D W.a D.c)]
    have hge : -W.mu1 ≤ (1 - D.c) * weightDeriv D W.a D.c / W.a D.c := by
      have : -((1 - D.c) * |weightDeriv D W.a D.c| / W.a D.c) =
          -(1 - D.c) * |weightDeriv D W.a D.c| / W.a D.c := by ring
      linarith
    rw [le_div_iff₀ hac]
    have hmul := (le_div_iff₀ hac).1 hge
    have hdiv := div_le_div_of_nonneg_right hmul h1c.le
    have hsimp : (1 - D.c) * weightDeriv D W.a D.c / (1 - D.c) = weightDeriv D W.a D.c :=
      mul_div_cancel_left₀ _ h1c.ne'
    rw [hsimp] at hdiv
    have hrew : -W.mu1 * W.a D.c / (1 - D.c) = -W.mu1 / (1 - D.c) * W.a D.c := by ring
    linarith
  · have hxd : x = D.d := le_antisymm hx.2 (h2.symm.trans_le hx.1)
    subst hxd
    have hrat := W.rightWeightRatio_le_kappa2_mul_mu2 ⟨D.one_lt_hd, le_rfl⟩
    rw [hk2, one_mul, rightWeightRatio_def] at hrat
    have hd1 : 0 < D.d - 1 := sub_pos.2 D.one_lt_hd
    have had : 0 < W.a D.d := W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne'
    have hle : (D.d - 1) * weightDeriv D W.a D.d / W.a D.d ≤ W.mu2 := by
      refine le_trans (div_le_div_of_nonneg_right ?_ had.le) hrat
      nlinarith [le_abs_self (weightDeriv D W.a D.d)]
    have hmul := (div_le_iff₀ had).1 hle
    have hdiv := div_le_div_of_nonneg_right hmul hd1.le
    rw [mul_div_cancel_left₀ _ hd1.ne'] at hdiv
    rw [div_le_iff₀ had]
    have hrew : W.mu2 * W.a D.d / (D.d - 1) = W.mu2 / (D.d - 1) * W.a D.d := by ring
    linarith

lemma hasOuterLogDerivBounds_powerWeight (D : SpatialDomain) (p₁ p₂ : ℝ)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    HasOuterLogDerivBounds (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1) :=
  hasOuterLogDerivBounds_of_star_eq_endpoints _
    (powerWeight_x1Star _ _ _ _ _ _ _) (powerWeight_x2Star _ _ _ _ _ _ _)
    (powerWeight_kappa1 _ _ _ _ _ _ _) (powerWeight_kappa2 _ _ _ _ _ _ _)

lemma hasOuterLogDerivBounds_symmPowerWeight (D : SpatialDomain) (p : ℝ)
    (hp0 : 0 < p) (hp2 : p < 2) :
    HasOuterLogDerivBounds (symmPowerWeight D p hp0 hp2) :=
  hasOuterLogDerivBounds_of_star_eq_endpoints _
    (symmPowerWeight_x1Star _ _ _ _) (symmPowerWeight_x2Star _ _ _ _)
    (symmPowerWeight_kappa1 _ _ _ _) (symmPowerWeight_kappa2 _ _ _ _)

lemma HasOuterLogDerivBounds.smul {D : SpatialDomain} {W : DegenerateWeight D}
    (h : HasOuterLogDerivBounds W) (k : ℝ) (hk : 0 < k) :
    HasOuterLogDerivBounds (W.smul k hk) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [DegenerateWeight.smul_x1Star] at hx
    rw [DegenerateWeight.smul_mu1, DegenerateWeight.smul_a]
    have hderiv : weightDeriv D (W.smul k hk).a x = k * weightDeriv D W.a x := by
      rw [weightDeriv_def, weightDeriv_def]
      exact derivWithin_const_mul_field k
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨hx.1, (hx.2.trans_lt W.hx1Star.2).le.trans D.one_lt_hd.le⟩
        (hx.2.trans_lt W.hx1Star.2).ne).ne'
    rw [hderiv, mul_div_mul_left _ _ hk.ne']
    exact h.1 x hx
  · rw [DegenerateWeight.smul_x2Star] at hx
    rw [DegenerateWeight.smul_mu2, DegenerateWeight.smul_a]
    have hderiv : weightDeriv D (W.smul k hk).a x = k * weightDeriv D W.a x := by
      rw [weightDeriv_def, weightDeriv_def]
      exact derivWithin_const_mul_field k
    have ha_ne : W.a x ≠ 0 :=
      (W.a_pos x ⟨D.hc_lt_one.le.trans (W.hx2Star.1.trans_le hx.1).le, hx.2⟩
        (W.hx2Star.1.trans_le hx.1).ne').ne'
    rw [hderiv, mul_div_mul_left _ _ hk.ne']
    exact h.2 x hx

/-! ### `Example 4.1` (`main.tex:1053-1076`): `Ω = (0, 2)` and `a(x) = |x - 1|^p` (`0 < p < 2`) -/

section Example41

private lemma dite_pos {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α}
    (hc : c) : (if h : c then a h else b h) = a hc := by
  simp [hc]

/-- Weight `a(x) = |x - 1|^p` on `Ω = (0, 2)` from `Example 4.1` (`main.tex:1055`). -/
def example41Weight (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    DegenerateWeight SpatialDomain.unitSymm :=
  symmPowerWeight SpatialDomain.unitSymm p hp0 hp2

@[simp]
lemma example41Weight_a {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (x : ℝ) :
    (example41Weight p hp0 hp2).a x = |x - 1| ^ p :=
  symmPowerWeight_a SpatialDomain.unitSymm p hp0 hp2 x

/-- Parameters and Friedrichs constants in `Example 4.1` (`main.tex:1057-1060`):
`x₁* = 0`, `x₂* = 2`, `μ_{1,a} = μ_{2,a} = p`, `C_a² = 4`, `C_a = 2`, `D_a² = 1 / (2 - p)`,
`D_a = √(1 / (2 - p))`, plus `(4.0.1)`–`(4.0.2)`. -/
theorem example41_constants {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    let W := example41Weight p hp0 hp2
    W.x1Star = 0 ∧ W.x2Star = 2 ∧ W.mu1 = p ∧ W.mu2 = p ∧
      HasOuterLogDerivBounds W ∧
      W.friedrichsCSq = 4 ∧ W.friedrichsC = 2 ∧
      W.friedrichsD ^ 2 = 1 / (2 - p) ∧ W.friedrichsD = Real.sqrt (1 / (2 - p)) := by
  dsimp only [example41Weight]
  let W := symmPowerWeight SpatialDomain.unitSymm p hp0 hp2
  have hx1 : W.x1Star = 0 := by simp [W]
  have hx2 : W.x2Star = 2 := by simp [W]
  have hmu1 : W.mu1 = p := by simp [W]
  have hmu2 : W.mu2 = p := by simp [W]
  have ha0 : W.a 0 = 1 := by rw [symmPowerWeight_a]; norm_num
  have ha2 : W.a 2 = 1 := by rw [symmPowerWeight_a]; norm_num
  have hCSq : W.friedrichsCSq = 4 := by
    rw [W.friedrichsCSq_eq_of_star_eq_endpoints (by simp [W]) (by simp [W])]
    simp only [SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d, hmu1, hmu2, ha0, ha2]
    norm_num
  have hC : W.friedrichsC = 2 := by
    rw [W.friedrichsC_def, hCSq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hD1 : W.friedrichsD1 = 1 / (2 - p) := by
    rw [W.friedrichsD1_def, hx1, SpatialDomain.unitSymm_c, hmu1, ha0]
    ring
  have hD2 : W.friedrichsD2 = 1 / (2 - p) := by
    rw [W.friedrichsD2_def, hx2, SpatialDomain.unitSymm_d, hmu2, ha2]
    ring
  have hD : W.friedrichsD = Real.sqrt (1 / (2 - p)) := by
    rw [W.friedrichsD_def, hD1, hD2, max_self]
  have hDSq : W.friedrichsD ^ 2 = 1 / (2 - p) := by
    rw [hD, Real.sq_sqrt (one_div_nonneg.2 (sub_pos.2 hp2).le)]
  exact ⟨hx1, hx2, hmu1, hmu2, hasOuterLogDerivBounds_symmPowerWeight _ p hp0 hp2,
    hCSq, hC, hDSq, hD⟩

/-- First branch of `min{D_a, C_a}` in `Example 4.1` (`main.tex:1065`): for `p ∈ (0, 7/4)`,
`min{D_a, C_a} = √(1 / (2 - p))`. -/
theorem example41_min_friedrichs_lt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (7 / 4)) :
    let W := example41Weight p hp.1 (by linarith [hp.2])
    min W.friedrichsD W.friedrichsC = Real.sqrt (1 / (2 - p)) := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, hC, -, hD⟩ := example41_constants hp.1 (by linarith [hp.2])
  rw [hD, hC]
  refine min_eq_left ?_
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  conv_rhs => rw [h2]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by linarith [hp.2])]
  linarith [hp.2]

/-- Second branch of `min{D_a, C_a}` in `Example 4.1` (`main.tex:1066`): for `p ∈ [7/4, 2)`,
`min{D_a, C_a} = 2`. -/
theorem example41_min_friedrichs_ge {p : ℝ} (hp : p ∈ Ico (7 / 4 : ℝ) 2) :
    let W := example41Weight p (by linarith [hp.1]) hp.2
    min W.friedrichsD W.friedrichsC = 2 := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, hC, -, hD⟩ := example41_constants (by linarith [hp.1]) hp.2
  rw [hD, hC]
  refine min_eq_right ?_
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  conv_lhs => rw [h2]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ (by linarith [hp.2])]
  linarith [hp.1]

/-- First branch of `T_a` in `Example 4.1` (`main.tex:1072`): for `p ∈ (0, 7/4)`,
`T_a = (p + 4 √(2 - p)) / ((2 - p) √(2 - p))`. -/
theorem example41_criticalTime_lt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (7 / 4)) :
    criticalObservabilityTime (example41Weight p hp.1 (by linarith [hp.2])) =
      (p + 4 * Real.sqrt (2 - p)) / ((2 - p) * Real.sqrt (2 - p)) := by
  have hp2 : p < 2 := by linarith [hp.2]
  obtain ⟨-, -, hmu1, hmu2, -, hCSq, -, -, -⟩ := example41_constants hp.1 hp2
  have hmin := example41_min_friedrichs_lt hp
  dsimp only at hmin
  rw [criticalObservabilityTime_def, hCSq, hmin, hmu1, hmu2, max_self, max_self,
    Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hs_pos : 0 < Real.sqrt (2 - p) := Real.sqrt_pos.2 (sub_pos.2 hp2)
  have hd_ne : 2 - p ≠ 0 := (sub_pos.2 hp2).ne'
  field_simp [hs_pos.ne', hd_ne]
  ring

/-- Second branch of `T_a` in `Example 4.1` (`main.tex:1073`): for `p ∈ [7/4, 2)`,
`T_a = 2 * ((2 + p) / (2 - p))`. -/
theorem example41_criticalTime_ge {p : ℝ} (hp : p ∈ Ico (7 / 4 : ℝ) 2) :
    criticalObservabilityTime (example41Weight p (by linarith [hp.1]) hp.2) =
      2 * ((2 + p) / (2 - p)) := by
  have hp0 : 0 < p := by linarith [hp.1]
  obtain ⟨-, -, hmu1, hmu2, -, hCSq, -, -, -⟩ := example41_constants hp0 hp.2
  have hmin := example41_min_friedrichs_ge hp
  dsimp only at hmin
  rw [criticalObservabilityTime_def, hCSq, hmin, hmu1, hmu2, max_self, max_self]
  ring

/-- Function `p ↦ T_a(p)` on `(0, 2)` (`0` outside `(0, 2)`) for the limit statements of
`Example 4.1` (`main.tex:1075`). -/
def example41CriticalTimeFun (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo (0 : ℝ) 2 then
    criticalObservabilityTime (example41Weight p hp.1 hp.2)
  else 0

theorem two_lt_example41CriticalTimeFun {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 2) :
    2 < example41CriticalTimeFun p := by
  rw [example41CriticalTimeFun, dite_pos hp]
  obtain ⟨-, -, hmu1, hmu2, -, hCSq, -, -, -⟩ := example41_constants hp.1 hp.2
  rw [criticalObservabilityTime_def, hCSq, hmu1, hmu2, max_self, max_self]
  have hden : 0 < 2 - p := sub_pos.2 hp.2
  have hmin_pos : 0 < min (example41Weight p hp.1 hp.2).friedrichsD
      (example41Weight p hp.1 hp.2).friedrichsC :=
    lt_min ((example41Weight p hp.1 hp.2).friedrichsD_pos (by rw [hmu1]; exact hp.2))
      (example41Weight p hp.1 hp.2).friedrichsC_pos
  rw [lt_div_iff₀ hden]
  nlinarith [hp.1]

/-- Limit `T_a(p) → 2` as `p ↘ 0` (`main.tex:1075`: recovery of the classical planar two-string
observability time `2`). -/
theorem tendsto_example41CriticalTimeFun_zero_right :
    Tendsto example41CriticalTimeFun (𝓝[>] 0) (𝓝 2) := by
  have hev : example41CriticalTimeFun =ᶠ[𝓝[>] 0]
      fun p ↦ (p + 4 * Real.sqrt (2 - p)) / ((2 - p) * Real.sqrt (2 - p)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 7 / 4)] with p hp
    have hp2 : p ∈ Ioo (0 : ℝ) 2 := ⟨hp.1, by linarith [hp.2]⟩
    rw [example41CriticalTimeFun, dite_pos hp2, example41_criticalTime_lt hp]
  refine Tendsto.congr' hev.symm ?_
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hcont : ContinuousAt
      (fun p : ℝ ↦ (p + 4 * Real.sqrt (2 - p)) / ((2 - p) * Real.sqrt (2 - p))) 0 := by
    refine ContinuousAt.div ?_ ?_ (by positivity)
    · exact continuousAt_id.add (continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)))
    · exact (continuousAt_const.sub continuousAt_id).mul
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id))
  have hval : ((0 : ℝ) + 4 * Real.sqrt (2 - 0)) / ((2 - 0) * Real.sqrt (2 - 0)) = 2 := by
    rw [sub_zero, zero_add]
    field_simp [hs2.ne']
    norm_num
  conv_rhs => rw [← hval]
  exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Blow-up `T_a(p) → +∞` as `p ↗ 2` (`main.tex:1075`). -/
theorem tendsto_example41CriticalTimeFun_two_left :
    Tendsto example41CriticalTimeFun (𝓝[<] 2) atTop := by
  have hev : example41CriticalTimeFun =ᶠ[𝓝[<] 2] fun p ↦ 2 * ((2 + p) / (2 - p)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (7 / 4 : ℝ) < 2)] with p hp
    have hp2 : p ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hp.1], hp.2⟩
    rw [example41CriticalTimeFun, dite_pos hp2, example41_criticalTime_ge ⟨hp.1.le, hp.2⟩]
  refine Tendsto.congr' hev.symm ?_
  rw [tendsto_atTop]
  intro B
  have hB : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let δ : ℝ := min (1 / 4) (7 / (max B 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (2 : ℝ) hδ_pos)] with p hp
  have hp_ge : 7 / 4 ≤ p := by
    have : δ ≤ 1 / 4 := min_le_left _ _
    linarith [hp.1]
  have h2p_pos : 0 < 2 - p := sub_pos.2 hp.2
  have h2p_lt : 2 - p < 7 / max B 1 := by
    have : δ ≤ 7 / max B 1 := min_le_right _ _
    linarith [hp.1]
  have hnum : (15 / 2 : ℝ) ≤ 2 * (2 + p) := by linarith
  have hdiv : max B 1 ≤ 2 * ((2 + p) / (2 - p)) := by
    rw [← mul_div_assoc, le_div_iff₀ h2p_pos]
    have hmul := mul_lt_mul_of_pos_left h2p_lt hB
    rw [mul_div_cancel₀ _ hB.ne'] at hmul
    linarith
  exact (le_max_left B 1).trans hdiv

end Example41

end Papers.arxiv_2103_08260
