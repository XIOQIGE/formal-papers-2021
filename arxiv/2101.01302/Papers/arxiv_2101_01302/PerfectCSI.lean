module

public import PaperLib.Analysis.Convex.QuasiconcaveContinuity
public import PaperLib.Optimization.Nonconvex.GoldenSectionSearch
public import Papers.arxiv_2101_01302.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Perfect-CSI Secrecy Rate Optimization and Golden-Section Search

This module formalizes Section III-A of `arXiv:2101.01302v1` for secrecy rate maximization in an
underlay cognitive radio (CR) wiretap network under perfect channel state information (CSI):

1. **Two-level optimization reformulation**: Decomposition of the fractional SINR ratio problem into
   a parametric linear inner maximization `innerFeasible` / `innerOptPower` / `innerOptVal` and a
   one-dimensional outer maximization `outerObj`, together with bidirectional global-maximizer
   equivalence (`isMaxOn_sinrRatio_of_isMaxOn_outerObj` and
   `isMaxOn_outerObj_of_isMaxOn_sinrRatio`).
2. **Closed-form global solution**: Explicit optimal secondary transmit power `optPower` and
   eavesdropper SINR threshold `optThreshold`, establishing global optimality for the outer
   objective (`isMaxOn_outerObj_optThreshold`), the fractional SINR ratio
   (`isMaxOn_sinrRatio_optPower`), and the achievable secrecy rate (`isMaxOn_secrecyRate_optPower`).
3. **Quasiconcavity, strict unimodality, and golden-section convergence**: Proof that `outerObj` is
   quasiconcave on `[0, ∞)` (`quasiconcaveOn_outerObj`) and strictly unimodal on `[0, T]` with
   mode `optThreshold` whenever `gainE < gainS` and `optThreshold ≤ T`
   (`isStrictlyUnimodalOn_outerObj`), yielding bracket invariance, `φ⁻ⁿ` error bounds, and
   convergence of golden-section probes and recovered transmit powers to `optPower`.
4. **Golden-section search pseudocode errata**: Constructive counterexamples showing that comparing
   `(1 + f(t)) / (1 + t)` instead of `f(t) / (1 + t)` reverses probe ordering when
   `1 < gainS / gainE < 2` (`alg1_wrong_ratio_counterexample`), and that the left-branch probe
   update sets both interior probes equal (`alg1_duplicate_probe_counterexample`).

## Main declarations

* `innerFeasible`, `innerOptPower`, `innerOptVal`, `innerOptPower_nonneg`,
  `innerOptPower_mem_innerFeasible`, `isMaxOn_inner_innerOptPower`, `innerOptVal_eq_closedForm`.
* `outerObj`, `outerObj_le_sinrRatio_innerOptPower`, `sinrRatio_le_outerObj_sinrE`,
  `isMaxOn_sinrRatio_of_isMaxOn_outerObj`, `isMaxOn_outerObj_of_isMaxOn_sinrRatio`.
* `optPower`, `optThreshold`, `optPower_mem_perfectFeasible`, `optThreshold_nonneg`,
  `innerOptPower_optThreshold`, `isMaxOn_outerObj_optThreshold`, `isMaxOn_sinrRatio_optPower`,
  `isMaxOn_secrecyRate_optPower`.
* `quasiconcaveOn_outerObj`, `isStrictlyUnimodalOn_outerObj`, `optThreshold_mem_goldenBracket`,
  `abs_goldenProbe_sub_optThreshold_le`, `tendsto_goldenProbe_optThreshold`,
  `tendsto_goldenPower_optPower`.
* `alg1_wrong_ratio_counterexample`, `alg1_duplicate_probe_counterexample`.

## Source correspondence

* Section III-A (`Sec_inner`): `innerFeasible`, `innerOptPower`, `innerOptVal`,
  `isMaxOn_inner_innerOptPower`, `innerOptVal_eq_closedForm`.
* Section III-A (`Sec_Outer`): `outerObj`, `isMaxOn_sinrRatio_of_isMaxOn_outerObj`,
  `isMaxOn_outerObj_of_isMaxOn_sinrRatio`, `optPower`, `optThreshold`,
  `isMaxOn_secrecyRate_optPower`, `quasiconcaveOn_outerObj`.
* Section III-A (`alg:golden`): `isStrictlyUnimodalOn_outerObj`,
  `optThreshold_mem_goldenBracket`, `abs_goldenProbe_sub_optThreshold_le`,
  `tendsto_goldenProbe_optThreshold`, `tendsto_goldenPower_optPower`,
  `alg1_wrong_ratio_counterexample`, `alg1_duplicate_probe_counterexample`.

## Formalization Notes

* In `arXiv:2101.01302v1` (Section III-A, `alg:golden`, lines 4--5), the comparison test evaluates
  `(1 + f(t₁)) / (1 + t₁) > (1 + f(t₂)) / (1 + t₂)` instead of `f(t₁) / (1 + t₁) > f(t₂) / (1 + t₂)`
  from the outer objective (`Sec_Outer`), which reverses the comparison whenever
  `1 < gainS / gainE < 2` (`alg1_wrong_ratio_counterexample`).
* In `arXiv:2101.01302v1` (Section III-A, `alg:golden`, line 4), when the left subinterval is
  selected (`b := t₂`, `t₂ := t₁`), updating `t₁ := a + c * (b - a)` with `c = (√5 - 1) / 2` sets
  `t₁ = t₂` on `[0, t_max]` (`alg1_duplicate_probe_counterexample`), rather than using the left
  golden probe `a + (1 - c) * (b - a)`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01302

open PaperLib

/-! ### Private Arithmetic and Monotonicity Helpers -/

private lemma sinrRatio_eq (p : CRNetworkParams) (P_s : ℝ) :
    p.sinrRatio P_s = (1 + p.sinrS P_s) / (1 + p.sinrE P_s) :=
  p.sinrRatio_def P_s

private lemma gainE_eq_zero_iff (p : CRNetworkParams) : p.gainE = 0 ↔ p.h_e = 0 := by
  rw [p.gainE_def, div_eq_zero_iff, Complex.normSq_eq_zero, or_iff_left p.denomE_pos.ne']

private lemma gainE_pos_of_ne_zero {p : CRNetworkParams} (he : p.h_e ≠ 0) : 0 < p.gainE :=
  lt_of_le_of_ne p.gainE_nonneg (Ne.symm (mt (gainE_eq_zero_iff p).mp he))

private lemma sinrS_nonneg_of_nonneg (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) :
    0 ≤ p.sinrS P_s := by
  rw [p.sinrS_eq_mul_gainS]
  exact mul_nonneg hP p.gainS_nonneg

private lemma sinrE_nonneg_of_nonneg (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) :
    0 ≤ p.sinrE P_s := by
  rw [p.sinrE_eq_mul_gainE]
  exact mul_nonneg hP p.gainE_nonneg

private lemma linearFrac_lt_of_one_lt {α t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂)
    (hα : 1 < α) :
    (1 + α * t₁) / (1 + t₁) < (1 + α * t₂) / (1 + t₂) := by
  have h₁ : 0 < 1 + t₁ := by linarith
  have h₂ : 0 < 1 + t₂ := by linarith
  rw [div_lt_div_iff₀ h₁ h₂]
  nlinarith

private lemma linearFrac_le_of_le_one {α t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (hα : α ≤ 1) :
    (1 + α * t₂) / (1 + t₂) ≤ (1 + α * t₁) / (1 + t₁) := by
  have h₁ : 0 < 1 + t₁ := by linarith
  have h₂ : 0 < 1 + t₂ := by linarith
  rw [div_le_div_iff₀ h₂ h₁]
  nlinarith

private lemma constDiv_strictAntiOn {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun t : ℝ ↦ c / (1 + t)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have h₁ : 0 < 1 + t₁ := by linarith [Set.mem_Ici.mp ht₁]
  exact div_lt_div_of_pos_left hc h₁ (by linarith)

private lemma quasiconcaveOn_Ici_of_mono_anti {f : ℝ → ℝ} {m : ℝ}
    (hmono : MonotoneOn f (Set.Icc 0 m)) (hanti : AntitoneOn f (Set.Ici m)) :
    QuasiconcaveOn ℝ (Set.Ici 0) f := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · rw [min_comm, add_comm]
    exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hxz : x ≤ a • x + b • y := by
    change x ≤ a * x + b * y
    nlinarith
  have hzy : a • x + b • y ≤ y := by
    change a * x + b * y ≤ y
    nlinarith
  rcases le_total (a • x + b • y) m with hzm | hmz
  · have hfxz : f x ≤ f (a • x + b • y) :=
      hmono ⟨hx0, hxz.trans hzm⟩ ⟨hx0.trans hxz, hzm⟩ hxz
    exact (min_le_left _ _).trans hfxz
  · have hfyz : f y ≤ f (a • x + b • y) :=
      hanti hmz (hmz.trans hzy) hzy
    exact (min_le_right _ _).trans hfyz

/-! ### Section 1: Inner Optimization Problem -/

/-- Feasible set of secondary transmit powers for the inner problem parameterized by the
eavesdropper SINR cap `t`. -/
def innerFeasible (p : CRNetworkParams) (t : ℝ) : Set ℝ :=
  {P_s ∈ p.perfectFeasible | p.sinrE P_s ≤ t}

/-- Definitional unfolding lemma for `innerFeasible`. -/
theorem innerFeasible_def (p : CRNetworkParams) (t : ℝ) :
    innerFeasible p t = {P_s ∈ p.perfectFeasible | p.sinrE P_s ≤ t} := rfl

/-- Membership characterization for `innerFeasible`. -/
@[simp, grind =]
theorem mem_innerFeasible_iff (p : CRNetworkParams) (t P_s : ℝ) :
    P_s ∈ innerFeasible p t ↔ P_s ∈ p.perfectFeasible ∧ p.sinrE P_s ≤ t := Iff.rfl

/-- Optimal secondary transmit power solving the inner problem for a given eavesdropper SINR cap
`t`. -/
noncomputable def innerOptPower (p : CRNetworkParams) (t : ℝ) : ℝ :=
  if p.h_e = 0 then p.maxFeasiblePower else min p.maxFeasiblePower (t / p.gainE)

/-- Definitional unfolding lemma for `innerOptPower`. -/
theorem innerOptPower_def (p : CRNetworkParams) (t : ℝ) :
    innerOptPower p t =
      if p.h_e = 0 then p.maxFeasiblePower else min p.maxFeasiblePower (t / p.gainE) := rfl

/-- Optimal value `1 + sinrS (innerOptPower p t)` of the inner problem at eavesdropper SINR cap
`t`. -/
noncomputable def innerOptVal (p : CRNetworkParams) (t : ℝ) : ℝ :=
  1 + p.sinrS (innerOptPower p t)

/-- Definitional unfolding lemma for `innerOptVal`. -/
theorem innerOptVal_def (p : CRNetworkParams) (t : ℝ) :
    innerOptVal p t = 1 + p.sinrS (innerOptPower p t) := rfl

/-- Nonnegativity of `innerOptPower p t` for any `0 ≤ t`. -/
theorem innerOptPower_nonneg (p : CRNetworkParams) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ innerOptPower p t := by
  rw [innerOptPower_def]
  split_ifs
  · exact p.maxFeasiblePower_nonneg
  · exact le_min p.maxFeasiblePower_nonneg (div_nonneg ht p.gainE_nonneg)

/-- Feasibility of `innerOptPower p t` in `innerFeasible p t` for any `0 ≤ t`. -/
theorem innerOptPower_mem_innerFeasible (p : CRNetworkParams) {t : ℝ} (ht : 0 ≤ t) :
    innerOptPower p t ∈ innerFeasible p t := by
  refine ⟨?_, ?_⟩
  · rw [p.perfectFeasible_eq_Icc, Set.mem_Icc]
    refine ⟨innerOptPower_nonneg p ht, ?_⟩
    rw [innerOptPower_def]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · rw [p.sinrE_eq_mul_gainE, innerOptPower_def]
    split_ifs with he
    · rw [(gainE_eq_zero_iff p).mpr he, mul_zero]
      exact ht
    · have hge : 0 < p.gainE := gainE_pos_of_ne_zero he
      calc min p.maxFeasiblePower (t / p.gainE) * p.gainE
          ≤ (t / p.gainE) * p.gainE := mul_le_mul_of_nonneg_right (min_le_right _ _) hge.le
        _ = t := div_mul_cancel₀ t hge.ne'

/-- Global optimality of `innerOptPower p t` for the inner problem on `innerFeasible p t` when
`0 ≤ t`. -/
theorem isMaxOn_inner_innerOptPower (p : CRNetworkParams) {t : ℝ} (ht : 0 ≤ t) :
    IsMaxOn (fun P_s ↦ 1 + p.sinrS P_s) (innerFeasible p t) (innerOptPower p t) := by
  have hnonneg : 0 ≤ innerOptPower p t := innerOptPower_nonneg p ht
  intro P_s hP
  rcases (mem_innerFeasible_iff p t P_s).mp hP with ⟨hP_feas, hE_le⟩
  rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hP_feas
  have hle : P_s ≤ innerOptPower p t := by
    rw [innerOptPower_def]
    split_ifs with he
    · exact hP_feas.2
    · have hge : 0 < p.gainE := gainE_pos_of_ne_zero he
      rw [p.sinrE_eq_mul_gainE] at hE_le
      exact le_min hP_feas.2 ((le_div_iff₀ hge).mpr hE_le)
  change 1 + p.sinrS P_s ≤ 1 + p.sinrS (innerOptPower p t)
  rw [p.sinrS_eq_mul_gainS, p.sinrS_eq_mul_gainS]
  linarith [mul_le_mul_of_nonneg_right hle p.gainS_nonneg, hnonneg]

/-- Closed-form expression for the inner optimal value `innerOptVal p t`. -/
theorem innerOptVal_eq_closedForm (p : CRNetworkParams) (t : ℝ) :
    innerOptVal p t =
      1 + p.gainS *
        (if p.h_e = 0 then p.maxFeasiblePower else min p.maxFeasiblePower (t / p.gainE)) := by
  rw [innerOptVal_def, p.sinrS_eq_mul_gainS, innerOptPower_def, mul_comm]

/-! ### Section 2: Outer Problem and Two-Level Equivalence -/

/-- Outer objective `innerOptVal p t / (1 + t)` parameterized by the eavesdropper SINR bound `t`. -/
noncomputable def outerObj (p : CRNetworkParams) (t : ℝ) : ℝ :=
  innerOptVal p t / (1 + t)

/-- Definitional unfolding lemma for `outerObj`. -/
theorem outerObj_def (p : CRNetworkParams) (t : ℝ) :
    outerObj p t = innerOptVal p t / (1 + t) := rfl

private lemma outerObj_eq (p : CRNetworkParams) (t : ℝ) :
    outerObj p t = (1 + p.gainS * innerOptPower p t) / (1 + t) := by
  rw [outerObj_def, innerOptVal_def, p.sinrS_eq_mul_gainS, mul_comm]

/-- Lower bound comparing `outerObj p t` with `p.sinrRatio (innerOptPower p t)` for `0 ≤ t`. -/
theorem outerObj_le_sinrRatio_innerOptPower (p : CRNetworkParams) {t : ℝ} (ht : 0 ≤ t) :
    outerObj p t ≤ p.sinrRatio (innerOptPower p t) := by
  have hmem := (mem_innerFeasible_iff p t _).mp (innerOptPower_mem_innerFeasible p ht)
  have hnonneg : 0 ≤ innerOptPower p t := innerOptPower_nonneg p ht
  have hs_nonneg : 0 ≤ 1 + p.sinrS (innerOptPower p t) := by
    linarith [sinrS_nonneg_of_nonneg p hnonneg]
  have he_pos : 0 < 1 + p.sinrE (innerOptPower p t) := by
    linarith [sinrE_nonneg_of_nonneg p hnonneg]
  rw [outerObj_def, innerOptVal_def, sinrRatio_eq]
  exact div_le_div_of_nonneg_left hs_nonneg he_pos (by linarith [hmem.2])

/-- Upper bound comparing `p.sinrRatio P_s` with `outerObj p (p.sinrE P_s)` for feasible powers
`P_s`. -/
theorem sinrRatio_le_outerObj_sinrE (p : CRNetworkParams) {P_s : ℝ}
    (hP : P_s ∈ p.perfectFeasible) :
    p.sinrRatio P_s ≤ outerObj p (p.sinrE P_s) := by
  have hP0 : 0 ≤ P_s := by
    rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hP
    exact hP.1
  have hE0 : 0 ≤ p.sinrE P_s := sinrE_nonneg_of_nonneg p hP0
  have hmax : 1 + p.sinrS P_s ≤ innerOptVal p (p.sinrE P_s) :=
    isMaxOn_inner_innerOptPower p hE0 ((mem_innerFeasible_iff p _ _).mpr ⟨hP, le_rfl⟩)
  have hdenom_pos : 0 < 1 + p.sinrE P_s := by linarith
  rw [sinrRatio_eq, outerObj_def]
  exact div_le_div_of_nonneg_right hmax hdenom_pos.le

/-- Any global maximizer `t_star ≥ 0` of `outerObj p` yields a global maximizer
`innerOptPower p t_star` of `p.sinrRatio` on `p.perfectFeasible`. -/
theorem isMaxOn_sinrRatio_of_isMaxOn_outerObj (p : CRNetworkParams) {t_star : ℝ}
    (ht : 0 ≤ t_star) (hmax : IsMaxOn (outerObj p) (Set.Ici 0) t_star) :
    IsMaxOn p.sinrRatio p.perfectFeasible (innerOptPower p t_star) := by
  intro P_s hP
  have hP_nonneg : 0 ≤ P_s := by
    rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hP
    exact hP.1
  have hE_nonneg : 0 ≤ p.sinrE P_s := sinrE_nonneg_of_nonneg p hP_nonneg
  calc p.sinrRatio P_s
      ≤ outerObj p (p.sinrE P_s) := sinrRatio_le_outerObj_sinrE p hP
    _ ≤ outerObj p t_star := hmax hE_nonneg
    _ ≤ p.sinrRatio (innerOptPower p t_star) := outerObj_le_sinrRatio_innerOptPower p ht

/-- Any global maximizer `P_star` of `p.sinrRatio` on `p.perfectFeasible` yields a global maximizer
`p.sinrE P_star` of `outerObj p` on `[0, ∞)`. -/
theorem isMaxOn_outerObj_of_isMaxOn_sinrRatio (p : CRNetworkParams) {P_star : ℝ}
    (hP : P_star ∈ p.perfectFeasible) (hmax : IsMaxOn p.sinrRatio p.perfectFeasible P_star) :
    IsMaxOn (outerObj p) (Set.Ici 0) (p.sinrE P_star) := by
  have hP_nonneg : 0 ≤ P_star := by
    rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hP
    exact hP.1
  have ht_star : 0 ≤ p.sinrE P_star := sinrE_nonneg_of_nonneg p hP_nonneg
  have heq : outerObj p (p.sinrE P_star) = p.sinrRatio P_star := by
    apply le_antisymm
    · exact (outerObj_le_sinrRatio_innerOptPower p ht_star).trans
        (hmax ((mem_innerFeasible_iff p _ _).mp (innerOptPower_mem_innerFeasible p ht_star)).1)
    · exact sinrRatio_le_outerObj_sinrE p hP
  intro t ht
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  rw [heq]
  exact (outerObj_le_sinrRatio_innerOptPower p ht0).trans
    (hmax ((mem_innerFeasible_iff p _ _).mp (innerOptPower_mem_innerFeasible p ht0)).1)

/-! ### Section 3: Closed-Form Optimal Solution and Global Optimality -/

/-- Closed-form optimal secondary transmit power under perfect CSI: full feasible power
`maxFeasiblePower` when `gainE < gainS`, and `0` otherwise. -/
noncomputable def optPower (p : CRNetworkParams) : ℝ :=
  if p.gainE < p.gainS then p.maxFeasiblePower else 0

/-- Definitional unfolding lemma for `optPower`. -/
theorem optPower_def (p : CRNetworkParams) :
    optPower p = if p.gainE < p.gainS then p.maxFeasiblePower else 0 := rfl

/-- Optimal eavesdropper SINR threshold `sinrE (optPower p)`. -/
noncomputable def optThreshold (p : CRNetworkParams) : ℝ :=
  p.sinrE (optPower p)

/-- Definitional unfolding lemma for `optThreshold`. -/
theorem optThreshold_def (p : CRNetworkParams) :
    optThreshold p = p.sinrE (optPower p) := rfl

/-- Feasibility of `optPower p` in `p.perfectFeasible`. -/
theorem optPower_mem_perfectFeasible (p : CRNetworkParams) :
    optPower p ∈ p.perfectFeasible := by
  rw [optPower_def]
  split_ifs
  · exact p.maxFeasiblePower_mem_perfectFeasible
  · exact p.zero_mem_perfectFeasible

/-- Nonnegativity of `optThreshold p`. -/
theorem optThreshold_nonneg (p : CRNetworkParams) : 0 ≤ optThreshold p := by
  have hmem := optPower_mem_perfectFeasible p
  rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hmem
  rw [optThreshold_def]
  exact sinrE_nonneg_of_nonneg p hmem.1

private lemma optPower_eq_max {p : CRNetworkParams} (hgain : p.gainE < p.gainS) :
    optPower p = p.maxFeasiblePower := by
  rw [optPower_def]
  split_ifs
  rfl

private lemma innerOptPower_eq_max {p : CRNetworkParams} (he : p.h_e = 0) (t : ℝ) :
    innerOptPower p t = p.maxFeasiblePower := by
  rw [innerOptPower_def]
  split_ifs
  rfl

private lemma innerOptPower_eq_min {p : CRNetworkParams} (he : p.h_e ≠ 0) (t : ℝ) :
    innerOptPower p t = min p.maxFeasiblePower (t / p.gainE) := by
  rw [innerOptPower_def]
  split_ifs with h
  · exact absurd h he
  · rfl

/-- Recovery of `optPower p` from `innerOptPower p (optThreshold p)` when `gainE < gainS`. -/
theorem innerOptPower_optThreshold (p : CRNetworkParams) (hgain : p.gainE < p.gainS) :
    innerOptPower p (optThreshold p) = optPower p := by
  rw [optThreshold_def, optPower_eq_max hgain, p.sinrE_eq_mul_gainE]
  by_cases he : p.h_e = 0
  · exact innerOptPower_eq_max he _
  · have hge : p.gainE ≠ 0 := (gainE_pos_of_ne_zero he).ne'
    rw [innerOptPower_eq_min he, mul_div_cancel_right₀ _ hge, min_self]

/-- Global optimality of `optPower p` for the fractional SINR ratio `p.sinrRatio` on
`p.perfectFeasible`. -/
theorem isMaxOn_sinrRatio_optPower (p : CRNetworkParams) :
    IsMaxOn p.sinrRatio p.perfectFeasible (optPower p) := by
  intro P_s hP
  rw [p.perfectFeasible_eq_Icc, Set.mem_Icc] at hP
  change p.sinrRatio P_s ≤ p.sinrRatio (optPower p)
  rw [sinrRatio_eq, sinrRatio_eq, p.sinrS_eq_mul_gainS, p.sinrE_eq_mul_gainE,
    p.sinrS_eq_mul_gainS, p.sinrE_eq_mul_gainE]
  have he_s : 0 < 1 + P_s * p.gainE := by
    have hnonneg := mul_nonneg hP.1 p.gainE_nonneg
    linarith
  rw [optPower_def]
  split_ifs with hgain
  · have he_max : 0 < 1 + p.maxFeasiblePower * p.gainE := by
      have hnonneg := mul_nonneg p.maxFeasiblePower_nonneg p.gainE_nonneg
      linarith
    rw [div_le_div_iff₀ he_s he_max]
    nlinarith [hP.2]
  · have hgain_le : p.gainS ≤ p.gainE := not_lt.mp hgain
    simp only [zero_mul, add_zero, div_one]
    rw [div_le_one he_s]
    nlinarith [hP.1]

/-- Global optimality of `optThreshold p` for `outerObj p` on `[0, ∞)`. -/
theorem isMaxOn_outerObj_optThreshold (p : CRNetworkParams) :
    IsMaxOn (outerObj p) (Set.Ici 0) (optThreshold p) :=
  isMaxOn_outerObj_of_isMaxOn_sinrRatio p (optPower_mem_perfectFeasible p)
    (isMaxOn_sinrRatio_optPower p)

/-- Global optimality of `optPower p` for the achievable secrecy rate `p.secrecyRate` on
`p.perfectFeasible`. -/
theorem isMaxOn_secrecyRate_optPower (p : CRNetworkParams) :
    IsMaxOn p.secrecyRate p.perfectFeasible (optPower p) :=
  p.isMaxOn_secrecyRate_of_isMaxOn_sinrRatio (optPower_mem_perfectFeasible p)
    (isMaxOn_sinrRatio_optPower p)

/-! ### Section 4: Quasiconcavity, Strict Unimodality, and Golden-Section Search -/

private lemma outerObj_strictMonoOn (p : CRNetworkParams) (hgain : p.gainE < p.gainS) :
    StrictMonoOn (outerObj p) (Set.Icc 0 (optThreshold p)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hthresh : optThreshold p = p.maxFeasiblePower * p.gainE := by
    rw [optThreshold_def, optPower_eq_max hgain, p.sinrE_eq_mul_gainE]
  by_cases he : p.h_e = 0
  · have hge0 : p.gainE = 0 := (gainE_eq_zero_iff p).mpr he
    have ht₂_le : t₂ ≤ 0 := by
      have h2 := ht₂.2
      rw [hthresh, hge0, mul_zero] at h2
      exact h2
    linarith [ht₁.1]
  · have hge : 0 < p.gainE := gainE_pos_of_ne_zero he
    have h1_le : t₁ / p.gainE ≤ p.maxFeasiblePower := (div_le_iff₀ hge).mpr (by linarith [ht₂.2])
    have h2_le : t₂ / p.gainE ≤ p.maxFeasiblePower := (div_le_iff₀ hge).mpr (by linarith [ht₂.2])
    rw [outerObj_eq, outerObj_eq, innerOptPower_eq_min he t₁, innerOptPower_eq_min he t₂,
      min_eq_right h1_le, min_eq_right h2_le]
    have hmul1 : p.gainS * (t₁ / p.gainE) = (p.gainS / p.gainE) * t₁ := by ring
    have hmul2 : p.gainS * (t₂ / p.gainE) = (p.gainS / p.gainE) * t₂ := by ring
    rw [hmul1, hmul2]
    exact linearFrac_lt_of_one_lt ht₁.1 hlt ((one_lt_div hge).mpr hgain)

private lemma outerObj_strictAntiOn (p : CRNetworkParams) (hgain : p.gainE < p.gainS) :
    StrictAntiOn (outerObj p) (Set.Ici (optThreshold p)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hthresh : optThreshold p = p.maxFeasiblePower * p.gainE := by
    rw [optThreshold_def, optPower_eq_max hgain, p.sinrE_eq_mul_gainE]
  have hpow_eq : ∀ t : ℝ, optThreshold p ≤ t → innerOptPower p t = p.maxFeasiblePower := by
    intro t ht
    rw [hthresh] at ht
    by_cases he : p.h_e = 0
    · exact innerOptPower_eq_max he t
    · have hge : 0 < p.gainE := gainE_pos_of_ne_zero he
      rw [innerOptPower_eq_min he t, min_eq_left ((le_div_iff₀ hge).mpr ht)]
  rw [outerObj_eq, outerObj_eq, hpow_eq t₁ ht₁, hpow_eq t₂ ht₂]
  have hc : 0 < 1 + p.gainS * p.maxFeasiblePower := by
    have hnonneg := mul_nonneg p.gainS_nonneg p.maxFeasiblePower_nonneg
    linarith
  exact constDiv_strictAntiOn hc ((optThreshold_nonneg p).trans ht₁)
    ((optThreshold_nonneg p).trans ht₂) hlt

private lemma outerObj_antitoneOn (p : CRNetworkParams) (hgain : ¬ p.gainE < p.gainS) :
    AntitoneOn (outerObj p) (Set.Ici 0) := by
  have hle_gain : p.gainS ≤ p.gainE := not_lt.mp hgain
  have hc : 0 < 1 + p.gainS * p.maxFeasiblePower := by
    have hnonneg := mul_nonneg p.gainS_nonneg p.maxFeasiblePower_nonneg
    linarith
  by_cases he : p.h_e = 0
  · intro t₁ ht₁ t₂ ht₂ hle
    rw [outerObj_eq, outerObj_eq, innerOptPower_eq_max he t₁, innerOptPower_eq_max he t₂]
    exact (constDiv_strictAntiOn hc).antitoneOn ht₁ ht₂ hle
  · have hge : 0 < p.gainE := gainE_pos_of_ne_zero he
    set m : ℝ := p.maxFeasiblePower * p.gainE
    have hm : 0 ≤ m := mul_nonneg p.maxFeasiblePower_nonneg hge.le
    have hp_le : ∀ t : ℝ, t ≤ m → innerOptPower p t = t / p.gainE := fun t ht ↦ by
      rw [innerOptPower_eq_min he t, min_eq_right ((div_le_iff₀ hge).mpr ht)]
    have hp_ge : ∀ t : ℝ, m ≤ t → innerOptPower p t = p.maxFeasiblePower := fun t ht ↦ by
      rw [innerOptPower_eq_min he t, min_eq_left ((le_div_iff₀ hge).mpr ht)]
    have hanti_left : AntitoneOn (outerObj p) (Set.Icc 0 m) := by
      intro t₁ ht₁ t₂ ht₂ hle
      rw [outerObj_eq, outerObj_eq, hp_le t₁ ht₁.2, hp_le t₂ ht₂.2]
      have hmul1 : p.gainS * (t₁ / p.gainE) = (p.gainS / p.gainE) * t₁ := by ring
      have hmul2 : p.gainS * (t₂ / p.gainE) = (p.gainS / p.gainE) * t₂ := by ring
      rw [hmul1, hmul2]
      exact linearFrac_le_of_le_one ht₁.1 hle ((div_le_one hge).mpr hle_gain)
    have hanti_right : AntitoneOn (outerObj p) (Set.Ici m) := by
      intro t₁ ht₁ t₂ ht₂ hle
      rw [outerObj_eq, outerObj_eq, hp_ge t₁ ht₁, hp_ge t₂ ht₂]
      exact (constDiv_strictAntiOn hc).antitoneOn (hm.trans ht₁) (hm.trans ht₂) hle
    intro t₁ ht₁ t₂ ht₂ hle
    rcases le_total t₂ m with ht₂m | hmt₂
    · exact hanti_left ⟨ht₁, hle.trans ht₂m⟩ ⟨ht₂, ht₂m⟩ hle
    · rcases le_total m t₁ with hmt₁ | ht₁m
      · exact hanti_right hmt₁ hmt₂ hle
      · exact (hanti_right le_rfl hmt₂ hmt₂).trans (hanti_left ⟨ht₁, ht₁m⟩ ⟨hm, le_rfl⟩ ht₁m)

/-- Quasiconcavity of the outer objective `outerObj p` on `[0, ∞)`. -/
theorem quasiconcaveOn_outerObj (p : CRNetworkParams) :
    QuasiconcaveOn ℝ (Set.Ici 0) (outerObj p) := by
  by_cases hgain : p.gainE < p.gainS
  · exact quasiconcaveOn_Ici_of_mono_anti
      (outerObj_strictMonoOn p hgain).monotoneOn (outerObj_strictAntiOn p hgain).antitoneOn
  · exact (outerObj_antitoneOn p hgain).quasiconcaveOn (convex_Ici 0)

/-- Quasiconvexity of the negated outer objective `-outerObj p` on `[0, ∞)`. -/
theorem quasiconvexOn_neg_outerObj (p : CRNetworkParams) :
    QuasiconvexOn ℝ (Set.Ici 0) (-outerObj p) :=
  (quasiconcaveOn_outerObj p).neg

/-- Strict unimodality of `outerObj p` on `[0, T]` with mode `optThreshold p` when
`gainE < gainS` and `optThreshold p ≤ T`. -/
theorem isStrictlyUnimodalOn_outerObj (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    (T : ℝ) (hT : optThreshold p ≤ T) :
    Optimization.GoldenSection.IsStrictlyUnimodalOn (outerObj p) 0 T (optThreshold p) := by
  rw [Optimization.GoldenSection.isStrictlyUnimodalOn_def]
  exact ⟨⟨optThreshold_nonneg p, hT⟩, outerObj_strictMonoOn p hgain,
    (outerObj_strictAntiOn p hgain).mono Set.Icc_subset_Ici_self⟩

/-- Invariance of bracket membership `optThreshold p ∈ [a_n, b_n]` across all golden-section
search iterations starting from `[0, T]`. -/
theorem optThreshold_mem_goldenBracket (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    (T : ℝ) (hT : optThreshold p ≤ T) (hT_pos : 0 < T) (n : ℕ) :
    optThreshold p ∈
      Set.Icc ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).left
        ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).right :=
  Optimization.GoldenSection.mem_Icc_iterMax_of_isStrictlyUnimodalOn hT_pos
    (isStrictlyUnimodalOn_outerObj p hgain T hT) n

/-- Geometric error bound `|leftProbe_n - optThreshold p| ≤ T / φ ^ n` for the left golden
interior probe at iteration `n`. -/
theorem abs_goldenProbe_sub_optThreshold_le (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    (T : ℝ) (hT : optThreshold p ≤ T) (hT_pos : 0 < T) (n : ℕ) :
    |((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe -
        optThreshold p| ≤
      T / Real.goldenRatio ^ n := by
  have hlt :=
    Optimization.GoldenSection.Bracket.left_lt_right_iterMax (outerObj p) (I := ⟨0, T⟩) hT_pos n
  have hmem :
      ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe ∈
        Set.Icc ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).left
          ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).right := by
    rw [Optimization.GoldenSection.Bracket.leftProbe_def]
    exact ⟨(Optimization.GoldenSection.lt_goldenLeft hlt).le,
      ((Optimization.GoldenSection.goldenLeft_lt_goldenRight hlt).trans
        (Optimization.GoldenSection.goldenRight_lt hlt)).le⟩
  simpa only [sub_zero] using
    Optimization.GoldenSection.abs_sub_le_of_isStrictlyUnimodalOn hT_pos
      (isStrictlyUnimodalOn_outerObj p hgain T hT) n hmem

/-- Convergence of the left golden interior probes to `optThreshold p`. -/
theorem tendsto_goldenProbe_optThreshold (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    (T : ℝ) (hT : optThreshold p ≤ T) (hT_pos : 0 < T) :
    Filter.Tendsto
      (fun n ↦ ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe)
      Filter.atTop (nhds (optThreshold p)) :=
  Optimization.GoldenSection.tendsto_leftProbe_iterMax_of_isStrictlyUnimodalOn hT_pos
    (isStrictlyUnimodalOn_outerObj p hgain T hT)

/-- Convergence of the inner-optimal transmit powers along the golden-section search probes to
`optPower p`. -/
theorem tendsto_goldenPower_optPower (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    (T : ℝ) (hT : optThreshold p ≤ T) (hT_pos : 0 < T) :
    Filter.Tendsto
      (fun n ↦
        innerOptPower p
          ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe)
      Filter.atTop (nhds (optPower p)) := by
  by_cases he : p.h_e = 0
  · have hconst : ∀ n : ℕ,
        innerOptPower p
            ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe =
          optPower p := fun n ↦ by
      rw [innerOptPower_eq_max he, optPower_eq_max hgain]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · let g : ℝ → ℝ := fun t ↦ min p.maxFeasiblePower (t / p.gainE)
    have hg_cont : Continuous g := Continuous.min continuous_const (continuous_id.div_const p.gainE)
    have hg_eq : ∀ t : ℝ, innerOptPower p t = g t := innerOptPower_eq_min he
    have hg_lim : g (optThreshold p) = optPower p := by
      rw [← hg_eq, innerOptPower_optThreshold p hgain]
    have htend :
        Filter.Tendsto
          (fun n ↦
            innerOptPower p
              ((Optimization.GoldenSection.Bracket.mk 0 T).iterMax (outerObj p) n).leftProbe)
          Filter.atTop (nhds (g (optThreshold p))) := by
      simpa only [Function.comp_def, ← hg_eq] using
        hg_cont.continuousAt.tendsto.comp
          (tendsto_goldenProbe_optThreshold p hgain T hT hT_pos)
    rwa [hg_lim] at htend

/-! ### Section 5: Golden-Section Search Pseudocode Errata Counterexamples -/

/-- Counterexample showing that comparing `(1 + f(t)) / (1 + t)` instead of `f(t) / (1 + t)`
reverses the ordering of two interior points in `[0, optThreshold p]` when
`1 < gainS / gainE < 2`. -/
theorem alg1_wrong_ratio_counterexample :
    ∃ (p : CRNetworkParams) (t₁ t₂ : ℝ),
      0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ optThreshold p ∧
      outerObj p t₁ < outerObj p t₂ ∧
      (1 + innerOptVal p t₂) / (1 + t₂) < (1 + innerOptVal p t₁) / (1 + t₁) := by
  let p : CRNetworkParams :=
    { g_p := 0
      g_s := 0
      g_e := 0
      h_p := 1
      h_s := 5 / 4
      h_e := 1
      P_p := 0
      σ_s_sq := 1
      σ_e_sq := 1
      q := 10
      P_t := 10
      P_p_nonneg := le_rfl
      σ_s_sq_pos := zero_lt_one
      σ_e_sq_pos := zero_lt_one
      q_nonneg := by norm_num
      P_t_nonneg := by norm_num }
  have hdenomS : p.denomS = 1 := by
    rw [p.denomS_def]
    norm_num [p]
  have hdenomE : p.denomE = 1 := by
    rw [p.denomE_def]
    norm_num [p]
  have hgainS : p.gainS = 25 / 16 := by
    rw [p.gainS_def, hdenomS]
    norm_num [p]
  have hgainE : p.gainE = 1 := by
    rw [p.gainE_def, hdenomE]
    norm_num [p]
  have hmaxP : p.maxFeasiblePower = 10 := by
    rw [p.maxFeasiblePower_def]
    norm_num [p]
  have hp0 : innerOptPower p 0 = 0 := by
    rw [innerOptPower_def]
    split_ifs with he
    · exfalso
      norm_num [p] at he
    · rw [hmaxP, hgainE]
      norm_num
  have hp1 : innerOptPower p 1 = 1 := by
    rw [innerOptPower_def]
    split_ifs with he
    · exfalso
      norm_num [p] at he
    · rw [hmaxP, hgainE]
      norm_num
  refine ⟨p, 0, 1, le_rfl, zero_lt_one, ?_, ?_, ?_⟩
  · rw [optThreshold_def, optPower_def]
    split_ifs with hgain
    · rw [hmaxP, p.sinrE_eq_mul_gainE, hgainE]
      norm_num
    · exfalso
      linarith
  · rw [outerObj_eq, outerObj_eq, hp0, hp1, hgainS]
    norm_num
  · rw [innerOptVal_def, innerOptVal_def, p.sinrS_eq_mul_gainS, p.sinrS_eq_mul_gainS,
      hp0, hp1, hgainS]
    norm_num

/-- Counterexample showing that updating `t₁ := a + c * (b_new - a)` after `b_new := t₂, t₂ := t₁`
on `[0, b]` with `c = (√5 - 1) / 2` sets both interior probes equal (`t₁ = t₂`). -/
theorem alg1_duplicate_probe_counterexample (b : ℝ) :
    let c := (Real.sqrt 5 - 1) / 2
    let t₁ := (1 - c) * b
    let t₂ := c * b
    (0 : ℝ) + c * (t₂ - 0) = t₁ := by
  intro c t₁ t₂
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : c ^ 2 = 1 - c := by
    dsimp [c]
    ring_nf
    rw [hsq]
    ring
  calc (0 : ℝ) + c * (t₂ - 0)
      = c ^ 2 * b := by dsimp [t₂]; ring
    _ = (1 - c) * b := by rw [hc]
    _ = t₁ := rfl

end Papers.arxiv_2101_01302
