/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10101.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Zero-Level Curve Systems, Level-Set Crossing, and Butterfly Periodic Orbits

This module formalizes the geometric branch-crossing framework of Section IV
(`The Duhem Butterfly Model`, lines 802–1135) of M. A. Vasquez-Beltran, B. Jayawardhana, and
R. Peletier, *Modeling and analysis of Duhem hysteresis operators with butterfly loops*
(`arXiv:2107.10101v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2107_10101`:

1. **Zero-level curve systems (`IsDuhemButterflySystem`)**:
   predicate for continuous vector fields $f_1, f_2 \in C(\mathbb{R}^2, \mathbb{R})$ satisfying
   strict Babuška vertical monotonicity (`IsBabuskaStrictMonotone`), two-sided branch regularity
   (`IsDuhemOneSidedLipschitz` and `IsDuhemBackwardLipschitz`), and continuous monotone
   zero-level curves $c_1$ (nondecreasing, $f_1(\upsilon, c_1(\upsilon)) = 0$) and $c_2$
   (nonincreasing, $f_2(\upsilon, c_2(\upsilon)) = 0$).
2. **Global sublevel barrier invariance (`globalUpBranch_le_levelCurve`,
   `globalUpBranch_lt_levelCurve`, `globalDownBranch_le_levelCurve`,
   `globalDownBranch_lt_levelCurve`)**:
   forward trapping of $\widetilde{\mathcal{Y}}_1(\upsilon; \upsilon_0, \gamma_0)$ below
   $c_1(\upsilon)$ for $\upsilon \ge \upsilon_0$ whenever $\gamma_0 \le c_1(\upsilon_0)$ (with
   strict inequality for $\upsilon > \upsilon_0$ whenever $\gamma_0 < c_1(\upsilon)$), and
   symmetric backward trapping of $\widetilde{\mathcal{Y}}_2(\upsilon; \upsilon_0, \zeta_0)$
   below $c_2(\upsilon)$ for $\upsilon \le \upsilon_0$.
3. **Reverse-direction level-set crossing (`exists_lt_globalUpBranch_eq_levelCurve`,
   `exists_gt_globalDownBranch_eq_levelCurve`, ``)**:
   under asymptotic slope dominance, backward continuation of $\widetilde{\mathcal{Y}}_1$ from
   $(\upsilon_a, c_1(\upsilon_a))$ with $c_1(\upsilon_a) < c_2(\upsilon_a)$ crosses $c_2$ at
   some $\upsilon_b < \upsilon_a$, and forward continuation of $\widetilde{\mathcal{Y}}_2$ from
   $(\upsilon_a, c_2(\upsilon_a))$ with $c_2(\upsilon_a) < c_1(\upsilon_a)$ crosses $c_1$ at
   some $\upsilon_b > \upsilon_a$.
4. **Existence of three-point intersecting butterfly periodic orbits
   (`exists_butterfly_periodicOrbit`, `exists_butterfly_periodicOrbit_of_strictMono_fst`,
   ``)**:
   whenever $c_1$ is strictly increasing and $c_2$ is strictly decreasing with a unique
   crossing $c_1(\upsilon_f) = c_2(\upsilon_f)$ and asymptotic slope dominance holds, every
   $\upsilon_{a+} < \upsilon_f$ admits $\upsilon_{a-} > \upsilon_f$ and three intersection
   abscissae $\upsilon_{\min} < \upsilon_{a+} < \upsilon_x < \upsilon_{a-} < \upsilon_{\max}$
   where the ascending and descending branches intersect and close a unique fixed point of
   `poincareMap`.
5. **Signed vertical-distance benchmark (`signedDistanceField₁`, `signedDistanceField₂`,
   `signedDistance_isDuhemButterflySystem`, `canonical_affine_butterfly_exists`)**:
   signed vertical distance constructions of Subsection IV-A (``,
   ``) and concrete affine butterfly instantiation.

## Source correspondence

* `main.tex`: Section IV (``,
  ``, ``,
  ``, and Subsection IV-A).

## Formalization notes

* In `arXiv:2107.10101v1`, Lemma IV.2 (``, lines 911–928,
  Eqs. (30)–(31)) requires asymptotic slope dominance and repaired inequality signs, and
  Proposition IV.3 (``, lines 1036–1053) requires backward branch
  regularity. Under repaired strict monotonicity in the input variable
  (`StrictMono (fun v ↦ f₁ v γ)` and `StrictMono (fun v ↦ f₂ v γ)`),
  `exists_butterfly_periodicOrbit_of_strictMono_fst` derives `StrictMono c₁`, `StrictAnti c₂`,
  and the forward crossing without requiring $c_2$ to be unbounded below, while
  `exists_butterfly_periodicOrbit` provides the version without `StrictMono` in the first
  variable using `hunbdd_c₂` (see `Papers/arxiv_2107_10101/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section ButterflySystem

/-- Predicate asserting that `(f₁, f₂)` is a continuous scalar Duhem system with strictly
decreasing `f₁(v, ·)`, strictly increasing `f₂(v, ·)`, global two-sided branch regularity, and
continuous monotone zero-level curves `c₁` (nondecreasing, `f₁ v (c₁ v) = 0`) and `c₂`
(nonincreasing, `f₂ v (c₂ v) = 0`). -/
def IsDuhemButterflySystem (f₁ f₂ : ℝ → ℝ → ℝ) (c₁ c₂ : ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry f₁) ∧
  Continuous (Function.uncurry f₂) ∧
  IsBabuskaStrictMonotone f₁ f₂ ∧
  (∃ ν₁ ν₂ : ℝ → ℝ, Continuous ν₁ ∧ Continuous ν₂ ∧ IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) ∧
  Continuous c₁ ∧
  Continuous c₂ ∧
  Monotone c₁ ∧
  Antitone c₂ ∧
  (∀ v : ℝ, f₁ v (c₁ v) = 0) ∧
  (∀ v : ℝ, f₂ v (c₂ v) = 0)

@[simp, grind =]
theorem isDuhemButterflySystem_iff (f₁ f₂ : ℝ → ℝ → ℝ) (c₁ c₂ : ℝ → ℝ) :
    IsDuhemButterflySystem f₁ f₂ c₁ c₂ ↔
      Continuous (Function.uncurry f₁) ∧
      Continuous (Function.uncurry f₂) ∧
      IsBabuskaStrictMonotone f₁ f₂ ∧
      (∃ ν₁ ν₂ : ℝ → ℝ, Continuous ν₁ ∧ Continuous ν₂ ∧ IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) ∧
      Continuous c₁ ∧
      Continuous c₂ ∧
      Monotone c₁ ∧
      Antitone c₂ ∧
      (∀ v : ℝ, f₁ v (c₁ v) = 0) ∧
      (∀ v : ℝ, f₂ v (c₂ v) = 0) :=
  Iff.rfl

namespace IsDuhemButterflySystem

theorem hf₁ {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Continuous (Function.uncurry f₁) :=
  hSys.1

theorem hf₂ {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Continuous (Function.uncurry f₂) :=
  hSys.2.1

theorem hStrict {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : IsBabuskaStrictMonotone f₁ f₂ :=
  hSys.2.2.1

theorem hBack {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) :
    ∃ ν₁ ν₂ : ℝ → ℝ, Continuous ν₁ ∧ Continuous ν₂ ∧ IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂ :=
  hSys.2.2.2.1

theorem hc₁_cont {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Continuous c₁ :=
  hSys.2.2.2.2.1

theorem hc₂_cont {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Continuous c₂ :=
  hSys.2.2.2.2.2.1

theorem hc₁_mono {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Monotone c₁ :=
  hSys.2.2.2.2.2.2.1

theorem hc₂_anti {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : Antitone c₂ :=
  hSys.2.2.2.2.2.2.2.1

theorem hzero₁ {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : ∀ v : ℝ, f₁ v (c₁ v) = 0 :=
  hSys.2.2.2.2.2.2.2.2.1

theorem hzero₂ {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : ∀ v : ℝ, f₂ v (c₂ v) = 0 :=
  hSys.2.2.2.2.2.2.2.2.2

theorem isBabuskaMonotone {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) : IsBabuskaMonotone f₁ f₂ :=
  hSys.hStrict.isBabuskaMonotone

theorem isDuhemOneSidedLipschitz {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) :
    IsDuhemOneSidedLipschitz f₁ f₂ (fun _ ↦ 0) (fun _ ↦ 0) :=
  hSys.isBabuskaMonotone.isDuhemOneSidedLipschitz

theorem f₁_pos_of_lt {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) {v γ : ℝ} (hlt : γ < c₁ v) :
    0 < f₁ v γ := by
  rw [← hSys.hzero₁ v]
  exact hSys.hStrict.1 v hlt

theorem f₁_neg_of_gt {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) {v γ : ℝ} (hlt : c₁ v < γ) :
    f₁ v γ < 0 := by
  rw [← hSys.hzero₁ v]
  exact hSys.hStrict.1 v hlt

theorem f₂_pos_of_gt {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) {v γ : ℝ} (hlt : c₂ v < γ) :
    0 < f₂ v γ := by
  rw [← hSys.hzero₂ v]
  exact hSys.hStrict.2 v hlt

theorem f₂_neg_of_lt {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) {v γ : ℝ} (hlt : γ < c₂ v) :
    f₂ v γ < 0 := by
  rw [← hSys.hzero₂ v]
  exact hSys.hStrict.2 v hlt

/-- Strict monotonicity of `f₁(·, γ)` in the input variable implies strict monotonicity of the
zero-level curve `c₁`. -/
theorem strictMono_c₁_of_strictMono_fst {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₁_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₁ v γ)) :
    StrictMono c₁ := by
  intro v₁ v₂ hv
  have hlt : f₁ v₂ (c₁ v₂) < f₁ v₂ (c₁ v₁) := by
    rw [hSys.hzero₁ v₂, ← hSys.hzero₁ v₁]
    exact hf₁_v (c₁ v₁) hv
  by_contra! hle
  exact hlt.not_ge ((hSys.hStrict.1 v₂).antitone hle)

/-- Strict monotonicity of `f₂(·, γ)` in the input variable implies strict antitonicity of the
zero-level curve `c₂`. -/
theorem strictAnti_c₂_of_strictMono_fst {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₂_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₂ v γ)) :
    StrictAnti c₂ := by
  intro v₁ v₂ hv
  have hlt : f₂ v₂ (c₂ v₂) < f₂ v₂ (c₂ v₁) := by
    rw [hSys.hzero₂ v₂, ← hSys.hzero₂ v₁]
    exact hf₂_v (c₂ v₁) hv
  by_contra! hle
  exact hlt.not_ge ((hSys.hStrict.2 v₂).monotone hle)

end IsDuhemButterflySystem

end ButterflySystem

section BarrierInvariance

/-- Weak sublevel barrier invariance for the ascending branch `globalUpBranch`:
if `γ₀ ≤ c₁ v₀`, then `globalUpBranch f₁ f₂ v₀ γ₀ v ≤ c₁ v` for all `v ≥ v₀`. -/
theorem globalUpBranch_le_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v₀ γ₀ : ℝ} (hinit : γ₀ ≤ c₁ v₀) :
    ∀ v : ℝ, v₀ ≤ v → globalUpBranch f₁ f₂ v₀ γ₀ v ≤ c₁ v := by
  intro v hv
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  by_contra! hgt
  set y : ℝ → ℝ := globalUpBranch f₁ f₂ v₀ γ₀
  have hy_cont : Continuous y :=
    continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v₀ γ₀
  have hv₀v : v₀ < v := by
    refine hv.lt_of_ne' fun heq ↦ ?_
    have hy0 : c₁ v₀ < y v₀ := heq ▸ hgt
    simp only [y, globalUpBranch_self] at hy0
    exact hy0.not_ge hinit
  let S : Set ℝ := {w ∈ Icc v₀ v | y w ≤ c₁ w}
  have hv₀S : v₀ ∈ S := ⟨⟨le_rfl, hv₀v.le⟩, by simpa only [y, globalUpBranch_self] using hinit⟩
  have hS_eq : S = Icc v₀ v ∩ {w : ℝ | 0 ≤ c₁ w - y w} := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, sub_nonneg, mem_ofPred_eq]
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (isClosed_le continuous_const (hSys.hc₁_cont.sub hy_cont))
  obtain ⟨hw₀_mem, hyw₀_le⟩ := hS_closed.csSup_mem ⟨v₀, hv₀S⟩ ⟨v, fun w hw ↦ hw.1.2⟩
  have hv₀_le : v₀ ≤ sSup S := hw₀_mem.1
  have hsSup_le : sSup S ≤ v := hw₀_mem.2
  set w₀ := sSup S
  have hw₀_lt : w₀ < v := by
    refine hsSup_le.lt_of_ne fun heq ↦ ?_
    have hyv : y v ≤ c₁ v := heq ▸ hyw₀_le
    exact hgt.not_ge hyv
  have h_mvt : ∃ ξ ∈ Ioo w₀ v, f₁ ξ (y ξ) = (y v - y w₀) / (v - w₀) :=
    exists_hasDerivAt_eq_slope y (fun w ↦ f₁ w (y w)) hw₀_lt hy_cont.continuousOn
      fun w _ ↦ hasDerivAt_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
        hBack hν₁ hν₂ v₀ γ₀ w
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge : w₀ ≤ ξ := hξ.1.le
  have hξ_le : ξ ≤ v := hξ.2.le
  have hc₁_lt : c₁ ξ < y ξ := by
    by_contra! hle_ξ
    exact hξ.1.not_ge (le_csSup ⟨v, fun w hw ↦ hw.1.2⟩ ⟨⟨hv₀_le.trans hξ_ge, hξ_le⟩, hle_ξ⟩)
  have hf₁_neg : f₁ ξ (y ξ) < 0 := hSys.f₁_neg_of_gt hc₁_lt
  have hpos : 0 < v - w₀ := sub_pos.mpr hw₀_lt
  rw [eq_div_iff hpos.ne'] at hslope
  have hy_lt : y v < y w₀ := by
    have hmul : y v - y w₀ < 0 := hslope ▸ mul_neg_of_neg_of_pos hf₁_neg hpos
    linarith
  have hc₁_le : c₁ w₀ ≤ c₁ v := hSys.hc₁_mono hw₀_lt.le
  exact hgt.not_ge (hy_lt.le.trans (hyw₀_le.trans hc₁_le))

/-- Strict sublevel barrier invariance for the ascending branch `globalUpBranch`:
if `v₀ < v` and `γ₀ < c₁ v` (which holds whenever `γ₀ < c₁ v₀`, or whenever `γ₀ ≤ c₁ v₀` and
`StrictMono c₁`), then `globalUpBranch f₁ f₂ v₀ γ₀ v < c₁ v`. -/
theorem globalUpBranch_lt_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v₀ γ₀ v : ℝ} (hv : v₀ < v) (hinit : γ₀ ≤ c₁ v₀) (hend : γ₀ < c₁ v) :
    globalUpBranch f₁ f₂ v₀ γ₀ v < c₁ v := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set y : ℝ → ℝ := globalUpBranch f₁ f₂ v₀ γ₀
  have hy_cont : Continuous y :=
    continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v₀ γ₀
  have hle_curve : ∀ s : ℝ, v₀ ≤ s → y s ≤ c₁ s := globalUpBranch_le_levelCurve hSys hinit
  have hν₁_abs_cont : ContinuousOn (fun s ↦ |ν₁ s|) (Icc v₀ v) := hν₁.abs.continuousOn
  obtain ⟨vK, _, hK⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.le) hν₁_abs_cont
  set K := |ν₁ vK|
  have hK_nonneg : 0 ≤ K := abs_nonneg _
  have hderiv_le : ∀ s ∈ Icc v₀ v, f₁ s (y s) + K * y s ≤ K * c₁ v := by
    intro s hs
    have hys_le : y s ≤ c₁ s := hle_curve s hs.1
    have hcs_le : c₁ s ≤ c₁ v := hSys.hc₁_mono hs.2
    have hf₁_le : f₁ s (y s) ≤ K * (c₁ s - y s) := by
      rcases hys_le.eq_or_lt with heq | hlt
      · simp only [heq, hSys.hzero₁ s, sub_self, mul_zero, le_rfl]
      · have hB := hBack.1 s (y s) (c₁ s)
        rw [hSys.hzero₁ s, sub_zero] at hB
        have hpos_diff : 0 < c₁ s - y s := sub_pos.mpr hlt
        have h1 : f₁ s (y s) ≤ ν₁ s * (c₁ s - y s) := by nlinarith
        have h2 : ν₁ s ≤ K := (le_abs_self _).trans (hK hs)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos_diff.le)
    have hsum : f₁ s (y s) + K * y s ≤ K * c₁ s := by linarith only [hf₁_le]
    exact hsum.trans (mul_le_mul_of_nonneg_left hcs_le hK_nonneg)
  let φ : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (c₁ v - y s)
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ (Real.exp (K * s) * (K * c₁ v - (f₁ s (y s) + K * y s))) s := by
    intro s
    have hexp : HasDerivAt (fun t ↦ Real.exp (K * t)) (Real.exp (K * s) * K) s :=
      ((hasDerivAt_id s).const_mul K |>.congr_deriv (by ring)).exp
    have hy_s := hasDerivAt_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v₀ γ₀ s
    have hdiff_s : HasDerivAt (fun t ↦ c₁ v - y t) (-f₁ s (y s)) s :=
      ((hasDerivAt_const s (c₁ v)).sub hy_s).congr_deriv (zero_sub _)
    convert hexp.mul hdiff_s using 1
    ring
  have h_mvt : ∃ ξ ∈ Ioo v₀ v,
      Real.exp (K * ξ) * (K * c₁ v - (f₁ ξ (y ξ) + K * y ξ)) =
        (φ v - φ v₀) / (v - v₀) :=
    exists_hasDerivAt_eq_slope φ
      (fun s ↦ Real.exp (K * s) * (K * c₁ v - (f₁ s (y s) + K * y s)))
      hv (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      fun s _ ↦ hφ_deriv s
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hpos_v : 0 < v - v₀ := sub_pos.mpr hv
  rw [eq_div_iff hpos_v.ne'] at hslope
  have hderiv_nonneg : 0 ≤ Real.exp (K * ξ) * (K * c₁ v - (f₁ ξ (y ξ) + K * y ξ)) :=
    mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hderiv_le ξ ⟨hξ.1.le, hξ.2.le⟩))
  have hφ0_pos : 0 < φ v₀ := by
    simp only [φ, y, globalUpBranch_self]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hend)
  have hφv_pos : 0 < φ v := by linarith [hslope, mul_nonneg hderiv_nonneg hpos_v.le, hφ0_pos]
  simp only [φ] at hφv_pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hφv_pos)

/-- Weak sublevel barrier invariance for the descending branch `globalDownBranch`:
if `ζ₀ ≤ c₂ v₀`, then `globalDownBranch f₁ f₂ v₀ ζ₀ v ≤ c₂ v` for all `v ≤ v₀`. -/
theorem globalDownBranch_le_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v₀ ζ₀ : ℝ} (hinit : ζ₀ ≤ c₂ v₀) :
    ∀ v : ℝ, v ≤ v₀ → globalDownBranch f₁ f₂ v₀ ζ₀ v ≤ c₂ v := by
  intro v hv
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  by_contra! hgt
  set z : ℝ → ℝ := globalDownBranch f₁ f₂ v₀ ζ₀
  have hz_cont : Continuous z :=
    continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v₀ ζ₀
  have hvv₀ : v < v₀ := by
    refine hv.lt_of_ne fun heq ↦ ?_
    have hz0 : c₂ v₀ < z v₀ := heq ▸ hgt
    simp only [z, globalDownBranch_self] at hz0
    exact hz0.not_ge hinit
  let S : Set ℝ := {w ∈ Icc v v₀ | z w ≤ c₂ w}
  have hv₀S : v₀ ∈ S := ⟨⟨hvv₀.le, le_rfl⟩, by simpa only [z, globalDownBranch_self] using hinit⟩
  have hS_eq : S = Icc v v₀ ∩ {w : ℝ | 0 ≤ c₂ w - z w} := by
    ext w
    simp only [S, mem_inter_iff, mem_Icc, sub_nonneg, mem_ofPred_eq]
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Icc.inter (isClosed_le continuous_const (hSys.hc₂_cont.sub hz_cont))
  obtain ⟨hw₀_mem, hzw₀_le⟩ := hS_closed.csInf_mem ⟨v₀, hv₀S⟩ ⟨v, fun w hw ↦ hw.1.1⟩
  have hv_le : v ≤ sInf S := hw₀_mem.1
  have hsInf_le : sInf S ≤ v₀ := hw₀_mem.2
  set w₀ := sInf S
  have hw₀_gt : v < w₀ := by
    refine hv_le.lt_of_ne' fun heq ↦ ?_
    have hzv : z v ≤ c₂ v := heq ▸ hzw₀_le
    exact hgt.not_ge hzv
  have h_mvt : ∃ ξ ∈ Ioo v w₀, f₂ ξ (z ξ) = (z w₀ - z v) / (w₀ - v) :=
    exists_hasDerivAt_eq_slope z (fun w ↦ f₂ w (z w)) hw₀_gt hz_cont.continuousOn
      fun w _ ↦ hasDerivAt_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ v₀ ζ₀ w
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hξ_ge : v ≤ ξ := hξ.1.le
  have hξ_le : ξ ≤ w₀ := hξ.2.le
  have hc₂_lt : c₂ ξ < z ξ := by
    by_contra! hle_ξ
    exact hξ.2.not_ge (csInf_le ⟨v, fun w hw ↦ hw.1.1⟩ ⟨⟨hξ_ge, hξ_le.trans hsInf_le⟩, hle_ξ⟩)
  have hf₂_pos : 0 < f₂ ξ (z ξ) := hSys.f₂_pos_of_gt hc₂_lt
  have hpos : 0 < w₀ - v := sub_pos.mpr hw₀_gt
  rw [eq_div_iff hpos.ne'] at hslope
  have hz_lt : z v < z w₀ := by
    have hmul : 0 < z w₀ - z v := hslope ▸ mul_pos hf₂_pos hpos
    linarith
  have hc₂_le : c₂ w₀ ≤ c₂ v := hSys.hc₂_anti hw₀_gt.le
  exact hgt.not_ge (hz_lt.le.trans (hzw₀_le.trans hc₂_le))

/-- Strict sublevel barrier invariance for the descending branch `globalDownBranch`:
if `v < v₀` and `ζ₀ < c₂ v` (which holds whenever `ζ₀ < c₂ v₀`, or whenever `ζ₀ ≤ c₂ v₀` and
`StrictAnti c₂`), then `globalDownBranch f₁ f₂ v₀ ζ₀ v < c₂ v`. -/
theorem globalDownBranch_lt_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v₀ ζ₀ v : ℝ} (hv : v < v₀) (hinit : ζ₀ ≤ c₂ v₀) (hend : ζ₀ < c₂ v) :
    globalDownBranch f₁ f₂ v₀ ζ₀ v < c₂ v := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set z : ℝ → ℝ := globalDownBranch f₁ f₂ v₀ ζ₀
  have hz_cont : Continuous z :=
    continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v₀ ζ₀
  have hle_curve : ∀ s : ℝ, s ≤ v₀ → z s ≤ c₂ s := globalDownBranch_le_levelCurve hSys hinit
  have hν₂_abs_cont : ContinuousOn (fun s ↦ |ν₂ s|) (Icc v v₀) := hν₂.abs.continuousOn
  obtain ⟨vK, _, hK⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.le) hν₂_abs_cont
  set K := |ν₂ vK|
  have hK_nonneg : 0 ≤ K := abs_nonneg _
  have hderiv_ge : ∀ s ∈ Icc v v₀, -K * c₂ v ≤ f₂ s (z s) - K * z s := by
    intro s hs
    have hzs_le : z s ≤ c₂ s := hle_curve s hs.2
    have hcs_le : c₂ s ≤ c₂ v := hSys.hc₂_anti hs.1
    have hf₂_ge : -K * (c₂ s - z s) ≤ f₂ s (z s) := by
      rcases hzs_le.eq_or_lt with heq | hlt
      · simp only [heq, hSys.hzero₂ s, sub_self, mul_zero, le_rfl]
      · have hB := hBack.2 s (z s) (c₂ s)
        rw [hSys.hzero₂ s, sub_zero] at hB
        have hpos_diff : 0 < c₂ s - z s := sub_pos.mpr hlt
        have h1 : -ν₂ s * (c₂ s - z s) ≤ f₂ s (z s) := by nlinarith
        have h2 : ν₂ s ≤ K := (le_abs_self _).trans (hK hs)
        have h3 : -K * (c₂ s - z s) ≤ -ν₂ s * (c₂ s - z s) := by nlinarith
        exact h3.trans h1
    have hsub : -K * c₂ s ≤ f₂ s (z s) - K * z s := by linarith only [hf₂_ge]
    have hneg_le : -K * c₂ v ≤ -K * c₂ s :=
      mul_le_mul_of_nonpos_left hcs_le (neg_nonpos.mpr hK_nonneg)
    exact hneg_le.trans hsub
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (c₂ v - z s)
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ (Real.exp (-K * s) * (-K * c₂ v - (f₂ s (z s) - K * z s))) s := by
    intro s
    have hexp : HasDerivAt (fun t ↦ Real.exp (-K * t)) (Real.exp (-K * s) * (-K)) s :=
      ((hasDerivAt_id s).const_mul (-K) |>.congr_deriv (by ring)).exp
    have hz_s := hasDerivAt_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const
      continuous_const hBack hν₁ hν₂ v₀ ζ₀ s
    have hdiff_s : HasDerivAt (fun t ↦ c₂ v - z t) (-f₂ s (z s)) s :=
      ((hasDerivAt_const s (c₂ v)).sub hz_s).congr_deriv (zero_sub _)
    convert hexp.mul hdiff_s using 1
    ring
  have h_mvt : ∃ ξ ∈ Ioo v v₀,
      Real.exp (-K * ξ) * (-K * c₂ v - (f₂ ξ (z ξ) - K * z ξ)) =
        (ψ v₀ - ψ v) / (v₀ - v) :=
    exists_hasDerivAt_eq_slope ψ
      (fun s ↦ Real.exp (-K * s) * (-K * c₂ v - (f₂ s (z s) - K * z s)))
      hv (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      fun s _ ↦ hψ_deriv s
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have hpos_v : 0 < v₀ - v := sub_pos.mpr hv
  rw [eq_div_iff hpos_v.ne'] at hslope
  have hderiv_nonpos : Real.exp (-K * ξ) * (-K * c₂ v - (f₂ ξ (z ξ) - K * z ξ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hderiv_ge ξ ⟨hξ.1.le, hξ.2.le⟩))
  have hψ0_pos : 0 < ψ v₀ := by
    simp only [ψ, z, globalDownBranch_self]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hend)
  have hψv_pos : 0 < ψ v := by
    linarith [hslope, mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos hpos_v.le, hψ0_pos]
  simp only [ψ] at hψv_pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hψv_pos)

end BarrierInvariance

section LevelSetCrossing

/-- Reverse-direction level-set crossing for the ascending branch:
if `c₁ v_a < c₂ v_a` and `(c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s (c₁ v_a) → +∞` as `v → -∞`,
then there exists `v_b < v_a` such that `globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b`. -/
theorem exists_lt_globalUpBranch_eq_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v_a : ℝ} (h_below : c₁ v_a < c₂ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s (c₁ v_a))
      atBot atTop) :
    ∃ v_b : ℝ, v_b < v_a ∧ globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set γ_a := c₁ v_a
  set γ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a γ_a
  have hγ_cont : Continuous γ :=
    continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a γ_a
  have hge_c₁ : ∀ v : ℝ, v ≤ v_a → c₁ v ≤ γ v := by
    intro v hv
    by_contra! hlt
    rcases eq_or_lt_of_le hv with rfl | hlt_v
    · simp only [γ, globalUpBranch_self] at hlt
      exact absurd rfl hlt.ne
    · have htrans := globalUpBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
        hBack hν₁ hν₂ v_a γ_a v v_a
      rw [globalUpBranch_self] at htrans
      have hbar := globalUpBranch_lt_levelCurve hSys hlt_v hlt.le
        (hlt.trans_le (hSys.hc₁_mono hlt_v.le))
      have hcontr : c₁ v_a < c₁ v_a := by
        dsimp only [γ, γ_a] at htrans hbar
        linarith [hbar, htrans]
      exact lt_irrefl _ hcontr
  have hge_γa : ∀ v : ℝ, v ≤ v_a → γ_a ≤ γ v := by
    intro v hv
    have hsub := globalUpBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
      continuous_const hBack hν₁ hν₂ v_a γ_a v v_a
    have hint_nonpos : ∫ s in v..v_a, f₁ s (γ s) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hv fun s hs ↦ neg_nonneg.mpr ?_
      have hcs : c₁ s ≤ γ s := hge_c₁ s hs.2
      rw [← hSys.hzero₁ s]
      exact (hSys.hStrict.1 s).antitone hcs
    have hself : globalUpBranch f₁ f₂ v_a γ_a v_a = γ_a := globalUpBranch_self f₁ f₂ v_a γ_a
    dsimp only [γ]
    linarith [hsub, hint_nonpos, hself]
  have hlower : ∀ v : ℝ, v ≤ v_a →
      (γ_a - c₂ v_a) + ((c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) ≤ γ v - c₂ v := by
    intro v hv
    have hsub := globalUpBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
      continuous_const hBack hν₁ hν₂ v_a γ_a v v_a
    have hi1 : IntervalIntegrable (fun s ↦ f₁ s (γ s)) volume v v_a :=
      (hSys.hf₁.comp (continuous_id.prodMk hγ_cont)).intervalIntegrable v v_a
    have hi2 : IntervalIntegrable (fun s ↦ f₁ s γ_a) volume v v_a :=
      (hSys.hf₁.comp (continuous_id.prodMk continuous_const)).intervalIntegrable v v_a
    have hint_mono : ∫ s in v..v_a, f₁ s (γ s) ≤ ∫ s in v..v_a, f₁ s γ_a := by
      refine intervalIntegral.integral_mono_on hv hi1 hi2 fun s hs ↦ ?_
      exact (hSys.hStrict.1 s).antitone (hge_γa s hs.2)
    have hself : globalUpBranch f₁ f₂ v_a γ_a v_a = γ_a := globalUpBranch_self f₁ f₂ v_a γ_a
    dsimp only [γ]
    linarith only [hsub, hint_mono, hself]
  rw [tendsto_atBot_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom (c₂ v_a - γ_a + 1)
  set v₁ := min N (v_a - 1)
  have hv₁_lt : v₁ < v_a := by linarith [min_le_right N (v_a - 1)]
  have hv₁_ge : c₂ v_a - γ_a + 1 ≤ (c₂ v_a - c₂ v₁) - ∫ s in v₁..v_a, f₁ s γ_a :=
    hN v₁ (min_le_left N (v_a - 1))
  have hpos_v₁ : 0 < γ v₁ - c₂ v₁ := by
    linarith [hlower v₁ hv₁_lt.le, hv₁_ge]
  have hneg_va : γ v_a - c₂ v_a < 0 := by
    simp only [γ, globalUpBranch_self]
    exact sub_neg.mpr h_below
  obtain ⟨v_b, hv_b_mem, hv_b_eq⟩ := intermediate_value_Icc' hv₁_lt.le
    (hγ_cont.sub hSys.hc₂_cont).continuousOn ⟨hneg_va.le, hpos_v₁.le⟩
  refine ⟨v_b, ?_, sub_eq_zero.mp hv_b_eq⟩
  refine hv_b_mem.2.lt_of_ne fun heq ↦ ?_
  have hz : γ v_a - c₂ v_a = 0 := heq ▸ hv_b_eq
  linarith

/-- Reverse-direction level-set crossing for the descending branch:
if `c₂ v_a < c₁ v_a` and `(c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s (c₂ v_a) → +∞` as `v → +∞`,
then there exists `v_b > v_a` such that `globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b`. -/
theorem exists_gt_globalDownBranch_eq_levelCurve {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v_a : ℝ} (h_below : c₂ v_a < c₁ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s (c₂ v_a))
      atTop atTop) :
    ∃ v_b : ℝ, v_a < v_b ∧ globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set ζ_a := c₂ v_a
  set ζ : ℝ → ℝ := globalDownBranch f₁ f₂ v_a ζ_a
  have hζ_cont : Continuous ζ :=
    continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a ζ_a
  have hge_c₂ : ∀ v : ℝ, v_a ≤ v → c₂ v ≤ ζ v := by
    intro v hv
    by_contra! hlt
    rcases eq_or_lt_of_le hv with rfl | hlt_v
    · simp only [ζ, globalDownBranch_self] at hlt
      exact absurd rfl hlt.ne
    · have htrans := globalDownBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ v_a ζ_a v v_a
      rw [globalDownBranch_self] at htrans
      have hbar := globalDownBranch_lt_levelCurve hSys hlt_v hlt.le
        (hlt.trans_le (hSys.hc₂_anti hlt_v.le))
      have hcontr : c₂ v_a < c₂ v_a := by
        dsimp only [ζ, ζ_a] at htrans hbar
        linarith [hbar, htrans]
      exact lt_irrefl _ hcontr
  have hge_ζa : ∀ v : ℝ, v_a ≤ v → ζ_a ≤ ζ v := by
    intro v hv
    have hsub := globalDownBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
      continuous_const hBack hν₁ hν₂ v_a ζ_a v_a v
    have hint_nonneg : 0 ≤ ∫ s in v_a..v, f₂ s (ζ s) := by
      refine intervalIntegral.integral_nonneg hv fun s hs ↦ ?_
      have hcs : c₂ s ≤ ζ s := hge_c₂ s hs.1
      rw [← hSys.hzero₂ s]
      exact (hSys.hStrict.2 s).monotone hcs
    have hself : globalDownBranch f₁ f₂ v_a ζ_a v_a = ζ_a := globalDownBranch_self f₁ f₂ v_a ζ_a
    dsimp only [ζ]
    linarith [hsub, hint_nonneg, hself]
  have hlower : ∀ v : ℝ, v_a ≤ v →
      (ζ_a - c₁ v_a) + ((c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) ≤ ζ v - c₁ v := by
    intro v hv
    have hsub := globalDownBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
      continuous_const hBack hν₁ hν₂ v_a ζ_a v_a v
    have hi1 : IntervalIntegrable (fun s ↦ f₂ s (ζ s)) volume v_a v :=
      (hSys.hf₂.comp (continuous_id.prodMk hζ_cont)).intervalIntegrable v_a v
    have hi2 : IntervalIntegrable (fun s ↦ f₂ s ζ_a) volume v_a v :=
      (hSys.hf₂.comp (continuous_id.prodMk continuous_const)).intervalIntegrable v_a v
    have hint_mono : ∫ s in v_a..v, f₂ s ζ_a ≤ ∫ s in v_a..v, f₂ s (ζ s) := by
      refine intervalIntegral.integral_mono_on hv hi2 hi1 fun s hs ↦ ?_
      exact (hSys.hStrict.2 s).monotone (hge_ζa s hs.1)
    have hself : globalDownBranch f₁ f₂ v_a ζ_a v_a = ζ_a := globalDownBranch_self f₁ f₂ v_a ζ_a
    dsimp only [ζ]
    linarith only [hsub, hint_mono, hself]
  rw [tendsto_atTop_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom (c₁ v_a - ζ_a + 1)
  set v₁ := max N (v_a + 1)
  have hv₁_gt : v_a < v₁ := by linarith [le_max_right N (v_a + 1)]
  have hv₁_ge : c₁ v_a - ζ_a + 1 ≤ (c₁ v_a - c₁ v₁) + ∫ s in v_a..v₁, f₂ s ζ_a :=
    hN v₁ (le_max_left N (v_a + 1))
  have hpos_v₁ : 0 < ζ v₁ - c₁ v₁ := by
    linarith [hlower v₁ hv₁_gt.le, hv₁_ge]
  have hneg_va : ζ v_a - c₁ v_a < 0 := by
    simp only [ζ, globalDownBranch_self]
    exact sub_neg.mpr h_below
  obtain ⟨v_b, hv_b_mem, hv_b_eq⟩ := intermediate_value_Icc hv₁_gt.le
    (hζ_cont.sub hSys.hc₁_cont).continuousOn ⟨hneg_va.le, hpos_v₁.le⟩
  refine ⟨v_b, ?_, sub_eq_zero.mp hv_b_eq⟩
  refine hv_b_mem.1.lt_of_ne' fun heq ↦ ?_
  have hz : ζ v_a - c₁ v_a = 0 := heq ▸ hv_b_eq
  linarith

end LevelSetCrossing

section ButterflyPeriodicOrbit

private lemma continuous_globalUpBranch_sys {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) (v₀ γ₀ : ℝ) :
    Continuous (globalUpBranch f₁ f₂ v₀ γ₀) := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  exact continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hSys.isDuhemOneSidedLipschitz
    continuous_const continuous_const hBack hν₁ hν₂ v₀ γ₀

private lemma strictMonoOn_globalUpBranch_Ici {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) (hc₁_strict : StrictMono c₁) (v_a_plus : ℝ) :
    StrictMonoOn (globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)) (Ici v_a_plus) := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set γ₁ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  have hγ₁_cont : Continuous γ₁ := continuous_globalUpBranch_sys hSys v_a_plus (c₁ v_a_plus)
  have hγ₁_below : ∀ v : ℝ, v_a_plus < v → γ₁ v < c₁ v := fun v hv ↦
    globalUpBranch_lt_levelCurve hSys hv le_rfl (hc₁_strict hv)
  intro a ha b hb hab
  have h_mvt : ∃ ξ ∈ Ioo a b, f₁ ξ (γ₁ ξ) = (γ₁ b - γ₁ a) / (b - a) :=
    exists_hasDerivAt_eq_slope γ₁ (fun w ↦ f₁ w (γ₁ w)) hab hγ₁_cont.continuousOn
      fun w _ ↦ hasDerivAt_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ v_a_plus (c₁ v_a_plus) w
  obtain ⟨ξ, hξ, hslope⟩ := h_mvt
  have haξ : v_a_plus < ξ := ha.trans_lt hξ.1
  have hf₁_pos : 0 < f₁ ξ (γ₁ ξ) := hSys.f₁_pos_of_lt (hγ₁_below ξ haξ)
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [eq_div_iff hpos.ne'] at hslope
  linarith [mul_pos hf₁_pos hpos]

private lemma exists_right_crossing_of_ge {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hc₁_strict : StrictMono c₁) (hc₂_strict : StrictAnti c₂)
    {v_f v_a_plus v_hi : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (ha_plus : v_a_plus < v_f) (ha_plus_lt_hi : v_a_plus < v_hi)
    (hγ₁_hi_ge : c₂ v_hi ≤ globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_hi) :
    ∃ v_c_plus : ℝ,
      v_f < v_c_plus ∧ globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_c_plus = c₂ v_c_plus := by
  set γ₁ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  have hγ₁_cont : Continuous γ₁ := continuous_globalUpBranch_sys hSys v_a_plus (c₁ v_a_plus)
  have hc_lt_of_lt : ∀ v : ℝ, v < v_f → c₁ v < c₂ v := fun v hv ↦
    (hc₁_strict hv).trans (hcross ▸ hc₂_strict hv)
  have hγ₁_below : ∀ v : ℝ, v_a_plus < v → γ₁ v < c₁ v := fun v hv ↦
    globalUpBranch_lt_levelCurve hSys hv le_rfl (hc₁_strict hv)
  have hγ₁_init_lt : γ₁ v_a_plus - c₂ v_a_plus < 0 := by
    have h2 : γ₁ v_a_plus = c₁ v_a_plus := globalUpBranch_self f₁ f₂ v_a_plus (c₁ v_a_plus)
    linarith [hc_lt_of_lt v_a_plus ha_plus]
  obtain ⟨v_c_plus, hv_c_plus_mem, hv_c_plus_eq⟩ := intermediate_value_Icc ha_plus_lt_hi.le
    (hγ₁_cont.sub hSys.hc₂_cont).continuousOn ⟨hγ₁_init_lt.le, sub_nonneg.mpr hγ₁_hi_ge⟩
  have ha_plus_lt_c_plus : v_a_plus < v_c_plus := by
    refine hv_c_plus_mem.1.lt_of_ne' fun heq ↦ ?_
    have hz : γ₁ v_a_plus - c₂ v_a_plus = 0 := heq ▸ hv_c_plus_eq
    linarith [hγ₁_init_lt]
  have hγ₁_c_plus : γ₁ v_c_plus = c₂ v_c_plus := sub_eq_zero.mp hv_c_plus_eq
  refine ⟨v_c_plus, ?_, hγ₁_c_plus⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 : γ₁ v_f < c₁ v_f := hγ₁_below v_f (heq ▸ ha_plus_lt_c_plus)
    have h2 : γ₁ v_f = c₂ v_f := heq ▸ hγ₁_c_plus
    linarith [h1, h2, hcross]
  · have h1 : γ₁ v_c_plus < c₁ v_c_plus := hγ₁_below v_c_plus ha_plus_lt_c_plus
    have h2 := hc_lt_of_lt v_c_plus hlt
    linarith [hγ₁_c_plus, h1, h2]

private lemma exists_butterfly_periodicOrbit_of_right_crossing {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hc₁_strict : StrictMono c₁) (hc₂_strict : StrictAnti c₂)
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    {v_a_plus v_c_plus : ℝ} (ha_plus : v_a_plus < v_f) (hf_lt_c_plus : v_f < v_c_plus)
    (hγ₁_c_plus : globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_c_plus = c₂ v_c_plus) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧ v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_min =
        globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_min ∧
      globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_x =
        globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_x ∧
      globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_max =
        globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_max ∧
      poincareMap f₁ f₂ v_min v_max (globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_min) =
        globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_min := by
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set γ₁ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  have hγ₁_cont : Continuous γ₁ := continuous_globalUpBranch_sys hSys v_a_plus (c₁ v_a_plus)
  have hc_lt_of_lt : ∀ v : ℝ, v < v_f → c₁ v < c₂ v := fun v hv ↦
    (hc₁_strict hv).trans (hcross ▸ hc₂_strict hv)
  have hc_lt_of_gt : ∀ v : ℝ, v_f < v → c₂ v < c₁ v := fun v hv ↦
    (hc₂_strict hv).trans (hcross ▸ hc₁_strict hv)
  -- Step 1: Left crossing v_b_plus < v_a_plus of γ₁ with c₂
  obtain ⟨v_b_plus, hb_plus_lt, hb_plus_eq⟩ :=
    exists_lt_globalUpBranch_eq_levelCurve hSys (hc_lt_of_lt v_a_plus ha_plus)
      (hdom_left v_a_plus (c₁ v_a_plus))
  have hγ₁_below : ∀ v : ℝ, v_a_plus < v → γ₁ v < c₁ v := fun v hv ↦
    globalUpBranch_lt_levelCurve hSys hv le_rfl (hc₁_strict hv)
  have hγ₁_strictMono : StrictMonoOn γ₁ (Ici v_a_plus) :=
    strictMonoOn_globalUpBranch_Ici hSys hc₁_strict v_a_plus
  have ha_plus_lt_c_plus : v_a_plus < v_c_plus := ha_plus.trans hf_lt_c_plus
  -- Step 2: Reference descending branch Γ₂ref from (v_c_plus, c₂ v_c_plus)
  set Γ₂ref : ℝ → ℝ := globalDownBranch f₁ f₂ v_c_plus (c₂ v_c_plus)
  have hΓ₂ref_cont : Continuous Γ₂ref :=
    continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_c_plus (c₂ v_c_plus)
  have hΓ₂ref_below : ∀ v : ℝ, v < v_c_plus → Γ₂ref v < c₂ v := fun v hv ↦
    globalDownBranch_lt_levelCurve hSys hv le_rfl (hc₂_strict hv)
  have hΓ₂ref_strictAnti : StrictAntiOn Γ₂ref (Iic v_c_plus) := by
    intro a ha b hb hab
    have h_mvt : ∃ ξ ∈ Ioo a b, f₂ ξ (Γ₂ref ξ) = (Γ₂ref b - Γ₂ref a) / (b - a) :=
      exists_hasDerivAt_eq_slope Γ₂ref (fun w ↦ f₂ w (Γ₂ref w)) hab hΓ₂ref_cont.continuousOn
        fun w _ ↦ hasDerivAt_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const
          continuous_const hBack hν₁ hν₂ v_c_plus (c₂ v_c_plus) w
    obtain ⟨ξ, hξ, hslope⟩ := h_mvt
    have hξb : ξ < v_c_plus := hξ.2.trans_le hb
    have hf₂_neg : f₂ ξ (Γ₂ref ξ) < 0 := hSys.f₂_neg_of_lt (hΓ₂ref_below ξ hξb)
    have hpos : 0 < b - a := sub_pos.mpr hab
    rw [eq_div_iff hpos.ne'] at hslope
    linarith [mul_neg_of_neg_of_pos hf₂_neg hpos]
  have hΓ₂ref_a_plus_gt : γ₁ v_a_plus < Γ₂ref v_a_plus := by
    have h1 : Γ₂ref v_c_plus < Γ₂ref v_a_plus :=
      hΓ₂ref_strictAnti ha_plus_lt_c_plus.le le_rfl ha_plus_lt_c_plus
    have h2 : Γ₂ref v_c_plus = c₂ v_c_plus := globalDownBranch_self f₁ f₂ v_c_plus (c₂ v_c_plus)
    have h3 : γ₁ v_a_plus < γ₁ v_c_plus :=
      hγ₁_strictMono le_rfl ha_plus_lt_c_plus.le ha_plus_lt_c_plus
    linarith [h1, h2, h3, hγ₁_c_plus]
  let η : ℝ → ℝ := fun w ↦ globalDownBranch f₁ f₂ w (c₂ w) v_c_plus
  have hη_tend : Tendsto η (𝓝[>] v_c_plus) (𝓝 (c₂ v_c_plus)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hbox_comp : IsCompact (Icc v_c_plus (v_c_plus + 1) ×ˢ
        Icc (c₂ (v_c_plus + 1)) (c₂ v_c_plus)) :=
      isCompact_Icc.prod isCompact_Icc
    have hf₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |f₂ p.1 p.2|)
        (Icc v_c_plus (v_c_plus + 1) ×ˢ Icc (c₂ (v_c_plus + 1)) (c₂ v_c_plus)) :=
      hSys.hf₂.abs.continuousOn
    obtain ⟨pC, _, hpC⟩ := hbox_comp.exists_isMaxOn
      ((nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr (hSys.hc₂_anti (by linarith))))
      hf₂_cont
    set C := |f₂ pC.1 pC.2|
    have hC_nonneg : 0 ≤ C := abs_nonneg _
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hSys.hc₂_cont.continuousAt
      (ε / 2) (half_pos hε)
    refine ⟨min (min 1 δ_c) ((ε / 2) / (C + 1)),
      lt_min (lt_min zero_lt_one hδ_c_pos) (div_pos (half_pos hε) (by positivity)),
      fun {w} hw_gt hw ↦ ?_⟩
    have hvc_lt_w : v_c_plus < w := hw_gt
    have hw_sub_lt1 : w - v_c_plus < 1 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvc_lt_w)] at hw
      exact hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hw_dc : dist w v_c_plus < δ_c :=
      hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hw_sub_eps : w - v_c_plus < (ε / 2) / (C + 1) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvc_lt_w)] at hw
      exact hw.trans_le (min_le_right _ _)
    set zw : ℝ → ℝ := globalDownBranch f₁ f₂ w (c₂ w)
    have hzw_cont : Continuous zw :=
      continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
        hBack hν₁ hν₂ w (c₂ w)
    have h_mvt : ∃ ξ ∈ Ioo v_c_plus w, f₂ ξ (zw ξ) = (zw w - zw v_c_plus) / (w - v_c_plus) :=
      exists_hasDerivAt_eq_slope zw (fun s ↦ f₂ s (zw s)) hvc_lt_w hzw_cont.continuousOn
        fun s _ ↦ hasDerivAt_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const
          continuous_const hBack hν₁ hν₂ w (c₂ w) s
    obtain ⟨ξ, hξ, hslope⟩ := h_mvt
    have hpos_sub : 0 < w - v_c_plus := sub_pos.mpr hvc_lt_w
    have hself_w : zw w = c₂ w := globalDownBranch_self f₁ f₂ w (c₂ w)
    rw [eq_div_iff hpos_sub.ne', hself_w] at hslope
    have hξ_mem : ξ ∈ Icc v_c_plus (v_c_plus + 1) :=
      ⟨hξ.1.le, by linarith [hξ.2, hw_sub_lt1]⟩
    have hzw_le : zw ξ ≤ c₂ ξ :=
      globalDownBranch_le_levelCurve hSys (v₀ := w) (ζ₀ := c₂ w) le_rfl ξ hξ.2.le
    have hzw_ge : c₂ w ≤ zw ξ := by
      have hsub2 := globalDownBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ w (c₂ w) ξ w
      have hint_le : ∫ r in ξ..w, f₂ r (zw r) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hξ.2.le fun r hr ↦ neg_nonneg.mpr ?_
        rw [← hSys.hzero₂ r]
        exact (hSys.hStrict.2 r).monotone
          (globalDownBranch_le_levelCurve hSys (v₀ := w) (ζ₀ := c₂ w) le_rfl r hr.2)
      dsimp only [zw] at hsub2 hint_le
      linarith [hsub2, hint_le, hself_w]
    have hzw_mem : zw ξ ∈ Icc (c₂ (v_c_plus + 1)) (c₂ v_c_plus) :=
      ⟨(hSys.hc₂_anti (by linarith [hw_sub_lt1])).trans hzw_ge,
        hzw_le.trans (hSys.hc₂_anti hξ.1.le)⟩
    have hf₂_abs_le : |f₂ ξ (zw ξ)| ≤ C := by
      dsimp only [C]
      exact hpC (a := (ξ, zw ξ)) ⟨hξ_mem, hzw_mem⟩
    have hη_abs : |η w - c₂ w| ≤ (w - v_c_plus) * C := by
      have hdiff_eq : η w - c₂ w = -(f₂ ξ (zw ξ) * (w - v_c_plus)) := by
        change zw v_c_plus - c₂ w = _
        linarith [hslope]
      rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos hpos_sub, mul_comm]
      exact mul_le_mul_of_nonneg_left hf₂_abs_le hpos_sub.le
    have hterm1 : (w - v_c_plus) * C < ε / 2 := by
      calc
        (w - v_c_plus) * C ≤ (w - v_c_plus) * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos_sub.le
        _ < ((ε / 2) / (C + 1)) * (C + 1) :=
          mul_lt_mul_of_pos_right hw_sub_eps (by positivity)
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) (by positivity)
    have hterm2 : |c₂ w - c₂ v_c_plus| < ε / 2 := Real.dist_eq (c₂ w) (c₂ v_c_plus) ▸ hδ_c hw_dc
    rw [Real.dist_eq]
    exact (abs_sub_le (η w) (c₂ w) (c₂ v_c_plus)).trans_lt (by linarith [hη_abs, hterm1, hterm2])
  have hΓ₂_tend : Tendsto (fun w : ℝ ↦ globalDownBranch f₁ f₂ v_c_plus (η w) v_a_plus)
      (𝓝[>] v_c_plus) (𝓝 (Γ₂ref v_a_plus)) :=
    (continuous_globalDownBranch_initial hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_c_plus v_a_plus).continuousAt.tendsto.comp hη_tend
  have hmem : ∀ᶠ w in 𝓝[>] v_c_plus,
      globalDownBranch f₁ f₂ v_c_plus (η w) v_a_plus ∈ Ioi (γ₁ v_a_plus) ∧ w ∈ Ioi v_c_plus :=
    Filter.Eventually.and (hΓ₂_tend (Ioi_mem_nhds hΓ₂ref_a_plus_gt)) self_mem_nhdsWithin
  obtain ⟨v_a_minus, ha_minus_lt, ha_minus_gt⟩ := hmem.exists
  have htrans_a_plus : globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_a_plus =
      globalDownBranch f₁ f₂ v_c_plus (η v_a_minus) v_a_plus :=
    globalDownBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus) v_c_plus v_a_plus
  set γ₂ : ℝ → ℝ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
  have hγ₂_cont : Continuous γ₂ :=
    continuous_globalDownBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus)
  have hγ₂_a_plus : γ₁ v_a_plus < γ₂ v_a_plus :=
    htrans_a_plus.symm ▸ ha_minus_lt
  have ha_plus_lt_a_minus : v_a_plus < v_a_minus := ha_plus_lt_c_plus.trans ha_minus_gt
  have hf_lt_a_minus : v_f < v_a_minus := hf_lt_c_plus.trans ha_minus_gt
  have hγ₂_a_minus : γ₂ v_a_minus < γ₁ v_a_minus := by
    have h1 : γ₂ v_a_minus = c₂ v_a_minus := globalDownBranch_self f₁ f₂ v_a_minus (c₂ v_a_minus)
    have h2 : c₂ v_a_minus < c₂ v_c_plus := hc₂_strict ha_minus_gt
    have h3 : γ₁ v_c_plus < γ₁ v_a_minus :=
      hγ₁_strictMono ha_plus_lt_c_plus.le ha_plus_lt_a_minus.le ha_minus_gt
    linarith [h1, h2, h3, hγ₁_c_plus]
  -- Interior crossing v_x ∈ (v_a_plus, v_a_minus)
  obtain ⟨v_x, hv_x_mem, hv_x_eq⟩ := intermediate_value_Icc ha_plus_lt_a_minus.le
    (hγ₁_cont.sub hγ₂_cont).continuousOn
    ⟨(sub_neg.mpr hγ₂_a_plus).le, (sub_pos.mpr hγ₂_a_minus).le⟩
  have hv_x_gt : v_a_plus < v_x := hv_x_mem.1.lt_of_ne' fun heq ↦ by
    have hz : γ₁ v_a_plus - γ₂ v_a_plus = 0 := heq ▸ hv_x_eq
    linarith [hγ₂_a_plus]
  have hv_x_lt : v_x < v_a_minus := hv_x_mem.2.lt_of_ne fun heq ↦ by
    have hz : γ₁ v_a_minus - γ₂ v_a_minus = 0 := heq ▸ hv_x_eq
    linarith [hγ₂_a_minus]
  -- Step 3: Outer crossings v_max > v_a_minus and v_min < v_a_plus
  obtain ⟨v_b_minus, hb_minus_gt, hb_minus_eq⟩ :=
    exists_gt_globalDownBranch_eq_levelCurve hSys (hc_lt_of_gt v_a_minus hf_lt_a_minus)
      (hdom_right v_a_minus (c₂ v_a_minus))
  have ha_plus_lt_b_minus : v_a_plus < v_b_minus := ha_plus_lt_a_minus.trans hb_minus_gt
  have hγ₁_b_minus_lt : γ₁ v_b_minus < γ₂ v_b_minus :=
    (hγ₁_below v_b_minus ha_plus_lt_b_minus).trans_eq hb_minus_eq.symm
  obtain ⟨v_max, hv_max_mem, hv_max_eq⟩ := intermediate_value_Icc' hb_minus_gt.le
    (hγ₁_cont.sub hγ₂_cont).continuousOn
    ⟨(sub_neg.mpr hγ₁_b_minus_lt).le, (sub_pos.mpr hγ₂_a_minus).le⟩
  have hv_max_gt : v_a_minus < v_max := hv_max_mem.1.lt_of_ne' fun heq ↦ by
    have hz : γ₁ v_a_minus - γ₂ v_a_minus = 0 := heq ▸ hv_max_eq
    linarith [hγ₂_a_minus]
  have hb_plus_lt_a_minus : v_b_plus < v_a_minus := hb_plus_lt.trans ha_plus_lt_a_minus
  have hγ₂_b_plus_lt : γ₂ v_b_plus < γ₁ v_b_plus :=
    (globalDownBranch_lt_levelCurve hSys hb_plus_lt_a_minus le_rfl
      (hc₂_strict hb_plus_lt_a_minus)).trans_eq hb_plus_eq.symm
  obtain ⟨v_min, hv_min_mem, hv_min_eq⟩ := intermediate_value_Icc' hb_plus_lt.le
    (hγ₁_cont.sub hγ₂_cont).continuousOn
    ⟨(sub_neg.mpr hγ₂_a_plus).le, (sub_pos.mpr hγ₂_b_plus_lt).le⟩
  have hv_min_lt : v_min < v_a_plus := hv_min_mem.2.lt_of_ne fun heq ↦ by
    have hz : γ₁ v_a_plus - γ₂ v_a_plus = 0 := heq ▸ hv_min_eq
    linarith [hγ₂_a_plus]
  -- Fixed-point verification for γ_* = γ₁ v_min = γ₂ v_min
  have h_min_max : v_min ≤ v_max :=
    (hv_min_lt.trans (hv_x_gt.trans (hv_x_lt.trans hv_max_gt))).le
  have h_eq_min : γ₁ v_min = γ₂ v_min := sub_eq_zero.mp hv_min_eq
  have h_eq_x : γ₁ v_x = γ₂ v_x := sub_eq_zero.mp hv_x_eq
  have h_eq_max : γ₁ v_max = γ₂ v_max := sub_eq_zero.mp hv_max_eq
  have hup_max : duhemUpBranch f₁ f₂ v_min (γ₁ v_min) v_max = γ₁ v_max := by
    rw [← globalUpBranch_of_le f₁ f₂ (γ₁ v_min) h_min_max]
    exact (globalUpBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a_plus (c₁ v_a_plus) v_min v_max).symm
  have hdown_min : duhemDownBranch f₁ f₂ v_max (γ₂ v_max) v_min = γ₂ v_min := by
    rw [← globalDownBranch_of_ge f₁ f₂ (γ₂ v_max) h_min_max]
    exact (globalDownBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus) v_max v_min).symm
  have hfix : poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min := by
    rw [poincareMap_def, hup_max, h_eq_max, hdown_min, ← h_eq_min]
  exact ⟨v_a_minus, v_min, v_x, v_max, hf_lt_a_minus,
    hv_min_lt, hv_x_gt, hv_x_lt, hv_max_gt, h_eq_min, h_eq_x, h_eq_max, hfix⟩

/-- **Existence of three-point intersecting butterfly periodic orbits**
(``): suppose `(f₁, f₂, c₁, c₂)` is an `IsDuhemButterflySystem`
with strictly increasing `c₁` and strictly decreasing `c₂` intersecting at a crossing point `v_f`
(`c₁ v_f = c₂ v_f`), with `c₂` unbounded below (`∀ M : ℝ, ∃ v : ℝ, c₂ v < M`) and satisfying
leftward and rightward asymptotic slope dominance. Then for every `v_a_plus < v_f`, there exist
`v_a_minus > v_f` and three intersection abscissae
`v_min < v_a_plus < v_x < v_a_minus < v_max`
such that the ascending branch `γ₁ = globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)` and the
descending branch `γ₂ = globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)` intersect at
`v_min`, `v_x`, and `v_max`, closing a unique fixed point `γ_* = γ₁ v_min = γ₂ v_min` of
`poincareMap f₁ f₂ v_min v_max`. -/
theorem exists_butterfly_periodicOrbit {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hc₁_strict : StrictMono c₁) (hc₂_strict : StrictAnti c₂)
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hunbdd_c₂ : ∀ M : ℝ, ∃ v : ℝ, c₂ v < M)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧
      γ₁ v_x = γ₂ v_x ∧
      γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min := by
  set γ₁ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  have hc_a_plus : c₁ v_a_plus < c₂ v_a_plus :=
    (hc₁_strict ha_plus).trans (hcross ▸ hc₂_strict ha_plus)
  have hγ₁_strictMono : StrictMonoOn γ₁ (Ici v_a_plus) :=
    strictMonoOn_globalUpBranch_Ici hSys hc₁_strict v_a_plus
  obtain ⟨v_low, hv_low⟩ := hunbdd_c₂ (c₁ v_a_plus)
  have ha_plus_lt_low : v_a_plus < v_low := by
    by_contra! hle
    have h1 : c₂ v_a_plus ≤ c₂ v_low := hSys.hc₂_anti hle
    linarith [hc_a_plus, hv_low]
  have hγ₁_low_gt : c₂ v_low ≤ γ₁ v_low := by
    have h1 : γ₁ v_a_plus < γ₁ v_low := hγ₁_strictMono le_rfl ha_plus_lt_low.le ha_plus_lt_low
    have h2 : γ₁ v_a_plus = c₁ v_a_plus := globalUpBranch_self f₁ f₂ v_a_plus (c₁ v_a_plus)
    linarith [hv_low, h1, h2]
  obtain ⟨v_c_plus, hf_lt_c_plus, hγ₁_c_plus⟩ := exists_right_crossing_of_ge hSys hc₁_strict
    hc₂_strict hcross ha_plus ha_plus_lt_low hγ₁_low_gt
  exact exists_butterfly_periodicOrbit_of_right_crossing hSys hc₁_strict hc₂_strict hcross
    hdom_left hdom_right ha_plus hf_lt_c_plus hγ₁_c_plus

/-- **Existence of three-point intersecting butterfly periodic orbits under strict monotonicity
in the input variable**: suppose `(f₁, f₂, c₁, c₂)` is an `IsDuhemButterflySystem` whose fields
`f₁(·, γ)` and `f₂(·, γ)` are strictly increasing in the input variable, with `c₁ v_f = c₂ v_f`
and leftward and rightward asymptotic slope dominance. Then `c₁` is strictly increasing, `c₂` is
strictly decreasing, and every `v_a_plus < v_f` admits a forward crossing with `c₂` (without
requiring `c₂` to be unbounded below) and a three-point intersecting butterfly periodic orbit
closing a fixed point of `poincareMap f₁ f₂ v_min v_max`. -/
theorem exists_butterfly_periodicOrbit_of_strictMono_fst {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₁_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₁ v γ))
    (hf₂_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₂ v γ))
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧
      γ₁ v_x = γ₂ v_x ∧
      γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min := by
  have hc₁_strict : StrictMono c₁ := hSys.strictMono_c₁_of_strictMono_fst hf₁_v
  have hc₂_strict : StrictAnti c₂ := hSys.strictAnti_c₂_of_strictMono_fst hf₂_v
  set γ₁ : ℝ → ℝ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  have hγ₁_cont : Continuous γ₁ := continuous_globalUpBranch_sys hSys v_a_plus (c₁ v_a_plus)
  set v₀ : ℝ := v_f + 1
  have hv_f_lt_v₀ : v_f < v₀ := by linarith
  have ha_plus_lt_v₀ : v_a_plus < v₀ := ha_plus.trans hv_f_lt_v₀
  have hc₂_v₀_lt_c₁_v₀ : c₂ v₀ < c₁ v₀ :=
    (hc₂_strict hv_f_lt_v₀).trans (hcross ▸ hc₁_strict hv_f_lt_v₀)
  have hex_hi : ∃ v_hi : ℝ, v_a_plus < v_hi ∧ c₂ v_hi ≤ γ₁ v_hi := by
    by_cases h0 : c₂ v₀ ≤ γ₁ v₀
    · exact ⟨v₀, ha_plus_lt_v₀, h0⟩
    · push Not at h0
      set δ : ℝ := f₁ v₀ (c₂ v₀)
      have hδ_pos : 0 < δ := hSys.f₁_pos_of_lt hc₂_v₀_lt_c₁_v₀
      set v₁ : ℝ := v₀ + (c₂ v₀ - γ₁ v₀) / δ + 1
      have hdiv_pos : 0 < (c₂ v₀ - γ₁ v₀) / δ := div_pos (sub_pos.mpr h0) hδ_pos
      have hv₀_lt_v₁ : v₀ < v₁ := by linarith
      obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
      have hex_icc : ∃ v_hi ∈ Icc v₀ v₁, c₂ v_hi ≤ γ₁ v_hi := by
        by_contra! hall
        have hsub := globalUpBranch_sub_eq_integral hSys.hf₁ hSys.hf₂
          hSys.isDuhemOneSidedLipschitz continuous_const continuous_const
          hBack hν₁ hν₂ v_a_plus (c₁ v_a_plus) v₀ v₁
        change γ₁ v₁ - γ₁ v₀ = ∫ s in v₀..v₁, f₁ s (γ₁ s) at hsub
        have hi_const : IntervalIntegrable (fun _ : ℝ ↦ δ) volume v₀ v₁ :=
          continuous_const.intervalIntegrable v₀ v₁
        have hi_f₁ : IntervalIntegrable (fun s : ℝ ↦ f₁ s (γ₁ s)) volume v₀ v₁ :=
          (hSys.hf₁.comp (continuous_id.prodMk hγ₁_cont)).intervalIntegrable v₀ v₁
        have hint_ge : ∫ _ in v₀..v₁, δ ≤ ∫ s in v₀..v₁, f₁ s (γ₁ s) := by
          refine intervalIntegral.integral_mono_on hv₀_lt_v₁.le hi_const hi_f₁ fun s hs ↦ ?_
          have hγs_lt : γ₁ s < c₂ v₀ := (hall s hs).trans_le (hSys.hc₂_anti hs.1)
          have h1 : f₁ s (c₂ v₀) < f₁ s (γ₁ s) := hSys.hStrict.1 s hγs_lt
          have h2 : δ ≤ f₁ s (c₂ v₀) := (hf₁_v (c₂ v₀)).monotone hs.1
          exact h2.trans h1.le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge
        have hmul : (v₁ - v₀) * δ = (c₂ v₀ - γ₁ v₀) + δ := by
          have hvsub : v₁ - v₀ = (c₂ v₀ - γ₁ v₀) / δ + 1 := by simp only [v₁]; ring
          rw [hvsub, add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul]
        have hγ₁_v₁_gt : c₂ v₀ < γ₁ v₁ := by linarith [hsub, hint_ge, hmul, hδ_pos]
        have hγ₁_v₁_lt : γ₁ v₁ < c₂ v₀ :=
          (hall v₁ ⟨hv₀_lt_v₁.le, le_rfl⟩).trans_le (hSys.hc₂_anti hv₀_lt_v₁.le)
        linarith
      obtain ⟨v_hi, hv_hi_mem, hv_hi_le⟩ := hex_icc
      exact ⟨v_hi, ha_plus_lt_v₀.trans_le hv_hi_mem.1, hv_hi_le⟩
  obtain ⟨v_hi, ha_plus_lt_hi, hγ₁_hi_ge⟩ := hex_hi
  obtain ⟨v_c_plus, hf_lt_c_plus, hγ₁_c_plus⟩ := exists_right_crossing_of_ge hSys hc₁_strict
    hc₂_strict hcross ha_plus ha_plus_lt_hi hγ₁_hi_ge
  exact exists_butterfly_periodicOrbit_of_right_crossing hSys hc₁_strict hc₂_strict hcross
    hdom_left hdom_right ha_plus hf_lt_c_plus hγ₁_c_plus

end ButterflyPeriodicOrbit

section SignedDistanceBenchmark

/-- Signed vertical-distance ascending Duhem field `f₁ v γ = c₁ v - γ`. -/
def signedDistanceField₁ (c₁ : ℝ → ℝ) (v γ : ℝ) : ℝ := c₁ v - γ

/-- Signed vertical-distance descending Duhem field `f₂ v γ = γ - c₂ v`. -/
def signedDistanceField₂ (c₂ : ℝ → ℝ) (v γ : ℝ) : ℝ := γ - c₂ v

@[simp, grind =]
theorem signedDistanceField₁_apply (c₁ : ℝ → ℝ) (v γ : ℝ) :
    signedDistanceField₁ c₁ v γ = c₁ v - γ :=
  rfl

@[simp, grind =]
theorem signedDistanceField₂_apply (c₂ : ℝ → ℝ) (v γ : ℝ) :
    signedDistanceField₂ c₂ v γ = γ - c₂ v :=
  rfl

theorem signedDistance_isDuhemButterflySystem {c₁ c₂ : ℝ → ℝ}
    (hc₁_cont : Continuous c₁) (hc₂_cont : Continuous c₂)
    (hc₁_mono : Monotone c₁) (hc₂_anti : Antitone c₂) :
    IsDuhemButterflySystem (signedDistanceField₁ c₁) (signedDistanceField₂ c₂) c₁ c₂ :=
  (isDuhemButterflySystem_iff _ _ _ _).mpr
    ⟨(hc₁_cont.comp continuous_fst).sub continuous_snd,
     continuous_snd.sub (hc₂_cont.comp continuous_fst),
     ⟨fun v _ _ h ↦ sub_lt_sub_left h (c₁ v),
      fun v _ _ h ↦ sub_lt_sub_right h (c₂ v)⟩,
     ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const,
      ⟨fun v γ₁ γ₂ ↦ by
        simp only [signedDistanceField₁]
        nlinarith,
       fun v γ₁ γ₂ ↦ by
        simp only [signedDistanceField₂]
        nlinarith⟩⟩,
     hc₁_cont, hc₂_cont, hc₁_mono, hc₂_anti,
     fun v ↦ sub_self (c₁ v), fun v ↦ sub_self (c₂ v)⟩

/-- Sublevel envelope trapping for classical non-intersecting loop configurations (`c₂ v ≤ c₁ v`):
if a periodic loop satisfies `γ_star ≤ c₁ v_min` on `[v_min, v_max]`, its ascending branch remains
trapped below `c₁ v` across the entire cycle. -/
theorem ascendingBranch_le_upperLevel_on_cycle {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v_min v_max γ_star : ℝ} (hγ : γ_star ≤ c₁ v_min) :
    ∀ v ∈ Icc v_min v_max, duhemUpBranch f₁ f₂ v_min γ_star v ≤ c₁ v := fun v hv ↦ by
  rw [← globalUpBranch_of_le f₁ f₂ γ_star hv.1]
  exact globalUpBranch_le_levelCurve hSys hγ v hv.1

/-- Concrete affine signed-distance Duhem butterfly instantiation with `c₁ v = v`, `c₂ v = -v`,
`f₁ v γ = v - γ`, `f₂ v γ = γ + v`, proving joint satisfiability of every hypothesis of
`exists_butterfly_periodicOrbit` on canonical non-degenerate smooth functions. -/
theorem canonical_affine_butterfly_exists :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      0 < v_a_minus ∧
      v_min < -1 ∧ -1 < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let f₁ := signedDistanceField₁ id
      let f₂ := signedDistanceField₂ (fun v : ℝ ↦ -v)
      let γ₁ := globalUpBranch f₁ f₂ (-1) (-1)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (-v_a_minus)
      γ₁ v_min = γ₂ v_min ∧
      γ₁ v_x = γ₂ v_x ∧
      γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min := by
  have hSys := signedDistance_isDuhemButterflySystem
    continuous_id continuous_neg monotone_id (fun _ _ hxy ↦ neg_le_neg hxy)
  have hint_sub : ∀ a b c : ℝ,
      ∫ s in a..b, (s - c) = (b - c) ^ 2 / 2 - (a - c) ^ 2 / 2 := by
    intro a b c
    have hc : Continuous (fun s : ℝ ↦ s - c) := continuous_id.sub continuous_const
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ ((s - c) * (s - c)) / 2) (fun s _ ↦ ?_)
      (hc.intervalIntegrable a b) |>.trans (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ s - c) 1 s := (hasDerivAt_id s).sub_const c
    exact (h1.mul h1).div_const 2 |>.congr_deriv (by ring)
  have hdomL : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (-v_a - -v) - ∫ s in v..v_a, signedDistanceField₁ id s γ_a)
        atBot atTop := by
    intro v_a γ_a
    simp only [signedDistanceField₁, id_eq, hint_sub]
    rw [tendsto_atBot_atTop]
    intro M
    refine ⟨min (min 0 (2 * γ_a - 3)) (-2 * (M + v_a + (v_a - γ_a) ^ 2 / 2)), fun v hv ↦ ?_⟩
    have hv1 : v ≤ 0 := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hv2 : v ≤ 2 * γ_a - 3 := hv.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hv3 : v ≤ -2 * (M + v_a + (v_a - γ_a) ^ 2 / 2) := hv.trans (min_le_right _ _)
    have hprod : 0 ≤ v * (v - (2 * γ_a - 3)) :=
      mul_nonneg_of_nonpos_of_nonpos hv1 (sub_nonpos.mpr hv2)
    have hsq : 0 ≤ γ_a ^ 2 := sq_nonneg γ_a
    linarith
  have hdomR : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (v_a - v) + ∫ s in v_a..v, signedDistanceField₂ (fun x : ℝ ↦ -x) s ζ_a)
        atTop atTop := by
    intro v_a ζ_a
    have heq : (fun v : ℝ ↦ (v_a - v) +
        ∫ s in v_a..v, signedDistanceField₂ (fun x : ℝ ↦ -x) s ζ_a) =
        fun v : ℝ ↦ (v_a - v) + ((v - -ζ_a) ^ 2 / 2 - (v_a - -ζ_a) ^ 2 / 2) := by
      ext v
      have hfn : (fun s : ℝ ↦ signedDistanceField₂ (fun x : ℝ ↦ -x) s ζ_a) =
          fun s : ℝ ↦ s - -ζ_a := by
        ext s; simp only [signedDistanceField₂]; ring
      rw [hfn, hint_sub]
    rw [heq, tendsto_atTop_atTop]
    intro M
    refine ⟨max (max 0 (3 - 2 * ζ_a)) (2 * (M - v_a + (v_a + ζ_a) ^ 2 / 2)), fun v hv ↦ ?_⟩
    have hv1 : 0 ≤ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hv
    have hv2 : 3 - 2 * ζ_a ≤ v := ((le_max_right _ _).trans (le_max_left _ _)).trans hv
    have hv3 : 2 * (M - v_a + (v_a + ζ_a) ^ 2 / 2) ≤ v := (le_max_right _ _).trans hv
    have hprod : 0 ≤ v * (v - (3 - 2 * ζ_a)) := mul_nonneg hv1 (sub_nonneg.mpr hv2)
    have hsq : 0 ≤ ζ_a ^ 2 := sq_nonneg ζ_a
    linarith
  exact exists_butterfly_periodicOrbit hSys strictMono_id (fun _ _ hxy ↦ neg_lt_neg hxy)
    (by norm_num : id (0 : ℝ) = -(0 : ℝ))
    (fun M ↦ ⟨-M + 1, by linarith⟩) hdomL hdomR (by norm_num : (-1 : ℝ) < 0)

end SignedDistanceBenchmark

end Papers.arxiv_2107_10101
