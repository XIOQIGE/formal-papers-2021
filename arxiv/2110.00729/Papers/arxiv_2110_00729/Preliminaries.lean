module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Critical Exponents, Scaling Algebra, and Fractional Calculus Preliminaries

Section 1 critical exponents and scaling algebra, plus Section 2 Riemann–Liouville fractional
calculus preliminaries from Kirane–Fino–Kerbal (`arXiv:2110.00729v1`).

## Main declarations

* Critical exponents (`Papers.«arxiv-2110.00729»`): `fujitaExponent`, `nonlocalHeatExponent`,
  `pLaplacianExponent`, `criticalExponentQc`, `IsBlowUpExponent`, `isBlowUpExponent_iff_ennreal`,
  `tendsto_criticalExponentQc_two`, `tendsto_criticalExponentQc_nhdsWithin_one`.
* Scaling algebra: `scalingExp1`, `scalingExp2`, `criticalTheta0`, `scalingExp_neg_of_ge_div`,
  `criticalTheta0_pos_of_mem_qc_regime`, `scalingExp_neg_of_lt_criticalExponentQc`,
  `scalingExp_eq_zero_at_criticalExponentQc`.
* Fractional calculus: `IsAC2On`, `MemLeftRLImage`, `MemRightRLImage`,
  `fractional_integration_by_parts`, `fractional_integration_by_parts_of_continuousOn`,
  `timeCutoffPower`, `riemannLiouvilleIntegralRight_timeCutoffPower`,
  `riemannLiouvilleDerivRight_timeCutoffPower`, `riemannLiouvilleDerivRightTwo_timeCutoffPower`,
  `memRightRLImage_timeCutoffPower`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): `\label{p_F}`, `\label{p_c}`,
  `\label{q^*}`, `\label{C0}`, Remark 1.2, Section 3, Definitions 2.1–2.3 (`\label{I1}`,
  `\label{I2}`), Proposition 2.4 (`\label{IP}`), Remark 2.5, Proposition 2.6 (`\label{I3}`,
  `\label{I4}`), Lemma 2.7 (`\label{w1}`, `\label{L1}`, `\label{P1}`, `\label{P3}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2110_00729

/-! ### Critical Exponents, Extended-Real Reformulation, and Limits -/

section CriticalExponents

/-- Fujita critical exponent $p_F = 1 + 2 / d$ for semilinear heat on $\mathbb{R}^d$. -/
noncomputable def fujitaExponent (d : ℕ) : ℝ := 1 + 2 / (d : ℝ)

/-- Definitional unfolding of `fujitaExponent`. -/
lemma fujitaExponent_def (d : ℕ) : fujitaExponent d = 1 + 2 / (d : ℝ) := rfl

/-- Scaling branch $1 + 2(2 - \vartheta) / (d - 2(1 - \vartheta))$ for nonlocal heat. -/
noncomputable def nonlocalHeatScalingBranch (d : ℕ) (ϑ : ℝ) : ℝ :=
  1 + 2 * (2 - ϑ) / ((d : ℝ) - 2 * (1 - ϑ))

/-- Definitional unfolding of `nonlocalHeatScalingBranch`. -/
lemma nonlocalHeatScalingBranch_def (d : ℕ) (ϑ : ℝ) :
    nonlocalHeatScalingBranch d ϑ = 1 + 2 * (2 - ϑ) / ((d : ℝ) - 2 * (1 - ϑ)) := rfl

/-- Extended-real critical Fujita exponent for the nonlocal-in-time heat equation. -/
noncomputable def nonlocalHeatExponent (d : ℕ) (ϑ : ℝ) : ENNReal := max (ENNReal.ofReal (1 / ϑ))
  (ENNReal.ofReal 1 + ENNReal.ofReal (2 * (2 - ϑ)) / ENNReal.ofReal ((d : ℝ) - 2 * (1 - ϑ)))

/-- Definitional unfolding of `nonlocalHeatExponent`. -/
lemma nonlocalHeatExponent_def (d : ℕ) (ϑ : ℝ) :
    nonlocalHeatExponent d ϑ = max (ENNReal.ofReal (1 / ϑ)) (ENNReal.ofReal 1 +
      ENNReal.ofReal (2 * (2 - ϑ)) / ENNReal.ofReal ((d : ℝ) - 2 * (1 - ϑ))) := rfl

/-- Critical exponent $q^* = p - 1 + p / d$ for the local $p$-Laplacian evolution equation. -/
noncomputable def pLaplacianExponent (d : ℕ) (p : ℝ) : ℝ := p - 1 + p / (d : ℝ)

/-- Definitional unfolding of `pLaplacianExponent`. -/
lemma pLaplacianExponent_def (d : ℕ) (p : ℝ) : pLaplacianExponent d p = p - 1 + p / (d : ℝ) := rfl

/-- Critical scaling exponent $q_c$ for the $p$-Laplacian equation with nonlinear memory. -/
noncomputable def criticalExponentQc (d : ℕ) (p γ : ℝ) : ℝ := p - 1 +
  (((d : ℝ) + p) * (1 - γ) * (p - 1) + p - (d : ℝ) * (1 - γ)) / ((d : ℝ) - (1 - γ) * p)

/-- Definitional unfolding of `criticalExponentQc`. -/
lemma criticalExponentQc_def (d : ℕ) (p γ : ℝ) : criticalExponentQc d p γ = p - 1 +
    (((d : ℝ) + p) * (1 - γ) * (p - 1) + p - (d : ℝ) * (1 - γ)) / ((d : ℝ) - (1 - γ) * p) := rfl

/-- Blow-up exponent regime: either $p < d / (1 - \gamma)$ and
$q \le \max\{(p - 1)/\gamma, q_c\}$, or $d / (1 - \gamma) \le p$. -/
def IsBlowUpExponent (d : ℕ) (p q γ : ℝ) : Prop := (p < (d : ℝ) / (1 - γ) ∧
  q ≤ max ((p - 1) / γ) (criticalExponentQc d p γ)) ∨ (d : ℝ) / (1 - γ) ≤ p

/-- Definitional unfolding of `IsBlowUpExponent`. -/
lemma isBlowUpExponent_def (d : ℕ) (p q γ : ℝ) : IsBlowUpExponent d p q γ = ((p < (d : ℝ) / (1 - γ)
    ∧ q ≤ max ((p - 1) / γ) (criticalExponentQc d p γ)) ∨ (d : ℝ) / (1 - γ) ≤ p) := rfl

/-- Unfolding equivalence for `IsBlowUpExponent`. -/
@[simp, grind =]
theorem isBlowUpExponent_iff (d : ℕ) (p q γ : ℝ) : IsBlowUpExponent d p q γ ↔
    (p < (d : ℝ) / (1 - γ) ∧ q ≤ max ((p - 1) / γ) (criticalExponentQc d p γ)) ∨
      (d : ℝ) / (1 - γ) ≤ p := Iff.rfl

/-- Implication form of `IsBlowUpExponent`. -/
theorem isBlowUpExponent_iff_imp (d : ℕ) (p q γ : ℝ) : IsBlowUpExponent d p q γ ↔
    (p < (d : ℝ) / (1 - γ) → q ≤ max ((p - 1) / γ) (criticalExponentQc d p γ)) := by
  by_cases h : p < (d : ℝ) / (1 - γ) <;> simp [isBlowUpExponent_iff, h, le_of_not_gt]

/-- For $p \ge d / (1 - \gamma)$, $0 < \gamma < 1$, $p > 1$, and $d \ge 1$, the $q_c$ numerator is
strictly positive. -/
theorem criticalExponentQc_num_pos_of_ge_div {d : ℕ} {p γ : ℝ} (hd : 1 ≤ d)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 < p) (hdiv : (d : ℝ) / (1 - γ) ≤ p) :
    0 < ((d : ℝ) + p) * (1 - γ) * (p - 1) + p - (d : ℝ) * (1 - γ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdp : (d : ℝ) ≤ (1 - γ) * p := by nlinarith [(div_le_iff₀ hδ0).mp hdiv]
  have h3 : 0 < ((d : ℝ) + p) * (1 - γ) * (p - 1) := by positivity
  nlinarith

/-- Extended-real reformulation of `IsBlowUpExponent` in `ENNReal`. -/
theorem isBlowUpExponent_iff_ennreal {d : ℕ} {p q γ : ℝ} (hd : 1 ≤ d) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hp : 1 < p) (hq : max 1 (p - 1) < q) :
    IsBlowUpExponent d p q γ ↔ ENNReal.ofReal q ≤ max (ENNReal.ofReal ((p - 1) / γ))
      (ENNReal.ofReal (p - 1) +
        ENNReal.ofReal (((d : ℝ) + p) * (1 - γ) * (p - 1) + p - (d : ℝ) * (1 - γ)) /
          ENNReal.ofReal ((d : ℝ) - (1 - γ) * p)) := by
  set δ := 1 - γ; set num := ((d : ℝ) + p) * δ * (p - 1) + p - (d : ℝ) * δ
  set den := (d : ℝ) - δ * p; have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  rcases lt_or_ge p ((d : ℝ) / δ) with hlt | hge
  · have hden : 0 < den := by dsimp [den]; rw [sub_pos]; linarith [(lt_div_iff₀ hδ0).mp hlt]
    rw [show IsBlowUpExponent d p q γ ↔ q ≤ max ((p - 1) / γ) (criticalExponentQc d p γ) from
      ⟨fun h ↦ ((isBlowUpExponent_iff d p q γ).mp h).elim And.right
        (fun h' ↦ absurd h' (by simpa [δ] using hlt.not_ge)),
       fun hq_le ↦ (isBlowUpExponent_iff d p q γ).mpr (Or.inl ⟨hlt, hq_le⟩)⟩]
    rcases le_or_gt num 0 with hnum | hnum
    · have hqc_le : criticalExponentQc d p γ ≤ p - 1 := by
        rw [criticalExponentQc_def]; linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
      have hle_div : p - 1 ≤ (p - 1) / γ := le_div_self hp1.le hγ0 hγ1.le
      rw [ENNReal.ofReal_of_nonpos hnum, ENNReal.zero_div, add_zero,
        max_eq_left (hqc_le.trans hle_div), max_eq_left (ENNReal.ofReal_le_ofReal hle_div),
        ENNReal.ofReal_le_ofReal_iff (div_nonneg hp1.le hγ0.le)]
    · rw [show ENNReal.ofReal (p - 1) + ENNReal.ofReal num / ENNReal.ofReal den =
          ENNReal.ofReal (criticalExponentQc d p γ) by
        rw [criticalExponentQc_def, ← ENNReal.ofReal_div_of_pos hden,
          ← ENNReal.ofReal_add hp1.le (div_pos hnum hden).le], ← ENNReal.ofReal_max]
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left (div_nonneg hp1.le hγ0.le))).symm
  · have hden_le : den ≤ 0 := by dsimp [den]; rw [sub_nonpos]; linarith [(div_le_iff₀ hδ0).mp hge]
    rw [show max (ENNReal.ofReal ((p - 1) / γ)) (ENNReal.ofReal (p - 1) +
          ENNReal.ofReal num / ENNReal.ofReal den) = ⊤ by
      rw [ENNReal.ofReal_of_nonpos hden_le, ENNReal.div_zero (ENNReal.ofReal_pos.mpr
        (criticalExponentQc_num_pos_of_ge_div hd hγ0 hγ1 hp hge)).ne',
        add_top, max_eq_right le_top]]
    exact ⟨fun _ ↦ le_top, fun _ ↦ (isBlowUpExponent_iff d p q γ).mpr (Or.inr hge)⟩

/-- At $p = 2$, $q_c(d, 2, \gamma) = 1 + 2(2 - \gamma) / (d - 2(1 - \gamma))$. -/
theorem criticalExponentQc_two_eq (d : ℕ) (γ : ℝ) :
    criticalExponentQc d 2 γ = nonlocalHeatScalingBranch d γ := by
  rw [criticalExponentQc_def, nonlocalHeatScalingBranch_def]; ring_nf

/-- Extended-real coincidence at $p = 2$: matches `nonlocalHeatExponent d γ`. -/
theorem max_two_eq_nonlocalHeatExponent (d : ℕ) (γ : ℝ) :
    max (ENNReal.ofReal ((2 - 1) / γ)) (ENNReal.ofReal (2 - 1) +
      ENNReal.ofReal (((d : ℝ) + 2) * (1 - γ) * (2 - 1) + 2 - (d : ℝ) * (1 - γ)) /
        ENNReal.ofReal ((d : ℝ) - (1 - γ) * 2)) = nonlocalHeatExponent d γ := by
  rw [nonlocalHeatExponent_def, show (2 - 1 : ℝ) / γ = 1 / γ by ring,
    show ((d : ℝ) + 2) * (1 - γ) * (2 - 1) + 2 - (d : ℝ) * (1 - γ) = 2 * (2 - γ) by ring,
    show (2 - 1 : ℝ) = 1 by ring, show (d : ℝ) - (1 - γ) * 2 = (d : ℝ) - 2 * (1 - γ) by ring]

/-- In the subcritical-dimension range $2 < d / (1 - \gamma)$, `nonlocalHeatExponent d γ` is
`ENNReal.ofReal (max (1 / γ) (criticalExponentQc d 2 γ))`. -/
theorem ofReal_max_two_eq_nonlocalHeatExponent {d : ℕ} {γ : ℝ} (hγ1 : γ < 1)
    (hlt : 2 < (d : ℝ) / (1 - γ)) :
    ENNReal.ofReal (max ((2 - 1) / γ) (criticalExponentQc d 2 γ)) = nonlocalHeatExponent d γ := by
  have hden : 0 < (d : ℝ) - 2 * (1 - γ) := by
    rw [sub_pos]; linarith [(lt_div_iff₀ (sub_pos.mpr hγ1)).mp hlt]
  rw [criticalExponentQc_two_eq, nonlocalHeatScalingBranch_def, nonlocalHeatExponent_def,
    ENNReal.ofReal_max, show (2 - 1 : ℝ) / γ = 1 / γ by ring, ← ENNReal.ofReal_div_of_pos hden,
    ← ENNReal.ofReal_add zero_le_one (div_pos (by linarith) hden).le]

/-- When $d / (1 - \gamma) \le 2$ with $\gamma < 1$, `nonlocalHeatExponent d γ = ⊤`. -/
theorem nonlocalHeatExponent_eq_top_of_le {d : ℕ} {γ : ℝ} (hγ1 : γ < 1)
    (hle : (d : ℝ) / (1 - γ) ≤ 2) : nonlocalHeatExponent d γ = ⊤ := by
  have hden : (d : ℝ) - 2 * (1 - γ) ≤ 0 := by
    rw [sub_nonpos]; linarith [(div_le_iff₀ (sub_pos.mpr hγ1)).mp hle]
  rw [nonlocalHeatExponent_def, ENNReal.ofReal_of_nonpos hden,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * (2 - γ))).ne',
    add_top, max_eq_right le_top]

/-- At $p = 2$ with $d \ge 1$, $0 < \gamma < 1$, and $q > 1$, `IsBlowUpExponent d 2 q γ` iff
`ENNReal.ofReal q ≤ nonlocalHeatExponent d γ`. -/
theorem isBlowUpExponent_two_iff_ennreal {d : ℕ} {q γ : ℝ} (hd : 1 ≤ d) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hq : 1 < q) :
    IsBlowUpExponent d 2 q γ ↔ ENNReal.ofReal q ≤ nonlocalHeatExponent d γ := by
  have hq' : max 1 ((2 : ℝ) - 1) < q := by simpa [show (2 : ℝ) - 1 = 1 by ring] using hq
  rw [isBlowUpExponent_iff_ennreal hd hγ0 hγ1 (by norm_num) hq', max_two_eq_nonlocalHeatExponent]

/-- As $\gamma \to 1^-$, $q_c(d, 2, \gamma) \to p_F = 1 + 2 / d$. -/
theorem tendsto_criticalExponentQc_two {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun γ ↦ criticalExponentQc d 2 γ) (𝓝[<] 1) (𝓝 (fujitaExponent d)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (fun γ ↦ criticalExponentQc d 2 γ) =
      fun γ ↦ 1 + 2 * (2 - γ) / ((d : ℝ) - 2 * (1 - γ)) from funext (criticalExponentQc_two_eq d)]
  have hc : ContinuousAt (fun γ : ℝ ↦ 1 + 2 * (2 - γ) / ((d : ℝ) - 2 * (1 - γ))) 1 := by
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (by simpa using hd0)) <;> fun_prop
  simpa [fujitaExponent_def, show (2 : ℝ) * (2 - 1) = 2 by ring] using
    hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)

/-- As $\gamma \to 1^-$ for $d \ge 1$, $q_c(d, p, \gamma) \to q^* = p - 1 + p / d$. -/
theorem tendsto_criticalExponentQc_nhdsWithin_one {d : ℕ} {p : ℝ} (hd : 1 ≤ d) :
    Tendsto (fun γ ↦ criticalExponentQc d p γ) (𝓝[<] 1) (𝓝 (pLaplacianExponent d p)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ContinuousAt (fun γ : ℝ ↦ criticalExponentQc d p γ) 1 := by
    unfold criticalExponentQc
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (by simpa using hd0)) <;> fun_prop
  simpa [criticalExponentQc_def, pLaplacianExponent_def] using
    hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)

/-- As $\gamma \to 1^-$ for $d \ge 1$ and $p > 1$,
$\max\{(p - 1)/\gamma, q_c(d, p, \gamma)\} \to q^* = p - 1 + p / d$. -/
theorem tendsto_max_criticalExponentQc_nhdsWithin_one {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 1 < p) :
    Tendsto (fun γ ↦ max ((p - 1) / γ) (criticalExponentQc d p γ)) (𝓝[<] 1)
      (𝓝 (pLaplacianExponent d p)) := by
  have h1 : Tendsto (fun γ : ℝ ↦ (p - 1) / γ) (𝓝[<] 1) (𝓝 (p - 1)) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ (p - 1) / γ) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : p - 1 ≤ pLaplacianExponent d p := by
    rw [pLaplacianExponent_def]; linarith [div_pos (by linarith : 0 < p) hd_pos]
  simpa [max_eq_right hle] using h1.max (tendsto_criticalExponentQc_nhdsWithin_one (p := p) hd)

end CriticalExponents

/-! ### Scaling Exponents and Regime Algebra -/

section ScalingAlgebra

/-- First scaling exponent $-\frac{(\delta + 1) q}{q - 1} + d \theta + 1$. -/
noncomputable def scalingExp1 (d : ℕ) (q δ θ : ℝ) : ℝ := -((δ + 1) * q) / (q - 1) + (d : ℝ) * θ + 1

/-- Definitional unfolding of `scalingExp1`. -/
lemma scalingExp1_def (d : ℕ) (q δ θ : ℝ) :
    scalingExp1 d q δ θ = -((δ + 1) * q) / (q - 1) + (d : ℝ) * θ + 1 := rfl

/-- Second scaling exponent $-\frac{(\delta + \theta p) q}{q - p + 1} + d \theta + 1$. -/
noncomputable def scalingExp2 (d : ℕ) (p q δ θ : ℝ) : ℝ :=
  -((δ + θ * p) * q) / (q - p + 1) + (d : ℝ) * θ + 1

/-- Definitional unfolding of `scalingExp2`. -/
lemma scalingExp2_def (d : ℕ) (p q δ θ : ℝ) :
    scalingExp2 d p q δ θ = -((δ + θ * p) * q) / (q - p + 1) + (d : ℝ) * θ + 1 := rfl

/-- Balancing spatial scaling exponent $\theta_0 = (\delta p + 1 - 2\delta)/(dp + p - 2d)$. -/
noncomputable def criticalTheta0 (d : ℕ) (p δ : ℝ) : ℝ :=
  (δ * p + 1 - 2 * δ) / ((d : ℝ) * p + p - 2 * (d : ℝ))

/-- Definitional unfolding of `criticalTheta0`. -/
lemma criticalTheta0_def (d : ℕ) (p δ : ℝ) :
    criticalTheta0 d p δ = (δ * p + 1 - 2 * δ) / ((d : ℝ) * p + p - 2 * (d : ℝ)) := rfl

/-- For $p \ge d / \delta$ ($d \ge 1, \delta > 0, p > 1, q > \max\{1, p - 1\}$), choosing
$\theta = \delta / d$ gives $\theta > 0$ and makes both scaling exponents strictly negative. -/
theorem scalingExp_neg_of_ge_div {d : ℕ} {p q δ : ℝ} (hd : 1 ≤ d) (hδ0 : 0 < δ)
    (hp : 1 < p) (hq : max 1 (p - 1) < q) (hge : (d : ℝ) / δ ≤ p) :
    0 < δ / (d : ℝ) ∧
      scalingExp1 d q δ (δ / (d : ℝ)) < 0 ∧ scalingExp2 d p q δ (δ / (d : ℝ)) < 0 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 : 0 < q - 1 := sub_pos.mpr (lt_of_le_of_lt (le_max_left 1 (p - 1)) hq)
  have hqp : 0 < q - p + 1 := by linarith [lt_of_le_of_lt (le_max_right 1 (p - 1)) hq]
  have hs1 : scalingExp1 d q δ (δ / (d : ℝ)) = -(δ + 1) / (q - 1) := by
    rw [scalingExp1_def]; field_simp [hd_pos.ne', hq1.ne']; ring
  have hs2 : scalingExp2 d p q δ (δ / (d : ℝ)) =
      (q * (1 - δ * p / (d : ℝ)) - (δ + 1) * (p - 1)) / (q - p + 1) := by
    rw [scalingExp2_def]; field_simp [hd_pos.ne', hqp.ne']; ring
  have hdp : 1 ≤ δ * p / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, one_mul, mul_comm]; exact (div_le_iff₀ hδ0).mp hge
  exact ⟨div_pos hδ0 hd_pos, by rw [hs1]; exact div_neg_of_neg_of_pos (by linarith) hq1, by
    rw [hs2]; exact div_neg_of_neg_of_pos (by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ q)
        (by linarith : 1 - δ * p / d ≤ 0),
        mul_pos (by linarith : 0 < δ + 1) (by linarith : 0 < p - 1)]) hqp⟩

/-- Algebraic decomposition of $q_c(d, p, 1 - \delta) - (p - 1)/(1 - \delta)$. -/
theorem criticalExponentQc_sub_div (d : ℕ) (p δ : ℝ) (hden : (d : ℝ) - δ * p ≠ 0)
    (h1δ : 1 - δ ≠ 0) : criticalExponentQc d p (1 - δ) - (p - 1) / (1 - δ) =
      (p - δ * (d : ℝ)) * (δ * p + 1 - 2 * δ) / (((d : ℝ) - δ * p) * (1 - δ)) := by
  rw [criticalExponentQc_def, show (1 : ℝ) - (1 - δ) = δ by ring, eq_div_iff (mul_ne_zero hden h1δ)]
  set num := ((d : ℝ) + p) * δ * (p - 1) + p - (d : ℝ) * δ; set den := (d : ℝ) - δ * p
  rw [sub_mul, add_mul, show num / den * (den * (1 - δ)) = num * (1 - δ) by
      rw [← mul_assoc, div_mul_cancel₀ _ hden],
    show (p - 1) / (1 - δ) * (den * (1 - δ)) = (p - 1) * den by
      rw [mul_comm den, ← mul_assoc, div_mul_cancel₀ _ h1δ]]; ring

/-- Algebraic decomposition of $q_c(d, p, 1 - \delta) - 1$. -/
theorem criticalExponentQc_sub_one (d : ℕ) (p δ : ℝ) (hden : (d : ℝ) - δ * p ≠ 0) :
    criticalExponentQc d p (1 - δ) - 1 =
      (1 + δ) * ((d : ℝ) * p + p - 2 * (d : ℝ)) / ((d : ℝ) - δ * p) := by
  rw [criticalExponentQc_def, show (1 : ℝ) - (1 - δ) = δ by ring, eq_div_iff hden, sub_mul, add_mul,
    div_mul_cancel₀ _ hden]; ring

/-- Regime positivity bounds when $q \in ((p - 1)/(1 - \delta), q_c(d, p, 1 - \delta)]$,
$q > 1$, and $p < d / \delta$. -/
theorem criticalTheta0_pos_of_mem_qc_regime {d : ℕ} {p q δ : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlt : p < (d : ℝ) / δ) (hq1 : 1 < q)
    (hq_div : (p - 1) / (1 - δ) < q) (hq_qc : q ≤ criticalExponentQc d p (1 - δ)) :
    δ * (d : ℝ) < p ∧ 2 * (d : ℝ) / ((d : ℝ) + 1) < p ∧
      0 < (d : ℝ) * p + p - 2 * (d : ℝ) ∧ 0 < criticalTheta0 d p δ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hden : 0 < (d : ℝ) - δ * p := by rw [sub_pos]; linarith [(lt_div_iff₀ hδ0).mp hlt]
  have hqc1 : 0 < criticalExponentQc d p (1 - δ) - 1 := by linarith
  rw [criticalExponentQc_sub_one d p δ hden.ne'] at hqc1
  have hlin : 0 < (d : ℝ) * p + p - 2 * (d : ℝ) :=
    (mul_pos_iff_of_pos_left (by linarith)).mp ((div_pos_iff_of_pos_right hden).mp hqc1)
  have hnum_θ0 : 0 < δ * p + 1 - 2 * δ := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (d : ℝ) + 1)).mp (by nlinarith)
  have hqc_div : 0 < criticalExponentQc d p (1 - δ) - (p - 1) / (1 - δ) := by linarith
  rw [criticalExponentQc_sub_div d p δ hden.ne' h1δ.ne'] at hqc_div
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_right hnum_θ0).mp
      ((div_pos_iff_of_pos_right (mul_pos hden h1δ)).mp hqc_div)),
    (div_lt_iff₀ (by positivity)).mpr (by linarith), hlin,
    by rw [criticalTheta0_def]; exact div_pos hnum_θ0 hlin⟩

private lemma scalingExp1_at_criticalTheta0 {d : ℕ} {p q δ : ℝ}
    (hden : (d : ℝ) - δ * p ≠ 0) (hlin : (d : ℝ) * p + p - 2 * (d : ℝ) ≠ 0) (hq1 : q - 1 ≠ 0) :
    scalingExp1 d q δ (criticalTheta0 d p δ) = ((d : ℝ) - δ * p) /
      ((d : ℝ) * p + p - 2 * (d : ℝ)) * (q - criticalExponentQc d p (1 - δ)) / (q - 1) := by
  rw [scalingExp1_def, criticalTheta0_def, criticalExponentQc_def,
    show (1 : ℝ) - (1 - δ) = δ by ring]
  set L := (d : ℝ) * p + p - 2 * (d : ℝ); set D := (d : ℝ) - δ * p
  set N := ((d : ℝ) + p) * δ * (p - 1) + p - (d : ℝ) * δ
  apply mul_left_injective₀ (mul_ne_zero (mul_ne_zero hq1 hlin) hden); dsimp only
  field_simp [hq1, hlin, hden]; ring

private lemma scalingExp2_at_criticalTheta0 {d : ℕ} {p q δ : ℝ}
    (hden : (d : ℝ) - δ * p ≠ 0) (hlin : (d : ℝ) * p + p - 2 * (d : ℝ) ≠ 0)
    (hqp : q - p + 1 ≠ 0) :
    scalingExp2 d p q δ (criticalTheta0 d p δ) = (p - 1) * ((d : ℝ) - δ * p) /
      ((d : ℝ) * p + p - 2 * (d : ℝ)) * (q - criticalExponentQc d p (1 - δ)) / (q - p + 1) := by
  rw [scalingExp2_def, criticalTheta0_def, criticalExponentQc_def,
    show (1 : ℝ) - (1 - δ) = δ by ring]
  set L := (d : ℝ) * p + p - 2 * (d : ℝ); set D := (d : ℝ) - δ * p
  set N := ((d : ℝ) + p) * δ * (p - 1) + p - (d : ℝ) * δ
  apply mul_left_injective₀ (mul_ne_zero (mul_ne_zero hqp hlin) hden); dsimp only
  field_simp [hqp, hlin, hden]; ring

/-- In the subcritical regime $q < q_c(d, p, 1 - \delta)$ ($q > \max\{1, p - 1\}$,
$q > (p - 1)/(1 - \delta)$), both scaling exponents are negative at $\theta = \theta_0$. -/
theorem scalingExp_neg_of_lt_criticalExponentQc {d : ℕ} {p q δ : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 1 < p) (hlt : p < (d : ℝ) / δ)
    (hq : max 1 (p - 1) < q) (hq_div : (p - 1) / (1 - δ) < q)
    (hq_lt : q < criticalExponentQc d p (1 - δ)) :
    scalingExp1 d q δ (criticalTheta0 d p δ) < 0 ∧
      scalingExp2 d p q δ (criticalTheta0 d p δ) < 0 := by
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  obtain ⟨-, -, hlin, -⟩ :=
    criticalTheta0_pos_of_mem_qc_regime hd hδ0 hδ1 hlt hq1 hq_div hq_lt.le
  have hden : 0 < (d : ℝ) - δ * p := by rw [sub_pos]; linarith [(lt_div_iff₀ hδ0).mp hlt]
  have hq_sub_1 : 0 < q - 1 := sub_pos.mpr hq1
  have hq_sub_p : 0 < q - p + 1 := by linarith
  have hq_sub_qc : q - criticalExponentQc d p (1 - δ) < 0 := sub_neg.mpr hq_lt
  rw [scalingExp1_at_criticalTheta0 hden.ne' hlin.ne' hq_sub_1.ne',
    scalingExp2_at_criticalTheta0 hden.ne' hlin.ne' hq_sub_p.ne']
  exact ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hden hlin) hq_sub_qc) hq_sub_1,
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (div_pos (mul_pos (sub_pos.mpr hp) hden) hlin) hq_sub_qc) hq_sub_p⟩

/-- At the critical exponent $q = q_c(d, p, 1 - \delta)$ ($q_c > 1$, $q_c > (p - 1)/(1 - \delta)$),
both scaling exponents vanish at $\theta = \theta_0 > 0$. -/
theorem scalingExp_eq_zero_at_criticalExponentQc {d : ℕ} {p δ : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 1 < p) (hlt : p < (d : ℝ) / δ)
    (hqc1 : 1 < criticalExponentQc d p (1 - δ))
    (hqc_div : (p - 1) / (1 - δ) < criticalExponentQc d p (1 - δ)) :
    max 1 (p - 1) < criticalExponentQc d p (1 - δ) ∧ 0 < criticalTheta0 d p δ ∧
      scalingExp1 d (criticalExponentQc d p (1 - δ)) δ (criticalTheta0 d p δ) = 0 ∧
      scalingExp2 d p (criticalExponentQc d p (1 - δ)) δ (criticalTheta0 d p δ) = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hp_lt_div : p - 1 < (p - 1) / (1 - δ) := by rw [lt_div_iff₀ h1δ]; nlinarith
  have hmax : max 1 (p - 1) < criticalExponentQc d p (1 - δ) :=
    max_lt hqc1 (hp_lt_div.trans hqc_div)
  obtain ⟨-, -, hlin, hθ0⟩ :=
    criticalTheta0_pos_of_mem_qc_regime hd hδ0 hδ1 hlt hqc1 hqc_div le_rfl
  have hden : 0 < (d : ℝ) - δ * p := by rw [sub_pos]; linarith [(lt_div_iff₀ hδ0).mp hlt]
  have hq_sub_1 : criticalExponentQc d p (1 - δ) - 1 ≠ 0 := (sub_pos.mpr hqc1).ne'
  have hq_sub_p : criticalExponentQc d p (1 - δ) - p + 1 ≠ 0 := by
    linarith [hp_lt_div.trans hqc_div]
  refine ⟨hmax, hθ0, ?_, ?_⟩
  · rw [scalingExp1_at_criticalTheta0 hden.ne' hlin.ne' hq_sub_1, sub_self, mul_zero, zero_div]
  · rw [scalingExp2_at_criticalTheta0 hden.ne' hlin.ne' hq_sub_p, sub_self, mul_zero, zero_div]

end ScalingAlgebra

/-! ### Absolute Continuity and Second-Order AC Spaces -/

section AbsCont

/-- $A \in AC[a, b]$ ($a < b$) iff there exists $\psi \in L^1(a, b)$ with
$A(t) = A(a) + \int_{(a, t)} \psi(s)\,\mathrm{d}s$ for all $t \in [a, b]$. -/
theorem absolutelyContinuousOnInterval_iff_exists_integrableOn {a b : ℝ} (hab : a < b)
    (A : ℝ → ℝ) : AbsolutelyContinuousOnInterval A a b ↔
      ∃ ψ : ℝ → ℝ, IntegrableOn ψ (Ioo a b) volume ∧
        ∀ t ∈ Icc a b, A t = A a + ∫ s in Ioo a t, ψ s := by
  constructor
  · intro hA
    refine ⟨deriv A,
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hA.intervalIntegrable_deriv,
      fun t ht ↦ ?_⟩
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le hab.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hAt := (hA.mono hsub).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hAt; linarith
  · rintro ⟨ψ, hψ_int, hψ_eq⟩
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hψ_int
    have hI := hi.absolutelyContinuousOnInterval_intervalIntegral' (c := a) (by simp [hab.le])
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ A a) a b :=
      (LipschitzWith.const (A a)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hc.add hI).congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht; dsimp only [Pi.add_apply]
    rw [hψ_eq t ht, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- Second-order absolute continuity on $[a, b]$: $\varphi$ is differentiable on $[a, b]$ and its
derivative within $[a, b]$ belongs to $AC[a, b]$. -/
def IsAC2On (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ φ (Icc a b) ∧ AbsolutelyContinuousOnInterval (derivWithin φ (Icc a b)) a b

/-- Definitional unfolding of `IsAC2On`. -/
lemma isAC2On_def (a b : ℝ) (φ : ℝ → ℝ) : IsAC2On a b φ = (DifferentiableOn ℝ φ (Icc a b) ∧
    AbsolutelyContinuousOnInterval (derivWithin φ (Icc a b)) a b) := rfl

/-- Unfolding equivalence for `IsAC2On`. -/
@[simp, grind =]
theorem isAC2On_iff (a b : ℝ) (φ : ℝ → ℝ) : IsAC2On a b φ ↔ DifferentiableOn ℝ φ (Icc a b) ∧
    AbsolutelyContinuousOnInterval (derivWithin φ (Icc a b)) a b := Iff.rfl

/-- Every function in $AC^2[a, b]$ ($a < b$) is absolutely continuous on $[a, b]$. -/
theorem IsAC2On.absolutelyContinuousOnInterval {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsAC2On a b φ) : AbsolutelyContinuousOnInterval φ a b := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (by rw [uIcc_of_le hab.le]; exact hφ.1.continuousOn) countable_empty (fun t ht ↦ ?_)
    hφ.2.continuousOn.intervalIntegrable
  rw [min_eq_left hab.le, max_eq_right hab.le] at ht
  exact ((hφ.1 t (Ioo_subset_Icc_self ht.1)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1.1 ht.1.2)

/-- Every $C^2$ function on $[a, b]$ ($a < b$) belongs to $AC^2[a, b]$. -/
theorem ContDiffOn.isAC2On {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : ContDiffOn ℝ 2 φ (Icc a b)) : IsAC2On a b φ := by
  refine ⟨hφ.differentiableOn (by norm_num), ?_⟩
  have hφ1 : ContDiffOn ℝ 1 (derivWithin φ (Icc a b)) (Icc a b) :=
    hφ.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hcont : ContinuousOn (derivWithin φ (Icc a b)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]; exact hφ1.continuousOn
  have hder2 : ContinuousOn (derivWithin (derivWithin φ (Icc a b)) (Icc a b)) (uIcc a b) := by
    rw [uIcc_of_le hab.le]; exact hφ1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hcont
    countable_empty (fun t ht ↦ ?_) hder2.intervalIntegrable
  rw [min_eq_left hab.le, max_eq_right hab.le] at ht
  exact ((hφ1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht.1)).hasDerivWithinAt
    ).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)

end AbsCont

/-! ### Scalar Riemann–Liouville Bridges and Image Spaces -/

section ScalarBridges

/-- Scalar evaluation of the left-sided Riemann–Liouville fractional integral. -/
theorem riemannLiouvilleIntegral_real_eq (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α c f t =
      ∫ s in Ioo c t, (t - s) ^ (α - 1) / Real.Gamma α * f s := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def]; simp_rw [smul_eq_mul]

/-- Scalar evaluation of the left-sided Riemann–Liouville integral pulling out `Γ(α)⁻¹`. -/
theorem riemannLiouvilleIntegral_eq_inv_gamma_mul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α c f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo c t, (t - s) ^ (α - 1) * f s := by
  rw [riemannLiouvilleIntegral_real_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring

/-- Scalar evaluation of the right-sided Riemann–Liouville fractional integral. -/
theorem riemannLiouvilleIntegralRight_real_eq (α d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegralRight α d f t =
      ∫ s in Ioo t d, (s - t) ^ (α - 1) / Real.Gamma α * f s := by
  rw [MeasureTheory.riemannLiouvilleIntegralRight_def]; simp_rw [smul_eq_mul]

/-- Scalar evaluation of the right-sided Riemann–Liouville integral pulling out `Γ(α)⁻¹`. -/
theorem riemannLiouvilleIntegralRight_eq_inv_gamma_mul (α d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegralRight α d f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo t d, (s - t) ^ (α - 1) * f s := by
  rw [riemannLiouvilleIntegralRight_real_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring

/-- Scalar evaluation of the left-sided Riemann–Liouville fractional derivative. -/
theorem riemannLiouvilleDeriv_eq_deriv (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleDeriv α c f t =
      deriv (MeasureTheory.riemannLiouvilleIntegral (1 - α) c f) t :=
  MeasureTheory.riemannLiouvilleDeriv_def α c f t

/-- Scalar evaluation of the first-order right-sided Riemann–Liouville fractional derivative. -/
theorem riemannLiouvilleDerivRightOrder_one_eq_neg_deriv (α d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t =
      -deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f) t := by
  rw [MeasureTheory.riemannLiouvilleDerivRightOrder_def, Nat.cast_one, pow_one, neg_one_smul,
    iteratedDeriv_one]

/-- Scalar evaluation of the second-order right-sided Riemann–Liouville derivative of order
$1 + \alpha$. -/
theorem riemannLiouvilleDerivRightOrder_two_eq_iteratedDeriv (α d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + α) d f t =
      iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f) t := by
  rw [MeasureTheory.riemannLiouvilleDerivRightOrder_def, Nat.cast_ofNat,
    show (2 : ℝ) - (1 + α) = 1 - α by ring, neg_one_sq, one_smul]

/-- Image space $I_{c^+}^\alpha(L^q(c, d))$ of left-sided Riemann–Liouville integrals. -/
def MemLeftRLImage (α c d : ℝ) (q : ENNReal) (g : ℝ → ℝ) : Prop := ∃ h : ℝ → ℝ,
  MemLp h q (volume.restrict (Ioo c d)) ∧ EqOn g (MeasureTheory.riemannLiouvilleIntegral α c h)
    (Ioo c d)

/-- Definitional unfolding of `MemLeftRLImage`. -/
lemma memLeftRLImage_def (α c d : ℝ) (q : ENNReal) (g : ℝ → ℝ) : MemLeftRLImage α c d q g =
    (∃ h : ℝ → ℝ, MemLp h q (volume.restrict (Ioo c d)) ∧
      EqOn g (MeasureTheory.riemannLiouvilleIntegral α c h) (Ioo c d)) := rfl

/-- Unfolding equivalence for `MemLeftRLImage`. -/
@[simp, grind =] theorem memLeftRLImage_iff (α c d : ℝ) (q : ENNReal) (g : ℝ → ℝ) :
    MemLeftRLImage α c d q g ↔ ∃ h : ℝ → ℝ, MemLp h q (volume.restrict (Ioo c d)) ∧
      EqOn g (MeasureTheory.riemannLiouvilleIntegral α c h) (Ioo c d) := Iff.rfl

/-- Image space $I_{d^-}^\alpha(L^p(c, d))$ of right-sided Riemann–Liouville integrals. -/
def MemRightRLImage (α c d : ℝ) (p : ENNReal) (f : ℝ → ℝ) : Prop := ∃ h : ℝ → ℝ,
  MemLp h p (volume.restrict (Ioo c d)) ∧ EqOn f
    (MeasureTheory.riemannLiouvilleIntegralRight α d h) (Ioo c d)

/-- Definitional unfolding of `MemRightRLImage`. -/
lemma memRightRLImage_def (α c d : ℝ) (p : ENNReal) (f : ℝ → ℝ) : MemRightRLImage α c d p f =
    (∃ h : ℝ → ℝ, MemLp h p (volume.restrict (Ioo c d)) ∧
      EqOn f (MeasureTheory.riemannLiouvilleIntegralRight α d h) (Ioo c d)) := rfl

/-- Unfolding equivalence for `MemRightRLImage`. -/
@[simp, grind =] theorem memRightRLImage_iff (α c d : ℝ) (p : ENNReal) (f : ℝ → ℝ) :
    MemRightRLImage α c d p f ↔ ∃ h : ℝ → ℝ, MemLp h p (volume.restrict (Ioo c d)) ∧
      EqOn f (MeasureTheory.riemannLiouvilleIntegralRight α d h) (Ioo c d) := Iff.rfl

end ScalarBridges

/-! ### Semigroup Identity for $L^1$, Abel Inversion, and Higher-Order Derivative -/

section AbelInversion

private lemma integrableOn_of_memLp_Ioo {c d : ℝ} {r : ENNReal} {φ : ℝ → ℝ}
    (hr : 1 ≤ r) (hφ : MemLp φ r (volume.restrict (Ioo c d))) :
    IntegrableOn φ (Ioo c d) volume := by
  have : Fact (volume (Ioo c d) < (⊤ : ENNReal)) := ⟨by simp [Real.volume_Ioo]⟩
  exact memLp_one_iff_integrable.mp (hφ.mono_exponent hr)

private lemma intervalIntegrable_sub_of_Icc {f : ℝ → ℝ} {c d x y : ℝ}
    (hf : IntervalIntegrable f volume c d) (hcx : c ≤ x) (hxy : x ≤ y) (hyd : y ≤ d) :
    IntervalIntegrable f volume x y := hf.mono_set
  (by rw [uIcc_of_le (hcx.trans (hxy.trans hyd)), uIcc_of_le hxy]; exact Icc_subset_Icc hcx hyd)

private lemma setIntegral_Ioo_right_eq_sub {f : ℝ → ℝ} {c d y : ℝ}
    (hf : IntervalIntegrable f volume c d) (hy : y ∈ Icc c d) :
    (∫ s in Ioo y d, f s) = (∫ s in c..d, f s) - ∫ s in c..y, f s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_of_Icc hf le_rfl hy.1 hy.2)
      (intervalIntegrable_sub_of_Icc hf hy.1 hy.2 le_rfl),
    add_sub_cancel_left, intervalIntegral.integral_of_le hy.2, integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_comp_sub_Ioo {c d : ℝ} {φ : ℝ → ℝ}
    (hcd : c ≤ d) (hφ : IntegrableOn φ (Ioo c d) volume) :
    IntegrableOn (fun s ↦ φ (c + d - s)) (Ioo c d) volume := by
  have hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr hφ).comp_sub_left (c + d)
  rw [show c + d - d = c by ring, show c + d - c = d by ring] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mp hi.symm

private lemma ac_right_rep {c d : ℝ} {A : ℝ → ℝ} (hcd : c < d)
    (hA : AbsolutelyContinuousOnInterval A c d) :
    ∀ t ∈ Icc c d, A t = A d - ∫ s in Ioo t d, deriv A s := fun t ht ↦ by
  have hsub : uIcc t d ⊆ uIcc c d := by
    rw [uIcc_of_le hcd.le, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
  have hftc := (hA.mono hsub).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.2, integral_Ioc_eq_integral_Ioo] at hftc; linarith

private lemma riemannLiouville_tonelli_left {α β c t : ℝ} {φ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 ≤ α + β) (hφ : IntegrableOn φ (Ioo c t) volume) :
    Integrable (Function.uncurry fun u s ↦ if s < u then
        ((t - u) ^ (α - 1) / Real.Gamma α) * ((u - s) ^ (β - 1) / Real.Gamma β) * φ s else 0)
        ((volume.restrict (Ioo c t)).prod (volume.restrict (Ioo c t))) ∧
      MeasureTheory.riemannLiouvilleIntegral α c
        (MeasureTheory.riemannLiouvilleIntegral β c φ) t =
        MeasureTheory.riemannLiouvilleIntegral (α + β) c φ t := by
  let μ : Measure ℝ := volume.restrict (Ioo c t)
  let K : ℝ → ℝ → ℝ := fun u s ↦ if s < u then
    ((t - u) ^ (α - 1) / Real.Gamma α) * ((u - s) ^ (β - 1) / Real.Gamma β) * φ s else 0
  have hGα := Real.Gamma_pos_of_pos hα; have hGβ := Real.Gamma_pos_of_pos hβ
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        ((t - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β) :=
      (((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)
    exact (hm.aestronglyMeasurable.mul hφ.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet |>.congr (Eventually.of_forall
        fun p ↦ by simp only [Function.uncurry]; by_cases h : p.2 < p.1 <;> simp [K, h])
  have hinner_val : ∀ s ∈ Ioo c t, (∫ u in Ioo s t, ((t - u) ^ (α - 1) / Real.Gamma α) *
      ((u - s) ^ (β - 1) / Real.Gamma β)) = (t - s) ^ (α + β - 1) / Real.Gamma (α + β) := by
    intro s hs
    have hpull : (∫ u in Ioo s t, ((t - u) ^ (α - 1) / Real.Gamma α) *
        ((u - s) ^ (β - 1) / Real.Gamma β)) = (Real.Gamma β)⁻¹ *
        MeasureTheory.riemannLiouvilleIntegral α s (fun u ↦ (u - s) ^ (β - 1)) t := by
      rw [riemannLiouvilleIntegral_real_eq, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
    rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
      show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring]; field_simp [hGβ.ne']
  have hinner_int : ∀ s ∈ Ioo c t, IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) *
      ((u - s) ^ (β - 1) / Real.Gamma β)) (Ioo s t) volume := fun s _ ↦
    IntegrableOn.congr_fun ((MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hα (by linarith : -1 < β - 1) s t)
      ).const_mul (Real.Gamma β)⁻¹) (fun u _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_Ioo
  have hK_lint : ∫⁻ p, ‖Function.uncurry K p‖ₑ ∂(μ.prod μ) < (⊤ : ENNReal) := by
    rw [lintegral_prod _ hK_meas.eNorm, lintegral_lintegral_swap (μ := μ) (ν := μ)
      (f := fun u s ↦ ‖Function.uncurry K (u, s)‖ₑ) hK_meas.eNorm]
    have hcol : ∀ s ∈ Ioo c t, (∫⁻ u, ‖Function.uncurry K (u, s)‖ₑ ∂μ) ≤
        ENNReal.ofReal ((t - c) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖φ s‖ₑ := fun s hs ↦ by
      have hind : ∀ u ∈ Ioo c t, ‖Function.uncurry K (u, s)‖ₑ = (Ioo s t).indicator (fun u ↦
          ‖φ s‖ₑ * ENNReal.ofReal (((t - u) ^ (α - 1) / Real.Gamma α) *
            ((u - s) ^ (β - 1) / Real.Gamma β))) u := fun u hu ↦ by
        by_cases hsu : s < u
        · have hk : 0 < ((t - u) ^ (α - 1) / Real.Gamma α) * ((u - s) ^ (β - 1) / Real.Gamma β) :=
            mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) hGα)
              (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hsu) _) hGβ)
          simp only [Function.uncurry, K, hsu, ↓reduceIte, show u ∈ Ioo s t from ⟨hsu, hu.2⟩,
            indicator_of_mem]
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hk, ENNReal.ofReal_mul hk.le,
            mul_comm, Real.eNorm_eq_ofReal_abs]
        · simp [Function.uncurry, K, hsu, show u ∉ Ioo s t from fun h ↦ hsu h.1]
      have hnn : ∀ᵐ u ∂volume.restrict (Ioo s t),
          0 ≤ ((t - u) ^ (α - 1) / Real.Gamma α) * ((u - s) ^ (β - 1) / Real.Gamma β) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).le hGα.le)
          (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _).le hGβ.le)
      rw [setLIntegral_congr_fun measurableSet_Ioo hind, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
        lintegral_const_mul' _ _ eNorm_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hinner_int s hs) hnn, hinner_val s hs, mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)).le)) le_rfl
    exact ((setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hcol)).trans_eq
      (lintegral_const_mul'' _ hφ.aestronglyMeasurable.eNorm)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.2)
  refine ⟨⟨hK_meas, hK_lint⟩, ?_⟩
  have hlhs : (∫ u, ∫ s, K u s ∂μ ∂μ) = MeasureTheory.riemannLiouvilleIntegral α c
      (MeasureTheory.riemannLiouvilleIntegral β c φ) t := by
    rw [riemannLiouvilleIntegral_real_eq]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hslice : (fun s ↦ K u s) =ᵐ[μ] (Ioo c u).indicator (fun s ↦
        ((t - u) ^ (α - 1) / Real.Gamma α) * (((u - s) ^ (β - 1) / Real.Gamma β) * φ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hsu : s < u <;> [simp [K, hsu, hs.1, mul_assoc];
        simp [K, hsu, show s ∉ Ioo c u from fun h ↦ hsu h.2]]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le), integral_const_mul,
      riemannLiouvilleIntegral_real_eq]
  have hrhs : (∫ s, ∫ u, K u s ∂μ ∂μ) = MeasureTheory.riemannLiouvilleIntegral (α + β) c φ t := by
    rw [riemannLiouvilleIntegral_real_eq]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hslice : (fun u ↦ K u s) =ᵐ[μ] (Ioo s t).indicator (fun u ↦
        (((t - u) ^ (α - 1) / Real.Gamma α) * ((u - s) ^ (β - 1) / Real.Gamma β)) * φ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hsu : s < u <;> [simp [K, hsu, hu.2];
        simp [K, hsu, show u ∉ Ioo s t from fun h ↦ hsu h.1]]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_mul_const,
      hinner_val s hs]
  rw [← hlhs, integral_integral_swap ⟨hK_meas, hK_lint⟩, hrhs]

private lemma integrableOn_riemannLiouvilleIntegralRight_of_integrableOn
    {α c d : ℝ} {φ : ℝ → ℝ} (hα : 0 < α) (hcd : c < d) (hφ : IntegrableOn φ (Ioo c d) volume) :
    IntegrableOn (MeasureTheory.riemannLiouvilleIntegralRight α d φ) (Ioo c d) volume := by
  let ψ : ℝ → ℝ := fun s ↦ φ (c + d - s)
  have hK := (riemannLiouville_tonelli_left one_pos hα (by linarith)
    (integrableOn_comp_sub_Ioo hcd.le hφ)).1
  have hleft : IntegrableOn (MeasureTheory.riemannLiouvilleIntegral α c ψ) (Ioo c d) volume := by
    refine hK.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hslice : (fun s ↦ if s < u then ((d - u) ^ ((1 : ℝ) - 1) / Real.Gamma 1) *
        ((u - s) ^ (α - 1) / Real.Gamma α) * ψ s else 0) =ᵐ[volume.restrict (Ioo c d)]
        (Ioo c u).indicator (fun s ↦ ((u - s) ^ (α - 1) / Real.Gamma α) * ψ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hsu : s < u <;> [simp [hsu, hs.1, Real.Gamma_one];
        simp [hsu, show s ∉ Ioo c u from fun h ↦ hsu h.2]]
    dsimp only [Function.uncurry]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le),
      riemannLiouvilleIntegral_real_eq]
  exact (integrableOn_comp_sub_Ioo hcd.le hleft).congr_fun
    (fun t _ ↦ (MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α c d φ t).symm)
    measurableSet_Ioo

private lemma riemannLiouvilleIntegralRight_semigroup_of_integrableOn
    {α β c d t : ℝ} {φ : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : 1 ≤ α + β)
    (hφ : IntegrableOn φ (Ioo c d) volume) (ht : t ∈ Icc c d) :
    MeasureTheory.riemannLiouvilleIntegralRight α d
        (MeasureTheory.riemannLiouvilleIntegralRight β d φ) t =
      MeasureTheory.riemannLiouvilleIntegralRight (α + β) d φ t := by
  rcases eq_or_lt_of_le ht.2 with rfl | htd
  · simp
  let ψ : ℝ → ℝ := fun s ↦ φ (c + d - s)
  have hψ := integrableOn_comp_sub_Ioo (ht.1.trans htd.le) hφ
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α c
        (fun s ↦ MeasureTheory.riemannLiouvilleIntegralRight β d φ (c + d - s)) (c + d - t) =
      MeasureTheory.riemannLiouvilleIntegral α c (MeasureTheory.riemannLiouvilleIntegral β c ψ)
        (c + d - t) := MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ by
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub β c d φ (c + d - s),
      show c + d - (c + d - s) = s by ring]
  rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α c d _ t, hcongr,
    (riemannLiouville_tonelli_left hα hβ hsum
      (hψ.mono_set (Ioo_subset_Ioo_right (by linarith [ht.1])))).2,
    ← MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (α + β) c d φ t]

/-- Left-sided primitive identity (Proposition 2.6): for $0 < \alpha < 1$ and
$\varphi \in L^r(c, d)$ ($1 \le r$), $I_{c^+}^{1 - \alpha} I_{c^+}^\alpha \varphi = I_{c^+}^1
\varphi$ on $[c, d]$. -/
theorem riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral {α c d : ℝ} {r : ENNReal}
    {φ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 ≤ r)
    (hφ : MemLp φ r (volume.restrict (Ioo c d))) :
    ∀ t ∈ Icc c d, MeasureTheory.riemannLiouvilleIntegral (1 - α) c
      (MeasureTheory.riemannLiouvilleIntegral α c φ) t = ∫ s in Ioo c t, φ s := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp
  simpa [sub_add_cancel] using (riemannLiouville_tonelli_left (sub_pos.mpr hα1) hα0 (by linarith)
    ((integrableOn_of_memLp_Ioo hr hφ).mono_set (Ioo_subset_Ioo_right ht.2))).2

/-- Left-sided Abel inversion (`\label{I3}`): for $0 < \alpha < 1$ and $\varphi \in L^r(c, d)$
($1 \le r$), $D_{c^+}^\alpha I_{c^+}^\alpha \varphi = \varphi$ a.e. on $(c, d)$. -/
theorem ae_hasDerivAt_and_riemannLiouvilleDeriv_riemannLiouvilleIntegral {α c d : ℝ}
    {r : ENNReal} {φ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hcd : c < d) (hr : 1 ≤ r)
    (hφ : MemLp φ r (volume.restrict (Ioo c d))) :
    ∀ᵐ t ∂volume.restrict (Ioo c d),
      HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) c
          (MeasureTheory.riemannLiouvilleIntegral α c φ)) (φ t) t ∧
        MeasureTheory.riemannLiouvilleDeriv α c
          (MeasureTheory.riemannLiouvilleIntegral α c φ) t = φ t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr
    (integrableOn_of_memLp_Ioo hr hφ)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht_ldt ht_mem
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) c
        (MeasureTheory.riemannLiouvilleIntegral α c φ) =ᶠ[𝓝 t] fun x ↦ ∫ s in c..x, φ s := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy
    rw [riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral hα0 hα1 hr hφ y
      (Ioo_subset_Icc_self hy), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1.le]
  have hd := (ht_ldt (by rw [uIcc_of_le hcd.le]; exact Ioo_subset_Icc_self ht_mem) c
    left_mem_uIcc).congr_of_eventuallyEq hev
  exact ⟨hd, by rw [riemannLiouvilleDeriv_eq_deriv, hd.deriv]⟩

/-- Right-sided primitive identity: for $0 < \alpha < 1$ and $\varphi \in L^r(c, d)$ ($1 \le r$),
$I_{d^-}^{1 - \alpha} I_{d^-}^\alpha \varphi = I_{d^-}^1 \varphi$ on $[c, d]$. -/
theorem riemannLiouvilleIntegralRight_one_sub_riemannLiouvilleIntegralRight {α c d : ℝ}
    {r : ENNReal} {φ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 ≤ r)
    (hφ : MemLp φ r (volume.restrict (Ioo c d))) :
    ∀ t ∈ Icc c d, MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
      (MeasureTheory.riemannLiouvilleIntegralRight α d φ) t = ∫ s in Ioo t d, φ s := fun t ht ↦ by
  simpa [sub_add_cancel, riemannLiouvilleIntegralRight_real_eq] using
    riemannLiouvilleIntegralRight_semigroup_of_integrableOn (sub_pos.mpr hα1) hα0 (by linarith)
      (integrableOn_of_memLp_Ioo hr hφ) ht

/-- Right-sided Abel inversion: for $0 < \alpha < 1$ and $\varphi \in L^r(c, d)$ ($1 \le r$),
$D_{d^-}^\alpha I_{d^-}^\alpha \varphi = \varphi$ a.e. on $(c, d)$. -/
theorem ae_hasDerivAt_and_riemannLiouvilleDerivRight_riemannLiouvilleIntegralRight {α c d : ℝ}
    {r : ENNReal} {φ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hcd : c < d) (hr : 1 ≤ r)
    (hφ : MemLp φ r (volume.restrict (Ioo c d))) :
    ∀ᵐ t ∂volume.restrict (Ioo c d),
      HasDerivAt (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
          (MeasureTheory.riemannLiouvilleIntegralRight α d φ)) (-φ t) t ∧
        MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d
          (MeasureTheory.riemannLiouvilleIntegralRight α d φ) t = φ t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr
    (integrableOn_of_memLp_Ioo hr hφ)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht_ldt ht_mem
  have hd_sub : HasDerivAt (fun x ↦ (∫ s in c..d, φ s) - ∫ s in c..x, φ s) (-φ t) t := by
    simpa using (hasDerivAt_const t (∫ s in c..d, φ s)).fun_sub
      (ht_ldt (by rw [uIcc_of_le hcd.le]; exact Ioo_subset_Icc_self ht_mem) c left_mem_uIcc)
  have hev : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
        (MeasureTheory.riemannLiouvilleIntegralRight α d φ) =ᶠ[𝓝 t]
      fun x ↦ (∫ s in c..d, φ s) - ∫ s in c..x, φ s := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy
    rw [riemannLiouvilleIntegralRight_one_sub_riemannLiouvilleIntegralRight
      hα0 hα1 hr hφ y (Ioo_subset_Icc_self hy),
      setIntegral_Ioo_right_eq_sub hi (Ioo_subset_Icc_self hy)]
  have hd := hd_sub.congr_of_eventuallyEq hev
  exact ⟨hd, by rw [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv, hd.deriv, neg_neg]⟩

private lemma continuousOn_riemannLiouvilleIntegralRight_of_continuousOn
    {α c d : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hcd : c ≤ d) (hf : ContinuousOn f (Icc c d)) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegralRight α d f) (Icc c d) :=
  ((MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hcd
    (hf.comp (continuous_sub_left (c + d)).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)).comp
    (continuous_sub_left (c + d)).continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ).congr fun t _ ↦ MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α c d f t

private lemma hasDerivAt_sub_rpow_div_gamma {α d t : ℝ} (hα1 : α < 1) (htd : t < d) (a : ℝ) :
    HasDerivAt (fun x ↦ (d - x) ^ (1 - α) / Real.Gamma (2 - α) * a)
      (-((d - t) ^ (-α) / Real.Gamma (1 - α) * a)) t := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : HasDerivAt (fun x : ℝ ↦ (d - x) ^ (1 - α))
      ((1 - α) * (d - t) ^ ((1 - α) - 1) * (-1)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr htd).ne')).comp t
      ((hasDerivAt_id t).const_sub d)).congr_deriv (by ring)
  refine ((hpow.div_const (Real.Gamma (2 - α))).mul_const a).congr_deriv ?_
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α,
    show (1 - α) - 1 = -α by ring]; field_simp [h1α, hG.ne']

private lemma hasDerivAt_setIntegral_Ioo_left_of_continuousOn
    {c d t : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c d)) (ht : t ∈ Ioo c d) :
    HasDerivAt (fun x ↦ ∫ s in Ioo c x, g s) (g t) t := by
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) (ht.1.trans ht.2).le
  refine (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_sub_of_Icc hi le_rfl ht.1.le ht.2.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_setIntegral_Ioo_right_of_continuousOn
    {c d t : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c d)) (ht : t ∈ Ioo c d) :
    HasDerivAt (fun x ↦ ∫ s in Ioo x d, g s) (-g t) t := by
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) (ht.1.trans ht.2).le
  have hd := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_sub_of_Icc hi le_rfl ht.1.le ht.2.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hd_sub : HasDerivAt (fun x ↦ (∫ s in c..d, g s) - ∫ s in c..x, g s) (-g t) t := by
    simpa using (hasDerivAt_const t (∫ s in c..d, g s)).fun_sub hd
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact setIntegral_Ioo_right_eq_sub hi (Ioo_subset_Icc_self hy)

private lemma ac_right_fractional_decomposition {α c d : ℝ} {A ψ : ℝ → ℝ}
    (hα1 : α < 1) (hcd : c < d) (hψ : IntegrableOn ψ (Ioo c d) volume)
    (hrep : ∀ t ∈ Icc c d, A t = A d - ∫ s in Ioo t d, ψ s) :
    ∀ t ∈ Icc c d, MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d A t =
      (d - t) ^ (1 - α) / Real.Gamma (2 - α) * A d -
        ∫ s in Ioo t d, MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d ψ s := fun t ht ↦ by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr hψ
  have hI_cont :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral' (c := c) left_mem_uIcc).continuousOn
  rw [uIcc_of_le hcd.le] at hI_cont
  have hψ_cont : ContinuousOn (fun s ↦ ∫ u in Ioo s d, ψ u) (Icc c d) :=
    ((continuousOn_const (c := ∫ u in c..d, ψ u)).sub hI_cont).congr fun s hs ↦
      setIntegral_Ioo_right_eq_sub hi hs
  have hint1 : MeasureTheory.RiemannLiouvilleIntegrableRight (1 - α) d (fun _ : ℝ ↦ A d) t := by
    rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub (1 - α) c d _ t]
    exact ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1) continuousOn_const
  have hint2 : MeasureTheory.RiemannLiouvilleIntegrableRight (1 - α) d
      (fun s ↦ ∫ u in Ioo s d, ψ u) t := by
    rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub (1 - α) c d _ t]
    exact (hψ_cont.comp (continuous_sub_left (c + d)).continuousOn fun s hs ↦
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩).riemannLiouvilleIntegrable (sub_pos.mpr hα1)
  have hcongr : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d A t =
      MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
        ((fun _ ↦ A d) - fun s ↦ ∫ u in Ioo s d, ψ u) t :=
    MeasureTheory.riemannLiouvilleIntegralRight_congr fun s hs ↦
      hrep s ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hconst_eval : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d (fun _ ↦ A d) t =
      (d - t) ^ (1 - α) / Real.Gamma (2 - α) * A d := by
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) c d _ t,
      MeasureTheory.riemannLiouvilleIntegral_const (sub_pos.mpr hα1)
        (by linarith [ht.2] : c ≤ c + d - t) _,
      show c + d - t - c = d - t by ring, show (1 - α + 1 : ℝ) = 2 - α by ring, smul_eq_mul]
  have hsub_rl : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
        (fun s ↦ ∫ u in Ioo s d, ψ u) t =
      ∫ s in Ioo t d, MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d ψ s := by
    have h1 : (fun s ↦ ∫ u in Ioo s d, ψ u) = MeasureTheory.riemannLiouvilleIntegralRight 1 d ψ :=
      funext fun s ↦ by simp [riemannLiouvilleIntegralRight_real_eq]
    rw [h1, riemannLiouvilleIntegralRight_semigroup_of_integrableOn (sub_pos.mpr hα1) one_pos
        (by linarith) hψ ht, add_comm (1 - α) 1,
      ← riemannLiouvilleIntegralRight_semigroup_of_integrableOn one_pos (sub_pos.mpr hα1)
        (by linarith) hψ ht]
    simp [riemannLiouvilleIntegralRight_real_eq]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_sub hint1 hint2, hconst_eval, hsub_rl]

private lemma isAC2On_deriv_formula {α c d : ℝ} {φ : ℝ → ℝ}
    (hα1 : α < 1) (hcd : c < d) (hφ : IsAC2On c d φ) :
    ∀ t ∈ Ioo c d, HasDerivAt (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ)
      (-((d - t) ^ (-α) / Real.Gamma (1 - α) * φ d -
        MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d (derivWithin φ (Icc c d)) t)) t := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc c d)
  have hφ1_cont : ContinuousOn φ₁ (Icc c d) := by
    have h := hφ.2.continuousOn; rwa [uIcc_of_le hcd.le] at h
  have hrep : ∀ t ∈ Icc c d, φ t = φ d - ∫ s in Ioo t d, φ₁ s := fun t ht ↦ by
    have hcongr : (∫ s in Ioo t d, deriv φ s) = ∫ s in Ioo t d, φ₁ s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)).symm
    linarith [ac_right_rep hcd (hφ.absolutelyContinuousOnInterval hcd) t ht, hcongr]
  have hdecomp := ac_right_fractional_decomposition hα1 hcd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp
      (hφ1_cont.intervalIntegrable_of_Icc (μ := volume) hcd.le)) hrep
  have hg1_cont := continuousOn_riemannLiouvilleIntegralRight_of_continuousOn
    (sub_pos.mpr hα1) hcd.le hφ1_cont
  intro t ht
  have hev : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ =ᶠ[𝓝 t]
      fun x ↦ (d - x) ^ (1 - α) / Real.Gamma (2 - α) * φ d -
        ∫ s in Ioo x d, MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ₁ s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy; exact hdecomp y (Ioo_subset_Icc_self hy)
  exact ((hasDerivAt_sub_rpow_div_gamma hα1 ht.2 (φ d)).sub
    (hasDerivAt_setIntegral_Ioo_right_of_continuousOn hg1_cont ht)).congr_of_eventuallyEq
      hev |>.congr_deriv (by ring)

/-- Differentiability of $I_{d^-}^{1 - \alpha} \varphi$ on $(c, d)$ for $\varphi \in AC^2[c, d]$
(Proposition 2.6). -/
theorem differentiableOn_riemannLiouvilleIntegralRight_of_isAC2On {α c d : ℝ} {φ : ℝ → ℝ}
    (hα1 : α < 1) (hcd : c < d) (hφ : IsAC2On c d φ) :
    DifferentiableOn ℝ (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ) (Ioo c d) :=
  fun t ht ↦ (isAC2On_deriv_formula hα1 hcd hφ t ht).differentiableAt.differentiableWithinAt

/-- Higher-order right-sided fractional derivative identity (`\label{I4}`): for $\alpha < 1$
and $\varphi \in AC^2[c, d]$, $D_{d^-}^\alpha \varphi$ is differentiable a.e. on $(c, d)$ and
$-\frac{\mathrm{d}}{\mathrm{d}t} D_{d^-}^\alpha \varphi = D_{d^-}^{2, 1 + \alpha} \varphi$. -/
theorem ae_differentiableAt_and_neg_deriv_riemannLiouvilleDerivRightOrder_of_isAC2On
    {α c d : ℝ} {φ : ℝ → ℝ} (hα1 : α < 1) (hcd : c < d) (hφ : IsAC2On c d φ) :
    ∀ᵐ t ∂volume.restrict (Ioo c d),
      DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d φ) t ∧
        -deriv (MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d φ) t =
          MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + α) d φ t := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc c d); let ψ₂ : ℝ → ℝ := deriv φ₁
  have hder1 : ∀ t ∈ Ioo c d, MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d φ t =
      (d - t) ^ (-α) / Real.Gamma (1 - α) * φ d -
        MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ₁ t := fun t ht ↦ by
    rw [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv,
      (isAC2On_deriv_formula hα1 hcd hφ t ht).deriv, neg_neg]
  have hψ2_int : IntegrableOn ψ₂ (Ioo c d) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hφ.2.intervalIntegrable_deriv
  have hdecomp2 := ac_right_fractional_decomposition hα1 hcd hψ2_int (ac_right_rep hcd hφ.2)
  let g₂ : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d ψ₂
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr
    (integrableOn_riemannLiouvilleIntegralRight_of_integrableOn (sub_pos.mpr hα1) hcd hψ2_int)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi2.ae_hasDerivAt_integral] with t ht_ldt ht_mem
  have hd_sub : HasDerivAt (fun x ↦ (∫ s in c..d, g₂ s) - ∫ s in c..x, g₂ s) (-g₂ t) t := by
    simpa using (hasDerivAt_const t (∫ s in c..d, g₂ s)).fun_sub
      (ht_ldt (by rw [uIcc_of_le hcd.le]; exact Ioo_subset_Icc_self ht_mem) c left_mem_uIcc)
  have hd_right : DifferentiableAt ℝ (fun x ↦ ∫ s in Ioo x d, g₂ s) t := by
    refine (hd_sub.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy
    exact setIntegral_Ioo_right_eq_sub hi2 (Ioo_subset_Icc_self hy)
  have hd_pow1 : DifferentiableAt ℝ (fun x ↦ (d - x) ^ (-α) / Real.Gamma (1 - α) * φ d) t :=
    (((Real.hasDerivAt_rpow_const (Or.inl (sub_ne_zero.mpr ht_mem.2.ne'))).comp t
      ((hasDerivAt_id t).const_sub d)).div_const _ |>.mul_const _).differentiableAt
  have hev_full : MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d φ =ᶠ[𝓝 t]
      fun x ↦ (d - x) ^ (-α) / Real.Gamma (1 - α) * φ d -
        ((d - x) ^ (1 - α) / Real.Gamma (2 - α) * φ₁ d - ∫ s in Ioo x d, g₂ s) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy
    rw [hder1 y hy, hdecomp2 y (Ioo_subset_Icc_self hy)]
  refine ⟨(hd_pow1.sub ((hasDerivAt_sub_rpow_div_gamma hα1 ht_mem.2
    (φ₁ d)).differentiableAt.sub hd_right)).congr_of_eventuallyEq hev_full, ?_⟩
  rw [show MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d φ = -fun s ↦
      deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d φ) s from
      funext (riemannLiouvilleDerivRightOrder_one_eq_neg_deriv α d φ),
    deriv.neg, neg_neg, riemannLiouvilleDerivRightOrder_two_eq_iteratedDeriv,
    iteratedDeriv_succ, iteratedDeriv_one]

end AbelInversion

/-! ### Fractional Integration by Parts -/

section FractionalIBP

private lemma integrableOn_mul_of_hls_bound {α c d p q : ℝ} {h_f h_g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q ≤ 1 + α)
    (hf : MemLp h_f (ENNReal.ofReal p) (volume.restrict (Ioo c d)))
    (hg : MemLp h_g (ENNReal.ofReal q) (volume.restrict (Ioo c d))) :
    Integrable (Function.uncurry fun t s ↦
        if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) * h_f t * h_g s else 0)
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo c d))) := by
  let μ : Measure ℝ := volume.restrict (Ioo c d)
  let ε : ℝ := min (1 - α) (1 - 1 / q) / 2
  have hε0 : 0 < ε := by
    have : 1 / q < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hq
    dsimp [ε]; positivity
  have hε1 : ε ≤ (1 - α) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε2 : ε ≤ (1 - 1 / q) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let u : ℝ := max (1 / p) (α + ε)
  have hu_lt_one : u < 1 :=
    max_lt (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp) (by linarith)
  have hu0 : 0 < u := hα0.trans (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  let p₁ : ℝ := u⁻¹; let p₁' : ℝ := (1 - u)⁻¹; let q₀ : ℝ := (1 - u + α)⁻¹
  have hp₁_le : p₁ ≤ p := by
    rw [inv_le_comm₀ hu0 (by linarith : 0 < p), inv_eq_one_div]; exact le_max_left _ _
  have hq₀_den : 0 < 1 - u + α := by linarith
  have hq₀_gt : 1 < q₀ := (one_lt_inv₀ hq₀_den).mpr
    (by have : α < u := lt_of_lt_of_le (by linarith) (le_max_right _ _); linarith)
  have hq₀_le : q₀ ≤ q := by
    rw [inv_le_comm₀ hq₀_den (by linarith : 0 < q), inv_eq_one_div]
    rcases le_or_gt (1 / p) (α + ε) with h | h <;> [rw [show u = α + ε from max_eq_right h];
      rw [show u = 1 / p from max_eq_left h.le]] <;> linarith
  have : Fact (volume (Ioo c d) < (⊤ : ENNReal)) := ⟨by simp [Real.volume_Ioo]⟩
  let F_f : ℝ → ℝ := (Ioo c d).indicator fun t ↦ |h_f t|
  let F_g : ℝ → ℝ := (Ioo c d).indicator fun s ↦ |h_g s|
  have hF_f : MemLp F_f (p₁.toNNReal : ℝ≥0∞) volume := by
    change MemLp F_f (ENNReal.ofReal p₁) _; rw [memLp_indicator_iff_restrict
      measurableSet_Ioo.nullMeasurableSet]
    exact (hf.mono_exponent (ENNReal.ofReal_le_ofReal hp₁_le)).norm
  have hF_g : MemLp F_g (q₀.toNNReal : ℝ≥0∞) volume := by
    change MemLp F_g (ENNReal.ofReal q₀) _; rw [memLp_indicator_iff_restrict
      measurableSet_Ioo.nullMeasurableSet]
    exact (hg.mono_exponent (ENNReal.ofReal_le_ofReal hq₀_le)).norm
  have hrel : (p₁'.toNNReal : ℝ)⁻¹ = (q₀.toNNReal : ℝ)⁻¹ - α / Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, Nat.cast_one, div_one, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), inv_inv, inv_inv]; ring
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ) volume hα0
    ((Real.lt_toNNReal_iff_coe_lt).mpr hq₀_gt) hrel
  have hRp_lt : eLpNorm (TauCeti.rieszPotential volume α F_g) (p₁'.toNNReal : ℝ≥0∞) volume < ⊤ :=
    (hC F_g).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hF_g.eLpNorm_lt_top)
  have htrip : ENNReal.HolderTriple (p₁'.toNNReal : ℝ≥0∞) (p₁.toNNReal : ℝ≥0∞) 1 := by
    refine ⟨?_⟩; change (ENNReal.ofReal p₁')⁻¹ + (ENNReal.ofReal p₁)⁻¹ = 1⁻¹
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show p₁'⁻¹ + p₁⁻¹ = 1 by simp [p₁', p₁], ENNReal.ofReal_one, inv_one]
  have hRp_meas : AEStronglyMeasurable (TauCeti.rieszPotential volume α F_g) volume :=
    (TauCeti.aemeasurable_rieszPotential hF_g.aestronglyMeasurable.eNorm).aestronglyMeasurable
  have hF_f_meas : AEStronglyMeasurable (fun t ↦ ‖F_f t‖ₑ) volume :=
    hF_f.aestronglyMeasurable.eNorm.aestronglyMeasurable
  have hprod_lt : ∫⁻ t, TauCeti.rieszPotential volume α F_g t * ‖F_f t‖ₑ ∂volume < ⊤ := by
    have hmp : AEStronglyMeasurable (fun t ↦ TauCeti.rieszPotential volume α F_g t * ‖F_f t‖ₑ)
        volume := (hRp_meas.aemeasurable.mul hF_f_meas.aemeasurable).aestronglyMeasurable
    rw [show (∫⁻ t, TauCeti.rieszPotential volume α F_g t * ‖F_f t‖ₑ ∂volume) =
        eLpNorm (fun t ↦ TauCeti.rieszPotential volume α F_g t * ‖F_f t‖ₑ) 1 volume by
      rw [eLpNorm_one_eq_lintegral_eNorm hmp]; simp only [eNorm_eq_self]]
    exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := (p₁'.toNNReal : ℝ≥0∞))
      (q := (p₁.toNNReal : ℝ≥0∞)) (r := 1) hRp_meas hF_f_meas).trans_lt (ENNReal.mul_lt_top hRp_lt
      ((eLpNorm_eNorm (p := (p₁.toNNReal : ℝ≥0∞)) F_f hF_f.aestronglyMeasurable).symm ▸
        hF_f.eLpNorm_lt_top))
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * h_f p.1 * h_g p.2 else 0
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1) / Real.Gamma α :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact ((hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
      hg.aestronglyMeasurable.comp_snd).indicator (isOpen_lt continuous_snd continuous_fst
      ).measurableSet |>.congr (Eventually.of_forall fun p ↦ by
        by_cases h : p.2 < p.1 <;> simp [K, Set.indicator, h])
  have hle_t : ∀ t ∈ Ioo c d, (∫⁻ s, ‖K (t, s)‖ₑ ∂μ) ≤
      ENNReal.ofReal (Real.Gamma α)⁻¹ * (TauCeti.rieszPotential volume α F_g t * ‖F_f t‖ₑ) := by
    intro t ht
    have hmg : AEMeasurable (fun s ↦ ‖t - s‖ₑ ^ (α - (1 : ℝ)) * ‖F_g s‖ₑ) volume :=
      ((measurable_const.sub measurable_id).eNorm.pow_const _).aemeasurable.fun_mul
        hF_g.aestronglyMeasurable.eNorm
    rw [TauCeti.rieszPotential_def, Module.finrank_self, Nat.cast_one,
      ← lintegral_mul_const'' _ hmg]
    refine le_trans (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_))
      (by rw [lintegral_const_mul'' _ ((hmg.mul_const _).mono_measure Measure.restrict_le_self)]
          exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    by_cases hst : s < t
    · have hts : 0 < t - s := sub_pos.mpr hst
      simp only [K, hst, ↓reduceIte, F_g, F_f, indicator_of_mem hs, indicator_of_mem ht]
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGα, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),
        show ENNReal.ofReal ((t - s) ^ (α - 1)) = ‖t - s‖ₑ ^ (α - (1 : ℝ)) by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hts, ENNReal.ofReal_rpow_of_pos hts],
        Real.eNorm_eq_ofReal_abs |h_f t|, abs_abs, Real.eNorm_eq_ofReal_abs |h_g s|, abs_abs,
        ← Real.eNorm_eq_ofReal_abs (h_f t), ← Real.eNorm_eq_ofReal_abs (h_g s),
        mul_assoc (ENNReal.ofReal (Real.Gamma α)⁻¹), mul_assoc (ENNReal.ofReal (Real.Gamma α)⁻¹),
        mul_assoc (‖t - s‖ₑ ^ (α - (1 : ℝ))), mul_comm ‖h_f t‖ₑ ‖h_g s‖ₑ,
        mul_assoc (‖t - s‖ₑ ^ (α - (1 : ℝ)))]
    · simp [K, hst]
  have hK_lint : ∫⁻ p, ‖K p‖ₑ ∂(μ.prod μ) < (⊤ : ENNReal) := by
    rw [lintegral_prod _ hK_meas.eNorm]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hle_t)).trans_lt ?_
    rw [lintegral_const_mul'' _ ((hRp_meas.aemeasurable.mono_measure
      Measure.restrict_le_self).fun_mul (hF_f_meas.aemeasurable.mono_measure
      Measure.restrict_le_self))]
    exact (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprod_lt)
  exact ⟨hK_meas, hK_lint⟩

/-- Fractional integration by parts (`\label{IP}`): for $0 < \alpha < 1$, $p, q > 1$ with
$1/p + 1/q \le 1 + \alpha$, $f \in I_{d^-}^\alpha(L^p(c, d))$, and
$g \in I_{c^+}^\alpha(L^q(c, d))$, $f D_{c^+}^\alpha g$ and $g D_{d^-}^\alpha f$ are integrable
on $(c, d)$ and have equal integrals. -/
theorem fractional_integration_by_parts {α c d p q : ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hcd : c < d) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q ≤ 1 + α) (hf : MemRightRLImage α c d (ENNReal.ofReal p) f)
    (hg : MemLeftRLImage α c d (ENNReal.ofReal q) g) :
    IntegrableOn (fun t ↦ f t * MeasureTheory.riemannLiouvilleDeriv α c g t) (Ioo c d) volume ∧
      IntegrableOn (fun t ↦ g t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t)
        (Ioo c d) volume ∧
      (∫ t in Ioo c d, f t * MeasureTheory.riemannLiouvilleDeriv α c g t) =
        ∫ t in Ioo c d, g t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t := by
  obtain ⟨h_f, hf_lp, hf_eq⟩ := hf; obtain ⟨h_g, hg_lp, hg_eq⟩ := hg
  let μ : Measure ℝ := volume.restrict (Ioo c d)
  have hK_int := integrableOn_mul_of_hls_bound hα0 hα1 hp hq hpq hf_lp hg_lp
  have hf_ae : ∀ᵐ t ∂μ, MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t = h_f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_hasDerivAt_and_riemannLiouvilleDerivRight_riemannLiouvilleIntegralRight
        hα0 hα1 hcd (by simpa using ENNReal.ofReal_le_ofReal hp.le) hf_lp] with t ht ⟨_, hder⟩
    have hev : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f =ᶠ[𝓝 t]
        MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d
          (MeasureTheory.riemannLiouvilleIntegralRight α d h_f) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact MeasureTheory.riemannLiouvilleIntegralRight_congr fun s hs ↦
        hf_eq ⟨hy.1.trans hs.1, hs.2⟩
    rw [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv, hev.deriv.eq_of_nhds]
    simpa [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv] using hder
  have hg_ae : ∀ᵐ t ∂μ, MeasureTheory.riemannLiouvilleDeriv α c g t = h_g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_hasDerivAt_and_riemannLiouvilleDeriv_riemannLiouvilleIntegral
        hα0 hα1 hcd (by simpa using ENNReal.ofReal_le_ofReal hq.le) hg_lp] with t ht ⟨_, hder⟩
    have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) c g =ᶠ[𝓝 t]
        MeasureTheory.riemannLiouvilleIntegral (1 - α) c
          (MeasureTheory.riemannLiouvilleIntegral α c h_g) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ hg_eq ⟨hs.1, hs.2.trans hy.2⟩
    rw [riemannLiouvilleDeriv_eq_deriv, hev.deriv.eq_of_nhds]
    simpa [riemannLiouvilleDeriv_eq_deriv] using hder
  have hrow_eq : (fun t ↦ ∫ s, (if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) *
      h_f t * h_g s else 0) ∂μ) =ᵐ[μ]
      fun t ↦ g t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ae] with t ht hft
    have hslice : (fun s ↦ if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) *
        h_f t * h_g s else 0) =ᵐ[μ] (Ioo c t).indicator (fun s ↦ h_f t *
        (((t - s) ^ (α - 1) / Real.Gamma α) * h_g s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hst : s < t <;> simp [hst, hs.1, mul_left_comm, mul_assoc]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le), integral_const_mul,
      ← riemannLiouvilleIntegral_real_eq, ← hg_eq ht, hft, mul_comm]
  have hcol_eq : (fun s ↦ ∫ t, (if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) *
      h_f t * h_g s else 0) ∂μ) =ᵐ[μ]
      fun s ↦ f s * MeasureTheory.riemannLiouvilleDeriv α c g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_ae] with s hs hgs
    have hslice : (fun t ↦ if s < t then ((t - s) ^ (α - 1) / Real.Gamma α) *
        h_f t * h_g s else 0) =ᵐ[μ] (Ioo s d).indicator (fun t ↦ h_g s *
        (((t - s) ^ (α - 1) / Real.Gamma α) * h_f t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [hst, ht.2]; ring
      · simp [hst, show t ∉ Ioo s d from fun h ↦ hst h.1]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_const_mul,
      ← riemannLiouvilleIntegralRight_real_eq, ← hf_eq hs, hgs, mul_comm]
  refine ⟨hK_int.integral_prod_right.congr hcol_eq, hK_int.integral_prod_left.congr hrow_eq, ?_⟩
  rw [← integral_congr_ae hcol_eq, ← integral_congr_ae hrow_eq, integral_integral_swap hK_int]

/-- Sufficient continuity criterion for fractional integration by parts (Remark 2.5): if
$f, g, df, dg$ are continuous on $[c, d]$ with $(I_{c^+}^{1 - \alpha} g)' = dg$ and
$(I_{d^-}^{1 - \alpha} f)' = -df$ within $[c, d]$, then $f \in I_{d^-}^\alpha(L^2(c, d))$,
$g \in I_{c^+}^\alpha(L^2(c, d))$, and fractional integration by parts holds. -/
theorem fractional_integration_by_parts_of_continuousOn {α c d : ℝ} {f g df dg : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hcd : c < d) (hf : ContinuousOn f (Icc c d))
    (hg : ContinuousOn g (Icc c d)) (hdf : ContinuousOn df (Icc c d))
    (hdg : ContinuousOn dg (Icc c d))
    (hdg_eq : ∀ t ∈ Icc c d,
      HasDerivWithinAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) c g) (dg t) (Icc c d) t)
    (hdf_eq : ∀ t ∈ Icc c d,
      HasDerivWithinAt (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f) (-df t)
        (Icc c d) t) :
    MemRightRLImage α c d 2 f ∧ MemLeftRLImage α c d 2 g ∧
      IntegrableOn (fun t ↦ f t * MeasureTheory.riemannLiouvilleDeriv α c g t) (Ioo c d) volume ∧
      IntegrableOn (fun t ↦ g t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t)
        (Ioo c d) volume ∧
      (∫ t in Ioo c d, f t * MeasureTheory.riemannLiouvilleDeriv α c g t) =
        ∫ t in Ioo c d, g t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 α d f t := by
  have : Fact (volume (Ioo c d) < (⊤ : ENNReal)) := ⟨by simp [Real.volume_Ioo]⟩
  have hmem_L2 : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc c d) →
      MemLp h 2 (volume.restrict (Ioo c d)) := fun {h} hh ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    exact MemLp.of_bound ((hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hM t (Ioo_subset_Icc_self ht))
  have hg_img : MemLeftRLImage α c d 2 g := by
    refine ⟨dg, hmem_L2 hdg, fun t ht ↦ ?_⟩
    have hI_g := MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1) hcd.le hg
    have hftc_g : ∀ y ∈ Icc c d,
        MeasureTheory.riemannLiouvilleIntegral (1 - α) c g y = ∫ s in Ioo c y, dg s := fun y hy ↦ by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        (hI_g.mono (Icc_subset_Icc_right hy.2)) (fun x hx ↦ (hdg_eq x
          ⟨hx.1.le, hx.2.le.trans hy.2⟩).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hy.2)))
        ((hdg.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1)
      rw [MeasureTheory.riemannLiouvilleIntegral_same, sub_zero,
        intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo] at hd; exact hd.symm
    have heq : (fun y ↦ ∫ s in Ioo c y, g s) =ᶠ[𝓝 t]
        fun y ↦ ∫ s in Ioo c y, MeasureTheory.riemannLiouvilleIntegral α c dg s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy'
      have hy := Ioo_subset_Icc_self hy'
      rw [← MeasureTheory.riemannLiouvilleIntegral_one c g y,
        show (1 : ℝ) = α + (1 - α) by ring,
        ← MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (sub_pos.mpr hα1) hg
          hy, MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [hftc_g s ⟨hs.1.le, hs.2.le.trans hy.2⟩, ← MeasureTheory.riemannLiouvilleIntegral_one],
        MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 one_pos hdg hy,
        add_comm α 1, ← MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos
          hα0 hdg hy, MeasureTheory.riemannLiouvilleIntegral_one]
    exact ((hasDerivAt_setIntegral_Ioo_left_of_continuousOn hg ht).congr_of_eventuallyEq
      heq.symm).unique (hasDerivAt_setIntegral_Ioo_left_of_continuousOn
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hcd.le hdg) ht)
  have hf_img : MemRightRLImage α c d 2 f := by
    refine ⟨df, hmem_L2 hdf, fun t ht ↦ ?_⟩
    have hI_f := continuousOn_riemannLiouvilleIntegralRight_of_continuousOn
      (sub_pos.mpr hα1) hcd.le hf
    have hftc_f : ∀ y ∈ Icc c d,
        MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f y = ∫ s in Ioo y d, df s :=
      fun y hy ↦ by
        have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
          (hI_f.mono (Icc_subset_Icc_left hy.1)) (fun x hx ↦ (hdf_eq x
            ⟨hy.1.trans_lt hx.1 |>.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds
            (hy.1.trans_lt hx.1) hx.2)) ((hdf.mono (Icc_subset_Icc_left hy.1)
            ).intervalIntegrable_of_Icc (μ := volume) hy.2).neg
        rw [MeasureTheory.riemannLiouvilleIntegralRight_same, zero_sub,
          intervalIntegral.integral_neg, neg_inj, intervalIntegral.integral_of_le hy.2,
          integral_Ioc_eq_integral_Ioo] at hd; exact hd.symm
    have heq : (fun y ↦ ∫ s in Ioo y d, f s) =ᶠ[𝓝 t]
        fun y ↦ ∫ s in Ioo y d, MeasureTheory.riemannLiouvilleIntegralRight α d df s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy'
      have hy := Ioo_subset_Icc_self hy'
      have hf_i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp
        (hf.intervalIntegrable_of_Icc (μ := volume) hcd.le)
      have hdf_i := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp
        (hdf.intervalIntegrable_of_Icc (μ := volume) hcd.le)
      have hr1 : MeasureTheory.riemannLiouvilleIntegralRight α d
          (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) d f) y =
          MeasureTheory.riemannLiouvilleIntegralRight α d
            (MeasureTheory.riemannLiouvilleIntegralRight 1 d df) y :=
        MeasureTheory.riemannLiouvilleIntegralRight_congr fun s hs ↦ by
          rw [hftc_f s ⟨hy.1.trans hs.1.le, hs.2.le⟩]; simp [riemannLiouvilleIntegralRight_real_eq]
      calc ∫ s in Ioo y d, f s = MeasureTheory.riemannLiouvilleIntegralRight 1 d f y := by
            simp [riemannLiouvilleIntegralRight_real_eq]
        _ = MeasureTheory.riemannLiouvilleIntegralRight α d
              (MeasureTheory.riemannLiouvilleIntegralRight 1 d df) y := by
            rw [← hr1, riemannLiouvilleIntegralRight_semigroup_of_integrableOn hα0
              (sub_pos.mpr hα1) (by linarith) hf_i hy, add_sub_cancel]
        _ = MeasureTheory.riemannLiouvilleIntegralRight 1 d
              (MeasureTheory.riemannLiouvilleIntegralRight α d df) y := by
            rw [riemannLiouvilleIntegralRight_semigroup_of_integrableOn hα0 one_pos (by linarith)
              hdf_i hy, add_comm α 1, riemannLiouvilleIntegralRight_semigroup_of_integrableOn
              one_pos hα0 (by linarith) hdf_i hy]
        _ = ∫ s in Ioo y d, MeasureTheory.riemannLiouvilleIntegralRight α d df s := by
            simp [riemannLiouvilleIntegralRight_real_eq]
    have hneg := ((hasDerivAt_setIntegral_Ioo_right_of_continuousOn hf ht).congr_of_eventuallyEq
      heq.symm).unique (hasDerivAt_setIntegral_Ioo_right_of_continuousOn
        (continuousOn_riemannLiouvilleIntegralRight_of_continuousOn hα0 hcd.le hdf) ht)
    linarith
  exact ⟨hf_img, hg_img, fractional_integration_by_parts (p := 2) (q := 2) hα0 hα1 hcd
    (by norm_num) (by norm_num) (by linarith) (by simpa using hf_img) (by simpa using hg_img)⟩

end FractionalIBP

/-! ### Power Time-Cutoff Fractional Calculus -/

section TimeCutoff

/-- Power time-cutoff function $w_1(t) = (1 - t / T)_+^\sigma$ on $\mathbb{R}$. -/
noncomputable def timeCutoffPower (T σ t : ℝ) : ℝ := max (1 - t / T) 0 ^ σ

/-- Definitional unfolding of `timeCutoffPower`. -/
lemma timeCutoffPower_def (T σ t : ℝ) : timeCutoffPower T σ t = max (1 - t / T) 0 ^ σ := rfl

/-- Evaluation of `timeCutoffPower` on $t \le T$ when $T > 0$. -/
lemma timeCutoffPower_of_le {T : ℝ} (hT : 0 < T) (σ : ℝ) {t : ℝ} (ht : t ≤ T) :
    timeCutoffPower T σ t = (1 - t / T) ^ σ := by
  rw [timeCutoffPower_def, max_eq_left (sub_nonneg.mpr ((div_le_one hT).mpr ht))]

/-- Vanishing of `timeCutoffPower` for $t \ge T$ when $T > 0$ and $\sigma > 0$. -/
lemma timeCutoffPower_of_ge {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) {t : ℝ} (ht : T ≤ t) :
    timeCutoffPower T σ t = 0 := by
  rw [timeCutoffPower_def, max_eq_right (sub_nonpos.mpr ((one_le_div hT).mpr ht)),
    Real.zero_rpow hσ.ne']

/-- Nonnegativity of `timeCutoffPower` everywhere. -/
lemma timeCutoffPower_nonneg (T σ t : ℝ) : 0 ≤ timeCutoffPower T σ t :=
  Real.rpow_nonneg (le_max_right _ _) _

/-- Upper bound `timeCutoffPower T σ t ≤ 1` for $T > 0$, $\sigma \ge 0$, and $t \ge 0$. -/
lemma timeCutoffPower_le_one {T σ t : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    timeCutoffPower T σ t ≤ 1 :=
  Real.rpow_le_one (le_max_right _ _) (max_le (by linarith [div_nonneg ht hT.le]) zero_le_one) hσ

/-- Continuity of `timeCutoffPower T σ` on $\mathbb{R}$ when $\sigma > 0$. -/
lemma continuous_timeCutoffPower (T : ℝ) {σ : ℝ} (hσ : 0 < σ) : Continuous (timeCutoffPower T σ) :=
  ((continuous_const.sub (continuous_id.div_const T)).max continuous_const).rpow_const
    fun _ ↦ Or.inr hσ.le

/-- Exact right-sided fractional integral of `timeCutoffPower T σ` for $t < T$. -/
theorem riemannLiouvilleIntegralRight_timeCutoffPower_of_lt {T β σ t : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hσ : -1 < σ) (ht : t < T) :
    MeasureTheory.riemannLiouvilleIntegralRight β T (timeCutoffPower T σ) t =
      (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 + β)) * T ^ β *
        timeCutoffPower T (σ + β) t := by
  have hcongr : MeasureTheory.riemannLiouvilleIntegralRight β T (timeCutoffPower T σ) t =
      MeasureTheory.riemannLiouvilleIntegralRight β T (fun s ↦ T ^ (-σ) * (T - s) ^ σ) t :=
    MeasureTheory.riemannLiouvilleIntegralRight_congr fun s hs ↦ by
      rw [timeCutoffPower_of_le hT σ hs.2.le, show 1 - s / T = (T - s) / T by field_simp [hT.ne'],
        Real.div_rpow (sub_pos.mpr hs.2).le hT.le, Real.rpow_neg hT.le, mul_comm]; ring
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub β 0 T _ t,
    show (fun s : ℝ ↦ T ^ (-σ) * (T - (0 + T - s)) ^ σ) = T ^ (-σ) • fun s : ℝ ↦ (s - 0) ^ σ by
      ext s; simp [smul_eq_mul], MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hβ hσ (by linarith : 0 < 0 + T - t),
    show 0 + T - t - 0 = T - t by ring, timeCutoffPower_of_le hT (σ + β) ht.le,
    show 1 - t / T = (T - t) / T by field_simp [hT.ne'], Real.div_rpow (sub_pos.mpr ht).le hT.le,
    Real.rpow_add hT, Real.rpow_neg hT.le, show β + σ + 1 = σ + 1 + β by ring,
    show β + σ = σ + β by ring]
  field_simp [(Real.rpow_pos_of_pos hT σ).ne', (Real.rpow_pos_of_pos hT β).ne']

/-- Exact right-sided fractional integral of `timeCutoffPower T σ` on $\mathbb{R}$ when
$\sigma + \beta \neq 0$. -/
theorem riemannLiouvilleIntegralRight_timeCutoffPower {T β σ : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hσ : -1 < σ) (hσβ : σ + β ≠ 0) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegralRight β T (timeCutoffPower T σ) t =
      (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 + β)) * T ^ β * timeCutoffPower T (σ + β) t := by
  rcases lt_or_ge t T with ht | ht
  · exact riemannLiouvilleIntegralRight_timeCutoffPower_of_lt hT hβ hσ ht
  · rw [MeasureTheory.riemannLiouvilleIntegralRight_of_le ht, timeCutoffPower_def,
      max_eq_right (sub_nonpos.mpr ((one_le_div hT).mpr ht)), Real.zero_rpow hσβ, mul_zero]

private lemma hasDerivAt_max_zero_rpow {κ : ℝ} (hκ : 1 < κ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ κ) (κ * max x 0 ^ (κ - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, Real.zero_rpow (by linarith : κ - 1 ≠ 0), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_right (mem_Iio.mp hy).le, Real.zero_rpow (by linarith)]
  · rw [max_self, Real.zero_rpow (by linarith : κ - 1 ≠ 0), mul_zero, hasDerivAt_iff_tendsto_slope]
    have htend : Tendsto (fun y : ℝ ↦ ‖y‖ ^ (κ - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ ‖y‖ ^ (κ - 1)) 0 :=
        continuous_norm.continuousAt.rpow_const (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : κ - 1 ≠ 0)] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [slope_def_field, sub_zero, max_self, Real.zero_rpow (by linarith), sub_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [max_eq_right hy0, Real.zero_rpow (by linarith), zero_div, norm_zero]
      exact Real.rpow_nonneg (norm_nonneg y) _
    · rw [max_eq_left hy0.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hy0 _), abs_of_pos hy0, ← Real.rpow_sub_one hy0.ne']
  · rw [max_eq_left hx.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy; rw [max_eq_left (mem_Ioi.mp hy).le]

private lemma hasDerivAt_timeCutoffPower (T : ℝ) {κ : ℝ} (hκ : 1 < κ) (t : ℝ) :
    HasDerivAt (timeCutoffPower T κ) (-(κ / T) * timeCutoffPower T (κ - 1) t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) t := by
    simpa [one_div] using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const T)
  refine ((hasDerivAt_max_zero_rpow hκ (1 - t / T)).comp t hinner).congr_deriv ?_
  rw [timeCutoffPower_def]; ring

/-- First-order right-sided fractional derivative of `timeCutoffPower` (Lemma 2.7, first part). -/
theorem riemannLiouvilleDerivRight_timeCutoffPower {T α σ : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hσ : α < σ) :
    Differentiable ℝ (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ)) ∧
      ∀ t : ℝ, MeasureTheory.riemannLiouvilleDerivRightOrder 1 α T (timeCutoffPower T σ) t =
        (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 - α)) * T ^ (-α) *
          timeCutoffPower T (σ - α) t := by
  have heq : MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ) =
      fun t ↦ (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 + (1 - α))) * T ^ (1 - α) *
        timeCutoffPower T (σ + (1 - α)) t := funext
    (riemannLiouvilleIntegralRight_timeCutoffPower hT (by linarith) (by linarith) (by linarith))
  have hder : ∀ t : ℝ, HasDerivAt (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T
      (timeCutoffPower T σ)) (-((Real.Gamma (σ + 1) / Real.Gamma (σ + 1 - α)) * T ^ (-α) *
        timeCutoffPower T (σ - α) t)) t := fun t ↦ by
    rw [heq]; refine ((hasDerivAt_timeCutoffPower T (by linarith : 1 < σ + (1 - α)) t).const_mul
      _).congr_deriv ?_
    have hσα1 : σ + 1 - α ≠ 0 := by linarith
    rw [show σ + 1 + (1 - α) = (σ + 1 - α) + 1 by ring, Real.Gamma_add_one hσα1,
      show σ + (1 - α) - 1 = σ - α by ring, Real.rpow_sub hT, Real.rpow_one, Real.rpow_neg hT.le,
      show σ + (1 - α) = σ + 1 - α by ring]
    field_simp [hT.ne', (Real.rpow_pos_of_pos hT α).ne', hσα1,
      (Real.Gamma_pos_of_pos (by linarith) : 0 < Real.Gamma (σ + 1 - α)).ne']
  exact ⟨fun t ↦ (hder t).differentiableAt, fun t ↦ by
    rw [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv, (hder t).deriv, neg_neg]⟩

/-- Specialization of `riemannLiouvilleDerivRight_timeCutoffPower` on $t \in [0, T]$. -/
theorem riemannLiouvilleDerivRight_timeCutoffPower_of_mem_Icc {T α σ t : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hσ : α < σ) (ht : t ∈ Icc 0 T) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 1 α T (timeCutoffPower T σ) t =
      (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 - α)) * T ^ (-α) * (1 - t / T) ^ (σ - α) := by
  rw [(riemannLiouvilleDerivRight_timeCutoffPower hT hα0 hα1 hσ).2 t,
    timeCutoffPower_of_le hT (σ - α) ht.2]

/-- Second-order right-sided fractional derivative of `timeCutoffPower` (Lemma 2.7, second part).
-/
theorem riemannLiouvilleDerivRightTwo_timeCutoffPower {T α σ : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hσ : 1 + α < σ) :
    ContDiff ℝ 2
        (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ)) ∧
      ∀ t : ℝ, MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + α) T (timeCutoffPower T σ) t =
        (Real.Gamma (σ + 1) / Real.Gamma (σ - α)) * T ^ (-(1 + α)) *
          timeCutoffPower T (σ - α - 1) t := by
  have h1 := (riemannLiouvilleDerivRight_timeCutoffPower hT hα0 hα1 (by linarith)).1
  have hd1 : deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ)) =
      fun t ↦ -((Real.Gamma (σ + 1) / Real.Gamma (σ + 1 - α)) * T ^ (-α)) *
        timeCutoffPower T (σ - α) t := funext fun t ↦ by
    have hv := (riemannLiouvilleDerivRight_timeCutoffPower hT hα0 hα1 (by linarith)).2 t
    rw [riemannLiouvilleDerivRightOrder_one_eq_neg_deriv] at hv; linarith
  have h2 : ∀ t : ℝ, HasDerivAt
      (deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ)))
      ((Real.Gamma (σ + 1) / Real.Gamma (σ - α)) * T ^ (-(1 + α)) *
        timeCutoffPower T (σ - α - 1) t) t := fun t ↦ by
    rw [hd1]; refine ((hasDerivAt_timeCutoffPower T (by linarith : 1 < σ - α) t).const_mul
      _).congr_deriv ?_
    have hσα : σ - α ≠ 0 := by linarith
    rw [show σ + 1 - α = (σ - α) + 1 by ring, Real.Gamma_add_one hσα,
      show -(1 + α) = -α - 1 by ring, Real.rpow_sub hT, Real.rpow_one]
    field_simp [hT.ne', hσα, (Real.Gamma_pos_of_pos (by linarith) : 0 < Real.Gamma (σ - α)).ne']
  have hd2 : deriv (deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T
      (timeCutoffPower T σ))) = fun t ↦ (Real.Gamma (σ + 1) / Real.Gamma (σ - α)) *
        T ^ (-(1 + α)) * timeCutoffPower T (σ - α - 1) t := funext fun t ↦ (h2 t).deriv
  have hcd2 : ContDiff ℝ 2
      (MeasureTheory.riemannLiouvilleIntegralRight (1 - α) T (timeCutoffPower T σ)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
    exact ⟨h1, by simp, contDiff_one_iff_deriv.mpr ⟨fun t ↦ (h2 t).differentiableAt,
      hd2 ▸ continuous_const.mul (continuous_timeCutoffPower T (by linarith))⟩⟩
  exact ⟨hcd2, fun t ↦ by rw [riemannLiouvilleDerivRightOrder_two_eq_iteratedDeriv,
    iteratedDeriv_succ, iteratedDeriv_one, (h2 t).deriv]⟩

/-- Specialization of `riemannLiouvilleDerivRightTwo_timeCutoffPower` on $t \in [0, T]$. -/
theorem riemannLiouvilleDerivRightTwo_timeCutoffPower_of_mem_Icc {T α σ t : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hσ : 1 + α < σ) (ht : t ∈ Icc 0 T) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + α) T (timeCutoffPower T σ) t =
      (Real.Gamma (σ + 1) / Real.Gamma (σ - α)) * T ^ (-(1 + α)) *
        (1 - t / T) ^ (σ - α - 1) := by
  rw [(riemannLiouvilleDerivRightTwo_timeCutoffPower hT hα0 hα1 hσ).2 t,
    timeCutoffPower_of_le hT (σ - α - 1) ht.2]

/-- Membership of `timeCutoffPower T σ` in $I_{T^-}^\alpha(L^2(0, T))$ for $\sigma > \alpha$. -/
theorem memRightRLImage_timeCutoffPower {T α σ : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hσ : α < σ) :
    MemRightRLImage α 0 T 2 (timeCutoffPower T σ) := by
  let c : ℝ := (Real.Gamma (σ + 1) / Real.Gamma (σ + 1 - α)) * T ^ (-α)
  let h : ℝ → ℝ := fun t ↦ c * timeCutoffPower T (σ - α) t
  have : Fact (volume (Ioo (0 : ℝ) T) < (⊤ : ENNReal)) := ⟨by simp [Real.volume_Ioo]⟩
  refine ⟨h, MemLp.of_bound (continuous_const.mul
      (continuous_timeCutoffPower T (by linarith))).aestronglyMeasurable |c| ?_, fun t _ ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeCutoffPower_nonneg T (σ - α) t)]
    exact mul_le_of_le_one_right (abs_nonneg c) (timeCutoffPower_le_one hT (by linarith) ht.1.le)
  rw [show h = c • timeCutoffPower T (σ - α) from funext fun s ↦ rfl,
    MeasureTheory.riemannLiouvilleIntegralRight_smul, smul_eq_mul,
    riemannLiouvilleIntegralRight_timeCutoffPower hT hα0 (by linarith : -1 < σ - α)
      (by linarith : σ - α + α ≠ 0) t,
    show σ - α + 1 + α = σ + 1 by ring, show σ - α + 1 = σ + 1 - α by ring,
    show σ - α + α = σ by ring]
  dsimp only [c]
  field_simp [(Real.Gamma_pos_of_pos (by linarith) : 0 < Real.Gamma (σ + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith) : 0 < Real.Gamma (σ + 1 - α)).ne']
  rw [mul_assoc,
    show T ^ (-α) * T ^ α = 1 by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero],
    mul_one]

end TimeCutoff

end Papers.arxiv_2110_00729
