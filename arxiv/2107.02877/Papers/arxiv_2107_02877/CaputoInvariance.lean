module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caterina Balzotti, Mirko D'Ovidio, Anna
   Chiara Lai, Paola Loreti, "Effects of fractional derivatives in epidemic models",
   arXiv:2107.02877, https://arxiv.org/abs/2107.02877. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02877.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Caputo SIS Model: Box Invariance, Existence Time Targets, and Numerical Discretization

Invariance of the global and local solution rectangles for the Volterra integral operators of the
mixed-order Caputo SIS system, existence of admissible time horizons (including the explicit target
for $\beta > \gamma$), and positivity and partition-of-unity properties of the L1-type numerical
discretization weights from Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti,
*Effects of fractional derivatives in epidemic models* (`arXiv:2107.02877`, 2021), formalized in
standard Lean axioms.

## Main declarations

1. **Global invariance ($\beta \le \gamma$)**:
   - `lemma1_invariance`, `lemma1_invariance_ac`: invariance of `invBox x₀ y₀ ε` under the
     Volterra maps `(caputoStepX, caputoStepY)` for continuous (and absolutely continuous) pairs on
     $[0, T]$ when `caputoBoundG T α₁ α₂ * (1 + ε) * γ ≤ ε`.
   - `exists_globalInvTime`: existence of $T > 0$ meeting the global invariance bound via
     `tendsto_caputoBoundG_zero`.
2. **Local invariance ($\beta > \gamma$) and explicit time target**:
   - `localEpsilon`, `localEpsilon_def`, `localEpsilon_pos`, `localEpsilon_le_half`,
     `localEpsilon_lt_one`, `localEpsilon_mem_Ioo`, `localEpsilon_mul_le`, `localEpsilon_mul_lt`,
     `localEpsilon_eq_half_of_le`, `localEpsilon_eq_of_lt`: box radius
     $\varepsilon(x_0, y_0) = \min(1/2, x_0 / (2 y_0))$.
   - `lemma2_invariance_of_bounds`, `lemma2_invariance`, `lemma2_invariance_ac`: invariance of
     `localBox x₀ y₀ ε` under `(caputoStepX, caputoStepY)`.
   - `localTimeTestTarget`, `localTimeTestTarget_def`, `localTimeTestTarget_pos`,
     `localTimeTestTarget_mul_eq`, `tendsto_caputoBoundG_atTop`, `exists_caputoBoundG_eq`,
     `exists_localTime_eq_Test`, `lemma2_invariance_at_testTime`: target bound and intermediate
     value theorem existence of $T > 0$ solving $G(T; \alpha_1, \alpha_2) = \text{target}$.
3. **Numerical discretization**:
   - `gigaG`, `gigaG_def`, `gigaG_zero`, `gigaG_one`, `gigaG_pos`, `gigaG_strictAnti`: discrete
     kernel difference $g(r) = r^{1-\alpha} - (r-1)^{1-\alpha}$ and strict monotonicity on
     $r \ge 1$.
   - `gigaCoeff`, `gigaCoeff_def`, `gigaCoeff_zero`, `gigaCoeff_succ`, `gigaCoeff_pos`,
     `gigaCoeff_nonneg`, `sum_gigaCoeff_eq_one`: positive weights $C_{n,j}$ summing to $1$.
   - `caputoSISNumStepS`, `caputoSISNumStepS_def`, `caputoSISNumStepI`, `caputoSISNumStepI_def`,
     `caputoSISNumStepS_add_caputoSISNumStepI`, `caputoSISNumStep_total_const`: discrete update
     steps and conservation of total population when $\alpha_1 = \alpha_2$.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s21}`, Lemma `\label{l1}`: `lemma1_invariance`, `lemma1_invariance_ac`,
    `exists_globalInvTime`.
  - Section `\label{s21}`, Lemma `\label{l2}` and `\eqref{T0}`: `localEpsilon`,
    `lemma2_invariance`.
  - Section `\label{s21}`, `\eqref{Test}`: `localTimeTestTarget`, `exists_localTime_eq_Test`,
    `lemma2_invariance_at_testTime`.
  - Section `\label{sec:CCnum}`: `gigaG`, `gigaCoeff`, `caputoSISNumStepS`,
    `caputoSISNumStepI`, `gigaCoeff_pos`, `sum_gigaCoeff_eq_one`.

## Formalization notes

* In `\label{l2}`, the box formula prints `[x_0 - \varepsilon y_0, x_0 + \varepsilon]` instead of
  `[x_0 - \varepsilon y_0, x_0 + \varepsilon y_0]` (whereas the proof derives
  `x_0 + \varepsilon y_0`); `lemma2_invariance` uses `localBox`.
* In `\eqref{Test}`, the denominators on the left-hand side print `\Gamma(\alpha_i)` instead of
  `\Gamma(\alpha_i + 1)`; `exists_localTime_eq_Test` uses `caputoBoundG`.
* In Section `\label{sec:CCnum}`, the discrete equation for `I^{n+1}` prints `S^j` instead of
  `I^j` in the memory sum; `caputoSISNumStepI` uses `I j`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Global Invariance for β ≤ γ -/

private lemma continuousOn_sisField_comp {β γ T : ℝ} {x y : ℝ → ℝ}
    (hcx : ContinuousOn x (Icc 0 T)) (hcy : ContinuousOn y (Icc 0 T))
    (hpos : ∀ s ∈ Icc 0 T, 0 < x s ∧ 0 < y s) :
    ContinuousOn (fun s ↦ sisField β γ (x s) (y s)) (Icc 0 T) :=
  (continuousOn_sisField_pos β γ).comp (hcx.prodMk hcy) fun s hs ↦
    ⟨(hpos s hs).1, (hpos s hs).2⟩

private lemma riemannLiouvilleIntegral_sisField_le_bound {α α₁ α₂ β γ T M t : ℝ}
    {x y : ℝ → ℝ} (hα : 0 < α) (hα_bound : T ^ α / Real.Gamma (α + 1) ≤ caputoBoundG T α₁ α₂)
    (hM : 0 ≤ M) (ht : t ∈ Icc 0 T)
    (hcont : ContinuousOn (fun s ↦ sisField β γ (x s) (y s)) (Icc 0 T))
    (hle : ∀ s ∈ Icc 0 T, sisField β γ (x s) (y s) ≤ M) :
    riemannLiouvilleIntegral α 0 (fun s ↦ sisField β γ (x s) (y s)) t ≤
      caputoBoundG T α₁ α₂ * M := by
  have hint_f : RiemannLiouvilleIntegrable α 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hcont.mono (Icc_subset_Icc_right ht.2))
  have hint_M : RiemannLiouvilleIntegrable α 0 (fun _ ↦ M) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const
  have hmono : riemannLiouvilleIntegral α 0 (fun s ↦ sisField β γ (x s) (y s)) t ≤
      riemannLiouvilleIntegral α 0 (fun _ ↦ M) t :=
    riemannLiouvilleIntegral_mono_on hα hint_f hint_M fun s hs ↦
      hle s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [riemannLiouvilleIntegral_const hα ht.1 M, sub_zero, smul_eq_mul] at hmono
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : t ^ α / Real.Gamma (α + 1) ≤ T ^ α / Real.Gamma (α + 1) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα.le) hG.le
  exact hmono.trans (mul_le_mul_of_nonneg_right (hpow.trans hα_bound) hM)

private lemma neg_bound_le_riemannLiouvilleIntegral_sisField {α α₁ α₂ β γ T M t : ℝ}
    {x y : ℝ → ℝ} (hα : 0 < α) (hα_bound : T ^ α / Real.Gamma (α + 1) ≤ caputoBoundG T α₁ α₂)
    (hM : 0 ≤ M) (ht : t ∈ Icc 0 T)
    (hcont : ContinuousOn (fun s ↦ sisField β γ (x s) (y s)) (Icc 0 T))
    (hle : ∀ s ∈ Icc 0 T, -M ≤ sisField β γ (x s) (y s)) :
    -(caputoBoundG T α₁ α₂ * M) ≤
      riemannLiouvilleIntegral α 0 (fun s ↦ sisField β γ (x s) (y s)) t := by
  have hint_f : RiemannLiouvilleIntegrable α 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα (hcont.mono (Icc_subset_Icc_right ht.2))
  have hint_M : RiemannLiouvilleIntegrable α 0 (fun _ ↦ -M) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const
  have hmono : riemannLiouvilleIntegral α 0 (fun _ ↦ -M) t ≤
      riemannLiouvilleIntegral α 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
    riemannLiouvilleIntegral_mono_on hα hint_M hint_f fun s hs ↦
      hle s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rw [riemannLiouvilleIntegral_const hα ht.1 (-M), sub_zero, smul_eq_mul, mul_neg] at hmono
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : t ^ α / Real.Gamma (α + 1) ≤ T ^ α / Real.Gamma (α + 1) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα.le) hG.le
  have hbound : t ^ α / Real.Gamma (α + 1) * M ≤ caputoBoundG T α₁ α₂ * M :=
    mul_le_mul_of_nonneg_right (hpow.trans hα_bound) hM
  linarith

/-- Global box invariance when $0 < \beta \le \gamma$: if $(x, y)$ is continuous on $[0, T]$
and takes values in `invBox x₀ y₀ ε`, and $G(T; \alpha_1, \alpha_2)(1 + \varepsilon)\gamma \le
\varepsilon$, then `(caputoStepX, caputoStepY)` maps `(x, y)` back into `invBox x₀ y₀ ε` on
$[0, T]$. -/
theorem lemma1_invariance {α₁ α₂ β γ ε x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hβ : 0 < β) (hβγ : β ≤ γ)
    (hε : ε ∈ Ioo 0 1)
    (hTbound : caputoBoundG T α₁ α₂ * (1 + ε) * γ ≤ ε)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) {x y : ℝ → ℝ}
    (hcx : ContinuousOn x (Icc 0 T)) (hcy : ContinuousOn y (Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ invBox x₀ y₀ ε) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈ invBox x₀ y₀ ε := by
  have hpos : ∀ s ∈ Icc 0 T, 0 < x s ∧ 0 < y s := fun s hs ↦
    ⟨invBox_pos_fst hx₀ (hbox s hs), invBox_pos_snd hy₀ hε.2 (hbox s hs)⟩
  have hcont : ContinuousOn (fun s ↦ sisField β γ (x s) (y s)) (Icc 0 T) :=
    continuousOn_sisField_comp hcx hcy hpos
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have hε0 : 0 < ε := hε.1
  have hM : 0 ≤ (1 + ε) * γ * y₀ := by positivity
  have hfield_le : ∀ s ∈ Icc 0 T, sisField β γ (x s) (y s) ≤ (1 + ε) * γ * y₀ := by
    intro s hs
    have hy_le : y s ≤ (1 + ε) * y₀ := (mem_invBox_iff.mp (hbox s hs)).2.2.2
    have hfs := sisField_le_mul (γ := γ) hβ.le (hpos s hs).1.le (hpos s hs).2.le
    have hmul : γ * y s ≤ γ * ((1 + ε) * y₀) := mul_le_mul_of_nonneg_left hy_le hγ.le
    linarith
  have hGmul : caputoBoundG T α₁ α₂ * ((1 + ε) * γ * y₀) ≤ ε * y₀ := by
    calc caputoBoundG T α₁ α₂ * ((1 + ε) * γ * y₀)
        = (caputoBoundG T α₁ α₂ * (1 + ε) * γ) * y₀ := by ring
      _ ≤ ε * y₀ := mul_le_mul_of_nonneg_right hTbound hy₀.le
  intro t ht
  have hnn1 : 0 ≤ riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
    riemannLiouvilleIntegral_nonneg hα₁.1 fun s hs ↦
      (sisField_pos hβ hβγ (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1
        (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2).le
  have hnn2 : 0 ≤ riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
    riemannLiouvilleIntegral_nonneg hα₂.1 fun s hs ↦
      (sisField_pos hβ hβγ (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1
        (hpos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2).le
  have hup1 : riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (x s) (y s)) t ≤ ε * y₀ :=
    (riemannLiouvilleIntegral_sisField_le_bound hα₁.1
      (div_gamma_le_caputoBoundG_left T α₁ α₂) hM ht hcont hfield_le).trans hGmul
  have hup2 : riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (x s) (y s)) t ≤ ε * y₀ :=
    (riemannLiouvilleIntegral_sisField_le_bound hα₂.1
      (div_gamma_le_caputoBoundG_right T α₁ α₂) hM ht hcont hfield_le).trans hGmul
  rw [mem_invBox_iff, caputoStepX_def, caputoStepY_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith [mul_pos hε.1 hy₀]⟩

/-- Corollary of `lemma1_invariance` for pairs $(x, y)$ that are absolutely continuous on
$[0, T]$. -/
theorem lemma1_invariance_ac {α₁ α₂ β γ ε x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hβ : 0 < β) (hβγ : β ≤ γ)
    (hε : ε ∈ Ioo 0 1)
    (hTbound : caputoBoundG T α₁ α₂ * (1 + ε) * γ ≤ ε)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) {x y : ℝ → ℝ}
    (hax : AbsolutelyContinuousOnInterval x 0 T)
    (hay : AbsolutelyContinuousOnInterval y 0 T)
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ invBox x₀ y₀ ε) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈ invBox x₀ y₀ ε :=
  lemma1_invariance hα₁ hα₂ hβ hβγ hε hTbound hx₀ hy₀
    (hax.continuousOn.mono Icc_subset_uIcc) (hay.continuousOn.mono Icc_subset_uIcc) hbox

/-- Existence of a positive time horizon $T > 0$ satisfying the global invariance bound
$G(T; \alpha_1, \alpha_2)(1 + \varepsilon)\gamma \le \varepsilon$. -/
theorem exists_globalInvTime {α₁ α₂ γ ε : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    ∃ T > 0, caputoBoundG T α₁ α₂ * (1 + ε) * γ ≤ ε := by
  have hden : 0 < (1 + ε) * γ := mul_pos (by linarith [hε.1]) hγ
  have hδ : 0 < ε / ((1 + ε) * γ) := div_pos hε.1 hden
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), caputoBoundG t α₁ α₂ < ε / ((1 + ε) * γ) :=
    (tendsto_caputoBoundG_zero hα₁.1 hα₂.1).eventually (Iio_mem_nhds hδ)
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨T, hT_pos, hT_lt⟩ := (hpos_ev.and hev).exists
  refine ⟨T, hT_pos, ?_⟩
  calc caputoBoundG T α₁ α₂ * (1 + ε) * γ
      = caputoBoundG T α₁ α₂ * ((1 + ε) * γ) := by ring
    _ ≤ (ε / ((1 + ε) * γ)) * ((1 + ε) * γ) := mul_le_mul_of_nonneg_right hT_lt.le hden.le
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-! ### 2. Local Invariance for β > γ -/

/-- Radius parameter $\varepsilon(x_0, y_0) = \min\bigl(\tfrac{1}{2}, \tfrac{1}{2}
\tfrac{x_0}{y_0}\bigr)$ ensuring positivity of the first coordinate in `localBox`. -/
noncomputable def localEpsilon (x₀ y₀ : ℝ) : ℝ :=
  min (1 / 2) ((1 / 2) * (x₀ / y₀))

/-- Definitional unfolding of `localEpsilon`. -/
lemma localEpsilon_def (x₀ y₀ : ℝ) :
    localEpsilon x₀ y₀ = min (1 / 2) ((1 / 2) * (x₀ / y₀)) := rfl

/-- Positivity of `localEpsilon x₀ y₀` for $x_0, y_0 > 0$. -/
theorem localEpsilon_pos {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    0 < localEpsilon x₀ y₀ :=
  lt_min (by norm_num) (mul_pos (by norm_num) (div_pos hx₀ hy₀))

/-- Upper bound `localEpsilon x₀ y₀ ≤ 1 / 2`. -/
theorem localEpsilon_le_half (x₀ y₀ : ℝ) : localEpsilon x₀ y₀ ≤ 1 / 2 :=
  min_le_left _ _

/-- Strict upper bound `localEpsilon x₀ y₀ < 1`. -/
theorem localEpsilon_lt_one (x₀ y₀ : ℝ) : localEpsilon x₀ y₀ < 1 :=
  lt_of_le_of_lt (localEpsilon_le_half x₀ y₀) (by norm_num)

/-- Membership `localEpsilon x₀ y₀ ∈ Ioo 0 1` for $x_0, y_0 > 0$. -/
theorem localEpsilon_mem_Ioo {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    localEpsilon x₀ y₀ ∈ Ioo 0 1 :=
  ⟨localEpsilon_pos hx₀ hy₀, localEpsilon_lt_one x₀ y₀⟩

/-- Half-initial-state bound $\varepsilon(x_0, y_0) y_0 \le x_0 / 2$ for $y_0 > 0$. -/
theorem localEpsilon_mul_le {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    localEpsilon x₀ y₀ * y₀ ≤ x₀ / 2 := by
  have hle : localEpsilon x₀ y₀ ≤ (1 / 2) * (x₀ / y₀) := min_le_right _ _
  calc localEpsilon x₀ y₀ * y₀
      ≤ ((1 / 2) * (x₀ / y₀)) * y₀ := mul_le_mul_of_nonneg_right hle hy₀.le
    _ = x₀ / 2 := by field_simp [hy₀.ne']

/-- Strict initial-state bound $\varepsilon(x_0, y_0) y_0 < x_0$ for $x_0, y_0 > 0$. -/
theorem localEpsilon_mul_lt {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    localEpsilon x₀ y₀ * y₀ < x₀ :=
  (localEpsilon_mul_le hy₀).trans_lt (half_lt_self hx₀)

/-- When $0 < y_0 \le x_0$, `localEpsilon x₀ y₀ = 1 / 2`. -/
theorem localEpsilon_eq_half_of_le {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (h : y₀ ≤ x₀) :
    localEpsilon x₀ y₀ = 1 / 2 := by
  rw [localEpsilon_def, min_eq_left]
  have h1 : 1 ≤ x₀ / y₀ := (one_le_div hy₀).mpr h
  linarith

/-- When $0 < y_0$ and $x_0 < y_0$, `localEpsilon x₀ y₀ = (1 / 2) * (x₀ / y₀)`. -/
theorem localEpsilon_eq_of_lt {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) (h : x₀ < y₀) :
    localEpsilon x₀ y₀ = (1 / 2) * (x₀ / y₀) := by
  rw [localEpsilon_def, min_eq_right]
  have h1 : x₀ / y₀ ≤ 1 := (div_le_one hy₀).mpr h.le
  linarith

/-- General local box invariance on `localBox x₀ y₀ ε` for any $\varepsilon \in (0, 1)$ with
$\varepsilon y_0 < x_0$ whenever $G(T; \alpha_1, \alpha_2)(\beta + \gamma)(1 + \varepsilon) \le
\varepsilon$. -/
theorem lemma2_invariance_of_bounds {α₁ α₂ β γ ε x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hy₀ : 0 < y₀) (hε : ε ∈ Ioo 0 1) (hε_mul : ε * y₀ < x₀)
    (hTbound : caputoBoundG T α₁ α₂ * (β + γ) * (1 + ε) ≤ ε) {x y : ℝ → ℝ}
    (hcx : ContinuousOn x (Icc 0 T)) (hcy : ContinuousOn y (Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ localBox x₀ y₀ ε) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈ localBox x₀ y₀ ε := by
  have hpos : ∀ s ∈ Icc 0 T, 0 < x s ∧ 0 < y s := fun s hs ↦
    ⟨localBox_pos_fst hε_mul (hbox s hs), localBox_pos_snd hy₀ hε.2 (hbox s hs)⟩
  have hcont : ContinuousOn (fun s ↦ sisField β γ (x s) (y s)) (Icc 0 T) :=
    continuousOn_sisField_comp hcx hcy hpos
  have hβ : 0 < β := hγ.trans hγβ
  have hε0 : 0 < ε := hε.1
  have hM : 0 ≤ (β + γ) * (1 + ε) * y₀ := by positivity
  have habs_le : ∀ s ∈ Icc 0 T, |sisField β γ (x s) (y s)| ≤ (β + γ) * (1 + ε) * y₀ := by
    intro s hs
    have hy_le : y s ≤ (1 + ε) * y₀ := (mem_localBox_iff.mp (hbox s hs)).2.2.2
    have hfs := abs_sisField_le hβ.le hγ.le (hpos s hs).1.le (hpos s hs).2.le
    have hmul : (β + γ) * y s ≤ (β + γ) * ((1 + ε) * y₀) :=
      mul_le_mul_of_nonneg_left hy_le (by linarith)
    linarith
  have hfield_le : ∀ s ∈ Icc 0 T, sisField β γ (x s) (y s) ≤ (β + γ) * (1 + ε) * y₀ :=
    fun s hs ↦ (abs_le.mp (habs_le s hs)).2
  have hfield_ge : ∀ s ∈ Icc 0 T, -((β + γ) * (1 + ε) * y₀) ≤ sisField β γ (x s) (y s) :=
    fun s hs ↦ (abs_le.mp (habs_le s hs)).1
  have hGmul : caputoBoundG T α₁ α₂ * ((β + γ) * (1 + ε) * y₀) ≤ ε * y₀ := by
    calc caputoBoundG T α₁ α₂ * ((β + γ) * (1 + ε) * y₀)
        = (caputoBoundG T α₁ α₂ * (β + γ) * (1 + ε)) * y₀ := by ring
      _ ≤ ε * y₀ := mul_le_mul_of_nonneg_right hTbound hy₀.le
  intro t ht
  have hup1 := (riemannLiouvilleIntegral_sisField_le_bound hα₁.1
    (div_gamma_le_caputoBoundG_left T α₁ α₂) hM ht hcont hfield_le).trans hGmul
  have hlo1 := (neg_le_neg hGmul).trans (neg_bound_le_riemannLiouvilleIntegral_sisField hα₁.1
    (div_gamma_le_caputoBoundG_left T α₁ α₂) hM ht hcont hfield_ge)
  have hup2 := (riemannLiouvilleIntegral_sisField_le_bound hα₂.1
    (div_gamma_le_caputoBoundG_right T α₁ α₂) hM ht hcont hfield_le).trans hGmul
  have hlo2 := (neg_le_neg hGmul).trans (neg_bound_le_riemannLiouvilleIntegral_sisField hα₂.1
    (div_gamma_le_caputoBoundG_right T α₁ α₂) hM ht hcont hfield_ge)
  rw [mem_localBox_iff, caputoStepX_def, caputoStepY_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Local box invariance when $0 < \gamma < \beta$ with $\varepsilon = \mathrm{localEpsilon}\,
x_0\, y_0$: for continuous pairs $(x, y)$ in `localBox x₀ y₀ ε` on $[0, T]$, if
$G(T; \alpha_1, \alpha_2)(\beta + \gamma)(1 + \varepsilon) \le \varepsilon$, then
`(caputoStepX, caputoStepY)` maps `(x, y)` back into `localBox x₀ y₀ ε` on $[0, T]$. -/
theorem lemma2_invariance {α₁ α₂ β γ x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hTbound : caputoBoundG T α₁ α₂ * (β + γ) * (1 + localEpsilon x₀ y₀) ≤ localEpsilon x₀ y₀)
    {x y : ℝ → ℝ} (hcx : ContinuousOn x (Icc 0 T)) (hcy : ContinuousOn y (Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ localBox x₀ y₀ (localEpsilon x₀ y₀)) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈
        localBox x₀ y₀ (localEpsilon x₀ y₀) :=
  lemma2_invariance_of_bounds hα₁ hα₂ hγ hγβ hy₀ (localEpsilon_mem_Ioo hx₀ hy₀)
    (localEpsilon_mul_lt hx₀ hy₀) hTbound hcx hcy hbox

/-- Corollary of `lemma2_invariance` for pairs $(x, y)$ that are absolutely continuous on
$[0, T]$. -/
theorem lemma2_invariance_ac {α₁ α₂ β γ x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hTbound : caputoBoundG T α₁ α₂ * (β + γ) * (1 + localEpsilon x₀ y₀) ≤ localEpsilon x₀ y₀)
    {x y : ℝ → ℝ} (hax : AbsolutelyContinuousOnInterval x 0 T)
    (hay : AbsolutelyContinuousOnInterval y 0 T)
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ localBox x₀ y₀ (localEpsilon x₀ y₀)) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈
        localBox x₀ y₀ (localEpsilon x₀ y₀) :=
  lemma2_invariance hα₁ hα₂ hγ hγβ hx₀ hy₀ hTbound
    (hax.continuousOn.mono Icc_subset_uIcc) (hay.continuousOn.mono Icc_subset_uIcc) hbox

/-! ### 3. Explicit Local Time Target for β > γ -/

/-- Explicit right-hand side target for $G(T; \alpha_1, \alpha_2)$ when $\beta > \gamma$: equals
$\frac{1}{3(\beta + \gamma)}$ if $I_0 \le S_0$ and $\frac{S_0}{S_0 + 2 I_0}\frac{1}{\beta + \gamma}$
otherwise. -/
noncomputable def localTimeTestTarget (β γ S₀ I₀ : ℝ) : ℝ :=
  if I₀ ≤ S₀ then 1 / (3 * (β + γ)) else (S₀ / (S₀ + 2 * I₀)) * (1 / (β + γ))

/-- Definitional unfolding of `localTimeTestTarget`. -/
lemma localTimeTestTarget_def (β γ S₀ I₀ : ℝ) :
    localTimeTestTarget β γ S₀ I₀ =
      if I₀ ≤ S₀ then 1 / (3 * (β + γ)) else (S₀ / (S₀ + 2 * I₀)) * (1 / (β + γ)) := rfl

/-- Positivity of `localTimeTestTarget β γ S₀ I₀` for $\beta + \gamma > 0$ and $S_0, I_0 > 0$. -/
theorem localTimeTestTarget_pos {β γ S₀ I₀ : ℝ}
    (hβγ : 0 < β + γ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    0 < localTimeTestTarget β γ S₀ I₀ := by
  rw [localTimeTestTarget_def]
  split_ifs
  · positivity
  · positivity

/-- Algebraic identity showing `localTimeTestTarget β γ x₀ y₀` solves the local invariance
equality $G(T; \alpha_1, \alpha_2)(\beta + \gamma)(1 + \varepsilon(x_0, y_0)) =
\varepsilon(x_0, y_0)$. -/
theorem localTimeTestTarget_mul_eq {β γ x₀ y₀ : ℝ}
    (hβγ : 0 < β + γ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    localTimeTestTarget β γ x₀ y₀ * (β + γ) * (1 + localEpsilon x₀ y₀) =
      localEpsilon x₀ y₀ := by
  rw [localTimeTestTarget_def]
  split_ifs with h
  · rw [localEpsilon_eq_half_of_le hy₀ h]
    field_simp [hβγ.ne']
    norm_num
  · rw [localEpsilon_eq_of_lt hy₀ (lt_of_not_ge h)]
    have hden : x₀ + 2 * y₀ ≠ 0 := by linarith
    field_simp [hβγ.ne', hden, hy₀.ne']
    ring

/-- Divergence $\lim_{t \to +\infty} G(t; \alpha_1, \alpha_2) = +\infty$ for $\alpha_1 > 0$. -/
theorem tendsto_caputoBoundG_atTop {α₁ : ℝ} (α₂ : ℝ) (hα₁ : 0 < α₁) :
    Tendsto (fun t ↦ caputoBoundG t α₁ α₂) atTop atTop := by
  have hG : 0 < Real.Gamma (α₁ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : Tendsto (fun t : ℝ ↦ t ^ α₁ / Real.Gamma (α₁ + 1)) atTop atTop :=
    (tendsto_rpow_atTop hα₁).atTop_div_const hG
  exact tendsto_atTop_mono (fun t ↦ div_gamma_le_caputoBoundG_left t α₁ α₂) h1

/-- Surjectivity of $t \mapsto G(t; \alpha_1, \alpha_2)$ onto $(0, \infty)$ for
$\alpha_1, \alpha_2 > 0$. -/
theorem exists_caputoBoundG_eq {α₁ α₂ c : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc : 0 < c) :
    ∃ T > 0, caputoBoundG T α₁ α₂ = c := by
  have hcont : ContinuousOn (fun t ↦ caputoBoundG t α₁ α₂) (Ici 0) :=
    continuousOn_caputoBoundG hα₁.le hα₂.le
  have hmem : c ∈ Ici (caputoBoundG 0 α₁ α₂) := by
    rw [caputoBoundG_zero hα₁ hα₂]
    exact hc.le
  obtain ⟨T, hT_nonneg, hTeq⟩ :=
    intermediate_value_Ici hcont (tendsto_caputoBoundG_atTop α₂ hα₁) hmem
  refine ⟨T, lt_of_le_of_ne hT_nonneg ?_, hTeq⟩
  rintro rfl
  dsimp only at hTeq
  rw [caputoBoundG_zero hα₁ hα₂] at hTeq
  linarith

/-- Existence of a positive time horizon $T > 0$ satisfying
$G(T; \alpha_1, \alpha_2) = \mathrm{localTimeTestTarget}\,\beta\,\gamma\,S_0\,I_0$. -/
theorem exists_localTime_eq_Test {α₁ α₂ β γ S₀ I₀ : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    ∃ T > 0, caputoBoundG T α₁ α₂ = localTimeTestTarget β γ S₀ I₀ :=
  exists_caputoBoundG_eq hα₁.1 hα₂.1 (localTimeTestTarget_pos (by linarith) hS₀ hI₀)

/-- Any time horizon $T$ solving $G(T; \alpha_1, \alpha_2) =
\mathrm{localTimeTestTarget}\,\beta\,\gamma\,x_0\,y_0$ yields invariance of `localBox`. -/
theorem lemma2_invariance_at_testTime {α₁ α₂ β γ x₀ y₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hTeq : caputoBoundG T α₁ α₂ = localTimeTestTarget β γ x₀ y₀)
    {x y : ℝ → ℝ} (hcx : ContinuousOn x (Icc 0 T)) (hcy : ContinuousOn y (Icc 0 T))
    (hbox : ∀ t ∈ Icc 0 T, (x t, y t) ∈ localBox x₀ y₀ (localEpsilon x₀ y₀)) :
    ∀ t ∈ Icc 0 T,
      (caputoStepX α₁ β γ x₀ x y t, caputoStepY α₂ β γ y₀ x y t) ∈
        localBox x₀ y₀ (localEpsilon x₀ y₀) := by
  have hTbound :
      caputoBoundG T α₁ α₂ * (β + γ) * (1 + localEpsilon x₀ y₀) ≤ localEpsilon x₀ y₀ := by
    rw [hTeq, localTimeTestTarget_mul_eq (by linarith) hx₀ hy₀]
  exact lemma2_invariance hα₁ hα₂ hγ hγβ hx₀ hy₀ hTbound hcx hcy hbox

/-! ### 4. Numerical Discretization Weights and Update Step -/

/-- Discrete kernel increment $g(r) = r^{1 - \alpha} - (r - 1)^{1 - \alpha}$ for the Caputo
numerical scheme. -/
noncomputable def gigaG (α : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 - α) - ((r - 1 : ℕ) : ℝ) ^ (1 - α)

/-- Definitional unfolding of `gigaG`. -/
lemma gigaG_def (α : ℝ) (r : ℕ) :
    gigaG α r = (r : ℝ) ^ (1 - α) - ((r - 1 : ℕ) : ℝ) ^ (1 - α) := rfl

/-- Evaluation `gigaG α 0 = 0`. -/
@[simp] lemma gigaG_zero (α : ℝ) : gigaG α 0 = 0 := by
  simp [gigaG_def]

/-- Evaluation `gigaG α 1 = 1` when $\alpha < 1$. -/
@[simp] theorem gigaG_one {α : ℝ} (hα : α < 1) : gigaG α 1 = 1 := by
  have h1α : 1 - α ≠ 0 := by linarith
  simp [gigaG_def, Real.zero_rpow h1α]

/-- Positivity of `gigaG α r` for $\alpha < 1$ and $r \ge 1$. -/
theorem gigaG_pos {α : ℝ} {r : ℕ} (hα : α < 1) (hr : 1 ≤ r) : 0 < gigaG α r := by
  rw [gigaG_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hlt : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.sub_lt hr Nat.one_pos
  exact sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt h1α)

/-- Strict monotonicity (decreasing) of $r \mapsto g(r)$ on $r \ge 1$ for $\alpha \in (0, 1)$. -/
theorem gigaG_strictAnti {α : ℝ} (hα : α ∈ Ioo 0 1) {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    gigaG α s < gigaG α r := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (1 - α) - (x - 1) ^ (1 - α)
  have hcont : ContinuousOn φ (Ici 1) := by
    have hp : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
    exact ((Real.continuous_rpow_const hp).sub
      ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp)).continuousOn
  have hderiv : ∀ x ∈ interior (Ici (1 : ℝ)), deriv φ x < 0 := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ (1 - α - 1)) x := by
      simpa using (hasDerivAt_id' x).rpow_const (p := 1 - α) (Or.inl hx0)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (1 - α))
        ((1 - α) * (x - 1) ^ (1 - α - 1)) x := by
      simpa using ((hasDerivAt_id' x).sub_const 1).rpow_const (p := 1 - α) (Or.inl hx1)
    rw [(hd1.fun_sub hd2).deriv]
    have hneg : 1 - α - 1 < 0 := by linarith [hα.1]
    have hpow : x ^ (1 - α - 1) < (x - 1) ^ (1 - α - 1) :=
      Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) hneg
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    nlinarith
  have hanti : StrictAntiOn φ (Ici 1) := strictAntiOn_of_deriv_neg (convex_Ici 1) hcont hderiv
  have hs : 1 ≤ s := hr.trans hrs.le
  have hr_mem : (r : ℝ) ∈ Ici (1 : ℝ) := mem_Ici.mpr (by exact_mod_cast hr)
  have hs_mem : (s : ℝ) ∈ Ici (1 : ℝ) := mem_Ici.mpr (by exact_mod_cast hs)
  have hrs_real : (r : ℝ) < (s : ℝ) := by exact_mod_cast hrs
  have hφ := hanti hr_mem hs_mem hrs_real
  have hgr : gigaG α r = φ r := by
    simp only [gigaG_def, φ, Nat.cast_sub hr, Nat.cast_one]
  have hgs : gigaG α s = φ s := by
    simp only [gigaG_def, φ, Nat.cast_sub hs, Nat.cast_one]
  linarith

/-- Quadrature memory coefficients $C_{n, j}$ for the L1-type Caputo discretization:
$C_{n, 0} = g(n)$ and $C_{n, j} = g(n - j) - g(n - (j - 1))$ for $j \ge 1$. -/
noncomputable def gigaCoeff (α : ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then gigaG α n else gigaG α (n - j) - gigaG α (n - (j - 1))

/-- Definitional unfolding of `gigaCoeff`. -/
lemma gigaCoeff_def (α : ℝ) (n j : ℕ) :
    gigaCoeff α n j = if j = 0 then gigaG α n else gigaG α (n - j) - gigaG α (n - (j - 1)) := rfl

/-- Evaluation `gigaCoeff α n 0 = gigaG α n`. -/
@[simp] lemma gigaCoeff_zero (α : ℝ) (n : ℕ) : gigaCoeff α n 0 = gigaG α n := by
  simp [gigaCoeff_def]

/-- Evaluation `gigaCoeff α n (k + 1) = gigaG α (n - (k + 1)) - gigaG α (n - k)`. -/
@[simp] lemma gigaCoeff_succ (α : ℝ) (n k : ℕ) :
    gigaCoeff α n (k + 1) = gigaG α (n - (k + 1)) - gigaG α (n - k) := by
  simp [gigaCoeff_def]

/-- Strict positivity of `gigaCoeff α n j` for $\alpha \in (0, 1)$, $n \ge 1$, and $j < n$. -/
theorem gigaCoeff_pos {α : ℝ} (hα : α ∈ Ioo 0 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    0 < gigaCoeff α n j := by
  rcases j with _ | k
  · rw [gigaCoeff_zero]
    exact gigaG_pos hα.2 hn
  · rw [gigaCoeff_succ]
    have h1 : 1 ≤ n - (k + 1) := Nat.le_sub_of_add_le' (by omega)
    have hlt : n - (k + 1) < n - k := by omega
    exact sub_pos.mpr (gigaG_strictAnti hα h1 hlt)

/-- Nonnegativity of `gigaCoeff α n j` for $\alpha \in (0, 1)$, $n \ge 1$, and $j < n$. -/
theorem gigaCoeff_nonneg {α : ℝ} (hα : α ∈ Ioo 0 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    0 ≤ gigaCoeff α n j :=
  (gigaCoeff_pos hα hn hj).le

/-- Partition-of-unity telescoping identity $\sum_{j=0}^{n-1} C_{n,j} = 1$ for $\alpha < 1$ and
$n \ge 1$. -/
theorem sum_gigaCoeff_eq_one {α : ℝ} (hα : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, gigaCoeff α n j = 1 := by
  have hsplit : ∑ j ∈ Finset.range ((n - 1) + 1), gigaCoeff α n j =
      ∑ k ∈ Finset.range (n - 1), gigaCoeff α n (k + 1) + gigaCoeff α n 0 :=
    Finset.sum_range_succ' (gigaCoeff α n) (n - 1)
  rw [Nat.sub_add_cancel hn] at hsplit
  rw [hsplit]
  simp_rw [gigaCoeff_zero, gigaCoeff_succ]
  have htel : ∑ k ∈ Finset.range (n - 1), (gigaG α (n - (k + 1)) - gigaG α (n - k)) =
      gigaG α (n - (n - 1)) - gigaG α (n - 0) :=
    Finset.sum_range_sub (fun k ↦ gigaG α (n - k)) (n - 1)
  rw [htel, Nat.sub_zero, Nat.sub_sub_self hn, gigaG_one hα]
  ring

/-- Discrete numerical update step for $S^{n+1}$ in the mixed-order Caputo SIS scheme. -/
noncomputable def caputoSISNumStepS (α₁ β γ dt : ℝ) (n : ℕ) (S I : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, gigaCoeff α₁ n j * S j) +
    Real.Gamma (2 - α₁) * dt ^ α₁ * sisField β γ (S n) (I n)

/-- Definitional unfolding of `caputoSISNumStepS`. -/
lemma caputoSISNumStepS_def (α₁ β γ dt : ℝ) (n : ℕ) (S I : ℕ → ℝ) :
    caputoSISNumStepS α₁ β γ dt n S I =
      (∑ j ∈ Finset.range n, gigaCoeff α₁ n j * S j) +
        Real.Gamma (2 - α₁) * dt ^ α₁ * sisField β γ (S n) (I n) := rfl

/-- Discrete numerical update step for $I^{n+1}$ in the mixed-order Caputo SIS scheme, using the
infected history $I^j$ inside the memory sum. -/
noncomputable def caputoSISNumStepI (α₂ β γ dt : ℝ) (n : ℕ) (S I : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, gigaCoeff α₂ n j * I j) +
    Real.Gamma (2 - α₂) * dt ^ α₂ * (-sisField β γ (S n) (I n))

/-- Definitional unfolding of `caputoSISNumStepI`. -/
lemma caputoSISNumStepI_def (α₂ β γ dt : ℝ) (n : ℕ) (S I : ℕ → ℝ) :
    caputoSISNumStepI α₂ β γ dt n S I =
      (∑ j ∈ Finset.range n, gigaCoeff α₂ n j * I j) +
        Real.Gamma (2 - α₂) * dt ^ α₂ * (-sisField β γ (S n) (I n)) := rfl

/-- When $\alpha_1 = \alpha_2 = \alpha$, the reaction increments cancel in the total-population
update $S^{n+1} + I^{n+1}$. -/
theorem caputoSISNumStepS_add_caputoSISNumStepI (α β γ dt : ℝ) (n : ℕ) (S I : ℕ → ℝ) :
    caputoSISNumStepS α β γ dt n S I + caputoSISNumStepI α β γ dt n S I =
      ∑ j ∈ Finset.range n, gigaCoeff α n j * (S j + I j) := by
  rw [caputoSISNumStepS_def, caputoSISNumStepI_def]
  have hsum :
      (∑ j ∈ Finset.range n, gigaCoeff α n j * S j) +
          ∑ j ∈ Finset.range n, gigaCoeff α n j * I j =
        ∑ j ∈ Finset.range n, gigaCoeff α n j * (S j + I j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Conservation of total population in the numerical scheme when $\alpha_1 = \alpha_2 = \alpha < 1$
and $n \ge 1$. -/
theorem caputoSISNumStep_total_const {α β γ dt N₀ : ℝ} (hα : α < 1) {n : ℕ} (hn : 1 ≤ n)
    {S I : ℕ → ℝ} (htot : ∀ j < n, S j + I j = N₀) :
    caputoSISNumStepS α β γ dt n S I + caputoSISNumStepI α β γ dt n S I = N₀ := by
  rw [caputoSISNumStepS_add_caputoSISNumStepI]
  have hcongr : ∑ j ∈ Finset.range n, gigaCoeff α n j * (S j + I j) =
      ∑ j ∈ Finset.range n, gigaCoeff α n j * N₀ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [htot j (Finset.mem_range.mp hj)]
  rw [hcongr, ← Finset.sum_mul, sum_gigaCoeff_eq_one hα hn, one_mul]

end Papers.arxiv_2107_02877
